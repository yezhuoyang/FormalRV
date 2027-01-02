(* The windows of a surgery: their slots, certificates, extractor units and registers. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_checks

(* High-rate surgery windows ("Parallel surgery lowering")

   A window `SYS W = surgery P.. on B.. with ancilla[..) -> c[..)` binds the system's slots to blocks; its
   ancilla band (already allocated) holds every slot's part ancilla in slot order, then the bridges.  A slot's
   baseline rows in a round are the code's checks in declared order (a deformed check times Z on all
   its declared ancilla sites), then the part's new checks (data site, X on its ancilla sites, X on every
   bridge that names it).  The explicit larger check band selects the certified one-slot graph protocol:
   its cycle rows follow the new checks, and its physical recovery replaces logical split frames.

   First form: the rounds are written in the unit (one fresh check qubit per row and round, as
   `Check_circuit` writes a check); the per-part helpers of form B' are the scale step.
   - `extract surgery W rounds=r using U -> syndrome[S)`: round t's row i writes syndrome[S.lo + t*rows + i].
   - the decode of S: the decode, then product j's outcome record c[lo + j], the parity of the last round's
     rows its `gives` rows name (a record parity reads decoded bits only, so the outcomes follow the decode).
   - `split`: every ancilla qubit measured in Z into the readout band, that band decoded, then each `by` row
     (the parts', then the system's) a parity of its readout bits into a fresh record and the frame of its
     logical rows conditioned on that record (a frame's reads are a conjunction, so the parity is explicit).
   The ancilla group is released by P4 after its last use. *)
let file_surgery : Qec_ast.surgery_decl list ref = ref []

type window_slot = {
  ws_part : Qec_ast.surgery_part;
  ws_factor : Qec_ast.lfactor; (* the bound block, logical 0 *)
  ws_n : int; (* its code's data qubits *)
  ws_checks : int; (* its code's checks *)
  ws_aoff : int; (* its part ancilla in the window band *)
  ws_roff : int; (* its rows in a round *)
  ws_bsites : int array (* its bridge sites: local id j is window bridge ws_bsites.(j) *);
  ws_masks : idx array;
      (* a window of products under selectors: per bridge site, the record of
                                          the product whose two factors that bridge joins (its address, or the
                                          index of its cell of the source register); else empty *)
  ws_source : Qppm_ast.creg option (* the source register the selectors are cells of; None: record bits *);
  ws_unit : string; (* the round unit it calls (shared by every slot of one shape) *)
  ws_base : Code.oper array;
      (* its rows: the part's deformed checks (one array for every slot of the
                                          part), then its new checks; data q < n, part ancilla n + k, bridge
                                          site n + pancilla + j *)
  ws_news : Code.oper array;
}

(* a slot's row i, and its rows as a list *)
let slot_row (x : window_slot) (i : int) : Code.oper =
  let nb = Array.length x.ws_base in
  if i < nb then x.ws_base.(i) else x.ws_news.(i - nb)

let slot_rows_list (x : window_slot) : Code.oper list = Array.to_list x.ws_base @ Array.to_list x.ws_news
let window_slot_rows (x : window_slot) : int = Array.length x.ws_base + Array.length x.ws_news

(* Optimization `layered-windows` (off by default): a window's round unit runs its rows as one
   layered round, as `layered-rounds` runs a round helper's: every row's preparation, then the
   rows' ladder gates by step (`Layered_round`: a gate after every earlier-placed gate of another
   Pauli on its qubit), then every measurement.  In row order, one check circuit after another, the
   rows of a patch wait row of faces after row of faces (a 25 x 25 part: 26 waves, 8.9 us a round).
   Each row keeps its own check qubit and outcome.  C2 (Window_templates.check_window) reads the
   unit's body as emitted: every operation acts on one row's check qubit, on every qubit the
   operations of different Paulis order the rows without a cycle (so the body is the rows'
   circuits one after another, up to commuting operations), and each row's operations measure its
   row.  With `route-rounds` the round is one run that P4 covers with one route, as a round
   helper's (Sysc.compile). *)
let layered_windows = ref false

(* With `layered-windows` and `parallel-decode`, a window of several slots lays its syndrome band out
   slot by slot (slot k's rows of every round together, from k's row offset times the rounds), and
   its decode is one job per slot, as `parallel-decode` decodes an extraction block by block; the
   outcome parities read the last round of each slot where it lies.  Otherwise round by round, one
   job.  Only over a literal count of rounds (extract_window already refuses any other; checked here
   too, since the layout multiplies by it). *)
let slot_major_windows (slots : int) (rounds : idx) : bool =
  !layered_windows && !parallel_decode && slots > 1 && match fold rounds with Lit r -> r >= 1 | _ -> false

type window = {
  w_sys : Qec_ast.surgery_system;
  mutable w_slots : window_slot array;
  w_group : string;
  w_off : idx; (* the window band: group and offset *)
  w_parts : int; (* the parts' ancilla; the bridges follow *)
  w_anc : int;
  mutable w_rows : int;
  mutable w_graph : Graph_protocol.descriptor option;
  w_out : Qec_ast.band;
  w_targets : Qec_ast.ltarget list (* the statement's products, in outcome order *);
  mutable w_syn : (idx * Qec_ast.band) option (* extracted: rounds, syndrome band *);
  mutable w_decoded : bool;
}

let windows : (string * string, window) Hashtbl.t = Hashtbl.create 4

(* What C2 checks of a round unit (Window_templates.check_window): each row's circuit as emitted, the
   qubits and Paulis of the row it must measure, and its sign. *)
type window_cert = {
  wc_unit : string;
  wc_name : string;
  wc_rows : (prog * qubit * (qubit * Code.pauli) list * bool) list (* circuit, check qubit, row, sign *);
  wc_layered : bool; (* `layered-windows`: C2 reads the rows' circuits from the unit's body *)
}

let window_certs : window_cert list ref = ref []

(* a round unit of products under selectors: its rows whose gates are each under a record, with that record.
   C2 checks the rows with every such row measured, with none, and at four draws
   (Window_templates.check_masked_window) *)
let window_unit_guards : (string, (int * band) list) Hashtbl.t = Hashtbl.create 4

(* the record bands a round unit names through its formals (an extractor's vertex and flux rows' outcomes at
   `xbase` and its guards' cells at `gbase`; the records `gq<j>` of a window's products under selectors), for
   its extent (Sysc.compile) *)
let extractor_unit_records : (string, (string * int) list) Hashtbl.t = Hashtbl.create 4

(* Form B' (design 3.5, revision 3): one round unit per slot shape, shared by every slot and window
   of that shape: the part, whether its block is an encoded ancilla (port), and the pattern of its
   bridge sites (which new checks carry which local bridge id).  Formals: `dbase` its block,
   `pbase` its part ancilla, `cbase` its rows' outcomes (absolute syndrome), `wtop` the end of the
   window band, `bq<j>` bridge site j.  A unit is checked once (row commutation, C2), however many
   slots call it. *)
type window_unit = {
  wu_rows : int;
  wu_n : int;
  wu_pancilla : int;
  wu_bridges : int;
  wu_port : bool;
  wu_bqbase : int array option;
      (* a slot of a thickened window (hundreds of bridge qubits): its
                                                bridge sites are named by one formal `bqbase` and these offsets
                                                (increasing from 0), not by a formal per site *)
  mutable wu_more : int;
      (* a lattice unit's qubits in its homes after the first (a pair's
                                                second block): in its footprint, not in the facts on `dbase` *)
  mutable wu_bands : (string * int) list;
      (* a lattice unit's bands in row order (its own checks at
                                                `cbase`, faces at `cbase2`; a pair's B at `cbaseB`); []:
                                                every row at `cbase` *)
  mutable wu_facts : (string * string * idx) list;
  mutable wu_optional : (string * string * idx) list;
      (* frame facts `a >= b + k` P6 and C6 read (Scope_facts.frame_facts), each proved at every
         call after P5 (Sysc.compile): the frame above the window band (and above a port block), the
         part ancilla and the bridge sites inside the band; a port block and the band in the order
         every call places them.  [wu_optional]: facts kept only where every call establishes them
         (otherwise left out: slower, never unsound) *)
}

let window_units : (string, window_unit) Hashtbl.t = Hashtbl.create 4

let window_unit_qubits n =
  match Hashtbl.find_opt window_units n with
  | Some u -> Some (u.wu_n + u.wu_more + u.wu_pancilla + u.wu_bridges + u.wu_rows)
  | None -> None

let is_window_unit n = Hashtbl.mem window_units n
let bq_formal j = "bq" ^ string_of_int j
let gq_formal j = "gq" ^ string_of_int j

(* the calls of round units an `extract surgery` emits, per (unit, window): (round unit, slots) *)
let window_calls : (string * string, (string * int) list) Hashtbl.t = Hashtbl.create 4

let find_window (e : env) (w : string) : window =
  match Hashtbl.find_opt windows (e.unit_name, w) with
  | Some x -> x
  | None -> refuse "%s: no open surgery window `%s`" e.unit_name w

(* per part name: the code's checks with the part's deforms (open_window), shared by every slot of the part *)
let deformed_checks : (string, Code.oper array) Hashtbl.t = Hashtbl.create 8

(* One registration path for the baseline and explicitly selected graph rounds.  C2 later
   checks these same rows against the emitted circuit; declaration and index mistakes fail here. *)
let register_window_unit ?bqbase (e : env) wname (part : Qec_ast.surgery_part) ~n ~(base : Code.oper array)
    ~(news : Code.oper array) ~unit ~nb ~port =
  let nrows = Array.length base + Array.length news in
  match Hashtbl.find_opt window_units unit with
  | Some u when u.wu_rows <> nrows || u.wu_n <> n || u.wu_bridges <> nb ->
      refuse "%s: window `%s`: round unit `%s` has two shapes" e.unit_name wname unit
  | Some _ -> ()
  | None ->
      (* the unit's rows commute, as placed in it (pairs sharing a qubit): a deform or bridge site
              on the wrong row or qubit shows here.  Rows of two slots share only bridge sites, where
              both carry X, so the units' checks cover the window. *)
      let at = Hashtbl.create 1024 in
      let arr = Array.append base news in
      Array.iteri
        (fun r (h : Code.oper) ->
          let odd = Hashtbl.create 16 in
          List.iter
            (fun (q, p) ->
              List.iter
                (fun (r', p') ->
                  if p' <> p then
                    Hashtbl.replace odd r' (not (Option.value ~default:false (Hashtbl.find_opt odd r'))))
                (Hashtbl.find_all at q))
            h.Code.sites;
          Hashtbl.iter
            (fun r' flip ->
              if flip then
                refuse
                  "%s: window `%s`: rows %d and %d of part `%s` anticommute (a lowering or declaration error)"
                  e.unit_name wname r' r part.Qec_ast.pname)
            odd;
          List.iter (fun (q, p) -> Hashtbl.add at q (r, p)) h.Code.sites)
        arr;
      Hashtbl.replace window_units unit
        {
          wu_rows = nrows;
          wu_n = n;
          wu_more = 0;
          wu_pancilla = part.Qec_ast.pancilla;
          wu_bridges = nb;
          wu_port = port;
          wu_bqbase = bqbase;
          wu_bands = [];
          wu_facts = [];
          wu_optional = [];
        }

let reset () =
  file_surgery := [];
  layered_windows := false;
  Hashtbl.reset windows;
  window_certs := [];
  Hashtbl.reset window_unit_guards;
  Hashtbl.reset extractor_unit_records;
  Hashtbl.reset window_units;
  Hashtbl.reset window_calls;
  Hashtbl.reset deformed_checks
