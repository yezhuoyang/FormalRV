(* P2 expand, high-rate surgery windows. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks

(* High-rate surgery windows ("Parallel surgery lowering")

   A window `SYS W = surgery P.. on B.. with ancilla[..) -> c[..)` binds the system's slots to blocks; its
   ancilla band (already allocated) holds every slot's part ancilla in slot order, then the bridges.  A slot's
   baseline rows in a round are the code's checks in declared order (a deformed check times Z on all
   its declared ancilla sites), then the part's new checks (data site, X on its ancilla sites, X on every
   bridge that names it).  The explicit larger check band selects the certified one-slot graph protocol:
   its cycle rows follow the new checks, and its physical recovery replaces logical split frames.

   First form: the rounds are written in the unit (one fresh check qubit per row and round, as
   `check_circuit` writes a check); the per-part helpers of form B' are the scale step.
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

(* Optimization `layered-windows` (off by default): a window's round unit runs its rows as one
   layered round, as `layered-rounds` runs a round helper's: every row's preparation, then the
   rows' ladder gates by step (`layer_ladders`: a gate after every earlier-placed gate of another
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
  mutable w_graph : Qec_surgery_certificate.graph_descriptor option;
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
      (* frame facts `a >= b + k` P6 and C6 read (Pipelining.frame_facts), each proved at every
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

let open_window (e : env) ~(sys : string) ~(wname : string) ~(products : Qec_ast.ltarget list)
    ~(blocks : (string * idx) list) ~(sanc : Qec_ast.band) ~(sout : Qec_ast.band) : prog =
  if Hashtbl.mem windows (e.unit_name, wname) then
    refuse "%s: surgery window `%s` opened twice" e.unit_name wname;
  let decl what f =
    match List.find_map f !file_surgery with
    | Some x -> x
    | None -> refuse "%s: %s is not declared" e.unit_name what
  in
  let s =
    decl
      ("system `" ^ sys ^ "`")
      (function Qec_ast.SSystem s when s.Qec_ast.sname = sys -> Some s | _ -> None)
  in
  let nslots = List.length blocks in
  let blocks = Array.of_list blocks in
  let parts = Array.make nslots None in
  List.iter
    (function
      | Qec_ast.SrSlot (lo, hi, p) ->
          let part =
            decl
              ("part `" ^ p ^ "`")
              (function Qec_ast.SPart q when q.Qec_ast.pname = p -> Some q | _ -> None)
          in
          for i = lo to hi - 1 do
            if i < 0 || i >= nslots || parts.(i) <> None then
              refuse "%s: window `%s`: slot %d of system `%s` is outside its %d bound blocks or bound twice"
                e.unit_name wname i sys nslots;
            parts.(i) <- Some part
          done
      | _ -> ())
    s.Qec_ast.srows;
  let parts =
    Array.mapi
      (fun i p ->
        match p with Some p -> p | None -> refuse "%s: window `%s`: slot %d has no part" e.unit_name wname i)
      parts
  in
  let bridged = Hashtbl.create 8 in
  List.iter
    (function
      | Qec_ast.SrBridge (b, l) ->
          if b < 0 || b >= s.Qec_ast.sbridges then
            refuse "%s: window `%s`: bridge %d outside %d" e.unit_name wname b s.Qec_ast.sbridges;
          List.iter
            (fun key ->
              Hashtbl.replace bridged key (b :: Option.value ~default:[] (Hashtbl.find_opt bridged key)))
            l
      | _ -> ())
    s.Qec_ast.srows;
  let w_parts = Array.fold_left (fun a (p : Qec_ast.surgery_part) -> a + p.Qec_ast.pancilla) 0 parts in
  let template =
    match products with
    | (f :: _) :: _ -> { f with Qec_ast.lsel = None }
    | _ -> refuse "%s: window `%s` measures no product" e.unit_name wname
  in
  (* Products under selectors (`Z[..]^c[..]`, one record bit on every factor of a product): the product is
     measured when its record is 1 and left out when it is 0.  Left out, the new checks at the information
     vertices of its factors are not measured (Qec_surgery_certificate A-T7): in the round units their gates
     run under the record.  Such a vertex is the one a bridge of the product joins, so a unit takes one record
     per bridge site.  Every product of the window is then under a selector, and the window is unthickened. *)
  let selector (t : Qec_ast.ltarget) =
    match t with
    | { Qec_ast.lsel = Some sel; _ } :: rest -> (
        if List.exists (fun (g : Qec_ast.lfactor) -> g.Qec_ast.lsel <> Some sel) rest then
          refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
        match sel with
        | Qec_ast.SelBits (Qec_ast.CRec, b, _) when lit_eq (width_of b) (Lit 1) ->
            Some (`Rec (fold (Add (qframe e Rec, b.Qec_ast.lo))))
        | Qec_ast.SelSrc (r, i) -> Some (`Src (r, fold i))
        | _ ->
            refuse
              "%s: window `%s`: a product's selector is not one record bit or one cell of the source register"
              e.unit_name wname)
    | t ->
        if List.exists (fun (g : Qec_ast.lfactor) -> g.Qec_ast.lsel <> None) t then
          refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
        None
  in
  let selectors = List.map selector products in
  let masked = List.exists Option.is_some selectors in
  if masked && List.exists Option.is_none selectors then
    refuse "%s: window `%s`: products under selectors beside products under none" e.unit_name wname;
  (* the selectors of a window are all record bits, or all cells of one source register: a round unit's formal
     `gq<j>` is then a record's address (unit `.._m`) or a cell's index (unit `.._ms<register>`) *)
  let source = List.find_map (function Some (`Src (r, _)) -> Some r | _ -> None) selectors in
  if
    masked
    && List.exists
         (function Some (`Rec _) -> source <> None | Some (`Src (r, _)) -> Some r <> source | None -> false)
         selectors
  then
    refuse "%s: window `%s`: products under record bits beside products under source cells" e.unit_name wname;
  let selectors = List.map (Option.map (function `Rec a -> a | `Src (_, i) -> i)) selectors in
  let mark =
    match source with _ when not masked -> "" | None -> "_m" | Some r -> "_ms" ^ Qppm_ast.creg_pretty r
  in
  if masked && List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.Qec_ast.srows then
    refuse "%s: window `%s`: products under selectors in a thickened window" e.unit_name wname;
  let aoff = ref 0 and roff = ref 0 in
  let slots =
    Array.mapi
      (fun sl (part : Qec_ast.surgery_part) ->
        let fam, blk = blocks.(sl) in
        let f = { template with Qec_ast.lfam = fam; patch = blk; logical = Lit 0; lkind = Qppm_ast.Z } in
        check_family e f;
        let code = factor_code e f in
        if code.Code.name <> part.Qec_ast.pcode then
          refuse "%s: window `%s`: slot %d is bound to a `%s` block, its part `%s` is on `%s`" e.unit_name
            wname sl code.Code.name part.Qec_ast.pname part.Qec_ast.pcode;
        let n = code.Code.n in
        let news =
          List.filter_map
            (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None)
            part.Qec_ast.prows
        in
        (* the slot's bridge sites, local ids in first-use order (two new checks naming one bridge
         share its id) *)
        let bsites = ref [] in
        (* a system with flux rows (a thickened window): the slot's bridges in increasing order, so that a slot
         whose bridges are one run of the window's takes them by one base *)
        let thick = List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.Qec_ast.srows in
        if thick then begin
          let mine = Hashtbl.create 64 in
          List.iter
            (function
              | Qec_ast.SrBridge (b, l) ->
                  if List.exists (fun (sl', _) -> sl' = sl) l then Hashtbl.replace mine b ()
              | Qec_ast.SrFlux (o, _, bs) when o = sl -> List.iter (fun b -> Hashtbl.replace mine b ()) bs
              | _ -> ())
            s.Qec_ast.srows;
          bsites :=
            List.mapi
              (fun j b -> (b, j))
              (List.sort compare (Hashtbl.fold (fun b () acc -> b :: acc) mine []))
        end;
        let local_tbl = Hashtbl.create 64 in
        List.iter (fun (b, j) -> Hashtbl.replace local_tbl b j) !bsites;
        let local b =
          match Hashtbl.find_opt local_tbl b with
          | Some j -> j
          | None ->
              let j = List.length !bsites in
              bsites := !bsites @ [ (b, j) ];
              Hashtbl.replace local_tbl b j;
              j
        in
        let pattern =
          List.mapi
            (fun i _ ->
              ( i,
                List.map local
                  (List.sort_uniq compare (Option.value ~default:[] (Hashtbl.find_opt bridged (sl, i)))) ))
            news
        in
        let anc k = n + k and bsite j = n + part.Qec_ast.pancilla + j in
        let sorted sites = List.sort (fun (a, _) (b, _) -> compare a b) sites in
        (* the code's checks with the part's deforms, once per part (every slot of a part shares them: a window of
         1,456 port slots would search the part's rows once per check and slot, for hours) *)
        let base =
          match Hashtbl.find_opt deformed_checks part.Qec_ast.pname with
          | Some b -> b
          | None ->
              let pairs =
                List.filter_map
                  (function Qec_ast.PrDeform (j, k) -> Some (j, k) | _ -> None)
                  part.Qec_ast.prows
              in
              let deforms =
                try
                  Surgery_algebra.group_deformations ~checks:(List.length code.Code.stabs)
                    ~ancilla:part.Qec_ast.pancilla pairs
                with Invalid_argument m -> refuse "%s: window `%s`: %s" e.unit_name wname m
              in
              let b =
                Array.of_list
                  (List.mapi
                     (fun i (h : Code.oper) ->
                       {
                         h with
                         Code.sites = sorted (h.Code.sites @ List.map (fun k -> (anc k, Code.PZ)) deforms.(i));
                       })
                     code.Code.stabs)
              in
              Hashtbl.replace deformed_checks part.Qec_ast.pname b;
              b
        in
        let news =
          List.map2
            (fun (neg, site, ancs) (_, js) ->
              {
                Code.negative = neg;
                sites =
                  sorted
                    ((match site with Some (l, q) -> [ (q, Surgery_algebra.code_pauli l) ] | None -> [])
                    @ List.map (fun k -> (anc k, Code.PX)) ancs
                    @ List.map (fun j -> (bsite j, Code.PX)) js);
              })
            news pattern
        in
        (* the part's flux rows (Z on part ancilla alone), after its new checks: indices of new checks are kept;
         then the system's flux rows of this slot (Z on its part ancilla and on bridge qubits) *)
        let sys_flux =
          List.filter_map
            (function
              | Qec_ast.SrFlux (o, ancs, bs) when o = sl ->
                  Some
                    {
                      Code.negative = false;
                      sites =
                        sorted
                          (List.map (fun k -> (anc k, Code.PZ)) ancs
                          @ List.map (fun b -> (bsite (local b), Code.PZ)) bs);
                    }
              | _ -> None)
            s.Qec_ast.srows
        in
        let news =
          news
          @ List.filter_map
              (function
                | Qec_ast.PrFlux ks ->
                    Some { Code.negative = false; sites = sorted (List.map (fun k -> (anc k, Code.PZ)) ks) }
                | _ -> None)
              part.Qec_ast.prows
          @ sys_flux
        in
        (* the slot's rows are the shared base then its news; no copy of the base per slot (a window of 4,440 LP24
         slots would hold 17M copied rows) *)
        let nrows = Array.length base + List.length news in
        let port = is_port f in
        let shape =
          String.concat ""
            (List.filter_map
               (fun (i, js) ->
                 if js = [] then None
                 else Some (Printf.sprintf "_n%db%s" i (String.concat "b" (List.map string_of_int js))))
               pattern)
        in
        (* with system flux rows the unit's rows depend on them too, and a thickened slot's bridge pattern is long:
         the shape is named by a digest of the pattern and of those rows in the slot's local bridge ids *)
        let shape =
          if sys_flux = [] then shape
          else
            "_s"
            ^ String.sub
                (Digest.to_hex
                   (Digest.string
                      (shape ^ "|"
                      ^ String.concat ";"
                          (List.map
                             (fun (h : Code.oper) ->
                               String.concat "," (List.map (fun (q, _) -> string_of_int q) h.Code.sites))
                             sys_flux)
                      ^ "|"
                      ^
                      match !bsites with
                      | [] -> ""
                      | (b0, _) :: _ ->
                          String.concat "," (List.map (fun (b, _) -> string_of_int (b - b0)) !bsites))))
                0 12
        in
        let unit =
          Printf.sprintf "surgeryRound_%s%s%s%s" part.Qec_ast.pname (if port then "_port" else "") shape mark
        in
        let nb = List.length !bsites in
        (* the record of each bridge site: the selector of the product with a factor on this block whose
         information qubit (where the declared X and Z rows of its label meet) is the data site of the new
         check that holds the bridge site *)
        let masks =
          if not masked then [||]
          else begin
            let info l =
              let xs = Code.support (List.nth code.Code.log_x l) in
              match List.filter (fun q -> List.mem q xs) (Code.support (List.nth code.Code.log_z l)) with
              | [ q ] -> q
              | _ ->
                  refuse
                    "%s: window `%s`: the declared X and Z rows of label %d of `%s` do not meet on one qubit"
                    e.unit_name wname l code.Code.name
            in
            let of_site = Hashtbl.create 64 in
            List.iter2
              (fun (t : Qec_ast.ltarget) sel ->
                List.iter
                  (fun (g : Qec_ast.lfactor) ->
                    if g.Qec_ast.lfam = fam && lit_eq g.Qec_ast.patch blk then
                      match fold g.Qec_ast.logical with
                      | Lit l -> Hashtbl.replace of_site (info l) (Option.get sel)
                      | _ -> refuse "%s: window `%s`: a symbolic label under a selector" e.unit_name wname)
                  t)
              products selectors;
            let m = Array.make nb None in
            List.iter2
              (fun (_, site, _) (_, js) ->
                List.iter
                  (fun j ->
                    match Option.bind site (fun (_, q) -> Hashtbl.find_opt of_site q) with
                    | Some r -> m.(j) <- Some r
                    | None ->
                        refuse
                          "%s: window `%s`: a bridge site on a new check that is no information vertex of a \
                           product"
                          e.unit_name wname)
                  js)
              (List.filter_map
                 (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None)
                 part.Qec_ast.prows)
              pattern;
            Array.map
              (function
                | Some r -> r
                | None -> refuse "%s: window `%s`: a bridge site of no new check" e.unit_name wname)
              m
          end
        in
        let bqbase =
          if thick && nb > 0 then
            let b0 = fst (List.hd !bsites) in
            Some (Array.of_list (List.map (fun (b, _) -> b - b0) !bsites))
          else None
        in
        register_window_unit ?bqbase e wname part ~n ~base ~news:(Array.of_list news) ~unit ~nb ~port;
        let x =
          {
            ws_part = part;
            ws_factor = f;
            ws_n = n;
            ws_checks = List.length code.Code.stabs;
            ws_aoff = !aoff;
            ws_roff = !roff;
            ws_bsites = Array.of_list (List.map fst !bsites);
            ws_masks = masks;
            ws_source = source;
            ws_unit = unit;
            ws_base = base;
            ws_news = Array.of_list news;
          }
        in
        aoff := !aoff + part.Qec_ast.pancilla;
        roff := !roff + nrows;
        x)
      parts
  in
  let w_anc = w_parts + s.Qec_ast.sbridges in
  require_width "surgery window ancilla band" sanc (Lit w_anc);
  require_width "surgery window outcome band" sout (Lit s.Qec_ast.smeasures);
  let g, off = anc_group e sanc in
  Hashtbl.replace windows (e.unit_name, wname)
    {
      w_sys = s;
      w_slots = slots;
      w_group = g;
      w_off = off;
      w_parts;
      w_anc;
      w_rows = !roff;
      w_out = sout;
      w_targets = products;
      w_graph = None;
      w_syn = None;
      w_decoded = false;
    };
  Skip

let extract_window (e : env) (wname : string) (rounds : idx) (u : Qec_ast.band) (s : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn <> None then refuse "%s: surgery window `%s` extracted twice" e.unit_name wname;
  (* the outcomes read the last round *)
  (match fold rounds with
  | Lit r when r >= 1 -> ()
  | r ->
      refuse "%s: window `%s` is extracted over %s rounds; a literal count of at least 1 is required"
        e.unit_name wname (pp r));
  (* The check-band width is the existing serialized protocol selector: baseline rows retain
     legacy split frames; the exact larger width selects the admitted graph cycles and physical
     recovery.  Admission and lowering use one descriptor, never code-name/provider state. *)
  let check_rows =
    match fold (width_of u) with
    | Lit n -> n
    | n -> refuse "%s: window `%s`: symbolic check-band width %s" e.unit_name wname (pp n)
  in
  let parts = Array.to_list (Array.map (fun x -> x.ws_part) w.w_slots) in
  let codes = Array.to_list (Array.map (fun x -> factor_code e x.ws_factor) w.w_slots) in
  let graph =
    try Qec_surgery_certificate.select_graph_protocol ~codes ~parts ~system:w.w_sys ~check_rows ()
    with Qec_surgery_certificate.Invalid m -> refuse "%s: window `%s`: %s" e.unit_name wname m
  in
  (match graph with
  | None -> ()
  | Some g ->
      let x = w.w_slots.(0) in
      let news = Array.append g.Qec_surgery_certificate.gd_new g.gd_cycles in
      let unit = x.ws_unit ^ "_graph" in
      register_window_unit e wname x.ws_part ~n:x.ws_n ~base:g.gd_base ~news ~unit ~nb:0
        ~port:(is_port x.ws_factor);
      w.w_slots <- [| { x with ws_base = g.gd_base; ws_news = news; ws_roff = 0; ws_unit = unit } |];
      w.w_rows <- Array.length g.gd_base + Array.length news;
      w.w_graph <- Some g);
  require_width "surgery check band" u (Lit w.w_rows);
  require_width "surgery syndrome band" s (fold (Mul (rounds, Lit w.w_rows)));
  w.w_syn <- Some (rounds, s);
  (* Each round calls every slot's round unit (one generated unit per slot shape, see `window_unit`).
     A round written inline makes C6's trip check compare every two operations of consecutive rounds
     on a common qubit (LP24 window0: over 2,000 s); a call is compared by its footprint. *)
  Array.iter
    (fun (sl : window_slot) ->
      if List.mem_assoc sl.ws_unit e.qec_gadgets then
        refuse "gadget `%s` shadows a surgery round unit" sl.ws_unit;
      let u = Hashtbl.find window_units sl.ws_unit in
      if not (Hashtbl.mem dispatch_units sl.ws_unit) then begin
        let qubit i =
          if i < sl.ws_n then
            let a = fold (Add (Var "dbase", Lit i)) in
            if u.wu_port then QP a else QD a
          else if i < sl.ws_n + u.wu_pancilla then QP (fold (Add (Var "pbase", Lit (i - sl.ws_n))))
          else
            match u.wu_bqbase with
            | Some off -> QP (fold (Add (Var "bqbase", Lit off.(i - sl.ws_n - u.wu_pancilla))))
            | None -> QP (Var (bq_formal (i - sl.ws_n - u.wu_pancilla)))
        in
        let wk = "sw" in
        let rows =
          List.mapi
            (fun j (h : Code.oper) ->
              let chunk =
                check_circuit
                  ~anc:(QG (wk, Lit j))
                  ~dq:qubit
                  ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1))
                  h
              in
              (chunk, QG (wk, Lit j), List.map (fun (i, p) -> (qubit i, p)) h.Code.sites, h.Code.negative))
            (slot_rows_list sl)
        in
        (* products under selectors: a new check that holds bridge site j is the information vertex of a factor
           of the product that bridge joins, and each of its gates runs under that product's record `gq<j>` *)
        let masked = Array.length sl.ws_masks > 0 in
        let nbase = Array.length sl.ws_base in
        let guard_of j =
          if (not masked) || j < nbase then None
          else
            List.find_map
              (fun (i, _) ->
                if i >= sl.ws_n + u.wu_pancilla then
                  let g = Var (gq_formal (i - sl.ws_n - u.wu_pancilla)) in
                  Some (match sl.ws_source with Some r -> BS (r, g) | None -> BQ (Rec, g, Lit 1))
                else None)
              (slot_row sl j).Code.sites
        in
        let guards =
          List.filter_map (fun j -> Option.map (fun g -> (j, g)) (guard_of j)) (List.init u.wu_rows Fun.id)
        in
        if masked && not !layered_windows then
          refuse "%s: window `%s`: products under selectors need `layered-windows`" e.unit_name wname;
        if guards <> [] then Hashtbl.replace window_unit_guards sl.ws_unit guards;
        window_certs :=
          { wc_unit = sl.ws_unit; wc_name = wname; wc_rows = rows; wc_layered = !layered_windows }
          :: !window_certs;
        (* `layered-windows`: preparations, the ladders by step, measurements (the round helper's
           layered form; the candidate orders are its own, on the window's rows) *)
        let layered () =
          let hs = Array.of_list (slot_rows_list sl) in
          let parts =
            Array.mapi
              (fun j h ->
                check_parts
                  ~anc:(QG (wk, Lit j))
                  ~dq:qubit
                  ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1))
                  h)
              hs
          in
          let index = Hashtbl.create 1024 in
          for i = 0 to sl.ws_n + u.wu_pancilla + u.wu_bridges - 1 do
            Hashtbl.replace index (qubit i) i
          done;
          let site q =
            match Hashtbl.find_opt index q with
            | Some i -> i
            | None ->
                refuse "%s: a window round ladder names %s, outside its slot" sl.ws_unit (qubit_pretty q)
          in
          let ladder j =
            let _, l, _ = parts.(j) in
            List.map
              (fun op ->
                match op with
                | Op (G2 (g, a, b)) when a = QG (wk, Lit j) ->
                    (site b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
                | Op (G2 (_, a, _)) -> (site a, 'Z', op)
                | _ -> refuse "%s: a window round ladder holds a non-gate operation" sl.ws_unit)
              l
          in
          let n = Array.length hs in
          let support_key j = match Code.support hs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
          let by f = List.stable_sort (fun a b -> compare (f a) (f b)) (List.init n Fun.id) in
          let candidates =
            [
              List.init n Fun.id;
              List.rev (List.init n Fun.id);
              by support_key;
              by (fun j -> -support_key j);
              by (fun j -> (Code.uniform_kind hs.(j) = Some Code.PZ, support_key j));
              by (fun j -> (Code.uniform_kind hs.(j) = Some Code.PX, support_key j));
            ]
          in
          (* A row under a record: its check qubit is the control of every gate of its ladder (`check_parts`:
             a row with an X or a Y on a site, as a new check with its ancilla is), prepared by one H.  That H
             alone is under the record: without it the check qubit stays |0>, every gate it controls is the
             identity, and its readout is a bit of no row.  The ladders stay in the round's one run. *)
          let prep j =
            let p, l, _ = parts.(j) in
            match (List.assoc_opt j guards, p) with
            | None, _ -> p
            | Some g, (Op (G1 ("H", a)) as h) :: rest
              when List.for_all (function Op (G2 (("CNOT" | "CY" | "CZ"), c, _)) -> c = a | _ -> false) l ->
                Guard ([ g ], h) :: rest
            | Some _, _ ->
                refuse
                  "%s: window `%s`: row %d under a record is not a check qubit in |+> that controls its \
                   ladder"
                  e.unit_name wname j
          in
          let order, placed = layer_ladders hs candidates ladder in
          List.concat_map prep order
          @ List.map (fun (_, _, op) -> op) placed
          @ List.concat_map
              (fun j ->
                let _, _, m = parts.(j) in
                m)
              order
        in
        let bqs = if u.wu_bqbase <> None then [ "bqbase" ] else List.init u.wu_bridges bq_formal in
        let gqs = if masked then List.init u.wu_bridges gq_formal else [] in
        if masked && sl.ws_source = None then
          Hashtbl.replace extractor_unit_records sl.ws_unit (List.map (fun g -> (g, 1)) gqs);
        let bqspan = match u.wu_bqbase with Some off -> off.(Array.length off - 1) + 1 | None -> 0 in
        (* the facts every call must establish inside the band (proved after P5); the frame's facts
           and a port block's order against the band are added there (Sysc.compile) *)
        u.wu_facts <-
          ("wtop", "pbase", Lit u.wu_pancilla)
          ::
          (if u.wu_bqbase <> None then
             [ ("wtop", "bqbase", Lit bqspan); ("bqbase", "pbase", Lit u.wu_pancilla) ]
           else List.concat_map (fun q -> [ ("wtop", q, Lit 1); (q, "pbase", Lit u.wu_pancilla) ]) bqs);
        Hashtbl.replace dispatch_units sl.ws_unit
          {
            uname = sl.ws_unit;
            uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bqs @ gqs;
            ubody =
              seq_all
                (Def (wk, Lit u.wu_rows, GPhys)
                :: (if !layered_windows then layered () else List.map (fun (c, _, _, _) -> c) rows));
            uprogram = false;
          }
      end)
    w.w_slots;
  let counts = Hashtbl.create 4 in
  Array.iter
    (fun sl ->
      Hashtbl.replace counts sl.ws_unit (1 + Option.value ~default:0 (Hashtbl.find_opt counts sl.ws_unit)))
    w.w_slots;
  Hashtbl.replace window_calls (e.unit_name, wname) (Hashtbl.fold (fun k v acc -> (k, v) :: acc) counts []);
  let band = fold (Add (Var (base_var w.w_group), w.w_off)) in
  let rr = fresh e "rv_r" in
  let lit_rounds = match fold rounds with Lit r -> r | _ -> 0 in
  let args (sl : window_slot) =
    [
      block_base e sl.ws_factor;
      fold (Add (band, Lit sl.ws_aoff));
      (if slot_major_windows (Array.length w.w_slots) rounds then
         let nrows = Array.length sl.ws_base + Array.length sl.ws_news in
         fold
           (Add
              (qframe e Syn, Add (s.Qec_ast.lo, Add (Lit (sl.ws_roff * lit_rounds), Mul (Var rr, Lit nrows)))))
       else fold (Add (qframe e Syn, Add (s.Qec_ast.lo, Add (Mul (Var rr, Lit w.w_rows), Lit sl.ws_roff)))));
      fold (Add (band, Lit w.w_anc));
    ]
    @ (if (Hashtbl.find window_units sl.ws_unit).wu_bqbase <> None then
         [ fold (Add (band, Lit (w.w_parts + sl.ws_bsites.(0)))) ]
       else Array.to_list (Array.map (fun b -> fold (Add (band, Lit (w.w_parts + b)))) sl.ws_bsites))
    @ Array.to_list sl.ws_masks
  in
  (* A run of consecutive slots of one round unit whose arguments advance by one literal step (a
     family `ALL v . LogicalAncilla[f(v)]`, f affine) is one loop over the run: a window of 1,456
     ports is one call line a round, not 1,456.  Its trips may run together (`family_binders`)
     when every argument that names qubits or outcomes advances by at least what one call covers
     there (a block, the part ancilla, the rows, every bridge site of the unit) and `wtop` does not move:
     disjoint trips, from literals. *)
  (* b - a when it is a literal: equal linear terms (Exact_forms.exact), the constants' difference *)
  let step a b =
    let ta, ca = Exact_forms.exact (fold a) and tb, cb = Exact_forms.exact (fold b) in
    if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None
  in
  (* the runs, in slot order: (first slot, its arguments, length, common step) *)
  let rec runs acc = function
    | [] -> List.rev acc
    | sl :: rest ->
        let a0 = args sl in
        let rec extend len prev ds = function
          | (sl' : window_slot) :: more when sl'.ws_unit = sl.ws_unit -> (
              let a' = args sl' in
              let d' = List.map2 step prev a' in
              if List.mem None d' then (len, ds)
              else match ds with Some d when d <> d' -> (len, ds) | _ -> extend (len + 1) a' (Some d') more)
          | _ -> (len, ds)
        in
        let len, ds = extend 1 a0 None rest in
        runs ((sl, a0, len, ds) :: acc) (List.filteri (fun i _ -> i >= len - 1) rest)
  in
  let emit (sl, a0, len, ds) =
    match ds with
    | Some ds when len >= 3 ->
        let d = List.map Option.get ds in
        let u = Hashtbl.find window_units sl.ws_unit in
        let v = fresh e "rv_slot" in
        (* a record a unit's gates are under is read, not written: no step is asked of it *)
        let cover =
          u.wu_n :: u.wu_pancilla :: u.wu_rows :: 0
          ::
          (match u.wu_bqbase with
          | Some off -> [ off.(Array.length off - 1) + 1 ]
          | None -> List.init u.wu_bridges (fun _ -> u.wu_bridges))
          @ List.map (fun _ -> 0) (Array.to_list sl.ws_masks)
        in
        if List.nth d 3 = 0 && List.for_all2 (fun d c -> c = 0 || abs d >= c) d cover then
          Hashtbl.replace family_binders v ();
        [
          For
            ( v,
              Lit 0,
              Lit len,
              Call (sl.ws_unit, List.map2 (fun a d -> fold (Add (a, Mul (Lit d, Var v)))) a0 d) );
        ]
    | Some ds ->
        (* two slots: the second at the first's arguments plus the step *)
        let d = List.map Option.get ds in
        List.init len (fun k -> Call (sl.ws_unit, List.map2 (fun a d -> fold (Add (a, Lit (k * d)))) a0 d))
    | None -> [ Call (sl.ws_unit, a0) ]
  in
  For (rr, Lit 0, rounds, seq_all (List.concat_map emit (runs [] (Array.to_list w.w_slots))))

(* SYSC_WINDOW_CENSUS=1 (diagnostic): a window phase's emitted size (statements, frame sites, parities,
   loops, calls) and, after a full major GC, the live heap *)
let window_census = Sys.getenv_opt "SYSC_WINDOW_CENSUS" = Some "1"

let census_of (p : prog) : int * int * int * int * int =
  let ops = ref 0 and sites = ref 0 and par = ref 0 and loops = ref 0 and calls = ref 0 in
  let stack = Stack.create () in
  Stack.push p stack;
  while not (Stack.is_empty stack) do
    match Stack.pop stack with
    | Skip | Def _ | IDef _ -> ()
    | Op o -> (
        incr ops;
        match o with Frame (_, l) -> sites := !sites + List.length l | Parity _ -> incr par | _ -> ())
    | Seq (a, b) ->
        Stack.push a stack;
        Stack.push b stack
    | For (_, _, _, b) ->
        incr loops;
        Stack.push b stack
    | Guard (_, b) | GuardNot (_, b) -> Stack.push b stack
    | Call _ -> incr calls
    | Cases (_, arms) -> List.iter (fun (_, b) -> Stack.push b stack) arms
  done;
  (!ops, !sites, !par, !loops, !calls)

let census (what : string) (p : prog) : prog =
  if window_census then begin
    let ops, sites, par, loops, calls = census_of p in
    Gc.full_major ();
    let live = (Gc.stat ()).Gc.live_words * (Sys.word_size / 8) / 1048576 in
    Printf.eprintf "[window] %s: %d ops, %d frame sites, %d parities, %d loops, %d calls; live heap %d MB\n%!"
      what ops sites par loops calls live
  end;
  p

(* the extracted window whose syndrome band this is *)
let window_of_syndrome (e : env) (b : Qec_ast.band) : (string * window) option =
  Hashtbl.fold
    (fun (u, n) w acc ->
      match (acc, w.w_syn) with
      | None, Some (_, s)
        when u = e.unit_name && lit_eq s.Qec_ast.lo b.Qec_ast.lo && lit_eq s.Qec_ast.hi b.Qec_ast.hi ->
          Some (n, w)
      | _ -> acc)
    windows None

(* the bits named an odd number of times, ascending (a row named twice cancels): one sort, not a count per bit
   (a window's product reads thousands of LP24 rows) *)
let odd_bits (bits : int list) : int list =
  let rec go acc = function
    | [] -> List.rev acc
    | x :: rest ->
        let rec skip n = function y :: r when y = x -> skip (n + 1) r | r -> (n, r) in
        let n, r = skip 1 rest in
        go (if n mod 2 = 1 then x :: acc else acc) r
  in
  go [] (List.sort compare bits)

let mask_tables = ref 0

(* a listing table per content: a window's products of one shape read rows in one pattern *)
let table_by_content : (string, string) Hashtbl.t = Hashtbl.create 64

let content_table (prefix : string) (values : int array) : string =
  let content = prefix ^ ":" ^ String.concat "," (Array.to_list (Array.map string_of_int values)) in
  match Hashtbl.find_opt table_by_content content with
  | Some name -> name
  | None ->
      incr mask_tables;
      let name = Printf.sprintf "%s%d" prefix !mask_tables in
      Sys_ast.register_table name values;
      Hashtbl.replace table_by_content content name;
      name

(* The XOR of the bits at the given offsets of one register band, into `dst`.  A parity's band list is a
   conjunction of the bands' parities (Qec_ast.ParityRec), so a set of scattered bits is never a list of one-bit
   bands: a run is one band; a set dense in its hull a masked parity over the hull, the 0/1 mask a listing table
   (design 3.5, "use the masked form"); a sparse set (a product reading rows of two distant slots, a frame row reading
   the ancilla of every port) a parity over its offsets, read from a table, so no table spans the hull. *)
(* [sparse]: never the masked form (a slot-major window's outcome, whose bits lie a slot's band apart: its hull
   would be read in one frame update) *)
let parity_of_bits ?(sparse = false) (e : env) ~(at : idx -> idx -> band) (bits : int list) (dst : band) :
    prog =
  match odd_bits bits with
  | [] -> refuse "%s: a window parity reads no bit" e.unit_name
  | lo :: _ as bits ->
      let hi = List.fold_left max lo bits in
      let n = hi - lo + 1 and m = List.length bits in
      if n = m then Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ at (Lit lo) (Lit n) ], dst, Lit n))
      else if n <= (4 * m) + 64 && not sparse then begin
        let mask = Array.make n 0 in
        List.iter (fun k -> mask.(k - lo) <- 1) bits;
        let name = content_table "surgeryMask" mask in
        let v = fresh e "rv_parity" in
        Op (Parity (v, Lit n, Arr (name, Var v), [ at (fold (Add (Lit lo, Var v))) (Lit 1) ], dst, Lit n))
      end
      else begin
        let name = content_table "surgeryOffs" (Array.of_list (List.map (fun k -> k - lo) bits)) in
        let v = fresh e "rv_parity" in
        Op (Parity (v, Lit m, Lit 1, [ at (fold (Add (Lit lo, Arr (name, Var v)))) (Lit 1) ], dst, Lit m))
      end

(* A window frame row's frames: under a guard on the row's record, one call per logical of the unconditional
   logical-frame helper (frame_helper with no reads), whose alternatives hold the code's logical rows once per code
   and letter.  Written site by site, one LP24 window's rows are 4.7M frame sites. *)
let window_frame_calls (e : env) (cond : band) (tgt : Qec_ast.ltarget) : prog =
  Guard
    ( [ cond ],
      seq_all
        (List.map
           (fun (f : Qec_ast.lfactor) ->
             check_family e f;
             let port = is_port f in
             let code = factor_code e f in
             let name = frame_name ?tag:(code_tag code) f.Qec_ast.lkind ~port [] in
             need_helper (lazy (frame_helper code f.Qec_ast.lkind ~port [])) name;
             Call (name, [ fold f.Qec_ast.logical; block_base e f ]))
           tgt) )

(* The rows a product's outcome reads, multiplied: the declared product on the bound blocks, sign
   included, with no ancilla or bridge support.  Re-derived from the rows this lowering emits and the
   statement's targets (the certificate checks the part's algebra; this checks the lowering's indices). *)
(* a logical's row product on its code, per (code, letter, logical): a window's products name the same few *)
let logical_products : (string * Qppm_ast.pkind * int, Surgery_algebra.ps) Hashtbl.t = Hashtbl.create 64

(* [slot_of_block]: the window's slot of each bound block, built once per window (window_slot_of_block) *)
let window_slot_of_block (w : window) : (string * string, int) Hashtbl.t =
  let t = Hashtbl.create (2 * Array.length w.w_slots) in
  Array.iteri
    (fun i (x : window_slot) ->
      Hashtbl.replace t (x.ws_factor.Qec_ast.lfam, pp (fold x.ws_factor.Qec_ast.patch)) i)
    w.w_slots;
  t

let check_window_product (e : env) (wname : string) (w : window)
    (slot_of_block : (string * string, int) Hashtbl.t) (j : int) (target : Qec_ast.ltarget) (bits : int list)
    =
  (* Pauli strings kept sparse (qubit key -> (x, z), phase i^e), multiplied site by site as
     Surgery_algebra.add_letter does: the cost is the rows read, not the window's qubits.  A key is an int: data
     qubit q of slot sl is sl * 2^32 + q, part ancilla a is 2^60 + a, bridge site b is 2^61 + b. *)
  let product () : (int, bool * bool) Hashtbl.t * int ref = (Hashtbl.create 64, ref 0) in
  let data_key sl q = (sl lsl 32) lor q and support = 1 lsl 60 in
  let mul_site (tbl, e4) key (l : Code.pauli) =
    let x, z = Option.value ~default:(false, false) (Hashtbl.find_opt tbl key) in
    let x', z', de =
      match l with
      | Code.PX -> (not x, z, if z then 2 else 0)
      | Code.PZ -> (x, not z, 0)
      | Code.PY -> (not x, not z, 1 + if z then 2 else 0)
    in
    e4 := (!e4 + de) land 3;
    if x' || z' then Hashtbl.replace tbl key (x', z') else Hashtbl.remove tbl key
  in
  let got = product () in
  let nslots = Array.length w.w_slots in
  let slot_of_row k =
    let lo = ref 0 and hi = ref (nslots - 1) in
    while !lo < !hi do
      let mid = (!lo + !hi + 1) / 2 in
      if w.w_slots.(mid).ws_roff <= k then lo := mid else hi := mid - 1
    done;
    !lo
  in
  List.iter
    (fun k ->
      if k < 0 || k >= w.w_rows then
        refuse "%s: window `%s`: product %d reads row %d of a round of %d rows (a lowering index error)"
          e.unit_name wname j k w.w_rows;
      let sl = slot_of_row k in
      let x = w.w_slots.(sl) in
      let h = slot_row x (k - x.ws_roff) in
      let key i =
        if i < x.ws_n then data_key sl i
        else if i < x.ws_n + x.ws_part.Qec_ast.pancilla then support lor (x.ws_aoff + i - x.ws_n)
        else 2 * support lor x.ws_bsites.(i - x.ws_n - x.ws_part.Qec_ast.pancilla)
      in
      List.iter (fun (i, l) -> mul_site got (key i) l) h.Code.sites;
      if h.Code.negative then snd got := (!(snd got) + 2) land 3)
    bits;
  let want = product () in
  List.iter
    (fun (f : Qec_ast.lfactor) ->
      let sl =
        match Hashtbl.find_opt slot_of_block (f.Qec_ast.lfam, pp (fold f.Qec_ast.patch)) with
        | Some i -> i
        | None -> refuse "%s: window `%s`: product %d names a block no slot binds" e.unit_name wname j
      in
      let l =
        match fold f.Qec_ast.logical with
        | Lit l -> l
        | _ -> refuse "%s: window `%s`: a symbolic logical index" e.unit_name wname
      in
      let x = w.w_slots.(sl) in
      let code = factor_code e x.ws_factor in
      let one =
        match Hashtbl.find_opt logical_products (code.Code.name, f.Qec_ast.lkind, l) with
        | Some o -> o
        | None ->
            let o = Surgery_algebra.product_of_rows x.ws_n code [ (f.Qec_ast.lkind, l) ] in
            Hashtbl.replace logical_products (code.Code.name, f.Qec_ast.lkind, l) o;
            o
      in
      (* want := want * one: the phase of `one`, then its letters site by site (X before Z at a
         qubit: i^e X^x Z^z) *)
      snd want := (!(snd want) + one.Surgery_algebra.e) land 3;
      for q = 0 to x.ws_n - 1 do
        let gx = Surgery_algebra.get one.Surgery_algebra.x q
        and gz = Surgery_algebra.get one.Surgery_algebra.z q in
        if gx || gz then begin
          let key = data_key sl q in
          if gx then mul_site want key Code.PX;
          if gz then mul_site want key Code.PZ
        end
      done)
    target;
  Hashtbl.iter
    (fun key _ ->
      if key >= support then
        refuse
          "%s: window `%s`: the rows product %d reads leave ancilla or bridge support (a lowering index \
           error)"
          e.unit_name wname j)
    (fst got);
  let same =
    !(snd got) = !(snd want)
    && Hashtbl.length (fst got) = Hashtbl.length (fst want)
    && Hashtbl.fold (fun k v ok -> ok && Hashtbl.find_opt (fst want) k = Some v) (fst got) true
  in
  if not same then
    refuse
      "%s: window `%s`: the rows product %d reads do not multiply to its declared product (a lowering index \
       error)"
      e.unit_name wname j

let decode_window ?(joint_split = false) (e : env) (rounds : idx) (wname : string) (w : window) : prog =
  if w.w_graph <> None && not joint_split then
    refuse "%s: graph window `%s` requires adjacent syndrome decode, outcome decode and split" e.unit_name
      wname;
  let r, s = Option.get w.w_syn in
  if not (lit_eq r rounds) then
    refuse "%s: window `%s` is decoded over %s rounds, extracted over %s" e.unit_name wname (pp rounds) (pp r);
  if w.w_decoded then refuse "%s: window `%s` decoded twice" e.unit_name wname;
  w.w_decoded <- true;
  let last = fold (Mul (Sub (r, Lit 1), Lit w.w_rows)) in
  let slot_major = slot_major_windows (Array.length w.w_slots) r in
  let rl = match fold r with Lit n -> n | _ -> 0 in
  let slot_rows (x : window_slot) = Array.length x.ws_base + Array.length x.ws_news in
  let slot_of_block = window_slot_of_block w in
  let targets = Array.of_list w.w_targets in
  let outcome (j, l) =
    let bits =
      List.concat_map
        (fun (sl, g) ->
          if sl < 0 || sl >= Array.length w.w_slots then
            refuse "%s: window `%s`: product %d names slot %d" e.unit_name wname j sl;
          let x = w.w_slots.(sl) in
          match
            List.find_map
              (function Qec_ast.PrGives (g', neg, _, ns, bs) when g' = g -> Some (neg, ns, bs) | _ -> None)
              x.ws_part.Qec_ast.prows
          with
          | None ->
              refuse "%s: window `%s`: product %d names gives[%d] of part `%s`, which has none" e.unit_name
                wname j g x.ws_part.Qec_ast.pname
          | Some (true, _, _) ->
              refuse
                "%s: window `%s`: product %d uses a signed gives row; a constant flip of a record has no \
                 .sysprog form yet"
                e.unit_name wname j
          | Some (false, ns, bs) ->
              List.map (fun b -> x.ws_roff + b) bs @ List.map (fun i -> x.ws_roff + x.ws_checks + i) ns)
        l
    in
    (* a row named twice cancels *)
    let bits = odd_bits bits in
    if bits = [] then refuse "%s: window `%s`: product %d reads no row" e.unit_name wname j;
    if j < 0 || j >= Array.length targets then
      refuse "%s: window `%s`: product %d has no target" e.unit_name wname j;
    check_window_product e wname w slot_of_block j targets.(j) bits;
    if not slot_major then
      parity_of_bits e
        ~at:(fun k len -> BQ (Syn, fold (Add (s.Qec_ast.lo, Add (last, k))), len))
        bits
        (BQ (Rec, fold (Add (w.w_out.Qec_ast.lo, Lit j)), Lit 1))
    else
      (* row k of the last round, in the slot-major band: its slot's start, the slot's earlier rounds, its
         index in the slot *)
      let at_last k =
        let x =
          List.find
            (fun (x : window_slot) -> x.ws_roff <= k && k < x.ws_roff + slot_rows x)
            (Array.to_list w.w_slots)
        in
        (x.ws_roff * rl) + ((rl - 1) * slot_rows x) + (k - x.ws_roff)
      in
      parity_of_bits ~sparse:true e
        ~at:(fun k len -> BQ (Syn, fold (Add (s.Qec_ast.lo, k)), len))
        (List.map at_last bits)
        (BQ (Rec, fold (Add (w.w_out.Qec_ast.lo, Lit j)), Lit 1))
  in
  let products =
    List.filter_map (function Qec_ast.SrProduct (j, l) -> Some (j, l) | _ -> None) w.w_sys.Qec_ast.srows
  in
  let decodes =
    if joint_split then []
    else if not slot_major then [ Op (Decode (rounds, [ BQ (Syn, s.Qec_ast.lo, width_of s) ], None)) ]
    else
      Array.to_list
        (Array.map
           (fun (x : window_slot) ->
             Op
               (Decode
                  ( rounds,
                    [ BQ (Syn, fold (Add (s.Qec_ast.lo, Lit (x.ws_roff * rl))), Lit (rl * slot_rows x)) ],
                    None )))
           w.w_slots)
  in
  seq_all (decodes @ List.map outcome products)

let split_window ?graph_outcome (e : env) (wname : string) (b : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn = None then refuse "%s: window `%s` is split before its extraction" e.unit_name wname;
  if not w.w_decoded then
    refuse "%s: window `%s`: its syndrome band is not decoded before its split" e.unit_name wname;
  Hashtbl.remove windows (e.unit_name, wname);
  require_width "surgery readout band" b (Lit w.w_anc);
  let bit k = BQ (Rec, fold (Add (b.Qec_ast.lo, Lit k)), Lit 1) in
  let at k len = BQ (Rec, fold (Add (b.Qec_ast.lo, k)), len) in
  (* every ancilla qubit of the band, in order: one loop (a window of 1,456 ports reads 275k qubits) *)
  let reads =
    if w.w_anc <= 2 then
      List.init w.w_anc (fun k -> Op (Meas (Sys_ast.BZ, QG (w.w_group, fold (Add (w.w_off, Lit k))), bit k)))
    else
      let v = fresh e "rv_read" in
      [
        For
          ( v,
            Lit 0,
            Lit w.w_anc,
            Op
              (Meas
                 ( Sys_ast.BZ,
                   QG (w.w_group, fold (Add (w.w_off, Var v))),
                   BQ (Rec, fold (Add (b.Qec_ast.lo, Var v)), Lit 1) )) );
      ]
  in
  let decode = Op (Decode (Lit 1, [ BQ (Rec, b.Qec_ast.lo, Lit w.w_anc) ], None)) in
  (* Graph recovery restores the parent code and the complete target-centralizer state.
     It replaces, rather than follows, the declared logical `by` corrections.  Each edge's
     physical Pauli is conditioned on its own decoded Z readout; no guessed decoder value. *)
  match w.w_graph with
  | Some g ->
      let x = w.w_slots.(0) in
      let rounds, syndrome = Option.get w.w_syn in
      let outcomes =
        match graph_outcome with
        | Some p -> p
        | None -> refuse "%s: graph window `%s` has no adjacent joint-decode bundle" e.unit_name wname
      in
      (* The adjacent source decode/decode/split bundle observes no outcome between its
         statements.  One joint decoder consumes the history and edge readouts, then the
         logical parity and its decode become visible before physical recovery. *)
      let joint_decode =
        Op
          (Decode
             ( rounds,
               [ BQ (Syn, syndrome.Qec_ast.lo, width_of syndrome); BQ (Rec, b.Qec_ast.lo, Lit w.w_anc) ],
               None ))
      in
      let recovery =
        Array.to_list
          (Array.mapi
             (fun edge (row : Code.oper) ->
               let sites =
                 List.map (fun (q, p) -> (block_qubit e x.ws_factor q, paxis_of p)) row.Code.sites
               in
               if sites = [] then Skip else Op (Frame ([ bit (x.ws_aoff + edge) ], sites)))
             g.Qec_surgery_certificate.gd_recovery)
      in
      seq_all (reads @ [ joint_decode; outcomes ] @ recovery)
  | None ->
      (* one frame row: the parity of its readout bits, then its logical rows' frame on that record *)
      let frame_row (factors : Qec_ast.lfactor list) (bits : int list) =
        let bits = odd_bits bits in
        if bits = [] || factors = [] then Skip
        else
          let r = fresh e "sby" in
          seq_all
            [
              IDef (r, Lit 1, Rec);
              parity_of_bits e ~at bits (BI (r, Lit 0, Lit 1));
              window_frame_calls e (BI (r, Lit 0, Lit 1)) factors;
            ]
      in
      let logical (x : window_slot) (l, i) = { x.ws_factor with Qec_ast.logical = Lit i; lkind = l } in
      let by_rows (x : window_slot) =
        List.filter_map
          (function Qec_ast.PrBy (ops, ks) -> Some (ops, ks) | _ -> None)
          x.ws_part.Qec_ast.prows
      in
      (* b - a when it is a literal: equal linear terms (Exact_forms.exact), the constants' difference *)
      let step a b =
        let ta, ca = Exact_forms.exact (fold a) and tb, cb = Exact_forms.exact (fold b) in
        if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None
      in
      (* A run of consecutive slots of one part, its block and part ancilla advancing by one literal step each: the
     part's frame rows as one loop over the run, the records in one band of the run's length (a window of 1,456
     port slots with 127 rows each would write 185k frame rows, each resolving its port block). *)
      let run_frames (x0 : window_slot) (len : int) (dp : int) (da : int) =
        List.concat_map
          (fun (ops, ks) ->
            let bits = odd_bits (List.map (fun k -> x0.ws_aoff + k) ks) in
            if bits = [] || ops = [] then []
            else begin
              let r = fresh e "sby" and v = fresh e "rv_slot" in
              let outer = e.loops in
              e.loops <- (v, Lit 0, Lit len) :: outer;
              let body =
                Fun.protect
                  ~finally:(fun () -> e.loops <- outer)
                  (fun () ->
                    let at' k len = at (fold (Add (k, Mul (Lit da, Var v)))) len in
                    let factors =
                      List.map
                        (fun (l, i) ->
                          {
                            x0.ws_factor with
                            Qec_ast.patch = fold (Add (x0.ws_factor.Qec_ast.patch, Mul (Lit dp, Var v)));
                            logical = Lit i;
                            lkind = l;
                          })
                        ops
                    in
                    seq_all
                      [
                        parity_of_bits e ~at:at' bits (BI (r, Var v, Lit 1));
                        window_frame_calls e (BI (r, Var v, Lit 1)) factors;
                      ])
              in
              [ IDef (r, Lit len, Rec); For (v, Lit 0, Lit len, body) ]
            end)
          (by_rows x0)
      in
      let slots = Array.to_list w.w_slots in
      let rec runs acc = function
        | [] -> List.rev acc
        | (x0 : window_slot) :: rest ->
            let same (x : window_slot) =
              x.ws_part.Qec_ast.pname = x0.ws_part.Qec_ast.pname
              && x.ws_factor.Qec_ast.lfam = x0.ws_factor.Qec_ast.lfam
            in
            let rec extend len (prev : window_slot) d = function
              | (x : window_slot) :: more when same x -> (
                  match
                    (step prev.ws_factor.Qec_ast.patch x.ws_factor.Qec_ast.patch, x.ws_aoff - prev.ws_aoff)
                  with
                  | Some dp, da when match d with Some d -> d = (dp, da) | None -> true ->
                      extend (len + 1) x (Some (dp, da)) more
                  | _ -> (len, d))
              | _ -> (len, d)
            in
            let len, d = extend 1 x0 None rest in
            let frames =
              match d with
              | Some (dp, da) when len >= 3 -> run_frames x0 len dp da
              | _ ->
                  List.concat_map
                    (fun x ->
                      List.map
                        (fun (ops, ks) ->
                          frame_row (List.map (logical x) ops) (List.map (fun k -> x.ws_aoff + k) ks))
                        (by_rows x))
                    (List.filteri (fun i _ -> i < len) (x0 :: rest))
            in
            runs (List.rev_append frames acc) (List.filteri (fun i _ -> i >= len - 1) rest)
      in
      let slot_frames = Sysc_ir.timed_hook ("window split slots " ^ wname) (fun () -> runs [] slots) in
      let slot sl =
        if sl < 0 || sl >= Array.length w.w_slots then
          refuse "%s: window `%s`: a frame row names slot %d" e.unit_name wname sl
        else w.w_slots.(sl)
      in
      let system_frames =
        Sysc_ir.timed_hook ("window split system " ^ wname) (fun () ->
            List.filter_map
              (function
                | Qec_ast.SrBy (ops, ks) ->
                    Some
                      (frame_row
                         (List.map (fun (sl, l, i) -> logical (slot sl) (l, i)) ops)
                         (List.map
                            (function
                              | Qec_ast.SbAnc (sl, k) -> (slot sl).ws_aoff + k
                              | Qec_ast.SbBridge bb -> w.w_parts + bb)
                            ks))
                | _ -> None)
              w.w_sys.Qec_ast.srows)
      in
      seq_all (reads @ [ decode ] @ slot_frames @ system_frames)

let reset () =
  file_surgery := [];
  layered_windows := false;
  Hashtbl.reset windows;
  window_certs := [];
  Hashtbl.reset window_unit_guards;
  Hashtbl.reset window_units;
  Hashtbl.reset window_calls;
  Hashtbl.reset deformed_checks;
  mask_tables := 0;
  Hashtbl.reset table_by_content;
  Hashtbl.reset extractor_unit_records;
  Hashtbl.reset logical_products
