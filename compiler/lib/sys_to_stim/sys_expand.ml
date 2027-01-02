(* Unrolling of a `.sysprog` gadget or program body into concrete timed operations
   (docs/design/STIM_LER_EXPORT.md, section 2).

   Times follow the listing's semantics, as the VMs read them: a loop trip adds `(i - lo) * period` to
   the time offset, a callee's times are relative to its call's start, and a callee sees the witness
   and its own formals only. Physical qubits become slots: a data qubit keeps its slot, an ancilla
   takes a free slot at its `request_ancilla` and returns it at its `release_ancilla`, so the number
   of slots is the peak number of live qubits, not the number of names. Slots are given in time
   order, after the unrolling: a round that requests its check ancillas together and releases them
   one by one holds them together, whatever its program order. Record cells are numbered in order
   of first appearance.

   Supported: one- and two-qubit gates, measurements, routes, requests and releases, record parities
   that are linear (one band per term), `case` on a parameter, and guards of Pauli gates on one record
   band. A Pauli frame update is kept as an event (its Paulis and the records it reads): it changes no
   state, and a consumer applies it to the measurements it reinterprets. Decodes are kept as events
   without quantum effect.

   Every event carries its site: the operation's place in the listing (the gadget it is written in
   and its position there) and the first argument of the call it runs in (the block of a round). Two
   events with one site are the same instruction on the same block, as a repeated check is.
   Refused by name: magic-state requests, abstract rotations (`ppm_rotate`), abstract maintenance
   (`idle_extract`), guards over several bands or with non-Pauli bodies.

   Entry points: [expand] (a body under an environment), [expand_call] (one call of a gadget). *)

open Gexpr
module A = Sys_ast

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

type event =
  | Gate1 of string * int (* gate name, slot *)
  | Gate2 of string * int * int (* control, target *)
  | Measure of A.basis * int * int * (string * int) (* basis, slot, record cell, the qubit's name *)
  | Reset of int (* request_ancilla: the slot is prepared in |0> *)
  | Route of int list (* the slots a route names *)
  | Release of int
  | Parity of int * int list (* target cell, source cells (each counted once mod 2) *)
  | Guarded of A.paxis * int * int list * bool (* Pauli, slot, record cells, negated *)
  | Classical of string (* a decode: time, no quantum effect *)
  | Frame of (A.paxis * int) list * int list (* Paulis on slots, applied when the records' parity is 1 *)
  | Inject of int * (int * Code.pauli) list
(* harness only: observable k's logical, flipped by a
                                                  hidden random bit in the noiseless simulation *)

(* the qubits an event acts on *)
let operands = function
  | Gate1 (_, q) | Measure (_, q, _, _) | Reset q | Release q | Guarded (_, q, _, _) -> [ q ]
  | Gate2 (_, a, b) -> [ a; b ]
  | Route qs -> qs
  | Parity _ | Classical _ | Inject _ | Frame _ -> []

let pauli_name = function A.PaX -> "X" | A.PaY -> "Y" | A.PaZ -> "Z"

type op = { ev : event; start : int; dur : int; seq : int; site : string }

type result = {
  ops : op list; (* in program order *)
  slots : int;
  gate_names : (int, (string * int) * (string * int)) Hashtbl.t;
      (* a two-qubit gate's op -> the physical names of its operands then (a slot is reused after a release) *)
  slot_names : (int, (string * int) list) Hashtbl.t; (* slot -> the physical names it held, first first *)
  cells : (string * int, int) Hashtbl.t; (* (register, index) -> cell *)
}

type ctx = {
  file : A.sys_file;
  latency : string -> int; (* a machine latency in ns *)
  globals : (string, int) Hashtbl.t; (* witness, parameters and table entries `nm[k]` *)
  mutable seq : int;
  mutable out : op list;
  names : (string * int, int) Hashtbl.t; (* live physical name -> its instance *)
  mutable next_inst : int; (* events name instances; [finish] gives slots *)
  mutable here : string; (* the site of the operation being expanded *)
  inst_name : (int, string * int) Hashtbl.t;
  cells : (string * int, int) Hashtbl.t;
  mutable round_calls : round_call list; (* the calls of round helpers and window units, latest first *)
}

(* A call of a round helper (formals dbase, abase, cbase) or a window unit (a merge's round unit, with a
   `wtop` formal): what the harness's background maintenance reads to find a block's idle time *)
and round_call = {
  rc_name : string;
  rc_args : int list;
  rc_window : bool;
  rc_lo : int;
  rc_hi : int;
  rc_insts : int list;
}

let eval (ctx : ctx) (env : (string * int) list) (e : idx) : int =
  try
    idx_eval
      (fun v ->
        match List.assoc_opt v env with
        | Some x -> x
        | None -> (
            match Hashtbl.find_opt ctx.globals v with
            | Some x -> x
            | None -> unsupported "unbound name `%s` (bind it with the witness or the harness)" v))
      e
  with Failure m -> unsupported "index evaluation failed: %s" m

let reg_name = function A.RData -> "data" | A.RAnc | A.RAncPatch -> "ancilla" | A.RSyn -> "syndrome"

let creg_name = function
  | A.CSyn -> "syndrome"
  | A.CRec -> "c"
  | A.CSrc r -> "source " ^ Qppm_ast.creg_pretty r

let new_slot ctx name =
  let s = ctx.next_inst in
  ctx.next_inst <- s + 1;
  Hashtbl.replace ctx.names name s;
  Hashtbl.replace ctx.inst_name s name;
  s

let slot ctx name =
  match Hashtbl.find_opt ctx.names name with
  | Some s -> s
  | None -> new_slot ctx name (* a borrowed qubit: data, or an ancilla the caller holds *)

let cell ctx key =
  match Hashtbl.find_opt ctx.cells key with
  | Some c -> c
  | None ->
      let c = Hashtbl.length ctx.cells in
      Hashtbl.replace ctx.cells key c;
      c

let site_names ctx env (s : A.site) : (string * int) list =
  let r = reg_name s.sreg and lo = eval ctx env s.sidx in
  match s.shi with
  | None -> [ (r, lo) ]
  | Some h ->
      let hi = eval ctx env h in
      List.init (max 0 (hi - lo + 1)) (fun i -> (r, lo + i))

let band_cells ctx env (b : A.rec_band) : int list =
  let base = eval ctx env b.rbase and len = eval ctx env b.rlen in
  List.init (max 0 len) (fun i -> cell ctx (creg_name b.rreg, base + i))

let emit ctx ev start dur =
  ctx.out <- { ev; start; dur; seq = ctx.seq; site = ctx.here } :: ctx.out;
  ctx.seq <- ctx.seq + 1

(* Cells xored with multiplicity: a cell named twice cancels. *)
let duration ctx = function
  | A.Gate1q _ -> ctx.latency "gate1q_ns"
  | A.Gate2q _ -> ctx.latency "gate2q_ns"
  | A.Measure _ -> ctx.latency "measure_ns"
  | A.RequestAncilla _ -> ctx.latency "reset_ns"
  | A.Route -> ctx.latency "route_latency_ns"
  | A.DecodeSyndrome _ | A.DecodeSyndromeInput _ | A.DecodeSyndromeStreamed _ ->
      ctx.latency "decoder_latency_ns"
  | A.PauliFrameUpdate -> ctx.latency "pauli_frame_update_ns"
  | _ -> 0

let rec op ctx env offset ?guard (o : A.op) =
  let start = offset + eval ctx env o.at in
  let dur = duration ctx o.kind in
  let names () = List.concat_map (site_names ctx env) o.sites in
  match (guard, o.kind) with
  | Some (cells, neg), A.Gate1q (("X" | "Y" | "Z") as g) ->
      let p = match g with "X" -> A.PaX | "Y" -> A.PaY | _ -> A.PaZ in
      List.iter (fun n -> emit ctx (Guarded (p, slot ctx n, cells, neg)) start dur) (names ())
  | Some (cells, neg), A.PauliFrameUpdate ->
      (* applied when the guard holds: linear only when the update reads nothing itself *)
      if o.reads @ o.writes <> [] then unsupported "a guarded frame update that also reads records";
      if neg then unsupported "a frame update under a negated guard";
      let paulis =
        List.concat_map
          (fun (s : A.site) ->
            let p =
              match s.spauli with Some p -> p | None -> unsupported "a frame update operand without a Pauli"
            in
            List.map (fun n -> (p, slot ctx n)) (site_names ctx env s))
          o.sites
      in
      emit ctx (Frame (paulis, cells)) start dur
  | Some _, (A.DecodeSyndrome _ | A.DecodeSyndromeInput _ | A.DecodeSyndromeStreamed _) ->
      emit ctx (Classical (A.opkind_pretty o.kind)) start dur
  | Some _, k ->
      unsupported "a guard over `%s`: only Pauli gates and frame updates can be guarded here"
        (A.opkind_pretty k)
  | None, A.Gate1q g -> List.iter (fun n -> emit ctx (Gate1 (g, slot ctx n)) start dur) (names ())
  | None, A.Gate2q g -> (
      match names () with
      | [ a; b ] -> emit ctx (Gate2 (g, slot ctx a, slot ctx b)) start dur
      | ns -> unsupported "%s on %d qubits" g (List.length ns))
  | None, A.Measure b ->
      let ns = names () and cs = List.concat_map (band_cells ctx env) o.writes in
      if List.length ns <> List.length cs then
        unsupported "a measurement of %d qubits writes %d record bits" (List.length ns) (List.length cs);
      List.iter2 (fun n c -> emit ctx (Measure (b, slot ctx n, c, n)) start dur) ns cs
  | None, A.RequestAncilla _ ->
      List.iter
        (fun n ->
          if Hashtbl.mem ctx.names n then unsupported "%s[%d] is requested while live" (fst n) (snd n);
          emit ctx (Reset (new_slot ctx n)) start dur)
        (names ())
  | None, A.ReleaseAncilla _ ->
      List.iter
        (fun n ->
          match Hashtbl.find_opt ctx.names n with
          | Some s ->
              emit ctx (Release s) start 0;
              Hashtbl.remove ctx.names n
          | None -> unsupported "%s[%d] is released but not live" (fst n) (snd n))
        (names ())
  | None, A.Route -> emit ctx (Route (List.map (slot ctx) (names ()))) start dur
  | None, A.ParityRecord (v, n, m, bands, _) -> (
      let count = eval ctx env n in
      let sources =
        List.concat
          (List.init count (fun w ->
               let env' = (v, w) :: env in
               if eval ctx env' m land 1 = 0 then []
               else
                 match bands with
                 | [ b ] -> band_cells ctx env' b
                 | _ -> unsupported "a record parity over a conjunction of bands is not linear"))
      in
      match List.concat_map (band_cells ctx env) o.writes with
      | [ target ] -> emit ctx (Parity (target, Parity_sets.odd sources)) start dur
      | cs -> unsupported "a record parity writes %d bits" (List.length cs))
  | None, A.PauliFrameUpdate ->
      let paulis =
        List.concat_map
          (fun (s : A.site) ->
            let p =
              match s.spauli with Some p -> p | None -> unsupported "a frame update operand without a Pauli"
            in
            List.map (fun n -> (p, slot ctx n)) (site_names ctx env s))
          o.sites
      in
      let cells = Parity_sets.odd (List.concat_map (band_cells ctx env) (o.reads @ o.writes)) in
      emit ctx (Frame (paulis, cells)) start dur
  | None, (A.DecodeSyndrome _ | A.DecodeSyndromeInput _ | A.DecodeSyndromeStreamed _) ->
      emit ctx (Classical (A.opkind_pretty o.kind)) start dur
  | None, (A.RequestMagic _ | A.PpmRotate _ | A.IdleExtract _ | A.PauliFrameTable | A.Premise _) ->
      unsupported "`%s` is abstract at this layer and has no physical circuit to simulate"
        (A.opkind_pretty o.kind)

(* [path]: the place of [p] in the gadget being expanded, `.i` per item of a sequence, `f` per loop,
   `cK` per case arm and `g` per guard; [block]: the first argument of the call being expanded *)
and body ctx env offset ?guard ?(path = "") ?(block = "") (p : A.prog) =
  let rec items = function A.Seq (a, b) -> items a @ items b | A.Skip -> [] | q -> [ q ] in
  match p with
  | A.Skip -> ()
  | A.Op o ->
      ctx.here <- path ^ "@" ^ block;
      op ctx env offset ?guard o
  | A.Seq _ ->
      List.iteri
        (fun i q -> body ctx env offset ?guard ~path:(path ^ "." ^ string_of_int i) ~block q)
        (items p)
  | A.ForRange (v, lo, hi, per, b) ->
      let lo = eval ctx env lo and hi = eval ctx env hi in
      for i = lo to hi - 1 do
        let env' = (v, i) :: env in
        body ctx env' (offset + ((i - lo) * eval ctx env' per)) ?guard ~path:(path ^ "f") ~block b
      done
  | A.Case (sel, arms) -> (
      let k = eval ctx env sel in
      match List.assoc_opt k arms with
      | Some b -> body ctx env offset ?guard ~path:(path ^ "c" ^ string_of_int k) ~block b
      | None -> ())
  | A.Guard (bands, b) | A.GuardNot (bands, b) ->
      if guard <> None then unsupported "nested guards";
      let cells =
        match bands with
        | [ band ] -> Parity_sets.odd (band_cells ctx env band)
        | _ -> unsupported "a guard over a conjunction of record bands is not a Pauli feedback"
      in
      let neg = match p with A.GuardNot _ -> true | _ -> false in
      body ctx env offset ~guard:(cells, neg) ~path:(path ^ "g") ~block b
  | A.Call (name, args, at) ->
      (* a guarded call carries its guard into the callee (frame updates and Pauli gates) *)
      call ?guard ctx (offset + eval ctx env at) name (List.map (eval ctx env) args)

and call ?guard ctx start name (args : int list) =
  match List.find_opt (fun (g : A.gadget) -> g.gname = name) ctx.file.gadgets with
  | None -> unsupported "no gadget named %s" name
  | Some g ->
      if List.length g.gformals <> List.length args then
        unsupported "%s takes %d arguments" name (List.length g.gformals);
      let block = match args with a :: _ -> string_of_int a | [] -> "" in
      let window = List.mem "wtop" g.gformals and helper = g.gformals = [ "dbase"; "abase"; "cbase" ] in
      let before = ctx.out in
      body ctx (List.combine g.gformals args) start ?guard ~path:(name ^ ":") ~block g.gbody;
      if window || helper then begin
        let rec since acc l =
          if l == before then acc else match l with o :: rest -> since (o :: acc) rest | [] -> acc
        in
        let ops = since [] ctx.out in
        let insts =
          List.sort_uniq compare
            (List.concat_map
               (fun (o : op) ->
                 match o.ev with
                 | Gate1 (_, a) | Measure (_, a, _, _) | Reset a | Release a | Guarded (_, a, _, _) -> [ a ]
                 | Gate2 (_, a, b) -> [ a; b ]
                 | Route l -> l
                 | _ -> [])
               ops)
        in
        let lo = List.fold_left (fun m (o : op) -> min m o.start) max_int ops
        and hi = List.fold_left (fun m (o : op) -> max m (o.start + o.dur)) min_int ops in
        if ops <> [] then
          ctx.round_calls <-
            { rc_name = name; rc_args = args; rc_window = window; rc_lo = lo; rc_hi = hi; rc_insts = insts }
            :: ctx.round_calls
      end

let make_ctx (file : A.sys_file) ~(machine : (string * string) list) ~(tables : (string * int array) list)
    ~(bindings : (string * int) list) : ctx =
  let latency k =
    match List.assoc_opt k machine with
    | Some v -> (
        match Noise_profile.latency_ns v with
        | Some x -> int_of_float (Float.round x)
        | None -> unsupported "machine field %s = %s is not a duration" k v)
    | None -> unsupported "the machine declares no %s" k
  in
  let globals = Hashtbl.create 64 in
  List.iter (fun (k, v) -> Hashtbl.replace globals k v) file.witness;
  List.iter (fun (k, v) -> Hashtbl.replace globals k v) bindings;
  List.iter
    (fun (nm, a) -> Array.iteri (fun i v -> Hashtbl.replace globals (Printf.sprintf "%s[%d]" nm i) v) a)
    tables;
  {
    file;
    latency;
    globals;
    seq = 0;
    out = [];
    names = Hashtbl.create 1024;
    next_inst = 0;
    here = "";
    inst_name = Hashtbl.create 1024;
    cells = Hashtbl.create 1024;
    round_calls = [];
  }

let map_slots f = function
  | Gate1 (g, s) -> Gate1 (g, f s)
  | Gate2 (g, a, b) -> Gate2 (g, f a, f b)
  | Measure (b, s, c, n) -> Measure (b, f s, c, n)
  | Reset s -> Reset (f s)
  | Route ss -> Route (List.map f ss)
  | Release s -> Release (f s)
  | Guarded (p, s, cs, neg) -> Guarded (p, f s, cs, neg)
  | Inject (k, l) -> Inject (k, List.map (fun (s, p) -> (f s, p)) l)
  | Frame (l, cs) -> Frame (List.map (fun (p, s) -> (p, f s)) l, cs)
  | (Parity _ | Classical _) as e -> e

(* Slots in time order: an instance takes a free slot at its first event and returns it at its
   release; events of one time keep program order. *)
let finish ctx =
  let ops = List.rev ctx.out in
  let timed = List.stable_sort (fun (a : op) (b : op) -> compare (a.start, a.seq) (b.start, b.seq)) ops in
  let slot_of = Hashtbl.create 1024
  and slot_names = Hashtbl.create 1024
  and gate_names = Hashtbl.create 4096 in
  let free = ref [] and next = ref 0 in
  let assign i =
    match Hashtbl.find_opt slot_of i with
    | Some s -> s
    | None ->
        let s =
          match !free with
          | s :: rest ->
              free := rest;
              s
          | [] ->
              let s = !next in
              incr next;
              s
        in
        Hashtbl.replace slot_of i s;
        Hashtbl.replace slot_names s
          (Hashtbl.find ctx.inst_name i :: Option.value ~default:[] (Hashtbl.find_opt slot_names s));
        s
  in
  let placed = Hashtbl.create 4096 in
  List.iter
    (fun (o : op) ->
      (match o.ev with
      | Gate2 (_, a, b) ->
          Hashtbl.replace gate_names o.seq (Hashtbl.find ctx.inst_name a, Hashtbl.find ctx.inst_name b)
      | _ -> ());
      let ev = map_slots assign o.ev in
      (match ev with Release s -> free := s :: !free | _ -> ());
      Hashtbl.replace placed o.seq ev)
    timed;
  {
    ops = List.map (fun (o : op) -> { o with ev = Hashtbl.find placed o.seq }) ops;
    slots = !next;
    gate_names;
    slot_names =
      Hashtbl.fold
        (fun k l acc ->
          Hashtbl.replace acc k (List.rev l);
          acc)
        slot_names (Hashtbl.create 1024);
    cells = ctx.cells;
  }

(* A harness around the program body: [prelude], the body under [bindings] from [offset] ns,
   [epilogue]. *)
let expand_program file ~machine ~tables ~bindings ~(offset : int) ~(prelude : ctx -> unit)
    ~(epilogue : ctx -> unit) : result =
  let ctx = make_ctx file ~machine ~tables ~bindings in
  prelude ctx;
  body ctx [] offset ~path:"program:" file.body;
  epilogue ctx;
  finish ctx

(* A harness: [prelude] runs first on the context (it may claim data slots and emit preparation),
   then each call [(start, args)] of gadget [name], then [epilogue]. *)
let expand_calls file ~machine ~tables ~bindings ~name ~(calls : (int * int list) list)
    ~(prelude : ctx -> unit) ~(epilogue : ctx -> unit) : result =
  let ctx = make_ctx file ~machine ~tables ~bindings in
  prelude ctx;
  List.iter (fun (start, args) -> call ctx start name args) calls;
  epilogue ctx;
  finish ctx
