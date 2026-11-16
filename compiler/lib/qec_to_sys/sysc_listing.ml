(* Listing-level checkers (docs/design/QEC_TO_SYS_PASSES.md §7, findings F16-F18).

   Every other checker of the staged compiler reads an intermediate program.  These read
   the final listing only, as the printer writes it (`Sys_ast.gadget_body_for_export`),
   together with the declared code and the machine, so a fault introduced by any pass after
   the one a stage checker follows is still seen.

   L1  templates.  The gate content of every compiler helper, in time order:
       - a round helper measures every declared check, each into its own syndrome bit; a
         phase's helper (`surfaceRound__<phase>`, or in a multi-code file
         `surfaceRound__<Code>[__<phase>]`) measures exactly that phase's checks of its own
         code (`Code.phase_checks`), check j of the phase into `syndrome[cbase + j]`;
       - alternative j of a representative helper is the controlled row (or the frame
         update) of the declared representative j.
       Along the way: every ancilla is used only between its request and its release and
       not after its measurement, no two operations hold one qubit at once, and every
       two-qubit gate starts after a completed route over both operands that no later
       route, request or release has invalidated (with `local-rounds`, a round helper's gate
       whose operands both lie in its own patch extraction needs none). *)

open Gexpr
module S = Sys_ast
module T = Sysc_stab
module M = Sysc_machine

exception Refusal of string
let refusal fmt = Printf.ksprintf (fun s -> raise (Refusal s)) fmt

(* `a - b` when it is one literal at every valuation. *)
let lit_diff (a : idx) (b : idx) : int option =
  let ta, ca = Sysc_lin.exact (fold a) and tb, cb = Sysc_lin.exact (fold b) in
  if List.sort compare ta = List.sort compare tb then Some (ca - cb) else None

(* A qubit is named as the listing prints it: the register's printed name and the index. *)
let reg_name (what : string) : S.reg -> string = function
  | S.RData -> "data"
  | S.RAnc | S.RAncPatch | S.RSurg -> "ancilla"
  | S.RPatch | S.RSyn -> refusal "%s: an operand in a register that holds no physical qubit" what

type qubit = { reg : string; index : idx; key : string }

(* the canonical key of an index, remembered by its structure: a helper names the same few
   thousand qubits in every one of its arms, and the key is a polynomial's printing *)
let key_memo : (idx, string) Hashtbl.t = Hashtbl.create 4096
let index_key (e : idx) : string =
  match Hashtbl.find_opt key_memo e with
  | Some k -> k
  | None ->
      let k = Sysc_lin.canon_key (fold e) in
      if Hashtbl.length key_memo > 200_000 then Hashtbl.reset key_memo;
      Hashtbl.replace key_memo e k; k

let qubit_of what (r : S.reg) (e : idx) : qubit =
  let reg = reg_name what r in
  { reg; index = e; key = reg ^ ":" ^ index_key e }

(* The qubits of an operand list; a range `[a:b]` must have a literal width. *)
let site_qubits what (ss : S.site list) : qubit list =
  List.concat_map (fun (s : S.site) -> match s.S.shi with
    | None -> [ qubit_of what s.S.sreg s.S.sidx ]
    | Some h -> (match lit_diff h s.S.sidx with
        | Some d when d >= 0 -> List.init (d + 1) (fun i -> qubit_of what s.S.sreg (fold (Add (s.S.sidx, Lit i))))
        | _ -> refusal "%s: an operand range of symbolic width" what)) ss

(* ---- straight-line bodies ---- *)

type event = { at : int; ord : int; op : S.op }

(* The operations of a body without calls, guards or dispatches, each at its literal start
   time; a loop of literal bounds and period runs trip i at its body's times plus i periods. *)
let flatten what (p : S.prog) : event list =
  let out = ref [] and ord = ref 0 in
  let rec go shift = function
    | S.Skip -> ()
    | S.Seq (a, b) -> go shift a; go shift b
    | S.Op o ->
        (match fold o.S.at with
         | Lit t -> out := { at = t + shift; ord = !ord; op = o } :: !out; incr ord
         | e -> refusal "%s: an operation starts at the symbolic time `%s`" what (pp e))
    | S.ForRange (v, lo, hi, per, b) ->
        if S.declared_step v per then refusal "%s: a loop with a declared step" what;
        (match fold lo, fold hi, fold per with
         | Lit lo, Lit hi, Lit per ->
             for i = lo to hi - 1 do
               go (shift + (i - lo) * per) (S.map_indices (fun e -> fold (subst_idx [ (v, Lit i) ] e)) b)
             done
         | _ -> refusal "%s: a loop of symbolic bounds or period" what)
    | S.Call (n, _, _) -> refusal "%s: a call of `%s` inside a helper body" what n
    | S.Guard _ | S.GuardNot _ -> refusal "%s: a guard inside a helper body" what
    | S.Case _ -> refusal "%s: a dispatch inside a straight-line body" what in
  go 0 p;
  List.stable_sort (fun a b -> compare (a.at, a.ord) (b.at, b.ord)) !out

let duration (m : M.t) what (o : S.op) : int = match o.S.kind with
  | S.Gate1q _ -> m.M.gate1q_ns
  | S.Gate2q _ -> m.M.gate2q_ns
  | S.Measure _ -> m.M.measure_ns
  | S.Route -> m.M.route_ns
  | S.RequestAncilla _ -> m.M.reset_ns
  | S.ReleaseAncilla _ -> 0
  | S.PauliFrameUpdate | S.PauliFrameTable -> m.M.frame_ns
  | k -> refusal "%s: `%s` inside a helper body" what (S.opkind_pretty k)

(* A gate or measurement as the discipline walk hands it on: each operand with the
   request that made it (None: a qubit the body did not request, so an input). *)
type use = { ev : event; operands : (qubit * int option) list }

(* Walk a straight-line body in time order, checking the discipline of its header comment;
   `on_use` receives every gate, measurement and frame update. *)
let walk_line ?(local = fun (_ : qubit) (_ : int option) -> false) ?(on_exempt = fun () -> ()) (m : M.t) what
    (events : event list) (on_use : use -> unit) : unit =
  let live : (string, int) Hashtbl.t = Hashtbl.create 64 in
  let measured : (string, unit) Hashtbl.t = Hashtbl.create 64 in
  let busy : (string, int) Hashtbl.t = Hashtbl.create 256 in
  (* the completed routes: id -> (ready time, its qubits), and each qubit's routes (a route is
     looked up through either operand; an id no longer in `routes` is dead) *)
  let routes : (int, int * (string, unit) Hashtbl.t) Hashtbl.t = Hashtbl.create 64 in
  let by_key : (string, int list) Hashtbl.t = Hashtbl.create 256 in
  let next_route = ref 0 in
  let instances = ref 0 in
  (* every route over one of these qubits ends *)
  let kill keys = List.iter (fun k -> match Hashtbl.find_opt by_key k with
    | Some ids -> List.iter (Hashtbl.remove routes) ids; Hashtbl.remove by_key k
    | None -> ()) keys in
  let add_route keys ready =
    incr next_route;
    let id = !next_route in
    let members = Hashtbl.create (List.length keys) in
    List.iter (fun k ->
      Hashtbl.replace members k ();
      Hashtbl.replace by_key k (id :: Option.value ~default:[] (Hashtbl.find_opt by_key k))) keys;
    Hashtbl.replace routes id (ready, members) in
  let routed a b at = match Hashtbl.find_opt by_key a with
    | None -> false
    | Some ids -> List.exists (fun id -> match Hashtbl.find_opt routes id with
        | Some (ready, members) -> ready <= at && Hashtbl.mem members b
        | None -> false) ids in
  let hold (ev : event) dur (q : qubit) =
    (match Hashtbl.find_opt busy q.key with
     | Some t when ev.at < t ->
         refusal "%s: %s[%s] is held until %d ns and `%s` starts at %d ns" what q.reg (pp q.index) t
           (S.opkind_pretty ev.op.S.kind) ev.at
     | _ -> ());
    Hashtbl.replace busy q.key (ev.at + dur) in
  let usable (ev : event) (q : qubit) : int option =
    if Hashtbl.mem measured q.key then
      refusal "%s: %s[%s] is used at %d ns after its measurement" what q.reg (pp q.index) ev.at;
    Hashtbl.find_opt live q.key in
  List.iter (fun (ev : event) ->
    let o = ev.op in
    let dur = duration m what o in
    let qs = site_qubits what o.S.sites in
    match o.S.kind with
    | S.RequestAncilla n ->
        if fold n <> Lit (List.length qs) then refusal "%s: a request's count differs from its operand range" what;
        List.iter (fun q ->
          if q.reg <> "ancilla" then refusal "%s: a request of %s[%s]" what q.reg (pp q.index);
          if Hashtbl.mem live q.key then refusal "%s: ancilla[%s] is requested twice" what (pp q.index);
          hold ev dur q;
          incr instances; Hashtbl.replace live q.key !instances) qs;
        kill (List.map (fun q -> q.key) qs)
    | S.ReleaseAncilla n ->
        if fold n <> Lit (List.length qs) then refusal "%s: a release's count differs from its operand range" what;
        List.iter (fun q ->
          if not (Hashtbl.mem live q.key) then refusal "%s: ancilla[%s] is released and was not requested" what (pp q.index);
          hold ev dur q;
          Hashtbl.remove live q.key; Hashtbl.remove measured q.key) qs;
        kill (List.map (fun q -> q.key) qs)
    | S.Route ->
        if List.length qs < 2 then refusal "%s: a route names fewer than two qubits" what;
        List.iter (fun q -> ignore (usable ev q); hold ev dur q) qs;
        let keys = List.map (fun q -> q.key) qs in
        kill keys;
        add_route keys (ev.at + dur)
    | S.Gate2q g ->
        (match qs with
         | [ a; b ] ->
             if a.key = b.key then refusal "%s: %s acts on one qubit twice" what g;
             let ia = usable ev a and ib = usable ev b in
             hold ev dur a; hold ev dur b;
             (* a completed route, else the exemption (`on_exempt`: this gate is passed by it) *)
             if not (routed a.key b.key ev.at) then begin
               if local a ia && local b ib then on_exempt ()
               else refusal "%s: %s %s[%s], %s[%s] at %d ns has no completed route over both operands" what g
                 a.reg (pp a.index) b.reg (pp b.index) ev.at
             end;
             on_use { ev; operands = [ (a, ia); (b, ib) ] }
         | _ -> refusal "%s: %s does not name two qubits" what g)
    | S.Gate1q g ->
        (match qs with
         | [ a ] -> let ia = usable ev a in hold ev dur a; on_use { ev; operands = [ (a, ia) ] }
         | _ -> refusal "%s: %s does not name one qubit" what g)
    | S.Measure _ ->
        (match qs with
         | [ a ] ->
             let ia = usable ev a in
             hold ev dur a;
             on_use { ev; operands = [ (a, ia) ] };
             Hashtbl.replace measured a.key ()
         | _ -> refusal "%s: a measurement does not name one qubit" what)
    | S.PauliFrameUpdate | S.PauliFrameTable ->
        on_use { ev; operands = List.map (fun q -> (q, usable ev q)) qs }
    | k -> refusal "%s: `%s` inside a helper body" what (S.opkind_pretty k)) events;
  if Hashtbl.length live <> 0 then
    refusal "%s: %d requested ancilla(s) are never released" what (Hashtbl.length live)

(* ---- L1a: round helpers ---- *)

(* The listing operation as the template simulator reads it. *)
let ir_qubit (q : qubit) : Sysc_ir.qubit = if q.reg = "data" then Sysc_ir.QD q.index else Sysc_ir.QA q.index

(* The Pauli a gate applies to operand i (control: Z); 'O' when it is not a Pauli action. *)
let pauli_class (g : string) (i : int) : char =
  match g, i with
  | ("CNOT" | "CZ" | "CY"), 0 -> 'Z'
  | "CNOT", 1 -> 'X' | "CZ", 1 -> 'Z' | "CY", 1 -> 'Y'
  | _ -> 'O'

(* `local-rounds`: the operands of round helper [name]'s own patch extraction, read from the
   listing: an ancilla its body requested (and has not released), or `dbase + i`, i < the size
   of the helper's code, in its block register; and only when every check the helper measures
   is a face of one planar patch of its block (Sysc_expand.local_round, from the declaration and
   the helper's phase).  L1 passes a gate between two such operands without a route; L2b reads
   the calls of every helper with such a gate. *)
let round_local ~(local_rounds : bool) (code : Code.block) (name : string) : qubit -> int option -> bool =
  let port = match Sysc_expand.round_helper_info name with Some k -> k.Sysc_expand.hport | None -> false in
  let own = Sysc_expand.helper_code code name in
  let size = own.Code.n in
  let local_rounds = local_rounds && Sysc_expand.local_round code name in
  let block_reg = if port then "ancilla" else "data" in
  fun (q : qubit) (inst : int option) -> local_rounds && (inst <> None || (q.reg = block_reg &&
    match lit_diff q.index (Var "dbase") with Some i -> i >= 0 && i < size | None -> false))

let check_round ?(local_rounds = false) (m : M.t) (code : Code.block) (g : S.gadget) (body : S.prog) : int =
  let what = g.S.gname in
  (* the helper's register, code and phase are read from its name alone; the rows it must
     measure are the declared code's (`Code.phase_checks`), never P2's *)
  let port = match Sysc_expand.round_helper_info g.S.gname with
    | Some k -> k.Sysc_expand.hport
    | None -> refusal "%s: not a round helper" what in
  let stabs = Array.of_list (try Sysc_expand.helper_checks code g.S.gname
                             with Failure msg | Invalid_argument msg -> refusal "%s: %s" what msg) in
  let n = Array.length stabs in
  (* `local-rounds`: a gate needs no route when both operands lie in this helper's own patch
     extraction (round_local) *)
  let local = round_local ~local_rounds code g.S.gname in
  (* each check is the operations on one requested ancilla *)
  let chunks : (int, (qubit * S.op list)) Hashtbl.t = Hashtbl.create (2 * n + 1) in
  (* per input qubit and Pauli, the checks that acted on it so far *)
  let seen : (string * char, int list) Hashtbl.t = Hashtbl.create 1024 in
  let before : (int * int, unit) Hashtbl.t = Hashtbl.create 1024 in
  (* `contact-rounds`: a variant's contacts, from ancilla[kbase + j] onto a site of the block, each before every
     operation of a check on its qubit; the rest is checked as the base round *)
  let contacts = Option.map snd (Hashtbl.find_opt Sysc_expand.contact_variants g.S.gname) in
  let touched : (string, unit) Hashtbl.t = Hashtbl.create 256 in
  let met = ref 0 in
  let is_contact (u : use) = contacts <> None && (match u.ev.op.S.kind, u.operands with
    | S.Gate2q _, [ ((k : qubit), None); _ ] -> k.reg = "ancilla" && lit_diff k.index (Var "kbase") <> None
    | _ -> false) in
  walk_line ~local m what (flatten what body) (fun (u : use) ->
    if is_contact u then begin
      (match u.operands with
       | [ _; ((q : qubit), _) ] ->
           if Hashtbl.mem touched q.key then
             refusal "%s: a contact at %d ns comes after a check's operation on %s[%s]" what u.ev.at q.reg (pp q.index)
       | _ -> ());
      incr met
    end else begin
    List.iter (fun ((q : qubit), inst) -> if inst = None then Hashtbl.replace touched q.key ()) u.operands;
    let gate = match u.ev.op.S.kind with
      | S.Gate1q g | S.Gate2q g -> g
      | S.Measure _ -> "measure"
      | k -> refusal "%s: `%s` inside a round" what (S.opkind_pretty k) in
    let owner = match List.sort_uniq compare (List.filter_map snd u.operands) with
      | [ i ] -> i
      | _ -> refusal "%s: %s at %d ns must act on exactly one check ancilla" what gate u.ev.at in
    let anc = fst (List.find (fun (_, i) -> i = Some owner) u.operands) in
    let _, ops = Option.value ~default:(anc, []) (Hashtbl.find_opt chunks owner) in
    Hashtbl.replace chunks owner (anc, u.ev.op :: ops);
    List.iteri (fun i ((q : qubit), inst) ->
      if inst = None then begin
        let c = pauli_class gate i in
        if c = 'O' then refusal "%s: %s at %d ns acts on the input qubit %s[%s]" what gate u.ev.at q.reg (pp q.index);
        List.iter (fun c' ->
          if c' <> c then
            List.iter (fun earlier -> if earlier <> owner then Hashtbl.replace before (earlier, owner) ())
              (Option.value ~default:[] (Hashtbl.find_opt seen (q.key, c')))) [ 'X'; 'Y'; 'Z' ];
        let l = Option.value ~default:[] (Hashtbl.find_opt seen (q.key, c)) in
        if not (List.mem owner l) then Hashtbl.replace seen (q.key, c) (owner :: l)
      end) u.operands end);
  (match contacts with
   | Some cs when !met <> List.length cs ->
       refusal "%s: %d contacts in the listing for %d registered" what !met (List.length cs)
   | _ -> ());
  (* The timed round is the checks run one after another in some order exactly when the
     relation "an operation of A precedes a non-commuting operation of B on a shared qubit"
     has no cycle (operations of one Pauli on a qubit commute). *)
  let ids = Hashtbl.fold (fun i _ acc -> i :: acc) chunks [] in
  let indeg = Hashtbl.create 64 and succ = Hashtbl.create 64 in
  List.iter (fun i -> Hashtbl.replace indeg i 0) ids;
  Hashtbl.iter (fun (a, b) () ->
    Hashtbl.replace indeg b (1 + Hashtbl.find indeg b);
    Hashtbl.replace succ a (b :: Option.value ~default:[] (Hashtbl.find_opt succ a))) before;
  let ready = ref (List.filter (fun i -> Hashtbl.find indeg i = 0) ids) and done_ = ref 0 in
  while !ready <> [] do
    let i = List.hd !ready in
    ready := List.tl !ready; incr done_;
    List.iter (fun b ->
      let d = Hashtbl.find indeg b - 1 in
      Hashtbl.replace indeg b d;
      if d = 0 then ready := b :: !ready) (Option.value ~default:[] (Hashtbl.find_opt succ i))
  done;
  if !done_ <> List.length ids then
    refusal "%s: the checks' operations interleave in no order of the checks (non-commuting gates cross)" what;
  if List.length ids <> n then refusal "%s: %d checks emitted for %d declared" what (List.length ids) n;
  let written = Array.make n false in
  let block_reg = if port then "ancilla" else "data" in
  Hashtbl.iter (fun _ ((anc : qubit), ops) ->
    let ops = List.rev ops in
    let band = ref None in
    let ir = List.map (fun (o : S.op) ->
      let qs = List.map ir_qubit (site_qubits what o.S.sites) in
      match o.S.kind, qs with
      | S.Gate1q g, [ q ] -> Sysc_ir.G1 (g, q)
      | S.Gate2q g, [ a; b ] -> Sysc_ir.G2 (g, a, b)
      | S.Measure b, [ q ] ->
          (match o.S.writes with
           | [ ({ S.rreg = S.CSyn | S.CSeam; _ } as w) ] when fold w.S.rlen = Lit 1 ->
               if !band <> None then refusal "%s: a check ancilla is measured twice" what;
               band := Some w.S.rbase;
               Sysc_ir.Meas (b, q, Sysc_ir.BA (Sysc_ir.Syn, w.S.rbase, Lit 1))
           | _ -> refusal "%s: a check measurement must write exactly one syndrome bit" what)
      | _ -> refusal "%s: an operation of a check has the wrong operand count" what) ops in
    let j = match !band with
      | None -> refusal "%s: the check on ancilla[%s] is never measured" what (pp anc.index)
      | Some b -> (match lit_diff b (Var "cbase") with
          | Some j when j >= 0 && j < n -> j
          | _ -> refusal "%s: a check writes syndrome[%s], not a declared bit cbase + j" what (pp b)) in
    if written.(j) then refusal "%s: syndrome bit %d is written by two checks" what j;
    written.(j) <- true;
    let h = stabs.(j) in
    let key _ (q : Sysc_ir.qubit) = match q with
      | Sysc_ir.QD e -> "d:data:" ^ Sysc_lin.canon_key (fold e)
      | Sysc_ir.QA e -> if Sysc_lin.canon_key (fold e) = Sysc_lin.canon_key (fold anc.index) then "anc"
          else "d:ancilla:" ^ Sysc_lin.canon_key (fold e)
      | _ -> assert false in
    let is_data k = String.length k > 2 && String.sub k 0 2 = "d:" in
    let label = Printf.sprintf "%s check %d (%s) in the listing" what j (Code.oper_pretty h) in
    (try
       let sim = Sysc_templates.simulate ~key ~is_data (List.map (fun o -> (o, [])) ir) in
       let out = match List.of_seq (Hashtbl.to_seq_values sim.Sysc_templates.outs) with
         | [ o ] -> o | _ -> refusal "%s: not exactly one outcome" label in
       if List.length sim.Sysc_templates.data <> List.length h.Code.sites then
         refusal "%s: the circuit touches %d input qubits, the row has weight %d" label
           (List.length sim.Sysc_templates.data) (List.length h.Code.sites);
       let site i = "d:" ^ block_reg ^ ":" ^ Sysc_lin.canon_key (fold (Add (Var "dbase", Lit i))) in
       Sysc_templates.against ~what:label sim (List.map (fun (i, p) -> (site i, p)) h.Code.sites) h.Code.negative out
     with
     | Sysc_templates.Mismatch msg -> refusal "%s" msg
     | Invalid_argument msg -> refusal "%s: %s" label msg)) chunks;
  n

(* ---- L1b: representative helpers ---- *)

(* an index's literal offset from a formal, read as written where it is `f` or `f + c` (a helper
   has millions of operands), else by the linear forms *)
let offset_from (f : string) (e : idx) : int option = match e with
  | Var x when x = f -> Some 0
  | Add (Var x, Lit c) | Add (Lit c, Var x) when x = f -> Some c
  | Var _ | Add (Var _, Lit _) | Add (Lit _, Var _) -> None
  | e -> lit_diff e (Var f)

let block_offset what ~(port : bool) (q : qubit) : int =
  if q.reg <> (if port then "ancilla" else "data") then
    refusal "%s: the target %s[%s] is outside the block's register" what q.reg (pp q.index);
  match offset_from "dbase" q.index with
  | Some c -> c
  | None -> refusal "%s: the target %s[%s] is not dbase + a literal site" what q.reg (pp q.index)

(* the cells each fan helper's arms use, as L1 found them (for the callers' rule) *)
let fan_cells : (string, int) Hashtbl.t = Hashtbl.create 8

let check_dispatch (m : M.t) (code : Code.block) (g : S.gadget) (body : S.prog) : int =
  let name = g.S.gname in
  (* a multi-code file's helper names its code (`...__<Code>`) *)
  let code = Sysc_expand.tagged_code code name in
  let kind, port = try Sysc_templates.dispatch_kind name
    with Sysc_templates.Mismatch msg -> refusal "%s" msg in
  let ladder = Sysc_expand.has_prefix Sysc_expand.ladder_prefix name in
  let fan = Sysc_expand.has_prefix Sysc_expand.fan_prefix name in
  let cover = Sysc_expand.has_prefix Sysc_expand.cover_prefix name in
  (* the check qubit's key, once (it was computed for every gate of every arm) *)
  let cq_key = "ancilla:" ^ Sysc_lin.canon_key (Var "cq") in
  let arms = match body with
    | S.Case (Var "sel", arms) -> arms
    | _ -> refusal "%s: a representative helper must be one dispatch on its selector" name in
  if List.map fst arms <> List.init code.Code.k Fun.id then
    refusal "%s: the alternatives must be the representatives 0..%d, once each" name (code.Code.k - 1);
  List.iter (fun (j, arm) ->
    let what = Printf.sprintf "%s alternative %d in the listing" name j in
    let sites, negative = try Sysc_templates.declared_row code kind j
      with Sysc_templates.Mismatch msg -> refusal "%s" msg in
    let gates = ref [] and signs = ref 0 and frames = ref [] in
    let conjugated = ref 0 and plain = ref 0 in
    if cover then begin
      (* the rule of Sysc_templates.check_dispatch for a covering layer, on the listing: one CNOT
         between ancilla[cw + i] and the row's i-th site of data[dbase + ..], and nothing else *)
      let letter = match kind with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
      if kind = Qppm_ast.Y || negative || List.exists (fun (_, p) -> p <> letter) sites then
        refusal "%s: the row is not a positive product of X alone or of Z alone" what;
      let cell (q : qubit) = match (if q.reg = "ancilla" then offset_from "cw" q.index else None) with
        | Some c when c >= 0 -> c
        | _ -> refusal "%s: %s[%s] is not ancilla[cw + a covering qubit]" what q.reg (pp q.index) in
      let pairs = ref [] in
      walk_line m what (flatten what arm) (fun (u : use) ->
        List.iter (fun (_, inst) -> if inst <> None then
          refusal "%s: an operation on an ancilla the alternative requests itself" what) u.operands;
        match u.ev.op.S.kind, u.operands with
        | S.Gate2q "CNOT", [ (c, _); (t, _) ] ->
            pairs := (if letter = Code.PX then (cell c, block_offset what ~port:false t)
                      else (cell t, block_offset what ~port:false c)) :: !pairs
        | S.Route, _ -> ()
        | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k));
      if List.sort compare !pairs <> List.mapi (fun i (q, _) -> (i, q)) sites then
        refusal "%s: the layer is not the declared row, covering qubit i on its i-th site" what
    end else
    if fan then begin
      (* the arm rule of Sysc_templates.fan_arm, on the arm's operations in time order (`hold`
         refuses two overlapping uses of one qubit, so the order is the execution order) *)
      let ctl (q : qubit) = if q.reg <> "ancilla" then None
        else if q.key = cq_key then Some Sysc_templates.FCq
        else match offset_from "cw" q.index with
          | Some c when c >= 0 -> Some (Sysc_templates.FCw c) | _ -> None in
      let ops = ref [] in
      walk_line m what (flatten what arm) (fun (u : use) ->
        List.iter (fun (_, inst) -> if inst <> None then
          refusal "%s: an operation on an ancilla the alternative requests itself" what) u.operands;
        let op = match u.ev.op.S.kind, u.operands with
          | S.Gate2q gate, [ (c, _); (t, _) ] ->
              (match ctl c, (if gate = "CNOT" then ctl t else None) with
               | Some cc, Some ct -> Sysc_templates.FCopy (cc, ct)
               | Some cc, None ->
                   let letter = match gate with "CNOT" -> Code.PX | "CY" -> Code.PY | "CZ" -> Code.PZ
                     | _ -> refusal "%s: gate %s is not a controlled Pauli" what gate in
                   Sysc_templates.FCtrl (cc, (block_offset what ~port t, letter))
               | None, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty u.ev.op.S.kind))
          | S.Gate1q "Z", [ (c, _) ] ->
              (match ctl c with
               | Some cc -> Sysc_templates.FSign cc
               | None -> refusal "%s: unexpected `%s`" what (S.opkind_pretty u.ev.op.S.kind))
          | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k) in
        ops := op :: !ops);
      let w = try Sysc_templates.fan_arm what sites negative (List.rev !ops)
        with Sysc_templates.Mismatch msg -> refusal "%s" msg in
      Hashtbl.replace fan_cells name (max w (Option.value ~default:0 (Hashtbl.find_opt fan_cells name)))
    end else
    walk_line m what (flatten what arm) (fun (u : use) ->
      List.iter (fun (_, inst) -> if inst <> None then
        refusal "%s: an operation on an ancilla the alternative requests itself" what) u.operands;
      match u.ev.op.S.kind, u.operands with
      (* `cat-gates`: a Z ladder conjugated on its check qubit, CZ(cq, q) as CNOT(q, cq) and the
         sign as X on cq (`Sysc_cat_gates.conjugate_ladder`) *)
      | S.Gate2q "CNOT", [ (c, _); (t, _) ] when ladder && kind = Qppm_ast.Z && t.key = cq_key && c.key <> cq_key ->
          incr conjugated;
          gates := (block_offset what ~port c, Code.PZ) :: !gates
      | S.Gate1q "X", [ (c, _) ] when ladder && kind = Qppm_ast.Z && c.key = cq_key -> incr conjugated; incr signs
      | S.Gate2q gate, [ (c, _); (t, _) ] when ladder ->
          if c.key <> cq_key then
            refusal "%s: %s is not controlled by ancilla[cq]" what gate;
          incr plain;
          let letter = match gate with "CNOT" -> Code.PX | "CY" -> Code.PY | "CZ" -> Code.PZ
            | _ -> refusal "%s: gate %s is not a controlled Pauli" what gate in
          gates := (block_offset what ~port t, letter) :: !gates
      | S.Gate1q "Z", [ (c, _) ] when ladder && c.key = cq_key -> incr plain; incr signs
      | (S.PauliFrameUpdate | S.PauliFrameTable), _ when not ladder -> frames := u.ev.op :: !frames
      | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k));
    if fan || cover then ()
    else if ladder then begin
      if !conjugated > 0 && !plain > 0 then
        refusal "%s: gates from the check qubit beside gates onto it" what;
      let got = List.sort compare !gates in
      if List.length (List.sort_uniq compare (List.map fst got)) <> List.length got then
        refusal "%s: a site is targeted twice" what;
      if got <> sites then refusal "%s: the ladder is not the declared row" what;
      if !signs <> (if negative then 1 else 0) then
        refusal "%s: %d Z on cq for a %s row" what !signs (if negative then "negative" else "positive")
    end else begin
      match !frames with
      | [ o ] ->
          let ax = function S.PaX -> Code.PX | S.PaY -> Code.PY | S.PaZ -> Code.PZ in
          let got = List.sort compare (List.map (fun (s : S.site) ->
            if s.S.shi <> None then refusal "%s: a frame operand range" what;
            match s.S.spauli with
            | Some a -> (block_offset what ~port (qubit_of what s.S.sreg s.S.sidx), ax a)
            | None -> refusal "%s: a frame operand without its axis" what) o.S.sites) in
          if got <> sites then
            refusal "%s: the frame update is not the declared row" what;
          (* its condition is the bands the caller passes: read i is [r_i, r_i + n_i), or the
             source cell r_i; in a helper without the formal n_i (`frame-widths`), [r_i, r_i + w) with w a
             number *)
          List.iteri (fun i (r : S.rec_band) ->
            let base = Var ("r" ^ string_of_int i) in
            let ok = fold r.S.rbase = base && (match r.S.rreg with
              | S.CSrc _ -> fold r.S.rlen = Lit 1
              | _ ->
                  if List.mem ("n" ^ string_of_int i) g.S.gformals then fold r.S.rlen = Var ("n" ^ string_of_int i)
                  else (match fold r.S.rlen with Lit w -> w >= 1 | _ -> false)) in
            if not ok then refusal "%s: read %d is not the band the caller passes" what i) o.S.reads;
          let passed = List.length (List.filter (fun f -> String.length f > 1 && f.[0] = 'r'
            && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub f 1 (String.length f - 1))) g.S.gformals) in
          if List.length o.S.reads <> passed then
            refusal "%s: the frame update reads %d bands, the helper is passed %d" what (List.length o.S.reads) passed
      | _ -> refusal "%s: a frame alternative must be one frame update" what
    end) arms;
  List.length arms

(* ---- L1d: the callers of the fan helpers ----

   The callers' rule of `Sysc_templates.check_fan_callers`, on the listing: in a body that
   calls a fan helper, its `cw` argument is the first cell of a `request_ancilla` of literal
   count at least the cells the helper uses (`fan_cells`), made earlier in the same scope or an
   enclosing one, not yet released, and released (if at all) in the scope of its request; no
   other operation or call names a cell of that range by a literal offset from its base.  A
   request is fresh |0>, each call returns it to |0>, so it is |0> at every call.  A cell named
   by an index not comparable with the base is the allocation's to keep apart (C5).  Returns
   the fan calls checked. *)
let check_fan_callers (what : string) (body : S.prog) : int =
  let is_fan n = Sysc_expand.has_prefix Sysc_expand.fan_prefix n in
  (* a request or release of a range, alone or batched by the ancilla bandwidth: a loop of
     literal trips whose trip k names the literal count c_k at base + c_0 + ... + c_(k-1); the
     range [base, base + total) *)
  let ranged0 (p : S.prog) : (bool * idx * idx) option = match p with
    | S.Op { S.kind = (S.RequestAncilla n | S.ReleaseAncilla n) as k; S.sites = [ site ]; _ } ->
        Some ((match k with S.RequestAncilla _ -> true | _ -> false), fold site.S.sidx, fold n)
    | S.ForRange (v, lo, hi, _, S.Op { S.kind = (S.RequestAncilla n | S.ReleaseAncilla n) as k; S.sites = [ site ]; _ }) ->
        (match fold lo, fold hi with
         | Lit lo, Lit hi when hi > lo ->
             let at i e = fold (subst_idx [ (v, Lit i) ] e) in
             let base = at lo site.S.sidx in
             let rec tile i off = if i = hi then Some off else
               match at i n, lit_diff (at i site.S.sidx) base with
               | Lit c, Some d when d = off && c >= 1 -> tile (i + 1) (off + c)
               | _ -> None in
             Option.map (fun total -> ((match k with S.RequestAncilla _ -> true | _ -> false), base, Lit total)) (tile lo 0)
         | _ -> None)
    | _ -> None in
  let bases = ref [] in
  let rec collect (p : S.prog) = match p with
    | S.Seq (a, b) -> collect a; collect b
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> collect b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> collect b) arms
    | S.Call (n, [ _; _; _; cw ], _) when is_fan n -> bases := fold cw :: !bases
    | S.Call (n, _, _) when is_fan n -> refusal "%s: a call of %s without its four arguments" what n
    | _ -> () in
  collect body;
  if !bases = [] then 0 else begin
    (* one representative per workspace base: two writings of one address (the same linear
       form) are one base.  A request written `a + (b + c)` where the call passes `(a + b) + c`
       was read as another operation naming the workspace (F54). *)
    (* the printer's value-preserving normal form (Sys_ast.fold_pr) as a last test: two
       spellings of one large base that the prover cannot decide (F61) *)
    let same a b = a = b || lit_diff a b = Some 0 || (try Sysc_prove.equal a b with _ -> false)
                   || S.pp (S.fold_pr a) = S.pp (S.fold_pr b) in
    let ws = List.fold_left (fun acc b -> if List.exists (same b) acc then acc else b :: acc) []
        (List.sort_uniq compare !bases) in
    let canon (b : idx) : idx = match List.find_opt (same b) ws with Some w -> w | None -> b in
    let ranged (p : S.prog) = Option.map (fun (req, b, n) -> (req, canon b, n)) (ranged0 p) in
    (* the widest request at each workspace base: the range no other operation may name *)
    let width : (idx, int) Hashtbl.t = Hashtbl.create 4 in
    let rec widths (p : S.prog) = match p with
      | S.Seq (a, b) -> widths a; widths b
      | S.Guard (_, b) | S.GuardNot (_, b) -> widths b
      | S.Case (_, arms) -> List.iter (fun (_, b) -> widths b) arms
      | p when (match ranged p with Some (true, b, _) -> List.mem b ws | _ -> false) ->
          (match ranged p with
           | Some (_, b, Lit n) -> Hashtbl.replace width b (max n (Option.value ~default:0 (Hashtbl.find_opt width b)))
           | Some (_, b, n) -> refusal "%s: the fan workspace ancilla[%s] is requested with the symbolic count %s" what
                                 (pp b) (pp n)
           | None -> ())
      | S.ForRange (_, _, _, _, b) -> widths b
      | _ -> () in
    widths body;
    let inside (e : idx) = List.exists (fun b ->
      match lit_diff e b, Hashtbl.find_opt width b with
      | Some c, Some n -> c >= 0 && c < n | Some c, None -> c = 0 | None, _ -> false) ws in
    let touches (ss : S.site list) = List.exists (fun (s : S.site) ->
      s.S.sreg <> S.RData && (inside s.S.sidx || (match s.S.shi with
        | None -> false
        | Some h -> inside h || List.exists (fun b ->
            match lit_diff s.S.sidx b, lit_diff h b, Hashtbl.find_opt width b with
            | Some lo, Some hi, Some n -> lo < n && hi >= 0 | _ -> false) ws))) ss in
    let calls = ref 0 in
    (* live: the requested workspaces (base -> count); local: those requested in this scope *)
    let rec go (live : (idx * int) list) (local : idx list) (p : S.prog) : (idx * int) list * idx list =
      match p with
      | S.Skip -> (live, local)
      | S.Seq (a, b) -> let live, local = go live local a in go live local b
      | p when (match ranged p with Some (_, b, _) -> List.mem b ws | None -> false) ->
          (match ranged p with
           | Some (true, b, n) ->
               if List.mem_assoc b live then refusal "%s: the fan workspace ancilla[%s] is requested twice" what (pp b);
               (match n with Lit n -> ((b, n) :: live, b :: local) | _ -> assert false)
           | Some (false, b, n) -> release live local b n
           | None -> assert false)
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> ignore (go live [] b); (live, local)
      | S.Case (_, arms) -> List.iter (fun (_, b) -> ignore (go live [] b)) arms; (live, local)
      | S.Op o ->
          if touches o.S.sites then
            refusal "%s: `%s` names a cell of a fan workspace" what (S.opkind_pretty o.S.kind);
          (live, local)
      | S.Call (n, [ sel; cq; dbase; cw ], _) when is_fan n -> fan_call live local n sel cq dbase cw
      | S.Call (n, args, _) ->
          if List.exists inside args then refusal "%s: a call of %s names a cell of a fan workspace" what n;
          (live, local)
    and release live local b n =
          (match List.assoc_opt b live with
           | None -> refusal "%s: the fan workspace ancilla[%s] is released and was not requested" what (pp b)
           | Some k ->
               if not (List.mem b local) then
                 refusal "%s: the fan workspace ancilla[%s] is released in a scope inside its request's" what (pp b);
               if fold n <> Lit k then refusal "%s: the fan workspace ancilla[%s] is released partly" what (pp b));
          (List.remove_assoc b live, List.filter (( <> ) b) local)
    and fan_call live local n sel cq dbase cw =
          if List.exists inside [ sel; cq; dbase ] then
            refusal "%s: a call of %s names a cell of a fan workspace outside `cw`" what n;
          let need = match Hashtbl.find_opt fan_cells n with
            | Some k -> k | None -> refusal "%s: the fan helper %s was not checked" what n in
          (match List.assoc_opt (canon (fold cw)) live with
           | None ->
               if Sys.getenv_opt "SYSC_FAN_DEBUG" <> None then begin
                 Printf.eprintf "[fan] call cw %s
  canon %s
" (pp (fold cw)) (pp (canon (fold cw)));
                 List.iter (fun (b, k) -> Printf.eprintf "  live %d: %s
  diff %s
" k (pp b)
                   (match lit_diff b (fold cw) with Some d -> string_of_int d | None -> "none")) live;
                 List.iter (fun b -> Printf.eprintf "  ws: %s
" (pp b)) ws
               end;
               refusal "%s: the workspace ancilla[%s] of a call of %s is not requested before it" what (pp cw) n
           | Some k when k < need ->
               refusal "%s: the workspace ancilla[%s] of %d cells is narrower than the %d cells %s uses" what (pp cw) k need n
           | Some _ -> incr calls);
          (live, local) in
    ignore (go [] [] body);
    !calls
  end

(* A check limited to the named units (`only`), for a replay of one unit; and its time per
   unit under SYSC_PROFILE=1 (units over 1 s), on stderr. *)
let selected (only : string list option) (name : string) : bool =
  match only with None -> true | Some l -> List.mem name l
let prof (what : string) (name : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f () else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    let dt = Unix.gettimeofday () -. t0 in
    if dt >= 1.0 then Printf.eprintf "[sysc]   %s %-22s %8.2f s\n%!" what name dt;
    r
  end

(* ---- L1 ---- *)

type templates = { round_checks : int; alternatives : int; fan_calls : int }

let templates ?only ?(local_rounds = false) ~(machine : M.t) ~(code : Code.block) (f : S.sys_file) : templates =
  Hashtbl.reset fan_cells;
  List.fold_left (fun acc (g : S.gadget) ->
    let body () = S.gadget_body_for_export ~gadgets:f.S.gadgets g in
    if not (selected only g.S.gname) then acc else
    prof "L1" g.S.gname @@ fun () ->
    if Sysc_expand.is_round_helper g.S.gname then
      { acc with round_checks = acc.round_checks + check_round ~local_rounds machine code g (body ()) }
    else if Sysc_expand.is_dispatch_helper g.S.gname then
      { acc with alternatives = acc.alternatives + check_dispatch machine code g (body ()) }
    else acc) { round_checks = 0; alternatives = 0; fan_calls = 0 } f.S.gadgets
  |> fun acc ->
  (* the callers of the fan helpers, once every helper is checked *)
  if Hashtbl.length fan_cells = 0 then acc else
  let calls = List.fold_left (fun n (g : S.gadget) ->
    if not (selected only g.S.gname) || Sysc_expand.is_local_helper g.S.gname then n
    else n + check_fan_callers g.S.gname (S.gadget_body_for_export ~gadgets:f.S.gadgets g)) 0 f.S.gadgets in
  let calls = if selected only "program" then calls + check_fan_callers "program" f.S.body else calls in
  { acc with fan_calls = calls }

(* ---- L1r: a route before every two-qubit gate of the other units ----

   In every unit that is not a compiler helper (the helpers' bodies are walked above), every
   two-qubit gate has, in its own scope (a unit's body, a loop body, a guard body or a dispatch
   arm: routes never cross into or out of one, design 4.4), a route over both its operands that
   is complete when the gate starts: `start(route) + route latency <= start(gate)` for every
   valuation (`Sysc_prove`).  A round helper's patch-local exemption (`local-rounds`) never
   applies here.  Which route licenses a gate, and that nothing invalidates it in between, is
   C4's judgement on the VSC; K6 carries the VSC's operations and C6 their per-qubit order to the
   listing.  This check reads the listing alone, so a route a later pass dropped is seen here. *)
let routes_present ~(machine : M.t) (f : S.sys_file) : int =
  let latency = Lit machine.M.route_ns in
  let checked = ref 0 in
  let unit_ name (body : S.prog) =
    let proved a b = (match lit_diff a b with Some d -> d >= 0 | None -> false) || Sysc_prove.geq a b in
    (* does route site s cover the gate operand (reg, index)? *)
    let covers (s : S.site) (q : qubit) =
      reg_name name s.S.sreg = q.reg &&
      (match s.S.shi with
       | None -> lit_diff s.S.sidx q.index = Some 0 || (proved s.S.sidx q.index && proved q.index s.S.sidx)
       | Some h -> proved q.index s.S.sidx && proved h q.index) in
    let rec scope (p : S.prog) =
      let ops = ref [] in
      let rec collect = function
        | S.Skip | S.Call _ -> ()
        | S.Seq (a, b) -> collect a; collect b
        | S.Op o -> ops := o :: !ops
        | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> scope b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> scope b) arms in
      collect p;
      let routes = List.filter (fun (o : S.op) -> o.S.kind = S.Route) !ops in
      List.iter (fun (o : S.op) -> match o.S.kind with
        | S.Gate2q g ->
            let qs = site_qubits name o.S.sites in
            if not (List.exists (fun (r : S.op) ->
                List.for_all (fun q -> List.exists (fun s -> covers s q) r.S.sites) qs
                && proved o.S.at (fold (Add (r.S.at, latency)))) routes) then
              refusal "%s: %s %s at %s ns has no completed route over both operands in its scope" name g
                (String.concat ", " (List.map (fun q -> q.reg ^ "[" ^ pp q.index ^ "]") qs)) (pp o.S.at);
            incr checked
        | _ -> ()) !ops in
    scope body in
  List.iter (fun (g : S.gadget) ->
    if not (Sysc_expand.is_local_helper g.S.gname) then
      unit_ g.S.gname (S.gadget_body_for_export ~gadgets:f.S.gadgets g)) f.S.gadgets;
  unit_ "program" f.S.body;
  !checked

(* ---- L2b: `local-rounds`: every call of a round helper that uses the exemption names one block ----

   With `local-rounds`, a round helper's gates on `dbase + i` (i < n) may go unrouted, which is
   sound only when the window [b, b + n) its call names, b the block argument and n the size
   of the helper's code (never a frame width), is exactly one block of that code.

   WHICH HELPERS.  A round helper whose every check is a face of one planar patch of its block
   (Sysc_expand.local_round, read here from the declaration and the helper's phase) and whose listing body has a two-qubit gate that L1 passes
   by the exemption and not by a route (`walk_line`'s `on_exempt`: read from the listing).  A
   helper whose every gate has its route is not exempt, and its calls are not read here.

   WHAT IS PROVED, for every call of such a helper, under the facts of the loops and dispatch
   arms around it and the unit's carried `requires` (its unquantified comparisons; for a data
   call they do not prove, also its quantified conjuncts `∀ v < h . x REL y`, each at the binders
   of the loops around the call whose trips are proved below h, and then the cases of the
   truncated subtractions in those loops' bounds, a loop bound `min(K, E)` being printed so):
     - a data-register helper: for a data family F of the helper's code, base(F) its offset
       in the `.qec` program layout (the earlier families' counts times their codes' sizes,
       as `Qec_families.admit` lays them out) and count(F) its declared count,
         b - base(F) = n * P,   base(F) <= b,   b + n <= base(F) + n * count(F),
       that is b = base(F) + k * n with 0 <= k < count(F) ("inside the family's extent").
       In a layout whose data families all have the helper's code, when the last bound is not
       proved: a window proved to end past the register (b + n > n * the sum of the counts)
       is refused; otherwise the first two are still required and the call is counted apart
       ("aligned only": b = k * n at a block boundary of the single-code data register;
       that k is below the register's block count is NOT proved here).  For that verdict
       two more facts are required and proved: the listing's program header prints a data
       width equal to n * the sum of the counts, and the calling gadget's header prints a
       data frame not above it (the VM bounds data operands by those printed widths);
     - a logical-ancilla helper: the calling unit holds the window as one encoded block:
         (a) the helper's code is the file's code (the code of every logical-ancilla block,
             Sysc_expand.code_of_family), and a request the listing declares as a block
             (`request_ancilla ... patch`: one site carrying the patch tag, which P3 puts
             on a maintained logical-ancilla block and on nothing else), in a scope around
             the call, of a range [r, r + c)
             with c = n * Q, b - r = n * P, r <= b, b + n <= r + c, complete (its reset) by
             the call's start; or the batches of such a request, each tagged;
         (b) EVERY operation that may give ancillas back is apart from the window in space,
             or starts after the call's last end, or ends before that request starts: every
             `release_ancilla` of the unit (whatever its site tag; one that prints no
             ancilla site may give back anything), every operation with a `consumes` list
             or a workspace (`with ...`: it is allocated over its range), and every call (the ranges its callee may release, read from
             the callee's body; a callee that is not summarized may release anything), in
             the call's own trip of the loops they share and in every earlier and later trip
             of each of them.  A release is one node of the listing: nothing is skipped by
             comparing operands.
   A unit that rebinds a name in scope (a loop binder that is a formal, a parameter or an
   enclosing binder) proves nothing: the facts are read by name.  Every name L2b makes itself
   (a renamed binder, a trip, a step) has the reserved form rv_l2b...; a unit in which any
   name has that form proves nothing either, so a made name cannot meet a name of the unit.  The same holds for the whole listing: L2b
   reads callees' headers and bodies, so a reserved name anywhere in the listing (any unit's
   header, binder or numeric field) makes every call unproved.
   Whatever is not proved is reported in `rb_unproved`, by helper; the caller refuses, or
   compiles that helper with its routes (Sysc.compile).  Nothing is listed and accepted.

   P, Q are integer polynomials over the listing's atoms: the normal form of a difference
   (`Sysc_prove.poly`, split on its undecided truncated subtractions by `Sysc_prove.prove`)
   has every coefficient divisible by n in every case; the bounds are `Sysc_prove.geq`.
   Times: an operation in trip v of a loop runs at its printed time plus the periods (or the
   declared steps) of the earlier trips; the loops two operations share have the same trip.
   Read from the listing and the `.qec`'s declarations alone (not from P2's block_base, nor
   from K6's comparison with the ASC). *)
(* The data register the `.qec` declares: the sum over the program's data families, in their
   declaration order, of count times the size of the family's code (Qec_families.admit's
   layout: contiguous from 0). *)
let data_layout_total (q : Qec_ast.qec_file) : idx =
  List.fold_left (fun acc -> function
    | Qec_ast.FFam (ty, count, name) when name <> "LogicalAncilla" ->
        (match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
         | Some b -> fold (Add (acc, Mul (count, Lit b.Code.n)))
         | None -> refusal "the program family `%s` has the undeclared code `%s`" name ty)
    | _ -> acc) (Lit 0) q.Qec_ast.prog_formals

(* The listing's program header prints exactly that width (equal at every valuation). *)
let header_data_width_is_layout (q : Qec_ast.qec_file) (f : S.sys_file) : bool =
  let w = fold f.S.ftotals.S.t_data and total = data_layout_total q in
  (match lit_diff w total with Some d -> d = 0 | None -> false) || Sysc_prove.equal w total

type round_block_counts =
  { rb_data_extent : int     (* data calls inside a data family's extent: b = base + k*n, 0 <= k < count *)
  ; rb_data_aligned : int    (* data calls block-aligned only, in a data register of the helper's code alone *)
  ; rb_held : int            (* logical-ancilla calls on one encoded block the unit holds *)
  ; rb_routed : int          (* calls of planar round helpers that route every gate: not exempt, not read *)
  ; rb_unproved : (string * string) list   (* (helper, the first call of it that is not proved) *)
  ; rb_partial : bool }      (* only the named units were read (a tool): never an acceptance *)

(* Does round helper [g]'s listing body use the exemption?  L1's own walk of it with the
   exemption allowed: a gate it passes without a completed route.  A body the walk refuses
   counts as using it (L1 refuses it too).  A helper with a check that is not a face of one
   planar patch of its block never does. *)
let uses_exemption ~(machine : M.t) ~(code : Code.block) (f : S.sys_file) (g : S.gadget) : bool =
  Sysc_expand.is_round_helper g.S.gname && Sysc_expand.local_round code g.S.gname &&
  let used = ref false in
  (try walk_line ~local:(round_local ~local_rounds:true code g.S.gname) ~on_exempt:(fun () -> used := true)
         machine g.S.gname (flatten g.S.gname (S.gadget_body_for_export ~gadgets:f.S.gadgets g)) (fun _ -> ())
   with Refusal _ -> used := true);
  !used

(* A name L2b makes for a loop, new where it is put: [base], or the first of `base_2`, `base_3`,
   ... that no expression of [among] mentions ([not_new] counts the times [base] was taken).  Two
   trips of a loop, or two statements' copies of one loop, under one name would be one variable
   to the prover, which would then prove them apart from nothing: the name is tested, not
   assumed. *)
let made_name (not_new : int ref) (base : string) (among : idx list) : string =
  let mentioned n = List.exists (fun e -> List.mem n (Sysc_ir.expr_vars e)) among in
  if not (mentioned base) then base else begin
    incr not_new;
    let rec next k = let n = Printf.sprintf "%s_%d" base k in if mentioned n then next (k + 1) else n in
    next 2
  end

(* `div-blocks`: a block argument (x / m) * n, in a family of [count] blocks of size n at base 0, is
   one of its blocks when x < count * m: x / m < count, so its window [(x / m) * n, (x / m + 1) * n)
   is block-aligned and inside the family.  The prover cannot reach this through the quotient.
   A logical index read through the logicals per block (a yoked stream-in: the logical at `base + k`
   of a block of 194, Gidney2025 F30). *)
let div_blocks = ref false

(* `site-blocks`: L2b also reads a formal every call of its gadget passes one literal (G25 F30) *)
let site_blocks = ref false
let divided_block ~(geq : idx -> idx -> bool) ~(n : int) (b : idx) (base : idx) (count : idx) : bool =
  !div_blocks && fold base = Lit 0
  && (match fold b with
      | Mul (Div (x, Lit m), Lit k) | Mul (Lit k, Div (x, Lit m)) when k = n && m > 0 ->
          geq (Mul (count, Lit m)) (Add (x, Lit 1))
      | _ -> false)

let round_blocks ?(only : string list option) ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) : round_block_counts =
  let data_extent = ref 0 and data_aligned = ref 0 and held = ref 0 and routed = ref 0 in
  let failed : (string * string) list ref = ref [] in
  (* SYSC_L2B_ALL=1 (diagnosis): every call that is not proved is printed, and the calls of a
     helper are read on after its first failure.  The verdict is the same: `rb_unproved` keeps the
     first failure of each helper.  The four counts are not those of a normal run after a failure
     (the later calls of that helper are read and counted); such a pass is never accepted. *)
  let diag_all = Sys.getenv_opt "SYSC_L2B_ALL" = Some "1" in
  let fail (helper : string) fmt =
    Printf.ksprintf (fun m -> if diag_all then prerr_endline ("[l2b all] " ^ m);
      if not (List.mem_assoc helper !failed) then failed := (helper, m) :: !failed) fmt in
  let trace = Sys.getenv_opt "SYSC_L2B_TRACE" = Some "1" in
  let c0 = Sysc_prove.empty () in
  (* the facts a >= b as a context: their normal forms in the empty context, and again in that
     context (where a subtraction the facts decide is exact, as it is in a goal); every fact of
     the second kind holds wherever the first ones do *)
  let st_ctx = ref 0.0 and st_n = ref 0 and st_geq = Array.make 4 0.0 and st_gn = Array.make 4 0 in
  (* [again]: one more reading of the facts under the context so far (a fact about `(a - b) - c`
     is exact only under a context that already reads the fact deciding `a - b` exactly) *)
  let mk_ctx ?(again = false) (facts : (idx * idx) list) : Sysc_prove.ctx =
    let t0 = Unix.gettimeofday () in incr st_n;
    Fun.protect ~finally:(fun () -> st_ctx := !st_ctx +. Unix.gettimeofday () -. t0) @@ fun () ->
    let seen = Hashtbl.create 16 in
    let add c p =
      let k = Sysc_prove.pkey p in
      if Sysc_prove.nonneg p || Hashtbl.mem seen k then c else (Hashtbl.replace seen k (); Sysc_prove.extend c p) in
    let under base c = List.fold_left (fun c (a, b) -> add c (Sysc_prove.psub (Sysc_prove.poly base a) (Sysc_prove.poly base b))) c facts in
    let c1 = under c0 c0 in
    let c2 = under c1 c1 in
    if again then under c2 c2 else c2 in
  let with_flag (r : bool ref) (v : bool) (k : unit -> bool) =
    let saved = !r in r := v; Fun.protect ~finally:(fun () -> r := saved) k in
  (* a - b a literal >= 0: as exact linear forms, or as the prover's normal forms in the empty
     context (which identify sums and products the printer spells differently) *)
  let lit_ge (a : idx) (b : idx) : bool =
    match lit_diff a b with
    | Some d -> d >= 0
    | None ->
        let d = Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b) in
        Sysc_prove.Mono.for_all (fun m _ -> m = []) d && Sysc_prove.nonneg d in
  (* a >= b with no proof search: the normal form of a - b has no negative coefficient (every
     atom is a natural number) *)
  let plain_ge (a : idx) (b : idx) : bool =
    lit_ge a b || Sysc_prove.nonneg (Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b)) in
  (* a literal lower bound of an expression: the constant of its normal form when no
     coefficient is negative (every atom is a natural number) *)
  let lower (e : idx) : int =
    let p = Sysc_prove.poly c0 (fold e) in
    if Sysc_prove.nonneg p then (match Sysc_prove.Mono.find_opt [] p with Some k -> k | None -> 0) else 0 in
  (* the costly facts only for a small goal without sums (their nested proofs grow with the
     sums' bodies: a time over table-driven trips) *)
  let small (a : idx) (b : idx) : bool =
    let d = Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b) in
    Sysc_prove.Mono.cardinal d <= 16
    && Sysc_prove.Mono.for_all (fun m _ -> List.for_all (fun k -> not (String.length k > 4 && String.sub k 0 4 = "{sum")) m) d in
  let rec reads_pow (e : idx) : bool = match e with
    | Pow _ -> true
    | Lit _ | Var _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> reads_pow a || reads_pow b
    | Arr (_, a) | TableMax (_, a) -> reads_pow a
    | IfLt (a, b, c, d) -> reads_pow a || reads_pow b || reads_pow c || reads_pow d
    | RecBand (a, b, c) -> reads_pow a || reads_pow b || reads_pow c
    | Sum (_, n, b) -> reads_pow n || reads_pow b in
  (* a >= b in a context, by tiers: the prover, plainly; then with every truncated subtraction
     kept a natural atom; then with its costly facts, and for a goal that reads a power of two
     once more with a fact times `2^e - 1` (`Sysc_prove.pow_products`: blocks laid out in k rows
     of `2^(k-1) - 1`, Gidney2025's `powerProductRelease`).  In the empty context, the prover's
     own retry *)
  let tiers (c : Sysc_prove.ctx) : (idx -> idx -> bool) list =
    if c == c0 then
      [ (fun a b -> Sysc_prove.geq a b)
      ; (fun a b -> small a b && with_flag Sysc_prove.strong true (fun () -> Sysc_prove.geq a b)) ]
    else
      [ (fun a b -> Sysc_prove.geq ~ctx:c a b)
      ; (fun a b -> with_flag Sysc_prove.use_monus_facts false (fun () -> Sysc_prove.geq ~ctx:c a b))
      ; (fun a b -> small a b && with_flag Sysc_prove.strong true (fun () ->
            Sysc_prove.geq ~ctx:c a b
            || ((reads_pow a || reads_pow b)
                && with_flag Sysc_prove.pow_products true (fun () -> Sysc_prove.geq ~ctx:c a b)))) ] in
  (* one of the goals a >= b, each in its context, at tier k *)
  let run (goals : (Sysc_prove.ctx * idx * idx) list) (k : int) : bool =
    List.exists (fun (c, a, b) -> match List.nth_opt (tiers c) k with
      | Some f -> let t0 = Unix.gettimeofday () in let r = f a b in
          st_geq.(k) <- st_geq.(k) +. Unix.gettimeofday () -. t0; st_gn.(k) <- st_gn.(k) + 1; r
      | None -> false) goals in
  let any_geq (goals : (Sysc_prove.ctx * idx * idx) list) : bool =
    List.exists (fun (_, a, b) -> lit_ge a b) goals || List.exists (run goals) [ 0; 1; 2 ] in
  let geq (c : Sysc_prove.ctx) (a : idx) (b : idx) : bool = any_geq [ (c, a, b) ] in
  (* time per kind of attempt (SYSC_L2B_STATS) *)
  let st_kind : (string, int * float) Hashtbl.t = Hashtbl.create 16 in
  let kind (k : string) (f : unit -> bool) : bool =
    let t0 = Unix.gettimeofday () in
    let r = f () in
    let n, s = Option.value ~default:(0, 0.0) (Hashtbl.find_opt st_kind k) in
    Hashtbl.replace st_kind k (n + 1, s +. Unix.gettimeofday () -. t0); r in
  (* the cheap attempts on a disjunction of goals, then the costly ones: in the full context
     and in the loops' facts alone (a smaller pool, within which the prover multiplies facts by
     atoms: `d*2^k >= 2^k` from d >= 1) *)
  let quick (goals : (Sysc_prove.ctx * idx * idx) list) : bool =
    List.exists (fun (_, a, b) -> lit_ge a b) goals || run goals 0 in
  (* the same, and which goal it proved (the same goals are put, in the same order) *)
  let quick_which (goals : (Sysc_prove.ctx * idx * idx) list) : int option =
    let find f = let rec go i = function [] -> None | g :: r -> if f g then Some i else go (i + 1) r in go 0 goals in
    match find (fun (_, a, b) -> lit_ge a b) with
    | Some i -> Some i
    | None -> find (fun g -> run [ g ] 0) in
  (* Space: an operation's range is above a window or below it, two goals of which one is asked
     for.  The side the operation was last proved on (the operation and the trip case; else the
     side of the attempt before) is put first: a goal that fails costs a search, one that holds
     does not, and the disjunction of the two has the same value in either order. *)
  let side_of : (int * string, bool) Hashtbl.t = Hashtbl.create 256 and side_last = ref false in
  let deep (goals : Sysc_prove.ctx -> (Sysc_prove.ctx * idx * idx) list) (ctx : Sysc_prove.ctx) (lean : Sysc_prove.ctx Lazy.t) : bool =
    run (goals ctx) 1
    || (let l = Lazy.force lean in run (goals l) 0 || run (goals l) 1 || run (goals l) 2)
    || run (goals ctx) 2 in
  (* a - b = n * P at every valuation the context allows, P an integer polynomial *)
  let congruent (c : Sysc_prove.ctx) (n : int) (a : idx) (b : idx) : bool =
    let a = fold a and b = fold b in
    (match lit_diff a b with Some d -> d mod n = 0 | None -> false)
    || Sysc_prove.prove ~depth:4 c (fun c ->
         let d = Sysc_prove.psub (Sysc_prove.poly c a) (Sysc_prove.poly c b) in
         (Sysc_prove.Mono.for_all (fun _ k -> k mod n = 0) d, [ d ])) in
  (* a goal in the context, else at every valuation (a fact the context adds can decide a
     subtraction into a form the prover relates less well: `2^(d - 1 + 1)` against
     `2*2^(d - 1)` where d >= 1) *)
  let geq' ctx a b = geq ctx a b || (ctx != c0 && geq c0 a b) in
  let congruent' ctx k a b = congruent ctx k a b || (ctx != c0 && congruent c0 k a b) in
  (* two expressions equal at every valuation: folded to one literal, or by the prover *)
  let same (a : idx) (b : idx) : bool =
    (match lit_diff (fold a) (fold b) with Some d -> d = 0 | None -> false) || Sysc_prove.equal a b in
  (* the data families in the program's declaration order (Qec_families.admit's layout):
     (code name, base, count) *)
  let families =
    let offset = ref (Lit 0) in
    List.filter_map (function
      | Qec_ast.FFam (ty, count, name) when name <> "LogicalAncilla" ->
          (match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
           | Some b ->
               let base = !offset in
               offset := fold (Add (base, Mul (count, Lit b.Code.n)));
               Some (ty, base, count)
           | None -> refusal "the program family `%s` has the undeclared code `%s`" name ty)
      | _ -> None) q.Qec_ast.prog_formals in
  let gadgets : (string, S.gadget) Hashtbl.t = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace gadgets g.S.gname g) f.S.gadgets;
  let gadget (callee : string) : S.gadget = match Hashtbl.find_opt gadgets callee with
    | Some g -> g
    | None -> refusal "a call of `%s`, which the listing does not define" callee in
  let bodies : (string, S.prog) Hashtbl.t = Hashtbl.create 64 in
  let body_of (g : S.gadget) : S.prog = match Hashtbl.find_opt bodies g.S.gname with
    | Some b -> b
    | None -> let b = S.gadget_body_for_export ~gadgets:f.S.gadgets g in Hashtbl.replace bodies g.S.gname b; b in
  (* a callee's formals bound to a call's arguments *)
  let bind (g : S.gadget) (args : idx list) : (string * idx) list =
    if List.length g.S.gformals <> List.length args then
      refusal "a call of `%s` passes %d arguments for %d formals" g.S.gname (List.length args) (List.length g.S.gformals);
    List.combine g.S.gformals args in
  let span_at (callee : string) (args : idx list) : idx =
    let g = gadget callee in fold (subst_idx (bind g args) g.S.gspan) in
  (* A formal every call of its gadget passes one literal, as an equality (G25 F30: a call that the streaming pass
     moved into a hot family, `cx(2, 4, 1) @ shift(4)`, names its window through its formals and its data base).
     A gadget runs only through its calls (`S.Call`, the listing's one way of running a gadget), so the fact holds
     wherever the unit runs; a gadget with no call reads none. *)
  let site_values : (string, (string * idx) list) Hashtbl.t Lazy.t = lazy begin
    let sites : (string, idx list) Hashtbl.t = Hashtbl.create 64 in
    let rec walk = function
      | S.Skip | S.Op _ -> ()
      | S.Seq (a, b) -> walk a; walk b
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> walk b
      | S.Case (_, arms) -> List.iter (fun (_, b) -> walk b) arms
      | S.Call (n, args, _) -> Hashtbl.add sites n (List.map fold args) in
    walk f.S.body;
    List.iter (fun (g : S.gadget) -> walk g.S.gbody) f.S.gadgets;
    let values = Hashtbl.create 64 in
    List.iter (fun (g : S.gadget) ->
        match Hashtbl.find_all sites g.S.gname with
        | [] -> ()
        | calls ->
            let fixed = List.filteri (fun i _ -> i < List.length g.S.gformals) g.S.gformals
              |> List.mapi (fun i x -> (i, x))
              |> List.filter_map (fun (i, x) ->
                  match List.map (fun args -> List.nth_opt args i) calls with
                  | Some (Lit v) :: rest when List.for_all (( = ) (Some (Lit v))) rest -> Some (x, Lit v)
                  | _ -> None) in
            Hashtbl.replace values g.S.gname fixed) f.S.gadgets;
    values end in
  (* a unit's carried precondition: its unconditional comparisons, as facts a >= b *)
  let requires_of (name : string) : (idx * idx) list =
    (if not !site_blocks then [] else
     List.concat_map (fun (x, v) -> [ (Var x, v); (v, Var x) ])
       (Option.value ~default:[] (Hashtbl.find_opt (Lazy.force site_values) name)))
    @
    match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) q.Qec_ast.gadgets with
    | None -> []
    | Some g -> List.concat_map (fun (cl : Requires.clause) -> match cl with
        | { Requires.qvars = []; premise = []; disj = [ a ] } ->
            let x = a.Requires.lhs and y = a.Requires.rhs in
            (match a.Requires.rel with
             | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
             | Requires.Le -> [ (y, x) ]
             | Requires.Eq -> [ (y, x); (x, y) ]
             | Requires.Ne -> [])
        | _ -> []) g.Qec_ast.grequires in
  (* a unit's quantified conjuncts with no premise and one comparison, `∀ v_1 < h_1 . ... . x REL y`:
     instantiated at the loops around a call (`instances`, in `calls` below) *)
  let quantified_of (name : string) : Requires.clause list =
    (* only sums, products, differences, quotients, remainders and powers of names and literals: a
       conjunct that reads a bounded sum is not instantiated (the substitution does not rename a
       sum's binder, so a term named like it would be captured), nor one with a table read *)
    let rec plain = function
      | Lit _ | Var _ -> true
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> plain a && plain b
      | _ -> false in
    match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) q.Qec_ast.gadgets with
    | None -> []
    | Some g -> List.filter (fun (cl : Requires.clause) ->
        cl.Requires.qvars <> [] && cl.Requires.premise = []
        && (match cl.Requires.disj with
            | [ a ] -> plain a.Requires.lhs && plain a.Requires.rhs
            | _ -> false)
        && List.for_all (fun (_, bound) -> plain bound) cl.Requires.qvars) g.Qec_ast.grequires in
  (* the helpers whose listing body uses the exemption *)
  let exempt : (string, bool) Hashtbl.t = Hashtbl.create 8 in
  let exempt_helper (callee : string) : bool = match Hashtbl.find_opt exempt callee with
    | Some r -> r
    | None -> let r = uses_exemption ~machine ~code f (gadget callee) in Hashtbl.replace exempt callee r; r in
  let anc (s : S.site) = match s.S.sreg with S.RAnc | S.RAncPatch | S.RSurg -> true | _ -> false in
  (* the listing's declaration of an encoded block: a request or release of one site that
     carries the patch tag (printed `patch`, Sys_ast.op_line) *)
  let tagged (o : S.op) = match o.S.sites with [ { S.spauli = Some _; _ } ] -> true | _ -> false in
  (* the ancilla ranges [lo, lo + len) an operation gives back: a release's site and count,
     and the sites of a `consumes` list *)
  let gives_back (o : S.op) : (idx * idx) list =
    let width (s : S.site) = match s.S.shi with None -> Lit 1 | Some h -> fold (Add (Sub (h, s.S.sidx), Lit 1)) in
    (match o.S.kind with
     | S.ReleaseAncilla count ->
         List.concat_map (fun (s : S.site) -> if not (anc s) then [] else
           (s.S.sidx, count) :: (match s.S.shi with
             | Some h when lit_diff (Add (h, Lit 1)) (Add (s.S.sidx, count)) <> Some 0 -> [ (s.S.sidx, width s) ]
             | _ -> [])) o.S.sites
     | _ -> [])
    @ List.filter_map (fun (s : S.site) -> if anc s then Some (s.S.sidx, width s) else None) (o.S.consumes @ o.S.work) in
  (* a release that prints no ancilla site: which ancillas it gives back is not read *)
  let gives_anything (o : S.op) : bool = match o.S.kind with
    | S.ReleaseAncilla _ -> not (List.exists anc o.S.sites)
    | _ -> false in
  (* the printed site [sidx : shi] is exactly [count] qubits wide (N3) *)
  let site_is (s : S.site) (count : idx) : bool = match s.S.shi with
    | Some h -> same (Add (h, Lit 1)) (Add (s.S.sidx, count))
    | None -> same count (Lit 1) in
  let loop_facts v lo hi = [ (Var v, lo); (hi, Add (Var v, Lit 1)) ] in
  let arm_facts sel k =
    [ (sel, Lit k); (Lit k, sel) ]
    @ (match fold sel, k with
       | Sub (Lit 1, Sub (Lit 1, x)), 1 -> [ (x, Lit 1) ]
       | Sub (Lit 1, Sub (Lit 1, x)), 0 -> [ (Lit 0, x) ]
       | _ -> []) in
  (* ---- what a call may give back: per unit, ranges [lo, hi) over its formals ----
     Every range the unit's body gives back (its releases and `consumes`, and its callees'
     ranges at their arguments) is either `f + k .. f + k'` for a formal f and literals, kept
     per formal, or is proved inside the unit's own ancilla frame [rv_anc, its header's
     ancilla extent).  A unit that calls itself gives back inside its frame alone, by
     induction on the depth of its calls: every range of its body, and the frame of every
     self call at its arguments, is proved inside the frame.  None: not summarized (a unit
     without a frame that needs one, a range not proved inside it, a cycle of several units,
     a rebound name). *)
  let summaries : (string, (idx * idx) list option) Hashtbl.t = Hashtbl.create 16 in
  let rec summary (stack : string list) (name : string) : (idx * idx) list option =
    match Hashtbl.find_opt summaries name with
    | Some s -> s
    | None when List.mem name stack -> None
    | None ->
        let g = gadget name in
        let formals = g.S.gformals in
        let frame = if List.mem Sysc_alloc.frame_anc formals
          then Some (Var Sysc_alloc.frame_anc, g.S.gtotals.S.t_anc) else None in
        let unknown = ref false and self = ref false in
        let need : ((idx * idx) list * idx * idx) list ref = ref [] in
        let rec walk scope facts = function
          | S.Skip -> ()
          | S.Seq (a, b) -> walk scope facts a; walk scope facts b
          | S.Op o ->
              if gives_anything o then unknown := true;
              List.iter (fun (lo, len) -> need := (facts, lo, fold (Add (lo, len))) :: !need) (gives_back o)
          | S.ForRange (v, lo, hi, _, b) ->
              if List.mem v scope then unknown := true;
              walk (v :: scope) (loop_facts v lo hi @ facts) b
          | S.Guard (_, b) | S.GuardNot (_, b) -> walk scope facts b
          | S.Case (sel, arms) -> List.iter (fun (k, b) -> walk scope (arm_facts sel k @ facts) b) arms
          | S.Call (h, args, _) when h = name ->
              self := true;
              (match frame with
               | Some (lo, hi) -> let env = bind g args in need := (facts, subst_idx env lo, subst_idx env hi) :: !need
               | None -> unknown := true)
          | S.Call (h, args, _) ->
              (match summary (name :: stack) h with
               | None -> unknown := true
               | Some hs -> let env = bind (gadget h) args in
                   List.iter (fun (lo, hi) -> need := (facts, subst_idx env lo, subst_idx env hi) :: !need) hs) in
        walk (formals @ f.S.params) [] (body_of g);
        let result =
          if !unknown then None else begin
            let per : (string, int * int) Hashtbl.t = Hashtbl.create 4 in
            let direct (_, lo, hi) =
              if !self then false else
              match List.find_map (fun fm -> match lit_diff lo (Var fm), lit_diff hi (Var fm) with
                  | Some a, Some z -> Some (fm, a, z) | _ -> None) formals with
              | Some (fm, a, z) ->
                  let a0, z0 = Option.value ~default:(a, z) (Hashtbl.find_opt per fm) in
                  Hashtbl.replace per fm (min a a0, max z z0); true
              | None -> false in
            let rest = List.filter (fun x -> not (direct x)) !need in
            let hulls = Hashtbl.fold (fun fm (a, z) acc -> (fold (Add (Var fm, Lit a)), fold (Add (Var fm, Lit z))) :: acc) per [] in
            if rest = [] then Some hulls else
            match frame with
            | None -> None
            | Some (flo, fhi) ->
                let req = requires_of name in
                let ctxs : ((idx * idx) list * Sysc_prove.ctx) list ref = ref [] in
                let ctx_of facts = match List.find_opt (fun (k, _) -> k == facts) !ctxs with
                  | Some (_, c) -> c
                  | None -> let c = mk_ctx (facts @ req) in ctxs := (facts, c) :: !ctxs; c in
                if List.for_all (fun (facts, lo, hi) ->
                    let c = ctx_of facts in geq' c lo flo && geq' c fhi hi) rest
                then Some ((flo, fhi) :: hulls) else None
          end in
        if trace then Printf.eprintf "[l2b] what `%s` may give back: %s\n%!" name (match result with
          | None -> "not summarized"
          | Some hs -> "[" ^ String.concat "; " (List.map (fun (lo, hi) -> pp lo ^ " .. " ^ pp hi) hs) ^ "]");
        Hashtbl.replace summaries name result; result in
  (* N5: a name of L2b's reserved form anywhere in the listing: a file parameter, the program
     header, and of every gadget its formals, its header's frame and span, its loop binders,
     and every numeric field of its body (times, counts, sites, workspaces, record bands, loop
     bounds and periods, selectors, call arguments: Sys_ast.map_indices visits them all).  L2b
     reads callees' spans, frames and bodies, so the guard is on the whole listing: with such
     a name no unit proves anything. *)
  let listing_reserved : string option =
    let hit = ref None in
    let name v = if !hit = None && Sysc_expand.has_prefix "rv_l2b" v then hit := Some v in
    let ex (e : idx) = List.iter name (Sysc_ir.expr_vars e) in
    let rec binders = function
      | S.ForRange (v, _, _, _, b) -> name v; binders b
      | S.Seq (a, b) -> binders a; binders b
      | S.Guard (_, b) | S.GuardNot (_, b) -> binders b
      | S.Case (_, arms) -> List.iter (fun (_, b) -> binders b) arms
      | _ -> () in
    let unit_names (formals : string list) (tot : S.totals) (span : idx) (body : S.prog) =
      List.iter name formals;
      List.iter ex [ tot.S.t_data; tot.S.t_anc; tot.S.t_c; tot.S.t_syn; span ];
      binders body;
      ignore (S.map_indices (fun e -> ex e; e) body) in
    List.iter name f.S.params;
    List.iter (fun (g : S.gadget) -> unit_names g.S.gformals g.S.gtotals g.S.gspan g.S.gbody) f.S.gadgets;
    unit_names [] f.S.ftotals (Lit 0) f.S.body;
    !hit in
  (* B3: the listing's program header prints the data width of the `.qec` layout *)
  let header_ok = lazy (header_data_width_is_layout q f) in
  let layout_total = lazy (data_layout_total q) in
  (* The names L2b makes are numbered by the loop they stand for (its node in the unit, `F.Loop`):
     another statement's binder renamed apart `rv_l2br<node>_<binder>`, a loop's two trips
     `rv_l2bw<node>` and `rv_l2bd<node>`, the binder of the sum of a loop's steps
     `rv_l2bstep<node>`.  A node is a unit's own count, so the names made in a unit do not depend
     on the units read before it (they were numbered by a counter over the whole listing: an
     atom's number, and with it its place in the prover's order of atoms, moved with the order of
     reading), and the same two statements get the same facts every time they are compared.
     In one attempt a loop is renamed at most once (the call's own copy keeps the listing's
     binder) and has one pair of trips, and the listing has no name of these forms (B1), so the
     names are new where they are put: `made_name` tests that against the facts and scopes they
     join and takes another name if not ([not_new] counts it, printed with SYSC_L2B_STATS beside
     the names made: 0 on every listing so far).  A count above 0 is not an error, the attempt
     goes on under the other name; it is news, the first listing in which a loop is renamed
     twice in one attempt, and worth a word to whoever keeps this check (docs/codemap).  No
     table here or in the prover is keyed by a made name with a value its facts decide: `apart`,
     `lates`, `prefix_ctxs` and `instance_memo` are keyed by nodes, a context's memo is its own,
     and the prover's atom tables are functions of their keys. *)
  let made_names = ref 0 and not_new = ref 0 in
  let made base among = incr made_names; made_name not_new base among in
  let fact_exprs (facts : (idx * idx) list) : idx list = List.concat_map (fun (a, b) -> [ a; b ]) facts in
  (* the windows proved apart from an operation in space, and the trips proved in sequence *)
  let apart : (string, bool) Hashtbl.t = Hashtbl.create 256 in
  let unit_ name (formals : string list) (data_frame : idx) (body : S.prog) =
    let requires = requires_of name in
    (* every statement's scopes, outermost first: a loop (its node, binder, bounds, period), a
       dispatch arm (its dispatch's node, selector, arm) or a guard *)
    let module F = struct
      type frame = Loop of int * string * idx * idx * idx | Arm of int * idx * int | Guard of int
      (* an operation that may give ancillas back: its node, its scopes, its ranges
         (lo, length; None: anything), its start and its duration (None: not known) *)
      type event = { eid : int; eframes : frame list; eranges : (idx * idx) list option Lazy.t
                   ; eat : idx; edur : idx option; ewhat : string }
      type request = { qframes : frame list; qat : idx }
    end in
    let node = ref 0 in
    let calls = ref [] and requests = ref [] and batches = ref [] and events = ref [] in
    let rebound = ref listing_reserved in
    (* B1: every name L2b makes has the form rv_l2b...; a unit in which any name has that form
       (a formal, a parameter, a binder, a name an expression reads) proves nothing *)
    let reserved (es : idx list) =
      List.iter (fun e -> List.iter (fun v ->
        if Sysc_expand.has_prefix "rv_l2b" v && !rebound = None then rebound := Some v) (Sysc_ir.expr_vars e)) es in
    reserved (List.map (fun v -> Var v) (formals @ f.S.params));
    let site_exprs (ss : S.site list) = List.concat_map (fun (s : S.site) ->
      s.S.sidx :: (match s.S.shi with Some h -> [ h ] | None -> [])) ss in
    let rec walk scope frames = function
      | S.Skip -> ()
      | S.Seq (a, b) -> walk scope frames a; walk scope frames b
      | S.Op o ->
          reserved (o.S.at :: (match o.S.kind with S.RequestAncilla c | S.ReleaseAncilla c -> [ c ] | _ -> [])
                    @ site_exprs (o.S.sites @ o.S.work @ o.S.consumes));
          incr node;
          let fr = List.rev frames in
          (match o.S.kind, o.S.sites with
           | S.RequestAncilla count, [ s ] when anc s && tagged o && site_is s count ->
               requests := (fr, s.S.sidx, count, o.S.at) :: !requests
           | _ -> ());
          if gives_anything o then
            events := { F.eid = !node; eframes = fr; eranges = lazy None; eat = o.S.at; edur = Some (Lit 0)
                      ; ewhat = Printf.sprintf "`%s` without an ancilla site at %s ns" (S.opkind_pretty o.S.kind) (pp o.S.at) } :: !events;
          (match gives_back o with
           | [] -> ()
           | rs -> events := { F.eid = !node; eframes = fr; eranges = lazy (Some rs); eat = o.S.at
                             ; edur = (match o.S.kind with S.ReleaseAncilla _ -> Some (Lit 0) | _ -> None)
                             ; ewhat = Printf.sprintf "`%s` of ancilla[%s] at %s ns" (S.opkind_pretty o.S.kind)
                                 (String.concat ", " (List.map (fun (lo, len) -> pp lo ^ " +" ^ pp len) rs)) (pp o.S.at) } :: !events)
      | S.ForRange (v, lo, hi, per, b) ->
          if List.mem v scope && !rebound = None then rebound := Some v;
          reserved [ Var v; lo; hi; per ];
          incr node;
          let fr = F.Loop (!node, v, lo, hi, per) in
          (* a batched request: one tagged request per trip, from the first trip (P6's split) *)
          (match b with
           | S.Op ({ S.kind = S.RequestAncilla amount; S.sites = [ site ]; _ } as o)
             when fold lo = Lit 0 && anc site && tagged o && site_is site amount ->
               batches := (List.rev frames, fr, v, hi, amount, site.S.sidx, o.S.at) :: !batches
           | _ -> ());
          walk (v :: scope) (fr :: frames) b
      | S.Guard (_, b) | S.GuardNot (_, b) -> incr node; walk scope (F.Guard !node :: frames) b
      | S.Case (sel, arms) ->
          reserved [ sel ];
          incr node;
          let id = !node in
          List.iter (fun (k, b) -> walk scope (F.Arm (id, sel, k) :: frames) b) arms
      | S.Call (callee, args, at) ->
          reserved (at :: args);
          incr node;
          let fr = List.rev frames in
          calls := (fr, callee, args, at, !node) :: !calls;
          events := { F.eid = !node; eframes = fr
                    ; eranges = lazy (Option.map (fun hs ->
                        let env = bind (gadget callee) args in
                        List.map (fun (lo, hi) -> let lo = fold (subst_idx env lo) in (lo, fold (Sub (subst_idx env hi, lo)))) hs)
                        (summary [] callee))
                    ; eat = at; edur = Some (span_at callee args)
                    ; ewhat = Printf.sprintf "the call of `%s` at %s ns" callee (pp at) } :: !events in
    walk (formals @ f.S.params) [] body;
    let same_frame a b = match a, b with
      | F.Loop (i, _, _, _, _), F.Loop (j, _, _, _, _) | F.Guard i, F.Guard j -> i = j
      | F.Arm (i, _, k), F.Arm (j, _, l) -> i = j && k = l
      | _ -> false in
    (* the scopes two statements share, and what is left of each *)
    let rec split xs ys = match xs, ys with
      | x :: xs', y :: ys' when same_frame x y -> let s, a, b = split xs' ys' in (x :: s, a, b)
      | _ -> ([], xs, ys) in
    (* the other statement runs in a dispatch arm the call's own dispatch excludes: in one
       execution of that dispatch only (the same trip of every loop around it) *)
    let exclusive xs ys = match xs, ys with
      | F.Arm (i, _, k) :: _, F.Arm (j, _, l) :: _ -> i = j && k <> l
      | _ -> false in
    let facts_of frames = List.concat_map (function
      | F.Loop (_, v, lo, hi, _) -> loop_facts v lo hi
      | F.Arm (_, sel, k) -> arm_facts sel k
      | F.Guard _ -> []) frames in
    let is_loop = function F.Loop _ -> true | _ -> false in
    (* The unit's quantified conjuncts at the loops around a point.  Each variable v of a conjunct
       `∀ v < h . ...` takes a term proved below the bound (term + 1 <= h, under the scopes' own
       facts and the unconditional conjuncts): a binder of an enclosing loop, the first trip 0, or
       the last trip h - 1 (a peeled or unrolled trip has no binder in scope).  The conjunct's
       comparison at those terms is then a fact there, as `requires_of` gives the unquantified
       ones.  The conjunct speaks of the unit's formals and its own variables only, so a term is
       put for a variable and nothing else is renamed.  Every assignment is a prover call per
       variable: a conjunct with more than 64 assignments (terms to the power of its variables)
       is not instantiated. *)
    let quantified = quantified_of name in
    let instance_memo : (string, (idx * idx) list) Hashtbl.t = Hashtbl.create 16 in
    let instances ?(case : (idx * idx) list = []) (frames : F.frame list) : (idx * idx) list =
      if quantified = [] then [] else
      let binders = List.filter_map (function F.Loop (_, v, _, _, _) -> Some (Var v) | _ -> None) frames in
      let key = String.concat "," (List.map (function
        | F.Loop (i, _, _, _, _) -> "l" ^ string_of_int i
        | F.Guard i -> "g" ^ string_of_int i
        | F.Arm (i, _, k) -> Printf.sprintf "a%d:%d" i k) frames) in
      (* under the facts of a case (`cases_prove`) the instances are found afresh *)
      match (if case = [] then Hashtbl.find_opt instance_memo key else None) with
      | Some r -> r
      | None ->
          let ctx = mk_ctx (facts_of frames @ requires @ case) in
          let few (cl : Requires.clause) =
            let terms = List.length binders + 2 in
            List.fold_left (fun acc _ -> if acc > 64 then acc else acc * terms) 1 cl.Requires.qvars <= 64 in
          let r = List.concat_map (fun (cl : Requires.clause) ->
            if not (few cl) then [] else
            let rec assign env = function
              | [] ->
                  let at e = fold (subst_idx env e) in
                  (match cl.Requires.disj with
                   | [ a ] ->
                       let x = at a.Requires.lhs and y = at a.Requires.rhs in
                       (match a.Requires.rel with
                        | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
                        | Requires.Le -> [ (y, x) ]
                        | Requires.Eq -> [ (y, x); (x, y) ]
                        | Requires.Ne -> [])
                   | _ -> [])
              | (v, bound) :: rest ->
                  let h = fold (subst_idx env bound) in
                  List.concat_map (fun w ->
                    if geq' ctx h (Add (w, Lit 1)) then assign ((v, w) :: env) rest else [])
                    (binders @ [ Lit 0; fold (Sub (h, Lit 1)) ]) in
            assign [] cl.Requires.qvars) quantified in
          if case = [] then Hashtbl.replace instance_memo key r; r in
    (* The cases of the truncated subtractions in the bounds of the loops around a point.  A loop
       bound `min(K, E)` is printed with presences (`1 - (1 - (a - b))`); as a fact it bounds
       nothing until a - b is decided.  For the subtractions a - b of those bounds, inner ones
       first and at most three ([goal] is not tried with more), [goal] is proved in both cases of
       each, a >= b + 1 and b >= a (every natural valuation is in one), under the case's facts,
       which decide the subtraction where the bounds read it (`mk_ctx` reads the facts under one
       another, so a case of `(a - b) - c` is read under the case of `a - b`).  A presence
       `1 - e` is not a case of its own: it is 0 or 1 once e is decided. *)
    let cases_prove (frames : F.frame list) (goal : (idx * idx) list -> bool) : bool =
      let subs = ref [] in
      let rec walk = function
        | Sub (a, b) ->
            walk a; walk b;
            if a <> Lit 1 && not (List.mem (a, b) !subs) then subs := (a, b) :: !subs
        | Add (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> walk a; walk b
        | _ -> () in
      List.iter (function F.Loop (_, _, lo, hi, _) -> walk (fold lo); walk (fold hi) | _ -> ()) frames;
      let subs = List.rev !subs in
      subs <> [] && List.length subs <= 3 &&
      let rec go case = function
        | [] -> goal case
        | (a, b) :: rest -> go ((a, Add (b, Lit 1)) :: case) rest && go ((b, a) :: case) rest in
      go [] subs in
    let frame_exprs (frames : F.frame list) : idx list = List.concat_map (function
      | F.Loop (_, v, lo, hi, per) -> [ Var v; lo; hi; per ]
      | F.Arm (_, sel, _) -> [ sel ]
      | F.Guard _ -> []) frames in
    (* another statement's own scopes, with their binders renamed apart from the call's; [among]:
       the expressions the renamed scopes join *)
    let rename ~(among : idx list) (frames : F.frame list) : (string * idx) list * F.frame list =
      let among = among @ frame_exprs frames in
      List.fold_left (fun (env, acc) fr -> match fr with
        | F.Loop (i, v, lo, hi, per) ->
            let v' = made (Printf.sprintf "rv_l2br%d_%s" i v) (List.map snd env @ among) in
            let s e = subst_idx env e in
            ((v, Var v') :: env, acc @ [ F.Loop (i, v', s lo, s hi, subst_idx ((v, Var v') :: env) per) ])
        | F.Arm (i, sel, k) -> (env, acc @ [ F.Arm (i, subst_idx env sel, k) ])
        | F.Guard _ -> (env, acc @ [ fr ])) ([], []) frames in
    (* the offset of a trip within its loops, at least 0, and at most this *)
    let offset_max frames = List.fold_left (fun acc fr -> match fr with
      | F.Loop (_, v, lo, hi, per) ->
          if Sysc_ir.at_most_one lo hi then acc
          else if S.declared_step v per then
            Add (acc, Sum ("rv_l2bstep", Sub (hi, lo), subst_idx [ (v, Add (lo, Var "rv_l2bstep")) ] per))
          else Add (acc, Mul (Sub (Var v, lo), per))
      | _ -> acc) (Lit 0) frames in
    (* the offset of a trip within its loops, at least this *)
    let offset_min frames = List.fold_left (fun acc fr -> match fr with
      | F.Loop (_, v, lo, hi, per) ->
          if Sysc_ir.at_most_one lo hi || S.declared_step v per then acc
          else Add (acc, Mul (Sub (Var v, lo), per))
      | _ -> acc) (Lit 0) frames in
    (* the scopes of a statement from loop [id] inwards (the loop first), and those before it *)
    let rec from id = function
      | [] -> []
      | (F.Loop (i, _, _, _, _) :: _) as l when i = id -> l
      | _ :: rest -> from id rest in
    let rec before id = function
      | [] -> []
      | F.Loop (i, _, _, _, _) :: _ when i = id -> []
      | fr :: rest -> fr :: before id rest in
    let frame_ids frames = String.concat "," (List.map (function
      | F.Loop (i, _, _, _, _) | F.Guard i -> string_of_int i
      | F.Arm (i, _, k) -> Printf.sprintf "%d:%d" i k) frames) in
    let reads v e = List.mem v (Sysc_ir.expr_vars e) in
    (* an upper bound of e over a loop's range, free of its binder (Gexpr.bound_over, as C6's
       span check bounds an end over a loop) *)
    let over v lo hi e =
      if not (reads v e) then Some e else
      match Gexpr.bound_over ~v ~lo ~hi e with
      | Some b when not (reads v b) -> Some (fold b)
      | _ -> None in
    (* the latest end, over every trip of the scopes [frames] (outermost first; [outer]: the
       facts around them), of an operation that ends at [finish] in its own trip.  A loop of
       period P over [lo, hi): the bound of the end over the range, plus (hi - lo - 1) * P.  A
       declared trip clock: trip v starts at the sum C(v) of the steps before it, so when the
       end fits the trip's own step the loop ends by the sum of all its steps (C6's rule), and
       else by that sum plus the bound of the end. *)
    let latest (outer : (idx * idx) list) (frames : F.frame list) (finish : idx) : idx option =
      let rec go facts = function
        | [] -> Some (fold finish)
        | F.Arm (_, sel, k) :: rest -> go (arm_facts sel k @ facts) rest
        | F.Guard _ :: rest -> go facts rest
        | F.Loop (i, v, lo, hi, per) :: rest ->
            let facts' = loop_facts v lo hi @ facts in
            (match go facts' rest with
             | None -> None
             | Some e ->
                 if Sysc_ir.at_most_one lo hi then Some (fold (subst_idx [ (v, lo) ] e))
                 else if S.declared_step v per then begin
                   (* the binder of a sum, bound there and nowhere free: the same loop summed twice
                      is the same sum; a loop does not nest in itself, and its bounds and step are
                      the listing's, which has no name of this form (B1) *)
                   let u = Printf.sprintf "rv_l2bstep%d" i in
                   let total = Sum (u, Sub (hi, lo), subst_idx [ (v, Add (lo, Var u)) ] per) in
                   if geq (mk_ctx facts') per e then Some (fold total)
                   else Option.map (fun b -> fold (Add (b, total))) (over v lo hi e)
                 end else
                   Option.map (fun b -> fold (Add (b, Mul (Sub (Sub (hi, lo), Lit 1), per)))) (over v lo hi e)) in
      go outer frames in
    (* the latest end of a statement over the scopes it does not share with another one
       ([shared]: how many scopes they share), computed once *)
    let lates : (string, idx option) Hashtbl.t = Hashtbl.create 64 in
    let late (key : string) (frames : F.frame list) (shared : int) (finish : idx) : idx option =
      let key = Printf.sprintf "%s|%d" key shared in
      match Hashtbl.find_opt lates key with
      | Some r -> r
      | None ->
          let outer = List.filteri (fun i _ -> i < shared) frames and own = List.filteri (fun i _ -> i >= shared) frames in
          let r = latest (facts_of outer @ requires) own finish in
          Hashtbl.replace lates key r; r in
    (* the facts of a prefix of the call's scopes, as a context, by its length *)
    let prefix_ctxs : (string, Sysc_prove.ctx) Hashtbl.t = Hashtbl.create 16 in
    let prefix_ctx (frames : F.frame list) : Sysc_prove.ctx =
      let key = frame_ids frames in
      match Hashtbl.find_opt prefix_ctxs key with
      | Some c -> c
      | None -> let c = mk_ctx (facts_of frames @ requires) in Hashtbl.replace prefix_ctxs key c; c in
    (* an operation ends within the step of its own trip of loop [id] (plus [slack]): every
       later trip of that loop then starts after it.  In the operation's own scopes. *)
    let seq_key (key : string) (id : int) (slack : int) : string = Printf.sprintf "%s|seq|%s|%d|%d" name key id slack in
    let rec within_trip (key : string) (frames : F.frame list) (id : int) (finish : idx) (slack : int) : bool =
      (slack <> 0 && within_trip key frames id finish 0) ||
      let key = seq_key key id slack in
      match Hashtbl.find_opt apart key with
      | Some r -> r
      | None ->
          let r = match from id frames with
            | (F.Loop (_, v, lo, hi, per) as l) :: inner ->
                let facts = facts_of (before id frames @ [ l ]) @ requires in
                let ctx = mk_ctx (facts_of frames @ requires) in
                let step = fold (Add (per, Lit slack)) in
                let plain = [ (ctx, step, fold (Add (finish, offset_max inner))) ] in
                quick plain
                || (match latest facts inner finish with
                    | Some e ->
                        let c = mk_ctx facts in
                        any_geq ((c, step, e) :: (if reads v per then [] else match over v lo hi e with
                          | Some b -> [ (c, step, b) ] | None -> []))
                    | None -> false)
                || run plain 1 || run plain 2
            | _ -> false in
          Hashtbl.replace apart key r; r in
    (* `within_trip key _ id _ slack` is already answered, with true, for every slack: its answer
       without slack is kept and is true (the first thing `within_trip` reads).  No goal is put. *)
    let within_trip_known (key : string) (id : int) : bool =
      Hashtbl.find_opt apart (seq_key key id 0) = Some true in
    let go (cframes, callee, args, at, cid) =
      match Sysc_expand.round_helper_info callee with
      | Some k when Sysc_expand.local_round code callee ->
          if not (exempt_helper callee) then incr routed
          else if List.mem_assoc callee !failed && not diag_all then ()
          else begin
          let n = (Sysc_expand.helper_code code callee).Code.n in
          let b = match args with b :: _ -> fold b
            | [] -> refusal "%s: a call of `%s` has no block argument" name callee in
          let window = Printf.sprintf "%s: `%s(%s, ...)`" name callee (pp b) in
          match !rebound with
          | Some v -> fail callee "%s: the name `%s` is rebound in scope or has L2b's reserved form (rv_l2b...) somewhere in the listing, so no fact is read" window v
          | None ->
          let cfacts = facts_of cframes @ requires in
          let cctx = mk_ctx cfacts in
          (* [lo, lo + c) holds the window, block-aligned *)
          let aligned ctx (lo : idx) (c : idx) =
            congruent' ctx n b lo && geq' ctx b lo && geq' ctx (Add (lo, c)) (Add (b, Lit n)) in
          if not k.Sysc_expand.hport then begin
            let hc = (Sysc_expand.helper_code code callee).Code.name in
            let fams = if families = [] then [ (hc, Lit 0, Lit 0) ] else families in
            let uniform = List.for_all (fun (ty, _, _) -> ty = hc) fams in
            let mine = List.filter (fun (ty, _, _) -> ty = hc) fams in
            (* the data register's end in a layout of this code alone: n times the families' counts *)
            let total = List.fold_left (fun acc (_, _, count) -> Add (acc, Mul (count, Lit n))) (Lit 0) fams in
            if List.exists (fun (_, base, count) ->
                   aligned cctx base (Mul (count, Lit n))
                   || divided_block ~geq:(geq' cctx) ~n b base count) mine then incr data_extent
            (* In a layout of several codes only (there is no aligned-only verdict there, so these
               attempts can only turn a refusal into a proof): the unit's quantified conjuncts at
               the loops around the call, then the cases of those loops' bounds.  A layout of the
               helper's code alone goes on to the aligned-only verdict exactly as before. *)
            else if not uniform
                 && (let more = instances cframes in
                     let inside ctx = List.exists (fun (_, base, count) -> aligned ctx base (Mul (count, Lit n))) mine in
                     (more <> [] && inside (mk_ctx (cfacts @ more)))
                     || cases_prove cframes (fun case ->
                          inside (mk_ctx ~again:true (cfacts @ case @ instances ~case cframes))))
            then incr data_extent
            else if uniform && families <> [] && geq' cctx (Add (b, Lit n)) (Add (total, Lit 1)) then
              fail callee "%s does not name one block: its window [b, b + %d) is proved to end past the data register [0, %s) of the code `%s`" window n (pp (fold total)) hc
            else if uniform
                 && List.exists (fun (_, base, _) -> congruent' cctx n b base && (fold base = Lit 0 || geq' cctx b base)) mine
            then begin
              (* B3: "inside the register" is left to the VM's register bound, which is the
                 width the listing prints.  So the aligned-only verdict needs that width tied to
                 the `.qec`: the program header's data width equal to the families' total, and
                 the calling unit's own data frame (a gadget's header) proved not to exceed it. *)
              let lt = Lazy.force layout_total in
              if not (Lazy.force header_ok) then
                fail callee "%s is aligned only, and the listing's program header prints the data width %s, not proved equal to the data register %s of the `.qec` families" window
                  (pp (fold f.S.ftotals.S.t_data)) (pp lt)
              else if name <> "program" && not (geq' (mk_ctx requires) lt data_frame) then
                fail callee "%s is aligned only, and the unit's header prints the data frame %s, not proved within the data register %s of the `.qec` families" window
                  (pp (fold data_frame)) (pp lt)
              else incr data_aligned
            end
            else if uniform then
              fail callee "%s does not name one block: its block argument is not a data block base of the code `%s` (size %d)" window hc n
            else
              fail callee "%s does not name one block: its window [b, b + %d) is not proved to be a block inside a data family of the code `%s` (b = base + k*%d, 0 <= k < count)" window n hc n
          end else if (Sysc_expand.helper_code code callee).Code.name <> code.Code.name then
            (* a requested patch is a block of the file's code: the language gives every
               logical-ancilla block that code (Sysc_expand.code_of_family), and the listing
               prints no other for a `patch` request *)
            fail callee "%s does not name one encoded block the unit holds: the helper's code `%s` is not the code `%s` of the listing's patch requests" window
              (Sysc_expand.helper_code code callee).Code.name code.Code.name
          else begin
            let span = span_at callee args in
            (* the call's last end, in the trip of its own scopes *)
            let c_end_of cown = fold (Add (Add (at, offset_max cown), span)) in
            (* (a) the declared block requests around the call that hold the window and are
               complete by its start *)
            let enclosing oframes =
              let shared, _, oown = split cframes oframes in
              oown = [] && List.length shared = List.length oframes in
            let found =
              List.filter_map (fun (oframes, r, count, rat) ->
                  if enclosing oframes && congruent' cctx n count (Lit 0) && aligned cctx r count
                     && geq' cctx at (Add (rat, Lit machine.M.reset_ns))
                  then Some { F.qframes = oframes; qat = rat } else None) !requests
              @ List.filter_map (fun (oframes, fr, v, trips, amount, first, rat) ->
                  if not (enclosing oframes) then None else
                  let at0 e = fold (subst_idx [ (v, Lit 0) ] e) and at1 e = fold (subst_idx [ (v, Lit 1) ] e) in
                  match lit_diff (at1 first) (at0 first), fr with
                  | Some l, F.Loop (_, _, _, _, per) when l >= 1 ->
                      (* the batches of [r, r + count): trip v requests min(l, count - v*l) at r + v*l *)
                      let r = at0 first in
                      let step = Mul (Var v, Lit l) in
                      let trips_of count = Add (Sub (Lit 1, Sub (Lit 1, count)), Div (Sub (count, Lit 1), Lit l)) in
                      (* count from the trips of a literal loop, else the count the amount names *)
                      let named = function
                        | Sub (Lit l1, Sub (Lit l2, Sub (c, st))) when l1 = l && l2 = l && same st step -> Some c
                        | _ -> None in
                      let count = match named amount with Some c -> Some c | None -> named (fold amount) in
                      (match count with
                       | Some count
                         when same first (Add (r, step)) && same trips (trips_of count)
                              && congruent' cctx n count (Lit 0) && aligned cctx r count
                              (* the last batch is reset by the call's start *)
                              && geq' cctx at (Add (Add (rat, Mul (Sub (trips, Lit 1), per)), Lit machine.M.reset_ns))
                              && not (S.declared_step v per) ->
                           Some { F.qframes = oframes; qat = rat }
                       | _ -> None)
                  | _ -> None) !batches in
            (* (b) an operation that may give ancillas back, against the window and one request *)
            let undisturbed (rq : F.request) : string option =
              let bad = ref None in
              let ok = List.for_all (fun (x : F.event) ->
                  let shared, cown, oown = split cframes x.F.eframes in
                  let ranges = lazy (Lazy.force x.F.eranges) in
                  let nothing = lazy (Lazy.force ranges = Some []) in
                  (* a scope of the call's own that the window does not read and that surely runs
                     (a loop of literal bounds, lo < hi) adds no fact a result can depend on *)
                  let own_ids = frame_ids (List.filter (function
                    | F.Loop (_, v, lo, hi, _) ->
                        let runs = match fold lo, fold hi with Lit a, Lit z -> a < z | _ -> false in
                        List.mem v (Sysc_ir.expr_vars b) || not runs
                    | _ -> true) cown) in
                  let key case = Printf.sprintf "%s|%s|%d|%s|%d|%s|%s|%s" name callee n (pp b) x.F.eid case (frame_ids shared) own_ids in
                  (* the operation reads a binder of the call's own scopes that its own scopes do
                     not bind: a free name the call's facts would capture *)
                  let captured = lazy (
                    let binders = List.filter_map (function F.Loop (_, v, _, _, _) -> Some v | _ -> None) in
                    let own = binders x.F.eframes in
                    match List.filter (fun v -> not (List.mem v own)) (binders cown) with
                    | [] -> false
                    | theirs ->
                        let reads e = List.exists (fun v -> List.mem v (Sysc_ir.expr_vars e)) theirs in
                        reads x.F.eat || (match x.F.edur with Some d -> reads d | None -> false)
                        || (match Lazy.force ranges with
                            | Some rs -> List.exists (fun (lo, len) -> reads lo || reads len) rs | None -> false)) in
                  (* space, cached: every range of the operation apart from the window *)
                  let space case (ctx : Sysc_prove.ctx Lazy.t) lean (on : idx -> idx) (b' : idx) ~(deeply : bool) : bool option =
                    match Hashtbl.find_opt apart (key case) with
                    | Some r -> Some r
                    | None ->
                        (match Lazy.force ranges with
                         | None -> Hashtbl.replace apart (key case) false; Some false
                         | Some rs ->
                             let goals (lo, len) c = let lo = on lo and len = on len in
                               [ (c, lo, Add (b', Lit n)); (c, b', Add (lo, len)) ] in
                             let which = if case = "same" then "same" else "trip" in
                             let tried = Hashtbl.mem apart (key case ^ "|quick") in
                             let quick_sides r =
                               let below = Option.value ~default:!side_last (Hashtbl.find_opt side_of (x.F.eid, case)) in
                               let gs = goals r (Lazy.force ctx) in
                               match quick_which (if below then List.rev gs else gs) with
                               | Some i -> let below = if i = 1 then not below else below in
                                   Hashtbl.replace side_of (x.F.eid, case) below; side_last := below; true
                               | None -> false in
                             if not tried && kind ("space quick " ^ which) (fun () -> List.for_all quick_sides rs)
                             then (Hashtbl.replace apart (key case) true; Some true)
                             else begin
                               (* the quick attempt failed: not tried again for this window *)
                               Hashtbl.replace apart (key case ^ "|quick") false;
                               if not deeply then None
                               else begin
                                 let r = kind ("space deep " ^ which) (fun () ->
                                   List.for_all (fun r -> deep (goals r) (Lazy.force ctx) lean || any_geq (goals r c0)) rs) in
                                 Hashtbl.replace apart (key case) r; Some r
                               end
                             end) in
                  let same_trip () =
                    exclusive cown oown || Lazy.force nothing ||
                    let env, oown' = rename ~among:(fact_exprs cfacts) oown in
                    (* built when a goal is put to it: most operations are answered from `apart`
                       or by the plain comparison of the bounded times *)
                    let ctx = lazy (if oown' = [] then cctx else mk_ctx (cfacts @ facts_of oown')) in
                    let s e = subst_idx env e in
                    let xat = s x.F.eat in
                    let c_end = c_end_of cown in
                    let lean = lazy (mk_ctx (facts_of (List.filter is_loop (cframes @ oown')))) in
                    (* after the call's last end, or over before the request starts *)
                    let time c =
                      if x.F.eid = cid then [] else
                      (c, xat, c_end) :: (match x.F.edur with
                        | Some d -> [ (c, rq.F.qat, Add (Add (xat, offset_max oown'), s d)) ]
                        | None -> []) in
                    (* the same, with the latest end over every trip of the scopes that are
                       not shared (an end bounded over its loops, as C6 bounds a span) *)
                    let bounded c =
                      if x.F.eid = cid then [] else
                      let k = List.length shared in
                      (match late (Printf.sprintf "c%d" cid) cframes k (Add (at, span)) with
                       | Some e -> [ (c, xat, e) ] | None -> [])
                      @ (match x.F.edur with
                         | Some d -> (match late (Printf.sprintf "e%d" x.F.eid) x.F.eframes k (Add (x.F.eat, d)) with
                             | Some e -> [ (c, rq.F.qat, e) ] | None -> [])
                         | None -> []) in
                    (* without search; in the facts of the shared scopes alone (the ends read no
                       other binder); in all the facts *)
                    let bounded_plain = lazy (List.exists (fun (_, a, b) -> plain_ge a b) (bounded c0)) in
                    let bounded_quick = lazy (quick (bounded (prefix_ctx shared))) in
                    let bounded_deep = lazy (any_geq (bounded (Lazy.force ctx))) in
                    (* A disjunction, so its value does not depend on the order; the order is by what an
                       attempt costs when it fails and how often it holds (Gidney2025 accx and
                       GidneyEkera2021): after the quick space attempt, the bounded times in the
                       shared scopes' facts, space deeply, the bounded times in all the facts, and
                       last the times themselves (their quick attempt held for no operation of
                       either program and cost a search each) *)
                    kind "time bounded, plain" (fun () -> Lazy.force bounded_plain)
                    ||
                    (match space "same" ctx lean s b ~deeply:false with
                     | Some true -> true
                     | found ->
                         kind "time bounded, quick" (fun () -> Lazy.force bounded_quick)
                         || (found = None && space "same" ctx lean s b ~deeply:true = Some true)
                         || kind "time bounded, deep" (fun () -> Lazy.force bounded_deep)
                         || kind "time quick" (fun () -> quick (time (Lazy.force ctx)))
                         || kind "time deep" (fun () -> deep time (Lazy.force ctx) lean)) in
                  (* another trip of a loop both are in: the loop's trip w for the earlier of
                     the two, w + d (d >= 1) for the later; the scopes inside the loop are read
                     at their own trips *)
                  let other_trip l dir =
                    match l with
                    | F.Loop (lid, v, lo, hi, per) ->
                        Lazy.force nothing
                        ||
                        (* in sequence: the earlier one ends within its trip's step *)
                        let in_sequence () = kind "trip in sequence" (fun () -> match dir with
                            | `Later -> within_trip (Printf.sprintf "c%d" cid) cframes lid (Add (at, span)) (lower x.F.eat)
                            | `Earlier ->
                                List.exists (function F.Loop (i, _, _, _, _) -> i = lid | _ -> false) rq.F.qframes
                                && (match x.F.edur with
                                    | Some d -> within_trip (Printf.sprintf "e%d" x.F.eid) x.F.eframes lid (Add (x.F.eat, d)) (lower rq.F.qat)
                                    | None -> false)) in
                        let inner = List.tl (from lid shared) in
                        let outer = before lid shared in
                        (* the loop's two trips, new among the scopes and facts they join *)
                        let around = fact_exprs (facts_of outer @ requires) @ frame_exprs (l :: inner @ cown @ oown) in
                        let w = made (Printf.sprintf "rv_l2bw%d" lid) around in
                        let d = made (Printf.sprintf "rv_l2bd%d" lid) (Var w :: around) in
                        let later = Add (Var w, Var d) in
                        let vc, vr = match dir with `Later -> Var w, later | `Earlier -> later, Var w in
                        let on env = function
                          | F.Loop (i, x, lo, hi, per) -> F.Loop (i, x, subst_idx env lo, subst_idx env hi, subst_idx env per)
                          | F.Arm (i, sel, k) -> F.Arm (i, subst_idx env sel, k)
                          | fr -> fr in
                        let ec = [ (v, vc) ] and er = [ (v, vr) ] in
                        (* the call's scopes inside the loop, at its trip; the operation's, at
                           its trip, renamed apart *)
                        let cin = List.map (on ec) (inner @ cown) in
                        let dfacts = [ (Var d, Lit 1); (Var w, lo); (hi, Add (later, Lit 1)) ] in
                        let env1, renamed = rename ~among:(fact_exprs (facts_of outer @ facts_of cin @ requires @ dfacts))
                            (List.map (on er) (inner @ oown)) in
                        let sr e = subst_idx env1 (subst_idx er e) and sc e = subst_idx ec e in
                        let ctx = lazy (mk_ctx (facts_of outer @ facts_of cin @ requires @ facts_of renamed @ dfacts)) in
                        let lean = lazy (mk_ctx (facts_of (List.filter is_loop (outer @ cin @ renamed)) @ dfacts)) in
                        let trip x = if S.declared_step v per then None else Some (Mul (Sub (x, lo), per)) in
                        let b' = sc b and xat = sr x.F.eat in
                        let c_end = fold (Add (Add (Add (sc at, (match trip vc with Some o -> o | None ->
                            Sum ("rv_l2bstep", Sub (hi, lo), subst_idx [ (v, Add (lo, Var "rv_l2bstep")) ] per))),
                          offset_max cin), sc span)) in
                        let start = fold (Add (Add (xat, (match trip vr with Some o -> o | None -> Lit 0)), offset_min renamed)) in
                        let case = Printf.sprintf "%s%d" (match dir with `Later -> "+" | `Earlier -> "-") lid in
                        (* the operation, in an earlier trip, is over before the request of the call's
                           own trip starts (a request inside the loop: each trip has its own).  The
                           times are compared as printed, so a part both read cancels (a unit whose
                           times all start with one symbolic term), where `in_sequence` compares the
                           operation's end with a literal bound of the request's start *)
                        let before_request c = match dir, x.F.edur, trip vc, trip vr with
                          | `Earlier, Some dx, Some oc, Some ox
                            when List.exists (function F.Loop (i, _, _, _, _) -> i = lid | _ -> false) rq.F.qframes ->
                              let rq_in = List.map (on ec) (List.tl (from lid rq.F.qframes)) in
                              [ (c, fold (Add (Add (sc rq.F.qat, oc), offset_min rq_in)),
                                 fold (Add (Add (Add (xat, ox), offset_max renamed), sr dx))) ]
                          | _ -> [] in
                        let time c = (c, start, c_end) :: before_request c in
                        (* `in_sequence ()` is already known to hold (the call, or the operation, was
                           found to end within its trip's step for an operation before this one):
                           the space attempt, which is put first below and costs a search when it
                           fails, is not made.  The disjunction below has the same value. *)
                        let in_sequence_known = match dir with
                          | `Later -> within_trip_known (Printf.sprintf "c%d" cid) lid
                          | `Earlier ->
                              List.exists (function F.Loop (i, _, _, _, _) -> i = lid | _ -> false) rq.F.qframes
                              && x.F.edur <> None
                              && within_trip_known (Printf.sprintf "e%d" x.F.eid) lid in
                        in_sequence_known ||
                        (match space case ctx lean sr b' ~deeply:false with
                         | Some true -> true
                         | found ->
                             in_sequence ()
                             || kind "trip time quick" (fun () -> quick (time (Lazy.force ctx)))
                             || (found = None && space case ctx lean sr b' ~deeply:true = Some true)
                             || kind "trip time deep" (fun () -> deep time (Lazy.force ctx) lean))
                    | _ -> true in
                  let loops = List.filter (function
                    | F.Loop (_, _, lo, hi, _) -> not (Sysc_ir.at_most_one lo hi) | _ -> false) shared in
                  let case = ref "the same trip" in
                  let trip l dir =
                    other_trip l dir || (case := Printf.sprintf "%s trip of the loop over %s"
                      (match dir with `Later -> "a later" | `Earlier -> "an earlier")
                      (match l with F.Loop (_, v, _, _, _) -> v | _ -> "?"); false) in
                  let r = not (Lazy.force captured) && same_trip () && List.for_all (fun l -> trip l `Later && trip l `Earlier) loops in
                  if not r then begin
                    bad := Some (Printf.sprintf "%s (in %s)" x.F.ewhat !case);
                    if trace then begin
                      Printf.eprintf "[l2b]   %s: %s (%s) may give back a qubit of the window while it is held" window x.F.ewhat
                        (String.concat " / " (List.map (function
                           | F.Loop (_, v, lo, hi, per) -> Printf.sprintf "%s in [%s,%s) every %s" v (pp lo) (pp hi) (pp per)
                           | F.Arm (_, s, k) -> Printf.sprintf "case %s=%d" (pp s) k | F.Guard _ -> "guard") x.F.eframes));
                      prerr_newline () end
                  end;
                  r) (List.rev !events) in
              if ok then None else !bad in
            match found with
            | [] ->
                fail callee "%s does not name one encoded block the unit holds: no `request_ancilla ... patch` of a range of %d*Q ancillas around the call holds its window [b, b + %d) at a block boundary and is complete by the call's start" window n n
            | _ ->
                let reasons = List.map undisturbed found in
                if List.mem None reasons then incr held
                else fail callee "%s does not name one encoded block the unit holds: %s is not proved apart from its window [b, b + %d) in space, nor after the call's end, nor before the block's request" window
                    (match reasons with Some m :: _ -> m | _ -> "an operation") n
          end
          end
      | _ -> () in
    List.iter go (List.rev !calls) in
  let wanted n = match only with Some l -> List.mem n l | None -> true in
  List.iter (fun (g : S.gadget) -> if wanted g.S.gname then
    prof "L2b" g.S.gname (fun () -> unit_ g.S.gname g.S.gformals g.S.gtotals.S.t_data (body_of g))) f.S.gadgets;
  if wanted "program" then prof "L2b" "program" (fun () -> unit_ "program" [] f.S.ftotals.S.t_data f.S.body);
  if Sys.getenv_opt "SYSC_L2B_STATS" = Some "1" then
    (Printf.eprintf "[l2b stats] names made for loops %d, not new where put %d\n%!" !made_names !not_new;
     Printf.eprintf "[l2b stats] contexts %d (%.1f s); tier 0: %d (%.1f s), tier 1: %d (%.1f s), tier 2: %d (%.1f s)\n%!"
      !st_n !st_ctx st_gn.(0) st_geq.(0) st_gn.(1) st_geq.(1) st_gn.(2) st_geq.(2);
     List.iter (fun (k, (n, s)) -> Printf.eprintf "[l2b stats]   %-28s %6d  %8.1f s\n%!" k n s)
       (List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) st_kind [])));
  { rb_data_extent = !data_extent; rb_data_aligned = !data_aligned; rb_held = !held; rb_routed = !routed
  ; rb_unproved = List.rev !failed; rb_partial = only <> None }

(* What [round_blocks] reads, as a digest.  Of the listing: its parameters, gadgets, body and
   totals; not its header, its machine block or its contract block, nor its witness.  Of the .qec:
   its codes, its gadgets' names and requires and the program's formals.  The machine and the
   code.  And the state it reads outside its arguments: the file's codes (a round helper's name is
   read with them), `local-rounds`, explicit maintenance, the units' requires, the listing tables,
   the prover's three switches and the division switch its normal forms read
   (`Gexpr.tight_division`).  Two calls with equal digests read equal values, so their judgements
   are equal.  Marshal writes sharing, so two equal values that share differently have different
   digests: the comparison can only err towards judging again.  A value that cannot be marshalled
   has no digest. *)
let round_blocks_reads ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) : Digest.t option =
  let sorted tbl = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl []) in
  try Some (Digest.string (Marshal.to_string
    ( (f.S.params, f.S.gadgets, f.S.body, f.S.ftotals)
    , (q.Qec_ast.codes
      , List.map (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gname, g.Qec_ast.grequires)) q.Qec_ast.gadgets
      , q.Qec_ast.prog_formals)
    , (machine, code)
    , (!Sysc_expand.file_codes, !Sysc_expand.local_rounds, !Sysc_expand.explicit_maintenance
      , sorted Sysc_expand.unit_requires, sorted Sys_ast.listing_tables)
    , (!Sysc_prove.strong, !Sysc_prove.pow_products, !Sysc_prove.use_monus_facts, !Gexpr.tight_division) ) []))
  with Invalid_argument _ | Failure _ -> None

(* L2b's judgement of [f].  [kept]: a judgement already made, with the digest of what it read.
   When [f] reads the same (equal digests) that judgement is returned and the check does not run
   again; else, and whenever a diagnosis switch of the check is set, the check runs.  A partial
   judgement (a tool's) is never kept. *)
let round_blocks_or_kept ?(kept : (Digest.t * round_block_counts) option) ~(machine : M.t) ~(code : Code.block)
    (q : Qec_ast.qec_file) (f : S.sys_file) : round_block_counts * [ `Kept | `Judged ] =
  let diagnosis = List.exists (fun v -> Sys.getenv_opt v = Some "1")
      [ "SYSC_L2B_ALL"; "SYSC_L2B_TRACE"; "SYSC_L2B_STATS" ] in
  match kept with
  | Some (d, b) when not diagnosis && not b.rb_partial && round_blocks_reads ~machine ~code q f = Some d ->
      (b, `Kept)
  | _ -> (round_blocks ~machine ~code q f, `Judged)

(* ---- L2: the work the .qec demands ----

   A census per unit, read twice: from the `.qec` unit, by the definition of the templates
   (design 4.2, 4.5), and from the listing unit, by counting what it executes.  Each entry is
   a symbolic count over the unit's parameters: a loop sums its body over its range, a guard
   counts as taken on both sides, a dispatch counts the arm its selector names.

     rounds:data, rounds:port     calls of the round helpers; one entry per (code, phase):
                                  `rounds:data:<phase>` for a phase's helper, and in a
                                  multi-code file `rounds:data@<Code>[:<phase>]`, with `+`
                                  for rounds into invented bands (idle maintenance, re-encoding)
     decoded:syndrome, decoded:c  bits read by decodes of bands the .qec declares, per register
     decoded:syndrome+, decoded:c+  the same for bands the compiler invents (a re-encoding,
                                  idle maintenance, a cat check): above the unit's .qec extent
     magic:<state>                magic-state requests
     call:<unit>                  calls of each authored unit

   The listing's entry must be at least the demand's at every valuation (`Sysc_prove.geq`);
   the report says where it is equal and where it is more.  The demand is an upper bound of
   what the `.qec` requires: under `--maintenance explicit` an idle block is one not surely
   covered by the extraction.

   The demand is computed from the `.qec` and the declared codes only, never from P2's output.
   Explicit maintenance of a phased code: a period-1 phase runs every round of the extraction
   and a phase of period P ceil(rounds / P) rounds, each on the blocks the extraction does not
   surely cover for that phase; the decoded bits are those rounds times the phase's checks.
   In a multi-code file the idle rounds follow the scheduled span of the extraction: the rounds
   of the family's base round helper (its unphased helper, or its period-1 phase's, else the
   shortest phase's) that cover `rounds` rounds of the extraction's wall time, ceil(rounds *
   wall / span).  The demand takes `wall` from the `.qec`, the codes and the schedule alone:
   the sum of the scheduled spans (the `gspan` of the listing's own round helpers) of the
   helpers the extraction's slots run one after another (a slot under a symbolic presence
   counts as present, and each member of a family merge as one run of its helper), and `span`
   from the listing's helper of the family's base phase.  It never reads P2's counts.  The
   listing must be at least that; Sysc's C6 idle cadence (every compile) checks that the
   extraction as scheduled lasts no longer than that wall.  The report counts these entries
   (`cadence`).  A family whose base helper is absent from the listing keeps the part the
   `.qec` determines alone (its extraction's rounds, else one round), which an absent helper
   cannot meet. *)

type census = (string * idx) list

let cadd (a : census) (b : census) : census =
  List.fold_left (fun acc (k, v) ->
    match List.assoc_opt k acc with
    | Some x -> (k, fold (Add (x, v))) :: List.remove_assoc k acc
    | None -> (k, v) :: acc) a b
let cmap (f : idx -> idx) (c : census) : census = List.map (fun (k, v) -> (k, f v)) c
let call_key n = "call:" ^ n
let magic_key k = "magic:" ^ S.magic_state_pretty k

(* `invented base`: the band at `base` lies in the unit's invented frame. *)
(* Work under a guard runs only when the guard is taken: its census is kept apart, one key per
   enclosing guard, so the listing must do under as many guards what the .qec does under its
   own.  (Counting a guarded body as if taken on both sides would not see work moved under a
   guard.) *)
let under_guard (c : census) : census = List.map (fun (k, x) -> (k ^ "@guard", x)) c

(* The census entry of a round helper: its register, and its code and phase when its name
   carries them.  The unphased helpers of a single-code file keep `rounds:data`, `rounds:port`. *)
let round_key ~(port : bool) ~(code : string option) ~(phase : string option) : string =
  (if port then "rounds:port" else "rounds:data")
  ^ (match code with None -> "" | Some c -> "@" ^ c)
  ^ (match phase with None -> "" | Some p -> ":" ^ p)

(* Two loops that `distance-loops` made of one, `for lo <= v < min(hi, c)` and
   `for 0 <= w < hi - c`, the second doing at w what the first does at c + w (every entry of
   their censuses proved equal), are the one loop over [lo, hi) where lo <= c.  Their census is
   written as that loop's: the same count at every valuation, in the form the demand has (the
   prover reads a sum as an atom and does not split one over two ranges). *)
(* Where L2 is (development: the replay tool prints it every 30 s under SYSC_C6_STATS=1): the
   step, then the loop binders around the node the census reads *)
let l2_where : string list ref = ref []
let l2_count = ref 0
let at_step (what : string) (f : unit -> 'a) : 'a =
  Sysc_prove.check_deadline ();
  let saved = !l2_where in
  l2_where := what :: saved;
  Fun.protect ~finally:(fun () -> l2_where := saved) f

(* SYSC_L2_TRACE=FILE (development): the time of a census step *)
let census_trace (what : string) (f : unit -> 'a) : 'a =
  at_step what @@ fun () ->
  match Sys.getenv_opt "SYSC_L2_TRACE" with
  | None -> f ()
  | Some file ->
      let t0 = Unix.gettimeofday () in
      let r = f () in
      let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
      Printf.fprintf oc "census %s: %.2f s\n" what (Unix.gettimeofday () -. t0);
      close_out oc;
      r

let cut_loops_census (v1 : string) (lo1 : idx) (hi1 : idx) (c1 : unit -> census)
    (v2 : string) (lo2 : idx) (hi2 : idx) (c2 : unit -> census) : census option =
  census_trace ("cut loops " ^ v1 ^ "/" ^ v2) @@ fun () ->
  match fold lo2, fold hi2 with
  | Lit 0, Sub (hi, c) when fold hi1 = fold (Sub (hi, Sub (hi, c))) && Sysc_prove.geq c lo1 ->
      let c1 = c1 () and c2 = c2 () in
      let at k (cs : census) = Option.value ~default:(Lit 0) (List.assoc_opt k cs) in
      (* the second loop's binder is written into the first loop's entries: it must not already
         be a free name there or in the bounds (the same binder in both loops is its own) *)
      let fresh e = not (Gexpr.mentions v2 e) in
      if fresh c && fresh hi && fresh lo1 && (v1 = v2 || List.for_all (fun (_, x) -> fresh x) c1)
         && List.for_all (fun k ->
           Sysc_prove.equal (fold (subst_idx [ (v1, Add (c, Var v2)) ] (at k c1))) (at k c2))
           (List.sort_uniq compare (List.map fst c1 @ List.map fst c2))
      then Some (cmap (Sysc_prove.sum_range v1 lo1 hi) c1) else None
  | _ -> None

(* Two loops that `call-ranges` made of one: `for lo <= v < m` and `for m <= v < hi` over the same
   index, meeting at a bound m = min(H, b) for a literal b (the only form that pass prints),
   with lo <= m <= hi proved and every entry of their censuses proved equal.  They are the one
   loop over [lo, hi): the first sum ends where the second starts, and neither is empty by its
   bounds being out of order.  The merged loop (with the first's body) is counted in their
   place; a chain of ranges is merged pair by pair, each pair proved.  The order of the bounds is
   asked without a context, which is enough for what `call-ranges` prints: its loops start at 0
   (a first range [lo, min(H, b)) from a literal lo > 0 is out of order where H < lo, and would
   not be joined). *)
let range_pair (census_of : S.prog -> census) (a : S.prog) (b : S.prog) : S.prog option =
  match a, b with
  | S.ForRange (v1, lo1, hi1, step, b1), S.ForRange (v2, lo2, hi2, _, b2)
    when census_trace ("range bounds " ^ v1) (fun () -> v1 = v2 && fold lo2 = fold hi1
         && (match fold hi1 with Sub (h, Sub (h', Lit _)) -> h = h' | _ -> false)
         && not (List.mem v1 (Sysc_ir.expr_vars lo1)) && not (List.mem v1 (Sysc_ir.expr_vars hi1))
         && not (List.mem v1 (Sysc_ir.expr_vars hi2))
         && Sysc_prove.geq hi1 lo1 && Sysc_prove.geq hi2 hi1) ->
      let c1 = census_of b1 and c2 = census_of b2 in
      let at k (cs : census) = Option.value ~default:(Lit 0) (List.assoc_opt k cs) in
      if census_trace ("range pair " ^ v1) (fun () -> List.for_all (fun k -> Sysc_prove.equal (at k c1) (at k c2))
           (List.sort_uniq compare (List.map fst c1 @ List.map fst c2)))
      then Some (S.ForRange (v1, lo1, hi2, step, b1)) else None
  | _ -> None

(* the census of a listing body by node: a body is a tree whose loops the checks below read more
   than once (a pair of loops is read for the join, then again as two parts) *)
module ProgNodes = Hashtbl.Make (struct type t = S.prog let equal = ( == ) let hash = Hashtbl.hash end)

let listing_census ~(invented : S.creg -> idx -> bool) (p : S.prog) : census =
  let memo = ProgNodes.create 64 in
  (* consecutive ranges of one loop (`call-ranges`) joined, whichever way the sequence nests: the
     sequence with the pair replaced by the one loop.  The last pair asked is kept, so that the
     arm below does not make the pair's proofs twice. *)
  let asked : (S.prog * S.prog * S.prog option) option ref = ref None in
  let rec ranges (a : S.prog) (b : S.prog) : S.prog option =
    match !asked with
    | Some (a', b', r) when a' == a && b' == b -> r
    | _ ->
        let r = match a, b with
          | _, S.Seq (b1, rest) when (match a, b1 with S.ForRange _, S.ForRange _ -> true | _ -> false) ->
              Option.map (fun m -> S.Seq (m, rest)) (range_pair go a b1)
          | S.Seq (pre, a1), _ when (match a1, b with S.ForRange _, S.ForRange _ -> true | _ -> false) ->
              Option.map (fun m -> S.Seq (pre, m)) (range_pair go a1 b)
          | S.ForRange _, S.ForRange _ -> range_pair go a b
          | _ -> None in
        asked := Some (a, b, r); r
  and go (p : S.prog) : census = match ProgNodes.find_opt memo p with
    | Some c -> c
    | None -> let c = go_node p in ProgNodes.add memo p c; c
  and go_node (p : S.prog) : census = match p with
    | S.Skip -> []
    | S.Seq (a, b) when (match ranges a b with Some _ -> true | None -> false) ->
        go (Option.get (ranges a b))
    | S.Seq (a, b) ->
        (* two adjacent loops that are one loop cut by `distance-loops`; any other sequence, and
           a pair not proved to be one, is the sum of its two parts as before *)
        let cut = match a, b with
          | S.ForRange (v1, lo1, hi1, _, b1), S.ForRange (v2, lo2, hi2, _, b2) ->
              cut_loops_census v1 lo1 hi1 (fun () -> go b1) v2 lo2 hi2 (fun () -> go b2)
          | S.ForRange (v1, lo1, hi1, _, b1), S.Seq (S.ForRange (v2, lo2, hi2, _, b2), rest) ->
              Option.map (fun c -> cadd c (go rest))
                (cut_loops_census v1 lo1 hi1 (fun () -> go b1) v2 lo2 hi2 (fun () -> go b2))
          | _ -> None in
        (match cut with Some c -> c | None -> cadd (go a) (go b))
    | S.Op o ->
        (match o.S.kind with
         | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ ->
             List.fold_left (fun acc (r : S.rec_band) ->
               let k = match r.S.rreg with
                 | S.CSyn | S.CSeam -> "decoded:syndrome"
                 | S.CRec | S.CScratch -> "decoded:c"
                 | S.CSrc _ -> refusal "a decode reads the source record register" in
               cadd acc [ ((if invented r.S.rreg r.S.rbase then k ^ "+" else k), r.S.rlen) ]) [] o.S.reads
         | S.RequestMagic k -> [ (magic_key k, Lit 1) ]
         | _ -> [])
    | S.ForRange (v, lo, hi, _, b) ->
        let c = at_step ("loop " ^ v) (fun () -> go b) in
        at_step ("sum over " ^ v) (fun () -> cmap (Sysc_prove.sum_range v lo hi) c)
    | S.Guard (_, b) | S.GuardNot (_, b) -> under_guard (go b)
    | S.Case (sel, arms) when Sys_ast.record_case sel arms <> None ->
        (* a record case (`record-cases`): its arms are the two guards of the source, each counted as taken,
           as the source's census counts them *)
        List.fold_left (fun acc (_, b) -> cadd acc (go b)) [] arms
    | S.Case (sel, arms) ->
        List.fold_left (fun acc (j, b) ->
          cadd acc (cmap (fun x -> fold (Mul (Qec_ast.idx_equal sel (Lit j), x))) (go b))) [] arms
    | S.Call (n, args, _) ->
        (match Sysc_expand.round_helper_info n with
         | Some k ->
             let key = round_key ~port:k.Sysc_expand.hport ~code:k.Sysc_expand.hcode ~phase:k.Sysc_expand.hphase in
             (* multi-code: a round into an invented syndrome band (above the unit's .qec
                extent) is idle maintenance or a re-encoding, counted apart (`+`) *)
             let key = match k.Sysc_expand.hcode, args with
               | Some _, [ _; _; cbase ] when invented S.CSyn cbase -> key ^ "+"
               | _ -> key in
             [ (key, Lit 1) ]
         | None ->
             (match Hashtbl.find_opt Sysc_expand.lattice_block_units n with
              (* a lattice merge's round of blocks' own checks (Sysc_expand.expand_lattice_extract): a round
                 of each block the unit measures *)
              | Some ports -> List.map (fun port -> (round_key ~port ~code:None ~phase:None, Lit 1)) ports
              | None ->
                  if Sysc_expand.is_derived_helper n then []
                  else [ (call_key n, Lit 1) ])) in
  go p

type demand_env =
  { dunit : string                 (* the unit's name *)
  ; dcode : Code.block
  ; dfamily : string
  ; dcount : idx option          (* the blocks of the unit's data register *)
  ; dsynth : bool
  ; dfamilies : (string * Code.block * idx) list option
      (* a multi-code file: the unit's data families (its typed formals), each with its
         declared code and its blocks; None: a single-code file *)
  ; dspan : string -> int option (* the scheduled span (ns) of a round helper of the listing *)
  ; mutable dcadence : int       (* idle entries whose listing count follows the schedule *)
  ; mutable dseam : (Qec_ast.ltarget * string * Qec_ast.fan option) option }

(* ceil(a / p) for a period p *)
let ceil_div (a : idx) (p : idx) : idx =
  match fold p with Lit 1 -> a | p -> fold (Div (Add (a, Sub (p, Lit 1)), p))

let qec_census (e : demand_env) (p : Qec_ast.prog) : census =
  let multi = e.dfamilies <> None in
  let per_all = Lit (Code.check_count e.dcode) in
  (* the code of a factor's block: the file's one code; in a multi-code file its family's, and
     the encoded-ancilla code `dcode` for a LogicalAncilla block *)
  let code_of (f : Qec_ast.lfactor) : Code.block =
    match e.dfamilies, Qec_ast.lanc_code f.Qec_ast.lfam with
    (* a `LogicalAncilla@CODE` block is one of the declared code CODE *)
    | _, Some name ->
        (match Sysc_expand.find_code name with
         | Some c -> c
         | None when name = e.dcode.Code.name -> e.dcode
         | None -> refusal "the family `%s` names a code the file does not declare" f.Qec_ast.lfam)
    | Some fs, None when not (Sysc_expand.is_port f) ->
        (match List.find_opt (fun (n, _, _) -> n = f.Qec_ast.lfam) fs with
         | Some (_, c, _) -> c
         | None -> refusal "the factor family `%s` is not a declared family of its unit" f.Qec_ast.lfam)
    | _ -> e.dcode in
  let tag (c : Code.block) = if multi then Some c.Code.name else None in
  let checks (c : Code.block) (phase : string option) : int =
    try List.length (Code.phase_checks c phase) with Failure m -> refusal "%s" m in
  let rounds_key ?phase (f : Qec_ast.lfactor) =
    round_key ~port:(Sysc_expand.is_port f) ~code:(tag (code_of f)) ~phase in
  (* the entry of rounds the compiler adds (a re-encoding, idle maintenance): in a multi-code
     file apart from the extractions' own rounds (the listing side: a round into an invented band) *)
  let added key = if multi then key ^ "+" else key in
  (* `d` rounds of every check of the block's own code, and their decode *)
  let reencode ~port (c : Code.block) =
    let r = Lit (Code.rounds c) and per = Lit (Code.check_count c) in
    [ (added (round_key ~port ~code:(tag c) ~phase:None), r); ("decoded:syndrome+", fold (Mul (r, per))) ] in
  (* explicit maintenance of `blocks` idle blocks of code [c] over an extraction of `base`
     rounds of its base phase: every check each round, or each phase at its period *)
  let maintain (c : Code.block) ~(covers : string -> bool) ~(base : idx) ~(idle : idx) ~(all : idx) : census =
    match c.Code.phases with
    | [] ->
        [ (added (round_key ~port:false ~code:(tag c) ~phase:None), fold (Mul (base, idle)))
        ; ("decoded:syndrome+", fold (Mul (Mul (base, idle), Lit (Code.check_count c)))) ]
    | phases ->
        List.fold_left (fun acc (ph : Code.phase) ->
          let trips = ceil_div base ph.Code.period in
          let blocks = if covers ph.Code.pname then idle else all in
          cadd acc
            [ (added (round_key ~port:false ~code:(tag c) ~phase:(Some ph.Code.pname)), fold (Mul (trips, blocks)))
            ; ("decoded:syndrome+", fold (Mul (Mul (trips, blocks), Lit (checks c (Some ph.Code.pname))))) ])
          [] phases in
  let stmt (s : Qec_ast.stmt) : census = incr l2_count; match s with
    | Qec_ast.MergeOp (tgt, Some m) -> e.dseam <- Some (tgt, m.Qec_ast.mname, m.Qec_ast.mfan); []
    | Qec_ast.MergeBatch (ts, Some m) -> e.dseam <- Some (List.concat ts, m.Qec_ast.mname, None); []
    | Qec_ast.Split _ -> e.dseam <- None; []
    (* a premise (docs/design/PREMISE_LAYER.md) replaced this extraction, or this syndrome decode: no rounds *)
    | Qec_ast.Extract (_, Some st) when Hashtbl.mem Sysc_expand.premised (e.dunit, "merge:" ^ st.Qec_ast.eblk.Qec_ast.fam) -> []
    | Qec_ast.Decode (_, Some (Qec_ast.CSyn, b)) when Hashtbl.mem Sysc_expand.premised (e.dunit, "syndrome:" ^ pp (fold b.Qec_ast.lo)) -> []
    | Qec_ast.Extract (_, Some st) when Hashtbl.mem Sysc_expand.premised (e.dunit, "extract:" ^ pp (fold st.Qec_ast.edst.Qec_ast.lo)) -> []
    | Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), (Qec_ast.PFresh b | Qec_ast.PFreshOf (_, b)))
      when Hashtbl.mem Sysc_expand.premised (e.dunit, "prep:" ^ pp (fold b.Qec_ast.lo)) -> []
    | Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PLogical f)
      when Hashtbl.mem Sysc_expand.premised (e.dunit, "prep:" ^ f.Qec_ast.lfam ^ ":" ^ pp (fold f.Qec_ast.patch)) -> []
    | Qec_ast.Extract (rounds, site) ->
        let last_name, last_parents = match e.dseam with
          | Some (t, n, _) -> Some n, Some t | None -> None, None in
        (* a direct extraction of a declared data family of a multi-code file names that family *)
        let data_family = match e.dfamilies, site with
          | Some fs, Some st when List.exists (fun (n, _, _) -> n = st.Qec_ast.eblk.Qec_ast.fam) fs ->
              st.Qec_ast.eblk.Qec_ast.fam
          | _ -> e.dfamily in
        let plan = match Qec_extraction_targets.resolve ~data_family ~last_name ~last_parents site with
          | Ok p -> p | Error m -> refusal "%s" m in
        let slots, _ = Qec_extraction_targets.slots plan in
        (* the phase the extraction selects: its helper measures that phase's checks only *)
        let phase = match site with Some st -> st.Qec_ast.ephase | None -> None in
        (* on a merge's extraction, per parent: the phase where the parent's code declares
           phases, every check of an unphased parent (`Code.parent_phase`) *)
        let of_merge = match e.dseam, site with
          | Some (_, n, _), Some st -> st.Qec_ast.eblk.Qec_ast.fam = n
          | _ -> false in
        let phase_of (f : Qec_ast.lfactor) : string option =
          if not of_merge then phase
          else try Code.parent_phase (code_of f) phase with Failure m -> refusal "%s" m in
        let own = List.fold_left (fun acc (f, first, _) ->
          cadd acc [ (rounds_key ?phase:(phase_of f) f, fold (Mul (first, rounds))) ]) [] slots in
        let fan = match e.dseam, site with
          | Some (_, n, Some fn), Some st when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
          | _ -> None in
        let members = match fan with
          | Some fn ->
              (match site with
               | Some { Qec_ast.erange = Some (_, b); _ } ->
                   (* `over FAM[PLO, PHI)`: one round per block of the range, as the .qec states *)
                   [ (rounds_key ?phase:(phase_of fn.Qec_ast.ffactor) fn.Qec_ast.ffactor, fold (Mul (rounds, Sysc_expand.range_width b.Qec_ast.lo b.Qec_ast.hi))) ]
               | _ ->
              [ (rounds_key ?phase:(phase_of fn.Qec_ast.ffactor) fn.Qec_ast.ffactor,
                 fold (Mul (rounds, Sysc_prove.sum_range fn.Qec_ast.fbinder fn.Qec_ast.flo fn.Qec_ast.fhi
                                     (Sysc_expand.member_weight fn)))) ])
          | None -> [] in
        (* the blocks of family [fam] the extraction surely covers *)
        let sure fam = List.length (List.filter (fun ((f : Qec_ast.lfactor), first, _) ->
          not (Sysc_expand.is_port f) && fold first = Lit 1 && (not multi || f.Qec_ast.lfam = fam)) slots) in
        let covers ph = match phase with None -> true | Some q -> q = ph in
        let idle =
          if not !Sysc_expand.explicit_maintenance then [] else
          match e.dfamilies, e.dcount with
          | None, Some count ->
              let blocks = fold (Sub (count, Lit (sure e.dfamily))) in
              if e.dcode.Code.phases = [] then
                [ ("rounds:data", fold (Mul (rounds, blocks)))
                ; ("decoded:syndrome+", fold (Mul (Mul (rounds, blocks), per_all))) ]
              else maintain e.dcode ~covers ~base:rounds ~idle:blocks ~all:count
          | None, None -> []
          | Some fs, _ ->
              (* the round helpers the extraction itself runs, by census entry *)
              (* (the slots surely present: a slot under a symbolic presence, or a family
                 member under its mask, may not run) *)
              let run = List.filter_map (fun (f, first, _) ->
                  if fold first = Lit 1 then Some (rounds_key ?phase f) else None) slots in
              (* the extraction's wall time per round, as the schedule runs it: every slot's
                 round helper one after another (Sysc_expand.expand_extract_multi) *)
              let helper_of (f : Qec_ast.lfactor) =
                Sysc_expand.round_helper_name ?code:(tag (code_of f)) ~port:(Sysc_expand.is_port f) phase in
              let span_of name = match e.dspan name with
                | Some v -> v
                | None -> refusal "the idle maintenance of an extraction needs the scheduled span of the round \
                                   helper `%s`, which the listing does not have as a literal" name in
              let wall = fold (List.fold_left (fun acc (f, first, _) ->
                  if fold first = Lit 0 then acc else Add (acc, Lit (span_of (helper_of f))))
                (match fan with
                 | Some fn ->
                     Mul (fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)), Lit (span_of (helper_of fn.Qec_ast.ffactor)))
                 | None -> Lit 0) slots) in
              List.fold_left (fun acc (fam, (c : Code.block), count) ->
                (* the family's base round helper: its unphased one, or its period-1 phase's *)
                let base_key = match c.Code.phases with
                  | [] -> Some (round_key ~port:false ~code:(tag c) ~phase:None)
                  | phases ->
                      Option.map (fun (ph : Code.phase) ->
                          round_key ~port:false ~code:(tag c) ~phase:(Some ph.Code.pname))
                        (List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases) in
                (* the span of the helper that counts the base rounds: Sysc_expand.maintain_register's *)
                let base_span = match c.Code.phases with
                  | [] -> e.dspan (Sysc_expand.round_helper_name ~code:c.Code.name ~port:false None)
                  | phases ->
                      let spans = List.map (fun (ph : Code.phase) ->
                          (fold ph.Code.period,
                           e.dspan (Sysc_expand.round_helper_name ~code:c.Code.name ~port:false (Some ph.Code.pname)))) phases in
                      (match List.find_opt (fun (p, _) -> p = Lit 1) spans with
                       | Some (_, s) -> s
                       | None ->
                           if List.exists (fun (_, s) -> s = None) spans then None
                           else Some (List.fold_left (fun m (_, s) -> min m (Option.get s)) max_int spans)) in
                let base = match base_span with
                  | Some span ->
                      (* ceil(rounds * wall / span), written out here, not P2's function *)
                      if fold wall = Lit span then rounds
                      else fold (Div (Add (Mul (rounds, wall), Lit (span - 1)), Lit (max 1 span)))
                  | None ->
                      (match base_key with
                       | Some k when List.mem k run -> rounds
                       | _ -> fold (Sub (Lit 1, Sub (Lit 1, rounds)))) in      (* one round, when there is one *)
                let demand = maintain c ~covers ~base ~idle:(fold (Sub (count, Lit (sure fam)))) ~all:count in
                e.dcadence <- e.dcadence + List.length demand;
                cadd acc demand) [] fs in
        cadd (cadd own members) idle
    | Qec_ast.Decode (_, Some (reg, b)) ->
        [ ((match reg with Qec_ast.CSyn -> "decoded:syndrome" | Qec_ast.CRec -> "decoded:c"),
           fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo))) ]
    (* a surgery window's rounds: per round one call of each slot's round unit (Sysc_expand.extract_window) *)
    | Qec_ast.ExtractSurgery (w, rounds, _, _) ->
        List.map (fun (u, slots) -> (call_key u, fold (Mul (rounds, Lit slots))))
          (Option.value ~default:[] (Hashtbl.find_opt Sysc_expand.window_calls (e.dunit, w)))
    (* a surgery window's split decodes its readout band (Sysc_expand.split_window) *)
    | Qec_ast.SplitSurgery (_, _, _, b) -> [ ("decoded:c", fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo))) ]
    (* a fresh |Y+> is one factory request (Sysc_expand.request_state), with no rounds *)
    | Qec_ast.PrepState (Qec_ast.PSYPlus, Qec_ast.PFresh _) -> [ (magic_key 3, Lit 1) ]
    | Qec_ast.PrepState (_, Qec_ast.PFresh b) ->
        if Hashtbl.mem Sysc_expand.preps_before_merge (e.dunit, pp (fold b.Qec_ast.lo)) then []
        else reencode ~port:true e.dcode
    | Qec_ast.PrepState (_, Qec_ast.PFreshOf (code, b)) ->
        if Hashtbl.mem Sysc_expand.preps_before_merge (e.dunit, pp (fold b.Qec_ast.lo)) then []
        else reencode ~port:true (code_of (Qec_ast.block_factor (Qec_ast.lanc_of code) b.Qec_ast.lo))
    | Qec_ast.PrepState (_, Qec_ast.PLogical f) -> reencode ~port:false (code_of f)
    | Qec_ast.MeasLogical (f, b) ->
        if Sysc_expand.is_port f || Hashtbl.mem Sysc_expand.reads_before_reset (e.dunit, pp (fold b.Qec_ast.lo)) then []
        else reencode ~port:false (code_of f)
    | Qec_ast.Magic (k, count, _) ->
        [ (magic_key (match k with Qec_ast.MTState -> 0 | Qec_ast.MCczState -> 1 | Qec_ast.MAutoCczState -> 2), count) ]
    | Qec_ast.PpmRot { rneg; raxis; _ } when e.dsynth && raxis <> [] ->
        let kinds = List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind) raxis in
        let shape = Rotation_synthesis.shape kinds in
        (* a multi-code file: the walk of the axis' family (one family; P2 refuses an axis over two) *)
        let name = if Sysc_expand.is_multi ()
          then Rotation_synthesis.family_rotation_name rneg shape (List.hd raxis).Qec_ast.lfam
          else Rotation_synthesis.rotation_name rneg shape in
        [ (call_key name, Lit 1) ]
    | _ -> [] in
  let rec go (p : Qec_ast.prog) : census = match p with
    | Qec_ast.Skip -> []
    | Qec_ast.Stmt s -> stmt s
    | Qec_ast.Seq (a, b) -> let x = go a in let y = go b in at_step "add" (fun () -> cadd x y)
    | Qec_ast.ForRange (v, lo, hi, b) ->
        let seam = e.dseam in
        let c = at_step ("qec loop " ^ v) (fun () -> go b) in
        if e.dseam != seam then e.dseam <- None;
        at_step ("qec sum over " ^ v) (fun () -> cmap (Sysc_prove.sum_range v lo hi) c)
    (* an `expected_fixup` premise replaced this guarded correction *)
    | Qec_ast.Guard (_, b) when (match Sysc_expand.first_merge_name b with
        | Some n -> Hashtbl.mem Sysc_expand.premised (e.dunit, "fixup:" ^ n) | None -> false) -> []
    | Qec_ast.Guard (_, b) ->
        let seam = e.dseam in
        let c = go b in
        if e.dseam != seam then e.dseam <- None;
        under_guard c
    (* a `call` premise replaced this call (Sysc_expand.lower_premise_calls): no call of it in the listing *)
    | Qec_ast.Call (n, _) when Hashtbl.mem Sysc_expand.premised (e.dunit, "call:" ^ n) -> []
    | Qec_ast.Call (n, _) -> [ (call_key n, Lit 1) ] in
  go p

type demand_report =
  { units : int
  ; cadence : int                       (* idle entries of a multi-code file, checked as
                                           listing >= the .qec-only demand *)
  ; exact : int                         (* entries where the listing equals the demand *)
  ; more : (string * string * string * string) list   (* unit, entry, listing, demand *)
  ; unproved : (string * string * string * string) list
  ; unchecked : string list             (* compiler-introduced units with no .qec demand *)
  ; at_point : int }                    (* entries of `exact` and `more` proved at the
                                           parameter point only (`point-checks`) *)

(* `point-checks` (user decision 2026-10-27, Pinnacle): an L2 entry the symbolic proof leaves open
   within [l2_split_fuel] case splits is decided at the parameter point.  [l2_point_envs] gives each
   unit's environments there (Sysc_box.envs_of: one per instance the program calls, or their hull;
   Sysc sets it with C5's); the entry holds when, under every one of them, the lower end of the
   listing's interval is at least the upper end of the demand's (Sysc_box.eval: exact where every
   name has one value).  It then holds at the point, not at every parameter value. *)
let l2_point_envs : (string -> Sysc_box.env list) option ref = ref None
let l2_split_fuel = 64

(* Option `census-forms` (a check option): L2 reads the listing's census and the demand in one form,
   the nested presences simplified at every depth (`Sysc_prove.simp_presence_deep`) and then the
   literals and like terms of every sum collected (`Gexpr.norm`), both exact over the naturals.
   Pinnacle's pnLoop1: the listing's `1 - ((p - 1) + (1 - (1 - (1 - y))))` is the demand's
   presence p = `1 - (1 - y)`, and its `121 + (33 + (29 + x))` the demand's `183 + x`, inside sums
   the prover keys by their bodies; without the option it split on them for hours. *)
let census_forms = ref false
let census_form (e : idx) : idx = Gexpr.norm (Sysc_prove.simp_presence_deep (fold e))

(* `census-forms`, then: the summands the census and the demand share are removed before the proof
   (addition over the naturals is cancellative: c + x >= c + y iff x >= y, and so for =).  A product
   of names and literals with a sum is distributed first (exact), so that W1*(a + b) meets
   W1*a + W1*b.  The summands are compared as shared DAGs (`Gexpr.equal_shared`).  pnLoop1's
   `decoded:c`: a common summand of 517 KB over 127 bit-count presences, which the prover
   normalized for every case it split. *)
let census_terms (e : idx) : idx list =
  let rec small = function Lit _ | Var _ -> true | Mul (a, b) -> small a && small b | _ -> false in
  let is_sum = function Add _ -> true | _ -> false in
  let rec go (f : idx option) (e : idx) : idx list =
    let by k = Some (match f with None -> k | Some f -> Mul (f, k)) in
    match e with
    | Add (a, b) -> go f a @ go f b
    | Mul (k, s) when small k && is_sum s -> go (by k) s
    | Mul (s, k) when small k && is_sum s -> go (by k) s
    | Lit 0 -> []
    | e -> [ (match f with None -> e | Some k -> Mul (k, e)) ] in
  go None (fold e)
let cancel_common (listing : idx) (demand : idx) : idx * idx =
  let rec remove x = function
    | [] -> None
    | y :: r -> if Gexpr.equal_shared x y then Some r else Option.map (fun r -> y :: r) (remove x r) in
  let rest_l, rest_d = List.fold_left (fun (ls, ds) t -> match remove t ds with
    | Some ds -> (ls, ds)
    | None -> (t :: ls, ds)) ([], census_terms demand) (census_terms listing) in
  let sum l = List.fold_left (fun a b -> Add (a, b)) (Lit 0) l in
  (fold (sum (List.rev rest_l)), fold (sum rest_d))

(* A demand of 0 (work the compiler introduces, which the .qec does not name: Pinnacle's surgery
   rounds) is met by every listing, at every valuation: an index expression denotes a natural.  The
   entry is equal when the listing folds to 0, more otherwise (no normal form is computed: one of
   pnLoop1's took 100 s).  Before this rule the prover was asked listing >= 0 like any entry: on
   pnLoop1's census of surgery rounds (sums over 127 bit-count presences times table bits),
   minutes per entry and hours per unit. *)
let zero_demand (listing : idx) (demand : idx) : [ `Equal | `More ] option =
  if fold demand <> Lit 0 then None
  else if fold listing = Lit 0 then Some `Equal
  else Some `More

(* listing >= demand under every environment, with the hulls of both sides over them *)
let holds_at_point (envs : Sysc_box.env list) (listing : idx) (demand : idx) : bool * Sysc_box.itv * Sysc_box.itv =
  let ivs = List.map (fun env -> (Sysc_box.eval env listing, Sysc_box.eval env demand)) envs in
  let ok = envs <> [] && List.for_all (fun ((lh, _), (_, hw)) -> match hw with Some x -> lh >= x | None -> false) ivs in
  let hull l = match l with [] -> Sysc_box.top | x :: r -> List.fold_left Sysc_box.hull x r in
  (ok, hull (List.map fst ivs), hull (List.map snd ivs))

let demand ?only ~(code : Code.block) ~(data_family : string) ~(extent : idx * idx)
    (q : Qec_ast.qec_file) (f : S.sys_file) : demand_report =
  let synth = List.exists (fun (g : Qec_ast.gadget) -> Sysc_expand.has_prefix "synthItem" g.Qec_ast.gname) q.Qec_ast.gadgets in
  let count formals = List.find_map (function
    | Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals in
  let exact = ref 0 and more = ref [] and unproved = ref [] and cadence = ref 0 and at_point = ref 0 in
  (* a multi-code file (Qec_families.is_multi): each unit's typed data families, from its own
     formals, with the codes the file declares *)
  let families formals =
    if not (Qec_families.is_multi q) then None else
    Some (List.filter_map (function
      | Qec_ast.FFam (ty, c, v) when v <> "LogicalAncilla" ->
          (match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
           | Some b -> Some (v, b, c)
           | None -> refusal "the family `%s` has the undeclared code `%s`" v ty)
      | _ -> None) formals) in
  (* the scheduled span of a round helper of the listing (its gadget's `gspan`, a literal) *)
  let dspan name =
    match List.find_opt (fun (g : S.gadget) -> g.S.gname = name) f.S.gadgets with
    | Some g -> (match fold g.S.gspan with Lit v -> Some v | _ -> None)
    | None -> None in
  let unit_ name formals qbody lbody =
    let e = { dunit = name; dcode = code; dfamily = data_family; dcount = count formals; dsynth = synth
            ; dfamilies = families formals; dspan; dcadence = 0; dseam = None } in
    (* A gadget names its invented frames; the program's start at its .qec extents. *)
    let invented (reg : S.creg) (base : idx) =
      let syn = (match reg with S.CSyn | S.CSeam -> true | _ -> false) in
      if name = "program" then Sysc_prove.geq base (if syn then fst extent else snd extent)
      else List.mem (if syn then Sysc_alloc.frame_is else Sysc_alloc.frame_ic) (Sysc_ir.expr_vars base) in
    (* SYSC_L2_TRACE=FILE: the time of each census too *)
    let unit_timed what f = match Sys.getenv_opt "SYSC_L2_TRACE" with
      | None -> f ()
      | Some file ->
          let t0 = Unix.gettimeofday () in
          let r = f () in
          let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
          Printf.fprintf oc "%s %s: %.2f s\n" name what (Unix.gettimeofday () -. t0);
          close_out oc;
          r in
    let want = at_step (name ^ ": census of the .qec") (fun () -> unit_timed "census of the .qec" (fun () -> qec_census e qbody)) in
    let have = at_step (name ^ ": census of the listing") (fun () -> unit_timed "census of the listing" (fun () -> listing_census ~invented lbody)) in
    cadence := !cadence + e.dcadence;
    (* per kind of work and guard depth d: the listing's work under at most d guards covers the
       demand under at most d guards (work the listing does unconditionally covers guarded
       demand; work it moves under a guard does not cover unguarded demand) *)
    let split k =
      let rec go k d = if Filename.check_suffix k "@guard" then go (Filename.chop_suffix k "@guard") (d + 1) else (k, d) in
      go k 0 in
    let depth_of l = List.map (fun (k, x) -> let b, d = split k in (b, d, x)) l in
    let want = depth_of want and have = depth_of have in
    let bases = List.sort_uniq compare (List.map (fun (b, _, _) -> b) (want @ have)) in
    let upto l b d = List.fold_left (fun acc (b', d', x) -> if b' = b && d' <= d then fold (Add (acc, x)) else acc) (Lit 0) l in
    let rows = List.concat_map (fun b ->
      let deepest = List.fold_left (fun m (b', d', _) -> if b' = b then max m d' else m) 0 (want @ have) in
      List.init (deepest + 1) (fun d ->
        ((if d = 0 then b else Printf.sprintf "%s@guard<=%d" b d), upto have b d, upto want b d))) bases in
    (* judged under the unit's carried preconditions, as C2 and C6 judge it (every call
       establishes them): a placed block index `rv_database + c - 1376` is a truncated
       subtraction that only the carried `1376 <= rv_database + c` makes exact *)
    let under k = match Hashtbl.find_opt Sysc_expand.unit_requires name with
      | None -> k None
      | Some r ->
          let ge, ne = Sysc_lin.facts_of_requires r in
          let c0 = Sysc_prove.empty () in
          let ctx = List.fold_left (fun c (x, y) ->
            Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) c0 (Sysc_lin.ge_pairs r) in
          (* the same preconditions for the second proof of a demand split (`Sysc_opt.split_sums`) *)
          let saved = !Sysc_opt.split_pre in
          Sysc_opt.split_pre := Sysc_lin.ge_pairs r;
          Fun.protect ~finally:(fun () -> Sysc_opt.split_pre := saved)
            (fun () -> Sysc_lin.with_facts ~ge ~ne (fun () -> k (Some ctx))) in
    under @@ fun ctx ->
    List.iter (fun (k, h, w) ->
      (* the presences the preconditions decide (as P2 decides them in the unit's body) *)
      (* then sums of a presence that counts, for c free of the binder v (truncated
         subtractions throughout):
           sum_{v < n} [v >= 1] c             = (n - 1) c
           sum_{v < n} [a - (v + k) >= 1] c   = min(n, a - k) c = (n - (n - (a - k))) c
                                                (Lean ProverFacts.presence_count)
           sum_{v < n} [a - (v + k) = 0] c    = (n - (a - k)) c   (the complement)
         a and k free of v.  A loop cut by `presence-split` leaves the listing the right sides
         and the .qec demand the left ones. *)
      let rec presence_sums (e : idx) : idx = match e with
        | Sum (v, n, b) ->
            let n = presence_sums n and b = presence_sums b in
            let free x = not (Gexpr.mentions v x) in
            (* x = a - (v + k): Some (a - k) *)
            let threshold (x : idx) : idx option = match x with
              | Sub (a, Var w) when w = v && free a -> Some a
              | Sub (a, Add (Var w, k)) | Sub (a, Add (k, Var w)) when w = v && free a && free k -> Some (Sub (a, k))
              | _ -> None in
            let count (p : idx) : idx option = match p with
              | Sub (Lit 1, Sub (Lit 1, Var w)) when w = v -> Some (Sub (n, Lit 1))
              | Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x))) ->
                  Option.map (fun t -> Sub (n, t)) (threshold x)
              | Sub (Lit 1, Sub (Lit 1, x)) ->
                  Option.map (fun t -> Sub (n, Sub (n, t))) (threshold x)
              | _ -> None in
            (* the sum is first split over `+` and binder-free factors (exact over the naturals),
               so `Σ (p·8 + 8)·3` meets the demand's `(Σ p)·8·3 + n·8·3` (stream_z, `cx`) *)
            (match fold b with
             | Add (x, y) -> Add (presence_sums (Sum (v, n, x)), presence_sums (Sum (v, n, y)))
             | Mul (x, c) when free c -> Mul (presence_sums (Sum (v, n, x)), c)
             | Mul (c, x) when free c -> Mul (c, presence_sums (Sum (v, n, x)))
             | b' when free b' -> Mul (n, b')
             | b' -> (match count b' with Some k -> k | None -> Sum (v, n, b)))
        | Add (a, b) -> Add (presence_sums a, presence_sums b)
        | Mul (a, b) -> Mul (presence_sums a, presence_sums b)
        | Sub (a, b) -> Sub (presence_sums a, presence_sums b)
        | e -> e in
      let decide e =
        let e = if !census_forms then census_form e else e in
        if ctx = None then e
        else fold (presence_sums (fold (Sysc_opt.decide_presences ~sums:true (fold e)))) in
      (* SYSC_L2_TRACE=FILE (development): per entry, the time of each step and both sides in full *)
      let trace = Sys.getenv_opt "SYSC_L2_TRACE" in
      let timed what f = match trace with
        | None -> f ()
        | Some file ->
            let t0 = Unix.gettimeofday () in
            let r = f () in
            let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
            Printf.fprintf oc "%s %s %s: %.2f s\n" name k what (Unix.gettimeofday () -. t0);
            close_out oc;
            r in
      let h = timed "decide listing" (fun () -> decide h) and w = timed "decide demand" (fun () -> decide w) in
      (match trace with
       | Some file ->
           let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
           Printf.fprintf oc "%s %s listing: %s\n%s %s demand: %s\n" name k (pp h) name k (pp w);
           close_out oc
       | None -> ());
      (* the entry is reported with both sides whole; with `census-forms` the proof reads them
         without the summands they share *)
      let full_h = h and full_w = w in
      let h, w = if !census_forms then cancel_common h w else (h, w) in
      (* a loop `presence-split` cut leaves the listing two sums where the demand has one, its
         body holding the presences the cut decided: the demand's sum split there too
         (`Sysc_opt.split_sums`: an identity, every decision proved twice) *)
      let split_demand () =
        let w' = fold (Sysc_opt.split_sums w) in
        let ok = w' <> w && Sysc_prove.geq ?ctx h w' in
        if Sys.getenv_opt "SYSC_SPLIT_TRACE" <> None then
          Printf.eprintf "[split] L2 %s %s: the demand split %s: %s (listing %s)\n%!" name k
            (if w' = w then "(none)" else pp w') (if ok then "proved" else "not proved") (pp h);
        ok in
      match zero_demand h w with
      | Some `Equal -> incr exact
      | Some `More -> more := (name, k, pp full_h, pp full_w) :: !more
      | None ->
      let envs = Option.map (fun f -> f name) !l2_point_envs in
      let symbolic () =
        if Sysc_prove.equal ?ctx h w then `Equal
        else if Sysc_prove.geq ?ctx h w then `More k
        else if split_demand () then `More (k ^ " (the demand split as the loop was)")
        else `Open in
      let verdict = timed "symbolic" (fun () -> match envs with
        | None -> symbolic ()
        | Some _ -> Sysc_prove.with_split_fuel l2_split_fuel symbolic) in
      let point = timed "at the point" (fun () -> match verdict, envs with
        | `Open, Some envs -> Some (holds_at_point envs h w)
        | _ -> None) in
      match point with
      | Some (true, ih, iw) ->
          incr at_point;
          if ih = iw && fst ih = (match snd ih with Some x -> x | None -> -1) then incr exact
          else more := (name, k ^ " (at the parameter point only, `point-checks`)",
                        Sysc_box.pretty ih ^ " at the point", Sysc_box.pretty iw ^ " at the point") :: !more
      | _ ->
      match verdict with
      | `Equal -> incr exact
      | `More k' -> more := (name, k', pp full_h, pp full_w) :: !more
      | `Open ->
      begin
        (* not proved: sample valuations, to tell a listing that is short from a goal the
           prover cannot close; SYSC_L2_DUMP=FILE appends every such pair in full *)
        let verdict = match Sysc_prove.sample_violation h w with
          | Some m -> "SHORT OF THE DEMAND: " ^ m
          | None -> "no valuation found where the listing is short" in
        (match Sys.getenv_opt "SYSC_L2_DUMP" with
         | Some file ->
             let oc = open_out_gen [ Open_append; Open_creat ] 0o644 file in
             Printf.fprintf oc "unit %s
entry %s
verdict %s
listing %s
demand %s

" name k verdict (pp full_h) (pp full_w);
             close_out oc
         | None -> ());
        unproved := (name, k ^ " [" ^ verdict ^ "]", pp full_h, pp full_w) :: !unproved
      end) rows in
  let unchecked = ref [] in
  List.iter (fun (g : S.gadget) ->
    match List.find_opt (fun (x : Qec_ast.gadget) -> x.Qec_ast.gname = g.S.gname) q.Qec_ast.gadgets with
    | Some x ->
        if selected only g.S.gname then
          prof "L2" g.S.gname (fun () -> unit_ g.S.gname x.Qec_ast.gformals x.Qec_ast.gbody g.S.gbody)
    | None ->
        (* a window's round unit is checked by C2 row by row and counted by its caller's demand *)
        if not (Sysc_expand.is_local_helper g.S.gname || Sysc_expand.is_window_unit g.S.gname) then
          unchecked := g.S.gname :: !unchecked) f.S.gadgets;
  List.iter (fun (x : Qec_ast.gadget) ->
    if not (List.exists (fun (g : S.gadget) -> g.S.gname = x.Qec_ast.gname) f.S.gadgets) then
      refusal "the .qec gadget `%s` has no unit in the listing" x.Qec_ast.gname) q.Qec_ast.gadgets;
  if selected only "program" then
    prof "L2" "program" (fun () -> unit_ "program" q.Qec_ast.prog_formals q.Qec_ast.body f.S.body);
  { units = List.length q.Qec_ast.gadgets + 1; cadence = !cadence; exact = !exact; more = List.rev !more
  ; unproved = List.rev !unproved; unchecked = List.rev !unchecked; at_point = !at_point }

(* ---- L3: the record discipline ----

   Every band a decode reads is written, bit for bit, by measurements (or record parities)
   that finish before the decode starts; and every syndrome bit written is read by a decode.
   With the writes pairwise disjoint (single assignment of records: C5), a decode band tiled
   exactly by write bands that no other decode uses is read by that decode only.

   A unit is summarized by the bands it writes and the bands its decodes read, as symbolic
   intervals `[lo, lo + len)` per register.  Inside a scope (a sequence), a decode band is
   tiled by a chain of write bands: the next band starts where the chain ends, or is empty
   there (`len * |lo - end| = 0`, which covers a band under a 0/1 presence).  What a scope
   does not match goes up:
   - through a loop whose trips lay a band end to end (the band's base advances by its
     length), as one band over all trips; through a loop of at most one trip, as the band
     times the trip count; otherwise as a family over the loop's range.  A family of decodes
     is matched against the families of writes over the same range, trip by trip;
   - through an arm of a dispatch, with its length times "the selector names this arm";
   - through a call, with the callee's formals replaced by the arguments.
   At the top of the program every decode must be tiled and no syndrome write may remain.

   Times: a write band is ready when its last write ends, a decode band starts when its
   first decode does; `ready <= start` is proved by `Sysc_prove.geq` where the clocks are
   `every` loops, and reported as open otherwise. *)

type rband = { reg : string; lo : idx; len : idx; time : idx option; origin : string }
type ritem = RB of rband | RF of rfam
and rfam = { fv : string; flo : idx; fhi : idx; fper : idx option; fbody : ritem list }

let band_text (b : rband) = Printf.sprintf "%s[%s +%s]" b.reg (pp (fold b.lo)) (pp (fold b.len))
let rec item_text = function
  | RB b -> band_text b
  | RF f -> Printf.sprintf "for %s in [%s, %s): %s" f.fv (pp f.flo) (pp f.fhi)
              (String.concat ", " (List.map item_text f.fbody))

type records =
  { mutable tiled : int                       (* decode bands tiled exactly by writes *)
  ; mutable order_proved : int
  ; mutable order_open : string list          (* a decode not proved to start after its writes *)
  ; mutable untiled : string list             (* a decode band no chain of writes covers *)
  ; mutable undecoded : string list           (* syndrome bits written and read by no decode *)
  ; mutable open_units : string list          (* units whose leftover goes to their callers *)
  ; mutable masked_units : string list        (* units matched with 0/1-trip writes taken as present *)
  ; mutable unmatched_units : string list }   (* units whose own decodes and writes stay unmatched *)

(* When set, a write under a loop of at most one trip counts as written.  A family extraction
   skips the members its mask excludes, and its decode still reads the whole declared band:
   the slots of excluded members are decoded and never written.  A unit that does not match
   exactly is matched again this way, and reported. *)
let masked_slots = ref false

let rec map_item ?time (f : idx -> idx) (i : ritem) : ritem =
  let ft = match time with Some g -> g | None -> f in
  match i with
  | RB b -> RB { b with lo = f b.lo; len = f b.len; time = Option.map ft b.time }
  | RF fm -> RF { fm with flo = f fm.flo; fhi = f fm.fhi; fper = Option.map f fm.fper
                         ; fbody = List.map (map_item ?time f) fm.fbody }

let rec has_syndrome = function
  | RB b -> b.reg = "syndrome"
  | RF f -> List.exists has_syndrome f.fbody

let binder_counter = ref 0
let fresh_binder () = incr binder_counter; Printf.sprintf "rv_l3_%d" !binder_counter

(* `len * |lo - at|` is zero: the band starts at `at` or is empty. *)
(* A valuation that separates two indices refutes their identity, so the prover need not be
   asked (it proves only identities true at every valuation; L3 asks it with no facts).  Two
   fixed valuations, each variable a value in 1..997 drawn from its name; an index that reads
   a table, divides by zero there or overflows is not evaluated. *)
let refuted (test : (idx -> int) -> bool) (es : idx list) : bool =
  let rec tables (e : idx) = match e with
    | Arr _ | TableMax _ | IfLt _ | RecBand _ -> true
    | Lit _ | Var _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> tables a || tables b
    | Sum (_, n, b) -> tables n || tables b
    | _ -> true in
  not (List.exists tables es) &&
  List.exists (fun seed ->
    let env x = 1 + Hashtbl.hash (x, seed) mod 997 in
    try test (Sysc_prove.eval_bounded env) with _ -> false) [ 1; 2 ]

(* A comparison of two indices that read 0/1 indicators `1 - y` (a presence, a block-boundary
   crossing `(x + 1)/B - x/B`, a level `1 - (s - 1)`): at every valuation each indicator is 0 or
   1, so the comparison holds when it holds with each indicator replaced by 0 and by 1, the same
   value on both sides (at most 3 indicators, 8 cases).  A case a valuation refutes ends the
   attempt without the prover. *)
let indicators (es : idx list) : idx list =
  let acc = ref [] in
  let rec go (e : idx) = match e with
    | Sub (Lit 1, y) when (match y with Lit _ -> false | _ -> true) ->
        if not (List.mem e !acc) then acc := e :: !acc
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> go a; go b
    | _ -> () in
  List.iter (fun e -> go (fold e)) es;
  List.rev !acc

let rec put_indicators (assign : (idx * int) list) (e : idx) : idx =
  match List.assoc_opt e assign with
  | Some c -> Lit c
  | None -> match e with
    | Add (a, b) -> Add (put_indicators assign a, put_indicators assign b)
    | Sub (a, b) -> Sub (put_indicators assign a, put_indicators assign b)
    | Mul (a, b) -> Mul (put_indicators assign a, put_indicators assign b)
    | Div (a, b) -> Div (put_indicators assign a, put_indicators assign b)
    | Mod (a, b) -> Mod (put_indicators assign a, put_indicators assign b)
    | Pow (a, b) -> Pow (put_indicators assign a, put_indicators assign b)
    | e -> e

(* a = b (`Eq) or a >= b (`Ge), proved directly or by cases on the indicators *)
let by_cases (rel : [ `Eq | `Ge ]) (a : idx) (b : idx) : bool =
  let prove a b = match rel with `Eq -> Sysc_prove.equal a b | `Ge -> Sysc_prove.geq a b in
  let fails ev x y = match rel with `Eq -> ev x <> ev y | `Ge -> ev x < ev y in
  prove a b ||
  (let fa = fold a and fb = fold b in
   let inds = indicators [ fa; fb ] in
   let k = List.length inds in
   k > 0 && k <= 3 &&
   (let cases = List.init (1 lsl k) (fun mask ->
      let assign = List.mapi (fun i ind -> (ind, (mask lsr i) land 1)) inds in
      (fold (put_indicators assign fa), fold (put_indicators assign fb))) in
    not (List.exists (fun (x, y) -> refuted (fun ev -> fails ev x y) [ x; y ]) cases)
    && List.for_all (fun (x, y) -> prove x y) cases))

(* A body's times shifted by k (its operations' and calls' starts; a loop's trips are placed
   from the loop's start, so its body's times shift with it). *)
let rec shift_times (k : idx) (p : S.prog) : S.prog = match p with
  | S.Skip -> S.Skip
  | S.Seq (a, b) -> S.Seq (shift_times k a, shift_times k b)
  | S.Op o -> S.Op { o with S.at = fold (Add (o.S.at, k)) }
  | S.ForRange (v, lo, hi, per, b) -> S.ForRange (v, lo, hi, per, shift_times k b)
  | S.Guard (bs, b) -> S.Guard (bs, shift_times k b)
  | S.GuardNot (bs, b) -> S.GuardNot (bs, shift_times k b)
  | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, shift_times k b)) arms)
  | S.Call (n, args, at) -> S.Call (n, args, fold (Add (at, k)))

(* Loops of at most 4 literal trips written out: trip i is the body at v := i, its times
   shifted by (i - lo) periods (`flatten`'s reading of a loop). *)
let rec unroll_small (p : S.prog) : S.prog = match p with
  | S.Seq (a, b) -> S.Seq (unroll_small a, unroll_small b)
  | S.ForRange (v, lo, hi, per, b) when not (S.declared_step v per) ->
      let b = unroll_small b in
      (match fold lo, fold hi with
       | Lit l, Lit h when h - l <= 4 ->
           if h <= l then S.Skip
           else List.fold_left (fun acc i ->
               let trip = shift_times (fold (Mul (Lit (i - l), per)))
                   (S.map_indices (fun e -> fold (subst_idx [ (v, Lit i) ] e)) b) in
               match acc with S.Skip -> trip | _ -> S.Seq (acc, trip)) S.Skip (List.init (h - l) (fun j -> l + j))
       | _ -> S.ForRange (v, lo, hi, per, b))
  | S.ForRange (v, lo, hi, per, b) -> S.ForRange (v, lo, hi, per, unroll_small b)
  | S.Guard (bs, b) -> S.Guard (bs, unroll_small b)
  | S.GuardNot (bs, b) -> S.GuardNot (bs, unroll_small b)
  | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, unroll_small b)) arms)
  | p -> p

let starts_at (b : rband) (at : idx) : bool =
  (* refuted at a valuation where b starts elsewhere and is not empty *)
  not (refuted (fun ev -> ev b.lo <> ev at && (match fold b.len with Lit _ -> true | l -> ev l <> 0)) [ b.lo; at; b.len ]) &&
  (by_cases `Eq b.lo at
  || (match fold b.len with Lit _ -> false | _ ->
        Sysc_prove.equal (Mul (b.len, Add (Sub (b.lo, at), Sub (at, b.lo)))) (Lit 0)))

let canon (e : idx) : string = Sysc_lin.canon_key (fold e)

(* Match the decode items of a scope against its write items; what is left of each. *)
(* SYSC_PROFILE=1: time inside L3's matching, by step (printed after the check) *)
let l3_clock : (string, float) Hashtbl.t = Hashtbl.create 8
let l3t (what : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f () else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    Hashtbl.replace l3_clock what (Unix.gettimeofday () -. t0 +. Option.value ~default:0.0 (Hashtbl.find_opt l3_clock what));
    r
  end

let rec cancel (st : records) (unit_name : string) (ws : ritem list) (rs : ritem list) : ritem list * ritem list =
  if rs = [] then (ws, rs) else begin
    let pool = Array.of_list ws in
    let used = Array.make (Array.length pool) false in
    let extra = ref [] in
    (* write bands by register and canonical base, for the common exact step *)
    let index : (string * string, int list) Hashtbl.t = Hashtbl.create 64 in
    Array.iteri (fun i w -> match w with
      | RB b -> let k = (b.reg, canon b.lo) in
          Hashtbl.replace index k (i :: Option.value ~default:[] (Hashtbl.find_opt index k))
      | RF _ -> ()) pool;
    let symbolic = List.filter (fun i -> match pool.(i) with
      | RB b -> (match fold b.len with Lit _ -> false | _ -> true) | RF _ -> false)
      (List.init (Array.length pool) Fun.id) in
    let order (d : rband) (w : rband) = l3t "order" @@ fun () ->
      match d.time, w.time with
      | Some start, Some ready
        when by_cases `Ge start ready
             (* or one of the two bands is empty there *)
             || Sysc_prove.equal (Mul (Mul (d.len, w.len), Sub (ready, start))) (Lit 0) ->
          st.order_proved <- st.order_proved + 1
      | _ ->
          (* SYSC_L3_ORDER_TRACE=1: the two clocks of an open order, in full *)
          if Sys.getenv_opt "SYSC_L3_ORDER_TRACE" = Some "1" then
            Printf.eprintf "[l3 order] %s: %s written by %s\n  decode starts %s\n  write ready  %s\n%!" unit_name
              (band_text d) w.origin
              (match d.time with Some t -> pp (fold t) | None -> "(no clock)")
              (match w.time with Some t -> pp (fold t) | None -> "(no clock)");
          st.order_open <- Printf.sprintf "%s: %s decoded, written by %s" unit_name (band_text d) w.origin
                              :: st.order_open in
    (* A group: decode bands laid end to end from `d`, and write bands laid end to end from
       the same base, until the two chains end together.  The writes are extended first; a
       longer group than needed is still an exact tiling of its decodes by its writes. *)
    let reads = Array.of_list rs in
    let read_used = Array.make (Array.length reads) false in
    (* a base equal to `at` in another form (canonical keys of large expressions differ with
       their nesting): proved equal, tried only when the canonical lookup finds nothing *)
    let eq_memo : (idx * idx, bool) Hashtbl.t = Hashtbl.create 64 in
    let proved_at (b : rband) (at : idx) =
      match Hashtbl.find_opt eq_memo (b.lo, at) with
      | Some r -> r
      | None ->
          let r = not (refuted (fun ev -> ev b.lo <> ev at) [ b.lo; at ]) && by_cases `Eq b.lo at in
          Hashtbl.replace eq_memo (b.lo, at) r; r in
    let read_canon = Array.map (function RB b -> canon b.lo | RF _ -> "") reads in
    (* `starts_at` (one or two prover equalities) once per band and position *)
    let starts_memo : (idx * idx * idx, bool) Hashtbl.t = Hashtbl.create 64 in
    let starts_at (b : rband) (at : idx) =
      match Hashtbl.find_opt starts_memo (b.lo, b.len, at) with
      | Some r -> r
      | None -> let r = starts_at b at in Hashtbl.replace starts_memo (b.lo, b.len, at) r; r in
    let next_read (reg : string) (at : idx) : int option =
      let found = ref None in
      let ca = canon at in
      l3t "next_read canon" (fun () ->
      Array.iteri (fun i r -> if !found = None && not read_used.(i) then match r with
        | RB b when b.reg = reg && (read_canon.(i) = ca || starts_at b at) -> found := Some i
        | _ -> ()) reads);
      if !found = None then l3t "next_read proved" (fun () ->
        Array.iteri (fun i r -> if !found = None && not read_used.(i) then match r with
          | RB b when b.reg = reg && proved_at b at -> found := Some i
          | _ -> ()) reads);
      !found in
    let next_write (reg : string) (at : idx) : int option = l3t "next_write" @@ fun () ->
      match l3t "nw index" (fun () -> List.find_opt (fun i -> not used.(i))
              (Option.value ~default:[] (Hashtbl.find_opt index (reg, canon at)))) with
      | Some i -> Some i
      | None ->
          match l3t "nw symbolic" (fun () -> List.find_opt (fun i -> not used.(i) && (match pool.(i) with
              | RB b -> b.reg = reg && starts_at b at | RF _ -> false)) symbolic) with
          | Some i -> Some i
          | None -> l3t "nw proved" (fun () -> List.find_opt (fun i -> not used.(i) && (match pool.(i) with
              | RB b -> b.reg = reg && proved_at b at | RF _ -> false)) (List.init (Array.length pool) Fun.id)) in
    let tile (self : int) (d : rband) : bool =
      let taken = ref [] and joined = ref [ self ] in
      read_used.(self) <- true;
      let rec step r_end w_end fuel =
        if l3t "step equal" (fun () -> canon r_end = canon w_end || by_cases `Eq r_end w_end) then true
        else if fuel = 0 then false
        else begin
          let write () = match next_write d.reg w_end with
            | Some i ->
                used.(i) <- true; taken := i :: !taken;
                (match pool.(i) with RB b -> Some (r_end, fold (Add (w_end, b.len))) | RF _ -> None)
            | None -> None in
          let read () = match next_read d.reg r_end with
            | Some j ->
                read_used.(j) <- true; joined := j :: !joined;
                (match reads.(j) with RB b -> Some (fold (Add (r_end, b.len)), w_end) | RF _ -> None)
            | None -> None in
          (* the chain that is behind is extended; the writes when that is not known *)
          let next = if l3t "step geq" (fun () -> by_cases `Ge w_end r_end)
            then (match read () with Some x -> Some x | None -> write ())
            else (match write () with Some x -> Some x | None -> read ()) in
          match next with
          | Some (r, w) -> step r w (fuel - 1)
          | None -> false
        end in
      (* an empty decode band reads nothing *)
      if step (fold (Add (d.lo, d.len))) d.lo 1_000_000 then begin
        List.iter (fun j -> match reads.(j) with
          | RB r -> List.iter (fun i -> match pool.(i) with RB b -> order r b | RF _ -> ()) !taken
          | RF _ -> ()) !joined;
        st.tiled <- st.tiled + List.length !joined - 1;
        true
      end else begin
        List.iter (fun i -> used.(i) <- false) !taken;
        List.iter (fun j -> read_used.(j) <- false) !joined;
        false
      end in
    let family (fr : rfam) : bool =
      let candidates = List.filter (fun i -> not used.(i) && (match pool.(i) with
        | RF fw -> Sysc_prove.equal fw.flo fr.flo && Sysc_prove.equal fw.fhi fr.fhi | RB _ -> false))
        (List.init (Array.length pool) Fun.id) in
      if candidates = [] then false else begin
        let bodies = List.concat_map (fun i -> match pool.(i) with
          | RF fw -> List.map (map_item (fun e -> if fw.fv = fr.fv then e else subst_idx [ (fw.fv, Var fr.fv) ] e)) fw.fbody
          | RB _ -> []) candidates in
        let before = st.order_proved in
        let left_w, left_r = cancel st unit_name bodies fr.fbody in
        if left_r <> [] then false else begin
          (* trip by trip the decode starts after the writes when it does at the first trip
             and its period is at least theirs *)
          List.iter (fun i -> match pool.(i) with
            | RF fw -> (match fr.fper, fw.fper with
                | Some pd, Some pw when Sysc_prove.geq pd pw -> ()
                | _ -> if st.order_proved > before then
                    st.order_open <- Printf.sprintf "%s: a decode loop over %s and its write loop have clocks not compared"
                        unit_name fr.fv :: st.order_open)
            | RB _ -> ()) candidates;
          List.iter (fun i -> used.(i) <- true) candidates;
          if left_w <> [] then extra := RF { fr with fbody = left_w } :: !extra;
          true
        end
      end in
    let left_r = List.filteri (fun j r ->
      read_used.(j) ||   (* already part of an earlier group *)
      (let ok = match r with RB d -> tile j d | RF fr -> family fr in
       if ok then (st.tiled <- st.tiled + 1; read_used.(j) <- true);
       ok)) rs in
    let left_r = List.filteri (fun j _ -> not read_used.(j)) rs |> fun l -> ignore left_r; l in
    let left_w = List.filteri (fun i _ -> not used.(i)) (Array.to_list pool) @ List.rev !extra in
    (left_w, left_r)
  end

(* Adjacent write bands of literal length become one (a helper's bits `cbase + j`). *)
let merge_adjacent (ws : ritem list) : ritem list =
  let bands, rest = List.partition (function
    | RB b -> (match fold b.len with Lit _ -> true | _ -> false) | RF _ -> false) ws in
  let keyed = List.filter_map (function
    | RB b -> let t, c = Sysc_lin.exact (fold b.lo) in Some ((b.reg, List.sort compare t), c, b)
    | RF _ -> None) bands in
  let sorted = List.stable_sort (fun (k, c, _) (k', c', _) -> compare (k, c) (k', c')) keyed in
  let latest a b = match a, b with
    | Some x, Some y -> (match fold x, fold y with
        | Lit p, Lit q -> Some (Lit (max p q))
        | _ -> if Sysc_prove.geq x y then Some x else if Sysc_prove.geq y x then Some y else None)
    | _ -> None in
  let merged = List.fold_left (fun acc (k, c, b) ->
    match acc with
    | (k', c', b') :: tl when k = k' && (match fold b'.len with Lit n -> c' + n = c | _ -> false) ->
        (k', c', { b' with len = fold (Add (b'.len, b.len)); time = latest b'.time b.time }) :: tl
    | _ -> (k, c, b) :: acc) [] sorted in
  List.rev_map (fun (_, _, b) -> RB b) merged @ rest

(* A scope's leftover, seen from outside the loop `for v in [lo, hi) every per`. *)
let lift_loop ~(write : bool) (v : string) (lo : idx) (hi : idx) (per : idx option) (items : ritem list) : ritem list =
  let count = fold (Sub (hi, lo)) in
  let mentions e = List.mem v (Sysc_ir.expr_vars e) in
  let at_first e = fold (subst_idx [ (v, lo) ] e) in
  let single = Sysc_ir.at_most_one lo hi in
  List.map (fun it ->
    let family () =
      let w = fresh_binder () in
      RF { fv = w; flo = lo; fhi = hi; fper = per
         ; fbody = [ map_item (fun e -> if mentions e then subst_idx [ (v, Var w) ] e else e) it ] } in
    match it with
    | RF _ when single ->
        (* at most one trip: the family at that trip, every band times the trip count *)
        let count = if write && !masked_slots then Lit 1 else count in
        let rec scale = function
          | RB b -> RB { b with lo = at_first b.lo; len = fold (Mul (count, at_first b.len))
                              ; time = Option.map at_first b.time }
          | RF f -> RF { f with flo = at_first f.flo; fhi = at_first f.fhi; fbody = List.map scale f.fbody } in
        scale it
    | RF f when List.for_all (function RB _ -> true | RF _ -> false) f.fbody
                && not (mentions f.flo) && not (mentions f.fhi) ->
        (* The two loops interchanged: a band of the inner family that the outer loop's trips
           lay end to end is one band per inner trip; if the inner trips then lay those end to
           end too, it is one band. *)
        let over_outer = List.map (function
          | RB b when mentions b.lo && not (mentions b.len)
                      && starts_at { b with lo = subst_idx [ (v, Add (Var v, Lit 1)) ] b.lo } (Add (b.lo, b.len)) ->
              Some { b with lo = at_first b.lo; len = fold (Mul (count, b.len))
                          ; time = (match b.time, per with
                              | Some t, Some p when not (mentions t) && not (mentions p) ->
                                  Some (if write then fold (Add (t, Mul (Sub (count, Lit 1), p))) else t)
                              | _ -> None) }
          | _ -> None) f.fbody in
        if List.exists (fun x -> x = None) over_outer then family ()
        else begin
          let bands = List.filter_map Fun.id over_outer in
          let inner e = List.mem f.fv (Sysc_ir.expr_vars e) in
          let n_inner = fold (Sub (f.fhi, f.flo)) in
          let collapsed = List.map (fun b ->
            if inner b.lo && not (inner b.len)
               && starts_at { b with lo = subst_idx [ (f.fv, Add (Var f.fv, Lit 1)) ] b.lo } (Add (b.lo, b.len)) then
              Some (RB { b with lo = fold (subst_idx [ (f.fv, f.flo) ] b.lo); len = fold (Mul (n_inner, b.len))
                              ; time = (match b.time, f.fper with
                                  | Some t, Some p when not (inner t) && not (inner p) ->
                                      Some (if write then fold (Add (t, Mul (Sub (n_inner, Lit 1), p))) else t)
                                  | _ -> None) })
            else None) bands in
          if List.for_all (fun x -> x <> None) collapsed && List.length collapsed = 1
          then Option.get (List.hd collapsed)
          else RF { f with fbody = List.map (fun b -> RB b) bands }
        end
    | RF _ -> family ()
    | RB b ->
        let timed = match b.time with Some t when not (mentions t) -> true | _ -> false in
        if single && write && !masked_slots then
          RB { b with lo = at_first b.lo; len = at_first b.len; time = (if timed then b.time else None) }
        else if single then
          RB { b with lo = at_first b.lo; len = fold (Mul (count, at_first b.len))
                    ; time = (if timed then b.time else None) }
        else if mentions b.lo && not (mentions b.len)
                && starts_at { b with lo = subst_idx [ (v, Add (Var v, Lit 1)) ] b.lo } (Add (b.lo, b.len)) then
          RB { b with lo = at_first b.lo; len = fold (Mul (count, b.len))
                    ; time = (match b.time, per with
                        | Some t, Some p when timed && not (mentions p) ->
                            (* the last trip's write; the first trip's decode *)
                            Some (if write then fold (Add (t, Mul (Sub (count, Lit 1), p))) else t)
                        | _ -> None) }
        else family ()) items

(* Write families over one range, trip by trip: their bands are merged where adjacent
   (two loops writing the even and the odd bits of one band), and a merged band whose base
   advances by its length over the trips becomes one band. *)
let fuse_families (ws : ritem list) : ritem list =
  let fams, rest = List.partition (function RF f -> List.for_all (function RB _ -> true | RF _ -> false) f.fbody
                                          | RB _ -> false) ws in
  let groups : (string * string, rfam list) Hashtbl.t = Hashtbl.create 8 in
  let order = ref [] in
  List.iter (function
    | RF f ->
        let k = (canon f.flo, canon f.fhi) in
        if not (Hashtbl.mem groups k) then order := k :: !order;
        Hashtbl.replace groups k (f :: Option.value ~default:[] (Hashtbl.find_opt groups k))
    | RB _ -> ()) fams;
  let fused = List.concat_map (fun k ->
    match List.rev (Hashtbl.find groups k) with
    | [ f ] -> [ RF f ]
    | (f0 :: _) as fs ->
        let count = fold (Sub (f0.fhi, f0.flo)) in
        (* every band under the first family's binder, its time the end of its last trip *)
        let bodies = List.concat_map (fun f ->
          List.map (fun it -> match map_item (fun e -> if f.fv = f0.fv then e else subst_idx [ (f.fv, Var f0.fv) ] e) it with
            | RB b -> RB { b with time = (match b.time, f.fper with
                | Some t, Some p when not (List.mem f0.fv (Sysc_ir.expr_vars t)) ->
                    Some (fold (Add (t, Mul (Sub (count, Lit 1), p))))
                | _ -> None) }
            | x -> x) f.fbody) fs in
        let merged = merge_adjacent bodies in
        let mentions e = List.mem f0.fv (Sysc_ir.expr_vars e) in
        let whole, partial = List.partition (function
          | RB b -> mentions b.lo && not (mentions b.len)
                    && starts_at { b with lo = subst_idx [ (f0.fv, Add (Var f0.fv, Lit 1)) ] b.lo } (Add (b.lo, b.len))
          | RF _ -> false) merged in
        List.map (function
          | RB b -> RB { b with lo = fold (subst_idx [ (f0.fv, f0.flo) ] b.lo); len = fold (Mul (count, b.len)) }
          | x -> x) whole
        @ (if partial = [] then [] else
           (* what does not close stays a family; its times are per trip no longer *)
           [ RF { f0 with fper = None; fbody = List.map (function
               | RB b -> RB { b with time = None } | x -> x) partial } ])
    | [] -> []) (List.rev !order) in
  rest @ fused

type unit_records = { uw : ritem list; ur : ritem list }

let records ?only ~(machine : M.t) (f : S.sys_file) : records =
  let fresh () = { tiled = 0; order_proved = 0; order_open = []; untiled = []; undecoded = []
                 ; open_units = []; masked_units = []; unmatched_units = [] } in
  let st = fresh () in
  (* the statistics of the attempt in progress *)
  let cur = ref st in
  let absorb (a : records) =
    st.tiled <- st.tiled + a.tiled; st.order_proved <- st.order_proved + a.order_proved;
    st.order_open <- a.order_open @ st.order_open in
  let summaries : (string, unit_records) Hashtbl.t = Hashtbl.create 64 in
  let active : (string, unit) Hashtbl.t = Hashtbl.create 8 in
  let reg_of what (r : S.rec_band) : string option = match r.S.rreg with
    | S.CSyn | S.CSeam -> Some "syndrome"
    | S.CRec | S.CScratch -> Some "c"
    | S.CSrc _ -> None in
  let rec unit_ (g : S.gadget) : unit_records =
    match Hashtbl.find_opt summaries g.S.gname with
    | Some s -> s
    | None ->
        Hashtbl.replace active g.S.gname ();
        let body = S.gadget_body_for_export ~gadgets:f.S.gadgets g in
        let w, r = prof "L3" g.S.gname (fun () -> attempt g.S.gname body) in
        let w = l3t "merge_adjacent" (fun () -> merge_adjacent w) in
        if Sys.getenv_opt "SYSC_L3_TRACE" = Some g.S.gname then
          Printf.eprintf "[l3] %s
  writes: %s
  reads: %s
%!" g.S.gname
            (String.concat "
          " (List.map item_text w)) (String.concat "
          " (List.map item_text r));
        (* a callee's leftover `c` writes are not followed: no caller decodes them (an extractor's round unit
           writes its vertex and flux rows to a record band its caller decodes: Sysc_expand.extractor_unit) *)
        let w = if Sysc_expand.is_round_helper g.S.gname || Hashtbl.mem Sysc_expand.extractor_unit_records g.S.gname then w
          else List.filter has_syndrome w in
        Hashtbl.remove active g.S.gname;
        (* A unit that leaves both decode reads and writes of syndrome records unmatched failed
           to match inside itself: it is refused (Sysc.listing_report), and its syndrome records
           are not handed to its callers (they would only grow there, call by call). *)
        let unmatched = not (Sysc_expand.is_round_helper g.S.gname)
                        && List.exists has_syndrome w && List.exists has_syndrome r in
        if unmatched then
          st.unmatched_units <- Printf.sprintf "%s: writes %s; decode reads %s" g.S.gname
              (String.concat " | " (List.map item_text w)) (String.concat " | " (List.map item_text r))
            :: st.unmatched_units;
        let w = if unmatched then List.filter (fun x -> not (has_syndrome x)) w else w
        and r = if unmatched then List.filter (fun x -> not (has_syndrome x)) r else r in
        if (w <> [] || r <> []) && not (Sysc_expand.is_round_helper g.S.gname) then
          st.open_units <- Printf.sprintf "%s: writes %s; decode reads %s" g.S.gname
              (String.concat " | " (List.map item_text w)) (String.concat " | " (List.map item_text r))
            :: st.open_units;
        let s = { uw = w; ur = r } in
        Hashtbl.replace summaries g.S.gname s; s
  (* A unit body: matched exactly, or, when syndrome records stay unmatched, again with
     0/1-trip writes taken as present. *)
  and attempt (name : string) (body : S.prog) : ritem list * ritem list =
    let run masked =
      let saved = !cur and was = !masked_slots in
      let local = fresh () in
      cur := local; masked_slots := masked;
      let res = Fun.protect ~finally:(fun () -> cur := saved; masked_slots := was) (fun () -> scope name body) in
      (local, res) in
    let closed (w, r) = not (List.exists has_syndrome w) && not (List.exists has_syndrome r) in
    let a, res = run false in
    if closed res then (absorb a; res)
    else begin
      let a', res' = run true in
      if closed res' then (absorb a'; st.masked_units <- name :: st.masked_units; res')
      else (absorb a; res)
    end
  (* A body that leaves both decode reads and syndrome writes unmatched, whose index
     expressions read 0/1 indicators fixed in the body (`1 - y`, y reading no index the body
     binds: a pair of qubits that straddles a block, a presence): at every valuation of the
     body's free indices each indicator is 0 or 1.  The indicators are grouped by value (equal
     canonical keys, else equal by the prover), and the body's records match when they do in
     every assignment of 0 or 1 to the groups (at most 4, 16 cases), each substituted
     everywhere in the body.  Its other leftovers are kept as they are.  A case that does not
     match leaves the body as it was (refused by the caller's check when it stays open). *)
  and scope (name : string) (p : S.prog) : ritem list * ritem list =
    let res = scope_once name p in
    let local_failure (w, r) = List.exists has_syndrome w && List.exists has_syndrome r in
    let closed (w, r) = not (List.exists has_syndrome w) && not (List.exists has_syndrome r) in
    if not (local_failure res) then res else begin
      let bound = ref [] in
      let rec binders (q : S.prog) = match q with
        | S.Seq (a, b) -> binders a; binders b
        | S.ForRange (v, _, _, _, b) -> bound := v :: !bound; binders b
        | S.Guard (_, b) | S.GuardNot (_, b) -> binders b
        | S.Case (_, arms) -> List.iter (fun (_, b) -> binders b) arms
        | _ -> () in
      binders p;
      let exprs = ref [] in
      ignore (S.map_indices (fun e -> exprs := e :: !exprs; e) p);
      let inds = List.filter (fun i -> not (List.exists (fun v -> Gexpr.mentions v i) !bound)) (indicators !exprs) in
      (* groups of equal value: the same canonical key, else proved equal *)
      let groups = ref [] in
      List.iter (fun i ->
        let ci = canon i in
        match List.find_opt (fun (rep, crep, _) -> crep = ci || (try Sysc_prove.equal rep i with _ -> false)) !groups with
        | Some (rep, crep, members) ->
            groups := List.map (fun ((r', _, _) as g) -> if r' == rep then (rep, crep, i :: members) else g) !groups
        | None -> groups := (i, ci, [ i ]) :: !groups) inds;
      let groups = List.rev !groups in
      let k = List.length groups in
      if Sys.getenv_opt "SYSC_L3_CASES" = Some name then
        Printf.eprintf "[l3 cases] %s: %d indicators in %d groups%s%!" name (List.length inds) k (String.make 1 (Char.chr 10));
      if k = 0 || k > 4 then res else begin
        let saved = !cur in
        let all = List.for_all (fun mask ->
            let assign = List.concat (List.mapi (fun g (_, _, members) ->
                List.map (fun i -> (i, (mask lsr g) land 1)) members) groups) in
            let q = unroll_small (S.map_indices (fun e -> fold (put_indicators assign (fold e))) p) in
            let local = fresh () in
            cur := local;
            let r = Fun.protect ~finally:(fun () -> cur := saved) (fun () -> scope_once name q) in
            (* a case's open orders (a decode not proved after its writes) are the body's *)
            saved.order_open <- List.map (fun m -> Printf.sprintf "%s (indicator case %d)" m mask) local.order_open
                                @ saved.order_open;
            if Sys.getenv_opt "SYSC_L3_CASES" = Some name then
              Printf.eprintf "[l3 cases] %s case %d: %s%s%!" name mask
                (if closed r then "closed" else
                 String.concat " | " (List.map item_text (List.filter has_syndrome (fst r @ snd r))))
                (String.make 1 (Char.chr 10));
            closed r) (List.init (1 lsl k) Fun.id) in
        if all then
          (List.filter (fun x -> not (has_syndrome x)) (fst res), List.filter (fun x -> not (has_syndrome x)) (snd res))
        else res
      end
    end
  (* the leftover writes and decode reads of a body, after matching inside it *)
  and scope_once (name : string) (p : S.prog) : ritem list * ritem list =
    let ws = ref [] and rs = ref [] in
    let rec go (p : S.prog) = match p with
      | S.Skip -> ()
      | S.Seq (a, b) -> go a; go b
      | S.Op o ->
          let band time origin (r : S.rec_band) = match reg_of name r with
            | Some reg -> Some (RB { reg; lo = r.S.rbase; len = r.S.rlen; time = Some time; origin })
            | None -> None in
          (match o.S.kind with
           | S.Measure _ ->
               ws := List.filter_map (band (fold (Add (o.S.at, Lit machine.M.measure_ns))) "a measurement") o.S.writes @ !ws
           | S.ParityRecord _ ->
               ws := List.filter_map (band (fold (Add (o.S.at, Lit machine.M.frame_ns))) "a record parity") o.S.writes @ !ws
           | S.Premise n ->
               let latency = Premise_decl.field (M.premise machine n) "latency" in
               ws := List.filter_map (band (fold (Add (o.S.at, Lit latency))) "a premise") o.S.writes @ !ws
           | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ ->
               rs := List.filter_map (band o.S.at "a decode") o.S.reads @ !rs
           | _ -> ())
      | S.ForRange (v, lo, hi, per, b) ->
          let w, r = scope name b in
          let per = if S.declared_step v per || List.mem v (Sysc_ir.expr_vars per) then None else Some per in
          l3t "lift_loop" (fun () ->
          ws := List.rev_append (lift_loop ~write:true v lo hi per w) !ws;
          rs := List.rev_append (lift_loop ~write:false v lo hi per r) !rs)
      | S.Guard (_, b) | S.GuardNot (_, b) ->
          let w, r = scope name b in
          ws := List.rev_append w !ws; rs := List.rev_append r !rs
      | S.Case (sel, arms) ->
          List.iter (fun (j, b) ->
            let w, r = scope name b in
            let here = Qec_ast.idx_equal sel (Lit j) in
            let scale = List.map (function
              | RB x -> RB { x with len = fold (Mul (here, x.len)) }
              | RF _ as x -> x) in
            ws := List.rev_append (scale w) !ws; rs := List.rev_append (scale r) !rs) arms
      | S.Call (n, args, at) ->
          if Hashtbl.mem active n then ()   (* a self call: closed if this unit is (checked at its end) *)
          else (match List.find_opt (fun (g : S.gadget) -> g.S.gname = n) f.S.gadgets with
            | None -> refusal "%s calls `%s`, which the listing does not define" name n
            | Some g ->
                let s = unit_ g in
                if s.uw <> [] || s.ur <> [] then begin
                  if List.length g.S.gformals <> List.length args then
                    refusal "%s calls `%s` with %d arguments for %d formals" name n
                      (List.length args) (List.length g.S.gformals);
                  let bind = List.combine g.S.gformals args in
                  let sub e = fold (subst_idx bind e) in
                  let inst (it : ritem) = match map_item ~time:(fun t -> fold (Add (at, sub t))) sub it with
                    | RB b -> RB { b with origin = "a call of " ^ n }
                    | RF _ as x -> x in
                  l3t "call inst" (fun () ->
                  ws := List.rev_append (List.map inst s.uw) !ws;
                  rs := List.rev_append (List.map inst s.ur) !rs)
                end) in
    go p;
    (* SYSC_L3_TRACE=<unit> (the program too): each scope's writes and decode reads before they
       are matched *)
    if Sys.getenv_opt "SYSC_L3_TRACE" = Some name then
      Printf.eprintf "[l3 scope] %s\n  writes: %s\n  reads: %s\n%!" name
        (String.concat " | " (List.map item_text (List.rev !ws))) (String.concat " | " (List.map item_text (List.rev !rs)));
    let fused = l3t "fuse_families" (fun () -> fuse_families (List.rev !ws)) in
    l3t "cancel" (fun () -> cancel !cur name fused (List.rev !rs)) in
  List.iter (fun (g : S.gadget) -> if selected only g.S.gname then ignore (unit_ g)) f.S.gadgets;
  if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
    Hashtbl.iter (fun k v -> Printf.eprintf "[sysc]   L3 step %-20s %8.2f s\n%!" k v) l3_clock;
  if selected only "program" then begin
    let w, r = prof "L3" "program" (fun () -> attempt "program" f.S.body) in
    List.iter (fun i -> st.untiled <- ("program: " ^ item_text i) :: st.untiled) r;
    List.iter (fun i -> if has_syndrome i then st.undecoded <- ("program: " ^ item_text i) :: st.undecoded)
      (merge_adjacent w)
  end;
  st

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  div_blocks := false;
  site_blocks := false;
  l2_where := [];
  l2_count := 0;
  l2_point_envs := None;
  census_forms := false;
  Hashtbl.reset key_memo;
  Hashtbl.reset fan_cells;
  masked_slots := false;
  binder_counter := 0;
  Hashtbl.reset l3_clock
