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
         update) of the declared representative j;
       - the |Y+> encoder prepares the declared code's |Y+>.
       Along the way: every ancilla is used only between its request and its release and
       not after its measurement, no two operations hold one qubit at once, and every
       two-qubit gate starts after a completed route over both operands that no later
       route, request or release has invalidated. *)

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
    | S.Guard _ -> refusal "%s: a guard inside a helper body" what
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
  | S.PauliFrameUpdate -> m.M.frame_ns
  | k -> refusal "%s: `%s` inside a helper body" what (S.opkind_pretty k)

(* A gate or measurement as the discipline walk hands it on: each operand with the
   request that made it (None: a qubit the body did not request, so an input). *)
type use = { ev : event; operands : (qubit * int option) list }

(* Walk a straight-line body in time order, checking the discipline of its header comment;
   `on_use` receives every gate, measurement and frame update. *)
let walk_line (m : M.t) what (events : event list) (on_use : use -> unit) : unit =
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
             if not (routed a.key b.key ev.at) then
               refusal "%s: %s %s[%s], %s[%s] at %d ns has no completed route over both operands" what g
                 a.reg (pp a.index) b.reg (pp b.index) ev.at;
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
    | S.PauliFrameUpdate ->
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

let check_round (m : M.t) (code : Code.block) (g : S.gadget) (body : S.prog) : int =
  let what = g.S.gname in
  (* the helper's register, code and phase are read from its name alone; the rows it must
     measure are the declared code's (`Code.phase_checks`), never P2's *)
  let port = match Sysc_expand.round_helper_info g.S.gname with
    | Some k -> k.Sysc_expand.hport
    | None -> refusal "%s: not a round helper" what in
  let stabs = Array.of_list (try Sysc_expand.helper_checks code g.S.gname
                             with Failure msg | Invalid_argument msg -> refusal "%s: %s" what msg) in
  let n = Array.length stabs in
  (* each check is the operations on one requested ancilla *)
  let chunks : (int, (qubit * S.op list)) Hashtbl.t = Hashtbl.create (2 * n + 1) in
  (* per input qubit and Pauli, the checks that acted on it so far *)
  let seen : (string * char, int list) Hashtbl.t = Hashtbl.create 1024 in
  let before : (int * int, unit) Hashtbl.t = Hashtbl.create 1024 in
  walk_line m what (flatten what body) (fun (u : use) ->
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
      end) u.operands);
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
      | S.Gate2q gate, [ (c, _); (t, _) ] when ladder ->
          if c.key <> cq_key then
            refusal "%s: %s is not controlled by ancilla[cq]" what gate;
          let letter = match gate with "CNOT" -> Code.PX | "CY" -> Code.PY | "CZ" -> Code.PZ
            | _ -> refusal "%s: gate %s is not a controlled Pauli" what gate in
          gates := (block_offset what ~port t, letter) :: !gates
      | S.Gate1q "Z", [ (c, _) ] when ladder && c.key = cq_key -> incr signs
      | S.PauliFrameUpdate, _ when not ladder -> frames := u.ev.op :: !frames
      | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k));
    if fan then ()
    else if ladder then begin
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
          if got <> sites then refusal "%s: the frame update is not the declared row" what;
          (* its condition is the bands the caller passes: read i is [r_i, r_i + n_i), or the
             source cell r_i *)
          List.iteri (fun i (r : S.rec_band) ->
            let base = Var ("r" ^ string_of_int i) in
            let ok = fold r.S.rbase = base && (match r.S.rreg with
              | S.CSrc _ -> fold r.S.rlen = Lit 1
              | _ -> fold r.S.rlen = Var ("n" ^ string_of_int i)) in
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
  let ranged (p : S.prog) : (bool * idx * idx) option = match p with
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
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> collect b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> collect b) arms
    | S.Call (n, [ _; _; _; cw ], _) when is_fan n -> bases := fold cw :: !bases
    | S.Call (n, _, _) when is_fan n -> refusal "%s: a call of %s without its four arguments" what n
    | _ -> () in
  collect body;
  if !bases = [] then 0 else begin
    let ws = List.sort_uniq compare !bases in
    (* the widest request at each workspace base: the range no other operation may name *)
    let width : (idx, int) Hashtbl.t = Hashtbl.create 4 in
    let rec widths (p : S.prog) = match p with
      | S.Seq (a, b) -> widths a; widths b
      | S.Guard (_, b) -> widths b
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
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> ignore (go live [] b); (live, local)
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
          (match List.assoc_opt (fold cw) live with
           | None -> refusal "%s: the workspace ancilla[%s] of a call of %s is not requested before it" what (pp cw) n
           | Some k when k < need ->
               refusal "%s: the workspace ancilla[%s] of %d cells is narrower than the %d cells %s uses" what (pp cw) k need n
           | Some _ -> incr calls);
          (live, local) in
    ignore (go [] [] body);
    !calls
  end

(* ---- L1c: the |Y+> encoder ---- *)

let check_encoder (m : M.t) (code : Code.block) (g : S.gadget) (body : S.prog) : int =
  let what = g.S.gname ^ " in the listing" in
  let gates = ref [] in
  walk_line m what (flatten what body) (fun (u : use) ->
    let at (q, inst) =
      if inst <> None then refusal "%s: an operation on an ancilla the encoder requests itself" what;
      block_offset what ~port:true q in
    match u.ev.op.S.kind, u.operands with
    | S.Gate1q "H", [ a ] -> gates := Css_prep.H (at a) :: !gates
    | S.Gate1q "S", [ a ] -> gates := Css_prep.S (at a) :: !gates
    | S.Gate1q "Sdg", [ a ] -> gates := Css_prep.Sdg (at a) :: !gates
    | S.Gate1q "X", [ a ] -> gates := Css_prep.X (at a) :: !gates
    | S.Gate2q "CNOT", [ a; b ] -> gates := Css_prep.Cnot (at a, at b) :: !gates
    | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k));
  (match Css_prep.verify_y_plus code (List.rev !gates) with
   | Ok () -> ()
   | Error msg -> refusal "%s: the emitted circuit does not prepare |Y+>: %s" what msg);
  List.length !gates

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

type templates = { round_checks : int; alternatives : int; encoder_gates : int; fan_calls : int }

let templates ?only ~(machine : M.t) ~(code : Code.block) (f : S.sys_file) : templates =
  Hashtbl.reset fan_cells;
  List.fold_left (fun acc (g : S.gadget) ->
    let body () = S.gadget_body_for_export ~gadgets:f.S.gadgets g in
    if not (selected only g.S.gname) then acc else
    prof "L1" g.S.gname @@ fun () ->
    if Sysc_expand.is_round_helper g.S.gname then
      { acc with round_checks = acc.round_checks + check_round machine code g (body ()) }
    else if Sysc_expand.is_dispatch_helper g.S.gname then
      { acc with alternatives = acc.alternatives + check_dispatch machine code g (body ()) }
    else if Sysc_expand.is_encoder_helper g.S.gname then
      { acc with encoder_gates = acc.encoder_gates + check_encoder machine code g (body ()) }
    else acc) { round_checks = 0; alternatives = 0; encoder_gates = 0; fan_calls = 0 } f.S.gadgets
  |> fun acc ->
  (* the callers of the fan helpers, once every helper is checked *)
  if Hashtbl.length fan_cells = 0 then acc else
  let calls = List.fold_left (fun n (g : S.gadget) ->
    if not (selected only g.S.gname) || Sysc_expand.is_local_helper g.S.gname then n
    else n + check_fan_callers g.S.gname (S.gadget_body_for_export ~gadgets:f.S.gadgets g)) 0 f.S.gadgets in
  let calls = if only = None then calls + check_fan_callers "program" f.S.body else calls in
  { acc with fan_calls = calls }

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

let listing_census ~(invented : S.creg -> idx -> bool) (p : S.prog) : census =
  let rec go (p : S.prog) : census = match p with
    | S.Skip -> []
    | S.Seq (a, b) -> cadd (go a) (go b)
    | S.Op o ->
        (match o.S.kind with
         | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ ->
             List.fold_left (fun acc (r : S.rec_band) ->
               let k = match r.S.rreg with
                 | S.CSyn | S.CSeam -> "decoded:syndrome"
                 | S.CRec | S.CScratch -> "decoded:c"
                 | S.CSrc _ -> refusal "a decode reads the source record register" in
               cadd acc [ ((if invented r.S.rreg r.S.rbase then k ^ "+" else k), r.S.rlen) ]) [] o.S.reads
         | S.RequestMagic k -> [ (magic_key k, Lit 1) ]
         | _ -> [])
    | S.ForRange (v, lo, hi, _, b) -> cmap (Sysc_prove.sum_range v lo hi) (go b)
    | S.Guard (_, b) -> under_guard (go b)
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
             if Sysc_expand.is_derived_helper n then []
             else [ (call_key n, Lit 1) ]) in
  go p

type demand_env =
  { dcode : Code.block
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
    match e.dfamilies with
    | Some fs when not (Sysc_expand.is_port f) ->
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
  let stmt (s : Qec_ast.stmt) : census = match s with
    | Qec_ast.MergeOp (tgt, Some m) -> e.dseam <- Some (tgt, m.Qec_ast.mname, m.Qec_ast.mfan); []
    | Qec_ast.Split _ -> e.dseam <- None; []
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
        let own = List.fold_left (fun acc (f, first, _) ->
          cadd acc [ (rounds_key ?phase f, fold (Mul (first, rounds))) ]) [] slots in
        let fan = match e.dseam, site with
          | Some (_, n, Some fn), Some st when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
          | _ -> None in
        let members = match fan with
          | Some fn ->
              [ (rounds_key ?phase fn.Qec_ast.ffactor,
                 fold (Mul (rounds, Sysc_prove.sum_range fn.Qec_ast.fbinder fn.Qec_ast.flo fn.Qec_ast.fhi fn.Qec_ast.fmask))) ]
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
    | Qec_ast.PrepState (_, Qec_ast.PFresh _) -> reencode ~port:true e.dcode
    | Qec_ast.PrepState (_, Qec_ast.PLogical f) -> reencode ~port:false (code_of f)
    | Qec_ast.MeasLogical (f, _) -> if Sysc_expand.is_port f then [] else reencode ~port:false (code_of f)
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
    | Qec_ast.Seq (a, b) -> let x = go a in cadd x (go b)
    | Qec_ast.ForRange (v, lo, hi, b) ->
        let seam = e.dseam in
        let c = go b in
        if e.dseam != seam then e.dseam <- None;
        cmap (Sysc_prove.sum_range v lo hi) c
    | Qec_ast.Guard (_, b) ->
        let seam = e.dseam in
        let c = go b in
        if e.dseam != seam then e.dseam <- None;
        under_guard c
    | Qec_ast.Call (n, _) -> [ (call_key n, Lit 1) ] in
  go p

type demand_report =
  { units : int
  ; cadence : int                       (* idle entries of a multi-code file, checked as
                                           listing >= the .qec-only demand *)
  ; exact : int                         (* entries where the listing equals the demand *)
  ; more : (string * string * string * string) list   (* unit, entry, listing, demand *)
  ; unproved : (string * string * string * string) list
  ; unchecked : string list }           (* compiler-introduced units with no .qec demand *)

let demand ?only ~(code : Code.block) ~(data_family : string) ~(extent : idx * idx)
    (q : Qec_ast.qec_file) (f : S.sys_file) : demand_report =
  let synth = List.exists (fun (g : Qec_ast.gadget) -> Sysc_expand.has_prefix "synthItem" g.Qec_ast.gname) q.Qec_ast.gadgets in
  let count formals = List.find_map (function
    | Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals in
  let exact = ref 0 and more = ref [] and unproved = ref [] and cadence = ref 0 in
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
    let e = { dcode = code; dfamily = data_family; dcount = count formals; dsynth = synth
            ; dfamilies = families formals; dspan; dcadence = 0; dseam = None } in
    (* A gadget names its invented frames; the program's start at its .qec extents. *)
    let invented (reg : S.creg) (base : idx) =
      let syn = (match reg with S.CSyn | S.CSeam -> true | _ -> false) in
      if name = "program" then Sysc_prove.geq base (if syn then fst extent else snd extent)
      else List.mem (if syn then Sysc_alloc.frame_is else Sysc_alloc.frame_ic) (Sysc_ir.expr_vars base) in
    let want = qec_census e qbody and have = listing_census ~invented lbody in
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
          Sysc_lin.with_facts ~ge ~ne (fun () -> k (Some ctx)) in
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
            (match fold b with
             | Mul (p, c) when free c && count p <> None -> Mul (Option.get (count p), c)
             | Mul (c, p) when free c && count p <> None -> Mul (Option.get (count p), c)
             | b' -> (match count b' with Some k -> k | None -> Sum (v, n, b)))
        | Add (a, b) -> Add (presence_sums a, presence_sums b)
        | Mul (a, b) -> Mul (presence_sums a, presence_sums b)
        | Sub (a, b) -> Sub (presence_sums a, presence_sums b)
        | e -> e in
      let decide e = if ctx = None then e
        else fold (presence_sums (fold (Sysc_opt.decide_presences ~sums:true (fold e)))) in
      let h = decide h and w = decide w in
      if Sysc_prove.equal ?ctx h w then incr exact
      else if Sysc_prove.geq ?ctx h w then more := (name, k, pp h, pp w) :: !more
      else begin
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

" name k verdict (pp h) (pp w);
             close_out oc
         | None -> ());
        unproved := (name, k ^ " [" ^ verdict ^ "]", pp h, pp w) :: !unproved
      end) rows in
  let unchecked = ref [] in
  List.iter (fun (g : S.gadget) ->
    match List.find_opt (fun (x : Qec_ast.gadget) -> x.Qec_ast.gname = g.S.gname) q.Qec_ast.gadgets with
    | Some x ->
        if selected only g.S.gname then
          prof "L2" g.S.gname (fun () -> unit_ g.S.gname x.Qec_ast.gformals x.Qec_ast.gbody g.S.gbody)
    | None -> if not (Sysc_expand.is_local_helper g.S.gname) then unchecked := g.S.gname :: !unchecked) f.S.gadgets;
  List.iter (fun (x : Qec_ast.gadget) ->
    if not (List.exists (fun (g : S.gadget) -> g.S.gname = x.Qec_ast.gname) f.S.gadgets) then
      refusal "the .qec gadget `%s` has no unit in the listing" x.Qec_ast.gname) q.Qec_ast.gadgets;
  if selected only "program" then
    prof "L2" "program" (fun () -> unit_ "program" q.Qec_ast.prog_formals q.Qec_ast.body f.S.body);
  { units = List.length q.Qec_ast.gadgets + 1; cadence = !cadence; exact = !exact; more = List.rev !more
  ; unproved = List.rev !unproved; unchecked = List.rev !unchecked }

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
        (* a callee's leftover `c` writes are not followed: no caller decodes them *)
        let w = if Sysc_expand.is_round_helper g.S.gname then w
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
        | S.Guard (_, b) -> binders b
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
           | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ ->
               rs := List.filter_map (band o.S.at "a decode") o.S.reads @ !rs
           | _ -> ())
      | S.ForRange (v, lo, hi, per, b) ->
          let w, r = scope name b in
          let per = if S.declared_step v per || List.mem v (Sysc_ir.expr_vars per) then None else Some per in
          l3t "lift_loop" (fun () ->
          ws := List.rev_append (lift_loop ~write:true v lo hi per w) !ws;
          rs := List.rev_append (lift_loop ~write:false v lo hi per r) !rs)
      | S.Guard (_, b) ->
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
