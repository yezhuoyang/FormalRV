(* Listing checks, the walk of a straight-line body: the discipline of its qubits and records. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine

exception Refusal of string

let refusal fmt = Printf.ksprintf (fun s -> raise (Refusal s)) fmt

(* `a - b` when it is one literal at every valuation. *)
let lit_diff (a : idx) (b : idx) : int option =
  let ta, ca = Exact_forms.exact (fold a) and tb, cb = Exact_forms.exact (fold b) in
  if List.sort compare ta = List.sort compare tb then Some (ca - cb) else None

(* A qubit is named as the listing prints it: the register's printed name and the index. *)
let reg_name (what : string) : S.reg -> string = function
  | S.RData -> "data"
  | S.RAnc | S.RAncPatch -> "ancilla"
  | S.RSyn -> refusal "%s: an operand in a register that holds no physical qubit" what

type qubit = { reg : string; index : idx; key : string }

(* the canonical key of an index, remembered by its structure: a helper names the same few
   thousand qubits in every one of its arms, and the key is a polynomial's printing *)
let key_memo : (idx, string) Hashtbl.t = Hashtbl.create 4096

let index_key (e : idx) : string =
  match Hashtbl.find_opt key_memo e with
  | Some k -> k
  | None ->
      let k = Polynomial_forms.canon_key (fold e) in
      if Hashtbl.length key_memo > 200_000 then Hashtbl.reset key_memo;
      Hashtbl.replace key_memo e k;
      k

let qubit_of what (r : S.reg) (e : idx) : qubit =
  let reg = reg_name what r in
  { reg; index = e; key = reg ^ ":" ^ index_key e }

(* The qubits of an operand list; a range `[a:b]` must have a literal width. *)
let site_qubits what (ss : S.site list) : qubit list =
  List.concat_map
    (fun (s : S.site) ->
      match s.S.shi with
      | None -> [ qubit_of what s.S.sreg s.S.sidx ]
      | Some h -> (
          match lit_diff h s.S.sidx with
          | Some d when d >= 0 ->
              List.init (d + 1) (fun i -> qubit_of what s.S.sreg (fold (Add (s.S.sidx, Lit i))))
          | _ -> refusal "%s: an operand range of symbolic width" what))
    ss

(* Straight-line bodies *)

type event = { at : int; ord : int; op : S.op }

(* The operations of a body without calls, guards or dispatches, each at its literal start
   time; a loop of literal bounds and period runs trip i at its body's times plus i periods. *)
let flatten what (p : S.prog) : event list =
  let out = ref [] and ord = ref 0 in
  let rec go shift = function
    | S.Skip -> ()
    | S.Seq (a, b) ->
        go shift a;
        go shift b
    | S.Op o -> (
        match fold o.S.at with
        | Lit t ->
            out := { at = t + shift; ord = !ord; op = o } :: !out;
            incr ord
        | e -> refusal "%s: an operation starts at the symbolic time `%s`" what (pp e))
    | S.ForRange (v, lo, hi, per, b) -> (
        if S.declared_step v per then refusal "%s: a loop with a declared step" what;
        match (fold lo, fold hi, fold per) with
        | Lit lo, Lit hi, Lit per ->
            for i = lo to hi - 1 do
              go (shift + ((i - lo) * per)) (S.map_indices (fun e -> fold (subst_idx [ (v, Lit i) ] e)) b)
            done
        | _ -> refusal "%s: a loop of symbolic bounds or period" what)
    | S.Call (n, _, _) -> refusal "%s: a call of `%s` inside a helper body" what n
    | S.Guard _ | S.GuardNot _ -> refusal "%s: a guard inside a helper body" what
    | S.Case _ -> refusal "%s: a dispatch inside a straight-line body" what
  in
  go 0 p;
  List.stable_sort (fun a b -> compare (a.at, a.ord) (b.at, b.ord)) !out

let duration (m : M.t) what (o : S.op) : int =
  match o.S.kind with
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
  let kill keys =
    List.iter
      (fun k ->
        match Hashtbl.find_opt by_key k with
        | Some ids ->
            List.iter (Hashtbl.remove routes) ids;
            Hashtbl.remove by_key k
        | None -> ())
      keys
  in
  let add_route keys ready =
    incr next_route;
    let id = !next_route in
    let members = Hashtbl.create (List.length keys) in
    List.iter
      (fun k ->
        Hashtbl.replace members k ();
        Hashtbl.replace by_key k (id :: Option.value ~default:[] (Hashtbl.find_opt by_key k)))
      keys;
    Hashtbl.replace routes id (ready, members)
  in
  let routed a b at =
    match Hashtbl.find_opt by_key a with
    | None -> false
    | Some ids ->
        List.exists
          (fun id ->
            match Hashtbl.find_opt routes id with
            | Some (ready, members) -> ready <= at && Hashtbl.mem members b
            | None -> false)
          ids
  in
  let hold (ev : event) dur (q : qubit) =
    (match Hashtbl.find_opt busy q.key with
    | Some t when ev.at < t ->
        refusal "%s: %s[%s] is held until %d ns and `%s` starts at %d ns" what q.reg (pp q.index) t
          (S.opkind_pretty ev.op.S.kind) ev.at
    | _ -> ());
    Hashtbl.replace busy q.key (ev.at + dur)
  in
  let usable (ev : event) (q : qubit) : int option =
    if Hashtbl.mem measured q.key then
      refusal "%s: %s[%s] is used at %d ns after its measurement" what q.reg (pp q.index) ev.at;
    Hashtbl.find_opt live q.key
  in
  List.iter
    (fun (ev : event) ->
      let o = ev.op in
      let dur = duration m what o in
      let qs = site_qubits what o.S.sites in
      match o.S.kind with
      | S.RequestAncilla n ->
          if fold n <> Lit (List.length qs) then
            refusal "%s: a request's count differs from its operand range" what;
          List.iter
            (fun q ->
              if q.reg <> "ancilla" then refusal "%s: a request of %s[%s]" what q.reg (pp q.index);
              if Hashtbl.mem live q.key then refusal "%s: ancilla[%s] is requested twice" what (pp q.index);
              hold ev dur q;
              incr instances;
              Hashtbl.replace live q.key !instances)
            qs;
          kill (List.map (fun q -> q.key) qs)
      | S.ReleaseAncilla n ->
          if fold n <> Lit (List.length qs) then
            refusal "%s: a release's count differs from its operand range" what;
          List.iter
            (fun q ->
              if not (Hashtbl.mem live q.key) then
                refusal "%s: ancilla[%s] is released and was not requested" what (pp q.index);
              hold ev dur q;
              Hashtbl.remove live q.key;
              Hashtbl.remove measured q.key)
            qs;
          kill (List.map (fun q -> q.key) qs)
      | S.Route ->
          if List.length qs < 2 then refusal "%s: a route names fewer than two qubits" what;
          List.iter
            (fun q ->
              ignore (usable ev q);
              hold ev dur q)
            qs;
          let keys = List.map (fun q -> q.key) qs in
          kill keys;
          add_route keys (ev.at + dur)
      | S.Gate2q g -> (
          match qs with
          | [ a; b ] ->
              if a.key = b.key then refusal "%s: %s acts on one qubit twice" what g;
              let ia = usable ev a and ib = usable ev b in
              hold ev dur a;
              hold ev dur b;
              (* a completed route, else the exemption (`on_exempt`: this gate is passed by it) *)
              if not (routed a.key b.key ev.at) then begin
                if local a ia && local b ib then on_exempt ()
                else
                  refusal "%s: %s %s[%s], %s[%s] at %d ns has no completed route over both operands" what g
                    a.reg (pp a.index) b.reg (pp b.index) ev.at
              end;
              on_use { ev; operands = [ (a, ia); (b, ib) ] }
          | _ -> refusal "%s: %s does not name two qubits" what g)
      | S.Gate1q g -> (
          match qs with
          | [ a ] ->
              let ia = usable ev a in
              hold ev dur a;
              on_use { ev; operands = [ (a, ia) ] }
          | _ -> refusal "%s: %s does not name one qubit" what g)
      | S.Measure _ -> (
          match qs with
          | [ a ] ->
              let ia = usable ev a in
              hold ev dur a;
              on_use { ev; operands = [ (a, ia) ] };
              Hashtbl.replace measured a.key ()
          | _ -> refusal "%s: a measurement does not name one qubit" what)
      | S.PauliFrameUpdate | S.PauliFrameTable ->
          on_use { ev; operands = List.map (fun q -> (q, usable ev q)) qs }
      | k -> refusal "%s: `%s` inside a helper body" what (S.opkind_pretty k))
    events;
  if Hashtbl.length live <> 0 then
    refusal "%s: %d requested ancilla(s) are never released" what (Hashtbl.length live)

let reset () = Hashtbl.reset key_memo
