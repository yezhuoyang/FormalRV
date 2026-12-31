(* Optimization `cat-gates`: a unit in the operations of a bias-preserving qubit.

   A dissipative cat qubit is prepared in |0> or |+>, takes CNOT gates and is measured in X or
   Z; it has no Hadamard and no CZ gate (arXiv:2610.37839, Sec. `sssec:cat_qubits_physics` of its
   source).  P2 measures a Pauli product through a control qubit: a Hadamard on a fresh qubit, one
   controlled Pauli per site, an X readout.  A merge's own qubit starts with a Hadamard too, takes
   a CNOT from each control and is read in Z.  For a product of Z letters these are CZ gates.

   The pass rewrites a unit after C2 has checked it, by two exact identities, with H_x the
   Hadamard on x:

     H_x CZ(x, q) H_x = CNOT(q, x)          (H_x H_a) CNOT(x, a) (H_x H_a) = CNOT(a, x)

   A window is a Hadamard on a qubit x of a group of fresh qubits, later in the same sequence
   an X readout of x, and between them x only as the control of CZ and CNOT gates (and under a Z,
   the sign of a negative row).  A window holding a CZ is rewritten: the Hadamard goes, every
   gate is conjugated by H_x, the Z becomes an X and the readout is in Z; this is the same
   channel whatever the state of x, up to the state x is left in, so x must not be used again in
   the sequence.  Each CNOT of such a window must target a qubit of a group of
   fresh qubits, a merge qubit, and that group is conjugated for the whole unit: its preparing
   Hadamard goes, its CNOTs are the conjugated ones of the windows, its readouts change basis.
   The Hadamards between two of its gates cancel in pairs, which needs the preparing Hadamard
   before every other use of the group and no other gate on it: both are checked, in the order of
   the text.

   What the pass cannot express it refuses, naming the operation: a window with both a CZ and a
   CNOT onto a data qubit (a product with X and Z letters on the data), a CZ, CY, S or S-dagger
   outside a window, a Hadamard on a data qubit.  A window with CNOT gates only (a product of X
   letters) is in the operations already; its Hadamard on a fresh qubit is the preparation of
   |+>, and so is every Hadamard that remains on a qubit of a group.  [windows], [conjugated] and
   [plus_preparations] count the three.

   A factor whose logical index is not a number in its unit is coupled by a call of the row's
   alternative of `logicalLadder<K>(sel, cq, dbase)` (`Expand_ladders.ladder_helper`).  For K = Z the
   alternatives are CZ gates from `cq`.  The same identity serves: the helper's every CZ(cq, q)
   becomes CNOT(q, cq) and its sign Z on `cq` an X, and a window whose control is the `cq` of such a
   call is rewritten as one that holds a CZ.  The helper is rewritten whenever the option is on, so
   a call of it outside a window is refused.  [dispatched] counts the rewritten helpers.

   Entry points: [apply], called by `Sysc.compile` on every unit, and [left_as_written], the units
   `cat-rotations-outside` keeps as P2 wrote them. *)

open Sysc_ir

exception Not_cat of string

let windows = ref 0
let conjugated = ref 0
let plus_preparations = ref 0
let dispatched = ref 0

let reset () =
  windows := 0;
  conjugated := 0;
  plus_preparations := 0;
  dispatched := 0

(* the Pauli letter of a `logicalLadder<K>` helper, by its name *)
let ladder_letter (name : string) : char option =
  let p = Expand_env.ladder_prefix in
  if Expand_env.has_prefix p name && String.length name > String.length p then Some name.[String.length p]
  else None

let fail fmt = Printf.ksprintf (fun s -> raise (Not_cat s)) fmt

let same (q : qubit) (r : qubit) : bool =
  match (q, r) with QG (g, e), QG (h, f) -> g = h && Gexpr.fold e = Gexpr.fold f | _ -> false

(* whether a statement is the call of a Z ladder's alternative with [x] as its check qubit `cq` *)
let ladder_call (x : qubit) : prog -> bool = function
  | Call (name, [ _; cq; _ ]) when ladder_letter name = Some 'Z' -> (
      match x with
      | QG (g, e) -> Gexpr.fold cq = Gexpr.fold (Gexpr.Add (Gexpr.Var (Expand_env.base_var g), e))
      | _ -> false)
  | _ -> false

(* whether a statement names a qubit of group [g] *)
let names_group (g : string) (p : prog) : bool =
  List.exists (fun o -> List.exists (fun q -> group_of q = Some g) (op_qubits o)) (ops_of p)

(* The readout that closes the window opened by the Hadamard on [x] at [l.(i)], if the statements
   between use [x] as a window does. *)
let window_end (l : prog array) (i : int) (x : qubit) : int option =
  let g = match x with QG (g, _) -> g | _ -> "" in
  let n = Array.length l in
  let rec go k =
    if k >= n then None
    else
      match l.(k) with
      | Op (Meas (Sys_ast.BX, q, _)) when same q x -> Some k
      | Op (G2 (("CZ" | "CNOT"), a, b)) when same a x && not (same b x) -> go (k + 1)
      | Op (G1 ("Z", q)) when same q x -> go (k + 1)
      | Op o when List.exists (fun q -> same q x) (op_qubits o) -> None
      | Op _ | Skip | Def _ | IDef _ -> go (k + 1)
      | s when ladder_call x s -> go (k + 1)
      | (Seq _ | For _ | Guard _ | GuardNot _ | Call _ | Cases _) as s ->
          if names_group g s then None else go (k + 1)
  in
  go (i + 1)

(* the gates of the window (i, j) of [x] *)
let window_gates (l : prog array) (i : int) (j : int) (x : qubit) : (string * qubit) list =
  let acc = ref [] in
  for k = i + 1 to j - 1 do
    match l.(k) with
    | Op (G2 (g, a, b)) when same a x -> acc := (g, b) :: !acc
    (* the alternative of a Z ladder: CZ gates from x onto its block, named here by x itself *)
    | s when ladder_call x s -> acc := ("CZ", x) :: !acc
    | _ -> ()
  done;
  List.rev !acc

(* every sequence of a unit, as an array of statements, outermost first *)
let rec sequences (f : prog array -> unit) (p : prog) : unit =
  let l = Array.of_list (items p) in
  f l;
  Array.iter
    (function
      | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> sequences f b
      | Cases (_, alts) -> List.iter (fun (_, b) -> sequences f b) alts
      | Skip | Op _ | Seq _ | Call _ | Def _ | IDef _ -> ())
    l

(* A Z ladder's alternatives, conjugated on `cq`: CZ(cq, q) becomes CNOT(q, cq) and Z on cq an X. *)
let conjugate_ladder (name : string) (body : prog) : prog =
  let cq = function QP (Gexpr.Var "cq") -> true | _ -> false in
  let rec go = function
    | Op (G2 ("CZ", a, b)) when cq a -> Op (G2 ("CNOT", b, a))
    | Op (G1 ("Z", a)) when cq a -> Op (G1 ("X", a))
    | Op o -> fail "%s: %s is not a CZ from the check qubit of a Z row" name (op_pretty o)
    | Seq (a, b) -> Seq (go a, go b)
    | Cases (sel, alts) -> Cases (sel, List.map (fun (k, b) -> (k, go b)) alts)
    | Skip -> Skip
    | For _ | Guard _ | GuardNot _ | Call _ | Def _ | IDef _ ->
        fail "%s: not the alternatives of a ladder" name
  in
  incr dispatched;
  go body

let apply (name : string) (body : prog) : prog =
  if ladder_letter name = Some 'Z' then conjugate_ladder name body
  else
    let fresh = Hashtbl.create 16 in
    ignore
      (fold_prog (fun () -> function Def (g, _, GPhys) -> Hashtbl.replace fresh g () | _ -> ()) () body);
    let is_fresh = function QG (g, _) -> Hashtbl.mem fresh g | _ -> false in
    (* the merge groups: the CNOT targets of the windows that hold a CZ *)
    let merge = Hashtbl.create 16 in
    sequences
      (fun l ->
        Array.iteri
          (fun i s ->
            match s with
            | Op (G1 ("H", x)) when is_fresh x -> (
                match window_end l i x with
                | Some j ->
                    let gates = window_gates l i j x in
                    if List.exists (fun (g, _) -> g = "CZ") gates then
                      List.iter
                        (fun (g, b) ->
                          match (g, b) with
                          | "CNOT", QG (t, _) when is_fresh b -> Hashtbl.replace merge t ()
                          | _ -> ())
                        gates
                | None -> ())
            | _ -> ())
          l)
      body;
    let is_merge = function QG (t, _) -> Hashtbl.mem merge t | _ -> false in
    let prepared = Hashtbl.create 16 and used = Hashtbl.create 16 in
    let turned = ref [] in
    let use q = match q with QG (t, _) when Hashtbl.mem merge t -> Hashtbl.replace used t () | _ -> () in
    let rec rewrite (p : prog) : prog =
      let l = Array.of_list (items p) in
      let n = Array.length l in
      let i = ref 0 in
      while !i < n do
        (match l.(!i) with
        | Op (G1 ("H", x)) when is_fresh x -> (
            match window_end l !i x with
            | Some j ->
                let gates = window_gates l !i j x in
                let turn = List.exists (fun (g, b) -> g = "CZ" || (g = "CNOT" && is_merge b)) gates in
                if turn then begin
                  (* a control read in Z is left in another state than one read in X *)
                  for k = j + 1 to n - 1 do
                    match l.(k) with
                    | Op o when List.exists (fun q -> same q x) (op_qubits o) ->
                        fail "%s: %s is used again after its readout" name (qubit_pretty x)
                    | _ -> ()
                  done;
                  List.iter
                    (fun (g, b) ->
                      if g = "CNOT" && (not (is_merge b)) && not (same b x) then
                        fail
                          "%s: the product measured through %s has Z letters and an X letter on %s; a CNOT \
                           cannot couple both to one control"
                          name (qubit_pretty x) (qubit_pretty b))
                    gates;
                  for k = !i + 1 to j - 1 do
                    match l.(k) with
                    | s when ladder_call x s -> () (* its alternatives are conjugated in the helper *)
                    | Op (G2 (_, a, b)) when same a x ->
                        use b;
                        l.(k) <- Op (G2 ("CNOT", b, a))
                    | Op (G1 ("Z", q)) when same q x -> l.(k) <- Op (G1 ("X", q))
                    | _ -> ()
                  done;
                  (match l.(j) with Op (Meas (_, q, r)) -> l.(j) <- Op (Meas (Sys_ast.BZ, q, r)) | _ -> ());
                  l.(!i) <- Skip;
                  turned := x :: !turned;
                  incr windows
                end
            | None ->
                if is_merge x then begin
                  let t = match x with QG (t, _) -> t | _ -> "" in
                  if Hashtbl.mem used t then
                    fail "%s: the Hadamard on %s comes after another use of its group" name (qubit_pretty x);
                  Hashtbl.replace prepared t ();
                  l.(!i) <- Skip
                end)
        | Op (Meas (b, q, r)) when is_merge q ->
            use q;
            l.(!i) <- Op (Meas ((match b with Sys_ast.BX -> Sys_ast.BZ | Sys_ast.BZ -> Sys_ast.BX), q, r))
        | For (v, lo, hi, b) -> l.(!i) <- (match rewrite b with Skip -> Skip | b -> For (v, lo, hi, b))
        | Guard (bs, b) -> l.(!i) <- Guard (bs, rewrite b)
        | GuardNot (bs, b) -> l.(!i) <- GuardNot (bs, rewrite b)
        | Cases (sel, alts) -> l.(!i) <- Cases (sel, List.map (fun (k, b) -> (k, rewrite b)) alts)
        | Skip | Op _ | Seq _ | Call _ | Def _ | IDef _ -> ());
        incr i
      done;
      seq_all (Array.to_list l)
    in
    let body = rewrite body in
    Hashtbl.iter
      (fun t () ->
        if not (Hashtbl.mem prepared t) then
          fail "%s: the merge qubits of group %s are not prepared by a Hadamard" name t;
        incr conjugated)
      merge;
    (* a Z ladder's alternatives are conjugated, so each of its calls must be in a window the pass
     rewrote: its check qubit the control of one *)
    sequences
      (fun l ->
        Array.iter
          (fun s ->
            match s with
            | Call (callee, [ _; cq; _ ]) when ladder_letter callee = Some 'Z' ->
                if not (List.exists (fun x -> ladder_call x s) !turned) then
                  fail "%s: the call of %s with check qubit %s is not in a window the pass rewrites" name
                    callee (Gexpr.pp cq)
            | _ -> ())
          l)
      body;
    (* what remains must be in the operations *)
    List.iter
      (fun o ->
        match o with
        | G2 ("CNOT", a, _) when is_merge a -> ()
        | G2 (_, a, b) when is_merge a || is_merge b ->
            fail "%s: %s acts on a conjugated merge qubit outside a window" name (op_pretty o)
        | G1 (_, q) when is_merge q -> fail "%s: %s acts on a conjugated merge qubit" name (op_pretty o)
        | (Frame (_, sites) | Rotate (_, _, _, _, _, sites)) when List.exists (fun (q, _) -> is_merge q) sites
          ->
            fail "%s: %s names a conjugated merge qubit" name (op_pretty o)
        | G2 (("CZ" | "CY"), _, _) | G1 (("S" | "Sdg"), _) ->
            fail "%s: %s is not an operation of a cat qubit" name (op_pretty o)
        | G1 ("H", QG _) -> incr plus_preparations
        | G1 ("H", _) -> fail "%s: %s is a Hadamard on a data qubit" name (op_pretty o)
        | _ -> ())
      (ops_of body);
    body

(* `cat-rotations-outside`

   The item gadgets of a rotation's Clifford+T word hold gates a cat qubit does not have, and stay
   as P2 wrote them.  On a block with several logical qubits an item names its row by a parameter,
   so its factor on that row is a call of the row's ladder, and the ladder decides what the item
   may be:

   - an item that calls a Z ladder is not kept.  That ladder's alternatives are conjugated for
     every caller ([conjugate_ladder]), so the item's windows are rewritten with them, by [apply]
     like any unit's; kept as written it would call CNOT gates onto its control where it wrote CZ
     gates from it, another channel;
   - a Y ladder is kept as written when it is called, and every call of it is in an item that is
     kept: the Y-controlled gate of such an item is that call, as its own CY is on a block with
     one logical qubit.  A Y ladder some other unit calls goes to [apply], which refuses its CY.

   [left_as_written ~item units]: the names of the items kept and of the Y ladders kept, of the
   units given as (name, body). *)
let callees (body : prog) : string list =
  fold_prog (fun acc -> function Call (name, _) -> name :: acc | _ -> acc) [] body

let left_as_written ~(item : string -> bool) (units : (string * prog) list) : string list * string list =
  let called = List.map (fun (name, body) -> (name, callees body)) units in
  let items =
    List.filter_map
      (fun (name, cs) ->
        if item name && not (List.exists (fun c -> ladder_letter c = Some 'Z') cs) then Some name else None)
      called
  in
  let ladders =
    List.filter_map
      (fun (name, _) ->
        if ladder_letter name <> Some 'Y' then None
        else
          let callers = List.filter_map (fun (u, cs) -> if List.mem name cs then Some u else None) called in
          if callers <> [] && List.for_all (fun u -> List.mem u items) callers then Some name else None)
      units
  in
  (items, ladders)
