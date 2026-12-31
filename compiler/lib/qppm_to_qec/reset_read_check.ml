(* `reset-read`: its side condition, proved for every application.

   The rule (`Lower_fuse.match_reset`) rewrites

       H q;  measure Z q -> c;  when c: [ body; frame X q ]

   into a destructive X read of q, a reset of q to |0> and `when c: body`.  The two are the same
   program only if the body does not act on q: in the source the body runs with q in |1>, after
   the rewrite with q in |0>.  The rule asks that the body does not NAME q.  A qubit named by
   another index expression is another qubit only if the two expressions differ at every
   valuation the unit runs at, and the rule does not ask that.

   Here it is proved, for each application the pass recorded (`Lower_fuse.reset_reads`): every
   data qubit the guarded body names is of another family than q, or its block or its logical
   index differs from q's at every valuation, from
   - the unit's own preconditions: the `requires` the lowered gadget carries (`prepare_qec
     --requires`: its `.qppm` spec's, in the lowered names, and the layout's, among them that each
     block index it uses is inside its family, without which `w - 1280` is not linear), its
     quantified conjuncts at the indices in scope;
   - `lo <= v < hi` for each loop around the application;
   - `k^e >= 1` for a power of a literal base k >= 1;
   - the values the specializer fixed (`--specialize NAME=VALUE`, and a formal every call passes
     one constant), as equalities: the body is written with the values, a precondition may still
     name the parameter.
   The prover is the staged compiler's (`Sysc_lin`, `Sysc_prove`): it proves or fails to prove.
   An application that is not proved is reported; the driver refuses the output then.  The check
   changes nothing of what the lowering writes. *)
open Gexpr

type verdict = { unit_name : string; read : string; proved : int; not_proved : string list }

let factor_text (f : Qec_ast.lfactor) : string =
  Printf.sprintf "%s[%s][%s]" f.Qec_ast.lfam (pp (fold f.Qec_ast.patch)) (pp (fold f.Qec_ast.logical))

(* a >= b under the facts in force, or by the polynomial prover with [pairs] (x >= y) as context *)
let at_least (pairs : (idx * idx) list) (a : idx) (b : idx) : bool =
  let form e = Exact_forms.exact (fold e) in
  Linear_bounds.provable_ge (Linear_facts.fsub (form a) (form b))
  || (try Sysc_prove.geq a b with _ -> false)
  || pairs <> []
     &&
     try
       let c0 = Sysc_prove.empty () in
       let ctx =
         List.fold_left
           (fun cx (x, y) ->
             Sysc_prove.extend cx (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
           c0 pairs
       in
       Sysc_prove.geq ~ctx a b
     with _ -> false

let rec powers (e : idx) : idx list =
  match e with
  | Pow (Lit k, x) when k >= 1 -> e :: powers x
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> powers a @ powers b
  | _ -> []

(* Runs [k] with `differ a b`: two index expressions proved different, under the unit's carried preconditions, the
   values the specializer fixed and the ranges of the enclosing loops. *)
let in_context ~(requires : Requires.t) ~(fixed : (string * int) list) ~(loops : (string * idx * idx) list)
    (k : (idx -> idx -> bool) -> 'a) : 'a =
  let ranges =
    List.concat_map (fun (v, lo, hi) -> [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]) loops
    @ List.concat_map (fun (n, k) -> [ (Var n, Lit k); (Lit k, Var n) ]) fixed
  in
  let ge0, ne0 = Linear_bounds.facts_of_requires requires in
  let form e = Exact_forms.exact (fold e) in
  let facts pairs = List.map (fun (x, y) -> Linear_facts.fsub (form x) (form y)) pairs in
  Linear_bounds.without_facts @@ fun () ->
  Linear_bounds.with_facts ~ge:ge0 ~ne:ne0 @@ fun () ->
  Linear_bounds.with_facts ~ge:(facts ranges) @@ fun () ->
  let q0 = !Conditional_facts.quantified in
  Conditional_facts.quantified := Conditional_facts.quantified_of requires;
  Fun.protect ~finally:(fun () -> Conditional_facts.quantified := q0) @@ fun () ->
  let terms = Lit 0 :: List.concat_map (fun (v, _, _) -> [ Var v; Add (Var v, Lit 1) ]) loops in
  let qg, qn = Conditional_facts.instances terms in
  Linear_bounds.with_facts ~ge:qg ~ne:qn @@ fun () ->
  k (fun (a : idx) (b : idx) ->
      let ones =
        List.map (fun p -> (p, Lit 1)) (List.sort_uniq compare (powers (fold a) @ powers (fold b)))
      in
      let pairs = Linear_bounds.ge_pairs requires @ ranges @ ones in
      Linear_bounds.with_facts ~ge:(facts ones) @@ fun () ->
      Conditional_facts.known_distinct a b
      || at_least pairs a (fold (Add (b, Lit 1)))
      || at_least pairs b (fold (Add (a, Lit 1))))

(* The wire of an operand a layout placed on a family of k logical qubits a block: the layout's map is
   w ↦ (w / k, w mod k) (`Code_layout.place`), which sends two wires to one qubit only if they are equal. *)
let placed_wire (f : Qec_ast.lfactor) : (idx * int) option =
  match (fold f.Qec_ast.patch, fold f.Qec_ast.logical) with
  | Div (w, Lit k), Mod (w', Lit k') when k = k' && k >= 1 && w = w' -> Some (w, k)
  | _ -> None

(* One application: the qubits of [body] proved apart from [q], and those not proved. *)
let application ~(requires : Requires.t) ~(fixed : (string * int) list)
    ((unit_name, q, body, loops) :
      string * Qec_ast.lfactor * Qec_ast.lfactor list * (string * idx * idx) list) : verdict =
  in_context ~requires ~fixed ~loops @@ fun differ ->
  let apart (x : Qec_ast.lfactor) : bool =
    (not (String.equal x.Qec_ast.lfam q.Qec_ast.lfam))
    || differ x.Qec_ast.patch q.Qec_ast.patch
    || differ x.Qec_ast.logical q.Qec_ast.logical
    ||
    match (placed_wire x, placed_wire q) with Some (a, k), Some (b, k') -> k = k' && differ a b | _ -> false
  in
  let body =
    List.sort_uniq compare
      (List.map (fun (x : Qec_ast.lfactor) -> { x with Qec_ast.lkind = Qppm_ast.Z }) body)
  in
  let ok, bad = List.partition apart body in
  { unit_name; read = factor_text q; proved = List.length ok; not_proved = List.map factor_text bad }

(* Every application recorded since the pass's counts were reset (the driver may lower a source
   more than once: an application recorded again counts once).  [requires]: each unit's carried
   preconditions by its name; [fixed]: the values the specializer fixed for a unit, the program's
   parameters and that unit's own formals. *)
let check ~(requires : (string * Requires.t) list) ~(fixed : string -> (string * int) list) () : verdict list
    =
  List.map
    (fun ((u, _, _, _) as a) ->
      application ~requires:(Option.value ~default:[] (List.assoc_opt u requires)) ~fixed:(fixed u) a)
    (List.sort_uniq compare !Lower_fuse.reset_reads)

(* The report lines, and whether every application is proved. *)
let report (vs : verdict list) : string list * bool =
  let bad = List.filter (fun v -> v.not_proved <> []) vs in
  ( Printf.sprintf
      "reset-read: %d application%s; the read qubit is proved apart from every data qubit its guarded body \
       names in %d"
      (List.length vs)
      (if List.length vs = 1 then "" else "s")
      (List.length vs - List.length bad)
    :: List.map
         (fun v ->
           Printf.sprintf
             "reset-read NOT PROVED in `%s`: the body names %s, not proved to be another qubit than the read \
              %s"
             v.unit_name (String.concat ", " v.not_proved) v.read)
         bad,
    bad = [] )
