(* Linear forms, the quantified and conditional clauses of the unit being scheduled. *)

open Gexpr
open Linear_facts
open Linear_bounds

(* The quantified and conditional clauses of the unit being scheduled. *)
let quantified : Requires.clause list ref = ref []

(* [k] with [clauses] as the quantified and conditional clauses, and no other *)
let with_quantified (clauses : Requires.clause list) (k : unit -> 'a) : 'a =
  let before = !quantified in
  quantified := clauses;
  Fun.protect ~finally:(fun () -> quantified := before) k

let quantified_of (r : Requires.t) : Requires.clause list =
  List.filter
    (fun (c : Requires.clause) ->
      (c.Requires.qvars <> [] || c.Requires.premise <> []) && List.length c.Requires.disj = 1)
    r

(* Is x <> y known: a nonzero fact equal to x - y or y - x, or one strictly above the other? *)
let known_distinct (x : idx) (y : idx) : bool =
  let d = fsub (form_of x) (form_of y) in
  let same (t, c) (t', c') = c = c' && List.sort compare t = List.sort compare t' in
  List.exists (fun e -> same e d || same e (fneg d)) !facts_ne
  || provable_ge (fadd d ([], -1))
  || provable_ge (fadd (fneg d) ([], -1))

(* Is e >= 1 known?  |x - y| (written x - y + (y - x)) is positive when x <> y is known. *)
let known_positive (e : idx) : bool =
  match e with
  | Add (Sub (x, y), Sub (y', x')) when equal_idx x x' && equal_idx y y' -> known_distinct x y
  | _ -> ( try provable_ge (fadd (form_of e) ([], -1)) with _ -> false)

(* Is the comparison known under the facts? *)
let known_atom (a : Requires.atom) : bool =
  let x = form_of a.Requires.lhs and y = form_of a.Requires.rhs in
  match a.Requires.rel with
  | Requires.Lt -> provable_ge (fadd (fsub y x) ([], -1))
  | Requires.Le -> provable_ge (fsub y x)
  | Requires.Eq -> provable_ge (fsub y x) && provable_ge (fsub x y)
  | Requires.Ne -> known_distinct a.Requires.lhs a.Requires.rhs

(* The instances of the quantified and conditional clauses at the given terms (the loop
   indices in scope): every assignment of terms to a clause's variables whose bounds hold
   (term < bound) and whose premise is known gives its conclusion as facts.  `seen` skips an
   assignment (the clause's position, its terms) instantiated already, and `note` is told of each one
   instantiated here (`reuse-instances`, Scope_facts.with_more_facts). *)
let instances ?(seen = fun _ -> false) ?(note = fun _ -> ()) (terms : idx list) : form list * form list =
  let out_ge = ref [] and out_ne = ref [] in
  List.iteri
    (fun ci (c : Requires.clause) ->
      let rec assign env = function
        | [] ->
            let key = (ci, List.rev_map snd env) in
            if not (seen key) then begin
              let s e = fold (subst_idx env e) in
              let at (a : Requires.atom) =
                { a with Requires.lhs = s a.Requires.lhs; rhs = s a.Requires.rhs }
              in
              if List.for_all (fun a -> known_atom (at a)) c.Requires.premise then
                match c.Requires.disj with
                | [ a ] ->
                    let g, n = fact_of_atom (at a) in
                    out_ge := g @ !out_ge;
                    out_ne := n @ !out_ne;
                    note key
                | _ -> ()
            end
        | (v, bound) :: rest ->
            List.iter
              (fun t ->
                let b = fold (subst_idx env bound) in
                if provable_ge (fadd (fsub (form_of b) (form_of t)) ([], -1)) then assign ((v, t) :: env) rest)
              terms
      in
      assign [] c.Requires.qvars)
    !quantified;
  (!out_ge, !out_ne)

let reset () = quantified := []
