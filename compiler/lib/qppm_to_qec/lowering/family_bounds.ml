(* Under a layout, where the data of a gadget lies: bounds that the gadget carries as `requires` conjuncts of the
   `.qec`. A reader of the file (the staged compiler) uses them as facts of the gadget's formals. *)

open Gexpr

let at_most ?(qvars = []) lhs rhs : Requires.clause =
  { qvars; premise = []; disj = [ { rel = Le; lhs; rhs } ] }

(* A copy of a rotation item for one family F (`Clone_by_family.synth_items`): each wire formal w is a wire of F, so
   w + 1 <= k * (F's blocks) and its block w / k is one of F's. The callers of the copy, the word walks of the staged
   compiler, pass the flat wire of an axis factor of F. Stated on the wire and not on w / k: `Nat_inequality` bounds a
   quotient by its numerator. *)
let wires_within (family : Code_layout.family) (g : Qppm_ast.gadget) : Requires.clause list =
  let wires = fold (Mul (Lit family.per, Code_layout.blocks family)) in
  List.map (fun w -> at_most (Add (Var w, Lit 1)) wires) g.gparams

(** Carries the precondition of each copy made for one family, which is also in force as a fact of its
    formals. *)
let of_copies (gadgets : Qppm_ast.gadget list) =
  let own =
    List.filter_map
      (fun (g : Qppm_ast.gadget) ->
        List.assoc_opt g.gname !Clone_by_family.family_local
        |> Option.map (fun family -> (g.gname, wires_within family g)))
      gadgets
  in
  if own <> [] then begin
    List.iter (fun (g, clauses) -> List.iter (Code_layout.carry (Some g)) clauses) own;
    let site = !Code_layout.site_facts in
    Code_layout.site_facts :=
      fun g ->
        match List.assoc_opt g own with
        | Some clauses -> Code_layout.facts_of_requires clauses @ site g
        | None -> site g
  end

let literal e = match fold e with Lit n -> Some n | _ -> None
let data_base = Var Qec_shift.data_base_formal

(* Calls [f] on each footprint term of each gadget that is placed in a family which [wanted] accepts. *)
let iter_terms ~placements ~(wanted : Code_layout.family -> bool) (gadgets : Qppm_ast.gadget list) f =
  let table = Data_footprint.table gadgets in
  List.iter
    (fun (g : Qppm_ast.gadget) ->
      match placements g.gname with
      | Data_footprint.Placed family when wanted family -> (
          match Data_footprint.footprint table g.gname with
          | Known terms -> List.iter (f g family) terms
          | Unknown _ -> ())
      | _ -> ())
    gadgets

(** Every wire of a placed gadget, at its data base, lies in the family, so `family.lo <= rv_database + (the
    lowest wire)`. A reader can then tell two blocks of the gadget apart without the natural subtraction
    clamping them to one. Only for a family that starts at a literal wire above 0 (a specialized program): at
    a symbolic start the `.qec` has the obligations of the layout. *)
let lower_ends ~placements gadgets =
  let wanted (family : Code_layout.family) = match literal family.lo with Some n -> n > 0 | None -> false in
  iter_terms ~placements ~wanted gadgets (fun g family term ->
      Code_layout.carry (Some g.gname) (at_most family.lo (fold (Add (data_base, term.tlo)))))

(* [e] does not decrease when [t] grows: [t] stands only under sums and products, as the minuend of a subtraction, the
   numerator of a quotient by a literal, the exponent of a literal base of at least 1, or the base of a literal
   exponent. *)
let rec rises t = function
  | Var _ | Lit _ -> true
  | Add (a, b) | Mul (a, b) -> rises t a && rises t b
  | Sub (a, b) -> rises t a && not (mentions t b)
  | Div (a, Lit d) when d > 0 -> rises t a
  | Pow (Lit b, x) when b >= 1 -> rises t x
  | Pow (a, Lit _) -> rises t a
  | e -> not (mentions t e)

(* The largest trips of a footprint term, outermost loop first: its own variable, a name for the clause that is not in
   [taken], and the number of trips. *)
let trips ~(taken : string list) (term : Code_layout.term) : (string * string * idx) list =
  let fresh i used =
    let rec pick j =
      let name = if j = 0 then Printf.sprintf "t%d" i else Printf.sprintf "t%d_%d" i j in
      if List.mem name used then pick (j + 1) else name
    in
    pick 0
  in
  List.rev term.eqs
  |> List.fold_left_map
       (fun (i, used) (v, count) ->
         let name = fresh i used in
         ((i + 1, name :: used), (v, name, count)))
       (1, taken)
  |> snd

(* `base + last + 1`. In a sum, `2^e - 1` and the `+ 1` cancel: a power of a literal base of at least 1 is at least 1,
   so the subtraction is exact. A bound over `v < 2^e` reads `2^e - 1`; left as a truncated subtraction it could not
   bound `2^e`. *)
let after_last (last : idx) : idx =
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let below_power = function Sub (Pow (Lit b, _), Lit 1) -> b >= 1 | _ -> false in
  let sum terms = fold (List.fold_left (fun acc e -> Add (acc, e)) data_base terms) in
  match List.partition below_power (summands last) with
  | Sub (power, _) :: more, rest -> sum ((power :: more) @ rest)
  | _ -> fold (Add (Add (data_base, last), Lit 1))

(** `family-extents`: the upper end too. A footprint term bounds a wire by [thi], which names the largest trip
    t of each loop it was bounded over. At every call the footprint lies inside the family
    (`Data_footprint.assign`), so `rv_database + thi + 1 <= family.hi` at the largest trips, and, where [thi]
    cannot decrease in a trip, at every trip: forall t_1 < h_1, ... . rv_database + thi + 1 <= family.hi. An
    empty loop has no trip to bound. The staged compiler instantiates it at a loop of its own
    (`Round_blocks.round_blocks`). Only for a family that ends at a literal wire; a term that is not read this
    way carries nothing. *)
let upper_ends ~placements ~(params : string list) gadgets =
  let wanted (family : Code_layout.family) = literal family.hi <> None in
  iter_terms ~placements ~wanted gadgets (fun g family term ->
      let trips = trips ~taken:(g.gparams @ params @ [ Qec_shift.data_base_formal ]) term in
      let env = List.map (fun (v, name, _) -> (v, Var name)) trips in
      let renamed e = fold (subst_idx env e) in
      let last = renamed term.thi in
      let qvars = List.map (fun (_, name, count) -> (name, renamed count)) trips in
      let closed e = not (List.exists Code_layout.is_fresh (Sysc_ir.expr_vars e)) in
      if
        List.for_all (fun (t, _) -> rises t last) qvars
        && closed last
        && List.for_all (fun (_, count) -> closed count) qvars
      then Code_layout.carry (Some g.gname) (at_most ~qvars (after_last last) family.hi))
