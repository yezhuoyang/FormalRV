(* P2 expand, synthesized rotations. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

(* Synthesized rotations (DECLARED_TRIP_CLOCKS.md §3; Rotation_synthesis)

   When the .qec carries the item gadgets of the certified words (`--opt synth-rotations`),
   a rotation is a call of the word walk for its sign and axis shape: a loop over the word's
   positions whose body runs the item of that position's code (`Cases` on a listing table),
   each item ordinary surgery on the rotation's wires.  A wire is the factor's flat qubit
   index W: the factor reads `LogicData[(db + W)/k][(db + W)%k]` (`[db + W][0]` when k = 1),
   which is how an item addresses its formal `w_i`, with `db` the caller's data base.

   A multi-code FILE carries, per family F of a rotation axis, copies of the items addressed
   family-locally (`Clone_by_family.synth_items`: wire w of F is F's block w / k, logical w mod k).
   A rotation calls the word walk of its axis' family, `synthRot<sign><shape>__F`, with each
   factor's family-local flat wire (`F[b][l]` is wire b * k + l of F) and data base 0; the walk
   runs F's items.  An axis over two families is refused. *)
let walk_requests : (string * bool * Qppm_ast.pkind list * string option) list ref = ref []
let synth_available (e : env) = List.exists (fun (n, _) -> has_prefix "synthItem" n) e.qec_gadgets

let flat_wire (e : env) (f : Qec_ast.lfactor) : idx =
  if is_port f then refuse "`%s`: a synthesized rotation about a logical-ancilla factor" e.unit_name;
  let k = e.code.Code.k in
  let flat =
    match (fold f.Qec_ast.patch, fold f.Qec_ast.logical) with
    | p, Lit 0 when k = 1 -> p
    | Div (x, Lit k1), Mod (x', Lit k2) when k1 = k && k2 = k && Gexpr.equal_shared x x' -> x
    | p, l ->
        refuse "`%s`: rotation factor LogicData[%s][%s] is not the flat qubit index an item addresses"
          e.unit_name (pp p) (pp l)
  in
  let db = Qec_shift.data_base_formal in
  if not (List.mem db e.formals) then flat
  else
    let rec spine x acc = match x with Add (a, b) -> spine a (spine b acc) | x -> x :: acc in
    let terms = spine flat [] in
    match List.partition (fun t -> t = Var db) terms with
    | [ _ ], rest -> fold (List.fold_left (fun a t -> Add (a, t)) (Lit 0) rest)
    | _ -> refuse "`%s`: rotation factor `%s` does not add the data base once" e.unit_name (pp flat)

(* Multi-code (`is_multi`, the predicate the L2 census uses too): the one family of a synthesized
   rotation's axis; [None] in a one-code file.  An axis over two families is refused. *)
let synth_family (axis : Qec_ast.ltarget) : string option =
  if (not (is_multi ())) || axis = [] then None
  else
    match List.sort_uniq compare (List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam) axis) with
    | [ fam ] -> Some fam
    | fams ->
        refuse
          "a synthesized rotation's axis spans the families %s; the items of its word address the wires of \
           one family"
          (String.concat ", " fams)

(* Multi-code: a factor's flat wire within its family, b * k + l for `F[b][l]` (the item copy's
   formal; `Clone_by_family.synth_items`). *)
let family_flat_wire (e : env) (f : Qec_ast.lfactor) : idx =
  if is_port f then refuse "`%s`: a synthesized rotation about a logical-ancilla factor" e.unit_name;
  check_family e f;
  let k = (factor_code e f).Code.k in
  match (fold f.Qec_ast.patch, fold f.Qec_ast.logical) with
  | p, Lit 0 when k = 1 -> p
  | Div (x, Lit k1), Mod (x', Lit k2) when k1 = k && k2 = k && Gexpr.equal_shared x x' -> x
  | p, l -> fold (Add (Mul (p, Lit k), l))

let expand_synth_rotation (e : env) ~neg ~(axis : Qec_ast.ltarget) ~exp : prog =
  if axis = [] then Skip
  else begin
    let kinds = List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind) axis in
    let shape = Rotation_synthesis.shape kinds in
    let fam = synth_family axis in
    let name =
      match fam with
      | None -> Rotation_synthesis.rotation_name neg shape
      | Some fam -> Rotation_synthesis.family_rotation_name neg shape fam
    in
    if not (List.exists (fun (n, _, _, _) -> n = name) !walk_requests) then
      walk_requests := (name, neg, kinds, fam) :: !walk_requests;
    match fam with
    | None ->
        let db = Qec_shift.data_base_formal in
        let db_arg = if List.mem db e.formals then Var db else Lit 0 in
        Call (name, [ fold exp ] @ List.map (flat_wire e) axis @ [ db_arg ])
    | Some _ ->
        (* the family's items address its wires from 0: no data base *)
        Call (name, [ fold exp ] @ List.map (family_flat_wire e) axis @ [ Lit 0 ])
  end

let expand_rotation (e : env) ~neg ~(axis : Qec_ast.ltarget) ~exp ~magic ~rounds : prog =
  if synth_available e then expand_synth_rotation e ~neg ~axis ~exp
  else begin
    List.iter
      (fun (f : Qec_ast.lfactor) ->
        match fold f.Qec_ast.logical with
        | Lit _ -> ()
        | l ->
            refuse
              "`%s`: a ppmrot axis names the symbolic logical index `%s`.  A rotation reaches the .sysprog \
               only as the opaque `ppm_rotate`, whose concrete circuit is the synthesized word (rotation \
               synthesis v2), which this .qec does not carry"
              e.unit_name (pp l))
      axis;
    let combos =
      List.fold_left
        (fun acc f ->
          List.concat_map
            (fun (present, cases) ->
              List.map (fun (p, j) -> (fold (Mul (present, p)), cases @ [ (f, j) ])) (factor_cases e f))
            acc)
        [ (Lit 1, []) ]
        axis
    in
    if List.length combos > 256 then refuse "a rotation axis has more than 256 representative combinations";
    (* multi-code: the axis' blocks share one code, whose rounds the rotation's records count *)
    let per =
      match e.families with
      | None -> per_round e
      | Some _ -> (
          match List.sort_uniq compare (List.map (fun f -> (factor_code e f).Code.name) axis) with
          | [ _ ] -> Code.check_count (factor_code e (List.hd axis))
          | names ->
              refuse
                "`%s`: a ppmrot axis over the codes %s; a rotation's extraction records count one code's \
                 checks"
                e.unit_name (String.concat ", " names))
    in
    let bits = fold (Mul (magic, Mul (rounds, Lit per))) in
    seq_all
      (List.map
         (fun (present, cases) ->
           let negative =
             List.fold_left
               (fun s (f, j) -> s <> (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.negative)
               neg cases
           in
           let sites =
             List.concat_map
               (fun (f, j) -> List.map (fun (q, p) -> (q, paxis_of p)) (factor_sites e f j))
               cases
           in
           when_present e present (Op (Rotate (negative, exp, magic, rounds, bits, sites))))
         combos)
  end

let rename_binder (v : string) (x : idx) (fresh_v : string) : idx = fold (subst_idx [ (v, Var fresh_v) ] x)

let band_rename v fv = function
  | BQ (k, lo, len) -> BQ (k, rename_binder v lo fv, rename_binder v len fv)
  | BI (g, lo, len) -> BI (g, rename_binder v lo fv, rename_binder v len fv)
  | BA (k, lo, len) -> BA (k, rename_binder v lo fv, rename_binder v len fv)
  | BS (r, i) -> BS (r, rename_binder v i fv)

let band_len = function BQ (_, _, len) | BI (_, _, len) | BA (_, _, len) -> len | BS _ -> Lit 1
let reset () = walk_requests := []
