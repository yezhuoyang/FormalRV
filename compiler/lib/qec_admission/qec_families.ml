(* Preserve typed family identity until it becomes a disjoint physical data base. *)
open Gexpr
open Qec_ast
open Qec_shift

type family = { name : string; code : Code.block; count : idx; base : idx }
type t = family list

exception Invalid of string

let bad fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt
let operand_base = "operand_codes"
let merged_name n = "merged_operand_" ^ string_of_int n
let data fs = List.filter (fun f -> not (is_lanc f.name)) fs

let find fs name =
  match List.find_opt (fun f -> f.name = name) fs with
  | Some f -> f
  | None -> bad "QEC layout: undeclared family %s" name

let code fs name = (find fs name).code

let physical_width fs =
  List.fold_left (fun sum f -> fold (Add (sum, Mul (f.count, Lit f.code.n)))) (Lit 0) (data fs)

let blocks fs = List.fold_left (fun sum f -> fold (Add (sum, f.count))) (Lit 0) (data fs)

let base fs (f : lfactor) =
  let family = find fs f.lfam in
  fold (Add (family.base, Mul (f.patch, Lit family.code.n)))

(* A surgery measurement runs the most rounds any participating code needs (Code.rounds: d, or ceil(2d/3) for
   the codes FORMALRV_SURGERY_TWO_THIRDS names). *)
let rounds code_of target =
  List.fold_left (fun n (f : lfactor) -> max n (Code.rounds (code_of f.lfam))) 1 target

(* [per]: the checks one round measures of a block of a code (every check; under a merge
   extraction's phase, `Code.parent_phase`'s).  [separate_logical_scopes]: before R1 relocation
   (see `distinct_block_slots`). *)
let weighted_slots ?(per = Code.check_count) ?(separate_logical_scopes = false) code_of target =
  let slots, _ = distinct_block_slots ~separate_logical_scopes target in
  let finish = ref (Lit 0) in
  let slots =
    List.map
      (fun (f, first, _) ->
        let prefix = !finish in
        let checks = per (code_of f.lfam) in
        finish := fold (Add (prefix, Mul (first, Lit checks)));
        (f, first, prefix, checks))
      slots
  in
  (slots, !finish)

let is_multi (file : qec_file) =
  List.length file.codes <> 1
  || List.length
       (List.filter (function FFam (_, _, n) -> n <> "LogicalAncilla" | _ -> false) file.prog_formals)
     > 1

(* Symbolic family extents (a layout over program parameters): equal by normal form. *)
let same_count a b = fold a = fold b || Code_layout.same a b

(* A block index below its family's extent: decided for literals, proved by Nat_inequality
   over the binders' symbolic extremes, else left to the program's `requires`
   (Code_layout.obligations).  [allow_default] keeps the scratch default-family switch;
   the pass chain passes false. *)
let rec admit ?(allow_default = true) (file : qec_file) =
  let seen = Hashtbl.create 8 in
  List.iter
    (fun c ->
      if Hashtbl.mem seen c.Code.name then bad "QEC layout: duplicate code %s" c.name;
      Hashtbl.add seen c.name ();
      if c.name = operand_base then bad "QEC layout: reserved code name %s" c.name;
      let wf = Code.check_wf c in
      if not wf.wf_ok then bad "QEC layout: invalid code %s: %s" c.name (String.concat "; " wf.wf_notes))
    file.codes;
  let offset = ref (Lit 0) and names = ref [] in
  let fs =
    List.filter_map
      (function
        | FIdx _ -> None
        | FFam (ty, count, name) ->
            if List.mem name !names then bad "QEC layout: duplicate family %s" name;
            names := name :: !names;
            let code =
              match List.find_opt (fun c -> c.Code.name = ty) file.codes with
              | Some c -> c
              | None -> bad "QEC layout: undeclared code %s" ty
            in
            (match fold count with Lit n when n < 0 -> bad "QEC layout: negative extent" | _ -> ());
            let base = if name = "LogicalAncilla" then Lit 0 else !offset in
            if name <> "LogicalAncilla" then offset := fold (Add (base, Mul (count, Lit code.n)));
            Some { name; code; count; base })
      file.prog_formals
  in
  if data fs = [] then bad "QEC layout: typed data families are required";
  (* `LogicalAncilla@CODE`: the encoded ancilla blocks of a declared code, numbered in the frame of
     `LogicalAncilla` (docs/design/COVER_ACCESS_PROPOSAL.md, B) *)
  let declared = fs in
  let fs =
    match List.find_opt (fun f -> f.name = lanc) fs with
    | None -> fs
    | Some l ->
        fs
        @ List.map
            (fun (c : Code.block) -> { name = lanc_of c.Code.name; code = c; count = l.count; base = Lit 0 })
            file.codes
  in
  (match file.prog_q with
  | Some n when same_count n (blocks fs) -> ()
  | _ -> bad "QEC layout: program LogicData bound must equal the sum of typed family extents");
  List.iter
    (fun g ->
      let declarations =
        List.filter_map (function FIdx _ -> None | FFam (t, n, f) -> Some (t, n, f)) g.gformals
      in
      List.iter
        (fun f ->
          match List.find_opt (fun (_, _, name) -> name = f.name) declarations with
          | Some (ty, count, _)
            when ty = f.code.name && (f.name = "LogicalAncilla" || same_count count f.count) ->
              ()
          | _ -> bad "QEC layout: gadget %s must preserve the global binding of %s" g.gname f.name)
        declared;
      List.iter (fun (_, _, name) -> ignore (find fs name)) declarations)
    file.gadgets;
  let by_facts_memo = Hashtbl.create 4096 and discharge_memo = Hashtbl.create 4096 in
  (* An arm of a trip whose residue is j (`for r < [e mod n = j]` around the statement, the cat
     measurement's relay): there e/n is (e - j)/n and e mod n is j, exactly, and the prover's floor rule
     bounds (e - j)/n + 1 from e's range (the GCD step's relay at x mod 4 = 3, whose next block x/4 + 1
     is in range only because x = 256 is not in the arm: (x - 3)/4 + 1 is, for every x <= 258) *)
  let arm_substitute binders patch =
    let residue hi =
      let parts =
        match fold hi with
        | Sub (Lit 1, Add (Sub (Mod (x, Lit n), Lit j), Sub (Lit j', Mod (x', Lit n')))) ->
            Some (x, n, j, x', n', j')
        | Sub (Lit 1, Add (Sub (Lit j, Mod (x, Lit n)), Sub (Mod (x', Lit n'), Lit j'))) ->
            Some (x, n, j, x', n', j')
        | _ -> None
      in
      match parts with
      | Some (x, n, j, x', n', j') when j = j' && n = n' && n > 0 && j < n && fold x = fold x' ->
          Some (fold x, n, j)
      | _ -> None
    in
    List.find_map
      (fun (r, (lo_r, hi_r)) ->
        match (fold lo_r, residue hi_r) with
        | Lit 0, Some (e, n, j) when not (Gexpr.mentions r patch) ->
            let rec arm x =
              match x with
              | Div (a, Lit n') when n' = n && fold a = e -> Div (Sub (a, Lit j), Lit n)
              | Mod (a, Lit n') when n' = n && fold a = e -> Lit j
              | Add (a, b) -> Add (arm a, arm b)
              | Sub (a, b) -> Sub (arm a, arm b)
              | Mul (a, b) -> Mul (arm a, arm b)
              | Div (a, b) -> Div (arm a, arm b)
              | Mod (a, b) -> Mod (arm a, arm b)
              | _ -> x
            in
            let patch' = arm (fold patch) in
            if patch' = fold patch then None
            else
              (* and e >= j there: a loop over [j, e + 1), empty where e < j (no trip of the arm), so
                 that its trip facts give the prover j <= e *)
              Some
                ((r ^ "__arm", (Lit j, Add (e, Lit 1))) :: List.filter (fun (v, _) -> v <> r) binders, patch')
        | _ -> None)
      binders
  in
  (* the loops an index reads, and those their bounds read: a loop it does not read only restricts its
     trips, so the index is bounded over a superset of them without it (a cat-measure arm's guard of
     quotients, whose trip facts can exhaust the bounded search) *)
  let read_by patch binders =
    let rec close keep =
      let more =
        List.filter
          (fun ((v, _) as b) ->
            (not (List.mem b keep))
            && (Gexpr.mentions v patch
               || List.exists (fun (_, (l, h)) -> Gexpr.mentions v l || Gexpr.mentions v h) keep))
          binders
      in
      if more = [] then keep else close (keep @ more)
    in
    let keep = close [] in
    List.filter (fun b -> List.mem b keep) binders
  in
  (* where a refused index is: its unit and the ranges of the loops around it *)
  let context home binders =
    Printf.sprintf " (in %s%s)"
      (match home with Some g -> "gadget " ^ g | None -> "the program")
      (String.concat ""
         (List.map (fun (v, (lo, hi)) -> Printf.sprintf ", %s in [%s, %s)" v (pp lo) (pp hi)) binders))
  in
  let inspect home body =
    let rec walk binders = function
      | Skip | Call _ -> ()
      | Seq (a, b) ->
          walk binders a;
          walk binders b
      | Guard (_, b) -> walk binders b
      | ForRange (v, lo, hi, b) -> walk ((v, (lo, hi)) :: binders) b
      | Stmt s ->
          (match s with
          | MergeOp (target, Some m) -> (
              match List.find_opt (fun (name, _, _) -> name = m.mty) file.merged_decls with
              | Some (_, base, count)
                when count = List.length target
                     && (base = operand_base
                        || List.for_all (fun f -> (code fs f.lfam).Code.name = base) target) ->
                  ()
              | _ -> bad "QEC layout: merge does not match its declared operand-code construction")
          | Alloc (ALogical, _) | PrepState (_, PFresh _) | Magic _ -> ignore (find fs "LogicalAncilla")
          | Alloc (ALogicalOf c, _) | PrepState (_, PFreshOf (c, _)) -> ignore (find fs (lanc_of c))
          | _ -> ());
          let factors =
            match s with
            | Extract (_, Some st) when st.eparents = None && List.exists (fun f -> f.name = st.eblk.fam) fs
              ->
                if st.eblocks <= 0 then bad "QEC layout: extraction block count must be positive";
                List.init st.eblocks (Qec_extraction_targets.direct_factor st.eblk)
            | _ -> Qec_operand_families.factors s
          in
          (* a family factor reads its own binder: in [flo, fhi), like a loop's *)
          let fan_binder =
            match s with
            | MergeOp (_, Some { mfan = Some fn; _ }) | TransversalFan { ufan = fn; _ } ->
                Some (fn.ffactor, (fn.fbinder, (fn.flo, fn.fhi)))
            | _ -> None
          in
          List.iter
            (fun (f : lfactor) ->
              let binders =
                match fan_binder with Some (ff, b) when ff == f -> b :: binders | _ -> binders
              in
              let family = find fs f.lfam in
              (match Code_layout.interval binders f.logical with
              | Some (a, b) when a >= 0 && b < family.code.k -> ()
              | _ ->
                  bad "QEC layout: logical index %s is not within %s (k=%d)" (pp f.logical) f.lfam
                    family.code.k);
              if not (is_lanc f.lfam) then
                (* the two proofs below are memoized per unit, binders, index and extent: a cloned
               family repeats one access in many statements (Pinnacle: 4.8 h in this walk) *)
                let memo tbl key run =
                  match Hashtbl.find_opt tbl key with
                  | Some r -> r
                  | None ->
                      let r = run () in
                      Hashtbl.replace tbl key r;
                      r
                in
                match (Code_layout.interval binders f.patch, fold family.count) with
                | Some (a, b), Lit n when a >= 0 && b < n -> ()
                | _, count
                  when memo by_facts_memo (home, binders, f.patch, count) (fun () ->
                           (try
                              Code_layout.below_by_facts
                                ~binders:(List.map (fun (v, (lo, hi)) -> (v, lo, hi)) binders)
                                f.patch count
                            with _ -> false)
                           ||
                           match arm_substitute binders f.patch with
                           | Some (binders', patch') -> (
                               (try
                                  Code_layout.below_by_facts
                                    ~binders:(List.map (fun (v, (lo, hi)) -> (v, lo, hi)) binders')
                                    patch' count
                                with _ -> false)
                               ||
                               let b'' = read_by patch' binders' in
                               b'' <> binders'
                               &&
                               try
                                 Code_layout.below_by_facts
                                   ~binders:(List.map (fun (v, (lo, hi)) -> (v, lo, hi)) b'')
                                   patch' count
                               with _ -> false)
                           | None -> (
                               let b'' = read_by f.patch binders in
                               b'' <> binders
                               &&
                               try
                                 Code_layout.below_by_facts
                                   ~binders:(List.map (fun (v, (lo, hi)) -> (v, lo, hi)) b'')
                                   f.patch count
                               with _ -> false)) ->
                    ()
                | _ when allow_default && Sys.getenv_opt "FORMALRV_LAYOUT_DEFAULT_FAMILY" = Some f.lfam ->
                    incr Code_layout.defaulted_wires
                | Some _, Lit _ ->
                    bad "QEC layout: block index %s is not within family %s%s" (pp f.patch) f.lfam
                      (context home binders)
                | _, count -> (
                    let symbolic = List.map (fun (v, (lo, hi)) -> (v, lo, hi)) binders in
                    let proved =
                      memo discharge_memo (home, binders, f.patch, count) (fun () ->
                          match Code_layout.term_of ~binders:symbolic f.patch with
                          | Some t -> Code_layout.discharge t.Code_layout.eqs (Add (t.thi, Lit 1)) count
                          | None -> false)
                    in
                    if not proved then
                      match count with
                      | Lit _ when not (List.exists (fun v -> Gexpr.mentions v f.patch) [ data_base_formal ])
                        ->
                          bad "QEC layout: block index %s is not within family %s%s" (pp f.patch) f.lfam
                            (context home binders)
                      | _ when Gexpr.mentions data_base_formal f.patch ->
                          (* a placed gadget: Data_footprint proved it at every call site *)
                          Code_layout.oblige
                            "QEC layout: block index %s < %s (family %s; a placed gadget, from its call \
                             sites' footprint check)"
                            (pp f.patch) (pp count) f.lfam
                      | _ ->
                          Code_layout.oblige "QEC layout: block index %s < %s (family %s)" (pp f.patch)
                            (pp count) f.lfam;
                          Code_layout.carry home (index_clause binders f.patch count)))
            factors
    in
    (* the unit's own facts (its `requires` and the facts of its formals at its call sites) decide a
       block index over its formals *)
    let carried =
      match home with
      | None -> []
      | Some g -> (
          match List.find_opt (fun (x : gadget) -> x.gname = g) file.gadgets with
          | Some x -> Code_layout.facts_of_requires x.grequires
          | None -> [])
    in
    Code_layout.with_facts (Code_layout.facts_of_unit home @ carried) (fun () -> walk [] body)
  in
  inspect None file.body;
  List.iter (fun g -> inspect (Some g.gname) g.gbody) file.gadgets;
  fs

(* The unit's `requires` conjunct for an unproved block-index bound under loop binders
   ([binders] innermost first, each `(v, (lo, hi))`): `∀ v < hi . lo ≤ v → patch < count`, over
   the binders the index mentions (and those their bounds mention). *)
and index_clause binders patch count : Requires.clause =
  let kept =
    List.fold_left
      (fun kept (v, (lo, hi)) ->
        if
          Gexpr.mentions v patch
          || List.exists (fun (_, (l, h)) -> Gexpr.mentions v l || Gexpr.mentions v h) kept
        then kept @ [ (v, (lo, hi)) ]
        else kept)
      [] binders
  in
  let outer_first = List.rev kept in
  {
    Requires.qvars = List.map (fun (v, (_, hi)) -> (v, fold hi)) outer_first;
    premise =
      List.filter_map
        (fun (v, (lo, _)) ->
          if fold lo = Lit 0 then None else Some { Requires.rel = Requires.Le; lhs = fold lo; rhs = Var v })
        outer_first;
    disj = [ { Requires.rel = Requires.Lt; lhs = fold patch; rhs = fold count } ];
  }

(* The layout obligations, carried into the `.qec` as `requires` conjuncts.
   Every unproved layout obligation `Code_layout.validate` and [admit] left (a family is
   nonempty; a block index below its family's symbolic count) becomes an executable conjunct of
   a gadget's `requires` (the `prepare_qec --requires` mechanism, `Requires`), never a comment.
   A gadget's own block-index bound goes to that gadget.  The `.qec` grammar has no `requires`
   on the program, so a program-level fact (a nonempty family, a program-body block index) goes
   to every gadget, whose family formals are the global ones (a gadget under a layout keeps the
   global family binding, [admit]); a file with no gadget has nowhere to carry it, and it is
   returned in [lost].  Proved obligations (literal ranges, a placed gadget's bound proved at
   each call site by Data_footprint) are not carried, so a literal layout's bytes do not move. *)
type carried = { file : qec_file; placed : (string * Requires.clause) list; lost : Requires.clause list }

let carry_obligations (file : qec_file) : carried =
  let items = !Code_layout.carried in
  let program = List.filter_map (fun (home, c) -> if home = None then Some c else None) items in
  let placed = ref [] in
  let gadgets =
    List.map
      (fun g ->
        let own = List.filter_map (fun (home, c) -> if home = Some g.gname then Some c else None) items in
        let add =
          List.fold_left
            (fun acc c -> if List.mem c g.grequires || List.mem c acc then acc else acc @ [ c ])
            [] (program @ own)
        in
        placed := !placed @ List.map (fun c -> (g.gname, c)) add;
        if add = [] then g else { g with grequires = g.grequires @ add })
      file.gadgets
  in
  let lost = if file.gadgets = [] then program else [] in
  { file = (if !placed = [] then file else { file with gadgets }); placed = !placed; lost }
