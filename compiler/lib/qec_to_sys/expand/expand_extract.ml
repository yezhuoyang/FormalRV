(* P2 expand, syndrome extraction, splits and destructive readout. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Round_helpers
open Expand_maintenance
open Expand_merge

(* Multi-code (P2-sys): each parent block is extracted with the round helper of its own code, in
   the weighted layout (Qec_families.weighted_slots): with W_i the checks of the present slots
   before slot i (slot j counting first_j * |S_j|), slot i's rounds write syndrome
   [cbase + rounds * W_i + v * |S_i|), so the band holds rounds * W bits, W every present slot's
   checks.  A family merge's members follow the parents, member v at W + (v - lo) * |S_member|.
   A phase selects that phase's checks of every parent's code; on a merge's extraction, of every
   parent whose code declares check phases, a parent of an unphased code being extracted in full
   (`Code.parent_phase`). *)
let expand_extract_multi (e : env) (rounds : idx) (st : Qec_ast.extract_site) : prog =
  let last_name, last_parents =
    match e.seam with Some s -> (s.mname, Some s.target) | None -> (None, None)
  in
  (* a direct extraction of a declared data family names that family *)
  let data_family =
    match e.families with
    | Some fs
      when st.Qec_ast.eblk.Qec_ast.fam <> "LogicalAncilla"
           && List.exists
                (fun (x : Qec_families.family) -> x.Qec_families.name = st.Qec_ast.eblk.Qec_ast.fam)
                fs ->
        st.Qec_ast.eblk.Qec_ast.fam
    | _ -> e.data_family
  in
  let plan =
    match Qec_extraction_targets.resolve ~data_family ~last_name ~last_parents (Some st) with
    | Ok p -> p
    | Error m -> refuse "%s" m
  in
  let slots, _ = Qec_extraction_targets.slots plan in
  let fan =
    match e.seam with
    | Some { fan = Some fn; mname = Some n; _ } when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
    | _ -> None
  in
  if st.Qec_ast.erange <> None then refuse "%s: `over` in a multi-family file is not lowered yet" e.unit_name;
  let phase = st.Qec_ast.ephase in
  let of_merge =
    match e.seam with Some { mname = Some n; _ } -> st.Qec_ast.eblk.Qec_ast.fam = n | _ -> false
  in
  (* the phase of one parent *)
  let phase_of (f : Qec_ast.lfactor) : string option =
    if not of_merge then phase
    else try Code.parent_phase (factor_code e f) phase with Failure m -> refuse "%s" m
  in
  (match phase with
  | Some p when of_merge && not (List.exists (fun (f, _, _) -> phase_of f <> None) slots) ->
      refuse "%s: `phase=%s` on a merge none of whose parents' codes declares check phases" e.unit_name p
  | _ -> ());
  let per_of (f : Qec_ast.lfactor) =
    try List.length (Code.phase_checks (factor_code e f) (phase_of f)) with Failure m -> refuse "%s" m
  in
  let wslots, total =
    List.fold_left
      (fun (acc, prefix) (f, first, _) ->
        let per = per_of f in
        (acc @ [ (f, first, prefix, per) ], fold (Add (prefix, Mul (first, Lit per)))))
      ([], Lit 0) slots
  in
  let members, member_per =
    match fan with
    | Some fn -> (fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)), per_of fn.Qec_ast.ffactor)
    | None -> (Lit 0, 0)
  in
  (let pers = List.map (fun (_, _, _, per) -> per) wslots @ if fan = None then [] else [ member_per ] in
   let k = (e.unit_name, pp (fold st.Qec_ast.edst.Qec_ast.lo)) in
   match List.sort_uniq compare pers with
   | [ per ] when per > 0 -> Hashtbl.replace uniform_syndrome k per
   | _ -> Hashtbl.remove uniform_syndrome k);
  let helper_of f = round_helper_name ?code:(code_tag (factor_code e f)) ~port:(is_port f) (phase_of f) in
  let required = fold (Mul (rounds, Add (total, Mul (members, Lit member_per)))) in
  (* `cell-decode`: the layout, for the band's decode *)
  (let k = (e.unit_name, pp (fold st.Qec_ast.edst.Qec_ast.lo)) in
   if !cell_decode && fan = None then
     Hashtbl.replace decode_plans k
       ( required,
         List.map
           (fun (f, first, prefix, per) ->
             {
               ds_first = first;
               ds_slice = fold (Mul (rounds, prefix));
               ds_per = per;
               ds_cell = (if per = 0 then None else decode_cell (factor_code e f) (phase_of f));
               ds_round = helper_of f;
             })
           wslots )
   else Hashtbl.remove decode_plans k);
  let width_ok (b : Qec_ast.band) =
    lit_eq (width_of b) required
    || lit_eq (fold (bound_all_presence (fold (width_of b)))) required
       &&
       (family_conditions :=
          Printf.sprintf
            "%s: an extraction band counts its blocks assuming they are distinct (the canonical product's \
             `blocks=distinct`)"
            e.unit_name
          :: !family_conditions;
        true)
  in
  if not (width_ok st.Qec_ast.edst) then require_width "extraction syndrome band" st.Qec_ast.edst required;
  let work = fresh e "w" in
  let wdef =
    match st.Qec_ast.eanc with
    | Some b ->
        if not (width_ok b) then require_width "extraction workspace band" b required;
        Def (work, width_of b, GFrame)
    | None -> Def (work, required, GFrame)
  in
  let cbase = fold (Add (qframe e Syn, st.Qec_ast.edst.Qec_ast.lo)) in
  (* the binders of the emitted slot loops, for the idle cadence's certificate *)
  let loops = ref [] in
  let one (f, first, prefix, per) =
    let helper = helper_of f in
    use_helper e helper;
    let slice = fold (Mul (rounds, prefix)) in
    let v = fresh e "rv_r" in
    if fold first <> Lit 0 then loops := v :: !loops;
    when_present e first
      (For
         ( v,
           Lit 0,
           rounds,
           Call
             ( helper,
               [
                 block_base e f;
                 fold (Add (Add (Var (base_var work), slice), Mul (Var v, Lit per)));
                 fold (Add (Add (cbase, slice), Mul (Var v, Lit per)));
               ] ) ))
  in
  let round_major_slots () =
    let rr = fresh e "rv_r" in
    loops := rr :: !loops;
    let always, maybe = List.partition (fun (_, first, _, _) -> fold first = Lit 1) wslots in
    (* ancillas round-major (round rr's slots in one stride of W), syndrome bits slot-major *)
    For
      ( rr,
        Lit 0,
        rounds,
        seq_all
          (List.map
             (fun (f, first, prefix, per) ->
               let helper = helper_of f in
               use_helper e helper;
               let slice = fold (Mul (rounds, prefix)) in
               when_present e first
                 (Call
                    ( helper,
                      [
                        block_base e f;
                        fold (Add (Var (base_var work), Add (Mul (Var rr, total), prefix)));
                        fold (Add (Add (cbase, slice), Mul (Var rr, Lit per)));
                      ] )))
             (always @ maybe)) )
  in
  let family =
    match fan with
    | None -> []
    | Some fn ->
        let v = fresh e "rv_fan" in
        let sub x = fold (subst_idx [ (fn.Qec_ast.fbinder, Var v) ] x) in
        let f =
          {
            fn.Qec_ast.ffactor with
            Qec_ast.patch = sub fn.Qec_ast.ffactor.Qec_ast.patch;
            logical = sub fn.Qec_ast.ffactor.Qec_ast.logical;
          }
        in
        let at = fold (Sub (Var v, fn.Qec_ast.flo)) in
        let prefix = fold (Add (total, Mul (at, Lit member_per))) in
        let helper = helper_of f in
        use_helper e helper;
        let slice = fold (Mul (rounds, prefix)) in
        let rr = fresh e "rv_r" in
        loops := rr :: !loops;
        let work_at =
          fold
            (Add
               ( Add (Var (base_var work), Mul (rounds, total)),
                 Mul (Add (Mul (Var rr, members), at), Lit member_per) ))
        in
        (* together only when the members are proved distinct blocks; otherwise one after another
           (a block shared by members is extracted once per member, in the member's own slot) *)
        if members_injective ~unit_name:e.unit_name fn then Hashtbl.replace family_binders v ();
        [
          For
            ( rr,
              Lit 0,
              rounds,
              For
                ( v,
                  fn.Qec_ast.flo,
                  fn.Qec_ast.fhi,
                  member_rounds e fn (Var v)
                    (Call
                       ( helper,
                         [
                           block_base e f;
                           work_at;
                           fold (Add (Add (cbase, slice), Mul (Var rr, Lit member_per)));
                         ] )) ) );
        ]
  in
  let covered =
    List.filter_map
      (fun (f, first, _, _) -> if is_port f then None else Some (f.Qec_ast.lfam, first, f.Qec_ast.patch))
      wslots
  in
  (* One extraction round as the scheduler runs it: every slot's helper one after another, then
     every member's.  A slot under a symbolic presence and a member under its mask count as
     present (an over-count, never an omission; the idle trip counts stay literal).  Summing is
     what makes the idle count never fall below what the wall time requires; C6 (idle cadence)
     checks the scheduled loops against it. *)
  let wall =
    if not !explicit_maintenance then Lit 0
    else
      fold
        (List.fold_left
           (fun acc (f, first, _, _) ->
             if fold first = Lit 0 then acc else Add (acc, Lit (helper_span (helper_of f))))
           (match fan with
           | Some fn -> Mul (members, Lit (helper_span (helper_of fn.Qec_ast.ffactor)))
           | None -> Lit 0)
           wslots)
  in
  let idle = idle_maintenance_families ?phase e ~wall rounds covered in
  let body =
    if !round_major && List.length wslots > 1 then
      seq_all ((wdef :: round_major_slots () :: family) @ [ idle ])
    else seq_all ((wdef :: List.map one wslots) @ family @ [ idle ])
  in
  if idle <> Skip && !loops <> [] then
    cadence_certs :=
      { cc_unit = e.unit_name; cc_loops = List.rev !loops; cc_wall = fold (Mul (rounds, wall)) }
      :: !cadence_certs;
  body

(* `over FAM[PLO, PHI)` (R1): the members of a family merge are
   extracted per block of the block range [PLO, PHI) instead of per member.  This is the
   authoritative check that the range covers every member's block: for lo <= v < hi,
   PLO <= patch(v) <= PHI - 1, proved from the bounds of patch over the family (natural interval
   arithmetic, Gexpr.extremes, divisions tight) under the unit's carried requires; a floor
   quotient (a + b)/k with a literal k > 0 is also bounded by a/k + b/k + 1.  A member outside
   the range would lose its block's checks from the merged code. *)
let range_covers ~(unit_name : string) (fn : Qec_ast.fan) (plo : idx) (phi : idx) : bool =
  let v = fn.Qec_ast.fbinder in
  let patch = fold fn.Qec_ast.ffactor.Qec_ast.patch in
  let c0 = Sysc_prove.empty () in
  let ctx =
    match Hashtbl.find_opt unit_requires unit_name with
    | None -> c0
    | Some r ->
        List.fold_left
          (fun c (x, y) ->
            Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
          c0 (Linear_bounds.ge_pairs r)
  in
  let geq a b = try Sysc_prove.geq ~ctx (fold a) (fold b) with _ -> false in
  (* upper bounds of a quotient of a sum: (a + b)/k <= a/k + b/k + 1 *)
  let rec split_div (e : idx) : idx list =
    match e with
    | Div (Add (a, b), Lit k) when k > 0 ->
        e
        :: List.map
             (fun b' -> fold (Add (Add (Div (a, Lit k), b'), Lit 1)))
             (split_div (fold (Div (b, Lit k))))
    | _ -> [ e ]
  in
  let saved = !Gexpr.tight_division in
  Gexpr.tight_division := true;
  Fun.protect ~finally:(fun () -> Gexpr.tight_division := saved) @@ fun () ->
  (* the numerators, when the range and the bounds are quotients by one literal k: PLO = y/k;
     pmin = x0/k, pmax = x1/k; PHI = y/k + X/k + c with c >= 2.  Then x0 >= y gives pmin >= PLO,
     and x1 <= y + X gives pmax <= y/k + (x1 - y)/k + 1 <= PHI - 1 (floor(a/k) <= floor(b/k)
     + floor((a - b)/k) + 1 for a >= b; a < b is covered by the first).  A width that folded to a
     literal (a copy of the gadget with the family's size pinned): PHI = y/k + c, and
     x1 <= y + (c - 1) k gives pmax <= y/k + (c - 1) = PHI - 1 (floor(a/k) <= floor(b/k)
     + ceil((a - b)/k) for a >= b) *)
  let by_numerators (pmin : idx) (pmax : idx) =
    match (fold plo, fold pmin, fold pmax) with
    | Div (y, Lit k), Div (x0, Lit k0), Div (x1, Lit k1) when k > 0 && k0 = k && k1 = k -> (
        let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
        let ts = summands (fold phi) in
        let same a b = fold a = fold b || try Sysc_prove.equal ~ctx a b with _ -> false in
        let has_y = List.exists (fun t -> same t (Div (y, Lit k))) ts in
        let xs =
          List.filter_map
            (function
              | Div (x, Lit k') when k' = k && not (same (Div (x, Lit k')) (Div (y, Lit k))) -> Some x
              | _ -> None)
            ts
        in
        let c = List.fold_left (fun a t -> match t with Lit n -> a + n | _ -> a) 0 ts in
        has_y && c >= 2
        && List.length ts = 2 + List.length xs
        && geq x0 y
        &&
        match xs with [ x ] -> geq (Add (y, x)) x1 | [] -> geq (Add (y, Lit ((c - 1) * k))) x1 | _ -> false)
    | _ -> false
  in
  match Gexpr.extremes ~v ~lo:fn.Qec_ast.flo ~hi:fn.Qec_ast.fhi patch with
  | None -> false
  | Some (pmin, pmax) ->
      (geq pmin plo && List.exists (fun u -> geq (Sub (phi, Lit 1)) u) (split_div (fold pmax)))
      || by_numerators pmin pmax

(* The number of blocks of `over FAM[PLO, PHI)`, free of the range's placement: PHI's summands
   less the one equal to PLO (R1 prints PHI = PLO + width).  `PHI - PLO` folded keeps both
   copies of a quotient base such as (rv_database + b)/1480, so the count, the loop over the
   blocks and every span above it would read the base, a formal of the gadget, which callers
   substitute level by level (F63: refused by the scope check of a caller two levels up). *)
let range_width (plo : idx) (phi : idx) : idx =
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let lo = fold plo in
  let rec drop = function
    | [] -> None
    | t :: r -> if fold t = lo then Some r else Option.map (fun r -> t :: r) (drop r)
  in
  match drop (summands (fold phi)) with
  | Some (t :: r) -> fold (List.fold_left (fun a x -> Add (a, x)) t r)
  | _ -> fold (Sub (phi, plo))

let expand_extract (e : env) (rounds : idx) (site : Qec_ast.extract_site option) : prog =
  let st = match site with Some st -> st | None -> refuse "an extraction must name its syndrome band" in
  if e.families <> None then expand_extract_multi e rounds st
  else
    match !extractor_extract e rounds st with
    | Some p -> p
    | None ->
        let last_name, last_parents =
          match e.seam with Some s -> (s.mname, Some s.target) | None -> (None, None)
        in
        let plan =
          match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name ~last_parents site with
          | Ok p -> p
          | Error m -> refuse "%s" m
        in
        let slots, parents = Qec_extraction_targets.slots plan in
        (* The extraction of a family merge's merged block also extracts every member's block
     (mask 1), member v in slot parents + (v - lo) of the declared band. *)
        let fan =
          match (e.seam, site) with
          | Some { fan = Some fn; mname = Some n; _ }, Some st when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
          | _ -> None
        in
        (* `over FAM[PLO, PHI)`: the members' part of the band is one slot per block of the range *)
        let over =
          match (st.Qec_ast.erange, fan) with
          | None, _ -> None
          | Some _, None -> refuse "`over` on an extraction that is not a family merge's (%s)" e.unit_name
          | Some (fam, b), Some fn ->
              if fam <> fn.Qec_ast.ffactor.Qec_ast.lfam then
                refuse "%s: `over %s[..)` names a family other than the members' (%s)" e.unit_name fam
                  fn.Qec_ast.ffactor.Qec_ast.lfam;
              if not (range_covers ~unit_name:e.unit_name fn b.Qec_ast.lo b.Qec_ast.hi) then
                refuse "%s: the members' blocks are not proved inside `over %s[%s, %s)`" e.unit_name fam
                  (pp (fold b.Qec_ast.lo))
                  (pp (fold b.Qec_ast.hi));
              Some (fold b.Qec_ast.lo, range_width b.Qec_ast.lo b.Qec_ast.hi)
        in
        let members =
          match (over, fan) with
          | Some (_, nb), _ -> nb
          | None, Some fn -> fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo))
          | None, None -> Lit 0
        in
        (* A check phase (`phase=NAME`) extracts that phase's checks with its own round helper; on a
     merge's extraction, of every parent block (the file's one code is every parent's). *)
        let phase = st.Qec_ast.ephase in
        let per =
          match phase with
          | None -> per_round e
          | Some _ -> ( try List.length (Code.phase_checks e.code phase) with Failure m -> refuse "%s" m)
        in
        let helper_of f = round_helper_name ~port:(is_port f) phase in
        let required = fold (Mul (Add (parents, members), Mul (rounds, Lit per))) in
        (* `cell-decode`: the layout, for the band's decode *)
        (let k = (e.unit_name, pp (fold st.Qec_ast.edst.Qec_ast.lo)) in
         if !cell_decode && fan = None then
           Hashtbl.replace decode_plans k
             ( required,
               List.map
                 (fun (f, first, prefix) ->
                   {
                     ds_first = first;
                     ds_slice = fold (Mul (rounds, Mul (prefix, Lit per)));
                     ds_per = per;
                     ds_cell = (if per = 0 then None else decode_cell e.code phase);
                     ds_round = helper_of f;
                   })
                 slots )
         else Hashtbl.remove decode_plans k);
        (* A band may count its blocks with distinct-block presences (`1 - (1 - (a - b + (b - a)))`);
     under the canonical product's `blocks=distinct` those are 1, so the band is accepted when
     it then has the required width, and the assumption is reported. *)
        let width_ok (b : Qec_ast.band) =
          lit_eq (width_of b) required
          || lit_eq (fold (bound_all_presence (fold (width_of b)))) required
             &&
             (family_conditions :=
                Printf.sprintf
                  "%s: an extraction band counts its blocks assuming they are distinct (the canonical \
                   product's `blocks=distinct`)"
                  e.unit_name
                :: !family_conditions;
              true)
        in
        if not (width_ok st.edst) then require_width "extraction syndrome band" st.edst required;
        let work = fresh e "w" in
        let wdef =
          match st.eanc with
          | Some b ->
              if not (width_ok b) then require_width "extraction workspace band" b required;
              Def (work, width_of b, GFrame)
          | None -> Def (work, required, GFrame)
        in
        let cbase = fold (Add (qframe e Syn, st.edst.lo)) in
        let calls f prefix =
          let helper = helper_of f in
          use_helper e helper;
          let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
          let v = fresh e "rv_r" in
          For
            ( v,
              Lit 0,
              rounds,
              Call
                ( helper,
                  [
                    block_base e f;
                    fold (Add (Add (Var (base_var work), slice), Mul (Var v, Lit per)));
                    fold (Add (Add (cbase, slice), Mul (Var v, Lit per)));
                  ] ) )
        in
        let one (f, first, prefix) = when_present e first (calls f prefix) in
        let round_major_slots () =
          let rr = fresh e "rv_r" in
          (* the always-present slots first: a presence loop is a barrier of its trip *)
          let always, maybe = List.partition (fun (_, first, _) -> fold first = Lit 1) slots in
          For
            ( rr,
              Lit 0,
              rounds,
              seq_all
                (List.map
                   (fun (f, first, prefix) ->
                     let helper = helper_of f in
                     use_helper e helper;
                     let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
                     (* ancillas round-major (round rr's slots in one stride of parents * per: the VM's
         loop-private rule); syndrome bits slot-major, as the decodes read them *)
                     when_present e first
                       (Call
                          ( helper,
                            [
                              block_base e f;
                              fold
                                (Add (Var (base_var work), Mul (Add (Mul (Var rr, parents), prefix), Lit per)));
                              fold (Add (Add (cbase, slice), Mul (Var rr, Lit per)));
                            ] )))
                   (always @ maybe)) )
        in
        let family =
          match (fan, over) with
          | None, _ -> []
          | Some fn, Some (plo, nb) ->
              (* one round per block of the range; blocks of one range are distinct *)
              let bv = fresh e "rv_blk" and rr = fresh e "rv_r" in
              Hashtbl.replace family_binders bv ();
              let f = { fn.Qec_ast.ffactor with Qec_ast.patch = fold (Add (plo, Var bv)); logical = Lit 0 } in
              let helper = helper_of f in
              use_helper e helper;
              let prefix = fold (Add (parents, Var bv)) in
              let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
              let work_at =
                fold
                  (Add
                     ( Add (Var (base_var work), Mul (rounds, Mul (parents, Lit per))),
                       Mul (Add (Mul (Var rr, nb), Var bv), Lit per) ))
              in
              [
                For
                  ( rr,
                    Lit 0,
                    rounds,
                    For
                      ( bv,
                        Lit 0,
                        nb,
                        Call
                          ( helper,
                            [
                              block_base e f; work_at; fold (Add (Add (cbase, slice), Mul (Var rr, Lit per)));
                            ] ) ) );
              ]
          | Some fn, None ->
              let v = fresh e "rv_fan" in
              let sub x = fold (subst_idx [ (fn.Qec_ast.fbinder, Var v) ] x) in
              let f =
                {
                  fn.Qec_ast.ffactor with
                  Qec_ast.patch = sub fn.Qec_ast.ffactor.Qec_ast.patch;
                  logical = sub fn.Qec_ast.ffactor.Qec_ast.logical;
                }
              in
              let prefix = fold (Add (parents, Sub (Var v, fn.Qec_ast.flo))) in
              (* round-major: in each round every member (mask 1) calls its block's round helper,
           so the members' rounds may run together (their blocks and slots are disjoint) *)
              let helper = helper_of f in
              use_helper e helper;
              let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
              let rr = fresh e "rv_r" in
              (* the members' workspace round-major after the parents' band: member v of round rr at
           R0 + (rr * members + (v - lo)) * per.  The VM's loop-private rule wants each loop's
           stride at least one trip's private span (per for a member, members * per for a
           round); the syndrome bits stay member-major, as the decodes read them *)
              let members_n = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
              let work_at =
                fold
                  (Add
                     ( Add (Var (base_var work), Mul (rounds, Mul (parents, Lit per))),
                       Mul (Add (Mul (Var rr, members_n), Sub (Var v, fn.Qec_ast.flo)), Lit per) ))
              in
              (* together only when the members are proved distinct blocks (as above) *)
              if members_injective ~unit_name:e.unit_name fn then Hashtbl.replace family_binders v ();
              [
                For
                  ( rr,
                    Lit 0,
                    rounds,
                    For
                      ( v,
                        fn.Qec_ast.flo,
                        fn.Qec_ast.fhi,
                        member_rounds e fn (Var v)
                          (Call
                             ( helper,
                               [
                                 block_base e f;
                                 work_at;
                                 fold (Add (Add (cbase, slice), Mul (Var rr, Lit per)));
                               ] )) ) );
              ]
        in
        (* the data blocks this extraction covers; a family's members are maintained as idle too,
     an over-count, never an omission *)
        let covered =
          List.filter_map
            (fun (f, first, _) -> if is_port f then None else Some (first, f.Qec_ast.patch))
            slots
        in
        let idle = idle_maintenance ?phase e rounds covered in
        if !round_major && List.length slots > 1 then
          seq_all ((wdef :: round_major_slots () :: family) @ [ idle ])
        else seq_all ((wdef :: List.map one slots) @ family @ [ idle ])

let expand_split (e : env) (site : Qec_ast.split_site option) : prog =
  let s =
    match e.seam with
    | Some s -> s
    | None -> refuse "split requires an open merge in this scope of `%s`" e.unit_name
  in
  (match Qec_split_binding.validate ~last_name:s.mname ~last_parents:(Some s.target) site with
  | Ok () -> ()
  | Error m -> refuse "%s" m);
  e.seam <- None;
  seq
    (seq_all
       (List.concat_map
          (fun helper ->
            let r = fresh e "o" in
            [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, helper, BI (r, Lit 0, Lit 1))) ])
          (s.helper :: s.more_helpers)))
    (!extractor_split e s.mname)

(* A destructive logical readout measures the whole block (docs/design/STIM_LER_EXPORT.md,
   "What to simulate").  The logical's support goes to the declared
   band, and every other qubit of the block, in the same basis, to an invented band.
   Reading the support alone leaves a readout error on one of its d qubits invisible: the d outcomes
   decide the logical, and nothing else of the block is measured to check them (GE2021's merge CNOT
   reads its logical ancilla's Z this way: circuit distance 1).  With every qubit read, the parities of
   the checks of the readout's type are rebuilt from the data and compared with the last round.
   Each run of consecutive qubits is one loop, not one measurement per qubit: the same operations,
   bits and order, but a block of hundreds of qubits read inside a loop body would otherwise push
   that body past the pipeliner's item cap (Pipelining.pipeline), and its trips stop overlapping. *)
let rest_of_block (e : env) (f : Qec_ast.lfactor) (code : Code.block) (basis : Sys_ast.basis)
    (supp : int list) : prog list =
  let others = List.filter (fun q -> not (List.mem q supp)) (List.init code.Code.n Fun.id) in
  (* (first qubit, its position among the others, length), in order *)
  let runs =
    List.rev
      (snd
         (List.fold_left
            (fun (i, acc) q ->
              match acc with
              | (q0, i0, len) :: rest when q = q0 + len -> (i + 1, (q0, i0, len + 1) :: rest)
              | _ -> (i + 1, (q, i, 1) :: acc))
            (0, []) others))
  in
  if others = [] then []
  else
    let r = fresh e "o" in
    IDef (r, Lit (List.length others), Rec)
    :: List.map
         (fun (q0, i0, len) ->
           if len = 1 then Op (Meas (basis, block_qubit e f q0, BI (r, Lit i0, Lit 1)))
           else
             let v = fresh e "rv_rest" in
             For
               ( v,
                 Lit 0,
                 Lit len,
                 Op
                   (Meas
                      ( basis,
                        block_qubit_at e f (Add (Lit q0, Var v)),
                        BI (r, fold (Add (Lit i0, Var v)), Lit 1) )) ))
         runs

let expand_measure (e : env) (f : Qec_ast.lfactor) (band : Qec_ast.band) : prog =
  let code = factor_code e f in
  if code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
    refuse "a destructive logical readout is supported only at logical 0 of a k=1 code";
  let row = factor_row code f.Qec_ast.lkind 0 in
  let basis =
    match (f.Qec_ast.lkind, Code.uniform_kind row, row.Code.negative) with
    | Qppm_ast.Y, _, _ -> refuse "a Y logical has no transversal single-basis readout"
    | _, Some Code.PZ, false -> Sys_ast.BZ
    | _, Some Code.PX, false -> Sys_ast.BX
    | _ ->
        refuse "a destructive readout needs a positive uniform X or Z representative (code `%s`)"
          code.Code.name
  in
  let supp = Code.support row in
  require_width "logical readout band" band (Lit (List.length supp));
  let reads =
    List.mapi
      (fun i q -> Op (Meas (basis, block_qubit e f q, BQ (Rec, fold (Add (band.lo, Lit i)), Lit 1))))
      supp
  in
  (* `reset-once`: the `prepare` right after this readout re-encodes the block itself *)
  let tail =
    if is_port f || !read_before_reset then [] else [ reencode ~code e ~port:false (block_base e f) ]
  in
  seq_all (reads @ rest_of_block e f code basis supp @ tail)
