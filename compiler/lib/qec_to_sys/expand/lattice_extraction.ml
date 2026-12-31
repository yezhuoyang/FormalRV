(* Lattice surgery: the extraction rounds of merged patches. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Expand_maintenance
open Window_parities
open Lattice_templates

let expand_lattice_extract (e : env) (l : lattice) (rounds : idx) (site : Qec_ast.extract_site option) : prog
    =
  let st = match site with Some st -> st | None -> refuse "an extraction must name its syndrome band" in
  if st.Qec_ast.erange <> None then
    refuse "%s: `over` on the extraction of a lattice merge is not lowered" e.unit_name;
  let nfix = Array.length l.lfixed in
  let per = List.length l.lt.Seam_surgery.codes.(0).Code.stabs in
  let last_name, last_parents =
    match e.seam with Some s -> (s.mname, Some s.target) | None -> (None, None)
  in
  let plan =
    match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name ~last_parents site with
    | Ok p -> p
    | Error m -> refuse "%s" m
  in
  let slots, parents = Qec_extraction_targets.slots plan in
  let slot_of (f : Qec_ast.lfactor) =
    match
      List.find_opt
        (fun ((g : Qec_ast.lfactor), _, _) ->
          g.Qec_ast.lfam = f.Qec_ast.lfam && fold g.Qec_ast.patch = fold f.Qec_ast.patch)
        slots
    with
    | Some (_, first, prefix) -> (first, prefix)
    | None ->
        refuse "%s: a lattice merge's extraction does not cover block %s" e.unit_name
          (pp (fold f.Qec_ast.patch))
  in
  if List.length slots <> nfix then
    refuse "%s: a lattice merge's extraction must cover its %d blocks" e.unit_name nfix;
  let members = match l.lfan with Some fn -> fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) | None -> Lit 0 in
  (* the declared band counts a block with a distinct-block presence 1 under the canonical product's
     `blocks=distinct` (as the canonical extraction accepts it, with the assumption reported) *)
  let required = fold (Mul (Add (Lit nfix, members), Mul (rounds, Lit per))) in
  let b = st.Qec_ast.edst in
  if not (lit_eq (width_of b) required) then begin
    if lit_eq (fold (bound_all_presence (fold (width_of b)))) required then
      family_conditions :=
        Printf.sprintf
          "%s: a lattice extraction band counts its blocks assuming they are distinct (the canonical \
           product's `blocks=distinct`)"
          e.unit_name
        :: !family_conditions
    else require_width "lattice extraction syndrome band" b required
  end;
  let syn = fresh e "s" and tmp = fresh e "seamp" and rr = fresh e "rv_r" and mp = fresh e "seamm" in
  let cbase = fold (Add (qframe e Syn, b.Qec_ast.lo)) in
  let decl prefix = fold (Add (cbase, Add (Mul (rounds, Mul (prefix, Lit per)), Mul (Var rr, Lit per)))) in
  (* the members' faces in two loops, the even members and the odd ones (two neighbours share a bus column;
     two members two apart share nothing, so each loop's trips are independent); each loop's slots are a
     region of their own, round by round, so that L3 reads each loop's writes as one band *)
  let evens = fold (Div (Add (members, Lit 1), Lit 2)) and odds = fold (Div (members, Lit 2)) in
  let count parity = if parity = 0 then evens else odds in
  let mslots = fold (Add (evens, odds)) in
  let rank parity j = if parity = 0 then j else fold (Add (evens, j)) in
  (* the rows a unit writes to the invented band, and those of them the product reads (a unit of a block's
     own checks and its faces writes its own checks to the declared band) *)
  let invented (tp : ltemplate) =
    if List.mem_assoc "cbase2" tp.tbands then band_at tp "cbase2" else (0, tp.trows)
  in
  let inv_rows (tp : ltemplate) = snd (invented tp) in
  let inv_prod (tp : ltemplate) =
    let k0, c = invented tp in
    List.filter_map (fun k -> if k >= k0 && k < k0 + c then Some (k - k0) else None) tp.tprod
  in
  (* the strip's two blocks surely present: one unit for both *)
  let pair =
    match l.lpair with
    | Some lz when List.for_all (fun bk -> fold (fst (slot_of l.lfixed.(bk))) = Lit 1) [ 0; 1 ] ->
        Some (Lazy.force lz)
    | _ -> None
  in
  (* the invented band: a region per unit (a member's region every member's), its rounds one after another *)
  (* a fixed block whose slot is surely present: one unit of its own checks and faces *)
  let merged bk =
    match l.lmerged.(bk) with
    | Some lz when fold (fst (slot_of l.lfixed.(bk))) = Lit 1 -> Some (Lazy.force lz)
    | _ -> None
  in
  (* each block's faces, by the unit that writes them *)
  let faces =
    if pair <> None then []
    else
      List.filter_map
        (fun (p, tp) ->
          match p with
          | LFaces bk -> Some (p, match merged bk with Some mt -> mt | None -> Lazy.force tp)
          | LOwn _ -> None)
        l.lunits
  in
  let regions =
    (match pair with Some pt -> [ (`Pair, Lit (inv_rows pt)) ] | None -> [])
    @ List.map (fun (p, tp) -> (`Fixed p, Lit (inv_rows tp))) faces
    @ (match l.lmember with
      | Some mb ->
          List.concat_map
            (fun p ->
              [
                (`Read p, fold (Mul (count p, Lit (inv_rows mb.m_read))));
                (`Unread p, fold (Mul (count p, Lit mb.m_unread.trows)));
              ])
            [ 0; 1 ]
      | None -> [])
    @ match l.ltail with Some tp -> [ (`Tail, Lit tp.trows) ] | None -> []
  in
  let starts = Hashtbl.create 8 in
  let total =
    List.fold_left
      (fun acc (key, width) ->
        Hashtbl.replace starts key acc;
        fold (Add (acc, Mul (rounds, width))))
      (Lit 0) regions
  in
  let off_unit key (tp : ltemplate) = fold (Add (Hashtbl.find starts key, Mul (Var rr, Lit (inv_rows tp)))) in
  let off_member key parity (tp : ltemplate) j =
    fold (Add (Hashtbl.find starts key, Mul (Add (Mul (Var rr, count parity), j), Lit (inv_rows tp))))
  in
  let abs off = fold (Add (Var (base_var syn), off)) in
  (* the fixed blocks: a block whose slot is surely present in one unit of its own checks and faces;
     another's own checks under its presence, apart, and its faces; the even blocks' faces and then the odd
     blocks' (two neighbours on a bus share a column) *)
  let own_calls =
    if pair <> None then []
    else
      List.filter_map
        (fun (p, tp) ->
          match p with
          | LOwn bk when merged bk = None ->
              let first, prefix = slot_of l.lfixed.(bk) in
              Some
                (when_present e first
                   (lattice_call l (Lazy.force tp)
                      ~dbase:(block_base e l.lfixed.(bk))
                      ~seg:(Lit bk) ~cbase:(decl prefix)))
          | _ -> None)
        l.lunits
  in
  let face_calls =
    List.map
      (fun (p, tp) ->
        match p with
        | LFaces bk -> (
            match merged bk with
            | Some mt ->
                lattice_call l mt
                  ~dbase:(block_base e l.lfixed.(bk))
                  ~seg:(Lit bk)
                  ~cbase:(decl (snd (slot_of l.lfixed.(bk))))
                  ~more:[ abs (off_unit (`Fixed p) tp) ]
            | None ->
                lattice_call l tp
                  ~dbase:(block_base e l.lfixed.(bk))
                  ~seg:(Lit bk)
                  ~cbase:(abs (off_unit (`Fixed p) tp)))
        | LOwn _ -> Skip)
      (List.stable_sort
         (fun (a, _) (b, _) ->
           compare
             (match a with LFaces x | LOwn x -> x land 1)
             (match b with LFaces x | LOwn x -> x land 1))
         faces)
    @
    match pair with
    | Some pt ->
        [
          lattice_call l pt
            ~dbase:(block_base e l.lfixed.(0))
            ~dbase2:(block_base e l.lfixed.(1))
            ~seg:(Lit 0)
            ~cbase:(decl (snd (slot_of l.lfixed.(0))))
            ~more:[ decl (snd (slot_of l.lfixed.(1))); abs (off_unit `Pair pt) ];
        ]
    | None -> []
  in
  let tail_call =
    match l.ltail with
    | Some tp ->
        let segs = fold (Add (Lit nfix, members)) in
        [ lattice_call l tp ~dbase:(Lit 0) ~seg:segs ~cbase:(abs (off_unit `Tail tp)) ]
    | None -> []
  in
  (* the product: per round, the parities of its parts, then of those *)
  (* a block's own rows the product reads: the separate unit's, or the first band of its merged one *)
  let own_prod bk tp =
    let in_band (t : ltemplate) f =
      let k0, c = band_at t f in
      List.filter_map (fun k -> if k >= k0 && k < k0 + c then Some (k - k0) else None) t.tprod
    in
    match pair with
    | Some pt -> in_band pt (if bk = 0 then "cbase" else "cbaseB")
    | None -> ( match merged bk with Some mt -> in_band mt "cbase" | None -> (Lazy.force tp).tprod)
  in
  let declared =
    List.concat_map
      (fun (p, tp) ->
        match p with
        | LOwn bk when own_prod bk tp <> [] && bk > 0 && pair = None ->
            (* its rows are written under its presence *)
            refuse "%s: a lattice product reads block %d's own rows" e.unit_name bk
        | LOwn bk when own_prod bk tp <> [] ->
            let prod = own_prod bk tp in
            let _, prefix = slot_of l.lfixed.(bk) in
            [
              (fun dst ->
                parity_of_bits e prod dst ~at:(fun k len ->
                    BQ
                      ( Syn,
                        fold
                          (Add
                             ( b.Qec_ast.lo,
                               Add (Mul (rounds, Mul (prefix, Lit per)), Add (Mul (Var rr, Lit per), k)) )),
                        len )));
            ]
        | _ -> [])
      l.lunits
  in
  let invented =
    List.filter_map
      (fun (key, tp) ->
        if inv_prod tp = [] then None
        else
          Some
            (fun dst ->
              parity_of_bits e (inv_prod tp) dst ~at:(fun k len ->
                  BI (syn, fold (Add (off_unit key tp, k)), len))))
      ((match pair with Some pt -> [ (`Pair, pt) ] | None -> [])
      @ List.map (fun (p, tp) -> (`Fixed p, tp)) faces
      @ match l.ltail with Some tp -> [ (`Tail, tp) ] | None -> [])
  in
  (* a family: each member's own checks (every member's unit apart from the others'), then in pairs its faces
     and segment when it is read, its near edge and segment when it is not; the parity of the rows it wrote
     goes to [mp], the product reads those *)
  let member_calls, fan_parts =
    match (l.lfan, l.lmember) with
    | Some fn, Some mb ->
        let lead tp = inv_prod tp = List.init (List.length (inv_prod tp)) Fun.id in
        if not (lead mb.m_read && lead mb.m_unread) then
          refuse "%s: a member's lattice units do not lead with the product's rows" e.unit_name;
        let factor_at at =
          {
            fn.Qec_ast.ffactor with
            Qec_ast.patch = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.ffactor.Qec_ast.patch);
            logical = Lit 0;
          }
        in
        (* a member read, or not, as a 0/1 presence `1 - (1 - y)` (the mask is 0 or 1, so the same count):
           P5 reserves a presence's frame at its bound, so the frames of the calls do not depend on the mask
           (as the mask itself, `m/2^v % 2` times a later trip's index is a product P5's facts check cannot
           bound) *)
        let mask_at at = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.fmask) in
        let read at body = when_present e (Sub (Lit 1, Sub (Lit 1, mask_at at))) body
        and unread at body = when_present e (Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, mask_at at)))) body in
        (* each loop's trips touch qubits no other trip of the loop touches (a member's block and its own bus
           segment and columns: the own checks of two members, and the faces of two members two apart, share
           none) and each trip gets a frame of its own (P5): a matching, as a cat layer is *)
        let independent v =
          if members_injective ~unit_name:e.unit_name fn then begin
            Hashtbl.replace family_binders v ();
            Hashtbl.replace independent_binders v ()
          end
        in
        let own_loop =
          let v = fresh e "rv_fan" in
          independent v;
          let idx = fold (Sub (Var v, fn.Qec_ast.flo)) in
          For
            ( v,
              fn.Qec_ast.flo,
              fn.Qec_ast.fhi,
              read (Var v)
                (lattice_call l mb.m_own
                   ~dbase:(block_base e (factor_at (Var v)))
                   ~seg:(fold (Add (Lit nfix, idx)))
                   ~cbase:(decl (fold (Add (parents, idx))))) )
        in
        let pair_loop ~read:read_ parity =
          let j = fresh e "rv_pair" in
          independent j;
          let idx = fold (Add (Mul (Lit 2, Var j), Lit parity)) in
          let slot = rank parity (Var j) in
          let at = fold (Add (fn.Qec_ast.flo, idx)) in
          let s = fold (Add (Lit nfix, idx)) in
          let key, tp = if read_ then (`Read parity, mb.m_read) else (`Unread parity, mb.m_unread) in
          let call =
            lattice_call l tp
              ~dbase:(if read_ then block_base e (factor_at at) else Lit 0)
              ~seg:s
              ~cbase:(abs (off_member key parity tp (Var j)))
          in
          let bit =
            Op
              (Parity
                 ( fresh e "rv_parity",
                   Lit 1,
                   Lit 1,
                   [ BI (syn, off_member key parity tp (Var j), Lit (List.length tp.tprod)) ],
                   BI (mp, fold (Add (Mul (Var rr, mslots), slot)), Lit 1),
                   Lit (List.length tp.tprod) ))
          in
          For
            ( j,
              Lit 0,
              (if parity = 0 then evens else odds),
              (if read_ then read else unread) at (seq_all [ call; bit ]) )
        in
        ( [
            own_loop;
            pair_loop ~read:true 0;
            pair_loop ~read:true 1;
            pair_loop ~read:false 0;
            pair_loop ~read:false 1;
          ],
          [
            (fun dst ->
              Op
                (Parity
                   ( fresh e "rv_parity",
                     Lit 1,
                     Lit 1,
                     [ BI (mp, fold (Mul (Var rr, mslots)), members) ],
                     dst,
                     members )));
          ] )
    | _ -> ([], [])
  in
  let parts = declared @ invented @ fan_parts in
  let kp = List.length parts in
  if kp = 0 then refuse "%s: a lattice merge whose product reads no row" e.unit_name;
  let helper =
    match e.seam with Some s -> s.helper | None -> refuse "a lattice extraction with no open merge"
  in
  let out k = BQ (Rec, fold (Add (l.lout.Qec_ast.lo, Add (Mul (Var rr, Lit 2), Lit k))), Lit 1) in
  let tbit j = BI (tmp, fold (Add (Mul (Var rr, Lit kp), Lit j)), Lit 1) in
  (* with held frames that flip the product: the rounds' raw products apart, corrected at the split (where
     reading the frames' conditions holds no round) *)
  let raw = if l.lfold = [] then None else Some (fresh e "seamraw") in
  let product_dst = match raw with Some g -> BI (g, Var rr, Lit 1) | None -> out 0 in
  let product =
    List.mapi (fun j part -> part (tbit j)) parts
    @ [
        Op
          (Parity
             ( fresh e "rv_parity",
               Lit 1,
               Lit 1,
               [ BI (tmp, fold (Mul (Var rr, Lit kp)), Lit kp) ],
               product_dst,
               Lit kp ));
      ]
  in
  l.lraw <- Option.map (fun g -> (g, rounds)) raw;
  l.lsyn <- Some (syn, rounds, b);
  (* the invented band's decode, held for the split: a job per unit's region and, in a member's region,
     per member, each one unit's rows over the merge's rounds, as a block's own checks are decoded block
     by block (a decoder per tile keeping pace); one job for the whole band would stream every member's
     rows through one decoder. A member's rows lie round by round, so its job reads them strided (a
     literal round count; else its region is one job). *)
  let held_jobs =
    List.concat_map
      (fun (key, width) ->
        let s = Hashtbl.find starts key in
        match (key, l.lmember, fold rounds) with
        | _, _, _ when fold width = Lit 0 -> []
        | (`Read p | `Unread p), Some mb, Lit r when r >= 1 && r <= 256 ->
            let rows = match key with `Read _ -> inv_rows mb.m_read | _ -> mb.m_unread.trows in
            let j = fresh e "rv_job" in
            [
              For
                ( j,
                  Lit 0,
                  count p,
                  Op
                    (Decode
                       ( rounds,
                         List.init r (fun k ->
                             BI
                               ( syn,
                                 fold (Add (s, Mul (Add (Mul (Lit k, count p), Var j), Lit rows))),
                                 Lit rows )),
                         None )) );
            ]
        | _ -> [ Op (Decode (rounds, [ BI (syn, s, fold (Mul (rounds, width))) ], None)) ])
      regions
  in
  (* the coupled blocks are measured by their own units every round: covered, whatever their presence *)
  let covered =
    List.filter_map
      (fun (f : Qec_ast.lfactor) -> if is_port f then None else Some (Lit 1, f.Qec_ast.patch))
      (Array.to_list l.lfixed)
  in
  seq_all
    ([ IDef (syn, total, Syn); IDef (tmp, fold (Mul (rounds, Lit kp)), Rec) ]
    @ (match raw with Some g -> [ IDef (g, rounds, Rec) ] | None -> [])
    @ (if l.lfan = None then [] else [ IDef (mp, fold (Mul (rounds, mslots)), Rec) ])
    @ [
        For
          ( rr,
            Lit 0,
            rounds,
            (* the tail before the members: its frame is then the round's own, not one past every member's
                    presence-dependent width (which P5's facts check has to bound) *)
            seq_all
              (own_calls @ face_calls @ tail_call @ member_calls @ product
              @ [ Op (Meas (Sys_ast.BX, helper, out 1)) ]) );
        (l.ldecodes <- held_jobs;
         Skip);
        idle_maintenance e rounds covered;
      ])
