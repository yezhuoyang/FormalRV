(* P2 expand, a cat-state measurement, and one statement of any kind. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Round_helpers
open Expand_maintenance
open Expand_merge
open Expand_extract
open Expand_states
open Expand_rotations
open Window_slots
open Open_windows
open Extract_windows
open Window_parities
open Expand_windows
open Lattice_templates
open Lattice_merges
open Lattice_extraction
open Expand_lattice

(* A cat-state measurement (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A)

   `CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[..) rounds=R -> c[..) ..`: R cycles; in each,
   every product's cat cycle (`Sysc_cat_measure.cycle`) and then one round of the block's checks (the
   block's round helper, as a re-encoding calls it). After the cycles: the decode of the block's
   syndrome, the decode of the cats' bits, and for each product its outcome bit, the parity of the last
   cycle's value bits.

   A factor with a symbolic logical qubit is dispatched as `factor_cases` dispatches a merge's: one
   alternative a case, each under its 0/1 presence, and the declaration must give a representative of
   every case. The certificate is run here on every case (A-C1 and A-C2 for the declaration, A-C3 for
   every two alternatives of two products that the presences do not exclude). The cat qubits of a cycle
   are requested by it, so the statement's ancilla band is only checked for its width, 2 W a product. *)
let cat_decls () : Qec_ast.cat_decl list =
  List.filter_map (function Qec_ast.SCat d -> Some d | _ -> None) !file_surgery

(* `frame clifford` (Qec_ast.CliffordFrame), set below with the premise layer: the premise `clifford_frame` *)
let expand_clifford_frame : (env -> Qec_ast.ltarget -> prog) ref =
  ref (fun _ _ -> refuse "a run-time Clifford frame (`frame clifford`) lowers to the premise clifford_frame")

(* [via]: `catmeasure ... via frame`, each part's cat as wide as its declaration's weight, the bound of
   the representative the block's run-time frame selects (its sites are the catalog's representative of
   the product as written, so the coupling's qubits are those of the frame-free product). *)
let expand_cat_measure (e : env) ~(via : bool) ~(cats : string list) ~(wname : string)
    ~(products : Qec_ast.ltarget list) ~(blocks : (string * idx) list) ~(stitch : int) ~(anc : Qec_ast.band)
    ~(rounds : idx) ~(out : Qec_ast.band) : prog =
  let where = Printf.sprintf "%s: catmeasure `%s`" e.unit_name wname in
  if products = [] then refuse "%s measures no product" where;
  (match blocks with
  | [ _ ] -> ()
  | [ (fa, pa); (fb, pb) ] ->
      (* two blocks of one family are different when their indices differ by a nonzero number: their
          difference folds to one, or one is the other plus a number, or the other less a number
          while the other is not 0 over the statement's loops (x - c is x only at x = 0: a lane's
          relay, `(q + 65)/4 - 17` beside `(q + 65)/4`, which is at least 16) *)
      let least x =
        let ib = List.map (fun (v, lo, hi) -> (v, (lo, hi))) e.loops in
        try Option.map fst (Code_layout.interval ib (fold x)) with _ -> None
      in
      let apart x y =
        match fold y with
        | Sub (x', Lit c) when c > 0 && fold x' = fold x -> (
            match least x with Some l -> l >= 1 | None -> false)
        | Add (x', Lit c) when c > 0 && fold x' = fold x -> true
        | Add (Lit c, x') when c > 0 && fold x' = fold x -> true
        | _ -> false
      in
      (* or the prover orders them under the unit's carried `requires` and the loops around the
          statement (`I[1]` beside `I[(16 - q)/20]`, which is 0 at every q), a value the `requires`
          pin first put in (a copy of the square's step runs at si = 126 alone); or they are
          (x + c1)/n and (x + c2)/n with c1 and c2 at least n apart *)
      let pairs =
        match Hashtbl.find_opt unit_requires e.unit_name with
        | Some r -> ( try Linear_bounds.ge_pairs r with _ -> [])
        | None -> []
      in
      let pinned =
        List.filter_map
          (fun (x, y) ->
            match (fold x, fold y) with
            | Var v, Lit k when List.exists (fun (x', y') -> fold x' = Lit k && fold y' = Var v) pairs ->
                Some (v, Lit k)
            | _ -> None)
          pairs
      in
      let pin x = if pinned = [] then fold x else fold (subst_idx pinned x) in
      (* or the statement is in the arm the cat-measure pass made for their being different: a loop
          of one trip where `[pa = pb]` is 0 (Cat_measure_pass, `by_classes`) *)
      let guarded =
        let arm x y = fold (Qec_ast.idx_equal (Qec_ast.idx_equal x y) (Lit 0)) in
        let candidates = [ arm pa pb; arm pb pa ] in
        List.exists (fun (_, lo, hi) -> fold lo = Lit 0 && List.mem (fold hi) candidates) e.loops
      in
      let pa, pb = (pin pa, pin pb) in
      let hyps =
        List.map (fun (x, y) -> (y, x)) pairs
        @ List.concat_map (fun (v, lo, hi) -> [ (lo, Var v); (Add (Var v, Lit 1), hi) ]) e.loops
      in
      let below x y = try Nat_inequality.le ~hyps ~monus:true (Add (x, Lit 1)) y with _ -> false in
      let shifted x =
        match fold x with
        | Div (a, Lit n) when n > 0 -> (
            match fold a with Add (b, Lit c) | Add (Lit c, b) -> Some (b, c, n) | b -> Some (b, 0, n))
        | _ -> None
      in
      (* A/n and B/n differ where A + n <= B: B/n >= A/n + 1 (the square step's
          (q + si + 1)/4 and (2·si + q + 1)/4 under 126 <= si) *)
      let spaced =
        match (shifted pa, shifted pb) with
        | Some (b, c, n), Some (b', c', n') when b = b' && n = n' && abs (c - c') >= n -> true
        | _ -> (
            match (fold pa, fold pb) with
            | Div (a, Lit n), Div (b, Lit n') when n = n' && n > 0 ->
                let le x y = try Nat_inequality.le ~hyps ~monus:true x y with _ -> false in
                le (Add (a, Lit n)) b || le (Add (b, Lit n)) a
            | _ -> false)
      in
      if
        String.equal fa fb
        && (not (guarded || apart pa pb || apart pb pa || spaced || below pa pb || below pb pa))
        &&
        match (fold (Sub (pa, pb)), fold (Sub (pb, pa))) with
        | Lit 0, Lit 0 -> true
        | Lit _, _ | _, Lit _ -> false
        | _ -> true
      then refuse "%s: its two blocks are not shown to be different" where
  | _ -> refuse "%s measures on one block or on two" where);
  if List.length cats <> List.length blocks then
    refuse "%s names %d cats for %d blocks" where (List.length cats) (List.length blocks);
  let on (fam, patch) (f : Qec_ast.lfactor) =
    String.equal f.Qec_ast.lfam fam && lit_eq f.Qec_ast.patch patch
  in
  List.iter
    (List.iter (fun (f : Qec_ast.lfactor) ->
         if f.Qec_ast.lsel <> None then refuse "%s: a factor under a record selector" where;
         if not (List.exists (fun b -> on b f) blocks) then
           refuse "%s: a factor outside the measured blocks" where))
    products;
  (* each block: a factor that names it, its code and its declaration *)
  let sides =
    List.map2
      (fun cat ((fam, patch) as b) ->
        let anchor =
          match List.find_opt (on b) (List.concat products) with
          | Some f -> f
          | None -> refuse "%s: no product has a factor on %s[%s]" where fam (pp (fold patch))
        in
        let d =
          match List.find_opt (fun (d : Qec_ast.cat_decl) -> d.Qec_ast.cname = cat) (cat_decls ()) with
          | Some d -> d
          | None -> refuse "%s names the cat `%s`, which the file does not declare" where cat
        in
        let code = factor_code e anchor in
        (try ignore (Qec_cat_measure_certificate.check_decl [ code ] d)
         with Qec_cat_measure_certificate.Invalid m -> refuse "%s: %s" where m);
        (b, anchor, d, code))
      cats blocks
  in
  let verify =
    match
      List.sort_uniq compare (List.map (fun (_, _, (d : Qec_ast.cat_decl), _) -> d.Qec_ast.cverify) sides)
    with
    | [ v ] -> v
    | _ -> refuse "%s: its cats declare different numbers of verification rounds" where
  in
  (* the cases of a part: every assignment of literal logical qubits to its factors *)
  let cases (d : Qec_ast.cat_decl) (t : Qec_ast.ltarget) : (idx * Qec_ast.cat_row) list =
    let rec go (fs : Qec_ast.lfactor list) : (idx * (Qppm_ast.pkind * int) list) list =
      match fs with
      | [] -> [ (Lit 1, []) ]
      | f :: rest ->
          let tails = go rest in
          List.concat_map
            (fun (present, j) ->
              List.map (fun (p, ops) -> (fold (Mul (present, p)), (f.Qec_ast.lkind, j) :: ops)) tails)
            (factor_cases e f)
    in
    let all =
      List.filter
        (fun (p, ops) ->
          fold p <> Lit 0 && List.length (List.sort_uniq compare (List.map snd ops)) = List.length ops)
        (go t)
    in
    if List.length all > 4096 then
      refuse "%s: a product has %d cases of its logical qubits" where (List.length all);
    List.map
      (fun (present, ops) ->
        match Qec_cat_measure_certificate.row_of d ops with
        | Some r -> (present, r)
        | None ->
            refuse "%s: the cat `%s` gives no representative of `%s`" where d.Qec_ast.cname
              (Cat_measure_certificate.product_pretty ops))
      all
  in
  (* a product: its parts, in the blocks' order *)
  let parts_of (t : Qec_ast.ltarget) =
    List.filter_map
      (fun (b, anchor, d, _) ->
        match List.filter (on b) t with [] -> None | part -> Some (b, anchor, d, cases d part))
      sides
  in
  let per_product = List.map parts_of products in
  (* A-C3 on every two alternatives of two products on one block *)
  let rec pairs = function
    | [] -> ()
    | a :: rest ->
        List.iter
          (fun b ->
            List.iter
              (fun (ba, _, _, ca) ->
                List.iter
                  (fun (bb, _, _, cb) ->
                    if ba = bb then
                      List.iter
                        (fun (pa, ra) ->
                          List.iter
                            (fun (pb, rb) ->
                              if fold (Mul (pa, pb)) <> Lit 0 then
                                try Qec_cat_measure_certificate.check_together ~where [ ra; rb ]
                                with Qec_cat_measure_certificate.Invalid m -> refuse "%s" m)
                            cb)
                        ca)
                  b)
              a)
          rest;
        pairs rest
  in
  pairs per_product;
  let two = List.filter (fun ps -> List.length ps = 2) per_product in
  if two <> [] && stitch < 1 then refuse "%s: a product on two blocks needs `stitch=K`" where;
  if two = [] && stitch <> 0 then refuse "%s: `stitch=` without a product on two blocks" where;
  let room =
    List.fold_left
      (fun n ps ->
        List.fold_left (fun n (_, _, (d : Qec_ast.cat_decl), _) -> n + (2 * d.Qec_ast.cweight)) n ps
        + if List.length ps = 2 then 2 * stitch else 0)
      0 per_product
  in
  let count = List.length products in
  require_width "catmeasure ancilla band" anc (Lit room);
  require_width "catmeasure outcome band" out (Lit (count + List.length two));
  let pre = release_held e in
  (* the cat of a part is as wide as its widest representative, or its declared weight `via frame` *)
  let part (_, anchor, (d : Qec_ast.cat_decl), cs) : Sysc_cat_measure.part =
    {
      Sysc_cat_measure.w =
        List.fold_left
          (fun m (_, (r : Qec_ast.cat_row)) -> max m (List.length r.Qec_ast.cgphysical))
          (if via then d.Qec_ast.cweight else 1)
          cs;
      alternatives =
        List.map
          (fun (present, (r : Qec_ast.cat_row)) ->
            {
              Sysc_cat_measure.present;
              negative = r.Qec_ast.cgnegative;
              sites =
                List.map
                  (fun (l, q) -> (block_qubit e anchor q, Surgery_algebra.code_pauli l))
                  r.Qec_ast.cgphysical;
            })
          cs;
    }
  in
  let parts = List.map (List.map part) per_product in
  let v = fresh e "rv_catround" in
  let bits = List.map (fun _ -> fresh e "catbits") products in
  let cycles =
    List.map2
      (fun ps b ->
        Sysc_cat_measure.cycle ~fresh:(fresh e) ~when_present:(when_present e) ~verify ~stitch ~parts:ps
          ~bits:b ~at:(Var v))
      parts bits
  in
  (* each block's round of the cycle, into fresh invented syndrome bits. The rounds of one cycle
     work in one frame, a cycle after another: the allocations of a cycle then lie within its pitch *)
  let pitch = List.fold_left (fun n (_, _, _, code) -> n + Code.check_count code) 0 sides in
  let work = fresh e "w" in
  let rounds_of =
    List.mapi
      (fun i (_, anchor, _, code) ->
        let checks = Code.check_count code in
        let before =
          List.fold_left
            (fun n (_, _, _, c) -> n + Code.check_count c)
            0
            (List.filteri (fun j _ -> j < i) sides)
        in
        let helper = round_helper_name ?code:(code_tag code) ~port:(is_port anchor) None in
        use_helper e helper;
        let syn = fresh e "s" in
        ( [ IDef (syn, fold (Mul (rounds, Lit checks)), Syn) ],
          Call
            ( helper,
              [
                block_base e anchor;
                fold (Add (Var (base_var work), Add (Mul (Var v, Lit pitch), Lit before)));
                fold (Add (Var (base_var syn), Mul (Var v, Lit checks)));
              ] ),
          decode_jobs ~per:checks e rounds syn (Lit 0) ))
      sides
  in
  let last = fold (Sub (rounds, Lit 1)) in
  let per ps = Sysc_cat_measure.bits_per_cycle ~verify ~stitch ps in
  let outcomes =
    List.mapi
      (fun j (ps, b) ->
        Op
          (Parity
             ( fresh e "rv_parity",
               Lit 1,
               Lit 1,
               [ Sysc_cat_measure.value_bits ~verify ~stitch ~parts:ps ~bits:b ~at:last ],
               BQ (Rec, fold (Add (out.Qec_ast.lo, Lit j)), Lit 1),
               Lit (2 * Sysc_cat_measure.weight ps) )))
      (List.combine parts bits)
  in
  (* the stitches of a product on two blocks: the parity of the first pair, over the cycles *)
  let flips =
    List.mapi
      (fun s (ps, b) ->
        let r = fresh e "rv_parity" in
        Op
          (Parity
             ( r,
               rounds,
               Lit 1,
               [ Sysc_cat_measure.stitch_bits ~verify ~stitch ~parts:ps ~bits:b ~at:(Var r) ],
               BQ (Rec, fold (Add (out.Qec_ast.lo, Lit (count + s))), Lit 1),
               fold (Mul (rounds, Lit 2)) )))
      (List.filter (fun (ps, _) -> Sysc_cat_measure.stitched ps) (List.combine parts bits))
  in
  seq pre
    (seq_all
       (Def (work, fold (Mul (rounds, Lit pitch)), GFrame)
        :: List.concat_map (fun (defs, _, _) -> defs) rounds_of
       @ List.map2 (fun ps b -> IDef (b, fold (Mul (rounds, Lit (per ps))), Syn)) parts bits
       @ [ For (v, Lit 0, rounds, seq_all (cycles @ List.map (fun (_, call, _) -> call) rounds_of)) ]
       @ List.map (fun (_, _, jobs) -> jobs) rounds_of
       @ List.map2
           (fun ps b -> Op (Decode (rounds, [ BI (b, Lit 0, fold (Mul (rounds, Lit (per ps)))) ], None)))
           parts bits
       @ outcomes @ flips))

let expand_stmt (e : env) (s : Qec_ast.stmt) : prog =
  match s with
  | Qec_ast.Alloc (Qec_ast.APhys, b) ->
      let w = width_of b and g = fresh e "a" in
      e.anc <- (key "ancilla" b.lo, (g, Lit 0, w)) :: e.anc;
      Def (g, w, GPhys)
  | Qec_ast.Alloc (Qec_ast.ALogical, b) ->
      let w = width_of b and g = fresh e "p" and n = n_of e in
      (match fold w with
      | Lit k ->
          for j = 0 to k - 1 do
            e.port <- (key "LogicalAncilla" (fold (Add (b.lo, Lit j))), (g, Lit (j * n))) :: e.port
          done;
          e.port_bands <- (fold b.lo, k, g) :: e.port_bands
      | _ ->
          e.port <- (key "LogicalAncilla" b.lo, (g, Lit 0)) :: e.port;
          e.port_bands <- (fold b.lo, -1, g) :: e.port_bands);
      port_groups := (e.unit_name, g) :: !port_groups;
      Def (g, fold (Mul (w, Lit n)), GPhys)
  | Qec_ast.Alloc (Qec_ast.ALogicalOf code, b) ->
      (* blocks of a declared code, numbered in LogicalAncilla's frame.  Their group is not a
         maintained patch: the VM charges patches to the one code of `LogicalAncilla`, so these
         blocks' rounds are the listing's own extractions. *)
      let w = width_of b and g = fresh e "p" in
      let n = (code_of_family e (Qec_ast.lanc_of code)).Code.n in
      Hashtbl.replace port_group_n g n;
      (match fold w with
      | Lit k ->
          for j = 0 to k - 1 do
            e.port <- (key "LogicalAncilla" (fold (Add (b.lo, Lit j))), (g, Lit (j * n))) :: e.port
          done;
          e.port_bands <- (fold b.lo, k, g) :: e.port_bands
      | _ ->
          e.port <- (key "LogicalAncilla" b.lo, (g, Lit 0)) :: e.port;
          e.port_bands <- (fold b.lo, -1, g) :: e.port_bands);
      Def (g, fold (Mul (w, Lit n)), GPhys)
  | Qec_ast.PrepPlus b ->
      let g, off = anc_group e b in
      let v = fresh e "rv_plus" in
      For (v, Lit 0, width_of b, Op (G1 ("H", QG (g, fold (Add (off, Var v))))))
  | Qec_ast.MergeOp (tgt, Some m) -> (
      match lattice_of e tgt m with
      | Some (t, edge, turned) ->
          (* held frames: written first where a block may coincide or a family's member may be one of
              theirs; folded into the product where they flip it *)
          let fam = Option.map (fun (fn : Qec_ast.fan) -> fn.Qec_ast.ffactor.Qec_ast.lfam) m.Qec_ast.mfan in
          let pre =
            release_held e ~keep:(fun h ->
                meets h tgt <> `Unknown
                &&
                match fam with
                | Some f ->
                    not (List.exists (fun (a : Qec_ast.lfactor) -> String.equal a.Qec_ast.lfam f) h.htgt)
                | None -> true)
          in
          let folds = List.filter_map (fun h -> if meets h tgt = `Flip then Some h.hcond else None) e.held in
          seq pre (expand_lattice_merge ~folds e t edge turned tgt m)
      | None -> seq (release_held e ~keep:(fun h -> meets h tgt = `Pass)) (expand_merge e tgt m))
  | Qec_ast.MergeOp (_, None) -> refuse "merge requires an explicit canonical-product descriptor"
  | Qec_ast.Extract (rounds, site) -> (
      match e.seam with
      | Some { lattice = Some l; _ } when l.lsyn = None -> expand_lattice_extract e l rounds site
      | _ -> expand_extract e rounds site)
  | Qec_ast.Split site -> (
      match e.seam with
      | Some { lattice = Some l; _ } -> expand_lattice_split e l site
      | _ -> expand_split e site)
  | Qec_ast.Decode (_, None) -> refuse "decode requires an explicit record band"
  | Qec_ast.Decode (rounds, Some (Qec_ast.CSyn, b)) when window_of_syndrome e b <> None ->
      let n, w = Option.get (window_of_syndrome e b) in
      Sysc_ir.timed_hook ("window decode " ^ n) (fun () ->
          census ("decode " ^ n) (decode_window e rounds n w))
  | Qec_ast.Decode (rounds, Some (reg, b)) -> (
      (* an open lattice merge's: held for its split *)
      let hold p =
        match e.seam with
        | Some { lattice = Some l; _ } when l.lsyn <> None ->
            l.ldecodes <- l.ldecodes @ [ p ];
            Skip
        | _ -> p
      in
      hold
      @@
      let k = match reg with Qec_ast.CSyn -> Syn | Qec_ast.CRec -> Rec in
      (* `cell-decode`: the jobs of the band's extraction, slot by slot and cell by cell *)
      let by_cells =
        if (not (!cell_decode && !parallel_decode)) || k <> Syn then None
        else
          match (Hashtbl.find_opt decode_plans (e.unit_name, pp (fold b.Qec_ast.lo)), fold rounds) with
          | Some (required, slots), Lit r
            when r >= 1 && r <= 256
                 && lit_eq (width_of b) required
                 && List.for_all (fun s -> fold s.ds_first = Lit 1) slots
                 && List.exists (fun s -> match s.ds_cell with Some c -> c < s.ds_per | None -> false) slots
            ->
              Some
                (seq_all
                   (List.filter_map
                      (fun s ->
                        let base = fold (Add (b.Qec_ast.lo, s.ds_slice)) in
                        match s.ds_cell with
                        | _ when s.ds_per = 0 -> None
                        | Some c when c < s.ds_per ->
                            let v = fresh e "rv_cell" in
                            Some
                              (For
                                 ( v,
                                   Lit 0,
                                   Lit (s.ds_per / c),
                                   Op
                                     (Decode
                                        ( rounds,
                                          List.init r (fun rr ->
                                              BQ
                                                ( Syn,
                                                  fold
                                                    (Add (Add (base, Lit (rr * s.ds_per)), Mul (Var v, Lit c))),
                                                  Lit c )),
                                          Some s.ds_round )) ))
                        | _ ->
                            Some
                              (Op (Decode (rounds, [ BQ (Syn, base, Lit (r * s.ds_per)) ], Some s.ds_round))))
                      slots))
          | _ -> None
      in
      match by_cells with
      | Some jobs -> jobs
      | None -> (
          match fold (width_of b) with
          | Lit 0 -> Skip
          | w -> (
              (* a block's checks per round: the file's code, or in a multi-family file the common
              count of the band's extraction (none: the band is not cut) *)
              let per =
                match e.families with
                | None -> Some (per_round e)
                | Some _ -> Hashtbl.find_opt uniform_syndrome (e.unit_name, pp (fold b.lo))
              in
              let slot = match per with Some p -> fold (Mul (rounds, Lit p)) | None -> Lit 0 in
              (* k whole slots: the width's linear form, every coefficient a multiple of the slot *)
              let blocks =
                match slot with
                | Lit s when s > 0 ->
                    let rec lin = function
                      | Lit n -> if n mod s = 0 then Some (Lit (n / s)) else None
                      | Add (a, b) -> (
                          match (lin a, lin b) with Some x, Some y -> Some (fold (Add (x, y))) | _ -> None)
                      | (Mul (Lit c, x) | Mul (x, Lit c)) when c mod s = 0 ->
                          Some (fold (Mul (Lit (c / s), x)))
                      | Mul (Lit c, x) | Mul (x, Lit c) -> (
                          match lin x with Some y when c > 0 -> Some (fold (Mul (Lit c, y))) | _ -> None)
                      | _ -> None
                    in
                    lin (fold w)
                | _ -> None
              in
              match blocks with
              | Some blocks when !parallel_decode && k = Syn && blocks <> Lit 1 -> begin
                  let v = fresh e "rv_dec" in
                  if !independent_decodes then (
                    Hashtbl.replace independent_binders v ();
                    Hashtbl.replace decode_binders v ());
                  For
                    ( v,
                      Lit 0,
                      blocks,
                      Op (Decode (rounds, [ BQ (k, fold (Add (b.lo, Mul (Var v, slot))), slot) ], None)) )
                end
              | _ -> Op (Decode (rounds, [ BQ (k, b.lo, w) ], None)))))
  | Qec_ast.Magic (k, count, dst) -> expand_magic e k count dst
  | Qec_ast.PrepState (st, dst) -> expand_prepare e st dst
  | Qec_ast.Frame tgt -> frame_ops e [] tgt
  | Qec_ast.CondFrame (sels, tgt) -> (
      match sel_bands e sels with
      | [ cond ] when !defer_frames && List.for_all (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lsel = None) tgt
        ->
          e.held <- e.held @ [ { hcond = cond; htgt = tgt; hemit = frame_ops e [ cond ] } ];
          Skip
      | reads -> frame_ops e reads tgt)
  | Qec_ast.MeasLogical (f, b) ->
      (* the readout ends the block: a held frame on it that commutes with the readout ends with it, one that
         does not (or may be on it, or on another of its logicals) is written first *)
      let pre =
        release_held e ~keep:(fun h ->
            List.for_all
              (fun (a : Qec_ast.lfactor) ->
                match logical_rel ~block_only:true a f with
                | LApart -> true
                | LSame -> logical_rel a f = LSame && a.Qec_ast.lkind = f.Qec_ast.lkind
                | LUnknown -> false)
              h.htgt)
      in
      e.held <-
        List.filter_map
          (fun h ->
            match
              List.filter (fun (a : Qec_ast.lfactor) -> logical_rel ~block_only:true a f <> LSame) h.htgt
            with
            | [] -> None
            | rest -> Some { h with htgt = rest })
          e.held;
      seq pre (expand_measure e f b)
  | Qec_ast.Transversal { tgate; tblocks } -> expand_transversal e tgate tblocks
  | Qec_ast.TransversalFan { ugate; ucover; ufan } -> expand_cover_fan e ugate ucover ufan
  | Qec_ast.CatMeasure { cmcats; cmname; cmproducts; cmblocks; cmstitch; cmanc; cmrounds; cmout; cmvia; _ } ->
      expand_cat_measure e ~via:cmvia ~cats:cmcats ~wname:cmname ~products:cmproducts ~blocks:cmblocks
        ~stitch:cmstitch ~anc:cmanc ~rounds:cmrounds ~out:cmout
  | Qec_ast.CliffordFrame { cfaxis; _ } -> !expand_clifford_frame e cfaxis
  | Qec_ast.ParityRec (v, n, mask, sels, dst) ->
      let fv = fresh e "rv_parity" in
      let bands = List.map (band_rename v fv) (sel_bands e sels) in
      let mask = rename_binder v mask fv in
      let width b =
        match Gexpr.extremes ~v:fv ~lo:(Lit 0) ~hi:n (band_len b) with Some (_, w) -> w | None -> band_len b
      in
      (* a literal count: the bits read, trip by trip (a bound over the binder can exceed the
         read hull, which the VM refuses) *)
      let exact =
        match fold n with
        | Lit k when k <= 4096 ->
            let per t = List.map (fun b -> fold (subst_idx [ (fv, Lit t) ] (band_len b))) bands in
            let all = List.concat (List.init k per) in
            if List.for_all (function Lit _ -> true | _ -> false) all then
              Some (Lit (List.fold_left (fun a x -> match x with Lit y -> a + y | _ -> a) 0 all))
            else None
        | _ -> None
      in
      let bits =
        match exact with
        | Some b -> b
        | None -> List.fold_left (fun a b -> fold (Add (a, Mul (n, width b)))) (Lit 0) bands
      in
      Op (Parity (fv, n, mask, bands, BQ (Rec, dst.lo, Lit 1), bits))
  | Qec_ast.StoreSrc (r, i, sel) ->
      let band = sel_band e sel in
      (match band with BS _ -> refuse "a source record store reads a measured band" | _ -> ());
      Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], BS (r, i), band_len band))
  | Qec_ast.PpmRot { rneg; raxis; rexp; rmagic; rrounds; _ } ->
      expand_rotation e ~neg:rneg ~axis:raxis ~exp:rexp ~magic:rmagic ~rounds:rrounds
  | Qec_ast.Surgery { sys; wname; products; blocks; pfam; bfam; sanc; sout; _ } ->
      (* families expanded to the literal lists (Qec_ast.surgery_products / surgery_blocks) *)
      Sysc_ir.timed_hook ("window open " ^ wname) (fun () ->
          census ("open " ^ wname)
          @@ open_window e ~sys ~wname
               ~products:(Qec_ast.surgery_products ~products ~pfam)
               ~blocks:(Qec_ast.surgery_blocks ~blocks ~bfam)
               ~sanc ~sout)
  | Qec_ast.ExtractSurgery (w, rounds, u, s) ->
      Sysc_ir.timed_hook ("window extract " ^ w) (fun () ->
          census ("extract " ^ w) (extract_window e w rounds u s))
  | Qec_ast.SplitSurgery (_, _, w, b) ->
      Sysc_ir.timed_hook ("window split " ^ w) (fun () -> census ("split " ^ w) (split_window e w b))
  | Qec_ast.MergeBatch (ts, Some m) -> seq_all (expand_batch e ts m)
  | Qec_ast.MergeBatch (_, None) -> refuse "a mergebatch requires an explicit descriptor"
  | Qec_ast.CondMerge _ -> refuse "legacy condmerge has no explicit resource descriptor"
  | Qec_ast.Request _ -> refuse "legacy region request has no physical operand binding"
  | Qec_ast.Release -> refuse "legacy release has no named ownership boundary"

type snapshot = {
  s_anc : (string * (string * idx * idx)) list;
  s_port : (string * (string * idx)) list;
  s_port_bands : (idx * int * string) list;
  s_seam : seam option;
}

let snapshot e = { s_anc = e.anc; s_port = e.port; s_port_bands = e.port_bands; s_seam = e.seam }

(* A loop trip or a guard body may not export its groups; a seam changed inside
   it is unknown afterwards. *)
let restore e s =
  e.anc <- s.s_anc;
  e.port <- s.s_port;
  e.port_bands <- s.s_port_bands;
  if e.seam != s.s_seam then e.seam <- None

(* `magic_in |K> -> LogicalAncilla[lo, hi)` (prefetch-magic; syntax and
   admission, `Qec_magic_in`): the callee's clause blocks hold a state its caller
   delivered.  In the .qec they are the callee's own frame blocks; here every `alloc
   LogicalAncilla` is a fresh group of its own unit, so the clause blocks are the caller's group:
   - the callee gets one address formal per clause, `rv_magicin<i>`, appended to its formals; its
     clause blocks are the absolute ancilla qubits QP(rv_magicin<i> + j*n + q) (the pseudo-group
     `@rv_magicin<i>` while the body expands, rewritten at the end of the unit);
   - a call appends, per clause, the address of the caller's group holding
     LogicalAncilla[base + lo] (base = the call's `rv_logicalancillabase` argument), every block of
     the band checked to lie contiguously in that group.  The address names the group's base
     variable, so P4 keeps the caller's group live across the call and releases it after
     (`Sysc_syscall.groups_used` reads call arguments). *)
let magic_inputs : (string, (Qec_ast.magic_kind * Qec_ast.band) list) Hashtbl.t = Hashtbl.create 8
let magic_in_formal (i : int) = "rv_magicin" ^ string_of_int i
let magic_in_group (i : int) = "@" ^ magic_in_formal i
let is_magic_in_group (g : string) = String.length g > 1 && g.[0] = '@'

(* QG("@rv_magicin<i>", o) -> QP(rv_magicin<i> + o), everywhere in a unit body *)
let rec rewrite_magic_in (p : prog) : prog =
  let q = function
    | QG (g, o) when is_magic_in_group g -> QP (fold (Add (Var (String.sub g 1 (String.length g - 1)), o)))
    | x -> x
  in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, r)
    | Frame (bs, sites) -> Frame (bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, ex, mg, r, bits, sites) ->
        Rotate (neg, ex, mg, r, bits, List.map (fun (x, a) -> (q x, a)) sites)
    | Route qs -> Route (List.map q qs)
    | Premise (n, qs, bs) -> Premise (n, List.map q qs, bs)
    | o -> o
  in
  match p with
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.map rewrite_magic_in (items p))
  | For (v, lo, hi, b) -> For (v, lo, hi, rewrite_magic_in b)
  | Guard (bs, b) -> Guard (bs, rewrite_magic_in b)
  | GuardNot (bs, b) -> GuardNot (bs, rewrite_magic_in b)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, b) -> (j, rewrite_magic_in b)) arms)
  | Skip | Call _ | Def _ | IDef _ -> p

(* the callee's clause blocks: ports of the pseudo-groups *)
let enter_magic_inputs (e : env) (name : string) : unit =
  match Hashtbl.find_opt magic_inputs name with
  | None -> ()
  | Some clauses ->
      let n = n_of e in
      List.iteri
        (fun i ((_ : Qec_ast.magic_kind), (b : Qec_ast.band)) ->
          match fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) with
          | Lit w ->
              for j = 0 to w - 1 do
                e.port <-
                  (key "LogicalAncilla" (fold (Add (b.Qec_ast.lo, Lit j))), (magic_in_group i, Lit (j * n)))
                  :: e.port
              done
          | w -> refuse "%s: a `magic_in` band of symbolic width %s" name (pp w))
        clauses

(* the address arguments of a call of a gadget with clauses *)
let magic_in_args (e : env) (name : string) (bindings : (string * idx) list) : idx list =
  match Hashtbl.find_opt magic_inputs name with
  | None -> []
  | Some clauses ->
      let base =
        match List.assoc_opt Qec_shift.lanc_base_formal bindings with
        | Some b -> b
        | None -> refuse "call `%s`: no `%s` argument for its `magic_in`" name Qec_shift.lanc_base_formal
      in
      let n = n_of e in
      List.mapi
        (fun i ((_ : Qec_ast.magic_kind), (b : Qec_ast.band)) ->
          let w =
            match fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) with
            | Lit w -> w
            | w -> refuse "call `%s`: a `magic_in` band of symbolic width %s" name (pp w)
          in
          let first = fold (Add (base, b.Qec_ast.lo)) in
          let g, off = port_of e first in
          for j = 1 to w - 1 do
            let g', off' = port_of e (fold (Add (first, Lit j))) in
            if g' <> g || not (Polynomial_forms.equal off' (fold (Add (off, Lit (j * n))))) then
              refuse
                "call `%s`: `magic_in` clause %d: LogicalAncilla[%s] does not continue LogicalAncilla[%s] in \
                 one group"
                name i
                (pp (fold (Add (first, Lit j))))
                (pp first)
          done;
          if is_magic_in_group g then fold (Add (Var (String.sub g 1 (String.length g - 1)), off))
          else fold (Add (Var (base_var g), off)))
        clauses

let expand_call (e : env) (name : string) (args : idx list) : prog =
  let formals =
    match List.assoc_opt name e.qec_gadgets with
    | Some f -> f
    | None -> refuse "call to undeclared gadget `%s`" name
  in
  let bindings =
    match Qec_call_arguments.project_identity formals args with
    | Ok b -> b
    | Error m -> refuse "call `%s`: %s" name m
  in
  Call
    ( name,
      List.map
        (fun (f, a) ->
          if f = Qec_shift.syn_base_formal then fold (Add (qframe e Syn, a))
          else if f = Qec_shift.rec_base_formal then fold (Add (qframe e Rec, a))
          else a)
        bindings
      @ magic_in_args e name bindings )

(* Native surgery readouts serialize finite dispatch using existing zero/one-trip
   loops. Recover that dispatch only for a complete, ordered residue partition
   whose arms close their windows and do not read their dummy loop binders.
   Cases already gives P5 one shared maximum-width workspace and C5 structural
   exclusivity; neither the physical protocol nor the allocation checker changes. *)
let surgery_residue_dispatch (e : env) items =
  let open Qec_ast in
  let arm v body =
    let statements = Qec_magic_in.flatten body in
    let unused =
      List.for_all
        (function
          | Stmt s -> not (List.exists (Gexpr.mentions v) (Qec_scalar_scope.statement s)) | _ -> false)
        statements
    in
    if not unused then None
    else
      match statements with
      | Stmt (Alloc (APhys, anc))
        :: Stmt (Surgery s)
        :: Stmt (Alloc (APhys, checks))
        :: Stmt (ExtractSurgery (name, rounds, using, syn))
        :: Stmt (Decode (rs, Some (CSyn, syndrome)))
        :: Stmt (Decode (rc, Some (CRec, out)))
        :: Stmt (SplitSurgery (products, pfam, split, _))
        :: tail
        when s.pfam = None && s.bfam = None && s.sanc = anc && using = checks && name = s.wname
             && split = name && products = s.products && pfam = None && syndrome = syn && out = s.sout
             && fold rs = fold rounds
             && fold rc = fold rounds -> (
          let returned =
            match tail with
            | [] | [ Stmt (StoreSrc _) ] -> true
            | [ Stmt (StoreSrc (r, i, _)); Stmt (CondFrame ([ SelSrc (r', i') ], _)) ] -> r = r' && i = i'
            | _ -> false
          in
          match (s.products, s.blocks) with
          | [ [ f ] ], [ (family, patch) ]
            when returned && f.lsel = None && family = f.lfam && patch = f.patch ->
              Some (f, s.wname)
          | _ -> None)
      | _ -> None
  in
  match items with
  | ForRange (_, Lit 0, hi, _) :: _ -> (
      match fold hi with
      | Sub (Lit 1, (Mod (_, Lit k) as selector)) when k > 1 ->
          let rec collect j first names acc rest =
            if j = k then Some (selector, List.rev acc, rest)
            else
              match rest with
              | ForRange (v, Lit 0, hi, body) :: rest
                when (not (Gexpr.mentions v selector)) && fold hi = fold (idx_equal selector (Lit j)) -> (
                  match arm v body with
                  | Some (f, name)
                    when (not (List.mem name names))
                         && fold f.logical = Lit j
                         && (factor_code e f).Code.k = k
                         &&
                         match first with
                         | None -> true
                         | Some first -> f.lfam = first.lfam && f.patch = first.patch && f.lkind = first.lkind
                    ->
                      collect (j + 1) (Some f) (name :: names) ((j, body) :: acc) rest
                  | _ -> None)
              | _ -> None
          in
          collect 0 None [] [] items
      | _ -> None)
  | _ -> None

(* Whether the next statement is the layer that lays the fresh block at [b] over logical rows
   (`transversal CX F[b] X[..]`, docs/design/COVER_ACCESS_PROPOSAL.md).  The layer commutes with the
   block's checks, so the block's preparation before it is its physical layer alone and the
   extraction after the layer is its rounds. *)
let covers_next (b : Qec_ast.band) : Qec_ast.prog list -> bool = function
  | Qec_ast.Stmt (Qec_ast.Transversal { tblocks; _ }) :: _ -> (
      match Qec_ast.transversal_form tblocks with
      | Qec_ast.TCover { cover; _ } ->
          Qec_ast.is_lanc cover.Qec_ast.lfam && lit_eq cover.Qec_ast.patch b.Qec_ast.lo
      | Qec_ast.TBlocks _ -> false)
  | Qec_ast.Stmt (Qec_ast.TransversalFan { ucover; _ }) :: _ ->
      Qec_ast.is_lanc ucover.Qec_ast.lfam && lit_eq ucover.Qec_ast.patch b.Qec_ast.lo
  | _ -> false

(* `merge-prep`: whether the next surgery after these statements merges the block at [b]; only the
   helpers of that merge may lie between. *)
let rec merged_next (b : Qec_ast.band) : Qec_ast.prog list -> bool = function
  | Qec_ast.Stmt (Qec_ast.Alloc _ | Qec_ast.PrepPlus _) :: rest -> merged_next b rest
  | Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some _)) :: _ ->
      List.exists (fun (f : Qec_ast.lfactor) -> is_port f && lit_eq f.Qec_ast.patch b.Qec_ast.lo) tgt
  | Qec_ast.Stmt (Qec_ast.MergeBatch (ts, Some _)) :: _ ->
      List.exists
        (fun (f : Qec_ast.lfactor) -> is_port f && lit_eq f.Qec_ast.patch b.Qec_ast.lo)
        (List.concat ts)
  | _ -> false

let reset () = Hashtbl.reset magic_inputs
