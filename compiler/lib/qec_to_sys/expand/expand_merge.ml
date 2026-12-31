(* P2 expand, merges: the descriptor and the round of one merge, of a family and of a batch. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks

(* Statements *)

(* `extractors`: the three statements of a family merge measured by its code's canonical extractor (the section
   "the canonical extractor" below sets them): the merge, when the option takes it; its extraction; its split *)
let extractor_merge : (env -> Qec_ast.ltarget -> Qec_ast.merged_blk -> prog option) ref =
  ref (fun _ _ _ -> None)

let extractor_extract : (env -> idx -> Qec_ast.extract_site -> prog option) ref = ref (fun _ _ _ -> None)
let extractor_split : (env -> string option -> prog) ref = ref (fun _ _ -> Skip)

let expand_merge (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  if tgt = [] then refuse "canonical surgery requires a nonempty Pauli product";
  match !extractor_merge e tgt m with
  | Some p -> p
  | None ->
      (* multi-code: the most rounds any participating code needs (Qec_families.rounds, as R1 sizes
     the merge's bands) *)
      let r = if e.families = None then rounds_of e else Qec_families.rounds (code_of_family e) tgt in
      require_width "canonical surgery ancilla" m.manc (Lit 1);
      require_width "canonical surgery check workspace" m.mcheck_anc (Lit (2 * r));
      require_width "canonical surgery outcomes" m.mout (Lit (2 * r));
      let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
      let helper = QG (gh, oh) in
      let s = fresh e "rv_s" in
      let chk j = QG (gc, fold (Add (oc, Add (Mul (Var s, Lit 2), Lit j)))) in
      let out j = BQ (Rec, fold (Add (m.mout.lo, Add (Mul (Var s, Lit 2), Lit j))), Lit 1) in
      let c0 = chk 0 and c1 = chk 1 in
      (* the controlled ladder of representative j of factor f, inlined *)
      let inline ?(ctl = c0) f j =
        let row = factor_row (factor_code e f) f.Qec_ast.lkind j in
        let gates = List.map (fun (q, p) -> Op (G2 (ctrl_gate p, ctl, block_qubit e f q))) row.Code.sites in
        let sign = if row.Code.negative then [ Op (G1 ("Z", ctl)) ] else [] in
        seq_all (gates @ sign)
      in
      (* `fan-ladders`: one workspace for the merge's fanned calls, defined before its rounds (each
     call returns it to |0>) *)
      let fan_ws = ref None in
      (* a symbolic index calls the representative helper with the check qubit and block *)
      let dispatch f l =
        check_family e f;
        let port = is_port f in
        let code = factor_code e f in
        let cq = match c0 with QG (g, x) -> fold (Add (Var (base_var g), x)) | _ -> assert false in
        let width = if !fan_ladders then fan_width code f.Qec_ast.lkind else 1 in
        if width > 1 then begin
          let name = fan_name ?tag:(code_tag code) f.Qec_ast.lkind ~port in
          need_helper (lazy (fan_helper code f.Qec_ast.lkind ~port)) name;
          let g =
            match !fan_ws with
            | Some (g, w) ->
                fan_ws := Some (g, max w width);
                g
            | None ->
                let g = fresh e "fanw" in
                fan_ws := Some (g, width);
                g
          in
          Call (name, [ l; cq; block_base e f; Var (base_var g) ])
        end
        else begin
          let name = ladder_name ?tag:(code_tag code) f.Qec_ast.lkind ~port in
          need_helper (lazy (ladder_helper code f.Qec_ast.lkind ~port)) name;
          Call (name, [ l; cq; block_base e f ])
        end
      in
      let round_of ladders =
        seq_all
          ([ Op (G1 ("H", c0)) ]
          @ ladders
          @ [ Op (G2 ("CNOT", c0, helper)) ]
          @ [
              Op (Meas (Sys_ast.BX, c0, out 0));
              Op (G1 ("H", c1));
              Op (G2 ("CNOT", c1, helper));
              Op (Meas (Sys_ast.BX, c1, out 1));
            ])
      in
      (* The cat version of a round: `m` cat qubits (root 0, member u at 1 + u), `fixed` the
     fixed factors' ladders from a control, `member_ladders` the members' from theirs. *)
      let cat_round ?hoisted ~(rg : string) ~(m : idx) ~(layers : idx) (fixed : qubit -> prog list)
          (member_ladders : (idx -> qubit) -> prog) =
        (* a hoisted cat: every round's cat qubits in one group defined before the rounds, round s
       at offset s * m *)
        let g, at =
          match hoisted with
          | Some g -> (g, fun i -> fold (Add (Mul (Var s, m), i)))
          | None -> (fresh e "cat", fun i -> fold i)
        in
        let k i = QG (g, at i) in
        let root = k (Lit 0) in
        let l = fresh e "rv_layer" and i = fresh e "rv_cat" in
        let step =
          ensure_cat_table ();
          Arr (cat_pow_table, Var l)
        in
        (* layer l: CNOT k_i -> k_{i + 2^l} for i < 2^l while i + 2^l < m *)
        Hashtbl.replace independent_binders i ();
        let literal = match (fold m, fold layers) with Lit mm, Lit ll -> Some (mm, ll) | _ -> None in
        (* a literal cat is written out: one run, so P4 gives the whole round one route *)
        let prep =
          match literal with
          (* a wide literal cat stays one loop per layer: the scheduler packs each as one item *)
          | Some (mm, ll) when mm > 64 && !seam_layer ->
              seq_all
                (List.init ll (fun lv ->
                     let i = fresh e "rv_cat" and st = 1 lsl lv in
                     Hashtbl.replace independent_binders i ();
                     For
                       ( i,
                         Lit 0,
                         Lit (min st (max 0 (mm - st))),
                         Op (G2 ("CNOT", k (Var i), k (Add (Var i, Lit st)))) )))
          | Some (mm, ll) ->
              seq_all
                (List.concat_map
                   (fun lv ->
                     List.filter_map
                       (fun iv ->
                         if iv + (1 lsl lv) < mm then
                           Some (Op (G2 ("CNOT", k (Lit iv), k (Lit (iv + (1 lsl lv))))))
                         else None)
                       (List.init (1 lsl lv) Fun.id))
                   (List.init ll Fun.id))
          | None ->
              (* i < min(2^l, m - 2^l), as a loop bound (min(a, b) = a - (a - b)): no trip reaches
             past the cat, so no footprint does (a 0/1 guard keeps the trips, and the VM's
             all-taken envelope of the guarded CNOTs runs 2^L - m past the band) *)
              For
                ( l,
                  Lit 0,
                  layers,
                  For
                    ( i,
                      Lit 0,
                      fold (Sub (step, Sub (step, Sub (m, step)))),
                      Op (G2 ("CNOT", k (Var i), k (Add (Var i, step)))) ) )
        in
        let r = fresh e "rv_catm" in
        let read x = Op (Meas (Sys_ast.BX, k x, BI (rg, fold (Add (Mul (Var s, m), x)), Lit 1))) in
        let reads =
          match literal with
          | Some (mm, _) when mm <= 64 || not !seam_layer -> seq_all (List.init mm (fun x -> read (Lit x)))
          | _ ->
              if !seam_layer then Hashtbl.replace independent_binders r ();
              For (r, Lit 0, m, read (Var r))
        in
        let preparation = seq_all [ Op (G1 ("H", root)); prep ] in
        let checks =
          seq_all
            (fixed root
            @ [
                member_ladders (fun u -> k (Add (Lit 1, u)));
                Op (G2 ("CNOT", root, helper));
                reads;
                Op (G1 ("H", c1));
                Op (G2 ("CNOT", c1, helper));
                Op (Meas (Sys_ast.BX, c1, out 1));
              ])
        in
        seam_cat := Some (s, preparation);
        seq_all ((if hoisted = None then [ Def (g, m, GPhys) ] else []) @ [ preparation; checks ])
      in
      (* The rounds of a cat check: each round's m cat bits go to one invented band for the
     whole merge; after the rounds one decode reads it (a record parity consumes decoded
     records only), and one parity per round writes the declared outcome.  The merge's own
     decode of its outcome band comes after its extraction, so this decode runs beside it. *)
      let cat_loop ~(m : idx) ~(layers : idx) fixed member_ladders : prog * prog =
        let rg = fresh e "catrec" and pv = fresh e "rv_catp" in
        let total = fold (Mul (Lit r, m)) in
        (* a cat of symbolic size is allocated once for all rounds: its layers stay loops, and a
       loop that also allocates them is beyond the VM's summary (DOUBLE_ALLOCATION) *)
        let hoisted = match fold m with Lit _ when not !seam_rounds -> None | _ -> Some (fresh e "cat") in
        ( seq_all
            ((match hoisted with
             (* `seam-rounds` names the next trip's cat inside a trip: C4 reads (s + 1) * m + i with s < r *)
             | Some g when !seam_rounds -> [ Def (g, fold (Mul (Lit (r + 1), m)), GPhys) ]
             | Some g -> [ Def (g, total, GPhys) ]
             | None -> [])
            @ [
                IDef (rg, total, Rec);
                For (s, Lit 0, Lit r, cat_round ?hoisted ~rg ~m ~layers fixed member_ladders);
              ]),
          seq_all
            [
              Op (Decode (Lit r, [ BI (rg, Lit 0, total) ], None));
              For
                ( s,
                  Lit 0,
                  Lit r,
                  Op
                    (Parity (pv, m, Lit 1, [ BI (rg, fold (Add (Mul (Var s, m), Var pv)), Lit 1) ], out 0, m))
                );
            ] )
      in
      (* A symbolic factor is instantiated at a representative distinct from every other
     symbolic factor's on a syntactically equal block, so the simulated product is not
     trivially the identity (P0 P0 = I). *)
      let reps =
        let used = ref [] in
        List.map
          (fun f ->
            match fold f.Qec_ast.logical with
            | Lit j -> (f, j, None)
            | l ->
                let key =
                  ( is_port f,
                    (if e.families = None then "" else f.Qec_ast.lfam),
                    Polynomial_forms.canon_key f.Qec_ast.patch )
                in
                let j = List.length (List.filter (( = ) key) !used) in
                used := key :: !used;
                if j >= (factor_code e f).Code.k then
                  refuse
                    "`%s`: a merge names more symbolic factors on one block than the code has logical qubits"
                    e.unit_name;
                (f, j, Some l))
          tgt
      in
      (* `fan-literals`: in a merge that dispatches a symbolic factor, a literal factor whose row the
     fan tree shortens is measured by the fan tree inline, on a workspace group of its own (not
     the fan calls' workspace, which nothing else may touch), defined before the rounds.  The
     certificate carries the same tree, so C2 simulates what is emitted.  A merge of literal
     factors only is left to the cat check or the inline ladder, as without the option. *)
      let mixed = List.exists (fun (_, _, sym) -> sym <> None) reps in
      let lit_ws = ref None in
      let fanned (f, j, sym) =
        !fan_literals && !fan_ladders && mixed && sym = None
        && fan_size (List.length (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.sites) > 1
      in
      let inline_fan f j =
        let row = factor_row (factor_code e f) f.Qec_ast.lkind j in
        let m = fan_size (List.length row.Code.sites) in
        let g =
          match !lit_ws with
          | Some (g, w) ->
              lit_ws := Some (g, max w m);
              g
          | None ->
              let g = fresh e "fanl" in
              lit_ws := Some (g, m);
              g
        in
        fan_tree ~ctl:c0 ~cw:(fun i -> QG (g, Lit i)) ~site:(block_qubit e f) row
      in
      let literal_ladder ((f, j, _) as r) = if fanned r then inline_fan f j else inline f j in
      let ladders =
        List.map
          (fun ((f, _, sym) as r) -> match sym with None -> literal_ladder r | Some l -> dispatch f l)
          reps
      in
      (* the literal fan trees' workspace, defined before a loop of rounds *)
      let with_lit_ws (p : prog) =
        match !lit_ws with Some (g, w) -> seq (Def (g, Lit w, GPhys)) p | None -> p
      in
      (* A parametric family (`* PROD v from lo to hi if mask . F`): the same check also carries
     the ladder of every member whose mask is 1 (one joint check).  A member
     names its representative by a literal index. *)
      let member (fn : Qec_ast.fan) (at : idx) =
        let sub e = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] e) in
        let f =
          {
            fn.Qec_ast.ffactor with
            Qec_ast.patch = sub fn.Qec_ast.ffactor.Qec_ast.patch;
            logical = sub fn.Qec_ast.ffactor.Qec_ast.logical;
          }
        in
        (* a symbolic index (a code with several logicals per block) is dispatched: None *)
        let j = match fold f.Qec_ast.logical with Lit j -> Some j | _ -> None in
        (f, j, sub fn.Qec_ast.fmask)
      in
      let member_ladder f j = match j with Some j -> inline f j | None -> dispatch f f.Qec_ast.logical in
      let fan_ladder =
        match m.Qec_ast.mfan with
        | None -> []
        | Some fn ->
            let v = fresh e "rv_fan" in
            let f, j, _ = member fn (Var v) in
            [ For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi, member_present e fn (Var v) (member_ladder f j)) ]
      in
      let ladders = ladders @ fan_ladder in
      e.seam <-
        Some
          {
            helper;
            parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (r - 1)))), Lit 2);
            target = tgt;
            mname = Some m.mname;
            fan = m.Qec_ast.mfan;
            more_helpers = [];
            lattice = None;
          };
      (* cat checks: a family merge whose fixed factors name literal representatives *)
      let cat =
        match m.Qec_ast.mfan with
        | Some fn
          when !cat_checks
               && List.for_all (fun (_, _, sym) -> sym = None) reps
               && (let _, j, _ = member fn fn.Qec_ast.flo in
                   j <> None)
               && members_injective ~unit_name:e.unit_name fn ->
            Some fn
        | _ -> None
      in
      (* `cat-labels`: a family the cat above does not take, its members literal blocks and labels *)
      let labelled =
        match m.Qec_ast.mfan with
        | Some fn
          when !cat_labels && !cat_checks && !seam_layer && cat = None && e.families = None
               && (not (is_port fn.Qec_ast.ffactor))
               (* members selected by source cells (`mask=input`): each runs under its guard *)
               && fn.Qec_ast.finput
               && fn.Qec_ast.frec = None
               && List.for_all (fun (_, _, sym) -> sym = None) reps ->
            Option.map (fun ms -> (fn, label_runs ms)) (labelled_members fn)
        | _ -> None
      in
      let fixed_from root = List.map (fun (f, j, _) -> inline ~ctl:root f j) reps in
      (* `seam-layer`: the gates of the fixed factors and of one member, each site from a cat qubit of its own:
     the root carries the first fixed site, cat qubit q + 1 the fixed site q + 1, and member u its row after those *)
      let spread_gates f j =
        let row = factor_row (factor_code e f) f.Qec_ast.lkind j in
        (List.map (fun (q, p) -> (ctrl_gate p, block_qubit e f q)) row.Code.sites, row.Code.negative)
      in
      let fixed_gates = List.map (fun (f, j, _) -> spread_gates f j) reps in
      let fixed_sites = List.concat_map fst fixed_gates in
      let fixed_negative = List.length (List.filter snd fixed_gates) mod 2 = 1 in
      let nfixed = List.length fixed_sites in
      let spread_root root =
        match fixed_sites with
        | (g, q) :: _ -> Op (G2 (g, root, q)) :: (if fixed_negative then [ Op (G1 ("Z", root)) ] else [])
        | [] -> if fixed_negative then [ Op (G1 ("Z", root)) ] else []
      in
      let spread_fixed kq =
        seq_all
          (List.mapi
             (fun i (g, q) -> Op (G2 (g, kq (Lit i), q)))
             (match fixed_sites with [] -> [] | _ :: tl -> tl))
      in
      let spread_member kq at f j =
        let gates, negative = spread_gates f j in
        let ms = List.length gates in
        let from i = fold (Add (Lit (max 0 (nfixed - 1)), Add (Mul (at, Lit ms), Lit i))) in
        seq_all
          (List.mapi (fun i (g, q) -> Op (G2 (g, kq (from i), q))) gates
          @ if negative && ms > 0 then [ Op (G1 ("Z", kq (from 0))) ] else [])
      in
      let labelled_weight (fn : Qec_ast.fan) runs =
        let code = factor_code e fn.Qec_ast.ffactor in
        List.fold_left
          (fun w (j, _, _, _, _, _) ->
            max w (List.length (factor_row code fn.Qec_ast.ffactor.Qec_ast.lkind j).Code.sites))
          1 runs
      in
      (* `cat-labels`: the rounds of a family of labelled members, `first` counting the members before a run *)
      let labelled_loop ?(plant = 0) (fn : Qec_ast.fan) runs : prog * prog =
        (* a member's cat qubits: as many as the heaviest row among the labels has sites *)
        let ms = labelled_weight fn runs in
        let count = List.fold_left (fun c (_, _, _, _, _, n) -> c + n) 0 runs in
        let mm = max 1 nfixed + (count * ms) in
        let run kq first (j, v0, dv, b0, db, n) =
          let t = fresh e "rv_fan" in
          let lin c d =
            if n = 1 then Lit c
            else if d >= 0 then fold (Add (Lit c, Mul (Lit d, Var t)))
            else fold (Sub (Lit c, Mul (Lit (-d), Var t)))
          in
          let planted = first + n = count in
          let f =
            {
              fn.Qec_ast.ffactor with
              Qec_ast.patch = lin (if plant = 2 && planted then b0 + 1 else b0) db;
              logical = Lit j;
            }
          in
          let gates, negative = spread_gates f j in
          let gates = if plant = 1 && planted then List.tl gates else gates in
          let from i =
            fold
              (Add (Lit (max 0 (nfixed - 1) + (first * ms) + i), if n = 1 then Lit 0 else Mul (Lit ms, Var t)))
          in
          let body =
            member_present e fn (lin v0 dv)
              (seq_all
                 (List.mapi (fun i (g, q) -> Op (G2 (g, kq (from i), q))) gates
                 @ if negative && gates <> [] then [ Op (G1 ("Z", kq (from 0))) ] else []))
          in
          if n = 1 then body
          else begin
            (* the trips of a run are on different blocks *)
            Hashtbl.replace family_binders t ();
            For (t, Lit 0, Lit n, body)
          end
        in
        cat_loop ~m:(Lit mm)
          ~layers:(Lit (ceil_log2 mm))
          spread_root
          (fun kq ->
            let _, loops =
              List.fold_left
                (fun (first, acc) ((_, _, _, _, _, n) as r) -> (first + n, run kq first r :: acc))
                (0, []) runs
            in
            seq (spread_fixed kq) (seq_all (List.rev loops)))
      in
      (* cat checks for a product of literal factors: the flattened ladder in chunks *)
      let fixed_cat =
        if
          (not !cat_checks) || m.Qec_ast.mfan <> None
          || not (List.for_all (fun (_, _, sym) -> sym = None) reps)
        then None
        else
          let gates =
            List.concat_map
              (fun (f, j, _) ->
                List.map
                  (fun (q, p) -> (ctrl_gate p, block_qubit e f q))
                  (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.sites)
              reps
          in
          let negatives =
            List.length
              (List.filter
                 (fun (f, j, _) -> (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.negative)
                 reps)
          in
          (* the parity reads m cat bits and writes one in a frame update: m + 1 bits within the
       machine's classical capacity *)
          let m_max = (e.machine.Sysc_machine.classical_bw * e.machine.Sysc_machine.frame_ns / 1000) - 1 in
          let sites = List.length gates in
          let size = max (if !seam_layer then 1 else cat_chunk) ((sites + m_max - 1) / max 1 m_max) in
          if (if !seam_layer then sites < 2 else sites <= 2 * cat_chunk) || m_max < 3 then None
          else
            let rec chunks acc cur n = function
              | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
              | g :: rest ->
                  if n = size then chunks (List.rev cur :: acc) [ g ] 1 rest
                  else chunks acc (g :: cur) (n + 1) rest
            in
            Some (chunks [] [] 0 gates, negatives mod 2 = 1)
      in
      let loop, tail =
        match (cat, fixed_cat) with
        | None, _ when labelled <> None ->
            let fn, runs = Option.get labelled in
            labelled_loop ~plant:(labelled_plant ()) fn runs
        | None, Some (chs, negative) ->
            let mm = List.length chs in
            let ladder ctl ch = List.map (fun (g, q) -> Op (G2 (g, ctl, q))) ch in
            cat_loop ~m:(Lit mm)
              ~layers:(Lit (ceil_log2 mm))
              (fun root -> ladder root (List.hd chs) @ if negative then [ Op (G1 ("Z", root)) ] else [])
              (fun kq -> seq_all (List.mapi (fun c ch -> seq_all (ladder (kq (Lit c)) ch)) (List.tl chs)))
        | None, None ->
            let rounds = with_lit_ws (For (s, Lit 0, Lit r, round_of ladders)) in
            ((match !fan_ws with Some (g, w) -> seq (Def (g, Lit w, GPhys)) rounds | None -> rounds), Skip)
        | Some fn, _ ->
            ensure_cat_table ();
            let size = fold (Add (Lit 1, Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo))) in
            let v = fresh e "rv_fan" in
            let f, j, mask = member fn (Var v) in
            let present body =
              if fn.Qec_ast.frec = None then when_present e mask body else member_present e fn (Var v) body
            in
            let j = Option.get j in
            (* the members are distinct blocks: proved by `members_injective` (the cat's condition) *)
            Hashtbl.replace family_binders v ();
            if !seam_layer then begin
              (* the table's layers for the members, and enough more for the sites of each *)
              let ms = List.length (fst (spread_gates f j)) in
              let m = fold (Add (Lit (max 1 nfixed), Mul (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo), Lit ms))) in
              let layers =
                match fold m with
                | Lit mm -> Lit (ceil_log2 mm)
                | _ -> fold (Add (Arr (cat_layers_table, size), Lit (ceil_log2 (max (max 1 nfixed) ms))))
              in
              cat_loop ~m ~layers spread_root (fun kq ->
                  seq (spread_fixed kq)
                    (For
                       ( v,
                         fn.Qec_ast.flo,
                         fn.Qec_ast.fhi,
                         present (spread_member kq (fold (Sub (Var v, fn.Qec_ast.flo))) f j) )))
            end
            else
              cat_loop ~m:size
                ~layers:(Arr (cat_layers_table, size))
                fixed_from
                (fun kq ->
                  For
                    ( v,
                      fn.Qec_ast.flo,
                      fn.Qec_ast.fhi,
                      present (inline ~ctl:(kq (fold (Sub (Var v, fn.Qec_ast.flo)))) f j) ))
      in
      (* the certificate below expands a cat of its own *)
      let emitted_cat = !seam_cat in
      (* C2 certificate.  A dispatched factor is checked at representative 0 (the round is
     the same for every representative but the ladder, which C2 checks per representative
     on the helper).  That argument needs the symbolic factor's block to be distinct from
     every other factor's block of the same register; otherwise the merge is reported. *)
      let dispatched = List.exists (fun (_, _, sym) -> sym <> None) reps in
      let distinct (a : Qec_ast.lfactor) (b : Qec_ast.lfactor) =
        is_port a <> is_port b
        || (e.families <> None && a.Qec_ast.lfam <> b.Qec_ast.lfam)
        ||
        let ta, ca = Exact_forms.exact (fold a.Qec_ast.patch)
        and tb, cb = Exact_forms.exact (fold b.Qec_ast.patch) in
        ta = tb && ca <> cb
      in
      let separable =
        List.for_all
          (fun (f, _, sym) -> sym = None || List.for_all (fun (g, _, _) -> g == f || distinct f g) reps)
          reps
      in
      begin
        (* A family is certified at one member, its first (mask ignored), with the fixed factors:
       the members' ladders compose to the ladder of their product (Ladder.ctrl_list_prod)
       when their blocks are distinct, the side condition of a parametric merge. *)
        let rep_member =
          match m.Qec_ast.mfan with
          | None -> []
          | Some fn ->
              let f, j, _ = member fn fn.Qec_ast.flo in
              [ (f, Option.value ~default:0 j) ]
        in
        let fixed = List.map literal_ladder reps in
        let cert_loop =
          match ((if labelled <> None then m.Qec_ast.mfan else cat), rep_member) with
          | Some _, [ (f, j) ] when !seam_layer ->
              (* the same spread at one member *)
              let mm = max 1 nfixed + List.length (fst (spread_gates f j)) in
              let a, b =
                cat_loop ~m:(Lit mm)
                  ~layers:(Lit (ceil_log2 mm))
                  spread_root
                  (fun kq -> seq (spread_fixed kq) (spread_member kq (Lit 0) f j))
              in
              seq a b
          | Some _, [ (f, j) ] ->
              (* the cat at one member: a root and one member qubit, one doubling layer *)
              let a, b =
                cat_loop ~m:(Lit 2) ~layers:(Lit 1) fixed_from (fun kq -> inline ~ctl:(kq (Lit 0)) f j)
              in
              seq a b
          | _ ->
              if (not dispatched) && rep_member = [] then seq loop tail
              else
                with_lit_ws
                  (For (s, Lit 0, Lit r, round_of (fixed @ List.map (fun (f, j) -> inline f j) rep_member)))
        in
        (* `cat-labels`: what C2 simulates of the family *)
        let sim =
          match labelled with
          | None -> None
          | Some (fn, runs) -> (
              let count = List.fold_left (fun c (_, _, _, _, _, n) -> c + n) 0 runs in
              let cap = max 4 (labelled_sim_cells () / labelled_weight fn runs) in
              if count <= cap then Some (fn, seq loop tail)
              else
                match fold fn.Qec_ast.flo with
                | Lit lo ->
                    let first = { fn with Qec_ast.fhi = Lit (lo + cap) } in
                    Option.map
                      (fun ms ->
                        let a, b = labelled_loop first (label_runs ms) in
                        (first, seq a b))
                      (labelled_members first)
                | _ -> None)
        in
        let all = List.map (fun (f, j, _) -> (f, j)) reps @ rep_member in
        merge_certs :=
          {
            mc_unit = e.unit_name;
            mc_rounds = r;
            mc_loop = cert_loop;
            mc_helper = helper;
            mc_factors = List.map (fun (f, j) -> (f.Qec_ast.patch, f, j)) all;
            mc_sites = List.map (fun (f, j) -> factor_sites e f j) all;
            mc_parity = (s, m.mout.lo);
            mc_commuting = m.mcommuting;
            mc_emitted = seq loop tail;
            mc_fan = m.Qec_ast.mfan;
            mc_sim = sim;
            mc_fixed = List.length reps;
            mc_dispatched = dispatched || rep_member <> [];
            mc_parametric = (dispatched && not separable) || rep_member <> [];
            mc_multi =
              (if e.families = None then None
               else
                 Some
                   {
                     mcodes = List.map (fun (f, _) -> factor_code e f) all;
                     mbases = List.map (fun (f, _) -> if is_port f then Lit 0 else family_address e f) all;
                   });
            mc_build =
              (String.concat ""
                 (List.map
                    (fun ((_, _, sym) as rp) -> if sym <> None then "s" else if fanned rp then "t" else "l")
                    reps)
              ^
              match (cat, fixed_cat) with
              | None, _ when labelled <> None -> "+cat+labels"
              | None, None -> ""
              | _ -> "+cat");
          }
          :: !merge_certs
      end;
      seam_cat := emitted_cat;
      (* the cat tail (its decode and parities) waits for the next statement that is not the
     merge's extraction: they touch only the invented band and the outcome records *)
      if tail <> Skip then e.pending <- e.pending @ [ tail ];
      loop

(* A `mergebatch` (`Merge_batches`): each product is a merge on its own slice of the descriptor (helper i, checks
   and outcomes [i*w, (i+1)*w), w = 2r), each with its own certificate.  Returns the products' loops, for
   `Sysc_seam_rounds.fuse_batch`.  The seam is the union of the products, and the split reads every helper. *)
let expand_batch (e : env) (products : Qec_ast.ltarget list) (m : Qec_ast.merged_blk) : prog list =
  let t = List.length products in
  if t = 0 then refuse "a joint measurement batch needs at least one product";
  let all = List.concat products in
  let r = if e.families = None then rounds_of e else Qec_families.rounds (code_of_family e) all in
  let w = 2 * r in
  require_width "joint surgery helpers" m.manc (Lit t);
  require_width "joint surgery check workspace" m.mcheck_anc (Lit (t * w));
  require_width "joint surgery outcomes" m.mout (Lit (t * w));
  let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
  let slice (b : Qec_ast.band) n i =
    { Qec_ast.lo = fold (Add (b.Qec_ast.lo, Lit (i * n))); hi = fold (Add (b.Qec_ast.lo, Lit ((i + 1) * n))) }
  in
  let helpers = ref [] in
  let loops =
    List.mapi
      (fun i tgt ->
        let h = slice m.manc 1 i and c = slice m.mcheck_anc w i in
        if i > 0 then e.anc <- (key "ancilla" h.Qec_ast.lo, (gh, fold (Add (oh, Lit i)), Lit 1)) :: e.anc;
        e.anc <- (key "ancilla" c.Qec_ast.lo, (gc, fold (Add (oc, Lit (i * w))), Lit w)) :: e.anc;
        let loop =
          expand_merge e tgt { m with Qec_ast.manc = h; mcheck_anc = c; mout = slice m.mout w i; mfan = None }
        in
        (match e.seam with Some s -> helpers := s.helper :: !helpers | None -> ());
        loop)
      products
  in
  (match (List.rev !helpers, e.seam) with
  | first :: more, Some s ->
      e.seam <-
        Some { s with helper = first; target = all; mname = Some m.mname; fan = None; more_helpers = more }
  | _ -> ());
  loops
