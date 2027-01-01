(* R1, a fused CCZ or Toffoli and an AutoCCZ, as statements. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Operand_lowering
open Fused_two_qubit
open Fused_ccz
open Transversal_rules

let lower_ccz ?(toffoli = false) (c : ctx) (za : pfactor) (zb : pfactor) (zc : pfactor) : prog =
  let zc = if toffoli then { zc with kind = X } else zc in
  let fa = of_factor c za and fb = of_factor c zb and fc = of_factor c zc in
  let start = resource_cursors c in
  let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 3)) } in
  set_resource_cursors c { start with logical = blocks.hi };
  let port k kind =
    {
      lfam = c.lanc_band.fam;
      patch = fold (Add (blocks.lo, Lit k));
      logical = Lit 0;
      lkind = kind;
      bound_depth = c.depth;
      lsel = None;
    }
  in
  let magic = seq_all [ Stmt (Alloc (ALogical, blocks)); Stmt (Magic (MCczState, Lit 1, Some blocks)) ] in
  match transversal_ccz c ~toffoli fa fb fc with
  | Some (code, gates) ->
      (* `transversal-gates`: each port couples by a transversal gate and is read out in Z
         (docs/design/TRANSVERSAL_GATES.md, "The CCZ state through transversal gates") *)
      let couple (f : lfactor) k (gate, r) = transversal_rounds c code gate f (port k Z) (rounds_of r 0) 0 in
      let ta = couple fa 0 (List.nth gates 0)
      and tb = couple fb 1 (List.nth gates 1)
      and tc = couple fc 2 (List.nth gates 2) in
      let ra, ma = rv_readout c (port 0 Z) in
      let rb, mb = rv_readout c (port 1 Z) in
      let rc, mc = rv_readout c (port 2 Z) in
      seq_all
        [
          magic;
          ta;
          tb;
          tc;
          ra;
          rb;
          rc;
          (if !uniform_fixups then uniform_fused c ma zb zc else Guard ([ ma ], lower_fused c zb zc));
          (if !uniform_fixups then uniform_fused c mb za zc else Guard ([ mb ], lower_fused c za zc));
          (if !uniform_fixups then uniform_fused c mc za zb else Guard ([ mc ], lower_fused c za zb));
          Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])));
          Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])));
          Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ])));
        ]
  | None ->
      let pa, ma = rv_surgery c [ fa; port 0 Z ] in
      let pb, mb = rv_surgery c [ fb; port 1 Z ] in
      let pc, mc = rv_surgery c [ fc; port 2 Z ] in
      (* Under FORMALRV_CCZ_TWIST=1; docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, identity CCZ:
     the three corrections CZ_bc^ma, CZ_ac^mb, CZ_ab^mc (CX for the Toffoli target) are absorbed into
     twisted readouts of the CCZ blocks, X_x Z_y^mc Z_z^mb, X_y Z_x^mc Z_z^ma, X_z Z_x^mb Z_y^ma, which
     commute and touch no data.  The residual frames below are unchanged.  No test
     or proof in the repository covers this identity. *)
      let twist = !(Optional_passes.ccz_twist.cell) in
      let sel_port k kind s = { (port k kind) with lsel = Some s } in
      let batch = twist && !(Optional_passes.batch.cell) in
      let twisted =
        [
          [ port 0 X; sel_port 1 Z mc; sel_port 2 Z mb ];
          [ port 1 X; sel_port 0 Z mc; sel_port 2 Z ma ];
          [ port 2 X; sel_port 0 Z mb; sel_port 1 Z ma ];
        ]
      in
      let joint, rx, ry, rz, sx, sy, sz =
        if batch then
          let prog, sels = rv_batch c twisted in
          (prog, Skip, Skip, Skip, List.nth sels 0, List.nth sels 1, List.nth sels 2)
        else
          let rx, sx = if twist then rv_surgery c (List.nth twisted 0) else rv_readout c (port 0 X) in
          let ry, sy = if twist then rv_surgery c (List.nth twisted 1) else rv_readout c (port 1 X) in
          let rz, sz = if twist then rv_surgery c (List.nth twisted 2) else rv_readout c (port 2 X) in
          (Skip, rx, ry, rz, sx, sy, sz)
      in
      let body =
        if batch then
          [
            magic;
            pgroup [ pa; pb; pc ];
            joint;
            Stmt (CondFrame ([ sx ], [ fa ]));
            Stmt (CondFrame ([ sy ], [ fb ]));
            Stmt (CondFrame ([ sz ], [ fc ]));
          ]
        else if twist then
          [
            magic;
            pgroup [ pa; pb; pc ];
            pgroup [ rx; ry; rz ];
            Stmt (CondFrame ([ sx ], [ fa ]));
            Stmt (CondFrame ([ sy ], [ fb ]));
            Stmt (CondFrame ([ sz ], [ fc ]));
          ]
        else if !parallel_toffoli then begin
          let a1, s1 = fused_stages c zb zc in
          let a2, s2 = fused_stages c za zc in
          let a3, s3 = fused_stages c za zb in
          let layer f = pgroup (List.map2 (fun m s -> Guard ([ m ], f s)) [ ma; mb; mc ] [ s1; s2; s3 ]) in
          [
            magic;
            pgroup [ pa; pb; pc ];
            pgroup [ rx; ry; rz ];
            a1;
            a2;
            a3;
            Stmt (CondFrame ([ sx ], [ fa ]));
            Stmt (CondFrame ([ sy ], [ fb ]));
            Stmt (CondFrame ([ sz ], [ fc ]));
            layer (fun (a, _, _, _) -> a);
            layer (fun (_, b, _, _) -> b);
            layer (fun (_, _, r, _) -> r);
            seq_all (List.map2 (fun m (_, _, _, fr) -> Guard ([ m ], fr)) [ ma; mb; mc ] [ s1; s2; s3 ]);
          ]
        end
        else
          [
            magic;
            pa;
            pb;
            pc;
            rx;
            ry;
            rz;
            Stmt (CondFrame ([ sx ], [ fa ]));
            Stmt (CondFrame ([ sy ], [ fb ]));
            Stmt (CondFrame ([ sz ], [ fc ]));
            (if !uniform_fixups then uniform_fused c ma zb zc else Guard ([ ma ], lower_fused c zb zc));
            (if !uniform_fixups then uniform_fused c mb za zc else Guard ([ mb ], lower_fused c za zc));
            (if !uniform_fixups then uniform_fused c mc za zb else Guard ([ mc ], lower_fused c za zb));
          ]
      in
      seq_all
        (body
        @ [
            Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])));
            Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])));
            Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ])));
          ])

(* Under FORMALRV_AUTOCCZ=1: the CCZ and Toffoli
   fusions consume an AutoCCZ state (Gidney & Fowler 2019, arXiv:1905.08916),
   as GE2021's adder does (main.tex 773-775).  The state is a system call
   (`magic |AutoCCZ>`): the VM's factory service delivers nine blocks, the CCZ
   state x, y, z and one delayed-choice routing pair per possible CZ fixup,
     pair (b,c): blocks 3,4 linked to y,z;  pair (a,c): 5,6 to x,z;
     pair (a,b): 7,8 to x,y,
   each pair prepared as CZ|++> and CNOT-linked from its two state qubits.
   Consumption on the data:
     M(Z_a Z_x) -> ma; M(Z_b Z_y) -> mb; M(Z_c Z_z) -> mc; read x, y, z in X;
     frames Z_a^sx Z_b^sy Z_c^sz and Z_c^(ma mb) Z_b^(ma mc) Z_a^(mb mc), as in
     `lower_ccz`;
     each pair (u,v) chosen by m (ma for (b,c), mb for (a,c), mc for (a,b)):
       both routing blocks read destructively in Z if m, in X otherwise, as a
       runtime if/else (`when m: measure Z[k] -> z_k`, `when ¬m: measure X[k] ->
       x_k`, each branch its own band);
       m = 1 applies CZ(u,v) with frames Z_u^(z2 + p_v) Z_v^(z1 + p_u);
       m = 0 skips it with frames Z_u^x1 Z_v^x2 (`when ¬m`);
     where z_k / x_k are routing block k's logical Z / X readouts and p_u is u's
     own merge outcome.
   The fixups are thus measurement bases chosen after the decode, and no Clifford
   correction touches the data.  With `toffoli`, the target couples through
   M(X_t Z_z) and its frames are X_t, exactly as in `lower_ccz`.  The code needs
   positive uniform logical Z and X representatives (k = 1); otherwise the rule
   is not used. *)

let autoccz_enabled = Optional_passes.autoccz.cell
let autoccz_count = ref 0

let autoccz_supports (code : Code.block) =
  match (Code.logical_row code Code.PZ 0, Code.logical_row code Code.PX 0) with
  | Some z, Some x
    when code.Code.k = 1 && (not z.Code.negative) && (not x.Code.negative)
         && Code.uniform_kind z = Some Code.PZ
         && Code.uniform_kind x = Some Code.PX ->
      Some (List.length (Code.support z), List.length (Code.support x))
  | _ -> None

let lower_autoccz ?(toffoli = false) (c : ctx) (za : pfactor) (zb : pfactor) (zc : pfactor) : prog option =
  match autoccz_supports c.code with
  | None -> None
  | Some (zlen, xlen) ->
      incr autoccz_count;
      let zc = if toffoli then { zc with kind = X } else zc in
      let fa = of_factor c za and fb = of_factor c zb and fc = of_factor c zc in
      let start = resource_cursors c in
      let blocks = { lo = start.logical; hi = fold (Add (start.logical, Lit 9)) } in
      set_resource_cursors c { start with logical = blocks.hi };
      let port k kind =
        {
          lfam = c.lanc_band.fam;
          patch = fold (Add (blocks.lo, Lit k));
          logical = Lit 0;
          lkind = kind;
          bound_depth = c.depth;
          lsel = None;
        }
      in
      let magic =
        seq_all [ Stmt (Alloc (ALogical, blocks)); Stmt (Magic (MAutoCczState, Lit 1, Some blocks)) ]
      in
      let pa, ma = rv_surgery c [ fa; port 0 Z ] in
      let pb, mb = rv_surgery c [ fb; port 1 Z ] in
      let pc, mc = rv_surgery c [ fc; port 2 Z ] in
      let rx, sx = rv_readout c (port 0 X) in
      let ry, sy = rv_readout c (port 1 X) in
      let rz, sz = rv_readout c (port 2 X) in
      let bits w =
        let at = resource_cursors c in
        let b = { lo = at.records; hi = fold (Add (at.records, Lit w)) } in
        set_resource_cursors c { at with records = b.hi };
        b
      in
      let sel b = SelBits (CRec, b, c.depth) in
      (* Every read (the three state blocks, then the six routing blocks) comes
     first, so the reads and their decodes can run side by side; the frames,
     which are classical, follow. *)
      let pair choice (u, pu) (v, pv) (k1, k2) =
        let zb1 = bits zlen and xb1 = bits xlen and zb2 = bits zlen and xb2 = bits xlen in
        let read_as k kind b =
          seq_all [ Stmt (MeasLogical (port k kind, b)); Stmt (Decode (Lit 1, Some (CRec, b))) ]
        in
        let read k zb xb =
          seq_all [ Guard ([ choice ], read_as k Z zb); Guard ([ negate choice ], read_as k X xb) ]
        in
        let z1 = sel zb1 and x1 = sel xb1 and z2 = sel zb2 and x2 = sel xb2 in
        let on_choice s f = Guard ([ choice ], Stmt (CondFrame ([ s ], [ f ]))) in
        let off_choice s f = Guard ([ negate choice ], Stmt (CondFrame ([ s ], [ f ]))) in
        ( seq_all [ read k1 zb1 xb1; read k2 zb2 xb2 ],
          seq_all
            [
              (* m = 1: CZ(u,v) with Z_u^(z2 + p_v) Z_v^(z1 + p_u) *)
              on_choice z2 u;
              on_choice pv u;
              on_choice z1 v;
              on_choice pu v (* m = 0: Z_u^x1 Z_v^x2 *);
              off_choice x1 u;
              off_choice x2 v;
            ] )
      in
      let read_bc, fix_bc = pair ma (fb, mb) (fc, mc) (3, 4) in
      let read_ac, fix_ac = pair mb (fa, ma) (fc, mc) (5, 6) in
      let read_ab, fix_ab = pair mc (fa, ma) (fb, mb) (7, 8) in
      Some
        (seq_all
           [
             magic;
             pa;
             pb;
             pc;
             rx;
             ry;
             rz;
             read_bc;
             read_ac;
             read_ab;
             Stmt (CondFrame ([ sx ], [ fa ]));
             Stmt (CondFrame ([ sy ], [ fb ]));
             Stmt (CondFrame ([ sz ], [ fc ]));
             fix_bc;
             fix_ac;
             fix_ab;
             Guard ([ ma ], Stmt (CondFrame ([ mb ], [ fc ])));
             Guard ([ ma ], Stmt (CondFrame ([ mc ], [ fb ])));
             Guard ([ mb ], Stmt (CondFrame ([ mc ], [ fa ])));
           ])
