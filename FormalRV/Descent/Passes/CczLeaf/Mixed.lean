import FormalRV.Descent.Passes.CczLeaf.CcxSound
import FormalRV.Descent.Passes.CczLeaf.AccxSound
import FormalRV.Descent.Passes.CczLeaf.CatIdeal
import FormalRV.Descent.Passes.CczLeaf.QuarterXSound

/-!
# A run with the window rules `S-CCX` and `S-CCZ`, and the cat form's rules

`selectRunR ccz tof d read fuel rs` lays the Toffoli window rule's template (`tof.tmpl`) where the
head of the run is a Toffoli window `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)` (S-CCX when
`tof = .plain`, S-ACCX when `tof = .auto`; with `.plainOpen` and `.autoOpen` also the open window
without its closing `Q(Z_t)`, given back as `Q(−Z_t)`; `.andOpen` is `.autoOpen` inside a run), a
`|CCZ>` template where it is the seven rotations of a Toffoli, both on declared-distinct wires,
under the cat form (`.andOpen`) the quarter and the `X`-coupled quarter where it is
`Q(Z_t) Q(X_t)` (`S-HX`, `matchH_spec`) and the six quarters of two `CNOT`s where it is P4's five
rotations of them (`S-CXCX`, `matchCxPair_spec`, `ideal_cxPair`), and the per-rotation template
elsewhere.  Each choice is a capsule for its rotations, so the block is one for the run
(`mixed_acc_withR`, `mixed_sound_core`, `mixed_sound_cat`, `mixed_sound_with`).
-/
set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.DJTransport (measNorm)
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations idealRotations_append)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire DistinctValid knownDistinct_sound)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

/-- What a `S-CCZ` match is: the run starts with the seven rotations of `ccz(a, b, c)`, on
wires the run declares pairwise distinct. -/
theorem matchCcz_spec {d : PauliAlgebra.DistinctWires} {rs rest : List RotSym} {a b c : GExpr}
    (h : matchCcz d rs = some ((a, b, c), rest)) :
    rs = cczRotsSym a b c ++ rest ∧ PauliAlgebra.knownDistinct d a b = true ∧
      PauliAlgebra.knownDistinct d a c = true ∧ PauliAlgebra.knownDistinct d b c = true := by
  unfold matchCcz at h
  split at h
  · split at h
    · split at h
      · split_ifs at h with hc
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
          obtain ⟨he, h1, h2, h3⟩ := hc
          refine ⟨?_, h1, h2, h3⟩
          rw [← he]; rfl
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- A closed depth evaluates to its value everywhere. -/
theorem depthIs_eval {k : Nat} {e : GExpr} (h : depthIs k e = true) (env : VarEnv)
    (ae : ArrEnv) : e.eval env ae = k := by
  simp only [depthIs, Bool.and_eq_true, beq_iff_eq] at h
  rw [closedE_eval e h.1 env ae, h.2]

/-- What `oneOn` accepts: a positive rotation on the single factor. -/
theorem oneOn_eq {k : Nat} {kind : FormalRV.PPM.Prog.PKind} {t : GExpr} {r : RotSym}
    (h : oneOn k kind t r = true) :
    r = ⟨false, r.exp, [⟨t, kind, .q⟩]⟩ ∧ depthIs k r.exp = true := by
  obtain ⟨neg, exp, axis⟩ := r
  simp only [oneOn, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
  obtain ⟨⟨hn, hd⟩, hx⟩ := h
  subst hn hx
  exact ⟨rfl, hd⟩

/-- `Q(Z_t)` then `Q(−Z_t)`: the identity. -/
theorem idealRotations_unQuarterZ (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (t : GExpr)
    (rs : List RotSym) (ρ : Square dim) :
    idealRotations dim env ae off (⟨false, .lit 2, [⟨t, .z, .q⟩]⟩ :: unQuarterZ t :: rs) ρ =
      idealRotations dim env ae off rs ρ := by
  have hs : (⟨false, .lit 2, [⟨t, .z, .q⟩]⟩ :: unQuarterZ t :: rs : List RotSym) =
      [⟨false, .lit 2, [⟨t, .z, .q⟩]⟩, unQuarterZ t] ++ rs := rfl
  rw [hs, idealRotations_append]
  congr 1
  set q := RotSym.eval env ae off ⟨false, .lit 2, [⟨t, .z, .q⟩]⟩ with hq
  have he : RotSym.eval env ae off (unQuarterZ t) = RotN.inv q := rfl
  have hii : RotN.inv (RotN.inv q) = q := by
    obtain ⟨n, an, ax⟩ := q
    simp [RotN.inv]
  have hk : RotN.denote dim (RotN.inv q) * RotN.denote dim q = 1 := by
    have h := RotN.denote_mul_inv dim (RotN.inv q)
    rwa [hii] at h
  unfold idealRotations
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq_cons, RotN.denoteSeq_nil, Matrix.one_mul]
  rw [← hq, he, hk, Matrix.mul_one, Dictionary.revPerm_mul_self, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]

/-- What the window's close is: the closing `Q(Z_t)` of some depth 2 followed by the rest given
back has the product of the rest after `Q(X_t)`, on axes it carries or `Z_t`. -/
theorem closeCcx_spec {opn : Bool} {a b t a' b' t' : GExpr} {rest' rest : List RotSym}
    (h : closeCcx opn a b t rest' = some ((a', b', t'), rest)) :
    a = a' ∧ b = b' ∧ t = t' ∧ ∃ e₅ : GExpr, depthIs 2 e₅ = true ∧
      (∀ (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (ρ : Square dim),
        idealRotations dim env ae off (⟨false, e₅, [⟨t, .z, .q⟩]⟩ :: rest) ρ =
          idealRotations dim env ae off rest' ρ) ∧
      (∀ x ∈ rest, x.axis = [⟨t, .z, .q⟩] ∨ x ∈ rest') ∧ rest.length ≤ rest'.length + 1 := by
  cases rest' with
  | nil =>
    simp only [closeCcx] at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, .lit 2, rfl, fun dim env ae off ρ ↦ idealRotations_unQuarterZ dim env ae
      off t [] ρ, fun x hx ↦ ?_, by simp⟩
    rw [List.mem_singleton] at hx
    subst hx
    exact Or.inl rfl
  | cons qz2 rest0 =>
    obtain ⟨qn, qe, qa⟩ := qz2
    simp only [closeCcx] at h
    split_ifs at h with hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      obtain ⟨e, d⟩ := oneOn_eq hq
      simp only [RotSym.mk.injEq] at e
      obtain ⟨rfl, -, rfl⟩ := e
      exact ⟨rfl, rfl, rfl, qe, d, fun _ _ _ _ _ ↦ rfl,
        fun x hx ↦ Or.inr (List.mem_cons_of_mem _ hx), by simp only [List.length_cons]; omega⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, .lit 2, rfl, fun dim env ae off ρ ↦ idealRotations_unQuarterZ dim env
        ae off t _ ρ, fun x hx ↦ ?_, by simp⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr hx

/-- What a Toffoli window match is: the whole window (quarters of depth 2, the middle `Z_t` of
depth 1) followed by the rest the rule gives back has the product of the run's rotations, on axes
the run carries, on wires the run declares pairwise distinct.  The closed window is the run
itself; the open one (`opn`) gives back `Q(−Z_t)`, which cancels the template's closing
quarter. -/
theorem matchCcx_spec {d : PauliAlgebra.DistinctWires} {opn : Bool} {rs rest : List RotSym}
    {a b t : GExpr} (h : matchCcx d opn rs = some ((a, b, t), rest)) :
    ∃ (e₁ e₂ e₃ e₄ e₅ : GExpr) (fneg : Bool),
      (∀ (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat) (ρ : Square dim),
        idealRotations dim env ae off (ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest) ρ =
          idealRotations dim env ae off rs ρ) ∧
      (∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest, ∃ y ∈ rs, y.axis = x.axis) ∧
      rest.length < rs.length ∧
      depthIs 2 e₁ = true ∧ depthIs 2 e₂ = true ∧ depthIs 1 e₃ = true ∧
      depthIs 2 e₄ = true ∧ depthIs 2 e₅ = true ∧
      PauliAlgebra.knownDistinct d a b = true ∧ PauliAlgebra.knownDistinct d a t = true ∧
      PauliAlgebra.knownDistinct d b t = true := by
  unfold matchCcx at h
  split at h
  · rename_i qz1 qx1 fz rest0
    split at h
    · rename_i ft _
      split at h
      · rename_i t' _
        split_ifs at h with hc
        · split at h
          · rename_i a' b' c' qx2 rest' hm
            split_ifs at h with hc2
            · simp only [Bool.and_eq_true, beq_iff_eq] at hc hc2
              obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
              obtain ⟨hct, h5⟩ := hc2
              subst hct
              obtain ⟨hrs, hab, hac, hbc⟩ := matchCcz_spec hm
              obtain ⟨ha, hb, ht, e₅, d6, hid, hrx, hrl⟩ := closeCcx_spec h
              subst ha hb ht
              obtain ⟨e1, d1⟩ := oneOn_eq h1
              obtain ⟨e2, d2⟩ := oneOn_eq h2
              obtain ⟨e5, d5⟩ := oneOn_eq h5
              obtain ⟨fn, fe, fa⟩ := fz
              simp only at h4 h3
              subst h4 hrs
              set W : List RotSym := [⟨false, qz1.exp, [⟨c', .z, .q⟩]⟩,
                ⟨false, qx1.exp, [⟨c', .x, .q⟩]⟩, ⟨fn, fe, [⟨c', .z, .q⟩]⟩] ++
                (cczRotsSym a' b' c' ++ [⟨false, qx2.exp, [⟨c', .x, .q⟩]⟩]) with hW
              have hr : qz1 :: qx1 :: ⟨fn, fe, [⟨c', .z, .q⟩]⟩ ::
                (cczRotsSym a' b' c' ++ qx2 :: rest') = W ++ rest' := by
                rw [hW, e1, e2, e5]
                simp
              have hw : ccxWindow a' b' c' qz1.exp qx1.exp fe qx2.exp e₅ fn ++ rest =
                  W ++ (⟨false, e₅, [⟨c', .z, .q⟩]⟩ :: rest) := by
                rw [hW]
                simp [ccxWindow]
              have hz : (⟨false, qz1.exp, [⟨c', .z, .q⟩]⟩ : RotSym) ∈ W ++ rest' := by
                rw [hW]
                simp
              refine ⟨qz1.exp, qx1.exp, fe, qx2.exp, e₅, fn, fun dim env ae off ρ ↦ ?_,
                fun x hx ↦ ?_, ?_, d1, d2, h3, d5, d6, hab, hac, hbc⟩
              · rw [hw, hr, idealRotations_append, hid, ← idealRotations_append]
              · rw [hr]
                rw [hw] at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact ⟨x, List.mem_append_left _ hx, rfl⟩
                · rcases List.mem_cons.mp hx with rfl | hx
                  · exact ⟨_, hz, rfl⟩
                  · rcases hrx x hx with hx' | hx'
                    · exact ⟨_, hz, hx'.symm⟩
                    · exact ⟨x, List.mem_append_right _ hx', rfl⟩
              · simp [cczRotsSym]
                omega
          · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- What a `S-HX` match is: the run starts with a quarter `Q(Z_t)`, which is laid by its own
template, and a closed quarter `Q(X_t)`. -/
theorem matchH_spec {read : Option GExpr} {rs rest : List RotSym} {qz qx : RotSym}
    (h : matchH read rs = some (qz, qx, rest)) :
    rs = qz :: qx :: rest ∧ select qz = .quarter qz ∧ closedE qx.exp = true ∧
      qx.exp.eval [] [] = 2 := by
  unfold matchH at h
  split at h
  · split at h
    · split at h
      · split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
        obtain ⟨⟨h1, h2⟩, -⟩ := hc
        obtain ⟨-, d1⟩ := oneOn_eq h1
        obtain ⟨-, d2⟩ := oneOn_eq h2
        simp only [depthIs, Bool.and_eq_true, beq_iff_eq] at d1 d2
        exact ⟨rfl, by simp [select, d1.1, d1.2], d2.1, d2.2⟩
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- What a `S-CXCX` match is: the run starts with P4's five rotations of `CX(c,t) CX(c,u)`, and the
rule gives back their six quarters. -/
theorem matchCxPair_spec {rs six rest : List RotSym} (h : matchCxPair rs = some (six, rest)) :
    ∃ (c t u : GExpr) (z : RotSym), six = cxRotsSym c t ++ cxRotsSym c u ∧
      rs = [⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩, z, ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩,
        ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩, ⟨true, .lit 2, [⟨u, .x, .q⟩]⟩] ++ rest ∧
      z.axis = [⟨c, .z, .q⟩] ∧ depthIs 1 z.exp = true := by
  unfold matchCxPair at h
  split at h
  · rename_i r1 z r3 r4 r5 rest0
    split at h
    · rename_i c t c' u h1 h4
      split_ifs at h with hc
      obtain ⟨rfl, -, e1, e3, e4, e5, hd, hz⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst e1 e3 e4 e5
      exact ⟨c, t, u, z, rfl, rfl, hz, hd⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- One factor of an axis on the data is an axis on the data. -/
theorem dataAxis_single {B : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} {P : List PFactorS}
    {f : PFactorS} (h : DataAxis B env ae off P) (hf : f ∈ P) : DataAxis B env ae off [f] :=
  ⟨fun g hg ↦ by rw [List.mem_singleton] at hg; rw [hg]; exact h.quantum f hf, by simp,
    fun g hg ↦ by rw [List.mem_singleton] at hg; rw [hg]; exact h.bounded f hf⟩

/-- Sites and records a block consumes. -/
def Block.anc (ts : Block) : Nat := (ts.map Tmpl.anc).sum
def Block.recs (ts : Block) : Nat := (ts.map Tmpl.recs).sum

variable {gs : GadgetEnv} {genv : PPMGadgetEnv} {ae : ArrEnv} {dim D Bmax Rmax : Nat}
variable {pol : Synthesis.Policy} {eps : Synthesis.Request → ℝ}

/-- **One rotation's own template, then a block.**  If the block after it instantiates,
resolves and is a capsule for `rs`, the rotation's template followed by it is one for `r :: rs`. -/
theorem acc_select_cons (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (r : RotSym)
    (hr : DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) {B : Block} {rs : List RotSym}
    {n mn : Nat}
    (h : ∃ G, Inst genv ae env
        (QParamPPMAST.seqAll (blockList σ (n + (select r).anc) (mn + (select r).recs) B)) G ∧
      ∃ G', rsv pol (G.map measNorm) = some G' ∧
        RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs) :
    ∃ G, Inst genv ae env (QParamPPMAST.seqAll (blockList σ n mn (select r :: B))) G ∧
      ∃ G', rsv pol (G.map measNorm) = some G' ∧
        RotsSound genv ae dim D Bmax Rmax eps cfg env G G' (r :: rs) := by
  obtain ⟨G2, hi2, G2', hv2, h2⟩ := h
  simp only [blockList]
  rcases select_cases r with hp | hs
  · have hi1 := inst_block env ae genv σ [r] n mn (fun x hx ↦ by
      rw [List.mem_singleton] at hx; subst hx; exact hp)
    simp only [List.map_cons, List.map_nil, blockList, QParamPPMAST.seqAll] at hi1
    exact ⟨_, Inst.seqAll_cons hi1 hi2, _,
      by rw [List.map_append, measNorm_groundBlock]
         exact rsv_append pol (rsv_free pol _ (free_groundBlock env ae σ n mn [r])) hv2,
      (rotsSound_exact cfg hL env σ n mn r hp hr).append h2⟩
  · obtain ⟨body, hv1, h1⟩ := rotsSound_synth hcert cfg hL env r hr
    have hi1 : Inst genv ae env
        ((select r).inst (.add σ.anc (.lit n)) (.add σ.recd (.lit mn)))
        [(groundReq env ae r).ast] := by
      rw [hs]; exact ⟨1, inst_synth genv ae 0 env r⟩
    exact ⟨_, Inst.seqAll_cons hi1 hi2, _,
      by rw [List.map_append]; exact rsv_append pol hv1 hv2, h1.append h2⟩

/-- **Rotations' own templates, then a block** (`acc_select_cons`, iterated). -/
theorem acc_selects_append (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) {B : Block}
    {rs : List RotSym} :
    ∀ (xs : List RotSym) (n mn : Nat),
      (∀ x ∈ xs, DataAxis D env ae (cfg.dataOff.eval env ae) x.axis) →
      (∃ G, Inst genv ae env (QParamPPMAST.seqAll (blockList σ (n + Block.anc (xs.map select))
          (mn + Block.recs (xs.map select)) B)) G ∧
        ∃ G', rsv pol (G.map measNorm) = some G' ∧
          RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs) →
      ∃ G, Inst genv ae env (QParamPPMAST.seqAll (blockList σ n mn (xs.map select ++ B))) G ∧
        ∃ G', rsv pol (G.map measNorm) = some G' ∧
          RotsSound genv ae dim D Bmax Rmax eps cfg env G G' (xs ++ rs)
  | [], n, mn, _, h => by simpa [Block.anc, Block.recs] using h
  | x :: xs, n, mn, hax, h => by
      refine acc_select_cons hcert cfg hL env σ x (hax x (by simp)) ?_
      refine acc_selects_append hcert cfg hL env σ xs _ _ (fun y hy ↦ hax y (by simp [hy])) ?_
      simpa [Block.anc, Block.recs, Nat.add_assoc] using h

/-- **The rotations of a run under the window rules and the cat form's rules, threaded.**  Where
the head of the run is a Toffoli window and the window rule is on, its template; else, where it is
a Toffoli on declared-distinct wires and `S-CCZ` is on, one `|CCZ>` template; else, under the cat
form, the quarter and the `X`-coupled quarter for `Q(Z_t) Q(X_t)` (`S-HX`), or the six quarters of
two `CNOT`s for P4's five rotations of them (`S-CXCX`); elsewhere the rotation's own template.
The block instantiates, resolves, and is one capsule for the product of the run's rotations within
the sum of `eps` over its synthesis requests, for every read `read`. -/
theorem mixed_acc_withR (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm) (d : PauliAlgebra.DistinctWires) (hd : DistinctValid d env ae)
    (read : Option GExpr) :
    ∀ (fuel : Nat) (rs : List RotSym) (n mn : Nat), rs.length ≤ fuel →
      (∀ r ∈ rs, DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) →
      ∃ G, Inst genv ae env
          (QParamPPMAST.seqAll (blockList σ n mn (selectRunR ccz tof d read fuel rs))) G ∧
        ∃ G', rsv pol (G.map measNorm) = some G' ∧
          RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs
  | fuel, [], _, _, _, _ =>
      ⟨[], ⟨1, by cases fuel <;> rfl⟩, [], rfl, RotsSound.nil cfg hL env⟩
  | 0, _ :: _, _, _, h, _ => by simp at h
  | fuel + 1, r :: rs, n, mn, hlen, hax => by
      cases hmx : (if tof.window then matchCcx d tof.opens (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, t⟩, rest⟩ := v
        have hmx' : matchCcx d tof.opens (r :: rs) = some ((a, b, t), rest) := by
          cases hw : tof.window
          · simp [hw] at hmx
          · simpa [hw] using hmx
        obtain ⟨e₁, e₂, e₃, e₄, e₅, fneg, hid, hrx, hrl0, d1, d2, d3, d4, d5, hab, hac, hbc⟩ :=
          matchCcx_spec hmx'
        have hrl : rest.length ≤ fuel := by
          simp only [List.length_cons] at hrl0 hlen
          omega
        have hax' : ∀ x ∈ ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest,
            DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := fun x hx ↦ by
          obtain ⟨y, hy, hxy⟩ := hrx x hx
          exact hxy ▸ hax y hy
        have hid' : ∀ ρ, idealRotations dim env ae (cfg.dataOff.eval [] ae) (r :: rs) ρ =
            idealRotations dim env ae (cfg.dataOff.eval [] ae)
              (ccxWindow a b t e₁ e₂ e₃ e₄ e₅ fneg ++ rest) ρ :=
          fun ρ ↦ (hid dim env ae _ ρ).symm
        have ha := (hax' ⟨false, .lit 3, [⟨a, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
          ⟨a, .z, .q⟩ (by simp)
        have hb := (hax' ⟨false, .lit 3, [⟨b, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
          ⟨b, .z, .q⟩ (by simp)
        have hc := (hax' ⟨false, .lit 3, [⟨t, .z, .q⟩]⟩ (by simp [ccxWindow, cczRotsSym])).bounded
          ⟨t, .z, .q⟩ (by simp)
        simp only [wire, PReg.offset] at ha hb hc
        by_cases hpl : tof.tmpl a b t = .ccxTel a b t
        · obtain ⟨G2, hi2, G2', hv2, h2⟩ :=
            mixed_acc_withR hcert cfg hL env σ ccz tof d hd read fuel rest
            (n + 12) (mn + 24) hrl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
          have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
              .ccxTel a b t :: selectRunR ccz tof d read fuel rest := by
            simp only [selectRunR, hmx, hpl]
          rw [e]
          simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
          exact ⟨_, Inst.seqAll_cons ⟨_, inst_ccx genv ae env 0 _ _ a b t⟩ hi2, _,
            by rw [List.map_append, measNorm_ccx]
               exact rsv_append pol (rsv_free pol _ (free_ccx _ _ _ _ _)) hv2,
            ((rotsSound_ccx cfg hL env _ _ a b t ha hb hc (knownDistinct_sound hd a b hab)
              (knownDistinct_sound hd a t hac) (knownDistinct_sound hd b t hbc) e₁ e₂ e₃ e₄ e₅ fneg
              (depthIs_eval d1 env ae) (depthIs_eval d2 env ae) (depthIs_eval d3 env ae)
              (depthIs_eval d4 env ae) (depthIs_eval d5 env ae)).append h2).congr hid'⟩
        · have hT : tof.tmpl a b t = .accxTel a b t := by
            cases tof
            · simp [TofForm.window] at hmx
            · exact absurd rfl hpl
            · rfl
            · rfl
            · exact absurd rfl hpl
            · rfl
          obtain ⟨G2, hi2, G2', hv2, h2⟩ :=
            mixed_acc_withR hcert cfg hL env σ ccz tof d hd read fuel rest
            (n + 9) (mn + 18) hrl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
          have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
              .accxTel a b t :: selectRunR ccz tof d read fuel rest := by
            simp only [selectRunR, hmx, hT]
          rw [e]
          simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
          exact ⟨_, Inst.seqAll_cons ⟨_, inst_accx genv ae env 0 _ _ a b t⟩ hi2, _,
            by rw [List.map_append, measNorm_accx]
               exact rsv_append pol (rsv_free pol _ (free_accx _ _ _ _ _)) hv2,
            ((rotsSound_accx cfg hL env _ _ a b t ha hb hc (knownDistinct_sound hd a b hab)
              (knownDistinct_sound hd a t hac) (knownDistinct_sound hd b t hbc) e₁ e₂ e₃ e₄ e₅ fneg
              (depthIs_eval d1 env ae) (depthIs_eval d2 env ae) (depthIs_eval d3 env ae)
              (depthIs_eval d4 env ae) (depthIs_eval d5 env ae)).append h2).congr hid'⟩
      | none =>
      cases hmc : (if ccz then matchCcz d (r :: rs) else none) with
      | some v =>
        obtain ⟨⟨a, b, c⟩, rest⟩ := v
        have hccz : ccz = true := by
          cases ccz
          · simp at hmc
          · rfl
        subst hccz
        simp only [ite_true] at hmc
        obtain ⟨hrs, hab, hac, hbc⟩ := matchCcz_spec hmc
        have hrl : rest.length ≤ fuel := by
          have := congrArg List.length hrs
          simp [cczRotsSym] at this hlen
          omega
        have hax' : ∀ x ∈ cczRotsSym a b c ++ rest,
            DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := fun x hx ↦ hax x (hrs ▸ hx)
        obtain ⟨G2, hi2, G2', hv2, h2⟩ :=
          mixed_acc_withR hcert cfg hL env σ true tof d hd read fuel rest
          (n + 12) (mn + 24) hrl (fun x hx ↦ hax' x (List.mem_append_right _ hx))
        have ha := (hax' ⟨false, .lit 3, [⟨a, .z, .q⟩]⟩ (by simp [cczRotsSym])).bounded
          ⟨a, .z, .q⟩ (by simp)
        have hb := (hax' ⟨false, .lit 3, [⟨b, .z, .q⟩]⟩ (by simp [cczRotsSym])).bounded
          ⟨b, .z, .q⟩ (by simp)
        have hc := (hax' ⟨false, .lit 3, [⟨c, .z, .q⟩]⟩ (by simp [cczRotsSym])).bounded
          ⟨c, .z, .q⟩ (by simp)
        simp only [wire, PReg.offset] at ha hb hc
        have e : selectRunR true tof d read (fuel + 1) (r :: rs) =
            .cczTel a b c :: selectRunR true tof d read fuel rest := by
          simp only [selectRunR, hmx, ite_true, hmc]
        rw [e, hrs]
        simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
        exact ⟨_, Inst.seqAll_cons ⟨_, inst_ccz genv ae env 0 _ _ a b c⟩ hi2, _,
          by rw [List.map_append, measNorm_ccz]
             exact rsv_append pol (rsv_free pol _ (free_ccz _ _ _ _ _)) hv2,
          (rotsSound_ccz cfg hL env _ _ a b c ha hb hc (knownDistinct_sound hd a b hab)
            (knownDistinct_sound hd a c hac) (knownDistinct_sound hd b c hbc)).append h2⟩
      | none =>
      cases hmh : (if tof.cat then matchH read (r :: rs) else none) with
      | some v =>
        obtain ⟨qz, qx, rest⟩ := v
        have hcat : tof.cat = true := by
          cases hc : tof.cat
          · simp [hc] at hmh
          · rfl
        simp only [hcat, ite_true] at hmh
        obtain ⟨hrs, hsel, hqc, hqe⟩ := matchH_spec hmh
        have hrl : rest.length ≤ fuel := by
          have := congrArg List.length hrs
          simp at this hlen
          omega
        have hax' : ∀ x ∈ qz :: qx :: rest, DataAxis D env ae (cfg.dataOff.eval env ae) x.axis :=
          fun x hx ↦ hax x (hrs ▸ hx)
        obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_withR hcert cfg hL env σ ccz tof d hd read
          fuel rest (n + 1 + 1) (mn + 2 + 2) hrl (fun x hx ↦ hax' x (by simp [hx]))
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            .quarter qz :: .quarterX qx :: selectRunR ccz tof d read fuel rest := by
          simp only [selectRunR, hmx, hmc, hcat, ite_true, hmh]
        rw [e, hrs]
        have hqx : ∃ G, Inst genv ae env (QParamPPMAST.seqAll
              (blockList σ (n + 1) (mn + 2) (.quarterX qx :: selectRunR ccz tof d read fuel rest)))
              G ∧ ∃ G', rsv pol (G.map measNorm) = some G' ∧
                RotsSound genv ae dim D Bmax Rmax eps cfg env G G' (qx :: rest) := by
          simp only [blockList, Tmpl.inst, Tmpl.anc, Tmpl.recs]
          exact ⟨_, Inst.seqAll_cons ⟨_, inst_quarterX genv ae env 0 _ _ qx⟩ hi2, _,
            by rw [List.map_append, measNorm_quarterX]
               exact rsv_append pol (rsv_free pol _ (free_quarterX _ _ _ _)) hv2,
            (rotsSound_quarterX cfg hL env _ _ qx hqc hqe (hax' qx (by simp))).append h2⟩
        rw [← hsel]
        exact acc_select_cons hcert cfg hL env σ qz (hax' qz (by simp))
          (by rw [hsel]; simpa only [Tmpl.anc, Tmpl.recs] using hqx)
      | none =>
      cases hmp : (if tof.cat then matchCxPair (r :: rs) else none) with
      | some v =>
        obtain ⟨six, rest⟩ := v
        have hcat : tof.cat = true := by
          cases hc : tof.cat
          · simp [hc] at hmp
          · rfl
        simp only [hcat, ite_true] at hmp hmh
        obtain ⟨c, t, u, z, hsix, hrs, hz, hzd⟩ := matchCxPair_spec hmp
        have hrl : rest.length ≤ fuel := by
          have := congrArg List.length hrs
          simp at this hlen
          omega
        have hax' : ∀ x ∈ [⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩, z,
            ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩, ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩,
            ⟨true, .lit 2, [⟨u, .x, .q⟩]⟩] ++ rest,
            DataAxis D env ae (cfg.dataOff.eval env ae) (RotSym.axis x) :=
          fun x hx ↦ hax x (hrs ▸ hx)
        have hA := hax' ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩ (by simp)
        have hB := hax' ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩ (by simp)
        have hsixax : ∀ x ∈ six, DataAxis D env ae (cfg.dataOff.eval env ae) x.axis := by
          rw [hsix]
          intro x hx
          simp only [cxRotsSym, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hA
          · exact dataAxis_single hA (by simp)
          · exact dataAxis_single hA (by simp)
          · exact hB
          · exact dataAxis_single hB (by simp)
          · exact dataAxis_single hB (by simp)
        obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_withR hcert cfg hL env σ ccz tof d hd read
          fuel rest (n + Block.anc (six.map select)) (mn + Block.recs (six.map select)) hrl
          (fun x hx ↦ hax' x (by simp [hx]))
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            six.map select ++ selectRunR ccz tof d read fuel rest := by
          simp only [selectRunR, hmx, hmc, hcat, ite_true, hmh, hmp]
        rw [e]
        obtain ⟨G, hi, G', hv, hsound⟩ :=
          acc_selects_append hcert cfg hL env σ six n mn hsixax ⟨G2, hi2, G2', hv2, h2⟩
        refine ⟨G, hi, G', hv, hsound.congr (fun ρ ↦ ?_)⟩
        -- the six quarters and P4's five rotations have one product
        have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
        have hneA := hA.distinct
        have hneB := hB.distinct
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, wire, PReg.offset]
          at hneA hneB
        have hc' := hA.bounded ⟨c, .z, .q⟩ (by simp)
        have ht' := hA.bounded ⟨t, .x, .q⟩ (by simp)
        have hu' := hB.bounded ⟨u, .x, .q⟩ (by simp)
        simp only [wire, PReg.offset] at hc' ht' hu'
        have hDd : D ≤ dim := by
          have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
        rw [hrs, hsix, idealRotations_append, idealRotations_append,
          ideal_cxPair c t u z hz (depthIs_eval hzd env ae) (by omega) (by omega) (by omega)
            (by omega) (by omega)]
      | none =>
        obtain ⟨G2, hi2, G2', hv2, h2⟩ := mixed_acc_withR hcert cfg hL env σ ccz tof d hd read
          fuel rs (n + (select r).anc) (mn + (select r).recs) (by simp at hlen; omega)
          (fun x hx ↦ hax x (by simp [hx]))
        have e : selectRunR ccz tof d read (fuel + 1) (r :: rs) =
            select r :: selectRunR ccz tof d read fuel rs := by
          simp only [selectRunR, hmx, hmc, hmh, hmp]
        rw [e]
        exact acc_select_cons hcert cfg hL env σ r (hax r (by simp)) ⟨G2, hi2, G2', hv2, h2⟩

/-- `mixed_acc_withR` for a run with no read. -/
theorem mixed_acc_with (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm)
    (d : PauliAlgebra.DistinctWires) (hd : DistinctValid d env ae) :
    ∀ (fuel : Nat) (rs : List RotSym) (n mn : Nat), rs.length ≤ fuel →
      (∀ r ∈ rs, DataAxis D env ae (cfg.dataOff.eval env ae) r.axis) →
      ∃ G, Inst genv ae env
          (QParamPPMAST.seqAll (blockList σ n mn (selectRunF ccz tof d fuel rs))) G ∧
        ∃ G', rsv pol (G.map measNorm) = some G' ∧
          RotsSound genv ae dim D Bmax Rmax eps cfg env G G' rs :=
  mixed_acc_withR hcert cfg hL env σ ccz tof d hd none

/-- **A run at a parameter point, from any list of its rotations with their product.**  If `ms`
has the product of a checked source run's rotations and its axes on the data, the block P5 lays
for `ms`, with or without `S-CCZ`, the Toffoli window rule and the cat form's rules, resolved by a
certified policy, is sound against the source run within the sum of `eps` over its synthesis
requests. -/
theorem mixed_sound_core (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm) (read : Option GExpr) (n mn : Nat)
    (c : Circ) (ms : List RotSym) (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true)
    (hax : ∀ r ∈ ms, DataAxis D env ae (cfg.dataOff.eval env ae) r.axis)
    (hid : check dim env ae (cfg.dataOff.eval env ae) c = true → ∀ ρ,
      idealRotations dim env ae (cfg.dataOff.eval env ae) ms ρ =
        idealRotations dim env ae (cfg.dataOff.eval env ae)
        (RunCertificateProducer.rotations c) ρ) :
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn
        (selectRunR ccz tof (RunCertificateProducer.distinct c) read ms.length ms))) := by
  have hoff : cfg.dataOff.eval env ae = cfg.dataOff.eval [] ae := hL.closed.data env
  have hd := CheckedRunCompilation.admitted_distinct
    (RunCertificateProducer.checked D env ae _ c hcheck)
  obtain ⟨G, hi, G', hv, hrun⟩ := mixed_acc_withR hcert cfg hL env σ ccz tof _ hd read _ ms n mn
    le_rfl (fun r hr ↦ hax r hr)
  obtain ⟨outs, bb', am', st', hs, hc, hb, hr, ha0, hg⟩ := hrun st bb am hst
  refine ⟨G, hi, G', hv, outs, bb', am', st', hs, hc, hb, hr, ha0, fun hB hR ↦ ?_⟩
  obtain ⟨Cp, ε, hε, ha, hcap⟩ := hg hB hR
  have hDd : D ≤ dim := by
    have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
  have hdim := CheckedRunFreshness.check_mono hDd hcheck
  have hadmit := RunCertificateProducer.checked dim env ae _ c hdim
  obtain ⟨Cs, hCs⟩ := hadmit.produce_named
  refine ⟨Cp, Cs, ε, hε,
    ⟨run_gat gs ae dim env _ c Cs hdim
      (hadmit.execution gs (FormalRV.QParam.depth c) le_rfl Cs hCs.source_denote), ha,
      hcap.ideal_congr (fun ρ ↦ ?_)⟩⟩
  rw [← hCs.ideal_eq ρ, ← hid hdim ρ, hoff]

/-- **A run at a parameter point, under the window rule.**  A checked source run, compiled
with or without `S-CCZ` and `S-CCX` and resolved by a certified policy, is sound against the source
run within the sum of `eps` over its synthesis requests. -/
theorem mixed_sound_with (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm)
    (n mn : Nat)
    (c : Circ) (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true) :
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn
        (selectRun ccz tof (RunCertificateProducer.distinct c) (merged c)))) :=
  mixed_sound_core hcert cfg hL env σ ccz tof none n mn c (merged c) st bb am hst hcheck
    (ScopedCheckedRunIntervals.merged_axes D env ae _ c hcheck)
    (fun hdim ρ ↦ by
      obtain ⟨hgood, hcomm⟩ := CheckedRunCompilation.merge_inputs dim env ae _ c hdim
      exact FlushCertificate.ideal_merge dim env ae _ _ _ _ hgood hcomm ρ)

/-- **A run at a parameter point, with P4 by Toffoli form and any read.**  A checked source run,
merged by `mergeRunW tof` (`mergedW`) and selected with or without `S-CCZ`, the Toffoli window rule
and the cat form's rules, resolved by a certified policy, is sound against the source run within
the sum of `eps` over its synthesis requests. -/
theorem mixed_sound_cat (hcert : SynthCert genv ae dim D Bmax Rmax pol eps) (cfg : Placement)
    (hL : GLayout cfg ae dim D Bmax Rmax) (env : VarEnv) (σ : Cursor) (ccz : Bool)
    (tof : TofForm) (read : Option GExpr) (n mn : Nat)
    (c : Circ) (st : ACursor) (bb : Nat) (am : AMap) (hst : ClosedE ae st.base)
    (hcheck : check D env ae (cfg.dataOff.eval env ae) c = true) :
    Sound gs genv ae dim D Bmax Rmax pol eps cfg env st bb am c
      (QParamPPMAST.seqAll (blockList σ n mn
        (selectRunR ccz tof (RunCertificateProducer.distinct c) read (mergedW tof c).length
          (mergedW tof c)))) :=
  mixed_sound_core hcert cfg hL env σ ccz tof read n mn c (mergedW tof c) st bb am hst hcheck
    (mergedW_axes tof c hcheck) (fun hdim ρ ↦ mergedW_ideal tof c hdim ρ)

#verify_clean mixed_acc_withR
#verify_clean mixed_acc_with
#verify_clean mixed_sound_with
#verify_clean mixed_sound_cat

end FormalRV.Descent.Passes
