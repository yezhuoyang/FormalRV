import FormalRV.Audit.IonQ.Semantic.Compilation.Run.ZeroPSwap
import FormalRV.Audit.IonQ.Semantic.Compilation.Run.GcdFlags

/-!
# The chain of ANDs of the phase repair, on words

The phase repair of a point addition (`iqAffineAdd`'s loop) walks a counter `s` over
`0, …, 2^L − 1` with a unary iteration: `L` ancillas, level `l` on wire `ancB + l`, hold the AND
of the control `ctl` and, for each level `l' ≤ l`, address bit `aTop − l'` unlike bit `L − 1 − l'`
of `s`.  So the last level is set exactly when the control is set and the `L` address bits read
`2^L − 1 − s`.  `iqPfStep(L, s, …)` moves the chain from `s − 1` to `s` (from no chain when
`s = 0`): it releases the levels whose counter bit falls to `0`, deepest first, flips the level
whose bit rises, and recomputes the levels below it.  `iqPfFinish` releases every level after
the last value.

* `bit_pred_low`, `bit_pred_mid`, `bit_pred_high`: the bits of `s − 1` and of `s` below, at and
  above the lowest set bit of `s`;
* `pfCnt`, `pfT`: the levels `iqPfStep` releases, `pfT s L` of them, the trailing zeros of `s`;
  `modZero_iff`: each test `s % 2^b = 0` of the gadget is `b ≤ pfT s L`;
* `pfPre`: the chain's prefix; `pfPre_pred`: above the lowest set bit the chains of `s − 1` and
  `s` agree;
* `pfRel_run`: one level released, `CX` from its parent and the release of an AND;
* `PfLay`: the registers; the words of the loops, `pfRelW` (levels released), `pfFlipW` (the
  level of the lowest set bit flipped), `pfCompW` (levels computed); `pfLoop1_run`,
  `pfLoop2_word`, `pfLoop3_word`, `pfLoopA_word`, `pfLoopF_run`: the gadgets' loops;
* `pfStep_run`: `iqPfStep` from the levels `pfBefore` to the chain of `s`, `pfT s L` releases
  into the records from `cb`; `pfFinish_run`: `iqPfFinish`, every level released into `L`
  records, the ancillas clear.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.IonQ.Compilation.Run

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.Descent.Passes.GroundExec
open FormalRV.QParamSpec.Hoare (Word)
open FormalRV.Audit.IonQ.Semantic.Bindings (iqGadgets)
open FormalRV.Audit.Shared.MeasAdder

variable (ae : ArrEnv) (dim : Nat) (tape : Nat → Bool)

local macro "ev" : tactic =>
  `(tactic| first | (simp [nexpr_eval]; done) | (simp [nexpr_eval]; omega))

/-! ## The counter -/

/-- Below the lowest set bit of `s`, bit `b` is set in `s − 1` and clear in `s`. -/
theorem bit_pred_low {s b : Nat} (hs : 1 ≤ s) (h : s % 2 ^ (b + 1) = 0) :
    (s - 1).testBit b = true ∧ s.testBit b = false := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hs
    · exact hq
  have hP : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h2 : 2 ^ (b + 1) * q = 2 ^ b * (2 * q) := by rw [pow_succ]; ring
  have hm : 2 ^ b * (2 * q - 1) + 2 ^ b = 2 ^ b * (2 * q) := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have e1 : 2 ^ (b + 1) * q - 1 = 2 ^ b * (2 * q - 1) + (2 ^ b - 1) := by omega
  have e2 : 2 ^ (b + 1) * q = 2 ^ b * (2 * q) + 0 := by rw [h2, Nat.add_zero]
  constructor
  · rw [e1, Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
      Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    omega
  · rw [e2, Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos b), ite_eq_right (Nat.lt_irrefl _),
      Nat.sub_self, Nat.testBit_zero]
    simp

/-- At the lowest set bit of `s`, bit `b` is set in `s` and clear in `s − 1`. -/
theorem bit_pred_mid {s b : Nat} (hs : 1 ≤ s) (h0 : s % 2 ^ b = 0) (h1 : s % 2 ^ (b + 1) ≠ 0) :
    s.testBit b = true ∧ (s - 1).testBit b = false := by
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
  have hc : c % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one c with he | ho
    · exfalso
      apply h1
      obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero he
      rw [show 2 ^ b * (2 * e) = 2 ^ (b + 1) * e by rw [pow_succ]; ring]
      exact Nat.mul_mod_right _ _
    · exact ho
  have hc1 : 1 ≤ c := by omega
  have hP : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hm : 2 ^ b * (c - 1) + 2 ^ b = 2 ^ b * c := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have e1 : 2 ^ b * c - 1 = 2 ^ b * (c - 1) + (2 ^ b - 1) := by omega
  constructor
  · rw [show 2 ^ b * c = 2 ^ b * c + 0 from rfl,
      Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos b), ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
      Nat.testBit_zero]
    simp [hc]
  · rw [e1, Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_right (Nat.lt_irrefl _), Nat.sub_self,
      Nat.testBit_zero]
    simp only [decide_eq_false_iff_not]
    omega

/-- Above the lowest set bit of `s`, bit `b` is the same in `s − 1` and in `s`. -/
theorem bit_pred_high {s b : Nat} (h : s % 2 ^ b ≠ 0) : (s - 1).testBit b = s.testBit b := by
  have hd := Nat.div_add_mod s (2 ^ b)
  have hr := Nat.mod_lt s (Nat.two_pow_pos b)
  have e1 : s - 1 = 2 ^ b * (s / 2 ^ b) + (s % 2 ^ b - 1) := by omega
  conv_rhs => rw [← hd]
  rw [e1, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ hr,
    ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _)]

/-- Level `i` is released by `iqPfStep` at the counter `s` when the low `i + 1` bits of `s` are
clear, for `s ≠ 0`. -/
def pfCnt (s i : Nat) : Nat := if s ≠ 0 ∧ s % 2 ^ (i + 1) = 0 then 1 else 0

/-- The releases of `iqPfStep` at the counter `s` among `L` levels. -/
def pfT (s L : Nat) : Nat := relSum (pfCnt s) L

theorem pfCnt_le (s i : Nat) : pfCnt s i ≤ 1 := by
  unfold pfCnt
  split_ifs <;> omega

theorem pfCnt_iff {s i : Nat} (hs : 1 ≤ s) : pfCnt s i = 1 ↔ s % 2 ^ (i + 1) = 0 := by
  unfold pfCnt
  constructor
  · intro h
    split_ifs at h with hc
    exact hc.2
  · intro h
    rw [ite_eq_left ⟨by omega, h⟩]

/-- A released level makes every level below it released. -/
theorem pfCnt_down {s i j : Nat} (h : pfCnt s i = 1) (hj : j ≤ i) : pfCnt s j = 1 := by
  unfold pfCnt at h ⊢
  split_ifs at h with hc
  · rw [ite_eq_left ⟨hc.1, Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (by omega)).trans
      (Nat.dvd_of_mod_eq_zero hc.2))⟩]

theorem relSum_le_pfCnt (s : Nat) : ∀ k, relSum (pfCnt s) k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
      rw [relSum]
      have := relSum_le_pfCnt s k
      have := pfCnt_le s k
      omega

theorem relSum_pfCnt_full {s : Nat} : ∀ k, pfCnt s k = 1 → relSum (pfCnt s) k = k
  | 0, _ => rfl
  | k + 1, h => by
      rw [relSum, relSum_pfCnt_full k (pfCnt_down h (Nat.le_succ k)), pfCnt_down h (Nat.le_succ k)]

theorem relSum_pfCnt_stop {s k : Nat} (h : pfCnt s k = 0) :
    ∀ m, k ≤ m → relSum (pfCnt s) m = relSum (pfCnt s) k
  | m, hm => by
      induction m with
      | zero =>
          obtain rfl : k = 0 := by omega
          rfl
      | succ m ih =>
          rcases Nat.lt_or_ge m k with hk | hk
          · obtain rfl : k = m + 1 := by omega
            rfl
          · rw [relSum, ih hk]
            have : pfCnt s m = 0 := by
              have := pfCnt_le s m
              by_contra hne
              have h1 : pfCnt s m = 1 := by omega
              have := pfCnt_down h1 hk
              omega
            omega

/-- Level `i < L` is released exactly when `i < pfT s L`. -/
theorem lt_pfT_iff {s L i : Nat} (hi : i < L) : i < pfT s L ↔ pfCnt s i = 1 := by
  unfold pfT
  constructor
  · intro h
    by_contra hne
    have h0 : pfCnt s i = 0 := by have := pfCnt_le s i; omega
    rw [relSum_pfCnt_stop h0 L (by omega)] at h
    have := relSum_le_pfCnt s i
    omega
  · intro h
    have h1 : relSum (pfCnt s) (i + 1) = i + 1 := by rw [relSum, relSum_pfCnt_full i h, h]
    have := relSum_mono (pfCnt s) (show i + 1 ≤ L by omega)
    omega

/-- **The tests of `iqPfStep`**: for `s ≠ 0` and `b ≤ L`, the low `b` bits of `s` are clear
exactly when `b ≤ pfT s L`. -/
theorem modZero_iff {s L b : Nat} (hs : 1 ≤ s) (hb : b ≤ L) : s % 2 ^ b = 0 ↔ b ≤ pfT s L := by
  rcases b with _ | b
  · simp [Nat.mod_one]
  · rw [show b + 1 ≤ pfT s L ↔ b < pfT s L from Iff.rfl, lt_pfT_iff (by omega)]
    unfold pfCnt
    constructor
    · intro h
      rw [ite_eq_left ⟨by omega, h⟩]
    · intro h
      split_ifs at h with hc
      exact hc.2

/-- At a counter below `2^L`, fewer than `L` levels are released. -/
theorem pfT_lt {s L : Nat} (hs : 1 ≤ s) (hL : s < 2 ^ L) : pfT s L < L := by
  by_contra h
  have := (modZero_iff (L := L) (b := L) hs (Nat.le_refl L)).mpr (by omega)
  rw [Nat.mod_eq_of_lt hL] at this
  omega

/-- The bits of `s − 1` and of `s` against the trailing zeros `t = pfT s L`. -/
theorem bit_below {s L b : Nat} (hs : 1 ≤ s) (hb : b < pfT s L) (hbL : b < L) :
    (s - 1).testBit b = true ∧ s.testBit b = false :=
  bit_pred_low hs ((modZero_iff hs (by omega)).mpr hb)

theorem bit_at {s L : Nat} (hs : 1 ≤ s) (hL : s < 2 ^ L) :
    s.testBit (pfT s L) = true ∧ (s - 1).testBit (pfT s L) = false := by
  have ht := pfT_lt hs hL
  exact bit_pred_mid hs ((modZero_iff (L := L) hs (by omega)).mpr (Nat.le_refl _))
    (fun h ↦ by have := (modZero_iff (L := L) hs (by omega)).mp h; omega)

theorem bit_above {s L b : Nat} (hs : 1 ≤ s) (hb : pfT s L < b) (hbL : b ≤ L) :
    (s - 1).testBit b = s.testBit b :=
  bit_pred_high (fun h ↦ by have := (modZero_iff hs hbL).mp h; omega)

/-! ## The chain -/

/-- **The chain's prefix at the counter `s`**: `pfPre … (l + 1)` is level `l`'s value, the
control and, for each level `l' ≤ l`, address bit `aTop − l'` unlike bit `L − 1 − l'` of `s`;
`pfPre … 0` is the control. -/
def pfPre (f : Word) (aTop ctl L s : Nat) : Nat → Bool
  | 0 => f ctl
  | l + 1 => pfPre f aTop ctl L s l && xor (f (aTop - l)) (s.testBit (L - 1 - l))

/-- The prefix reads the control and the address bits alone. -/
theorem pfPre_congr {f g : Word} {aTop ctl L s : Nat} (hc : g ctl = f ctl) :
    ∀ l, (∀ l' < l, g (aTop - l') = f (aTop - l')) → pfPre g aTop ctl L s l = pfPre f aTop ctl L s l
  | 0, _ => hc
  | l + 1, h => by
      rw [pfPre, pfPre, pfPre_congr hc l (fun l' hl' ↦ h l' (by omega)), h l (by omega)]

/-- Above the lowest set bit of `s` the chains of `s − 1` and of `s` agree. -/
theorem pfPre_pred {f : Word} {aTop ctl L s : Nat} (hs : 1 ≤ s) :
    ∀ l, l + pfT s L + 1 ≤ L → pfPre f aTop ctl L (s - 1) l = pfPre f aTop ctl L s l
  | 0, _ => rfl
  | l + 1, h => by
      rw [pfPre, pfPre, pfPre_pred hs l (by omega), bit_above (L := L) hs (by omega) (by omega)]

/-! ## One level released -/

/-- **One level released**: `CX` from the parent `par` into the level's wire `anc`, which then
holds the AND of the parent and the address bit `adr`, and the release of the AND into the
record `r`. -/
theorem pfRel_run (d : Nat) (env : VarEnv) (a t : GExpr) (args : List GExpr) (x : GExpr)
    {par adr anc r : Nat} (ha : a.eval env ae = par) (ht : t.eval env ae = anc)
    (hargs : args.map (fun e ↦ e.eval env ae) = [r])
    (hx : ∀ z, x.eval ((idxVar, z) :: env) ae = pick3 par adr anc z) (wp : par < dim)
    (wa : adr < dim) (wn : anc < dim) (wr : r < dim) (hpa : par ≠ adr) (hpn : par ≠ anc)
    (han : adr ≠ anc) (hpr : par ≠ r) (har : adr ≠ r) (hnr : anc ≠ r) (s : WState)
    (hs : s.pend = none) (hrec : s.word r = false)
    (hv : xor (s.word anc) (s.word par) = (s.word par && s.word adr)) :
    Rel tape (exec iqGadgets ae dim true tape (d + 3)
        (.seq (.CX a t) (.call "iqAndRelease" args (.gen x))) env (fun w ↦ w) s) s 1
      (update (update s.word anc false) r (tape s.pos)) := by
  rw [exec_seq]
  refine Rel.after_word tape (exec_CX iqGadgets ae dim true tape (d + 2) env (fun w ↦ w) hs a t
    (by rw [ha]; exact wp) (by rw [ht]; exact wn) (by rw [ha, ht]; exact hpn)) ?_
  rw [ha, ht]
  refine Rel.word tape (andRel_run ae dim tape (d + 1) env args x r par adr anc hargs hx wp wa wn
    wr hpa hpn han hpr har hnr _ hs ?_ ?_) ?_
  · show update s.word anc _ r = false
    rw [update_neq _ _ _ _ (Ne.symm hnr)]
    exact hrec
  · show update s.word anc (xor (s.word anc) (s.word par)) anc =
      (update s.word anc (xor (s.word anc) (s.word par)) par &&
        update s.word anc (xor (s.word anc) (s.word par)) adr)
    rw [update_eq, update_neq _ _ _ _ hpn, update_neq _ _ _ _ han, hv]
  · show update (update (update s.word anc _) anc false) r _ = _
    congr 1
    funext w
    by_cases hw : w = anc
    · subst hw
      rw [update_eq, update_eq]
    · rw [update_neq _ _ _ _ hw, update_neq _ _ _ _ hw, update_neq _ _ _ _ hw]

/-! ## The words of the steps -/

/-- Level `l`'s value in the chain of the counter `s`. -/
def pfLv (f : Word) (aTop ctl L s : Nat) : Nat → Bool := fun l ↦ pfPre f aTop ctl L s (l + 1)

/-- The levels before `iqPfStep` at the counter `s`: none for `s = 0`, the chain of `s − 1`
otherwise. -/
def pfBefore (f : Word) (aTop ctl L s : Nat) : Nat → Bool :=
  if s = 0 then fun _ ↦ false else pfLv f aTop ctl L (s - 1)

/-- **The registers of the phase repair**: the `L` address bits `[aTop + 1 − L, aTop]`, the `L`
ancillas from `ancB`, the control and `L` records from `cb`, pairwise disjoint. -/
structure PfLay (dim L aTop ancB ctl cb : Nat) : Prop where
  hL : 1 ≤ L
  hA : L ≤ aTop
  aLt : aTop < dim
  nLt : ancB + L ≤ dim
  cLt : ctl < dim
  rLt : cb + L ≤ dim
  an : aTop < ancB ∨ ancB + L + L ≤ aTop + 1
  cn : ctl < ancB ∨ ancB + L ≤ ctl
  ca : ctl + L < aTop + 1 ∨ aTop < ctl
  ra : cb + L + L ≤ aTop + 1 ∨ aTop < cb
  rn : cb + L ≤ ancB ∨ ancB + L ≤ cb
  rc : ctl < cb ∨ cb + L ≤ ctl

/-- The word while levels are released: the records `[cb, cb + r)` hold the outcomes from `p`,
the levels `l` with `L ≤ l + r` are clear, the others hold the chain of `u`. -/
def pfRelW (f : Word) (aTop ctl L ancB cb u p r : Nat) : Word :=
  seg cb r (relOut tape p)
    (seg ancB L (fun l ↦ if L ≤ l + r then false else pfLv f aTop ctl L u l) f)

/-- The word while the level of the lowest set bit `L − 1 − tt` of `s` is flipped, up to the
level `m`. -/
def pfFlipW (f : Word) (aTop ctl L ancB cb s tt m r : Nat) (R : Nat → Bool) : Word :=
  seg cb r R (seg ancB L (fun l ↦ if L ≤ l + tt then false
    else if l + tt + 1 = L ∧ l < m then pfLv f aTop ctl L s l
    else pfLv f aTop ctl L (s - 1) l) f)

/-- The word while the levels `l` with `L ≤ l + tt` are computed, up to the level `m`. -/
def pfCompW (f : Word) (aTop ctl L ancB cb u tt m r : Nat) (R : Nat → Bool) : Word :=
  seg cb r R (seg ancB L (fun l ↦ if L ≤ l + tt ∧ m ≤ l then false
    else pfLv f aTop ctl L u l) f)

theorem pfw_lvl {cb r ancB L l : Nat} {R A : Nat → Bool} {f : Word} (hl : l < L)
    (hd : cb + r ≤ ancB ∨ ancB + L ≤ cb) : seg cb r R (seg ancB L A f) (ancB + l) = A l := by
  rw [seg_out (by omega), seg_at hl]

theorem pfw_off {cb r ancB L w : Nat} {R A : Nat → Bool} {f : Word} (h1 : w < cb ∨ cb + r ≤ w)
    (h2 : w < ancB ∨ ancB + L ≤ w) : seg cb r R (seg ancB L A f) w = f w := by
  rw [seg_out h1, seg_out h2]

theorem st_setWord_self {s' : WState} {g : Word} (h : s'.word = g) :
    WRun.st s' = .st (s'.setWord g) := by
  subst h
  rfl

/-! ## Releasing levels -/

/-- **One level released in a loop**: level `L − 1 − k` of the chain of `u`, whose counter bit
`k` is set, is released into record `cb + k`. -/
theorem pfRelLevel_run (d : Nat) (E : VarEnv) (a t : GExpr) (args : List GExpr) (x : GExpr)
    {L aTop ancB ctl cb u k p : Nat} {f : Word} (lay : PfLay dim L aTop ancB ctl cb)
    (hk : k < L) (hu : u.testBit k = true)
    (ha : a.eval E ae = if k + 2 < L + 1 then ancB + L - k - 2 else ctl)
    (ht : t.eval E ae = ancB + L - k - 1)
    (hargs : args.map (fun e ↦ e.eval E ae) = [cb + k])
    (hx : ∀ z, x.eval ((idxVar, z) :: E) ae =
      pick3 (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) (aTop + 1 - (L - k))
        (ancB + L - k - 1) z)
    (hrec : ∀ i < L, f (cb + i) = false) (st : WState) (hst : st.pend = none)
    (hw : st.word = pfRelW tape f aTop ctl L ancB cb u p k) (hp : st.pos = p + 2 * k) :
    Rel tape (exec iqGadgets ae dim true tape (d + 3)
        (.seq (.CX a t) (.call "iqAndRelease" args (.gen x))) E (fun w ↦ w) st) st 1
      (pfRelW tape f aTop ctl L ancB cb u p (k + 1)) := by
  have la := lay.hA
  have lA := lay.aLt
  have ln := lay.nLt
  have lc := lay.cLt
  have lr := lay.rLt
  have lrn := lay.rn
  have hanc : ancB + L - k - 1 = ancB + (L - 1 - k) := by omega
  have hadr : aTop + 1 - (L - k) = aTop - (L - 1 - k) := by omega
  have hl : L - 1 - k < L := by omega
  -- the level, the address bit, the record
  have wn : st.word (ancB + L - k - 1) =
      (pfPre f aTop ctl L u (L - 1 - k) && !f (aTop - (L - 1 - k))) := by
    rw [hw, hanc, pfRelW, pfw_lvl hl (by omega), ite_eq_right (by omega), pfLv, pfPre,
      show L - 1 - (L - 1 - k) = k by omega, hu]
    cases f (aTop - (L - 1 - k)) <;> simp
  have wa : st.word (aTop + 1 - (L - k)) = f (aTop - (L - 1 - k)) := by
    rw [hw, hadr, pfRelW]
    exact pfw_off (by have := lay.ra; omega) (by have := lay.an; omega)
  have wr : st.word (cb + k) = false := by
    rw [hw, pfRelW, seg_out (by omega), seg_out (by omega)]
    exact hrec k hk
  have wp : st.word (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) =
      pfPre f aTop ctl L u (L - 1 - k) := by
    by_cases hc : k + 2 < L + 1
    · rw [ite_eq_left hc, hw, show ancB + L - k - 2 = ancB + (L - 1 - k - 1) by omega, pfRelW,
        pfw_lvl (by omega) (by omega), ite_eq_right (by omega), pfLv,
        show L - 1 - k - 1 + 1 = L - 1 - k by omega]
    · rw [ite_eq_right hc, show L - 1 - k = 0 by omega, hw, pfRelW]
      exact pfw_off (by have := lay.rc; omega) (by have := lay.cn; omega)
  have hpar : (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) < dim ∧
      (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) ≠ aTop + 1 - (L - k) ∧
      (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) ≠ ancB + L - k - 1 ∧
      (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) ≠ cb + k := by
    have := lay.an
    have := lay.cn
    have := lay.ca
    have := lay.rc
    split_ifs <;> omega
  refine Rel.cast tape (pfRel_run ae dim tape d E a t args x ha ht hargs hx hpar.1
    (by omega) (by omega) (by omega) hpar.2.1 hpar.2.2.1 (by have := lay.an; omega)
    hpar.2.2.2 (by have := lay.ra; omega) (by omega) st hst wr ?_) rfl ?_
  · rw [wn, wp, wa]
    cases pfPre f aTop ctl L u (L - 1 - k) <;> cases f (aTop - (L - 1 - k)) <;> rfl
  · rw [hw, hp, pfRelW, pfRelW, upd_seg_out (by omega), hanc, seg_update_at hl]
    rw [show tape (p + 2 * k) = relOut tape p k from rfl, seg_grow_up]
    congr 1
    apply seg_congr
    intro i hi
    by_cases h1 : i = L - 1 - k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : L ≤ i + k
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- **The releases of `iqPfStep`**: from the chain of `s − 1`, the levels whose counter bits
fall, `pfT s L` of them, deepest first. -/
theorem pfLoop1_run (d : Nat) (E : VarEnv) (v : String) (lo top : GExpr) (q : GPred)
    (a t : GExpr) (args : List GExpr) (x : GExpr) {L aTop ancB ctl cb s : Nat} {f : Word}
    (lay : PfLay dim L aTop ancB ctl cb) (hs1 : 1 ≤ s) (hlo : lo.eval E ae = 0)
    (htop : top.eval E ae = 0 + L)
    (hq : ∀ k, q.eval ((v, 0 + k) :: E) ae = true ↔ s % 2 ^ (k + 1) = 0)
    (ha : ∀ k, a.eval ((v, 0 + k) :: E) ae = if k + 2 < L + 1 then ancB + L - k - 2 else ctl)
    (ht : ∀ k, t.eval ((v, 0 + k) :: E) ae = ancB + L - k - 1)
    (hargs : ∀ k, args.map (fun e ↦ e.eval ((v, 0 + k) :: E) ae) = [cb + k])
    (hx : ∀ k z, x.eval ((idxVar, z) :: (v, 0 + k) :: E) ae =
      pick3 (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) (aTop + 1 - (L - k))
        (ancB + L - k - 1) z)
    (hrec : ∀ i < L, f (cb + i) = false) (st : WState) (hst : st.pend = none)
    (hw : st.word = seg ancB L (pfLv f aTop ctl L (s - 1)) f) :
    Rel tape (exec iqGadgets ae dim true tape (d + 3)
        (.forRange v lo top (.ite q (.seq (.CX a t) (.call "iqAndRelease" args (.gen x))) .skip))
        E (fun w ↦ w) st) st (pfT s L)
      (pfRelW tape f aTop ctl L ancB cb (s - 1) st.pos (pfT s L)) := by
  refine Rel.forRange tape iqGadgets ae dim true (d + 2) E (fun w ↦ w) v lo top _ L 0 hlo htop
    (pfCnt s) (fun k ↦ pfRelW tape f aTop ctl L ancB cb (s - 1) st.pos (relSum (pfCnt s) k))
    st.pos (fun k hk t' ht' hwt hpt ↦ ?_) st hst ?_ rfl
  · beta_reduce at hwt
    rw [exec_ite]
    by_cases hc : pfCnt s k = 1
    · rw [ite_eq_left ((hq k).mpr ((pfCnt_iff hs1).mp hc))]
      have hr : relSum (pfCnt s) k = k := relSum_pfCnt_full k hc
      rw [hr] at hwt
      rw [chainPos_eq, hr] at hpt
      refine Rel.cast tape (pfRelLevel_run ae dim tape d _ a t args x lay hk
        (bit_below hs1 ((lt_pfT_iff hk).mpr hc) hk).1 (ha k) (ht k) (hargs k) (hx k) hrec t' ht'
        hwt hpt) hc.symm ?_
      show _ = pfRelW tape f aTop ctl L ancB cb (s - 1) st.pos (relSum (pfCnt s) k + pfCnt s k)
      rw [hr, hc]
    · have h0 : pfCnt s k = 0 := by have := pfCnt_le s k; omega
      rw [ite_eq_right (fun h ↦ hc ((pfCnt_iff hs1).mpr ((hq k).mp h))), exec_skip]
      refine Rel.cast tape (Rel.skip tape ht' ?_) h0.symm rfl
      rw [hwt]
      show pfRelW tape f aTop ctl L ancB cb (s - 1) st.pos (relSum (pfCnt s) k + pfCnt s k) = _
      rw [h0, Nat.add_zero]
  · rw [hw]
    show _ = pfRelW tape f aTop ctl L ancB cb (s - 1) st.pos 0
    unfold pfRelW
    rw [seg_zero]
    apply seg_congr
    intro i hi
    rw [ite_eq_right (by omega)]

/-- **The releases of `iqPfFinish`**: from the chain of `2^L − 1`, every level, deepest
first. -/
theorem pfLoopF_run (d : Nat) (E : VarEnv) (v : String) (lo top : GExpr) (a t : GExpr)
    (args : List GExpr) (x : GExpr) {L aTop ancB ctl cb : Nat} {f : Word}
    (lay : PfLay dim L aTop ancB ctl cb) (hlo : lo.eval E ae = 0) (htop : top.eval E ae = 0 + L)
    (ha : ∀ k, a.eval ((v, 0 + k) :: E) ae = if k + 2 < L + 1 then ancB + L - k - 2 else ctl)
    (ht : ∀ k, t.eval ((v, 0 + k) :: E) ae = ancB + L - k - 1)
    (hargs : ∀ k, args.map (fun e ↦ e.eval ((v, 0 + k) :: E) ae) = [cb + k])
    (hx : ∀ k z, x.eval ((idxVar, z) :: (v, 0 + k) :: E) ae =
      pick3 (if k + 2 < L + 1 then ancB + L - k - 2 else ctl) (aTop + 1 - (L - k))
        (ancB + L - k - 1) z)
    (hrec : ∀ i < L, f (cb + i) = false) (st : WState) (hst : st.pend = none)
    (hw : st.word = seg ancB L (pfLv f aTop ctl L (2 ^ L - 1)) f) :
    Rel tape (exec iqGadgets ae dim true tape (d + 3)
        (.forRange v lo top (.seq (.CX a t) (.call "iqAndRelease" args (.gen x)))) E
        (fun w ↦ w) st) st L (seg cb L (relOut tape st.pos) (seg ancB L (fun _ ↦ false) f)) := by
  refine Rel.cast tape (Rel.forRange tape iqGadgets ae dim true (d + 2) E (fun w ↦ w) v lo top _ L
    0 hlo htop (fun _ ↦ 1) (fun k ↦ pfRelW tape f aTop ctl L ancB cb (2 ^ L - 1) st.pos k)
    st.pos (fun k hk t' ht' hwt hpt ↦ ?_) st hst ?_ rfl) (relSum_one L) ?_
  · beta_reduce at hwt
    rw [chainPos_eq, relSum_one] at hpt
    exact pfRelLevel_run ae dim tape d _ a t args x lay hk
      (by rw [Nat.testBit_two_pow_sub_one]; simp [hk]) (ha k) (ht k) (hargs k) (hx k) hrec t'
      ht' hwt hpt
  · rw [hw]
    show _ = pfRelW tape f aTop ctl L ancB cb (2 ^ L - 1) st.pos 0
    unfold pfRelW
    rw [seg_zero]
    apply seg_congr
    intro i hi
    rw [ite_eq_right (by omega)]
  · show pfRelW tape f aTop ctl L ancB cb (2 ^ L - 1) st.pos L = _
    unfold pfRelW
    congr 1
    apply seg_congr
    intro i hi
    rw [ite_eq_left (by omega)]

/-! ## Flipping and computing levels -/

/-- **The flip of `iqPfStep`**: the level `L − 1 − tt` of the lowest set bit `tt` of `s`, from
the chain of `s − 1` to the chain of `s`, by `CX` from its parent. -/
theorem pfLoop2_word (d : Nat) (E : VarEnv) (v : String) (lo top : GExpr) (p1 p2 : GPred)
    (a t : GExpr) {L aTop ancB ctl cb s r : Nat} {R : Nat → Bool} {f : Word}
    (lay : PfLay dim L aTop ancB ctl cb) (hs1 : 1 ≤ s) (hsL : s < 2 ^ L) (hr : r ≤ L)
    (hlo : lo.eval E ae = 1) (htop : top.eval E ae = 1 + L)
    (hp1 : ∀ k, p1.eval ((v, 1 + k) :: E) ae = true ↔ s % 2 ^ (L - (1 + k)) = 0)
    (hp2 : ∀ k, p2.eval ((v, 1 + k) :: E) ae = true ↔ ¬ s % 2 ^ (L - (1 + k) + 1) = 0)
    (ha : ∀ k, a.eval ((v, 1 + k) :: E) ae = if 1 < 1 + k then ancB + (1 + k) - 2 else ctl)
    (ht : ∀ k, t.eval ((v, 1 + k) :: E) ae = ancB + (1 + k) - 1) (st : WState)
    (hst : st.pend = none) (hw : st.word = pfFlipW f aTop ctl L ancB cb s (pfT s L) 0 r R) :
    exec iqGadgets ae dim true tape (d + 1)
        (.forRange v lo top (.ite p1 (.ite p2 (.CX a t) .skip) .skip)) E (fun w ↦ w) st =
      .st (st.setWord (pfFlipW f aTop ctl L ancB cb s (pfT s L) L r R)) := by
  have la := lay.hA
  have lA := lay.aLt
  have ln := lay.nLt
  have lc := lay.cLt
  have lrn := lay.rn
  have htL := pfT_lt hs1 hsL
  have hL := lay.hL
  have hp1' : ∀ k, k < L → (p1.eval ((v, 1 + k) :: E) ae = true ↔ L ≤ k + 1 + pfT s L) :=
      fun k hk ↦ by
    rw [hp1 k, modZero_iff (L := L) hs1 (by omega)]
    constructor <;> intro h <;> omega
  have hp2' : ∀ k, k < L → (p2.eval ((v, 1 + k) :: E) ae = true ↔ k + pfT s L < L) :=
      fun k hk ↦ by
    rw [hp2 k, modZero_iff (L := L) hs1 (by omega)]
    constructor <;> intro h <;> omega
  refine forRange_word iqGadgets ae dim true tape d E (fun w ↦ w) st v lo top _ L 1 hlo htop
    (fun m ↦ pfFlipW f aTop ctl L ancB cb s (pfT s L) m r R) (fun k hk s' hs' hw' ↦ ?_) hst hw
  beta_reduce at hw' ⊢
  rw [exec_ite]
  by_cases hc : k + pfT s L + 1 = L
  · rw [ite_eq_left ((hp1' k hk).mpr (by omega)), exec_ite, ite_eq_left ((hp2' k hk).mpr (by omega))]
    have hpar : (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) < dim ∧
        (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) ≠ ancB + (1 + k) - 1 := by
      have := lay.cn
      split_ifs <;> omega
    rw [exec_CX iqGadgets ae dim true tape d _ (fun w ↦ w) hs' a t
      (by rw [ha k]; exact hpar.1) (by rw [ht k]; beta_reduce; omega)
      (by rw [ha k, ht k]; exact hpar.2),
      ha k, ht k]
    have hb := bit_at hs1 hsL
    have hP : pfPre f aTop ctl L (s - 1) k = pfPre f aTop ctl L s k := pfPre_pred hs1 k (by omega)
    have wn : s'.word (ancB + (1 + k) - 1) =
        (pfPre f aTop ctl L s k && f (aTop - k)) := by
      rw [hw', show ancB + (1 + k) - 1 = ancB + k by omega, pfFlipW, pfw_lvl hk (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), pfLv, pfPre, hP,
        show L - 1 - k = pfT s L by omega, hb.2]
      cases f (aTop - k) <;> simp
    have wp : s'.word (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) = pfPre f aTop ctl L s k := by
      by_cases h1 : 1 < 1 + k
      · rw [ite_eq_left h1, hw', show ancB + (1 + k) - 2 = ancB + (k - 1) by omega, pfFlipW,
          pfw_lvl (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega), pfLv,
          show k - 1 + 1 = k by omega, pfPre_pred hs1 k (by omega)]
      · rw [ite_eq_right h1, show k = 0 by omega, hw', pfFlipW]
        exact pfw_off (by have := lay.rc; omega) (by have := lay.cn; omega)
    rw [wn, wp]
    congr 1
    show WState.setWord s' _ = WState.setWord s' _
    congr 1
    rw [hw', show ancB + (1 + k) - 1 = ancB + k by omega, pfFlipW, pfFlipW,
      upd_seg_out (by omega), seg_update_at hk]
    congr 1
    apply seg_congr
    intro i hi
    by_cases h1 : i = k
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left ⟨hc, Nat.lt_succ_self _⟩, pfLv, pfPre,
        show L - 1 - i = pfT s L by omega, hb.1]
      cases pfPre f aTop ctl L s i <;> cases f (aTop - i) <;> rfl
    · rw [ite_eq_right h1]
      by_cases h2 : L ≤ i + pfT s L
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : i + pfT s L + 1 = L
        · rw [ite_eq_left (show i + pfT s L + 1 = L ∧ i < k + 1 from ⟨h3, by omega⟩),
            ite_eq_left (show i + pfT s L + 1 = L ∧ i < k from ⟨h3, by omega⟩)]
        · rw [ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < k + 1) from fun h ↦ h3 h.1),
            ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < k) from fun h ↦ h3 h.1)]
  · have hfl : pfFlipW f aTop ctl L ancB cb s (pfT s L) (k + 1) r R =
        pfFlipW f aTop ctl L ancB cb s (pfT s L) k r R := by
      unfold pfFlipW
      congr 1
      apply seg_congr
      intro i hi
      by_cases h2 : L ≤ i + pfT s L
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : i + pfT s L + 1 = L
        · have hik : i ≠ k := fun h ↦ hc (h ▸ h3)
          by_cases h4 : i < k
          · rw [ite_eq_left (show i + pfT s L + 1 = L ∧ i < k + 1 from ⟨h3, by omega⟩),
              ite_eq_left (show i + pfT s L + 1 = L ∧ i < k from ⟨h3, h4⟩)]
          · rw [ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < k + 1) from
                fun h ↦ by have := h.2; omega),
              ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < k) from fun h ↦ h4 h.2)]
        · rw [ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < k + 1) from fun h ↦ h3 h.1),
            ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < k) from fun h ↦ h3 h.1)]
    rw [hfl]
    by_cases h1 : L ≤ k + 1 + pfT s L
    · rw [ite_eq_left ((hp1' k hk).mpr h1), exec_ite,
        ite_eq_right (fun h ↦ by have := (hp2' k hk).mp h; omega), exec_skip]
      exact st_setWord_self hw'
    · rw [ite_eq_right (fun h ↦ h1 ((hp1' k hk).mp h)), exec_skip]
      exact st_setWord_self hw'

/-- After the releases, nothing is flipped yet. -/
theorem pfRel_flip (f : Word) (aTop ctl L ancB cb s p t : Nat) :
    pfRelW tape f aTop ctl L ancB cb (s - 1) p t =
      pfFlipW f aTop ctl L ancB cb s t 0 t (relOut tape p) := by
  unfold pfRelW pfFlipW
  congr 1
  apply seg_congr
  intro i _
  by_cases h2 : L ≤ i + t
  · rw [ite_eq_left h2, ite_eq_left h2]
  · rw [ite_eq_right h2, ite_eq_right h2,
      ite_eq_right (show ¬ (i + t + 1 = L ∧ i < 0) from fun h ↦ absurd h.2 (Nat.not_lt_zero _))]

/-- After the flip, the levels above the lowest set bit hold the chain of `s`, the levels below
it are clear. -/
theorem pfFlip_comp {f : Word} {aTop ctl L ancB cb s r : Nat} {R : Nat → Bool} (hs1 : 1 ≤ s) :
    pfFlipW f aTop ctl L ancB cb s (pfT s L) L r R =
      pfCompW f aTop ctl L ancB cb s (pfT s L) 0 r R := by
  unfold pfFlipW pfCompW
  congr 1
  apply seg_congr
  intro i hi
  by_cases h2 : L ≤ i + pfT s L
  · rw [ite_eq_left h2, ite_eq_left (show L ≤ i + pfT s L ∧ 0 ≤ i from ⟨h2, Nat.zero_le _⟩)]
  · rw [ite_eq_right h2, ite_eq_right (show ¬ (L ≤ i + pfT s L ∧ 0 ≤ i) from fun h ↦ h2 h.1)]
    by_cases h3 : i + pfT s L + 1 = L
    · rw [ite_eq_left (show i + pfT s L + 1 = L ∧ i < L from ⟨h3, hi⟩)]
    · rw [ite_eq_right (show ¬ (i + pfT s L + 1 = L ∧ i < L) from fun h ↦ h3 h.1), pfLv, pfLv,
        pfPre_pred hs1 (i + 1) (by omega)]

/-- **One level computed**: `CCX` from the parent and the address bit into the clear level `k`,
whose counter bit is clear. -/
theorem pfComp_step (d : Nat) (E : VarEnv) (a b t : GExpr) {L aTop ancB ctl cb u tt k r : Nat}
    {R : Nat → Bool} {f : Word} (lay : PfLay dim L aTop ancB ctl cb) (hk : k < L)
    (hkt : L ≤ k + tt) (hr : r ≤ L) (hbit : u.testBit (L - 1 - k) = false)
    (ha : a.eval E ae = if 1 < 1 + k then ancB + (1 + k) - 2 else ctl)
    (hb : b.eval E ae = aTop + 1 - (1 + k)) (ht : t.eval E ae = ancB + (1 + k) - 1)
    (st : WState) (hst : st.pend = none)
    (hw : st.word = pfCompW f aTop ctl L ancB cb u tt k r R) :
    exec iqGadgets ae dim true tape (d + 1) (.CCX a b t) E (fun w ↦ w) st =
      .st (st.setWord (pfCompW f aTop ctl L ancB cb u tt (k + 1) r R)) := by
  have la := lay.hA
  have lA := lay.aLt
  have ln := lay.nLt
  have lc := lay.cLt
  have lrn := lay.rn
  have hpar : (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) < dim ∧
      (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) ≠ aTop + 1 - (1 + k) ∧
      (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) ≠ ancB + (1 + k) - 1 := by
    have := lay.cn
    have := lay.ca
    have := lay.an
    split_ifs <;> omega
  rw [exec_CCX iqGadgets ae dim true tape d _ (fun w ↦ w) hst a b t
    (by rw [ha]; exact hpar.1) (by rw [hb]; beta_reduce; omega) (by rw [ht]; beta_reduce; omega)
    (by rw [ha, hb]; exact hpar.2.1) (by rw [ha, ht]; exact hpar.2.2)
    (by rw [hb, ht]; beta_reduce; have := lay.an; omega), ha, hb, ht]
  have wn : st.word (ancB + (1 + k) - 1) = false := by
    rw [hw, show ancB + (1 + k) - 1 = ancB + k by omega, pfCompW, pfw_lvl hk (by omega),
      ite_eq_left ⟨hkt, Nat.le_refl _⟩]
  have wa : st.word (aTop + 1 - (1 + k)) = f (aTop - k) := by
    rw [hw, show aTop + 1 - (1 + k) = aTop - k by omega, pfCompW]
    exact pfw_off (by have := lay.ra; omega) (by have := lay.an; omega)
  have wp : st.word (if 1 < 1 + k then ancB + (1 + k) - 2 else ctl) =
      pfPre f aTop ctl L u k := by
    by_cases h1 : 1 < 1 + k
    · rw [ite_eq_left h1, hw, show ancB + (1 + k) - 2 = ancB + (k - 1) by omega, pfCompW,
        pfw_lvl (by omega) (by omega), ite_eq_right (by omega), pfLv, show k - 1 + 1 = k by omega]
    · rw [ite_eq_right h1, show k = 0 by omega, hw, pfCompW]
      exact pfw_off (by have := lay.rc; omega) (by have := lay.cn; omega)
  rw [wn, wa, wp]
  congr 1
  show WState.setWord st _ = WState.setWord st _
  congr 1
  rw [hw, show ancB + (1 + k) - 1 = ancB + k by omega, pfCompW, pfCompW,
    upd_seg_out (by omega), seg_update_at hk]
  congr 1
  apply seg_congr
  intro i hi
  by_cases h1 : i = k
  · subst h1
    rw [ite_eq_left rfl, ite_eq_right (by omega), pfLv, pfPre, hbit]
    cases pfPre f aTop ctl L u i <;> cases f (aTop - i) <;> rfl
  · rw [ite_eq_right h1]
    by_cases h2 : L ≤ i + tt
    · by_cases h3 : k + 1 ≤ i
      · rw [ite_eq_left (show L ≤ i + tt ∧ k ≤ i from ⟨h2, by omega⟩),
          ite_eq_left (show L ≤ i + tt ∧ k + 1 ≤ i from ⟨h2, h3⟩)]
      · rw [ite_eq_right (show ¬ (L ≤ i + tt ∧ k ≤ i) from fun h ↦ by have := h.2; omega),
          ite_eq_right (show ¬ (L ≤ i + tt ∧ k + 1 ≤ i) from fun h ↦ h3 h.2)]
    · rw [ite_eq_right (show ¬ (L ≤ i + tt ∧ k ≤ i) from fun h ↦ h2 h.1),
        ite_eq_right (show ¬ (L ≤ i + tt ∧ k + 1 ≤ i) from fun h ↦ h2 h.1)]

/-- **The recomputation of `iqPfStep`**: the levels below the lowest set bit of `s`, from the
top, each by `CCX`. -/
theorem pfLoop3_word (d : Nat) (E : VarEnv) (v : String) (lo top : GExpr) (q : GPred)
    (a b t : GExpr) {L aTop ancB ctl cb s r : Nat} {R : Nat → Bool} {f : Word}
    (lay : PfLay dim L aTop ancB ctl cb) (hs1 : 1 ≤ s) (hr : r ≤ L)
    (hlo : lo.eval E ae = 1) (htop : top.eval E ae = 1 + L)
    (hq : ∀ k, q.eval ((v, 1 + k) :: E) ae = true ↔ s % 2 ^ (L - (1 + k) + 1) = 0)
    (ha : ∀ k, a.eval ((v, 1 + k) :: E) ae = if 1 < 1 + k then ancB + (1 + k) - 2 else ctl)
    (hb : ∀ k, b.eval ((v, 1 + k) :: E) ae = aTop + 1 - (1 + k))
    (ht : ∀ k, t.eval ((v, 1 + k) :: E) ae = ancB + (1 + k) - 1) (st : WState)
    (hst : st.pend = none) (hw : st.word = pfCompW f aTop ctl L ancB cb s (pfT s L) 0 r R) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v lo top (.ite q (.CCX a b t) .skip)) E
        (fun w ↦ w) st =
      .st (st.setWord (seg cb r R (seg ancB L (pfLv f aTop ctl L s) f))) := by
  have hq' : ∀ k, k < L → (q.eval ((v, 1 + k) :: E) ae = true ↔ L ≤ k + pfT s L) := fun k hk ↦ by
    rw [hq k, modZero_iff (L := L) hs1 (by omega)]
    constructor <;> intro h <;> omega
  rw [forRange_word iqGadgets ae dim true tape d E (fun w ↦ w) st v lo top _ L 1 hlo htop
    (fun m ↦ pfCompW f aTop ctl L ancB cb s (pfT s L) m r R) (fun k hk s' hs' hw' ↦ ?_) hst hw]
  · congr 2
    show pfCompW f aTop ctl L ancB cb s (pfT s L) L r R = _
    unfold pfCompW
    congr 1
    apply seg_congr
    intro i hi
    rw [ite_eq_right (show ¬ (L ≤ i + pfT s L ∧ L ≤ i) from fun h ↦ by have := h.2; omega)]
  · beta_reduce at hw' ⊢
    rw [exec_ite]
    by_cases hc : L ≤ k + pfT s L
    · rw [ite_eq_left ((hq' k hk).mpr hc)]
      exact pfComp_step ae dim tape d _ a b t lay hk hc hr
        (bit_below (L := L) hs1 (by omega) (by omega)).2 (ha k) (hb k) (ht k) s' hs' hw'
    · rw [ite_eq_right (fun h ↦ hc ((hq' k hk).mp h)), exec_skip]
      refine st_setWord_self (hw'.trans ?_)
      unfold pfCompW
      congr 1
      apply seg_congr
      intro i hi
      by_cases h2 : L ≤ i + pfT s L
      · have hik : i ≠ k := fun h ↦ hc (h ▸ h2)
        by_cases h4 : k + 1 ≤ i
        · rw [ite_eq_left (show L ≤ i + pfT s L ∧ k ≤ i from ⟨h2, by omega⟩),
            ite_eq_left (show L ≤ i + pfT s L ∧ k + 1 ≤ i from ⟨h2, h4⟩)]
        · rw [ite_eq_right (show ¬ (L ≤ i + pfT s L ∧ k ≤ i) from fun h ↦ by have := h.2; omega),
            ite_eq_right (show ¬ (L ≤ i + pfT s L ∧ k + 1 ≤ i) from fun h ↦ h4 h.2)]
      · rw [ite_eq_right (show ¬ (L ≤ i + pfT s L ∧ k ≤ i) from fun h ↦ h2 h.1),
          ite_eq_right (show ¬ (L ≤ i + pfT s L ∧ k + 1 ≤ i) from fun h ↦ h2 h.1)]

/-- **The chain of `0`**: from clear levels, each level by `CCX`, from the top. -/
theorem pfLoopA_word (d : Nat) (E : VarEnv) (v : String) (lo top : GExpr) (a b t : GExpr)
    {L aTop ancB ctl cb : Nat} {f : Word} (lay : PfLay dim L aTop ancB ctl cb)
    (hlo : lo.eval E ae = 1) (htop : top.eval E ae = 1 + L)
    (ha : ∀ k, a.eval ((v, 1 + k) :: E) ae = if 1 < 1 + k then ancB + (1 + k) - 2 else ctl)
    (hb : ∀ k, b.eval ((v, 1 + k) :: E) ae = aTop + 1 - (1 + k))
    (ht : ∀ k, t.eval ((v, 1 + k) :: E) ae = ancB + (1 + k) - 1) (st : WState)
    (hst : st.pend = none) (hw : st.word = seg ancB L (fun _ ↦ false) f) :
    exec iqGadgets ae dim true tape (d + 1) (.forRange v lo top (.CCX a b t)) E (fun w ↦ w) st =
      .st (st.setWord (seg ancB L (pfLv f aTop ctl L 0) f)) := by
  rw [forRange_word iqGadgets ae dim true tape d E (fun w ↦ w) st v lo top _ L 1 hlo htop
    (fun m ↦ pfCompW f aTop ctl L ancB cb 0 L m 0 (fun _ ↦ false)) (fun k hk s' hs' hw' ↦ ?_) hst
    ?_]
  · congr 2
    show pfCompW f aTop ctl L ancB cb 0 L L 0 (fun _ ↦ false) = _
    unfold pfCompW
    rw [seg_zero]
    apply seg_congr
    intro i hi
    rw [ite_eq_right (show ¬ (L ≤ i + L ∧ L ≤ i) from fun h ↦ by have := h.2; omega)]
  · rw [hw]
    show _ = pfCompW f aTop ctl L ancB cb 0 L 0 0 (fun _ ↦ false)
    unfold pfCompW
    rw [seg_zero]
    apply seg_congr
    intro i hi
    rw [ite_eq_left (show L ≤ i + L ∧ 0 ≤ i from ⟨by omega, Nat.zero_le _⟩)]
  · exact pfComp_step ae dim tape d _ a b t lay hk (by omega) (Nat.zero_le _) (Nat.zero_testBit _)
      (ha k) (hb k) (ht k) s' hs' hw'

/-! ## The two gadgets -/

local macro "evi" : tactic => `(tactic| first
  | (simp [GPred.eval, nexpr_eval]; done)
  | (simp [GPred.eval, nexpr_eval]; omega)
  | (simp [GPred.eval, nexpr_eval]; split_ifs <;> omega))

set_option maxHeartbeats 1000000 in
/-- **`iqPfStep(L, s, aTop, ancB, ctl, cb)` on words**: from the chain of `s − 1` (no chain for
`s = 0`) to the chain of `s`, a run of `pfT s L` releases into the records from `cb`. -/
theorem pfStep_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (L s aTop ancB ctl cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [L, s, aTop, ancB, ctl, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (lay : PfLay dim L aTop ancB ctl cb)
    (hsL : s < 2 ^ L) (f : Word) (hrec : ∀ i < L, f (cb + i) = false) (st : WState)
    (hst : st.pend = none) (hw : st.word = seg ancB L (pfBefore f aTop ctl L s) f) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4) (.call "iqPfStep" args (.gen x)) env W st)
      st (pfT s L)
      (seg cb (pfT s L) (relOut tape st.pos) (seg ancB L (pfLv f aTop ctl L s) f)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqPfStep" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 3) env W st hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  have hL := lay.hL
  rw [exec_ite]
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [ite_eq_left (by simp [GPred.eval, nexpr_eval])]
    have hT : pfT 0 L = 0 := relSum_pfCnt_stop (by simp [pfCnt]) L (Nat.zero_le L)
    rw [hT, seg_zero]
    refine Rel.of_word tape hst (pfLoopA_word ae dim tape (d + 2) _ "j" _ _ _ _ _ (cb := cb) lay
      ?_ ?_ ?_ ?_ ?_ st hst ?_)
    · evi
    · evi
    · intro k
      evi
    · intro k
      evi
    · intro k
      evi
    · rw [hw, pfBefore, ite_eq_left rfl]
  · rw [ite_eq_right (by simp [GPred.eval, nexpr_eval]; omega), exec_seq]
    refine Rel.then_word tape (pfLoop1_run ae dim tape d _ "i" _ _ _ _ _ _ _ lay hs1 ?_ ?_ ?_ ?_
      ?_ ?_ ?_ hrec st hst ?_) ?_
    · evi
    · evi
    · intro k
      evi
    · intro k
      evi
    · intro k
      evi
    · intro k
      evi
    · intro k z
      simp [nexpr_eval, pick3, idxVar]
    · rw [hw, pfBefore, ite_eq_right (by omega)]
    · beta_reduce
      rw [exec_seq, pfLoop2_word ae dim tape (d + 2) _ "j" _ _ _ _ _ _ lay hs1 hsL
        (Nat.le_of_lt (pfT_lt hs1 hsL)) ?_ ?_ ?_ ?_ ?_ ?_ _ rfl
        (pfRel_flip tape f aTop ctl L ancB cb s st.pos (pfT s L)), WRun.bind_st, pfFlip_comp hs1,
        pfLoop3_word ae dim tape (d + 2) _ "j" _ _ _ _ _ _ lay hs1
        (Nat.le_of_lt (pfT_lt hs1 hsL)) ?_ ?_ ?_ ?_ ?_ ?_ _ rfl rfl]
      · rfl
      all_goals evi

set_option maxHeartbeats 1000000 in
/-- **`iqPfFinish(L, aTop, ancB, ctl, cb)` on words**: the chain of `2^L − 1` released, every
level, into the `L` records from `cb`. -/
theorem pfFinish_run (d : Nat) (env : VarEnv) (W : Nat → Nat) (args : List GExpr) (x : GExpr)
    (L aTop ancB ctl cb : Nat)
    (hargs : args.map (fun e ↦ e.eval env ae) = [L, aTop, ancB, ctl, cb])
    (hW : ∀ u, W (x.eval ((idxVar, u) :: env) ae) = u) (lay : PfLay dim L aTop ancB ctl cb)
    (f : Word) (hrec : ∀ i < L, f (cb + i) = false) (st : WState) (hst : st.pend = none)
    (hw : st.word = seg ancB L (pfLv f aTop ctl L (2 ^ L - 1)) f) :
    Rel tape (exec iqGadgets ae dim true tape (d + 4) (.call "iqPfFinish" args (.gen x)) env W st)
      st L (seg cb L (relOut tape st.pos) (seg ancB L (fun _ ↦ false) f)) := by
  obtain ⟨d0, hd0⟩ : ∃ d0, GadgetEnv.find iqGadgets "iqPfFinish" = some d0 := ⟨_, rfl⟩
  rw [exec_call iqGadgets ae dim true tape (d + 3) env W st hd0 (by decide) args x (Or.inl rfl),
    show (fun u ↦ W (x.eval ((idxVar, u) :: env) ae)) = fun u ↦ u from funext hW]
  simp only [iqGadgets, GadgetEnv.find, List.find?] at hd0
  simp at hd0
  subst hd0
  simp only [hargs]
  refine pfLoopF_run ae dim tape d _ "i" _ _ _ _ _ _ lay ?_ ?_ ?_ ?_ ?_ ?_ hrec st hst hw
  · evi
  · evi
  · intro k
    evi
  · intro k
    evi
  · intro k
    evi
  · intro k z
    simp [nexpr_eval, pick3, idxVar]

#verify_clean bit_pred_low
#verify_clean bit_pred_mid
#verify_clean bit_pred_high
#verify_clean lt_pfT_iff
#verify_clean modZero_iff
#verify_clean pfT_lt
#verify_clean bit_at
#verify_clean pfPre_pred
#verify_clean pfRel_run
#verify_clean pfRelLevel_run
#verify_clean pfLoop1_run
#verify_clean pfLoopF_run
#verify_clean pfLoop2_word
#verify_clean pfFlip_comp
#verify_clean pfComp_step
#verify_clean pfLoop3_word
#verify_clean pfLoopA_word
#verify_clean pfStep_run
#verify_clean pfFinish_run

end FormalRV.Audit.IonQ.Compilation.Run
