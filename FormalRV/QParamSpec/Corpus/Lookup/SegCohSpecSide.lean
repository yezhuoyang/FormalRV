/-
  **TARGET C — RESIDUAL 2 OF `SegCohGeneric`, AT A SYMBOLIC DEPTH `d`, WORD WIDTH `W`
  AND AN ARBITRARY TABLE `T`.**

  `SegCohGeneric.lkSeg_spec_side_generic` is a two-conjunct `Prop` whose only witness today is
  `lkSeg_spec_side_generic_at_d2` — both halves are `decide` / `interval_cases` facts pinned at
  `d = 2`, `W = 2`, `dim = 10`, `T ≡ 1`.  This file lifts both halves off that point.

  * §0  arithmetic and list plumbing (`toN` on casts, `writeBits` on a band, `recBand` as a range).
  * §1  **THE CANONICAL LAYOUT AT SYMBOLIC `d`, `W`** — `segCtxG`, and the CONTROL that it
        instantiates definitionally to the shipped `ctx2` / `ctxAt` at `d = W = 2`, `T ≡ 1`.
  * §2  **CONJUNCT 1, PROVED GENERICALLY** — `lkSeg_restWires_generic`:
        `restWires dim (Ket.wires … lkSegKet) = recBand cb d` at every `d`, `W`, `T`, `y`, `u`, `α`.
        Table-independent, as promised: `Ket.wires` reads BANDS only.
  * §3  **CONJUNCT 2 IS A CONSTANT-TABLE STATEMENT** — and the honest replacement.  The `ensures`
        basis assignment is the `assumes` one with the pos band XOR-ed by `u · T[tOff+base+k]`,
        which is `k`-DEPENDENT; the single `CNOT ct tg` of the shipped statement is the `T ≡ 1`
        collapse of it.  §3 proves the per-address relation at general `T`, `W`, `d`, exhibits the
        data operator as the fold of `CX`s the bits of `T` name, and collapses it back to
        `uc_eval (CNOT ctlW posBase)` exactly when `T` is constant.  §4c shows by `decide` on the
        REAL basis assignments that at `T = [1,2]` that single `CNOT` carries term `k = 0` and
        MISSES term `k = 1`.
  ⚠ WHAT IS **NOT** PROVED HERE: that the shipped conjunct 2's STATE equality is refutable at a
        non-constant table.  §4c refutes the term-by-term mechanism, not the state equation; a
        refutation of the latter needs the `f_to_vec` independence argument and is not attempted.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohGeneric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §0 PLUMBING -/

theorem toN_natCast (n : Nat) : toN ((n : Nat) : ℂ) = n := by simp [toN, toI]

theorem toI_natCast (n : Nat) : toI ((n : Nat) : ℂ) = (n : ℤ) := by simp [toI]

theorem cast_add (m n : Nat) : ((m:Nat):ℂ) + ((n:Nat):ℂ) = ((m + n : Nat) : ℂ) := by
  push_cast; ring

theorem cast_mul (m n : Nat) : ((m:Nat):ℂ) * ((n:Nat):ℂ) = ((m * n : Nat) : ℂ) := by
  push_cast; ring

theorem pow2_cast (d : Nat) : ((2:Nat):ℂ) ^ (toI ((d:Nat):ℂ)) = ((2 ^ d : Nat) : ℂ) := by
  rw [toI_natCast, zpow_natCast]; push_cast; ring

theorem toN_pow2 (d : Nat) : toN (((2:Nat):ℂ) ^ (toI ((d:Nat):ℂ))) = 2 ^ d := by
  rw [pow2_cast, toN_natCast]

theorem q_ne_c : ¬ (Space.q = Space.c) := by decide

theorem flatMapPure {β : Type} (f : Nat → β) : ∀ (l : List Nat),
    (l.flatMap (fun a => [f a])) = l.map f
  | []     => rfl
  | a :: t => by rw [List.flatMap_cons, flatMapPure f t]; rfl

/-- ★ `Σ v < bd . α(ie) * ⟨writer⟩` names the writer's bands at every `v` in range.
    ⚠ `Ket.wires` is compiled by well-founded recursion, so this is a `rw` chain and not `rfl`. -/
theorem ketWires_sumSmulW (de : DefEnv) (fuel : Nat) (c : Ctx) (v : String) (bd : SExpr)
    (nm : String) (ie : SExpr) (w : Writer) :
    Ket.wires de fuel c (.sum v bd (.smul (SExpr.amp nm ie) (.w w)))
      = (List.range (toN (SExpr.evalF de fuel c bd))).flatMap
          (fun j => Writer.wires de fuel (c.withVar v ((j : Nat) : ℂ)) w) := by
  rw [Ket.wires]
  show (List.flatMap
      (fun j : ℂ => Ket.wires de fuel (c.withVar v j) (Ket.smul (SExpr.amp nm ie) (Ket.w w)))
      ((List.range (toN (SExpr.evalF de fuel c bd))).flatMap (fun a => [((a : Nat) : ℂ)]))) = _
  rw [flatMapPure (fun a : Nat => ((a : Nat) : ℂ)), List.flatMap_map]
  exact congrArg (fun F => List.flatMap F (List.range (toN (SExpr.evalF de fuel c bd))))
    (funext (fun j => by rw [Ket.wires, Ket.wires]))

/-! ### §0a `recBand` IS A CONTIGUOUS RANGE -/

/-- `[a, a+n)` — every band of the canonical layout has stride 1, and so does the record band. -/
def bandOf (a n : Nat) : List Nat := (List.range n).map (fun t => a + t)

theorem mem_bandOf (a n w : Nat) : w ∈ bandOf a n ↔ (a ≤ w ∧ w < a + n) := by
  simp only [bandOf, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨w - a, by omega, by omega⟩

theorem bandOf_append (a m k : Nat) : bandOf a m ++ bandOf (a + m) k = bandOf a (m + k) := by
  simp only [bandOf]
  rw [List.range_add, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) rfl (List.map_congr_left (fun j _ => ?_))
  simp [Nat.add_assoc]

/-- ★★★★ **`recBand cb d` IS THE INTERVAL `[cb, cb + 2^d - 1)`** — the recursive split
    (`recBand cb d ++ recBand (cb+2^d-1) d ++ [cb+2^(d+1)-2]`) really is a contiguous band. -/
theorem recBand_eq_bandOf : ∀ (cb d : Nat), recBand cb d = bandOf cb (2 ^ d - 1)
  | _, 0 => rfl
  | cb, d + 1 => by
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      rw [recBand_succ, recBand_eq_bandOf cb d, recBand_eq_bandOf (cb + 2 ^ d - 1) d]
      have hb : cb + 2 ^ d - 1 = cb + (2 ^ d - 1) := by omega
      have hc : cb + 2 ^ (d + 1) - 2 = cb + ((2 ^ d - 1) + (2 ^ d - 1)) := by
        rw [pow_succ]; omega
      have hn : (2:Nat) ^ (d + 1) - 1 = (2 ^ d - 1) + (2 ^ d - 1) + 1 := by
        rw [pow_succ]; omega
      rw [hb, hc, hn, bandOf_append cb (2 ^ d - 1) (2 ^ d - 1)]
      have hsingle : [cb + ((2 ^ d - 1) + (2 ^ d - 1))]
          = bandOf (cb + ((2 ^ d - 1) + (2 ^ d - 1))) 1 := by simp [bandOf]
      rw [hsingle]
      exact bandOf_append cb ((2 ^ d - 1) + (2 ^ d - 1)) 1

/-- `[0, a+m)` filtered to `a ≤ ·` is `[a, a+m)`. -/
theorem filter_range_ge (a m : Nat) :
    (List.range (a + m)).filter (fun w => decide (a ≤ w)) = bandOf a m := by
  rw [List.range_add, List.filter_append]
  have h1 : (List.range a).filter (fun w => decide (a ≤ w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w hw
    simp only [List.mem_range] at hw
    simp only [decide_eq_true_eq]
    omega
  have h2 : ((List.range m).map (fun t => a + t)).filter (fun w => decide (a ≤ w))
      = (List.range m).map (fun t => a + t) := by
    rw [List.filter_eq_self]
    intro w hw
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨t, _, rfl⟩ := hw
    simp
  rw [h1, h2, bandOf]
  simp

/-! ### §0b `writeBits` ON A STRIDE-1 BAND, AND THE `ketConst` FOLD -/

/-- the `foldl` `writeBits` is, with an explicit starting index — the induction needs the offset. -/
def wbFrom (ws : List Nat) (v o : Nat) (f : BasisFn) : BasisFn :=
  ((ws.zipIdx o).foldl (fun g p => setAt g p.1 (Nat.testBit v p.2)) f)

theorem wbFrom_cons (w : Nat) (t : List Nat) (v o : Nat) (f : BasisFn) :
    wbFrom (w :: t) v o f = wbFrom t v (o + 1) (setAt f w (Nat.testBit v o)) := by
  simp [wbFrom, List.zipIdx_cons]

theorem writeBits_eq_wbFrom (ws : List Nat) (v : Nat) (f : BasisFn) :
    writeBits ws v f = wbFrom ws v 0 f := rfl

theorem wbFrom_notMem : ∀ (ws : List Nat) (v o : Nat) (f : BasisFn) (i : Nat), i ∉ ws →
    wbFrom ws v o f i = f i
  | [],     _, _, _, _, _ => rfl
  | w :: t, v, o, f, i, h => by
      rw [wbFrom_cons, wbFrom_notMem t v (o+1) _ i (fun hm => h (List.mem_cons_of_mem _ hm))]
      have hiw : i ≠ w := fun he => h (by rw [he]; exact List.mem_cons_self ..)
      simp [setAt, hiw]

theorem wbFrom_getElem : ∀ (ws : List Nat), ws.Nodup → ∀ (v o : Nat) (f : BasisFn) (j : Nat)
    (hj : j < ws.length), wbFrom ws v o f ws[j] = Nat.testBit v (o + j)
  | [],     _,   _, _, _, _, hj => absurd hj (by simp)
  | w :: t, hnd, v, o, f, j, hj => by
      rw [List.nodup_cons] at hnd
      match j with
      | 0 =>
          show wbFrom (w :: t) v o f w = _
          rw [wbFrom_cons, wbFrom_notMem t v (o+1) _ w hnd.1]
          simp [setAt]
      | (m+1) =>
          have hm : m < t.length := by simpa using hj
          show wbFrom (w :: t) v o f t[m] = _
          rw [wbFrom_cons, wbFrom_getElem t hnd.2 v (o+1) _ m hm]
          congr 1
          omega

theorem bandOf_nodup (a n : Nat) : (bandOf a n).Nodup := by
  refine List.Nodup.map (fun x y h => by omega) (List.nodup_range)

theorem bandOf_length (a n : Nat) : (bandOf a n).length = n := by simp [bandOf]

theorem bandOf_getElem (a n j : Nat) (hj : j < n) :
    (bandOf a n)[j]'(by rw [bandOf_length]; exact hj) = a + j := by
  simp [bandOf]

/-- ★★★★★ **`writeBits` ON `[a, a+n)` PUTS BIT `j` AT WIRE `a + j`.** -/
theorem writeBits_bandOf_hit (a n v j : Nat) (hj : j < n) (f : BasisFn) :
    writeBits (bandOf a n) v f (a + j) = Nat.testBit v j := by
  rw [writeBits_eq_wbFrom, ← bandOf_getElem a n j hj,
    wbFrom_getElem (bandOf a n) (bandOf_nodup a n) v 0 f j (by rw [bandOf_length]; exact hj)]
  simp

/-- …and leaves every wire outside the band alone. -/
theorem writeBits_bandOf_miss (a n v i : Nat) (f : BasisFn) (h : ¬ (a ≤ i ∧ i < a + n)) :
    writeBits (bandOf a n) v f i = f i := by
  rw [writeBits_eq_wbFrom]
  exact wbFrom_notMem _ v 0 f i (fun hm => h ((mem_bandOf a n i).mp hm))

theorem foldConst_notMem (bit : Bool) : ∀ (ws : List Nat) (f : BasisFn) (i : Nat), i ∉ ws →
    (ws.foldl (fun g w => setAt g w bit) f) i = f i
  | [],     _, _, _ => rfl
  | w :: t, f, i, h => by
      rw [List.foldl_cons,
        foldConst_notMem bit t _ i (fun hm => h (List.mem_cons_of_mem _ hm))]
      have hiw : i ≠ w := fun he => h (by rw [he]; exact List.mem_cons_self ..)
      simp [setAt, hiw]

theorem foldConst_mem (bit : Bool) : ∀ (ws : List Nat) (f : BasisFn) (i : Nat), i ∈ ws →
    (ws.foldl (fun g w => setAt g w bit) f) i = bit
  | [],     _, _, h => absurd h (by simp)
  | w :: t, f, i, h => by
      rw [List.foldl_cons]
      by_cases hm : i ∈ t
      · exact foldConst_mem bit t _ i hm
      · rw [foldConst_notMem bit t _ i hm]
        have : i = w := by rcases List.mem_cons.mp h with h1 | h2; exact h1; exact absurd h2 hm
        simp [setAt, this]

/-! ## §1 ★★★★★★ THE CANONICAL LAYOUT AT A SYMBOLIC `d` AND `W`

`addr = [0, d)`, `anc = [d, 2d)`, `pos = [2d, 2d+W)` (stride 1), `ctlW = 2d+W`,
`cb = 2d+W+1`, `dim = 2d+W+2^d = cb + 2^d - 1`.

⚠ `posStride = 1` IS LOAD-BEARING for §2 and is not a cosmetic choice: at `posStride > 1` the
`ensures` leaves GAPS between the pos wires, those gaps are unnamed, and `restWires` picks them up
— so `restWires = recBand cb d` is simply FALSE there.  It is stated as part of the layout, not
assumed silently.

★ The layout is not invented: `segCtxG_is_ctx2` below shows it is DEFINITIONALLY the shipped
`ctx2` at `d = W = 2`, `T ≡ 1`, and `segLayout_satisfies_segChan_run_hypotheses` shows it satisfies
every circuit-side hypothesis of `SegCohGeneric.segChan_run`. -/

noncomputable def segCtxG (d W sl ss : Nat) (tf : ℕ → ℂ) : Ctx :=
  { vars := [("d", ((d:Nat):ℂ)), ("W", ((W:Nat):ℂ)), ("addrBase", ((0:Nat):ℂ)),
             ("ancBase", ((d:Nat):ℂ)), ("posBase", ((2*d:Nat):ℂ)), ("posStride", ((1:Nat):ℂ)),
             ("segLen", ((sl:Nat):ℂ)), ("segStride", ((ss:Nat):ℂ)), ("ctlW", ((2*d+W:Nat):ℂ)),
             ("cb", ((2*d+W+1:Nat):ℂ)), ("base", ((0:Nat):ℂ)), ("tOff", ((0:Nat):ℂ)),
             ("dim", ((2*d+W+2^d:Nat):ℂ))],
    arrs := [("T", tf)] }

/-- the context the block's own `∀ y < 2^W . ∀ u < 2 . ∀α` prefix hands the body. -/
noncomputable def segCtxAtG (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) : Ctx :=
  { ((segCtxG d W sl ss tf).withVar "y" ((jy:Nat):ℂ)).withVar "u" ((ju:Nat):ℂ) with
      amps := ("α", g)
        :: (((segCtxG d W sl ss tf).withVar "y" ((jy:Nat):ℂ)).withVar "u"
              ((ju:Nat):ℂ)).amps }

/-- …and with the `Σ k` binder bound as well. -/
noncomputable def cKG (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) : Ctx :=
  (segCtxAtG d W sl ss tf jy ju g).withVar "k" ((j:Nat):ℂ)

/-- ★★★★★★ **CONTROL — THE GENERIC LAYOUT *IS* THE SHIPPED `ctx2`**, by `rfl`.  So nothing below
    is about a lookalike context. -/
theorem segCtxG_is_ctx2 : segCtxG 2 2 2 0 (fun _ => ((1:Nat):ℂ)) = ctx2 := rfl

theorem segCtxAtG_is_ctxAt (jy ju : Nat) (g : ℕ → ℂ) :
    segCtxAtG 2 2 2 0 (fun _ => ((1:Nat):ℂ)) jy ju g = ctxAt jy ju g := rfl

theorem cKG_is_cK (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) :
    cKG 2 2 2 0 (fun _ => ((1:Nat):ℂ)) jy ju g j = SegCohD2Run.cK jy ju g j := rfl

section Lookups
variable (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat)

theorem lv_d : (cKG d W sl ss tf jy ju g j).lookupVar "d" = ((d:Nat):ℂ) := rfl
theorem lv_W : (cKG d W sl ss tf jy ju g j).lookupVar "W" = ((W:Nat):ℂ) := rfl
theorem lv_addrBase : (cKG d W sl ss tf jy ju g j).lookupVar "addrBase" = ((0:Nat):ℂ) := rfl
theorem lv_ancBase : (cKG d W sl ss tf jy ju g j).lookupVar "ancBase" = ((d:Nat):ℂ) := rfl
theorem lv_posBase : (cKG d W sl ss tf jy ju g j).lookupVar "posBase" = ((2*d:Nat):ℂ) := rfl
theorem lv_posStride : (cKG d W sl ss tf jy ju g j).lookupVar "posStride" = ((1:Nat):ℂ) := rfl
theorem lv_ctlW : (cKG d W sl ss tf jy ju g j).lookupVar "ctlW" = ((2*d+W:Nat):ℂ) := rfl
theorem lv_base : (cKG d W sl ss tf jy ju g j).lookupVar "base" = ((0:Nat):ℂ) := rfl
theorem lv_tOff : (cKG d W sl ss tf jy ju g j).lookupVar "tOff" = ((0:Nat):ℂ) := rfl
theorem lv_y : (cKG d W sl ss tf jy ju g j).lookupVar "y" = ((jy:Nat):ℂ) := rfl
theorem lv_u : (cKG d W sl ss tf jy ju g j).lookupVar "u" = ((ju:Nat):ℂ) := rfl
theorem lv_k : (cKG d W sl ss tf jy ju g j).lookupVar "k" = ((j:Nat):ℂ) := rfl
theorem la_T : (cKG d W sl ss tf jy ju g j).lookupArr "T" = tf := rfl
theorem lam_alpha : (cKG d W sl ss tf jy ju g j).lookupAmp "α" = g := rfl

/-! ### the four bands of `wrapW`, at the generic layout -/

theorem addr_wires :
    Band.wires lkDefs 64 (cKG d W sl ss tf jy ju g j)
        (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d")))
      = bandOf 0 d := by
  simp only [Band.wires, SExpr.evalF, lv_addrBase, lv_d, cast_add, toN_natCast, bandOf]
  simp [q_ne_c]

theorem anc_wires :
    Band.wires lkDefs 64 (cKG d W sl ss tf jy ju g j)
        (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))
      = bandOf d d := by
  simp only [Band.wires, SExpr.evalF, lv_ancBase, lv_d, cast_add, toN_natCast, bandOf]
  simp [q_ne_c]

theorem pos_wires :
    Band.wires lkDefs 64 (cKG d W sl ss tf jy ju g j) SegCohD2Run.posBand
      = bandOf (2*d) W := by
  simp only [SegCohD2Run.posBand, Band.wires, SExpr.evalF, lv_posBase, lv_posStride, lv_W,
    cast_mul, cast_add, toN_natCast, bandOf]
  simp [q_ne_c]

theorem ctl_wires :
    Band.wires lkDefs 64 (cKG d W sl ss tf jy ju g j) (Band.one .q (.var "ctlW"))
      = bandOf (2*d + W) 1 := by
  simp only [Band.wires, SExpr.evalF, lv_ctlW, toN_natCast, bandOf]
  simp [q_ne_c]

end Lookups

/-! ## §2 ★★★★★★★ CONJUNCT 1 — THE WIRE COUNT, GENERIC IN `d`, `W` AND `T` -/

section Wires
variable (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ)

/-- the wires ONE term of the `Σ k` names.  ⚠ `wrapW` is
    `((addr ⊗ pos) ⊗ anc) ⊗ ctl`, so the wires append in THAT order. -/
theorem wrapW_wires (e : SExpr) (j : Nat) :
    Writer.wires lkDefs 64 (cKG d W sl ss tf jy ju g j) (SegCohD2Run.wrapW e)
      = ((bandOf 0 d ++ bandOf (2*d) W) ++ bandOf d d) ++ bandOf (2*d + W) 1 := by
  simp only [SegCohD2Run.wrapW, Writer.wires, addr_wires, pos_wires, anc_wires, ctl_wires]

/-- the `Σ k` binder, unfolded — `Ket.wires` reads the BANDS at every `k` in range. -/
theorem segKet_wires_unfold :
    Ket.wires lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) lkSegKet
      = (List.range (2 ^ d)).flatMap
          (fun t => Writer.wires lkDefs 64 (cKG d W sl ss tf jy ju g t) SegCohD2Run.postW) := by
  have hd : toN (SExpr.evalF lkDefs 64 (segCtxAtG d W sl ss tf jy ju g)
      ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 ^ d := by
    simp only [SExpr.evalF,
      show (segCtxAtG d W sl ss tf jy ju g).lookupVar "d" = ((d:Nat):ℂ) from rfl]
    exact toN_pow2 d
  rw [SegCohD2Run.postKet_pin, ketWires_sumSmulW, hd]
  rfl

/-- ★ every wire the `ensures` names is `< cb`, and every `w < cb` is named.  ⚠ `2 ^ d ≥ 1` is what
    makes the `Σ k` flatMap non-empty, so the union over `k` is the single term's list. -/
theorem segKet_mem_iff (w : Nat) :
    w ∈ Ket.wires lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) lkSegKet ↔ w < 2*d + W + 1 := by
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [segKet_wires_unfold, List.mem_flatMap]
  constructor
  · rintro ⟨t, _, hw⟩
    rw [SegCohD2Run.postW, wrapW_wires] at hw
    simp only [List.mem_append, mem_bandOf] at hw
    rcases hw with ((h | h) | h) | h <;> omega
  · intro hw
    refine ⟨0, List.mem_range.mpr hp, ?_⟩
    rw [SegCohD2Run.postW, wrapW_wires]
    simp only [List.mem_append, mem_bandOf]
    by_cases h1 : w < d
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
    · by_cases h2 : w < 2*d
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
      · by_cases h3 : w < 2*d + W
        · exact Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))
        · exact Or.inr ⟨by omega, by omega⟩

/-- ★★★★★★★ **CONJUNCT 1 OF `lkSeg_spec_side_generic`, AT A SYMBOLIC DEPTH AND WORD WIDTH.**
    The rest-set of the `ensures` is EXACTLY the recursive record band `recBand cb d` — at every
    `d`, every `W`, every table `T`, and every point `(y, u, α)` of the block's binder prefix. -/
theorem lkSeg_restWires_generic :
    restWires (2*d + W + 2^d) (Ket.wires lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) lkSegKet)
      = recBand (2*d + W + 1) d := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hdim : 2*d + W + 2^d = (2*d + W + 1) + (2 ^ d - 1) := by omega
  rw [recBand_eq_bandOf, restWires, hdim, ← filter_range_ge (2*d + W + 1) (2 ^ d - 1)]
  refine List.filter_congr (fun w _ => decide_eq_decide.mpr ?_)
  constructor
  · intro h
    by_contra hc
    exact h ((segKet_mem_iff d W sl ss tf jy ju g w).mpr (by omega))
  · intro h hm
    have := (segKet_mem_iff d W sl ss tf jy ju g w).mp hm
    omega

end Wires

/-- ★ **CONTROL — AT `d = W = 2` THIS *IS* `lkSeg_restWires_at_d2`.**  Same statement, same
    context, same list: `restWires 10 … = [7,8,9] = recBand 7 2`.  So the generic proof re-proves
    the shipped `decide` fact rather than a lookalike of it. -/
theorem lkSeg_restWires_generic_at_d2 (jy ju : Nat) (g : ℕ → ℂ) :
    restWires 10 (Ket.wires lkDefs 64 (ctxAt jy ju g) lkSegKet) = [7, 8, 9] := by
  have h := lkSeg_restWires_generic 2 2 2 0 (fun _ => ((1:Nat):ℂ)) jy ju g
  rw [segCtxAtG_is_ctxAt] at h
  rw [show (10:Nat) = 2*2 + 2 + 2^2 from rfl, h, show (7:Nat) = 2*2+2+1 from rfl]
  exact recBand_7_2

/-! ## §3 ★★★★★★★ CONJUNCT 2 — WHAT IS TRUE AT A GENERAL TABLE

⚠⚠⚠ **THE SHIPPED CONJUNCT 2 IS A CONSTANT-TABLE STATEMENT.**  It says
`Ket.toVec … lkSegKet = uc_eval (CNOT ct tg) * Assertion.toVec … lkSegPre` — ONE operator, applied
to the whole `Σ k` sum.  But the `ensures` writes `|xorLow(W, y, u·T[tOff+base+k])⟩` on the pos
band, and that value depends on `k`: term `k` of the sum is moved by an operator determined by the
BITS OF `T[tOff+base+k]`, and different terms are moved by DIFFERENT operators.  The single `CNOT (ctlW, posBase)` the shipped
statement names carries term `k` only where `T[…] = 1`; §4c exhibits, by `decide` on the real
basis assignments, a table at which it carries one term and misses another.
(`SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table` says the same thing on the CIRCUIT
side.)

★ THE HONEST GENERAL FORM, and what §3 proves:

  1. `xorLow` really is the low-`W`-bit XOR — at a SYMBOLIC `W`, bounded by the evaluator's fuel
     (`xorLow_body`: `W + 1 ≤ F`, so `W ≤ 62` at the corpus fuel `64`).
  2. term `k` of the `ensures` is term `k` of the `assumes` with the pos band flipped exactly where
     `T[tOff+base+k]` has a set bit and the control wire is `|1⟩` — i.e. moved by `cxFold`, the
     fold of `CX (ctlW, posBase+i)` over the set bits of `T[…]` (`segTerm_is_cxFold`).
  3. so `Ket.toVec (ensures) = Σ_k α(k) · cxFold(T[k]) · |term k⟩`,
  4. and at a CONSTANT table the fold leaves the sum, giving back the single-operator shape —
     which at `T ≡ 1` is exactly `uc_eval (CNOT ctlW posBase)`.

⚠ `u < 2` IS LOAD-BEARING in (2), exactly as the block's binder prefix says: the `assumes` writes
`|u⟩` on the ONE wire `ctlW`, so the circuit can only ever see `Nat.testBit u 0`, while
`xorLow(W, y, u·T[…])` reads all of `u`.  At `u = 2` the two sides differ and no `U` fixes it
(`SegCohD2.lkSeg_run_hypothesis_is_unsatisfiable`). -/

/-! ### §3a `xorLow` AT A SYMBOLIC `W` -/

theorem bitv_eq (v n : Nat) : (v / 2^n) % 2 = if v.testBit n then 1 else 0 := by
  have h : v.testBit n = (v / 2^n % 2 == 1) := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  rw [h]
  have h2 : v / 2^n % 2 = 0 ∨ v / 2^n % 2 = 1 := by omega
  rcases h2 with h2 | h2 <;> rw [h2] <;> rfl

theorem mod_two_pow_succ (a n : Nat) : a % 2^(n+1) = a % 2^n + 2^n * ((a / 2^n) % 2) := by
  conv_lhs => rw [pow_succ]
  rw [Nat.mod_mul]

theorem natXor_bits (b c : Bool) :
    Nat.xor (if b then 1 else 0) (if c then 1 else 0) = if (xor b c) then 1 else 0 := by
  cases b <;> cases c <;> rfl

/-- the value `xorLow(n, x, z)` denotes, written as the same recursion the `define` is. -/
def xorLowN : Nat → Nat → Nat → Nat
  | 0,     _, _ => 0
  | n + 1, x, z =>
      xorLowN n x z
        + 2 ^ n * (Nat.xor (if x.testBit n then 1 else 0) (if z.testBit n then 1 else 0))

theorem xorLowN_eq : ∀ (n x z : Nat), xorLowN n x z = (x ^^^ z) % 2 ^ n
  | 0,     x, z => by simp [xorLowN, Nat.mod_one]
  | n + 1, x, z => by
      rw [xorLowN, xorLowN_eq n x z, mod_two_pow_succ, bitv_eq, Nat.testBit_xor, natXor_bits]

/-- ★★★★★ `xorLow(n, x, z)` IS the low-`n`-bit XOR, bit by bit. -/
theorem xorLowN_testBit (n x z i : Nat) :
    (xorLowN n x z).testBit i = (decide (i < n) && (xor (x.testBit i) (z.testBit i))) := by
  rw [xorLowN_eq, Nat.testBit_mod_two_pow, Nat.testBit_xor]

/-- ★ `bit(x, m)` evaluates to the `m`-th bit of `x`, at ANY fuel `≥ 1`. -/
theorem bit_app (F : Nat) (c : Ctx) (ax am : SExpr) (x m : Nat)
    (hx : SExpr.evalF lkDefs F c ax = ((x:Nat):ℂ))
    (hm : SExpr.evalF lkDefs F c am = ((m:Nat):ℂ)) :
    SExpr.evalF lkDefs (F+1) c (.app "bit" [ax, am])
      = (((if x.testBit m then 1 else 0 : Nat)) : ℂ) := by
  rw [SExpr.evalF, SegCohD2.find_bit]
  simp only [List.map_cons, List.map_nil, hx, hm]
  show SExpr.evalF lkDefs F _ (((SExpr.var "e").shr (SExpr.var "k")).mod (SExpr.lit 2)) = _
  have he : ({ c with vars := (["e","k"].zip [((x:Nat):ℂ), ((m:Nat):ℂ)]) ++ c.vars } : Ctx).lookupVar
      "e" = ((x:Nat):ℂ) := rfl
  have hk : ({ c with vars := (["e","k"].zip [((x:Nat):ℂ), ((m:Nat):ℂ)]) ++ c.vars } : Ctx).lookupVar
      "k" = ((m:Nat):ℂ) := rfl
  have hshr : SExpr.evalF lkDefs F
      { c with vars := (["e","k"].zip [((x:Nat):ℂ), ((m:Nat):ℂ)]) ++ c.vars }
      ((SExpr.var "e").shr (SExpr.var "k")) = (((x / 2^m : Nat)) : ℂ) := by
    simp only [SExpr.evalF, he, hk, toI_natCast, toN_natCast]
    rw [show ((2:ℤ)^m) = ((2^m : Nat) : ℤ) from by push_cast; ring, ← Int.ofNat_fdiv]
    exact Int.cast_natCast _
  have hlit2 : SExpr.evalF lkDefs F
      { c with vars := (["e","k"].zip [((x:Nat):ℂ), ((m:Nat):ℂ)]) ++ c.vars }
      (SExpr.lit 2) = ((2:Nat) : ℂ) := by simp only [SExpr.evalF]
  rw [SExpr.evalF, hshr, hlit2, toI_natCast, toI_natCast,
    if_neg (by norm_num : ¬ (((2:Nat):ℤ) = 0)),
    show Int.emod (((x / 2^m : Nat)):ℤ) (((2:Nat)):ℤ) = ((((x / 2^m) % 2 : Nat)):ℤ) from
      (Int.natCast_mod _ _).symm,
    bitv_eq]
  exact Int.cast_natCast _

/-- the `xorLow` body, off the parse (`rfl` against `lkDefs`). -/
def xorLowBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (SExpr.var "k") (SExpr.lit 0) (SExpr.lit 0)
    ((SExpr.app "xorLow" [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"]).add
      (((SExpr.lit 2).pow ((SExpr.var "k").sub (SExpr.lit 1))).mul
        ((SExpr.app "bit" [SExpr.var "x", (SExpr.var "k").sub (SExpr.lit 1)]).xor
          (SExpr.app "bit" [SExpr.var "y", (SExpr.var "k").sub (SExpr.lit 1)]))))

theorem find_xorLowBody : lkDefs.find? (fun p => p.1 == "xorLow")
    = some ("xorLow", { params := ["k","x","y"], body := xorLowBody }) := rfl

theorem xorLow_app_of_body (n F : Nat) (c : Ctx) (a1 a2 a3 : SExpr) (x z : Nat)
    (h1 : SExpr.evalF lkDefs F c a1 = ((n:Nat):ℂ))
    (h2 : SExpr.evalF lkDefs F c a2 = ((x:Nat):ℂ))
    (h3 : SExpr.evalF lkDefs F c a3 = ((z:Nat):ℂ))
    (hbody : ∀ c2 : Ctx, c2.lookupVar "k" = ((n:Nat):ℂ) → c2.lookupVar "x" = ((x:Nat):ℂ) →
      c2.lookupVar "y" = ((z:Nat):ℂ) →
      SExpr.evalF lkDefs F c2 xorLowBody = ((xorLowN n x z : Nat):ℂ)) :
    SExpr.evalF lkDefs (F+1) c (.app "xorLow" [a1, a2, a3]) = ((xorLowN n x z : Nat):ℂ) := by
  rw [SExpr.evalF, find_xorLowBody]
  simp only [List.map_cons, List.map_nil, h1, h2, h3]
  exact hbody _ rfl rfl rfl

/-- ★★★★★★ **THE RECURSIVE `define` `xorLow`, EVALUATED AT A SYMBOLIC WIDTH.**  ⚠ `SExpr.evalF` is
    FUEL-BOUNDED, so the width is bounded by the fuel: `n + 1 ≤ F`.  At the corpus fuel `64` this
    is `W ≤ 63`; the top-level call spends one more, so `W ≤ 62`. -/
theorem xorLow_body : ∀ (n F : Nat), n + 1 ≤ F → ∀ (c : Ctx) (x z : Nat),
    c.lookupVar "k" = ((n:Nat):ℂ) → c.lookupVar "x" = ((x:Nat):ℂ) →
    c.lookupVar "y" = ((z:Nat):ℂ) →
    SExpr.evalF lkDefs F c xorLowBody = ((xorLowN n x z : Nat):ℂ) := by
  intro n
  induction n with
  | zero =>
      intro F _ c x z hk _ _
      rw [xorLowBody, SExpr.evalF]
      have hl : SExpr.evalF lkDefs F c (SExpr.var "k") = ((0:Nat):ℂ) := by
        simp only [SExpr.evalF]; exact hk
      have hr : SExpr.evalF lkDefs F c (SExpr.lit 0) = ((0:Nat):ℂ) := by
        simp only [SExpr.evalF]
      rw [hl, hr, if_pos (by simp [cmpHolds])]
      simp only [SExpr.evalF, xorLowN]
  | succ m ih =>
      intro F hF c x z hk hx hy
      obtain ⟨F2, rfl⟩ : ∃ F2, F = F2 + 1 := ⟨F - 1, by omega⟩
      have hF2 : m + 1 ≤ F2 := by omega
      have hl : SExpr.evalF lkDefs (F2+1) c (SExpr.var "k") = (((m+1):Nat):ℂ) := by
        simp only [SExpr.evalF]; exact hk
      have hr : SExpr.evalF lkDefs (F2+1) c (SExpr.lit 0) = ((0:Nat):ℂ) := by
        simp only [SExpr.evalF]
      have hdec : ∀ G, SExpr.evalF lkDefs G c ((SExpr.var "k").sub (SExpr.lit 1))
          = ((m:Nat):ℂ) := by
        intro G
        simp only [SExpr.evalF, hk]
        push_cast
        ring
      have hxv : ∀ G, SExpr.evalF lkDefs G c (SExpr.var "x") = ((x:Nat):ℂ) := by
        intro G; simp only [SExpr.evalF]; exact hx
      have hyv : ∀ G, SExpr.evalF lkDefs G c (SExpr.var "y") = ((z:Nat):ℂ) := by
        intro G; simp only [SExpr.evalF]; exact hy
      have hA : SExpr.evalF lkDefs (F2+1) c
          (SExpr.app "xorLow" [(SExpr.var "k").sub (SExpr.lit 1), SExpr.var "x", SExpr.var "y"])
          = ((xorLowN m x z : Nat):ℂ) :=
        xorLow_app_of_body m F2 c _ _ _ x z (hdec F2) (hxv F2) (hyv F2)
          (fun c2 h1 h2 h3 => ih F2 hF2 c2 x z h1 h2 h3)
      have hbx : SExpr.evalF lkDefs (F2+1) c
          (SExpr.app "bit" [SExpr.var "x", (SExpr.var "k").sub (SExpr.lit 1)])
          = (((if x.testBit m then 1 else 0 : Nat)) : ℂ) :=
        bit_app F2 c _ _ x m (hxv F2) (hdec F2)
      have hbz : SExpr.evalF lkDefs (F2+1) c
          (SExpr.app "bit" [SExpr.var "y", (SExpr.var "k").sub (SExpr.lit 1)])
          = (((if z.testBit m then 1 else 0 : Nat)) : ℂ) :=
        bit_app F2 c _ _ z m (hyv F2) (hdec F2)
      have hpow : SExpr.evalF lkDefs (F2+1) c ((SExpr.lit 2).pow ((SExpr.var "k").sub (SExpr.lit 1)))
          = ((2 ^ m : Nat) : ℂ) := by
        simp only [SExpr.evalF, hdec (F2+1)]
        exact pow2_cast m
      rw [xorLowBody, SExpr.evalF, hl, hr,
        if_neg (by
          simp only [cmpHolds, decide_eq_true_eq, Nat.cast_zero]
          exact_mod_cast Nat.succ_ne_zero m), SExpr.evalF, hA, SExpr.evalF,
        hpow, SExpr.evalF, hbx, hbz, toN_natCast, toN_natCast, cast_mul, cast_add, xorLowN]

#print axioms xorLowN_testBit
#print axioms bit_app
#print axioms xorLow_body

/-! ### §3b THE BASIS ASSIGNMENT A `wrapW e` WRITES, AT A SYMBOLIC `d` AND `W`

★ the generic analogue of `SegCohD2Run.wrapW_at`, which is the same statement with `d = W = 2`
substituted and the five wires written as numerals. -/

theorem writeBits_bandOf_hit' (a n v i : Nat) (h : a ≤ i ∧ i < a + n) (f : BasisFn) :
    writeBits (bandOf a n) v f i = Nat.testBit v (i - a) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, t < n ∧ i = a + t := ⟨i - a, by omega, by omega⟩
  rw [writeBits_bandOf_hit a n v t ht f]
  congr 1
  omega

/-- the assignment: address `av` on `[0,d)`, word `pv` on `[2d, 2d+W)`, ancillas `|0⟩` on `[d,2d)`,
    control `cv` on the single wire `2d+W`, everything else `|0⟩`. -/
def segBasisAt (d W av pv cv : Nat) : BasisFn := fun i =>
  if i < d then Nat.testBit av i
  else if 2*d ≤ i ∧ i < 2*d + W then Nat.testBit pv (i - 2*d)
  else if i = 2*d + W then Nat.testBit cv 0
  else false

section Basis
variable (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat)

theorem wrapW_basis (e : SExpr) (i : Nat) :
    basisOf lkDefs 64 (cKG d W sl ss tf jy ju g j) (SegCohD2Run.wrapW e) (fun _ => false) i
      = segBasisAt d W j (toN (SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) e)) ju i := by
  have hkv : toN (SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) (SExpr.var "k")) = j := by
    simp only [SExpr.evalF, lv_k]; exact toN_natCast j
  have huv : toN (SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) (SExpr.var "u")) = ju := by
    simp only [SExpr.evalF, lv_u]; exact toN_natCast ju
  simp only [SegCohD2Run.wrapW, basisOf, addr_wires, pos_wires, anc_wires, ctl_wires, hkv, huv]
  rcases Nat.lt_or_ge i d with h1 | h1
  · rw [writeBits_bandOf_miss (2*d+W) 1 ju i _ (by omega),
      foldConst_notMem false (bandOf d d) _ i (fun hm => absurd ((mem_bandOf d d i).mp hm) (by omega)),
      writeBits_bandOf_miss (2*d) W _ i _ (by omega),
      writeBits_bandOf_hit' 0 d j i ⟨by omega, by omega⟩]
    simp only [segBasisAt, if_pos h1, Nat.sub_zero]
  · rcases Nat.lt_or_ge i (2*d) with h2 | h2
    · rw [writeBits_bandOf_miss (2*d+W) 1 ju i _ (by omega),
        foldConst_mem false (bandOf d d) _ i ((mem_bandOf d d i).mpr ⟨by omega, by omega⟩)]
      simp only [segBasisAt, if_neg (by omega : ¬ (i < d)),
        if_neg (by omega : ¬ (2*d ≤ i ∧ i < 2*d + W)), if_neg (by omega : ¬ (i = 2*d + W))]
    · rcases Nat.lt_or_ge i (2*d + W) with h3 | h3
      · rw [writeBits_bandOf_miss (2*d+W) 1 ju i _ (by omega),
          foldConst_notMem false (bandOf d d) _ i
            (fun hm => absurd ((mem_bandOf d d i).mp hm) (by omega)),
          writeBits_bandOf_hit' (2*d) W _ i ⟨by omega, by omega⟩]
        simp only [segBasisAt, if_neg (by omega : ¬ (i < d)),
          if_pos (⟨by omega, by omega⟩ : 2*d ≤ i ∧ i < 2*d + W)]
      · rcases Nat.lt_or_ge i (2*d + W + 1) with h4 | h4
        · have hi : i = 2*d + W := by omega
          subst hi
          rw [writeBits_bandOf_hit' (2*d+W) 1 ju (2*d+W) ⟨by omega, by omega⟩]
          simp only [segBasisAt, if_neg (by omega : ¬ (2*d + W < d)),
            if_neg (by omega : ¬ (2*d ≤ 2*d + W ∧ 2*d + W < 2*d + W)), if_pos (rfl : 2*d+W = 2*d+W),
            Nat.sub_self]
          simp
        · rw [writeBits_bandOf_miss (2*d+W) 1 ju i _ (by omega),
            foldConst_notMem false (bandOf d d) _ i
              (fun hm => absurd ((mem_bandOf d d i).mp hm) (by omega)),
            writeBits_bandOf_miss (2*d) W _ i _ (by omega),
            writeBits_bandOf_miss 0 d j i _ (by omega)]
          simp only [segBasisAt, if_neg (by omega : ¬ (i < d)),
            if_neg (by omega : ¬ (2*d ≤ i ∧ i < 2*d + W)), if_neg (by omega : ¬ (i = 2*d + W))]

end Basis

#print axioms wrapW_basis

/-! ### §3c ★★★★★★ THE DATA OPERATOR — THE FOLD OF `CX`s THE BITS OF `T` NAME

★ At a CONSTANT table this collapses to a single `CX`; that collapse is what the shipped
`lkSeg_spec_side_generic` hard-codes. -/

/-- `∏_{i < m, T bit i set} CX (ctl, pb+i)` — the QROM write of one table entry `z`, controlled on
    the block's own control wire. -/
noncomputable def cxFold (dim ctl pb z : Nat) : Nat → Square dim
  | 0     => 1
  | m + 1 => (if Nat.testBit z m then uc_eval (BaseUCom.CNOT ctl (pb + m) : BaseUCom dim) else 1)
               * cxFold dim ctl pb z m

theorem cxFold_zero (dim ctl pb z : Nat) : cxFold dim ctl pb z 0 = 1 := rfl

theorem cxFold_succ (dim ctl pb z m : Nat) :
    cxFold dim ctl pb z (m + 1)
      = (if Nat.testBit z m then uc_eval (BaseUCom.CNOT ctl (pb + m) : BaseUCom dim) else 1)
          * cxFold dim ctl pb z m := rfl

/-- ★★★★★★ **THE FOLD'S BASIS ACTION.**  Flip pos wire `pb+i` by the control bit exactly where
    `z` has bit `i` set; leave everything else alone. -/
theorem cxFold_basis (dim ctl pb z : Nat) (hctl : ctl < dim) :
    ∀ (m : Nat), pb + m ≤ dim → ¬ (pb ≤ ctl ∧ ctl < pb + m) → ∀ f : BasisFn,
      cxFold dim ctl pb z m * f_to_vec dim f
        = f_to_vec dim (fun w => if (pb ≤ w ∧ w < pb + m) ∧ Nat.testBit z (w - pb)
                                  then xor (f w) (f ctl) else f w) := by
  intro m
  induction m with
  | zero =>
      intro _ _ f
      rw [cxFold_zero, Matrix.one_mul]
      exact f_to_vec_congr dim _ _ (fun i _ => by simp)
  | succ m ih =>
      intro hdim hne f
      have hIH := ih (by omega) (by omega) f
      have hcne : ctl ≠ pb + m := by omega
      have hlt : pb + m < dim := by omega
      rw [cxFold_succ, Matrix.mul_assoc, hIH]
      set gm : BasisFn := fun w => if (pb ≤ w ∧ w < pb + m) ∧ Nat.testBit z (w - pb)
                                    then xor (f w) (f ctl) else f w with hgm
      have hgctl : gm ctl = f ctl := by simp only [hgm]; rw [if_neg (by omega)]
      have hgtgt : gm (pb + m) = f (pb + m) := by simp only [hgm]; rw [if_neg (by omega)]
      by_cases hb : Nat.testBit z m
      · rw [if_pos hb, f_to_vec_CNOT_proved dim ctl (pb + m) gm hctl hlt hcne]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        by_cases hi : i = pb + m
        · subst hi
          rw [update_eq, hgctl, hgtgt, if_pos ⟨⟨by omega, by omega⟩, by
            rw [show pb + m - pb = m from by omega]; exact hb⟩]
        · rw [update_neq _ _ _ _ hi]
          simp only [hgm]
          by_cases hin : (pb ≤ i ∧ i < pb + m) ∧ Nat.testBit z (i - pb)
          · rw [if_pos hin, if_pos ⟨⟨by omega, by omega⟩, hin.2⟩]
          · rw [if_neg hin, if_neg (by
              rintro ⟨⟨ha, hbb⟩, hc⟩
              exact hin ⟨⟨ha, by omega⟩, hc⟩)]
      · rw [if_neg hb, Matrix.one_mul]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        simp only [hgm]
        by_cases hin : (pb ≤ i ∧ i < pb + m) ∧ Nat.testBit z (i - pb)
        · rw [if_pos hin, if_pos ⟨⟨by omega, by omega⟩, hin.2⟩]
        · rw [if_neg hin, if_neg (by
            rintro ⟨⟨ha, hbb⟩, hc⟩
            rcases Nat.lt_or_ge i (pb + m) with h | h
            · exact hin ⟨⟨ha, h⟩, hc⟩
            · have : i = pb + m := by omega
              subst this
              rw [show pb + m - pb = m from by omega] at hc
              exact hb hc)]

theorem testBit_one_succ (m : Nat) : Nat.testBit 1 (m+1) = false := by
  have h : Nat.testBit 1 (m+1) = (1 / 2^(m+1) % 2 == 1) := by
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  have h2 : (1:Nat) < 2^(m+1) := by
    have he : (2:Nat)^(m+1) = 2 * 2^m := by rw [pow_succ]; ring
    have h3 : 1 ≤ 2^m := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [h, Nat.div_eq_of_lt h2]
  rfl

/-- ★ **AT `T ≡ 1` THE FOLD IS THE SINGLE `CNOT (ctlW, posBase)`** — the operator the shipped
    conjunct 2 hard-codes.  (`W ≥ 1`, else there is no pos wire at all.) -/
theorem cxFold_one_is_cnot (dim ctl pb : Nat) :
    ∀ (m : Nat), 1 ≤ m →
      cxFold dim ctl pb 1 m = uc_eval (BaseUCom.CNOT ctl pb : BaseUCom dim)
  | 0,     h => absurd h (by omega)
  | 1,     _ => by
      rw [cxFold_succ, cxFold_zero, Matrix.mul_one, if_pos (by decide : Nat.testBit 1 0 = true)]
      norm_num
  | m + 2, _ => by
      rw [cxFold_succ, if_neg (by rw [testBit_one_succ]; exact Bool.false_ne_true),
        Matrix.one_mul, cxFold_one_is_cnot dim ctl pb (m+1) (by omega)]

/-- ★ **AT `T ≡ 0` THE FOLD IS THE IDENTITY** — no bit of the table entry is set. -/
theorem cxFold_zero_table (dim ctl pb : Nat) : ∀ (m : Nat), cxFold dim ctl pb 0 m = 1
  | 0     => rfl
  | m + 1 => by
      rw [cxFold_succ, if_neg (by simp), Matrix.one_mul, cxFold_zero_table dim ctl pb m]

#print axioms cxFold_basis
#print axioms cxFold_one_is_cnot

/-! ### §3d THE SPEC STATES, AT A SYMBOLIC `d`, `W` AND AN ARBITRARY (Nat-valued) TABLE -/

theorem segBasisAt_pos (d W av pv cv w : Nat) (h : 2*d ≤ w ∧ w < 2*d + W) :
    segBasisAt d W av pv cv w = Nat.testBit pv (w - 2*d) := by
  unfold segBasisAt
  rw [if_neg (by omega), if_pos h]

theorem segBasisAt_ctl (d W av pv cv : Nat) :
    segBasisAt d W av pv cv (2*d + W) = Nat.testBit cv 0 := by
  unfold segBasisAt
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem segBasisAt_off_pos (d W av pv pv' cv i : Nat) (h : ¬ (2*d ≤ i ∧ i < 2*d + W)) :
    segBasisAt d W av pv cv i = segBasisAt d W av pv' cv i := by
  unfold segBasisAt
  by_cases h1 : i < d
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_neg h, if_neg h]

/-- ★ `u < 2` IS LOAD-BEARING: the block's control band is ONE wire, so the circuit can only see
    `testBit u 0` — and only at `u < 2` does `u · T[k]` agree with "`T[k]`, gated on that bit". -/
theorem mul_testBit_of_lt_two (u v t : Nat) (h : u < 2) :
    Nat.testBit (u * v) t = (Nat.testBit v t && Nat.testBit u 0) := by
  interval_cases u <;> simp

theorem mul_map_sum (n : Nat) (U : Square n) (a : Nat → ℂ) (F : Nat → BasisFn) :
    ∀ (l : List Nat),
      U * ((l.map (fun j => a j • f_to_vec n (F j))).sum)
        = (l.map (fun j => a j • (U * f_to_vec n (F j)))).sum
  | []     => by simp
  | j :: t => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul,
        mul_map_sum n U a F t]

section Assembly
variable (d W sl ss : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ) (jy ju : Nat) (g : ℕ → ℂ)

theorem cKG_unfold (j : Nat) :
    (segCtxAtG d W sl ss tf jy ju g).withVar "k" ((j:Nat):ℂ) = cKG d W sl ss tf jy ju g j := rfl

theorem nK_generic :
    toN (SExpr.evalF lkDefs 64 (segCtxAtG d W sl ss tf jy ju g)
      ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 ^ d := by
  simp only [SExpr.evalF,
    show (segCtxAtG d W sl ss tf jy ju g).lookupVar "d" = ((d:Nat):ℂ) from rfl]
  exact toN_pow2 d

theorem alphaCoef (j : Nat) :
    SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) (SExpr.amp "α" (.var "k")) = g j := by
  simp only [SExpr.evalF, lv_k, toN_natCast, lam_alpha]

theorem yE_val (j : Nat) :
    toN (SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) (SExpr.var "y")) = jy := by
  simp only [SExpr.evalF, lv_y]
  exact toN_natCast jy

/-- ★★★★★★ **`xorLow(W, y, u·T[tOff+base+k])` AT A SYMBOLIC `W` AND AN ARBITRARY TABLE.**
    ⚠ `W + 2 ≤ 64` is the FUEL BOUND: `xorLow` is a recursive `define` and `SExpr.evalF` spends
    one unit per level plus one on the top-level call. -/
theorem xorE_val (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) (j : Nat) :
    toN (SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) SegCohD2Run.xorE)
      = xorLowN W jy (ju * tv j) := by
  have hWv : SExpr.evalF lkDefs 63 (cKG d W sl ss tf jy ju g j) (SExpr.var "W")
      = ((W:Nat):ℂ) := by simp only [SExpr.evalF, lv_W]
  have hyv : SExpr.evalF lkDefs 63 (cKG d W sl ss tf jy ju g j) (SExpr.var "y")
      = ((jy:Nat):ℂ) := by simp only [SExpr.evalF, lv_y]
  have harg : SExpr.evalF lkDefs 63 (cKG d W sl ss tf jy ju g j)
      (SExpr.mul (.var "u")
        (SExpr.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "k"))))
      = ((ju * tv j : Nat):ℂ) := by
    simp only [SExpr.evalF, lv_u, lv_tOff, lv_base, lv_k, cast_add, toN_natCast, la_T]
    rw [show (0 + 0 + j) = j from by omega, htf j, cast_mul]
  have htop : SExpr.evalF lkDefs 64 (cKG d W sl ss tf jy ju g j) SegCohD2Run.xorE
      = ((xorLowN W jy (ju * tv j) : Nat):ℂ) :=
    xorLow_app_of_body W 63 (cKG d W sl ss tf jy ju g j) _ _ _ jy (ju * tv j) hWv hyv harg
      (fun c2 h1 h2 h3 => xorLow_body W 63 (by omega) c2 jy (ju * tv j) h1 h2 h3)
  rw [htop]
  exact toN_natCast _

theorem preBasis_eq (j : Nat) :
    basisOf lkDefs 64 (cKG d W sl ss tf jy ju g j) SegCohD2Run.preW (fun _ => false)
      = segBasisAt d W j jy ju :=
  funext (fun i => by rw [SegCohD2Run.preW, wrapW_basis, yE_val])

theorem postBasis_eq (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) (j : Nat) :
    basisOf lkDefs 64 (cKG d W sl ss tf jy ju g j) SegCohD2Run.postW (fun _ => false)
      = segBasisAt d W j (xorLowN W jy (ju * tv j)) ju :=
  funext (fun i => by
    rw [SegCohD2Run.postW, wrapW_basis, xorE_val d W sl ss tf tv jy ju g htf hW j])

/-- the `assumes` state, normalised: `Σ_{k<2^d} α(k) · |k⟩|y⟩|0⟩|u⟩`. -/
theorem inVec_nf_generic :
    Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegPre
      = ((List.range (2^d)).map
          (fun j => g j • f_to_vec (2*d + W + 2^d) (segBasisAt d W j jy ju))).sum := by
  rw [Assertion.toVec, SegCohD2.lkSegPre_ket, SegCohD2Run.preKet_pin,
    SegCohD2Run.toVec_sumBasis lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) "k" _ "α" _
      SegCohD2Run.preW SegCohD2Run.preW_isBasis (2^d)
      (nK_generic d W sl ss tf jy ju g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [cKG_unfold, alphaCoef, preBasis_eq, mul_one]

/-- the `ensures` state, normalised — the pos band carries `xorLow(W, y, u·T[k])`, which DEPENDS
    ON `k`. -/
theorem outVec_nf_generic (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet
      = ((List.range (2^d)).map
          (fun j => g j • f_to_vec (2*d + W + 2^d)
            (segBasisAt d W j (xorLowN W jy (ju * tv j)) ju))).sum := by
  rw [SegCohD2Run.postKet_pin,
    SegCohD2Run.toVec_sumBasis lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) "k" _ "α" _
      SegCohD2Run.postW SegCohD2Run.postW_isBasis (2^d)
      (nK_generic d W sl ss tf jy ju g)]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [cKG_unfold, alphaCoef, postBasis_eq d W sl ss tf tv jy ju g htf hW, mul_one]

/-- ★★★★★★★ **TERM `k` OF THE `ensures` IS TERM `k` OF THE `assumes`, MOVED BY THE FOLD OF `CX`s
    THE BITS OF `T[tOff+base+k]` NAME.**  This is the honest replacement for the shipped conjunct
    2's single `CNOT`: the operator is `k`-DEPENDENT. -/
theorem segTerm_is_cxFold (hju : ju < 2) (j : Nat) :
    cxFold (2*d + W + 2^d) (2*d + W) (2*d) (tv j) W
        * f_to_vec (2*d + W + 2^d) (segBasisAt d W j jy ju)
      = f_to_vec (2*d + W + 2^d) (segBasisAt d W j (xorLowN W jy (ju * tv j)) ju) := by
  have hp : 1 ≤ 2^d := Nat.one_le_pow d 2 (by norm_num)
  rw [cxFold_basis (2*d + W + 2^d) (2*d + W) (2*d) (tv j) (by omega) W (by omega) (by omega)]
  refine f_to_vec_congr _ _ _ (fun i _ => ?_)
  by_cases hin : 2*d ≤ i ∧ i < 2*d + W
  · rw [segBasisAt_pos d W j (xorLowN W jy (ju * tv j)) ju i hin,
      segBasisAt_pos d W j jy ju i hin, segBasisAt_ctl d W j jy ju, xorLowN_testBit,
      decide_eq_true (show i - 2*d < W by omega), Bool.true_and,
      mul_testBit_of_lt_two ju (tv j) (i - 2*d) hju]
    cases hb : Nat.testBit (tv j) (i - 2*d)
    · simp
    · simp [hin.1, hin.2]
  · rw [if_neg (by rintro ⟨h1, _⟩; exact hin h1)]
    exact segBasisAt_off_pos d W j jy _ ju i hin

/-- ★★★★★★★ **CONJUNCT 2, AT A SYMBOLIC `d`, `W` AND AN ARBITRARY Nat-VALUED TABLE.**
    The `ensures` state is the `assumes` state with EACH TERM moved by ITS OWN `T`-determined
    fold of `CX`s. -/
theorem outVec_is_dataFold_generic (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (hju : ju < 2) :
    Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet
      = ((List.range (2^d)).map
          (fun j => g j • (cxFold (2*d + W + 2^d) (2*d + W) (2*d) (tv j) W
            * f_to_vec (2*d + W + 2^d) (segBasisAt d W j jy ju)))).sum := by
  rw [outVec_nf_generic d W sl ss tf tv jy ju g htf hW]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [segTerm_is_cxFold d W tv jy ju hju j]

/-- ★★★★★★ **AND AT A CONSTANT TABLE THE FOLD LEAVES THE SUM** — one operator applied to the whole
    `assumes` state, which is the SHAPE the shipped conjunct 2 asserts. -/
theorem outVec_is_one_op_at_constant_table (htf : ∀ k, tf k = ((tv k : Nat):ℂ))
    (hW : W + 2 ≤ 64) (hju : ju < 2) (t0 : Nat) (hc : ∀ j, j < 2^d → tv j = t0) :
    Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet
      = cxFold (2*d + W + 2^d) (2*d + W) (2*d) t0 W
          * Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegPre := by
  rw [inVec_nf_generic d W sl ss tf jy ju g, mul_map_sum,
    outVec_is_dataFold_generic d W sl ss tf tv jy ju g htf hW hju]
  refine congrArg List.sum (List.map_congr_left (fun j hj => ?_))
  rw [hc j (List.mem_range.mp hj)]

/-- ★★★★★★★ **AND AT `T ≡ 1` THAT ONE OPERATOR IS `uc_eval (CNOT ctlW posBase)`** — the exact
    right-hand side of the shipped `lkSeg_spec_side_generic`'s second conjunct, now derived rather
    than pinned at `d = W = 2`. -/
theorem outVec_is_cnot_generic (htf : ∀ k, tf k = ((tv k : Nat):ℂ))
    (hW : W + 2 ≤ 64) (hW1 : 1 ≤ W) (hju : ju < 2) (hc : ∀ j, j < 2^d → tv j = 1) :
    Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet
      = uc_eval (BaseUCom.CNOT (2*d + W) (2*d) : BaseUCom (2*d + W + 2^d))
          * Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g)
              (2*d + W + 2^d) lkSegPre := by
  rw [outVec_is_one_op_at_constant_table d W sl ss tf tv jy ju g htf hW hju 1 hc,
    cxFold_one_is_cnot (2*d + W + 2^d) (2*d + W) (2*d) W hW1]

end Assembly

#print axioms xorE_val
#print axioms segTerm_is_cxFold
#print axioms outVec_is_dataFold_generic
#print axioms outVec_is_one_op_at_constant_table
#print axioms outVec_is_cnot_generic

/-! ## §4 ★★★★★★★ THE CORRECTED RESIDUAL 2, AND THE CONTROLS

⚠ NAMING: nothing here is `_correct`.  `lkSeg_spec_side_generic'_holds` is generic in `d`, `W`,
`T`, `y`, `u`, `α` and in the two layout slack parameters, but it still carries three hypotheses —
`T` Nat-valued, `W + 2 ≤ 64` (the evaluator's fuel), `u < 2` (the block's OWN binder bound) — and
the layout itself is the packed one (`posStride = 1`).  §4b exhibits a model of the whole bundle. -/

/-- ⚠ **THE CORRECTED RESIDUAL 2.**  Conjunct 1 is unchanged.  Conjunct 2 replaces the shipped
    `= uc_eval (CNOT ct tg) * assumes` — which is a `T ≡ 1` statement — by the per-address form:
    term `k` of the `ensures` is term `k` of the `assumes` moved by `cxFold (T[k])`. -/
def lkSeg_spec_side_generic' (d W sl ss : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
    (jy ju : Nat) (g : ℕ → ℂ) : Prop :=
  restWires (2*d + W + 2^d) (Ket.wires lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) lkSegKet)
      = recBand (2*d + W + 1) d
    ∧ Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet
        = ((List.range (2^d)).map (fun j =>
            g j • (cxFold (2*d + W + 2^d) (2*d + W) (2*d) (tv j) W
              * f_to_vec (2*d + W + 2^d) (segBasisAt d W j jy ju)))).sum

/-- ★★★★★★★ **AND IT HOLDS — AT EVERY DEPTH, EVERY WORD WIDTH WITHIN THE FUEL, AND EVERY
    Nat-VALUED TABLE.** -/
theorem lkSeg_spec_side_generic'_holds (d W sl ss : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
    (jy ju : Nat) (g : ℕ → ℂ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (hju : ju < 2) :
    lkSeg_spec_side_generic' d W sl ss tf tv jy ju g :=
  ⟨lkSeg_restWires_generic d W sl ss tf jy ju g,
   outVec_is_dataFold_generic d W sl ss tf tv jy ju g htf hW hju⟩

/-! ### §4a THE CONTROLS — the generic proof REPROVES the two shipped `d = 2` facts -/

/-- ★★★★★★ **CONTROL 1 — `SegCohD2Run.outVec_is_cnot`, REPROVED FROM THE GENERIC MACHINERY.**
    ★ and STRICTLY STRONGER: the shipped statement also assumes `jy < 4`; the generic derivation
    shows that bound is not needed — only `ju < 2` is (the `ctlW` band is ONE wire). -/
theorem outVec_is_cnot_via_generic (jy ju : Nat) (hju : ju < 2) (g : ℕ → ℂ) :
    outVec jy ju g = uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * inVec jy ju g := by
  have h2 := outVec_is_cnot_generic 2 2 2 0 (fun _ => ((1:Nat):ℂ)) (fun _ => 1) jy ju g
    (fun _ => rfl) (by norm_num) (by norm_num) hju (fun _ _ => rfl)
  rw [segCtxAtG_is_ctxAt jy ju g] at h2
  exact h2

/-- ★★★★★★★ **CONTROL 2 — THE SHIPPED `SegCohGeneric.lkSeg_spec_side_generic` AT ITS `d = 2`
    POINT, PROVED FROM THE GENERIC RESULTS.**  Same `Prop`, same context, same numerals as
    `SegCohGeneric.lkSeg_spec_side_generic_at_d2` — so §2 and §3 are about the shipped obligation
    and not a lookalike of it. -/
theorem lkSeg_spec_side_generic_at_d2_via_generic (jy ju : Nat) (hju : ju < 2) (g : ℕ → ℂ) :
    SegCohGeneric.lkSeg_spec_side_generic (ctxAt jy ju g) 10 7 2 6 4 := by
  refine ⟨?_, ?_⟩
  · have h1 := lkSeg_restWires_generic 2 2 2 0 (fun _ => ((1:Nat):ℂ)) jy ju g
    rw [segCtxAtG_is_ctxAt jy ju g] at h1
    exact h1
  · exact outVec_is_cnot_via_generic jy ju hju g

/-! ### §4b ANTI-VACUITY, AND WHY THE SHIPPED CONJUNCT 2 CANNOT BE THE GENERAL FORM -/

/-- ⚠⚠ **THE `ensures` MOVES DIFFERENT ADDRESSES BY DIFFERENT OPERATORS.**  At `W = 2`, `u = 1`,
    `y = 0`, table entry `1` writes pos wire `0` and table entry `2` writes pos wire `1`.  So the
    single-`CNOT` right-hand side of the shipped conjunct 2 cannot hold at a table taking both
    values — which is exactly what `SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table`
    records on the CIRCUIT side. -/
theorem xorLowN_is_address_dependent :
    xorLowN 2 0 (1 * 1) = 1 ∧ xorLowN 2 0 (1 * 2) = 2 := by
  constructor <;> decide

theorem cxFold_targets_differ :
    (Nat.testBit 1 0, Nat.testBit 1 1) = (true, false)
      ∧ (Nat.testBit 2 0, Nat.testBit 2 1) = (false, true) := by decide

/-- ★ **THE WHOLE HYPOTHESIS BUNDLE OF `lkSeg_spec_side_generic'_holds` HAS A MODEL AT A
    NON-CONSTANT TABLE** — every conjunct satisfied by a CONCRETE instance, with `T` provably not
    constant on the block's window, so the statement is not secretly the constant-table one.
    (`lkSeg_spec_side_generic_at_d2_via_generic` is the second witness, at the REAL corpus point.) -/
theorem lkSeg_spec_side_generic'_has_a_nonconstant_model :
    ∃ (d W sl ss : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ) (jy ju : Nat) (g : ℕ → ℂ),
      (∀ k, tf k = ((tv k : Nat):ℂ)) ∧ W + 2 ≤ 64 ∧ ju < 2
        ∧ (¬ ∃ t0, ∀ j, j < 2^d → tv j = t0)
        ∧ lkSeg_spec_side_generic' d W sl ss tf tv jy ju g := by
  refine ⟨1, 2, 2, 0, (fun k => ((k + 1 : Nat) : ℂ)), (fun k => k + 1), 0, 1, (fun _ => 1),
    (fun _ => rfl), by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨t0, ht⟩
    have h0 : 1 = t0 := ht 0 (by norm_num)
    have h1 : 2 = t0 := ht 1 (by norm_num)
    omega
  · exact lkSeg_spec_side_generic'_holds 1 2 2 0 _ _ 0 1 _ (fun _ => rfl) (by norm_num)
      (by norm_num)

#print axioms lkSeg_spec_side_generic'_holds
#print axioms outVec_is_cnot_via_generic
#print axioms lkSeg_spec_side_generic_at_d2_via_generic
#print axioms xorLowN_is_address_dependent
#print axioms cxFold_targets_differ
#print axioms lkSeg_spec_side_generic'_has_a_nonconstant_model

/-! ### §4c ⚠⚠ THE SINGLE `CNOT` CARRIES ONE TERM AND NOT THE OTHER — the spec-side twin of
`SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table`, by `decide` on the REAL basis
assignments the `ensures` and the `assumes` write.

Instance: `d = 1`, `W = 2`, `T = [1, 2]`, `y = 0`, `u = 1`; layout `addr = [0,1)`, `anc = [1,2)`,
`pos = [2,4)`, `ctlW = 4`, `dim = 6`.  `uc_eval (CNOT ctlW posBase)` writes pos wire `2`.
Term `k = 0` has table entry `1` and IS carried by it; term `k = 1` has entry `2`, so its write
lands on pos wire `3` and the same `CNOT` misses it. -/

/-- the `CNOT (ctlW, posBase)` image of term `k`'s `assumes` assignment. -/
def cnotImage (d W av jyv cv : Nat) : BasisFn :=
  update (segBasisAt d W av jyv cv) (2*d)
    (xor (segBasisAt d W av jyv cv (2*d)) (segBasisAt d W av jyv cv (2*d + W)))

/-- ✅ term `k = 0` (table entry `1`) IS carried by the single `CNOT`, on both pos wires. -/
theorem cnot_carries_term0_at_a_nonconstant_table :
    (segBasisAt 1 2 0 (xorLowN 2 0 (1 * 1)) 1 2 = cnotImage 1 2 0 0 1 2)
      ∧ (segBasisAt 1 2 0 (xorLowN 2 0 (1 * 1)) 1 3 = cnotImage 1 2 0 0 1 3) := by
  constructor <;> decide

/-- ⚠⚠⚠ …and term `k = 1` (table entry `2`) IS NOT — pos wire `3` disagrees. -/
theorem cnot_misses_term1_at_a_nonconstant_table :
    segBasisAt 1 2 1 (xorLowN 2 0 (1 * 2)) 1 3 = true ∧ cnotImage 1 2 1 0 1 3 = false := by
  constructor <;> decide

/-- ⚠⚠⚠ **SO NO SINGLE `CNOT (ctlW, posBase)` RELATES THE TWO SIDES TERM BY TERM AT A NON-CONSTANT
    TABLE** — which is what the shipped conjunct 2 asserts.  `outVec_is_dataFold_generic` is the
    statement that survives. -/
theorem cnot_does_not_carry_term1_at_a_nonconstant_table :
    segBasisAt 1 2 1 (xorLowN 2 0 (1 * 2)) 1 ≠ cnotImage 1 2 1 0 1 := by
  intro h
  have h3 := congrFun h 3
  rw [(cnot_misses_term1_at_a_nonconstant_table).1,
    (cnot_misses_term1_at_a_nonconstant_table).2] at h3
  exact Bool.noConfusion h3

#print axioms cnot_carries_term0_at_a_nonconstant_table
#print axioms cnot_misses_term1_at_a_nonconstant_table
#print axioms cnot_does_not_carry_term1_at_a_nonconstant_table

/-! ## §5 ⚠ EXACTLY WHAT IS GENERIC HERE, AND WHAT REMAINS PINNED

**GENERIC** (no numeral appears in the statement):
  * the recursion depth `d` — `lkSeg_restWires_generic`, `outVec_is_dataFold_generic`,
    `lkSeg_spec_side_generic'_holds`;
  * the word width `W`, up to the evaluator's fuel (`W + 2 ≤ 64`; `xorLow` is a recursive
    `define` and `SExpr.evalF` is fuel-bounded — this is a REAL bound, not a proof artefact);
  * the TABLE `T`, at any Nat-valued `tv : ℕ → ℕ` — including non-constant ones
    (`lkSeg_spec_side_generic'_has_a_nonconstant_model`);
  * the two layout slack parameters `segLen`, `segStride`, which no band reads;
  * the block's binder instances `y`, `u` and the amplitude family `α`.  ⚠ the `u < 2` bound is
    KEPT — it is the block's own (`∀ u < 2`) and is load-bearing (`mul_testBit_of_lt_two`); the
    `y < 2^W` bound turns out NOT to be needed for either conjunct, which is why
    `outVec_is_cnot_via_generic` is strictly stronger than `SegCohD2Run.outVec_is_cnot`.

**STILL PINNED**, deliberately and visibly:
  * `posStride = 1` and the PACKED layout `addr [0,d) · anc [d,2d) · pos [2d,2d+W) · ctlW = 2d+W ·
    records [cb, cb+2^d-1)` with `cb = 2d+W+1`, `dim = 2d+W+2^d`.  ⚠ NOT cosmetic: at
    `posStride > 1` the `ensures` leaves unnamed GAPS between pos wires and conjunct 1 is FALSE.
    The layout is checked against the corpus by `segCtxG_is_ctx2` / `segCtxAtG_is_ctxAt` (`rfl`).
  * `tOff = base = 0`.  The `.prog` block reads `T[tOff + base + k]`; the generic ctx fixes the
    offset to `0`, so `tv` is the table AS SEEN BY THIS BLOCK, not the whole array.
  * the `DefEnv` is `lkDefs` and the fuel numeral is `64`, exactly as `specTriple` supplies them.

**WHAT THIS FILE DOES NOT DO.**  It is the SPEC side only.  `SegCohGeneric`'s RESIDUAL 1 (the
elaborator at a symbolic `d`: `segChan_is_the_lowering`) is untouched, and so is the circuit-side
`T ≡ 1` restriction — `segChan`'s `d = 0` leaf is still a single `CX`, which
`SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table` shows is a constant-table shape.  Joining
the two at a general table needs `segChan`'s leaf replaced by `cxFold` (the operator built here),
after which `segChan_run` should carry verbatim — its induction never inspects the leaf beyond
`vUg`'s five-gate cancellation, and that cancellation needs only that the two sub-blocks contribute
the SAME involution, which at depth `d+1` they do once the leaf is address-indexed. -/

#print axioms recBand_eq_bandOf
#print axioms writeBits_bandOf_hit
#print axioms writeBits_bandOf_miss
#print axioms segCtxG_is_ctx2
#print axioms segCtxAtG_is_ctxAt
#print axioms cKG_is_cK
#print axioms lkSeg_restWires_generic
#print axioms lkSeg_restWires_generic_at_d2

end FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide
