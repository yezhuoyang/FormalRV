import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeStageP

/-!
# The framed `gPrimes` row as parsed

This module parses the framed `gPrimes` row as `prow` and names its family columns: the family `pfam`, the
`assumes` writer `pIn` and the `ensures` writer `pOut`. It then splits the clauses into their parts and
sorts the callee's clauses at each prime's call context into the caller's per-prime clauses (`loopSrc`) and
its global clauses (`globSrc`). A clause that reads none of the names a call rebinds holds alike at the
caller's and the callee's context (`loopSrc_ok`, `globSrc_ok`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.PrimesFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open OnePrimeFramed (conj holds_conj oprow e3D e3f2 e3f1 eM zs clr clr3 core cwE pW)
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open OnePrimeFramed.Subst (Ag av appFree)

qparmspec_def prow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gPrimes"

/-! ### The columns -/

/-- `accBase + 3·maskBits` -/
def e3mb : SExpr := .add (.var "accBase") (.mul (.lit 3) (.var "maskBits"))

/-- the `assumes` writer: every record clean, the accumulator's first `maskBits` cells `s` -/
def pIn : Writer :=
  ((((((((((((((((((((Writer.ketE (.var "z") (.range .q (.lit 0) (.var "expBase"))).tensor
    (.ketE (.var "y") (.range .q (.var "expBase") eM))).tensor
    (zs eM (.var "dlogBase"))).tensor
    (clr3 (.var "dlogBase") e3D)).tensor
    (clr3 (.add (.var "dlogBase") (.lit 1)) (.add e3D (.lit 1)))).tensor
    (clr3 (.add (.var "dlogBase") (.lit 2)) (.add e3D (.lit 2)))).tensor
    (zs e3D (.var "accBase"))).tensor
    (clr3 (.var "accBase") e3f2)).tensor
    (.ketE (.var "s") (.strided .q (.add (.var "accBase") (.lit 1)) (.add e3mb (.lit 1))
      (.lit 3)))).tensor
    (clr3 (.add e3mb (.lit 1)) (.add e3f2 (.lit 1)))).tensor
    (clr3 (.add (.var "accBase") (.lit 2)) (.add e3f2 (.lit 2)))).tensor
    (zs e3f2 (.var "resBase"))).tensor
    (clr (.var "resBase") (.var "helpBase"))).tensor
    (clr (.var "helpBase") (.var "addrBase"))).tensor
    (clr (.var "addrBase") (.var "ppBase"))).tensor
    (clr (.var "ppBase") (.var "top"))).tensor
    (zs (.var "top") (.var "cb"))).tensor
    (clr (.var "cb") (.add (.var "cb") (cwE (.var "P"))))).tensor
    (zs (.add (.var "cb") (cwE (.var "P"))) (.var "recBase"))).tensor
    (clr (.var "recBase") (.var "recTop"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the `ensures` writer: the last dlog word, the accumulated residue modulo `trunc`, every
record unnamed -/
def pOut : Writer :=
  ((core (.app "dlogAfter" [.var "P", .var "y"])
      (.mod (.add (.var "s") (.app "approxResidue" [.var "P", .var "y"])) (.var "trunc"))).tensor
    (zs (.add (.var "cb") (cwE (.var "P"))) (.var "recBase"))).tensor
    (zs (.var "recTop") (.var "dim"))

/-- the family's amplitude index -/
def pIdx : SExpr :=
  .add (.var "z") (.mul (.pow (.lit 2) (.var "dim")) (.add (.var "y")
    (.mul (.pow (.lit 2) (.var "m")) (.var "s"))))

/-- the row's family: `Σ z < 2^dim . Σ y < 2^m . Σ s < 2^maskBits . α(pIdx) · |w⟩` -/
def pfam (w : Writer) : Ket :=
  .sum "z" (.pow (.lit 2) (.var "dim")) (.sum "y" (.pow (.lit 2) (.var "m"))
    (.sum "s" (.pow (.lit 2) (.var "maskBits")) (.smul (.amp "α" pIdx) (.w w))))

theorem prow_binders : prow.binders = [("α", none)] := rfl
theorem prow_given : prow.given = none := rfl
theorem prow_assumes : prow.assumes = some { ket := pfam pIn } := rfl
theorem prow_ensures : prow.ensures = some { ket := pfam pOut } := rfl
theorem pIn_basis : isBasisWriter pIn = true := rfl
theorem pOut_basis : isBasisWriter pOut = true := rfl

/-! ### Clauses and their parts -/

/-- a bounded quantifier's body -/
def body : SProp' → SProp'
  | .allLt _ _ bo => bo
  | p => p

/-- the number of clauses of a conjunction -/
def nconj : SProp' → Nat
  | .and _ r => nconj r + 1
  | _ => 1

theorem holds_of_conjs (de : DefEnv) (F : Nat) (c : Ctx) :
    ∀ P : SProp', (∀ j < nconj P, SProp'.holds de F c (conj j P)) → SProp'.holds de F c P := by
  intro P
  induction P with
  | and l r _ ihr =>
      intro h
      exact ⟨h 0 (by simp [nconj]), ihr (fun j hj ↦ h (j + 1) (by simp [nconj]; omega))⟩
  | _ => intro h; exact h 0 (by simp [nconj])

/-- a clause that reads none of `S` holds alike at contexts that agree off `S` -/
theorem holds_agree (S : List String) (hS : OnePrimeFramed.Subst.envOK gDefs S = true)
    (F : Nat) (P : SProp') (hok : OnePrimeFramed.Subst.okP gDefs S [] [] P = true) (c1 c2 : Ctx)
    (hag : OnePrimeFramed.Subst.Ag S c1 c2) :
    SProp'.holds gDefs F c1 P ↔ SProp'.holds gDefs F c2 P := by
  have h := OnePrimeFramed.Subst.holds_sbP gDefs S [] [] F
    (fun c1 c2 ↦ OnePrimeFramed.Subst.Ag S c1 c2) hS
    (fun _ _ hi ↦ hi) (fun _ _ _ x t hx ↦ by simp at hx)
    (fun _ _ hi j _ z ↦ hi.withVar j z) P hok c1 c2 hag
  rw [OnePrimeFramed.sbP_nil] at h
  exact h.symm

/-! ### Clauses free of the rebound names and of calls -/

/-- a call-free expression reading no name of `S` evaluates alike at contexts agreeing off `S` -/
theorem evalF_free (de : DefEnv) (fuel : Nat) (S : List String) :
    ∀ e : SExpr, av de S e = true → appFree e = true → ∀ c1 c2 : Ctx, Ag S c1 c2 →
      SExpr.evalF de fuel c1 e = SExpr.evalF de fuel c2 e := by
  intro e
  induction e using SExpr.recAll with
  | var s =>
      intro hf _ c1 c2 h
      simp only [av, Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at hf
      simp only [SExpr.evalF]
      exact h.vars s hf
  | lit n => intro _ _ _ _ _; simp only [SExpr.evalF]
  | pi => intro _ _ _ _ _; simp only [SExpr.evalF]
  | iota => intro _ _ _ _ _; simp only [SExpr.evalF]
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih
  | isqrt a ih | ilog2 a ih | floorE a ih =>
      intro hf hp c1 c2 h
      simp only [av] at hf
      simp only [appFree] at hp
      simp only [SExpr.evalF, ih hf hp c1 c2 h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb =>
      intro hf hp c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [appFree, Bool.and_eq_true] at hp
      simp only [SExpr.evalF, iha hf.1 hp.1 c1 c2 h, ihb hf.2 hp.2 c1 c2 h]
  | idx nm i ih =>
      intro hf hp c1 c2 h
      simp only [av] at hf
      simp only [appFree] at hp
      simp only [SExpr.evalF, ih hf hp c1 c2 h, h.lookupArr]
  | amp nm i _ => intro hf; simp [av] at hf
  | appFun f as x _ _ => intro hf; simp [av] at hf
  | bandRead sp lo hi st ihlo ihhi ihst =>
      intro hf hp c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [appFree, Bool.and_eq_true] at hp
      simp only [SExpr.evalF, ihlo hf.1.1 hp.1.1 c1 c2 h, ihhi hf.1.2 hp.1.2 c1 c2 h,
        ihst hf.2 hp.2 c1 c2 h, h.regs]
  | iteCmp op l r a b ihl ihr iha ihb =>
      intro hf hp c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [appFree, Bool.and_eq_true] at hp
      simp only [SExpr.evalF, ihl hf.1.1.1 hp.1.1.1 c1 c2 h, ihr hf.1.1.2 hp.1.1.2 c1 c2 h,
        iha hf.1.2 hp.1.2 c1 c2 h, ihb hf.2 hp.2 c1 c2 h]
  | sum v bd bo ihbd ihbo =>
      intro hf hp c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [appFree, Bool.and_eq_true] at hp
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z => ihbo hf.2 hp.2 _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf.1 hp.1 c1 c2 h, hbo]
  | prod v bd bo ihbd ihbo =>
      intro hf hp c1 c2 h
      simp only [av, Bool.and_eq_true] at hf
      simp only [appFree, Bool.and_eq_true] at hp
      have hbo : ∀ z : ℂ,
          SExpr.evalF de fuel (c1.withVar v z) bo = SExpr.evalF de fuel (c2.withVar v z) bo :=
        fun z => ihbo hf.2 hp.2 _ _ (h.withVar v z)
      simp only [SExpr.evalF, ihbd hf.1 hp.1 c1 c2 h, hbo]
  | app f as _ => intro _ hp; simp [appFree] at hp

/-- a clause is call-free and reads no name of `S` -/
def okFree (S : List String) : SProp' → Bool
  | .tt => true
  | .ff => true
  | .cmp _ l r => av gDefs S l && appFree l && av gDefs S r && appFree r
  | .not p => okFree S p
  | .and l r => okFree S l && okFree S r
  | .or l r => okFree S l && okFree S r
  | .imp l r => okFree S l && okFree S r
  | .iff l r => okFree S l && okFree S r
  | .allLt _ bd bo => av gDefs S bd && appFree bd && okFree S bo
  | .exLt _ bd bo => av gDefs S bd && appFree bd && okFree S bo
  | .allAmp _ _ => false

/-- such a clause holds alike at contexts agreeing off `S` -/
theorem holds_free (F : Nat) (S : List String) :
    ∀ P : SProp', okFree S P = true → ∀ c1 c2 : Ctx, Ag S c1 c2 →
      (SProp'.holds gDefs F c1 P ↔ SProp'.holds gDefs F c2 P) := by
  intro P
  induction P with
  | tt => intro _ _ _ _; exact Iff.rfl
  | ff => intro _ _ _ _; exact Iff.rfl
  | cmp op l r =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      simp only [SProp'.holds, evalF_free gDefs F S l h.1.1.1 h.1.1.2 c1 c2 hag,
        evalF_free gDefs F S r h.1.2 h.2 c1 c2 hag]
  | not p ih => intro h c1 c2 hag; exact not_congr (ih h c1 c2 hag)
  | and l r ihl ihr =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      exact and_congr (ihl h.1 c1 c2 hag) (ihr h.2 c1 c2 hag)
  | or l r ihl ihr =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      exact or_congr (ihl h.1 c1 c2 hag) (ihr h.2 c1 c2 hag)
  | imp l r ihl ihr =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      exact imp_congr (ihl h.1 c1 c2 hag) (ihr h.2 c1 c2 hag)
  | iff l r ihl ihr =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      exact iff_congr (ihl h.1 c1 c2 hag) (ihr h.2 c1 c2 hag)
  | allLt v bd bo ih =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      simp only [SProp'.holds, evalF_free gDefs F S bd h.1.1 h.1.2 c1 c2 hag]
      exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ ih h.2 _ _ (hag.withVar v _)
  | exLt v bd bo ih =>
      intro h c1 c2 hag
      simp only [okFree, Bool.and_eq_true] at h
      simp only [SProp'.holds, evalF_free gDefs F S bd h.1.1 h.1.2 c1 c2 hag]
      exact exists_congr fun k ↦ and_congr_right fun _ ↦ ih h.2 _ _ (hag.withVar v _)
  | allAmp a bo _ => intro h; simp [okFree] at h

/-! ### One prime's call context -/

/-- the `k`-th prime's values: the loop index and the prime's record base bound -/
def vk (u : String → Nat) (k : Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update u "i" k) "cb" (u "cb" + k * pW u)

/-- the `k`-th prime's call context -/
def ck (c : Ctx) (u : String → Nat) (k : Nat) : Ctx :=
  (c.withVar "i" (k : ℂ)).withVar "cb" ((u "cb" + k * pW u : Nat) : ℂ)

theorem ck_values (c : Ctx) (u : String → Nat) (hu : ∀ s, c.lookupVar s = (u s : ℂ)) (k : Nat) :
    ∀ s, (ck c u k).lookupVar s = (vk u k s : ℂ) :=
  bind_values _ _ (bind_values c u hu "i" k) "cb" _

theorem vk_ne (u : String → Nat) (k : Nat) (s : String) (h : s ∉ ["i", "cb"]) :
    vk u k s = u s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [vk, Symbolic.Env.update, ite_eq_right h.1, ite_eq_right h.2]

theorem vk_i (u : String → Nat) (k : Nat) : vk u k "i" = k := by
  simp only [vk, Symbolic.Env.update]; rfl

theorem vk_cb (u : String → Nat) (k : Nat) : vk u k "cb" = u "cb" + k * pW u := by
  simp only [vk, Symbolic.Env.update]; rfl

theorem pW_vk (u : String → Nat) (k : Nat) : pW (vk u k) = pW u := by
  simp [pW, OnePrimeFramed.l2W, HoareLoop3Coherent.spanN, HoareUnloop3RecordSource.fourthWidth, OnePrimeFramed.u3W,
    HoareLoop1LookupContract.recordStride, vk, Symbolic.Env.update]

theorem ag_glob (c : Ctx) (u : String → Nat) (k : Nat) :
    OnePrimeFramed.Subst.Ag ["i", "cb"] (ck c u k) c := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
  simp only [ck, lookupVar_withVar, ite_eq_right (Ne.symm hs.2),
    ite_eq_right (Ne.symm hs.1)]

theorem ag_loop (c : Ctx) (u : String → Nat) (k : Nat) :
    OnePrimeFramed.Subst.Ag ["cb"] (ck c u k) (c.withVar "i" (k : ℂ)) := by
  refine ⟨fun s hs ↦ ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  simp only [ck, lookupVar_withVar, ite_eq_right (Ne.symm hs)]

theorem envOK_loop : OnePrimeFramed.Subst.envOK gDefs ["cb"] = true := by decide

/-! ### Which caller clause each callee clause is -/

theorem nconj_op : nconj oprow.requires = 57 := rfl
theorem nconj_p : nconj prow.requires = 48 := rfl

/-- the per-prime clause's parts -/
abbrev B41 : SProp' := body (conj 41 prow.requires)
abbrev B42 : SProp' := body (conj 42 prow.requires)
abbrev B45 : SProp' := body (conj 45 prow.requires)

theorem c41 : conj 41 prow.requires = .allLt "i" (.var "P") B41 := rfl
theorem c42 : conj 42 prow.requires = .allLt "i" (.var "P") B42 := rfl
theorem c45 : conj 45 prow.requires = .allLt "i" (.var "P") B45 := rfl

/-- the callee clauses read at a prime of the caller's per-prime clauses -/
def loopSrc : List (Nat × SProp') :=
  [(0, conj 0 B41), (1, conj 1 B41), (2, conj 2 B41), (3, conj 3 B41), (4, conj 4 B41),
    (27, conj 5 B41), (28, conj 6 B41), (29, conj 7 B41), (30, B42),
    (50, conj 0 B45), (51, conj 1 B45), (52, conj 2 B45), (53, conj 3 B45), (54, conj 4 B45),
    (55, conj 5 B45)]

/-- the callee clauses that are the caller's global clauses -/
def globSrc : List (Nat × Nat) :=
  [(5, 7), (6, 8), (7, 11), (8, 12), (9, 13), (10, 14), (11, 15), (12, 0), (13, 1), (14, 2),
    (15, 4), (16, 5), (17, 6), (18, 10), (19, 16), (20, 17), (21, 18), (22, 19), (23, 20),
    (26, 24), (31, 25), (32, 26), (33, 27), (34, 28), (35, 29), (36, 30), (37, 31), (38, 32),
    (39, 33), (40, 34), (41, 35), (42, 36), (48, 40), (49, 44)]

theorem loopSrc_eq : ∀ p ∈ loopSrc, conj p.1 oprow.requires = p.2 := by
  intro p hp
  simp only [loopSrc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem globSrc_eq : ∀ p ∈ globSrc, conj p.1 oprow.requires = conj p.2 prow.requires := by
  intro p hp
  simp only [globSrc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

theorem loopSrc_ok : ∀ p ∈ loopSrc, OnePrimeFramed.Subst.okP gDefs ["cb"] [] [] p.2 = true := by
  decide

theorem globSrc_ok : ∀ p ∈ globSrc, okFree ["i", "cb"] (conj p.2 prow.requires) = true := by
  decide

end FormalRV.Audit.Gidney2025.PrimesFramed
