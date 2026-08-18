/-
  FormalRV.Shor.ProgramAdapters.GE2021.Coset.Anchor
  ─────────────────────────────────────────────────
  CERTIFICATE tier.  THE CROSS-IR COLUMN for the coset-prep arm's leaves, and NOTHING ELSE.

  ⚠ **Refactored.**  This module originally also carried the gadget ASTs and their library anchors,
  which put three obligations in one file and forced any layout or cost column to import the
  `Circ → Gate` bridge just to name a term.  The ASTs and anchors now live in `Coset/Bodies.lean`
  at SYNTAX tier; this file discharges the cross-IR obligation alone.

  Before this module, `grep -rn "coset\|Coset" Shor/ProgramAdapters/` returned NOTHING: the arm's
  entire evidence was `#guard cmp!` over the `partial def flatC` interpreter, which is
  kernel-opaque and creates no declaration.

  ## ⚠ ATTRIBUTION — a plan caution, RESOLVED

  `HANDOFF_GE2021_PLAN.md` note **B-1(a)** asks the reader to "confirm `relocAdder` belongs in a
  GE2021 map at all", observing that `GE2021Paper.lean` never mentions it and that its named
  callers are Gidney-2025 `contig*` gadgets.

  **It does belong.**  Traced from the shipped program this session:

      ge2021FullShor  →  cosetPrepFromZero            (GE2021Paper.lean, factors 1 and 2)
                      →  mulInPlaceConst              (GidneyPrograms.lean:911)
                      →  mulAccConst                  (:903)
                      →  ctrlAddConst                 (:896)   ─┬→ relocAdder  (:884 / :890)
                      →  addConstInto                 (:890)   ─┘

  So `relocAdder` is reachable from `ge2021FullShor` in five steps, through the coset preparation
  that GE2021 main.tex:1008–1010 specifies.  `GE2021Paper.lean` not naming it is a fact about that
  file, not about the program: the coset prep is defined in `GidneyPrograms.lean` and CALLED from
  `GE2021Paper.lean`.  The B-1(a) caution is discharged, and the rest of B-1 (object mismatch, loop
  constructors, contract shape) stands unaffected.

  ## What is proved

  | leaf | fact |
  |---|---|
  | `cuccaroMAJ` / `cuccaroUMA` | the shipped bodies ARE `BQAlgo.cuccaro_MAJ` / `cuccaro_UMA`, by `rfl`, at every argument expression |
  | `cPrepConst` / `cPrepMasked` | `toGate` is `Loop2Contig.prepConst` / `prepMasked`, at every parameter — six finished obligation lemmas about those become available |
  | `relocatedAdderCircuit` | `Gate.tcount = 14·n` — the two-line corollary the plan notes nobody had written |

  ⚠ The last one is a **T-count**, not a Toffoli count.  `Gate` has no Toffoli counter at all
  (`Core/Gate.lean` has `tcount`, `gcount`, `depth` and nothing else) and `Gate.tcount` scores
  `CCX ↦ 7`, so dividing by 7 to recover Toffolis is not licensed by anything in the repo.  The
  Toffoli ledger lives on the `Circ` side (`GateLang.Cost.toff`), and there is provably no bridge
  between them: `toGate` DROPS a `Circ.ctrl` while `costN?` RAISES the gate class under it.

  ## What is NOT proved

  The `cPrepConst`/`cPrepMasked` results are about the LEAVES.  `relocAdder` itself still has no
  `toGate` theorem, and plan note B-1(c) says why: `relocMajChain` and `relocUmaChainRev` use plain
  `forRange` while the repo's chains recurse head-first and tail-first, so neither
  `Equiv.toGate_forRangeH` nor `toGate_forRangeDown` applies.  That is a one-token source edit in
  the frozen layer (`forRange → forRangeH` / `forRangeDown`), which this session did not make.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Coset.Bodies
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircGateBridge
import FormalRV.Shor.ProgramAdapters.Equiv
import FormalRV.Arithmetic.Cuccaro.CuccaroAdderDef
import FormalRV.Arithmetic.Cuccaro.CuccaroFull
import FormalRV.Arithmetic.Adder.ContiguousTransport
import FormalRV.Arithmetic.Adder.RelocatedTransport
import FormalRV.Audit.Gidney2025.Modexp.Loop2.RealModexpLoop2Contig
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.GE2021CosetBodies
open FormalRV.BQAlgo
open FormalRV.Framework (Gate)
open FormalRV.Audit.Gidney2025.RealModexpLoop2Contig (prepConst prepMasked)
open FormalRV.Shor.ProgramAdapters.CircGateBridge (toGate_forRange_fixed)
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.Equiv (foldl_range_stride2 Represents)

set_option autoImplicit false

/-! ## §1. The Cuccaro cells — term-identical to the repo's -/

/-- **★ The shipped MAJ cell IS the repo's `cuccaro_MAJ`**, at every argument expression and every
environment — by `rfl`, because `⨾` is `Circ.seq` and the two terms are literally the same tree
after `toGate` evaluates the indices. -/
theorem majBody_toGate (env : VarEnv) (aE bE cE : GExpr) :
    Circ.toGate env (majBody aE bE cE)
      = cuccaro_MAJ (aE.eval env []) (bE.eval env []) (cE.eval env []) := rfl

/-- **★ …and likewise UMA.** -/
theorem umaBody_toGate (env : VarEnv) (aE bE cE : GExpr) :
    Circ.toGate env (umaBody aE bE cE)
      = cuccaro_UMA (aE.eval env []) (bE.eval env []) (cE.eval env []) := rfl

/-! ## §2. The constant-load leaves

`cPrepConst` writes a classical constant into the addend block with `X`s; `cPrepMasked` writes it
gated by a control wire with `CX`s.  Both appear on the path
`cosetPrepFromZero → mulInPlaceConst → mulAccConst → {ctrlAddConst, addConstInto}`.

⚠ **Name-collision trap.**  `ProgramAdapters.Equiv.cPrepConst` (`:205`) and `cPrepMasked` (`:224`)
are DIFFERENT objects — they read the INTERLEAVED Cuccaro wire `q+2b+2`.  The coset leaves are
contiguous `addBase+i`, and their repo counterparts are `Loop2Contig`'s, which is what is used
here. -/

/-- The accumulate recursion `prepConst` satisfies — `toGate_forRange_fixed`'s `hS`. -/
theorem prepConst_succ (addBase c n : Nat) :
    prepConst addBase c (n + 1)
      = Gate.seq (prepConst addBase c n)
          (if c.testBit n then Gate.X (addBase + n) else Gate.I) := by
  show (List.range (n + 1)).foldl _ Gate.I = _
  rw [List.range_succ, List.foldl_append]
  rfl

theorem prepMasked_succ (ctrlIdx addBase c n : Nat) :
    prepMasked ctrlIdx addBase c (n + 1)
      = Gate.seq (prepMasked ctrlIdx addBase c n)
          (if c.testBit n then Gate.CX ctrlIdx (addBase + n) else Gate.I) := by
  show (List.range (n + 1)).foldl _ Gate.I = _
  rw [List.range_succ, List.foldl_append]
  rfl

/-- **★ `cPrepConst` lowers to `Loop2Contig.prepConst`**, at every parameter.

The two hypotheses say the constant and the base do not read the loop binder.  They are needed
because `cE`/`addBaseE` are arbitrary `GExpr`s here — a caller passing `.var "i"` would falsify the
conclusion — and at the shipped spelling they close by `rfl` (§4). -/
theorem prepConstBody_toGate (env : VarEnv) (addBaseE cE nE : GExpr) (addBase c : Nat)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) :
    Circ.toGate env (prepConstBody addBaseE cE nE)
      = prepConst addBase c (nE.eval env []) := by
  have h : Circ.toGate env (Circ.forRange "i" (.lit 0) nE
      (Circ.ite (GPred.testBit cE (.var "i")) (Circ.X (.add addBaseE (.var "i"))) Circ.skip))
      = prepConst addBase c (nE.eval env [] - (GExpr.lit 0).eval env []) := by
    refine toGate_forRange_fixed env "i" (.lit 0) nE _ (prepConst addBase c)
      (fun k => if c.testBit k then Gate.X (addBase + k) else Gate.I) rfl
      (prepConst_succ addBase c) ?_
    intro k
    show (if (cE.eval (("i", (0 : Nat) + k) :: env) []).testBit
              ((GExpr.var "i").eval (("i", (0 : Nat) + k) :: env) [])
          then Gate.X (addBaseE.eval (("i", (0 : Nat) + k) :: env) []
                        + (GExpr.var "i").eval (("i", (0 : Nat) + k) :: env) [])
          else Gate.I) = _
    rw [haddr k, hc k]
    show (if c.testBit ((0 : Nat) + k) then Gate.X (addBase + ((0 : Nat) + k)) else Gate.I) = _
    rw [Nat.zero_add]
  simpa using h

/-- **★ `cPrepMasked` lowers to `Loop2Contig.prepMasked`**, at every parameter. -/
theorem prepMaskedBody_toGate (env : VarEnv) (ctrlIdxE addBaseE cE nE : GExpr)
    (ctrlIdx addBase c : Nat)
    (hctrl : ∀ k : Nat, ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [] = ctrlIdx)
    (haddr : ∀ k : Nat, addBaseE.eval (("i", (0 : Nat) + k) :: env) [] = addBase)
    (hc : ∀ k : Nat, cE.eval (("i", (0 : Nat) + k) :: env) [] = c) :
    Circ.toGate env (prepMaskedBody ctrlIdxE addBaseE cE nE)
      = prepMasked ctrlIdx addBase c (nE.eval env []) := by
  have h : Circ.toGate env (Circ.forRange "i" (.lit 0) nE
      (Circ.ite (GPred.testBit cE (.var "i"))
        (Circ.CX ctrlIdxE (.add addBaseE (.var "i"))) Circ.skip))
      = prepMasked ctrlIdx addBase c (nE.eval env [] - (GExpr.lit 0).eval env []) := by
    refine toGate_forRange_fixed env "i" (.lit 0) nE _ (prepMasked ctrlIdx addBase c)
      (fun k => if c.testBit k then Gate.CX ctrlIdx (addBase + k) else Gate.I) rfl
      (prepMasked_succ ctrlIdx addBase c) ?_
    intro k
    show (if (cE.eval (("i", (0 : Nat) + k) :: env) []).testBit
              ((GExpr.var "i").eval (("i", (0 : Nat) + k) :: env) [])
          then Gate.CX (ctrlIdxE.eval (("i", (0 : Nat) + k) :: env) [])
                 (addBaseE.eval (("i", (0 : Nat) + k) :: env) []
                   + (GExpr.var "i").eval (("i", (0 : Nat) + k) :: env) [])
          else Gate.I) = _
    rw [haddr k, hc k, hctrl k]
    show (if c.testBit ((0 : Nat) + k)
          then Gate.CX ctrlIdx (addBase + ((0 : Nat) + k)) else Gate.I) = _
    rw [Nat.zero_add]
  simpa using h

/-! ## §3. The relocated adder's T-count -/

/-- **★ `tcount (relocatedAdderCircuit accBase addBase n) = 14·n`** — the corollary the plan notes
nobody had written.  Two lines: relabelling permutes wire indices and cannot change a count.

⚠ A T-COUNT, not a Toffoli count.  See the module header. -/
theorem tcount_relocatedAdderCircuit (accBase addBase n : Nat) :
    Gate.tcount (relocatedAdderCircuit accBase addBase n) = 14 * n := by
  show Gate.tcount (relabelGate _ _) = _
  rw [tcount_relabelGate]
  exact tcount_cuccaro_n_bit_adder_full n accBase

/-! ## §4. Anti-vacuity — the hypotheses are dischargeable, and the objects are not identities -/

/-- The `hbase`-style hypotheses close by `rfl` at the SHIPPED spellings, so §2's theorems are not
about parameters nothing supplies. -/
theorem shipped_prepConst_hyps (env : VarEnv) :
    (∀ k : Nat, (GExpr.var "addBase").eval (("i", (0 : Nat) + k) :: env) []
        = (GExpr.var "addBase").eval env [])
      ∧ (∀ k : Nat, (GExpr.var "c").eval (("i", (0 : Nat) + k) :: env) []
        = (GExpr.var "c").eval env []) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The MAJ cell is not the identity** — it contains a Toffoli. -/
theorem majBody_nonidentity : Circ.toGate [] (majBody (.lit 0) (.lit 1) (.lit 2)) ≠ Gate.I := by
  rw [majBody_toGate]
  exact fun h => Gate.noConfusion h

/-- **`prepConst` really writes the constant** — at `c = 5 = 0b101`, wires `base` and `base+2`
flip and `base+1` does not.  Without this, "lowers to `prepConst`" could be true of an empty
cascade. -/
theorem prepConst_writes_witness :
    Gate.applyNat (prepConst 10 5 3) (fun _ => false) 10 = true
      ∧ Gate.applyNat (prepConst 10 5 3) (fun _ => false) 11 = false
      ∧ Gate.applyNat (prepConst 10 5 3) (fun _ => false) 12 = true := by decide

/-- …and the shipped `cPrepConst` lowers to exactly that cascade — the ∀-parameter theorem applied
at a concrete instance, so it is checked to be inhabited rather than merely well-formed. -/
theorem prepConstBody_toGate_witness :
    Circ.toGate [("addBase", 10), ("c", 5), ("n", 3)]
        (prepConstBody (.var "addBase") (.var "c") (.var "n"))
      = prepConst 10 5 3 :=
  prepConstBody_toGate _ _ _ _ 10 5 (fun _ => rfl) (fun _ => rfl)

/-- **The relocated adder is not free**: `14·n > 0` for `n > 0`, so §3 is not a count of nothing. -/
theorem tcount_relocatedAdderCircuit_pos (accBase addBase n : Nat) (hn : 0 < n) :
    0 < Gate.tcount (relocatedAdderCircuit accBase addBase n) := by
  rw [tcount_relocatedAdderCircuit]
  omega


/-! ## §5. ★★★ `relocAdder` — THE CROSS-IR RESULT, at every parameter

Plan note B-1(c) records this as the arm's one real blocker: `relocMajChain` and `relocUmaChainRev`
use plain `forRange` while the repo's chains recurse head-first (`cuccaro_maj_chain`) and tail-first
(`cuccaro_uma_chain_reverse`), so neither `Equiv.toGate_forRangeH` nor `toGate_forRangeDown`
applies, and the plan's proposed remedy was a one-token EDIT TO THE FROZEN LAYER.

**No edit was needed.**  The obstruction is only to a TERM-level lowering; the obligations that
matter (`relocated_sumCorrect`, `_addendRestored`, `_ancRestored`, `_frame`, `_gap_frame`) are all
stated about `Gate.applyNat`, so an ACTION-level agreement suffices — and at the action level the
`seq` association is irrelevant, because `applyNat (seq a b) = applyNat b ∘ applyNat a` is
associative.

The two halves and why each works:

* **MAJ** — `Equiv.foldl_range_stride2` is exactly the ascending engine.  Taking
  `cell q := relabelGate σ (cuccaro_MAJ q (q+1) (q+2))` and
  `rec m q := relabelGate σ (cuccaro_maj_chain m q)`, its two recursion hypotheses are `rfl`
  because `relabelGate` distributes over `Gate.seq` definitionally.
* **UMA** — needs a DESCENDING twin, because the shipped body hand-encodes descent as `n-1-k` over
  an ascending `forRange`.  `uma_desc_fold` is that twin, ~20 lines, the same induction shape.

The index algebra is NOT re-derived: `relocate_carry` / `_augend` / `_addend`
(`RelocatedTransport.lean:56/:60/:69`) already prove `σ(accBase+2k) = addBase+(k-1)`,
`σ(accBase+2k+1) = accBase+k`, `σ(accBase+2k+2) = addBase+k`, and those land on the shipped body's
cells **exactly**, special case at `k = 0` included.

⚠ Two traps paid for here: the loop binds `k` to `lo.eval + k = 0 + k`, which is NOT defeq to `k`
(plan §8.4); and `simp only [Circ.applyNat]` explodes the goal into a page of `List.find?` (plan
§8.3) — every step below uses `show` instead. -/

/-! ## the expanded MAJ chain, named -/

def majCellX : Circ :=
  Circ.ite (GPred.nonzero (.var "k"))
    (Circ.seq (Circ.CX (.add (.var "addBase") (.var "k")) (.add (.var "accBase") (.var "k")))
      (Circ.seq (Circ.CX (.add (.var "addBase") (.var "k"))
                         (.add (.var "addBase") (.sub (.var "k") (.lit 1))))
        (Circ.CCX (.add (.var "addBase") (.sub (.var "k") (.lit 1)))
                  (.add (.var "accBase") (.var "k"))
                  (.add (.var "addBase") (.var "k")))))
    (Circ.seq (Circ.CX (.var "addBase") (.var "accBase"))
      (Circ.seq (Circ.CX (.var "addBase") (.add (.var "addBase") (.var "n")))
        (Circ.CCX (.add (.var "addBase") (.var "n")) (.var "accBase") (.var "addBase"))))

theorem relocMajX_eq :
    Circ.expand gidneyGadgets 3 (.call "relocMajChain" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM)
      = Circ.forRange "k" (.lit 0) (.var "n") majCellX := rfl

def rEnv (n accBase addBase : Nat) : VarEnv :=
  [("n", n), ("accBase", accBase), ("addBase", addBase)]

noncomputable def majCell (accBase addBase n q : Nat) : Gate :=
  relabelGate (relocate accBase addBase n) (cuccaro_MAJ q (q+1) (q+2))

noncomputable def majRec (accBase addBase n m q : Nat) : Gate :=
  relabelGate (relocate accBase addBase n) (cuccaro_maj_chain m q)

theorem majRec0 (accBase addBase n q : Nat) : majRec accBase addBase n 0 q = Gate.I := rfl

theorem majRecS (accBase addBase n m q : Nat) :
    majRec accBase addBase n (m+1) q
      = Gate.seq (majCell accBase addBase n q) (majRec accBase addBase n m (q+2)) := rfl

theorem majCell_explicit (accBase addBase n q : Nat) :
    majCell accBase addBase n q
      = cuccaro_MAJ (relocate accBase addBase n q) (relocate accBase addBase n (q+1))
          (relocate accBase addBase n (q+2)) := rfl

/-- ★ the per-index cell match, for `k < n`. -/
theorem majCellX_action (n accBase addBase k : Nat) (hk : k < n) (f : Nat → Bool) :
    Circ.applyNat (("k", (0:Nat) + k) :: rEnv n accBase addBase) majCellX f
      = Gate.applyNat (majCell accBase addBase n (accBase + 2*k)) f := by
  rw [majCell_explicit]
  -- ⚠ trap §8.4: the loop binds `k` to `lo.eval + k = 0 + k`, which is NOT defeq to `k`.
  simp only [Nat.zero_add]
  rcases Nat.eq_zero_or_pos k with hk0 | hkp
  · subst hk0
    have e1 : relocate accBase addBase n (accBase + 2*0) = addBase + n := by
      simpa using relocate_carry accBase addBase n
    have e2 : relocate accBase addBase n (accBase + 2*0 + 1) = accBase := by
      simpa using relocate_augend accBase addBase n 0 hk
    have e3 : relocate accBase addBase n (accBase + 2*0 + 2) = addBase := by
      simpa using relocate_addend accBase addBase n 0 hk
    rw [e1, e2, e3]
    rfl
  · have e1 : relocate accBase addBase n (accBase + 2*k) = addBase + (k-1) := by
      have hkk : accBase + 2*k = accBase + 2*(k-1) + 2 := by omega
      rw [hkk, relocate_addend accBase addBase n (k-1) (by omega)]
    have e2 : relocate accBase addBase n (accBase + 2*k + 1) = accBase + k :=
      relocate_augend accBase addBase n k hk
    have e3 : relocate accBase addBase n (accBase + 2*k + 2) = addBase + k :=
      relocate_addend accBase addBase n k hk
    rw [e1, e2, e3]
    have hp : (GPred.nonzero (GExpr.var "k")).eval
        (("k", k) :: rEnv n accBase addBase) = true := by
      show (k != 0) = true
      simp only [bne_iff_ne, ne_eq]
      omega
    show (if (GPred.nonzero (GExpr.var "k")).eval
              (("k", k) :: rEnv n accBase addBase) then _ else _) = _
    rw [hp, if_pos rfl]
    rfl

/-- foldl congruence over list members. -/
theorem foldl_congr_mem {α β : Type} (l : List α) (F G : β → α → β) (b : β)
    (h : ∀ x ∈ l, ∀ acc, F acc x = G acc x) : l.foldl F b = l.foldl G b := by
  induction l generalizing b with
  | nil => rfl
  | cons a as ih =>
      rw [List.foldl_cons, List.foldl_cons, h a (by simp) b]
      exact ih _ (fun x hx acc => h x (by simp [hx]) acc)

/-- ★★ THE MAJ CHAIN: the shipped program acts as the relabelled Cuccaro MAJ chain. -/
theorem relocMaj_action (n accBase addBase : Nat) (f : Nat → Bool) :
    Circ.applyNat (rEnv n accBase addBase)
        (Circ.forRange "k" (.lit 0) (.var "n") majCellX) f
      = Gate.applyNat (majRec accBase addBase n n accBase) f := by
  show (List.range _).foldl
      (fun acc k => Circ.applyNat (("k", (0:Nat) + k) :: rEnv n accBase addBase) majCellX acc) f = _
  have hrange : ((GExpr.var "n").eval (rEnv n accBase addBase)
      - (GExpr.lit 0).eval (rEnv n accBase addBase)) = n := rfl
  rw [hrange]
  rw [foldl_congr_mem (List.range n) _
      (fun acc k => Gate.applyNat (majCell accBase addBase n (accBase + 2*k)) acc) f
      (fun x hx acc => majCellX_action n accBase addBase x (List.mem_range.mp hx) acc)]
  exact foldl_range_stride2
    (fun q g => Gate.applyNat (majCell accBase addBase n q) g)
    (majCell accBase addBase n) (majRec accBase addBase n)
    (fun q => majRec0 accBase addBase n q) (fun m q => majRecS accBase addBase n m q)
    (fun _ _ => rfl) n accBase f

/-! ## the UMA half -/

def umaCellX : Circ :=
  Circ.ite (GPred.nonzero (.sub (.sub (.var "n") (.lit 1)) (.var "k")))
    (Circ.seq
      (Circ.CCX (.add (.var "addBase") (.sub (.sub (.sub (.var "n") (.lit 1)) (.var "k")) (.lit 1)))
                (.add (.var "accBase") (.sub (.sub (.var "n") (.lit 1)) (.var "k")))
                (.add (.var "addBase") (.sub (.sub (.var "n") (.lit 1)) (.var "k"))))
      (Circ.seq
        (Circ.CX (.add (.var "addBase") (.sub (.sub (.var "n") (.lit 1)) (.var "k")))
                 (.add (.var "addBase") (.sub (.sub (.sub (.var "n") (.lit 1)) (.var "k")) (.lit 1))))
        (Circ.CX (.add (.var "addBase") (.sub (.sub (.sub (.var "n") (.lit 1)) (.var "k")) (.lit 1)))
                 (.add (.var "accBase") (.sub (.sub (.var "n") (.lit 1)) (.var "k"))))))
    (Circ.seq (Circ.CCX (.add (.var "addBase") (.var "n")) (.var "accBase") (.var "addBase"))
      (Circ.seq (Circ.CX (.var "addBase") (.add (.var "addBase") (.var "n")))
        (Circ.CX (.add (.var "addBase") (.var "n")) (.var "accBase"))))

theorem relocUmaX_eq :
    Circ.expand gidneyGadgets 3
        (.call "relocUmaChainRev" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM)
      = Circ.forRange "k" (.lit 0) (.var "n") umaCellX := rfl

noncomputable def umaCell (accBase addBase n q : Nat) : Gate :=
  relabelGate (relocate accBase addBase n) (cuccaro_UMA q (q+1) (q+2))

noncomputable def umaRec (accBase addBase n m q : Nat) : Gate :=
  relabelGate (relocate accBase addBase n) (cuccaro_uma_chain_reverse m q)

theorem umaRec0 (accBase addBase n q : Nat) : umaRec accBase addBase n 0 q = Gate.I := rfl

theorem umaRecS (accBase addBase n m q : Nat) :
    umaRec accBase addBase n (m+1) q
      = Gate.seq (umaRec accBase addBase n m (q+2)) (umaCell accBase addBase n q) := rfl

theorem umaCell_explicit (accBase addBase n q : Nat) :
    umaCell accBase addBase n q
      = cuccaro_UMA (relocate accBase addBase n q) (relocate accBase addBase n (q+1))
          (relocate accBase addBase n (q+2)) := rfl

/-- ★ the per-index UMA cell match, at descending index `j = n-1-k`. -/
theorem umaCellX_action (n accBase addBase k : Nat) (hk : k < n) (f : Nat → Bool) :
    Circ.applyNat (("k", (0:Nat) + k) :: rEnv n accBase addBase) umaCellX f
      = Gate.applyNat (umaCell accBase addBase n (accBase + 2*(n-1-k))) f := by
  rw [umaCell_explicit]
  simp only [Nat.zero_add]
  rcases Nat.eq_zero_or_pos (n-1-k) with hj0 | hjp
  · have e1 : relocate accBase addBase n (accBase + 2*(n-1-k)) = addBase + n := by
      rw [hj0]; simpa using relocate_carry accBase addBase n
    have e2 : relocate accBase addBase n (accBase + 2*(n-1-k) + 1) = accBase := by
      rw [hj0]; simpa using relocate_augend accBase addBase n 0 (by omega)
    have e3 : relocate accBase addBase n (accBase + 2*(n-1-k) + 2) = addBase := by
      rw [hj0]; simpa using relocate_addend accBase addBase n 0 (by omega)
    rw [e1, e2, e3]
    have hp : (GPred.nonzero (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.lit 1))
        (GExpr.var "k"))).eval (("k", k) :: rEnv n accBase addBase) = false := by
      show ((n - 1 - k) != 0) = false
      simp only [bne_eq_false_iff_eq]
      omega
    show (if (GPred.nonzero (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.lit 1))
              (GExpr.var "k"))).eval (("k", k) :: rEnv n accBase addBase) then _ else _) = _
    rw [hp, if_neg (by simp)]
    rfl
  · have e1 : relocate accBase addBase n (accBase + 2*(n-1-k)) = addBase + ((n-1-k)-1) := by
      have hkk : accBase + 2*(n-1-k) = accBase + 2*((n-1-k)-1) + 2 := by omega
      rw [hkk, relocate_addend accBase addBase n ((n-1-k)-1) (by omega)]
    have e2 : relocate accBase addBase n (accBase + 2*(n-1-k) + 1) = accBase + (n-1-k) :=
      relocate_augend accBase addBase n (n-1-k) (by omega)
    have e3 : relocate accBase addBase n (accBase + 2*(n-1-k) + 2) = addBase + (n-1-k) :=
      relocate_addend accBase addBase n (n-1-k) (by omega)
    rw [e1, e2, e3]
    have hp : (GPred.nonzero (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.lit 1))
        (GExpr.var "k"))).eval (("k", k) :: rEnv n accBase addBase) = true := by
      show ((n - 1 - k) != 0) = true
      simp only [bne_iff_ne, ne_eq]
      omega
    show (if (GPred.nonzero (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.lit 1))
              (GExpr.var "k"))).eval (("k", k) :: rEnv n accBase addBase) then _ else _) = _
    rw [hp, if_pos rfl]
    rfl

/-- ★ the DESCENDING fold rule. -/
theorem uma_desc_fold (accBase addBase n : Nat) :
    ∀ (m q : Nat) (f : Nat → Bool),
      (List.range m).foldl
          (fun acc k => Gate.applyNat (umaCell accBase addBase n (q + 2*(m-1-k))) acc) f
        = Gate.applyNat (umaRec accBase addBase n m q) f := by
  intro m
  induction m with
  | zero => intro q f; rw [umaRec0]; rfl
  | succ p ih =>
      intro q f
      rw [List.range_succ, List.foldl_append]
      have hcong : (List.range p).foldl
            (fun acc k => Gate.applyNat (umaCell accBase addBase n (q + 2*((p+1)-1-k))) acc) f
          = (List.range p).foldl
            (fun acc k => Gate.applyNat (umaCell accBase addBase n ((q+2) + 2*(p-1-k))) acc) f := by
        refine foldl_congr_mem _ _ _ f (fun x hx acc => ?_)
        have hxp : x < p := List.mem_range.mp hx
        have : q + 2*((p+1)-1-x) = (q+2) + 2*(p-1-x) := by omega
        rw [this]
      rw [hcong, ih (q+2) f]
      show Gate.applyNat (umaCell accBase addBase n (q + 2*((p+1)-1-p)))
            (Gate.applyNat (umaRec accBase addBase n p (q+2)) f) = _
      have hz : q + 2*((p+1)-1-p) = q := by omega
      rw [hz, umaRecS]
      rfl

/-- ★★ THE UMA CHAIN. -/
theorem relocUma_action (n accBase addBase : Nat) (f : Nat → Bool) :
    Circ.applyNat (rEnv n accBase addBase)
        (Circ.forRange "k" (.lit 0) (.var "n") umaCellX) f
      = Gate.applyNat (umaRec accBase addBase n n accBase) f := by
  show (List.range _).foldl
      (fun acc k => Circ.applyNat (("k", (0:Nat) + k) :: rEnv n accBase addBase) umaCellX acc) f = _
  have hrange : ((GExpr.var "n").eval (rEnv n accBase addBase)
      - (GExpr.lit 0).eval (rEnv n accBase addBase)) = n := rfl
  rw [hrange]
  rw [foldl_congr_mem (List.range n) _
      (fun acc k => Gate.applyNat (umaCell accBase addBase n (accBase + 2*(n-1-k))) acc) f
      (fun x hx acc => umaCellX_action n accBase addBase x (List.mem_range.mp hx) acc)]
  exact uma_desc_fold accBase addBase n n accBase f

/-! ## ★★★ THE PRIZE -/

def relocX : Circ :=
  Circ.expand gidneyGadgets 4
    (.call "relocAdder" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM)

theorem relocX_hasCall : relocX.hasCall = false := by decide


theorem relocatedAdderCircuit_split (accBase addBase n : Nat) :
    relocatedAdderCircuit accBase addBase n
      = Gate.seq (majRec accBase addBase n n accBase) (umaRec accBase addBase n n accBase) := rfl

/-- ★★★ The shipped `relocAdder` ACTS as the repo's verified `relocatedAdderCircuit`. -/
theorem relocAdder_represents (n accBase addBase : Nat) :
    Represents (rEnv n accBase addBase) relocX
      (relocatedAdderCircuit accBase addBase n) := by
  intro f
  rw [relocatedAdderCircuit_split]
  show Circ.applyNat _ (Circ.expand gidneyGadgets 3
        (.call "relocUmaChainRev" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM))
      (Circ.applyNat _ (Circ.expand gidneyGadgets 3
        (.call "relocMajChain" [.var "n", .var "accBase", .var "addBase"] MapExpr.idM)) f) = _
  rw [relocMajX_eq, relocUmaX_eq, relocMaj_action, relocUma_action]
  rfl

end FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.umaBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.prepConst_succ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.prepMasked_succ
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.prepConstBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.prepMaskedBody_toGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.tcount_relocatedAdderCircuit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.shipped_prepConst_hyps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majBody_nonidentity
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.prepConst_writes_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.prepConstBody_toGate_witness
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.tcount_relocatedAdderCircuit_pos
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocMajX_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majRec0
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majRecS
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majCell_explicit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.majCellX_action
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.foldl_congr_mem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocMaj_action
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocUmaX_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.umaRec0
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.umaRecS
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.umaCell_explicit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.umaCellX_action
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.uma_desc_fold
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocUma_action
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocX_hasCall
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocatedAdderCircuit_split
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021CosetAnchor.relocAdder_represents
