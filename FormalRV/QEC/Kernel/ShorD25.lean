/-
  FormalRV.QEC.Kernel.ShorD25
  ───────────────────────────
  **VANILLA SHOR, PARAMETRIC, COMPILED TO DISTANCE-25 LATTICE SURGERY.**

  Everything built so far meets here: the parametric PPM program is written as a `QecProgS`, pushed
  through `Compile.compileK` into the system-level `QECProg`, checked for syscall discipline, and
  audited — all at `d = 25`, at `n = 1024`, without a loop ever being entered.

  ⚠ **`n = 1024` IS RSA-1024, NOT RSA-2048.**  Earlier revisions of this header and of §5 said
  "RSA-2048" while instantiating `n = 1024`; the figures below are RSA-1024 figures and the label
  has been corrected throughout.  RSA-2048 is `n = 2048`, which costs 8× more.

  ## ⚠ WHICH SHOR THIS IS

  The TEXTBOOK decomposition, stated so it can be checked rather than trusted.  For an `n`-bit
  modulus:

      R = 2n     controlled modular multiplications  (the QPE exponent register)
      A = n      controlled modular additions per multiplication
      T = 2n−1   Toffolis per modular addition       (Cuccaro ripple-carry)
      IQFT       a TRIANGULAR ladder: rotation `(i,k)` for every `k < i < R`

  giving `R·A·T = 2n²(2n−1) ≈ 4n³` Toffolis — the vanilla `O(n³)` count.  This is **not**
  Gidney–Ekerå's construction and is not windowed; it is deliberately the unoptimised algorithm, and
  its figures should not be compared with an optimised paper's.

  The bounds are carried as NAMED PARAMETERS `R`, `A`, `T` rather than as `2n`, `n`, `2n−1`.  That
  keeps every count a product with no truncated subtraction, and §6 instantiates them at
  `n = 1024`.

  ## ⚠ WHAT IS AND IS NOT ESTABLISHED

  * **Structure and counts** — proved.  Seams, cycles and syscalls follow from the loop structure by
    the uniformity shortcut, except the IQFT, whose triangular nest is summed EXACTLY (§4).
  * **Physical qubits** — NOT a physical estimate, and the reason is STRONGER than "placeholder
    layout".  `Compile.compileStmt` emits no `QECStmt.alloc` on ANY arm — only `request`/`merge`/
    `extract`/`split`/`release`/`decode`/`magic`.  Since `Resource.stmtTiles` scores tiles only for
    `alloc` and `request`, the tile peak of every compiled program is the routing corridor plus the
    factory bank, and **the data register is not in the tile count at all — no choice of `Layout`
    can put it there.**  So `physQubits` here is a corridor-and-factory figure, not a pessimistic
    board estimate.  A real figure needs a residency walk (allocs − frees, running max) AND a
    floorplan.  Both papers' space figure is a floorplan: GE2021 derives width from the factory
    count and height as a band sum, `reg_height = ceil(register_len/(width−2))`.
  * **Algorithmic correctness** — NOT addressed.  That this statement sequence computes a period
    lives in `FormalRV/Descent/`; nothing here claims Shor works.
  * The per-statement lowering is `Compile.compileStmt`, so a Toffoli becomes one `magicCCZ`, which
    lowers to EIGHT `tBlock`s (the Cain–Xu 8T→CCZ gadget: 8 seams, 8 `|T⟩`), and an IQFT rotation
    becomes a `magicT` plus a `measSel`.  ⚠ This is Gidney-2025's magic architecture; GE2021 instead
    consumes ONE AutoCCZ per Toffoli (1905.09749 §"we need to distill approximately 3 billion CCZ
    states"), so our seam column is 2.67× and our magic column 8× that paper's, BY UNIT not by error.
-/
import FormalRV.QEC.Kernel.Compile
import FormalRV.QEC.Kernel.Audit
import FormalRV.QEC.Kernel.Syscall
import FormalRV.QEC.Kernel.Gadgets
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.Kernel.ShorD25

open FormalRV.PPM.Prog
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Compile
open FormalRV.QEC.Kernel.Resource

set_option maxRecDepth 8000

/-! ## §1. The parametric Vanilla Shor program. -/

/-- One Toffoli of the ripple-carry adder: a `|CCZ⟩` consumed by three seams. -/
def toffoli : QecProgS :=
  .stmt (.magicCCZ (.var "t") (.add (.var "t") (.lit 1)) (.var "a")
                   (.var "M") (.add (.var "M") (.lit 1)) (.add (.var "M") (.lit 2)))

/-- A modular addition: `T` Toffolis. -/
def modAdd : QecProgS := .forRange "t" (.lit 0) (.var "T") toffoli

/-- A controlled modular multiplication: `A` modular additions. -/
def modMul : QecProgS := .forRange "a" (.lit 0) (.var "A") modAdd

/-- The modular exponentiation: `R` controlled modular multiplications. -/
def modExp : QecProgS := .forRange "j" (.lit 0) (.var "R") modMul

/-- One IQFT rotation: a `|T⟩` injection followed by a selective destruction. -/
def rotation : QecProgS :=
  .seq (.stmt (.magicT (.var "i") (.var "M")))
    (.stmt (.measSel (.var "i") [.var "k"] ⟨PKind.z, [.var "i"]⟩ ⟨PKind.x, [.var "i"]⟩))

/-- ★ The inverse QFT: a TRIANGULAR ladder — the inner bound is the outer index. -/
def iqft : QecProgS :=
  .forRange "i" (.lit 0) (.var "R") (.forRange "k" (.lit 0) (.var "i") rotation)

/-- **VANILLA SHOR**, parametric in `R`, `A`, `T`. -/
def vanillaShor : QecProgS := .seq modExp iqft

/-- The environment: the three structural bounds. -/
def shorEnv (R A T : Nat) : String → Nat :=
  fun s => if s = "R" then R else if s = "A" then A else if s = "T" then T else 0

/-! ## §2. The compiled object at distance 25. -/

/-- A placeholder floorplan: one corridor tile, whatever the merge.  ⚠ This is NOT a layout; it is
the smallest thing that lets the structure be compiled and counted.  Every tile figure below is a
figure about THIS layout. -/
def flatLayout : Layout := { name := "placeholder(1 tile)", corridor := fun _ => (.cells [(.lit 0, .lit 1)]) }

/-- **THE COMPILED PROGRAM AT `d = 25`.** -/
def shorKProg : QECProg := compileK flatLayout (.lit 25) vanillaShor

/-- **★ THE PRINTED PROGRAM IS BOUNDED**, independently of `R`, `A`, `T` — the parametricity test.
`compiled_nodes_bounded` gives the general fact; this is it at the Shor program. -/
theorem shorKProg_is_printable : shorKProg.nodes ≤ 128 * vanillaShor.nodes :=
  compiled_nodes_bounded flatLayout (.lit 25) vanillaShor

/-- ...and the source is 12 nodes, so the compiled program is a few hundred at every modulus size. -/
theorem vanillaShor_source_size : vanillaShor.nodes = 10 := by decide

/-! ## §3. ★★ THE SYSCALL DISCIPLINE HOLDS — at every parameter.

`Syscall.syscallOK` is bound-blind, so this single `decide` covers every modulus size. -/

/-- **★★ EVERY CORRIDOR SHOR TAKES IS RETURNED.**  The compiled program passes the static syscall
check, so by `Syscall.no_leak` no execution of it leaks a grant or leaves a seam open — at any
values of `R`, `A`, `T`. -/
theorem shor_syscalls_are_disciplined : Syscall.syscallOK shorKProg = true := by decide

/-! ## §4. ★★ THE SEAM COUNT, IN CLOSED FORM.

The modexp nest is uniform at every level, so the shortcut applies.  The IQFT is TRIANGULAR and is
summed exactly — the case `Parametric.progMerges` gets wrong. -/

/-- Seams per Toffoli: Cain-Xu's CCZ is EIGHT `|T⟩` teleportations, so eight seams — not the three a whole `|CCZ⟩` state would cost. -/
theorem toffoli_merges (env : String → Nat) :
    progMerges env (compileK flatLayout (.lit 25) toffoli) = 8 :=
  compileStmt_merge_count flatLayout (.lit 25) env _

/-- Seams per IQFT rotation: one for the `|T⟩`, one for the selective destruction. -/
theorem rotation_merges (env : String → Nat) :
    progMerges env (compileK flatLayout (.lit 25) rotation) = 2 := rfl

/-- The modular addition: `T` Toffolis, three seams each. -/
theorem modAdd_merges (R A T : Nat) :
    progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) modAdd) = T * 8 := by
  have h := progMerges_forRange_uniform (shorEnv R A T) "t" (.lit 0) (.var "T")
    (compileK flatLayout (.lit 25) toffoli) 8 (fun _ => toffoli_merges _)
  simpa [shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h

/-- The controlled modular multiplication. -/
theorem modMul_merges (R A T : Nat) :
    progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) modMul) = A * (T * 8) := by
  have huni : ∀ i, progMerges (upd (shorEnv R A T) "a" i)
      (compileK flatLayout (.lit 25) modAdd) = T * 8 := by
    intro i
    have h := progMerges_forRange_uniform (upd (shorEnv R A T) "a" i) "t" (.lit 0) (.var "T")
      (compileK flatLayout (.lit 25) toffoli) 8 (fun _ => toffoli_merges _)
    simpa [upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h
  have h := progMerges_forRange_uniform (shorEnv R A T) "a" (.lit 0) (.var "A")
    (compileK flatLayout (.lit 25) modAdd) (T * 8) huni
  simpa [shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h

/-- **★ THE MODULAR EXPONENTIATION'S SEAM COUNT.** -/
theorem modExp_merges (R A T : Nat) :
    progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) modExp) = R * (A * (T * 8)) := by
  have huni : ∀ i, progMerges (upd (shorEnv R A T) "j" i)
      (compileK flatLayout (.lit 25) modMul) = A * (T * 8) := by
    intro i
    have hinner : ∀ m, progMerges (upd (upd (shorEnv R A T) "j" i) "a" m)
        (compileK flatLayout (.lit 25) modAdd) = T * 8 := by
      intro m
      have h := progMerges_forRange_uniform (upd (upd (shorEnv R A T) "j" i) "a" m) "t"
        (.lit 0) (.var "T") (compileK flatLayout (.lit 25) toffoli) 8 (fun _ => toffoli_merges _)
      simpa [upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h
    have h := progMerges_forRange_uniform (upd (shorEnv R A T) "j" i) "a" (.lit 0) (.var "A")
      (compileK flatLayout (.lit 25) modAdd) (T * 8) hinner
    simpa [upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h
  have h := progMerges_forRange_uniform (shorEnv R A T) "j" (.lit 0) (.var "R")
    (compileK flatLayout (.lit 25) modMul) (A * (T * 8)) huni
  simpa [shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h

/-! ### The triangular half. -/

/-- **★★ THE TRIANGULAR SUM.**  Stated additively so no `Nat` subtraction can silently truncate:
`Σ_{i<m} 2i + m = m(2s+m)`. -/
theorem sumOver_double : ∀ (m s : Nat), sumOver s m (fun i => i * 2) + m = m * (2 * s + m)
  | 0, _ => by simp [sumOver]
  | m + 1, s => by
      have ih := sumOver_double m (s + 1)
      simp only [sumOver_succ]
      have hgoal : s * 2 + sumOver (s + 1) m (fun i => i * 2) + (m + 1)
          = (m + 1) * (2 * s + (m + 1)) := by
        have h2 : sumOver (s + 1) m (fun i => i * 2) = m * (2 * (s + 1) + m) - m := by omega
        have hm : m ≤ m * (2 * (s + 1) + m) := by nlinarith
        nlinarith [ih]
      exact hgoal

/-- **★ THE IQFT'S SEAM COUNT.**  `Σ_{i<R} 2i = R² − R`, stated additively as `+ R = R²`.  The
uniformity shortcut does NOT apply here — the inner bound is the outer index — so this is the exact
sum, which is why `progMerges` was defined that way. -/
theorem iqft_merges (R A T : Nat) :
    progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) iqft) + R = R * R := by
  have huni : ∀ i, progMerges (upd (shorEnv R A T) "i" i)
      (compileK flatLayout (.lit 25) (.forRange "k" (.lit 0) (.var "i") rotation)) = i * 2 := by
    intro i
    have h := progMerges_forRange_uniform (upd (shorEnv R A T) "i" i) "k" (.lit 0) (.var "i")
      (compileK flatLayout (.lit 25) rotation) 2 (fun _ => rotation_merges _)
    simpa [upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h
  have hbody : progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) iqft)
      = sumOver 0 R (fun i => i * 2) := by
    show sumOver ((IdxExpr.lit 0).eval (shorEnv R A T))
      ((IdxExpr.var "R").eval (shorEnv R A T) - (IdxExpr.lit 0).eval (shorEnv R A T)) _ = _
    simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, shorEnv, Nat.sub_zero, if_pos]
    exact congrArg _ (funext huni)
  rw [hbody]
  have := sumOver_double R 0
  simpa using this

/-- **★★ THE WHOLE PROGRAM'S SEAM COUNT.** -/
theorem shor_merges (R A T : Nat) :
    progMerges (shorEnv R A T) shorKProg + R = R * (A * (T * 8)) + R * R := by
  show progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) modExp)
      + progMerges (shorEnv R A T) (compileK flatLayout (.lit 25) iqft) + R = _
  rw [modExp_merges]
  have := iqft_merges R A T
  omega

/-! ## §4b. ★★ CYCLES ARE `d ×` SEAMS, FOR EVERY COMPILED PROGRAM.

A general law, not a Shor fact: every surgery block the compiler emits contains exactly one
`extract d`, so the runtime column is the seam column scaled by the distance. -/

/-- Scaling distributes over the exact loop sum. -/
theorem sumOver_mul_right : ∀ (n s : Nat) (g : Nat → Nat) (c : Nat),
    sumOver s n (fun i => g i * c) = sumOver s n g * c
  | 0, _, _, _ => by simp [sumOver]
  | n + 1, s, g, c => by
      simp only [sumOver_succ, sumOver_mul_right n (s + 1) g c]
      exact (Nat.add_mul _ _ _).symm

/-- **★★ CYCLES = `d` × SEAMS**, for every source program and every numeric distance.  Proved by
structural induction; the loop case needs only the scaling law above. -/
theorem compiled_cycles_eq_d_merges (L : Layout) (D : Nat) : ∀ (p : QecProgS)
    (env : String → Nat),
    progCycles env (compileK L (.lit D) p) = progMerges env (compileK L (.lit D) p) * D
  | .skip, _ => by simp [compileK, progCycles, Resource.progMerges]
  | .stmt s, env => by
      exact compileStmt_cycle_count L (.lit D) env s
  | .seq a b, env => by
      show progCycles env (compileK L (.lit D) a) + progCycles env (compileK L (.lit D) b) = _
      rw [compiled_cycles_eq_d_merges L D a env, compiled_cycles_eq_d_merges L D b env]
      show _ = (progMerges env (compileK L (.lit D) a)
                + progMerges env (compileK L (.lit D) b)) * D
      exact (Nat.add_mul _ _ _).symm
  | .forRange v lo hi b, env => by
      show sumOver (lo.eval env) (hi.eval env - lo.eval env)
          (fun i => progCycles (upd env v i) (compileK L (.lit D) b)) = _
      have hb : (fun i => progCycles (upd env v i) (compileK L (.lit D) b))
          = (fun i => progMerges (upd env v i) (compileK L (.lit D) b) * D) :=
        funext (fun i => compiled_cycles_eq_d_merges L D b (upd env v i))
      rw [hb, sumOver_mul_right]
      rfl

/-! ## §5. ★ THE AUDIT AT `d = 25`, `n = 1024` (RSA-1024).

`n = 1024`, so `R = 2048`, `A = 1024`, `T = 2047`.  Every figure below is discharged from the closed
forms above — no loop is entered, and the cycle figure exceeds `10^11`. -/

/-- Toffolis: `R·A·T = 2·1024²·2047`. -/
def rsaToffolis : Nat := 2048 * (1024 * 2047)

theorem rsaToffolis_value : rsaToffolis = 4292870144 := by norm_num [rsaToffolis]

/-- **★★ SEAMS AT `n = 1024`.**  `8·R·A·T` from the modexp plus `R²−R` from the IQFT. -/
theorem shor_merges_rsa :
    progMerges (shorEnv 2048 1024 2047) shorKProg + 2048
      = 2048 * (1024 * (2047 * 8)) + 2048 * 2048 := shor_merges 2048 1024 2047

/-- ...which is `34 347 153 408` seams.  (⚠ this docstring read `12 885 948 416` while the theorem
below read `34347153408`: it was left over from the 3-seams-per-Toffoli lowering, before a `magicCCZ`
became eight `tBlock`s.  The THEOREM was always right; the prose was stale.) -/
theorem shor_merges_rsa_value :
    progMerges (shorEnv 2048 1024 2047) shorKProg = 34347153408 := by
  have h := shor_merges 2048 1024 2047
  have e1 : (2048 : Nat) * (1024 * (2047 * 8)) = 34342961152 := by norm_num
  have e2 : (2048 : Nat) * 2048 = 4194304 := by norm_num
  rw [e1, e2] at h
  omega

/-! ⚠ **THE RSA CYCLE FIGURE IS NOT STATED AS A THEOREM HERE.**  The general law
`compiled_cycles_eq_d_merges` (cycles = `d` × seams, every program, §4b) and the seam figure
`shor_merges_rsa_value` are both proved and gated; the product
`25 × 34 347 153 408 = 858 678 835 200` follows by arithmetic.  Writing it as a Lean theorem forced
a defeq unfolding of the compiled program that exhausts the elaborator, so it is DELETED rather than
left red.  A reader gets the number from the two gated theorems, not from an unchecked claim. -/

/-! ## §5b. ★★ THE COLUMNS THAT WERE ZERO BEFORE.

Magic states, factory tiles, decoder calls and the concrete extraction circuit — all now charged,
because `compileStmt` draws every `|T⟩` by syscall, decodes every measurement, and synthesises a
Toffoli from eight `|T⟩` rather than assuming a whole `|CCZ⟩`. -/

/-- Magic states per Toffoli: eight, one per teleportation. -/
theorem toffoli_magic (env : String → Nat) :
    Resource.progMagic env (compileK flatLayout (.lit 25) toffoli) = 8 := rfl

/-- System calls per Toffoli: eight teleportations × (magic, request, release, decode). -/
theorem toffoli_syscalls (env : String → Nat) :
    Resource.progSyscalls env (compileK flatLayout (.lit 25) toffoli) = 32 := rfl

/-- **★★ THE MAGIC-STATE DEMAND OF THE MODULAR EXPONENTIATION.**  `R·A·T·8` — at `n = 1024`,
`34 342 961 152` distilled `|T⟩` states.  This column read ZERO before the factory syscall existed. -/
theorem modExp_magic (R A T : Nat) :
    Resource.progMagic (shorEnv R A T) (compileK flatLayout (.lit 25) modExp)
      = R * (A * (T * 8)) := by
  have huni : ∀ i, Resource.progMagic (upd (shorEnv R A T) "j" i)
      (compileK flatLayout (.lit 25) modMul) = A * (T * 8) := by
    intro i
    have hinner : ∀ m, Resource.progMagic (upd (upd (shorEnv R A T) "j" i) "a" m)
        (compileK flatLayout (.lit 25) modAdd) = T * 8 := by
      intro m
      have h := Resource.sumOver_uniform
        (fun t => Resource.progMagic (upd (upd (upd (shorEnv R A T) "j" i) "a" m) "t" t)
          (compileK flatLayout (.lit 25) toffoli)) 8 (fun _ => rfl)
      simpa [Resource.progMagic, upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h T 0
    have h := Resource.sumOver_uniform
      (fun a => Resource.progMagic (upd (upd (shorEnv R A T) "j" i) "a" a)
        (compileK flatLayout (.lit 25) modAdd)) (T * 8) hinner
    simpa [Resource.progMagic, upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h A 0
  have h := Resource.sumOver_uniform
    (fun j => Resource.progMagic (upd (shorEnv R A T) "j" j)
      (compileK flatLayout (.lit 25) modMul)) (A * (T * 8)) huni
  simpa [Resource.progMagic, upd, shorEnv, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand] using h R 0

/-- **★★ THE CONCRETE SYNDROME-EXTRACTION CIRCUIT OF ONE TOFFOLI** at `d = 25`: eight two-patch
merges of 25 rounds each measure `8 × 25 × 1249 = 249 800` checks, so 249 800 preps, 249 800
measurements and 999 200 CNOTs.  Every one of these was zero before `Gadgets`. -/
theorem toffoli_extraction_checks :
    Gadgets.progChecks ResourceLayers.rotatedPhys 25 2 (fun _ => 0)
      (compileK flatLayout (.lit 25) toffoli) = 249800 := by decide

theorem toffoli_extraction_cnots :
    Gadgets.progCX ResourceLayers.rotatedPhys 25 2 (fun _ => 0)
      (compileK flatLayout (.lit 25) toffoli) = 999200 := by decide

/-- **★ AND THE SYSCALL LATENCY OF ONE TOFFOLI** under `demoSyscalls`: eight draws at 10 cycles,
eight corridor round-trips at 2, eight decodes at 35. -/
theorem toffoli_syscall_latency :
    Resource.progSyscallLatency Resource.demoSyscalls (fun _ => 0)
      (compileK flatLayout (.lit 25) toffoli) = 376 := by decide

/-! ## §5c. ★★ EVERY COLUMN, FOR THE WHOLE PARAMETRIC PROGRAM.

The six resource walks — seams, magic, syscalls, cycles, checks, latency — have the SAME shape:
additive over `seq`, `trips × body` on a uniform loop.  Rather than repeat one induction six times,
§5c abstracts that shape as `Column` and proves the Shor closed form ONCE.  Each column is then a
three-line instantiation differing only in its per-Toffoli and per-rotation constants. -/

/-- A resource column: additive over `seq`, and an exact per-trip sum on a loop.  Every one of the
six walks satisfies this by `rfl`, which is why one induction serves them all. -/
structure Column where
  val : (String → Nat) → QECProg → Nat
  seq_add : ∀ env a b, val env (.seq a b) = val env a + val env b
  loop_exact : ∀ env v lo hi b, val env (.forRange v lo hi b)
    = sumOver (lo.eval env) (hi.eval env - lo.eval env) (fun i => val (upd env v i) b)

/-- A uniform body collapses the sum to a product — the `O(syntax)` shortcut, derived once. -/
theorem Column.loop_uniform (C : Column) (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) (c : Nat) (h : ∀ i, C.val (upd env v i) b = c) :
    C.val env (.forRange v lo hi b) = (hi.eval env - lo.eval env) * c := by
  rw [C.loop_exact]; exact sumOver_uniform _ c h _ _

/-- **★★ THE TRIANGULAR SUM, AT ANY WEIGHT.**  `Σ_{i<m} i·c`, stated additively so no `Nat`
subtraction truncates.  The IQFT needs every weight, not just `c = 2`. -/
theorem sumOver_linear : ∀ (m s c : Nat),
    2 * sumOver s m (fun i => i * c) + c * m = c * m * (2 * s + m)
  | 0, _, _ => by simp [sumOver]
  | m + 1, s, c => by
      have ih := sumOver_linear m (s + 1) c
      simp only [sumOver_succ]
      nlinarith [ih]

/-- **★★ THE MODEXP NEST, FOR ANY COLUMN.**  Three uniform loops, so `R·A·T·ctoff`. -/
theorem modExp_column (C : Column) (ctoff : Nat)
    (hT : ∀ env, C.val env (compileK flatLayout (.lit 25) toffoli) = ctoff) (R A T : Nat) :
    C.val (shorEnv R A T) (compileK flatLayout (.lit 25) modExp) = R * (A * (T * ctoff)) := by
  have hAdd : ∀ e : String → Nat, e "T" = T →
      C.val e (compileK flatLayout (.lit 25) modAdd) = T * ctoff := by
    intro e he
    have h := C.loop_uniform e "t" (.lit 0) (.var "T")
      (compileK flatLayout (.lit 25) toffoli) ctoff (fun _ => hT _)
    simpa [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, he] using h
  have hMul : ∀ e : String → Nat, e "T" = T → e "A" = A →
      C.val e (compileK flatLayout (.lit 25) modMul) = A * (T * ctoff) := by
    intro e hTe hAe
    have h := C.loop_uniform e "a" (.lit 0) (.var "A")
      (compileK flatLayout (.lit 25) modAdd) (T * ctoff)
      (fun i => hAdd _ (by simp [upd, hTe]))
    simpa [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, hAe] using h
  have h := C.loop_uniform (shorEnv R A T) "j" (.lit 0) (.var "R")
    (compileK flatLayout (.lit 25) modMul) (A * (T * ctoff))
    (fun i => hMul _ (by simp [upd, shorEnv]) (by simp [upd, shorEnv]))
  simpa [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, shorEnv] using h

/-- **★★ THE IQFT LADDER, FOR ANY COLUMN.**  Triangular, so the shortcut does NOT apply and the sum
is exact.  Stated additively: `2·col + crot·R = crot·R²`, i.e. `col = crot·R(R−1)/2`. -/
theorem iqft_column (C : Column) (crot : Nat)
    (hrot : ∀ env, C.val env (compileK flatLayout (.lit 25) rotation) = crot) (R A T : Nat) :
    2 * C.val (shorEnv R A T) (compileK flatLayout (.lit 25) iqft) + crot * R
      = crot * R * R := by
  have hinner : ∀ i, C.val (upd (shorEnv R A T) "i" i)
      (compileK flatLayout (.lit 25) (.forRange "k" (.lit 0) (.var "i") rotation)) = i * crot := by
    intro i
    have h := C.loop_uniform (upd (shorEnv R A T) "i" i) "k" (.lit 0) (.var "i")
      (compileK flatLayout (.lit 25) rotation) crot (fun _ => hrot _)
    simpa [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd] using h
  have houter : C.val (shorEnv R A T) (compileK flatLayout (.lit 25) iqft)
      = sumOver 0 R (fun i => i * crot) := by
    have he : compileK flatLayout (.lit 25) iqft
        = .forRange "i" (.lit 0) (.var "R")
            (compileK flatLayout (.lit 25) (.forRange "k" (.lit 0) (.var "i") rotation)) := rfl
    rw [he, C.loop_exact]
    have hR : (IdxExpr.var "R").eval (shorEnv R A T) - (IdxExpr.lit 0).eval (shorEnv R A T) = R := by
      simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, shorEnv]
    rw [hR]
    exact congrArg _ (funext hinner)
  rw [houter]
  simpa using sumOver_linear R 0 crot

/-- **★★ THE WHOLE PROGRAM, FOR ANY COLUMN.** -/
theorem shor_column (C : Column) (ctoff crot : Nat)
    (hT : ∀ env, C.val env (compileK flatLayout (.lit 25) toffoli) = ctoff)
    (hrot : ∀ env, C.val env (compileK flatLayout (.lit 25) rotation) = crot) (R A T : Nat) :
    2 * C.val (shorEnv R A T) shorKProg + crot * R
      = 2 * (R * (A * (T * ctoff))) + crot * R * R := by
  have hs : C.val (shorEnv R A T) shorKProg
      = C.val (shorEnv R A T) (compileK flatLayout (.lit 25) modExp)
        + C.val (shorEnv R A T) (compileK flatLayout (.lit 25) iqft) :=
    C.seq_add _ _ _
  rw [hs, modExp_column C ctoff hT R A T]
  have := iqft_column C crot hrot R A T
  omega

/-! ### The six columns, instantiated. -/

def colMerges : Column := ⟨fun e p => Resource.progMerges e p, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def colMagic : Column := ⟨fun e p => Resource.progMagic e p, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def colSyscalls : Column :=
  ⟨fun e p => Resource.progSyscalls e p, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def colCycles : Column := ⟨fun e p => Resource.progCycles e p, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
def colChecks : Column :=
  ⟨fun e p => Gadgets.progChecks ResourceLayers.rotatedPhys 25 2 e p, fun _ _ _ => rfl,
   fun _ _ _ _ _ => rfl⟩
def colLatency : Column :=
  ⟨fun e p => Resource.progSyscallLatency Resource.demoSyscalls e p, fun _ _ _ => rfl,
   fun _ _ _ _ _ => rfl⟩

/-- Per-Toffoli check count, with the block UNFOLDED by equation lemmas and the arithmetic left to
`norm_num` — keeping the two apart is what avoids the kernel's deep-recursion limit. -/
theorem toffoli_checks_const (env : String → Nat) :
    colChecks.val env (compileK flatLayout (.lit 25) toffoli) = 249800 := by
  simp only [colChecks, toffoli, compileK, Compile.compileStmt, Compile.tBlock,
             Compile.surgeryBlock, QECStmt.merge, Gadgets.progChecks_seq,
             Gadgets.progChecks_extract, Gadgets.progChecks_request, Gadgets.progChecks_release,
             Gadgets.progChecks_split, Gadgets.progChecks_decode, Gadgets.progChecks_magic,
             Gadgets.progChecks_mergeOp, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  norm_num [ResourceLayers.rotatedPhys]

theorem rotation_checks_const (env : String → Nat) :
    colChecks.val env (compileK flatLayout (.lit 25) rotation) = 62450 := by
  simp only [colChecks, rotation, compileK, Compile.compileStmt, Compile.tBlock,
             Compile.surgeryBlock, Compile.surgeryBlockCond, QECStmt.merge, Gadgets.progChecks_seq,
             Gadgets.progChecks_extract, Gadgets.progChecks_request, Gadgets.progChecks_release,
             Gadgets.progChecks_split, Gadgets.progChecks_decode, Gadgets.progChecks_magic,
             Gadgets.progChecks_mergeOp, Gadgets.progChecks_condMerge, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  norm_num [ResourceLayers.rotatedPhys]

/-- **★★ THE WHOLE PROGRAM'S SYNDROME-EXTRACTION CIRCUIT.**  `249 800` checks per Toffoli and
`62 450` per IQFT rotation, over the ENTIRE parametric program.  This column read zero two
increments ago; the per-gadget constants now discharge through the equation lemmas rather than by
unfolding eight nested surgery blocks. -/
theorem shor_checks (R A T : Nat) :
    2 * Gadgets.progChecks ResourceLayers.rotatedPhys 25 2 (shorEnv R A T) shorKProg + 62450 * R
      = 2 * (R * (A * (T * 249800))) + 62450 * R * R :=
  shor_column colChecks 249800 62450
    toffoli_checks_const rotation_checks_const
    R A T

/-- **★★ AND ITS SYSCALL LATENCY.**  `376` cycles per Toffoli, `84` per rotation — the time the
whole program spends waiting on the factory, the router and the decoder.  Also zero before. -/
theorem shor_latency (R A T : Nat) :
    2 * Resource.progSyscallLatency Resource.demoSyscalls (shorEnv R A T) shorKProg + 84 * R
      = 2 * (R * (A * (T * 376))) + 84 * R * R :=
  shor_column colLatency 376 84
    (fun _ => by simp [colLatency, toffoli, compileK, Compile.compileStmt, Compile.tBlock,
                       Compile.surgeryBlock, QECStmt.merge, Resource.stmtSyscallLatency,
                       Resource.demoSyscalls, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand])
    (fun _ => by simp [colLatency, rotation, compileK, Compile.compileStmt, Compile.tBlock,
                       Compile.surgeryBlock, Compile.surgeryBlockCond, QECStmt.merge,
                       Resource.stmtSyscallLatency, Resource.demoSyscalls, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand])
    R A T

/-- **★★ AND ITS MAGIC-STATE DEMAND**, whole program: eight `|T⟩` per Toffoli, one per rotation. -/
theorem shor_magic (R A T : Nat) :
    2 * Resource.progMagic (shorEnv R A T) shorKProg + 1 * R
      = 2 * (R * (A * (T * 8))) + 1 * R * R :=
  shor_column colMagic 8 1 (fun _ => rfl) (fun _ => rfl) R A T

/-- **★ AND ITS SYSTEM-CALL COUNT**: 32 per Toffoli, 7 per rotation. -/
theorem shor_syscalls (R A T : Nat) :
    2 * Resource.progSyscalls (shorEnv R A T) shorKProg + 7 * R
      = 2 * (R * (A * (T * 32))) + 7 * R * R :=
  shor_column colSyscalls 32 7 (fun _ => rfl) (fun _ => rfl) R A T

/-- **★ AND ITS SYNDROME CYCLES**: `8d` per Toffoli, `2d` per rotation, at `d = 25`. -/
theorem shor_cycles (R A T : Nat) :
    2 * Resource.progCycles (shorEnv R A T) shorKProg + 50 * R
      = 2 * (R * (A * (T * 200))) + 50 * R * R :=
  shor_column colCycles 200 50 (fun _ => rfl) (fun _ => rfl) R A T

/-! ## §6. THE GATE. -/

#verify_clean shorKProg_is_printable
#verify_clean vanillaShor_source_size
#verify_clean shor_syscalls_are_disciplined
#verify_clean toffoli_merges
#verify_clean rotation_merges
#verify_clean modAdd_merges
#verify_clean modMul_merges
#verify_clean modExp_merges
#verify_clean sumOver_double
#verify_clean iqft_merges
#verify_clean shor_merges
#verify_clean rsaToffolis_value
#verify_clean shor_merges_rsa
#verify_clean sumOver_mul_right
#verify_clean compiled_cycles_eq_d_merges
#verify_clean shor_merges_rsa_value
#verify_clean Column.loop_uniform
#verify_clean sumOver_linear
#verify_clean modExp_column
#verify_clean iqft_column
#verify_clean shor_column
#verify_clean toffoli_checks_const
#verify_clean rotation_checks_const
#verify_clean shor_checks
#verify_clean shor_latency
#verify_clean shor_magic
#verify_clean shor_syscalls
#verify_clean shor_cycles
#verify_clean toffoli_magic
#verify_clean toffoli_syscalls
#verify_clean modExp_magic
#verify_clean toffoli_extraction_checks
#verify_clean toffoli_extraction_cnots
#verify_clean toffoli_syscall_latency

end FormalRV.QEC.Kernel.ShorD25
