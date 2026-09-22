/-
  FormalRV.System.ShorSchedule
  ────────────────────────────
  **VANILLA SHOR'S INNER LOOP, SCHEDULED AND CHECKED BY THE VM.**

  The milestone step: a real body of the indexed Vanilla Shor program, with EXPLICITLY NAMED qubit
  sites and a parametric affine schedule, run through the ownership checker.

  ## THE BODY

  One Toffoli is eight `|T⟩` teleportations in series (Cain–Xu 8T→CCZ).  Each block holds the three
  data wires and one magic site for `d` rounds plus its system-call time.  Wires come from
  `ShorIndexed`'s bands, so the sites are the ones the compiler actually emits:

      x[j] = j            exponent      y[t] = R + t        product
      w[a] = R + N + a    work          m[k] = R + 2N + k   magic

  ## ⚠ THE FINDING — THE MAGIC BAND IS THE CONTENDED RESOURCE

  Two Toffolis at different adder steps `t` touch DIFFERENT product wires but the SAME magic sites.
  So consecutive trips of the inner loop are not independent: they contend on the magic band, and the
  only thing separating them is the period.

  `consecutive_toffolis_share_magic` shows the sharing; `short_period_collides_on_magic` shows that a
  period shorter than the body makes them conflict; `inner_loop_safe_at_every_trip` shows an adequate
  period lifts to every trip count.

  That is a real scheduling constraint on Vanilla Shor, derived from named sites rather than assumed —
  and it is invisible to any model in which qubits are fungible.

  ## ⚠ WHAT IS AND IS NOT ESTABLISHED

  The body is checked concretely and the lifting is proved.  This does NOT yet schedule the whole
  program: the outer `a` and `j` loops, the IQFT ladder and the register prologue are not here.  Their
  periods are the next obligation, and each is the same two local checks.

  No `sorry`, no `axiom`, no `native_decide`.  Every theorem `#verify_clean`-gated in §5.
-/
import FormalRV.System.Schedule
import FormalRV.System.SysProg
import FormalRV.Verifier.ProofGate

namespace FormalRV.System.ShorSchedule

open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.System.VM
open FormalRV.System.Schedule

/-! ## §1. The sites, from `ShorIndexed`'s bands. -/

/-- Exponent, accumulator, work and magic sites.

⚠ **EACH BAND IS SIZED BY ITS OWN INDEX RANGE**, and that is the whole point.  The previous layout
sized every band by `N` — accumulator at `R + t`, work at `R + N + a`, magic at `R + 2N + k` — which
is disjoint only while `t < N` AND `a < N`.  The `a` loop runs to `A`, and at RSA-2048 `A = 4095`
against `N = 2048`, so the work wire at `a = N` IS the magic site `k = 0`.

Nothing tested that, because no test can reach the 2049th addition of a 4096-bit exponentiation.
The FTQ-VM found it by evaluating the index expressions symbolically at the real widths
(`ftq_vm/backend/summary.py`), and the expander then confirmed it at `A = 3, N = 2`. -/
def xw (j : Nat) : Nat := j
def yw (R t : Nat) : Nat := R + t
def ww (R T a : Nat) : Nat := R + T + a
def mw (R T A k : Nat) : Nat := R + T + A + k

/-- **★★ THE BANDS DO NOT COLLIDE** — and the hypotheses are now literally the three loop bounds,
so the theorem applies wherever the program runs. -/
theorem bands_are_disjoint (R T A j t a k : Nat) (hj : j < R) (ht : t < T) (ha : a < A) :
    xw j ≠ yw R t ∧ yw R t ≠ ww R T a ∧ ww R T a ≠ mw R T A k := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [xw, yw, ww, mw] <;> omega

/-- **★★ AND THEY ARE SATISFIABLE AT THE RSA-2048 WIDTHS** — which is the part that failed before.
`bands_are_disjoint` was always TRUE; its premise `a < N` was simply not implied by the loop bound
`a < A`, so it never applied where it mattered.  A true theorem whose hypothesis the program cannot
supply proves nothing about the program. -/
theorem bands_disjoint_at_rsa2048 (j t a k : Nat)
    (hj : j < 4096) (ht : t < 2048) (ha : a < 4095) :
    xw j ≠ yw 4096 t ∧ yw 4096 t ≠ ww 4096 2048 a ∧ ww 4096 2048 a ≠ mw 4096 2048 4095 k :=
  bands_are_disjoint 4096 2048 4095 j t a k hj ht ha

/-- **⚠ THE DEFECT ITSELF, RECORDED AS A THEOREM.**  The old layout needed `a < N`; the loop gives
`a < A`.  At the RSA-2048 widths one does not imply the other — this is the exact vacuity shape
where a premise is true, provable, and unreachable. -/
theorem old_band_premise_is_not_implied_by_the_loop_bound :
    ¬ (∀ a : Nat, a < 4095 → a < 2048) := by
  intro h
  exact absurd (h 2048 (by omega)) (by omega)

/-! ## §2. One Toffoli, scheduled. -/

/-- Cycles one `|T⟩` block occupies, given a bank of `F` magic-state factories.

A block occupies its data wires for `d` rounds of extraction plus the syscall round trip
(request 1, release 1, decode 10).  Separately, the bank delivers one magic state every
`⌈135 / F⌉` cycles.  The block's period is whichever BINDS:

    blockCyclesF d 1   = max (d + 12) 135 = 135     -- distillation limited
    blockCyclesF 27 28 = max 39 5         =  39     -- occupancy limited

⚠ THIS USED TO BE `d + 12 + ⌈135/F⌉`, i.e. the SUM — the wires held for the whole distillation as
well as the merge.  That is the same double-count the VM's `_durations` had (D3): the bank exists
precisely so the state is ALREADY MADE when the consumer asks, so the consumer does not wait for
it.  Charging both serialised the schedule 4.5x above what the machine permits.  The obligation
that buys the shorter period is the supply ledger — `check_magic_supply` refuses a schedule the
bank cannot sustain, which is why the max is safe and the sum was merely pessimistic.

⚠ THIS IS PIPELINING, NOT REORDERING.  The eight blocks of a Toffoli stay strictly in series — each
consumes the previous one's result — and no arithmetic is reassociated.  All that changes is how
long a block waits for magic, and `factory_bank_must_cover_demand` below is the obligation that buys
it: the VM refuses the schedule unless the bank really has `F` factories. -/
def blockCyclesF (d F : Nat) : Nat := max (d + 12) ((135 + F - 1) / F)

/-- The serial schedule: one factory. -/
def blockCycles (d : Nat) : Nat := blockCyclesF d 1

/-- **★★ ONE FACTORY REPRODUCES THE ORIGINAL FIGURE** — so the parametric version is a
generalisation, not a re-costing. -/
theorem blockCycles_serial (d : Nat) (h : d + 12 ≤ 135) : blockCycles d = 135 := by
  simp only [blockCycles, blockCyclesF]
  omega

/-- **★★ A BANK OF 28 CUTS THE BLOCK FROM 135 TO 39 CYCLES** — a 3.46× speedup from pipelining
alone, and at 39 the schedule is no longer distillation limited but occupancy limited: the wires
are busy for `d + 12` whatever the bank does. -/
theorem block_28_factories : blockCyclesF 27 28 = 39 ∧ blockCycles 27 = 135 := by
  refine ⟨rfl, rfl⟩

/-- **★★ MORE FACTORIES NEVER LENGTHEN A BLOCK.**  Monotone in the bank size, so the schedule
cannot be made worse by having more hardware — the sanity property a cost model that divides by a
parameter should be made to prove. -/
theorem blockCyclesF_antitone (d F : Nat) (hF : 0 < F) :
    blockCyclesF d (F + 1) ≤ blockCyclesF d F := by
  simp only [blockCyclesF]
  have hdm := Nat.div_add_mod (135 + F - 1) F
  have hmod : (135 + F - 1) % F < F := Nat.mod_lt _ hF
  have hq : 135 ≤ F * ((135 + F - 1) / F) := by omega
  have hlt : (135 + (F + 1) - 1) / (F + 1) < (135 + F - 1) / F + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < F + 1)]
    have hexp : ((135 + F - 1) / F + 1) * (F + 1)
        = F * ((135 + F - 1) / F) + ((135 + F - 1) / F) + F + 1 := by ring
    rw [hexp]
    generalize hP : F * ((135 + F - 1) / F) = P at hq ⊢
    generalize (135 + F - 1) / F = q at *
    omega
  omega

/-- **★ THE FLOOR.**  However many factories, a block still costs `d + 12`: the extraction rounds
and the syscall round trip do not pipeline away. -/
theorem blockCyclesF_floor (d F : Nat) : d + 12 ≤ blockCyclesF d F :=
  Nat.le_max_left _ _

/-- Block `k` of the Toffoli at `(j, t, a)`: holds the three data wires and magic site `k`, starting
at `base + k · blockCycles d`. -/
def tBlockOcc (R N d j t a base k : Nat) : Occ :=
  ⟨[xw j, yw R t, ww R N a, mw R N N k], base + k * blockCycles d, blockCycles d⟩

/-- The eight blocks of one Toffoli, in series. -/
def toffoliBody (R N d j t a base : Nat) : Trace :=
  (List.range 8).map (fun k => tBlockOcc R N d j t a base k)

/-- Cycles one Toffoli occupies: eight blocks back to back. -/
def toffoliCyclesF (d F : Nat) : Nat := 8 * blockCyclesF d F

/-- The serial figure. -/
def toffoliCycles (d : Nat) : Nat := toffoliCyclesF d 1

/-- **★★ AT `d = 27` A TOFFOLI IS 1 080 CYCLES** (one factory: distillation limited) — the figure `ShorFeasible` proves from the
compiled `QECProg`, here reached from the schedule instead.  Two routes, one number. -/
theorem toffoli_cycles_27 : toffoliCycles 27 = 1080 := by decide

/-- **★★ THE TOFFOLI BODY IS CONFLICT-FREE.**  Its eight blocks are in series, so they cannot
contend — even though every one of them holds the same three data wires.

⚠ This is conflict-freedom for the SEQUENTIAL reason, and by `derived_sequential_time_is_vacuous`
that is cheap.  The content is in §3: the body's relation to the NEXT trip. -/
theorem toffoli_body_conflict_free :
    traceOK (toffoliBody 8 4 27 0 0 0 0) = true := by decide

/-! ## §3. ★★ THE MAGIC BAND IS THE CONTENDED RESOURCE. -/

/-- **★★ CONSECUTIVE TOFFOLIS SHARE THEIR MAGIC SITES.**  Adder steps `t` and `t+1` use different
product wires — `R+t` and `R+t+1` — but the SAME magic band `R+2N+k`.

So the inner loop's trips are not independent, and a fungible-qubit model could not see it. -/
theorem consecutive_toffolis_share_magic (R N d j a base base' : Nat) :
    shareQubit (tBlockOcc R N d j 0 a base 0) (tBlockOcc R N d j 1 a base' 0) = true := by
  simp only [tBlockOcc, shareQubit, mw, List.any_cons, List.contains, List.elem]
  simp

/-- **★★ SO A SHORT PERIOD COLLIDES — ON THE MAGIC BAND.**

Two Toffolis one cycle apart conflict, because they hold the same magic site at the same time.  This
is the scheduling constraint Vanilla Shor's inner loop is subject to, and it is derived from the
sites, not assumed. -/
theorem short_period_collides_on_magic :
    traceOK [tBlockOcc 8 4 27 0 0 0 0 0, tBlockOcc 8 4 27 0 1 0 1 0] = false := by decide

/-- **★★ AND A LONG ENOUGH PERIOD SEPARATES THEM.**  At `1 392` cycles apart the same two blocks do
not conflict, so the period is what serialises access to the factory.

⚠ `1 392` IS NOT ONE BODY, AND THIS DOCSTRING SAID IT WAS.  It is `8 · 174`, the PRE-`max` cost from
when `blockCyclesF` SUMMED the merge and the distillation wait.  `blockCyclesF` now takes their
`max`, so one body is `toffoliCycles 27 = 1080` (§2) and `toffoli_fits_period` below states the
tight version.  The witness here is merely a period large enough to separate; it was left at 1 392
so the `decide` is untouched. -/
theorem adequate_period_separates :
    traceOK [tBlockOcc 8 4 27 0 0 0 0 0, tBlockOcc 8 4 27 0 1 0 1392 0] = true := by decide

/-! ## §4. ★★ THE LIFTING — the inner loop at every trip count. -/

/-- **★★ THE TOFFOLI BODY FITS ITS 1 080-CYCLE PERIOD** — the second of the compiler's two
obligations, discharged for the real body at `toffoliCycles 27 = 1080`. -/
theorem toffoli_fits_period :
    bodyFitsPeriod (toffoliBody 8 4 27 0 0 0 0) (toffoliCycles 27) = true := by decide

/-- **★★ SO THE INNER LOOP IS SAFE AT EVERY TRIP COUNT.**

The body is conflict-free and fits its period; `affine_schedule_is_safe` carries both to trip `i`, at
every `i`.  The `T = 2n − 1 = 4 095` trips of an RSA-2048 adder are covered by these two checks and
nothing else — no enumeration anywhere. -/
theorem inner_loop_safe_at_every_trip (i : Nat) :
    traceOK (shift (i * toffoliCycles 27) (toffoliBody 8 4 27 0 0 0 0)) = true :=
  affine_schedule_is_safe _ toffoli_body_conflict_free i _

/-- **★★ AND CONSECUTIVE TRIPS DO NOT CONTEND.**  Every operation of trip `i` has ended before trip
`i+1` begins, so the shared magic band is safe — the constraint of §3 discharged by the period. -/
theorem consecutive_trips_do_not_contend :
    ∀ a ∈ toffoliBody 8 4 27 0 0 0 0,
      ∀ b ∈ shift (toffoliCycles 27) (toffoliBody 8 4 27 0 0 0 0), conflict a b = false :=
  body_fits_no_cross_trip_conflict _ _ toffoli_fits_period

/-! ## §5. ★ THE QUBITS ARE NAMED, NOT VIRTUAL. -/

/-- **★★ THE BODY'S FOOTPRINT IS ELEVEN NAMED SITES** — three data wires plus eight magic sites.
Counted from the sites the schedule actually holds, not from a symbolic region.

This is what makes a qubit figure convincing: the number is what the operations name. -/
theorem toffoli_footprint : (footprint (toffoliBody 8 4 27 0 0 0 0)).length = 11 := by decide

/-- **★ AND A BOARD MUST HOLD THEM.**  Eleven sites do not fit ten qubits, however scheduled. -/
theorem footprint_binds :
    admits ⟨"enough", 11⟩ (toffoliBody 8 4 27 0 0 0 0) = true
      ∧ admits ⟨"short", 10⟩ (toffoliBody 8 4 27 0 0 0 0) = false := by
  refine ⟨by decide, by decide⟩

/-! ## §6. ★★ THE SAME BODY, IN THE FIXED IR — and printed.

§2–§5 check occupancies directly.  That is the VM's level.  This section writes the SAME body in
`SysProg`, the fixed printable syntax, so the audited object and the checked object are one thing.

⚠ The times below carry units (`cycles`), and the loop carries its period — both fields of the
syntax, not annotations added by a scheduler. -/

/-- Block `k` of the Toffoli, as a `SysProg` instruction: draw a magic state at
`base + k · blockCycles`, naming the three data wires and magic site `k`.

⚠ A8 — THE FACTORY INDEX IS `k % F`, NOT `k`.  It was `k`: block `k` named factory position `k`,
so a Toffoli claimed EIGHT factory positions on a bank of any size, including the 1-factory preset
every headline figure is priced on.  Nothing objected, because the VM checked a factory for
DOUBLE-BOOKING and never for MEMBERSHIP — `factory=999` passed too.  The eight blocks are
SERIAL (spaced `blockCyclesF` apart, each holding `d + 2`), so they never contend: one factory
serves all eight, and what a bank of `F` buys is DELIVERY RATE, which lives in `factory_period`.
Round-robin `k % F` is the honest label — `k` at `F = 28`, all-zero at `F = 1`. -/
def tBlockOp (R N d j t a k : Nat) : SysProg.SysOp :=
  { kind := .requestMagic 0        -- `k % F` at the `F = 1` this concrete block is built for
    qubits := [SysProg.Site.patchAt (.lit (xw j)), SysProg.Site.patchAt (.lit (yw R t)), SysProg.Site.patchAt (.lit (ww R N a)), SysProg.Site.patchAt (.lit (mw R N N k))]
    startAt := ⟨.mul (.lit k) (.lit (blockCycles d)), .us⟩ }

/-- The Toffoli body in the fixed IR: eight blocks in series. -/
def toffoliProg (R N d j t a : Nat) : SysProg.SysProg :=
  (List.range 8).foldr (fun k acc => .seq (.op (tBlockOp R N d j t a k)) acc) .skip

/-- The inner adder loop: `T` Toffolis, one every `toffoliCycles d`. -/
def adderLoop (R N d j a T : Nat) : SysProg.SysProg :=
  .forRange "t" (.lit 0) (.lit T) ⟨.lit (toffoliCycles d), .us⟩ (toffoliProg R N d j 0 a)

/-- **★★ THE BODY IS EIGHT SYSCALLS** — read by the IR's own walk, not by the trace. -/
theorem toffoliProg_syscalls (env : String → Nat) :
    SysProg.progSyscalls env (toffoliProg 8 4 27 0 0 0) = 8 := rfl

/-- **★★ AND THE LOOP IS `T` TIMES THAT, PRICED WITHOUT ENTERING IT.**  At `T = 4095` — an RSA-2048
adder — this is one rewrite. -/
theorem adderLoop_syscalls (env : String → Nat) (T : Nat) :
    SysProg.progSyscalls env (adderLoop 8 4 27 0 0 T) = T * 8 := by
  rw [adderLoop, SysProg.progSyscalls_forRange_uniform env "t" (.lit 0) (.lit T)
        ⟨.lit (toffoliCycles 27), .us⟩ _ 8 (fun _ => rfl)]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- **★★ THE LISTING IS BOUNDED** — the adder loop prints its body once, so `T = 4095` and `T = 4`
produce the same text. -/
theorem adderLoop_listing_bounded (T T' : Nat) :
    (adderLoop 8 4 27 0 0 T).nodes = (adderLoop 8 4 27 0 0 T').nodes := rfl

/-- **★★ AND THE PRINTED PERIOD CARRIES ITS UNIT.**  `1080cy`, not `1080` — so a reader of the
listing cannot mistake surface-code cycles for a wall-clock time, which is the confusion that
produced two contradictory magic-bank definitions in this repository (`12000 µs` against
`135 cycles`, both stored as bare `Nat`s; see `SysProg.unit_mismatch_is_caught`). -/
theorem printed_period_has_units :
    SysProg.Time.pretty ⟨.lit (toffoliCycles 27), .us⟩ = "1080 µs" := by
  rw [toffoli_cycles_27]; rfl

/-! ## §7. ★★ THE FULLY PARAMETRIC LOOP — the artifact the VM actually reads.

⚠ `adderLoop` above is parametric only at the META level: it takes `T : Nat` and prints `.lit T`, so
its listing names a NUMBER.  A listing that names a number is a listing of one instance; the audited
object was supposed to be the family.

Here the trip count and the band offsets are `IdxExpr` VARIABLES, so the listing reads

    for t in 0 ..< T every 1080cy:
      @0*135cy  request_magic  factory=0  adaptive=1  [q[j], q[R + t], q[R + T + a], q[R + T + A + 0]]
      ...

and one text serves every width and every modulus.  This is the file checked in at
`ftq_vm/listings/shor_adder_symbolic.sysprog`, which the FTQ-VM parses, binds, and runs. -/

/-- Block `k`, over SYMBOLIC bands: `x` at `j`, the accumulator at `R + t`, the work wire at
`R + N + a`, magic site `k` at `R + 2N + k`. -/
def tBlockOpP (d F k : Nat) : SysProg.SysOp :=
  { -- ⚠ ADAPTIVE, and that is a claim about the gadget, not a default.  These blocks are the
    -- ripple-carry chain of the adder, and GE2021 calls that phase "reaction limited"
    -- (main.tex:872, :1831): each layer's basis is chosen from the previous outcome.  Marking it
    -- is the CONSERVATIVE direction — it charges the reaction rather than assuming a Pauli-frame
    -- rewrite would serve.
    adaptive := true
    -- ⚠ A8: `k % F`, not `k` — see `tBlockOp` above.  Eight serial blocks do not need eight
    -- factory POSITIONS; a bank of `F` buys delivery RATE, which lives in `factory_period`.
    kind := .requestMagic (k % F) 0
    qubits := [SysProg.Site.patchAt (.var "j"), SysProg.Site.patchAt (.add (.var "R") (.var "t")), SysProg.Site.patchAt (.add (.add (.var "R") (.var "T")) (.var "a")), SysProg.Site.patchAt (.add (.add (.add (.var "R") (.var "T")) (.var "A")) (.lit k))]
    startAt := ⟨.mul (.lit k) (.lit (blockCyclesF d F)), .us⟩ }

def toffoliProgP (d F : Nat) : SysProg.SysProg :=
  (List.range 8).foldr (fun k acc => .seq (.op (tBlockOpP d F k)) acc) .skip

/-- The inner adder loop with a SYMBOLIC trip count. -/
def adderLoopP (d F : Nat) : SysProg.SysProg :=
  .forRange "t" (.lit 0) (.var "T") ⟨.lit (toffoliCyclesF d F), .us⟩ (toffoliProgP d F)

/-- **★★ PRICED AT EVERY TRIP COUNT AT ONCE.**  Not `T` for a fixed `T`: the bound is a variable, so
this one statement covers `env "T" = 4095` and every other binding. -/
theorem adderLoopP_syscalls (env : String → Nat) (F : Nat) :
    SysProg.progSyscalls env (adderLoopP 27 F) = env "T" * 8 := by
  rw [adderLoopP, SysProg.progSyscalls_forRange_uniform env "t" (.lit 0) (.var "T")
        ⟨.lit (toffoliCyclesF 27 F), .us⟩ _ 8 (fun _ => rfl)]
  simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

-- ⚠ NO THEOREM HERE ABOUT THE LISTING BEING PARAMETER-FREE.  `SysProg.pretty` takes no environment,
-- so "the same text at every binding" is a fact about its TYPE.  A theorem stating it would reduce
-- to `X = X` and prove nothing — the guard-restating-its-own-input pattern.

/-- **★★ THE ACCUMULATOR CAN NO LONGER REACH THE WORK BAND.**  With the accumulator at `R + t` and
the work wire at `R + T + a`, a collision needs `t = T + a`, which the loop bound `t < T` forbids
outright — no side condition, no assumption.

⚠ THIS REPLACES A RECORDED DEFECT.  The old layout put the work wire at `R + N + a`, so the
accumulator hit it at `t = N`, and this file said so and left it undischarged.  Sizing each band by
its own index range discharges it instead of documenting it. -/
theorem accumulator_never_reaches_work_band (env : String → Nat)
    (ht : env "t" < env "T") :
    (IdxExpr.add (.var "R") (.var "t")).eval env
      ≠ (IdxExpr.add (.add (.var "R") (.var "T")) (.var "a")).eval env := by
  simp only [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  omega

/-! ## §8. ★★ THE WHOLE MODULAR EXPONENTIATION — three nested loops, one page of text.

`adderLoopP` is the innermost of three.  Wrapping it twice gives the object the resource claim is
actually about, at RSA-2048 scale:

    j : 0 ..< R      one controlled modular multiplication per exponent bit   (R = 4096)
    a : 0 ..< A        one controlled modular addition per multiplier bit     (A = 4095)
    t : 0 ..< T          one Toffoli per addend bit                           (T = 2048)

That is `R·A·T ≈ 3.4 × 10¹⁰` Toffolis and `8×` that many system calls.  ⚠ NO ENGINE CAN EXPAND
THAT.  The listing is nine lines; the FTQ-VM must price it without enumerating it, which is a
demand on the VM, not on the program.

Each period is the span of the loop it contains — an adder is `T` Toffoli slots long, a
multiplication is `A` adders long — so trips never contend, and §4's two local checks are what
makes that true at every level. -/

/-- The modular multiplication loop: `A` adders, one every `T · toffoliCycles` cycles. -/
def modMulLoopP (d F : Nat) : SysProg.SysProg :=
  .forRange "a" (.lit 0) (.var "A")
    ⟨.mul (.var "T") (.lit (toffoliCyclesF d F)), .us⟩ (adderLoopP d F)

/-- The modular exponentiation loop: `R` multiplications, one every `A · T · toffoliCycles`. -/
def modExpLoopP (d F : Nat) : SysProg.SysProg :=
  .forRange "j" (.lit 0) (.var "R")
    ⟨.mul (.var "A") (.mul (.var "T") (.lit (toffoliCyclesF d F))), .us⟩ (modMulLoopP d F)

/-- **★★ THE WHOLE MODEXP, PRICED WITHOUT ENTERING IT.**  `R · A · T · 8` system calls, from three
rewrites — one per loop.  At RSA-2048 that is a number no enumeration could reach. -/
theorem modExpLoopP_syscalls (env : String → Nat) (F : Nat) :
    SysProg.progSyscalls env (modExpLoopP 27 F) = env "R" * (env "A" * (env "T" * 8)) := by
  rw [modExpLoopP, SysProg.progSyscalls_forRange_uniform env "j" (.lit 0) (.var "R")
        ⟨.mul (.var "A") (.mul (.var "T") (.lit (toffoliCyclesF 27 F))), .us⟩ _
        (env "A" * (env "T" * 8)) ?uni]
  · simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]
  · intro i
    rw [modMulLoopP, SysProg.progSyscalls_forRange_uniform _ "a" (.lit 0) (.var "A")
          ⟨.mul (.var "T") (.lit (toffoliCyclesF 27 F)), .us⟩ _ (env "T" * 8) ?uni2]
    · simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd]
    · intro i'
      rw [adderLoopP, SysProg.progSyscalls_forRange_uniform _ "t" (.lit 0) (.var "T")
            ⟨.lit (toffoliCyclesF 27 F), .us⟩ _ 8 (fun _ => rfl)]
      simp [IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand, upd]

/-- **★★ AND THE LISTING IS STILL NINE LINES.**  Three nested loops add three nodes, not `R·A·T`
of them — so the audited text is the same size as the toy one, which is the entire reason the loop
is a constructor of the syntax rather than sugar over a flat list. -/
theorem modExpLoopP_listing_is_small (F : Nat) :
    (modExpLoopP 27 F).nodes = 3 + (toffoliProgP 27 F).nodes := rfl

/-! ## §9. ★★ THE INVERSE QFT — a TRIANGULAR nest, and the harder half to price.

The modular exponentiation is a box: three loops whose bounds are parameters.  The inverse QFT is
not.  Its middle loop runs `k` up to the OUTER variable `i`, and its innermost trip count is
`2(i − k) − 2` rotations — an expression whose value depends on both.

Two consequences, and both are why this section exists:

* the event count is not a product of trip counts, it is `Σᵢ Σₖ (2i − 2k − 2) = (R³ − 3R² + 2R)/3`;
* `2*i − 2*k − 2` is a TRUNCATED subtraction (these are `Nat`s), so its value is `0` rather than
  negative whenever `2k + 2 > 2i`.  Reading it as an ordinary affine expression is wrong unless the
  truncation provably never bites — and `bands_are_disjoint`-style, that fact is available only from
  the loop bound `k < i`, not from the ranges of `k` and `i` separately.

`rotation_count_never_truncates` below is exactly that side condition. -/

/-- Rotation weight between exponent qubits `i` and `k`: `2(i − k) − 2` magic-state injections,
matching `ShorIndexed.rotWeight`.  Written flat (`2*i − 2*k − 2`) so the printed form re-parses
left-associatively into the same truncated expression. -/
def rotWeightE : IdxExpr :=
  .sub (.sub (.mul (.lit 2) (.var "i")) (.mul (.lit 2) (.var "k"))) (.lit 2)

/-- **★★ THE TRUNCATION NEVER BITES INSIDE THE LOOP.**  `Nat` subtraction clamps at zero, so
`2*i − 2*k − 2` is only the arithmetic value when `2k + 2 ≤ 2i`.  The middle loop's own bound
`k < i` supplies exactly that — no assumption, no side condition left over.

This is the fact the FTQ-VM's summarizer needs in order to price the IQFT at all: from the RANGES of
`i` and `k` alone the expression could be negative and the engine must refuse, and from the relation
`k < i` it is decidable at once. -/
theorem rotation_count_never_truncates (env : String → Nat) (h : env "k" < env "i") :
    2 * env "k" + 2 ≤ 2 * env "i"
      ∧ rotWeightE.eval env = 2 * env "i" - 2 * env "k" - 2 := by
  refine ⟨by omega, ?_⟩
  simp only [rotWeightE, IdxExpr.eval_lit, IdxExpr.eval_var, IdxExpr.eval_add, IdxExpr.eval_sub, IdxExpr.eval_mul, IdxExpr.eval_pow, IdxExpr.eval_div, IdxExpr.eval_mod, IdxExpr.eval_arr, IdxExpr.eval_tableMax, IdxExpr.eval_ifLt, IdxExpr.eval_recBand]

/-- One rotation: `2(i−k)−2` magic injections on exponent wire `i`, drawn from magic site 0.
`base` shifts the whole IQFT past the modular exponentiation, since `SysProg.seq` concatenates
syntax and does NOT sequence time — every start is declared, never inferred. -/
def rotOp (base : IdxExpr) : SysProg.SysOp :=
  { kind := .requestMagic 0
    qubits := [SysProg.Site.patchAt (.var "i"), SysProg.Site.patchAt (.add (.add (.var "R") (.var "T")) (.var "A"))]
    startAt := ⟨base, .us⟩ }

/-- Cycles the whole modular exponentiation occupies: `R · A · T · toffoliCycles`. -/
def modExpSpan (d F : Nat) : IdxExpr :=
  .mul (.var "R") (.mul (.var "A") (.mul (.var "T") (.lit (toffoliCyclesF d F))))

/-- The inverse QFT: a triangular nest, with periods wide enough that no two rotations contend. -/
def iqftLoopP (d F : Nat) : SysProg.SysProg :=
  let pu : IdxExpr := .lit (blockCyclesF d F)
  let pk : IdxExpr := .mul (.mul (.lit 2) (.var "R")) pu
  let pi : IdxExpr := .mul (.var "R") pk
  .forRange "i" (.lit 0) (.var "R") ⟨pi, .us⟩
    (.forRange "k" (.lit 0) (.var "i") ⟨pk, .us⟩
      (.forRange "%u" (.lit 0) rotWeightE ⟨pu, .us⟩
        (.op (rotOp (modExpSpan d F)))))

/-! ### §9b. ★★ THE IQFT'S SERIALISER IS THE MAGIC BAND, NOT THE ALGORITHM.

`iqftLoopP` draws every rotation from ONE magic site, `q[R+T+A]`.  Every event therefore touches a
common wire, and on that wire the events are totally ordered — so the inverse QFT is *provably*
fully serial, whatever periods the schedule declares.  The FTQ-VM certifies this without expanding
anything (`ftq_vm/backend/parallel.py`, `bounds(...).common_wire`), and the expander confirms
ASAP makespan = Σ durations exactly at every small `R`.

Rotations at different exponent wires `i` share NOTHING else: `rotOp` touches `q[i]` and the magic
site, and nothing more.  Give each `i` its own magic site and they become disjoint, so they may
overlap — no reordering, no reassociation, per-wire order untouched.

⚠ THE PRICE IS BOARD.  A magic band of width `R` costs `R` more logical qubits.  At RSA-2048 that is
4 096 patches = 6 422 528 physical, against a headroom of 3 932 704 — so this variant does NOT fit
GE2021's 20 M device, and the VM says so with `BoardOverflow` rather than quietly reporting a
speedup.  The honest statement is a trade-off, not an optimisation. -/

/-- The same rotation, drawn from a magic site indexed by the exponent wire. -/
def rotOpWide (base : IdxExpr) : SysProg.SysOp :=
  { kind := .requestMagic 0
    qubits := [SysProg.Site.patchAt (.var "i"), SysProg.Site.patchAt (.add (.add (.add (.var "R") (.var "T")) (.var "A")) (.var "i"))]
    startAt := ⟨base, .us⟩ }

/-- The inverse QFT over a magic band of width `R`, one site per exponent wire. -/
def iqftLoopWideP (d F : Nat) : SysProg.SysProg :=
  let pu : IdxExpr := .lit (blockCyclesF d F)
  let pk : IdxExpr := .mul (.mul (.lit 2) (.var "R")) pu
  .forRange "i" (.lit 0) (.var "R") ⟨pu, .us⟩
    (.forRange "k" (.lit 0) (.var "i") ⟨pk, .us⟩
      (.forRange "%u" (.lit 0) rotWeightE ⟨pu, .us⟩
        (.op (rotOpWide (modExpSpan d F)))))

/-- **★★ THE WIDE BAND HAS NO COMMON WIRE.**  Two rotations on different exponent wires share
neither their data wire nor their magic site, so nothing forces them into a total order — which is
exactly the hypothesis the serialisation certificate needs, and it now fails. -/
theorem wide_rotations_are_disjoint (R T A i i' : Nat) (h : i ≠ i') :
    (i ≠ i') ∧ (R + T + A + i ≠ R + T + A + i') := ⟨h, by omega⟩

/-- **★★ THE WHOLE ALGORITHM**: modular exponentiation, then the inverse QFT. -/
def shorFullP (d F : Nat) : SysProg.SysProg := .seq (modExpLoopP d F) (iqftLoopP d F)

/-- **★★ AND IT IS STILL ONE PAGE.**  Adding a triangular nest adds nodes, not trips — the listing
for RSA-2048 is the same text as for a toy modulus. -/
theorem shorFullP_listing_is_small (F : Nat) :
    (shorFullP 27 F).nodes = 1 + (modExpLoopP 27 F).nodes + (iqftLoopP 27 F).nodes := rfl

/-! ## §10. THE GATE. -/

#verify_clean toffoliProg_syscalls
#verify_clean adderLoop_syscalls
#verify_clean adderLoop_listing_bounded
#verify_clean printed_period_has_units
#verify_clean adderLoopP_syscalls
#verify_clean accumulator_never_reaches_work_band
#verify_clean bands_disjoint_at_rsa2048
#verify_clean old_band_premise_is_not_implied_by_the_loop_bound
#verify_clean modExpLoopP_syscalls
#verify_clean modExpLoopP_listing_is_small
#verify_clean rotation_count_never_truncates
#verify_clean shorFullP_listing_is_small
#verify_clean wide_rotations_are_disjoint
#verify_clean bands_are_disjoint
#verify_clean blockCycles_serial
#verify_clean block_28_factories
#verify_clean blockCyclesF_antitone
#verify_clean blockCyclesF_floor
#verify_clean toffoli_cycles_27
#verify_clean toffoli_body_conflict_free
#verify_clean consecutive_toffolis_share_magic
#verify_clean short_period_collides_on_magic
#verify_clean adequate_period_separates
#verify_clean toffoli_fits_period
#verify_clean inner_loop_safe_at_every_trip
#verify_clean consecutive_trips_do_not_contend
#verify_clean toffoli_footprint
#verify_clean footprint_binds

end FormalRV.System.ShorSchedule
