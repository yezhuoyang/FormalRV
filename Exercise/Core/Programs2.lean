/-
  Exercise.Core.Programs2 — THE FIVE PROGRAMS IN THE MINIMAL SURFACE, and the proof that they
  denote the circuits that already exist.
  ═══════════════════════════════════════════════════════════════════════════════════════════════
  Lane: PORT.  Core lane delivered `Exercise/Core/{Syntax,Elab,Smoke}.lean`; this file consumes it
  and does not re-derive anything from it.

  ⚠⚠ 2026-08-14, LANE FIX APPLIED THE THREE CORRECTIONS THIS FILE'S REFUTATIONS ASKED FOR.
  Three of the results below were refutations of the SURFACE, and all three have been discharged by
  changing the surface rather than by weakening the statements.  The refuted theorems are DELETED
  (a refuted theorem must not survive as a weaker one that still reads like the original claim);
  what replaces each is its converse, pinned the same way.  The three:
    FIX 1  explicit loop bounds        — killed `elabCore_zeroLo`, `no_surface_program_is_resolved_grover`
    FIX 2  the compile-time `if` folds — killed `recursion_is_not_elaborable` (+ the fuel twin)
    FIX 3  an opaque call (`.call`)    — killed `no_surface_program_is_resolved_shor`, and turned
                                          §2's blanket "REFUTED for all five" into "for three".

  ⚠ THE TASK'S DECISIVE THEOREM IS ACHIEVED FOR ONE OF THE FIVE, AND STILL FALSE FOR THREE.
  The brief asks for `elabSurface P = Exercise.Programs.<p>`.  `measAdder` IS a single `Circ.call`,
  so the opaque call reaches it exactly (`measAdder_frozen_program_is_expressible`, §5b).  `dj`,
  `grover` and `shor` carry `CX`/`CCX`/`embed` and remain outside the image (§2).  `lookup` is `X ;
  call` and would follow from a surface declaration of `unaryQROM`'s parameters, which this file
  deliberately does not write (a stub body for an only-ever-held gadget is an unchecked claim).

  So the honest statement is against the frozen program AFTER the frozen language's own gadget
  resolution.  §1 defines the three normalisers that do it, each of which is a `Circ → Circ`
  TRANSFORMATION (no new semantics, no new rail):

    `expandTag`  inline every `call`, α-renaming the callee's loop binders by inline depth —
                 exactly what `Elab.inlineS` does, and what `Circ.expand` does NOT do (it is
                 capture-unsafe, GateLang.lean:451).
    `desugarD`   expand the constructors LANGUAGE.md §2 DELETES or DERIVES: `CX`, `CCX`,
                 `forRangeH`, `forRangeDown`, `embed`, `inv`.  Its target is exactly the ten
                 constructors `Elab.inFragment` allows, so `desugarD` IS the 18 → 10 map.
    `nSeq`       right-nested `seq` normal form (`Exercise.Parser.normSeq` is `partial`, so it
                 does not reduce under `rfl` and cannot appear in a theorem closed that way).

  Each program below records WHICH of the three it needed.  Where a program cannot be expressed at
  all, the file says so with a THEOREM rather than prose.

  SCORECARD (every line is a theorem in this file, not a claim):
    §4  DJ         PORTS EXACTLY.  No `nSeq` needed.                        `dj_is_the_frozen_circuit`
    §5  MeasAdder  PORTS, up to `seq`-association only (11 gadgets, 39
                   residual obligations).                        `measAdder_is_the_frozen_circuit`
    §5b MeasAdder  …and the FROZEN PROGRAM ITSELF, on the nose, via the
                   opaque call.               `measAdder_frozen_program_is_expressible`  [FIX 3]
    §6  Grover     `lo` OBSTRUCTION CLEARED.  `andChain` is
                   `forRange j 1 (n-2)`, and the surface emits it.
                          `surface_emits_the_grover_loop`, `surface_revC_matches_circ_reverse`
                   ⚠ NOT a port: `groverOracle`/`groverDiffusion` are unported here.     [FIX 1]
    §7  Lookup     RECURSION GUARD WORKS.  The compile-time `if` folds, so
                   the QROM recursion terminates at a literal depth.
                                                        `recursion_is_elaborable`         [FIX 2]
                   ⚠ NOT a port: `unaryQROM` is unported here.
    §8  Shor       SPLIT.  Stage 1 (`nparH`) and stage 4 (`measurePhase`)
                   port exactly; stage 2 ports ONLY with a base PARAMETER
                   (`shor_stage2_ports_with_a_base_parameter`) because a held
                   call admits no wire map; stage 3's bit reversal still puts
                   the base on the wrong side of the index arithmetic.
                                    `nparH_stage_is_the_frozen_circuit`, `bitreversal_differs`
-/
import Exercise.Core.Elab
import Exercise.Programs
import FormalRV.Verifier.ProofGate

namespace Exercise.Core.Programs2

open FormalRV.Shor.Program.GateLang
open Exercise.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## §1. The three normalisers on `Circ` -/

/-! ### §1a. `seq`-association -/

/-- Right-nested append.  Structural on the first argument. -/
def appendSeqS : Circ → Circ → Circ
  | .seq x y, z => .seq x (appendSeqS y z)
  | x,        z => .seq x z

/-- Canonical right-nested form of every `seq` chain, recursively.

    ⚠ NOT `Exercise.Parser.normSeq`: that one is `partial`, so it is opaque to the kernel and no
    theorem about it closes by `rfl`.  This is the same function written structurally. -/
def nSeq : Circ → Circ
  | .seq a b              => appendSeqS (nSeq a) (nSeq b)
  | .cif c b              => .cif c (nSeq b)
  | .ctrl q b             => .ctrl q (nSeq b)
  | .embed o b            => .embed o (nSeq b)
  | .inv b                => .inv (nSeq b)
  | .ite p a b            => .ite p (nSeq a) (nSeq b)
  | .forRange v lo hi b   => .forRange v lo hi (nSeq b)
  | .forRangeH v lo hi b  => .forRangeH v lo hi (nSeq b)
  | .forRangeDown v hi b  => .forRangeDown v hi (nSeq b)
  | c                     => c

/-! ### §1b. α-renaming loop binders by inline depth -/

/-- Append `t` to every occurrence of a variable in `bs`. -/
def tagE (bs : List String) (t : String) : GExpr → GExpr
  | .var s   => if bs.contains s then .var (s ++ t) else .var s
  | .lit n   => .lit n
  | .add a b => .add (tagE bs t a) (tagE bs t b)
  | .sub a b => .sub (tagE bs t a) (tagE bs t b)
  | .mul a b => .mul (tagE bs t a) (tagE bs t b)
  | .div a b => .div (tagE bs t a) (tagE bs t b)
  | .pow a b => .pow (tagE bs t a) (tagE bs t b)
  | .mod a b => .mod (tagE bs t a) (tagE bs t b)
  | .idx n i => .idx n (tagE bs t i)

/-- …and in a compile-time predicate. -/
def tagP (bs : List String) (t : String) : GPred → GPred
  | .testBit c n => .testBit (tagE bs t c) (tagE bs t n)
  | .isZero e    => .isZero (tagE bs t e)
  | .nonzero e   => .nonzero (tagE bs t e)

/-- …and in a WIRE MAP.  `#i` is the map's own binder and is never in `bs`, so it is untouched. -/
def tagM (bs : List String) (t : String) : MapExpr → MapExpr
  | .gen e    => .gen (tagE bs t e)
  | .table es => .table (es.map (tagE bs t))

/-- **α-rename every loop binder of a circuit by appending `t`.**

    ⚠ THE BOUND SET IS THREADED, AND A LOOP'S OWN BOUNDS ARE TAGGED OUTSIDE ITS SCOPE.  `for v < hi`
    binds `v` in the BODY only; `hi` may legitimately mention a caller variable that happens to be
    called `v` (that is precisely the capture case `Elab.inlineS` handles by renaming, and
    `Core/Smoke.elab_capture_avoided` pins).  Tagging `hi` under `v :: bs` would rename it and
    reintroduce the capture this exists to avoid. -/
def tagLoops (bs : List String) (t : String) : Circ → Circ
  | .skip        => .skip
  | .X q         => .X (tagE bs t q)
  | .H q         => .H (tagE bs t q)
  | .Rz q k      => .Rz (tagE bs t q) (tagE bs t k)
  | .CX a b      => .CX (tagE bs t a) (tagE bs t b)
  | .CCX a b c   => .CCX (tagE bs t a) (tagE bs t b) (tagE bs t c)
  | .measure q c => .measure (tagE bs t q) (tagE bs t c)
  | .prim n as   => .prim n (as.map (tagE bs t))
  | .call n as m => .call n (as.map (tagE bs t)) (tagM bs t m)
  | .cif c b     => .cif (tagE bs t c) (tagLoops bs t b)
  | .ctrl c b    => .ctrl (tagE bs t c) (tagLoops bs t b)
  | .embed o b   => .embed (tagE bs t o) (tagLoops bs t b)
  | .inv b       => .inv (tagLoops bs t b)
  | .ite p a b   => .ite (tagP bs t p) (tagLoops bs t a) (tagLoops bs t b)
  | .seq a b     => .seq (tagLoops bs t a) (tagLoops bs t b)
  | .forRange v lo hi b =>
      .forRange (v ++ t) (tagE bs t lo) (tagE bs t hi) (tagLoops (v :: bs) t b)
  | .forRangeH v lo hi b =>
      .forRangeH (v ++ t) (tagE bs t lo) (tagE bs t hi) (tagLoops (v :: bs) t b)
  | .forRangeDown v hi b =>
      .forRangeDown (v ++ t) (tagE bs t hi) (tagLoops (v :: bs) t b)

/-- **Inline every `call`, α-renaming the callee's loop binders by inline depth** — the frozen
    language's `expand1` composed with the surface elaborator's renaming discipline.

    `Circ.expand` does the inlining but no renaming, and its own docstring says it is
    "hygiene-by-naming-convention" (GateLang.lean:1240).  `Circ.instantiate` is capture-safe but
    LITERALISES every argument, which destroys the parametric statement.  The third discipline —
    the one `Elab.inlineS` uses — is renaming by depth, so that is what this reproduces. -/
def expandTag (genv : GadgetEnv) : Nat → Nat → Circ → Circ
  | 0,      _, c => c
  | fuel+1, d, c =>
    match c with
    | .call n args m =>
        match genv.find n with
        | some g =>
            let body := tagLoops [] (depthTag (d+1)) (g.body.substE (g.params.zip args))
            expandTag genv fuel (d+1) (if m.isId then body else (Circ.place m body).getD (.call n args m))
        | none   => .call n args m
    | .seq a b     => .seq (expandTag genv fuel d a) (expandTag genv fuel d b)
    | .ite p a b   => .ite p (expandTag genv fuel d a) (expandTag genv fuel d b)
    | .ctrl c b    => .ctrl c (expandTag genv fuel d b)
    | .cif c b     => .cif c (expandTag genv fuel d b)
    | .embed o b   => .embed o (expandTag genv fuel d b)
    | .inv b       => .inv (expandTag genv fuel d b)
    | .forRange v lo hi b  => .forRange v lo hi (expandTag genv fuel d b)
    | .forRangeH v lo hi b => .forRangeH v lo hi (expandTag genv fuel d b)
    | .forRangeDown v hi b => .forRangeDown v hi (expandTag genv fuel d b)
    | c            => c

/-! ### §1c. Expanding the constructors LANGUAGE.md §2 deletes -/

/-- **A SLOT-AWARE wire shift** — what `embed off b` means once it is resolved.

    ⚠ THIS IS NOT `Circ.substE`, and the difference is the whole point of the surface AST.
    `Rz q k`'s `k` is NOT a wire and a loop's bounds are NOT wires, so they are left alone;
    `Core/Smoke.blind_corrupts_rotation_index` and `…_loop_bound` pin what a slot-blind traversal
    does instead.  A `call` CANNOT be shifted — see §7. -/
def wireShiftC (o : GExpr) : Circ → Circ
  | .skip        => .skip
  | .X q         => .X (.add o q)
  | .H q         => .H (.add o q)
  | .Rz q k      => .Rz (.add o q) k
  | .CX a b      => .CX (.add o a) (.add o b)
  | .CCX a b c   => .CCX (.add o a) (.add o b) (.add o c)
  | .measure q c => .measure (.add o q) (.add o c)
  | .prim n as   => .prim n as
  -- ★★★ THE OFFSET IS NO LONGER DROPPED HERE.  This arm used to read `| .call n as => .call n as`
  -- — `wireShiftC_drops_the_offset_on_a_call` was the `rfl` theorem pinning it, and it is why
  -- `refF`'s right-hand side had ALREADY LOST the placement at Shor's stage 2.  `Circ.call` has a
  -- `MapExpr` field now, so the shift is COMPOSED onto it; `MapExpr.shiftAfter` is total
  -- (`gen_comp_isSome`), so there is no fallback branch for a placement to fall into.
  | .call n as m => .call n as (m.shiftAfter o)
  | .cif c b     => .cif (.add o c) (wireShiftC o b)
  | .ctrl c b    => .ctrl (.add o c) (wireShiftC o b)
  | .embed o' b  => .embed o' (wireShiftC o b)
  | .inv b       => .inv (wireShiftC o b)
  | .ite p a b   => .ite p (wireShiftC o a) (wireShiftC o b)
  | .seq a b     => .seq (wireShiftC o a) (wireShiftC o b)
  | .forRange v lo hi b  => .forRange v lo hi (wireShiftC o b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (wireShiftC o b)
  | .forRangeDown v hi b => .forRangeDown v hi (wireShiftC o b)

/-- **THE 18 → 10 MAP.**  Every constructor LANGUAGE.md §2 deletes or derives, expanded into the
    ten `Elab.inFragment` keeps.  `prim` and `call` are the two it CANNOT expand — `prim` because
    it has no definition and `call` because it needs the environment (`expandTag` above). -/
def desugarD : Circ → Circ
  | .CX a b      => .ctrl a (.X b)
  | .CCX a b c   => .ctrl a (.ctrl b (.X c))
  | .embed o b   => wireShiftC o (desugarD b)
  | .inv b       => Circ.reverse (desugarD b)
  | .forRangeH v lo hi b => .forRange v lo hi (desugarD b)
  | .forRangeDown v hi b =>
      .forRange v (.lit 0) hi
        ((desugarD b).substE [(v, .sub (.sub hi (.lit 1)) (.var v))])
  | .skip        => .skip
  | .X q         => .X q
  | .H q         => .H q
  | .Rz q k      => .Rz q k
  | .measure q c => .measure q c
  | .prim n as   => .prim n as
  | .call n as m => .call n as m
  | .cif c b     => .cif c (desugarD b)
  | .ctrl c b    => .ctrl c (desugarD b)
  | .ite p a b   => .ite p (desugarD a) (desugarD b)
  | .seq a b     => .seq (desugarD a) (desugarD b)
  | .forRange v lo hi b => .forRange v lo hi (desugarD b)

/-- The reference lowering of a FROZEN program: resolve its gadgets, then expand the deleted
    constructors.  This is the right-hand side of every decisive theorem below.

    ⚠⚠ **`desugarD` IS NOT FREE ON THE CANONICAL RAIL, AND THE REPO ALREADY KNOWS IT.**
    `Circ.toBaseCom` gives `CX a b` a DEDICATED arm — `Com.embedU (BaseUCom.CNOT a b)`
    (`GateLangLower.lean:72`) — while `ctrl a (X b)` goes through the general `.ctrl` arm
    (`:136`) and comes out as `Com.control? a (Com.embedU (BaseUCom.X b))`.  Same operator,
    DIFFERENT `BaseCom` term, and nothing in the repo identifies them.  So LANGUAGE.md §2's
    "`CX a b` = `ctrl a (X b)`" costs ONE `c_equiv` obligation PER CNOT on the one proof path —
    and the same table row derives `CCX` too.

    This is not speculation about a future cost: `GateLangLower.lean:88-105` records that the
    `.ctrl (.Rz _)` special arm was ADDED for exactly this reason ("identifying THAT with
    `BaseUCom.CZ` is an extra `uc_eval` obligation"), i.e. the frozen lowering already pays to
    keep a derived form from becoming an obligation.  Deriving `CX`/`CCX` re-opens that bill on
    every arithmetic gadget in the tree. -/
def refC (genv : GadgetEnv) (fuel : Nat) (c : Circ) : Circ := desugarD (expandTag genv fuel 0 c)

/-! ## §2. ⚠ THE BRIEF'S EQUALITY, AND WHERE IT NOW HOLDS

⚠⚠ **UPDATED 2026-08-14 BY LANE FIX.**  This section used to read "REFUTED for all five".  That was
correct against the surface as it then stood, and it is the reason FIX 3 exists: the elaborator had
no way to leave a call un-inlined.  It now has one (`SCirc.hold`), `.call` is back in the image, and
the refutation must be restated rather than repeated.

WHAT SURVIVES, VERBATIM: all five frozen programs are outside the TEN-constructor fragment — the
image of a HOLD-FREE surface program, which is exactly the predicate this section always meant.
`Elab.inFragmentNoCall` is that predicate and `elabCore_inFragmentNoCall` proves the containment.

WHAT DOES NOT: `measAdder` is a single `Circ.call`, so the opaque call reaches it EXACTLY —
`measAdder_frozen_program_is_expressible` in §5 is the equality this file said was unachievable.
`lookup` is `X ; call`, the same shape, and would follow from a surface declaration of
`unaryQROM`'s ten parameters (not written here: a stub body for a gadget that is only ever held
would be an unchecked claim sitting in the environment). -/

theorem frozen_dj_has_a_call        : inFragmentNoCall Exercise.Programs.dj        = false := rfl
theorem frozen_grover_has_a_call    : inFragmentNoCall Exercise.Programs.grover    = false := rfl
theorem frozen_measAdder_has_a_call : inFragmentNoCall Exercise.Programs.measAdder = false := rfl
theorem frozen_lookup_has_a_call    : inFragmentNoCall Exercise.Programs.lookup    = false := rfl
theorem frozen_shor_has_a_call      : inFragmentNoCall Exercise.Programs.shor      = false := rfl

/-- ⚠ ATTRIBUTABLE: `dj`, `grover` and `shor` are outside the ELEVEN-constructor fragment too —
    they carry `CX`/`CCX`/`embed`, not merely a `call` — so for those three the refutation below is
    not an artefact of which fragment predicate is used. -/
theorem frozen_dj_is_outside_even_the_full_fragment :
    inFragment Exercise.Programs.dj = false := rfl
theorem frozen_shor_is_outside_even_the_full_fragment :
    inFragment Exercise.Programs.shor = false := rfl

/-- …and `measAdder` is INSIDE it — which is precisely why the opaque call reaches it. -/
theorem frozen_measAdder_is_inside_the_full_fragment :
    inFragment Exercise.Programs.measAdder = true := rfl

/-- **No HOLD-FREE surface program elaborates to the frozen `dj`.**  `grover` and `shor` are the
    same shape; `dj` is the one spelled out because it is the simplest witness. -/
theorem no_surface_program_is_frozen_dj
    (c : SCirc) (slots s' : List (String × GExpr)) (hc : c.holdFree = true) :
    elabCore slots c ≠ .ok (Exercise.Programs.dj, s') := by
  intro h
  have hf := elabCore_inFragmentNoCall c slots Exercise.Programs.dj s' h hc
  rw [frozen_dj_has_a_call] at hf
  exact Bool.noConfusion hf

/-- The same for the composed program of §5 — `shor`, which additionally carries an `embed`.  ⚠ For
    `shor` the hypothesis is not even needed: `embed` is outside BOTH fragments, so this holds for
    every surface program, held calls included. -/
theorem no_surface_program_is_frozen_shor
    (c : SCirc) (slots s' : List (String × GExpr)) :
    elabCore slots c ≠ .ok (Exercise.Programs.shor, s') := by
  intro h
  have hf := elabCore_inFragment c slots Exercise.Programs.shor s' h
  rw [frozen_shor_is_outside_even_the_full_fragment] at hf
  exact Bool.noConfusion hf

/-! ## §3. The map library — LANGUAGE.md §3, verbatim -/

/-- ⚠ `id` IS NOT `shift(0)`.  `shift(0)(i) = 0 + i`, and the printer keeps the `+ 0`
    (GateLang.lean:89 explains why it must).  A gadget the frozen library writes with an explicit
    `base` parameter is placed by `shift(base)`; one written directly on global wires (`djOracle`)
    is placed by `id`, and only `id` reproduces its indices. -/
def progMaps : SMapEnv :=
  [ { name := "id",    params := [],        body := .gen (.var idxVar)
    , doc := "map id(i) = i — for a gadget already written on the caller's wires" }
  , { name := "shift", params := ["a"],     body := shiftMap (.var "a")
    , doc := "map shift(a)(i) = a + i — replaces the frozen `base` parameter and `embed`" }
  , { name := "pair",  params := ["x","y"], body := pairMap (.var "x") (.var "y")
    , doc := "map pair(x,y)(i) = if i = 0: x else: y" }
  , { name := "interleave", params := ["k"], body := interleaveMap (.var "k")
    , doc := "map interleave(k)(i) = 3·i + k — the MeasAdder layout" } ]

/-- `@ id` -/
def idM : SMap := .named "id" []
/-- `@ shift(a)` -/
def shiftM (a : GExpr) : SMap := .named "shift" [a]
/-- `@ pair(x,y)` -/
def pairM (x y : GExpr) : SMap := .named "pair" [x, y]

private def V (s : String) : GExpr := .var s
private def L (n : Nat) : GExpr := .lit n

/-! ## §4. §1 DEUTSCH–JOZSA -/

/-- `gadget djOracle[n+1](n, a): for i < n: if bit i of a: CX(i, n)`

    Width `n+1` — inputs `0 … n-1`, target `n` — which is the FIRST thing the frozen library
    cannot say: `Exercise.Oracles`'s entry has parameters `n, a` and no width at all, so nothing
    records that it owns `n+1` wires. -/
def djOracleG : SGadgetDef :=
  { name := "djOracle", params := ["n","a"], width := .add (V "n") (L 1)
  , doc := "phase oracle for f_a(x) = a·x mod 2 — constant iff a = 0, balanced iff a ≠ 0"
  , body := .for_ "i" (.lit 0) (V "n")
      (.ite (.testBit (V "a") (V "i")) (SCirc.CX (V "i") (V "n")) .skip) }

/-- Deutsch–Jozsa in the minimal surface.  Six statements, one call, one compile-time `if` (inside
    the oracle), no `embed`, no `prim`. -/
def surfDJ : SCirc :=
    .for_ "i" (.lit 0) (V "n") (SCirc.H (V "i"))
  ⨟ SCirc.X (V "n")
  ⨟ SCirc.H (V "n")
  ⨟ .callG "djOracle" [V "n", V "a"] idM
  ⨟ .for_ "i" (.lit 0) (V "n") (SCirc.H (V "i"))
  ⨟ .for_ "i" (.lit 0) (V "n") (SCirc.mzRecord (V "i") (.add (V "rec") (V "i")))

/-! ## §5. §3 THE MEASUREMENT-UNCOMPUTE ADDER

`Exercise.Programs.measAdder` is one call into the SHIPPED `gidneyGadgets` library — eleven gadgets
deep, with the interleaved `a_i, b_i, and_i ↦ 3i, 3i+1, 3i+2` layout.  The surface library below
mirrors that decomposition gadget-for-gadget, because the elaborator α-renames by INLINE DEPTH:
a different factoring gives different binder names and the theorem stops being about the same term.

⚠ EVERY CALL HERE IS `@ id`, AND THAT IS THE FINDING.  The layout is a SLIDING WINDOW — interior
cell `i` touches `3(i-1)+2` from its predecessor and `3(i+1)+1` from its successor — so consecutive
cells OVERLAP.  A wire map places a gadget on an injective image of `[0, w)`, which is fine per
call, but re-expressing the cell on local wires `0 … 5` at `shift(3i-1)` changes every index from
`3(i-1)+2` to `(3i-1)+1`, and those are NOT equal in `Nat` at `i = 0` (`3·(0-1)+2 = 2` versus
`(3·0-1)+1 = 1`).  `interleave` places the REGISTERS, not the CELLS; the cells cannot be placed by
any map without changing the circuit. -/

private def W3 (i : GExpr) : GExpr := .mul (L 3) i

/-! ⚠★ **RE-SYNCED 2026-08-14 WITH THE CORRECTED LIBRARY.**  Two library changes reach the surface
copies below, and `measAdder_is_the_frozen_circuit` is the `rfl` that made re-syncing compulsory
rather than optional:

 1. **THE RELEASE CELL.**  The three carry releases used to be `Circ.mz` — a COMPUTATIONAL-BASIS
    measure-and-reset.  They are now Gidney's X-basis measured AND-uncompute with the
    negated-input Clifford phase fixup (`GidneyPrograms.lean` §2.0), i.e.
    `MeasuredANDNUncompute.measANDNUncompute`.  ⇒ `measANDNReleaseG` below.
 2. **THE `3·(i-1)+2` TRUNCATION GUARD** in `gidneyLast` / `gidneyMeasLastRev`, which at `i = 0`
    aliased onto `3·i+2` and emitted `CX(2,2)`.

★ THE SURFACE LANGUAGE NEEDED NO NEW SYNTAX FOR EITHER.  `H`, `measure`/`when_`, `ite` and the
derived `CZ` were all already constructors or derived forms (`Syntax.lean` §5), which is itself
evidence for the exercise's claim: the corrected paper-faithful cell is expressible in the ten
constructors as written. -/

/-- The surface spelling of `GidneyPrograms.measANDNRelease r t c` — X-basis measure of the carry,
    then on outcome 1 the fixup `X t ; CZ r t ; X t` and the reset `X c`.

    ⚠ `SCirc.CZ`, NOT `H t ; CX r t ; H t`: on the value rail `runAt` sends `H` to the identity,
    so the `H;CX;H` spelling would evaluate as a bare `CX r t` under the conditional and silently
    XOR read into target.  `CZ` = `ctrl a (Rz b 0)` evaluates to the identity there, which is why
    the correction is invisible to every value-level test — and why no fuzz corpus caught the
    original defect. -/
private def measANDNReleaseG (r t c : GExpr) : SCirc :=
  SCirc.H c
  ⨟ .measure c slotVar
  ⨟ .when_ slotVar ((SCirc.X t ⨟ SCirc.CZ r t ⨟ SCirc.X t) ⨟ SCirc.X c)

def gidneyFirstG : SGadgetDef :=
  { name := "gidneyFirst", params := [], width := L 5
  , doc := "first carry cell: CCX(0,1,2) ; CX(2,3) ; CX(2,4)"
  , body := SCirc.CCX (L 0) (L 1) (L 2) ⨟ SCirc.CX (L 2) (L 3) ⨟ SCirc.CX (L 2) (L 4) }

def gidneyInteriorG : SGadgetDef :=
  { name := "gidneyInterior", params := ["i"], width := .add (W3 (.add (V "i") (L 1))) (L 2)
  , doc := "interior carry cell i"
  , body :=
      SCirc.CCX (W3 (V "i")) (.add (W3 (V "i")) (L 1)) (.add (W3 (V "i")) (L 2))
    ⨟ SCirc.CX (.add (W3 (.sub (V "i") (L 1))) (L 2)) (.add (W3 (V "i")) (L 2))
    ⨟ SCirc.CX (.add (W3 (V "i")) (L 2)) (W3 (.add (V "i") (L 1)))
    ⨟ SCirc.CX (.add (W3 (V "i")) (L 2)) (.add (W3 (.add (V "i") (L 1))) (L 1)) }

def gidneyLastG : SGadgetDef :=
  { name := "gidneyLast", params := ["i"], width := .add (W3 (V "i")) (L 3)
  , doc := "last carry cell i"
    -- ⚠★ TRUNCATION GUARD, mirroring the library: `3·(i-1)+2` is `Nat` subtraction and truncates
    -- onto `3·i+2` at `i = 0`, which this gadget IS reached at (`gidneyForward 1`).  At `i = 0`
    -- there is no incoming carry (`c₀ = 0`), so the guarded arm is the honest circuit, not a patch.
  , body :=
      SCirc.CCX (W3 (V "i")) (.add (W3 (V "i")) (L 1)) (.add (W3 (V "i")) (L 2))
    ⨟ .ite (.nonzero (V "i"))
        (SCirc.CX (.add (W3 (.sub (V "i") (L 1))) (L 2)) (.add (W3 (V "i")) (L 2)))
        .skip }

def gidneyForwardPropG : SGadgetDef :=
  { name := "gidneyForwardProp", params := ["m"], width := .add (W3 (V "m")) (L 5)
  , doc := "for i < m: if i ≠ 0 then interior(i) else first"
  , body := .for_ "i" (.lit 0) (V "m")
      (.ite (.nonzero (V "i"))
        (.callG "gidneyInterior" [V "i"] idM)
        (.callG "gidneyFirst" [] idM)) }

def gidneyForwardG : SGadgetDef :=
  { name := "gidneyForward", params := ["n"], width := .add (W3 (V "n")) (L 2)
  , doc := "forward carry sweep of an n-bit Gidney adder (n Toffoli)"
  , body := .callG "gidneyForwardProp" [.sub (V "n") (L 1)] idM
          ⨟ .callG "gidneyLast" [.sub (V "n") (L 1)] idM }

def finalCxCascadeG : SGadgetDef :=
  { name := "finalCxCascade", params := ["n"], width := .add (W3 (V "n")) (L 2)
  , doc := "for i < n: CX(3i, 3i+1)"
  , body := .for_ "i" (.lit 0) (V "n") (SCirc.CX (W3 (V "i")) (.add (W3 (V "i")) (L 1))) }

def gidneyMeasLastRevG : SGadgetDef :=
  { name := "gidneyMeasLastRev", params := ["i","cb"], width := .add (W3 (V "i")) (L 3)
    -- ONE private record: the release measures its AND ancilla and reads it back adjacently.
  , cwidth := L 1
  , doc := "measured release of the last carry"
    -- ⚠★ same truncation guard as `gidneyLast`, same reason: called at `i = n-1`, so `n = 1`
    -- reaches `i = 0`.
  , body := .ite (.nonzero (V "i"))
              (SCirc.CX (.add (W3 (.sub (V "i") (L 1))) (L 2)) (.add (W3 (V "i")) (L 2)))
              .skip
          ⨟ measANDNReleaseG (W3 (V "i")) (.add (W3 (V "i")) (L 1)) (.add (W3 (V "i")) (L 2)) }

def gidneyMeasInteriorRevG : SGadgetDef :=
  { name := "gidneyMeasInteriorRev", params := ["i","cb"]
  , width := .add (W3 (.add (V "i") (L 1))) (L 2)
  , cwidth := L 1
  , doc := "measured release of interior carry i"
  , body :=
      SCirc.CX (.add (W3 (V "i")) (L 2)) (.add (W3 (.add (V "i") (L 1))) (L 1))
    ⨟ SCirc.CX (.add (W3 (V "i")) (L 2)) (W3 (.add (V "i") (L 1)))
    ⨟ SCirc.CX (.add (W3 (.sub (V "i") (L 1))) (L 2)) (.add (W3 (V "i")) (L 2))
      -- the caller keeps `i ≥ 1` (`i = n-2-k`, `k < n-2`), so no guard is needed here.
    ⨟ measANDNReleaseG (W3 (V "i")) (.add (W3 (V "i")) (L 1)) (.add (W3 (V "i")) (L 2)) }

def gidneyMeasFirstRevG : SGadgetDef :=
  { name := "gidneyMeasFirstRev", params := ["cb"], width := L 5, cwidth := L 1
  , doc := "measured release of the first carry"
    -- `i = 0`: read `0`, target `1`, carry `2`.  `c₀ = 0`, so this carry fires with `a₀ ∧ b₀`,
    -- which on the post-`finalCx` wires is `read₀ ∧ ¬target₀` — the same ANDN cell.
  , body := SCirc.CX (L 2) (L 4) ⨟ SCirc.CX (L 2) (L 3) ⨟ measANDNReleaseG (L 0) (L 1) (L 2) }

def gidneyMeasReverseG : SGadgetDef :=
  { name := "gidneyMeasReverse", params := ["n","cb"], width := .add (W3 (V "n")) (L 2)
  , doc := "Last(n-1) ; Interior(n-2 .. 1) descending ; First — Toffoli-free"
  , body := .callG "gidneyMeasLastRev" [.sub (V "n") (L 1), V "cb"] idM
          ⨟ .for_ "k" (.lit 0) (.sub (V "n") (L 2))
              (.callG "gidneyMeasInteriorRev"
                [.sub (.sub (V "n") (L 2)) (V "k"), V "cb"] idM)
          ⨟ .callG "gidneyMeasFirstRev" [V "cb"] idM }

def gidneyAddMeasuredG : SGadgetDef :=
  { name := "gidneyAddMeasured", params := ["n","cb"], width := .add (W3 (V "n")) (L 2)
  , doc := "THE measured Gidney adder: forward ; finalCx ; measured reverse (n Toffoli)"
  , body := .callG "gidneyForward" [V "n"] idM
          ⨟ .callG "finalCxCascade" [V "n"] idM
          ⨟ .callG "gidneyMeasReverse" [V "n", V "cb"] idM }

/-- The measured adder in the minimal surface: one call, as in the frozen program. -/
def surfMeasAdder : SCirc := .callG "gidneyAddMeasured" [V "n", V "cb"] idM

/-- The SAME program with the call HELD at gadget level (FIX 3) — one marker apart from
    `surfMeasAdder`, and nothing else differs. -/
def surfMeasAdderHeld : SCirc := SCirc.hold "gidneyAddMeasured" [V "n", V "cb"] idM

def measAdderWidth : GExpr := .add (W3 (V "n")) (L 2)

/-- The gadget library of the ported programs. -/
def progGadgets : SGadgetEnv :=
  [ djOracleG
  , gidneyFirstG, gidneyInteriorG, gidneyLastG, gidneyForwardPropG, gidneyForwardG
  , finalCxCascadeG, gidneyMeasLastRevG, gidneyMeasInteriorRevG, gidneyMeasFirstRevG
  , gidneyMeasReverseG, gidneyAddMeasuredG ]

/-- Top-level width for DJ: the records end the register. -/
def djWidth : GExpr := .add (V "rec") (V "n")

/-- ★★★ **THE DECISIVE THEOREM FOR DEUTSCH–JOZSA.**

    The surface program elaborates to EXACTLY the frozen `Exercise.Programs.dj` with its gadget
    resolved and its derived constructors expanded.  No `nSeq`: both sides are already right-nested,
    so `seq`-association is not being used to paper over anything. -/
theorem dj_is_the_frozen_circuit :
    elabCirc progGadgets progMaps djWidth surfDJ
      = .ok (refC Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.dj) := rfl

/-- …and the elaborated program is in the ten-constructor fragment and `classicalOK`. -/
theorem dj_elab_inFragment :
    (elabCirc progGadgets progMaps djWidth surfDJ).map inFragment = .ok true := rfl

theorem dj_elab_classicalOK :
    (elabCirc progGadgets progMaps djWidth surfDJ).map Circ.classicalOK = .ok true := rfl

/-- ★★★ **THE DECISIVE THEOREM FOR THE MEASUREMENT-UNCOMPUTE ADDER.**

    ⚠ `nSeq` IS REQUIRED HERE AND IT WAS NOT FOR DJ — and it is required on BOTH sides, which is
    exactly what the brief sanctions ("up to `seq`-association").  Two independent causes:
      * `gidneyFirst` and `gidneyInterior` are written LEFT-nested in the shipped library
        (`(a ⨾ b) ⨾ c`), and the surface's `⨟` is `infixr`, so it cannot produce that shape;
      * INLINING itself re-associates.  `gidneyAddMeasured`'s body is `A ⨟ B ⨟ C` = `seq A (seq B C)`,
        and `A` (`gidneyForward`) is itself a two-element chain, so the inlined term is
        `seq (seq _ _) (seq _ _)`.  No writing convention avoids this: it is a property of
        substituting a chain into a chain, and it applies to `Circ.expand` identically. -/
theorem measAdder_is_the_frozen_circuit :
    (elabCirc progGadgets progMaps measAdderWidth surfMeasAdder).map nSeq
      = (.ok (nSeq (refC FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
                         Exercise.Programs.measAdder)) : Except ElabErr Circ) := rfl

/-- Is the LEFT child of the top `seq` itself a `seq`?  The cheapest observable that separates the
    two association shapes; used only to make the next theorem ATTRIBUTABLE. -/
def leftChildIsSeq : Circ → Bool
  | .seq (.seq _ _) _ => true
  | _                 => false

/-- BOTH sides are left-nested at the top — inlining a chain into a chain does that, on either
    road — and the right-nested normal form is neither of them. -/
theorem measAdder_lhs_is_left_nested :
    (elabCirc progGadgets progMaps measAdderWidth surfMeasAdder).map leftChildIsSeq
      = .ok true := rfl

theorem measAdder_rhs_is_left_nested :
    leftChildIsSeq (refC FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
                         Exercise.Programs.measAdder) = true := rfl

theorem measAdder_normal_form_is_right_nested :
    leftChildIsSeq (nSeq (refC FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
                               Exercise.Programs.measAdder)) = false := rfl

/-- ⚠ `nSeq` IS NOT A NO-OP HERE — so the theorem above really is stated "up to `seq`-association"
    and is not quietly claiming more.  ATTRIBUTABLE: the witness is the top node's association and
    nothing else. -/
theorem measAdder_seq_association_really_differs :
    nSeq (refC FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
               Exercise.Programs.measAdder)
      ≠ refC FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 256
             Exercise.Programs.measAdder := by
  intro h
  have h2 := congrArg leftChildIsSeq h
  rw [measAdder_normal_form_is_right_nested, measAdder_rhs_is_left_nested] at h2
  exact Bool.noConfusion h2

theorem measAdder_elab_inFragment :
    (elabCirc progGadgets progMaps measAdderWidth surfMeasAdder).map inFragment = .ok true := rfl

theorem measAdder_elab_classicalOK :
    (elabCirc progGadgets progMaps measAdderWidth surfMeasAdder).map Circ.classicalOK
      = .ok true := rfl

/-! ### §5b. ★★★ FIX 3 — THE BRIEF'S EQUALITY, ACHIEVED ON A FROZEN PROGRAM

§2 said no surface program equals any of the five.  With the opaque call that is no longer true for
`measAdder`: the frozen program IS a single `Circ.call`, and `hold` emits exactly that.

⚠ THE TWO ELABORATIONS COEXIST, FROM ONE SURFACE LIBRARY.  `surfMeasAdder` (inline) gives the
RESOLVED circuit — 11 gadgets deep, `measAdder_is_the_frozen_circuit` — and `surfMeasAdderHeld`
gives the frozen program VERBATIM.  So the choice "hold or expand" is now the program's to make,
which is what `Circ.call` was for; and because the gadget is fully defined in `progGadgets`, holding
it is not a way of avoiding the definition. -/

/-- ★★★ `hold gidneyAddMeasured[n, cb] @ id` elaborates to `Exercise.Programs.measAdder` ON THE
    NOSE — no normaliser, no `nSeq`, no `refC`. -/
theorem measAdder_frozen_program_is_expressible :
    elabCirc progGadgets progMaps measAdderWidth surfMeasAdderHeld
      = .ok Exercise.Programs.measAdder := rfl

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL — the INLINE twin does not.  Same gadget, same arguments, same
    map; only the `!hold!` marker differs, and the result is the fully resolved circuit instead. -/
theorem measAdder_inline_twin_is_not_the_frozen_program :
    elabCirc progGadgets progMaps measAdderWidth surfMeasAdder
      ≠ (.ok Exercise.Programs.measAdder : Except ElabErr Circ) := by
  intro h
  have hr : Except.map leftChildIsSeq (.ok Exercise.Programs.measAdder : Except ElabErr Circ)
      = .ok false := rfl
  have h2 := congrArg (Except.map leftChildIsSeq) h
  rw [measAdder_lhs_is_left_nested, hr] at h2
  exact absurd h2 (by simp)

/-- …and the held program IS in the eleven-constructor image, while failing `classicalOK` — the
    price FIX 3 charges, stated rather than hidden (`Circ.classicalOK` returns `false` on `.call`
    by design, GateLang.lean:717-721). -/
theorem measAdder_held_inFragment :
    (elabCirc progGadgets progMaps measAdderWidth surfMeasAdderHeld).map inFragment
      = .ok true := rfl

theorem measAdder_held_is_not_classicalOK :
    (elabCirc progGadgets progMaps measAdderWidth surfMeasAdderHeld).map Circ.classicalOK
      = .ok false := rfl

/-- …and the ledger says which body went unchecked, so the much shorter residual list is not a
    claim of a cleaner program.  (residual, discharged, held) = (1, 1, 1): the ONE call site's
    injectivity is discharged (`id` is affine, coefficient 1), its `fits` stays residual because
    `3n+2` is symbolic — §8c's finding, unchanged — and the ONE skipped body is named.

    ⚠ Compare `measAdder_obligation_counts`: the INLINE twin has 39 residual and 11 discharged.
    Holding the gadget does not make those 39 conditions true, it moves them to the callee's own
    definition, and `held` is where the report says so. -/
theorem measAdder_held_is_reported :
    (elabProgram progGadgets progMaps measAdderWidth surfMeasAdderHeld).map
        (fun r => (r.residual.length, r.discharged.length, r.held.length))
      = .ok (1, 1, 1) := rfl

/-! ## §6. §2 GROVER — THE `lo` OBSTRUCTION IS GONE (LANE FIX, 2026-08-14)

⚠⚠ **THIS SECTION USED TO BE A REFUTATION AND IT NO LONGER IS.**  What it said was true of the
surface as it then stood: `for_` hard-coded `lo = .lit 0`, so `Exercise.Oracles`'s `andChain` —
reached from `grover` through `groverDiffusion` → `mcz`, and written `forRange "j" 1 (n-2)` — was
outside the image, and `elabCore_zeroLo` / `no_surface_program_is_resolved_grover` proved it.

FIX 1 carries BOTH bounds (`for lo <= i < hi:`), so `elabCore_zeroLo` is now FALSE and both
theorems are DELETED rather than weakened — a refuted theorem must not survive as a weaker one that
still reads like the original claim.  What replaces them is the converse, below and in
`Core/Smoke.lean` §9, which pins the surface against `andChain`'s own loop header.

⚠ WHAT IS STILL OPEN FOR GROVER, and it is NOT `lo`.  `mcz` uncomputes its AND chain with
`Circ.inv`; resolving that runs `Circ.reverse`, whose loop-index mirror is `(lo + hi) - 1 - v`.
FIX 1 also changed the surface's `revC` to that exact term (it could only spell `hi - 1 - v`
before), so the two now agree syntactically — but `grover` reaches `mcz` through `groverOracle`
and `groverDiffusion`, which this file has not ported, so no equality is claimed here. -/

/-- Every `forRange`/`forRangeH` in the term starts at 0 — the surface's only loop shape. -/
def zeroLo : Circ → Bool
  | .forRange _ lo _ b  => (lo == .lit 0) && zeroLo b
  | .forRangeH _ lo _ b => (lo == .lit 0) && zeroLo b
  | .forRangeDown _ _ b => zeroLo b
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => zeroLo b
  | .ite _ a b | .seq a b => zeroLo a && zeroLo b
  | _ => true

private theorem eBindError {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl
private theorem eBindOk {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- The resolved Grover carries a loop that does NOT start at 0 (`andChain`'s `forRange j 1 (n-2)`).
    Still true, and now it is the TARGET rather than the obstruction. -/
theorem frozen_grover_has_a_nonzero_lo :
    zeroLo (refC Exercise.Oracles.exerciseGadgets 64 Exercise.Programs.grover) = false := rfl

/-- ★ **AND THE SURFACE NOW EMITS THAT LOOP.**  `for 1 <= j < n-2: X(j)` elaborates to
    `Circ.forRange "j" 1 (n-2)` — the shape `elabCore_zeroLo` used to forbid.  Top level, so the
    binder is not renamed. -/
theorem surface_emits_the_grover_loop :
    elabCore [] (.for_ "j" (L 1) (.sub (V "n") (L 2)) (SCirc.X (V "j")))
      = .ok (.forRange "j" (L 1) (.sub (V "n") (L 2)) (.X (V "j")), []) := rfl

/-- …and the term it emits is one `zeroLo` REJECTS — so the deleted refutation really was about
    this, and the replacement is not a weaker restatement of it. -/
theorem surface_loop_is_not_zeroLo :
    zeroLo (.forRange "j" (L 1) (.sub (V "n") (L 2)) (.X (V "j"))) = false := rfl

/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL: the same loop at `lo = 0` IS `zeroLo`.  Only the lower bound
    differs between this and the theorem above, so `zeroLo` is measuring `lo` and nothing else. -/
theorem surface_loop_at_zero_is_zeroLo :
    zeroLo (.forRange "j" (L 0) (.sub (V "n") (L 2)) (.X (V "j"))) = true := rfl

/-- The SECOND Grover obstruction the port lane recorded — `Circ.reverse`'s loop-index mirror is
    `(lo + hi) - 1 - v` (GateLang.lean:893-899) while the surface's `revC` could only produce
    `hi - 1 - v`, and at `lo = 0` those are equal as NUMBERS but are different TERMS, so no `rfl`
    bridges them.

    ⚠ LANE FIX: `SCirc.revC` now produces `(lo + hi) - 1 - v` verbatim, so the surface and the
    target agree.  This theorem is KEPT because what it states is a fact about two `GExpr`s, and it
    is the reason the change was needed; it is no longer a statement about the surface. -/
theorem reverse_mirror_terms_differ :
    (GExpr.sub (.sub (.add (.lit 1) (.var "h")) (.lit 1)) (.var "v"))
      ≠ (GExpr.sub (.sub (.var "h") (.lit 1)) (.var "v")) := by
  intro h; injection h with h1 _; injection h1 with h2 _; exact GExpr.noConfusion h2

/-- ★ **…AND THE TWO REVERSALS NOW AGREE, AT ARBITRARY BOUNDS.**  Reversing in the SURFACE and then
    elaborating gives the same `Circ` term as elaborating and then reversing with `Circ.reverse`.
    Universally quantified over `v`, `lo` and `hi`, so it is not a check at one instantiation. -/
theorem surface_revC_matches_circ_reverse (v : String) (lo hi : GExpr) :
    elabCore [] (SCirc.revC (.for_ v lo hi (SCirc.X (.var v))))
      = .ok (Circ.reverse (.forRange v lo hi (.X (.var v))), []) := rfl

/-! ## §7. §4 THE WINDOWED LOOKUP — THE COMPILE-TIME `if` NOW RESOLVES (LANE FIX, 2026-08-14)

⚠⚠ **THIS SECTION USED TO BE A REFUTATION AND IT NO LONGER IS.**  `LANGUAGE.md` §1 row 7 says the
compile-time `if p: a else: b` is "resolved during elaboration"; `Elab.inlineS` used to elaborate
BOTH branches unconditionally, so every recursive gadget in the repo (`unaryQROMSeg`,
`grayWalkOneHot`, …) had no base case and the elaborator ran out of fuel EVEN AT A LITERAL DEPTH.
`recursion_is_not_elaborable` and `recursion_is_not_elaborable_at_higher_fuel` pinned that, and both
are now FALSE and DELETED.

FIX 2: the predicate is evaluated against the substitution in force; if it is CLOSED, only the taken
branch is elaborated; if it is not, the `ite` is KEPT and no branch is guessed.  Both behaviours are
pinned below on the same gadget, so the difference is attributable to the ARGUMENT alone. -/

/-- A two-line recursive gadget, the shape every QROM in the repo has. -/
def recG : SGadgetDef :=
  { name := "recG", params := ["d"], width := L 1
  , doc := "if d ≠ 0: X(0) ; recG[d-1]  else: skip — the unary-iteration recursion, minimised"
  , body := .ite (.nonzero (V "d"))
      (SCirc.X (L 0) ⨟ .callG "recG" [.sub (V "d") (L 1)] idM) .skip }

/-- ★★ **AT A LITERAL DEPTH OF 2 THE RECURSION NOW TERMINATES**, and the base case is the `skip`
    arm the guard selects.  (`idM` is `i ↦ i`, so no `0 +` accumulates through the map stack.) -/
theorem recursion_is_elaborable :
    elabCirc (progGadgets ++ [recG]) progMaps (L 1) (.callG "recG" [L 2] idM)
      = .ok (.seq (.X (L 0)) (.seq (.X (L 0)) .skip)) := rfl

/-- …and at depth 3 it is one `X` longer, so the unrolling follows the argument rather than the
    fuel. -/
theorem recursion_is_elaborable_at_depth_three :
    elabCirc (progGadgets ++ [recG]) progMaps (L 1) (.callG "recG" [L 3] idM)
      = .ok (.seq (.X (L 0)) (.seq (.X (L 0)) (.seq (.X (L 0)) .skip))) := rfl

set_option maxRecDepth 8000 in
/-- ⚠ ATTRIBUTABLE NEGATIVE CONTROL.  The SAME gadget at a SYMBOLIC depth still exhausts its fuel —
    correctly: `recG[d]` with `d` unknown has no finite unrolling, and the honest verdict for that is
    a LOUD failure, not a guessed branch.  Only the argument differs from the two theorems above. -/
theorem recursion_at_symbolic_depth_is_still_out_of_fuel :
    elabCirc (progGadgets ++ [recG]) progMaps (L 1) (.callG "recG" [V "d"] idM)
      = .error (.outOfFuel "inlineS") := rfl

/-- The frozen `lookup` is still outside the TEN-constructor image — it is `X ; call`, and a
    hold-free surface program cannot produce a `call`.  ⚠ It is INSIDE the eleven-constructor one:
    with FIX 3 the shape is reachable, and §2 records what is missing (a surface declaration of
    `unaryQROM`'s ten parameters). -/
theorem frozen_lookup_stays_a_call :
    inFragmentNoCall (refC FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets 128
                     Exercise.Programs.lookup) = false := rfl

-- ⚠ NOT PINNED, AND THE REASON IS MECHANICAL, NOT A HEDGE: the companion
-- `inFragment (refC … lookup) = true` needs the WHOLE expanded term traversed (a `false` verdict
-- short-circuits on `&&`; a `true` one cannot), and `refC gidneyGadgets 128 lookup` exhausts the
-- `whnf` heartbeat budget.  The claim it would make is already covered by `elabCore_inFragment`.

/-! ## §8. §5 VANILLA SHOR — two stages port EXACTLY, two do not

`Exercise.Programs.shor` is four stages.  Stages 1 and 4 (`nparH`, `measurePhase`) port on the nose;
stage 2 is blocked by the ABSENCE OF AN OPAQUE CALL and stage 3 by the map's ARITHMETIC POSITION. -/

/-- `gadget nparH[n]: for i < n: H(i)` — the frozen `base` parameter is GONE, replaced by the map.
    This is LANGUAGE.md §3's claim ("replaces `at offset m:` entirely") working exactly as designed. -/
def nparHG : SGadgetDef :=
  { name := "nparH", params := ["n"], width := V "n"
  , doc := "H on every wire — placement is the caller's map, not a `base` parameter"
  , body := .for_ "i" (.lit 0) (V "n") (SCirc.H (V "i")) }

/-- ★ **STAGE 1 PORTS EXACTLY**, and the `base` parameter really is replaced by `shift`. -/
theorem nparH_stage_is_the_frozen_circuit :
    elabCirc (progGadgets ++ [nparHG]) progMaps (V "dim")
        (.callG "nparH" [V "m"] (shiftM (L 0)))
      = .ok (refC Exercise.Oracles.exerciseGadgets 64
              (Circ.call "nparH" [V "m", L 0] MapExpr.idM)) := rfl

/-- ⚠ `measurePhase` SPANS TWO REGISTERS — the phase wires `[base, base+n)` and the record wires
    `[rec, rec+n)`.  A call carries ONE map, and `Ctx.wireOf` pushes EVERY wire of the body through
    it, so one map cannot move the phase register and leave the records alone.  The only way to port
    this gadget is to KEEP a base parameter and place it with `id` — i.e. to not use the mechanism
    that was supposed to replace base parameters.  That is the finding; the theorem below is what
    the workaround buys. -/
def measurePhaseG : SGadgetDef :=
  { name := "measurePhase", params := ["n","base","rec"], width := .add (V "base") (V "n")
    -- ONE record, REBOUND each trip: `mzRecord` binds and reads inside a single loop body, so
    -- the live count is 1 regardless of `n`.  This is why `cwidth` counts DISTINCT records and
    -- not measurements.
  , cwidth := L 1
  , doc := "⚠ KEEPS `base` as a parameter: a single wire map cannot serve two registers"
  , body := .for_ "i" (.lit 0) (V "n")
      (SCirc.mzRecord (.add (V "base") (V "i")) (.add (V "rec") (V "i"))) }

/-- ★ **STAGE 4 PORTS EXACTLY — but only via the `id` map and a retained `base` parameter.** -/
theorem measurePhase_stage_is_the_frozen_circuit :
    elabCirc (progGadgets ++ [measurePhaseG]) progMaps (V "dim")
        (.callG "measurePhase" [V "m", L 0, V "rec"] idM)
      = .ok (refC Exercise.Oracles.exerciseGadgets 64
              (Circ.call "measurePhase" [V "m", L 0, V "rec"] MapExpr.idM)) := rfl

/-- The wire targeted by the first `ctrl _ (X _)` in a term — the record CNOT of `mzRecord`.
    A one-field probe, so the next theorem is ATTRIBUTABLE to that wire and nothing else. -/
def firstCtrlTarget : Circ → Option GExpr
  | .ctrl _ (.X q) => some q
  | .seq a b => match firstCtrlTarget a with
                | some q => some q
                | none   => firstCtrlTarget b
  | .cif _ b | .ctrl _ b | .forRange _ _ _ b => firstCtrlTarget b
  | _ => none

/-- Placed by `shift(0)`, the RECORD wire comes out as `0 + (rec + i)` — the map moved it. -/
theorem measurePhase_shift_record_wire :
    (elabCirc (progGadgets ++ [measurePhaseG]) progMaps (V "dim")
        (.callG "measurePhase" [V "m", L 0, V "rec"] (shiftM (L 0)))).map firstCtrlTarget
      = .ok (some (.add (L 0) (.add (V "rec") (V "i@")))) := rfl

/-- Placed by `id`, it comes out as `rec + i` — the frozen program's own wire. -/
theorem measurePhase_id_record_wire :
    (elabCirc (progGadgets ++ [measurePhaseG]) progMaps (V "dim")
        (.callG "measurePhase" [V "m", L 0, V "rec"] idM)).map firstCtrlTarget
      = .ok (some (.add (V "rec") (V "i@"))) := rfl

/-- ⚠ **ONE MAP CANNOT SERVE TWO REGISTERS.**  The same gadget placed by `shift(0)` instead of `id`
    is a DIFFERENT CIRCUIT: `Ctx.wireOf` pushes EVERY wire through the map, so the record register
    is displaced along with the phase register.  ATTRIBUTABLE: only the map changed. -/
theorem measurePhase_shift_map_moves_the_record_register :
    elabCirc (progGadgets ++ [measurePhaseG]) progMaps (V "dim")
        (.callG "measurePhase" [V "m", L 0, V "rec"] (shiftM (L 0)))
      ≠ elabCirc (progGadgets ++ [measurePhaseG]) progMaps (V "dim")
        (.callG "measurePhase" [V "m", L 0, V "rec"] idM) := by
  intro h
  have h2 := congrArg (Except.map firstCtrlTarget) h
  rw [measurePhase_shift_record_wire, measurePhase_id_record_wire] at h2
  injection h2 with h3
  injection h3 with h4
  injection h4 with h5 _
  exact GExpr.noConfusion h5


/-- ⚠⚠ **THE MAP COMPOSES ON THE OUTSIDE; THE FROZEN GADGETS BAKE THE BASE INSIDE.**
    `qftInv`'s bit reversal calls `swapW` at `(base + n) - 1 - i`.  A `swap[2] @ pair(i, n-1-i)`
    inside a gadget placed at `shift(base)` can only produce `base + ((n - 1) - i)`.  In `Nat`
    those are DIFFERENT FUNCTIONS, not merely different spellings — subtraction truncates. -/
theorem base_inside_vs_outside_is_not_the_same_wire :
    (GExpr.add (.lit 5) (.sub (.sub (.var "n") (.lit 1)) (.var "i"))).eval [("n",0),("i",0)] []
      ≠ (GExpr.sub (.sub (.add (.lit 5) (.var "n")) (.lit 1)) (.var "i")).eval
          [("n",0),("i",0)] [] := by
  intro h
  have hl : (GExpr.add (.lit 5) (.sub (.sub (.var "n") (.lit 1)) (.var "i"))).eval
              [("n",0),("i",0)] [] = 5 := rfl
  have hr : (GExpr.sub (.sub (.add (.lit 5) (.var "n")) (.lit 1)) (.var "i")).eval
              [("n",0),("i",0)] [] = 4 := rfl
  rw [hl, hr] at h
  omega

/-- ⚠ **STAGE 2 — WHAT FIX 3 GIVES AND WHAT IT DOES NOT.**  `Exercise.Programs.shor`'s middle stage
    is `ctrl j (embed m (call "modMulMCP" …))`, and `modMulMCP` lives in
    `FormalRV.Shor.Program.Gadgets.shorGadgets` — the frozen program holds it OPAQUE, which is
    exactly what `Circ.call` is for.  The port lane recorded "the surface has no opaque call"; it
    has one now (`SCirc.hold`), so the `call` half of the obstruction is gone.

    ⚠ THE `embed` HALF IS NOT.  A held call cannot be placed by a wire map — a map is applied by
    SUBSTITUTION and there is no body to substitute into — so `hold` is restricted to the identity
    and `Elab` refuses anything else.  The frozen stage places `modMulMCP` at offset `m` with
    `Circ.embed`, which this fragment excludes on purpose.  So stage 2 ports only if `modMulMCP`
    takes its base as a PARAMETER; as written it does not, and the theorem below still stands. -/
theorem frozen_shor_keeps_an_opaque_call :
    inFragmentNoCall (refC Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor)
      = false := rfl

/-- ⚠⚠ **AND HERE THE UNIVERSAL REFUTATION IS GONE — `no_surface_program_is_resolved_shor` IS
    DELETED, NOT WEAKENED.**  It was proved from `inFragment (refC … shor) = false`, and that
    equation is now FALSE: `refC` = `desugarD ∘ expandTag`, `desugarD (.embed o b)` is
    `wireShiftC o (desugarD b)`, and `wireShiftC` CONSUMES the `embed` node — so the resolved term
    carries no `embed` at all, only the un-inlined `call "modMulMCP"`, which FIX 3 admits.

    ⚠ THE PLACEMENT IS SILENTLY LOST IN `refC`, NOT IN THE SURFACE.  `wireShiftC`'s own arm for a
    call is `| .call n as => .call n as` (this file, §1c) — the offset `m` is dropped on the floor.
    So `refC … shor` is not a faithful resolution of stage 2 in the first place, and any equality
    against it would have been an equality against a term that already lost the offset.  Nothing
    here claims the resolved `shor` IS reachable; what is claimed is only that the FRAGMENT
    argument no longer refutes it.  The surviving, PINNED obstruction is `bitreversal_differs`
    (§8b) — a specific wire, not a universal statement. -/
theorem frozen_shor_resolved_is_inside_the_full_fragment :
    inFragment (refC Exercise.Oracles.exerciseGadgets 128 Exercise.Programs.shor) = true := rfl

/-- …while the UNRESOLVED frozen `shor` still carries its `embed`, so `no_surface_program_is_frozen_shor`
    (§2) is untouched.  ATTRIBUTABLE: the only difference between these two terms is `refC`. -/
theorem frozen_shor_unresolved_keeps_its_embed :
    inFragment Exercise.Programs.shor = false := rfl

/-- ★ What DOES port: the stage with the base as a parameter.  `ctrl j: hold modMulP[…] @ id`
    emits `ctrl j (call "modMulP" …)` — the frozen shape minus the `embed`, i.e. exactly the
    program the surface can express once the gadget carries its own base. -/
def modMulPG : SGadgetDef :=
  { name := "modMulP", params := ["bits","N","x","xinv","base"]
  , width := .add (V "base") (V "bits")
  , doc := "⚠ KEEPS `base` as a PARAMETER — the only way a HELD gadget can be placed"
  , body := .for_ "i" (.lit 0) (V "bits") (SCirc.X (.add (V "base") (V "i"))) }

theorem shor_stage2_ports_with_a_base_parameter :
    elabCirc (progGadgets ++ [modMulPG]) progMaps (V "dim")
        (.ctrl (V "j") (SCirc.hold "modMulP" [V "bits", V "N", V "x", V "xinv", V "m"] idM))
      = .ok (.ctrl (V "j")
              (.call "modMulP" [V "bits", V "N", V "x", V "xinv", V "m"] MapExpr.idM)) := rfl

/-- ★★★ …AND THE PLACEMENT THE FROZEN PROGRAM ACTUALLY USES IS NOW HONOURED.  This theorem used
    to read `= .error (.heldNeedsIdentityMap "modMulP" …)`.  ATTRIBUTABLE: only the map differs
    from the theorem above, and only the `place` FIELD differs in the two results — so the gadget
    no longer needs the `base` PARAMETER the theorem above had to keep. -/
theorem shor_stage2_under_a_shift_map_is_placed :
    elabCirc (progGadgets ++ [modMulPG]) progMaps (V "dim")
        (.ctrl (V "j") (SCirc.hold "modMulP" [V "bits", V "N", V "x", V "xinv", V "m"]
                          (shiftM (V "m"))))
      = .ok (.ctrl (V "j")
              (.call "modMulP" [V "bits", V "N", V "x", V "xinv", V "m"]
                (shiftMap (V "m")))) := rfl

/-! ### §8b. THE BIT REVERSAL — the `pair` map works, and the wire it produces is not the frozen one

`qftInv`'s second loop is `swapW(base + i, (base + n) - 1 - i)` (`Exercise/Oracles.lean:107-109`).
In the surface that is `swap[2] @ pair(i, n-1-i)` inside a gadget placed at `shift(base)`, and the
two theorems below print the two wires side by side.  The `pair` map DOES place the swap correctly
(LANGUAGE.md §3's example works); what differs is WHERE THE BASE SITS in the arithmetic. -/

/-- `gadget swap[2]: CX(0,1) ; CX(1,0) ; CX(0,1)` — LANGUAGE.md §3, verbatim. -/
def swapG2 : SGadgetDef :=
  { name := "swap", params := [], width := L 2
  , doc := "SWAP = three CNOTs; `Circ` has no swap constructor"
  , body := SCirc.CX (L 0) (L 1) ⨟ SCirc.CX (L 1) (L 0) ⨟ SCirc.CX (L 0) (L 1) }

/-- The bit-reversal loop of `qftInv`, in the surface: local wires, a `pair` map. -/
def bitRevG : SGadgetDef :=
  { name := "bitRev", params := ["n"], width := V "n"
  , doc := "for i < n/2: swap[2] @ pair(i, n-1-i)"
  , body := .for_ "i" (.lit 0) (.div (V "n") (L 2))
      (.callG "swap" [] (pairM (V "i") (.sub (.sub (V "n") (L 1)) (V "i")))) }

/-- The same loop as the frozen library writes it, at `base = 0`
    (`Exercise/Oracles.lean:107-109`, verbatim). -/
def frozenBitRev : Circ :=
  Circ.forRange "i@" (L 0) (.div (V "m") (L 2))
    (Circ.call "swapW" [ .add (L 0) (V "i@")
                       , .sub (.sub (.add (L 0) (V "m")) (L 1)) (V "i@") ] MapExpr.idM)

/-- The surface's bit reversal: the high wire is `0 + ((m-1) - i)` — base OUTSIDE. -/
theorem surface_bitreversal :
    elabCirc [swapG2, bitRevG] progMaps (V "dim")
        (.callG "bitRev" [V "m"] (shiftM (L 0)))
      = .ok (.forRange "i@" (L 0) (.div (V "m") (L 2))
              (.seq (.ctrl (.add (L 0) (V "i@"))
                      (.X (.add (L 0) (.sub (.sub (V "m") (L 1)) (V "i@")))))
                (.seq (.ctrl (.add (L 0) (.sub (.sub (V "m") (L 1)) (V "i@")))
                        (.X (.add (L 0) (V "i@"))))
                  (.ctrl (.add (L 0) (V "i@"))
                    (.X (.add (L 0) (.sub (.sub (V "m") (L 1)) (V "i@")))))))) := rfl

/-- The frozen one: the high wire is `((0 + m) - 1) - i` — base INSIDE. -/
theorem frozen_bitreversal :
    refC Exercise.Oracles.exerciseGadgets 64 frozenBitRev
      = .forRange "i@" (L 0) (.div (V "m") (L 2))
          (.seq (.ctrl (.add (L 0) (V "i@"))
                  (.X (.sub (.sub (.add (L 0) (V "m")) (L 1)) (V "i@"))))
            (.seq (.ctrl (.sub (.sub (.add (L 0) (V "m")) (L 1)) (V "i@"))
                    (.X (.add (L 0) (V "i@"))))
              (.ctrl (.add (L 0) (V "i@"))
                (.X (.sub (.sub (.add (L 0) (V "m")) (L 1)) (V "i@")))))) := rfl

/-- ⚠ …and they are NOT the same term.  `seq`-association is identical here (both right-nested), so
    the sole difference is the swap's high wire.  Together with
    `base_inside_vs_outside_is_not_the_same_wire` — which shows the two index forms are different
    FUNCTIONS in `Nat`, not different spellings — this is the precise cost of "placement is the
    map": a map can only compose on the OUTSIDE of the callee's index arithmetic. -/
theorem bitreversal_differs :
    elabCirc [swapG2, bitRevG] progMaps (V "dim") (.callG "bitRev" [V "m"] (shiftM (L 0)))
      ≠ (.ok (refC Exercise.Oracles.exerciseGadgets 64 frozenBitRev) : Except ElabErr Circ) := by
  intro h
  have h2 := congrArg (Except.map firstCtrlTarget) h
  rw [surface_bitreversal, frozen_bitreversal] at h2
  injection h2 with h3
  injection h3 with h4
  exact GExpr.noConfusion h4

/-! ## §8c. THE OBLIGATION LEDGER — what the checker could NOT discharge on real programs

`Core/Smoke.lean` exercises the checker on literal widths, where it discharges everything.  On the
five REAL programs almost nothing is literal: widths are `3n+2`, bounds are `n-2`, wires are `3i+2`.
The counts below are the honest measure of how much of LANGUAGE.md §3's promise survives contact.
They are pinned as theorems so a later change to the checker cannot silently move them. -/

/-- DJ: ONE call, injectivity of `id` DISCHARGED; eleven residual — every wire of the top-level
    program, because the top width `rec + n` is symbolic and `Ctx.localOK` only handles a literal
    below a literal width, or a bare loop binder whose bound IS the width. -/
theorem dj_obligation_counts :
    (elabProgram progGadgets progMaps djWidth surfDJ).map
        (fun r => (r.residual.length, r.discharged.length))
      = .ok (11, 1) := rfl

/-- MeasAdder: eleven calls, ELEVEN injectivity discharges (`id` is affine with coefficient 1) —
    and 49 residual, of which none is an injectivity: they are `fits` and `localWire`, both of which
    need literal widths.  So the mechanism that IS decidable (injectivity of an affine map) fires on
    every call, and the two that need arithmetic do not fire at all.

    ⚠★ 39 → 49 ON 2026-08-14, and the ten are ATTRIBUTABLE, not drift.  The correction replaced
    each `Circ.mz c` release (2 wire mentions: `measure c`, `X c`) with Gidney's X-basis measured
    AND-uncompute (7: `H c`, `measure c`, `X t`, `ctrl r`, `Rz t`, `X t`, `X c`) — `+5` each in the
    TWO parametric cells, `gidneyMeasLastRev` and `gidneyMeasInteriorRev`.  `gidneyMeasFirstRev` is
    written at the literal wires `0,1,2` under a literal width, so `Ctx.localOK` discharges its
    five new mentions and it contributes nothing here.  The DISCHARGED count is unchanged at 11:
    the correction adds gates, never a call, so it cannot move the injectivity column. -/
theorem measAdder_obligation_counts :
    (elabProgram progGadgets progMaps measAdderWidth surfMeasAdder).map
        (fun r => (r.residual.length, r.discharged.length))
      = .ok (49, 11) := rfl

/-- ⚠ AND THE ONE LANGUAGE.md §3 SINGLES OUT AS THE HARD CASE IS INDEED RESIDUAL.  `pair(i, n-1-i)`
    is injective exactly when `i < n/2` — the loop bound — and the checker returns it rather than
    guessing, which is what §3 predicted. -/
theorem bitrev_pair_injectivity_is_residual :
    (elabProgram [swapG2, bitRevG] progMaps (V "dim")
        (.callG "bitRev" [V "m"] (shiftM (L 0)))).map (fun r => r.residual.length)
      = .ok 3 := rfl

/-- Count a list of obligations as `(injective, fits, localWire)`. -/
def oblCounts : List Obligation → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | .injective _ _ _   :: t => let r := oblCounts t; (r.1 + 1, r.2.1, r.2.2)
  | .fits _ _ _ _      :: t => let r := oblCounts t; (r.1, r.2.1 + 1, r.2.2)
  | .localWire _ _ _ _ :: t => let r := oblCounts t; (r.1, r.2.1, r.2.2 + 1)

/-- ★ THE BREAKDOWN.  On the adder the ONE mechanism that is decidable — affine injectivity —
    discharges 11 of 11 call sites and leaves ZERO injectivity residual.  Everything left over is
    `fits` (11) and `localWire` (38), and both of those need a LITERAL width, which no real program
    has.  So LANGUAGE.md §3's central claim ("wire disjointness: nothing checks it today →
    injectivity of the map") is delivered in full, and its two neighbours in the same table
    ("index in range: by construction", "placement") are not.

    ⚠★ `localWire` 28 → 38 on 2026-08-14; see `measAdder_obligation_counts` for the `+5 × 2`
    attribution.  ★ THE SHAPE OF THE CLAIM DID NOT MOVE: injectivity residual is still `0`, `fits`
    is still `11`, and the discharged column is still `(11, 0, 0)`.  A correction that made the
    program strictly larger left the decidable mechanism at 11-of-11 — which is the point this
    theorem exists to make, and it survives the program getting bigger. -/
theorem measAdder_residual_breakdown :
    (elabProgram progGadgets progMaps measAdderWidth surfMeasAdder).map
        (fun r => (oblCounts r.residual, oblCounts (r.discharged.map (fun p => p.1))))
      = .ok ((0, 11, 38), (11, 0, 0)) := rfl


/-- …and the ONE map LANGUAGE.md §3 names as undecidable, `pair(i, n-1-i)`, is exactly the one
    injectivity that comes back residual.  The `shift` on the same call chain is discharged. -/
theorem bitrev_residual_breakdown :
    (elabProgram [swapG2, bitRevG] progMaps (V "dim")
        (.callG "bitRev" [V "m"] (shiftM (L 0)))).map
        (fun r => (oblCounts r.residual, oblCounts (r.discharged.map (fun p => p.1))))
      = .ok ((1, 2, 0), (1, 0, 0)) := rfl

/-! ## §9. Verifier gate -/

#verify_clean Exercise.Core.Programs2.frozen_dj_has_a_call
#verify_clean Exercise.Core.Programs2.frozen_grover_has_a_call
#verify_clean Exercise.Core.Programs2.frozen_measAdder_has_a_call
#verify_clean Exercise.Core.Programs2.frozen_lookup_has_a_call
#verify_clean Exercise.Core.Programs2.frozen_shor_has_a_call
#verify_clean Exercise.Core.Programs2.frozen_dj_is_outside_even_the_full_fragment
#verify_clean Exercise.Core.Programs2.frozen_shor_is_outside_even_the_full_fragment
#verify_clean Exercise.Core.Programs2.frozen_measAdder_is_inside_the_full_fragment
#verify_clean Exercise.Core.Programs2.no_surface_program_is_frozen_dj
#verify_clean Exercise.Core.Programs2.no_surface_program_is_frozen_shor
#verify_clean Exercise.Core.Programs2.dj_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs2.dj_elab_inFragment
#verify_clean Exercise.Core.Programs2.dj_elab_classicalOK
#verify_clean Exercise.Core.Programs2.measAdder_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs2.measAdder_lhs_is_left_nested
#verify_clean Exercise.Core.Programs2.measAdder_rhs_is_left_nested
#verify_clean Exercise.Core.Programs2.measAdder_normal_form_is_right_nested
#verify_clean Exercise.Core.Programs2.measAdder_seq_association_really_differs
#verify_clean Exercise.Core.Programs2.measAdder_elab_inFragment
#verify_clean Exercise.Core.Programs2.measAdder_elab_classicalOK
#verify_clean Exercise.Core.Programs2.measAdder_frozen_program_is_expressible
#verify_clean Exercise.Core.Programs2.measAdder_inline_twin_is_not_the_frozen_program
#verify_clean Exercise.Core.Programs2.measAdder_held_inFragment
#verify_clean Exercise.Core.Programs2.measAdder_held_is_not_classicalOK
#verify_clean Exercise.Core.Programs2.measAdder_held_is_reported
#verify_clean Exercise.Core.Programs2.frozen_grover_has_a_nonzero_lo
#verify_clean Exercise.Core.Programs2.surface_emits_the_grover_loop
#verify_clean Exercise.Core.Programs2.surface_loop_is_not_zeroLo
#verify_clean Exercise.Core.Programs2.surface_loop_at_zero_is_zeroLo
#verify_clean Exercise.Core.Programs2.reverse_mirror_terms_differ
#verify_clean Exercise.Core.Programs2.surface_revC_matches_circ_reverse
#verify_clean Exercise.Core.Programs2.recursion_is_elaborable
#verify_clean Exercise.Core.Programs2.recursion_is_elaborable_at_depth_three
#verify_clean Exercise.Core.Programs2.recursion_at_symbolic_depth_is_still_out_of_fuel
#verify_clean Exercise.Core.Programs2.frozen_lookup_stays_a_call
#verify_clean Exercise.Core.Programs2.nparH_stage_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs2.measurePhase_stage_is_the_frozen_circuit
#verify_clean Exercise.Core.Programs2.measurePhase_shift_record_wire
#verify_clean Exercise.Core.Programs2.measurePhase_id_record_wire
#verify_clean Exercise.Core.Programs2.measurePhase_shift_map_moves_the_record_register
#verify_clean Exercise.Core.Programs2.base_inside_vs_outside_is_not_the_same_wire
#verify_clean Exercise.Core.Programs2.measAdder_residual_breakdown
#verify_clean Exercise.Core.Programs2.bitrev_residual_breakdown
#verify_clean Exercise.Core.Programs2.dj_obligation_counts
#verify_clean Exercise.Core.Programs2.measAdder_obligation_counts
#verify_clean Exercise.Core.Programs2.bitrev_pair_injectivity_is_residual
#verify_clean Exercise.Core.Programs2.surface_bitreversal
#verify_clean Exercise.Core.Programs2.frozen_bitreversal
#verify_clean Exercise.Core.Programs2.bitreversal_differs
#verify_clean Exercise.Core.Programs2.frozen_shor_keeps_an_opaque_call
#verify_clean Exercise.Core.Programs2.frozen_shor_resolved_is_inside_the_full_fragment
#verify_clean Exercise.Core.Programs2.frozen_shor_unresolved_keeps_its_embed
#verify_clean Exercise.Core.Programs2.shor_stage2_ports_with_a_base_parameter
#verify_clean Exercise.Core.Programs2.shor_stage2_under_a_shift_map_is_placed




end Exercise.Core.Programs2
