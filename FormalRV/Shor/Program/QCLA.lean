/-
  FormalRV.Shor.Program.QCLA — THE QUANTUM CARRY-LOOKAHEAD ADDER, as a parametric program.

  ## Why this file exists

  Cain–Xu 2026 (arXiv:2603.28627) build their time-efficient RSA architecture — `P = 1160`,
  ~102,000 qubits, 97 days — by *replacing* the linear-depth ripple-carry adder of
  Gidney–Ekerå 2019/2021 with Draper–Kutin–Rains–Svore's logarithmic-depth carry-lookahead
  adder (quant-ph/0406142).  They say so explicitly, and they say equally explicitly that they
  do not construct the resulting circuit:

      "As a proxy for the time reduction … we consider replacing linear-depth ripple-carry
       addition … with logarithmic-depth quantum carry-lookahead addition."      (main.tex:751)
      "Our goal is not to specify concrete circuits or instruction sets."         (main.tex:755)

  This file builds it.  Same language as the Gidney programs (`GateLang.Circ`), same gadget-library
  idiom as `Gadgets.lean`, so the QCLA can be dropped into the existing windowed Shor programs and
  costed by the existing `costSym` walk.

  ## The construction

  Written from the interval algebra rather than transcribed, so every gate has a reason:

      p[l,r) = ⋀_{i∈[l,r)} pᵢ        carry propagates across the whole block
      g[l,r) = carry OUT of the block, given carry IN = 0
      p[l,r) = p[l,m) ∧ p[m,r)                                   (split)
      g[l,r) = g[m,r) ⊕ (g[l,m) ∧ p[m,r))                        (split; ⊕ valid since the two
                                                                  disjuncts cannot both hold)
      cⱼ     = g[0,j)                                            (carry into position j)

  Registers (`n` = width, `lg = ⌊log₂ n⌋`, `st` = operand stride):

      A[i] = qa + st·i       i < n        augend a          (never modified)
      B[i] = qb + st·i       i < n        addend b → pᵢ → sᵢ
      Z[j] = qz + j          j ≤ n        carries; Z[0] ≡ 0 and is never touched
      X[s][r] = qx + (n − n/2^(s−1)) + r  s ≥ 1, r < n/2^s      p[2ˢ·r, 2ˢ·(r+1))

  The stride exists so the SAME adder serves two layouts: `st = 1` for a contiguous pair of
  registers, and `st = 2` for the interleaved layout the repo's Cuccaro adder uses — which is what
  makes `qclaPieceAdd` a genuine drop-in for `gRunwayAdd` in the frozen GE2021 program, touching
  exactly the operand wires the ripple adder touched.

  `X[0][r]` is not a register: level-0 propagate lives in `B`, which is why every round carries an
  `ite` splitting its base level off.  The `xAt` offset `n − n/2^(s−1)` is monotone and its total
  span is `≤ n` for EVERY `n` (not only powers of two), so the ancilla block is `n` wires wide.

  Five round families, exactly Draper's:

      P    s = 1 … lg−1     X[s][r] = X[s−1][2r] ∧ X[s−1][2r+1]              (build the tree)
      G    s = 1 … lg       Z[2ˢ(r+1)] ^= Z[2ˢr + 2^(s−1)] ∧ X[s−1][2r+1]    (climb it)
      C    s = lg−1 … 0     Z[2ˢ(2r+1)] ^= Z[2^(s+1)r] ∧ X[s][2r]   (r ≥ 1)  (descend it)
      P⁻¹  s = lg−1 … 1     P again — each level is an involution              (clean the tree)

  After `G`, `Z[j] = g[j − 2^ν(j), j)` where `ν` is the 2-adic valuation; after `C`, `Z[j] = g[0,j)`
  = cⱼ for every `j ≤ n`.  The descending order is what makes `C` correct: `Z[2^(s+1)r]` has
  valuation `> s`, so it was already finished at a higher level.

  ## In-place

  `qclaInPlace` uses Draper's uncomputation identity, which is checked here rather than assumed
  (`carriesOfComplementAgree`, §0): **the carries of `(a, ¬s)` are exactly the carries of `(a, b)`**,
  where `s = a + b`.  Hence running the forward block BACKWARDS on the operand pair `(a, ¬s)`
  returns `Z` to |0⟩.  Getting the hand-off into that reversed block right is the one genuinely
  delicate step in the file; see the comment on `qclaInPlace`.

  ## Counts, against Draper's published formulas

  The source is `Library/quant-ph.0406142/source/log-adder.tex` (fetch:
  `scripts/validation/fetch_qcla_source.py`).  §4.2b `#guard`s these at every width from 4 to 15 and at both
  RSA-2048-relevant widths.

      carry circuit   ours = Draper `4n − 3w(n) − 3⌊log n⌋ − 1`   EXACTLY, all n
      out-of-place    ours = Draper `5n − 3w(n) − 3⌊log n⌋ − 1`   EXACTLY, all n
      in-place mod 2ⁿ ours 20 406  vs Draper `10n − 6w(n−1) − 6⌊log(n−1)⌋ − 12` = 20 342  at n=2048

  ⚠ An earlier version of this file was `⌊log n⌋ − 1` Toffolis per P-round OVER Draper, because its
  P-rounds started at `r = 0`.  Draper §4 states the reason they must start at `r = 1`: `p[0, 2^t]`
  is never read, "since no carry is generated at 0".  Reading the source is what found it; no
  correctness guard could, since an unread ancilla that is computed and uncomputed is a no-op.

  The residual 0.3 % on the in-place adder is NOT pruning — it is a real optimisation we have not
  taken.  Draper's mod-2ⁿ in-place runs its second carry pass on `n−1` bits (§6.1: "in Step 1 our
  loop now stops at `i = n−2`, and in Step 3 we run the `(n−1)`-bit adder"); ours runs the full
  `n`-bit circuit twice.  Recorded, not rounded away.

  ## Which Draper variant this is

  `qclaInPlace` erases the high carry, so it computes `a + b mod 2ⁿ` and produces NO carry-out.
  That is Draper §6.1's **mod-2ⁿ in-place** adder, not his §5.2 in-place adder (which keeps the
  carry-out as a 1-bit output).  It is the right variant for a GE2021 runway piece, which adds
  mod `2^pieceLen` inside its own block — but it means Draper's §5.2 formulas are the WRONG
  yardstick for it, and §4.2b compares against §6.1's.

  ## Status

  §1–§4 are the program.  §5 is `#guard`-based numerical validation: exhaustive over ALL operand
  pairs for `n = 1…5`, sampled for `n = 6…9`, at BOTH strides, checking value correctness AND that
  `Z` and `X` come back to |0⟩ — plus structural checks and a cross-check that the AST Toffoli
  count equals the closed form.

  Semantic PROOFS (`applyNat`/`uc_eval` adequacy, in the shape of
  `GE2021/Adder/Adequacy.progAdder_unitary_acts_as_addition`) are the next module.  A `#guard` is
  evidence, not a theorem, and nothing here is claimed to be proved.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.Program.CostSym
import FormalRV.Shor.Program.Layering

namespace FormalRV.Shor.Program.QCLA

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open GExpr Circ

/-! ## §0. The classical reference — what the circuit is supposed to compute.

Plain `Nat`/`Bool` functions with no circuit in sight.  They are the specification the `#guard`s in
§5 compare against, and the statements the correctness module will prove.  Fixing them BEFORE the
circuit is deliberate: a spec written afterwards tends to describe whatever the circuit does. -/

/-- Bit `i` of `x`. -/
def bit (x i : Nat) : Bool := x.testBit i

/-- Propagate at position `i`: an incoming carry passes through. -/
def pBit (a b i : Nat) : Bool := xor (bit a i) (bit b i)

/-- Generate at position `i`: a carry is produced regardless of the incoming one. -/
def gBit (a b i : Nat) : Bool := bit a i && bit b i

/-- The carry INTO position `j` of `a + b` (so `carry a b 0 = false`). -/
def carry (a b : Nat) : Nat → Bool
  | 0     => false
  | j + 1 => (gBit a b j) || (pBit a b j && carry a b j)

/-- Block propagate `p[l, l+len)`. -/
def pBlock (a b l : Nat) : Nat → Bool
  | 0       => true
  | len + 1 => pBit a b l && pBlock a b (l + 1) len

/-- Block generate `g[l, l+len)` — the carry out of the block on zero carry in. -/
def gBlock (a b l : Nat) : Nat → Bool
  | 0       => false
  | len + 1 => gBit a b (l + len) || (pBit a b (l + len) && gBlock a b l len)

/-- **Draper's uncomputation identity, as a decidable statement.**  With `s = (a + b) mod 2ⁿ` and
`¬s` its `n`-bit complement, the carries of `(a, ¬s)` coincide with the carries of `(a, b)` at every
position `j ≤ n`.  This is what licences running the forward block backwards to clean the ancillas;
`qclaInPlace` is wrong without it.  §5 checks it exhaustively; the correctness module proves it. -/
def carriesOfComplementAgree (n a b : Nat) : Bool :=
  let s := (a + b) % 2 ^ n
  let sbar := 2 ^ n - 1 - s
  (List.range (n + 1)).all fun j => carry a sbar j == carry a b j

/-! ## §1. Address arithmetic.

Every wire index is a `GExpr`, so the program stays parametric in `n`, in the four register bases,
and in the operand stride. -/

private def v (s : String) : GExpr := var s
private def n0 : GExpr := lit 0
private def n1 : GExpr := lit 1
private def n2 : GExpr := lit 2
private def n3 : GExpr := lit 3
private def gcall (nm : String) (args : List GExpr) : Circ := Circ.call nm args MapExpr.idM

/-- `2^e`. -/
private def p2 (e : GExpr) : GExpr := pow n2 e

/-- Augend wire `A[i] = qa + st·i`. -/
private def aAt (i : GExpr) : GExpr := add (v "qa") (mul (v "st") i)
/-- Addend / sum wire `B[i] = qb + st·i`. -/
private def bAt (i : GExpr) : GExpr := add (v "qb") (mul (v "st") i)
/-- Carry wire `Z[j]` — always contiguous. -/
private def zAt (j : GExpr) : GExpr := add (v "qz") j

/-- Propagate-tree ancilla `X[s][r] = p[2ˢ·r, 2ˢ·(r+1))`, for `s ≥ 1` and `r < n/2ˢ`.

    Level `s` starts at offset `n − n/2^(s−1)`.  For `n = 2^k` this is exactly `∑_{u<s} n/2^u`;
    for general `n` it is an over-estimate of that sum but is still strictly monotone in `s` and
    bounded by `n`, so levels never collide and the block stays `n` wires wide. -/
private def xAt (s r : GExpr) : GExpr :=
  add (add (v "qx") (sub (v "n") (div (v "n") (p2 (sub s n1))))) r

/-! ## §2. The gadget library. -/

/-- **The QCLA gadget library.**  Same shape as `Gadgets.shorGadgets`: every gadget is defined once,
    parametric in the width `n`, the level count `lg = ⌊log₂ n⌋`, the four register bases and the
    operand stride `st`.

    Binder discipline (the repo's capture-avoidance convention): bodies bind only `s` (tree level),
    `r` (node within a level), `k` (flat position) and `p` (runway piece); no gadget PARAMETER uses
    those names. -/
def qclaGadgets : GadgetEnv :=
  [ -- ── initialisation ──
    { name := "qclaInitG", params := ["n","qa","qb","st","qz"]
    , doc := "Z[i+1] ^= A[i] ∧ B[i] — seed the tree with g[i,i+1). Also its own inverse."
    , body := forRange "k" n0 (v "n")
                (CCX (aAt (v "k")) (bAt (v "k")) (zAt (add (v "k") n1))) }
  , { name := "qclaInitP", params := ["n","qa","qb","st"]
    , doc := "B[i] ^= A[i] — turn the addend into the propagate bits pᵢ. Its own inverse."
    , body := forRange "k" n0 (v "n") (CX (aAt (v "k")) (bAt (v "k"))) }

    -- ── one level of each round family ──
  , { name := "qclaPLevel", params := ["n","qb","st","qx","s"]
    , doc := "P-round at level s ≥ 1: X[s][r] = X[s−1][2r] ∧ X[s−1][2r+1], for r ≥ 1 (level 0 lives in B)."
      -- ⚠ `r` STARTS AT 1, not 0.  Draper (quant-ph/0406142 §4): "We do not need to compute values
      -- of the form p[0, 2^t], since no carry is generated at 0."  Verified against the readers:
      -- G-round s+1 reads X[s][2r+1] (odd), C-round s reads X[s][2r] for r ≥ 1 (even, ≥ 2), and
      -- P-round s+1 reads X[s][2r], X[s][2r+1] for r ≥ 1 (≥ 2).  Index 0 is read by nothing.
      -- Computing it anyway — as this file did until the source paper was read — costs
      -- `⌊log n⌋ − 1` Toffolis per P-round and the same again per P⁻¹-round, and leaves a dirty
      -- ancilla slot at every level.  It was invisible to every correctness guard, because an
      -- unread ancilla that is computed and uncomputed is a no-op on the data.
    , body := forRange "r" n1 (div (v "n") (p2 (v "s")))
                (ite (GPred.isZero (sub (v "s") n1))
                  (CCX (bAt (mul n2 (v "r")))
                       (bAt (add (mul n2 (v "r")) n1))
                       (xAt n1 (v "r")))
                  (CCX (xAt (sub (v "s") n1) (mul n2 (v "r")))
                       (xAt (sub (v "s") n1) (add (mul n2 (v "r")) n1))
                       (xAt (v "s") (v "r")))) }
  , { name := "qclaGLevel", params := ["n","qb","st","qz","qx","s"]
    , doc := "G-round at level s ≥ 1: Z[2ˢ(r+1)] ^= Z[2ˢr+2^(s−1)] ∧ X[s−1][2r+1]."
    , body := forRange "r" n0 (div (v "n") (p2 (v "s")))
                (ite (GPred.isZero (sub (v "s") n1))
                  (CCX (zAt (add (mul n2 (v "r")) n1))
                       (bAt (add (mul n2 (v "r")) n1))
                       (zAt (add (mul n2 (v "r")) n2)))
                  (CCX (zAt (add (mul (p2 (v "s")) (v "r")) (p2 (sub (v "s") n1))))
                       (xAt (sub (v "s") n1) (add (mul n2 (v "r")) n1))
                       (zAt (mul (p2 (v "s")) (add (v "r") n1))))) }
  , { name := "qclaCLevel", params := ["n","qb","st","qz","qx","s"]
    , doc := "C-round at level s ≥ 0: Z[2ˢ(2r+1)] ^= Z[2^(s+1)r] ∧ X[s][2r], for r ≥ 1."
    , body := forRange "r" n1 (div (add (div (v "n") (p2 (v "s"))) n1) n2)
                (ite (GPred.isZero (v "s"))
                  (CCX (zAt (mul n2 (v "r")))
                       (bAt (mul n2 (v "r")))
                       (zAt (add (mul n2 (v "r")) n1)))
                  (CCX (zAt (mul (p2 (add (v "s") n1)) (v "r")))
                       (xAt (v "s") (mul n2 (v "r")))
                       (zAt (mul (p2 (v "s")) (add (mul n2 (v "r")) n1))))) }

    -- ── the round families ──
  , { name := "qclaPRounds", params := ["n","lg","qb","st","qx"]
    , doc := "P-rounds, ascending s = 1 … lg−1."
    , body := forRange "s" n1 (v "lg")
                (gcall "qclaPLevel" [v "n", v "qb", v "st", v "qx", v "s"]) }
  , { name := "qclaPRoundsInv", params := ["n","lg","qb","st","qx"]
    , doc := "P-rounds undone, descending s = lg−1 … 1 (each level is an involution)."
    , body := forRangeDown "s" (v "lg")
                (ite (GPred.isZero (v "s")) skip
                  (gcall "qclaPLevel" [v "n", v "qb", v "st", v "qx", v "s"])) }
  , { name := "qclaGRounds", params := ["n","lg","qb","st","qz","qx"]
    , doc := "G-rounds, ascending s = 1 … lg."
    , body := forRange "s" n1 (add (v "lg") n1)
                (gcall "qclaGLevel" [v "n", v "qb", v "st", v "qz", v "qx", v "s"]) }
  , { name := "qclaCRounds", params := ["n","lg","qb","st","qz","qx"]
    , doc := "C-rounds, DESCENDING s = lg−1 … 0. The order is load-bearing."
    , body := forRangeDown "s" (v "lg")
                (gcall "qclaCLevel" [v "n", v "qb", v "st", v "qz", v "qx", v "s"]) }

    -- ── the reversed round families ──
    --
    -- ⚠ WHY THESE EXIST rather than `Circ.inv`.  `CostSym.costSymN` returns `none` on `.inv`
    -- (`CostSym.lean`: "an unresolved `inv`"), so ANY program containing one has no parametric
    -- cost — it can only be costed after `instantiate` unrolls every loop, which at RSA-2048
    -- means unrolling 514 140 lookup-additions.  Writing the inverse explicitly is what makes the
    -- QCLA sibling costable AT RSA-2048 PARAMETERS by the same symbolic AST walk the ripple
    -- program uses.  Each round LEVEL is an involution (its targets are pairwise distinct and
    -- disjoint from its controls — P targets level `s` and reads level `s−1`; G targets a `Z` of
    -- 2-adic valuation ≥ s and reads one of valuation exactly `s−1`; C targets valuation exactly
    -- `s` and reads valuation ≥ s+1), so inverting a family is exactly reversing its level order.
  , { name := "qclaGRoundsInv", params := ["n","lg","qb","st","qz","qx"]
    , doc := "G-rounds reversed: levels DESCENDING s = lg … 1."
    , body := forRangeDown "s" (add (v "lg") n1)
                (ite (GPred.isZero (v "s")) skip
                  (gcall "qclaGLevel" [v "n", v "qb", v "st", v "qz", v "qx", v "s"])) }
  , { name := "qclaCRoundsInv", params := ["n","lg","qb","st","qz","qx"]
    , doc := "C-rounds reversed: levels ASCENDING s = 0 … lg−1."
    , body := forRange "s" n0 (v "lg")
                (gcall "qclaCLevel" [v "n", v "qb", v "st", v "qz", v "qx", v "s"]) }

    -- ── the carry tree ──
  , { name := "qclaCarry", params := ["n","lg","qb","st","qz","qx"]
    , doc := "Z[j] : g[j−1,j) ↦ g[0,j) = cⱼ, for all j ≤ n. Ancillas in, ancillas out."
    , body := gcall "qclaPRounds"    [v "n", v "lg", v "qb", v "st", v "qx"]
            ⨾ gcall "qclaGRounds"    [v "n", v "lg", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaCRounds"    [v "n", v "lg", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaPRoundsInv" [v "n", v "lg", v "qb", v "st", v "qx"] }
  , { name := "qclaCarryInv", params := ["n","lg","qb","st","qz","qx"]
    , doc := "The inverse of qclaCarry, written out: (P;G;C;P⁻¹)⁻¹ = P ; C⁻¹ ; G⁻¹ ; P⁻¹."
    , body := gcall "qclaPRounds"    [v "n", v "lg", v "qb", v "st", v "qx"]
            ⨾ gcall "qclaCRoundsInv" [v "n", v "lg", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaGRoundsInv" [v "n", v "lg", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaPRoundsInv" [v "n", v "lg", v "qb", v "st", v "qx"] }

    -- ── sum write-back ──
  , { name := "qclaSumOut", params := ["n","qb","st","qz"]
    , doc := "Z[i] ^= B[i] — turn the carries into the sum, out of place."
    , body := forRange "k" n0 (v "n") (CX (bAt (v "k")) (zAt (v "k"))) }
  , { name := "qclaSumIn", params := ["n","qb","st","qz"]
    , doc := "B[i] ^= Z[i] — turn the propagate bits into the sum, in place."
    , body := forRange "k" n0 (v "n") (CX (zAt (v "k")) (bAt (v "k"))) }
  , { name := "qclaNotB", params := ["n","qb","st"]
    , doc := "B ← ¬B, on all n bits."
    , body := forRange "k" n0 (v "n") (X (bAt (v "k"))) }

    -- ── the compute block ──
  , { name := "qclaCompute", params := ["n","lg","qa","qb","st","qz","qx"]
    , doc := "|a⟩|b⟩|0⟩|0⟩ ↦ |a⟩|p⟩|c⟩|0⟩ — seed, propagate, carry tree. The whole forward half."
    , body := gcall "qclaInitG" [v "n", v "qa", v "qb", v "st", v "qz"]
            ⨾ gcall "qclaInitP" [v "n", v "qa", v "qb", v "st"]
            ⨾ gcall "qclaCarry" [v "n", v "lg", v "qb", v "st", v "qz", v "qx"] }
  , { name := "qclaComputeInv", params := ["n","lg","qa","qb","st","qz","qx"]
    , doc := "The inverse of qclaCompute, written out: Carry⁻¹ ; InitP ; InitG (both are involutions)."
    , body := gcall "qclaCarryInv" [v "n", v "lg", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaInitP"    [v "n", v "qa", v "qb", v "st"]
            ⨾ gcall "qclaInitG"    [v "n", v "qa", v "qb", v "st", v "qz"] }

    -- ── THE adders ──
  , { name := "qclaOutOfPlace", params := ["n","lg","qa","qb","st","qz","qx"]
    , doc := "|a⟩|b⟩|0⟩|0⟩ ↦ |a⟩|b⟩|a+b⟩|0⟩ — the (n+1)-bit sum lands in Z."
    , body := gcall "qclaCompute" [v "n", v "lg", v "qa", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaSumOut"  [v "n", v "qb", v "st", v "qz"]
            ⨾ gcall "qclaInitP"   [v "n", v "qa", v "qb", v "st"] }
  , { name := "qclaInPlace", params := ["n","lg","qa","qb","st","qz","qx"]
    , doc := "|a⟩|b⟩|0⟩|0⟩ ↦ |a⟩|a+b mod 2ⁿ⟩|0⟩|0⟩ — Draper's complement trick cleans Z."
      -- ⚠ THE SUBTLE STEP, and it cost two wrong versions to get right.
      --
      -- `carriesOfComplementAgree` says the carries of `(a, ¬s)` ARE the carries of `(a, b)`.
      -- So Z can be cleaned by running the forward block BACKWARDS on the operand pair `(a, ¬s)`.
      -- `inv qclaCompute` is entered in `qclaCompute`'s EXIT state, and on exit `B` holds the
      -- PROPAGATE bits — so the register must be handed over holding `a ⊕ ¬s`, not `¬s`:
      --
      --     …|c⟩|p⟩  --SumIn-->  B = s        (the answer)
      --               --NotB-->  B = ¬s       (the complementary ADDEND)
      --              --InitP-->  B = a ⊕ ¬s   (its PROPAGATE — what inv Compute expects)
      --         --inv Compute--> B = ¬s, Z = 0
      --               --NotB-->  B = s
      --
      -- Reversing `qclaCarry` alone omits BOTH `CX` layers and leaves the top carry Z[n] behind
      -- (caught at n=2, a=3, b=1); reversing `qclaCompute` without the `InitP` hand-off omits one
      -- and leaves Z[1] behind (caught at n=1, a=1, b=0).  Neither is visible in the sum bits:
      -- both wrong versions computed a+b perfectly and were not adders.
    , body := gcall "qclaCompute" [v "n", v "lg", v "qa", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaSumIn"   [v "n", v "qb", v "st", v "qz"]
            ⨾ gcall "qclaNotB"    [v "n", v "qb", v "st"]
            ⨾ gcall "qclaInitP"   [v "n", v "qa", v "qb", v "st"]
            ⨾ gcall "qclaComputeInv" [v "n", v "lg", v "qa", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaNotB"    [v "n", v "qb", v "st"] }

    -- ══ THE CONTROLLED ADDER ══════════════════════════════════════════════════════════════
    --
    -- `|c⟩|a⟩|b⟩ ↦ |c⟩|a⟩|(b + c·a) mod 2ⁿ⟩`.
    --
    -- Cain–Xu quote `≈4 log(n)` layers for the CONTROLLED adder too (main.tex:760).  Draper
    -- constructs none — his paper has no controlled variant — so that figure has no circuit behind
    -- it, and the naive reading does not merely cost more, it is not expressible: putting a `CCX`
    -- under a control is a THREE-controlled X, which `Gate` cannot represent and `xCtrlCost` scores
    -- `none` (see `Layering.lean`'s negative control).
    --
    -- So it has to be BUILT.  The construction here is the standard one and uses only `CCX`:
    --
    --   1. FAN OUT the control into `n` copies through a CNOT tree (Clifford, depth ⌈log n⌉);
    --   2. MASK the augend into a fresh register, `A'[i] = cat[i] ∧ A[i]` — `n` Toffolis on
    --      pairwise DISJOINT triples, so one layer of width `n`;
    --   3. run the UNCONTROLLED adder on `(A', B)` — if `c = 0` then `A' = 0` and it adds zero;
    --   4. UNMASK (the same layer — `A` and `cat` are untouched, so it restores `A'` to |0⟩);
    --   5. UN-FAN-OUT.
    --
    -- The fan-out is what buys the width: without it all `n` masking Toffolis share the single
    -- control wire and the layer collapses to depth `n`.  That is the whole content of the
    -- "controlled adders are also ≈4 log n" claim, and it is not free — see `qclaCtrlAncilla`.
  , { name := "qclaFanout", params := ["n","qc","qcat"]
    , doc := "|c⟩|0ⁿ⟩ ↦ |c⟩|cⁿ⟩ via a binary CNOT tree: cat[0] ^= c, then cat[j] ^= cat[(j−1)/2]."
    , body := CX (v "qc") (v "qcat")
            ⨾ forRange "k" n1 (v "n")
                (CX (add (v "qcat") (div (sub (v "k") n1) n2)) (add (v "qcat") (v "k"))) }
  , { name := "qclaFanoutInv", params := ["n","qc","qcat"]
    , doc := "The fan-out undone: the same CNOTs in reverse order."
    , body := forRangeDown "k" (v "n")
                (ite (GPred.isZero (v "k")) skip
                  (CX (add (v "qcat") (div (sub (v "k") n1) n2)) (add (v "qcat") (v "k"))))
            ⨾ CX (v "qc") (v "qcat") }
  , { name := "qclaMask", params := ["n","qcat","qa","st","qm"]
    , doc := "A'[i] ^= cat[i] ∧ A[i] — n Toffolis on disjoint triples. Its own inverse."
    , body := forRange "k" n0 (v "n")
                (CCX (add (v "qcat") (v "k")) (aAt (v "k")) (add (v "qm") (mul (v "st") (v "k")))) }
  , { name := "qclaCtrlInPlace", params := ["n","lg","qc","qa","qb","st","qz","qx","qm","qcat"]
    , doc := "|c⟩|a⟩|b⟩ ↦ |c⟩|a⟩|(b + c·a) mod 2ⁿ⟩. Fan out ; mask ; add ; unmask ; un-fan-out."
    , body := gcall "qclaFanout"    [v "n", v "qc", v "qcat"]
            ⨾ gcall "qclaMask"      [v "n", v "qcat", v "qa", v "st", v "qm"]
            ⨾ gcall "qclaInPlace"   [v "n", v "lg", v "qm", v "qb", v "st", v "qz", v "qx"]
            ⨾ gcall "qclaMask"      [v "n", v "qcat", v "qa", v "st", v "qm"]
            ⨾ gcall "qclaFanoutInv" [v "n", v "qc", v "qcat"] }

    -- ── placements ──
  , { name := "qclaCtrlInPlaceStd", params := ["n","lg"]
    , doc := "qclaCtrlInPlace, contiguous: c | A | B | Z | X | A' | cat = 0 | 1 | n+1 | 2n+1 | 3n+2 | 4n+2 | 5n+2."
    , body := gcall "qclaCtrlInPlace"
                [ v "n", v "lg", n0, n1, add (v "n") n1, n1
                , add (mul n2 (v "n")) n1, add (mul n3 (v "n")) n2
                , add (mul (lit 4) (v "n")) n2, add (mul (lit 5) (v "n")) n2 ] }
  , { name := "qclaInPlaceStd", params := ["n","lg"]
    , doc := "qclaInPlace, contiguous layout A|B|Z|X = 0 | n | 2n | 3n+1, width 4n+1."
    , body := gcall "qclaInPlace"
                [v "n", v "lg", n0, v "n", n1, mul n2 (v "n"), add (mul n3 (v "n")) n1] }
  , { name := "qclaOutOfPlaceStd", params := ["n","lg"]
    , doc := "qclaOutOfPlace, contiguous layout A|B|Z|X = 0 | n | 2n | 3n+1, width 4n+1."
    , body := gcall "qclaOutOfPlace"
                [v "n", v "lg", n0, v "n", n1, mul n2 (v "n"), add (mul n3 (v "n")) n1] }

    -- ★★★ THE DROP-IN.  `Gadgets.adder n q` (Cuccaro) puts the augend at `q+2i+1`, the addend at
    --     `q+2i+2`, a carry ancilla at `q`, and writes the sum BACK to `q+2i+1`.  `qclaPieceAdd`
    --     computes the same function on the same wires — `B` (the modified register) at `q+2i+1`,
    --     `A` (preserved) at `q+2i+2`, both at stride 2 — and does not touch `q` at all.
    --
    --     What it DOES need, and Cuccaro did not, is an ancilla zone of `2n+1` wires at `qanc`
    --     (`Z` = n+1 carries, `X` = n propagate-tree nodes).  That zone is the whole space cost of
    --     the substitution, and it is per PIECE, not per adder — see `qclaRunwayAdd`.
  , { name := "qclaPieceAdd", params := ["n","lg","q","qanc"]
    , doc := "QCLA at the repo's Cuccaro operand layout: drop-in for `adder n q`, plus 2n+1 ancilla at qanc."
    , body := gcall "qclaInPlace"
                [ v "n", v "lg", add (v "q") n2, add (v "q") n1, n2
                , v "qanc", add (add (v "qanc") (v "n")) n1 ] }

    -- ★★★ THE SUBSTITUTED ADDER.  This is `GE2021Paper.gRunwayAdd` with `cuccaroAdder` replaced
    --     by `qclaPieceAdd` — identical piece decomposition, identical operand wires, identical
    --     stride `2·pieceLen+1`.  The ONLY difference is the ancilla zone, which is claimed at
    --     `ancBase` with its own per-piece stride `2·pieceLen+1`.
  , { name := "qclaRunwayAdd", params := ["bits","gSep","pieceLen","lg","q","ancBase"]
    , doc := "⌈bits/gSep⌉ disjoint QCLA adds of width pieceLen — the QCLA sibling of gRunwayAdd."
    , body := forRange "p" n0 (div (sub (add (v "bits") (v "gSep")) n1) (v "gSep"))
                (gcall "qclaPieceAdd"
                  [ v "pieceLen", v "lg"
                  , add (v "q")       (mul (v "p") (add (mul n2 (v "pieceLen")) n1))
                  , add (v "ancBase") (mul (v "p") (add (mul n2 (v "pieceLen")) n1)) ]) }
  ]

/-! ## §3. Instantiation and read-out helpers. -/

/-- `⌊log₂ n⌋`, the level count the gadgets expect.  `lgOf 0 = lgOf 1 = 0`. -/
def lgOf (n : Nat) : Nat := Nat.log2 n

/-- Total wires at the contiguous layout. -/
def dimOf (n : Nat) : Nat := 4 * n + 1

/-- Pack `a` into `A = [0,n)` and `b` into `B = [n,2n)`; `Z` and `X` start clean. -/
def packAB (n a b : Nat) : Nat := a % 2 ^ n + (b % 2 ^ n) * 2 ^ n

/-- Read `cnt` bits at stride `st` starting at wire `base` out of a `runOn` result. -/
def readStride (out : List Bool) (base st cnt : Nat) : Nat :=
  (List.range cnt).foldl (fun acc i => acc + if out.getD (base + st * i) false then 2 ^ i else 0) 0

/-- Read `cnt` contiguous bits at `base`. -/
def readAt (out : List Bool) (base cnt : Nat) : Nat := readStride out base 1 cnt

/-- Fully inline a QCLA call at concrete parameters. -/
def inst (c : Circ) : Circ := Circ.instantiate qclaGadgets [] 400000 [] c

/-- The instantiated in-place adder at width `n`, contiguous layout. -/
def inPlaceAt (n : Nat) : Circ := inst (gcall "qclaInPlaceStd" [lit n, lit (lgOf n)])

/-- The instantiated out-of-place adder at width `n`, contiguous layout. -/
def outOfPlaceAt (n : Nat) : Circ := inst (gcall "qclaOutOfPlaceStd" [lit n, lit (lgOf n)])

/-- Run the in-place adder on `(a,b)` and report `(A, B, Z, X)` as four numbers. -/
def runInPlace (n a b : Nat) : Nat × Nat × Nat × Nat :=
  let out := Circ.runOn [] [] (dimOf n) (packAB n a b) (inPlaceAt n)
  (readAt out 0 n, readAt out n n, readAt out (2 * n) (n + 1), readAt out (3 * n + 1) n)

/-- Run the out-of-place adder on `(a,b)` and report `(A, B, Z, X)`. -/
def runOutOfPlace (n a b : Nat) : Nat × Nat × Nat × Nat :=
  let out := Circ.runOn [] [] (dimOf n) (packAB n a b) (outOfPlaceAt n)
  (readAt out 0 n, readAt out n n, readAt out (2 * n) (n + 1), readAt out (3 * n + 1) n)

/-! ### The Cuccaro-layout drop-in

`qclaPieceAdd n lg 0 (2n+1)` occupies `[0, 2n+1)` for the interleaved operand block (exactly the
span of `Gadgets.adder n 0`) and `[2n+1, 4n+2)` for the ancilla zone. -/

/-- Wires for one `qclaPieceAdd` at `q = 0`: `2n+1` operand block + `2n+1` ancilla zone. -/
def dimPiece (n : Nat) : Nat := 4 * n + 2

/-- The instantiated drop-in at width `n`, operand block at 0, ancilla zone at `2n+1`. -/
def pieceAddAt (n : Nat) : Circ :=
  inst (gcall "qclaPieceAdd" [lit n, lit (lgOf n), lit 0, lit (2 * n + 1)])

/-- Pack `(x, y)` into the interleaved Cuccaro block at `q = 0`: `x` (the register the sum lands
    in) at `2i+1`, `y` at `2i+2`, carry wire `0` left clean. -/
def packPiece (n x y : Nat) : Nat :=
  (List.range n).foldl
    (fun acc i => acc + (if bit x i then 2 ^ (2 * i + 1) else 0)
                      + (if bit y i then 2 ^ (2 * i + 2) else 0)) 0

/-- Run the drop-in and report `(sum register, preserved register, wire q, ancilla zone)`. -/
def runPiece (n x y : Nat) : Nat × Nat × Nat × Nat :=
  let out := Circ.runOn [] [] (dimPiece n) (packPiece n x y) (pieceAddAt n)
  ( readStride out 1 2 n, readStride out 2 2 n
  , (if out.getD 0 false then 1 else 0), readAt out (2 * n + 1) (2 * n + 1) )

/-! ### The controlled adder

Layout `c | A | B | Z | X | A' | cat` at `0 | 1 | n+1 | 2n+1 | 3n+2 | 4n+2 | 5n+2`, width `6n+2`. -/

/-- Total wires for the controlled adder at the standard layout. -/
def dimCtrl (n : Nat) : Nat := 6 * n + 2

/-- The instantiated controlled adder at width `n`. -/
def ctrlAddAt (n : Nat) : Circ :=
  inst (gcall "qclaCtrlInPlaceStd" [lit n, lit (lgOf n)])

/-- Pack control `c`, augend `a` at `[1, n+1)`, addend `b` at `[n+1, 2n+1)`. -/
def packCtrl (n c a b : Nat) : Nat :=
  (if c == 1 then 1 else 0) + (a % 2 ^ n) * 2 + (b % 2 ^ n) * 2 ^ (n + 1)

/-- Run the controlled adder; report `(c, A, B, Z, X, A', cat)`. -/
def runCtrl (n c a b : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let out := Circ.runOn [] [] (dimCtrl n) (packCtrl n c a b) (ctrlAddAt n)
  ( (if out.getD 0 false then 1 else 0)
  , readAt out 1 n, readAt out (n + 1) n
  , readAt out (2 * n + 1) (n + 1), readAt out (3 * n + 2) n
  , readAt out (4 * n + 2) n, readAt out (5 * n + 2) n )

/-- No gate names the same wire twice.  On an instantiated circuit every index is a literal, so
    evaluating at the empty environment is exact.  A `CCX` with a repeated wire is not a Toffoli
    and would make every downstream count and layer-width meaningless. -/
def aliasFree : Circ → Bool
  | .CCX a b c =>
      let x := a.eval []; let y := b.eval []; let z := c.eval []
      x != y && x != z && y != z
  | .CX a b    => a.eval [] != b.eval []
  | .seq p q   => aliasFree p && aliasFree q
  | .ite _ p q => aliasFree p && aliasFree q
  | .ctrl _ b | .cif _ b | .embed _ b => aliasFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => aliasFree b
  | _ => true

/-! ### Closed-form Toffoli counts

The reference count, from the round structure alone.  `#guard`ed against the AST walk in §4, so a
future edit to the gadget bodies that changes the gate count cannot pass silently. -/

/-- `∑_{s=1}^{lg−1} (⌊n/2ˢ⌋ − 1)` — the P-round Toffolis.  Draper's own count for this sum is
    `n − w(n) − ⌊log n⌋`; `pToff_matches_draper` checks the two agree. -/
def pToff (n lg : Nat) : Nat :=
  (List.range lg).foldl (fun acc i => if i = 0 then acc else acc + (n / 2 ^ i - 1)) 0

/-- `∑_{s=1}^{lg} ⌊n/2ˢ⌋` — the G-round Toffolis. -/
def gToff (n lg : Nat) : Nat :=
  (List.range (lg + 1)).foldl (fun acc i => if i = 0 then acc else acc + n / 2 ^ i) 0

/-- `∑_{s=0}^{lg−1} (⌊(⌊n/2ˢ⌋+1)/2⌋ − 1)` — the C-round Toffolis. -/
def cToff (n lg : Nat) : Nat :=
  (List.range lg).foldl (fun acc i => acc + ((n / 2 ^ i + 1) / 2 - 1)) 0

/-- Toffolis in `qclaCarry`. -/
def carryToff (n lg : Nat) : Nat := 2 * pToff n lg + gToff n lg + cToff n lg

/-- Toffolis in `qclaOutOfPlace`. -/
def oopToff (n lg : Nat) : Nat := n + carryToff n lg

/-- Toffolis in `qclaInPlace` — and so in `qclaPieceAdd`. -/
def ipToff (n lg : Nat) : Nat := 2 * n + 2 * carryToff n lg

/-- Ancilla wires one `qclaPieceAdd` claims that `Gadgets.adder` did not: `Z` (n+1) plus `X` (n).
    Cuccaro's own carry ancilla sits inside the operand block and is not counted here. -/
def pieceAncilla (n : Nat) : Nat := 2 * n + 1

/-- Toffolis in `qclaCtrlInPlace`: the uncontrolled adder plus two masking layers of `n`.
    The fan-out is Clifford and contributes none. -/
def ctrlToff (n lg : Nat) : Nat := 2 * n + ipToff n lg

/-- **Ancilla the CONTROLLED adder needs beyond the uncontrolled one**: the masked copy `A'` (n)
    and the fan-out register `cat` (n).  `n − 1` would suffice for `cat` if the original control
    wire were reused for one of the `n` masking Toffolis; we do not, and record the difference. -/
def ctrlExtraAncilla (n : Nat) : Nat := 2 * n


/-! ### Draper's published formulas (quant-ph/0406142), for cross-checking

Transcribed from `Library/quant-ph.0406142/source/log-adder.tex`.  `w n` is the Hamming weight of
`n` and `⌊log n⌋` is `lgOf n`. -/

/-- Hamming weight `w(n)`. -/
def wt (n : Nat) : Nat := (List.range 64).foldl (fun a i => a + if n.testBit i then 1 else 0) 0

/-- **Draper eq. (oneway-size)**, the carry-status circuit: `4n − 3w(n) − 3⌊log n⌋ − 1`. -/
def draperCarryToff (n : Nat) : Nat := 4 * n - 3 * wt n - 3 * lgOf n - 1

/-- **Draper §5.1**, out-of-place adder: `5n − 3w(n) − 3⌊log n⌋ − 1` Toffolis. -/
def draperOopToff (n : Nat) : Nat := 5 * n - 3 * wt n - 3 * lgOf n - 1

/-- **Draper §5.1**, out-of-place ancillae: `n − w(n) − ⌊log n⌋`. -/
def draperOopAnc (n : Nat) : Nat := n - wt n - lgOf n

/-- **Draper §6.1**, in-place adder mod `2ⁿ`: `10n − 6w(n−1) − 6⌊log(n−1)⌋ − 12` Toffolis.

    This — not the full in-place adder — is the variant `qclaInPlace` implements: it erases the
    high carry, i.e. computes `a + b mod 2ⁿ` and produces no carry-out bit. -/
def draperMod2nIpToff (n : Nat) : Nat := 10 * n - 6 * wt (n - 1) - 6 * lgOf (n - 1) - 12

/-- **Draper §6.1**, in-place mod-`2ⁿ` ancillae: `2n − 2 − w(n−1) − ⌊log(n−1)⌋`. -/
def draperMod2nIpAnc (n : Nat) : Nat := 2 * n - 2 - wt (n - 1) - lgOf (n - 1)

/-- Total ancilla of the CONTROLLED adder: `Z` + propagate tree + `A'` + `cat`.  Defined here
    because it needs `wt`. -/
def ctrlAncillaExact (n : Nat) : Nat := (n + 1) + (n - wt n - lgOf n) + ctrlExtraAncilla n

/-! ## §4. NUMERICAL VALIDATION.

`#guard`s, so a regression fails the build.  These are EVIDENCE, not theorems — the semantic
proofs are a separate module.  What makes them worth trusting:

  * value correctness AND ancilla cleanliness are checked together (a circuit that adds but leaves
    `Z` dirty is not an adder — it is not even a unitary on the data registers, and BOTH bugs
    found while writing this file were of exactly that kind);
  * exhaustive over every operand pair for `n ≤ 5`, so no hand-picked input can hide a case;
  * `n = 5, 6, 7, 9` are NOT powers of two — the round bounds use `⌊n/2ˢ⌋` and the whole point is
    that they must be right off the power-of-two grid too;
  * both strides are exercised, so the drop-in is checked as the drop-in, not only in the abstract;
  * non-vacuity: the corpus provably contains operand pairs that carry out of the top bit. -/

private def rep (name : String) (ok : Bool) : Bool :=
  if ok then true else dbg_trace s!"  ****FAIL**** {name}"; false

/-! ### §4.1 The classical identity the in-place adder rests on -/

-- ★ Draper's complement identity holds at every width and every operand pair up to n = 6.
#guard
  (List.range 6).all fun ni =>
    let n := ni + 1
    (List.range (2 ^ n)).all fun a =>
      (List.range (2 ^ n)).all fun b =>
        rep s!"complement identity n={n} a={a} b={b}" (carriesOfComplementAgree n a b)

/-! ### §4.2 Structural checks -/

-- ★ Nothing aliases, the circuit is fully inlined, it emits gates, and it stays inside `4n+1`
--   wires while genuinely using the carry register (bound > 2n).  The bound is NOT asserted equal
--   to `4n+1`: at `n ≤ 3` the propagate tree has no levels, so the ancilla block is legitimately
--   untouched.  Asserting equality there would be a false alarm; asserting only `≤` everywhere
--   would pass for a circuit that emits nothing — hence both directions.
#guard
  (List.range 8).all fun ni =>
    let n := ni + 1
    let c := inPlaceAt n
    rep s!"structure n={n} bound={Circ.wireBound [] [] c} dim={dimOf n}"
      (aliasFree c && !c.hasCall && (Circ.cost [] [] c).toff != 0
        && (Circ.wiresOutside 0 (dimOf n) [] [] c).isEmpty
        && 2 * n + 1 ≤ Circ.wireBound [] [] c)

-- ★ …and from n = 4 on, where the tree really has levels, the ancilla block IS used: the
--   footprint reaches into `[3n+1, 4n+1)`.  Without this a layout bug that silently placed the
--   whole tree inside Z would be invisible to the bound check above.
#guard
  (List.range 6).all fun ni =>
    let n := ni + 4
    rep s!"ancilla block used n={n} bound={Circ.wireBound [] [] (inPlaceAt n)}"
      (3 * n + 1 < Circ.wireBound [] [] (inPlaceAt n))

-- ★ The drop-in is structurally sound too, and confined to `[0, 4n+2)`.
#guard
  (List.range 8).all fun ni =>
    let n := ni + 1
    let c := pieceAddAt n
    rep s!"piece structure n={n} bound={Circ.wireBound [] [] c}"
      (aliasFree c && !c.hasCall && (Circ.wiresOutside 0 (dimPiece n) [] [] c).isEmpty)

-- ★ The AST Toffoli count agrees with the closed form, in place, out of place, and at the
--   Cuccaro layout — the stride must not change the gate count.
#guard
  (List.range 8).all fun ni =>
    let n := ni + 1
    let lg := lgOf n
    rep s!"toffoli count n={n}: ip={(Circ.cost [] [] (inPlaceAt n)).toff} want {ipToff n lg}, oop={(Circ.cost [] [] (outOfPlaceAt n)).toff} want {oopToff n lg}, piece={(Circ.cost [] [] (pieceAddAt n)).toff}"
      ((Circ.cost [] [] (inPlaceAt n)).toff == ipToff n lg
        && (Circ.cost [] [] (outOfPlaceAt n)).toff == oopToff n lg
        && (Circ.cost [] [] (pieceAddAt n)).toff == ipToff n lg)

/-! ### §4.2b Against Draper's published formulas

`Library/quant-ph.0406142/source/log-adder.tex`, fetched by `scripts/validation/fetch_qcla_source.py`.  These
are the checks that turn "our counts are in the right ballpark" into "our carry circuit IS his". -/

-- ★★★ THE CARRY CIRCUIT MATCHES DRAPER EXACTLY, at every width — his eq. (oneway-size).
--     Before the `r ≥ 1` fix this was off by `⌊log n⌋ − 1` per P-round; the paper is what found it.
#guard
  (List.range 12).all fun i =>
    let n := i + 4
    rep s!"carry n={n}: ours {carryToff n (lgOf n)} vs Draper 4n−3w−3⌊log n⌋−1 = {draperCarryToff n}"
      (carryToff n (lgOf n) == draperCarryToff n)

-- ★★★ …and so does the OUT-OF-PLACE adder — his `5n − 3w(n) − 3⌊log n⌋ − 1`.
#guard
  (List.range 12).all fun i =>
    let n := i + 4
    rep s!"oop n={n}: ours {oopToff n (lgOf n)} vs Draper {draperOopToff n}"
      (oopToff n (lgOf n) == draperOopToff n)

-- ★★ At RSA-2048's key size and its actual runway-piece width.
#guard
  rep s!"n=2048: carry {carryToff 2048 11}={draperCarryToff 2048}, oop {oopToff 2048 11}={draperOopToff 2048}; n=1060: oop {oopToff 1060 10}={draperOopToff 1060}"
    (carryToff 2048 11 == draperCarryToff 2048 && draperCarryToff 2048 == 8155
      && oopToff 2048 11 == draperOopToff 2048 && draperOopToff 2048 == 10203
      && oopToff 1060 10 == draperOopToff 1060)

-- ★ THE IN-PLACE GAP IS NAMED, NOT HIDDEN.  Ours exceeds Draper's mod-2ⁿ in-place count, because
--   his second carry pass runs on `n−1` bits (§6.1: "in Step 1 our loop now stops at i = n−2, and
--   in Step 3 we run the (n−1)-bit adder") while ours runs the full `n`-bit circuit twice.  That is
--   a real optimisation we have not taken, worth ~0.5 %; it is recorded rather than rounded away.
#guard
  ([64, 128, 1060, 2048] : List Nat).all fun n =>
    rep s!"ip n={n}: ours {ipToff n (lgOf n)} vs Draper mod-2ⁿ {draperMod2nIpToff n} (excess {ipToff n (lgOf n) - draperMod2nIpToff n})"
      (ipToff n (lgOf n) > draperMod2nIpToff n
        -- pinned exactly, so the residual cannot drift unnoticed
        && [(64, 34), (128, 40), (1060, 16), (2048, 64)].contains
             (n, ipToff n (lgOf n) - draperMod2nIpToff n))

/-! ### §4.2c The explicit inverse really inverts, and the program is now SYMBOLICALLY costable

`qclaComputeInv` replaced a `Circ.inv`.  Two things must be checked, not assumed: that it is
actually the inverse (else the adder silently stops cleaning its ancillas — the failure mode this
file has already hit twice), and that removing `.inv` achieved its purpose. -/

-- ★★ `qclaComputeInv` inverts `qclaCompute` on every state of the operand registers: running the
--    two back to back is the identity.  Checked exhaustively at widths 1…5 over all `(a,b)`,
--    including the ancilla registers returning to |0⟩.
#guard
  (List.range 5).all fun ni =>
    let n := ni + 1
    let c := inst (gcall "qclaCompute" [lit n, lit (lgOf n), lit 0, lit n, lit 1,
                                        lit (2*n), lit (3*n+1)]
                 ⨾ gcall "qclaComputeInv" [lit n, lit (lgOf n), lit 0, lit n, lit 1,
                                           lit (2*n), lit (3*n+1)])
    (List.range (2 ^ n)).all fun a =>
      (List.range (2 ^ n)).all fun b =>
        let out := Circ.runOn [] [] (dimOf n) (packAB n a b) c
        rep s!"ComputeInv∘Compute = id (n={n}, a={a}, b={b})"
          (readAt out 0 n == a && readAt out n n == b
            && readAt out (2 * n) (n + 1) == 0 && readAt out (3 * n + 1) n == 0)

-- ★★★ NO `.inv` SURVIVES, so the adder has a PARAMETRIC cost: `costSym` succeeds on the gadget
--     with its width still a free variable.  `Circ.cost?` cannot run at all in that state.
--     This is what makes the RSA-2048 audit an AST walk rather than a closed form.
#guard
  let symbolic := Circ.expand qclaGadgets 12
    (gcall "qclaInPlace" [var "n", var "lg", var "qa", var "qb", var "st", var "qz", var "qx"])
  rep s!"parametric cost exists: costSym.isSome = {symbolic.costSym.isSome}, hasCall = {symbolic.hasCall}"
    (symbolic.costSym.isSome && !symbolic.hasCall)

-- ★★ …and the parametric expression AGREES with the concrete walker wherever the latter can run.
--    `costSym_sound` proves this in general; here it is pinned on the real adder.
#guard
  let symbolic := Circ.expand qclaGadgets 12
    (gcall "qclaInPlace" [var "n", var "lg", var "qa", var "qb", var "st", var "qz", var "qx"])
  match symbolic.costSym with
  | none => rep "costSym none" false
  | some ce =>
      (List.range 8).all fun ni =>
        let n := ni + 1
        let e : VarEnv := [("n",n),("lg",lgOf n),("qa",0),("qb",n),("st",1),("qz",2*n),("qx",3*n+1)]
        rep s!"parametric = concrete at n={n}: {(CostExpr.eval e [] ce).toff} vs {ipToff n (lgOf n)}"
          ((CostExpr.eval e [] ce).toff == ipToff n (lgOf n))

/-! ### §4.3 Semantics — exhaustive -/

/-- Every operand pair at width `n`: the in-place adder writes `a+b mod 2ⁿ` into `B`, leaves `A`
    alone, and returns `Z` and `X` to zero. -/
def inPlaceExhaustive (n : Nat) : Bool :=
  (List.range (2 ^ n)).all fun a =>
    (List.range (2 ^ n)).all fun b =>
      let (ra, rb, rz, rx) := runInPlace n a b
      rep s!"IP n={n} {a}+{b}: A={ra} B={rb} Z={rz} X={rx} (want A={a} B={(a+b) % 2^n} Z=0 X=0)"
        (ra == a && rb == (a + b) % 2 ^ n && rz == 0 && rx == 0)

/-- Every operand pair at width `n`: the out-of-place adder writes the full `(n+1)`-bit sum into
    `Z`, leaves `A` and `B` alone, and returns `X` to zero. -/
def outOfPlaceExhaustive (n : Nat) : Bool :=
  (List.range (2 ^ n)).all fun a =>
    (List.range (2 ^ n)).all fun b =>
      let (ra, rb, rz, rx) := runOutOfPlace n a b
      rep s!"OOP n={n} {a}+{b}: A={ra} B={rb} Z={rz} X={rx} (want A={a} B={b} Z={a+b} X=0)"
        (ra == a && rb == b && rz == a + b && rx == 0)

/-- Every operand pair at width `n`, at the CUCCARO LAYOUT: the drop-in computes exactly what
    `Gadgets.adder n 0` computes — sum back into the `2i+1` register, `2i+2` preserved — leaves
    Cuccaro's carry wire `0` clean, and returns its own ancilla zone to zero. -/
def pieceExhaustive (n : Nat) : Bool :=
  (List.range (2 ^ n)).all fun x =>
    (List.range (2 ^ n)).all fun y =>
      let (rx, ry, rq, ranc) := runPiece n x y
      rep s!"PIECE n={n} {x}+{y}: sum={rx} keep={ry} q={rq} anc={ranc} (want {(x+y) % 2^n}, {y}, 0, 0)"
        (rx == (x + y) % 2 ^ n && ry == y && rq == 0 && ranc == 0)

-- ★★★ THE ADDER ADDS, AND CLEANS UP — exhaustively, at every width 1…5, both placements.
#guard (List.range 5).all fun ni => inPlaceExhaustive (ni + 1)
#guard (List.range 5).all fun ni => outOfPlaceExhaustive (ni + 1)

-- ★★★ THE DROP-IN IS A DROP-IN — same operand wires, same result wire, Cuccaro's carry wire
--     untouched, its own ancillas returned clean.  Exhaustive at widths 1…5.
#guard (List.range 5).all fun ni => pieceExhaustive (ni + 1)

/-! ### §4.4 Semantics — sampled at larger and non-power-of-two widths -/

/-- A deterministic corpus, so a failure is reproducible from its seed. -/
def lcg (x : Nat) : Nat := (1103515245 * x + 12345) % 2147483648

def corpus (seed cnt : Nat) : List Nat :=
  ((List.range cnt).foldl (fun acc _ => acc ++ [lcg (acc.getLast!)]) [lcg seed]).drop 1

/-- Sampled operand pairs at width `n`, contiguous layout. -/
def inPlaceSampled (n cnt : Nat) : Bool :=
  (corpus (7 * n + 1) cnt).all fun x =>
    let a := x % 2 ^ n
    let b := (x / 2 ^ n) % 2 ^ n
    let (ra, rb, rz, rx) := runInPlace n a b
    rep s!"IP-sample n={n} {a}+{b}: A={ra} B={rb} Z={rz} X={rx}"
      (ra == a && rb == (a + b) % 2 ^ n && rz == 0 && rx == 0)

/-- Sampled operand pairs at width `n`, Cuccaro layout. -/
def pieceSampled (n cnt : Nat) : Bool :=
  (corpus (11 * n + 5) cnt).all fun w =>
    let x := w % 2 ^ n
    let y := (w / 2 ^ n) % 2 ^ n
    let (rx, ry, rq, ranc) := runPiece n x y
    rep s!"PIECE-sample n={n} {x}+{y}: sum={rx} keep={ry} q={rq} anc={ranc}"
      (rx == (x + y) % 2 ^ n && ry == y && rq == 0 && ranc == 0)

-- ★★ Widths 6…9 — 7 and 9 are not powers of two, and 8 = 2³ exercises a full three-level tree.
#guard (inPlaceSampled 6 24) && (inPlaceSampled 7 24) && (inPlaceSampled 8 24) && (inPlaceSampled 9 24)
#guard (pieceSampled 6 16) && (pieceSampled 7 16) && (pieceSampled 8 16) && (pieceSampled 9 16)

/-! ### §4.5 LARGE WIDTHS — the regime the RSA-2048 claims actually live in

⚠ Everything above runs at `n ≤ 9`, i.e. `lg ≤ 3`: a propagate tree two or three levels deep.  The
audit quotes numbers at `n = 1060` (`lg = 10`).  Passing at `lg ≤ 3` is not evidence about `lg = 10`
— the round bounds, the `xAt` offsets and the C-round descent all vary with `lg`, and a layout
collision at a level that does not exist below `n = 16` would be invisible.

So: adversarial cases at every width from 10 to 129, chosen to exercise the parts a tree adder can
get wrong — the maximal carry chain (`2ⁿ−1 + 1`), exact wrap, both operands all-ones, and carries
crossing the tree's top split (`2^(n−1) + 2^(n−1)`).  Widths 512 … 1060 are swept the same way in
`scripts/probes/QCLASymbolicCostRSA.lean`, which is where the slow cases live. -/

/-- **Carry-chain-complete cases.**  For each `k ≤ n`, the pair `(2^k − 1, 1)` produces a carry
    chain of length EXACTLY `k`, and `(2^k − 1, 2^k − 1)` a chain of length `k` with generates
    throughout.  Sweeping `k` therefore exercises carry propagation across every prefix length —
    which is precisely the quantity the tree computes, and the axis a level-structure bug would
    live on.  `n` cases, not a sample: at `n = 1060` this is 2 122 operand pairs covering every
    chain length rather than a handful of random draws. -/
def carryChainCases (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).flatMap fun k => [(2 ^ k - 1, 1), (2 ^ k - 1, 2 ^ k - 1)]

/-- In-place adder over every carry-chain length at width `n`. -/
def inPlaceChains (n : Nat) : Bool :=
  (carryChainCases n).all fun (a, b) =>
    let (ra, rb, rz, rx) := runInPlace n (a % 2 ^ n) (b % 2 ^ n)
    let a' := a % 2 ^ n; let b' := b % 2 ^ n
    rep s!"IP-chain n={n} {a'}+{b'}: A={ra} B={rb} Z={rz} X={rx}"
      (ra == a' && rb == (a' + b') % 2 ^ n && rz == 0 && rx == 0)

-- ★★★ CARRY-CHAIN COMPLETE at every width 10…40: every possible carry-chain length is exercised,
--     not sampled.  This is the coverage claim that matters for a TREE adder — a level-structure
--     bug is a bug about how far a carry propagates.
#guard (List.range 31).all fun i => inPlaceChains (i + 10)

/-- Adversarial operand pairs at width `n`. -/
def hardCases (n : Nat) : List (Nat × Nat) :=
  let M := 2 ^ n
  [ (0, 0), (0, 1), (1, 0), (1, 1)
  , (M - 1, 1), (1, M - 1), (M - 1, M - 1)        -- maximal carry chain, and double wrap
  , (M - 1, 0), (0, M - 1)
  , (2 ^ (n / 2), 2 ^ (n / 2))                    -- carry across a mid-tree split
  , (2 ^ (n - 1), 2 ^ (n - 1))                    -- carry across the tree's TOP split
  , (M / 3, M / 3), (M / 3 * 2, M / 3), (12345 % M, 67890 % M) ]

/-- In-place adder, adversarial cases at width `n`. -/
def inPlaceHard (n : Nat) : Bool :=
  (hardCases n).all fun (a, b) =>
    let (ra, rb, rz, rx) := runInPlace n a b
    rep s!"IP-hard n={n} {a}+{b}: A={ra} B={rb} Z={rz} X={rx}"
      (ra == a && rb == (a + b) % 2 ^ n && rz == 0 && rx == 0)

/-- The Cuccaro-layout drop-in — what the GE2021 substitution actually installs — same cases. -/
def pieceHard (n : Nat) : Bool :=
  (hardCases n).all fun (x, y) =>
    let (rx, ry, rq, ranc) := runPiece n x y
    rep s!"PIECE-hard n={n} {x}+{y}: sum={rx} keep={ry} q={rq} anc={ranc}"
      (rx == (x + y) % 2 ^ n && ry == y && rq == 0 && ranc == 0)

-- ★★★ EVERY WIDTH 10 … 33, contiguous layout AND the drop-in.  Crosses lg = 3 → 5.
#guard (List.range 24).all fun i => inPlaceHard (i + 10)
#guard (List.range 24).all fun i => pieceHard (i + 10)

-- ★★★ Powers of two and their neighbours up to 129 — where a tree adder's level structure changes.
--     Crosses lg = 5 → 7.
#guard ([63, 64, 65, 100, 127, 128, 129] : List Nat).all inPlaceHard
#guard ([63, 64, 65, 127, 128, 129] : List Nat).all pieceHard

-- ★★ THE ANCILLA CLAIM, MEASURED not asserted.  After the `r ≥ 1` fix the propagate tree uses
--    EXACTLY Draper's `n − w(n) − ⌊log n⌋` wires, so the audit's per-piece ancilla figure
--    (`Z` = n+1, plus `X` = Draper's count) is the real footprint, not the allocated zone.
#guard
  ([16, 33, 64, 100, 128] : List Nat).all fun n =>
    let fp := (inPlaceAt n).footprint [] []
    let xs := fp.filter (fun q => q ≥ 3 * n + 1)
    let zs := fp.filter (fun q => 2 * n ≤ q && q < 3 * n + 1)
    rep s!"ancilla n={n}: X={xs.length} (Draper {n - wt n - lgOf n}), Z={zs.length} (want {n+1})"
      (xs.length == n - wt n - lgOf n && zs.length == n + 1)

/-! ### §4.6 THE CONTROLLED ADDER

Both branches of the control must be checked, and the `c = 0` branch is the one that catches a
half-built control: a circuit that adds correctly when `c = 1` and *also* perturbs `b` when `c = 0`
is not a controlled adder, and every `c = 1` test passes on it. -/

/-- Every `(c, a, b)` at width `n`: `B ← (b + c·a) mod 2ⁿ`, `c` and `A` preserved, and all four
    ancilla registers — carries, propagate tree, masked copy, fan-out — back to |0⟩. -/
def ctrlExhaustive (n : Nat) : Bool :=
  ([0, 1] : List Nat).all fun c =>
    (List.range (2 ^ n)).all fun a =>
      (List.range (2 ^ n)).all fun b =>
        let (rc, ra, rb, rz, rx, rm, rcat) := runCtrl n c a b
        rep s!"CTRL n={n} c={c} {a},{b}: c={rc} A={ra} B={rb} Z={rz} X={rx} A'={rm} cat={rcat} (want B={(b + c * a) % 2 ^ n})"
          (rc == c && ra == a && rb == (b + c * a) % 2 ^ n
            && rz == 0 && rx == 0 && rm == 0 && rcat == 0)

/-- Adversarial cases at larger widths, both control branches. -/
def ctrlHard (n : Nat) : Bool :=
  ([0, 1] : List Nat).all fun c =>
    (hardCases n).all fun (a, b) =>
      let (rc, ra, rb, rz, rx, rm, rcat) := runCtrl n c a b
      rep s!"CTRL-hard n={n} c={c} {a},{b}: c={rc} A={ra} B={rb} Z={rz} X={rx} A'={rm} cat={rcat}"
        (rc == c && ra == a && rb == (b + c * a) % 2 ^ n
          && rz == 0 && rx == 0 && rm == 0 && rcat == 0)

-- ★★★ THE CONTROLLED ADDER IS CORRECT — exhaustive over `(c, a, b)` at widths 1…5, adversarial
--     at every width 6…40.  `c = 0` must leave `B` untouched; `c = 1` must add.
#guard (List.range 5).all fun i => ctrlExhaustive (i + 1)
#guard (List.range 35).all fun i => ctrlHard (i + 6)

-- ★★ ITS COST: the uncontrolled adder plus exactly two masking layers of `n` Toffolis.  The
--    fan-out is Clifford, so it adds none — which is precisely why the paper's own "we neglect
--    Cliffords" convention hides the `n`-wire register it needs.
#guard
  (List.range 12).all fun i =>
    let n := i + 4
    rep s!"ctrl cost n={n}: {(Circ.cost [] [] (ctrlAddAt n)).toff} = 2n + {ipToff n (lgOf n)}"
      ((Circ.cost [] [] (ctrlAddAt n)).toff == ctrlToff n (lgOf n)
        && ctrlToff n (lgOf n) == 2 * n + ipToff n (lgOf n))

-- ★★ ITS FOOTPRINT: `A'` and `cat` are both `n` wires wide and both really are used, so the
--    controlled adder needs `≈ 4n` ancilla against the uncontrolled `≈ 2n`.
#guard
  ([16, 33, 64, 128] : List Nat).all fun n =>
    rep s!"ctrl footprint n={n}: bound={Circ.wireBound [] [] (ctrlAddAt n)} of {dimCtrl n}; extra={ctrlExtraAncilla n}"
      ((Circ.wiresOutside 0 (dimCtrl n) [] [] (ctrlAddAt n)).isEmpty
        && 5 * n + 2 < Circ.wireBound [] [] (ctrlAddAt n)     -- the cat register IS used
        && ctrlAncillaExact n == (n + 1) + (n - wt n - lgOf n) + 2 * n)

-- ★★★★ **THE CONTROLLED ADDER'S DEPTH IS `4 log n + 6`** — so Cain–Xu's `≈4 log(n)` for the
--       controlled case (main.tex:760) IS ACHIEVABLE, on a circuit that now exists.  Two extra
--       Toffoli layers over the uncontrolled adder (mask, unmask), and the SAME max layer width.
--
--       What it costs, and what App. F does not budget:
--         Toffolis  `2n + ipToff n`  — +20 % at n = 1060 (12 640 vs 10 520)
--         ancilla   `+2n`            — 2.0× the uncontrolled adder (4 228 vs 2 108)
--         Clifford  a CNOT fan-out tree of depth ⌈log n⌉, neglected under "we neglect Cliffords"
--
--       So the claim is confirmed and the price is named.  The `4 log n` was never the problem;
--       the `n − 2log n` ancilla line is.
#guard
  ([16, 32, 64, 128] : List Nat).all fun n =>
    rep s!"ctrl depth n={n}: {toffoliDepth [] [] (ctrlAddAt n)} = {toffoliDepth [] [] (inPlaceAt n)}+2 = 4·{lgOf n}+6; width {maxLayerWidth [] [] (ctrlAddAt n)}"
      (toffoliDepth [] [] (ctrlAddAt n) == toffoliDepth [] [] (inPlaceAt n) + 2
        && toffoliDepth [] [] (ctrlAddAt n) == 4 * lgOf n + 6
        -- the control costs NO width: the fan-out keeps the masking layer fully parallel
        && maxLayerWidth [] [] (ctrlAddAt n) == maxLayerWidth [] [] (inPlaceAt n)
        && maxLayerWidth [] [] (ctrlAddAt n) == n)

-- ★★★ THE FAN-OUT IS WHAT BUYS THE WIDTH — an attributable negative control.
--
--     The SAME `n` masking Toffolis, with `n` fanned-out copies of the control versus one shared
--     control wire: width `n` and depth 1, against width 1 and depth `n`.  Naming the difference
--     as the fan-out is what makes the controlled adder's `4 log n` a property of a CONSTRUCTION
--     rather than of the gate list — and it is why the `n`-wire `cat` register is not optional.
#guard
  ([8, 16, 32, 64] : List Nat).all fun n =>
    let fanned : Circ := inst (gcall "qclaMask" [lit n, lit 0, lit n, lit 1, lit (2 * n)])
    let shared : Circ := (List.range n).foldl
      (fun acc i => Circ.seq acc (Circ.CCX (lit 0) (lit (n + i)) (lit (2 * n + i)))) Circ.skip
    rep s!"fan-out n={n}: fanned depth={toffoliDepth [] [] fanned} width={maxLayerWidth [] [] fanned}; shared depth={toffoliDepth [] [] shared} width={maxLayerWidth [] [] shared}"
      (toffoliDepth [] [] fanned == 1 && maxLayerWidth [] [] fanned == n
        && toffoliDepth [] [] shared == n && maxLayerWidth [] [] shared == 1
        && (Circ.cost [] [] fanned).toff == (Circ.cost [] [] shared).toff)

-- ★ NON-VACUITY: the exhaustive sweep really contains carries out of the top bit, so a wrong
--   final-carry treatment could not have passed by never being exercised.
#guard
  let wrapping := ((List.range 32).flatMap fun a => (List.range 32).map fun b => (a, b)).filter
    (fun p => p.1 + p.2 ≥ 32)
  rep s!"non-vacuity: {wrapping.length} wrapping pairs at n=5" (wrapping.length ≥ 400)

end FormalRV.Shor.Program.QCLA
