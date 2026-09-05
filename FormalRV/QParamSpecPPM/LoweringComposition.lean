/-
  FormalRV.QParamSpecPPM.LoweringComposition
  ──────────────────────────────────────────
  **★★★★★★ ENCAPSULATION: A COMPILED GADGET **IS** A UNITARY GATE, AND THEN THE PROOF IS THE
  `.prog` PROOF.**

  ## ⚠⚠⚠ READ §9 FIRST — IT IS THE ORGANISING PRINCIPLE, NOT AN ADDENDUM

  `10_DJ.qppm` carries 143 measurements, i.e. `2^143` outcome branches in `c_eval`'s `meas` tree.
  **NOTHING HERE MAY EVER REASON ABOUT THAT NUMBER, AND NOTHING DOES.**  The branch sum is collapsed
  ONCE, LOCALLY, inside a per-gadget leaf lemma — a FOUR-branch computation on one gadget — and past
  that point the gadget is a `Com.embedU`, the program is a unitary circuit, and the obligation is
  discharged by whatever the `.prog` rail already proves.

      per gadget   :  4 branches, collapsed by the leaf lemma      ← the ONLY place branches appear
      per program  :  a unitary circuit                            ← §9's sequence and fold rules
      per spec     :  what `Examples/DJ/Proof.lean` already proves ← unchanged

  ★ `EncapsulatesGate Cp U J := LowersUpToJunk Cp (Com.embedU U) J`.  The source side being a
  `Com.embedU` is the whole content of the word "encapsulates": at the interface the gadget is
  indistinguishable from a gate.

  ⚠ EVERYTHING BELOW §9 IS THE INFRASTRUCTURE THAT MAKES THAT COMPOSE — the sequence rule, the
  freshness inductions, the wire counts.  A leaf that collapses its own branches plus a rule that
  composes leaves is a complete method; enumerating the composite is not a method at all.

  ---

  **THE SEQUENCE RULE FOR "COMPILED = SOURCE, UP TO JUNK" — GAP 1's MISSING SPINE.**

  `ResourceLocal.lean` says what it MEANS for a compiled channel to implement a source channel up
  to junk (`ppmSpecSat_of_resourceLocal`), and then hands the whole of it to ONE hypothesis
  `hLower` over the WHOLE program.  That is a statement nobody can prove directly: `10_DJ.qppm` is
  about a hundred gadgets deep.  **What was missing is the rule that lets `hLower` be proved GADGET
  BY GADGET.**  This file is that rule.

  ## THE TWO RELATIONS, AND WHY BOTH ARE NEEDED

      LowersUpToJunk Cp Cs J   :=  ∀ ρ, c_eval Cp ρ = J (c_eval Cs ρ)
      JunkCommutesWith J C     :=  ∀ ρ, c_eval C (J ρ) = J (c_eval C ρ)

  ⚠⚠ **THE SEQUENCE RULE IS FALSE WITHOUT THE SECOND ONE, AND THAT IS THE WHOLE DIFFICULTY.**
  Composing two lowerings gives

      c_eval Cp₂ (c_eval Cp₁ ρ)  =  J₂ (c_eval Cs₂ (J₁ (c_eval Cs₁ ρ)))

  and the `J₁` is stuck INSIDE, between the two source steps.  It comes out only if the second
  source step cannot see it.  Physically that is obvious — `J₁` is the first gadget's spent ancilla
  and the source program never mentions that wire — but it is a real hypothesis, and a compiler
  that RECYCLED the wire would violate it.  ★ So the repo's "all qubits are virtual, ancillas are
  strict SSA" rule is load-bearing for the PROOF, not only for the IR.

  ## §3 DISCHARGES `JunkCommutesWith` STRUCTURALLY, FROM A WIRE COUNT

  `JunkLocalIn J C` is `ResourceLocal` checked at every node of `C` — every unitary it conjugates
  by and every projector it measures with.  `junkCommutesWith_of_junkLocalIn` is the induction that
  turns that into the commutation, and its one non-formal step is the `meas` node, which needs `J`
  to be ADDITIVE: the two outcome branches are summed, and a non-linear `J` could not be pulled out
  of the sum.  Stated as `JunkAdditive` rather than quietly assumed.

  ## §4 MAKES IT MECHANICAL FOR THE JUNK A ROTATION GADGET ACTUALLY LEAVES

  For `J = mixOn dim A` — the twirl over `{1, X_A}`, the tree's standing witness that a junk channel
  need not be `id` — `JunkLocalIn` follows from `A` being FRESH in the source command.  ⚠ `mixOn`
  is NOT claimed to be what `quarterRot` leaves (that is a replacement channel, not a twirl); §4 is
  about the SHAPE of the argument, and any junk channel with the same two properties reuses it.  ★ `ComFresh` extends the repo's own `BaseUCom.is_fresh` to `Com` by
  adding the measurement wire, and `pad_u_comm_uc_eval_of_fresh` (already in the tree, proved by
  induction with `pad_u_pad_ctrl_disjoint_comm` at its `app2` leaf) does the unitary case outright.

  ⇒ **A CALLER NOW PAYS ONE ARITHMETIC SIDE CONDITION PER GADGET — `A ≠ n` — INSTEAD OF A CHANNEL
  IDENTITY OVER THE WHOLE PROGRAM.**

  ## §6 PROVES ONE LEAF — AND IT IS THE ONE EVERY GADGET ENDS WITH

  `lowersUpToJunk_discarded_meas`: a compiled `Com.meas A cskip cskip` — measure the ancilla, branch
  on nothing — lowers the source's `cskip`, leaving `dephaseOn A`.  ★ `dephaseOn_ne_id` proves that
  junk is not the identity channel (it annihilates `X_A`), so the spine is carrying real weight and
  not a relation that only ever holds at `J = id`.

  ⚠⚠ §6c REFUTES THE OLD `hJ`.  `ppmSpecSat_of_resourceLocal` used to ask for resource-locality at
  EVERY writer; `mixOn_not_resourceLocal_at_its_own_wire` shows no non-trivial `J` can meet that, so
  the interface was vacuous for the cases it was built for.  `hJ` is now taken at the block's own
  writer, which is where the proof always used it.

  ## §§7–8 ★★★★★★ THE JUNK HALF OF EVERY GADGET, WITHOUT COMPUTING A SINGLE CHANNEL

  `ResourceLocal P (c_eval Cp)` and `JunkCommutesWith (conjBy P) Cp` are THE SAME EQUATION read in
  opposite directions.  So §3's induction — written to push junk through a SOURCE command — equally
  proves a COMPILED command *is* junk.  §8 then instantiates it at the obligation's own projector,
  because every writer atom is a `padBand` and `.tensor` is `*`.

  ⇒ the `|Y+⟩` preparation, the parity ladder, the ancilla measurement and the record write need NO
  channel identified: `hLower` is `rfl` (their source counterpart is `cskip`) and `hJ` is a wire
  count.  That is the bulk of what made the deleted density lane four thousand lines.

  ## ⚠⚠⚠ WHAT THIS FILE STILL DOES **NOT** DO

  It does not prove the ROTATION leaf — the part of a gadget that genuinely TOUCHES THE DATA: the
  `Z_Q` factor of the joint measurement and the two `when m[k]: frame Z q` corrections.
  `QuarterRotChannel`/`QuarterRotGeneral` prove the four branches at the VECTOR level, and lifting
  them to `c_eval` is the remaining work.  That is what is left of Gap 1.
-/
import FormalRV.QParamSpecPPM.ResourceLocal
import FormalRV.QPE.ControlledGates
import FormalRV.QParamPPM.LadderConjugation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.Junk

open FormalRV.Framework
open FormalRV.Framework.BaseCom
-- §8 reads the OBLIGATION's own projector, so the spec layer's `Writer`/`padBand` must be in scope.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix

/-! ## §1 THE TWO RELATIONS -/

/-- **`Cp` LOWERS `Cs`, UP TO `J`.**  The compiled channel is the source channel followed by junk.

⚠ NOT `c_equiv`.  Equality of the two channels on the whole register is FALSE for every real
compilation — the compiled program acts on ancilla and outcome wires the source never mentions
(measured on `10_DJ.qppm`: 214 `anc[…]`, 281 `m[…]`) — and a reduction resting on it proves
nothing.  `J` is where that difference is allowed to live. -/
def LowersUpToJunk {dim : Nat} (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ ρ, c_eval Cp ρ = J (c_eval Cs ρ)

/-- **`J` IS TRANSPARENT TO `C`** — running `C` before or after `J` gives the same channel.

★ THIS IS THE HYPOTHESIS THE SEQUENCE RULE NEEDS, and §3/§4 discharge it from a wire count rather
than leaving it to the caller. -/
def JunkCommutesWith {dim : Nat} (J : DensityMat dim → DensityMat dim)
    (C : BaseCom dim) : Prop :=
  ∀ ρ, c_eval C (J ρ) = J (c_eval C ρ)

/-- `J` distributes over the sum of two outcome branches.  ⚠ Needed at `Com.meas` and nowhere
else; a physical channel is linear, so every real `J` has it — but `J` here is an arbitrary
function, and without this the `meas` case is simply false. -/
def JunkAdditive {dim : Nat} (J : DensityMat dim → DensityMat dim) : Prop :=
  ∀ a b : DensityMat dim, J (a + b) = J a + J b

/-! ## §2 ★★★★★ THE SEQUENCE RULE -/

/-- ★ A program lowers itself with no junk.  The base case, and the anti-vacuity for the relation:
`LowersUpToJunk` is not secretly empty. -/
theorem lowersUpToJunk_refl {dim : Nat} (C : BaseCom dim) :
    LowersUpToJunk C C id := fun _ => rfl

/-- ★★★★★★ **THE SEQUENCE RULE.**  Two lowerings compose, and the junk composes with them.

⚠ READ THE THIRD HYPOTHESIS.  `hcomm` is about `Cs₂` — the SECOND SOURCE step — and it is what
lets `J₁` escape from between the two source steps.  It is not a technicality: without it the
statement is false, because a compiler that reused wire `A` for the second gadget would have `Cs₂`
see exactly what `J₁` wrote. -/
theorem lowersUpToJunk_useq {dim : Nat} {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim}
    {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LowersUpToJunk Cp₁ Cs₁ J₁) (h₂ : LowersUpToJunk Cp₂ Cs₂ J₂)
    (hcomm : JunkCommutesWith J₁ Cs₂) :
    LowersUpToJunk (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ J₁) := by
  intro ρ
  show c_eval Cp₂ (c_eval Cp₁ ρ) = J₂ (J₁ (c_eval Cs₂ (c_eval Cs₁ ρ)))
  rw [h₁ ρ, h₂ (J₁ (c_eval Cs₁ ρ)), hcomm (c_eval Cs₁ ρ)]

/-- ★ …and `JunkCommutesWith` composes too, so a chain of gadgets keeps paying it. -/
theorem junkCommutesWith_useq {dim : Nat} {J : DensityMat dim → DensityMat dim}
    {C₁ C₂ : BaseCom dim} (h₁ : JunkCommutesWith J C₁) (h₂ : JunkCommutesWith J C₂) :
    JunkCommutesWith J (Com.useq C₁ C₂) := by
  intro ρ
  show c_eval C₂ (c_eval C₁ (J ρ)) = J (c_eval C₂ (c_eval C₁ ρ))
  rw [h₁ ρ, h₂ (c_eval C₁ ρ)]

/-! ## §3 ★★★★★ `JunkCommutesWith` FROM A NODE-BY-NODE CHECK -/

/-- **`ResourceLocal` AT EVERY NODE OF `C`.**  ⚠ The `meas` arm carries BOTH projectors, not one:
`c_eval` weights the two branches by `proj n dim true` and `proj n dim false`, and `J` must be
blind to each of them separately. -/
def JunkLocalIn {dim : Nat} (J : DensityMat dim → DensityMat dim) : BaseCom dim → Prop
  | Com.cskip => True
  | Com.useq a b => JunkLocalIn J a ∧ JunkLocalIn J b
  | Com.embedU u => ResourceLocal (uc_eval u) J
  | Com.meas n a b =>
      ResourceLocal (BaseUCom.proj n dim true) J
        ∧ ResourceLocal (BaseUCom.proj n dim false) J
        ∧ JunkLocalIn J a ∧ JunkLocalIn J b

/-- ★★★★★ **THE INDUCTION.**  A `J` that is local at every node is transparent to the whole
command.

⚠ `hadd` IS USED EXACTLY ONCE, AT `Com.meas`, and that is the only place the argument is not
formal: the two outcome branches are added, and pulling `J` out of the sum is additivity. -/
theorem junkCommutesWith_of_junkLocalIn {dim : Nat} {J : DensityMat dim → DensityMat dim}
    (hadd : JunkAdditive J) :
    ∀ C : BaseCom dim, JunkLocalIn J C → JunkCommutesWith J C := by
  intro C
  induction C with
  | cskip => intro _ _; rfl
  | useq a b iha ihb =>
      intro h
      exact junkCommutesWith_useq (iha h.1) (ihb h.2)
  | embedU u =>
      intro h ρ
      show uc_eval u * J ρ * (uc_eval u)ᴴ = J (uc_eval u * ρ * (uc_eval u)ᴴ)
      exact h ρ
  | meas n a b iha ihb =>
      intro h ρ
      obtain ⟨hp1, hp0, ha, hb⟩ := h
      show c_eval a (BaseUCom.proj n dim true * J ρ * (BaseUCom.proj n dim true)ᴴ)
            + c_eval b (BaseUCom.proj n dim false * J ρ * (BaseUCom.proj n dim false)ᴴ)
          = J (c_eval a (BaseUCom.proj n dim true * ρ * (BaseUCom.proj n dim true)ᴴ)
            + c_eval b (BaseUCom.proj n dim false * ρ * (BaseUCom.proj n dim false)ᴴ))
      rw [hp1 ρ, hp0 ρ, iha ha _, ihb hb _, hadd]

/-! ## §4 ★★★★★ AND MECHANICALLY, FOR THE JUNK A ROTATION GADGET LEAVES -/

/-- **FRESHNESS FOR A WHOLE COMMAND.**  ★ `BaseUCom.is_fresh` is the repo's own; the only thing
`Com` adds is the MEASUREMENT wire, and forgetting it would be the very defect this predicate
exists to prevent — a `J` on the measured wire is emphatically not transparent to the measurement. -/
def ComFresh {dim : Nat} (q : Nat) : BaseCom dim → Prop
  | Com.cskip => True
  | Com.useq a b => ComFresh q a ∧ ComFresh q b
  | Com.embedU u => BaseUCom.is_fresh q u
  | Com.meas n a b => q ≠ n ∧ ComFresh q a ∧ ComFresh q b

-- ⚠ `padX_conjTranspose` LIVES IN `QParamPPM/LadderConjugation.lean` — ONE COPY, two consumers.
open FormalRV.QParamPPM.LadderConjugation (padX_conjTranspose)

/-- ★★★ **ONE COMMUTATION SUFFICES.**  `mixOn_resourceLocal` asks for `P·X_A = X_A·P` AND
`X_A·Pᴴ = Pᴴ·X_A`; the second is the conjugate transpose of the first, because `X_A` is Hermitian.
⚠ Worth having: every caller below would otherwise pay the same transpose argument. -/
theorem mixOn_resourceLocal_of_comm {dim A : Nat} (P : Square dim)
    (hPX : P * pad_u dim A σx = pad_u dim A σx * P) :
    ResourceLocal P (mixOn dim A) := by
  refine mixOn_resourceLocal P hPX ?_
  have h := congrArg Matrix.conjTranspose hPX
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, padX_conjTranspose] at h
  exact h

/-- ★ A PROJECTOR OFF WIRE `A` COMMUTES WITH `X_A` — **including when it is ill-typed.**

⚠ THE `dim ≤ n` CASE IS NOT A CORNER TO BE EXCLUDED, IT IS THE ONE `WriterArmVacuity` IS ABOUT.
There `proj n dim b = 0`, which commutes with everything, so this lemma needs no `n < dim`
hypothesis — and a caller is not tempted to add one it cannot discharge. -/
theorem proj_comm_pad (dim A n : Nat) (bb : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A < dim) (hAn : A ≠ n) :
    BaseUCom.proj n dim bb * pad_u dim A M = pad_u dim A M * BaseUCom.proj n dim bb := by
  by_cases hn : n < dim
  · exact pad_u_disjoint_comm dim n A _ M hn hA (Ne.symm hAn)
  · rw [show BaseUCom.proj n dim bb = 0 from pad_u_ill_typed _ (Nat.not_lt.mp hn)]
    simp

/-- ★ The `σx` instance — what `mixOn` needs. -/
theorem proj_comm_padX (dim A n : Nat) (bb : Bool) (hA : A < dim) (hAn : A ≠ n) :
    BaseUCom.proj n dim bb * pad_u dim A σx = pad_u dim A σx * BaseUCom.proj n dim bb :=
  proj_comm_pad dim A n bb σx hA hAn

/-- ★★ `mixOn` IS ADDITIVE — the `meas` node's one requirement, discharged for the witness. -/
theorem mixOn_additive {dim A : Nat} : JunkAdditive (mixOn dim A) := by
  intro a b
  show (1 / 2 : ℂ) • (_ + _) = (1 / 2 : ℂ) • (_ + _) + (1 / 2 : ℂ) • (_ + _)
  rw [← smul_add]
  congr 1
  rw [Matrix.mul_add, Matrix.add_mul]
  abel

/-- ★★★★★ **FRESHNESS ⟹ NODE-LOCALITY, FOR `mixOn`.**  The bridge that makes §3 mechanical. -/
theorem junkLocalIn_mixOn {dim A : Nat} (hA : A < dim) :
    ∀ C : BaseCom dim, ComFresh A C → JunkLocalIn (mixOn dim A) C := by
  intro C
  induction C with
  | cskip => intro _; trivial
  | useq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | embedU u =>
      intro h
      exact mixOn_resourceLocal_of_comm _
        (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh A u h σx).symm
  | meas n a b iha ihb =>
      intro h
      exact ⟨mixOn_resourceLocal_of_comm _ (proj_comm_padX dim A n true hA h.1),
             mixOn_resourceLocal_of_comm _ (proj_comm_padX dim A n false hA h.1),
             iha h.2.1, ihb h.2.2⟩

/-- ★★★★★★ **THE PACKAGED RULE — what a caller actually uses.**

Read: if wire `A` is fresh in the source command, then the junk `mixOn A` is transparent to it, so
the sequence rule applies with no further obligation.  ⚠ `A < dim` is the ONLY arithmetic, and it
is the same band condition `10_DJ.prog`'s third `requires` conjunct exists to supply. -/
theorem junkCommutesWith_mixOn {dim A : Nat} (hA : A < dim) (C : BaseCom dim)
    (hfresh : ComFresh A C) : JunkCommutesWith (mixOn dim A) C :=
  junkCommutesWith_of_junkLocalIn mixOn_additive C (junkLocalIn_mixOn hA C hfresh)

/-- ★★★★★★ **THE SEQUENCE RULE, WITH ITS HYPOTHESIS DISCHARGED.**  This is the shape a chain of
compiled gadgets is proved by: two leaves and a freshness check. -/
theorem lowersUpToJunk_useq_mixOn {dim A : Nat} (hA : A < dim)
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LowersUpToJunk Cp₁ Cs₁ (mixOn dim A)) (h₂ : LowersUpToJunk Cp₂ Cs₂ J₂)
    (hfresh : ComFresh A Cs₂) :
    LowersUpToJunk (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ mixOn dim A) :=
  lowersUpToJunk_useq h₁ h₂ (junkCommutesWith_mixOn hA Cs₂ hfresh)

/-! ## §5 ★★★★★ A GADGET LEAVES JUNK ON **SEVERAL** WIRES — THE LIST FORM

⚠⚠ §4 IS NOT YET USABLE ON A REAL GADGET.  `quarterRot` spends an ancilla AND writes two outcome
wires, so its junk is `mixOn` at three wires, not one.  Composition is the whole content, and it is
cheap — but leaving it to the caller would mean every caller re-deriving the same three lemmas.

★ AND THE FRESHNESS SIDE IS EASIER THAN IT LOOKS.  The junk wires are ANCILLA AND RECORD wires,
which the SOURCE program does not mention at all — not "not yet", ever: they are introduced by the
lowering.  So `ComFresh A Cs` holds for the WHOLE source command and every junk wire `A`, and the
chain never needs a per-step freshness argument. -/

/-- ★ Junk composes — for transparency… -/
theorem junkCommutesWith_comp {dim : Nat} {J₁ J₂ : DensityMat dim → DensityMat dim}
    {C : BaseCom dim} (h₁ : JunkCommutesWith J₁ C) (h₂ : JunkCommutesWith J₂ C) :
    JunkCommutesWith (J₂ ∘ J₁) C := by
  intro ρ
  show c_eval C (J₂ (J₁ ρ)) = J₂ (J₁ (c_eval C ρ))
  rw [h₂ (J₁ ρ), h₁ ρ]

/-- …and for additivity. -/
theorem junkAdditive_comp {dim : Nat} {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : JunkAdditive J₁) (h₂ : JunkAdditive J₂) : JunkAdditive (J₂ ∘ J₁) := by
  intro a b
  show J₂ (J₁ (a + b)) = J₂ (J₁ a) + J₂ (J₁ b)
  rw [h₁, h₂]

/-- ★ The empty junk is transparent to everything, and additive. -/
theorem junkCommutesWith_id {dim : Nat} (C : BaseCom dim) : JunkCommutesWith id C :=
  fun _ => rfl

theorem junkAdditive_id {dim : Nat} : JunkAdditive (id : DensityMat dim → DensityMat dim) :=
  fun _ _ => rfl

/-- **"FORGET ALL OF THESE WIRES."**  ⚠ The order of the list is irrelevant to the physics but IS
fixed here, because `∘` is; no commutation of the factors is claimed or needed. -/
noncomputable def mixOnList (dim : Nat) : List Nat → DensityMat dim → DensityMat dim
  | [] => id
  | A :: As => mixOnList dim As ∘ mixOn dim A

theorem mixOnList_additive {dim : Nat} : ∀ As : List Nat, JunkAdditive (mixOnList dim As)
  | [] => junkAdditive_id
  | _ :: As => junkAdditive_comp mixOn_additive (mixOnList_additive As)

/-- ★★★★★ **A WHOLE BAND OF JUNK IS TRANSPARENT TO A SOURCE COMMAND THAT AVOIDS IT.** -/
theorem junkCommutesWith_mixOnList {dim : Nat} (C : BaseCom dim) :
    ∀ As : List Nat, (∀ A ∈ As, A < dim ∧ ComFresh A C) →
      JunkCommutesWith (mixOnList dim As) C
  | [], _ => junkCommutesWith_id C
  | A :: As, h =>
      junkCommutesWith_comp
        (junkCommutesWith_mixOn (h A (by simp)).1 C (h A (by simp)).2)
        (junkCommutesWith_mixOnList C As (fun B hB => h B (by simp [hB])))

/-- ★★★★★★ **THE RULE A GADGET CHAIN IS ACTUALLY PROVED BY.**

Read: gadget 1 lowers its source step leaving junk on the band `As`; the rest of the compiled
program lowers the rest of the source leaving junk `J₂`; the source never touches `As`; therefore
the whole compiled program lowers the whole source, leaving `J₂` after the band.

⚠ `hfresh` IS ABOUT `Cs₂`, THE **REST OF THE SOURCE** — not about gadget 1.  That is the honest
placement: it is the later source steps that must not see the spent ancilla. -/
theorem lowersUpToJunk_useq_mixOnList {dim : Nat} {As : List Nat}
    {Cp₁ Cp₂ Cs₁ Cs₂ : BaseCom dim} {J₂ : DensityMat dim → DensityMat dim}
    (h₁ : LowersUpToJunk Cp₁ Cs₁ (mixOnList dim As)) (h₂ : LowersUpToJunk Cp₂ Cs₂ J₂)
    (hfresh : ∀ A ∈ As, A < dim ∧ ComFresh A Cs₂) :
    LowersUpToJunk (Com.useq Cp₁ Cp₂) (Com.useq Cs₁ Cs₂) (J₂ ∘ mixOnList dim As) :=
  lowersUpToJunk_useq h₁ h₂ (junkCommutesWith_mixOnList Cs₂ As hfresh)

/-! ## §6 ★★★★★★ THE FIRST **PROVED** LEAF — A DISCARDED ANCILLA MEASUREMENT

⚠⚠ §§1–5 ARE A SPINE WITH NOTHING ON IT, AND A SPINE WITH NOTHING ON IT IS INDISTINGUISHABLE FROM
A VACUOUS ONE.  This section hangs a real leaf on it: `LowersUpToJunk Cp Cs J` with a `J` that is
demonstrably not `id`, for a `Cp` that is genuinely a fragment of compiled output.

★ AND IT IS THE **RIGHT** LEAF TO DO FIRST.  Every PPM gadget ends by measuring its ancilla into a
record wire that the source program never reads.  In `BaseCom` that fragment is
`Com.meas A cskip cskip` — both continuations are the identity, because nothing branches on the
outcome — and the source counterpart is `cskip`, because the source has no such wire at all.

⚠ THE JUNK IS `dephaseOn`, NOT `mixOn`.  Measuring wire `A` and discarding the answer is the
`{P₀, P₁}` Kraus channel; `mixOn` is the `{1, X_A}` twirl.  Both are resource-local off `A`, which
is why §3 covers both, but they are different channels and only this one is what a discard leaves. -/

/-- **THE JUNK A DISCARDED MEASUREMENT LEAVES** — dephasing wire `A` in the computational basis. -/
noncomputable def dephaseOn (dim A : Nat) (σ : DensityMat dim) : DensityMat dim :=
  BaseUCom.proj A dim true * σ * (BaseUCom.proj A dim true)ᴴ
    + BaseUCom.proj A dim false * σ * (BaseUCom.proj A dim false)ᴴ

/-- ★★★★★★ **THE LEAF — AND IT IS `rfl`.**  A compiled discard lowers the source's `skip`, leaving
exactly `dephaseOn A`.  ⚠ That it is `rfl` does not make the statement trivial: `dephaseOn` was
DEFINED to be what `c_eval` produces, and the content is everything below — that this `J` is
resource-local, additive, and not the identity. -/
theorem lowersUpToJunk_discarded_meas {dim : Nat} (A : Nat) :
    LowersUpToJunk (Com.meas A Com.cskip Com.cskip) Com.cskip (dephaseOn dim A) :=
  fun _ => rfl

-- ⚠ `conj_comm_step` LIVES IN `QParamPPM/LadderConjugation.lean` — ONE COPY, two consumers.
open FormalRV.QParamPPM.LadderConjugation (conj_comm_step)

/-- ★★★ `dephaseOn A` IS RESOURCE-LOCAL FOR ANYTHING THAT COMMUTES WITH BOTH ITS PROJECTORS. -/
theorem dephaseOn_resourceLocal_of_comm {dim A : Nat} (P : Square dim)
    (h1 : P * BaseUCom.proj A dim true = BaseUCom.proj A dim true * P)
    (h0 : P * BaseUCom.proj A dim false = BaseUCom.proj A dim false * P) :
    ResourceLocal P (dephaseOn dim A) := by
  intro σ
  show P * (_ + _) * Pᴴ = _ + _
  rw [Matrix.mul_add, Matrix.add_mul, conj_comm_step P _ h1 σ, conj_comm_step P _ h0 σ]

/-- ★★ …and additive, which is what §3's `meas` node asks for. -/
theorem dephaseOn_additive {dim A : Nat} : JunkAdditive (dephaseOn dim A) := by
  intro a b
  show _ + _ = (_ + _) + (_ + _)
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  abel

/-- ★★★★★ **FRESHNESS ⟹ NODE-LOCALITY, FOR `dephaseOn`** — §4's bridge, for the junk a discard
actually leaves. -/
theorem junkLocalIn_dephaseOn {dim A : Nat} (hA : A < dim) :
    ∀ C : BaseCom dim, ComFresh A C → JunkLocalIn (dephaseOn dim A) C := by
  intro C
  induction C with
  | cskip => intro _; trivial
  | useq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | embedU u =>
      intro h
      exact dephaseOn_resourceLocal_of_comm _
        (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh A u h _).symm
        (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh A u h _).symm
  | meas n a b iha ihb =>
      intro h
      exact ⟨dephaseOn_resourceLocal_of_comm _
               (proj_comm_pad dim A n true _ hA h.1) (proj_comm_pad dim A n true _ hA h.1),
             dephaseOn_resourceLocal_of_comm _
               (proj_comm_pad dim A n false _ hA h.1) (proj_comm_pad dim A n false _ hA h.1),
             iha h.2.1, ihb h.2.2⟩

/-- ★★★★★★ THE PACKAGED FORM — a discarded measurement's junk is transparent to the source. -/
theorem junkCommutesWith_dephaseOn {dim A : Nat} (hA : A < dim) (C : BaseCom dim)
    (hfresh : ComFresh A C) : JunkCommutesWith (dephaseOn dim A) C :=
  junkCommutesWith_of_junkLocalIn dephaseOn_additive C (junkLocalIn_dephaseOn hA C hfresh)

/-! ### §6b ⚠ ANTI-VACUITY — `dephaseOn` IS NOT THE IDENTITY

Without this the leaf above would be compatible with "the compiler leaves nothing behind", which is
the exact reading `ResourceLocal.lean` exists to forbid. -/

/-- `dephaseOn A` ANNIHILATES `X_A`: both `P₀ X P₀` and `P₁ X P₁` vanish, because `X` is purely
off-diagonal. -/
theorem dephaseOn_kills_padX {dim A : Nat} :
    dephaseOn dim A (pad_u dim A σx) = 0 := by
  have hH : ∀ bb : Bool, (BaseUCom.proj A dim bb)ᴴ = BaseUCom.proj A dim bb := by
    intro bb
    show (pad_u dim A (BaseUCom.bool_to_matrix bb))ᴴ = _
    rw [pad_u_conjTranspose]
    congr 1
    cases bb <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix, proj0, proj1, Matrix.conjTranspose_apply])
  have hkill : ∀ bb : Bool,
      BaseUCom.proj A dim bb * pad_u dim A σx * (BaseUCom.proj A dim bb)ᴴ = 0 := by
    intro bb
    rw [hH bb]
    show pad_u dim A (BaseUCom.bool_to_matrix bb) * pad_u dim A σx
          * pad_u dim A (BaseUCom.bool_to_matrix bb) = 0
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u,
        show BaseUCom.bool_to_matrix bb * σx * BaseUCom.bool_to_matrix bb = 0 by
          cases bb <;> (ext i j; fin_cases i <;> fin_cases j <;>
            simp [BaseUCom.bool_to_matrix, proj0, proj1, σx, Matrix.mul_apply, Fin.sum_univ_two]),
        pad_u_zero]
  show BaseUCom.proj A dim true * _ * _ + BaseUCom.proj A dim false * _ * _ = 0
  rw [hkill true, hkill false, add_zero]

/-- ★★★★ **AND `X_A` IS NOT ZERO**, so `dephaseOn A` is genuinely not `id`.  ⚠ `A < dim` is
load-bearing: at `A ≥ dim` the padding IS zero and `dephaseOn` collapses to the zero map — the
`WriterArmVacuity` phenomenon again, one layer down. -/
theorem padX_ne_zero {dim A : Nat} (hA : A < dim) : pad_u dim A σx ≠ 0 := by
  intro h
  have hone : pad_u dim A σx * pad_u dim A σx = (1 : Square dim) := by
    rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hA]
  rw [h, Matrix.mul_zero] at hone
  have hzero : ((0 : Square dim)) ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩ = 0 := rfl
  rw [hone] at hzero
  simp [Matrix.one_apply_eq] at hzero

/-- ★★★★★ **THE ANTI-VACUITY, STATED.**  The junk a discarded measurement leaves is not the
identity channel, so §6's leaf is a claim about a compiler that really does leave something
behind. -/
theorem dephaseOn_ne_id {dim A : Nat} (hA : A < dim) :
    dephaseOn dim A ≠ (fun σ => σ) := by
  intro h
  refine padX_ne_zero hA ?_
  have hx := congrFun h (pad_u dim A σx)
  rw [dephaseOn_kills_padX] at hx
  exact hx.symm

/-! ### §6c ⚠⚠⚠⚠ THE `∀ w` FORM OF `hJ` IS **UNSATISFIABLE** FOR A NON-TRIVIAL `J`

`ppmSpecSat_of_resourceLocal` used to ask for `ResourceLocal (Writer.proj … w) (J dim)` at **every**
writer `w`, while its proof uses it at exactly one — the block's own.  That is not merely
over-general.  A writer naming the JUNK wire demands that `J` commute with a projector ON the wire
`J` exists to forget, and §6c refutes that for `mixOn`.

⚠ SO THE INTERFACE WAS VACUOUS FOR PRECISELY THE CASES IT WAS BUILT FOR: only `J = id` could meet
it, and `J = id` is the "the compiler changes nothing" reading `ResourceLocal.lean` §2 exists to
forbid.  ★ `hJ` is now taken at the block's own writer; this theorem is why, and it is a theorem
rather than a comment because a comment cannot go red if someone widens the quantifier again. -/

/-- ★ `(1 : Square dim) ≠ 0` — the register is non-empty, so the identity has a `1` on it. -/
theorem one_ne_zero_sq {dim : Nat} : (1 : Square dim) ≠ 0 := by
  intro h
  have hzero : ((0 : Square dim)) ⟨0, Nat.two_pow_pos dim⟩ ⟨0, Nat.two_pow_pos dim⟩ = 0 := rfl
  rw [← h] at hzero
  simp [Matrix.one_apply_eq] at hzero

/-- ★ `X_A` conjugates `|0⟩⟨0|` at `A` into `|1⟩⟨1|`. -/
theorem padX_conj_proj0 {dim A : Nat} :
    pad_u dim A σx * BaseUCom.proj A dim false * pad_u dim A σx = BaseUCom.proj A dim true := by
  show pad_u dim A σx * pad_u dim A proj0 * pad_u dim A σx = pad_u dim A proj1
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [σx, proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two]

/-- ★ …and the two projectors are complete. -/
theorem proj_false_add_true {dim A : Nat} (hA : A < dim) :
    BaseUCom.proj A dim false + BaseUCom.proj A dim true = (1 : Square dim) := by
  show pad_u dim A proj0 + pad_u dim A proj1 = _
  rw [← pad_u_add, proj0_add_proj1_eq_id, pad_u_id hA]

/-- ★★ A padded `|1⟩` projector is not zero.  ⚠ Without it §6c is a degenerate equality, not a
refutation. -/
theorem projTrue_ne_zero {dim A : Nat} (hA : A < dim) : BaseUCom.proj A dim true ≠ 0 := by
  intro h
  have hsum := proj_false_add_true (A := A) hA
  rw [h, add_zero] at hsum
  have hconj := padX_conj_proj0 (dim := dim) (A := A)
  rw [hsum, Matrix.mul_one, h, pad_u_mul_pad_u, σx_mul_σx, pad_u_id hA] at hconj
  exact one_ne_zero_sq hconj

/-- ★★ `mixOn A` sends `|0⟩⟨0|` at `A` to half the identity — it really does forget the wire. -/
theorem mixOn_proj0 {dim A : Nat} (hA : A < dim) :
    mixOn dim A (BaseUCom.proj A dim false) = (1 / 2 : ℂ) • (1 : Square dim) := by
  show (1 / 2 : ℂ) • (_ + _) = _
  congr 1
  rw [padX_conj_proj0, proj_false_add_true hA]

/-- ★★★★★ **THE REFUTATION.**  `mixOn A` is resource-local for every band OFF `A`
(`mixOn_resourceLocal`) and **not** for the projector AT `A`. -/
theorem mixOn_not_resourceLocal_at_its_own_wire {dim A : Nat} (hA : A < dim) :
    ¬ ResourceLocal (BaseUCom.proj A dim true) (mixOn dim A) := by
  intro h
  have hx := h (BaseUCom.proj A dim false)
  have hH : (BaseUCom.proj A dim true)ᴴ = BaseUCom.proj A dim true := by
    show (pad_u dim A proj1)ᴴ = _
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
  have hP10 : BaseUCom.proj A dim true * BaseUCom.proj A dim false = 0 := by
    show pad_u dim A proj1 * pad_u dim A proj0 = 0
    rw [pad_u_mul_pad_u,
        show proj1 * proj0 = (0 : Matrix (Fin 2) (Fin 2) ℂ) by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [proj0, proj1, Matrix.mul_apply, Fin.sum_univ_two],
        pad_u_zero]
  have hP11 : BaseUCom.proj A dim true * BaseUCom.proj A dim true = BaseUCom.proj A dim true := by
    show pad_u dim A proj1 * pad_u dim A proj1 = _
    rw [pad_u_mul_pad_u,
        show proj1 * proj1 = proj1 by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [proj1, Matrix.mul_apply, Fin.sum_univ_two]]
    rfl
  have hzero : mixOn dim A (0 : Square dim) = 0 := by
    show (1 / 2 : ℂ) • ((0 : Square dim) + _ * (0 : Square dim) * _) = 0
    simp
  rw [hH, mixOn_proj0 hA, hP10, Matrix.zero_mul, hzero, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hP11] at hx
  exact projTrue_ne_zero hA (by simpa using hx)

/-! ## §7 ★★★★★★ THE JUNK HALF OF **EVERY** GADGET, DISCHARGED ONCE

⚠⚠ §6 proved ONE junk channel by hand (`dephaseOn`, for the discard).  Doing that per fragment —
the `|Y+⟩` preparation, the parity ladder, the ancilla measurement, the record write — is the shape
that made the deleted density lane four thousand lines.  **It is unnecessary, and the reason is a
symmetry nobody had spotted.**

★★★★★ `ResourceLocal P (c_eval Cp)` AND `JunkCommutesWith (conjBy P) Cp` ARE THE SAME STATEMENT:

    ResourceLocal P (c_eval Cp)      :  ∀ σ, P * (c_eval Cp σ) * Pᴴ = c_eval Cp (P * σ * Pᴴ)
    JunkCommutesWith (conjBy P) Cp   :  ∀ ρ, c_eval Cp (P * ρ * Pᴴ) = P * (c_eval Cp ρ) * Pᴴ

— one is the other read right-to-left.  So §3's induction, which was built to push a junk channel
through a SOURCE command, equally proves that a COMPILED command *is* a junk channel.

⇒ **A COMPILED FRAGMENT SUPPORTED OFF THE DATA BAND NEEDS NO CHANNEL COMPUTATION AT ALL.**  Its
`hLower` is `rfl` (its source counterpart is `cskip` — the source has no such wire), and its `hJ`
follows from a wire count.  What is left of the rotation leaf is only the part that genuinely
TOUCHES the data: the `Z_Q` factor of the joint measurement and the two `when m[k]: frame Z q`
corrections. -/

/-- Conjugation by a fixed operator, as a channel. -/
noncomputable def conjBy {dim : Nat} (P : Square dim) (σ : DensityMat dim) : DensityMat dim :=
  P * σ * Pᴴ

theorem conjBy_additive {dim : Nat} (P : Square dim) : JunkAdditive (conjBy P) := by
  intro a b
  show P * (a + b) * Pᴴ = P * a * Pᴴ + P * b * Pᴴ
  rw [Matrix.mul_add, Matrix.add_mul]

/-- ★★★★★ **THE SYMMETRY, STATED.**  ⚠ Not `Iff.rfl`: the two read the equation in opposite
directions, which is exactly why one induction serves both jobs. -/
theorem resourceLocal_c_eval_of_junkCommutes {dim : Nat} (P : Square dim) (Cp : BaseCom dim)
    (h : JunkCommutesWith (conjBy P) Cp) : ResourceLocal P (c_eval Cp) :=
  fun σ => (h σ).symm

/-- ★★ Conjugation by `P` is resource-local for anything that commutes with `P`. -/
theorem conjBy_resourceLocal_of_comm {dim : Nat} (P Q : Square dim) (h : Q * P = P * Q) :
    ResourceLocal Q (conjBy P) :=
  fun σ => conj_comm_step Q P h σ

/-- **`P` COMMUTES WITH EVERY OPERATOR `C` ACTS BY.**  ⚠ Both projectors at a `meas` node, as
everywhere in this file: `c_eval` weights the two branches separately. -/
def ComCommutesOp {dim : Nat} (P : Square dim) : BaseCom dim → Prop
  | Com.cskip => True
  | Com.useq a b => ComCommutesOp P a ∧ ComCommutesOp P b
  | Com.embedU u => uc_eval u * P = P * uc_eval u
  | Com.meas n a b =>
      BaseUCom.proj n dim true * P = P * BaseUCom.proj n dim true
        ∧ BaseUCom.proj n dim false * P = P * BaseUCom.proj n dim false
        ∧ ComCommutesOp P a ∧ ComCommutesOp P b

theorem junkLocalIn_conjBy {dim : Nat} (P : Square dim) :
    ∀ C : BaseCom dim, ComCommutesOp P C → JunkLocalIn (conjBy P) C := by
  intro C
  induction C with
  | cskip => intro _; trivial
  | useq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | embedU u => intro h; exact conjBy_resourceLocal_of_comm P _ h
  | meas n a b iha ihb =>
      intro h
      exact ⟨conjBy_resourceLocal_of_comm P _ h.1, conjBy_resourceLocal_of_comm P _ h.2.1,
             iha h.2.2.1, ihb h.2.2.2⟩

/-- ★★★★★★ **A COMPILED FRAGMENT IS ITS OWN JUNK CHANNEL.**  No per-gadget channel computation:
if `P` commutes with everything the fragment does, `P` cannot see it. -/
theorem resourceLocal_c_eval {dim : Nat} (P : Square dim) (Cp : BaseCom dim)
    (h : ComCommutesOp P Cp) : ResourceLocal P (c_eval Cp) :=
  resourceLocal_c_eval_of_junkCommutes P Cp
    (junkCommutesWith_of_junkLocalIn (conjBy_additive P) Cp (junkLocalIn_conjBy P Cp h))

/-- ★★★★★★ **AND IT LOWERS `cskip`** — the source has no such wire, so there is nothing for it to
implement.  ⚠ `rfl`, and the content is `resourceLocal_c_eval` beside it: without that this says
only "define `J` to be the thing you got", which is true of any channel and proves nothing. -/
theorem lowersUpToJunk_junk_fragment {dim : Nat} (Cp : BaseCom dim) :
    LowersUpToJunk Cp Com.cskip (c_eval Cp) := fun _ => rfl

/-! ### §7b ★★★★★ AND `ComCommutesOp` IS A WIRE COUNT, FOR A WHOLE BAND -/

/-- ★ Commuting with each factor gives commuting with the product — so a BAND projector, which is a
product of one-wire projectors, costs no more than its factors do. -/
theorem comCommutesOp_mul {dim : Nat} (P₁ P₂ : Square dim) :
    ∀ C : BaseCom dim, ComCommutesOp P₁ C → ComCommutesOp P₂ C → ComCommutesOp (P₁ * P₂) C := by
  intro C
  induction C with
  | cskip => intro _ _; trivial
  | useq a b iha ihb => intro h₁ h₂; exact ⟨iha h₁.1 h₂.1, ihb h₁.2 h₂.2⟩
  | embedU u =>
      intro h₁ h₂
      show uc_eval u * (P₁ * P₂) = (P₁ * P₂) * uc_eval u
      rw [← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂, ← Matrix.mul_assoc]
  | meas n a b iha ihb =>
      intro h₁ h₂
      refine ⟨?_, ?_, iha h₁.2.2.1 h₂.2.2.1, ihb h₁.2.2.2 h₂.2.2.2⟩
      · show BaseUCom.proj n dim true * (P₁ * P₂) = (P₁ * P₂) * BaseUCom.proj n dim true
        rw [← Matrix.mul_assoc, h₁.1, Matrix.mul_assoc, h₂.1, ← Matrix.mul_assoc]
      · show BaseUCom.proj n dim false * (P₁ * P₂) = (P₁ * P₂) * BaseUCom.proj n dim false
        rw [← Matrix.mul_assoc, h₁.2.1, Matrix.mul_assoc, h₂.2.1, ← Matrix.mul_assoc]

/-- ★★★★★ **FRESHNESS ⟹ COMMUTATION WITH A ONE-WIRE OPERATOR.**  The same two facts §4 and §6 use
(`pad_u_comm_uc_eval_of_fresh` and `proj_comm_pad`), read the other way round. -/
theorem comCommutesOp_pad_of_fresh {dim B : Nat} (M : Matrix (Fin 2) (Fin 2) ℂ) (hB : B < dim) :
    ∀ C : BaseCom dim, ComFresh B C → ComCommutesOp (pad_u dim B M) C := by
  intro C
  induction C with
  | cskip => intro _; trivial
  | useq a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | embedU u =>
      intro h
      exact (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh B u h M).symm
  | meas n a b iha ihb =>
      intro h
      exact ⟨proj_comm_pad dim B n true M hB h.1, proj_comm_pad dim B n false M hB h.1,
             iha h.2.1, ihb h.2.2⟩

/-- ★★★★★★ **THE PACKAGED RESULT — the junk half of a gadget, from a wire count.**

Read: a compiled fragment that avoids wire `B` is a junk channel that a one-wire operator at `B`
cannot see.  Iterate with `comCommutesOp_mul` for a whole data band.

⚠ THIS IS WHAT REPLACES A PER-FRAGMENT CHANNEL COMPUTATION.  The `|Y+⟩` preparation, the parity
ladder, the ancilla measurement and the record write are all supported on ancilla and record wires;
none of them needs its channel identified for the obligation to go through. -/
theorem resourceLocal_c_eval_of_fresh {dim B : Nat} (M : Matrix (Fin 2) (Fin 2) ℂ) (hB : B < dim)
    (Cp : BaseCom dim) (h : ComFresh B Cp) : ResourceLocal (pad_u dim B M) (c_eval Cp) :=
  resourceLocal_c_eval _ Cp (comCommutesOp_pad_of_fresh M hB Cp h)

/-! ## §8 ★★★★★★ `hJ` ITSELF — AT THE OBLIGATION'S OWN PROJECTOR, FROM A WIRE COUNT

§7 discharges `ResourceLocal P (c_eval Cp)` for a `P` that commutes with the fragment.  The
obligation's `P` is not arbitrary: `ppmSpecSat_of_resourceLocal`'s `hJ` asks for it at
`Writer.proj de F c dim w`, and **every writer atom's projector IS a `padBand`** — a fold of
one-wire `pad_u`s — with `.tensor` denoting `*` (`writer_ketConst_is_padBand` and its three
siblings, all `rfl`, in `QParamMeaning.lean` §1d).

⇒ `comCommutesOp_mul` and `comCommutesOp_pad_of_fresh` between them cover the whole construction,
and `hJ` for a junk fragment becomes: **every wire the `ensures` names is inside the register and
untouched by the fragment.**  No channel is computed and no band is decomposed.

⚠ THIS IS THE SECOND OF THE THREE UNKNOWNS IN `dj_ppmSpecSat_of_junk` (`J`, `hLower`, `hJ`).
`J` and `hJ` are now both mechanical for junk fragments; `hLower` for the DATA-TOUCHING part of a
rotation gadget is what remains. -/

theorem comCommutesOp_one {dim : Nat} : ∀ C : BaseCom dim, ComCommutesOp (1 : Square dim) C := by
  intro C
  induction C with
  | cskip => trivial
  | useq a b iha ihb => exact ⟨iha, ihb⟩
  | embedU u => show uc_eval u * 1 = 1 * uc_eval u; rw [Matrix.mul_one, Matrix.one_mul]
  | meas n a b iha ihb =>
      refine ⟨?_, ?_, iha, ihb⟩ <;>
        · show _ * (1 : Square dim) = 1 * _
          rw [Matrix.mul_one, Matrix.one_mul]

/-- ★★★ THE FOLD.  ⚠ Stated over an arbitrary seed `P`, because `padBand`'s `foldl` starts at `1`
and the induction has to carry the accumulator. -/
theorem comCommutesOp_foldl_pad {dim : Nat} (C : BaseCom dim)
    (g : Nat × Nat → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.1 < dim ∧ ComFresh p.1 C) →
      ∀ P : Square dim, ComCommutesOp P C →
        ComCommutesOp (l.foldl (fun P p => P * pad_u dim p.1 (g p)) P) C := by
  intro l
  induction l with
  | nil => intro _ P hP; exact hP
  | cons a as ih =>
      intro hl P hP
      refine ih (fun p hp => hl p (by simp [hp])) _ ?_
      exact comCommutesOp_mul P _ C hP
        (comCommutesOp_pad_of_fresh (g a) (hl a (by simp)).1 C
          (hl a (by simp)).2)

/-- ★★★★ A WHOLE BAND PROJECTOR, FROM A WIRE COUNT. -/
theorem comCommutesOp_padBand_of_fresh {dim : Nat} (ws : List Nat)
    (M : Nat → Matrix (Fin 2) (Fin 2) ℂ) (C : BaseCom dim)
    (h : ∀ w ∈ ws, w < dim ∧ ComFresh w C) :
    ComCommutesOp (padBand dim ws M) C := by
  refine comCommutesOp_foldl_pad C (fun p => M p.2) ws.zipIdx ?_ 1 (comCommutesOp_one C)
  intro p hp
  exact h p.1 (List.fst_mem_of_mem_zipIdx hp)

/-- **THE `ensures` NAMES NO WIRE THE FRAGMENT TOUCHES.**  ⚠ Stated over the WRITER rather than
over a flat wire list, because that is the shape `Writer.proj` recurses on and a flat list would
need the band evaluation duplicated. -/
def WriterAvoids {dim : Nat} (de : DefEnv) (F : Nat) (c : Ctx) (C : BaseCom dim) : Writer → Prop
  | .ketE _ b => ∀ w ∈ b.wires de F c, w < dim ∧ ComFresh w C
  | .ketConst _ b => ∀ w ∈ b.wires de F c, w < dim ∧ ComFresh w C
  | .ketPlus b => ∀ w ∈ b.wires de F c, w < dim ∧ ComFresh w C
  | .ketMinus b => ∀ w ∈ b.wires de F c, w < dim ∧ ComFresh w C
  | .tensor l r => WriterAvoids de F c C l ∧ WriterAvoids de F c C r

-- ⚠ THE FOUR ATOM ARMS GO THROUGH §1d's `rfl` PINS RATHER THAN THROUGH DEFEQ.  Unifying
--   `Writer.proj … (.ketE e b)` with `padBand dim ?ws ?M` directly makes the elaborator unfold a
--   `foldl` under a metavariable and it times out at `whnf`; rewriting first makes it syntactic.
theorem comCommutesOp_writerProj {dim : Nat} (de : DefEnv) (F : Nat) (c : Ctx) (C : BaseCom dim) :
    ∀ w : Writer, WriterAvoids de F c C w → ComCommutesOp (Writer.proj de F c dim w) C := by
  intro w
  induction w with
  | ketE e b =>
      intro h
      rw [writer_ketE_is_padBand]
      exact comCommutesOp_padBand_of_fresh (b.wires de F c) _ C h
  | ketConst bit b =>
      intro h
      rw [writer_ketConst_is_padBand]
      exact comCommutesOp_padBand_of_fresh (b.wires de F c) _ C h
  | ketPlus b =>
      intro h
      rw [writer_ketPlus_is_padBand]
      exact comCommutesOp_padBand_of_fresh (b.wires de F c) _ C h
  | ketMinus b =>
      intro h
      rw [writer_ketMinus_is_padBand]
      exact comCommutesOp_padBand_of_fresh (b.wires de F c) _ C h
  | tensor l r ihl ihr =>
      intro h
      exact comCommutesOp_mul _ _ C (ihl h.1) (ihr h.2)

/-- ★★★★★★ **`hJ`, DISCHARGED.**  A compiled fragment on wires the `ensures` never names is a junk
channel the obligation's own band projector cannot see — at every `dim`, `Ctx` and writer.

⚠ IT IS ABOUT `c_eval Cp`, i.e. the fragment's ACTUAL channel, not an abstract `J`.  So a caller
supplies the fragment and a wire count, and gets both `J` and `hJ` — `lowersUpToJunk_junk_fragment`
is the matching `hLower`. -/
theorem resourceLocal_writerProj_c_eval {dim : Nat} (de : DefEnv) (F : Nat) (c : Ctx)
    (w : Writer) (Cp : BaseCom dim) (h : WriterAvoids de F c Cp w) :
    ResourceLocal (Writer.proj de F c dim w) (c_eval Cp) :=
  resourceLocal_c_eval _ Cp (comCommutesOp_writerProj de F c Cp w h)

/-! ## §9 ★★★★★★ ENCAPSULATION — A COMPILED GADGET **IS** A UNITARY GATE

⚠⚠⚠ **THE BRANCH SUM IS COLLAPSED ONCE, PER GADGET, AND NEVER AGAIN.**  `10_DJ.qppm` carries 143
measurements, i.e. `2^143` outcome branches in `c_eval`'s `meas` tree.  Nothing in this development
may ever reason about that number, and nothing does: `EncapsulatesGate` says a compiled gadget's
CHANNEL equals conjugation by one unitary followed by junk, and proving it is a FOUR-branch
computation on one gadget.  Past that point the gadget is a `Com.embedU`, the program is a unitary
circuit, and the proof is the `.prog` proof.

    per gadget   :  4 branches, collapsed by the leaf lemma          ← the only place branches appear
    per program  :  a unitary circuit                                ← §9's fold rule
    per spec     :  whatever `Corpus/DJ/Proof.lean` already proves   ← unchanged

★ THIS IS WHY §2's SEQUENCE RULE AND §§7–8's WIRE COUNTS ARE THE WHOLE INFRASTRUCTURE.  A leaf that
collapses its own branches, plus a rule that composes leaves, is a complete method; enumerating the
composite is not a method at all.

⚠ THE LOOP IS NOT A COROLLARY OF THE SEQUENCE RULE.  `toBaseCom` builds a `for` with `List.foldl`,
so a parametric loop needs `lowersUpToJunk_foldl` below — stated over an arbitrary list and an
arbitrary seed, which is what lets the accumulator carry. -/

/-- **`Cp` IS THE GATE `U`, UP TO JUNK.**  The source side is a `Com.embedU`, i.e. a UNITARY — that
is the whole content of the word "encapsulates". -/
def EncapsulatesGate {dim : Nat} (Cp : BaseCom dim) (U : BaseUCom dim)
    (J : DensityMat dim → DensityMat dim) : Prop :=
  LowersUpToJunk Cp (Com.embedU U) J

/-- ★★★ **TWO ENCAPSULATED GATES ARE ONE ENCAPSULATED GATE.**  `uc_eval` of a `.seq` is the matrix
product, so a chain of gadgets presents as a SINGLE unitary — which is what the `.prog` side is
stated about. -/
theorem c_eval_embedU_seq {dim : Nat} (U₁ U₂ : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.embedU (UCom.seq U₁ U₂)) ρ
      = c_eval (Com.useq (Com.embedU U₁) (Com.embedU U₂)) ρ := by
  show uc_eval (UCom.seq U₁ U₂) * ρ * (uc_eval (UCom.seq U₁ U₂))ᴴ
      = uc_eval U₂ * (uc_eval U₁ * ρ * (uc_eval U₁)ᴴ) * (uc_eval U₂)ᴴ
  show (uc_eval U₂ * uc_eval U₁) * ρ * (uc_eval U₂ * uc_eval U₁)ᴴ = _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- ★★★★★★ **THE SEQUENCE RULE, AT THE GATE LEVEL.**  Two encapsulated gadgets encapsulate the
composed gate.  ⚠ `hcomm` is about `U₂` — the LATER gate — because that is the one that must not
see the earlier gadget's spent ancilla. -/
theorem encapsulatesGate_seq {dim : Nat} {Cp₁ Cp₂ : BaseCom dim} {U₁ U₂ : BaseUCom dim}
    {J₁ J₂ : DensityMat dim → DensityMat dim}
    (h₁ : EncapsulatesGate Cp₁ U₁ J₁) (h₂ : EncapsulatesGate Cp₂ U₂ J₂)
    (hcomm : JunkCommutesWith J₁ (Com.embedU U₂)) :
    EncapsulatesGate (Com.useq Cp₁ Cp₂) (UCom.seq U₁ U₂) (J₂ ∘ J₁) := by
  intro ρ
  rw [c_eval_embedU_seq U₁ U₂ ρ]
  exact lowersUpToJunk_useq h₁ h₂ hcomm ρ

/-! ### §9b ★★★★★ THE LOOP — a `for` is a `List.foldl`, and the junk folds with it -/

/-- The junk accumulated along a list of steps, seeded by the accumulator's own junk. -/
noncomputable def junkFoldL {dim : Nat} (Jf : Nat → DensityMat dim → DensityMat dim) :
    List Nat → (DensityMat dim → DensityMat dim) → (DensityMat dim → DensityMat dim)
  | [], J0 => J0
  | k :: ks, J0 => junkFoldL Jf ks (Jf k ∘ J0)

/-- ★★★★★★ **THE FOLD RULE.**  If every step of a loop lowers its source step up to junk, and every
step's junk is transparent to every source step, then the whole loop lowers the whole source loop.

⚠ STATED OVER AN ARBITRARY SEED `(A, B, J0)`, because `List.foldl` threads an accumulator and an
induction that fixed the seed at `cskip` would not close.  ★ That generality is also what covers
`forRangeDown`, whose list is a `.reverse`.

⚠⚠ THE TRANSPARENCY HYPOTHESIS IS `∀ k ∈ l, ∀ j ∈ l` — step `k`'s junk against step `j`'s SOURCE,
for every pair.  It looks heavy and is nearly free in practice: junk lives on ancilla and record
wires, and the source program does not mention those at all (§4's `ComFresh`). -/
theorem lowersUpToJunk_foldl {dim : Nat} (F S : Nat → BaseCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) :
    ∀ (l : List Nat),
      (∀ k ∈ l, LowersUpToJunk (F k) (S k) (Jf k)) →
      (∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (S j)) →
      ∀ (A B : BaseCom dim) (J0 : DensityMat dim → DensityMat dim),
        LowersUpToJunk A B J0 →
        (∀ j ∈ l, JunkCommutesWith J0 (S j)) →
        LowersUpToJunk (l.foldl (fun acc k => Com.useq acc (F k)) A)
                       (l.foldl (fun acc k => Com.useq acc (S k)) B)
                       (junkFoldL Jf l J0) := by
  intro l
  induction l with
  | nil => intro _ _ A B J0 hA _; exact hA
  | cons k ks ih =>
      intro hleaf htr A B J0 hA hJ0
      refine ih (fun j hj => hleaf j (by simp [hj]))
        (fun a ha b hb => htr a (by simp [ha]) b (by simp [hb]))
        (Com.useq A (F k)) (Com.useq B (S k)) (Jf k ∘ J0)
        (lowersUpToJunk_useq hA (hleaf k (by simp)) (hJ0 k (by simp)))
        (fun j hj => junkCommutesWith_comp (hJ0 j (by simp [hj]))
          (htr k (by simp) j (by simp [hj])))

/-- ★★★★★ …and the same, packaged for a loop whose every step is an ENCAPSULATED GATE.  The source
side comes out a `Com.embedU` fold — a unitary circuit, which is what the `.prog` rail proves
about. -/
theorem encapsulatesGate_foldl {dim : Nat} (F : Nat → BaseCom dim) (G : Nat → BaseUCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (l : List Nat)
    (hleaf : ∀ k ∈ l, EncapsulatesGate (F k) (G k) (Jf k))
    (htr : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (Com.embedU (G j)))
    (A : BaseCom dim) (B : BaseUCom dim) (J0 : DensityMat dim → DensityMat dim)
    (hA : EncapsulatesGate A B J0)
    (hJ0 : ∀ j ∈ l, JunkCommutesWith J0 (Com.embedU (G j))) :
    LowersUpToJunk (l.foldl (fun acc k => Com.useq acc (F k)) A)
                   (l.foldl (fun acc k => Com.useq acc (Com.embedU (G k))) (Com.embedU B))
                   (junkFoldL Jf l J0) :=
  lowersUpToJunk_foldl F (fun k => Com.embedU (G k)) Jf l hleaf htr A (Com.embedU B) J0 hA hJ0

/-! ### §9c ⚠ AND THE TRANSPARENCY IS A WIRE COUNT, AS EVERYWHERE ELSE

★ The fold rule's `∀ k ∈ l, ∀ j ∈ l` hypothesis is discharged by §4/§6/§7's freshness lemmas: the
junk wires are the LOWERING's, and the source gate `G j` is a `.prog` gate that never mentions
them. -/

theorem junkCommutesWith_gate_of_fresh {dim A : Nat} (hA : A < dim) (U : BaseUCom dim)
    (hfresh : BaseUCom.is_fresh A U) :
    JunkCommutesWith (mixOn dim A) (Com.embedU U) :=
  junkCommutesWith_mixOn hA (Com.embedU U) hfresh

theorem junkCommutesWith_gate_of_fresh_dephase {dim A : Nat} (hA : A < dim) (U : BaseUCom dim)
    (hfresh : BaseUCom.is_fresh A U) :
    JunkCommutesWith (dephaseOn dim A) (Com.embedU U) :=
  junkCommutesWith_dephaseOn hA (Com.embedU U) hfresh

/-! ### §9d ★★★★★★ ANTI-VACUITY — AN ENCAPSULATION WITH A **MEASUREMENT INSIDE**

⚠⚠ WITHOUT THIS, `EncapsulatesGate` IS ANOTHER EMPTY INTERFACE.  It is satisfied trivially at
`Cp = Com.embedU U, J = id`, which is "the compiler emitted the gate unchanged" — the reading this
whole file exists to rule out.  The claim that needs a witness is the one the architecture rests
on: **a fragment that MEASURES can still be exactly a unitary gate, plus junk.**

★ THE WITNESS: apply `X` to the data, then measure a fresh ancilla and branch on nothing.  The
measurement is real (`Com.meas`), the junk is real (`dephaseOn_ne_id`), and the fragment is
nevertheless `X_Q` at the interface.  That is the entire method in one theorem. -/

/-- ★ Trailing `cskip` is invisible — the shape `toCircFresh` leaves on every gadget. -/
theorem lowersUpToJunk_useq_cskip_right {dim : Nat} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} (h : LowersUpToJunk Cp Cs J) :
    LowersUpToJunk Cp (Com.useq Cs Com.cskip) J := h

/-- ★★★★★★ **A MEASURING FRAGMENT THAT IS EXACTLY A UNITARY GATE.**

`X` on the data, then a discarded measurement on a fresh ancilla, encapsulates the gate `X_Q` with
junk `dephaseOn A`.  ⚠ The junk is NOT the identity (`dephaseOn_ne_id`), so this is not the trivial
witness; and the fragment genuinely contains a `Com.meas`, so `EncapsulatesGate` is inhabited by
exactly the kind of object the PPM lowering produces. -/
theorem encapsulatesGate_measuring_witness {dim : Nat} (Q A : Nat) :
    EncapsulatesGate (Com.useq (Com.embedU (BaseUCom.X Q)) (Com.meas A Com.cskip Com.cskip))
      (BaseUCom.X Q) (dephaseOn dim A) := by
  intro ρ
  show c_eval (Com.meas A Com.cskip Com.cskip) (c_eval (Com.embedU (BaseUCom.X Q)) ρ)
      = dephaseOn dim A (c_eval (Com.embedU (BaseUCom.X Q)) ρ)
  rfl

/-- ★★★★ **AND IT IS NOT THE TRIVIAL WITNESS** — spelled out, because "there exists an
encapsulation" is worth nothing if every one of them has `J = id`. -/
theorem encapsulatesGate_witness_is_nontrivial {dim A : Nat} (hA : A < dim) :
    dephaseOn dim A ≠ (fun σ => σ) := dephaseOn_ne_id hA

/-! ### §9e ★★★★★★ THE ARCHITECTURE, STATED

Putting §9 together: a program built from encapsulated gadgets lowers a program built from the
corresponding GATES, up to accumulated junk.  ⚠ The right-hand side is a `Com.embedU` fold — a
UNITARY CIRCUIT — so from there the obligation is discharged by whatever the `.prog` rail already
proves, with no branch anywhere. -/

/-- ★★★★★★ **A LOOP OF ENCAPSULATED GADGETS IS A LOOP OF GATES.**  This is the statement that makes
`10_DJ`'s `for 0 ≤ i < n` tractable: one leaf per gadget, then this. -/
theorem loop_of_encapsulated_is_loop_of_gates {dim : Nat} (F : Nat → BaseCom dim)
    (G : Nat → BaseUCom dim) (Jf : Nat → DensityMat dim → DensityMat dim) (l : List Nat)
    (hleaf : ∀ k ∈ l, EncapsulatesGate (F k) (G k) (Jf k))
    (htr : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (Com.embedU (G j))) :
    LowersUpToJunk (l.foldl (fun acc k => Com.useq acc (F k)) Com.cskip)
                   (l.foldl (fun acc k => Com.useq acc (Com.embedU (G k))) Com.cskip)
                   (junkFoldL Jf l id) :=
  lowersUpToJunk_foldl F (fun k => Com.embedU (G k)) Jf l hleaf htr
    Com.cskip Com.cskip id (fun _ => rfl) (fun _ _ => junkCommutesWith_id _)

end FormalRV.QParamSpecPPM.Junk
