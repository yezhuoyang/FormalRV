/-
  FormalRV.Shor.CFS.CoherentSelect — the EXPONENT-REGISTER equality guard and the coherent SELECT fold.

  Builds the first real `|e⟩`-register circuit object over the `controlGate` primitive
  (`CoherentControl.lean`):
    * `matchGuard q b anc body` — fire `body` iff qubit `q` holds bit `b` (0-bits via X-conjugation);
    * `guardOn eBase targetE scratchBase m body` — nest `matchGuard` over the `m` exponent bits, firing
      `body` iff the exponent register `[eBase, eBase+m)` decodes to `targetE`;
    * `selectGate eBase scratchBase m body` — `foldl seq` of `guardOn` over `e ∈ range (2^m)`.
  Headlines (all `#verify_clean`):
    * `guardOn_applyNat` — fires `body` iff `decodeExp eBase m f = targetE` (`targetE < 2^m`);
    * `guardOn_wellTyped`, `guardOn_tcount`;
    * `selectGate_applyNat_eq_branch` — on ANY basis input whose exponent register decodes to `e < 2^m`,
      the ONE folded gate acts exactly as `body e` (the anti-vacuity collapse).
  Reuses `controlGate`/`controlGate_applyNat`/`controlGate_wellTyped`/`controlGate_tcount`,
  `applyNat_update_avoids`/`applyNat_avoids`/`Avoids`, and core `update`/`update_comm`.  No new arithmetic.
-/
import FormalRV.Shor.CFS.CoherentControl

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo

/-! ## §1. `Avoids` for the control-lowering constructs. -/

theorem controlGate_avoids (flag anc q : Nat) (hqf : q ≠ flag) (hqa : q ≠ anc) :
    ∀ (g : Gate), Avoids q g → Avoids q (controlGate flag anc g)
  | Gate.I, _ => trivial
  | Gate.X _, h => ⟨hqf, h⟩
  | Gate.CX _ _, h => ⟨hqf, h.1, h.2⟩
  | Gate.CCX _ _ _, h => ⟨⟨⟨hqf, h.1, hqa⟩, ⟨hqa, h.2.1, h.2.2⟩⟩, ⟨hqf, h.1, hqa⟩⟩
  | Gate.seq g₁ g₂, h =>
      ⟨controlGate_avoids flag anc q hqf hqa g₁ h.1, controlGate_avoids flag anc q hqf hqa g₂ h.2⟩

/-! ## §2. Per-bit `matchGuard`. -/

/-- Fire `body` iff qubit `qbit` holds bit `b` (0-bits handled by X-conjugation, `anc` is the shared
    scratch for `controlGate`'s C3X lowering). -/
def matchGuard (qbit : Nat) (b : Bool) (anc : Nat) (body : Gate) : Gate :=
  if b then controlGate qbit anc body
  else Gate.seq (Gate.seq (Gate.X qbit) (controlGate qbit anc body)) (Gate.X qbit)

theorem matchGuard_avoids (qbit : Nat) (b : Bool) (anc q : Nat) (body : Gate)
    (hqq : q ≠ qbit) (hqa : q ≠ anc) (h : Avoids q body) :
    Avoids q (matchGuard qbit b anc body) := by
  cases b
  · simp only [matchGuard, Bool.false_eq_true, if_false]
    exact ⟨⟨hqq, controlGate_avoids qbit anc q hqq hqa body h⟩, hqq⟩
  · simp only [matchGuard, if_true]
    exact controlGate_avoids qbit anc q hqq hqa body h

theorem matchGuard_wellTyped (qbit : Nat) (b : Bool) (anc : Nat) (body : Gate) (dim : Nat)
    (hqbit : qbit < dim) (hanc : anc < dim) (hwt : Gate.WellTyped dim body)
    (hqbody : Avoids qbit body) (hancbody : Avoids anc body) (hancq : anc ≠ qbit) :
    Gate.WellTyped dim (matchGuard qbit b anc body) := by
  cases b
  · simp only [matchGuard, Bool.false_eq_true, if_false]
    exact ⟨⟨hqbit, controlGate_wellTyped dim qbit anc hqbit hanc body hwt hqbody hancbody hancq⟩, hqbit⟩
  · simp only [matchGuard, if_true]
    exact controlGate_wellTyped dim qbit anc hqbit hanc body hwt hqbody hancbody hancq

theorem matchGuard_tcount (qbit : Nat) (b : Bool) (anc : Nat) (body : Gate) :
    Gate.tcount (matchGuard qbit b anc body) = controlTcount body := by
  cases b
  · simp [matchGuard, Gate.tcount, controlGate_tcount]
  · simp [matchGuard, controlGate_tcount]

/-- **★ PER-BIT GUARD SEMANTICS ★.**  `matchGuard qbit b anc body` fires `body` iff qubit `qbit` holds
    bit `b`, else identity (well-typed `body` disjoint from `qbit`/`anc`, `anc` clean). -/
theorem matchGuard_spec (qbit : Nat) (b : Bool) (anc : Nat) (body : Gate) (dim : Nat)
    (hwt : Gate.WellTyped dim body) (hqbody : Avoids qbit body) (hancbody : Avoids anc body)
    (hancq : anc ≠ qbit) (f : Nat → Bool) (hanc : f anc = false) :
    Gate.applyNat (matchGuard qbit b anc body) f = if f qbit = b then Gate.applyNat body f else f := by
  -- the controlled step on a `qbit`-updated input, evaluated by the flag value `w`.
  have hbodyq : Gate.applyNat body f qbit = f qbit := applyNat_avoids qbit body f hqbody
  have key : ∀ w : Bool, Gate.applyNat (controlGate qbit anc body) (update f qbit w)
      = if w then update (Gate.applyNat body f) qbit w else update f qbit w := by
    intro w
    have hancw : (update f qbit w) anc = false := by rw [update_neq f qbit anc w hancq]; exact hanc
    rw [controlGate_applyNat dim qbit anc body hwt hqbody hancbody hancq (update f qbit w) hancw,
      update_eq, applyNat_update_avoids qbit body f w hqbody]
  cases b
  · -- b = false : X qbit ; controlGate qbit anc body ; X qbit
    simp only [matchGuard, Bool.false_eq_true, if_false]
    show Gate.applyNat (Gate.X qbit)
          (Gate.applyNat (controlGate qbit anc body) (Gate.applyNat (Gate.X qbit) f))
        = if f qbit = false then Gate.applyNat body f else f
    rw [show Gate.applyNat (Gate.X qbit) f = update f qbit (!f qbit) from rfl, key (!f qbit)]
    cases hfq : f qbit
    · -- f qbit = false : `!f qbit = true`, the guard fires (both `ite`s reduce definitionally)
      show Gate.applyNat (Gate.X qbit) (update (Gate.applyNat body f) qbit true) = Gate.applyNat body f
      rw [show Gate.applyNat (Gate.X qbit) (update (Gate.applyNat body f) qbit true)
            = update (update (Gate.applyNat body f) qbit true) qbit
                (!((update (Gate.applyNat body f) qbit true) qbit)) from rfl,
          update_eq, Bool.not_true, update_idem]
      have hbf : Gate.applyNat body f qbit = false := by rw [hbodyq, hfq]
      rw [← hbf, update_self]
    · -- f qbit = true : `!f qbit = false`, the guard idles (both `ite`s reduce definitionally)
      show Gate.applyNat (Gate.X qbit) (update f qbit false) = f
      rw [show Gate.applyNat (Gate.X qbit) (update f qbit false)
            = update (update f qbit false) qbit (!((update f qbit false) qbit)) from rfl,
          update_eq, Bool.not_false, update_idem, ← hfq, update_self]
  · -- b = true : the control fires exactly on `f qbit` (already the `f qbit = true` guard)
    simp only [matchGuard, if_true]
    rw [controlGate_applyNat dim qbit anc body hwt hqbody hancbody hancq f hanc]

/-! ## §3. Multi-bit exponent-register equality guard `guardOn`.

  The exponent register occupies qubits `[eBase, eBase + m)`; bit `k` of the branch value `targetE`
  is `expBit targetE k`.  `guardOn` nests one `matchGuard` per bit (each with its OWN scratch
  ancilla `scratch + k`, so the nested controls never share a lowering ancilla), firing `body` iff
  every register bit matches the corresponding bit of `targetE`.  Each nesting level wraps the whole
  inner circuit in one more control — so `body`'s `CCX`s are controlled `m` times, an honestly
  EXPONENTIAL-in-`m` per-branch T-count (`guardTcount`), the antithesis of an efficient decoder. -/

/-- Bit `k` of `e` (self-contained; `e / 2^k` is odd). -/
def expBit (e k : Nat) : Bool := decide (e / 2 ^ k % 2 = 1)

/-- Value held by the `m`-bit exponent register based at `eBase` (little-endian). -/
def decodeExp (eBase : Nat) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | (m + 1), f => decodeExp eBase m f + (if f (eBase + m) then 2 ^ m else 0)

/-- Bool test that the register `[eBase, eBase+m)` holds exactly the bits of `targetE`. -/
def matchesExpB (eBase targetE : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | (k + 1) => matchesExpB eBase targetE f k && (f (eBase + k) == expBit targetE k)

/-- Guard `body` on the `m`-bit exponent register equalling `targetE`: nest `matchGuard` over the
    `m` bits, each with its own scratch ancilla `scratch + k`. -/
def guardOn (eBase targetE scratch : Nat) : Nat → Gate → Gate
  | 0, body => body
  | (k + 1), body =>
      matchGuard (eBase + k) (expBit targetE k) (scratch + k)
        (guardOn eBase targetE scratch k body)

/-- Exact (exponential-in-`m`) T-count of the nested guard. -/
def guardTcount (eBase targetE scratch : Nat) : Nat → Gate → Nat
  | 0, body => Gate.tcount body
  | (k + 1), body => controlTcount (guardOn eBase targetE scratch k body)

theorem guardOn_avoids (eBase targetE scratch q : Nat) (body : Gate) :
    ∀ (m : Nat), Avoids q body → (∀ j, j < m → q ≠ eBase + j) → (∀ j, j < m → q ≠ scratch + j) →
      Avoids q (guardOn eBase targetE scratch m body)
  | 0, hb, _, _ => hb
  | (k + 1), hb, he, hs => by
      simp only [guardOn]
      exact matchGuard_avoids (eBase + k) (expBit targetE k) (scratch + k) q
        (guardOn eBase targetE scratch k body)
        (he k (Nat.lt_succ_self k)) (hs k (Nat.lt_succ_self k))
        (guardOn_avoids eBase targetE scratch q body k hb
          (fun j hj => he j (Nat.lt_succ_of_lt hj)) (fun j hj => hs j (Nat.lt_succ_of_lt hj)))

theorem guardOn_wellTyped (eBase targetE scratch dim : Nat) (body : Gate)
    (hbody_wt : Gate.WellTyped dim body)
    (hbody_e : ∀ k, Avoids (eBase + k) body) (hbody_s : ∀ k, Avoids (scratch + k) body) :
    ∀ (m : Nat), eBase + m ≤ scratch → scratch + m ≤ dim →
      Gate.WellTyped dim (guardOn eBase targetE scratch m body)
  | 0, _, _ => hbody_wt
  | (k + 1), hdisj, hdim => by
      simp only [guardOn]
      refine matchGuard_wellTyped (eBase + k) (expBit targetE k) (scratch + k)
        (guardOn eBase targetE scratch k body) dim (by omega) (by omega) ?_ ?_ ?_ (by omega)
      · exact guardOn_wellTyped eBase targetE scratch dim body hbody_wt hbody_e hbody_s k
          (by omega) (by omega)
      · exact guardOn_avoids eBase targetE scratch (eBase + k) body k (hbody_e k)
          (fun j hj => by omega) (fun j hj => by omega)
      · exact guardOn_avoids eBase targetE scratch (scratch + k) body k (hbody_s k)
          (fun j hj => by omega) (fun j hj => by omega)

theorem guardOn_tcount (eBase targetE scratch : Nat) (body : Gate) :
    ∀ (m : Nat), Gate.tcount (guardOn eBase targetE scratch m body)
      = guardTcount eBase targetE scratch m body
  | 0 => rfl
  | (k + 1) => by
      simp only [guardOn, guardTcount,
        matchGuard_tcount (eBase + k) (expBit targetE k) (scratch + k)
          (guardOn eBase targetE scratch k body)]

/-- The decoded value fits in `m` bits. -/
theorem decodeExp_lt (eBase : Nat) : ∀ (m : Nat) (f : Nat → Bool), decodeExp eBase m f < 2 ^ m
  | 0, f => by simp [decodeExp]
  | (m + 1), f => by
      simp only [decodeExp]
      have hlt := decodeExp_lt eBase m f
      have hif : (if f (eBase + m) then 2 ^ m else 0) ≤ 2 ^ m := by
        by_cases hfm : f (eBase + m) <;> simp [hfm]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
      omega

/-- **★ MULTI-BIT GUARD SEMANTICS (`matchesExpB` form) ★.**  `guardOn` fires `body` iff every
    register bit matches `targetE` (proven by induction over the `m` nested `matchGuard`s). -/
theorem guardOn_applyNat_match (eBase targetE scratch dim : Nat) (body : Gate)
    (hbody_wt : Gate.WellTyped dim body)
    (hbody_e : ∀ k, Avoids (eBase + k) body) (hbody_s : ∀ k, Avoids (scratch + k) body)
    (f : Nat → Bool) :
    ∀ (m : Nat), eBase + m ≤ scratch → scratch + m ≤ dim →
      (∀ k, k < m → f (scratch + k) = false) →
      Gate.applyNat (guardOn eBase targetE scratch m body) f
        = if matchesExpB eBase targetE f m then Gate.applyNat body f else f
  | 0, _, _, _ => by simp only [guardOn, matchesExpB, if_true]
  | (k + 1), hdisj, hdim, hscratch => by
      have hkwt : Gate.WellTyped dim (guardOn eBase targetE scratch k body) :=
        guardOn_wellTyped eBase targetE scratch dim body hbody_wt hbody_e hbody_s k (by omega) (by omega)
      have hqbody : Avoids (eBase + k) (guardOn eBase targetE scratch k body) :=
        guardOn_avoids eBase targetE scratch (eBase + k) body k (hbody_e k)
          (fun j hj => by omega) (fun j hj => by omega)
      have hancbody : Avoids (scratch + k) (guardOn eBase targetE scratch k body) :=
        guardOn_avoids eBase targetE scratch (scratch + k) body k (hbody_s k)
          (fun j hj => by omega) (fun j hj => by omega)
      have hIH := guardOn_applyNat_match eBase targetE scratch dim body hbody_wt hbody_e hbody_s f k
        (by omega) (by omega) (fun j hj => hscratch j (by omega))
      simp only [guardOn, matchesExpB]
      rw [matchGuard_spec (eBase + k) (expBit targetE k) (scratch + k)
            (guardOn eBase targetE scratch k body) dim hkwt hqbody hancbody (by omega) f
            (hscratch k (Nat.lt_succ_self k)), hIH]
      by_cases hb : f (eBase + k) = expBit targetE k
      · rw [if_pos hb]; simp only [hb, beq_self_eq_true, Bool.and_true]
      · rw [if_neg hb]
        have hbf : (f (eBase + k) == expBit targetE k) = false := by
          rw [beq_eq_false_iff_ne]; exact hb
        simp only [hbf, Bool.and_false, Bool.false_eq_true, if_false]

/-! ## §4. Bridge `matchesExpB ↔ decodeExp`, then the `decodeExp`-form guard semantics. -/

/-- Split the top bit off a `2^(k+1)` residue (self-contained via `Nat.mod_mul`). -/
theorem expBit_mod_two_pow_succ (e k : Nat) :
    e % 2 ^ (k + 1) = e % 2 ^ k + (if expBit e k then 2 ^ k else 0) := by
  have h := Nat.mod_mul (a := 2 ^ k) (b := 2) (x := e)
  rw [show 2 ^ k * 2 = 2 ^ (k + 1) from (pow_succ 2 k).symm] at h
  rw [h, expBit]
  obtain h0 | h1 : e / 2 ^ k % 2 = 0 ∨ e / 2 ^ k % 2 = 1 := by omega
  · rw [h0]; simp
  · rw [h1]; simp

/-- The Bool bit-match test equals the register value decoding to `targetE mod 2^m` (binary
    representation uniqueness, by induction on `m`). -/
theorem matchesExpB_iff_decode (eBase : Nat) (f : Nat → Bool) :
    ∀ (m e : Nat), (matchesExpB eBase e f m = true) ↔ (decodeExp eBase m f = e % 2 ^ m)
  | 0, e => by simp [matchesExpB, decodeExp, Nat.mod_one]
  | (k + 1), e => by
      have hD := decodeExp_lt eBase k f
      have hE : e % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hIH := matchesExpB_iff_decode eBase f k e
      rw [matchesExpB, decodeExp, expBit_mod_two_pow_succ e k, Bool.and_eq_true, beq_iff_eq, hIH]
      cases hbf : f (eBase + k) <;> cases hbt : expBit e k <;> simp <;> omega

/-- **★ EXPONENT-REGISTER GUARD SEMANTICS ★.**  `guardOn eBase targetE scratch m body` applies
    `body` iff the register `[eBase, eBase+m)` decodes to `targetE mod 2^m`, else the identity —
    the first-class `|e⟩`-register equality guard.  (`body` disjoint from the register and scratch,
    scratch below `dim` and clean.) -/
theorem guardOn_applyNat (eBase targetE scratch dim : Nat) (body : Gate)
    (hbody_wt : Gate.WellTyped dim body)
    (hbody_e : ∀ k, Avoids (eBase + k) body) (hbody_s : ∀ k, Avoids (scratch + k) body)
    (f : Nat → Bool) (m : Nat)
    (hdisj : eBase + m ≤ scratch) (hdim : scratch + m ≤ dim)
    (hscratch : ∀ k, k < m → f (scratch + k) = false) :
    Gate.applyNat (guardOn eBase targetE scratch m body) f
      = if decodeExp eBase m f = targetE % 2 ^ m then Gate.applyNat body f else f := by
  rw [guardOn_applyNat_match eBase targetE scratch dim body hbody_wt hbody_e hbody_s f m
        hdisj hdim hscratch]
  by_cases h : decodeExp eBase m f = targetE % 2 ^ m
  · rw [if_pos ((matchesExpB_iff_decode eBase f m targetE).mpr h), if_pos h]
  · rw [if_neg (fun hm => h ((matchesExpB_iff_decode eBase f m targetE).mp hm)), if_neg h]

/-! ## §5. The coherent SELECT fold and its collapse.

  `selectGate` folds one `guardOn` per exponent value `e ∈ [0, 2^m)`.  On a basis input whose
  exponent register decodes to `e₀ < 2^m`, every branch but the `e₀` one is the identity, so the
  whole fold acts as `body e₀` — the multiplexer collapses to the single selected branch.  (Cost
  is `2^m` branches, each with the exponential-in-`m` `guardTcount`: brute-force, NOT efficient.) -/

/-- Push `applyNat` through a left `seq`-fold (index-parameterised gate family `h`). -/
theorem applyNat_foldl_seq (h : Nat → Gate) :
    ∀ (L : List Nat) (init : Gate) (f : Nat → Bool),
      Gate.applyNat (L.foldl (fun acc e => Gate.seq acc (h e)) init) f
        = L.foldl (fun st e => Gate.applyNat (h e) st) (Gate.applyNat init f)
  | [], _, _ => rfl
  | (e :: L), init, f => by
      simp only [List.foldl_cons]
      exact applyNat_foldl_seq h L (Gate.seq init (h e)) f

/-- The decoded value depends only on the register qubits. -/
theorem decodeExp_congr (eBase : Nat) (f g : Nat → Bool) :
    ∀ (m : Nat), (∀ k, k < m → f (eBase + k) = g (eBase + k)) →
      decodeExp eBase m f = decodeExp eBase m g
  | 0, _ => rfl
  | (m + 1), h => by
      simp only [decodeExp]
      rw [decodeExp_congr eBase f g m (fun k hk => h k (by omega)), h m (Nat.lt_succ_self m)]

/-- The coherent-select modexp multiplexer: one guarded branch per exponent value. -/
def selectGate (eBase scratch m : Nat) (body : Nat → Gate) : Gate :=
  (List.range (2 ^ m)).foldl (fun acc e => Gate.seq acc (guardOn eBase e scratch m (body e))) Gate.I

/-- Folding the guarded branches over a duplicate-free list collapses to the single branch whose
    index equals the register's decoded value `e₀` (all other branches idle; `body` preserves the
    register value and scratch cleanliness, sustaining the invariant across the fold). -/
theorem foldl_step_collapse (eBase scratch m dim : Nat) (body : Nat → Gate)
    (hbody_wt : ∀ e, Gate.WellTyped dim (body e))
    (hbody_e : ∀ e k, Avoids (eBase + k) (body e)) (hbody_s : ∀ e k, Avoids (scratch + k) (body e))
    (hdisj : eBase + m ≤ scratch) (hdim : scratch + m ≤ dim) (e₀ : Nat) (he₀ : e₀ < 2 ^ m) :
    ∀ (L : List Nat) (st : Nat → Bool),
      decodeExp eBase m st = e₀ → (∀ k, k < m → st (scratch + k) = false) →
      (∀ e ∈ L, e < 2 ^ m) → L.Nodup →
      L.foldl (fun s e => Gate.applyNat (guardOn eBase e scratch m (body e)) s) st
        = if e₀ ∈ L then Gate.applyNat (body e₀) st else st
  | [], st, _, _, _, _ => by simp
  | (e :: L'), st, hdec, hsc, hmem, hnodup => by
      rw [List.foldl_cons]
      have hstep : Gate.applyNat (guardOn eBase e scratch m (body e)) st
          = if decodeExp eBase m st = e % 2 ^ m then Gate.applyNat (body e) st else st :=
        guardOn_applyNat eBase e scratch dim (body e) (hbody_wt e) (fun k => hbody_e e k)
          (fun k => hbody_s e k) st m hdisj hdim hsc
      have hemem : e < 2 ^ m := hmem e List.mem_cons_self
      rw [Nat.mod_eq_of_lt hemem, hdec] at hstep
      have hnodup' := List.nodup_cons.mp hnodup
      have hmemL' : ∀ x ∈ L', x < 2 ^ m := fun x hx => hmem x (List.mem_cons_of_mem e hx)
      by_cases hee : e₀ = e
      · rw [hstep, if_pos hee]
        subst hee
        have hdec' : decodeExp eBase m (Gate.applyNat (body e₀) st) = e₀ := by
          rw [decodeExp_congr eBase (Gate.applyNat (body e₀) st) st m
            (fun k _ => applyNat_avoids (eBase + k) (body e₀) st (hbody_e e₀ k))]
          exact hdec
        have hsc' : ∀ k, k < m → Gate.applyNat (body e₀) st (scratch + k) = false := fun k hk => by
          rw [applyNat_avoids (scratch + k) (body e₀) st (hbody_s e₀ k)]; exact hsc k hk
        rw [foldl_step_collapse eBase scratch m dim body hbody_wt hbody_e hbody_s hdisj hdim e₀ he₀
              L' (Gate.applyNat (body e₀) st) hdec' hsc' hmemL' hnodup'.2,
            if_neg hnodup'.1, if_pos List.mem_cons_self]
      · rw [hstep, if_neg hee,
            foldl_step_collapse eBase scratch m dim body hbody_wt hbody_e hbody_s hdisj hdim e₀ he₀
              L' st hdec hsc hmemL' hnodup'.2]
        simp only [List.mem_cons, hee, false_or]

/-- **★ COHERENT-SELECT FOLD COLLAPSE ★.**  On any basis input whose exponent register decodes to
    `e₀ < 2^m`, the ONE folded multiplexer `selectGate` acts exactly as the selected branch
    `body e₀` — the anti-vacuity keystone: a single syntactic circuit, correct branch by branch. -/
theorem selectGate_applyNat_eq_branch (eBase scratch m dim : Nat) (body : Nat → Gate)
    (hbody_wt : ∀ e, Gate.WellTyped dim (body e))
    (hbody_e : ∀ e k, Avoids (eBase + k) (body e)) (hbody_s : ∀ e k, Avoids (scratch + k) (body e))
    (hdisj : eBase + m ≤ scratch) (hdim : scratch + m ≤ dim)
    (f : Nat → Bool) (hscratch : ∀ k, k < m → f (scratch + k) = false)
    (e₀ : Nat) (he₀ : e₀ < 2 ^ m) (hdec : decodeExp eBase m f = e₀) :
    Gate.applyNat (selectGate eBase scratch m body) f = Gate.applyNat (body e₀) f := by
  rw [selectGate,
      applyNat_foldl_seq (fun e => guardOn eBase e scratch m (body e)) (List.range (2 ^ m)) Gate.I f,
      show Gate.applyNat Gate.I f = f from rfl,
      foldl_step_collapse eBase scratch m dim body hbody_wt hbody_e hbody_s hdisj hdim e₀ he₀
        (List.range (2 ^ m)) f hdec hscratch (fun e he => List.mem_range.mp he) List.nodup_range,
      if_pos (List.mem_range.mpr he₀)]

/-- `foldl seq` of well-typed gates is well-typed (the `I` seed needs `0 < dim`). -/
theorem foldl_seq_wellTyped (dim : Nat) (h : Nat → Gate) :
    ∀ (L : List Nat) (init : Gate), Gate.WellTyped dim init →
      (∀ e ∈ L, Gate.WellTyped dim (h e)) →
      Gate.WellTyped dim (L.foldl (fun acc e => Gate.seq acc (h e)) init)
  | [], init, hinit, _ => hinit
  | (e :: L), init, hinit, hL => by
      simp only [List.foldl_cons]
      exact foldl_seq_wellTyped dim h L (Gate.seq init (h e))
        ⟨hinit, hL e List.mem_cons_self⟩ (fun x hx => hL x (List.mem_cons_of_mem e hx))

/-- `selectGate` is well-typed when `0 < dim` and every branch is. -/
theorem selectGate_wellTyped (eBase scratch m dim : Nat) (body : Nat → Gate) (hdim : 0 < dim)
    (hbranch : ∀ e, e < 2 ^ m → Gate.WellTyped dim (guardOn eBase e scratch m (body e))) :
    Gate.WellTyped dim (selectGate eBase scratch m body) := by
  unfold selectGate
  exact foldl_seq_wellTyped dim (fun e => guardOn eBase e scratch m (body e))
    (List.range (2 ^ m)) Gate.I hdim (fun e he => hbranch e (List.mem_range.mp he))

/-- T-count of a left `seq`-fold: seed plus the branch T-counts. -/
theorem foldl_seq_tcount (h : Nat → Gate) :
    ∀ (L : List Nat) (init : Gate),
      Gate.tcount (L.foldl (fun acc e => Gate.seq acc (h e)) init)
        = Gate.tcount init + (L.map (fun e => Gate.tcount (h e))).sum
  | [], _ => by simp
  | (e :: L), init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_seq_tcount h L (Gate.seq init (h e))]
      simp only [Gate.tcount]; omega

/-- **Exact (exponential) T-count of the multiplexer**: the sum of the per-branch `guardTcount`s. -/
theorem selectGate_tcount (eBase scratch m : Nat) (body : Nat → Gate) :
    Gate.tcount (selectGate eBase scratch m body)
      = ((List.range (2 ^ m)).map (fun e => guardTcount eBase e scratch m (body e))).sum := by
  unfold selectGate
  rw [foldl_seq_tcount (fun e => guardOn eBase e scratch m (body e)) (List.range (2 ^ m)) Gate.I]
  simp only [Gate.tcount, Nat.zero_add]
  congr 1
  exact List.map_congr_left (fun e _ => guardOn_tcount eBase e scratch (body e) m)

/-! ## The exponent-register guard + coherent SELECT fold pass the VERIFIER gate (axiom-clean). -/

#verify_clean matchGuard_spec
#verify_clean guardOn_applyNat
#verify_clean guardOn_wellTyped
#verify_clean guardOn_tcount
#verify_clean matchesExpB_iff_decode
#verify_clean selectGate_applyNat_eq_branch
#verify_clean selectGate_wellTyped
#verify_clean selectGate_tcount

end FormalRV.CFS

#verify_clean FormalRV.CFS.controlGate_avoids
#verify_clean FormalRV.CFS.matchGuard_avoids
#verify_clean FormalRV.CFS.matchGuard_wellTyped
#verify_clean FormalRV.CFS.matchGuard_tcount
#verify_clean FormalRV.CFS.guardOn_avoids
#verify_clean FormalRV.CFS.decodeExp_lt
#verify_clean FormalRV.CFS.guardOn_applyNat_match
#verify_clean FormalRV.CFS.expBit_mod_two_pow_succ
#verify_clean FormalRV.CFS.applyNat_foldl_seq
#verify_clean FormalRV.CFS.decodeExp_congr
#verify_clean FormalRV.CFS.foldl_step_collapse
#verify_clean FormalRV.CFS.foldl_seq_wellTyped
#verify_clean FormalRV.CFS.foldl_seq_tcount
