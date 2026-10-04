import FormalRV.Compile.System.Physical.SystemNativeIdentity

/-! Closed scalar substitution preserves the existing physical and record range expansion.
Inclusive endpoints, fallback acquisition counts and register namespaces are retained. -/
namespace FormalRV.Compile.SystemScalarSubstitution

set_option autoImplicit false

open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize

def site (bindings : Bindings) (q : Site) : Site :=
  ⟨q.reg, substIdx (literalBindings bindings) q.idx,
    q.hi.map (substIdx (literalBindings bindings)), q.pauli⟩

def band (bindings : Bindings) (r : RecordBand) : RecordBand :=
  ⟨substIdx (literalBindings bindings) r.base, substIdx (literalBindings bindings) r.hi, r.reg⟩

theorem site_keys (bindings : Bindings) (later : String → Nat) (count : Nat) (q : Site)
    (closed : ∀ e ∈ siteExprs q, exprClosed bindings e = true) :
    Lifetimes.siteKeys later count (site bindings q) =
      Lifetimes.siteKeys (envOf bindings) count q := by
  have base := substIdx_closed_eval (closed q.idx (by simp [siteExprs])) later
  cases endpoint : q.hi with
  | none => simp only [site, endpoint, Option.map_none, Lifetimes.siteKeys, siteKeysAt, base]
  | some hi =>
    have upper := substIdx_closed_eval (closed hi (by simp [siteExprs, endpoint])) later
    simp only [site, endpoint, Option.map_some, Lifetimes.siteKeys, siteKeysAt, base, upper]

theorem sites_keys (bindings : Bindings) (later : String → Nat) (count : Nat) (qs : List Site)
    (closed : ∀ q ∈ qs, ∀ e ∈ siteExprs q, exprClosed bindings e = true) :
    Lifetimes.keysOf later count (qs.map (site bindings)) =
      Lifetimes.keysOf (envOf bindings) count qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change Lifetimes.siteKeys later count (site bindings q) ++
      Lifetimes.keysOf later count (qs.map (site bindings)) =
      Lifetimes.siteKeys (envOf bindings) count q ++ Lifetimes.keysOf (envOf bindings) count qs
    rw [site_keys bindings later count q (closed q (by simp)),
      ih (fun r member ↦ closed r (by simp [member]))]

theorem sites_valid (bindings : Bindings) (later : String → Nat) (count : Nat) (qs : List Site)
    (closed : ∀ q ∈ qs, ∀ e ∈ siteExprs q, exprClosed bindings e = true) :
    Lifetimes.validSites later count (qs.map (site bindings)) =
      Lifetimes.validSites (envOf bindings) count qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (!((Lifetimes.siteKeys later count (site bindings q)).isEmpty) &&
      Lifetimes.validSites later count (qs.map (site bindings))) =
      (!((Lifetimes.siteKeys (envOf bindings) count q).isEmpty) &&
        Lifetimes.validSites (envOf bindings) count qs)
    rw [site_keys bindings later count q (closed q (by simp)),
      ih (fun r member ↦ closed r (by simp [member]))]

theorem band_keys (bindings : Bindings) (later : String → Nat) (r : RecordBand)
    (closed : ∀ e ∈ recordExprs r, exprClosed bindings e = true) :
    Protocol.bandKeys later (band bindings r) = Protocol.bandKeys (envOf bindings) r := by
  have base := substIdx_closed_eval (closed r.base (by simp [recordExprs])) later
  have upper := substIdx_closed_eval (closed r.hi (by simp [recordExprs])) later
  simp only [Protocol.bandKeys, RecordBand.lenOf, band, base, upper]

theorem bands_keys (bindings : Bindings) (later : String → Nat) (rs : List RecordBand)
    (closed : ∀ r ∈ rs, ∀ e ∈ recordExprs r, exprClosed bindings e = true) :
    Protocol.recordKeys later (rs.map (band bindings)) =
      Protocol.recordKeys (envOf bindings) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change Protocol.bandKeys later (band bindings r) ++
      Protocol.recordKeys later (rs.map (band bindings)) =
      Protocol.bandKeys (envOf bindings) r ++ Protocol.recordKeys (envOf bindings) rs
    rw [band_keys bindings later r (closed r (by simp)),
      ih (fun s member ↦ closed s (by simp [member]))]

theorem bands_valid (bindings : Bindings) (later : String → Nat) (rs : List RecordBand)
    (closed : ∀ r ∈ rs, ∀ e ∈ recordExprs r, exprClosed bindings e = true) :
    Protocol.bandsValid later (rs.map (band bindings)) =
      Protocol.bandsValid (envOf bindings) rs := by
  unfold Protocol.bandsValid
  rw [bands_keys bindings later rs closed]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.all_cons,
      band_keys bindings later r (closed r (by simp))]
    rw [ih (fun s member ↦ closed s (by simp [member]))]

theorem sites_closed {bindings : Bindings} {op : SysOp} (closed : opClosed bindings op = true)
    {q : Site} (member : q ∈ op.qubits ++ op.work ++ op.consumes) :
    ∀ e ∈ siteExprs q, exprClosed bindings e = true := by
  intro e he
  apply List.all_eq_true.mp closed e
  simp only [opExprs, List.mem_cons, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨q, member, he⟩))

theorem bands_closed {bindings : Bindings} {op : SysOp} (closed : opClosed bindings op = true)
    {r : RecordBand} (member : r ∈ op.writes ++ op.reads) :
    ∀ e ∈ recordExprs r, exprClosed bindings e = true := by
  intro e he
  apply List.all_eq_true.mp closed e
  simp only [opExprs, List.mem_cons, List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨r, member, he⟩)

theorem kind_closed {bindings : Bindings} {op : SysOp} (closed : opClosed bindings op = true)
    {e : FormalRV.QEC.Parametric.IdxExpr} (member : e ∈ kindExprs op.kind) :
    exprClosed bindings e = true := by
  apply List.all_eq_true.mp closed e
  simp only [opExprs, List.mem_cons, List.mem_append]
  exact Or.inl (Or.inl (Or.inr member))

#verify_clean site_keys
#verify_clean sites_keys
#verify_clean sites_valid
#verify_clean band_keys
#verify_clean bands_keys
#verify_clean bands_valid
#verify_clean sites_closed
#verify_clean bands_closed
#verify_clean kind_closed

end FormalRV.Compile.SystemScalarSubstitution
