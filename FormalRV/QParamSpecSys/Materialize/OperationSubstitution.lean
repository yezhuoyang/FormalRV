import FormalRV.QParamSpecSys.Materialize.Materialize

/-! Pure syntax substitution congruence, independent of quantum-instrument semantics.
The existing theorem namespace is retained for compatibility. Every operand field and
payload participates, including workspace, consumed sites and range endpoints. -/
namespace FormalRV.QParamSpecSys.SystemPathReification
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
set_option autoImplicit false

theorem site_congr (a b : List (String × IdxExpr)) (site : Site)
    (equal : ∀ expr ∈ siteExprs site, substIdx a expr = substIdx b expr) :
    (⟨site.reg, substIdx a site.idx, site.hi.map (substIdx a), site.pauli⟩ : Site) =
      ⟨site.reg, substIdx b site.idx, site.hi.map (substIdx b), site.pauli⟩ := by
  congr 1
  · exact equal _ (by simp [siteExprs])
  · cases endpoint : site.hi with
    | none => rfl
    | some hi => exact congrArg some (equal _ (by simp [siteExprs, endpoint]))

theorem band_congr (a b : List (String × IdxExpr)) (band : RecordBand)
    (equal : ∀ expr ∈ recordExprs band, substIdx a expr = substIdx b expr) :
    (⟨substIdx a band.base, substIdx a band.hi, band.reg⟩ : RecordBand) =
      ⟨substIdx b band.base, substIdx b band.hi, band.reg⟩ := by
  congr 1
  · exact equal _ (by simp [recordExprs])
  · exact equal _ (by simp [recordExprs])

/-- Every operand, workspace, consumed site, record band and opcode payload participates. -/
theorem operation_congr (a b : List (String × IdxExpr)) (op : SysOp)
    (equal : ∀ expr ∈ opExprs op, substIdx a expr = substIdx b expr) :
    substOp a op = substOp b op := by
  have sites : ∀ sites : List Site, sites ⊆ op.qubits ++ op.work ++ op.consumes →
      sites.map (fun q ↦ (⟨q.reg, substIdx a q.idx, q.hi.map (substIdx a), q.pauli⟩ : Site)) =
      sites.map (fun q ↦ (⟨q.reg, substIdx b q.idx, q.hi.map (substIdx b), q.pauli⟩ : Site)) := by
    intro sites subset
    apply List.map_congr_left
    intro site member
    apply site_congr a b site
    intro expr found
    apply equal
    have inside := List.mem_flatMap.mpr ⟨site, subset member, found⟩
    simp only [opExprs, List.mem_cons, List.mem_append]
    tauto
  have bands : ∀ bands : List RecordBand, bands ⊆ op.writes ++ op.reads →
      bands.map (fun r ↦ (⟨substIdx a r.base, substIdx a r.hi, r.reg⟩ : RecordBand)) =
      bands.map (fun r ↦ (⟨substIdx b r.base, substIdx b r.hi, r.reg⟩ : RecordBand)) := by
    intro bands subset
    apply List.map_congr_left
    intro band member
    apply band_congr a b band
    intro expr found
    apply equal
    have inside := List.mem_flatMap.mpr ⟨band, subset member, found⟩
    simp only [opExprs, List.mem_cons, List.mem_append]
    tauto
  have qubits := sites op.qubits (by intro q h; simp [h])
  have work := sites op.work (by intro q h; simp [h])
  have consumes := sites op.consumes (by intro q h; simp [h])
  have writes := bands op.writes (by intro q h; simp [h])
  have reads := bands op.reads (by intro q h; simp [h])
  have start := equal op.startAt.value (by simp [opExprs])
  have payload : ∀ expr ∈ kindExprs op.kind, substIdx a expr = substIdx b expr :=
    fun expr member ↦ equal expr (by simp [opExprs, member])
  cases kind : op.kind <;>
    simp only [kind, kindExprs, List.mem_cons] at payload <;>
    simp only [substOp, kind, qubits, work, consumes, writes, reads, start] <;>
    congr 1 <;> congr 1 <;> first | rfl | exact payload _ (by simp)

#verify_clean site_congr
#verify_clean band_congr
#verify_clean operation_congr
end FormalRV.QParamSpecSys.SystemPathReification
