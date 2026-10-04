import FormalRV.QParamSpecSys.CallLeases.LifetimeLeaseRefinement

/-! Reorder an existing ledger by a permutation of its keys. Lease readiness and historical
peak are retained exactly. This lets a local gadget reuse its caller's endpoint without a
quadratic permutation decision over complete leases. -/
namespace FormalRV.QParamSpecSys.LeaseKeyOrdering
open Lifetimes
set_option autoImplicit false

def lookup (leases : List Lease) (key : Key) : Lease :=
  (leases.find? (fun lease ↦ lease.key == key)).getD ⟨key, 0⟩

theorem lookup_member {leases : List Lease} (unique : (leases.map Lease.key).Nodup)
    {lease : Lease} (member : lease ∈ leases) : lookup leases lease.key = lease := by
  cases found : leases.find? (fun value ↦ value.key == lease.key) with
  | none =>
      have absent := List.find?_eq_none.mp found lease member
      simp at absent
  | some actual =>
      have sameKey : actual.key = lease.key := by simpa using List.find?_some found
      have same := List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some found) member sameKey
      simp [lookup, found, same]

theorem map_lookup {leases : List Lease} (unique : (leases.map Lease.key).Nodup) :
    (leases.map Lease.key).map (lookup leases) = leases := by
  rw [List.map_map]
  calc
    leases.map (lookup leases ∘ Lease.key) = leases.map (fun lease ↦ lease) := by
      apply List.map_congr_left
      intro lease member
      exact lookup_member unique member
    _ = leases := List.map_id' _

def reorder (ledger : Ledger) (keys : List Key) : Ledger :=
  { ledger with live := keys.map (lookup ledger.live) }

theorem equivalent {ledger : Ledger} {keys : List Key}
    (unique : (ledger.live.map Lease.key).Nodup)
    (ports : keys.Perm (ledger.live.map Lease.key)) :
    LifetimeLeaseRefinement.Equivalent (reorder ledger keys) ledger := by
  refine ⟨?_, rfl, rfl⟩
  simpa only [map_lookup unique] using ports.map (lookup ledger.live)

theorem keys {ledger : Ledger} {ports : List Key}
    (unique : (ledger.live.map Lease.key).Nodup)
    (same : ports.Perm (ledger.live.map Lease.key)) :
    (reorder ledger ports).live.map Lease.key = ports := by
  rw [reorder, List.map_map]
  calc
    ports.map (Lease.key ∘ lookup ledger.live) = ports.map (fun key ↦ key) := by
      apply List.map_congr_left
      intro key member
      obtain ⟨lease, present, rfl⟩ := List.mem_map.mp (same.mem_iff.mp member)
      simp only [Function.comp_def, lookup_member unique present]
    _ = ports := List.map_id' _

#verify_clean lookup_member
#verify_clean map_lookup
#verify_clean equivalent
#verify_clean keys
end FormalRV.QParamSpecSys.LeaseKeyOrdering
