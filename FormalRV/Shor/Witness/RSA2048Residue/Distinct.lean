import FormalRV.Shor.Witness.RSA2048Residue.Primes
import FormalRV.Shor.Witness.ResidueSystem

/-! # RSA-2048 residue system: the 21696 primes are pairwise distinct

`Primes.certs` lists the Lucas certificates in ascending order of the prime.  This module proves
it: each chunk is strictly increasing between the last prime of the chunk before it and its own
last prime (`segB`, one kernel walk of at most 2000 entries per chunk), and the segments
concatenate (`Seg.append`).  Hence `primes.Pairwise (· < ·)` and the index of a prime is unique
(`primes_getD_inj`).  With `prime_and_order` this makes `primes` a residue system: distinct
primes, so pairwise coprime moduli and the Chinese remainder reconstruction
(`FormalRV.Shor.Program.Gidney2025Residue.crt_sum_coeff`). -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048Residue

/-! Chunk-level kernel checks: chunk `k` is strictly increasing above the last prime of chunk
`k - 1` and ends at its own last prime. -/

private theorem seg00 : segB 0 (Chunk00.certs.map (·.1)) 1076893 = true := by decide +kernel
private theorem seg01 : segB 1076893 (Chunk01.certs.map (·.1)) 1105019 = true := by
  decide +kernel
private theorem seg02 : segB 1105019 (Chunk02.certs.map (·.1)) 1132993 = true := by
  decide +kernel
private theorem seg03 : segB 1132993 (Chunk03.certs.map (·.1)) 1161263 = true := by
  decide +kernel
private theorem seg04 : segB 1161263 (Chunk04.certs.map (·.1)) 1188977 = true := by
  decide +kernel
private theorem seg05 : segB 1188977 (Chunk05.certs.map (·.1)) 1217471 = true := by
  decide +kernel
private theorem seg06 : segB 1217471 (Chunk06.certs.map (·.1)) 1246367 = true := by
  decide +kernel
private theorem seg07 : segB 1246367 (Chunk07.certs.map (·.1)) 1274333 = true := by
  decide +kernel
private theorem seg08 : segB 1274333 (Chunk08.certs.map (·.1)) 1303061 = true := by
  decide +kernel
private theorem seg09 : segB 1303061 (Chunk09.certs.map (·.1)) 1331597 = true := by
  decide +kernel
private theorem seg10 : segB 1331597 (Chunk10.certs.map (·.1)) 1394131 = true := by
  decide +kernel

/-- The primes, in the order of the certificates, increase strictly from above `0` to
`1394131`. -/
theorem primes_seg : Seg 0 primes 1394131 := by
  simp only [primes, certs_def, List.map_append]
  exact ((((((((((seg_of_segB seg00).append (seg_of_segB seg01)).append
    (seg_of_segB seg02)).append (seg_of_segB seg03)).append (seg_of_segB seg04)).append
    (seg_of_segB seg05)).append (seg_of_segB seg06)).append (seg_of_segB seg07)).append
    (seg_of_segB seg08)).append (seg_of_segB seg09)).append (seg_of_segB seg10)

/-- ★ The residue-system primes are strictly increasing. -/
theorem primes_pairwise : primes.Pairwise (· < ·) := primes_seg.2.2

/-- ★ The residue-system primes are pairwise distinct: an index is determined by its prime. -/
theorem primes_getD_inj : ∀ i < 21696, ∀ k < 21696,
    primes.getD i 0 = primes.getD k 0 → i = k := by
  intro i hi k hk h
  have hnd : primes.Nodup := primes_pairwise.imp (fun h => ne_of_lt h)
  have hi' : i < primes.length := primes_length ▸ hi
  have hk' : k < primes.length := primes_length ▸ hk
  have ei : primes.getD i 0 = primes[i] := by
    simp [List.getD_eq_getElem?_getD, primes_length, hi]
  have ek : primes.getD k 0 = primes[k] := by
    simp [List.getD_eq_getElem?_getD, primes_length, hk]
  rw [ei, ek] at h
  exact (hnd.getElem_inj_iff).mp h

#verify_clean primes_seg
#verify_clean primes_pairwise
#verify_clean primes_getD_inj

end FormalRV.Shor.Witness.RSA2048Residue
