import FormalRV.Shor.Witness.RSA2048Residue.Primes
import FormalRV.Shor.Witness.ResidueSystem

/-! # RSA-2048 residue system `RSA2048Residue`: the 20980 primes are pairwise distinct

Each chunk increases strictly above the last prime of the chunk before it (`segB`, one kernel walk
per chunk) and the segments concatenate (`Seg.append`), so the primes increase strictly and an
index is determined by its prime (`primes_getD_inj`). -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048Residue

open FormalRV.Shor.Witness

private theorem seg000 : segB 0 (Chunk000.certs.map (·.1)) 1783841 = true := by
  decide +kernel
private theorem seg001 : segB 1783841 (Chunk001.certs.map (·.1)) 1791689 = true := by
  decide +kernel
private theorem seg002 : segB 1791689 (Chunk002.certs.map (·.1)) 1799117 = true := by
  decide +kernel
private theorem seg003 : segB 1799117 (Chunk003.certs.map (·.1)) 1806697 = true := by
  decide +kernel
private theorem seg004 : segB 1806697 (Chunk004.certs.map (·.1)) 1814311 = true := by
  decide +kernel
private theorem seg005 : segB 1814311 (Chunk005.certs.map (·.1)) 1822091 = true := by
  decide +kernel
private theorem seg006 : segB 1822091 (Chunk006.certs.map (·.1)) 1829479 = true := by
  decide +kernel
private theorem seg007 : segB 1829479 (Chunk007.certs.map (·.1)) 1837223 = true := by
  decide +kernel
private theorem seg008 : segB 1837223 (Chunk008.certs.map (·.1)) 1844863 = true := by
  decide +kernel
private theorem seg009 : segB 1844863 (Chunk009.certs.map (·.1)) 1852373 = true := by
  decide +kernel
private theorem seg010 : segB 1852373 (Chunk010.certs.map (·.1)) 1859917 = true := by
  decide +kernel
private theorem seg011 : segB 1859917 (Chunk011.certs.map (·.1)) 1867253 = true := by
  decide +kernel
private theorem seg012 : segB 1867253 (Chunk012.certs.map (·.1)) 1875067 = true := by
  decide +kernel
private theorem seg013 : segB 1875067 (Chunk013.certs.map (·.1)) 1882519 = true := by
  decide +kernel
private theorem seg014 : segB 1882519 (Chunk014.certs.map (·.1)) 1890193 = true := by
  decide +kernel
private theorem seg015 : segB 1890193 (Chunk015.certs.map (·.1)) 1897711 = true := by
  decide +kernel
private theorem seg016 : segB 1897711 (Chunk016.certs.map (·.1)) 1905727 = true := by
  decide +kernel
private theorem seg017 : segB 1905727 (Chunk017.certs.map (·.1)) 1913099 = true := by
  decide +kernel
private theorem seg018 : segB 1913099 (Chunk018.certs.map (·.1)) 1920851 = true := by
  decide +kernel
private theorem seg019 : segB 1920851 (Chunk019.certs.map (·.1)) 1928323 = true := by
  decide +kernel
private theorem seg020 : segB 1928323 (Chunk020.certs.map (·.1)) 1936097 = true := by
  decide +kernel
private theorem seg021 : segB 1936097 (Chunk021.certs.map (·.1)) 1943639 = true := by
  decide +kernel
private theorem seg022 : segB 1943639 (Chunk022.certs.map (·.1)) 1951321 = true := by
  decide +kernel
private theorem seg023 : segB 1951321 (Chunk023.certs.map (·.1)) 1959017 = true := by
  decide +kernel
private theorem seg024 : segB 1959017 (Chunk024.certs.map (·.1)) 1966603 = true := by
  decide +kernel
private theorem seg025 : segB 1966603 (Chunk025.certs.map (·.1)) 1974851 = true := by
  decide +kernel
private theorem seg026 : segB 1974851 (Chunk026.certs.map (·.1)) 1982371 = true := by
  decide +kernel
private theorem seg027 : segB 1982371 (Chunk027.certs.map (·.1)) 1990039 = true := by
  decide +kernel
private theorem seg028 : segB 1990039 (Chunk028.certs.map (·.1)) 1997531 = true := by
  decide +kernel
private theorem seg029 : segB 1997531 (Chunk029.certs.map (·.1)) 2005183 = true := by
  decide +kernel
private theorem seg030 : segB 2005183 (Chunk030.certs.map (·.1)) 2012711 = true := by
  decide +kernel
private theorem seg031 : segB 2012711 (Chunk031.certs.map (·.1)) 2020253 = true := by
  decide +kernel
private theorem seg032 : segB 2020253 (Chunk032.certs.map (·.1)) 2028053 = true := by
  decide +kernel
private theorem seg033 : segB 2028053 (Chunk033.certs.map (·.1)) 2035591 = true := by
  decide +kernel
private theorem seg034 : segB 2035591 (Chunk034.certs.map (·.1)) 2043341 = true := by
  decide +kernel
private theorem seg035 : segB 2043341 (Chunk035.certs.map (·.1)) 2051267 = true := by
  decide +kernel
private theorem seg036 : segB 2051267 (Chunk036.certs.map (·.1)) 2058869 = true := by
  decide +kernel
private theorem seg037 : segB 2058869 (Chunk037.certs.map (·.1)) 2066473 = true := by
  decide +kernel
private theorem seg038 : segB 2066473 (Chunk038.certs.map (·.1)) 2074223 = true := by
  decide +kernel
private theorem seg039 : segB 2074223 (Chunk039.certs.map (·.1)) 2082127 = true := by
  decide +kernel
private theorem seg040 : segB 2082127 (Chunk040.certs.map (·.1)) 2089651 = true := by
  decide +kernel
private theorem seg041 : segB 2089651 (Chunk041.certs.map (·.1)) 2097133 = true := by
  decide +kernel

/-- The primes increase strictly from above `0` to `2097133`. -/
theorem primes_seg : Seg 0 primes 2097133 := by
  simp only [primes, certs_def, List.map_append]
  exact ((((((((((((((((((((((((((((((((((((((((((seg_of_segB seg000).append (seg_of_segB seg001)).append (seg_of_segB seg002)).append (seg_of_segB seg003)).append (seg_of_segB seg004)).append (seg_of_segB seg005)).append (seg_of_segB seg006)).append (seg_of_segB seg007)).append (seg_of_segB seg008)).append (seg_of_segB seg009)).append (seg_of_segB seg010)).append (seg_of_segB seg011)).append (seg_of_segB seg012)).append (seg_of_segB seg013)).append (seg_of_segB seg014)).append (seg_of_segB seg015)).append (seg_of_segB seg016)).append (seg_of_segB seg017)).append (seg_of_segB seg018)).append (seg_of_segB seg019)).append (seg_of_segB seg020)).append (seg_of_segB seg021)).append (seg_of_segB seg022)).append (seg_of_segB seg023)).append (seg_of_segB seg024)).append (seg_of_segB seg025)).append (seg_of_segB seg026)).append (seg_of_segB seg027)).append (seg_of_segB seg028)).append (seg_of_segB seg029)).append (seg_of_segB seg030)).append (seg_of_segB seg031)).append (seg_of_segB seg032)).append (seg_of_segB seg033)).append (seg_of_segB seg034)).append (seg_of_segB seg035)).append (seg_of_segB seg036)).append (seg_of_segB seg037)).append (seg_of_segB seg038)).append (seg_of_segB seg039)).append (seg_of_segB seg040)).append (seg_of_segB seg041))

/-- ★ The residue-system primes increase strictly. -/
theorem primes_strict : primes.Pairwise (· < ·) := primes_seg.2.2

/-- ★ An index is determined by its prime. -/
theorem primes_getD_inj : ∀ i < 20980, ∀ k < 20980,
    primes.getD i 0 = primes.getD k 0 → i = k := by
  intro i hi k hk h
  have hn : primes.Nodup := primes_strict.imp (fun h => ne_of_lt h)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (primes_length ▸ hi), List.getElem?_eq_getElem (primes_length ▸ hk)] at h
  exact (hn.getElem_inj_iff).mp h

#verify_clean primes_seg
#verify_clean primes_getD_inj

end FormalRV.Shor.Witness.RSA2048Residue
