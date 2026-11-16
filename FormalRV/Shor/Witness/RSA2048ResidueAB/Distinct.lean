import FormalRV.Shor.Witness.RSA2048ResidueAB.Primes
import FormalRV.Shor.Witness.ResidueSystem

/-! # RSA-2048 residue system `RSA2048ResidueAB`: the 22658 primes are pairwise distinct

Each chunk increases strictly above the last prime of the chunk before it (`segB`, one kernel walk
per chunk) and the segments concatenate (`Seg.append`), so the primes increase strictly and an
index is determined by its prime (`primes_getD_inj`). -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048ResidueAB

open FormalRV.Shor.Witness

private theorem seg000 : segB 0 (Chunk000.certs.map (·.1)) 530911 = true := by
  decide +kernel
private theorem seg001 : segB 530911 (Chunk001.certs.map (·.1)) 537883 = true := by
  decide +kernel
private theorem seg002 : segB 537883 (Chunk002.certs.map (·.1)) 544837 = true := by
  decide +kernel
private theorem seg003 : segB 544837 (Chunk003.certs.map (·.1)) 551597 = true := by
  decide +kernel
private theorem seg004 : segB 551597 (Chunk004.certs.map (·.1)) 558469 = true := by
  decide +kernel
private theorem seg005 : segB 558469 (Chunk005.certs.map (·.1)) 565247 = true := by
  decide +kernel
private theorem seg006 : segB 565247 (Chunk006.certs.map (·.1)) 571903 = true := by
  decide +kernel
private theorem seg007 : segB 571903 (Chunk007.certs.map (·.1)) 578573 = true := by
  decide +kernel
private theorem seg008 : segB 578573 (Chunk008.certs.map (·.1)) 585383 = true := by
  decide +kernel
private theorem seg009 : segB 585383 (Chunk009.certs.map (·.1)) 592157 = true := by
  decide +kernel
private theorem seg010 : segB 592157 (Chunk010.certs.map (·.1)) 598853 = true := by
  decide +kernel
private theorem seg011 : segB 598853 (Chunk011.certs.map (·.1)) 605599 = true := by
  decide +kernel
private theorem seg012 : segB 605599 (Chunk012.certs.map (·.1)) 612301 = true := by
  decide +kernel
private theorem seg013 : segB 612301 (Chunk013.certs.map (·.1)) 619019 = true := by
  decide +kernel
private theorem seg014 : segB 619019 (Chunk014.certs.map (·.1)) 626147 = true := by
  decide +kernel
private theorem seg015 : segB 626147 (Chunk015.certs.map (·.1)) 633037 = true := by
  decide +kernel
private theorem seg016 : segB 633037 (Chunk016.certs.map (·.1)) 640069 = true := by
  decide +kernel
private theorem seg017 : segB 640069 (Chunk017.certs.map (·.1)) 646937 = true := by
  decide +kernel
private theorem seg018 : segB 646937 (Chunk018.certs.map (·.1)) 653711 = true := by
  decide +kernel
private theorem seg019 : segB 653711 (Chunk019.certs.map (·.1)) 660599 = true := by
  decide +kernel
private theorem seg020 : segB 660599 (Chunk020.certs.map (·.1)) 667441 = true := by
  decide +kernel
private theorem seg021 : segB 667441 (Chunk021.certs.map (·.1)) 674321 = true := by
  decide +kernel
private theorem seg022 : segB 674321 (Chunk022.certs.map (·.1)) 681091 = true := by
  decide +kernel
private theorem seg023 : segB 681091 (Chunk023.certs.map (·.1)) 687923 = true := by
  decide +kernel
private theorem seg024 : segB 687923 (Chunk024.certs.map (·.1)) 694919 = true := by
  decide +kernel
private theorem seg025 : segB 694919 (Chunk025.certs.map (·.1)) 701819 = true := by
  decide +kernel
private theorem seg026 : segB 701819 (Chunk026.certs.map (·.1)) 708479 = true := by
  decide +kernel
private theorem seg027 : segB 708479 (Chunk027.certs.map (·.1)) 715441 = true := by
  decide +kernel
private theorem seg028 : segB 715441 (Chunk028.certs.map (·.1)) 722369 = true := by
  decide +kernel
private theorem seg029 : segB 722369 (Chunk029.certs.map (·.1)) 729173 = true := by
  decide +kernel
private theorem seg030 : segB 729173 (Chunk030.certs.map (·.1)) 736027 = true := by
  decide +kernel
private theorem seg031 : segB 736027 (Chunk031.certs.map (·.1)) 743027 = true := by
  decide +kernel
private theorem seg032 : segB 743027 (Chunk032.certs.map (·.1)) 750163 = true := by
  decide +kernel
private theorem seg033 : segB 750163 (Chunk033.certs.map (·.1)) 757111 = true := by
  decide +kernel
private theorem seg034 : segB 757111 (Chunk034.certs.map (·.1)) 763771 = true := by
  decide +kernel
private theorem seg035 : segB 763771 (Chunk035.certs.map (·.1)) 770533 = true := by
  decide +kernel
private theorem seg036 : segB 770533 (Chunk036.certs.map (·.1)) 777463 = true := by
  decide +kernel
private theorem seg037 : segB 777463 (Chunk037.certs.map (·.1)) 784367 = true := by
  decide +kernel
private theorem seg038 : segB 784367 (Chunk038.certs.map (·.1)) 791257 = true := by
  decide +kernel
private theorem seg039 : segB 791257 (Chunk039.certs.map (·.1)) 797947 = true := by
  decide +kernel
private theorem seg040 : segB 797947 (Chunk040.certs.map (·.1)) 804919 = true := by
  decide +kernel
private theorem seg041 : segB 804919 (Chunk041.certs.map (·.1)) 811819 = true := by
  decide +kernel
private theorem seg042 : segB 811819 (Chunk042.certs.map (·.1)) 818947 = true := by
  decide +kernel
private theorem seg043 : segB 818947 (Chunk043.certs.map (·.1)) 825443 = true := by
  decide +kernel
private theorem seg044 : segB 825443 (Chunk044.certs.map (·.1)) 832379 = true := by
  decide +kernel
private theorem seg045 : segB 832379 (Chunk045.certs.map (·.1)) 971357 = true := by
  decide +kernel

/-- The primes increase strictly from above `0` to `971357`. -/
theorem primes_seg : Seg 0 primes 971357 := by
  simp only [primes, certs_def, List.map_append]
  exact ((((((((((((((((((((((((((((((((((((((((((((((seg_of_segB seg000).append (seg_of_segB seg001)).append (seg_of_segB seg002)).append (seg_of_segB seg003)).append (seg_of_segB seg004)).append (seg_of_segB seg005)).append (seg_of_segB seg006)).append (seg_of_segB seg007)).append (seg_of_segB seg008)).append (seg_of_segB seg009)).append (seg_of_segB seg010)).append (seg_of_segB seg011)).append (seg_of_segB seg012)).append (seg_of_segB seg013)).append (seg_of_segB seg014)).append (seg_of_segB seg015)).append (seg_of_segB seg016)).append (seg_of_segB seg017)).append (seg_of_segB seg018)).append (seg_of_segB seg019)).append (seg_of_segB seg020)).append (seg_of_segB seg021)).append (seg_of_segB seg022)).append (seg_of_segB seg023)).append (seg_of_segB seg024)).append (seg_of_segB seg025)).append (seg_of_segB seg026)).append (seg_of_segB seg027)).append (seg_of_segB seg028)).append (seg_of_segB seg029)).append (seg_of_segB seg030)).append (seg_of_segB seg031)).append (seg_of_segB seg032)).append (seg_of_segB seg033)).append (seg_of_segB seg034)).append (seg_of_segB seg035)).append (seg_of_segB seg036)).append (seg_of_segB seg037)).append (seg_of_segB seg038)).append (seg_of_segB seg039)).append (seg_of_segB seg040)).append (seg_of_segB seg041)).append (seg_of_segB seg042)).append (seg_of_segB seg043)).append (seg_of_segB seg044)).append (seg_of_segB seg045))

/-- ★ The residue-system primes increase strictly. -/
theorem primes_strict : primes.Pairwise (· < ·) := primes_seg.2.2

/-- ★ An index is determined by its prime. -/
theorem primes_getD_inj : ∀ i < 22658, ∀ k < 22658,
    primes.getD i 0 = primes.getD k 0 → i = k := by
  intro i hi k hk h
  have hn : primes.Nodup := primes_strict.imp (fun h => ne_of_lt h)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (primes_length ▸ hi), List.getElem?_eq_getElem (primes_length ▸ hk)] at h
  exact (hn.getElem_inj_iff).mp h

#verify_clean primes_seg
#verify_clean primes_getD_inj

end FormalRV.Shor.Witness.RSA2048ResidueAB
