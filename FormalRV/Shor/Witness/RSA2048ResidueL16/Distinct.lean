import FormalRV.Shor.Witness.RSA2048ResidueL16.Primes
import FormalRV.Shor.Witness.ResidueSystem

/-! # RSA-2048 residue system `RSA2048ResidueL16`: the 50064 primes are pairwise distinct

Each chunk increases strictly above the last prime of the chunk before it (`segB`, one kernel walk
per chunk) and the segments concatenate (`Seg.append`), so the primes increase strictly and an
index is determined by its prime (`primes_getD_inj`). -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048ResidueL16

open FormalRV.Shor.Witness

private theorem seg000 : segB 0 (Chunk000.certs.map (·.1)) 1336487 = true := by
  decide +kernel
private theorem seg001 : segB 1336487 (Chunk001.certs.map (·.1)) 1343569 = true := by
  decide +kernel
private theorem seg002 : segB 1343569 (Chunk002.certs.map (·.1)) 1351099 = true := by
  decide +kernel
private theorem seg003 : segB 1351099 (Chunk003.certs.map (·.1)) 1358417 = true := by
  decide +kernel
private theorem seg004 : segB 1358417 (Chunk004.certs.map (·.1)) 1366087 = true := by
  decide +kernel
private theorem seg005 : segB 1366087 (Chunk005.certs.map (·.1)) 1373677 = true := by
  decide +kernel
private theorem seg006 : segB 1373677 (Chunk006.certs.map (·.1)) 1381033 = true := by
  decide +kernel
private theorem seg007 : segB 1381033 (Chunk007.certs.map (·.1)) 1388797 = true := by
  decide +kernel
private theorem seg008 : segB 1388797 (Chunk008.certs.map (·.1)) 1396393 = true := by
  decide +kernel
private theorem seg009 : segB 1396393 (Chunk009.certs.map (·.1)) 1403791 = true := by
  decide +kernel
private theorem seg010 : segB 1403791 (Chunk010.certs.map (·.1)) 1411609 = true := by
  decide +kernel
private theorem seg011 : segB 1411609 (Chunk011.certs.map (·.1)) 1419533 = true := by
  decide +kernel
private theorem seg012 : segB 1419533 (Chunk012.certs.map (·.1)) 1426939 = true := by
  decide +kernel
private theorem seg013 : segB 1426939 (Chunk013.certs.map (·.1)) 1434421 = true := by
  decide +kernel
private theorem seg014 : segB 1434421 (Chunk014.certs.map (·.1)) 1441931 = true := by
  decide +kernel
private theorem seg015 : segB 1441931 (Chunk015.certs.map (·.1)) 1449587 = true := by
  decide +kernel
private theorem seg016 : segB 1449587 (Chunk016.certs.map (·.1)) 1457069 = true := by
  decide +kernel
private theorem seg017 : segB 1457069 (Chunk017.certs.map (·.1)) 1464731 = true := by
  decide +kernel
private theorem seg018 : segB 1464731 (Chunk018.certs.map (·.1)) 1472453 = true := by
  decide +kernel
private theorem seg019 : segB 1472453 (Chunk019.certs.map (·.1)) 1479991 = true := by
  decide +kernel
private theorem seg020 : segB 1479991 (Chunk020.certs.map (·.1)) 1487711 = true := by
  decide +kernel
private theorem seg021 : segB 1487711 (Chunk021.certs.map (·.1)) 1495003 = true := by
  decide +kernel
private theorem seg022 : segB 1495003 (Chunk022.certs.map (·.1)) 1502861 = true := by
  decide +kernel
private theorem seg023 : segB 1502861 (Chunk023.certs.map (·.1)) 1510217 = true := by
  decide +kernel
private theorem seg024 : segB 1510217 (Chunk024.certs.map (·.1)) 1517837 = true := by
  decide +kernel
private theorem seg025 : segB 1517837 (Chunk025.certs.map (·.1)) 1525609 = true := by
  decide +kernel
private theorem seg026 : segB 1525609 (Chunk026.certs.map (·.1)) 1533643 = true := by
  decide +kernel
private theorem seg027 : segB 1533643 (Chunk027.certs.map (·.1)) 1541333 = true := by
  decide +kernel
private theorem seg028 : segB 1541333 (Chunk028.certs.map (·.1)) 1548997 = true := by
  decide +kernel
private theorem seg029 : segB 1548997 (Chunk029.certs.map (·.1)) 1556573 = true := by
  decide +kernel
private theorem seg030 : segB 1556573 (Chunk030.certs.map (·.1)) 1564393 = true := by
  decide +kernel
private theorem seg031 : segB 1564393 (Chunk031.certs.map (·.1)) 1572047 = true := by
  decide +kernel
private theorem seg032 : segB 1572047 (Chunk032.certs.map (·.1)) 1579631 = true := by
  decide +kernel
private theorem seg033 : segB 1579631 (Chunk033.certs.map (·.1)) 1587577 = true := by
  decide +kernel
private theorem seg034 : segB 1587577 (Chunk034.certs.map (·.1)) 1595101 = true := by
  decide +kernel
private theorem seg035 : segB 1595101 (Chunk035.certs.map (·.1)) 1602677 = true := by
  decide +kernel
private theorem seg036 : segB 1602677 (Chunk036.certs.map (·.1)) 1610369 = true := by
  decide +kernel
private theorem seg037 : segB 1610369 (Chunk037.certs.map (·.1)) 1618261 = true := by
  decide +kernel
private theorem seg038 : segB 1618261 (Chunk038.certs.map (·.1)) 1625903 = true := by
  decide +kernel
private theorem seg039 : segB 1625903 (Chunk039.certs.map (·.1)) 1633409 = true := by
  decide +kernel
private theorem seg040 : segB 1633409 (Chunk040.certs.map (·.1)) 1641403 = true := by
  decide +kernel
private theorem seg041 : segB 1641403 (Chunk041.certs.map (·.1)) 1649099 = true := by
  decide +kernel
private theorem seg042 : segB 1649099 (Chunk042.certs.map (·.1)) 1656563 = true := by
  decide +kernel
private theorem seg043 : segB 1656563 (Chunk043.certs.map (·.1)) 1664353 = true := by
  decide +kernel
private theorem seg044 : segB 1664353 (Chunk044.certs.map (·.1)) 1671679 = true := by
  decide +kernel
private theorem seg045 : segB 1671679 (Chunk045.certs.map (·.1)) 1679143 = true := by
  decide +kernel
private theorem seg046 : segB 1679143 (Chunk046.certs.map (·.1)) 1686967 = true := by
  decide +kernel
private theorem seg047 : segB 1686967 (Chunk047.certs.map (·.1)) 1694647 = true := by
  decide +kernel
private theorem seg048 : segB 1694647 (Chunk048.certs.map (·.1)) 1702061 = true := by
  decide +kernel
private theorem seg049 : segB 1702061 (Chunk049.certs.map (·.1)) 1709993 = true := by
  decide +kernel
private theorem seg050 : segB 1709993 (Chunk050.certs.map (·.1)) 1717957 = true := by
  decide +kernel
private theorem seg051 : segB 1717957 (Chunk051.certs.map (·.1)) 1725991 = true := by
  decide +kernel
private theorem seg052 : segB 1725991 (Chunk052.certs.map (·.1)) 1733549 = true := by
  decide +kernel
private theorem seg053 : segB 1733549 (Chunk053.certs.map (·.1)) 1741111 = true := by
  decide +kernel
private theorem seg054 : segB 1741111 (Chunk054.certs.map (·.1)) 1748711 = true := by
  decide +kernel
private theorem seg055 : segB 1748711 (Chunk055.certs.map (·.1)) 1756021 = true := by
  decide +kernel
private theorem seg056 : segB 1756021 (Chunk056.certs.map (·.1)) 1764193 = true := by
  decide +kernel
private theorem seg057 : segB 1764193 (Chunk057.certs.map (·.1)) 1772003 = true := by
  decide +kernel
private theorem seg058 : segB 1772003 (Chunk058.certs.map (·.1)) 1779623 = true := by
  decide +kernel
private theorem seg059 : segB 1779623 (Chunk059.certs.map (·.1)) 1787173 = true := by
  decide +kernel
private theorem seg060 : segB 1787173 (Chunk060.certs.map (·.1)) 1794973 = true := by
  decide +kernel
private theorem seg061 : segB 1794973 (Chunk061.certs.map (·.1)) 1802641 = true := by
  decide +kernel
private theorem seg062 : segB 1802641 (Chunk062.certs.map (·.1)) 1810013 = true := by
  decide +kernel
private theorem seg063 : segB 1810013 (Chunk063.certs.map (·.1)) 1817999 = true := by
  decide +kernel
private theorem seg064 : segB 1817999 (Chunk064.certs.map (·.1)) 1825517 = true := by
  decide +kernel
private theorem seg065 : segB 1825517 (Chunk065.certs.map (·.1)) 1833113 = true := by
  decide +kernel
private theorem seg066 : segB 1833113 (Chunk066.certs.map (·.1)) 1841261 = true := by
  decide +kernel
private theorem seg067 : segB 1841261 (Chunk067.certs.map (·.1)) 1848713 = true := by
  decide +kernel
private theorem seg068 : segB 1848713 (Chunk068.certs.map (·.1)) 1856137 = true := by
  decide +kernel
private theorem seg069 : segB 1856137 (Chunk069.certs.map (·.1)) 1863857 = true := by
  decide +kernel
private theorem seg070 : segB 1863857 (Chunk070.certs.map (·.1)) 1871473 = true := by
  decide +kernel
private theorem seg071 : segB 1871473 (Chunk071.certs.map (·.1)) 1879069 = true := by
  decide +kernel
private theorem seg072 : segB 1879069 (Chunk072.certs.map (·.1)) 1886749 = true := by
  decide +kernel
private theorem seg073 : segB 1886749 (Chunk073.certs.map (·.1)) 1894337 = true := by
  decide +kernel
private theorem seg074 : segB 1894337 (Chunk074.certs.map (·.1)) 1902437 = true := by
  decide +kernel
private theorem seg075 : segB 1902437 (Chunk075.certs.map (·.1)) 1910177 = true := by
  decide +kernel
private theorem seg076 : segB 1910177 (Chunk076.certs.map (·.1)) 1917623 = true := by
  decide +kernel
private theorem seg077 : segB 1917623 (Chunk077.certs.map (·.1)) 1925747 = true := by
  decide +kernel
private theorem seg078 : segB 1925747 (Chunk078.certs.map (·.1)) 1933199 = true := by
  decide +kernel
private theorem seg079 : segB 1933199 (Chunk079.certs.map (·.1)) 1941061 = true := by
  decide +kernel
private theorem seg080 : segB 1941061 (Chunk080.certs.map (·.1)) 1948483 = true := by
  decide +kernel
private theorem seg081 : segB 1948483 (Chunk081.certs.map (·.1)) 1956169 = true := by
  decide +kernel
private theorem seg082 : segB 1956169 (Chunk082.certs.map (·.1)) 1963921 = true := by
  decide +kernel
private theorem seg083 : segB 1963921 (Chunk083.certs.map (·.1)) 1972099 = true := by
  decide +kernel
private theorem seg084 : segB 1972099 (Chunk084.certs.map (·.1)) 1979947 = true := by
  decide +kernel
private theorem seg085 : segB 1979947 (Chunk085.certs.map (·.1)) 1987523 = true := by
  decide +kernel
private theorem seg086 : segB 1987523 (Chunk086.certs.map (·.1)) 1995421 = true := by
  decide +kernel
private theorem seg087 : segB 1995421 (Chunk087.certs.map (·.1)) 2003009 = true := by
  decide +kernel
private theorem seg088 : segB 2003009 (Chunk088.certs.map (·.1)) 2010559 = true := by
  decide +kernel
private theorem seg089 : segB 2010559 (Chunk089.certs.map (·.1)) 2018171 = true := by
  decide +kernel
private theorem seg090 : segB 2018171 (Chunk090.certs.map (·.1)) 2026061 = true := by
  decide +kernel
private theorem seg091 : segB 2026061 (Chunk091.certs.map (·.1)) 2033609 = true := by
  decide +kernel
private theorem seg092 : segB 2033609 (Chunk092.certs.map (·.1)) 2041619 = true := by
  decide +kernel
private theorem seg093 : segB 2041619 (Chunk093.certs.map (·.1)) 2049547 = true := by
  decide +kernel
private theorem seg094 : segB 2049547 (Chunk094.certs.map (·.1)) 2057371 = true := by
  decide +kernel
private theorem seg095 : segB 2057371 (Chunk095.certs.map (·.1)) 2064899 = true := by
  decide +kernel
private theorem seg096 : segB 2064899 (Chunk096.certs.map (·.1)) 2072701 = true := by
  decide +kernel
private theorem seg097 : segB 2072701 (Chunk097.certs.map (·.1)) 2080567 = true := by
  decide +kernel
private theorem seg098 : segB 2080567 (Chunk098.certs.map (·.1)) 2088409 = true := by
  decide +kernel
private theorem seg099 : segB 2088409 (Chunk099.certs.map (·.1)) 2096071 = true := by
  decide +kernel
private theorem seg100 : segB 2096071 (Chunk100.certs.map (·.1)) 2097133 = true := by
  decide +kernel

/-- The primes increase strictly from above `0` to `2097133`. -/
theorem primes_seg : Seg 0 primes 2097133 := by
  simp only [primes, certs_def, List.map_append]
  exact (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((seg_of_segB seg000).append (seg_of_segB seg001)).append (seg_of_segB seg002)).append (seg_of_segB seg003)).append (seg_of_segB seg004)).append (seg_of_segB seg005)).append (seg_of_segB seg006)).append (seg_of_segB seg007)).append (seg_of_segB seg008)).append (seg_of_segB seg009)).append (seg_of_segB seg010)).append (seg_of_segB seg011)).append (seg_of_segB seg012)).append (seg_of_segB seg013)).append (seg_of_segB seg014)).append (seg_of_segB seg015)).append (seg_of_segB seg016)).append (seg_of_segB seg017)).append (seg_of_segB seg018)).append (seg_of_segB seg019)).append (seg_of_segB seg020)).append (seg_of_segB seg021)).append (seg_of_segB seg022)).append (seg_of_segB seg023)).append (seg_of_segB seg024)).append (seg_of_segB seg025)).append (seg_of_segB seg026)).append (seg_of_segB seg027)).append (seg_of_segB seg028)).append (seg_of_segB seg029)).append (seg_of_segB seg030)).append (seg_of_segB seg031)).append (seg_of_segB seg032)).append (seg_of_segB seg033)).append (seg_of_segB seg034)).append (seg_of_segB seg035)).append (seg_of_segB seg036)).append (seg_of_segB seg037)).append (seg_of_segB seg038)).append (seg_of_segB seg039)).append (seg_of_segB seg040)).append (seg_of_segB seg041)).append (seg_of_segB seg042)).append (seg_of_segB seg043)).append (seg_of_segB seg044)).append (seg_of_segB seg045)).append (seg_of_segB seg046)).append (seg_of_segB seg047)).append (seg_of_segB seg048)).append (seg_of_segB seg049)).append (seg_of_segB seg050)).append (seg_of_segB seg051)).append (seg_of_segB seg052)).append (seg_of_segB seg053)).append (seg_of_segB seg054)).append (seg_of_segB seg055)).append (seg_of_segB seg056)).append (seg_of_segB seg057)).append (seg_of_segB seg058)).append (seg_of_segB seg059)).append (seg_of_segB seg060)).append (seg_of_segB seg061)).append (seg_of_segB seg062)).append (seg_of_segB seg063)).append (seg_of_segB seg064)).append (seg_of_segB seg065)).append (seg_of_segB seg066)).append (seg_of_segB seg067)).append (seg_of_segB seg068)).append (seg_of_segB seg069)).append (seg_of_segB seg070)).append (seg_of_segB seg071)).append (seg_of_segB seg072)).append (seg_of_segB seg073)).append (seg_of_segB seg074)).append (seg_of_segB seg075)).append (seg_of_segB seg076)).append (seg_of_segB seg077)).append (seg_of_segB seg078)).append (seg_of_segB seg079)).append (seg_of_segB seg080)).append (seg_of_segB seg081)).append (seg_of_segB seg082)).append (seg_of_segB seg083)).append (seg_of_segB seg084)).append (seg_of_segB seg085)).append (seg_of_segB seg086)).append (seg_of_segB seg087)).append (seg_of_segB seg088)).append (seg_of_segB seg089)).append (seg_of_segB seg090)).append (seg_of_segB seg091)).append (seg_of_segB seg092)).append (seg_of_segB seg093)).append (seg_of_segB seg094)).append (seg_of_segB seg095)).append (seg_of_segB seg096)).append (seg_of_segB seg097)).append (seg_of_segB seg098)).append (seg_of_segB seg099)).append (seg_of_segB seg100))

/-- ★ The residue-system primes increase strictly. -/
theorem primes_strict : primes.Pairwise (· < ·) := primes_seg.2.2

/-- ★ An index is determined by its prime. -/
theorem primes_getD_inj : ∀ i < 50064, ∀ k < 50064,
    primes.getD i 0 = primes.getD k 0 → i = k := by
  intro i hi k hk h
  have hn : primes.Nodup := primes_strict.imp (fun h => ne_of_lt h)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (primes_length ▸ hi), List.getElem?_eq_getElem (primes_length ▸ hk)] at h
  exact (hn.getElem_inj_iff).mp h

#verify_clean primes_seg
#verify_clean primes_getD_inj

end FormalRV.Shor.Witness.RSA2048ResidueL16
