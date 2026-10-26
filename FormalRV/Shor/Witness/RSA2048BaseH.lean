import FormalRV.Shor.Witness.RSA2048
import FormalRV.Verifier.ProofGate

/-! # The second base of the RSA-2048 witness's Ekerå–Håstad exponentiation

`h = g^(-d) mod N` for the witness `RSA2048` (`g = 5`, `d = ehD`): the instance relation
`g^d · h ≡ 1 (mod N)` (`baseH_rel`) is the `requires` conjunct `powMod(baseG, ehLogD, modN) * baseH
% modN = 1` of every RSA-2048 instance of Gidney 2025's program, whatever its residue system. -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FormalRV.Shor.Witness.RSA2048Residue

open FormalRV.Shor.Witness

/-- `h = 5^(-d) mod N`, the second base of the Ekera-Hastad exponentiation. -/
def baseH : ℕ := 830745351395564156209681635657445720660609335721279888783167226508529014634472686819921399197689498791069922293929226660201447886063883187197810972307334892106891405486659546023722931519212823063631096609907316731060506517125699333126202242246823099601433169564086370895879803217377092378913360808975033550551567083441474742136016343642336653397797601436831529455385571587949106487898161700365049027710591999411620447711426179732882835732957765355417277404908126514660325593005326397222069748721774271883131579972033371298744306549680823577899426499113467278538136077726355640375370838393630477531180501248955582546

/-- The instance relation `g^d * h ≡ 1 (mod N)`: the `requires` conjunct
`powMod(baseG, ehLogD, modN) * baseH % modN = 1`. -/
theorem baseH_rel : RSA2048.g ^ RSA2048.ehD % RSA2048.N * baseH % RSA2048.N = 1 := by
  have hd : RSA2048.ehD < 2 ^ RSA2048.ehM := RSA2048.size_clauses.1
  have h1 : pmAux RSA2048.ehM (RSA2048.g % RSA2048.N) RSA2048.ehD RSA2048.N 1 % RSA2048.N * baseH %
      RSA2048.N = 1 := by decide +kernel
  rwa [pmAux_eq _ _ _ _ hd] at h1

#verify_clean baseH_rel

end FormalRV.Shor.Witness.RSA2048Residue
