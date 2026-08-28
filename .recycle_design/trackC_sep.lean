-- TRACK C separation probe: does Gidney-2025's carried GE2021 dependency
-- touch the GE2021 CIRCUIT column at all?
-- We import ONLY the analysis capstone. If the circuit were needed, this fails.
import FormalRV.Audit.GidneyEkera2021.Capstone.EkeraHastad

open FormalRV.Audit.GidneyEkera2021.EkeraHastad

-- the exact decl Gidney2025/MainTheorem.lean:64 opens and :53 imports for
#check @ge2021_ekera_hastad_amplified
#print axioms ge2021_ekera_hastad_amplified
#check @ge2021_ekera_hastad_per_run
#print axioms ge2021_ekera_hastad_per_run
