(* The module Distinct of a residue system's witness: the primes strictly increase, chunk by chunk
   (`ResidueSystem.segB`), so an index is determined by its prime. *)

open Residue_system

let text (s : t) : string =
  let b = Buffer.create 16384 in
  let name = s.name and ns = namespace s and count = count s in
  let last = Array.length s.chunks - 1 in
  Printf.bprintf b "import %s.Primes\nimport FormalRV.Shor.Witness.ResidueSystem\n\n" ns;
  Printf.bprintf b
    "/-! # RSA-2048 residue system `%s`: the %d primes are pairwise distinct\n\n\
     Each chunk increases strictly above the last prime of the chunk before it (`segB`, one kernel walk\n\
     per chunk) and the segments concatenate (`Seg.append`), so the primes increase strictly and an\n\
     index is determined by its prime (`primes_getD_inj`). -/\n\n\
     namespace %s\n\n\
     open FormalRV.Shor.Witness\n\n"
    name count ns;
  Array.iteri
    (fun i _ ->
      Printf.bprintf b
        "private theorem seg%03d : segB %d (%s.certs.map (·.1)) %d = true := by\n  decide +kernel\n" i
        (if i = 0 then 0 else last_prime s (i - 1))
        (chunk_name i) (last_prime s i))
    s.chunks;
  let rec chain i =
    if i = 0 then "(seg_of_segB seg000)"
    else Printf.sprintf "(%s.append (seg_of_segB seg%03d))" (chain (i - 1)) i
  in
  Printf.bprintf b
    "\n\
     /-- The primes increase strictly from above `0` to `%d`. -/\n\
     theorem primes_seg : Seg 0 primes %d := by\n\
    \  simp only [primes, certs_def, List.map_append]\n\
    \  exact %s\n\n"
    (last_prime s last) (last_prime s last) (chain last);
  Printf.bprintf b
    "/-- The residue-system primes increase strictly. -/\n\
     theorem primes_strict : primes.Pairwise (· < ·) := primes_seg.2.2\n\n\
     /-- An index is determined by its prime. -/\n\
     theorem primes_getD_inj : ∀ i < %d, ∀ k < %d,\n\
    \    primes.getD i 0 = primes.getD k 0 → i = k := by\n\
    \  intro i hi k hk h\n\
    \  have hn : primes.Nodup := primes_strict.imp (fun h => ne_of_lt h)\n\
    \  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,\n\
    \    List.getElem?_eq_getElem (primes_length ▸ hi),\n\
    \    List.getElem?_eq_getElem (primes_length ▸ hk)] at h\n\
    \  exact (hn.getElem_inj_iff).mp h\n\n\
     #verify_clean primes_seg\n\
     #verify_clean primes_getD_inj\n\n\
     end %s\n"
    count count ns;
  Buffer.contents b
