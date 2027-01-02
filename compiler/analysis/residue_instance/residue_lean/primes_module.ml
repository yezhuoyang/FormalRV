(* The module Primes of a residue system's witness: the concatenated certificates, the primes and their primitive roots,
   the bounds of the primes, Fermat, and the bounds of their product. *)

open Residue_instance
open Residue_system

let opening b (s : t) : unit =
  let { windows; ell; f; _ } = s.point and name = s.name and ns = namespace s and count = count s in
  Printf.bprintf b
    "import FormalRV.Shor.Witness.RSA2048\n\
     %s\n\
     import FormalRV.Verifier.ProofGate\n\
     import Mathlib.Tactic.IrreducibleDef\n\n"
    (each_chunk s "\n" (fun i -> Printf.sprintf "import %s.%s" ns (chunk_name i)));
  Printf.bprintf b
    "/-! # RSA-2048 residue system `%s`: the %d primes and their primitive roots\n\n\
     %s\n\n\
     `certs` concatenates the Lucas-certificate chunks; `primes` and `gens` are its first two columns.\n\
     Proved here, for every `i < %d`: `primes[i]` is prime and `gens[i]` has order `primes[i] - 1`, the\n\
     %d-bit bounds and Fermat; for `L = ∏ primes`: `N ^ %d ≤ L` and `2 ^ %d * |L bmod N| < N`. -/\n\n"
    name count (origin s) count ell windows f;
  Printf.bprintf b
    "set_option maxHeartbeats 0\n\
     set_option maxRecDepth 200000\n\n\
     namespace %s\n\n\
     open FormalRV.Shor.Witness\n\n"
    ns;
  Printf.bprintf b
    "/-- All Lucas certificates, ascending; irreducible, so proofs evaluate one chunk at a time. -/\n\
     irreducible_def certs : List (ℕ × ℕ × List ℕ × List ℕ) :=\n\
    \  %s\n\n"
    (each_chunk s " ++\n    " (fun i -> chunk_name i ^ ".certs"))

(* the certificates, chunk after chunk, and what holds of each *)
let certificates b (s : t) : unit =
  let ell = s.point.ell and count = count s in
  Printf.bprintf b
    "/-- The residue-system primes. -/\n\
     def primes : List ℕ := certs.map (·.1)\n\n\
     /-- Their least primitive roots. -/\n\
     def gens : List ℕ := certs.map (·.2.1)\n\n";
  Array.iteri
    (fun i chunk ->
      Printf.bprintf b "private theorem len%03d : %s.certs.length = %d := by decide +kernel\n" i
        (chunk_name i) (List.length chunk);
      Printf.bprintf b
        "private theorem bnd%03d : (%s.certs.map (·.1)).all\n\
        \    (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ %d)) = true := by decide +kernel\n"
        i (chunk_name i) ell)
    s.chunks;
  Printf.bprintf b
    "\n\
     /-- Every certificate passes `lucas2 %d`. -/\n\
     theorem certs_all_lucas2 : certs.all (fun t => lucas2 %d t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by\n\
    \  simp only [certs_def, List.all_append, %s, Bool.and_self]\n\n"
    (ell + 1) (ell + 1)
    (each_chunk s ", " (fun i ->
         Printf.sprintf "%s.%s_ok" (chunk_name i) (String.lowercase_ascii (chunk_name i))));
  Printf.bprintf b
    "theorem certs_length : certs.length = %d := by\n  simp only [certs_def, List.length_append, %s]\n\n"
    count
    (each_chunk s ", " (fun i -> Printf.sprintf "len%03d" i))

(* the two columns of the certificates: the primes and their primitive roots *)
let columns b (s : t) : unit =
  let ell = s.point.ell and count = count s in
  Printf.bprintf b
    "theorem primes_length : primes.length = %d := by simp [primes, certs_length]\n\n\
     theorem gens_length : gens.length = %d := by simp [gens, certs_length]\n\n"
    count count;
  Printf.bprintf b
    "theorem primes_getD (i : ℕ) (hi : i < %d) :\n\
    \    primes.getD i 0 = (certs[i]'(certs_length ▸ hi)).1 := by\n\
    \  simp [primes, List.getD_eq_getElem?_getD, certs_length, hi]\n\n\
     theorem gens_getD (i : ℕ) (hi : i < %d) :\n\
    \    gens.getD i 0 = (certs[i]'(certs_length ▸ hi)).2.1 := by\n\
    \  simp [gens, List.getD_eq_getElem?_getD, certs_length, hi]\n\n"
    count count;
  Printf.bprintf b
    "/-- Every prime is prime and every generator is a primitive root. -/\n\
     theorem prime_and_order : ∀ i < %d, (primes.getD i 0).Prime ∧\n\
    \    orderOf ((gens.getD i 0 : ℕ) : ZMod (primes.getD i 0)) = primes.getD i 0 - 1 := by\n\
    \  intro i hi\n\
    \  rw [primes_getD i hi, gens_getD i hi]\n\
    \  exact lucas2_spec (List.all_eq_true.mp certs_all_lucas2 _ (List.getElem_mem _))\n\n"
    count;
  Printf.bprintf b
    "theorem primes_all_%dbit : primes.all (fun p => decide (2 ≤ p) && decide (p ≤ 2 ^ %d)) = true := by\n\
    \  simp only [primes, certs_def, List.map_append, List.all_append, %s, Bool.and_self]\n\n"
    ell ell
    (each_chunk s ", " (fun i -> Printf.sprintf "bnd%03d" i));
  Printf.bprintf b
    "/-- The %d-bit bounds: `2 ≤ p_i`, `p_i - 1 < 2^%d`, `p_i ≤ 2^%d`. -/\n\
     theorem primes_bounds : ∀ i < %d,\n\
    \    2 ≤ primes.getD i 0 ∧ primes.getD i 0 - 1 < 2 ^ %d ∧ primes.getD i 0 ≤ 2 ^ %d := by\n\
    \  intro i hi\n\
    \  have hmem : primes.getD i 0 ∈ primes := by\n\
    \    have : primes.getD i 0 = primes[i]'(primes_length ▸ hi) := by\n\
    \      simp [List.getD_eq_getElem?_getD, primes_length, hi]\n\
    \    rw [this]; exact List.getElem_mem _\n\
    \  have h := List.all_eq_true.mp primes_all_%dbit _ hmem\n\
    \  simp only [Bool.and_eq_true, decide_eq_true_eq] at h\n\
    \  refine ⟨h.1, ?_, h.2⟩\n\
    \  have : (2 : ℕ) ^ %d = %d := by norm_num\n\
    \  omega\n\n"
    ell ell ell count ell ell ell ell (pow2 ell);
  Printf.bprintf b
    "/-- Fermat: `g_i ^ (p_i - 1) %% p_i = 1`. -/\n\
     theorem gens_fermat : ∀ i < %d,\n\
    \    gens.getD i 0 ^ (primes.getD i 0 - 1) %% primes.getD i 0 = 1 := by\n\
    \  intro i hi\n\
    \  obtain ⟨hp, hg⟩ := prime_and_order i hi\n\
    \  have h : ((gens.getD i 0 ^ (primes.getD i 0 - 1) : ℕ) : ZMod (primes.getD i 0)) =\n\
    \      ((1 : ℕ) : ZMod (primes.getD i 0)) := by\n\
    \    rw [Nat.cast_pow, Nat.cast_one, ← hg]; exact pow_orderOf_eq_one _\n\
    \  rw [ZMod.natCast_eq_natCast_iff'] at h\n\
    \  rw [h, Nat.mod_eq_of_lt hp.one_lt]\n\n"
    count;
  Printf.bprintf b
    "/-- Every prime divides the product. -/\n\
     theorem primes_dvd_prod : ∀ i < %d, primes.getD i 0 ∣ primes.prod := by\n\
    \  intro i hi\n\
    \  have : primes.getD i 0 = primes[i]'(primes_length ▸ hi) := by\n\
    \    simp [List.getD_eq_getElem?_getD, primes_length, hi]\n\
    \  rw [this]; exact List.dvd_prod (List.getElem_mem _)\n\n"
    count

let product b (s : t) : unit =
  let { windows; f; _ } = s.point in
  Printf.bprintf b
    "/-- The residue-system size: `∏ P ≥ N ^ W1`, one kernel comparison over the chunk products. -/\n\
     theorem prod_bound : RSA2048.N ^ %d ≤ primes.prod := by\n\
    \  simp only [primes, certs_def, List.map_append, List.prod_append]\n\
    \  decide +kernel\n\n"
    windows;
  Printf.bprintf b
    "/-- `∏ P mod N`, one kernel computation over the chunk products. -/\n\
     theorem prod_mod_N : primes.prod %% RSA2048.N =\n\
    \    %s := by\n\
    \  simp only [primes, certs_def, List.map_append, List.prod_append]\n\
    \  decide +kernel\n\n"
    (Z.to_string s.product);
  Printf.bprintf b
    "/-- The modular deviation: `2 ^ %d * |∏ P bmod N| < N`, the balanced residue written as the\n\
     program's `bmodAbs(u, nMod)` body: the `requires` conjunct `2^f * bmodAbs(resProd(P), modN) < modN`. -/\n\
     theorem deviation_bound :\n\
    \    2 ^ %d * (if primes.prod %% RSA2048.N < (RSA2048.N + 1) / 2 then primes.prod %% RSA2048.N\n\
    \      else RSA2048.N - primes.prod %% RSA2048.N) < RSA2048.N := by\n\
    \  rw [prod_mod_N]\n\
    \  decide +kernel\n\n"
    f f

let text (s : t) : string =
  let b = Buffer.create 65536 in
  opening b s;
  certificates b s;
  columns b s;
  product b s;
  List.iter
    (fun t -> Printf.bprintf b "#verify_clean %s\n" t)
    [
      "certs_all_lucas2";
      "certs_length";
      "prime_and_order";
      "primes_bounds";
      "gens_fermat";
      "primes_dvd_prod";
      "prod_bound";
      "prod_mod_N";
      "deviation_bound";
    ];
  Printf.bprintf b "\nend %s\n" (namespace s);
  Buffer.contents b
