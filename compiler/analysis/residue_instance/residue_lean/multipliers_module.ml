(* The module Multipliers of a residue system's witness: the rows of the window products and the windowed prime
   condition, by kernel gcds of a chunk's size (row bases by `pmAux`); no window straddles `mx`. *)

open Residue_instance
open Residue_system

let opening b (s : t) : unit =
  let { w1; windows; mx; m; _ } = s.point and name = s.name and ns = namespace s in
  Printf.bprintf b
    "import %s.Primes\n\
     import FormalRV.Shor.Witness.RSA2048BaseH\n\
     import FormalRV.Shor.Witness.WindowProducts\n\
     import FormalRV.Shor.Witness.ResidueSystem\n\
     import FormalRV.Verifier.ProofGate\n\n"
    ns;
  Printf.bprintf b
    "/-! # RSA-2048 residue system `%s`: the window products and the prime condition\n\n\
     The exponentiation is `g^x * h^y mod N` with `g = 5`, `x` of `mx = %d` bits, `y` of `my = %d`\n\
     bits and `h = RSA2048Residue.baseH = g^(-d) mod N`. Loop 1 reads the exponent word in `W1 = %d`\n\
     windows of `w1 = %d` bits; no window straddles `mx` (`%d ∣ %d`), so row `j` is the powers of one\n\
     base `winBase j`, computed by square-and-multiply (`pmAux`). The windowed prime condition\n\
     `Nat.Coprime (∏ primes) (winRow j)` is checked by one kernel gcd for each chunk of primes and group of\n\
     rows: the chunk's product against the rows' product reduced by it (`coprime_prod_of_gcd_mod`). -/\n\n\
     namespace %s\n\n\
     open FormalRV.Shor.Witness\n\
     open FormalRV.Shor.Witness.RSA2048Residue (baseH)\n\n"
    name mx (m - mx) windows w1 w1 mx ns

(* the base of each row of window products, and the product of a row *)
let rows b (s : t) : unit =
  let { w1; mx; m; _ } = s.point in
  let jg = mx / w1 in
  Printf.bprintf b
    "/-- The base of window row `j`: `5^(2^(%dj)) mod N` below `mx` (`j < %d`), and\n\
     `h^(2^(%dj - %d)) mod N` from there on. -/\n\
     def winBase (j : ℕ) : ℕ :=\n\
    \  if j < %d then pmAux (j * %d + 1) (5 %% RSA2048.N) (2 ^ (j * %d)) RSA2048.N 1 %% RSA2048.N\n\
    \  else pmAux (j * %d - %d + 1) (baseH %% RSA2048.N) (2 ^ (j * %d - %d)) RSA2048.N 1 %% RSA2048.N\n\n"
    w1 jg w1 mx jg w1 w1 w1 mx w1 mx;
  Printf.bprintf b
    "theorem winBase_eq (j : ℕ) :\n\
    \    winBase j = if j < %d then 5 ^ (2 ^ (j * %d)) %% RSA2048.N\n\
    \      else baseH ^ (2 ^ (j * %d - %d)) %% RSA2048.N := by\n\
    \  unfold winBase\n\
    \  split_ifs\n\
    \  · exact pmAux_eq _ _ _ _ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))\n\
    \  · exact pmAux_eq _ _ _ _ (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))\n\n"
    jg w1 w1 mx;
  Printf.bprintf b
    "/-- The product of the %d values of window row `j`. -/\n\
     def winRow (j : ℕ) : ℕ :=\n\
    \  ((List.range %d).map fun a => winBase j ^ (a %% 2 ^ min %d (%d - j * %d)) %% RSA2048.N).prod\n\n"
    (pow2 w1) (pow2 w1) w1 m w1

(* The rows are checked in groups of [row_group], each its own `decide`: one check over every row exceeds the kernel's
   memory at W1 = 506.  No gcd is longer than a chunk's product, because a checker without a fast gcd needs hours for
   one of the full product's length. *)
let row_group = 23

let condition b (s : t) : unit =
  let windows = s.point.windows in
  Printf.bprintf b
    "/-- The product of each chunk's primes. -/\nprivate def chunkProds : List ℕ := [\n  %s]\n\n"
    (each_chunk s ",\n  " (fun i -> Printf.sprintf "(%s.certs.map (·.1)).prod" (chunk_name i)));
  let ngroups = (windows + row_group - 1) / row_group in
  let gcds rows =
    Printf.sprintf
      "chunkProds.all\n    (fun c => Nat.gcd c (((List.range' %s).map winRow).prod %% c) == 1) = true" rows
  in
  for g = 0 to ngroups - 1 do
    let lo = g * row_group in
    Printf.bprintf b "private theorem window_g%02d : %s := by\n  decide +kernel\n\n" g
      (gcds (Printf.sprintf "%d %d" lo (min windows (lo + row_group) - lo)))
  done;
  Printf.bprintf b
    "/-- The windowed prime condition, checked in groups of %d rows. -/\n\
     theorem window_condition : ∀ j < %d, Nat.Coprime primes.prod (winRow j) := by\n\
    \  have hprod : primes.prod = chunkProds.prod := by\n\
    \    simp only [primes, certs_def, chunkProds, List.map_append, List.prod_append, List.prod_cons,\n\
    \      List.prod_nil, Nat.mul_one, Nat.mul_assoc]\n\
    \  have hrow {lo n j : ℕ} (h : %s)\n\
    \      (hj : lo ≤ j ∧ j < lo + n) : Nat.Coprime chunkProds.prod (winRow j) :=\n\
    \    coprime_prod_of_gcd_mod h (List.mem_map_of_mem (List.mem_range'_1.mpr hj))\n\
    \  intro j hj\n\
    \  rw [hprod]\n"
    row_group windows (gcds "lo n");
  for g = 0 to ngroups - 2 do
    Printf.bprintf b "  by_cases h%02d : j < %d\n  · exact hrow window_g%02d (by omega)\n" g
      ((g + 1) * row_group)
      g
  done;
  Printf.bprintf b "  exact hrow window_g%02d (by omega)\n\n" (ngroups - 1)

let products b (s : t) : unit =
  let { w1; windows; mx; m; _ } = s.point and ns = namespace s and count = count s in
  Printf.bprintf b
    "/-- A window product is the corresponding power of its row's base. -/\n\
     theorem winProd_eq_winBase_pow (j a : ℕ) :\n\
    \    winProd 5 baseH RSA2048.N %d %d %d j a =\n\
    \      winBase j ^ (a %% 2 ^ min %d (%d - j * %d)) %% RSA2048.N := by\n\
    \  have hN : 1 < RSA2048.N := lt_of_lt_of_le (by norm_num) RSA2048.size_clauses.2.2.1\n\
    \  rw [winBase_eq]\n\
    \  split_ifs with hj\n\
    \  · rw [winProd_of_le (N := RSA2048.N) (w := %d) (mx := %d) (j := j) 5 baseH %d a hN\n\
    \        (show (j + 1) * %d ≤ %d by omega), show min %d (%d - j * %d) = %d by omega]\n\
    \  · rw [winProd_of_ge (N := RSA2048.N) (w := %d) (mx := %d) (j := j) 5 baseH %d a hN\n\
    \      (show %d ≤ j * %d by omega)]\n\n"
    w1 mx m w1 m w1 w1 mx m w1 mx w1 m w1 w1 w1 mx m mx w1;
  Printf.bprintf b
    "/-- No residue-system prime divides a window product. -/\n\
     theorem winProd_mod_ne_zero : ∀ i < %d, ∀ j < %d, ∀ a < %d,\n\
    \    winProd 5 baseH RSA2048.N %d %d %d j a %% primes.getD i 0 ≠ 0 := by\n\
    \  intro i hi j hj a ha h0\n\
    \  have hrow : winProd 5 baseH RSA2048.N %d %d %d j a ∣ winRow j := by\n\
    \    rw [winProd_eq_winBase_pow]\n\
    \    unfold winRow\n\
    \    exact List.dvd_prod (List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩)\n\
    \  have h := Nat.dvd_gcd (primes_dvd_prod i hi) ((Nat.dvd_of_mod_eq_zero h0).trans hrow)\n\
    \  rw [window_condition j hj] at h\n\
    \  exact (prime_and_order i hi).1.one_lt.ne' (Nat.dvd_one.mp h)\n\n\
     #verify_clean winBase_eq\n\
     #verify_clean window_condition\n\
     #verify_clean winProd_eq_winBase_pow\n\
     #verify_clean winProd_mod_ne_zero\n\n\
     end %s\n"
    count windows (pow2 w1) w1 mx m w1 mx m ns

let text (s : t) : string =
  let b = Buffer.create 16384 in
  opening b s;
  rows b s;
  condition b s;
  products b s;
  Buffer.contents b
