(* The module Logs of a residue system's witness: the window discrete-log table `dwT` and its law. *)

open Residue_instance
open Residue_system

let text (s : t) : string =
  let { w1; windows; mx; m; _ } = s.point and name = s.name and ns = namespace s and count = count s in
  let b = Buffer.create 16384 in
  let q = pow2 w1 in
  let wp = Printf.sprintf "winProd 5 baseH RSA2048.N %d %d %d" w1 mx m in
  let add = Buffer.add_string b in
  Printf.bprintf b
    "import %s.Multipliers\n\
     import FormalRV.Shor.Witness.ResidueSystem\n\
     import FormalRV.Verifier.ProofGate\n\n"
    ns;
  Printf.bprintf b
    "/-! # RSA-2048 residue system `%s`: the window discrete-log table\n\n\
     For every prime and window product a discrete log base the prime's primitive root exists\n\
     (`exists_log`); `dwT` picks one by `Classical.choose`, indexed `(i * %d + j) * %d + a`, and\n\
     `dwT_law` is the `requires` table law. -/\n\n\
     namespace %s\n\n\
     open FormalRV.Shor.Witness\n\
     open FormalRV.Shor.Witness.RSA2048Residue (baseH)\n\n"
    name windows q ns;
  (* the prime, window and address of table entry n *)
  let pi_ n = Printf.sprintf "%s / %d / %d" n q windows in
  let wj n = Printf.sprintf "%s / %d %% %d" n q windows in
  let wa n = Printf.sprintf "%s %% %d" n q in
  let lawn n e =
    Printf.sprintf
      "%s < primes.getD (%s) 0 - 1 ∧\n\
      \      gens.getD (%s) 0 ^ %s %% primes.getD (%s) 0 =\n\
      \        %s (%s) (%s) %%\n\
      \          primes.getD (%s) 0"
      e (pi_ n) (pi_ n) e (pi_ n) wp (wj n) (wa n) (pi_ n)
  in
  add
    (Printf.sprintf "theorem dw_exists (n : ℕ) : ∃ e, %s < %d →\n    %s := by\n" (pi_ "n") count
       (lawn "n" "e"));
  add
    (Printf.sprintf
       "  by_cases h : %s < %d\n\
       \  · obtain ⟨hp, hg⟩ := prime_and_order _ h\n\
       \    obtain ⟨e, he, hpow⟩ := exists_log hp hg\n\
       \      (winProd_mod_ne_zero _ h (%s) (Nat.mod_lt _ (by norm_num)) (%s)\n\
       \        (Nat.mod_lt _ (by norm_num)))\n\
       \    exact ⟨e, fun _ => ⟨he, hpow⟩⟩\n\
       \  · exact ⟨0, fun h' => absurd h' h⟩\n\n"
       (pi_ "n") count (wj "n") (wa "n"));
  Printf.bprintf b
    "/-- The window discrete-log table, entry `(i * %d + j) * %d + a` for prime `i`, window `j`,\n\
     address `a` (the program's `DLW[(i*W1 + j)*2^w1 + a]`). -/\n\
     noncomputable def dwT (n : ℕ) : ℕ := Classical.choose (dw_exists n)\n\n"
    windows q;
  (* the same law at the long index of `dwT_law`, one term a line *)
  let law_at ix e =
    Printf.sprintf
      "%s <\n\
      \        primes.getD (%s) 0 - 1 ∧\n\
      \      gens.getD (%s) 0 ^ %s %%\n\
      \          primes.getD (%s) 0 =\n\
      \        %s (%s)\n\
      \            (%s) %%\n\
      \          primes.getD (%s) 0"
      e (pi_ ix) (pi_ ix) e (pi_ ix) wp (wj ix) (wa ix) (pi_ ix)
  in
  let ix = Printf.sprintf "((i * %d + j) * %d + a)" windows q in
  let d = Printf.sprintf "dwT %s" ix in
  add
    (Printf.sprintf
       "/-- The window table law. -/\n\
        theorem dwT_law : ∀ i < %d, ∀ j < %d, ∀ a < %d,\n\
       \    %s < primes.getD i 0 - 1 ∧\n\
       \      gens.getD i 0 ^ %s %% primes.getD i 0 =\n\
       \        %s j a %% primes.getD i 0 := by\n\
       \  intro i hi j hj a ha\n"
       count windows q d d wp);
  add
    (Printf.sprintf
       "  have hdiv : %s = i := by omega\n\
       \  have hwin : %s = j := by omega\n\
       \  have hmod : %s = a := by omega\n"
       (pi_ ix) (wj ix) (wa ix));
  add
    (Printf.sprintf
       "  have hspec : %s :=\n    Classical.choose_spec (dw_exists %s) (by rw [hdiv]; exact hi)\n"
       (law_at ix d) ix);
  add
    (Printf.sprintf
       "  generalize %s = e at hspec ⊢\n\
       \  rw [hdiv, hwin, hmod] at hspec\n\
       \  exact hspec\n\n\
        #verify_clean dwT_law\n\n\
        end %s\n"
       d ns);
  Buffer.contents b
