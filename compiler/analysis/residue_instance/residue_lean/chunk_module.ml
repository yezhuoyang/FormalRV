(* A module of Lucas certificates of a residue system's witness: `lucas2 (ell + 1)` checked by `decide +kernel`, for as
   many certificates as the list literal elaborates in a default thread stack. *)

open Residue_system

(* the module of chunk [i] *)
let text (s : t) (i : int) : string =
  let ell = s.point.ell and ns = namespace s and module_name = chunk_name i in
  let certificates = s.chunks.(i) in
  let checked = String.lowercase_ascii module_name in
  let b = Buffer.create 65536 in
  let lo = Array.fold_left (fun n c -> n + List.length c) 0 (Array.sub s.chunks 0 i) in
  let hi = lo + List.length certificates - 1 in
  let spaced text = String.concat ", " (String.split_on_char ',' text) in
  Printf.bprintf b "import FormalRV.Shor.Witness.TrialLucas\nimport FormalRV.Verifier.ProofGate\n\n";
  Printf.bprintf b
    "/-! # RSA-2048 residue system `%s`, Lucas certificates %d .. %d\n\n\
     %s\n\
     Each entry is `(p, a, fs, ds)`: a %d-bit prime `p`, its least primitive root `a`, the prime\n\
     factors `fs` of `p - 1` with multiplicity and their distinct values `ds`. -/\n\n"
    s.name lo hi (origin s) ell;
  Printf.bprintf b "set_option maxHeartbeats 0\nset_option maxRecDepth 200000\n\nnamespace %s.%s\n\n" ns
    module_name;
  Printf.bprintf b "open FormalRV.Shor.Witness\n\ndef certs : List (ℕ × ℕ × List ℕ × List ℕ) := [\n";
  List.iteri
    (fun j c ->
      Printf.bprintf b "  (%d, %d, %s, %s)%s\n" c.prime c.root (spaced c.factors) (spaced c.distinct)
        (if lo + j = hi then "]" else ","))
    certificates;
  Printf.bprintf b
    "\n\
     /-- every certificate of this chunk passes `lucas2 %d` -/\n\
     theorem %s_ok : certs.all (fun t => lucas2 %d t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by\n\
    \  decide +kernel\n\n\
     #verify_clean %s_ok\n\n\
     end %s.%s\n"
    (ell + 1) checked (ell + 1) checked ns module_name;
  Buffer.contents b
