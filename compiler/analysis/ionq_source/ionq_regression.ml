(* The regression on small fields and on secp256k1. *)

open Ionq_interp
open Ionq_fields
open Ionq_inplace
open Ionq_statistics

let regression () =
  (* 1. Small field 2^10 - 3: sampled pairs of 10-bit values, canonical or not, and every value
     for the negation. *)
  let f = small in
  let phase_failures = ref 0 in
  let top = (1 lsl f.n) - 1 in
  for x = 0 to top do
    for k = 0 to 7 do
      let y = ((x * 37) + (k * 43) + (k * k)) land top in
      let seed = 1 + (((x * 7) + y) mod 5) in
      let s, ok = check_add f seed (z x) (z y) in
      if (not ok) && sign s = -1 then incr phase_failures;
      ignore (check_sub f seed (z x) (z y))
    done
  done;
  require "a truncated comparison fails on some small input" (!phase_failures > 0);
  for y = 0 to top do
    for seed = 1 to 2 do
      ignore (check_neg f seed (z y))
    done
  done;
  (* On canonical inputs outside the failure sets the small circuits are the exact operations. *)
  let p = prime f in
  let exact = ref 0 in
  for x = 0 to Z.to_int p - 1 do
    for y = 0 to Z.to_int p - 1 do
      let r, ok = model_add f (z x) (z y) in
      if ok && Z.equal r (Z.rem (Z.add (z x) (z y)) p) then incr exact
    done
  done;
  require "most canonical small additions are exact" (4 * !exact > 3 * Z.to_int p * Z.to_int p);
  (* 2. The squarer, every input of 2 to 7 bits. *)
  for n = 2 to 7 do
    for x = 0 to (1 lsl n) - 1 do
      check_square n x (1 + x)
    done
  done;
  (* 3. The square-subtract on the field 2^20 - 3 against the integer model, and exact whenever
     the model drops no carry. *)
  let f = mid in
  let p = prime f in
  let exact = ref 0 and total = 600 in
  for seed = 1 to total do
    let x = random_below (two f.n) and y = random_below (two f.n) in
    ignore (check_square_sub f seed x y);
    let x = random_below p and y = random_below p in
    let _, r, _ = check_square_sub f seed x y in
    if !carried then begin
      require "a small square-subtraction that drops no carry is exact"
        (Z.equal r (Z.erem (Z.sub y (Z.mul x x)) p));
      incr exact
    end
  done;
  require "some small square-subtractions drop no carry" (!exact > 0);
  (* 4. The in-place multiplication and division on the fields 2^10 - 3 and 2^20 - 3 against the
     integer models; a run whose record stays in its registers and that drops no carry is the
     exact field operation. *)
  List.iter
    (fun (f, g, runs) ->
      let p = prime f in
      let recorded = ref 0 and exact = ref 0 in
      for seed = 1 to runs do
        let x = Z.succ (random_below (Z.pred p)) and y = random_below p in
        List.iter
          (fun mul ->
            let _, good, r, a_left, _, _, _ = check_inplace f g seed ~mul x y in
            if good then begin
              incr recorded;
              if !carried && Z.sign a_left = 0 then begin
                let want = if mul then Z.rem (Z.mul y x) p else Z.rem (Z.mul y (Z.invert x p)) p in
                require "an in-place multiplication that drops no carry is exact" (Z.equal r want);
                incr exact
              end
            end)
          [ false; true ]
      done;
      require "some small records stay in their registers" (!recorded > runs / 4 && !exact > 0))
    [ (small, gcd_small, 200); (mid, gcd_mid, 100) ];
  (* 5. secp256k1: random canonical inputs; the approximations fail with probability below
     2^-26, so every sampled case must be the exact field operation with a clean phase. *)
  let f = secp in
  let p = prime f in
  let tof_add = ref 0 and tof_sub = ref 0 and tof_neg = ref 0 and tof_sq = ref 0 in
  for seed = 1 to 12 do
    let x = random_below p and y = random_below p in
    let s, ok = check_add f seed x y in
    require "secp add exact" (ok && sign s = 1 && Z.equal (lane_y f s) (Z.rem (Z.add x y) p));
    tof_add := s.toffoli;
    let s = check_sub f seed x y in
    require "secp sub exact" (sign s = 1 && Z.equal (lane_y f s) (Z.erem (Z.sub y x) p));
    tof_sub := s.toffoli;
    let s = check_neg f seed y in
    require "secp neg exact" (Z.equal (lane_y f s) (Z.erem (Z.neg y) p));
    tof_neg := s.toffoli;
    let s, r, ok = check_square_sub f seed x y in
    require "secp square-subtract exact" (ok && sign s = 1 && Z.equal r (Z.erem (Z.sub y (Z.mul x x)) p));
    tof_sq := s.toffoli
  done;
  secp_gcd_cases "" gcd_secp;
  require "secp negation of zero" (Z.sign (lane_y f (check_neg f 7 Z.zero)) = 0);
  require "Toffolis of the modular operations" (!tof_add = 352 && !tof_sub = 480 && !tof_neg = 95);
  Printf.printf "ionq source: %d cases; Toffolis add %d, subtract %d, negate %d, square-subtract %d\n" !cases
    !tof_add !tof_sub !tof_neg !tof_sq
