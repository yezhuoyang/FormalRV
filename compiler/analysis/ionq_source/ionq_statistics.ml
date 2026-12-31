(* How often the approximations fail, on random inputs. *)

open Ionq_interp
open Ionq_fields
open Ionq_inplace

(* Failure rate of the in-place multiplication, from the integer models alone. *)

(* `runs` uniform pairs (x, y) with x nonzero: a run fails when the record leaves its registers or
   does not end at (1, 1), when the replay's value or its cleared register is wrong, or when a
   truncated phase comparison differs from its carry (counted in full, although such a branch
   keeps a sign only for one of the two measurement outcomes). *)
let failure_rate f g ~mul runs =
  let p = prime f in
  let record_fail = ref 0 and value_fail = ref 0 and phase_fail = ref 0 in
  for _ = 1 to runs do
    let x = Z.succ (random_below (Z.pred p)) and y = random_below p in
    let pairs, good = model_record f g x in
    if not good then incr record_fail
    else begin
      let r, a_left, ok = if mul then model_mul f g pairs y else model_div f g pairs y in
      let want = if mul then Z.rem (Z.mul y x) p else Z.rem (Z.mul y (Z.invert x p)) p in
      if Z.sign a_left <> 0 || not (Z.equal r want) then incr value_fail else if not ok then incr phase_fail
    end
  done;
  Printf.printf "%s: %d runs, record %d, value %d, phase %d\n%!"
    (if mul then "multiplication" else "division")
    runs !record_fail !value_fail !phase_fail

(* The Lean predicates of the recorded GCD (Failure/Window.DivOk, MulOk). *)

let gpar f g : Ionq_gcd_pred.par =
  {
    Ionq_gcd_pred.nb = f.n;
    kap = f.kap;
    del = f.del;
    tau = f.tau;
    k = f.c;
    pad = g.pad;
    tr = g.tr;
    ng = g.ng;
    nfix = g.nfix;
  }

(* One-sided Clopper-Pearson upper bound: the largest q with P(Bin(runs, q) <= fails) >= alpha,
   by bisection on the binomial distribution function in logarithms. *)
let cp_upper ~runs ~fails ~log_alpha =
  let n = float_of_int runs in
  let log_cdf q =
    let lq = log q and l1q = log1p (-.q) in
    let terms = Array.make (fails + 1) 0.0 in
    let lc = ref 0.0 in
    for i = 0 to fails do
      if i > 0 then lc := !lc +. log ((n -. float_of_int i +. 1.0) /. float_of_int i);
      terms.(i) <- !lc +. (float_of_int i *. lq) +. ((n -. float_of_int i) *. l1q)
    done;
    let m = Array.fold_left max neg_infinity terms in
    m +. log (Array.fold_left (fun acc t -> acc +. exp (t -. m)) 0.0 terms)
  in
  let lo = ref (float_of_int fails /. n) and hi = ref 1.0 in
  for _ = 1 to 200 do
    let mid = (!lo +. !hi) /. 2.0 in
    if log_cdf mid > log_alpha then lo := mid else hi := mid
  done;
  !hi

(* `runs` uniform pairs (u, v), u nonzero, at secp256k1: how often the Lean predicates fail, with
   the Clopper-Pearson bound at confidence 1 - 2^-129, the paper's: the record of u
   (`RecExact ∧ RecGen`, the premise `Failure/GcdCount.RB` of the failure bound), and the recorded
   division and multiplication of v (`DivOk`, `MulOk`: record, replay, replay's signs). *)
let gcd_fraction ?(g = gcd_secp) runs =
  let f = secp in
  let p = prime f and gp = gpar f g in
  let rec_fail = ref 0 in
  let df = Array.make 3 0 and mf = Array.make 3 0 in
  let tally a (r, e, sg) =
    if not r then a.(0) <- a.(0) + 1
    else if not e then a.(1) <- a.(1) + 1
    else if not sg then a.(2) <- a.(2) + 1
  in
  for _ = 1 to runs do
    let u = Z.succ (random_below (Z.pred p)) and v = random_below p in
    let r, _, _ = Ionq_gcd_pred.record gp u in
    if not (r && Ionq_gcd_pred.rec_gen gp u) then incr rec_fail;
    tally df (Ionq_gcd_pred.div_ok gp u v);
    tally mf (Ionq_gcd_pred.mul_ok gp u v)
  done;
  let bound fails = cp_upper ~runs ~fails ~log_alpha:(-129.0 *. log 2.0) in
  Printf.printf
    "record (Lean RecExact and RecGen): %d inputs u, %d fail; Clopper-Pearson bound at 1 - 2^-129: %.6f\n%!"
    runs !rec_fail (bound !rec_fail);
  List.iter
    (fun (name, lean, a) ->
      let fails = a.(0) + a.(1) + a.(2) in
      Printf.printf
        "%s (Lean %s): %d pairs, %d fail (record %d, replay %d, signs %d); Clopper-Pearson bound at 1 - \
         2^-129: %.6f\n\
         %!"
        name lean runs fails a.(0) a.(1) a.(2) (bound fails))
    [ ("division", "DivOk", df); ("multiplication", "MulOk", mf) ]

(* Structured inputs at secp256k1: the record of u (`RecExact ∧ RecGen`) on u = 1 … 2000, on
   p − u for the same u, and on the powers of two.  Small registers fall below the truncated
   comparison's window, which then reads them equal, and a subtraction wraps. *)
let gcd_structured ?(g = gcd_secp) () =
  let gp = gpar secp g and p = prime secp in
  let bad x =
    let r, _, _ = Ionq_gcd_pred.record gp x in
    not (r && Ionq_gcd_pred.rec_gen gp x)
  in
  let count f n =
    let c = ref 0 in
    for s = 1 to n do
      if bad (f s) then incr c
    done;
    !c
  in
  Printf.printf
    "record (Lean RecExact and RecGen) on structured inputs: u = 1..2000: %d fail; p - u: %d fail; u = 2^k, \
     k < 256: %d fail\n\
     %!"
    (count Z.of_int 2000)
    (count (fun s -> Z.sub p (Z.of_int s)) 2000)
    (count (fun k -> Z.shift_left Z.one (k - 1)) 256)

(* At secp256k1 with the record's parameters `g`: the in-place division and multiplication on
   random inputs, exact with a clean phase, and the whole point addition with a window of three
   bits: the result is the sum of the accumulator and the table point on the curve, every other
   wire returns to zero and no phase is left. Prints the Toffolis and the wires. *)
let secp_gcd_cases label g =
  let f = secp in
  let p = prime f in
  let tof_rec = ref 0 and tof_div = ref 0 and tof_mul = ref 0 in
  for seed = 1 to 3 do
    let x = Z.succ (random_below (Z.pred p)) and y = random_below p in
    let s, good, r, a_left, ok, t_rec, t_rep = check_inplace f g seed ~mul:false x y in
    if not (good && ok && sign s = 1 && Z.sign a_left = 0 && Z.equal r (Z.rem (Z.mul y (Z.invert x p)) p))
    then
      Printf.printf "secp division: record %b phase %b sign %d left %b value %b carried %b\n" good ok (sign s)
        (Z.sign a_left = 0)
        (Z.equal r (Z.rem (Z.mul y (Z.invert x p)) p))
        !carried;
    require "secp division exact"
      (good && ok && sign s = 1 && Z.sign a_left = 0 && Z.equal r (Z.rem (Z.mul y (Z.invert x p)) p));
    tof_rec := t_rec;
    tof_div := t_rep;
    let s, good, r, a_left, ok, _, t_rep = check_inplace f g seed ~mul:true x y in
    require "secp multiplication exact"
      (good && ok && sign s = 1 && Z.sign a_left = 0 && Z.equal r (Z.rem (Z.mul y x) p));
    tof_mul := t_rep
  done;
  Printf.printf "ionq source%s: Toffolis record %d, division replay %d, multiplication replay %d\n" label
    !tof_rec !tof_div !tof_mul;
  let w = 3 in
  let tof_point = ref 0 and wires = ref 0 in
  for seed = 1 to 3 do
    let a0 = Z.succ (random_below (z 1_000_000_007)) and mu = Z.add (two 200) (random_below (two 190)) in
    let s = check_affine_add f g ~w ~seed ~a0 ~mu ~j:(seed * 3 mod 8) in
    tof_point := s.toffoli - ((3 * ((1 lsl w) - 1)) + ((1 lsl (w - 1)) - 1));
    wires := s.max_wire + 1
  done;
  Printf.printf "ionq source%s: point addition without lookups %d Toffolis; %d wires at a window of %d bits\n"
    label !tof_point !wires w
