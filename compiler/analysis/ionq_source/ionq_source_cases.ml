(* Regression of the authored IonQ.prog against integer models of the paper's arithmetic.

   Each gadget of the parsed source runs on computational basis inputs with sampled measurement
   outcomes (Ionq_interp). The output register and the sign left on the branch must equal the
   integer model of arXiv:2609.05625 (Appendix "Failure case analysis" and "Algorithms") for every
   input tried: the truncated carries and the truncated phase comparisons included, so an input on
   which the paper's approximation fails must fail here in the same way. Small parameters are
   swept exhaustively, the secp256k1 parameters on random inputs. This is a finite regression,
   not a proof. *)
open Ionq_interp

let require label ok = if not ok then failwith ("ionq source: " ^ label)
let relative = "FormalRV/Audit/IonQ/IonQ.prog"

let rec find_source dir =
  let p = Filename.concat dir relative in
  if Sys.file_exists p then p
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "cannot find IonQ.prog" else find_source parent

let z = Z.of_int
let two n = Z.shift_left Z.one n
let low v n = Z.logand v (Z.pred (two n))

(* Parameters of a field 2^n - c and of the approximations. *)
type field = {
  n : int;
  c : Z.t;
  kap : int;
  del : int;
  rho : int;
  tau : int;
  tc : (int * int) list (* signed binary digits of c: (position, 0 plus | 1 minus) *);
  hw : int;
  gw : int;
}

let prime f = Z.sub (two f.n) f.c

let secp =
  {
    n = 256;
    c = Z.add (two 32) (z 977);
    kap = 65;
    del = 32;
    rho = 32;
    tau = 32;
    tc = [ (32, 0); (10, 0); (6, 1); (4, 0); (0, 0) ];
    hw = 33;
    gw = 65;
  }

let small =
  {
    n = 10;
    c = z 3;
    kap = 3;
    del = 3;
    rho = 2;
    tau = 3;
    tc = [ (2, 0); (1, 1); (1, 0); (1, 1); (0, 0) ];
    hw = 3;
    gw = 5;
  }

(* 2^20 - 3 is prime; the widths satisfy the conditions of the square-subtract (Appendix "Algorithms"). *)
let mid =
  {
    n = 20;
    c = z 3;
    kap = 5;
    del = 4;
    rho = 3;
    tau = 4;
    tc = [ (2, 0); (1, 1); (1, 0); (1, 1); (0, 0) ];
    hw = 3;
    gw = 5;
  }

(* Integer models. Each returns the value and whether the phase is repaired. *)

(* Cleared when a model drops a carry that the exact operation would have propagated, or meets a
   representative outside [0, p). *)
let carried = ref true

(* `v` with `k` added into its low `kap` bits, carries out of them dropped. *)
let add_low f v k =
  let sum = Z.add (low v f.kap) k in
  if Z.testbit sum f.kap then carried := false;
  Z.add (Z.sub v (low v f.kap)) (low sum f.kap)

(* x + y reduced by the carry-out; the phase of the measured carry is repaired by comparing the
   top `del` bits of the result with those of x. *)
let model_add f x y =
  let s = Z.add x y in
  let q = Z.testbit s f.n in
  let r = low s f.n in
  let r = if q then add_low f r f.c else r in
  let top v = Z.shift_right v (f.n - f.del) in
  (r, q = Z.lt (top r) (top x))

let model_compl f k y = add_low f (Z.sub (Z.pred (two f.n)) y) (Z.sub (two f.kap) k)

let model_sub f x y =
  let y1 = model_compl f f.c y in
  let y2, ok = model_add f x y1 in
  (model_compl f f.c y2, ok)

let model_neg f y =
  let v = model_compl f (Z.pred f.c) y in
  let b0 = Z.testbit v 0 in
  let all = ref true in
  for i = 0 to f.tau - 1 do
    if Z.testbit v (f.n - 1 - i) <> b0 then all := false
  done;
  if !all then Z.logxor v (prime f) else v

(* The square-subtract of Algorithms `karatsuba-square-sub`, `add-slice`, `add-b-multiple` and
   `add-c-multiple` with control q = 1. `ok` is cleared when a truncated phase comparison of a
   wrapping slice addition differs from its measured carry. *)
let slice v lo len = low (Z.shift_right v lo) len
let compl_c f v = Z.sub (Z.pred (two f.n)) (add_low f v f.c)

let local_add f v t w a =
  let wd = w + f.rho in
  if Z.testbit (Z.add (slice v t wd) a) wd then carried := false;
  let win = low (Z.add (slice v t wd) a) wd in
  Z.add (Z.sub v (Z.shift_left (slice v t wd) t)) (Z.shift_left win t)

let wrap_add f ok v w a =
  let t = f.n - w in
  let s = Z.add (slice v t w) a in
  let h = Z.testbit s w in
  let v = Z.add (low v t) (Z.shift_left (low s w) t) in
  let v = if h then add_low f v f.c else v in
  if h <> Z.lt (slice v (f.n - f.del) f.del) (slice a (w - f.del) f.del) then ok := false;
  v

let add_slice f ok neg wrap v t w a =
  let v = if neg then compl_c f v else v in
  let v = if wrap then wrap_add f ok v w a else local_add f v t w a in
  if neg then compl_c f v else v

let add_b f ok neg s ns v =
  let hf = f.n / 2 in
  let v = add_slice f ok neg true v hf hf (low s hf) in
  List.fold_left
    (fun v (d, e) -> add_slice f ok (neg <> (e = 1)) false v d (ns - hf) (slice s hf (ns - hf)))
    v f.tc

let add_c_minus f ok s v =
  let v =
    List.fold_left (fun v (d, e) -> add_slice f ok (e = 0) true v d (f.n - d) (low s (f.n - d))) v f.tc
  in
  let hs =
    List.fold_left
      (fun h (d, e) -> if d = 0 then h else (if e = 0 then Z.add else Z.sub) h (slice s (f.n - d) d))
      Z.zero f.tc
  in
  add_slice f ok true false v 0 f.gw (Z.mul f.c hs)

let model_square_sub f x y =
  let ok = ref true in
  carried := true;
  let hf = f.n / 2 in
  let xl = low x hf and xh = Z.shift_right x hf in
  let v = add_b f ok false (Z.mul xl xl) f.n y in
  let v = add_slice f ok true true v 0 f.n (Z.mul xl xl) in
  let v = add_b f ok false (Z.mul xh xh) f.n v in
  let v = add_c_minus f ok (Z.mul xh xh) v in
  let xs = Z.add xl xh in
  let v = add_b f ok true (Z.mul xs xs) (f.n + 2) v in
  (v, !ok)

(* Lane layout: x at 3i, y at 3i+1, carries at 3i+2. *)
let prog = lazy (load_file (find_source (Sys.getcwd ())))

let lane f seed x y =
  let s = create ~seed ~width:((3 * f.n) + 8) (Lazy.force prog) in
  for i = 0 to f.n - 1 do
    if Z.testbit x i then set_bits s ~base:(3 * i) ~n:1 Z.one;
    if Z.testbit y i then set_bits s ~base:((3 * i) + 1) ~n:1 Z.one
  done;
  s

let lane_x f s = get_bits ~stride:3 s ~base:0 ~n:f.n
let lane_y f s = get_bits ~stride:3 s ~base:1 ~n:f.n

let carries_clean f s =
  let ok = ref true in
  for i = 0 to f.n - 1 do
    if Z.sign (get_bits s ~base:((3 * i) + 2) ~n:1) <> 0 then ok := false
  done;
  !ok

(* The sign left on the branch: +1 when the phase was repaired, -1 otherwise. The model's `ok`
   says whether the truncated comparison equals the measured carry; when it does not, the branch
   keeps a sign exactly when the measurement outcome was 1, so only `ok` branches are required
   to be clean and the others are required to be clean or negated. *)
let sign s =
  let t = single s in
  if Float.abs t.amp.Complex.im > 1e-9 then failwith "ionq source: complex phase left"
  else if t.amp.Complex.re > 0. then 1
  else -1

let cases = ref 0

let check_add f seed x y =
  let s = lane f seed x y in
  run_gadget s "iqModAdd" [ z f.n; z f.kap; z f.del; f.c; Z.zero ];
  let r, ok = model_add f x y in
  require
    (Printf.sprintf "add value x=%s y=%s" (Z.to_string x) (Z.to_string y))
    (Z.equal (lane_y f s) r && Z.equal (lane_x f s) x && carries_clean f s);
  require
    (Printf.sprintf "add phase x=%s y=%s" (Z.to_string x) (Z.to_string y))
    (if ok then sign s = 1 else true);
  incr cases;
  (s, ok)

let check_sub f seed x y =
  let s = lane f seed x y in
  run_gadget s "iqModSub" [ z f.n; z f.kap; z f.del; f.c; Z.zero ];
  let r, ok = model_sub f x y in
  require
    (Printf.sprintf "sub value x=%s y=%s" (Z.to_string x) (Z.to_string y))
    (Z.equal (lane_y f s) r && Z.equal (lane_x f s) x && carries_clean f s);
  require "sub phase" (if ok then sign s = 1 else true);
  incr cases;
  s

let check_neg f seed y =
  let s = lane f seed Z.zero y in
  run_gadget s "iqModNeg" [ z f.n; z f.kap; z f.tau; f.c; Z.zero ];
  require
    (Printf.sprintf "neg value y=%s" (Z.to_string y))
    (Z.equal (lane_y f s) (model_neg f y) && carries_clean f s && sign s = 1);
  incr cases;
  s

let rng = Random.State.make [| 2609; 5625 |]

let random_below bound =
  let bits = Z.numbits bound + 8 in
  let v = ref Z.zero in
  for _ = 1 to (bits + 29) / 30 do
    v := Z.add (Z.shift_left !v 30) (z (Random.State.bits rng))
  done;
  Z.rem !v bound

let digits s f =
  if List.length f.tc <> 5 then failwith "ionq source: five signed digits";
  s.globals <-
    List.concat
      (List.mapi (fun k (d, e) -> [ (Printf.sprintf "tcD%d" k, z d); (Printf.sprintf "tcE%d" k, z e) ]) f.tc)

(* The squarer in its own layout: x, two pad wires, the product, the carries. *)
let check_square n x seed =
  let xB = 0 and pB = n and vB = n + 2 and cB = (3 * n) + 2 in
  let s = create ~seed ~width:((4 * n) + 4) (Lazy.force prog) in
  set_bits s ~base:xB ~n (z x);
  let args cb = [ z n; z xB; z pB; z vB; z cB; z cb ] in
  run_gadget s "iqSquare" (args 0);
  require
    (Printf.sprintf "square n=%d x=%d" n x)
    (Z.equal (get_bits s ~base:vB ~n:(2 * n)) (z (x * x))
    && Z.equal (get_bits s ~base:xB ~n) (z x)
    && clean_outside s [ (xB, n); (vB, 2 * n) ]
    && sign s = 1);
  require "squarer Toffolis" (s.toffoli = (n * (n + 3) / 2) - 1 && s.measured = s.toffoli);
  run_gadget s "iqSquareInv" (args ((n * (n + 3) / 2) - 1));
  require (Printf.sprintf "unsquare n=%d x=%d" n x) (clean_outside s [ (xB, n) ] && sign s = 1);
  incr cases

(* The square-subtract in its own layout: the squared register x at 0 (with the clean bit u and
   two pad wires above it), the product scratch, the target y at 2n+5. *)
let check_square_sub f seed x y =
  let n = f.n in
  let zw = max (max f.kap f.rho) (max f.hw f.gw) in
  let s = create ~seed ~width:((4 * n) + 7 + zw + f.gw + f.hw) (Lazy.force prog) in
  digits s f;
  set_bits s ~base:0 ~n x;
  set_bits s ~base:((2 * n) + 5) ~n y;
  run_gadget s "iqSquareSub"
    [
      z n;
      z f.kap;
      z f.del;
      z f.rho;
      f.c;
      z f.gw;
      z f.hw;
      z 0;
      z (n + 1);
      z (n + 3);
      z ((2 * n) + 5);
      z ((3 * n) + 5);
      z ((4 * n) + 7);
      z ((4 * n) + 7 + zw);
      z ((4 * n) + 7 + zw + f.gw);
      Z.zero;
    ];
  let r, ok = model_square_sub f x y in
  require
    (Printf.sprintf "square-subtract x=%s y=%s" (Z.to_string x) (Z.to_string y))
    (Z.equal (get_bits s ~base:((2 * n) + 5) ~n) r
    && Z.equal (get_bits s ~base:0 ~n) x
    && clean_outside s [ (0, n); ((2 * n) + 5, n) ]);
  require "square-subtract phase" (if ok then sign s = 1 else true);
  incr cases;
  (s, r, ok)

(* The binary-GCD in-place multiplication. *)

(* Parameters of the record and of the replays: `ng` groups of three steps, the padding of the
   shrinking registers, the comparison width, the length of a shared register, and the number of
   last multiplication steps that swap 0 and p. *)
type gcd = { ng : int; pad : int; tr : int; m : int; nfix : int }

let gcd_secp = { ng = 134; pad = 37; tr = 77; m = 346; nfix = 37 }

(* The point of IonQFixed, a record exact on every input: comparisons on the whole register
   (tr = n + 2); registers no narrower than min(n + 2, 2n + 2 - k) at step k, the record's worst
   case (u·(w - u) halves at each step); 2n + 1 steps, past the last change of the worst case; the
   zero/p swap on the first n steps, past the swap that leaves w = p. *)
let gcd_fixed = { ng = 171; pad = 181; tr = 258; m = 504; nfix = 256 }
let gcd_small = { ng = 8; pad = 8; tr = 12; m = 28; nfix = 12 }
let gcd_mid = { ng = 13; pad = 11; tr = 22; m = 46; nfix = 20 }
let width f g k = min (f.n + 2) (f.n + g.pad + 2 - (1000 * k / 1413))

(* The record: the pairs (a, m) of every step, and whether every value stayed within its register
   and the run ended at (1, 1). *)
let model_record f g x =
  let p = prime f in
  let u = ref p and w = ref (Z.add (Z.shift_left x 1) p) in
  let steps = 3 * g.ng in
  let pairs = Array.make steps (false, false) in
  let fits = ref true in
  for k = 0 to steps - 1 do
    let d = width f g k in
    if Z.numbits !u > d || Z.numbits !w > d then fits := false;
    let a = Z.testbit !w 1 <> Z.testbit !u 1 in
    let w' = if a then Z.sub !w !u else Z.add !w !u in
    if Z.sign w' < 0 || Z.numbits w' > d then fits := false;
    w := Z.shift_right (low w' d) 1;
    let t = min g.tr d in
    let top v = slice v (d - t) t in
    let m = a && Z.gt (top !u) (top !w) in
    if m then (
      let t = !u in
      u := !w;
      w := t);
    pairs.(k) <- (a, m)
  done;
  (pairs, !fits && Z.equal !u Z.one && Z.equal !w Z.one)

let halve f b =
  let h = Z.testbit b 0 in
  let lo = low (Z.sub (Z.add (low b f.kap) (two f.kap)) (if h then f.c else Z.zero)) f.kap in
  if h && Z.lt (low b f.kap) f.c then carried := false;
  let b = Z.add (Z.sub b (low b f.kap)) lo in
  Z.add (Z.shift_right b 1) (if h then two (f.n - 1) else Z.zero)

let double f b =
  let top = Z.testbit b (f.n - 1) in
  let b = low (Z.shift_left b 1) f.n in
  if top then add_low f b f.c else b

let all_ones f = Z.pred (two f.n)

(* Division replay: (A, B) = (0, y) becomes (y/x, y/x), and A is then cleared by B. *)
let zero_p_swap f v =
  let b0 = Z.testbit v 0 in
  let all = ref true in
  for i = 0 to f.tau - 1 do
    if Z.testbit v (f.n - 1 - i) <> b0 then all := false
  done;
  if !all && Z.sign v <> 0 && not (Z.equal v (prime f)) then carried := false;
  if !all then Z.logxor v (prime f) else v

let model_div f g pairs y =
  let ok = ref true in
  carried := true;
  let a = ref Z.zero and b = ref y in
  let swap () =
    let t = !a in
    a := !b;
    b := t
  in
  if snd pairs.(0) then swap ();
  for k = 1 to Array.length pairs - 1 do
    let neg, m = pairs.(k) in
    if k <= g.nfix && neg then b := zero_p_swap f !b;
    let v = if neg then Z.logxor !b (all_ones f) else !b in
    if Z.geq v (prime f) then carried := false;
    let v, good = model_add f !a v in
    if not good then ok := false;
    if Z.geq v (prime f) then carried := false;
    let v = if neg then Z.logxor v (all_ones f) else v in
    if Z.geq v (prime f) then carried := false;
    b := halve f v;
    if m then swap ()
  done;
  (!b, Z.logxor !a !b, !ok)

(* Multiplication replay: (A, B) = (y, y) becomes (0, y x). *)
let model_mul f g pairs y =
  let ok = ref true in
  carried := true;
  let a = ref y and b = ref y in
  let swap () =
    let t = !a in
    a := !b;
    b := t
  in
  for k = Array.length pairs - 1 downto 1 do
    let add, m = pairs.(k) in
    if m then swap ();
    let v = double f !b in
    if Z.geq v (prime f) then carried := false;
    let v = if add then v else Z.logxor v (all_ones f) in
    if Z.geq v (prime f) then carried := false;
    let v, good = model_add f !a v in
    if not good then ok := false;
    let v = if add then v else Z.logxor v (all_ones f) in
    let v = if k <= g.nfix && add then zero_p_swap f v else v in
    if Z.geq v (prime f) then carried := false;
    b := v
  done;
  if snd pairs.(0) then swap ();
  (!b, !a, !ok)

(* Layout of the standalone check: the two shared registers, the zone, the carries, A and B. *)
let gcd_layout f g =
  let ub = 0 in
  let wb = g.m in
  let zb = 2 * g.m in
  let cb = zb + 6 in
  let ab = cb + f.n + 2 in
  let bb = ab + f.n in
  (ub, wb, zb, cb, ab, bb, bb + f.n + 1)

(* Record x, replay on y (division or multiplication), unrecord. Returns the simulator, the model's
   pairs and its verdict, and the replay's model. *)
let check_inplace f g seed ~mul x y =
  let ub, wb, zb, cb, ab, bb, width = gcd_layout f g in
  let s = create ~seed ~width (Lazy.force prog) in
  set_bits s ~base:wb ~n:f.n x;
  set_bits s ~base:bb ~n:f.n y;
  let pairs, good = model_record f g x in
  let zi = z in
  let rec_args = [ zi f.n; zi g.pad; zi g.tr; zi g.m; zi g.ng; f.c; zi ub; zi wb; zi zb; zi cb ] in
  run_gadget s "iqGcdRecord" (rec_args @ [ Z.zero ]);
  let tof_record = s.toffoli in
  let rec_records = f.n + 1 + (3 * g.ng * (f.n + 2 + g.tr)) in
  let rb = f.n + (2 * f.kap) + f.del + f.tau - 2 in
  let common = [ zi g.m; zi g.ng; zi ub; zi wb; zi zb; zi ab; zi bb; zi cb; zi rec_records ] in
  let r, a_left, ok =
    if mul then begin
      run_gadget s "iqGcdMul" ([ zi f.n; zi f.kap; zi f.del; zi f.tau; zi g.nfix; f.c ] @ common);
      model_mul f g pairs y
    end
    else begin
      run_gadget s "iqGcdDiv" ([ zi f.n; zi f.kap; zi f.del; zi f.tau; zi g.nfix; f.c ] @ common);
      model_div f g pairs y
    end
  in
  let tof_replay = s.toffoli - tof_record in
  if good then begin
    require
      (Printf.sprintf "replay value x=%s y=%s" (Z.to_string x) (Z.to_string y))
      (Z.equal (get_bits s ~base:bb ~n:f.n) r && Z.equal (get_bits s ~base:ab ~n:f.n) a_left)
  end;
  run_gadget s "iqGcdUnrecord" (rec_args @ [ zi (rec_records + (3 * g.ng * rb)) ]);
  if good then begin
    require
      (Printf.sprintf "unrecord x=%s" (Z.to_string x))
      (Z.equal (get_bits s ~base:wb ~n:f.n) x
      && (Z.sign a_left <> 0 || clean_outside s [ (wb, f.n); (bb, f.n) ]));
    require "in-place multiplication phase" (if ok then sign s = 1 else true)
  end;
  incr cases;
  (s, good, r, a_left, ok, tof_record, tof_replay)

(* The affine point addition on secp256k1. *)

(* The curve y^2 = x^3 + 7 over the field of `secp`: affine addition of distinct points, doubling,
   and multiples of the generator. *)
let ec_p = prime secp

let ec_g =
  ( Z.of_string "0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798",
    Z.of_string "0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8" )

let ec_add (x1, y1) (x2, y2) =
  let m = Z.erem in
  let lam =
    if Z.equal x1 x2 then m (Z.mul (Z.mul (z 3) (Z.mul x1 x1)) (Z.invert (Z.mul (z 2) y1) ec_p)) ec_p
    else m (Z.mul (Z.sub y2 y1) (Z.invert (m (Z.sub x2 x1) ec_p) ec_p)) ec_p
  in
  let x3 = m (Z.sub (Z.sub (Z.mul lam lam) x1) x2) ec_p in
  (x3, m (Z.sub (Z.mul lam (Z.sub x1 x3)) y1) ec_p)

let rec ec_mul k pt =
  if Z.equal k Z.one then pt
  else
    let h = ec_mul (Z.shift_right k 1) pt in
    let d = ec_add h h in
    if Z.testbit k 0 then ec_add d pt else d

(* Record budgets of the square-subtract, of a record and of a replay, as IonQ.prog counts them. *)
let sq_records f =
  let n = f.n and tcn = List.length f.tc in
  let sq m = (m * (m + 3) / 2) - 1 in
  let bp ns = (n / 2) + f.kap + f.del - 1 + (tcn * ((2 * f.kap) + ns - (n / 2) + f.rho - 3)) in
  let bm ns = (3 * f.kap) + (n / 2) + f.del - 3 + (tcn * ((2 * f.kap) + ns - (n / 2) + f.rho - 3)) in
  let ws = (3 * f.kap) + n + f.del - 3 in
  let cm =
    (tcn * ((3 * f.kap) + n + f.del - 3))
    + (2 * tcn * (f.hw - 1))
    + (2 * tcn * (f.gw - 1))
    + (2 * f.kap) + f.gw + f.rho - 3
  in
  (2 * sq (n / 2))
  + bp n + ws
  + ((2 * sq (n / 2)) + bp n + cm)
  + ((2 * (n / 2)) + (2 * sq ((n / 2) + 1)) + bm (n + 2))

(* One windowed point addition with a window of `w` bits: the accumulator A = [a0]G, the table
   entries [j + mu]G, the address j. Returns the simulator after the addition. *)
let check_affine_add f g ~w ~seed ~a0 ~mu ~j =
  let n = f.n in
  let s = create ~seed ~width:((3 * n) + 10 + (2 * g.m) + (2 * w)) (Lazy.force prog) in
  digits s f;
  let b_rec = n + 1 + (3 * g.ng * (n + 2 + g.tr))
  and b_rpl = 3 * g.ng * (n + (2 * f.kap) + f.del + f.tau - 2) in
  let b_sq = sq_records f in
  let lk = (1 lsl w) - 1 and sub = n + (3 * f.kap) + f.del - 3 and add = n + f.kap + f.del - 1 in
  let b_aff =
    (3 * lk) + (4 * sub) + (3 * add) + (4 * b_rec) + (2 * b_rpl) + b_sq
    + (f.kap + f.tau - 2)
    + (5 * n)
    + (((1 lsl (w - 1)) + 1) * (w - 1))
  in
  let table = Array.init (1 lsl w) (fun i -> ec_mul (Z.add mu (z i)) ec_g) in
  let r = random_below ec_p in
  Hashtbl.replace s.tables "Tx" (fun i -> fst table.(i));
  Hashtbl.replace s.tables "Ty" (fun i -> snd table.(i));
  Hashtbl.replace s.tables "T3" (fun i -> Z.rem (Z.mul (z 3) (fst table.(i))) ec_p);
  Hashtbl.replace s.tables "Rp" (fun _ -> r);
  Hashtbl.replace s.tables "Rn" (fun _ -> Z.erem (Z.neg r) ec_p);
  s.globals <-
    s.globals
    @ [
        ("nb", z n);
        ("cc", f.c);
        ("kappa", z f.kap);
        ("delta", z f.del);
        ("rho", z f.rho);
        ("tauz", z f.tau);
        ("gwid", z f.gw);
        ("hwid", z f.hw);
        ("gPad", z g.pad);
        ("gTr", z g.tr);
        ("gM", z g.m);
        ("gG", z g.ng);
        ("gFix", z g.nfix);
        ("wWin", z w);
        ("w0", z w);
        ("bSq", z b_sq);
        ("bRec", z b_rec);
        ("bRpl", z b_rpl);
        ("bAff", z b_aff);
      ];
  let acc = ec_mul a0 ec_g in
  let y_b = 0 and x_b = n + 1 in
  let j_b = (3 * n) + 9 + (2 * g.m) in
  let one_b = j_b + (2 * w) in
  set_bits s ~base:x_b ~n (fst acc);
  set_bits s ~base:y_b ~n (snd acc);
  set_bits s ~base:j_b ~n:w (z j);
  set_bits s ~base:one_b ~n:1 Z.one;
  run_gadget s "iqAffineAdd" [ Z.zero; Z.zero; Z.zero ];
  let x3, y3 = ec_add acc table.(j) in
  require
    (Printf.sprintf "affine addition a0=%s j=%d" (Z.to_string a0) j)
    (Z.equal (get_bits s ~base:x_b ~n) x3
    && Z.equal (get_bits s ~base:y_b ~n) y3
    && Z.equal (get_bits s ~base:j_b ~n:w) (z j)
    && clean_outside s [ (x_b, n); (y_b, n); (j_b, w); (one_b, 1) ]
    && sign s = 1);
  incr cases;
  s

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

(* 7. The top specification's `requires`, every conjunct, at the paper's parameters (or at the
   record's parameters `g` of another point, named by `point`): secp256k1's
   field and group order, windows of 16 bits after a first lookup of 18, 28 point additions, the
   record budgets at the least values the clause admits, and the outcome clause's bound at the
   paper's mean over the masks, 553/1000. A clause that the reader cannot read is a failure. *)
(* The program's scalars at a point: windows of 16 bits after a first lookup of 18 and 28 point
   additions, the record budgets at the least values the top `requires` admits, the group order and
   the outcome clause's bound. *)
let point_env f g =
  let n = f.n and w = 16 and w0 = 18 and windows = 28 in
  let b_rec = n + 1 + (3 * g.ng * (n + 2 + g.tr))
  and b_rpl = 3 * g.ng * (n + (2 * f.kap) + f.del + f.tau - 2) in
  let b_sq = 3 * n * n in
  let b_aff =
    (3 * (1 lsl w))
    + (7 * (n + (3 * f.kap) + f.del))
    + (4 * b_rec) + (2 * b_rpl) + b_sq + (5 * n)
    + (((1 lsl (w - 1)) + 1) * w)
  in
  let dim = (3 * n) + 10 + (2 * g.m) + (2 * w0) + (1 lsl w0) + (windows * b_aff) + w0 + (windows * w) in
  [
    ("nb", z n);
    ("cc", f.c);
    ("kappa", z f.kap);
    ("delta", z f.del);
    ("rho", z f.rho);
    ("tauz", z f.tau);
    ("gwid", z f.gw);
    ("hwid", z f.hw);
    ("gPad", z g.pad);
    ("gTr", z g.tr);
    ("gM", z g.m);
    ("gG", z g.ng);
    ("gFix", z g.nfix);
    ("wWin", z w);
    ("w0", z w0);
    ("nWin", z windows);
    ("bSq", z b_sq);
    ("bRec", z b_rec);
    ("bRpl", z b_rpl);
    ("bAff", z b_aff);
    ("dim", z dim);
    ("ordR", Z.of_string "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141");
    ("dlog", z 1);
    ("pGoodNum", z 553);
    ("pGoodDen", z 1000);
  ]
  @ List.concat
      (List.mapi (fun i (d, e) -> [ (Printf.sprintf "tcD%d" i, z d); (Printf.sprintf "tcE%d" i, z e) ]) f.tc)

(* The declared parameters of IonQ.qppm a compile of the stages is specialised at, in the order
   of the instance files (`dim` and `ordR` are read by the top `requires` only). *)
let point_parameters =
  [
    "nb";
    "cc";
    "kappa";
    "delta";
    "rho";
    "tauz";
    "tcD0";
    "tcD1";
    "tcD2";
    "tcD3";
    "tcD4";
    "tcE0";
    "tcE1";
    "tcE2";
    "tcE3";
    "tcE4";
    "gwid";
    "hwid";
    "gPad";
    "gTr";
    "gM";
    "gG";
    "gFix";
    "wWin";
    "w0";
    "nWin";
    "bSq";
    "bRec";
    "bRpl";
    "bAff";
    "dlog";
    "pGoodNum";
    "pGoodDen";
  ]

(* `--point-inputs [TABLES]`: the point as `NAME=VALUE` lines, then the rotation tables `tSynth`,
   `synthAnc` and `synthBits` of tables (an instance file of another audit, Gidney2025's), each
   padded with zeros to the readout's largest depth, `nb + 1`: the certified tables are zero beyond
   depth 32. `--spec-args`: the same scalars as `--specialize NAME=VALUE` arguments. *)
let point_inputs ?tables f g =
  let env = point_env f g in
  List.iter (fun p -> Printf.printf "%s=%s\n" p (Z.to_string (List.assoc p env))) point_parameters;
  Option.iter
    (fun path ->
      let lines = String.split_on_char '\n' (Formalrv_compile.Artifact_io.read_file path) in
      List.iter
        (fun name ->
          let prefix = name ^ "=[" in
          match List.find_opt (String.starts_with ~prefix) lines with
          | None -> failwith ("ionq source: no table `" ^ name ^ "` in " ^ path)
          | Some line ->
              let body =
                String.sub line (String.length prefix) (String.length line - String.length prefix - 1)
              in
              let given = String.split_on_char ',' body in
              let size = max (List.length given) (f.n + 2) in
              let all = given @ List.init (size - List.length given) (fun _ -> "0") in
              Printf.printf "%s=[%s]\n" name (String.concat "," all))
        [ "tSynth"; "synthAnc"; "synthBits" ])
    tables

let spec_args f g =
  let env = point_env f g in
  print_endline
    (String.concat " "
       (List.map
          (fun p -> Printf.sprintf "--specialize %s=%s" p (Z.to_string (List.assoc p env)))
          point_parameters))

let top_requires ?(point = "the paper's point") f g =
  let open Formalrv_compile in
  let text = Artifact_io.read_file (find_source (Sys.getcwd ())) in
  let after marker t =
    let n = String.length marker in
    let rec go i =
      if i + n > String.length t then failwith ("ionq source: no `" ^ marker ^ "` in the source")
      else if String.sub t i n = marker then String.sub t (i + n) (String.length t - i - n)
      else go (i + 1)
    in
    go 0
  in
  let before marker t =
    let n = String.length marker in
    let rec go i =
      if i + n > String.length t then failwith ("ionq source: no `" ^ marker ^ "` in the source")
      else if String.sub t i n = marker then String.sub t 0 i
      else go (i + 1)
    in
    go 0
  in
  let clause_text = before "\n  assumes" (after "requires" (after "spec ionq:" text)) in
  let clauses =
    Requires.parse_with
      ~on_drop:(fun c -> failwith ("ionq source: the top requires has a conjunct the reader drops: " ^ c))
      [] clause_text
  in
  require "the square-subtract's records fit the budget the clause asks for" (sq_records f <= 3 * f.n * f.n);
  let env0 = point_env f g in
  let rec value env (e : Gexpr.expr) : Z.t =
    match e with
    | Gexpr.Lit k -> z k
    | Gexpr.Var v -> (
        match List.assoc_opt v env with
        | Some x -> x
        | None -> failwith ("ionq source: the top requires reads `" ^ v ^ "`, which has no value at the point")
        )
    | Gexpr.Add (a, b) -> Z.add (value env a) (value env b)
    | Gexpr.Sub (a, b) ->
        let d = Z.sub (value env a) (value env b) in
        if Z.sign d < 0 then Z.zero else d
    | Gexpr.Mul (a, b) -> Z.mul (value env a) (value env b)
    | Gexpr.Div (a, b) ->
        let d = value env b in
        if Z.sign d = 0 then Z.zero else Z.fdiv (value env a) d
    | Gexpr.Mod (a, b) ->
        let d = value env b in
        if Z.sign d = 0 then value env a else Z.erem (value env a) d
    | Gexpr.Pow (a, b) -> Z.pow (value env a) (Z.to_int (value env b))
    | Gexpr.IfLt (x, y, a, b) -> if Z.lt (value env x) (value env y) then value env a else value env b
    | _ -> failwith "ionq source: the top requires has an expression the check does not evaluate"
  in
  let holds env (a : Requires.atom) =
    let l = value env a.Requires.lhs and r = value env a.Requires.rhs in
    match a.Requires.rel with
    | Requires.Lt -> Z.lt l r
    | Requires.Le -> Z.leq l r
    | Requires.Ne -> not (Z.equal l r)
    | Requires.Eq -> Z.equal l r
  in
  let rec clause env (qs : (string * Gexpr.idx) list) (c : Requires.clause) =
    match qs with
    | [] -> (not (List.for_all (holds env) c.Requires.premise)) || List.exists (holds env) c.Requires.disj
    | (v, bound) :: rest ->
        let b = Z.to_int (value env bound) in
        let rec all i = i >= b || (clause ((v, z i) :: env) rest c && all (i + 1)) in
        all 0
  in
  List.iter
    (fun (c : Requires.clause) ->
      require
        ("the top requires at " ^ point ^ ": " ^ Requires.clause_text c)
        (clause env0 c.Requires.qvars c))
    clauses;
  Printf.printf
    "ionq source: the top requires holds at %s: %d clauses, %d logical qubits, %d wires and records\n" point
    (List.length clauses)
    ((3 * f.n) + 10 + (2 * g.m) + (2 * 18))
    (Z.to_int (List.assoc "dim" env0))

(* The Lean predicates are sufficient: on the fields 2^10 - 3 and 2^20 - 3 every sampled pair on
   which DivOk or MulOk holds is computed exactly by the integer models of the replays. *)
let gcd_predicates () =
  List.iter
    (fun (f, g, runs) ->
      let p = prime f and gp = gpar f g in
      let held = ref 0 in
      for _ = 1 to runs do
        let u = Z.succ (random_below (Z.pred p)) and v = random_below p in
        List.iter
          (fun mul ->
            let r, e, sg = if mul then Ionq_gcd_pred.mul_ok gp u v else Ionq_gcd_pred.div_ok gp u v in
            if r && e && sg then begin
              incr held;
              let pairs, good = model_record f g u in
              require "a record meeting the Lean predicate is good" good;
              let res, a_left, ok = if mul then model_mul f g pairs v else model_div f g pairs v in
              let want = if mul then Z.rem (Z.mul v u) p else Z.rem (Z.mul v (Z.invert u p)) p in
              require
                (Printf.sprintf "%s meeting the Lean predicate is exact (u=%s v=%s)"
                   (if mul then "multiplication" else "division")
                   (Z.to_string u) (Z.to_string v))
                (Z.sign a_left = 0 && Z.equal res want && ok)
            end)
          [ false; true ]
      done;
      require "the Lean predicates hold on some sampled pairs" (!held > 0))
    [ (small, gcd_small, 400); (mid, gcd_mid, 400) ];
  Printf.printf "ionq source: the Lean GCD predicates are sufficient on the sampled small pairs\n%!"

let () =
  match Array.to_list Sys.argv with
  | [ _; "--gcd-fraction"; runs ] -> gcd_fraction (int_of_string runs)
  | [ _; "--gcd-structured" ] -> gcd_structured ()
  | [ _; "--fixed" ] ->
      secp_gcd_cases " (fixed point)" gcd_fixed;
      gcd_structured ~g:gcd_fixed ();
      top_requires ~point:"the fixed point" secp gcd_fixed
  | [ _; "--fixed-fraction"; runs ] -> gcd_fraction ~g:gcd_fixed (int_of_string runs)
  | [ _; "--point-inputs" ] -> point_inputs secp gcd_secp
  | [ _; "--point-inputs"; tables ] -> point_inputs ~tables secp gcd_secp
  | [ _; "--spec-args" ] -> spec_args secp gcd_secp
  | [ _; "--failure-rate"; runs ] ->
      let runs = int_of_string runs in
      failure_rate secp gcd_secp ~mul:false runs;
      failure_rate secp gcd_secp ~mul:true runs
  | _ ->
      regression ();
      gcd_predicates ();
      top_requires secp gcd_secp
