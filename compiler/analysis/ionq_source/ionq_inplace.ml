(* Integer models of the squarer, the in-place products and quotients, and a point addition. *)

open Ionq_interp
open Ionq_fields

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
