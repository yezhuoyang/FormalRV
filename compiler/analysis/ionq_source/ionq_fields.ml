(* Integer models of the modular additions, against the gadgets of the source. *)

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
