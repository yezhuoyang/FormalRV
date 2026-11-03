(* The residue system and the scalar inputs of an RSA-2048 instance of Gidney 2025's program.

   `FormalRV/Audit/Gidney2025/Gidney2025.prog/main.spec.prog` states what an instance must
   satisfy. This module computes one at a parameter point. For each prime p it checks:
     - 2^20 < p <= 2^ell, and p - 1 < 2^cl;
     - a Lucas certificate exists that `TrialLucas.lucas2` accepts: every distinct prime
       factor of p - 1 is below 823^2, and the least primitive root is the generator `Gpr`;
     - the windowed prime condition: no window product
       winProd(w1, mx, j, a), j < W1, a < 2^w1, is divisible by p (so every window has a
       discrete log modulo p);
   and for the whole set, with L the product of the primes:
     - L >= N^W1  (modN^W1 <= resProd(P));
     - 2^f * |L bmod N| < N  (the residue system's deviation, Delta_N(L) < 2^-f).
   Above the prime set, the scalar inputs are the `requires`' tight solutions: the
   classical-bit count `cb`, `recBase`, `recTop`, `trunc = N >> shT` and the table bounds.

   The installed instance (20,980 primes, `Resource/Inputs/Instance/rsa2048.inputs`, 2026-11-02)
   is `gen_residue_instance`'s output; `residue_instance_cases` checks that these formulas give
   its scalar inputs exactly, and that its primes pass the checks below. The instance of
   2026-10-10 (21,696 primes, `rsa2048_2026-10-10.inputs`) was computed outside the repository. *)

(* ---- the parameter point --------------------------------------------- *)

type point = {
  m : int; mx : int; my : int;
  w1 : int; big_w1 : int;          (* w1, W1 *)
  d : int; cl : int; ell : int; f : int;
  w3 : int; w3a : int; w3b : int;
  w4 : int; big_w4 : int;          (* w4, W4 *)
  grad_bits : int;
  top : int;                       (* the hot register's end, the first classical index base *)
  prime_stride : int; off_l3a : int; off_l3b : int; off_l3c : int; off_l4 : int;
}

let pow2 k = 1 lsl k

(* The classical bits of one prime (`per` of the `cb` conjunct) and the whole `cb`. *)
let per_prime p =
  let { w1; big_w1; d; cl; ell; f; w3; w3a; w3b; w4; big_w4; _ } = p in
  big_w1 * (pow2 w1 - w1 + 2 * d - 2)
  + (d - cl) * (d + cl - 2)
  + (pow2 (2 * w3) - 2 * w3 - 1
     + (w3a - 2) * (w3b * (pow2 (2 * w3) - 2 * w3 + 3 * ell) + ell + 1) + ell + 1)
  + big_w4 * (2 * (pow2 w4 - w4) + 5 * f + pow2 (w4 / 2) + pow2 (w4 - w4 / 2) - w4)
  + ((w3a - 2) * (2 * w3b * (2 * (pow2 (2 * w3) - 2 * w3 - 1) + 5 * ell + 5
                             + 2 * (pow2 w3 - w3 - 1)))
     + 2 * ell + 2 + 2 * (pow2 w3 - w3 - 1))
  + (d - cl) * (d + cl - 2)

let cb p ~primes =
  primes * per_prime p
  + p.big_w1 * (pow2 p.w1 - p.w1 + 2 * p.d - 2) + p.d
  + p.big_w1 * (pow2 (p.w1 / 2) + pow2 (p.w1 - p.w1 / 2) - p.w1 - 2)
  + p.f + 1

let rec_base p ~primes =
  p.top + cb p ~primes + p.mx + (p.mx - 1) * (p.grad_bits - 1) + p.my + (p.my - 1) * (p.grad_bits - 1)

let rec_top p ~primes = rec_base p ~primes + primes * ((p.w3a - 2) * p.w3b + 2)

(* The table extents the VM bounds: Tanf holds every prime's tables and the tail loop-1 table;
   its widest word is the dlog accumulator, a loop-3 residue or a loop-4 contribution. *)
let tanf_length p ~primes = primes * p.prime_stride + p.big_w1 * pow2 p.w1
let tanf_width p = max p.d (max (p.ell + 1) (p.f + 1))
let tbar_length p ~primes = 4096 * primes * p.prime_stride

(* The prime-lane program (`Gidney2025Fixed/Gidney2025FixedLanes.prog`): [lanes] lanes of
   [primes / lanes] primes. Its records, from [rec_base]: each lane's first-loop window records, then
   one prime's records (`per_prime`) per rest slot, the slots in processing order with the lanes'
   unwritten slots as padding (`P + Lp·(K − 1)` of them), then the loop-3 records. Its `Tanf` adds,
   past the tail block, each lane's tail and first-trip blocks (`2K`), and `Tbar` transposes them. *)
let lane_rec_top p ~primes ~lanes =
  rec_base p ~primes + lanes * p.big_w1 * (pow2 p.w1 - p.w1 + 2 * p.d - 2)
  + (primes + primes / lanes * (lanes - 1)) * per_prime p
  + primes * ((p.w3a - 2) * p.w3b + 2)
let lane_tanf_length p ~primes ~lanes =
  (primes + 2 * lanes) * p.prime_stride + p.big_w1 * pow2 p.w1
let lane_tbar_length p ~primes ~lanes = 4096 * (primes + 2 * lanes + 1) * p.prime_stride

(* The record top and the `Tanf`, `Tbar` lengths: Gidney2025's program, or with [lanes] the
   prime-lane program. *)
let top_and_tables ?lanes p ~primes = match lanes with
  | None -> rec_top p ~primes, tanf_length p ~primes, tbar_length p ~primes
  | Some k -> lane_rec_top p ~primes ~lanes:k, lane_tanf_length p ~primes ~lanes:k,
              lane_tbar_length p ~primes ~lanes:k

(* The scalar conjuncts of `requires` that involve only the point (not the primes). *)
let point_errors p =
  let checks = [
    "2 <= cl <= D", 2 <= p.cl && p.cl <= p.d;
    "m < 2^(D-cl)", p.m < pow2 (p.d - p.cl);
    "m <= W1*w1 < m + w1", p.m <= p.big_w1 * p.w1 && p.big_w1 * p.w1 < p.m + p.w1;
    "ell <= W3b*w3 and W3a*w3 <= cl", p.ell <= p.w3b * p.w3 && p.w3a * p.w3 <= p.cl;
    "W3a*w3 <= D", p.w3a * p.w3 <= p.d;
    "ell + 1 <= W4*w4", p.ell + 1 <= p.big_w4 * p.w4;
    "mx + my = m", p.mx + p.my = p.m;
    "2 <= mx - my", 2 <= p.mx - p.my;
    "gradBits <= D", p.grad_bits <= p.d;
    "no window straddles mx", p.mx mod p.w1 = 0;
    "the tables fit one prime's stride",
      p.off_l3c = p.big_w1 * pow2 p.w1
      && p.off_l3b = p.off_l3c + (p.w3a * p.w3b + 2) * pow2 (2 * p.w3)
      && p.off_l3b + 4 * p.w3a * p.w3b * pow2 (2 * p.w3) <= p.off_l3a
      && p.off_l3a < p.off_l4
      && p.off_l4 + p.big_w4 * 2 * pow2 p.w4 <= p.prime_stride ] in
  List.filter_map (fun (label, ok) -> if ok then None else Some label) checks

(* ---- primes and their Lucas certificates ------------------------------ *)

let lucas_bound = 823 * 823

(* The prime factors of n with multiplicity, ascending (n < 2^22). *)
let factor n =
  let rec go n q acc =
    if n = 1 then List.rev acc
    else if q * q > n then List.rev (n :: acc)
    else if n mod q = 0 then go (n / q) q (q :: acc)
    else go n (q + 1) acc in
  go n 2 []

let distinct l = List.sort_uniq compare l

let powmod b e m =
  let rec go b e acc =
    if e = 0 then acc
    else go (b * b mod m) (e lsr 1) (if e land 1 = 1 then acc * b mod m else acc) in
  go (b mod m) e (1 mod m)

type cert = { p : int; root : int; fs : int list; ds : int list }

(* `lucas2 22 p a fs ds`'s certificate, with a the least primitive root, when every distinct
   factor of p - 1 passes `trialOK` (below 823^2). *)
let certificate p =
  let fs = factor (p - 1) in
  let ds = distinct fs in
  if List.exists (fun q -> q >= lucas_bound) ds then None
  else
    let primitive a = List.for_all (fun q -> powmod a ((p - 1) / q) p <> 1) ds in
    let rec find a = if primitive a then a else find (a + 1) in
    Some { p; root = find 2; fs; ds }

let sieve hi =
  let s = Bytes.make (hi + 1) '\001' in
  Bytes.set s 0 '\000'; Bytes.set s 1 '\000';
  let i = ref 2 in
  while !i * !i <= hi do
    if Bytes.get s !i = '\001' then begin
      let j = ref (!i * !i) in
      while !j <= hi do Bytes.set s !j '\000'; j := !j + !i done end;
    incr i done;
  s

(* Every prime p with 2^(ell-1) < p <= 2^ell, p - 1 < 2^cl, that has a certificate. *)
let candidates p =
  let hi = min (pow2 p.ell) (pow2 p.cl) in
  let s = sieve hi in
  let out = ref [] in
  for q = hi downto pow2 (p.ell - 1) + 1 do
    if Bytes.get s q = '\001' then
      match certificate q with Some c -> out := c :: !out | None -> ()
  done;
  !out

(* ---- the window products ---------------------------------------------- *)

(* winProd(w1, mx, j, a) of `Gidney2025.prog`: bit b of the window address a selects
   g^(2^(j*w1+b)) below mx and h^(2^(j*w1+b-mx)) from mx up to m. Row j is its 2^w1 values. *)
let window_rows p ~n ~g ~h =
  let sq x = Z.erem (Z.mul x x) n in
  let rows = Array.make p.big_w1 [||] in
  let gp = ref g and hp = ref h in    (* g^(2^bit), h^(2^(bit - mx)) at the current bit *)
  for j = 0 to p.big_w1 - 1 do
    let bases = Array.init p.w1 (fun b ->
      let bit = j * p.w1 + b in
      let v = if bit < p.mx then !gp else if bit < p.m then !hp else Z.one in
      if bit < p.mx then gp := sq !gp else if bit < p.m then hp := sq !hp;
      v) in
    let vals = Array.make (pow2 p.w1) Z.one in
    for a = 1 to pow2 p.w1 - 1 do
      let low = a land (-a) in
      let b = ref 0 in
      while 1 lsl !b <> low do incr b done;
      vals.(a) <- Z.erem (Z.mul vals.(a lxor low) bases.(!b)) n
    done;
    rows.(j) <- vals
  done;
  rows

(* The primes of [cands] that divide some window product: the factors among them of
   gcd(prod cands, winRow j), winRow j the integer product of row j's values (as
   `RSA2048Residue.Multipliers.window_condition` states the condition). *)
let window_failures rows cands =
  let prod = List.fold_left (fun acc c -> Z.mul acc (Z.of_int c.p)) Z.one cands in
  let bad = Hashtbl.create 64 in
  Array.iter (fun vals ->
    let row = Array.fold_left Z.mul Z.one vals in
    let gcd = Z.gcd prod row in
    if not (Z.equal gcd Z.one) then
      List.iter (fun c -> if Z.divisible gcd (Z.of_int c.p) then Hashtbl.replace bad c.p ()) cands)
    rows;
  Hashtbl.fold (fun p () acc -> p :: acc) bad [] |> List.sort compare

(* ---- the residue system ------------------------------------------------ *)

let product cs = List.fold_left (fun acc c -> Z.mul acc (Z.of_int c.p)) Z.one cs

(* |x bmod n|, the balanced residue's size, as the program's `bmodAbs`. *)
let bmod_abs x n =
  let r = Z.erem x n in
  let r' = Z.sub n r in
  if Z.leq r r' then r else r'

let deviation_ok ~f ~n l = Z.lt (Z.mul (Z.shift_left Z.one f) (bmod_abs l n)) n

let covers ~n ~big_w1 l = Z.geq l (Z.pow n big_w1)

(* The largest certified, window-clean primes, in descending order, until their product
   exceeds N^W1 by [slack] bits and their count is a multiple of [multiple] (the lanes of a
   program that runs [multiple] primes at once). *)
let initial_set ?(multiple = 1) ~n ~big_w1 ~slack cands =
  let need = Z.mul (Z.pow n big_w1) (Z.shift_left Z.one slack) in
  let rec take acc k l = function
    | _ when Z.geq l need && k mod multiple = 0 -> List.rev acc
    | [] -> invalid_arg "residue instance: too few primes for N^W1"
    | c :: rest -> take (c :: acc) (k + 1) (Z.mul l (Z.of_int c.p)) rest in
  take [] 0 Z.one (List.sort (fun a b -> compare b.p a.p) cands)

(* A double swap: two primes of the set replaced by two primes outside it, chosen so that
   the product stays at least N^W1 and 2^f * |L bmod N| < N. Trials are the products
   L * (b1 b2) / (a1 a2) mod N for a1 <> a2 from [outs] (set members) and b1 <> b2 from
   [ins] (non-members). One process scans the first swaps congruent to [worker] modulo
   [workers] (independent processes share no heap; OCaml 5 domains stall on minor GCs of
   this allocation-heavy loop), in the order [seed] fixes; [progress] is told the trials. *)
type swap = { out1 : int; out2 : int; in1 : int; in2 : int; residue : Z.t }

let search_swap ~n ~f ~worker ~workers ~seed ~progress ~lmod ~outs ~ins =
  let outs = Array.of_list outs and ins = Array.of_list ins in
  let ni = Array.length ins in
  (* u.(k) = b * a^-1 mod N for the single swap k = (a, b) *)
  let inv = Array.map (fun a -> Z.invert (Z.of_int a) n) outs in
  let k = Array.length outs * ni in
  let u = Array.init k (fun idx -> Z.erem (Z.mul (Z.of_int ins.(idx mod ni)) inv.(idx / ni)) n) in
  let bound = Z.shift_right n f in      (* |t| <= bound  ==> 2^f |t| <= N; strict below *)
  let hi = Z.sub n bound in
  let order = Array.init k (fun i -> i) in
  let st = Random.State.make [| seed |] in
  for i = k - 1 downto 1 do
    let j = Random.State.int st (i + 1) in
    let t = order.(i) in order.(i) <- order.(j); order.(j) <- t done;
  let found = ref None and trials = ref 0 in
  let i = ref worker in
  while Option.is_none !found && !i < k do
    let s1 = order.(!i) in
    let a1 = s1 / ni and b1 = s1 mod ni in
    let xi = Z.erem (Z.mul lmod u.(s1)) n in
    let s2 = ref 0 in
    while Option.is_none !found && !s2 < k do
      let a2 = !s2 / ni and b2 = !s2 mod ni in
      if a2 > a1 && b2 <> b1 then begin
        incr trials;
        let t = Z.erem (Z.mul xi u.(!s2)) n in
        if Z.lt t bound || Z.gt t hi then
          found := Some { out1 = outs.(a1); out2 = outs.(a2); in1 = ins.(b1); in2 = ins.(b2); residue = t }
      end;
      incr s2
    done;
    progress !trials;
    i := !i + workers
  done;
  !found

(* ---- the inputs file ------------------------------------------------- *)

let int_list l = "[" ^ String.concat "," (List.map string_of_int l) ^ "]"

(* The VM's --inputs lines, in the order of the installed instance's file. [arrays] are the
   synthesis tables (tSynth, synthAnc, synthBits), copied unchanged: they depend on gradBits only.
   With [lanes], the record top and the table bounds are the prime-lane program's. *)
let inputs_lines ?lanes p ~n ~g ~h ~ehd ~primes ~arrays =
  let np = List.length primes in
  let rec_top, tanf_length, tbar_length = top_and_tables ?lanes p ~primes:np in
  let sh_t = Z.numbits n - p.f in
  let trunc = Z.shift_right n sh_t in
  let ps = List.map (fun c -> c.p) primes in
  [ "P", string_of_int np;
    "trunc", Z.to_string trunc;
    "recTop", string_of_int rec_top;
    "ehLogD", Z.to_string ehd;
    "recBase", string_of_int (rec_base p ~primes:np);
    "cb", string_of_int (cb p ~primes:np);
    "primeStride", string_of_int p.prime_stride;
    "offL1", "0";
    "offL3a", string_of_int p.off_l3a;
    "offL3b", string_of_int p.off_l3b;
    "offL3c", string_of_int p.off_l3c;
    "offL4", string_of_int p.off_l4;
    "modN", Z.to_string n;
    "shT", string_of_int sh_t;
    "baseG", Z.to_string g;
    "baseH", Z.to_string h;
    "Pmod", int_list ps;
    "Pm1", int_list (List.map (fun q -> q - 1) ps);
    "Tanf", Printf.sprintf "bound[%d,0,%d]" tanf_length (pow2 (tanf_width p) - 1);
    "Tbar", Printf.sprintf "bound[%d,0,255]" tbar_length ]
  @ arrays

(* key=value lines of an inputs file (the VM's format: one binding per line). *)
let read_inputs path =
  let ic = open_in path in
  let rec go acc = match input_line ic with
    | line -> (match String.index_opt line '=' with
        | Some i -> go ((String.sub line 0 i, String.sub line (i + 1) (String.length line - i - 1)) :: acc)
        | None -> go acc)
    | exception End_of_file -> close_in ic; List.rev acc in
  go []

let parse_int_list s =
  let s = String.trim s in
  let inner = String.sub s 1 (String.length s - 2) in
  if inner = "" then [] else List.map int_of_string (String.split_on_char ',' inner)
