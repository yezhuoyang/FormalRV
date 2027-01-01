(* The recorded GCD's division and multiplication predicates of the Lean audit
   (FormalRV/Audit/IonQ/Semantic/Failure/Window.lean `DivOk`, `MulOk`), transcribed on Zarith
   integers definition by definition, with Lean's natural-number subtraction (truncated at zero).
   `div_ok` and `mul_ok` decide them for one input pair; `Failure/WindowCount.QD` and `QM` count
   the pairs `(u, v)`, `u ≠ 0`, on which they fail.  `record` and `rec_gen` decide the record's
   predicates (`Run/GcdRound.RecExact`, `Failure/GcdCount.RecGen`) for one input `u`;
   `Failure/GcdCount.RB` counts the inputs on which they fail, and the audit's failure bound takes
   the paper's fraction of such inputs as its premise.  The Lean names are given beside each
   definition. *)

type par = { nb : int; kap : int; del : int; tau : int; k : Z.t; pad : int; tr : int; ng : int; nfix : int }

let pow2 i = Z.shift_left Z.one i
let nsub a b = if a >= b then a - b else 0
let zsub a b = if Z.geq a b then Z.sub a b else Z.zero
let bit v i = Z.testbit v i
let modp2 v i = Z.logand v (Z.pred (pow2 i))

(* Run/ModAdd.cmplN, WordContract.setRegN *)
let cmpl_n d v = Z.sub (Z.pred (pow2 d)) (modp2 v d)

let set_reg z base n v =
  Z.add
    (Z.add (modp2 z base) (Z.mul (pow2 base) (modp2 v n)))
    (Z.mul (pow2 (base + n)) (Z.shift_right z (base + n)))

(* QParamSpec.BasisCarryTree.carryAtB, read through Failure/Ops.carryAtB_mod *)
let carry u v w = Z.geq (Z.add (modp2 u w) (modp2 v w)) (pow2 w)

(* Run/GcdStep.xorAll, shrVal, shlVal, gsA, gsW, gsM *)
let xor_all c d v = if c then cmpl_n d v else v
let shr_val d v = if bit v 0 then cmpl_n d (Z.shift_right (modp2 v d) 1) else Z.shift_right (modp2 v d) 1
let shl_val d v = if bit v (d - 1) then cmpl_n d (Z.shift_left v 1) else modp2 (Z.shift_left v 1) d
let gs_a u w = bit w 1 <> bit u 1

let gs_w d u w =
  let a = gs_a u w in
  shr_val d (xor_all a d (Z.add u (xor_all a d w)))

let gs_m d tr u w =
  gs_a u w && carry (Z.shift_right u (nsub d tr)) (cmpl_n tr (Z.shift_right (gs_w d u w) (nsub d tr))) tr

(* Run/GcdGroup.gcdD, gcdT *)
let gcd_d n pad i = min (n + 2) (nsub (n + pad + 2) (1000 * i / 1413))
let gcd_t n pad tr i = min tr (nsub (n + pad + 2) (1000 * i / 1413))

(* Run/GcdValue.recStep, recUW (all steps), NoWrap *)
let rec_step d t (u, w) = if gs_m d t u w then (gs_w d u w, u) else (u, gs_w d u w)

let rec_uw p u0 w0 =
  let ns = 3 * p.ng in
  let a = Array.make (ns + 1) (u0, w0) in
  for k = 0 to ns - 1 do
    a.(k + 1) <- rec_step (gcd_d p.nb p.pad k) (gcd_t p.nb p.pad p.tr k) a.(k)
  done;
  a

let no_wrap d u w = if gs_a u w then Z.leq u w else Z.lt (Z.add u w) (pow2 d)
let modulus p = Z.sub (pow2 p.nb) p.k

(* Run/GcdRound.RecExact, with Run/GcdValue.RecFits, RecNoWrap; and the record's flags recA, recM *)
let record p x =
  let pm = modulus p in
  let uw = rec_uw p pm (Z.add (Z.mul (Z.of_int 2) x) pm) in
  let ns = 3 * p.ng in
  let fits = ref true and nowrap = ref true in
  for k = 0 to ns do
    let u, w = uw.(k) in
    let d = gcd_d p.nb p.pad k in
    if not (Z.lt u (pow2 d) && Z.lt w (pow2 d)) then fits := false;
    if k < ns && not (no_wrap d u w) then nowrap := false
  done;
  let ends =
    let u, w = uw.(ns) in
    Z.equal u Z.one && Z.equal w Z.one
  in
  let fa =
    Array.init ns (fun k ->
        let u, w = uw.(k) in
        gs_a u w)
  in
  let fm =
    Array.init ns (fun k ->
        let u, w = uw.(k) in
        gs_m (gcd_d p.nb p.pad k) (gcd_t p.nb p.pad p.tr k) u w)
  in
  (!fits && !nowrap && ends, fa, fm)

(* Failure/GcdCount.RecGen: before each replayed step 1 <= k < nS the record's registers are not
   both zero modulo p, their sum is not zero under an addition, and w is not zero under a
   subtraction past the steps that swap zero and the modulus *)
let rec_gen p x =
  let pm = modulus p in
  let uw = rec_uw p pm (Z.add (Z.mul (Z.of_int 2) x) pm) in
  let zero v = Z.equal (Z.erem v pm) Z.zero in
  let ok = ref true in
  for k = 1 to (3 * p.ng) - 1 do
    let u, w = uw.(k) in
    let a = gs_a u w in
    if zero u && zero w then ok := false;
    if (not a) && zero (Z.add u w) then ok := false;
    if nsub (p.nfix + 1) k = 0 && a && zero w then ok := false
  done;
  !ok

(* Run/ModAdd.wrapCarry, wrapVal, wrapCmp; Run/Frame.wrapOk *)
let wrap_carry w t x tv = carry x (Z.shift_right tv t) w

let wrap_val w kap t kk x tv =
  let s = set_reg tv t w (Z.add x (Z.shift_right tv t)) in
  set_reg s 0 kap (Z.add (if wrap_carry w t x tv then kk else Z.zero) s)

let wrap_cmp w kap del t kk x tv =
  carry
    (Z.shift_right x (nsub w del))
    (cmpl_n del (Z.shift_right (wrap_val w kap t kk x tv) (nsub (t + w) del)))
    del

let wrap_ok w kap del t kk x tv = wrap_carry w t x tv = wrap_cmp w kap del t kk x tv

(* Run/GcdDivAdd.xorLow, addLow, divAddVal, fixLow; Run/Square.flipIf; Run/HalveMod *)
let xor_low c n v = set_reg v 0 n (xor_all c n v)
let add_low n kap kk a v = set_reg v 0 n (wrap_val n kap 0 kk a v)
let flip_if c t v = if c then Z.logxor v (pow2 t) else v
let cmpl_low kap v = set_reg v 0 kap (cmpl_n kap v)

let hm_sub n kap kk v =
  let c = cmpl_low kap v in
  cmpl_low kap (set_reg c 0 kap (Z.add (if bit c n then kk else Z.zero) c))

let hm_shr n v = set_reg v 0 n (shr_val n v)

let hm_end n v =
  let v1 = flip_if (bit v n) (n - 1) v in
  flip_if (bit v1 (n - 1)) n v1

let halve_val n kap kk b = hm_end n (hm_shr n (hm_sub n kap kk (flip_if (bit b 0) n b)))
let div_add_val n kap kk z a b = halve_val n kap kk (xor_low z n (add_low n kap kk a (xor_low z n b)))

(* Run/ModNeg.topAll, Run/ZeroPSwap.zswapVal *)
let top_all n tau v =
  let b0 = bit v 0 in
  let rec go i = i >= tau || (bit v (n - 1 - i) = b0 && go (i + 1)) in
  go 0

let zswap_val n tau kk z tv = Z.logxor tv (if z && top_all n tau tv then Z.sub (pow2 n) kk else Z.zero)
let fix_low n tau fix kk z v = if fix = 0 then v else set_reg v 0 n (zswap_val n tau kk z v)

(* Run/HalveMod.dmStart, dmShl, dmAdd, doubleVal *)
let dm_start n v =
  let v1 = flip_if (bit v (n - 1)) n v in
  flip_if (bit v1 n) (n - 1) v1

let dm_shl n v = set_reg v 0 n (shl_val n v)
let dm_add n kap kk v = set_reg v 0 kap (Z.add (if bit v n then kk else Z.zero) v)

let double_val n kap kk b =
  let v = dm_add n kap kk (dm_shl n (dm_start n b)) in
  flip_if (bit v 0) n v

(* Run/GcdMulStep.mulStepVal, Run/GcdDivAdd.cswapA *)
let mul_step_val n kap tau fix kk z a b =
  fix_low n tau fix kk z (xor_low (not z) n (add_low n kap kk a (xor_low (not z) n (double_val n kap kk b))))

let cswap_a c a b = if c then b else a

(* Run/GcdArith.HalveExact, DoubleExact, ZswapExact, DivAddExact, DivStepExact, MulStepExact *)
let halve_exact kap kk b = (not (bit b 0)) || Z.leq kk (modp2 b kap)

let double_exact n kap kk b =
  let pm = Z.sub (pow2 n) kk in
  if Z.lt b (pow2 (n - 1)) then Z.lt (Z.mul (Z.of_int 2) b) pm
  else Z.lt (Z.add kk (modp2 (Z.mul (Z.of_int 2) (zsub b (pow2 (n - 1)))) kap)) (pow2 kap)

let zswap_exact n tau kk z tv =
  (not (z && top_all n tau tv)) || Z.equal tv Z.zero || Z.equal tv (Z.sub (pow2 n) kk)

(* the wrap addition's low kap bits do not overflow when K is added after a carry (the second
   conjunct of Run/ModArith.AddOk) *)
let kap_ok n kap kk x tv =
  let s = Z.add x tv in
  Z.lt (Z.add (modp2 (modp2 s n) kap) (if Z.geq s (pow2 n) then kk else Z.zero)) (pow2 kap)

let div_add_exact n kap kk z a b =
  let pm = Z.sub (pow2 n) kk in
  let xb = xor_all z n b in
  let s = xor_all z n (wrap_val n kap 0 kk a xb) in
  Z.lt a pm && Z.lt b (pow2 n) && kap_ok n kap kk a xb && Z.lt s pm && halve_exact kap kk s

let div_step_exact n kap tau fix kk z a b =
  (fix = 0 || zswap_exact n tau kk z b) && div_add_exact n kap kk z a (fix_low n tau fix kk z b)

let mul_step_exact n kap tau fix kk z a b =
  let pm = Z.sub (pow2 n) kk in
  let xd = xor_all (not z) n (double_val n kap kk b) in
  let s = xor_all (not z) n (wrap_val n kap 0 kk a xd) in
  Z.lt a pm && Z.lt b pm && double_exact n kap kk b && kap_ok n kap kk a xd
  && (fix = 0 || zswap_exact n tau kk z s)
  && Z.lt (mul_step_val n kap tau fix kk z a b) pm

(* Run/GcdValue.divAB: the division's registers before each step 0 ≤ k ≤ nS. *)
let div_states p fa fm y ns =
  let st = Array.make (ns + 1) (Z.zero, y) in
  if ns >= 1 then st.(1) <- (if fm.(0) then (y, Z.zero) else (Z.zero, y));
  for k = 1 to ns - 1 do
    let a, b = st.(k) in
    let fix = nsub (p.nfix + 1) k in
    let d = div_add_val p.nb p.kap p.k fa.(k) a (fix_low p.nb p.tau fix p.k fa.(k) b) in
    st.(k + 1) <- (if fm.(k) then (d, a) else (a, d))
  done;
  st

(* Run/GcdValue.mulAB: the multiplication's registers after undoing the last d steps,
   0 ≤ d ≤ nS. *)
let mul_states p fa fm y ns =
  let st = Array.make (ns + 1) (y, y) in
  for d = 0 to ns - 1 do
    let a, b = st.(d) in
    let j = ns - 1 - d in
    let fix = nsub (p.nfix + 1) j in
    let a' = cswap_a fm.(j) a b and b' = if fm.(j) then a else b in
    st.(d + 1) <- (a', mul_step_val p.nb p.kap p.tau fix p.k fa.(j) a' b')
  done;
  st

(* Run/GcdValue.DivExact and Run/GcdSign.DivSign: the steps 1 ≤ k < nS. *)
let div_replay p fa fm y =
  let ns = 3 * p.ng in
  let st = div_states p fa fm y ns in
  let exact = ref true and sign = ref true in
  for k = 1 to ns - 1 do
    let a, b = st.(k) in
    let fix = nsub (p.nfix + 1) k in
    if not (div_step_exact p.nb p.kap p.tau fix p.k fa.(k) a b) then exact := false;
    if not (wrap_ok p.nb p.kap p.del 0 p.k a (xor_low fa.(k) p.nb (fix_low p.nb p.tau fix p.k fa.(k) b))) then
      sign := false
  done;
  (!exact, !sign)

(* Run/GcdValue.MulExact and Run/GcdSign.MulSign: the steps d + 1 < nS. *)
let mul_replay p fa fm y =
  let ns = 3 * p.ng in
  let st = mul_states p fa fm y ns in
  let exact = ref true and sign = ref true in
  for d = 0 to ns - 2 do
    let a, b = st.(d) in
    let j = ns - 1 - d in
    let fix = nsub (p.nfix + 1) j in
    let a' = cswap_a fm.(j) a b and b' = if fm.(j) then a else b in
    if not (mul_step_exact p.nb p.kap p.tau fix p.k fa.(j) a' b') then exact := false;
    if not (wrap_ok p.nb p.kap p.del 0 p.k a' (xor_low (not fa.(j)) p.nb (double_val p.nb p.kap p.k b'))) then
      sign := false
  done;
  (!exact, !sign)

(* Failure/Window.DivOk and MulOk: the record of `u`, the replay on `v`, and the replay's signs.
   Returns the three parts. *)
let div_ok p u v =
  let r, fa, fm = record p u in
  let e, s = div_replay p fa fm v in
  (r, e, s)

let mul_ok p u l =
  let r, fa, fm = record p u in
  let e, s = mul_replay p fa fm l in
  (r, e, s)
