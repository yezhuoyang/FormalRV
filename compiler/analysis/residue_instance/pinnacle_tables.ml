(* Pinnacle's lookup table T at an instance, and its set-bit certificate (Pinnacle F22: a table word
   written by one fan-out costs its set bits).

   `FormalRV/Audit/Pinnacle/Pinnacle.prog/main.spec.prog` states T's contents. Per prime index i < P,
   at base i*primeStride, T holds the regions L1 (offL1: W1 windows of 2^w1 words, width D), T3Forward
   (pnT3Forward: W3a*W3b blocks of 2^(2w3), width ell+1), T3Inverse and T3Subtract (pnT3Inverse,
   pnT3Subtract: a pair of blocks per (j, k)), T3Initial (pnT3Initial: one block, width ell) and T4
   (pnT4: a pair of 2^w4 blocks per j < W4, width f+1); at prime index P only the tail's L1. Every
   block holds the algebraic normal form of its lookup values: the program reads
   value(x) = XOR of T[tOff + m] over the m below x as bit sets (`pplAnfWord`), so
   T[tOff + m] = XOR of value(x) over the x below m. The values are the Gidney2025 header's
   `lookup1`, `lookup3cVal`, `lookup3aVal`, `lookup3aInvVal` and `lookup4Val`, over the instance's
   primes `Pmod`, generators `Gpr`, modulus N and the bases g, h of the window products `winProd`;
   `DLW`, which `lookup1` reads, holds each window product's logarithm below p - 1.

   A block's word m = 0 is written by `pplConstantWrite` (one X per set bit), its words m >= 1 by
   `pplWordFanout` (one CNOT per set bit). The certificate counts the set bits of each class of
   words per prime index, and names the table by a digest of its entries: what a listing that
   charges set bits only rests on. *)

open Residue_instance

let fail fmt = Printf.ksprintf (fun s -> invalid_arg ("pinnacle tables: " ^ s)) fmt

(* The parameter point *)

type point = {
  primes : int; (* P *)
  m : int;
  mx : int;
  d : int;
  ell : int;
  f : int;
  w1 : int;
  big_w1 : int;
  w3 : int;
  w3a : int;
  w3b : int;
  w4 : int;
  big_w4 : int;
  trunc : Z.t;
  sh_t : int;
  stride : int;
  off_l1 : int;
  t3_forward : int;
  t3_inverse : int;
  t3_subtract : int;
  t3_initial : int;
  t4 : int;
}

let point_of_inputs (kv : (string * string) list) : point =
  let get k = match List.assoc_opt k kv with Some v -> String.trim v | None -> fail "point: no %s" k in
  let i k = int_of_string (get k) in
  {
    primes = i "P";
    m = i "m";
    mx = i "mx";
    d = i "D";
    ell = i "ell";
    f = i "f";
    w1 = i "w1";
    big_w1 = i "W1";
    w3 = i "w3";
    w3a = i "W3a";
    w3b = i "W3b";
    w4 = i "w4";
    big_w4 = i "W4";
    trunc = Z.of_string (get "trunc");
    sh_t = i "shT";
    stride = i "primeStride";
    off_l1 = i "offL1";
    t3_forward = i "pnT3Forward";
    t3_inverse = i "pnT3Inverse";
    t3_subtract = i "pnT3Subtract";
    t3_initial = i "pnT3Initial";
    t4 = i "pnT4";
  }

(* The layout the program's table clauses read must tile one prime's stride: every index of T is
   one block's word, so T is fully defined. *)
let layout_errors (p : point) =
  let b2 k = pow2 k in
  let l1 = p.big_w1 * b2 p.w1 and nb = p.w3a * p.w3b * b2 (2 * p.w3) in
  let regions =
    [
      ("L1", p.off_l1, l1);
      ("T3Forward", p.t3_forward, nb);
      ("T3Inverse", p.t3_inverse, 2 * nb);
      ("T3Subtract", p.t3_subtract, 2 * nb);
      ("T3Initial", p.t3_initial, b2 (2 * p.w3));
      ("T4", p.t4, 2 * p.big_w4 * b2 p.w4);
    ]
  in
  let sorted = List.sort (fun (_, a, _) (_, b, _) -> compare a b) regions in
  let rec tiles at = function
    | [] ->
        if at = p.stride then [] else [ Printf.sprintf "the regions end at %d, the stride is %d" at p.stride ]
    | (name, off, len) :: rest ->
        if off <> at then [ Printf.sprintf "%s starts at %d, the region before ends at %d" name off at ]
        else tiles (off + len) rest
  in
  tiles 0 sorted
  @ if p.d > 62 || p.ell + 1 > 62 || p.f + 1 > 62 then [ "a word is wider than 62 bits" ] else []

(* T's extent: every prime's stride and the tail's L1 *)
let extent (p : point) = (p.primes * p.stride) + p.off_l1 + (p.big_w1 * pow2 p.w1)

(* The instance *)

type instance = { n : Z.t; g : Z.t; h : Z.t; ps : int array; gs : int array }

(* The window products' point: the fields `window_rows` and `candidates` read. *)
let residue_point (p : point) : Residue_instance.point =
  {
    m = p.m;
    mx = p.mx;
    my = p.m - p.mx;
    w1 = p.w1;
    big_w1 = p.big_w1;
    d = p.d;
    cl = p.ell;
    ell = p.ell;
    f = p.f;
    w3 = p.w3;
    w3a = p.w3a;
    w3b = p.w3b;
    w4 = p.w4;
    big_w4 = p.big_w4;
    grad_bits = 0;
    top = 0;
    prime_stride = p.stride;
    off_l3a = 0;
    off_l3b = 0;
    off_l3c = 0;
    off_l4 = 0;
  }

(* The instance the assumed point leaves open, by the rule of `gen_residue_instance`: the largest
   certified primes of (2^(ell-1), 2^ell] that divide no window product, their least primitive roots
   as generators, in ascending order. The point does not ask that their product cover N^W1; the
   caller reports whether it does. *)
let choose (p : point) ~n ~g ~h : instance * Z.t array array =
  let rp = residue_point p in
  let rows = window_rows rp ~n ~g ~h in
  let cands = candidates rp in
  let bad = window_failures rows cands in
  let clean = List.filter (fun c -> not (List.mem c.p bad)) cands in
  let desc = List.sort (fun a b -> compare b.p a.p) clean in
  if List.length desc < p.primes then
    fail "%d clean primes of %d bits, the point needs %d" (List.length desc) p.ell p.primes;
  let chosen = List.filteri (fun i _ -> i < p.primes) desc |> List.sort (fun a b -> compare a.p b.p) in
  ( {
      n;
      g;
      h;
      ps = Array.of_list (List.map (fun c -> c.p) chosen);
      gs = Array.of_list (List.map (fun c -> c.root) chosen);
    },
    rows )

let instance_md5 (inst : instance) =
  Digest.to_hex
    (Digest.string
       (String.concat "\n"
          [
            Z.to_string inst.n;
            Z.to_string inst.g;
            Z.to_string inst.h;
            String.concat "," (Array.to_list (Array.map string_of_int inst.ps));
            String.concat "," (Array.to_list (Array.map string_of_int inst.gs));
          ]))

(* Words *)

let popcount (x : int) =
  let rec go x acc = if x = 0 then acc else go (x land (x - 1)) (acc + 1) in
  go x 0

(* the algebraic normal form of a block's values, in place: t[m] = XOR of value(x) over x below m *)
let anf (t : int array) (w : int) =
  for b = 0 to w - 1 do
    let bit = 1 lsl b in
    for m = 0 to (1 lsl w) - 1 do
      if m land bit <> 0 then t.(m) <- t.(m) lxor t.(m lxor bit)
    done
  done

(* value(x) read back from a block, as `pplAnfWord` reads it *)
let anf_value (t : int array) (w : int) (x : int) =
  let v = ref 0 in
  for m = 0 to (1 lsl w) - 1 do
    if m land x = m then v := !v lxor t.(m)
  done;
  !v

let powmod b e md =
  if md <= 1 then 0
  else
    let rec go b e acc =
      if e = 0 then acc else go (b * b mod md) (e lsr 1) (if e land 1 = 1 then acc * b mod md else acc)
    in
    go (b mod md) e (1 mod md)

(* The lookup values *)

let l3a ~w3 ~p ~g ~j ~k a =
  a land (pow2 w3 - 1) * pow2 (k * w3) mod p * powmod g ((a lsr w3) * pow2 (j * w3)) p mod p

(* The classes of words a certificate counts: the block's word 0 (`pplConstantWrite`) and its
   words m >= 1 (`pplWordFanout`), per region. *)
type region = L1 | T3Forward | T3Inverse | T3Subtract | T3Initial | T4

let regions = [ L1; T3Forward; T3Inverse; T3Subtract; T3Initial; T4 ]

let region_name = function
  | L1 -> "L1"
  | T3Forward -> "T3Forward"
  | T3Inverse -> "T3Inverse"
  | T3Subtract -> "T3Subtract"
  | T3Initial -> "T3Initial"
  | T4 -> "T4"

let region_width (p : point) = function
  | L1 -> p.d
  | T3Initial -> p.ell
  | T3Forward | T3Inverse | T3Subtract -> p.ell + 1
  | T4 -> p.f + 1

let classes = List.concat_map (fun r -> [ (r, `Const); (r, `Fan) ]) regions
let class_name (r, c) = region_name r ^ match c with `Const -> ".const" | `Fan -> ".fanout"

let class_index (r, c) =
  let rec go i = function [] -> fail "class" | x :: rest -> if x = (r, c) then i else go (i + 1) rest in
  go 0 classes

(* One prime index's words, with each block's region: [chunk] (length [len]) and [blocks], the
   blocks as (offset in the chunk, block bits, region). *)
type chunk = { words : int array; blocks : (int * int * region) list }

(* The per-prime state carried to the next prime index: the window logarithms of the last prime. *)
type state = {
  inst : instance;
  rows : Z.t array array; (* the window products, < N *)
  lmod : Z.t; (* resProd(P), the product of the primes *)
  logs : int array; (* scratch: the log table of one prime *)
  mutable prev_dl : int array; (* DLW of the previous prime index, [| |] before the first *)
}

let init (p : point) (inst : instance) (rows : Z.t array array) =
  if Array.length inst.ps <> p.primes then
    fail "the instance has %d primes, the point %d" (Array.length inst.ps) p.primes;
  {
    inst;
    rows;
    lmod = Array.fold_left (fun acc q -> Z.mul acc (Z.of_int q)) Z.one inst.ps;
    logs = Array.make (pow2 p.ell + 1) (-1);
    prev_dl = [||];
  }

(* DLW of prime index i: the logarithm below p - 1 of every window product mod p, to the base g *)
let window_logs (p : point) (st : state) (i : int) =
  let q = st.inst.ps.(i) and g = st.inst.gs.(i) in
  let logs = st.logs in
  let x = ref 1 in
  for k = 0 to q - 2 do
    logs.(!x) <- k;
    x := !x * g mod q
  done;
  if !x <> 1 then fail "%d^(p - 1) <> 1 mod %d" g q;
  let zq = Z.of_int q in
  let dl = Array.make (p.big_w1 * pow2 p.w1) 0 in
  Array.iteri
    (fun j vals ->
      Array.iteri
        (fun a v ->
          let r = Z.to_int (Z.rem v zq) in
          if r = 0 then fail "%d divides window product (%d, %d)" q j a;
          dl.((j * pow2 p.w1) + a) <- logs.(r))
        vals)
    st.rows;
  dl

(* The words of prime index i (i = P: the tail's L1 only). *)
let prime_chunk (p : point) (st : state) (i : int) : chunk =
  let tail = i = p.primes in
  let len = if tail then p.off_l1 + (p.big_w1 * pow2 p.w1) else p.stride in
  let words = Array.make len 0 and blocks = ref [] in
  let block ~off ~bits ~region (value : int -> int) =
    let b = Array.init (pow2 bits) value in
    let wmax = region_width p region in
    Array.iter
      (fun v ->
        if v < 0 || v lsr wmax <> 0 then fail "a %s value %d exceeds %d bits" (region_name region) v wmax)
      b;
    anf b bits;
    Array.blit b 0 words off (pow2 bits);
    blocks := (off, bits, region) :: !blocks
  in
  (* L1: (dl_i - dl_(i-1)) mod 2^D, dl_P = 0 *)
  let dl = if tail then Array.make (p.big_w1 * pow2 p.w1) 0 else window_logs p st i in
  let prev = st.prev_dl and md = pow2 p.d in
  for j = 0 to p.big_w1 - 1 do
    block
      ~off:(p.off_l1 + (j * pow2 p.w1))
      ~bits:p.w1 ~region:L1
      (fun a ->
        let cur = dl.((j * pow2 p.w1) + a)
        and before = if Array.length prev = 0 then 0 else prev.((j * pow2 p.w1) + a) in
        (cur + md - (before mod md)) mod md)
  done;
  st.prev_dl <- dl;
  if not tail then begin
    let q = st.inst.ps.(i) and g = st.inst.gs.(i) in
    let ginv = powmod g (q - 2) q in
    let e1 = pow2 (p.ell + 1) and nb = pow2 (2 * p.w3) in
    block ~off:p.t3_initial ~bits:(2 * p.w3) ~region:T3Initial (fun a -> powmod g a q);
    for j = 0 to p.w3a - 1 do
      for k = 0 to p.w3b - 1 do
        let s = (j * p.w3b) + k in
        let fwd a = l3a ~w3:p.w3 ~p:q ~g ~j ~k a and inv a = l3a ~w3:p.w3 ~p:q ~g:ginv ~j ~k a in
        block
          ~off:(p.t3_forward + (s * nb))
          ~bits:(2 * p.w3) ~region:T3Forward
          (fun a -> (e1 - ((q - fwd a) mod q)) mod e1);
        block
          ~off:(p.t3_inverse + (2 * s * nb))
          ~bits:(2 * p.w3) ~region:T3Inverse
          (fun a -> (e1 - (q - inv a)) mod e1);
        block ~off:(p.t3_inverse + (((2 * s) + 1) * nb)) ~bits:(2 * p.w3) ~region:T3Inverse inv;
        block
          ~off:(p.t3_subtract + (2 * s * nb))
          ~bits:(2 * p.w3) ~region:T3Subtract
          (fun a -> (e1 - fwd a) mod e1);
        block
          ~off:(p.t3_subtract + (((2 * s) + 1) * nb))
          ~bits:(2 * p.w3) ~region:T3Subtract
          (fun a -> (q - fwd a) mod q)
      done
    done;
    (* T4: lookup4Val = ((contribOf(L, p) * 2^(j*w4) * a mod L mod N) >> shT) mod trunc *)
    let zq = Z.of_int q in
    let lq = Z.div st.lmod zq in
    let c = Z.mul lq (Z.of_int (powmod (Z.to_int (Z.rem lq zq)) (q - 2) q)) in
    let nmod = st.inst.n in
    let f1 = pow2 (p.f + 1) and tr = Z.to_int p.trunc in
    for j = 0 to p.big_w4 - 1 do
      let r = Z.erem (Z.shift_left c (j * p.w4)) st.lmod in
      let l4 = Array.make (pow2 p.w4) 0 in
      let acc = ref Z.zero in
      for a = 0 to pow2 p.w4 - 1 do
        l4.(a) <- Z.to_int (Z.erem (Z.shift_right (Z.erem !acc nmod) p.sh_t) p.trunc);
        acc := Z.add !acc r;
        if Z.geq !acc st.lmod then acc := Z.sub !acc st.lmod
      done;
      block
        ~off:(p.t4 + (2 * j * pow2 p.w4))
        ~bits:p.w4 ~region:T4
        (fun a -> (f1 - ((tr - l4.(a)) mod tr)) mod f1);
      block
        ~off:(p.t4 + (((2 * j) + 1) * pow2 p.w4))
        ~bits:p.w4 ~region:T4
        (fun a -> f1 - (tr - ((tr - l4.(a)) mod tr)))
    done
  end;
  { words; blocks = List.rev !blocks }

(* The certificate *)

(* The set bits of a chunk per class, and the class's word and bit counts. *)
let chunk_counts (c : chunk) =
  let set = Array.make (List.length classes) 0 and words = Array.make (List.length classes) 0 in
  List.iter
    (fun (off, bits, region) ->
      for m = 0 to pow2 bits - 1 do
        let k = class_index (region, if m = 0 then `Const else `Fan) in
        set.(k) <- set.(k) + popcount c.words.(off + m);
        words.(k) <- words.(k) + 1
      done)
    c.blocks;
  (set, words)

(* A chunk's entries as bytes, eight little-endian bytes each: what the table digest hashes. *)
let chunk_bytes (c : chunk) =
  let b = Bytes.create (8 * Array.length c.words) in
  Array.iteri (fun i v -> Bytes.set_int64_le b (8 * i) (Int64.of_int v)) c.words;
  b

type certificate = {
  table_md5 : string; (* md5 of the P + 1 chunk md5s, in prime-index order *)
  inst_md5 : string;
  counts : int array array; (* counts.(class).(prime index) *)
  class_words : int array; (* the words of each class over the whole table *)
}

(* Stream every prime index's chunk to [f] (in order) and build the certificate. *)
let certify ?(f = fun (_ : int) (_ : chunk) -> ()) (p : point) (st : state) : certificate =
  let nc = List.length classes in
  let counts = Array.init nc (fun _ -> Array.make (p.primes + 1) 0) and class_words = Array.make nc 0 in
  let digests = Buffer.create (16 * (p.primes + 1)) in
  for i = 0 to p.primes do
    let c = prime_chunk p st i in
    let set, words = chunk_counts c in
    Array.iteri
      (fun k s ->
        counts.(k).(i) <- s;
        class_words.(k) <- class_words.(k) + words.(k))
      set;
    Buffer.add_string digests (Digest.bytes (chunk_bytes c));
    f i c
  done;
  {
    table_md5 = Digest.to_hex (Digest.string (Buffer.contents digests));
    inst_md5 = instance_md5 st.inst;
    counts;
    class_words;
  }

let certificate_lines (p : point) (c : certificate) =
  let totals = Array.map (Array.fold_left ( + ) 0) c.counts in
  [
    ("certificate", "pinnacle-table-counts-v1");
    ("table", "T");
    ("table_md5", c.table_md5);
    ("instance_md5", c.inst_md5);
    ("extent", string_of_int (extent p));
    ("primes", string_of_int p.primes);
  ]
  @ List.concat
      (List.mapi
         (fun k cls ->
           let name = class_name cls in
           [
             ("width." ^ name, string_of_int (region_width p (fst cls)));
             ("words." ^ name, string_of_int c.class_words.(k));
             ("set." ^ name, string_of_int totals.(k));
             ("counts." ^ name, int_list (Array.to_list c.counts.(k)));
           ])
         classes)

(* The concrete slice of a small point *)

(* T[lo, hi) as one list, its words' set-bit counts (`Tpop`) and, per word, its set bits'
   positions from the top bit down, padded with 0 to the width w (`Tpos`, entry e*w + t). *)
let slice_tables (words : int -> int) ~lo ~hi ~w =
  let t = List.init (hi - lo) (fun e -> words (lo + e)) in
  let pop = List.map popcount t in
  let pos =
    List.concat_map
      (fun v ->
        let set = List.filter (fun b -> (v lsr b) land 1 = 1) (List.init w (fun b -> w - 1 - b)) in
        set @ List.init (w - List.length set) (fun _ -> 0))
      t
  in
  (t, pop, pos)
