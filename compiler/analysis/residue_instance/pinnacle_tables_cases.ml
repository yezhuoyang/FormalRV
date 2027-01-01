(* Pinnacle_tables against a direct reading of Pinnacle's table clauses, at a small point.

   Every block's words, read back as `pplAnfWord` reads them, must give the clause's value at every
   address; the values are computed here a second way, from the Gidney2025 header's definitions over
   arbitrary-precision integers (the logarithm by search, contribOf by Z.invert). Also checked: the
   certificate's counts are the words' set bits, the digest names the table, the installed Pinnacle
   point tiles its stride, and the slice tables list each word's set bits from the top. *)

open Pinnacle_tables

let checks = ref 0

let check name ok =
  incr checks;
  if not ok then (
    Printf.eprintf "FAIL %s\n" name;
    exit 1)

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir "FormalRV/Audit/Pinnacle/Resource/Inputs/Assumed/Assumed.inputs")
  then dir ^ "/"
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "pinnacle tables: repository root not found" else find_root parent

let root = find_root (Sys.getcwd ())

let n =
  let kv =
    Residue_instance.read_inputs (root ^ "FormalRV/Audit/Gidney2025/Resource/Inputs/Instance/rsa2048.inputs")
  in
  Z.of_string (String.trim (List.assoc "modN" kv))

(* A small point: 3 primes of 10 bits, 4 windows of 2 bits, blocks of 4 words. *)
let small =
  {
    primes = 3;
    m = 8;
    mx = 4;
    d = 16;
    ell = 10;
    f = 12;
    w1 = 2;
    big_w1 = 4;
    w3 = 1;
    w3a = 2;
    w3b = 2;
    w4 = 2;
    big_w4 = 2;
    trunc = Z.shift_right n (Z.numbits n - 12);
    sh_t = Z.numbits n - 12;
    stride = 116;
    off_l1 = 0;
    t3_forward = 16;
    t3_inverse = 32;
    t3_subtract = 64;
    t3_initial = 96;
    t4 = 100;
  }

let g = Z.of_int 5
and h = Z.of_int 7

(* the header's definitions, over Z *)
let zpow b e m = Z.powm (Z.of_int b) (Z.of_int e) (Z.of_int m) |> Z.to_int

let win_prod (p : point) j a =
  let e_g = ref Z.zero and e_h = ref Z.zero in
  for b = 0 to p.w1 - 1 do
    if (a lsr b) land 1 = 1 then begin
      let bit = (j * p.w1) + b in
      if bit < p.mx then e_g := Z.add !e_g (Z.shift_left Z.one bit)
      else if bit < p.m then e_h := Z.add !e_h (Z.shift_left Z.one (bit - p.mx))
    end
  done;
  Z.erem (Z.mul (Z.powm g !e_g n) (Z.powm h !e_h n)) n

let dlog q gq v =
  let rec go k x = if x = v then k else go (k + 1) (x * gq mod q) in
  go 0 1

let lookup_value (p : point) (inst : instance) i (region, idx, which) a =
  let q = if i < p.primes then inst.ps.(i) else 0 and gq = if i < p.primes then inst.gs.(i) else 0 in
  match region with
  | L1 ->
      let dw k =
        if k >= p.primes || k < 0 then 0
        else dlog inst.ps.(k) inst.gs.(k) (Z.to_int (Z.erem (win_prod p idx a) (Z.of_int inst.ps.(k))))
      in
      let md = 1 lsl p.d in
      (dw i + md - (dw (i - 1) mod md)) mod md
  | T3Initial -> zpow gq a q
  | T3Forward | T3Inverse | T3Subtract -> (
      let j = idx / p.w3b and k = idx mod p.w3b in
      let base gg =
        a mod (1 lsl p.w3) * (1 lsl (k * p.w3)) mod q * zpow gg ((a lsr p.w3) * (1 lsl (j * p.w3))) q mod q
      in
      let fwd = base gq and inv = base (zpow gq (q - 2) q) and e1 = 1 lsl (p.ell + 1) in
      match (region, which) with
      | T3Forward, _ -> (e1 - ((q - fwd) mod q)) mod e1
      | T3Inverse, 0 -> (e1 - (q - inv)) mod e1
      | T3Inverse, _ -> inv
      | T3Subtract, 0 -> (e1 - fwd) mod e1
      | _ -> (q - fwd) mod q)
  | T4 ->
      let l = Array.fold_left (fun acc x -> Z.mul acc (Z.of_int x)) Z.one inst.ps in
      let lq = Z.div l (Z.of_int q) in
      let c = Z.mul lq (Z.invert lq (Z.of_int q)) in
      let l4 =
        Z.erem
          (Z.shift_right (Z.erem (Z.erem (Z.mul (Z.shift_left c (idx * p.w4)) (Z.of_int a)) l) n) p.sh_t)
          p.trunc
        |> Z.to_int
      in
      let tr = Z.to_int p.trunc and f1 = 1 lsl (p.f + 1) in
      if which = 0 then (f1 - ((tr - l4) mod tr)) mod f1 else f1 - (tr - ((tr - l4) mod tr))

(* the block at offset [off] of a prime's stride: its region, index and pair member *)
let block_at (p : point) off =
  let nb = 1 lsl (2 * p.w3) in
  if off < p.t3_forward then (L1, off / (1 lsl p.w1), 0)
  else if off < p.t3_inverse then (T3Forward, (off - p.t3_forward) / nb, 0)
  else if off < p.t3_subtract then (T3Inverse, (off - p.t3_inverse) / nb / 2, (off - p.t3_inverse) / nb mod 2)
  else if off < p.t3_initial then
    (T3Subtract, (off - p.t3_subtract) / nb / 2, (off - p.t3_subtract) / nb mod 2)
  else if off < p.t4 then (T3Initial, 0, 0)
  else (T4, (off - p.t4) / (1 lsl p.w4) / 2, (off - p.t4) / (1 lsl p.w4) mod 2)

let () =
  check "the small point tiles its stride" (layout_errors small = []);
  let assumed =
    point_of_inputs
      (Residue_instance.read_inputs (root ^ "FormalRV/Audit/Pinnacle/Resource/Inputs/Assumed/Assumed.inputs"))
  in
  check "Pinnacle's assumed point tiles its stride" (layout_errors assumed = []);
  check "Pinnacle's T extent is the bound the inputs state" (extent assumed = 1603017344);
  check "a stride that does not tile is refused" (layout_errors { small with stride = 117 } <> []);
  let inst, rows = choose small ~n ~g ~h in
  check "three primes of ten bits, ascending"
    (Array.length inst.ps = 3 && inst.ps.(0) < inst.ps.(2) && inst.ps.(0) > 512);
  let st = init small inst rows in
  let seen = ref [] in
  let cert = certify ~f:(fun i c -> seen := (i, c) :: !seen) small st in
  List.iter
    (fun (i, (c : chunk)) ->
      List.iter
        (fun (off, bits, region) ->
          let r, idx, which = block_at small off in
          check (Printf.sprintf "prime %d block %d is %s" i off (region_name region)) (r = region);
          let words = Array.sub c.words off (1 lsl bits) in
          for a = 0 to (1 lsl bits) - 1 do
            check
              (Printf.sprintf "prime %d %s block %d address %d" i (region_name region) idx a)
              (anf_value words bits a = lookup_value small inst i (r, idx, which) a)
          done)
        c.blocks;
      if i < small.primes then
        check
          (Printf.sprintf "prime %d: every word is a block's" i)
          (List.fold_left (fun acc (_, bits, _) -> acc + (1 lsl bits)) 0 c.blocks = small.stride))
    !seen;
  (* the counts are the words' set bits *)
  List.iter
    (fun (i, (c : chunk)) ->
      List.iteri
        (fun k (region, cls) ->
          let direct =
            List.fold_left
              (fun acc (off, bits, r) ->
                if r <> region then acc
                else
                  let lo = if cls = `Const then 0 else 1
                  and hi = if cls = `Const then 0 else (1 lsl bits) - 1 in
                  let s = ref acc in
                  for m = lo to hi do
                    s := !s + popcount c.words.(off + m)
                  done;
                  !s)
              0 c.blocks
          in
          check
            (Printf.sprintf "count %s at prime %d" (class_name (region, cls)) i)
            (cert.counts.(k).(i) = direct))
        classes)
    !seen;
  (* the digest names the table: another generator changes it *)
  let st2 = init small inst rows in
  check "the digest is a function of the table" ((certify small st2).table_md5 = cert.table_md5);
  let other =
    {
      inst with
      gs =
        Array.mapi
          (fun k gq ->
            if k = 1 then
              let q = inst.ps.(1) in
              let rec next a =
                if a >= q then gq
                else if
                  a <> gq
                  && Residue_instance.certificate q <> None
                  && List.for_all
                       (fun d -> powmod a ((q - 1) / d) q <> 1)
                       (Residue_instance.distinct (Residue_instance.factor (q - 1)))
                then a
                else next (a + 1)
              in
              next 2
            else gq)
          inst.gs;
    }
  in
  check "another primitive root is another table"
    ((certify small (init small other rows)).table_md5 <> cert.table_md5);
  (* the slice tables *)
  let words e =
    let i = e / small.stride in
    (List.assoc i !seen).words.(e mod small.stride)
  in
  let t, pop, pos = slice_tables words ~lo:0 ~hi:small.stride ~w:small.d in
  check "the slice holds the words"
    (List.length t = small.stride && List.for_all2 (fun v e -> v = words e) t (List.init small.stride Fun.id));
  check "Tpop is each word's set bits" (List.for_all2 (fun v c -> popcount v = c) t pop);
  let pos = Array.of_list pos in
  List.iteri
    (fun e v ->
      let c = popcount v in
      let row = Array.sub pos (e * small.d) small.d in
      check (Printf.sprintf "Tpos of word %d" e)
        (Array.for_all (fun b -> b >= 0 && b < small.d) row
        && List.for_all
             (fun t -> (v lsr row.(t)) land 1 = 1 && (t = 0 || row.(t) < row.(t - 1)))
             (List.init c Fun.id)))
    t;
  Printf.printf "pinnacle tables: %d checks passed\n" !checks
