(* `Sysc_prove.pow_products`: with the strong facts, a fact times `2^e - 1` is a fact, for a power
   of two the goal reads (the product of two facts: `2^e - 1 >= 0`).

   The layout it is for (Gidney2025's `powerProductRelease`): k rows of P = 2^(k-1) - 1 slots of
   254432 ancillas, row j using its slots 0 .. 2^(k-(j+1)) - 2, and after the rows k more blocks.
   A block of the rows lies below the blocks after them:

     254432*(k*P) >= 254432*(j*P) + 254432*(s - 1) + offset + 625    (j < k, 1 <= s < 2^(k-(j+1)))

   which needs (k - j - 1)*(2^(k-1) - 1) >= 0 beside s <= 2^(k-(j+1)) - 1 <= 2^(k-1) - 1.  The strong
   facts form the products of two facts only for 12 linear facts or fewer, and a context with these
   loops has more; without this product the round-block check (L2b) left every round call of that
   unit unproved, so the logical-ancilla round helper kept its routes. *)
open Formalrv_compile
open Gexpr

let check label ok =
  if not ok then (
    Printf.printf "FAIL pow products: %s\n" label;
    exit 1)

let v x = Var x
let ( +: ) a b = Add (a, b)
let ( -: ) a b = Sub (a, b)
let ( *: ) a b = Mul (a, b)
let l n = Lit n
let pow2 e = Pow (Lit 2, e)

(* the facts a >= b as a context, each read again under the ones before (L2b's `mk_ctx`) *)
let ctx_of (facts : (idx * idx) list) : Sysc_prove.ctx =
  let c0 = Sysc_prove.empty () in
  let seen = Hashtbl.create 16 in
  let under base c =
    List.fold_left
      (fun c (a, b) ->
        let p = Sysc_prove.psub (Sysc_prove.poly base a) (Sysc_prove.poly base b) in
        let k = Sysc_prove.pkey p in
        if Sysc_prove.nonneg p || Hashtbl.mem seen k then c
        else (
          Hashtbl.replace seen k ();
          Sysc_prove.extend c p))
      c facts
  in
  let c1 = under c0 c0 in
  under c1 c1

let flag r f =
  r := true;
  Fun.protect ~finally:(fun () -> r := false) f

let strong ctx a b = flag Sysc_prove.strong (fun () -> Sysc_prove.geq ~ctx a b)

let with_products ctx a b =
  flag Sysc_prove.strong (fun () -> flag Sysc_prove.pow_products (fun () -> Sysc_prove.geq ~ctx a b))

let () =
  let k = v "k" and j = v "j" and s = v "s" and m = v "m" and r = v "r" and r' = v "r2" and anc = v "anc" in
  let p = pow2 (k -: l 1) -: l 1 in
  (* a block of the rows, a round call's measure qubits beside it, and a block after the rows *)
  let block off = (l 254432 *: (j *: p)) +: anc +: (l 254432 *: (s -: l 1)) +: l off in
  let block_work off = block off +: (l 1248 *: r) +: l 625 in
  let after = (l 254432 *: (k *: p)) +: (l 95203 *: m) +: anc in
  let after_work = after +: (l 624 *: r') +: l 625 in
  let loop x lo hi = [ (v x, lo); (hi, v x +: l 1) ] in
  let ctx =
    ctx_of
      (loop "j" (l 0) k
      @ loop "s" (l 1) (pow2 (k -: (j +: l 1)))
      @ loop "r" (l 0) (l 25)
      @ loop "m" (l 0) k
      @ loop "r2" (l 0) (l 25))
  in
  List.iter
    (fun off ->
      let goals =
        [
          ( Printf.sprintf "a block after the rows starts above the row block at offset %d" off,
            after,
            block off +: l 625 );
          (Printf.sprintf "and so do its round call's measure qubits (%d)" off, after_work, block off +: l 625);
          ( Printf.sprintf "the measure qubits of a row block's round call end below it (%d)" off,
            after,
            block_work off +: l 624 );
        ]
      in
      List.iter
        (fun (label, a, b) ->
          check (label ^ ": proved with the products") (with_products ctx a b);
          check
            (label ^ ": not proved without them (the control: the flag is what proves it)")
            (not (strong ctx a b)))
        goals)
    [ 0; 47801; 95602; 159229 ];
  (* goals that are false must stay unproved *)
  check "k*P >= (j + 2)*P is not proved (false at j = k - 1, k >= 2)"
    (not (with_products ctx (k *: p) ((j +: l 2) *: p)));
  check "P >= s + 1 is not proved (false at k = 2, j = 0, s = 1)" (not (with_products ctx p (s +: l 1)));
  check "a block one row and one slot on is not proved below the end (false at k = 2, j = 0, s = 1, m = 0)"
    (not (with_products ctx after ((l 254432 *: ((j +: l 1) *: p)) +: anc +: (l 254432 *: s) +: l 625)));
  (* the flag does not outlive a pass *)
  Sysc_prove.pow_products := true;
  Sysc_prove.reset ();
  check "`reset` clears the flag" (not !Sysc_prove.pow_products);
  print_endline
    "pow products: the blocks of k rows of 2^(k-1) - 1 slots are proved below the blocks after the rows with \
     a fact times 2^e - 1, and not without; three false goals stay unproved"
