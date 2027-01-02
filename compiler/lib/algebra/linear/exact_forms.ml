(* Linear forms, the exact form of an index with truncated subtractions and quotients. *)

open Gexpr
open Linear_terms
open Linear_facts
open Farkas_certificates
open Linear_bounds

(* An exact linear form, when there is one.  A truncated subtraction `a - b` is
   linear when the difference of the two forms has nonnegative coefficients and
   constant: then a >= b at every natural valuation, so the monus never
   truncates.  Anything else is an opaque atom. *)
(* Shared subexpressions (a unit's placed base, repeated in every address) are
   analysed once: results are memoized on physical identity. *)
module Phys = Hashtbl.Make (struct
  type t = idx

  let equal = ( == )
  let hash = Hashtbl.hash
end)

(* A memo by identity with bounded chains (Gexpr.BoundedIndexMemo): per hash value the 32 most recent
   nodes, the hash reading each child with its own budget.  `Phys` keeps every node of one hash in one
   chain, and its hash reads the first ten values of a node only: similar expressions (the atoms of a
   cursor, met at every step of an allocation) share a hash, and with it IonQ's P5 spends most of its
   time walking those chains.  A miss computes the same result again; at most 2^18 hash values are kept. *)
module PhysMemo = struct
  (* the entries added since the table was emptied: at most 500,000 (a hash keeps up to 32, so a
     bound on hashes alone lets a table hold millions: IonQ's facts memo reaches 833 MB) *)
  type 'a t = { table : 'a Gexpr.BoundedIndexMemo.t; mutable added : int }

  let cap = 500_000
  let create () : 'a t = { table = Gexpr.BoundedIndexMemo.create 4096; added = 0 }
  let find_opt (m : 'a t) (e : idx) : 'a option = Gexpr.BoundedIndexMemo.find_opt m.table e

  let reset (m : 'a t) : unit =
    Hashtbl.reset m.table;
    m.added <- 0

  let replace (m : 'a t) (e : idx) (v : 'a) : unit =
    if m.added >= cap then reset m;
    m.added <- m.added + 1;
    Gexpr.BoundedIndexMemo.add m.table e v

  let length (m : 'a t) : int = m.added
end

let exact_memo : ((string * int) list * int) PhysMemo.t = PhysMemo.create ()

(* Under facts, `a - b` is also exact when the facts prove a >= b (the subtraction never
   truncates there); such a result holds only under the facts, so it is not memoized. *)
let fact_uses = ref 0

(* Under facts, results are memoized per fact context (stamped with its generation): a result
   derived without facts must not stand in where the facts can make a subtraction exact. *)
let fact_memo : (int * ((string * int) list * int)) PhysMemo.t = PhysMemo.create ()

(* `exact-quotients` (off unless named; set by Sysc.compile_once, read here and by Sysc_prove):
   a quotient by a literal g of a form whose terms all have coefficients that are multiples of g
   is that form's quotient, (g*Q + r)/g = Q + r/g for every integer Q and natural r, since g*Q is
   a multiple of g; n % g = n - g*(n/g); a factor of constant form scales the other; and a truncated subtraction of
   two constants is their difference or 0.  It evaluates what a stride placement map produces,
   `(3*k + 1)/3 = k` and `(3*k + 1)%3 = 1`; without it such a quotient is an atom. *)
let exact_quotients = ref false

let rec exact (e : idx) : (string * int) list * int =
  match e with
  | Lit n -> ([], n)
  | Var v -> ([ (v, 1) ], 0)
  | _ when has_facts () -> (
      match PhysMemo.find_opt fact_memo e with
      | Some (g, r) when g = !facts_gen -> r
      | _ ->
          let r = exact_uncached e in
          (* inside `lemmas` a subtraction is judged without the lemmas: not kept, so a
              node's form in a context never depends on where it was first met *)
          if not !in_lemmas then begin
            PhysMemo.replace fact_memo e (!facts_gen, r)
          end;
          r)
  | _ when !fact_atoms -> exact_uncached e (* products multiply out: not kept in the memo *)
  | _ -> (
      match PhysMemo.find_opt exact_memo e with
      | Some r -> r
      | None ->
          let before = !fact_uses in
          let r = exact_uncached e in
          if !fact_uses = before then PhysMemo.replace exact_memo e r;
          r)

and exact_uncached (e : idx) : (string * int) list * int =
  match e with
  | Lit n -> ([], n)
  | Var v -> ([ (v, 1) ], 0)
  | Add (a, b) ->
      let ta, ca = exact a and tb, cb = exact b in
      (merge ta tb, ca + cb)
  | Mul (Lit k, a) | Mul (a, Lit k) ->
      let t, c = exact a in
      (List.map (fun (v, x) -> (v, k * x)) t, k * c)
  (* with `exact-quotients`: a factor whose form is a constant k scales the other, as a literal
     does (the selectors `1 - i%3` of a stride map are constants once the remainder is) *)
  | Mul (a, b) when !exact_quotients && (fst (exact a) = [] || fst (exact b) = []) ->
      let ta, ca = exact a and tb, cb = exact b in
      let scale k t = List.filter (fun (_, x) -> x <> 0) (List.map (fun (v, x) -> (v, k * x)) t) in
      ((if ta = [] then scale ca tb else scale cb ta), ca * cb)
  | Mul (a, b) -> (
      (* a single atom times a linear form distributes (x (y + k) = x y + k x, exact on the
         naturals), the product of two atoms being one atom named by its sorted factors: then
         `s * (w + d)` and `s * w` differ by `d * s` *)
      let ta, ca = exact a
      and tb, cb = exact b in
      let prod = prod_atom in
      let distribute (x, kx) (t, c) =
        (merge (List.map (fun (y, k) -> (prod x y, kx * k)) t) (if c = 0 then [] else [ (x, kx * c) ]), 0)
      in
      match (ta, ca, tb, cb) with
      | [ xa ], 0, _, _ -> distribute xa (tb, cb)
      | _, _, [ yb ], 0 -> distribute yb (ta, ca)
      | _ when !fact_atoms && ta <> [] && tb <> [] && List.length ta * List.length tb <= 64 ->
          (* with the product rules on (`with_fact_atoms`): two exact linear forms multiply
              out, (sum kx x + ca)(sum ky y + cb) = sum kx ky (x*y) + cb sum kx x + ca sum ky y
              + ca cb, exact on the naturals since each factor is (`(L - 1)*(w + e + 1)` against
              `(L - 1)*w`, two trips of one loop) *)
          let pairs = List.concat_map (fun (x, kx) -> List.map (fun (y, ky) -> (prod x y, kx * ky)) tb) ta in
          ( merge
              (merge pairs (List.map (fun (x, kx) -> (x, kx * cb)) ta))
              (List.map (fun (y, ky) -> (y, ky * ca)) tb),
            ca * cb )
      | _ -> ([ (atom_name e, 1) ], 0))
  (* with `exact-quotients`: a truncated subtraction of two constant forms is a constant *)
  | Sub (a, b) when !exact_quotients && fst (exact a) = [] && fst (exact b) = [] ->
      ([], max 0 (snd (exact a) - snd (exact b)))
  | Sub (a, b) ->
      let ta, ca = exact a and tb, cb = exact b in
      let d = merge ta (List.map (fun (v, x) -> (v, -x)) tb) in
      if ca - cb >= 0 && List.for_all (fun (_, x) -> x >= 0) d then (d, ca - cb)
      else if has_facts () && provable_ge (d, ca - cb) then (
        incr fact_uses;
        (d, ca - cb))
      else begin
        let k = atom_name e in
        if !fact_atoms && not (Hashtbl.mem monus_atoms k) then Hashtbl.replace monus_atoms k (a, b);
        ([ (k, 1) ], 0)
      end
  | Div (a, Lit g)
    when !exact_quotients && g >= 1
         &&
         let ta, ca = exact a in
         ca >= 0 && List.for_all (fun (_, x) -> x mod g = 0) ta ->
      let ta, ca = exact a in
      (List.map (fun (v, x) -> (v, x / g)) ta, ca / g)
  | Mod (a, Lit g)
    when !exact_quotients && g >= 1
         &&
         let ta, ca = exact a in
         ca >= 0 && List.for_all (fun (_, x) -> x mod g = 0) ta ->
      let _, ca = exact a in
      ([], ca mod g)
  | Div (a, b) ->
      let q = atom_name e in
      if not (Hashtbl.mem div_atoms q) then Hashtbl.replace div_atoms q (a, b);
      ([ (q, 1) ], 0)
  | Mod (a, b) when has_facts () && divisor_ok b ->
      (* n % g = n - g*(n/g) on the naturals, g >= 1 *)
      incr fact_uses;
      let ta, ca = exact a and tg, cg = exact (Mul (b, Div (a, b))) in
      (merge ta (List.map (fun (v, x) -> (v, -x)) tg), ca - cg)
  | e -> ([ (atom_name e, 1) ], 0)

(* a divisor known to be at least 1 *)
and divisor_ok (g : idx) : bool =
  match fold g with
  | Lit k -> k >= 1
  | g ->
      let t, c = exact g in
      provable_ge (t, c - 1)

let () =
  lemmas_ref :=
    fun (f : form) ->
      in_lemmas := true;
      Fun.protect ~finally:(fun () -> in_lemmas := false) @@ fun () ->
      let form (e : idx) : form = exact (fold e) in
      (* the quotients read by the form or the facts, each with the atoms it is multiplied by *)
      let partners : (string, string list) Hashtbl.t = Hashtbl.create 8 in
      let note q x =
        if Hashtbl.mem div_atoms q then begin
          let l = Option.value ~default:[] (Hashtbl.find_opt partners q) in
          Hashtbl.replace partners q (if x = "" || List.mem x l then l else x :: l)
        end
      in
      let scan ((t, _) : form) =
        List.iter
          (fun (a, _) ->
            note a "";
            match Hashtbl.find_opt prod_atoms a with
            | Some (x, y) ->
                note x y;
                note y x
            | None -> ())
          t
      in
      scan f;
      List.iter scan !facts_ge;
      let qs =
        List.filter
          (fun q -> divisor_ok (snd (Hashtbl.find div_atoms q)))
          (List.sort compare (Hashtbl.fold (fun q _ acc -> q :: acc) partners []))
      in
      (* g*q as a form over product atoms *)
      let times (g : idx) (q : string) : form =
        let gt, gc = form g in
        ( List.fold_left
            (fun acc (x, k) -> merge acc [ (prod_atom x q, k) ])
            (if gc = 0 then [] else [ (q, gc) ])
            gt,
          0 )
      in
      let floors =
        List.concat_map
          (fun q ->
            let n, g = Hashtbl.find div_atoms q in
            let nf = form n and gf = form g and gq = times g q in
            [ fsub nf gq; fadd (fsub gq nf) (fadd gf ([], -1)) ])
          qs
      in
      let known fm =
        nonneg fm || two_facts (floors @ !facts_ge) fm || farkas (relevant (floors @ !facts_ge) fm) fm
      in
      (* lemmas linear in the quotients, each with the quotients it reads: q >= 1 when n >= g, and
     q2 - q1 >= k when n2 - n1 >= k*g (k = 1, else 0) for two quotients by one divisor *)
      let at_least_one =
        List.filter_map
          (fun q ->
            let n, g = Hashtbl.find div_atoms q in
            if known (fsub (form n) (form g)) then Some ([ q ], ([ (q, 1) ], -1)) else None)
          qs
      in
      let diffs =
        List.concat_map
          (fun q1 ->
            List.filter_map
              (fun q2 ->
                let n1, g1 = Hashtbl.find div_atoms q1 and n2, g2 = Hashtbl.find div_atoms q2 in
                if q1 = q2 || pp (fold g1) <> pp (fold g2) then None
                else
                  let dn = fsub (form n2) (form n1) and gf = form g1 in
                  if known (fsub dn gf) then Some ([ q1; q2 ], ([ (q2, 1); (q1, -1) ], -1))
                  else if known dn then Some ([ q1; q2 ], ([ (q2, 1); (q1, -1) ], 0))
                  else None)
              qs)
          qs
      in
      let linear = at_least_one @ diffs in
      (* each times a nonnegative multiplier: an atom x that multiplies one of its quotients
     somewhere, or a fact whose atoms are all such *)
      let times_atom x ((t, c) : form) : form =
        let tx = List.fold_left (fun acc (a, k) -> merge acc [ (prod_atom x a, k) ]) [] t in
        ((if c = 0 then tx else merge tx [ (x, c) ]), 0)
      in
      let products =
        List.concat_map
          (fun (qs', l) ->
            let xs =
              List.sort_uniq compare
                (List.concat_map (fun q -> Option.value ~default:[] (Hashtbl.find_opt partners q)) qs')
            in
            let by_atoms = List.map (fun x -> times_atom x l) xs in
            let by_facts =
              List.filter_map
                (fun ((gt, gc) : form) ->
                  if gt = [] || not (List.for_all (fun (x, _) -> List.mem x xs) gt) then None
                  else
                    Some
                      (List.fold_left
                         (fun acc (x, k) -> fadd acc (fscale k (times_atom x l)))
                         (fscale gc l) gt))
                !facts_ge
            in
            by_atoms @ by_facts)
          linear
      in
      floors @ List.map snd linear @ products

let () =
  monus_forms :=
    fun k ->
      match Hashtbl.find_opt monus_atoms k with
      | None -> []
      | Some (a, b) ->
          let fa = exact a and fb = exact b and m = ([ (k, 1) ], 0) in
          [ fsub fa m; fadd (fsub m fa) fb ]

(* `a - b` never truncates, by the rule `exact` uses for a subtraction. *)
let sub_is_exact (a : idx) (b : idx) : bool =
  let ta, ca = exact a and tb, cb = exact b in
  let d = merge ta (List.map (fun (v, x) -> (v, -x)) tb) in
  ca - cb >= 0 && List.for_all (fun (_, x) -> x >= 0) d

(* Equality of two naturals at every valuation: equal exact linear forms, or
   the shared conservative equivalence. *)
let equal (a : idx) (b : idx) : bool =
  let a = fold a and b = fold b in
  a = b
  || exact a = exact b
  || Index_equivalence.equal (norm (fold (Add (a, Lit 0)))) (norm (fold (Add (b, Lit 0))))

(* `split` depends on the expression, the facts in force (`facts_gen`) and the unit's quantified
   clauses (set once per scheduled unit, when the scheduler calls `reset_memos`); inside
   `lemmas` it is not kept, as `exact` does.  On unless SYSC_CLEAN_MEMO=0 (P6 performance: the footprint
   of a call is split entry by entry, and its signatures print every nonlinear atom). *)
let split_memo : (int * idx, string * int) Hashtbl.t = Hashtbl.create 1024
let memo_on = Sys.getenv_opt "SYSC_CLEAN_MEMO" <> Some "0"
let reset_memos () = Hashtbl.reset split_memo

(* A base plus a literal, `x + k` after folding, splits as x does with the constant moved by k: `exact` reads
   `Add (x, Lit k)` as x's terms (already merged) and x's constant plus k.  So the signature is x's, found in the
   memo when x is a shared base: footprint compression builds `base + offset` for every run it merges, and
   splitting each anew (the signature printed from the terms) would be most of P6's span reading in a CainXu
   unit (447,096 misses, 28 s). *)
let rec split_impl (e : idx) : string * int =
  let compute () =
    match fold e with
    | Add (x, Lit k) when match x with Lit _ -> false | _ -> true ->
        let s, c = split_impl x in
        (s, c + k)
    | f ->
        let t, c = exact f in
        (intern (String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t)), c)
  in
  if (not memo_on) || !in_lemmas then compute ()
  else begin
    let key = (!facts_gen, e) in
    match Hashtbl.find_opt split_memo key with
    | Some r -> r
    | None ->
        let r = compute () in
        if Hashtbl.length split_memo > 200_000 then Hashtbl.reset split_memo;
        Hashtbl.replace split_memo key r;
        r
  end

let () = split_ref := split_impl

(* `a - b` when it is one literal at every valuation. *)
let lit_diff (a : idx) (b : idx) : int option =
  let ta, ca = exact (fold a) and tb, cb = exact (fold b) in
  if List.sort compare ta = List.sort compare tb then Some (ca - cb) else None

(* b - a, when their forms differ by a literal *)
let distance (a : idx) (b : idx) : int option =
  let ta, ca = exact (fold a) and tb, cb = exact (fold b) in
  if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None

let reset () =
  exact_quotients := false;
  PhysMemo.reset exact_memo;
  fact_uses := 0;
  PhysMemo.reset fact_memo;
  Hashtbl.reset split_memo
