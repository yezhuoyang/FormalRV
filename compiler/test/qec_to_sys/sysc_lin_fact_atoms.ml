(* Sysc_lin's product rules (`with_fact_atoms`: two exact linear forms multiplied out, a fact
   times an atom, a truncated subtraction between its bounds), on the addresses of GE2021's
   `gRunwayAdd` pieces (parallel_pieces.check.md finding B).

   Trip p adds piece p: it reads A_p = [p*L + runBase, +L) and writes B_p = [outBase + p + p*L,
   +L+1), L = pieceLen, for p < Q = (q62 + gSep - 1)/gSep.  Two trips w and w + 1 + e (e a fresh
   natural) are compared under the unit's requires and both trips' existence, w + e + 2 <= Q, as
   `Sysc_schedule`'s `independent-trips` compares them.  The cross pair A_{w+1+e} against B_w
   needs the existence fact times the atom L (Q*L >= (w + e + 2)*L), which no other rule
   supplies.  Controls: without the rule the cross pair is not proved; pieces of stride L - 1
   (one block shared) are not separated; without the clause runBase + Q*L <= outBase the cross
   pair is not proved. *)
open Formalrv_compile

let requires =
  "0 < gSep \xe2\x88\xa7 0 < q62 \xe2\x88\xa7 0 < pieceLen \xe2\x88\xa7 runBase + (q62 + gSep - \
   1)/gSep*pieceLen \xe2\x89\xa4 outBase \xe2\x88\xa7 outBase + (q62 + gSep - 1)/gSep*(pieceLen + 1) \
   \xe2\x89\xa4 dim"

let without_clause =
  "0 < gSep \xe2\x88\xa7 0 < q62 \xe2\x88\xa7 0 < pieceLen \xe2\x88\xa7 outBase + (q62 + gSep - \
   1)/gSep*(pieceLen + 1) \xe2\x89\xa4 dim"

let exists = "w + (e + 1) + 1 \xe2\x89\xa4 (q62 + gSep - 1)/gSep"
let atom s = match Requires.parse_atom s with Some a -> a | None -> failwith ("unparsed: " ^ s)

(* under the requires and the existence fact; with or without the product rules *)
let holds ?(rule = true) ?(req = requires) (goal : string) : bool =
  let ge, ne = Linear_bounds.facts_of_requires (Requires.parse (req ^ " \xe2\x88\xa7 " ^ exists)) in
  Linear_bounds.with_facts ~ge ~ne (fun () ->
      if rule then Linear_bounds.with_fact_atoms (fun () -> Conditional_facts.known_atom (atom goal))
      else Conditional_facts.known_atom (atom goal))

(* trip w's piece ends at or below trip q's (q = w + (e + 1)) *)
let a_a = "w*pieceLen + runBase + pieceLen \xe2\x89\xa4 (w + (e + 1))*pieceLen + runBase"

let b_b =
  "outBase + w + w*pieceLen + pieceLen + 1 \xe2\x89\xa4 outBase + (w + (e + 1)) + (w + (e + 1))*pieceLen"

let aq_bw = "(w + (e + 1))*pieceLen + runBase + pieceLen \xe2\x89\xa4 outBase + w + w*pieceLen"
let aw_bq = "w*pieceLen + runBase + pieceLen \xe2\x89\xa4 outBase + (w + (e + 1)) + (w + (e + 1))*pieceLen"

(* the mutant: pieces of stride L - 1 share a block *)
let overlap = "w*(pieceLen - 1) + runBase + pieceLen \xe2\x89\xa4 (w + (e + 1))*(pieceLen - 1) + runBase"

let check name want got =
  Printf.printf "%-62s %s\n" name (if got then "proved" else "not proved");
  if got <> want then (
    Printf.printf "FAIL: %s\n" name;
    exit 1)

(* An opaque atom (a node whose normal form exceeds 256 monomials) is keyed by its structure, so
   a rebuilt copy of it has the same canonical key (C2 compares the record cells of a merge's rounds
   with the expected ones; Beverland2022).  A product of two 20-term sums is opaque. *)
let big prefix =
  Gexpr.(
    List.fold_left
      (fun acc i -> Add (acc, Var (Printf.sprintf "%s%d" prefix i)))
      (Var (prefix ^ "0"))
      (List.init 19 (fun i -> i + 1)))

let product () = Gexpr.(Add (Mul (Mul (big "x", big "y"), Var "n"), Lit 3))
let key e = Polynomial_forms.canon_key e

(* the staged options of these rules (off unless named), switched with the memos cleared as a
   compile starts: `opaque-keys`, `presence-cap` (C5), `fact-contexts` (generations) *)
let options ?(opaque = false) ?(contexts = false) ?(cap = false) ?(bounds = false) () =
  Sysc_lin.reset ();
  Sysc_keep.reset ();
  Sysc_prove.reset ();
  Linear_facts.opaque_keys := opaque;
  Linear_facts.fact_contexts := contexts;
  Allocation_overlap.presence_cap := cap;
  Sysc_prove.atom_bounds := bounds

let () =
  options ();
  check "control: without `opaque-keys` two builds have two keys" false (key (product ()) = key (product ()));
  options ~opaque:true ();
  check "opaque: two builds of one product have one key" true (key (product ()) = key (product ()));
  check "opaque: a substituted copy has the same key" true
    (key (product ()) = key (Gexpr.fold (Gexpr.subst_idx [ ("unused", Gexpr.Lit 0) ] (product ()))));
  check "control: another product has another key" false
    (key (product ()) = key Gexpr.(Add (Mul (Mul (big "x", big "z"), Var "n"), Lit 3)));
  (* C5 reads a presence too large to multiply out as 1, the stronger goal (Beverland2022's
     word-digit presences exhausted 16 GB); a small product is kept *)
  let huge =
    Gexpr.(
      List.fold_left
        (fun acc i -> Mul (acc, Sub (Lit 1, Sub (Lit 1, Var (Printf.sprintf "d%d" i)))))
        (Lit 1) (List.init 1500 Fun.id))
  in
  options ();
  check "control: without `presence-cap` C5 keeps an oversized product" false
    (Allocation_overlap.presence_mul huge (Gexpr.Var "a") = Gexpr.Lit 1);
  options ~cap:true ();
  check "C5: an oversized presence product is read as present" true
    (Allocation_overlap.presence_mul huge (Gexpr.Var "a") = Gexpr.Lit 1);
  check "C5: a small presence product is kept" true
    (Allocation_overlap.presence_mul (Gexpr.Var "a") (Gexpr.Var "b") <> Gexpr.Lit 1);
  (* C6 (under `empty-ranges`): a loop from max(5k, q) to min(5k + 5, q), written with presences as
     a residue split leaves it, never runs; from 5k to that minimum it may *)
  let pres x = Gexpr.(Sub (Lit 1, Sub (Lit 1, x)))
  and npres x = Gexpr.(Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, x)))) in
  let k5 = Gexpr.(Mul (Lit 5, Var "k")) and q = Gexpr.Var "q" in
  let lo = Gexpr.(Add (Mul (Lit 5, Mul (Var "k", npres (Sub (q, k5)))), Mul (q, pres (Sub (q, k5))))) in
  let x0 = Gexpr.(Sub (q, Add (k5, Lit 5))) in
  let hi = Gexpr.(Add (Add (Mul (Lit 5, Mul (Var "k", pres x0)), Mul (q, npres x0)), Mul (Lit 5, pres x0))) in
  check "C6: a loop from max(5k, q) to min(5k + 5, q) never runs" true (Presence_bounds.never_runs lo hi);
  check "control: a loop from 5k to min(5k + 5, q) may run" false (Presence_bounds.never_runs k5 hi);
  (* the product rules, with main's fact contexts and under `fact-contexts` *)
  List.iter
    (fun contexts ->
      options ~contexts ();
      let c s = if contexts then s ^ " (fact-contexts)" else s in
      check (c "A_w before A_{w+1+e}") true (holds a_a);
      check (c "B_w before B_{w+1+e}") true (holds b_b);
      check (c "A_{w+1+e} before B_w (existence fact times pieceLen)") true (holds aq_bw);
      check (c "A_w before B_{w+1+e}") true (holds aw_bq);
      check (c "control: A_{w+1+e} before B_w without the product rules") false (holds ~rule:false aq_bw);
      check (c "control: pieces of stride pieceLen - 1 apart") false (holds overlap);
      check
        (c "control: A_{w+1+e} before B_w without runBase + Q*L <= outBase")
        false (holds ~req:without_clause aq_bw);
      (* the rule is scoped: off again after `with_fact_atoms` *)
      check (c "control: the rule is off after its scope") false (holds ~rule:false aq_bw))
    [ false; true ];
  (* under `fact-contexts` a fact context keeps its generation (`Linear_bounds.context_gen`): the same
     facts entered again, and an enclosing context after an inner one, read the memo entries made
     there; other facts have their own, and every entry under the product rules is fresh *)
  let gen ge = Linear_bounds.with_facts ~ge (fun () -> !Linear_facts.facts_gen) in
  let f1 = [ ([ ("x", 1) ], -1) ] and f2 = [ ([ ("y", 1) ], -2) ] in
  options ();
  check "control: without `fact-contexts` each entry has its generation" false (gen f1 = gen f1);
  options ~contexts:true ();
  check "the same facts entered twice have one generation" true (gen f1 = gen f1);
  check "control: other facts have another generation" false (gen f1 = gen f2);
  check "the enclosing context has its generation again after an inner one" true
    (Linear_bounds.with_facts ~ge:f1 (fun () ->
         let g = !Linear_facts.facts_gen in
         ignore (gen f2);
         g = !Linear_facts.facts_gen));
  let atoms () = Linear_bounds.with_fact_atoms (fun () -> !Linear_facts.facts_gen) in
  check "control: each entry under the product rules is fresh" false (atoms () = atoms ());
  (* `atom-bounds` (Sysc_prove): Beverland2022's powerProductRelease separates its trips only with
     2^(4 - q) <= 16: 44234*((2^(4 - q) - 1) - 1) + 663510*q + 42050 <= 663510*(q + 1), tight to 2184 ns *)
  let q = Gexpr.Var "q" in
  let ends =
    Gexpr.(
      Add
        ( Add (Mul (Lit 44234, Sub (Sub (Pow (Lit 2, Sub (Lit 4, q)), Lit 1), Lit 1)), Mul (Lit 663510, q)),
          Lit 42050 ))
  in
  let next = Gexpr.(Mul (Lit 663510, Add (q, Lit 1))) in
  options ();
  check "control: without `atom-bounds` the trips are not proved apart" false (Sysc_prove.geq next ends);
  options ~bounds:true ();
  check "atom-bounds: the trips are proved apart" true (Sysc_prove.geq next ends);
  check "atom-bounds: with 2184 ns more they still are" true
    (Sysc_prove.geq next (Gexpr.Add (ends, Gexpr.Lit 2184)));
  check "control: with 2185 ns more they are not" false
    (Sysc_prove.geq next (Gexpr.Add (ends, Gexpr.Lit 2185)));
  (* the word walk of Beverland2022's bvRecycled at the point (nA = 2048): a trip of the loop over
     q27 holds 44157*(m*T + L) qubits, m = x%2048 - 1 <= 2046, T and L entries of the word-length
     table (at most 412), and the next trip starts 26512 + 44157*2047*tablemax(len, 2049) above it *)
  let len = Array.make 65536 0 in
  List.iteri
    (fun i v -> len.(i) <- v)
    [
      0;
      1;
      1;
      1;
      326;
      334;
      328;
      327;
      327;
      351;
      341;
      339;
      324;
      319;
      337;
      327;
      331;
      326;
      324;
      331;
      327;
      318;
      350;
      356;
      324;
      367;
      372;
      378;
      391;
      405;
      396;
      412;
      412;
    ];
  Sys_ast.register_table "testLen" len;
  let x = Gexpr.(Add (Mul (Lit 10, Var "u"), Var "q")) in
  let r = Gexpr.(Mod (x, Lit 2048)) in
  let walk =
    Gexpr.(
      Mul
        ( Lit 44157,
          Add (Mul (Sub (r, Lit 1), TableMax ("testLen", Add (r, Lit 2))), Arr ("testLen", Add (r, Lit 1))) ))
  in
  let stride = Gexpr.(Add (Lit 26512, Mul (Lit 90389379, TableMax ("testLen", Lit 2049)))) in
  let strong k =
    Sysc_prove.strong := true;
    Fun.protect ~finally:(fun () -> Sysc_prove.strong := false) k
  in
  options ();
  check "control: without `atom-bounds` the word walk is not within the stride" false
    (strong (fun () -> Sysc_prove.geq stride walk));
  options ~bounds:true ();
  check "atom-bounds: the word walk is within the stride" true (strong (fun () -> Sysc_prove.geq stride walk));
  check "control: and not within 26513 less (the margin is 26512)" false
    (strong (fun () -> Sysc_prove.geq (Gexpr.Sub (stride, Gexpr.Lit 26513)) walk));
  options ();
  print_endline
    "sysc_lin_fact_atoms: all checks passed (product rules, opaque-atom keys, C5 presence cap, fact \
     generations, atom bounds)"
