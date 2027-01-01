(* Linear forms, the facts in force, and the order lemmas about quotients and products. *)

open Gexpr
open Linear_terms

(* Facts: a unit's carried `requires` and the ranges of the loops around the point

   A fact is a linear form over atoms known to be nonnegative, or a form known to be nonzero
   (a distinctness).  Atoms denote naturals, so a form whose coefficients and constant are
   all nonnegative is nonnegative.  `provable_ge f` looks for a certificate
   f = r + l1*g1 + l2*g2 with g1, g2 facts, l1, l2 > 0 and r of that shape (each l chosen to
   cancel an atom of what remains, or 1); a nonzero form splits a disjointness question into
   its two strict cases.  With no facts every answer is the one before facts existed. *)
type form = (string * int) list * int

let facts_ge : form list ref = ref []
let facts_ne : form list ref = ref []
let facts_gen = ref 0

(* `fact-contexts` (off unless named; Sysc.compile_once): a fact context keeps its generation
   (`context_gen`), provable_ge and two facts are kept per context and form, a fact in force is
   not added again (`fresh_facts`), and a two-facts or Farkas search that cannot cancel a negative
   atom is not run (`can_cancel`).  Each is meant to keep every answer; off, the contexts, memos
   and searches are the default ones (it is not established that a compile with them is the
   default's byte for byte). *)
let fact_contexts = ref false

(* `normal-keys` (off unless named): one natural, one key, in the normal forms below: a nested
   truncated subtraction (`monus`), a literal base to a sum (`poly`), and in K6 an exact quotient of
   a multiple (Canonical_keys.exact_div).  `opaque-keys`: an opaque atom keyed by its structure.  Off,
   the keys are the default ones. *)
let normal_keys = ref false
let opaque_keys = ref false
let fneg ((t, c) : form) : form = (List.map (fun (v, k) -> (v, -k)) t, -c)
let fadd ((ta, ca) : form) ((tb, cb) : form) : form = (merge ta tb, ca + cb)
let fsub a b = fadd a (fneg b)
let fscale l ((t, c) : form) : form = (List.map (fun (v, k) -> (v, l * k)) t, l * c)
let nonneg ((t, c) : form) = c >= 0 && List.for_all (fun (_, k) -> k >= 0) t

(* Floor quotients, products, and certificates over more than two facts

   `exact` registers every quotient atom `(n/g)` with its numerator and divisor, and every
   product atom `(x*y)` with its two factors.  For a form that reads a quotient (alone or as a
   factor of a product), `lemmas` (set below `exact`) gives facts that hold on the naturals
   wherever the divisor is at least 1:
   * g*q <= n <= g*q + g - 1, the floor's definition;
   * q >= 1 when n >= g;
   * q2 - q1 >= k when n2 - n1 >= k*g (k = 1, else 0), for two quotients by one divisor;
   * each of the last two times x >= 0, for an atom x that multiplies one of its quotients
     somewhere, and times a fact whose atoms are all such multipliers.
   When two facts do not certify a form that reads a quotient, a Farkas certificate over the
   facts and lemmas that share its atoms is sought: f - sum l_j g_j with every l_j >= 0 and
   every coefficient and the constant nonnegative (an exact simplex, phase one). *)
let div_atoms : (string, idx * idx) Hashtbl.t = Hashtbl.create 256
let prod_atoms : (string, string * string) Hashtbl.t = Hashtbl.create 1024

let prod_atom (x : string) (y : string) : string =
  let a, b = if x <= y then (x, y) else (y, x) in
  let p = "(" ^ a ^ "*" ^ b ^ ")" in
  if not (Hashtbl.mem prod_atoms p) then Hashtbl.replace prod_atoms p (a, b);
  p

let reads_quotient ((t, _) : form) : bool =
  List.exists
    (fun (a, _) ->
      Hashtbl.mem div_atoms a
      ||
      match Hashtbl.find_opt prod_atoms a with
      | Some (x, y) -> Hashtbl.mem div_atoms x || Hashtbl.mem div_atoms y
      | None -> false)
    t

let lemmas_ref : (form -> form list) ref = ref (fun _ -> [])
let in_lemmas = ref false

let reset () =
  fact_contexts := false;
  normal_keys := false;
  opaque_keys := false;
  facts_ge := [];
  facts_ne := [];
  Hashtbl.reset div_atoms;
  Hashtbl.reset prod_atoms;
  in_lemmas := false
