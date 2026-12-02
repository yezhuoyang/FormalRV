(* Linear forms for sound disjointness tests of symbolic addresses.

   An index is split as `sig + c`: `c` a literal, `sig` a canonical sum of
   `coefficient * atom`.  An atom is a variable, or any subexpression that is
   not addition or multiplication by a literal.  In particular a truncated
   subtraction is an atom: reading `n - 1` as n minus one would claim
   `n - 1 <> n - 2`, which is false at n = 0.

   Two addresses with the same `sig` differ by exactly the difference of their
   constants.  Addresses with different `sig`s may be equal; callers must treat
   them as possibly overlapping. *)

open Gexpr

(* The name of an opaque atom: its expression printed with the operands of every sum and
   product in one fixed order, so that `1280 - 6*x` and `1280 - x*6` (the same natural, built
   by two passes) are one atom.  Equal names still denote equal naturals. *)
let rec commute (e : idx) : idx =
  let pair mk a b = let a = commute a and b = commute b in if compare a b <= 0 then mk a b else mk b a in
  match e with
  | Add (a, b) -> pair (fun x y -> Add (x, y)) a b
  | Mul (a, b) -> pair (fun x y -> Mul (x, y)) a b
  | Sub (a, b) -> Sub (commute a, commute b)
  | Pow (a, b) -> Pow (commute a, commute b)
  | Div (a, b) -> Div (commute a, commute b)
  | Mod (a, b) -> Mod (commute a, commute b)
  | Arr (t, a) -> Arr (t, commute a)
  | TableMax (t, a) -> TableMax (t, commute a)
  | e -> e
(* Atom names and signatures shared: equal ones are one string (a weak set, the main domain's).  An
   atom's name prints its expression and a signature joins names, so they can be kilobytes; each
   computed again after a memo is emptied was a new copy, and the prover's memos keyed by them
   (`geq_by`, `separated`, `farkas`, `along`) held a copy for each key (IonQ's P6). *)
module Sigs = Weak.Make (struct type t = string let equal = String.equal let hash = Hashtbl.hash end)
let sigs = Sigs.create 4096
let intern (s : string) : string = if Domain.is_main_domain () then Sigs.merge sigs s else s
(* the prover's memos keyed by linear forms (`geq_by`, `separated`, `farkas`, `along`): a key holds a
   form's terms, hundreds of bytes to kilobytes, and 1,000,000 of each held gigabytes (IonQ's P6) *)
let prover_memo_cap = 250_000
let atom_name (e : idx) : string = intern ("(" ^ pp (commute e) ^ ")")

let rec terms (e : idx) : ((string * int) list * int) =
  match e with
  | Lit n -> [], n
  | Add (a, b) ->
      let ta, ca = terms a and tb, cb = terms b in
      merge ta tb, ca + cb
  | Mul (Lit k, a) | Mul (a, Lit k) ->
      let t, c = terms a in
      List.map (fun (v, x) -> (v, k * x)) t, k * c
  | Var v -> [ (v, 1) ], 0
  | e -> [ (atom_name e, 1) ], 0
(* The sum of two term lists: each atom's coefficients added, zeros dropped, sorted by atom
   (the atoms are distinct, so by `compare` on the pairs).  A sort and one pass: the prover
   adds forms millions of times (`two_facts` tries every pair of facts). *)
and merge a b =
  let l = List.stable_sort (fun (x, _) (y, _) -> compare (x : string) y) (List.rev_append (List.rev a) b) in
  let rec go acc = function
    | [] -> List.rev acc
    | (v, k) :: rest ->
        let rec sum k = function
          | (v', k') :: rest when v' = v -> sum (k + k') rest
          | rest -> (k, rest) in
        let k, rest = sum k rest in
        go (if k = 0 then acc else (v, k) :: acc) rest in
  go [] l

let split_terms (e : idx) : string * int =
  let t, c = terms (fold e) in
  (String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t), c)

(* [lo, lo + len) with a literal length, or the whole signature when the length
   is symbolic. *)
type span = { sig_ : string; lo : int; len : int option }
let split_ref : (idx -> string * int) ref = ref split_terms
let split e = !split_ref e

let span_of (base : idx) (len : idx) : span =
  let s, c = split base in
  { sig_ = s; lo = c; len = (match fold len with Lit n -> Some n | _ -> None) }

let point (e : idx) : span = let s, c = split e in { sig_ = s; lo = c; len = Some 1 }

(* A signature's terms `k*atom`, split at the top level (an atom may contain `+` inside its
   parentheses). *)
let sig_terms_memo : (string, (string * int) list) Hashtbl.t = Hashtbl.create 1024
let rec sig_terms (s : string) : (string * int) list =
  match Hashtbl.find_opt sig_terms_memo s with
  | Some t -> t
  | None ->
      let t = sig_terms_uncached s in
      if Hashtbl.length sig_terms_memo > 200_000 then Hashtbl.reset sig_terms_memo;
      Hashtbl.replace sig_terms_memo s t; t
and sig_terms_uncached (s : string) : (string * int) list =
  if s = "" then [] else begin
    let parts = ref [] and depth = ref 0 and start = ref 0 in
    String.iteri (fun i c ->
      if c = '(' then incr depth else if c = ')' then decr depth
      else if c = '+' && !depth = 0 then (parts := String.sub s !start (i - !start) :: !parts; start := i + 1)) s;
    parts := String.sub s !start (String.length s - !start) :: !parts;
    List.map (fun p -> match String.index_opt p '*' with
      | Some i -> (String.sub p (i + 1) (String.length p - i - 1), int_of_string (String.sub p 0 i))
      | None -> (p, 1)) !parts
  end

(* ---- facts: a unit's carried `requires` and the ranges of the loops around the point ----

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

(* `fact-contexts` (off unless named; Sysc.compile_shared): a fact context keeps its generation
   (`context_gen`), provable_ge and two facts are kept per context and form, a fact in force is
   not added again (`fresh_facts`), and a two-facts or Farkas search that cannot cancel a negative
   atom is not run (`can_cancel`).  Each is meant to keep every answer; off, the contexts, memos
   and searches are main's (the merge of 2026-10-26 did not establish that a compile with them is
   main's byte for byte). *)
let fact_contexts = ref false

(* `normal-keys` (off unless named): one natural, one key, in the normal forms below: a nested
   truncated subtraction (`monus`), a literal base to a sum (`poly`), and in K6 an exact quotient of
   a multiple (Sysc_keep.exact_div).  `opaque-keys`: an opaque atom keyed by its structure.  Off,
   the keys are main's. *)
let normal_keys = ref false
let opaque_keys = ref false

let fneg ((t, c) : form) : form = (List.map (fun (v, k) -> (v, - k)) t, - c)
let fadd ((ta, ca) : form) ((tb, cb) : form) : form = (merge ta tb, ca + cb)
let fsub a b = fadd a (fneg b)
let fscale l ((t, c) : form) : form = (List.map (fun (v, k) -> (v, l * k)) t, l * c)
let nonneg ((t, c) : form) = c >= 0 && List.for_all (fun (_, k) -> k >= 0) t

(* ---- floor quotients, products, and certificates over more than two facts ----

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
  List.exists (fun (a, _) -> Hashtbl.mem div_atoms a ||
    (match Hashtbl.find_opt prod_atoms a with
     | Some (x, y) -> Hashtbl.mem div_atoms x || Hashtbl.mem div_atoms y
     | None -> false)) t
let lemmas_ref : (form -> form list) ref = ref (fun _ -> [])
let in_lemmas = ref false

(* ---- certificates ----
   A simplex answer is not trusted: its multipliers are read off the final basis, scaled to
   integers (c > 0, l_j >= 0), and `c*f - sum l_j*g_j` is recomputed here with integers; the
   answer is yes only if every coefficient and the constant are nonnegative.  So a yes of
   `farkas` rests on `leaf_holds` (and on the facts), not on the pivoting above it.
   SYSC_CERT_OUT=path: each distinct certificate is also written as a Lean term for
   `FormalRV.Compile.SysPasses.Certificate.checkLeaf` (at most SYSC_CERT_MAX, default 2000). *)
let leaves_checked = ref 0
let leaves_rejected = ref 0
let leaf_holds (gs : form array) (f : form) (c : Z.t) (lams : Z.t array) : bool =
  Z.sign c > 0 && Array.for_all (fun l -> Z.sign l >= 0) lams &&
  begin
    let acc : (string option, Z.t) Hashtbl.t = Hashtbl.create 16 in
    let add k v = Hashtbl.replace acc k (Z.add v (Option.value ~default:Z.zero (Hashtbl.find_opt acc k))) in
    let add_form scale ((t, k) : form) =
      add None (Z.mul scale (Z.of_int k));
      List.iter (fun (a, x) -> add (Some a) (Z.mul scale (Z.of_int x))) t in
    add_form c f;
    Array.iteri (fun j g -> if Z.sign lams.(j) <> 0 then add_form (Z.neg lams.(j)) g) gs;
    Hashtbl.fold (fun _ v ok -> ok && Z.sign v >= 0) acc true
  end
let cert_out : out_channel option Lazy.t = lazy (Option.map open_out_bin (Sys.getenv_opt "SYSC_CERT_OUT"))
let cert_max = lazy (match Sys.getenv_opt "SYSC_CERT_MAX" with Some n -> int_of_string n | None -> 2000)
let cert_seen : (string, unit) Hashtbl.t = Hashtbl.create 1024
let export_leaf (gs : form array) (f : form) (c : Z.t) (lams : Z.t array) : unit =
  match Lazy.force cert_out with
  | None -> ()
  | Some oc when Hashtbl.length cert_seen < Lazy.force cert_max ->
      (* only the facts with a nonzero multiplier; atoms numbered in order of appearance *)
      let used = List.filter (fun j -> Z.sign lams.(j) <> 0) (List.init (Array.length gs) Fun.id) in
      let ids = Hashtbl.create 16 in
      let id a = match Hashtbl.find_opt ids a with
        | Some i -> i | None -> let i = Hashtbl.length ids in Hashtbl.replace ids a i; i in
      let poly ((t, k) : form) =
        "[" ^ String.concat ", " ((if k = 0 then [] else [ Printf.sprintf "([], %d)" k ])
          @ List.filter_map (fun (a, x) -> if x = 0 then None else Some (Printf.sprintf "([%d], %d)" (id a) x)) t) ^ "]" in
      let goal = poly f in
      let facts = String.concat ", " (List.map (fun j -> poly gs.(j)) used) in
      let lam = String.concat ", " (List.map (fun j -> Z.to_string lams.(j)) used) in
      let text = Printf.sprintf "example : checkLeaf [%s] %s ⟨%s, [%s]⟩ = true := by decide" facts goal (Z.to_string c) lam in
      if not (Hashtbl.mem cert_seen text) then begin
        Hashtbl.replace cert_seen text ();
        output_string oc text; output_char oc (Char.chr 10); flush oc
      end
  | Some _ -> ()

(* ---- refuting points ----
   A simplex run that ends with no certificate ends with a point: a value y0 >= 0 for the
   constant and a value >= 0 for every atom, at which every fact is >= 0 and the form is < 0
   (the dual of the linear problem, read off the final tableau).  A form is evaluated at a point
   homogeneously: its constant counts y0 times, an atom its value, and an atom the point does not
   name 0 (a value an atom may take: the point with it is still a point, and the question's own
   form and facts are evaluated each time, whatever atoms they name).  Where a point refutes
   there is no certificate: c*f = sum l_j*g_j + r with c > 0, l_j >= 0 and r of nonnegative
   coefficients and constant would make c*f, and so f, >= 0 at it.  That holds at y0 = 0 too
   (the point is then a direction; r's constant counts 0 and its atoms are >= 0).  So a point
   kept from one run answers "no" for any later form and facts it refutes, and that is the
   simplex's answer, at its end or at its pivot limit.

   What is evaluated.  `farkas gs f` asks the kept points about the list [gs] and the form [f]
   it would hand to the simplex, the same two values: the facts, with whatever lemmas the caller
   added for the form's quotients (`provable_ge`, `product_rule`, Sysc_prove's `ge0` and
   Sysc_keep build that list before they call; nothing is added below `farkas`).  The simplex's
   other rows, an atom and the constant each >= 0, are the points' own: `admit_point` keeps no
   point with a negative value.  So a point is tested on every row a run would have.  The
   arithmetic is exact: rationals over arbitrary-precision integers (zarith's Q), the machine
   integers of a form converted one by one; nothing rounds and nothing overflows.

   What rests on what.  `admit_point` is the only way into `points`, and it keeps a point only
   if no value is negative and the point refutes the problem it came from; `refutes` evaluates
   the question again at every use.  So an answer rests on those two evaluations and not on the
   reading of the tableau.  A point can only answer "no"; a "yes" is a certificate `leaf_holds`
   re-checks, as before.  A mistake in this section could refuse a listing or change one; it
   could not prove anything.

   State.  The points kept are the last `point_limit` found or used, in one pass (`reset`).
   Which ones they are changes how many runs are saved and no answer, and nothing reads them
   but `farkas`.  A point is immutable, built whole before the list holds it; the prover is not
   run in a worker domain in any case (Work_pool: a job computes no normal form).  One side
   effect differs: a point's "no" does not set `farkas_cut`, so
   `by_constant` may record "no certificate at c" where a run cut at its limit would have
   recorded nothing.  The record is true (a refuted question has no certificate, cut or not),
   and what it answers, "no" at a constant below c, is what the simplex answers there, at its
   end or at its limit.

   Why.  The prover's normal forms decide every truncated subtraction by two such questions, of
   which at least one is a "no", and ask them again in every case of a split (GidneyEkera2021,
   L2b's early judgement: 1,617,728 questions, 1,083,560 of them a "no", 1,044,677 answered by
   a kept point; 66 -> 27 s).
   SYSC_POINTS_CHECK=1: every answer of a kept point is asked of the simplex too; a certificate
   there is a bug of this section and stops the run. *)
module Atoms = Map.Make (String)
type point = { at0 : Q.t; at : Q.t Atoms.t }
let value_at (y : point) ((t, c) : form) : Q.t =
  List.fold_left (fun acc (a, k) -> match Atoms.find_opt a y.at with
      | Some v -> Q.add acc (Q.mul (Q.of_int k) v)
      | None -> acc)
    (if c = 0 then Q.zero else Q.mul (Q.of_int c) y.at0) t
let refutes (y : point) (gs : form list) (f : form) : bool =
  Q.sign (value_at y f) < 0 && List.for_all (fun g -> Q.sign (value_at y g) >= 0) gs
let point_limit = 16
let points : point list ref = ref []
(* simplex runs, and those stopped at the pivot limit; answers a kept point gave; points kept;
   points not admitted (0 unless the reading of a tableau is wrong); answers asked of the
   simplex too (SYSC_POINTS_CHECK) *)
let simplex_runs = ref 0 and simplex_cuts = ref 0
let point_answers = ref 0 and points_kept = ref 0 and points_rejected = ref 0
let point_checks = ref 0
let points_check = lazy (Sys.getenv_opt "SYSC_POINTS_CHECK" = Some "1")
let keep_point (y : point) : unit =
  let rec take n = function x :: rest when n > 0 -> x :: take (n - 1) rest | _ -> [] in
  points := y :: take (point_limit - 1) (List.filter (fun x -> x != y) !points)
(* the only way into `points`: no value negative, and the problem it came from refuted *)
let admit_point (y : point) (gs : form list) (f : form) : bool =
  let ok = Q.sign y.at0 >= 0 && Atoms.for_all (fun _ v -> Q.sign v >= 0) y.at && refutes y gs f in
  if ok then (incr points_kept; keep_point y) else incr points_rejected;
  ok
let refuted (gs : form list) (f : form) : bool =
  match List.find_opt (fun y -> refutes y gs f) !points with
  | Some y -> incr point_answers; (match !points with x :: _ when x == y -> () | _ -> keep_point y); true
  | None -> false
let simplex_stats () : string =
  Printf.sprintf "simplex: %d runs (%d cut at the pivot limit), %d answers by a kept point, %d points kept, %d not admitted%s"
    !simplex_runs !simplex_cuts !point_answers !points_kept !points_rejected
    (if !point_checks > 0 then Printf.sprintf ", %d answers asked of the simplex too" !point_checks else "")

(* set when a simplex run stops at its pivot limit (an answer that proves nothing either way) *)
let farkas_cut = ref false
(* the certificate the last successful `farkas` accepted *)
let last_cert : (form array * Z.t * Z.t array) option ref = ref None
let rec farkas (gs : form list) (f : form) : bool =
  if refuted gs f then begin
    if Lazy.force points_check then begin
      incr point_checks;
      if simplex_alone gs f then begin
        prerr_endline "[simplex] a kept point refutes a form the simplex certifies (SYSC_POINTS_CHECK): a bug of Sysc_lin's points";
        exit 3
      end
    end;
    false
  end else
  match farkas_cert gs f with
  | None -> false
  | Some (gs, c, lams) ->
      if leaf_holds gs f c lams then (incr leaves_checked; export_leaf gs f c lams; last_cert := Some (gs, c, lams); true)
      else begin
        incr leaves_rejected;
        Printf.eprintf "[prove] a simplex certificate did not re-check: answer withdrawn\n%!";
        false
      end
(* the simplex alone: no point asked, none kept, `farkas_cut` as it was *)
and simplex_alone (gs : form list) (f : form) : bool =
  let cut = !farkas_cut in
  let r = match farkas_cert ~keep:false gs f with
    | Some (gs, c, lams) -> leaf_holds gs f c lams
    | None -> false in
  farkas_cut := cut;
  r
and farkas_cert ?(keep = true) (gs : form list) (f : form) : (form array * Z.t * Z.t array) option =
  if keep then incr simplex_runs;
  let facts = gs in
  let gs = Array.of_list gs in
  let n = Array.length gs in
  let atoms = List.sort_uniq compare
      (List.map fst (fst f) @ List.concat_map (fun (t, _) -> List.map fst t) (Array.to_list gs)) in
  let rows = Array.of_list (None :: List.map (fun a -> Some a) atoms) in
  let m = Array.length rows in
  let coef ((t, c) : form) = function
    | None -> c | Some a -> Option.value ~default:0 (List.assoc_opt a t) in
  (* columns: the multipliers (n), a slack per row (m), an artificial per row (m); the last
     column is the right-hand side *)
  let cols = n + 2 * m in
  let t = Array.init m (fun _ -> Array.make (cols + 1) Q.zero) in
  let basis = Array.make m 0 in
  Array.iteri (fun i r ->
    let b = coef f r in
    let sg = if b < 0 then -1 else 1 in
    Array.iteri (fun j g -> t.(i).(j) <- Q.of_int (sg * coef g r)) gs;
    t.(i).(n + i) <- Q.of_int sg;
    if sg < 0 then (t.(i).(n + m + i) <- Q.one; basis.(i) <- n + m + i) else basis.(i) <- n + i;
    t.(i).(cols) <- Q.of_int (abs b)) rows;
  (* Bland's rule terminates; the bound only stops a pathological run, and grows with the
     problem (a bound fixed at 400 cut off certificates once facts were added) *)
  let limit = max 400 (4 * (n + m)) in
  let rec iterate k =
    if k > limit then (farkas_cut := true; if keep then incr simplex_cuts; None) else
    let arows = List.filter (fun i -> basis.(i) >= n + m) (List.init m Fun.id) in
    if List.for_all (fun i -> Q.sign t.(i).(cols) = 0) arows then begin
      let lam = Array.make n Q.zero in
      Array.iteri (fun i j -> if j < n then lam.(j) <- t.(i).(cols)) basis;
      let c = Array.fold_left (fun a q -> Z.lcm a (Q.den q)) Z.one lam in
      Some (gs, c, Array.map (fun q -> Z.div (Z.mul (Q.num q) c) (Q.den q)) lam)
    end else begin
      let reduced j = List.fold_left (fun a i -> Q.add a t.(i).(j)) Q.zero arows in
      (* Bland's rule: the least entering column, then the least leaving basic column *)
      match List.find_opt (fun j -> not (Array.mem j basis) && Q.sign (reduced j) > 0)
              (List.init (n + m) Fun.id) with
      | None ->
          (* no certificate.  The dual's value for row i (the constant's row first, then the
             atoms') is minus the sum of row i's slack column over the rows whose artificial is
             still basic: the point *)
          if keep then begin
            let at = ref Atoms.empty in
            Array.iteri (fun i r -> match r with
              | Some a -> let v = Q.neg (reduced (n + i)) in if Q.sign v <> 0 then at := Atoms.add a v !at
              | None -> ()) rows;
            ignore (admit_point { at0 = Q.neg (reduced n); at = !at } facts f)
          end;
          None
      | Some j ->
          let best = ref None in
          for i = 0 to m - 1 do
            if Q.sign t.(i).(j) > 0 then begin
              let r = Q.div t.(i).(cols) t.(i).(j) in
              match !best with
              | Some (i', r') when (let c = Q.compare r r' in c > 0 || (c = 0 && basis.(i) > basis.(i'))) -> ()
              | _ -> best := Some (i, r)
            end
          done;
          (match !best with
           | None -> None
           | Some (r, _) ->
               let pv = t.(r).(j) in
               for c = 0 to cols do t.(r).(c) <- Q.div t.(r).(c) pv done;
               for i = 0 to m - 1 do
                 if i <> r && Q.sign t.(i).(j) <> 0 then begin
                   let x = t.(i).(j) in
                   for c = 0 to cols do t.(i).(c) <- Q.sub t.(i).(c) (Q.mul x t.(r).(c)) done
                 end
               done;
               basis.(r) <- j;
               iterate (k + 1))
    end in
  iterate 0

(* the facts (and lemmas) that share an atom with the form, or with one that does *)
let relevant (fs : form list) (f : form) : form list =
  let mem = Hashtbl.create 16 in
  List.iter (fun (a, _) -> Hashtbl.replace mem a ()) (fst f);
  let touches (t, _) = List.exists (fun (a, _) -> Hashtbl.mem mem a) t in
  List.iter (fun (t, _) -> List.iter (fun (a, _) -> Hashtbl.replace mem a ()) t)
    (List.filter touches fs);
  List.filter touches fs

(* Necessary for two facts: a certificate f - l1 g1 - l2 g2 >= 0 (l1, l2 > 0) cancels an atom f
   holds negatively only with a fact that holds it negatively.  So an atom of f below zero that no
   fact holds below zero ends the search before it starts; it would try every candidate and fail.
   P6 asks `exact`'s question for each truncated subtraction under facts, mostly a presence
   `1 - x` with x an atom no fact names: Pinnacle's pnReverseStep asked 22.3 million of them in
   two hours, at 43 facts each. *)
let can_cancel (fs : form list) ((t, _) : form) : bool =
  List.for_all (fun (v, k) -> k >= 0 ||
    List.exists (fun ((gt, _) : form) -> List.exists (fun (u, gk) -> gk < 0 && u = v) gt) fs) t

(* a fact helps only where it can raise what is negative: an atom with a negative
   coefficient in both, or a negative constant in both *)
let tf_helps ((t, c) : form) ((gt, gc) : form) =
  (c < 0 && gc < 0) || List.exists (fun (v, k) -> k < 0 &&
    (match List.assoc_opt v gt with Some gk -> gk < 0 | None -> false)) t
(* scales that cancel an atom exactly, or 1 *)
let tf_scales ((t, _) : form) (g : form) =
  List.sort_uniq compare (1 :: List.filter_map (fun (v, k) ->
    match List.assoc_opt v (fst g) with
    | Some gk when gk <> 0 && k <> 0 && (k > 0) = (gk > 0) && k mod gk = 0 -> Some (k / gk)
    | _ -> None) t)
(* the candidates of one step from f over the facts gs, in order, each built when it is reached *)
let tf_step (gs : form list) (f : form) : form Seq.t =
  Seq.concat_map (fun g ->
    if tf_helps f g then Seq.map (fun l -> fsub f (fscale l g)) (List.to_seq (tf_scales f g)) else Seq.empty)
    (List.to_seq gs)

let two_facts (fs : form list) (f : form) : bool =
  fs <> [] && (not !fact_contexts || can_cancel fs f) &&
  let once = Seq.memoize (tf_step fs f) in
  Seq.exists nonneg once || Seq.exists (fun f' -> Seq.exists nonneg (tf_step fs f')) once

(* The two-facts certificates over `added @ old` (= all) that use a fact of `added`: the first fact
   added (one step, or a second over all), or the first old and the second added.  With those over
   `old` alone they are every certificate over all. *)
let two_facts_new (added : form list) (old : form list) (all : form list) (f : form) : bool =
  added <> [] &&
  ((let first = Seq.memoize (tf_step added f) in
    Seq.exists nonneg first || Seq.exists (fun f' -> Seq.exists nonneg (tf_step all f')) first)
   || Seq.exists (fun f' -> Seq.exists nonneg (tf_step added f')) (tf_step old f))

(* A fact context's parent and the facts it added (`context_gen`): its facts in force are those
   added before the parent's.  Two facts at a context is then the parent's answer (kept per
   context and form) or a certificate with an added fact, O(added x all) instead of O(all^2): the
   arms, loop bodies and instance scopes under one context share its answers.  Every answer is the
   one two facts over the whole list gives. *)
let gen_parent : (int, int * form list) Hashtbl.t = Hashtbl.create 1024
let tf_memo : (int * int * form, bool) Hashtbl.t = Hashtbl.create 4096
let rec two_facts_at (gen : int) (fs : form list) (f : form) : bool =
  let key = (Hashtbl.hash_param 64 256 (gen, f), gen, f) in
  match Hashtbl.find_opt tf_memo key with
  | Some x -> x
  | None ->
      let x = match Hashtbl.find_opt gen_parent gen with
        | None -> two_facts fs f
        | Some (p, added) ->
            let rec drop n l = if n = 0 then l else match l with _ :: r -> drop (n - 1) r | [] -> [] in
            let old = drop (List.length added) fs in
            fs <> [] && can_cancel fs f && (two_facts_at p old f || two_facts_new added old fs f) in
      if Hashtbl.length tf_memo > 1_000_000 then Hashtbl.reset tf_memo;
      Hashtbl.replace tf_memo key x; x

(* ---- a fact times an atom (off unless a caller asks, `with_fact_atoms`) ----
   Atoms denote naturals, so a nonnegative fact g times an atom x is nonnegative:
   x*g = sum k*(x*a) + c*x, over the product atoms `exact` names x*a.  When the rules above do
   not certify f, every linear fact (no product atom) times every factor of a product atom of f
   joins the facts, and two facts or a Farkas certificate are sought (a certificate is
   re-checked by `leaf_holds`).  `p*pieceLen + runBase` against `outBase + w + w*pieceLen` needs
   the trip-existence fact times `pieceLen`, which no other rule supplies (the quotient lemmas
   multiply only facts that read a quotient's own lemma).  `Sysc_prove` has the same rule for
   the listing's spans. *)
let fact_atoms = ref false
(* the truncated subtractions kept as atoms while the rule is on: `(a - b)` -> (a, b) *)
let monus_atoms : (string, idx * idx) Hashtbl.t = Hashtbl.create 64
let monus_forms : (string -> form list) ref = ref (fun _ -> [])
let times_atom (x : string) ((t, c) : form) : form =
  let tx = List.fold_left (fun acc (a, k) -> merge acc [ (prod_atom x a, k) ]) [] t in
  ((if c = 0 then tx else merge tx [ (x, c) ]), 0)
let product_rule (fs : form list) (f : form) : bool =
  let factors = List.sort_uniq compare (List.concat_map (fun (a, _) ->
      match Hashtbl.find_opt prod_atoms a with Some (x, y) -> [ x; y ] | None -> []) (fst f)) in
  let linear = List.filter (fun ((t, _) : form) ->
      t <> [] && List.for_all (fun (a, _) -> not (Hashtbl.mem prod_atoms a)) t) fs in
  factors <> [] && List.length factors <= 16 && linear <> [] &&
  (* a monus atom m = (a - b) lies between a - b and a: m <= a, m >= a - b (naturals) *)
  let monus = List.sort_uniq compare (List.filter (Hashtbl.mem monus_atoms)
      (List.concat_map (fun ((t, _) : form) -> List.concat_map (fun (a, _) ->
         a :: (match Hashtbl.find_opt prod_atoms a with Some (x, y) -> [ x; y ] | None -> [])) t) (f :: fs))) in
  let monus = if List.length monus > 64 then [] else List.concat_map !monus_forms monus in
  let linear = linear @ List.filter (fun ((t, _) : form) ->
      List.for_all (fun (a, _) -> not (Hashtbl.mem prod_atoms a)) t) monus in
  (let pool = fs @ monus @ List.concat_map (fun x -> List.map (times_atom x) linear) factors in
   two_facts pool f || farkas (relevant pool f) f)

(* the certificates over lemmas, per fact context (a form with no extra facts) *)
let farkas_memo : (int * form, bool) Hashtbl.t = Hashtbl.create 4096
(* Per fact context and atom part (the form without its constant), what is known along the constant: the
   least constant with a certificate (its facts, scale and multipliers) and the greatest without one.  The
   lemmas and the relevant facts read the atoms only, so the linear problem differs only in its constant, and
   E >= 0 only gets easier as the constant grows: a problem with no solution at c has none below c, and a
   certificate at c is one above c once `leaf_holds` re-checks it there (the check every certificate passes).
   A run stopped at its pivot limit records nothing.  The disjointness of many spans of two signatures asks
   one atom part at many constants (an accx pipeline unit: 210,000-420,000 calls, 20-34 s in the simplex).
   A hit returns a re-checked certificate without a new simplex run: SYSC_CERT_OUT exports one certificate per
   atom part, not one per constant, and `leaves_checked` counts the re-checks. *)
type along = { mutable yes : (int * form array * Z.t * Z.t array) option; mutable no : int option }
let along_memo : (int * (string * int) list, along) Hashtbl.t = Hashtbl.create 4096
let by_constant ((t, c) as f : form) (decide : unit -> bool) : bool =
  let key = (!facts_gen, List.sort compare t) in
  let a = match Hashtbl.find_opt along_memo key with
    | Some a -> a
    | None ->
        let a = { yes = None; no = None } in
        if Hashtbl.length along_memo > prover_memo_cap then Hashtbl.reset along_memo;
        Hashtbl.replace along_memo key a; a in
  match a.yes, a.no with
  | Some (c0, gs, k, lams), _ when c >= c0 && leaf_holds gs f k lams -> incr leaves_checked; true
  | _, Some c1 when c <= c1 -> false
  | _ ->
      farkas_cut := false;
      last_cert := None;
      let x = decide () in
      (if x then (match !last_cert, a.yes with
          | Some _, Some (c0, _, _, _) when c0 <= c -> ()
          | Some (gs, k, lams), _ -> a.yes <- Some (c, gs, k, lams)
          | None, _ -> ())
       else if not !farkas_cut then (match a.no with
          | Some c1 when c1 >= c -> ()
          | _ -> a.no <- Some c));
      x
let provable_ge_uncached ?(extra = []) (f : form) : bool =
  let fs = extra @ !facts_ge in
  (if extra = [] && !fact_contexts then two_facts_at !facts_gen fs f else two_facts fs f) ||
  (not !in_lemmas && reads_quotient f &&
   (* a certificate cancels each atom f holds negatively with a fact or lemma holding it negatively
      (`can_cancel`): without one the search would fail, and is not run.  Pinnacle's entry contract
      reads its blocks as `(base + q)/14`: 512,575 searches in 10 minutes of P6, 347 s *)
   (let decide () = let ls = !lemmas_ref f in
      ls <> [] && (let gs = relevant (ls @ fs) f in (not !fact_contexts || can_cancel gs f) && farkas gs f) in
    if extra <> [] then decide () else
    let key = (!facts_gen, (List.sort compare (fst f), snd f)) in
    match Hashtbl.find_opt farkas_memo key with
    | Some x -> x
    | None ->
        let x = by_constant f decide in
        if Hashtbl.length farkas_memo > prover_memo_cap then Hashtbl.reset farkas_memo;
        Hashtbl.replace farkas_memo key x; x))
  || (!fact_atoms && not !in_lemmas && product_rule fs f)

(* Answers per fact context (`facts_gen`) and form.  Two facts try every fact, then every fact
   again from each candidate: quadratic in the facts in force, which grow with nesting.  The same
   question comes back within one context (each `exact` of a fresh fold asks again at every
   truncated subtraction): Pinnacle's pnReverseStep asked 585,522 in its first half hour of P6,
   535 s.  Not kept under the product rules (products register monus atoms as they are met), within
   `lemmas` (asked without them), or with extra facts. *)
let ge_memo : (int * int * form, bool) Hashtbl.t = Hashtbl.create 4096
let provable_ge ?(extra = []) (f : form) : bool =
  nonneg f ||
  if not !fact_contexts || extra <> [] || !in_lemmas || !fact_atoms then provable_ge_uncached ~extra f
  else begin
    let key = (Hashtbl.hash_param 64 256 (!facts_gen, f), !facts_gen, f) in
    match Hashtbl.find_opt ge_memo key with
    | Some x -> x
    | None ->
        let x = provable_ge_uncached f in
        if Hashtbl.length ge_memo > 1_000_000 then Hashtbl.reset ge_memo;
        Hashtbl.replace ge_memo key x; x
  end

(* A fact context's generation.  What a memo keyed by `facts_gen` holds (a split, an exact form, a
   separation, a certificate) is what the facts in force prove: the unit's quantified clauses enter only as
   facts (`instances`, added by `with_facts`), and the quotient lemmas are identities.  So a context keeps
   its generation: on exit the enclosing context takes its own back (its facts are the same lists), and a
   context entered again from the same one with the same added facts finds the generation it had, as the
   empty context of every callee read (`without_facts`) does.  A fresh generation at every entry and exit
   had P6 split every address of a unit again after each arm (Pinnacle's pnForwardStep: 779 of its 800 s).
   The key is the enclosing generation and the added facts, a few forms, not the whole context: hashing
   every context's facts at every entry and exit doubled K5 on Pinnacle (6,013 s against 3,046 s).  Under
   the product rules (`with_fact_atoms`) every entry and exit is fresh, since products register monus atoms
   as they are met.  SYSC_REUSE_GENS=0: every entry and exit fresh. *)
let reuse_gens = Sys.getenv_opt "SYSC_REUSE_GENS" <> Some "0"
let gen_count = ref 0
(* above every generation given out, by this rule or by main's (`incr facts_gen`) *)
let fresh_gen () = gen_count := 1 + max !gen_count !facts_gen; !gen_count
let context_gens : (int * int * form list * form list, int) Hashtbl.t = Hashtbl.create 64
(* the generation of the context `ge`, `ne` make on top of the one `parent` names (-1: no facts) *)
let context_gen (parent : int) (ge : form list) (ne : form list) : int =
  if not reuse_gens || !fact_atoms then fresh_gen () else begin
    let k = (Hashtbl.hash_param 64 256 (parent, ge, ne), parent, ge, ne) in
    match Hashtbl.find_opt context_gens k with
    | Some g -> g
    | None ->
        let g = fresh_gen () in
        if Hashtbl.length context_gens > 100_000 then Hashtbl.reset context_gens;
        Hashtbl.replace context_gens k g;
        if parent >= 0 then Hashtbl.replace gen_parent g (parent, ge);
        g
  end
(* on exit: the enclosing context's own generation, `saved` *)
let restore_gen (saved : int) =
  facts_gen := (if not reuse_gens || !fact_atoms then fresh_gen () else saved)

(* `k` with the fact-times-atom rule on.  The fact generation is fresh on entry and moves again on
   exit, so no memo keyed by it (splits, separations, exact forms) carries an answer across the switch. *)
let with_fact_atoms (k : unit -> 'a) : 'a =
  if not !fact_contexts then begin
    let saved = !fact_atoms in
    fact_atoms := true; incr facts_gen;
    Fun.protect ~finally:(fun () -> fact_atoms := saved; incr facts_gen) k
  end else
  let saved = !fact_atoms and g0 = !facts_gen in
  fact_atoms := true; facts_gen := fresh_gen ();
  Fun.protect ~finally:(fun () -> fact_atoms := saved; restore_gen g0) k

(* A fact already in force is not added again: a copy proves nothing more (two facts and the
   Farkas certificates read the facts as a set) and every two-facts question pays for it twice.
   P6 adds the frame facts and the unit's quantified instances at every nested scope
   (`with_more_facts`), each time for every binder in scope, so without this the facts in force
   grew with the nesting: Pinnacle's pnReverseStep, 74 quantified clauses, spent its P6 in two
   facts over those copies. *)
let fresh_facts (fs : form list) (inforce : form list) : form list =
  let rec go seen = function
    | [] -> []
    | f :: r -> if List.mem f seen || List.mem f inforce then go seen r else f :: go (f :: seen) r in
  go [] fs

let with_facts ?(ge = []) ?(ne = []) (k : unit -> 'a) : 'a =
  if not !fact_contexts then begin
    if ge = [] && ne = [] then k () else begin
      let sg = !facts_ge and sn = !facts_ne in
      facts_ge := ge @ sg; facts_ne := ne @ sn; incr facts_gen;
      Fun.protect ~finally:(fun () -> facts_ge := sg; facts_ne := sn; incr facts_gen) k
    end
  end else
  let ge = fresh_facts ge !facts_ge and ne = fresh_facts ne !facts_ne in
  if ge = [] && ne = [] then k () else begin
    let sg = !facts_ge and sn = !facts_ne and g0 = !facts_gen in
    let g = context_gen g0 ge ne in
    facts_ge := ge @ sg; facts_ne := ne @ sn; facts_gen := g;
    Fun.protect ~finally:(fun () -> facts_ge := sg; facts_ne := sn; restore_gen g0) k
  end

(* `k` with no fact in force.  A callee's text is read without its caller's facts: the two units may
   use one name for different variables (a loop index `rv_s18`, a formal `k`).  The fact generation
   is the empty context's on entry and the caller's again on exit, as in `with_facts`. *)
let without_facts (k : unit -> 'a) : 'a =
  if !facts_ge = [] && !facts_ne = [] then k ()
  else if not !fact_contexts then begin
    let sg = !facts_ge and sn = !facts_ne in
    facts_ge := []; facts_ne := []; incr facts_gen;
    Fun.protect ~finally:(fun () -> facts_ge := sg; facts_ne := sn; incr facts_gen) k
  end else begin
    let sg = !facts_ge and sn = !facts_ne and g0 = !facts_gen in
    facts_ge := []; facts_ne := []; facts_gen := context_gen (-1) [] [];
    Fun.protect ~finally:(fun () -> facts_ge := sg; facts_ne := sn; restore_gen g0) k
  end

let has_facts () = !facts_ge <> [] || !facts_ne <> []

(* `[X >= 1]*a + [1 - X >= 1]*b`, how the `.qec` writes a choice, is min(a, b) when X is
   b - a (X >= 1 exactly when a < b) and max(a, b) when X is a - b. *)
type choice = Min of idx * idx | Max of idx * idx
let choice (e : idx) : choice option =
  let presence = function Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None in
  let weighted = function
    | Mul (p, a) when presence p <> None -> Some (Option.get (presence p), a)
    | Mul (a, p) when presence p <> None -> Some (Option.get (presence p), a)
    | _ -> None in
  let same x y = fold x = fold y || pp (fold x) = pp (fold y) in
  let pick (x, a) (y, b) =
    if not (same y (Sub (Lit 1, x))) then None
    else if same x (Sub (b, a)) then Some (Min (a, b))
    else if same x (Sub (a, b)) then Some (Max (a, b))
    else None in
  match e with
  | Add (t1, t2) ->
      (match weighted t1, weighted t2 with
       | Some w1, Some w2 -> (match pick w1 w2 with Some c -> Some c | None -> pick w2 w1)
       | _ -> None)
  | _ -> None

let equal_idx (a : idx) (b : idx) : bool = a == b || pp a = pp b

let form_of (e : idx) : form = let s, c = split e in (sig_terms s, c)

(* A choice's bounds as facts: min(a, b) <= a, b and max(a, b) >= a, b. *)
let choice_facts (e : idx) : form list =
  match (match choice e with Some c -> Some c | None -> choice (fold e)) with
  | Some (Min (a, b)) -> [ fsub (form_of a) (form_of e); fsub (form_of b) (form_of e) ]
  | Some (Max (a, b)) -> [ fsub (form_of e) (form_of a); fsub (form_of e) (form_of b) ]
  | None -> []

(* An upper bound that a natural lies strictly below: `x < a - b` means a - b > x >= 0, so
   the subtraction does not truncate there and the bound is the linear a - b. *)
let rec below_form (hi : idx) : form =
  match hi with
  | Sub (a, b) -> fsub (below_form a) (form_of b)
  | _ -> form_of hi

(* A carried precondition as facts: `x < y` is y - x - 1 >= 0, `x <= y` is y - x >= 0, `x = y`
   both ways, `x <> y` a nonzero form; a clause of several comparisons is not used. *)
let fact_of_atom (a : Requires.atom) : form list * form list =
  let x = form_of a.Requires.lhs and y = form_of a.Requires.rhs in
  match a.Requires.rel with
  | Requires.Lt -> ([ fadd (fsub y x) ([], -1) ], [])
  | Requires.Le -> ([ fsub y x ], [])
  | Requires.Eq -> ([ fsub y x; fsub x y ], [])
  | Requires.Ne -> ([], [ fsub x y ])

(* A carried precondition's unconditional one-comparison clauses as facts: `x < y` is
   y - x - 1 >= 0, `x <= y` is y - x >= 0, `x = y` both ways, `x <> y` a nonzero form.  A
   quantified or conditional clause is instantiated where it is used (`instances`). *)
let facts_of_requires (r : Requires.t) : form list * form list =
  List.fold_left (fun (ge, ne) (c : Requires.clause) -> match c with
    | { Requires.qvars = []; premise = []; disj = [ a ] } ->
        let g, n = fact_of_atom a in (g @ ge, n @ ne)
    | _ -> (ge, ne)) ([], []) r

(* the unconditional comparisons of a precondition, `a >= b` *)
let ge_pairs (r : Requires.t) : (idx * idx) list =
  List.concat_map (fun (cl : Requires.clause) -> match cl with
    | { Requires.qvars = []; premise = []; disj = [ a ] } ->
        (match a.Requires.rel with
         | Requires.Lt -> [ (a.Requires.rhs, Add (a.Requires.lhs, Lit 1)) ]
         | Requires.Le -> [ (a.Requires.rhs, a.Requires.lhs) ]
         | Requires.Eq -> [ (a.Requires.rhs, a.Requires.lhs); (a.Requires.lhs, a.Requires.rhs) ]
         | Requires.Ne -> [])
    | _ -> []) r

(* The quantified and conditional clauses of the unit being scheduled. *)
let quantified : Requires.clause list ref = ref []
let quantified_of (r : Requires.t) : Requires.clause list =
  List.filter (fun (c : Requires.clause) ->
    (c.Requires.qvars <> [] || c.Requires.premise <> []) && List.length c.Requires.disj = 1) r

(* Is x <> y known: a nonzero fact equal to x - y or y - x, or one strictly above the other? *)
let known_distinct (x : idx) (y : idx) : bool =
  let d = fsub (form_of x) (form_of y) in
  let same (t, c) (t', c') = c = c' && List.sort compare t = List.sort compare t' in
  List.exists (fun e -> same e d || same e (fneg d)) !facts_ne
  || provable_ge (fadd d ([], -1)) || provable_ge (fadd (fneg d) ([], -1))

(* Is e >= 1 known?  |x - y| (written x - y + (y - x)) is positive when x <> y is known. *)
let known_positive (e : idx) : bool =
  match e with
  | Add (Sub (x, y), Sub (y', x')) when equal_idx x x' && equal_idx y y' -> known_distinct x y
  | _ -> (try provable_ge (fadd (form_of e) ([], -1)) with _ -> false)

(* Is the comparison known under the facts? *)
let known_atom (a : Requires.atom) : bool =
  let x = form_of a.Requires.lhs and y = form_of a.Requires.rhs in
  match a.Requires.rel with
  | Requires.Lt -> provable_ge (fadd (fsub y x) ([], -1))
  | Requires.Le -> provable_ge (fsub y x)
  | Requires.Eq -> provable_ge (fsub y x) && provable_ge (fsub x y)
  | Requires.Ne -> known_distinct a.Requires.lhs a.Requires.rhs

(* The instances of the quantified and conditional clauses at the given terms (the loop
   indices in scope): every assignment of terms to a clause's variables whose bounds hold
   (term < bound) and whose premise is known gives its conclusion as facts.  `seen` skips an
   assignment (the clause's position, its terms) instantiated already, and `note` is told of each one
   instantiated here (`reuse-instances`, Sysc_schedule.with_more_facts). *)
let instances ?(seen = fun _ -> false) ?(note = fun _ -> ()) (terms : idx list) : form list * form list =
  let out_ge = ref [] and out_ne = ref [] in
  List.iteri (fun ci (c : Requires.clause) ->
    let rec assign env = function
      | [] ->
          let key = (ci, List.rev_map snd env) in
          if not (seen key) then begin
          let s e = fold (subst_idx env e) in
          let at (a : Requires.atom) = { a with Requires.lhs = s a.Requires.lhs; rhs = s a.Requires.rhs } in
          if List.for_all (fun a -> known_atom (at a)) c.Requires.premise then
            (match c.Requires.disj with
             | [ a ] -> let g, n = fact_of_atom (at a) in
                 out_ge := g @ !out_ge; out_ne := n @ !out_ne; note key
             | _ -> ())
          end
      | (v, bound) :: rest ->
          List.iter (fun t ->
            let b = fold (subst_idx env bound) in
            if provable_ge (fadd (fsub (form_of b) (form_of t)) ([], -1)) then assign ((v, t) :: env) rest) terms in
    assign [] c.Requires.qvars) !quantified;
  (!out_ge, !out_ne)

(* Is `sb + cb` at least `sa + ca` at every valuation satisfying the facts? *)
let geq_by ?(extra = []) (sa : string) (ca : int) (sb : string) (cb : int) : bool =
  try provable_ge ~extra (merge (sig_terms sb) (List.map (fun (v, k) -> (v, - k)) (sig_terms sa)), cb - ca)
  with _ -> false

(* Are [sa + alo, sa + ahi) and [sb + blo, sb + bhi) disjoint at every valuation satisfying the
   facts?  One lies above the other's end, or, for a known-nonzero form, it does in each of
   the two strict cases. *)
let separated_memo : (int * string * int * int * string * int * int, bool) Hashtbl.t = Hashtbl.create 4096
(* `geq_by` asks about the form sb - sa + (cb - ca) alone: two span pairs of the same two
   signatures whose ends differ by the same constant ask the same question (a fan of spans at
   one stride asks it once per distance, not once per pair).  Kept per fact context, as
   `separated_memo` is. *)
let geq_memo : (int * form list * string * string * int, bool) Hashtbl.t = Hashtbl.create 4096
let geq_by_memo ~(extra : form list) (sa : string) (ca : int) (sb : string) (cb : int) : bool =
  let key = (!facts_gen, extra, sa, sb, cb - ca) in
  match Hashtbl.find_opt geq_memo key with
  | Some x -> x
  | None ->
      let x = geq_by ~extra sa ca sb cb in
      if Hashtbl.length geq_memo > prover_memo_cap then Hashtbl.reset geq_memo;
      Hashtbl.replace geq_memo key x; x
(* ---- `frame-order` (staged option; the check is C4c, Sysc_check.record_frames and frame_cursors) ----
   A unit's records are in two frames: the `.qec` frame (a record the `.qec` names, at the frame's
   formal plus the `.qec`'s own offset) and the invented frame (a record the compiler added, at the
   invented frame's formal plus a cursor).  P5 puts the program's invented frames at the extents of
   its `.qec` records and hands every callee a cursor of its caller's invented frame; C4c proves
   every `.qec` band of every unit, and every `.qec` frame a call hands on, inside the unit's own
   extent.  Then no `.qec` record and no invented record share a cell, whatever their offsets.  The
   linear forms cannot show that where an extent is a product of a formal and a loop index
   (Gidney2025's power product: `(125 + 525*(2^(k - 1) - 1))*(i - 1)`), and without it every
   invented record written in a loop waited for the `.qec` records of the trips before.
   [frame_atoms]: per register, the `.qec` frame's atom and the invented frame's; empty until the
   check has passed for every unit. *)
let frame_atoms : (string * string) list ref = ref []
(* the same of two linear forms' terms (the trip check of C6 holds an access so) *)
let frame_apart_terms (ta : (string * int) list) (tb : (string * int) list) : bool =
  !frame_atoms <> [] &&
  (let has t v = List.mem_assoc v t in
   let below a b (q, inv) = has a q && not (has a inv) && has b inv && not (has b q) in
   List.exists (fun fr -> below ta tb fr || below tb ta fr) !frame_atoms)
let frame_apart_memo : (string * string, bool) Hashtbl.t = Hashtbl.create 256
let frame_apart (sa : string) (sb : string) : bool =
  !frame_atoms <> [] && sa <> sb &&
  (match Hashtbl.find_opt frame_apart_memo (sa, sb) with
   | Some r -> r
   | None ->
       let r = frame_apart_terms (try sig_terms sa with _ -> []) (try sig_terms sb with _ -> []) in
       if Hashtbl.length frame_apart_memo > 1_000_000 then Hashtbl.reset frame_apart_memo;
       Hashtbl.replace frame_apart_memo (sa, sb) r; r)

(* [a] at or above the end of a band at [b], by the rule: [a] in a register's invented frame and [b] in
   its `.qec` frame (C4c: an invented record is at or above the unit's whole `.qec` extent, which holds
   every `.qec` band, also one a compiler-added unit writes through its formals) *)
let frame_above (a : idx) (b : idx) : bool =
  !frame_atoms <> [] &&
  (let ta, _ = terms (fold a) and tb, _ = terms (fold b) in
   let has t v = List.mem_assoc v t in
   List.exists (fun (q, inv) -> has ta inv && not (has ta q) && has tb q && not (has tb inv)) !frame_atoms)

let separated (sa : string) (alo : int) (ahi : int) (sb : string) (blo : int) (bhi : int) : bool =
  frame_apart sa sb ||
  let apart extra = geq_by_memo ~extra sa ahi sb blo || geq_by_memo ~extra sb bhi sa alo in
  if not (has_facts ()) then apart [] else
  let key = (!facts_gen, sa, alo, ahi, sb, blo, bhi) in
  match Hashtbl.find_opt separated_memo key with
  | Some x -> x
  | None ->
      let x = apart [] || List.exists (fun e ->
        apart [ fadd e ([], -1) ] && apart [ fadd (fneg e) ([], -1) ]) !facts_ne in
      if Hashtbl.length separated_memo > prover_memo_cap then Hashtbl.reset separated_memo;
      Hashtbl.replace separated_memo key x; x

(* `rising sa sb`: does `provable_ge (sb - sa + c)` only stay true as the constant c grows, so that
   one answer at c settles every larger c?  It does when the form's atoms all have positive
   coefficients, it reads no quotient (no lemmas, no simplex) and the product rules are off:
   then `provable_ge` is `nonneg f || two_facts fs f`, and
   * a fact g can help f (`two_facts`) only through the constant (f has no negative atom): if
     f - l*g is nonnegative, f + d - l*g is too, and once the constant c + d is nonnegative f + d
     itself is;
   * on a second step from f' = f - l*g: a fact that helps f' through an atom helps f' + d with
     the same scales (they depend on the atoms only); one that helps only through the constant
     leaves f' with no negative atom, so f' + d is nonnegative once its constant is, and f' + d
     is among the first step's forms.
   So `geq_by sa ca sb cb` at one (ca, cb) is also true at every pair with a larger cb - ca. *)
let rising (sa : string) (sb : string) : bool =
  let d = merge (sig_terms sb) (List.map (fun (v, k) -> (v, - k)) (sig_terms sa)) in
  d <> [] && List.for_all (fun (_, k) -> k > 0) d && not !fact_atoms && not (reads_quotient (d, 0))

(* Two blocks of one gate, declared apart by the lowering that knows it (`declare_apart`, the option
   `transversal-layers`): their `n` qubits from the two bases share no address, when the prover cannot
   show that for symbolic bases.  The signatures are taken at the first question, under the scheduler's
   `split`; a span counts only inside its block.  A scheduling hint: the VM decides overlaps itself. *)
let apart_pending : (idx * idx * int) list ref = ref []
let apart_blocks : (string * string, int * int * int) Hashtbl.t = Hashtbl.create 16
let declare_apart (a : idx) (b : idx) (n : int) = apart_pending := (a, b, n) :: !apart_pending
let reset_apart () = apart_pending := []; Hashtbl.reset apart_blocks
(* `magic-in-apart`: a delivered state's blocks (`rv_magicin<i>`, in the caller's group, Sysc_expand.magic_in_args)
   against the unit's own ancillas.  The caller's group stays live across the call, so the callee's frame cannot hold
   it.  Not proved here; the VM decides every overlap, so a wrong hint is a refused listing, not a wrong figure. *)
let magic_in_apart = ref false
let names_magic_in (s : string) =
  let w = "rv_magicin" in
  let k = String.length w and n = String.length s in
  let rec go i = i + k <= n && (String.sub s i k = w || go (i + 1)) in
  go 0
(* `contact-rounds`: in a contact round, the cat qubits the caller passes (`kbase`) against the block and the
   round's own check ancillas.  The cat is a group of the caller's, live across the call.  Not proved here; the
   VM decides every overlap. *)
let kbase_apart = ref false
let names_kbase (s : string) =
  let w = "kbase" in
  let k = String.length w and n = String.length s in
  let rec go i = i + k <= n && (String.sub s i k = w || go (i + 1)) in
  go 0
let has_apart () = !magic_in_apart || !kbase_apart || !apart_pending <> [] || Hashtbl.length apart_blocks > 0
let declared_apart (sa : string) (alo : int) (ahi : int) (sb : string) (blo : int) (bhi : int) : bool =
  if !magic_in_apart && sa <> sb && (names_magic_in sa || names_magic_in sb) then true else
  if !kbase_apart && sa <> sb && names_kbase sa <> names_kbase sb then true else begin
  List.iter (fun (ea, eb, n) ->
      let s1, c1 = split ea and s2, c2 = split eb in
      if s1 <> s2 then Hashtbl.replace apart_blocks (s1, s2) (c1, c2, n)) !apart_pending;
  apart_pending := [];
  let within lo hi c n = lo >= c && hi <= c + n in
  (match Hashtbl.find_opt apart_blocks (sa, sb) with
   | Some (ca, cb, n) -> within alo ahi ca n && within blo bhi cb n
   | None -> false)
  || (match Hashtbl.find_opt apart_blocks (sb, sa) with
      | Some (cb, ca, n) -> within alo ahi ca n && within blo bhi cb n
      | None -> false) end

(* May the two spans share an address?  Same-signature spans with literal lengths are
   compared by their constants; spans of different signatures are separated when one lies
   provably above the other's end. *)
let may_overlap (a : span) (b : span) : bool =
  not (frame_apart a.sig_ b.sig_) &&
  match a.len, b.len with
  | Some la, Some lb when a.sig_ = b.sig_ -> a.lo < b.lo + lb && b.lo < a.lo + la && la > 0 && lb > 0
  | Some la, Some lb when la > 0 && lb > 0 ->
      not (declared_apart a.sig_ a.lo (a.lo + la) b.sig_ b.lo (b.lo + lb)
           || separated a.sig_ a.lo (a.lo + la) b.sig_ b.lo (b.lo + lb))
  | Some 0, _ | _, Some 0 -> false
  | _ -> true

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
   cursor, met at every step of an allocation) share a hash, and IonQ's P5 spent most of its time
   walking those chains.  A miss computes the same result again; at most 2^18 hash values are kept. *)
module PhysMemo = struct
  (* the entries added since the table was emptied: at most 500,000 (a hash keeps up to 32, so a
     bound on hashes alone let a table hold millions: IonQ's facts memo reached 833 MB) *)
  type 'a t = { table : 'a Gexpr.BoundedIndexMemo.t; mutable added : int }
  let cap = 500_000
  let create () : 'a t = { table = Gexpr.BoundedIndexMemo.create 4096; added = 0 }
  let find_opt (m : 'a t) (e : idx) : 'a option = Gexpr.BoundedIndexMemo.find_opt m.table e
  let reset (m : 'a t) : unit = Hashtbl.reset m.table; m.added <- 0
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

(* `exact-quotients` (off unless named; set by Sysc.compile_shared, read here and by Sysc_prove):
   a quotient by a literal g of a form whose terms all have coefficients that are multiples of g
   is that form's quotient, (g*Q + r)/g = Q + r/g for every integer Q and natural r, since g*Q is
   a multiple of g; n % g = n - g*(n/g); a factor of constant form scales the other; and a truncated subtraction of
   two constants is their difference or 0.  It evaluates what a stride placement map produces,
   `(3*k + 1)/3 = k` and `(3*k + 1)%3 = 1`; without it such a quotient is an atom. *)
let exact_quotients = ref false

let rec exact (e : idx) : ((string * int) list * int) =
  match e with
  | Lit n -> [], n
  | Var v -> [ (v, 1) ], 0
  | _ when has_facts () ->
      (match PhysMemo.find_opt fact_memo e with
       | Some (g, r) when g = !facts_gen -> r
       | _ ->
           let r = exact_uncached e in
           (* inside `lemmas` a subtraction is judged without the lemmas: not kept, so a
              node's form in a context never depends on where it was first met *)
           if not !in_lemmas then begin
             PhysMemo.replace fact_memo e (!facts_gen, r)
           end;
           r)
  | _ when !fact_atoms -> exact_uncached e   (* products multiply out: not kept in the memo *)
  | _ ->
      match PhysMemo.find_opt exact_memo e with
      | Some r -> r
      | None ->
          let before = !fact_uses in
          let r = exact_uncached e in
          if !fact_uses = before then PhysMemo.replace exact_memo e r;
          r

and exact_uncached (e : idx) : ((string * int) list * int) =
  match e with
  | Lit n -> [], n
  | Var v -> [ (v, 1) ], 0
  | Add (a, b) -> let ta, ca = exact a and tb, cb = exact b in merge ta tb, ca + cb
  | Mul (Lit k, a) | Mul (a, Lit k) -> let t, c = exact a in List.map (fun (v, x) -> (v, k * x)) t, k * c
  (* with `exact-quotients`: a factor whose form is a constant k scales the other, as a literal
     does (the selectors `1 - i%3` of a stride map are constants once the remainder is) *)
  | Mul (a, b) when !exact_quotients && (fst (exact a) = [] || fst (exact b) = []) ->
      let ta, ca = exact a and tb, cb = exact b in
      let scale k t = List.filter (fun (_, x) -> x <> 0) (List.map (fun (v, x) -> (v, k * x)) t) in
      (if ta = [] then scale ca tb else scale cb ta), ca * cb
  | Mul (a, b) ->
      (* a single atom times a linear form distributes (x (y + k) = x y + k x, exact on the
         naturals), the product of two atoms being one atom named by its sorted factors: then
         `s * (w + d)` and `s * w` differ by `d * s` *)
      let ta, ca = exact a and tb, cb = exact b in
      let prod = prod_atom in
      let distribute (x, kx) (t, c) =
        merge (List.map (fun (y, k) -> (prod x y, kx * k)) t) (if c = 0 then [] else [ (x, kx * c) ]), 0 in
      (match ta, ca, tb, cb with
       | [ xa ], 0, _, _ -> distribute xa (tb, cb)
       | _, _, [ yb ], 0 -> distribute yb (ta, ca)
       | _ when !fact_atoms && ta <> [] && tb <> [] && List.length ta * List.length tb <= 64 ->
           (* with the product rules on (`with_fact_atoms`): two exact linear forms multiply
              out, (sum kx x + ca)(sum ky y + cb) = sum kx ky (x*y) + cb sum kx x + ca sum ky y
              + ca cb, exact on the naturals since each factor is (`(L - 1)*(w + e + 1)` against
              `(L - 1)*w`, two trips of one loop) *)
           let pairs = List.concat_map (fun (x, kx) -> List.map (fun (y, ky) -> (prod x y, kx * ky)) tb) ta in
           merge (merge pairs (List.map (fun (x, kx) -> (x, kx * cb)) ta))
             (List.map (fun (y, ky) -> (y, ky * ca)) tb), ca * cb
       | _ -> [ (atom_name e, 1) ], 0)
  (* with `exact-quotients`: a truncated subtraction of two constant forms is a constant *)
  | Sub (a, b) when !exact_quotients && fst (exact a) = [] && fst (exact b) = [] ->
      [], max 0 (snd (exact a) - snd (exact b))
  | Sub (a, b) ->
      let ta, ca = exact a and tb, cb = exact b in
      let d = merge ta (List.map (fun (v, x) -> (v, - x)) tb) in
      if ca - cb >= 0 && List.for_all (fun (_, x) -> x >= 0) d then d, ca - cb
      else if has_facts () && provable_ge (d, ca - cb) then (incr fact_uses; (d, ca - cb))
      else begin
        let k = atom_name e in
        if !fact_atoms && not (Hashtbl.mem monus_atoms k) then Hashtbl.replace monus_atoms k (a, b);
        [ (k, 1) ], 0
      end
  | Div (a, Lit g) when !exact_quotients && g >= 1
                         && (let ta, ca = exact a in ca >= 0 && List.for_all (fun (_, x) -> x mod g = 0) ta) ->
      let ta, ca = exact a in
      List.map (fun (v, x) -> (v, x / g)) ta, ca / g
  | Mod (a, Lit g) when !exact_quotients && g >= 1
                         && (let ta, ca = exact a in ca >= 0 && List.for_all (fun (_, x) -> x mod g = 0) ta) ->
      let _, ca = exact a in
      [], ca mod g
  | Div (a, b) ->
      let q = atom_name e in
      if not (Hashtbl.mem div_atoms q) then Hashtbl.replace div_atoms q (a, b);
      [ (q, 1) ], 0
  | Mod (a, b) when has_facts () && divisor_ok b ->
      (* n % g = n - g*(n/g) on the naturals, g >= 1 *)
      incr fact_uses;
      let ta, ca = exact a and tg, cg = exact (Mul (b, Div (a, b))) in
      merge ta (List.map (fun (v, x) -> (v, - x)) tg), ca - cg
  | e -> [ (atom_name e, 1) ], 0

(* a divisor known to be at least 1 *)
and divisor_ok (g : idx) : bool =
  match fold g with
  | Lit k -> k >= 1
  | g -> let t, c = exact g in provable_ge (t, c - 1)

let () = lemmas_ref := (fun (f : form) ->
  in_lemmas := true;
  Fun.protect ~finally:(fun () -> in_lemmas := false) @@ fun () ->
  let form (e : idx) : form = exact (fold e) in
  (* the quotients read by the form or the facts, each with the atoms it is multiplied by *)
  let partners : (string, string list) Hashtbl.t = Hashtbl.create 8 in
  let note q x =
    if Hashtbl.mem div_atoms q then begin
      let l = Option.value ~default:[] (Hashtbl.find_opt partners q) in
      Hashtbl.replace partners q (if x = "" || List.mem x l then l else x :: l)
    end in
  let scan ((t, _) : form) = List.iter (fun (a, _) -> note a "";
    match Hashtbl.find_opt prod_atoms a with Some (x, y) -> note x y; note y x | None -> ()) t in
  scan f; List.iter scan !facts_ge;
  let qs = List.filter (fun q -> divisor_ok (snd (Hashtbl.find div_atoms q)))
      (List.sort compare (Hashtbl.fold (fun q _ acc -> q :: acc) partners [])) in
  (* g*q as a form over product atoms *)
  let times (g : idx) (q : string) : form =
    let gt, gc = form g in
    (List.fold_left (fun acc (x, k) -> merge acc [ (prod_atom x q, k) ])
       (if gc = 0 then [] else [ (q, gc) ]) gt, 0) in
  let floors = List.concat_map (fun q ->
      let n, g = Hashtbl.find div_atoms q in
      let nf = form n and gf = form g and gq = times g q in
      [ fsub nf gq; fadd (fsub gq nf) (fadd gf ([], -1)) ]) qs in
  let known fm = nonneg fm || two_facts (floors @ !facts_ge) fm
                 || farkas (relevant (floors @ !facts_ge) fm) fm in
  (* lemmas linear in the quotients, each with the quotients it reads: q >= 1 when n >= g, and
     q2 - q1 >= k when n2 - n1 >= k*g (k = 1, else 0) for two quotients by one divisor *)
  let at_least_one = List.filter_map (fun q ->
      let n, g = Hashtbl.find div_atoms q in
      if known (fsub (form n) (form g)) then Some ([ q ], ([ (q, 1) ], -1)) else None) qs in
  let diffs = List.concat_map (fun q1 -> List.filter_map (fun q2 ->
      let n1, g1 = Hashtbl.find div_atoms q1 and n2, g2 = Hashtbl.find div_atoms q2 in
      if q1 = q2 || pp (fold g1) <> pp (fold g2) then None else
      let dn = fsub (form n2) (form n1) and gf = form g1 in
      if known (fsub dn gf) then Some ([ q1; q2 ], ([ (q2, 1); (q1, -1) ], -1))
      else if known dn then Some ([ q1; q2 ], ([ (q2, 1); (q1, -1) ], 0))
      else None) qs) qs in
  let linear = at_least_one @ diffs in
  (* each times a nonnegative multiplier: an atom x that multiplies one of its quotients
     somewhere, or a fact whose atoms are all such *)
  let times_atom x ((t, c) : form) : form =
    let tx = List.fold_left (fun acc (a, k) -> merge acc [ (prod_atom x a, k) ]) [] t in
    ((if c = 0 then tx else merge tx [ (x, c) ]), 0) in
  let products = List.concat_map (fun (qs', l) ->
      let xs = List.sort_uniq compare
          (List.concat_map (fun q -> Option.value ~default:[] (Hashtbl.find_opt partners q)) qs') in
      let by_atoms = List.map (fun x -> times_atom x l) xs in
      let by_facts = List.filter_map (fun ((gt, gc) : form) ->
          if gt = [] || not (List.for_all (fun (x, _) -> List.mem x xs) gt) then None
          else Some (List.fold_left (fun acc (x, k) -> fadd acc (fscale k (times_atom x l)))
                       (fscale gc l) gt))
          !facts_ge in
      by_atoms @ by_facts) linear in
  floors @ List.map snd linear @ products)

let () = monus_forms := (fun k ->
  match Hashtbl.find_opt monus_atoms k with
  | None -> []
  | Some (a, b) ->
      let fa = exact a and fb = exact b and m = ([ (k, 1) ], 0) in
      [ fsub fa m; fadd (fsub m fa) fb ])

(* `a - b` never truncates, by the rule `exact` uses for a subtraction. *)
let sub_is_exact (a : idx) (b : idx) : bool =
  let ta, ca = exact a and tb, cb = exact b in
  let d = merge ta (List.map (fun (v, x) -> (v, - x)) tb) in
  ca - cb >= 0 && List.for_all (fun (_, x) -> x >= 0) d

(* Equality of two naturals at every valuation: equal exact linear forms, or
   the shared conservative equivalence. *)
let equal (a : idx) (b : idx) : bool =
  let a = fold a and b = fold b in
  a = b || exact a = exact b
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
   splitting each anew (the signature printed from the terms) was most of P6's span reading in a CainXu
   unit (447,096 misses, 28 s). *)
let rec split_impl (e : idx) : string * int =
  let compute () =
    match fold e with
    | Add (x, Lit k) when (match x with Lit _ -> false | _ -> true) ->
        let s, c = split_impl x in (s, c + k)
    | f ->
        let t, c = exact f in
        (intern (String.concat "+" (List.map (fun (v, k) -> string_of_int k ^ "*" ^ v) t)), c) in
  if not memo_on || !in_lemmas then compute ()
  else begin
    let key = (!facts_gen, e) in
    match Hashtbl.find_opt split_memo key with
    | Some r -> r
    | None ->
        let r = compute () in
        if Hashtbl.length split_memo > 200_000 then Hashtbl.reset split_memo;
        Hashtbl.replace split_memo key r; r
  end
let () = split_ref := split_impl

(* ---- a polynomial normal form with monus atoms ----

   `poly e` is a map from monomials (sorted lists of atom keys) to integer
   coefficients.  Addition and multiplication are those of polynomials, so
   commutativity, associativity and distribution are built in.  An atom is a
   variable, or a node that is not a polynomial operation; its key is printed
   from the normal forms of its children, so it too is independent of operand
   order.  A monus `a - b` is the polynomial difference when that difference
   has only nonnegative coefficients (then it never truncates), and an atom
   otherwise.  Equal normal forms denote equal naturals at every valuation. *)
module Mono = Map.Make (struct type t = string list let compare = compare end)

type poly = int Mono.t

let padd (a : poly) (b : poly) : poly =
  Mono.union (fun _ x y -> let s = x + y in if s = 0 then None else Some s) a b
let pscale k (a : poly) : poly = if k = 0 then Mono.empty else Mono.map (fun x -> k * x) a
let pmul (a : poly) (b : poly) : poly =
  Mono.fold (fun ma ca acc ->
    Mono.fold (fun mb cb acc -> padd acc (Mono.singleton (List.sort compare (ma @ mb)) (ca * cb))) b acc)
    a Mono.empty
let pconst n : poly = if n = 0 then Mono.empty else Mono.singleton [] n
let patom k : poly = Mono.singleton [ k ] 1

let pkey (p : poly) : string =
  if Mono.is_empty p then "0" else
  String.concat " + " (List.map (fun (m, c) ->
    (if m = [] then string_of_int c else (if c = 1 then "" else string_of_int c ^ "*") ^ String.concat "*" m))
    (Mono.bindings p))

(* An atom's key is printed from the normal forms of its children, so equal keys
   denote equal naturals; `atom_expr` keeps one expression per key, from which
   `normalize` rebuilds.  Shared nodes are analysed once (physical identity). *)
let atom_expr : (string, idx) Hashtbl.t = Hashtbl.create 1024
(* a truncated subtraction's atom key -> the normal forms of its two sides *)
let monus_parts : (string, poly * poly) Hashtbl.t = Hashtbl.create 1024
let poly_memo : poly PhysMemo.t = PhysMemo.create ()

let atom (k : string) (e : idx) : poly =
  if not (Hashtbl.mem atom_expr k) then Hashtbl.replace atom_expr k e;
  patom k

(* A node whose normal form would exceed `poly_cap` monomials stays an opaque atom,
   keyed by its structure: the analysis loses merging there, never soundness.  Equal
   nodes share one key, by identity first and then by exact structural equality: a
   substitution rebuilds a node, and two keys of one record cell (C2's expected last
   check pair and the rounds' writes, Beverland2022's large symbolic bands) must agree. *)
let poly_cap = 256
let node_ids : int Phys.t = Phys.create 1024
let opaque_ids : (idx, int) Hashtbl.t = Hashtbl.create 1024
let opaque (e : idx) : poly =
  let id = match Phys.find_opt node_ids e with
    | Some i -> i
    | None when not !opaque_keys -> let i = Phys.length node_ids in Phys.replace node_ids e i; i
    | None ->
        let i = match Hashtbl.find_opt opaque_ids e with
          | Some i -> i
          | None -> let i = Hashtbl.length opaque_ids in Hashtbl.replace opaque_ids e i; i in
        Phys.replace node_ids e i; i in
  atom ("#" ^ string_of_int id) e

let rec poly (e : idx) : poly =
  match e with
  | Lit n -> pconst n
  | Var v -> patom v
  | _ ->
      match PhysMemo.find_opt poly_memo e with
      | Some p -> p
      | None ->
          let p = poly_uncached e in
          PhysMemo.replace poly_memo e p; p

and poly_uncached (e : idx) : poly =
  match e with
  | Lit n -> pconst n
  | Var v -> patom v
  | Add (a, b) ->
      let pa = poly a and pb = poly b in
      if Mono.cardinal pa + Mono.cardinal pb > poly_cap then opaque e else padd pa pb
  | Mul (a, b) ->
      let pa = poly a and pb = poly b in
      if Mono.cardinal pa * Mono.cardinal pb > poly_cap then opaque e else pmul pa pb
  | Sub (a, b) when not !normal_keys ->
      let pa = poly a and pb = poly b in
      let d = padd pa (pscale (-1) pb) in
      if Mono.for_all (fun _ c -> c >= 0) d then d
      else atom ("(" ^ pkey pa ^ " -. " ^ pkey pb ^ ")") e
  | Sub (a, b) -> monus e (poly a) (poly b)
  | Pow (a, Lit k) when k >= 0 && k <= 8 ->
      let pa = poly a in let r = ref (pconst 1) in for _ = 1 to k do r := pmul !r pa done; !r
  | Pow (a, b) when not !normal_keys -> atom ("(" ^ pkey (poly a) ^ " ^ " ^ pkey (poly b) ^ ")") e
  | Pow (a, b) ->
      let pa = poly a and pb = poly b in
      let small_pow n c =
        let rec go acc c = if c = 0 then Some acc else if acc > max_int / n then None else go (acc * n) (c - 1) in
        go 1 c in
      let terms = Mono.bindings pb in
      (match Mono.bindings pa with
       | [ ([], n) ]
         when n >= 2 && terms <> [] && List.length terms <= 4
              && List.for_all (fun (m, c) -> c >= 1 && (if m = [] then c <= 30 else c <= 8)) terms
              && not (match terms with [ (_ :: _, 1) ] -> true | _ -> false) ->
          (* a literal base to a sum: n^(c0 + sum ci mi) = n^c0 * prod (n^mi)^ci on the naturals,
             each n^mi the atom `n ^ mi` reads as.  `(2^w3)*(2^w3)` and `2^(2*w3)` are one natural
             with one key (the allocated program and P6 spell a Pinnacle |Y+> address these two
             ways); a single power `n^m` keeps its atom *)
          let mono_expr m = List.fold_left (fun acc k ->
              Mul (acc, match Hashtbl.find_opt atom_expr k with Some x -> x | None -> Var k)) (Lit 1) m in
          (try
             List.fold_left (fun acc (m, c) ->
               if m = [] then (match small_pow n c with Some v -> pmul acc (pconst v) | None -> raise Exit)
               else begin
                 let base = atom ("(" ^ string_of_int n ^ " ^ " ^ pkey (Mono.singleton m 1) ^ ")")
                     (Pow (a, mono_expr m)) in
                 let r = ref acc in for _ = 1 to c do r := pmul !r base done; !r
               end) (pconst 1) terms
           with Exit -> atom ("(" ^ pkey pa ^ " ^ " ^ pkey pb ^ ")") e)
       | _ -> atom ("(" ^ pkey pa ^ " ^ " ^ pkey pb ^ ")") e)
  | Div (a, b) -> atom ("(" ^ pkey (poly a) ^ " / " ^ pkey (poly b) ^ ")") e
  | Mod (a, b) -> atom ("(" ^ pkey (poly a) ^ " % " ^ pkey (poly b) ^ ")") e
  | Arr (t, a) -> atom (t ^ "[" ^ pkey (poly a) ^ "]") e
  | TableMax (t, a) -> atom ("tablemax(" ^ t ^ "," ^ pkey (poly a) ^ ")") e
  | e -> atom ("{" ^ pp e ^ "}") e

(* a - b truncated, as the normal form of `e` (pa, pb: the normal forms of a and b) *)
and monus (e : idx) (pa : poly) (pb : poly) : poly =
  (* (x - y) - b truncated is x - (y + b) truncated at every valuation (both 0 when x < y): a
     minuend that is one truncated subtraction takes b into its subtrahend.  The allocated
     program keeps Pinnacle's `(D - (1 + q)) - 1` where P6 prints `D - (2 + q)` *)
  let pa, pb = match Mono.bindings pa with
    | [ ([ k ], 1) ] -> (match Hashtbl.find_opt monus_parts k with
        | Some (x, y) -> (x, padd y pb) | None -> (pa, pb))
    | _ -> (pa, pb) in
  let d = padd pa (pscale (-1) pb) in
  if Mono.for_all (fun _ c -> c >= 0) d then d
  else begin
    (* the part both sides hold cancels: every normal form has nonnegative coefficients, so
       with m their termwise minimum, a = a' + m and b = b' + m with a', b', m naturals, and
       (a' + m) - b' - m truncated is a' - b' truncated.  `2*w3 - (1 + w3)` and `w3 - 1`
       are one natural with one key (P6 and the allocated program spell Pinnacle's
       `2*w3 - 2*w3/2 - 1` these two ways); with nothing left of a, the value is 0 *)
    let m = Mono.merge (fun _ x y -> match x, y with
        | Some x, Some y when x > 0 && y > 0 -> Some (min x y) | _ -> None) pa pb in
    let pa' = padd pa (pscale (-1) m) and pb' = padd pb (pscale (-1) m) in
    if Mono.is_empty pa' then Mono.empty
    else match Mono.bindings pa' with
      | [ ([ k ], 1) ] when not (Mono.is_empty m) && Hashtbl.mem monus_parts k ->
          (* what is left of a is one truncated subtraction: it takes b' as above.  P6 prints
             Pinnacle's `((D - 1 - q) + 1) - 2`, the allocated program `D - 1 - q - 1`: the common
             1 cancels and leaves `(D - (1 + q)) - 1`, which is `D - (2 + q)`.  Each step reads
             the parts of an atom built before it, so this ends *)
          monus e pa' pb'
      | _ ->
          let k = "(" ^ pkey pa' ^ " -. " ^ pkey pb' ^ ")" in
          if not (Hashtbl.mem monus_parts k) then Hashtbl.replace monus_parts k (pa', pb');
          atom k e
  end

let canon_key (e : idx) : string = pkey (poly e)

(* The same natural as `e`, as a sum of monomials over its atoms (each atom one of
   the expressions it was read from), when that sum has at most `limit` monomials;
   otherwise `e`.  A clock built by adding spans is kept this way, so repeated
   spans collapse into coefficients instead of a growing chain of sums. *)
(* simplify_exact's memo (below); normalize's outputs are recorded in it as fixed points *)
let simp_memo : idx PhysMemo.t = PhysMemo.create ()

(* The nodes `normalize ~share:true` builds, one node per shape: a node is the one already built with
   the same constructor and the same children (the same node, or the same literal or variable).  P5
   keeps a cursor at every group it places, each a sum of up to 128 terms; built again at each step,
   every base held its own copy of every term (IonQ: about 0.8 GB a unit of 340,000 operations).  The
   expression is the same; only its nodes are shared.  Emptied at 2^20 nodes. *)
module Shape = Hashtbl.Make (struct
  type t = idx
  let leaf a b = a == b || (match a, b with Lit x, Lit y -> x = y | Var x, Var y -> String.equal x y | _ -> false)
  let equal a b = match a, b with
    | Add (x, y), Add (u, v) | Mul (x, y), Mul (u, v) -> leaf x u && leaf y v
    | _ -> false
  let hash = Gexpr.index_node_hash
end)
let shapes : idx Shape.t = Shape.create 4096
let shape (e : idx) : idx =
  match Shape.find_opt shapes e with
  | Some x -> x
  | None -> if Shape.length shapes >= 1 lsl 20 then Shape.reset shapes; Shape.replace shapes e e; e

(* `~fold:Gexpr.fold_shared` (P5) gives the same expression and keeps its atoms shared; `~share:true`
   builds its sums and products as shared shapes *)
let normalize ?(limit = 48) ?(fold = Gexpr.fold) ?(share = false) (e : idx) : idx =
  let p = poly (fold e) in
  if Mono.cardinal p > limit then e
  else
    let mk x = if share then shape x else x in
    let atom_of k = match Hashtbl.find_opt atom_expr k with Some x -> x | None -> Var k in
    let term m c =
      match m with
      | [] -> Lit c
      | a :: rest ->
          let prod = List.fold_left (fun acc k -> mk (Mul (acc, atom_of k))) (atom_of a) rest in
          if c = 1 then prod else mk (Mul (Lit c, prod)) in
    let const = match Mono.find_opt [] p with Some c -> c | None -> 0 in
    let sum = Mono.fold (fun m c acc -> if m = [] then acc else
      match acc with None -> Some (term m c) | Some s -> Some (mk (Add (s, term m c)))) p None in
    let r = match sum with
      | None -> Lit const
      | Some s -> fold (if const = 0 then s else mk (Add (s, Lit const))) in
    r

(* a >= b at every natural valuation: every atom is a natural, so a polynomial
   difference with nonnegative coefficients is nonnegative. *)
let geq ?(fold = Gexpr.fold) (a : idx) (b : idx) : bool =
  let d = padd (poly (fold a)) (pscale (-1) (poly (fold b))) in
  Mono.for_all (fun _ c -> c >= 0) d

(* An exactly equal index with every truncated subtraction `a - b` that provably
   truncates (b >= a at every valuation) replaced by 0.  A presence `1 - (1 - x)`
   with x provably >= 1 so becomes 1.  Shared nodes are rewritten once. *)
let rec simplify_exact ?(fold = Gexpr.fold) (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | _ ->
      match PhysMemo.find_opt simp_memo e with
      | Some r -> r
      | None ->
          let s = simplify_exact ~fold in
          (* a node whose children are kept is kept, not built again: the same expression, and a
             later call on it, or `poly` on it, finds it in the memos (IonQ's P5 simplified every
             cursor's atoms again at each step, each time into a new copy).  The children are
             simplified in the order a constructor evaluated them, right to left *)
          let two mk a b = let b' = s b in let a' = s a in if a' == a && b' == b then e else mk a' b' in
          let r = match e with
            | Add (a, b) -> two (fun x y -> Add (x, y)) a b
            | Mul (a, b) -> two (fun x y -> Mul (x, y)) a b
            | Sub (a0, b0) ->
                let a = s a0 and b = s b0 in
                if geq ~fold b a then Lit 0 else if a == a0 && b == b0 then e else Sub (a, b)
            | Div (a, b) -> two (fun x y -> Div (x, y)) a b
            | Mod (a, b) -> two (fun x y -> Mod (x, y)) a b
            | Pow (a, b) -> two (fun x y -> Pow (x, y)) a b
            | Arr (t, a) -> let a' = s a in if a' == a then e else Arr (t, a')
            | TableMax (t, a) -> let a' = s a in if a' == a then e else TableMax (t, a')
            | e -> e in
          let r = fold r in
          PhysMemo.replace simp_memo e r; r

let equal (a : idx) (b : idx) : bool =
  canon_key a = canon_key b || equal a b

(* An index with the same value, simplified through the exact linear form when
   that form uses only variables; otherwise the folded original. *)
let simplify (e : idx) : idx =
  let t, c = exact (fold e) in
  if List.exists (fun (v, _) -> String.length v > 0 && v.[0] = '(') t then fold e
  else if c < 0 || List.exists (fun (_, k) -> k < 0) t then fold e
  else fold (List.fold_left (fun acc (v, k) -> Add (acc, Mul (Lit k, Var v))) (Lit c) t)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  apart_pending := [];
  magic_in_apart := false;
  kbase_apart := false;
  Hashtbl.reset apart_blocks;
  exact_quotients := false;
  fact_contexts := false;
  normal_keys := false;
  opaque_keys := false;
  Hashtbl.reset sig_terms_memo;
  frame_atoms := [];
  Hashtbl.reset frame_apart_memo;
  facts_ge := [];
  facts_ne := [];
  Hashtbl.reset div_atoms;
  Hashtbl.reset prod_atoms;
  in_lemmas := false;
  leaves_checked := 0;
  leaves_rejected := 0;
  farkas_cut := false;
  last_cert := None;
  points := [];
  simplex_runs := 0;
  simplex_cuts := 0;
  point_answers := 0;
  points_kept := 0;
  points_rejected := 0;
  point_checks := 0;
  fact_atoms := false;
  Hashtbl.reset monus_atoms;
  Hashtbl.reset farkas_memo;
  Hashtbl.reset ge_memo;
  Hashtbl.reset along_memo;
  quantified := [];
  Hashtbl.reset separated_memo;
  Hashtbl.reset geq_memo;
  PhysMemo.reset exact_memo;
  fact_uses := 0;
  PhysMemo.reset fact_memo;
  Hashtbl.reset split_memo;
  Hashtbl.reset context_gens;
  Hashtbl.reset gen_parent;
  Hashtbl.reset tf_memo;
  Hashtbl.reset atom_expr;
  Hashtbl.reset monus_parts;
  PhysMemo.reset poly_memo;
  Phys.reset node_ids;
  Hashtbl.reset opaque_ids;
  PhysMemo.reset simp_memo;
  Shape.reset shapes;
  Sigs.clear sigs

(* SYSC_P5_STATS=1: the sizes of this module's memos and the heap, for a long pass's memory *)
let memo_stats () =
  let st = Gc.quick_stat () in
  Printf.sprintf "heap %d MB; poly %d exact %d fact %d simp %d split %d atom_expr %d monus_parts %d node_ids %d div %d prod %d monus_atoms %d tf %d ge %d geq %d farkas %d along %d separated %d gen_parent %d cert %d sig %d"
    (st.Gc.heap_words * 8 / 1048576)
    (PhysMemo.length poly_memo) (PhysMemo.length exact_memo) (PhysMemo.length fact_memo) (PhysMemo.length simp_memo)
    (Hashtbl.length split_memo) (Hashtbl.length atom_expr) (Hashtbl.length monus_parts) (Phys.length node_ids)
    (Hashtbl.length div_atoms) (Hashtbl.length prod_atoms) (Hashtbl.length monus_atoms)
    (Hashtbl.length tf_memo) (Hashtbl.length ge_memo) (Hashtbl.length geq_memo) (Hashtbl.length farkas_memo)
    (Hashtbl.length along_memo) (Hashtbl.length separated_memo) (Hashtbl.length gen_parent)
    (Hashtbl.length cert_seen) (Hashtbl.length sig_terms_memo)

(* SYSC_P5_STATS=2: the memory each large memo reaches (a value shared with the program is counted in
   each table that reaches it), and the bytes of the string keys of the atom tables *)
let memo_sizes () =
  let mb x = Obj.reachable_words (Obj.repr x) * 8 / 1048576 in
  let key_bytes t = Hashtbl.fold (fun k _ n -> n + String.length k) t 0 in
  Printf.sprintf "MB: poly %d exact %d fact %d simp %d atom_expr %d (keys %d) monus_parts %d (keys %d) node_ids %d opaque %d split %d sig %d geq %d farkas %d along %d separated %d tf %d ge %d"
    (mb poly_memo) (mb exact_memo) (mb fact_memo) (mb simp_memo)
    (mb atom_expr) (key_bytes atom_expr / 1048576) (mb monus_parts) (key_bytes monus_parts / 1048576)
    (mb node_ids) (mb opaque_ids) (mb split_memo) (mb sig_terms_memo)
    (mb geq_memo) (mb farkas_memo) (mb along_memo) (mb separated_memo) (mb tf_memo) (mb ge_memo)
