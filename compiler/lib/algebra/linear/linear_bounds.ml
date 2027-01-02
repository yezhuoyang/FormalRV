(* Linear forms, what is provably nonnegative under a fact context. *)

open Gexpr
open Linear_terms
open Linear_facts
open Farkas_certificates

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
      let x =
        match Hashtbl.find_opt gen_parent gen with
        | None -> two_facts fs f
        | Some (p, added) ->
            let rec drop n l = if n = 0 then l else match l with _ :: r -> drop (n - 1) r | [] -> [] in
            let old = drop (List.length added) fs in
            fs <> [] && can_cancel fs f && (two_facts_at p old f || two_facts_new added old fs f)
      in
      if Hashtbl.length tf_memo > 1_000_000 then Hashtbl.reset tf_memo;
      Hashtbl.replace tf_memo key x;
      x

(* A fact times an atom (off unless a caller asks, `with_fact_atoms`).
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
  let factors =
    List.sort_uniq compare
      (List.concat_map
         (fun (a, _) -> match Hashtbl.find_opt prod_atoms a with Some (x, y) -> [ x; y ] | None -> [])
         (fst f))
  in
  let linear =
    List.filter
      (fun ((t, _) : form) -> t <> [] && List.for_all (fun (a, _) -> not (Hashtbl.mem prod_atoms a)) t)
      fs
  in
  factors <> []
  && List.length factors <= 16
  && linear <> []
  &&
  (* a monus atom m = (a - b) lies between a - b and a: m <= a, m >= a - b (naturals) *)
  let monus =
    List.sort_uniq compare
      (List.filter (Hashtbl.mem monus_atoms)
         (List.concat_map
            (fun ((t, _) : form) ->
              List.concat_map
                (fun (a, _) ->
                  a :: (match Hashtbl.find_opt prod_atoms a with Some (x, y) -> [ x; y ] | None -> []))
                t)
            (f :: fs)))
  in
  let monus = if List.length monus > 64 then [] else List.concat_map !monus_forms monus in
  let linear =
    linear
    @ List.filter (fun ((t, _) : form) -> List.for_all (fun (a, _) -> not (Hashtbl.mem prod_atoms a)) t) monus
  in
  let pool = fs @ monus @ List.concat_map (fun x -> List.map (times_atom x) linear) factors in
  two_facts pool f || farkas (relevant pool f) f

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
  let a =
    match Hashtbl.find_opt along_memo key with
    | Some a -> a
    | None ->
        let a = { yes = None; no = None } in
        if Hashtbl.length along_memo > prover_memo_cap then Hashtbl.reset along_memo;
        Hashtbl.replace along_memo key a;
        a
  in
  match (a.yes, a.no) with
  | Some (c0, gs, k, lams), _ when c >= c0 && leaf_holds gs f k lams ->
      incr leaves_checked;
      true
  | _, Some c1 when c <= c1 -> false
  | _ ->
      farkas_cut := false;
      last_cert := None;
      let x = decide () in
      (if x then
         match (!last_cert, a.yes) with
         | Some _, Some (c0, _, _, _) when c0 <= c -> ()
         | Some (gs, k, lams), _ -> a.yes <- Some (c, gs, k, lams)
         | None, _ -> ()
       else if not !farkas_cut then match a.no with Some c1 when c1 >= c -> () | _ -> a.no <- Some c);
      x

let provable_ge_uncached ?(extra = []) (f : form) : bool =
  let fs = extra @ !facts_ge in
  (if extra = [] && !fact_contexts then two_facts_at !facts_gen fs f else two_facts fs f)
  || ((not !in_lemmas) && reads_quotient f
     &&
     (* a certificate cancels each atom f holds negatively with a fact or lemma holding it negatively
      (`can_cancel`): without one the search would fail, and is not run.  Pinnacle's entry contract
      reads its blocks as `(base + q)/14`: 512,575 searches in 10 minutes of P6, 347 s *)
     let decide () =
       let ls = !lemmas_ref f in
       ls <> []
       &&
       let gs = relevant (ls @ fs) f in
       ((not !fact_contexts) || can_cancel gs f) && farkas gs f
     in
     if extra <> [] then decide ()
     else
       let key = (!facts_gen, (List.sort compare (fst f), snd f)) in
       match Hashtbl.find_opt farkas_memo key with
       | Some x -> x
       | None ->
           let x = by_constant f decide in
           if Hashtbl.length farkas_memo > prover_memo_cap then Hashtbl.reset farkas_memo;
           Hashtbl.replace farkas_memo key x;
           x)
  || (!fact_atoms && (not !in_lemmas) && product_rule fs f)

(* Answers per fact context (`facts_gen`) and form.  Two facts try every fact, then every fact
   again from each candidate: quadratic in the facts in force, which grow with nesting.  The same
   question comes back within one context (each `exact` of a fresh fold asks again at every
   truncated subtraction): Pinnacle's pnReverseStep asks 585,522 in its first half hour of P6,
   535 s.  Not kept under the product rules (products register monus atoms as they are met), within
   `lemmas` (asked without them), or with extra facts. *)
let ge_memo : (int * int * form, bool) Hashtbl.t = Hashtbl.create 4096

let provable_ge ?(extra = []) (f : form) : bool =
  nonneg f
  ||
  if (not !fact_contexts) || extra <> [] || !in_lemmas || !fact_atoms then provable_ge_uncached ~extra f
  else begin
    let key = (Hashtbl.hash_param 64 256 (!facts_gen, f), !facts_gen, f) in
    match Hashtbl.find_opt ge_memo key with
    | Some x -> x
    | None ->
        let x = provable_ge_uncached f in
        if Hashtbl.length ge_memo > 1_000_000 then Hashtbl.reset ge_memo;
        Hashtbl.replace ge_memo key x;
        x
  end

(* A fact context's generation.  What a memo keyed by `facts_gen` holds (a split, an exact form, a
   separation, a certificate) is what the facts in force prove: the unit's quantified clauses enter only as
   facts (`instances`, added by `with_facts`), and the quotient lemmas are identities.  So a context keeps
   its generation: on exit the enclosing context takes its own back (its facts are the same lists), and a
   context entered again from the same one with the same added facts finds the generation it had, as the
   empty context of every callee read (`without_facts`) does.  A fresh generation at every entry and exit
   has P6 split every address of a unit again after each arm (Pinnacle's pnForwardStep: 779 of its 800 s).
   The key is the enclosing generation and the added facts, a few forms, not the whole context: hashing
   every context's facts at every entry and exit doubles K5 on Pinnacle (6,013 s against 3,046 s).  Under
   the product rules (`with_fact_atoms`) every entry and exit is fresh, since products register monus atoms
   as they are met. *)
let gen_count = ref 0

(* above every generation given out, by this rule or by the default one (`incr facts_gen`) *)
let fresh_gen () =
  gen_count := 1 + max !gen_count !facts_gen;
  !gen_count

let context_gens : (int * int * form list * form list, int) Hashtbl.t = Hashtbl.create 64

(* the generation of the context `ge`, `ne` make on top of the one `parent` names (-1: no facts) *)
let context_gen (parent : int) (ge : form list) (ne : form list) : int =
  if !fact_atoms then fresh_gen ()
  else begin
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
let restore_gen (saved : int) = facts_gen := if !fact_atoms then fresh_gen () else saved

(* `k` with the fact-times-atom rule on.  The fact generation is fresh on entry and moves again on
   exit, so no memo keyed by it (splits, separations, exact forms) carries an answer across the switch. *)
let with_fact_atoms (k : unit -> 'a) : 'a =
  if not !fact_contexts then begin
    let saved = !fact_atoms in
    fact_atoms := true;
    incr facts_gen;
    Fun.protect
      ~finally:(fun () ->
        fact_atoms := saved;
        incr facts_gen)
      k
  end
  else
    let saved = !fact_atoms and g0 = !facts_gen in
    fact_atoms := true;
    facts_gen := fresh_gen ();
    Fun.protect
      ~finally:(fun () ->
        fact_atoms := saved;
        restore_gen g0)
      k

(* A fact already in force is not added again: a copy proves nothing more (two facts and the
   Farkas certificates read the facts as a set) and every two-facts question pays for it twice.
   P6 adds the frame facts and the unit's quantified instances at every nested scope
   (`with_more_facts`), each time for every binder in scope, so without this the facts in force
   grow with the nesting: Pinnacle's pnReverseStep, 74 quantified clauses, spends its P6 in two
   facts over those copies. *)
let fresh_facts (fs : form list) (inforce : form list) : form list =
  let rec go seen = function
    | [] -> []
    | f :: r -> if List.mem f seen || List.mem f inforce then go seen r else f :: go (f :: seen) r
  in
  go [] fs

let with_facts ?(ge = []) ?(ne = []) (k : unit -> 'a) : 'a =
  if not !fact_contexts then begin
    if ge = [] && ne = [] then k ()
    else begin
      let sg = !facts_ge and sn = !facts_ne in
      facts_ge := ge @ sg;
      facts_ne := ne @ sn;
      incr facts_gen;
      Fun.protect
        ~finally:(fun () ->
          facts_ge := sg;
          facts_ne := sn;
          incr facts_gen)
        k
    end
  end
  else
    let ge = fresh_facts ge !facts_ge and ne = fresh_facts ne !facts_ne in
    if ge = [] && ne = [] then k ()
    else begin
      let sg = !facts_ge and sn = !facts_ne and g0 = !facts_gen in
      let g = context_gen g0 ge ne in
      facts_ge := ge @ sg;
      facts_ne := ne @ sn;
      facts_gen := g;
      Fun.protect
        ~finally:(fun () ->
          facts_ge := sg;
          facts_ne := sn;
          restore_gen g0)
        k
    end

(* `k` with no fact in force.  A callee's text is read without its caller's facts: the two units may
   use one name for different variables (a loop index `rv_s18`, a formal `k`).  The fact generation
   is the empty context's on entry and the caller's again on exit, as in `with_facts`. *)
let without_facts (k : unit -> 'a) : 'a =
  if !facts_ge = [] && !facts_ne = [] then k ()
  else if not !fact_contexts then begin
    let sg = !facts_ge and sn = !facts_ne in
    facts_ge := [];
    facts_ne := [];
    incr facts_gen;
    Fun.protect
      ~finally:(fun () ->
        facts_ge := sg;
        facts_ne := sn;
        incr facts_gen)
      k
  end
  else begin
    let sg = !facts_ge and sn = !facts_ne and g0 = !facts_gen in
    facts_ge := [];
    facts_ne := [];
    facts_gen := context_gen (-1) [] [];
    Fun.protect
      ~finally:(fun () ->
        facts_ge := sg;
        facts_ne := sn;
        restore_gen g0)
      k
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
    | _ -> None
  in
  let same x y = fold x = fold y || pp (fold x) = pp (fold y) in
  let pick (x, a) (y, b) =
    if not (same y (Sub (Lit 1, x))) then None
    else if same x (Sub (b, a)) then Some (Min (a, b))
    else if same x (Sub (a, b)) then Some (Max (a, b))
    else None
  in
  match e with
  | Add (t1, t2) -> (
      match (weighted t1, weighted t2) with
      | Some w1, Some w2 -> ( match pick w1 w2 with Some c -> Some c | None -> pick w2 w1)
      | _ -> None)
  | _ -> None

let equal_idx (a : idx) (b : idx) : bool = a == b || pp a = pp b

let form_of (e : idx) : form =
  let s, c = split e in
  (sig_terms s, c)

(* A choice's bounds as facts: min(a, b) <= a, b and max(a, b) >= a, b. *)
let choice_facts (e : idx) : form list =
  match match choice e with Some c -> Some c | None -> choice (fold e) with
  | Some (Min (a, b)) -> [ fsub (form_of a) (form_of e); fsub (form_of b) (form_of e) ]
  | Some (Max (a, b)) -> [ fsub (form_of e) (form_of a); fsub (form_of e) (form_of b) ]
  | None -> []

(* An upper bound that a natural lies strictly below: `x < a - b` means a - b > x >= 0, so
   the subtraction does not truncate there and the bound is the linear a - b. *)
let rec below_form (hi : idx) : form =
  match hi with Sub (a, b) -> fsub (below_form a) (form_of b) | _ -> form_of hi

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
  List.fold_left
    (fun (ge, ne) (c : Requires.clause) ->
      match c with
      | { Requires.qvars = []; premise = []; disj = [ a ] } ->
          let g, n = fact_of_atom a in
          (g @ ge, n @ ne)
      | _ -> (ge, ne))
    ([], []) r

(* [k] under a carried precondition, when there is one *)
let under_requires (requires : Requires.t option) (k : unit -> 'a) : 'a =
  match requires with
  | None -> k ()
  | Some r ->
      let ge, ne = facts_of_requires r in
      with_facts ~ge ~ne k

(* the unconditional comparisons of a precondition, `a >= b` *)
let ge_pairs (r : Requires.t) : (idx * idx) list =
  List.concat_map
    (fun (cl : Requires.clause) ->
      match cl with
      | { Requires.qvars = []; premise = []; disj = [ a ] } -> (
          match a.Requires.rel with
          | Requires.Lt -> [ (a.Requires.rhs, Add (a.Requires.lhs, Lit 1)) ]
          | Requires.Le -> [ (a.Requires.rhs, a.Requires.lhs) ]
          | Requires.Eq -> [ (a.Requires.rhs, a.Requires.lhs); (a.Requires.lhs, a.Requires.rhs) ]
          | Requires.Ne -> [])
      | _ -> [])
    r

let reset () =
  fact_atoms := false;
  Hashtbl.reset monus_atoms;
  Hashtbl.reset farkas_memo;
  Hashtbl.reset ge_memo;
  Hashtbl.reset along_memo;
  Hashtbl.reset context_gens;
  Hashtbl.reset gen_parent;
  Hashtbl.reset tf_memo
