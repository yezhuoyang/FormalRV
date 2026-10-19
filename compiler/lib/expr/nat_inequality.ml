(* Conservative inequalities for natural source indices. No witness is used.
   Linearize monus only after proving its subtrahend is at most its minuend;
   otherwise retain that whole monus as an independent nonnegative atom. *)
open Gexpr

type linear = Z.t * (idx * Z.t) list

let add_term atom coefficient terms =
  let old=Option.value ~default:Z.zero (List.assoc_opt atom terms) in
  let coefficient=Z.add old coefficient in
  let rest=List.remove_assoc atom terms in
  if Z.equal coefficient Z.zero then rest else (atom,coefficient)::rest

let plus (a,terms) (b,more) =
  Z.add a b,List.fold_left(fun terms (atom,k)->add_term atom k terms) terms more
let scale k (constant,terms) =
  Z.mul k constant,List.filter(fun(_,v)->not(Z.equal v Z.zero))
    (List.map(fun(atom,v)->atom,Z.mul k v) terms)
let minus a b = plus a (scale Z.minus_one b)

let nonnegative_coefficients (constant, terms) =
  Z.sign constant>=0 && List.for_all(fun(_,k)->Z.sign k>=0) terms

(* Reuse the System checker's exact certificate admission on these already
   linearized natural atoms. Local names are injective across the whole query;
   no printed-expression identity or shared fact context is used. The adapter
   refuses coefficients outside the checker's machine-integer input range,
   including min_int, whose negation would overflow during tableau setup. *)
let linear_certificate hypotheses goal =
  let atoms=Hashtbl.create 32 in
  let name atom = match Hashtbl.find_opt atoms atom with
    | Some name -> name
    | None -> let name=string_of_int(Hashtbl.length atoms) in
        Hashtbl.add atoms atom name; name in
  let coefficient n =
    if not(Z.fits_int n) then raise Exit;
    let k=Z.to_int n in if k=min_int then raise Exit else k in
  let form (constant,terms) =
    List.map(fun(atom,k)->name atom,coefficient k)terms,coefficient constant in
  try
    let goal=form goal in
    let hypotheses=List.map form hypotheses in
    Sysc_lin.simplex_alone hypotheses goal
  with Exit -> false

(* [hyps] are facts [a <= b] the caller states (a program's `requires`).  A hypothesis is a
   linear form h = b - a >= 0, used only to discharge a goal [d >= 0] that the naturals alone
   cannot: d >= 0 holds when d - h >= 0 does (d = (d - h) + h).  Hypotheses combine with
   multiplicity, so the search is a bounded walk over subtractions that remove a negative atom
   of d, memoized on the remaining form.  Nothing is assumed beyond the stated facts, and
   with [hyps = []] the result is exactly what it was. *)
(* Hypotheses a monus makes explicit.  `l <= Sub (b, c)` with `l >= 1` (a literal summand) means
   the monus is positive, so it is the difference: `l + c <= b`.  `Sub (b, c) <= 0` means
   `b <= c`.  Applied to a fixed point (nested monus) in a few rounds. *)
let derived (hyps : (idx * idx) list) : (idx * idx) list =
  let fold e = try fold e with Refused _ -> e in
  let step hs = List.filter_map (fun (l, r) ->
    match fold l, fold r with
    | Lit k, Sub (b, c) when k >= 1 -> Some (fold (Add (Lit k, c)), b)
    | (Add (_, Lit k) as l), Sub (b, c) when k >= 1 -> Some (fold (Add (l, c)), b)
    | Sub (b, c), Lit 0 -> Some (b, c)
    | _ -> None) hs in
  let rec go n frontier acc =
    if n = 0 || frontier = [] then acc else
    let next = step frontier in go (n - 1) next (acc @ next) in
  go 3 hyps hyps

let rec le_core ?(hyps=[]) ?(wide=false) ?(powers=true) ?(certificates=false) left right =
  let hyps = derived hyps in
  let budget=ref (if hyps=[] then 512 else 20000) in
  let tick () = decr budget;if !budget<0 then raise Exit in
  let rec linear expression =
    tick ();
    match fold expression with
    | Lit n when n>=0 -> Z.of_int n,[]
    | Lit _ -> raise Exit
    | Add(a,b) -> plus (linear a) (linear b)
    | Mul(Lit k,a) | Mul(a,Lit k) when k>=0 -> scale (Z.of_int k) (linear a)
    | Mul(a,b) as whole when certificates ->
        (* A factor whose exact linear form is a constant (a decided selector arm such as
           `1 - (3*i+1) mod 3`) scales the other factor; otherwise the product is an atom. *)
        (match linear a with
         | c,[] when Z.sign c>=0 -> scale c (linear b)
         | _ -> match linear b with
           | c,[] when Z.sign c>=0 -> scale c (linear a)
           | _ -> Z.zero,[whole,Z.one])
    | Div(a,Lit d) as whole when certificates && d>0 ->
        (* Divide the integer-valued variable terms exactly and floor the
           constant, reusing the coefficient treatment of Sysc_prove's
           quotient/tighten rules on this engine's Z-valued forms. An
           undecided monus stays an atom, so its truncation is not cancelled. *)
        let constant,terms=linear a in
        let divisor=Z.of_int d in
        if List.for_all(fun(_,k)->Z.divisible k divisor)terms then
          Z.fdiv constant divisor,
          List.map(fun(atom,k)->atom,Z.divexact k divisor)terms
        else Z.zero,[whole,Z.one]
    | Mod(a,Lit d) as whole when certificates && d>0 ->
        (* Its companion: when every variable coefficient is divisible, the remainder is the
           constant's (Euclidean) remainder, `(3*i+1) mod 3 = 1`; otherwise an atom. *)
        let constant,terms=linear a in
        let divisor=Z.of_int d in
        if List.for_all(fun(_,k)->Z.divisible k divisor)terms then
          Z.erem constant divisor,[]
        else Z.zero,[whole,Z.one]
    | Sub(a,b) as whole ->
        let difference=minus (linear a) (linear b) in
        if nonnegative difference then difference else Z.zero,[whole,Z.one]
    | atom -> Z.zero,[atom,Z.one]
  and nonnegative ((constant,terms) as value) =
    tick ();
    if nonnegative_coefficients value then true else
    (* For every natural n, 2^n >= n+1. Replacing a positive power term
       by this lower bound can discharge a negative coefficient of n.
       Negative power coefficients cannot use this direction of the bound. *)
    List.exists(function
      | (Sub(a,_) as atom),k when Z.sign k<0 ->
          (* a-b <= a, so a negative coefficient gives a lower bound
             after replacing the monus by a. This covers empty-loop endpoints. *)
          nonnegative(monus_lowered value atom k a)
      | (Pow(Lit 2,n) as atom),k when Z.sign k>0 ->
          let without=plus value (Z.zero,[atom,Z.neg k]) in
          nonnegative(plus without (scale k (plus (Z.one,[]) (linear n))))
      | (Mul(a,b) as atom),k when Z.sign k>0 ->
          let without=plus value (Z.zero,[atom,Z.neg k]) in
          let using factor other =
            nonnegative(minus (linear other) (Z.one,[])) &&
            nonnegative(plus without (scale k (linear factor))) in
          using a b || using b a
      | (Div (a, Lit d) as atom),k when d>0 && Z.sign k<0 ->
          (* a floor quotient with a negative coefficient is bounded above by the numerator *)
          nonnegative(div_lowered value atom k a d)
      | _ -> false) terms
  and monus_lowered value atom k a =
    plus (plus value (Z.zero,[atom,Z.neg k])) (scale k (linear a))
  (* The value with a floor quotient atom (coefficient k < 0) replaced by a stronger form.  With
     coefficient -1 (value = W - a/d): a/d <= W iff a <= d*W + d - 1, so d*W + (d-1) - a >= 0
     suffices; otherwise the real value a/d bounds the quotient above: d*W + k*a >= 0. *)
  and div_lowered value atom k a d =
    let without=plus value (Z.zero,[atom,Z.neg k]) in
    if Z.equal k Z.minus_one then
      minus (plus (scale (Z.of_int d) without) (Z.of_int (d-1),[])) (linear a)
    else plus (scale (Z.of_int d) without) (scale k (linear a))
  in
  let forms = lazy (List.filter_map (fun (a,b) ->
    try Some (minus (linear b) (linear a)) with Exit | Refused _ -> None) hyps) in
  let seen = Hashtbl.create 64 in
  let canon (c,terms) = c, List.sort compare terms in
  (* The same monotone/doubled power facts used by Sysc_prove's strong
     arithmetic, admitted here only by this index engine's existing search.
     Exponent queries disable this rule, so there is no circular power proof.
     Answers belong to this immutable hypothesis context; unsupported or
     exhausted queries refuse, including unproved monus cancellation. *)
  let exponent_answers = Hashtbl.create 8 and exponent_queries = ref 8 in
  let exponent_le a b =
    match Hashtbl.find_opt exponent_answers (a,b) with
    | Some answer -> answer
    | None when !exponent_queries = 0 -> false
    | None ->
        tick (); decr exponent_queries;
        let answer=le_core ~hyps ~wide:true ~powers:false ~certificates a b in
        Hashtbl.add exponent_answers (a,b) answer; answer in
  (* Some hypothesis of any solution has a negative coefficient on each negative atom x of the
     goal (the goal's -x can only be cancelled by one), so the search branches only on the
     hypotheses that do, for the negative atom with the fewest of them.  Iterative deepening
     finds the shortest chain first. *)
  (* a floor quotient with a negative coefficient is replaced by its real value (see
     `nonnegative`) before hypotheses are subtracted, so they can bound the numerator *)
  let rec lower_div ((_, terms) as value) =
    match List.find_opt (function (Div (_, Lit d), k) -> d>0 && Z.sign k<0 | _ -> false) terms with
    | Some ((Div (a, Lit d) as atom), k) ->
        lower_div (div_lowered value atom k a d)
    | _ -> value in
  (* The same negative-monus bound as [nonnegative], in one fixed order.
     Try it with hypotheses before exploring permutations of its applications:
     a sum of bounded terms may still need a separate fact about its base. *)
  let rec lower_monus ((_, terms) as value) =
    match List.find_opt (function (Sub _, k) -> Z.sign k<0 | _ -> false) terms with
    | Some ((Sub (a, _) as atom), k) ->
        tick (); lower_monus (monus_lowered value atom k a)
    | _ -> value in
  let rec with_hyps value depth =
    let value = lower_div value in
    nonnegative value ||
    (depth>0 && (let key = canon value in
       match Hashtbl.find_opt seen key with
       | Some d when d>=depth -> false
       | _ ->
         Hashtbl.replace seen key depth;
         tick ();
         (* If b >= a+1 then 2^b-2*2^a >= 0; otherwise b >= a
            gives 2^b-2^a >= 0. Subtract a proved nonnegative form,
            just like an authored hypothesis, with no larger search depth. *)
         (powers && List.exists (function
           | (Pow(Lit 2,a) as lower),negative when Z.sign negative<0 ->
               List.exists (function
                 | (Pow(Lit 2,b) as upper),positive when Z.sign positive>0 ->
                     let factor = if exponent_le (Add(a,Lit 1)) b then 2
                       else if exponent_le a b then 1 else 0 in
                     factor>0 && with_hyps
                       (minus value (scale positive
                         (Z.zero,[upper,Z.one;lower,Z.of_int(-factor)]))) (depth-1)
                 | _ -> false) (snd value)
           | _ -> false) (snd value)) ||
         let candidates atom = List.filter (fun (_,hterms) ->
           match List.assoc_opt atom hterms with Some k -> Z.sign k<0 | None -> false)
           (Lazy.force forms) in
         let options = List.filter_map (fun (atom,k) ->
           if Z.sign k<0 then (match candidates atom with [] -> None | cs -> Some (atom,k,cs)) else None)
           (snd value) in
         match List.sort (fun (_,_,a) (_,_,b) -> compare (List.length a) (List.length b)) options with
         | [] ->
             (* [wide]: nothing to cancel (only a negative constant, or atoms a hypothesis bounds from
                below): subtract a hypothesis that removes a positive atom of the goal, as in
                `q >= 96` from `a <= q + b`, whose rest the next steps bound *)
             wide &&
             List.exists (fun (atom,k) ->
               Z.sign k>0 &&
               List.exists (fun (h:linear) ->
                 (match List.assoc_opt atom (snd h) with Some hk -> Z.sign hk>0 | None -> false)
                 && with_hyps (minus value h) (depth-1)) (Lazy.force forms)) (snd value)
         | (atom,k,cs) :: _ ->
             (* a hypothesis cancelling the atom d times over is used as many times as its
                negative coefficient k needs at once (ceil (-k / d)), else once: a chain as
                long as the coefficient would exceed the search depth *)
             List.exists (fun h ->
               let d = Z.neg (List.assoc atom (snd h)) in
               let m = Z.cdiv (Z.neg k) d in
               (Z.gt m Z.one && with_hyps (minus value (scale m h)) (depth-1))
               || with_hyps (minus value h) (depth-1)) cs)) in
  let search goal =
    let rec deepen goal d = d<=10 && (Hashtbl.reset seen; with_hyps goal d || deepen goal (d+1)) in
    (* One exact hypothesis may cancel a large bounded sum immediately. This is
       the existing depth-one subtraction rule with only its constant/sign test. *)
    if List.exists (fun h -> tick (); nonnegative_coefficients (minus goal h)) (Lazy.force forms)
    then true else
      let bounded = lower_monus goal in
      (* Extra valid facts can exhaust the bounded walk before its useful
         chain. An independently rechecked certificate avoids that ordering
         dependence. Only opted-in call-site inference uses this additional
         bounded search; ordinary footprint queries keep their previous path. *)
      (certificates && (linear_certificate (Lazy.force forms) (lower_div goal) ||
        (bounded <> goal && linear_certificate (Lazy.force forms) (lower_div bounded)))) ||
      (bounded <> goal && deepen bounded 0) || deepen goal 0 in
  try
    let goal = minus (linear right) (linear left) in
    if hyps=[] then nonnegative goal else search goal
  with Exit | Refused _ -> false

(* -- Path-sensitive conditionals -------------------------------------------------------
   `IfLt (a, b, x, y)` is `if a < b then x else y`.  A goal or hypothesis that mentions one is
   proved by cases on its condition, each case adding the branch condition as a fact: on the
   then-branch `a + 1 <= b`, on the else-branch `b <= a`, with the conditional replaced by the
   branch's value everywhere (goal and hypotheses).  Both branches must prove the goal, so a
   fact holds exactly where it holds on every path.  Nothing is assumed beyond the stated
   hypotheses; the number of nested splits is bounded and a deeper goal is not proved. *)
type branch = { node : idx; then_ : idx * (idx * idx) list; else_ : idx * (idx * idx) list
              ; positive : (idx * idx) option   (* [Some (b, a)]: the else case needs b <= a to fail *)
              ; settled : bool }   (* settled: the replacement is already proved under the current facts *)

let is_bracket = function
  | Sub (Lit 1, Sub (Lit 1, d)) -> (match d with Lit _ -> false | _ -> true)
  | _ -> false

(* A conditional node: `IfLt`, or the Iverson bracket `1 - (1 - d)` (1 iff d >= 1, else 0) that the
   index language writes for a comparison (`Gexpr.lt_i`). *)
let branch_of ?(hyps=[]) ?(certificates=false) (e : idx) : branch option =
  (* For d > 0, 1 - n/d is zero exactly when d <= n. Split the
     inner predicate even beneath its complement, so every occurrence and
     its complement share one case. A possibly-zero divisor is not admitted. *)
  let quotient = match e with
    | (Sub (Lit 1, Div (n, d)) as node)
    | Sub (Lit 1, (Sub (Lit 1, Div (n, d)) as node)) -> Some (node, n, d)
    | _ -> None in
  match quotient with
  | Some (node, n, d) when le_core (Lit 1) d || le_core ~hyps ~wide:true ~certificates (Lit 1) d ->
      Some { node; then_ = (Lit 0, [d, n]); else_ = (Lit 1, [Add (n, Lit 1), d])
           ; positive = Some (d, n); settled = false }
  | _ -> match e with
  | IfLt (a, b, x, y) -> Some { node = e; then_ = (x, [ Add (a, Lit 1), b ]); else_ = (y, [ b, a ]); positive = None; settled = false }
  | _ when is_bracket e ->
      let d = (match e with Sub (_, Sub (_, d)) -> d | _ -> assert false) in
      Some { node = e; then_ = (Lit 1, [ Lit 1, d ]); else_ = (Lit 0, [ d, Lit 0 ]); positive = None; settled = false }
  | Div (_, Lit _) -> None   (* literal divisors use the existing linear core *)
  | Div (n, d) when le_core ~hyps ~wide:true ~certificates (Lit 1) d ->
      (* These exact intervals prove a raw quotient, including occurrences
         outside a zero predicate. No fact-dependent identity enters Gexpr.fold.
         le_core is bounded and never calls this branch traversal recursively. *)
      let value =
        if le_core ~hyps ~wide:true ~certificates (Add (n, Lit 1)) d then Some (Lit 0)
        else if le_core ~hyps ~wide:true ~certificates d n &&
                le_core ~hyps ~wide:true ~certificates (Add (n, Lit 1)) (Mul (Lit 2, d))
        then Some (Lit 1) else None in
      Option.map (fun value ->
        { node = e; then_ = (value, []); else_ = (value, [])
        ; positive = None; settled = true }) value
  | _ -> None

let find_branch ?(hyps=[]) ?(certificates=false) ?(before_descend=(fun _ -> None)) =
  (* A finder closes over one immutable hypothesis state. Repeated raw
     quotients, including unsuccessful interval proofs, share exact-syntax
     answers across the goal and its hypotheses. A new branch gets a new finder. *)
  let quotients = FoldMemo.create 16 in
  let rec find (e : idx) : branch option =
    let direct = match e with
      | Div _ -> (match FoldMemo.find_opt quotients e with
          | Some answer -> answer
          | None -> let answer=branch_of ~hyps ~certificates e in
              FoldMemo.replace quotients e answer; answer)
      | _ -> branch_of ~hyps ~certificates e in
    match direct with
    | Some b -> Some b
    | None -> match before_descend e with
      | Some b -> Some b
      | None -> match e with
      | Lit _ | Var _ | RecBand _ | Sum _ | IfLt _ -> None
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
          (match find a with Some r -> Some r | None -> find b)
      | Arr (_, x) | TableMax (_, x) -> find x in
  find

(* A monus `Sub (a, b)` is a - b when b <= a and 0 otherwise. Prefer an outer
   occurrence whose b <= a is already proved; otherwise keep the innermost,
   leftmost order. The same two cases introduce q + b = a or the value zero. *)
let monus_counter = ref 0
let rec find_monus ?(hyps=[]) ?(certificates=false) ?(proved_only=false) ?(descend=true) (e : idx) : branch option =
  let outer = match e with
    | Sub (a, b) when not (is_bracket e) && (match a, b with Lit _, Lit _ -> false | _ -> true) -> Some (a, b)
    | _ -> None in
  let proved = match outer with
    | Some (a, b) -> le_core ~hyps ~wide:true ~certificates b a
    | None -> false in
  let inner = if proved || not descend then None else match e with
    | Lit _ | Var _ | RecBand _ | Sum _ | IfLt _ -> None
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
        (match find_monus ~hyps ~certificates ~proved_only a with Some r -> Some r | None -> find_monus ~hyps ~certificates ~proved_only b)
    | Arr (_, x) | TableMax (_, x) -> find_monus ~hyps ~certificates ~proved_only x in
  match inner, outer with
  | Some r, _ -> Some r
  | None, Some (a, b) when not proved_only || proved ->
      incr monus_counter;
      let q = Var (Printf.sprintf "rv_mq%d" !monus_counter) in
      Some { node = e
           ; then_ = (q, [ a, Add (q, b); Add (q, b), a ])
           ; else_ = (Lit 0, [ Add (a, Lit 1), b ]); positive = Some (b, a); settled = false }
  | None, _ -> None

let rec replace_node (target : idx) (by : idx) (e : idx) : idx =
  if e == target then by else
  match e with
  | IfLt _ | Sub _ | Div _ when e = target -> by
  | Lit _ | Var _ | RecBand _ | Sum _ -> e
  | Add (a, b) -> Add (replace_node target by a, replace_node target by b)
  | Sub (a, b) -> Sub (replace_node target by a, replace_node target by b)
  | Mul (a, b) -> Mul (replace_node target by a, replace_node target by b)
  | Pow (a, b) -> Pow (replace_node target by a, replace_node target by b)
  | Div (a, b) -> Div (replace_node target by a, replace_node target by b)
  | Mod (a, b) -> Mod (replace_node target by a, replace_node target by b)
  | Arr (n, x) -> Arr (n, replace_node target by x)
  | TableMax (n, x) -> TableMax (n, replace_node target by x)
  | IfLt (a, b, x, y) ->
      IfLt (replace_node target by a, replace_node target by b,
            replace_node target by x, replace_node target by y)

let split_limit = 8

(* A goal le_core cannot prove is split on its first conditional (then on those of the hypotheses),
   at most [split_limit] deep and [case_budget] cases in all. *)
let case_budget = 128

(** [monus]: also case every monus of the goal (b <= a, or a < b), for callers that decide a
    bound under facts (family membership). [finite] additionally permits early proved-monus
    selection, existing exact linear certificates and a small exhaustive scalar check; call-site bound inference opts in,
    ordinary footprint search retains its original order. *)
let rec le ?(hyps=[]) ?(monus=false) ?(finite=false) left right =
  if (try le_core ~hyps ~wide:monus ~certificates:finite left right with Refused _ -> false) then true else
  let cases = ref case_budget in
  let selector_syntax=FoldMemo.create 32 in
  let rec has_selector e = match FoldMemo.find_opt selector_syntax e with
    | Some answer -> answer
    | None ->
        let answer=match e with
          | IfLt _ | Sub(Lit 1,Div _) -> true
          | Div(_,denom) when (match denom with Lit _ -> false | _ -> true) -> true
          | _ when is_bracket e -> true
          | Add(a,b) | Sub(a,b) | Mul(a,b) | Pow(a,b) | Div(a,b) | Mod(a,b) ->
              has_selector a || has_selector b
          | Arr(_,a) | TableMax(_,a) -> has_selector a
          | Lit _ | Var _ | RecBand _ | Sum _ -> false in
        FoldMemo.replace selector_syntax e answer; answer in
  let rec go depth hyps left right =
    (* A selected branch may already be linear enough. Prove it before
       splitting unrelated inner monus terms and consuming the case budget. *)
    if depth > 0 && (try le_core ~hyps ~wide:monus ~certificates:finite left right with Refused _ -> false)
    then (decr cases; !cases >= 0) else
    (* Keep outer selector cases first. Promote only a proved Sub containing
       another selector: plain subtraction already has the original fallback
       order and must not incur a wide side query at every visited node. Cached
       syntax supplies applicability only, never a fact or a proof query. *)
    let promotions=FoldMemo.create 16 in
    let before_descend e = if not (monus && finite) then None else match e with
      | Sub(a,b) -> (match FoldMemo.find_opt promotions e with
          | Some answer -> answer
          | None ->
              let answer = if has_selector a || has_selector b
                then find_monus ~hyps ~certificates:finite ~proved_only:true ~descend:false e else None in
              FoldMemo.replace promotions e answer; answer)
      | _ -> None in
    let find = find_branch ~hyps ~certificates:finite ~before_descend in
    let found = match find left with
      | Some n -> Some n
      | None -> match find right with
        | Some n -> Some n
        | None -> match List.find_map (fun (a, b) ->
            match find a with Some n -> Some n | None -> find b) hyps with
          | Some n -> Some n
          | None when monus ->
              (match find_monus ~hyps ~certificates:finite left with Some n -> Some n | None -> find_monus ~hyps ~certificates:finite right)
          | None -> None in
    match found with
    | None -> decr cases; !cases >= 0 && (try le_core ~hyps ~wide:monus ~certificates:finite left right with Refused _ -> false)
    | Some br ->
        depth < split_limit &&
        (let case (value, facts) =
           let sub e =
             let e = replace_node br.node value e in
             try fold e with Refused _ -> e in
           go (depth + 1) (facts @ List.map (fun (p, q) -> sub p, sub q) hyps) (sub left) (sub right) in
         (* a monus whose subtrahend is provably at most its minuend is the difference: the other
            case (the monus 0, a < b) is infeasible and needs no proof *)
         let always = match br.positive with
           | Some (b, a) -> (try le_core ~hyps ~wide:monus ~certificates:finite b a with Refused _ -> false)
           | None -> false in
         (* The complementary strict bound can rule out the first arm too.
            In particular a proved-zero quotient must not force a proof of
            an arbitrary address under the impossible positive-quotient arm.
            Reuse the current facts and core; ordinary search keeps its order. *)
         let never = finite && not always && (match br.positive with
           | Some (b, a) ->
               (try le_core ~hyps ~wide:monus ~certificates:finite
                  (Add(a,Lit 1)) b with Refused _ -> false) ||
               (* a monus inside the arm's condition (`mx + (my - 1)` under `1 <= my`) is
                  decided only by casing it: one full search, without enumeration, so this
                  check is not re-entered *)
               (monus && le ~hyps ~monus:true (Add(a,Lit 1)) b)
           | None -> false) in
         if never then case br.else_
         else case br.then_ && (br.settled || always || case br.else_)) in
  go 0 hyps left right ||
  (* A small explicitly bounded scalar may be checked exhaustively without
     specializing the source. Try only one occurring variable; each value
     consumes the same remaining case budget and one level of split depth.
     Bounds come from this hypothesis context, and substitution respects Sum
     binders through the existing index substitution. No bound is guessed. *)
  (try finite && !cases > 0 &&
   (* An upper bound is `v <= hi`, or a loop's trip fact `v + c <= hi` (`v <= hi - c`). *)
   let upper = function
     | Var name, Lit hi -> Some (name, hi)
     | (Add (Var name, Lit c) | Add (Lit c, Var name)), Lit hi when c >= 0 -> Some (name, hi - c)
     | _ -> None in
   let intervals = List.filter_map (fun bound -> match upper bound with
     | Some (name, hi) when hi >= 0 && (mentions name left || mentions name right) ->
         let lows = List.filter_map (function
           | Lit lo, Var other when other=name && lo>=0 -> Some lo
           | _ -> None) hyps in
         (match lows with
          | [] -> None
          | lo::rest ->
              let lo=List.fold_left max lo rest in
              if lo<=hi && hi-lo<split_limit then Some(name,lo,hi) else None)
     | _ -> None) hyps
     |> List.sort_uniq (fun (a,l,h) (b,m,n) ->
       let width=compare (h-l) (n-m) in if width<>0 then width else compare (a,l,h) (b,m,n)) in
   match intervals with
   | [] -> false
   | (name,lo,hi)::_ ->
       (* The lower bound is a member of [hyps] (their maximum is one of them) and the
          upper bound is one or the exact natural consequence `v <= hi - c` of one, so no
          additional proof search is needed. *)
       List.for_all (fun value ->
         let sub e = let e=subst_idx [name,Lit value] e in
           try fold e with Refused _ -> e in
         go 1 (List.map(fun(a,b)->sub a,sub b)hyps) (sub left) (sub right))
         (List.init (hi-lo+1) (fun i -> lo+i))
   with Refused _ -> false)
