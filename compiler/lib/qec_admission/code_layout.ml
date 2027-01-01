(* Fixed logical-wire assignments are compilation inputs, not new PPM operations.

   A layout line is `FAMILY CODE d=D wires=[LO,HI)`.  Each endpoint is an integer
   or an expression over the program's declared parameters in the system resource grammar
   (`Resource_expr`: + - * / % ^ and parentheses), e.g. `Cold Yoked d=12 wires=[expBase, top)`
   (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P2).  An all-integer layout is handled exactly
   as if every endpoint had to be an integer.

   Two attributes may follow the range (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, "Lanes"):
   `per=N`, the family's wires a block (the code's k unless given), on logical qubits 0 .. N - 1;
   and `lane=L slot=S`, the family shares the blocks of the lane L with the other families of L,
   its wires on logical qubits S .. S + N - 1 of each.  Wire LO + j·N + r of such a family is
   logical qubit S + r of block j of L.  A block's logical qubits that no family of its lane (or
   no wire of a family with fewer wires than k) holds are its holes (`holes`). *)
open Gexpr

type family = {
  name : string;
  code : Code.block;
  lo : idx;
  hi : idx;
  per : int; (* wires a block: the code's k unless `per=N` *)
  lane : (string * int) option (* `lane=L slot=S`: the blocks of L, from qubit S *);
}

type t = family list

exception Invalid of string

let bad fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt
let literal_of e = match fold e with Lit n -> Some n | _ -> None

let literal_range f =
  match (literal_of f.lo, literal_of f.hi) with Some a, Some b -> Some (a, b) | _ -> None

let is_literal fs = List.for_all (fun f -> literal_range f <> None) fs

(** The `.qec` family whose blocks hold [f]'s wires: its lane, else [f] itself. *)
let block_name f = match f.lane with Some (l, _) -> l | None -> f.name

(** [f]'s first logical qubit in a block. *)
let slot f = match f.lane with Some (_, s) -> s | None -> 0

(** Blocks of family [f]: ⌈(HI − LO) / N⌉ for its N wires a block, written `(HI − LO + N − 1) / N` when
    symbolic. *)
let blocks f =
  match literal_range f with
  | Some (lo, hi) -> Lit (checked_add (hi - lo) (f.per - 1) / f.per)
  | None -> fold (Div (Add (Sub (f.hi, f.lo), Lit (f.per - 1)), Lit f.per))

(** The `.qec` families of a layout, in the order their first wires appear: a family alone, or a lane with the
    most blocks any of its families needs. *)
type block_family = { bname : string; bcode : Code.block; bblocks : idx }

let block_families fs =
  List.fold_left
    (fun acc f ->
      let b = block_name f in
      if not (List.exists (fun x -> x.bname = b) acc) then
        acc @ [ { bname = b; bcode = f.code; bblocks = blocks f } ]
      else
        List.map
          (fun x ->
            if x.bname <> b then x
            else
              let m =
                match (fold x.bblocks, fold (blocks f)) with
                | Lit a, Lit c -> Lit (max a c)
                | a, c -> if a = c then a else fold (IfLt (a, c, c, a))
              in
              { x with bblocks = m })
          acc)
    [] fs

let formals fs = List.map (fun b -> Qec_ast.FFam (b.bcode.name, b.bblocks, b.bname)) (block_families fs)
let block_count fs = List.fold_left (fun n b -> fold (Add (n, b.bblocks))) (Lit 0) (block_families fs)

(** The first `.qec` family, the program's data family. *)
let data_family fs = (List.hd (block_families fs)).bname

(** The logical qubits of a block of [name] that hold no wire, ascending. *)
let holes fs name =
  let members = List.filter (fun f -> block_name f = name) fs in
  match members with
  | [] -> []
  | f :: _ ->
      let used q = List.exists (fun g -> q >= slot g && q < slot g + g.per) members in
      List.filter (fun q -> not (used q)) (List.init f.code.Code.k Fun.id)

let codes fs = List.sort_uniq (fun a b -> compare a.Code.name b.Code.name) (List.map (fun f -> f.code) fs)

(* Obligations a symbolic layout leaves to the program's `requires`.
   A fact `Nat_inequality` cannot prove from the naturals alone (a family is nonempty, a
   QEC block index is below its family's symbolic count) is not refused: it is recorded
   here and reported with the compiler's other layout obligations. *)
let obligations : string list ref = ref []

let oblige fmt =
  Printf.ksprintf (fun s -> if not (List.mem s !obligations) then obligations := !obligations @ [ s ]) fmt

(* The unproved obligations above as executable `requires` conjuncts, with their home: [None]
   the program (a fact over its parameters), [Some g] gadget g.  `Qec_families.carry_obligations`
   writes them into the `.qec`.  A conjunct is kept in its printed-and-reparsed form, so the
   `.qec` reprints it byte for byte; one the `requires` reader cannot read back is listed in
   [unreadable] instead (it stays a printed obligation only). *)
let carried : (string option * Requires.clause) list ref = ref []
let unreadable : string list ref = ref []

let carry (home : string option) (c : Requires.clause) =
  let text = Requires.clause_text c in
  match Requires.parse text with
  | [ c ] -> if not (List.mem (home, c) !carried) then carried := !carried @ [ (home, c) ]
  | _ -> if not (List.mem text !unreadable) then unreadable := !unreadable @ [ text ]

let reset_obligations () =
  obligations := [];
  carried := [];
  unreadable := []

(* Facts the family decision may use: the `requires` conjuncts.
   A symbolic wire's family can follow only from what the program states (`expBase + m <=
   dlogBase`, ...).  The layout analysis therefore reads the unconditional single-comparison
   conjuncts of the relevant `requires` as hypotheses `a <= b` of `Nat_inequality.le`:
     - the program body is decided under the program's own `requires`;
     - a gadget's wires, under that gadget's own `requires` (its spec's precondition, as
       `--requires` carries it into the `.qec`);
     - a call's footprint, under the caller's facts and the callee's `requires` with the
       actuals substituted for the formals (a call is admitted only where the callee's
       precondition holds).
   Soundness.  A family chosen with a fact is valid exactly where that fact holds.  The fact
   is a conjunct of a `requires` that is already part of the program (or of the gadget it
   belongs to), so no new conjunct is introduced, and the verified side (L4 `famsB`) re-checks
   family membership at each parameter point: the compiler's choice stays untrusted.  A
   conjunct that is quantified, conditional, a disjunction or a `<>` is not read (a weaker
   fact is always sound).  Nothing here is specific to a program. *)
let requires_source : (string option -> Requires.t) ref = ref (fun _ -> [])

(** `a <= b` pairs of a precondition: `x < y` is `x + 1 <= y`, `x = y` both ways. *)
let facts_of_requires (r : Requires.t) : (idx * idx) list =
  List.concat_map
    (fun (c : Requires.clause) ->
      match c with
      | { Requires.qvars = []; premise = []; disj = [ a ] } -> (
          match a.Requires.rel with
          | Requires.Lt -> [ (Add (a.Requires.lhs, Lit 1), a.Requires.rhs) ]
          | Requires.Le -> [ (a.Requires.lhs, a.Requires.rhs) ]
          | Requires.Eq -> [ (a.Requires.lhs, a.Requires.rhs); (a.Requires.rhs, a.Requires.lhs) ]
          | Requires.Ne -> [])
      | _ -> [])
    r

let facts : (idx * idx) list ref = ref []

let with_facts (fs : (idx * idx) list) f =
  let saved = !facts in
  facts := fs @ saved;
  Fun.protect ~finally:(fun () -> facts := saved) f

(* The facts of a unit: [None] the program, [Some g] gadget g. *)

(** Gadgets the clone pass (`Clone_by_family`) made: (clone, source). A clone has its source's `requires`. *)
let clone_origin : (string * string) list ref = ref []

let origin_of (g : string) = Option.value ~default:g (List.assoc_opt g !clone_origin)

(* Copies made by a QPPM pass that runs before `Clone_by_family` (`Split_residues`): (copy, source). They
    are in [clone_origin] too; `Clone_by_family` keeps them when it starts afresh. *)
let pre_clone_origin : (string * string) list ref = ref []
let origin_of_pre (g : string) = Option.value ~default:g (List.assoc_opt g !pre_clone_origin)

(* Copies made for given values of some formals (`Shape_copies`): (copy, [(formal, value)]).  The copy is
    called only with those values, so its `requires` carries them (`Qec_requires`). *)
let clone_values : (string * (string * int) list) list ref = ref []

(** Facts of a gadget's formals that hold at every reachable call site (`Site_facts`). *)
let site_facts : (string -> (idx * idx) list) ref = ref (fun _ -> [])

(** The unit's own `requires` facts only: what the `.qec` carries. *)
let facts_of_unit_requires (u : string option) = facts_of_requires (!requires_source (Option.map origin_of u))

let facts_of_unit (u : string option) =
  facts_of_requires (!requires_source (Option.map origin_of u))
  @ match u with Some g -> !site_facts g | None -> []

(** A call of [callee] with [formals := actuals]: the callee's precondition at the call. *)
let callee_facts ~callee ~formals ~actuals =
  if List.length formals <> List.length actuals then []
  else
    let env = List.combine formals actuals in
    facts_of_requires (Requires.subst env (!requires_source (Some (origin_of callee))))

(* Interval reasoning is universal over loop binders, never based on a witness. *)
let rec interval binders expression =
  let expression = fold expression in
  let pair a b f =
    match (interval binders a, interval binders b) with
    | Some (a, b), Some (c, d) -> Some (f a b c d)
    | _ -> None
  in
  match expression with
  | Lit n when n >= 0 -> Some (n, n)
  | Var v -> (
      match List.assoc_opt v binders with
      | Some (lo, hi) -> (
          match (interval (List.remove_assoc v binders) lo, interval (List.remove_assoc v binders) hi) with
          | Some (a, _), Some (_, d) when d > a -> Some (a, d - 1)
          | _ -> None)
      | None -> None)
  | Add (a, b) -> pair a b (fun a b c d -> (checked_add a c, checked_add b d))
  | Sub (a, b) -> pair a b (fun a b c d -> (max 0 (a - d), max 0 (b - c)))
  | Mul (a, b) -> pair a b (fun a b c d -> (checked_mul a c, checked_mul b d))
  | Div (a, Lit d) when d > 0 -> Option.map (fun (a, b) -> (a / d, b / d)) (interval binders a)
  | Mod (_, Lit d) when d > 0 -> Some (0, d - 1)
  | _ -> None

(* A large source contract can exhaust the bounded natural-index search on
   unrelated conditional or nonlinear hypotheses. Try its affine geometry
   alone first, then the complete context. Dropping hypotheses cannot invent
   a placement; finite call-site queries also reuse unconditional intervals. *)
let prove_le ?(monus = false) ?(finite = false) ?(quotients = false) ~hyps a b =
  let rec affine = function
    | Lit _ | Var _ -> true
    | Add (a, b) -> affine a && affine b
    | Mul (Lit _, a) | Mul (a, Lit _) -> affine a
    | _ -> false
  in
  let geometry = List.filter (fun (a, b) -> affine a && affine b) hyps in
  (* Call-site inference can reuse literal interval bounds on subexpressions,
     including a complete sum of extracted bits. Keep the original expression
     in the goal so correlated selector arms still share their conditions.
     No binder bounds are invented; this interval query is unconditional,
     except that, with [quotients] (a wire's family and block index, not the
     site-fact candidates, whose many trip facts would make every proof slow),
     an expression holding a quotient or remainder (which the
     linear search cannot bound through) is bounded from the literal bounds the
     hypotheses give its variables (`38 <= j`, `j + 1 <= 133`: 5*j/2 in
     [95, 330], 603 - (5*j/2 + 1) in [272, 507]), sound under them. *)
  let bounded =
    if not finite then []
    else
      let ranges =
        lazy
          (let upper =
             List.filter_map
               (function
                 | Var v, Lit h -> Some (v, h + 1)
                 | Add (Var v, Lit k), Lit h when h >= k -> Some (v, h - k + 1)
                 | _ -> None)
               hyps
           in
           List.filter_map
             (fun (v, hi) ->
               let hi = List.fold_left (fun m (w, h) -> if w = v then min m h else m) hi upper in
               let lo =
                 List.fold_left
                   (fun m fact -> match fact with Lit k, Var w when w = v -> max m k | _ -> m)
                   0 hyps
               in
               if lo < hi then Some (v, (Lit lo, Lit hi)) else None)
             (List.sort_uniq compare upper))
      in
      let rec quotient = function
        | Div (_, Lit _) | Mod (_, Lit _) -> true
        | Add (a, b) | Sub (a, b) | Mul (a, b) -> quotient a || quotient b
        | _ -> false
      in
      let seen = IndexNodes.create 32 and bounds = ref [] in
      let rec visit e =
        if not (IndexNodes.mem seen e) then begin
          IndexNodes.add seen e ();
          let add (lo, hi) = bounds := (e, Lit hi) :: (if lo > 0 then (Lit lo, e) :: !bounds else !bounds) in
          match e with
          | Lit _ | Var _ -> ()
          | _ -> (
              match try interval [] e with Refused _ -> None with
              | Some range -> add range
              | None ->
                  (if quotients && quotient e && Lazy.force ranges <> [] then
                     match try interval (Lazy.force ranges) e with Refused _ -> None with
                     | Some range -> add range
                     | None -> ());
                  List.iter visit (children e))
        end
      in
      visit a;
      visit b;
      List.rev !bounds
  in
  (geometry <> hyps && Nat_inequality.le ~hyps:(bounded @ geometry) ~monus a b)
  || Nat_inequality.le ~hyps:(bounded @ hyps) ~monus a b

let le_facts a b = prove_le ~hyps:!facts a b

(** [le_facts] with every monus of the goal cased (b <= a, or a < b), for a bound that subtracts. *)
let le_facts_monus a b = prove_le ~hyps:!facts ~monus:true a b

(** Normal-form equality: syntactic after `norm`, else both inequalities. *)
let same a b =
  let a = fold a and b = fold b in
  a = b || equal_shared (norm a) (norm b) || (Nat_inequality.le a b && Nat_inequality.le b a)

let rec free_vars acc = function
  | Lit _ -> acc
  | Var v -> if List.mem v acc then acc else acc @ [ v ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      free_vars (free_vars acc a) b
  | Arr (_, e) | TableMax (_, e) -> free_vars acc e
  | Sum (w, n, b) -> free_vars acc n @ List.filter (fun v -> v <> w && not (List.mem v acc)) (free_vars [] b)
  | IfLt _ | RecBand _ -> acc

(** The `requires` source of a program: [specs] are the `spec NAME` preconditions by name ("program" for the
    body), [params] the program's declared parameters, [formals_of g] gadget g's source formals. A gadget's
    facts are its own `requires` and those conjuncts of the program's `requires` whose free names are all
    program parameters: no gadget formal (a formal that shadows a parameter's name counts as a formal) and no
    local. Soundness. Such a conjunct is an invariant of the globals under the program's `requires`, which
    every gadget runs under; a conjunct that mentions a formal or a local is a fact about one call's values
    and is not exported. The facts only steer the compiler's untrusted choice of family: Lean L4 (`famsB`)
    re-checks membership at each parameter point, where the program's `requires` is a hypothesis. [bind] fixes
    `--specialize` scalars. *)
let requires_hook ?(gadget_bind = fun (_ : string) -> ([] : (string * idx) list)) ~(params : string list)
    ~(formals_of : string -> string list) ~(bind : (string * idx) list) (specs : (string * Requires.t) list) :
    string option -> Requires.t =
  let spec name = Option.value ~default:[] (List.assoc_opt name specs) in
  let atom_vars (a : Requires.atom) = free_vars (free_vars [] a.Requires.lhs) a.Requires.rhs in
  let clause_vars (c : Requires.clause) =
    List.concat_map (fun (_, b) -> free_vars [] b) c.Requires.qvars
    @ List.concat_map atom_vars c.Requires.premise
    @ List.concat_map atom_vars c.Requires.disj
  in
  (* Binding the scalars folds each conjunct's constants, and a conjunct over a huge literal (a
     2048-bit modulus, a power of it) leaves the native integers: `Gexpr` refuses it by name
     (`natural index multiplication overflow`).  Such a conjunct is dropped, one at a time: a
     weaker precondition is always sound, and one conjunct's overflow must not cost the others. *)
  let subst_each env (r : Requires.t) : Requires.t =
    List.concat_map (fun c -> try Requires.subst env [ c ] with Refused _ -> []) r
  in
  fun unit ->
    let name, own = match unit with None -> ("program", []) | Some g -> (g, formals_of g) in
    (* a formal the specializer fixed to a constant in the gadget (every in-file call site passes
       it) is that constant in the gadget's own `requires` too *)
    let fixed = match unit with None -> [] | Some g -> gadget_bind g in
    let own = List.filter (fun v -> not (List.mem_assoc v fixed)) own in
    let env =
      fixed @ List.filter (fun (n, _) -> (not (List.mem n own)) && not (List.mem_assoc n fixed)) bind
    in
    let mine = subst_each env (spec name) in
    match unit with
    | None -> mine
    | Some _ ->
        let globals =
          List.filter
            (fun (c : Requires.clause) ->
              c.Requires.qvars = []
              && List.for_all (fun v -> List.mem v params && not (List.mem v own)) (clause_vars c))
            (subst_each bind (spec "program"))
        in
        mine @ globals

let valid_name s =
  s <> ""
  && (not (s.[0] >= '0' && s.[0] <= '9'))
  && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) s

let validate fs =
  if fs = [] then bad "layout: at least one family is required";
  ignore
    (List.fold_left
       (fun finish f ->
         if (not (valid_name f.name)) || f.name = "LogicalAncilla" || Qppm_parse.starts_with "rv_" f.name then
           bad "layout: invalid or reserved family `%s`" f.name;
         (match (literal_of finish, literal_range f) with
         | Some finish, Some (lo, hi) ->
             if lo <> finish || hi <= lo then
               bad "layout: ranges must be contiguous, ordered and disjoint (expected wire %d)" finish
         | _ ->
             (* Contiguity by normal-form equality: LO₀ = 0 and HIᵢ = LOᵢ₊₁. *)
             if not (same f.lo finish) then
               bad
                 "layout: ranges must be contiguous, ordered and disjoint (family %s starts at %s, expected \
                  %s)"
                 f.name
                 (pp (fold f.lo))
                 (pp (fold finish));
             if Nat_inequality.le f.hi f.lo then
               bad "layout: family %s has an empty wire range [%s, %s)" f.name
                 (pp (fold f.lo))
                 (pp (fold f.hi));
             if not (Nat_inequality.le (Add (f.lo, Lit 1)) f.hi) then begin
               oblige "layout: family %s is nonempty: %s < %s" f.name (pp (fold f.lo)) (pp (fold f.hi));
               (* a fact of the parameter point: with HI < LO the next family would overlap this one *)
               carry None
                 {
                   Requires.qvars = [];
                   premise = [];
                   disj = [ { Requires.rel = Requires.Lt; lhs = fold f.lo; rhs = fold f.hi } ];
                 }
             end);
         if f.code.d <= 0 || f.code.k <= 0 || f.code.name = "operand_codes" then
           bad "layout: invalid or reserved code";
         let wf = Code.check_wf f.code in
         if not wf.wf_ok then bad "layout: invalid code %s: %s" f.code.name (String.concat "; " wf.wf_notes);
         if f.per < 1 || slot f < 0 || slot f + f.per > f.code.k then
           bad "layout: family %s holds %d wires a block from qubit %d, beyond the %d logical qubits of %s"
             f.name f.per (slot f) f.code.k f.code.name;
         f.hi)
       (Lit 0) fs);
  if List.length fs <> List.length (List.sort_uniq compare (List.map (fun f -> f.name) fs)) then
    bad "layout: duplicate family name";
  (* a lane: a name of its own, one code, its families' qubits apart *)
  List.iter
    (fun f ->
      match f.lane with
      | None -> ()
      | Some (l, _) ->
          if
            List.exists (fun g -> g.name = l) fs
            || (not (valid_name l))
            || l = "LogicalAncilla" || Qppm_parse.starts_with "rv_" l
          then bad "layout: lane `%s` of family %s is a family's name or reserved" l f.name;
          List.iter
            (fun g ->
              match g.lane with
              | Some (l', _) when l' = l && g.name <> f.name ->
                  if g.code <> f.code then bad "layout: lane %s holds families of two codes" l;
                  if slot f < slot g + g.per && slot g < slot f + f.per then
                    bad "layout: families %s and %s of lane %s share logical qubits" f.name g.name l
              | _ -> ())
            fs)
    fs;
  List.iter
    (fun f ->
      List.iter
        (fun other ->
          if f.code.name = other.code.name && f.code <> other.code then
            bad "layout: inconsistent code %s" f.code.name)
        fs)
    fs

(* The two endpoints of `[LO,HI)`, split at the one comma outside parentheses. *)
let split_endpoints span =
  let depth = ref 0 and cut = ref [] in
  String.iteri
    (fun i c ->
      match c with '(' -> incr depth | ')' -> decr depth | ',' when !depth = 0 -> cut := i :: !cut | _ -> ())
    span;
  match !cut with
  | [ i ] -> Some (String.sub span 0 i, String.sub span (i + 1) (String.length span - i - 1))
  | _ -> None

let endpoint text =
  let text = String.trim text in
  match int_of_string_opt text with
  | Some n -> Lit n
  | None -> (
      try fold (Resource_expr.parse text)
      with _ ->
        bad "layout: invalid wire endpoint `%s`; expected an integer or an expression over program parameters"
          text)

(* A layout line may end with the attribute `stream-to=T` (`Stream_z`, `--opt stream-z`): the
   family is cold storage and T is a family, or `FAM[LO, HI)` a range of one family's wires, the
   scratch range of its streamed reads.  Compilation ignores it; only the streaming pass reads it. *)
let stream_attribute = "stream-to="

let split_attribute words =
  (* words before the first `stream-to=`, then one target per attribute: the words from its
     `stream-to=` up to the next one, joined *)
  let rec targets cur acc = function
    | [] -> List.rev (match cur with None -> acc | Some c -> String.concat " " (List.rev c) :: acc)
    | w :: rest when Qppm_parse.starts_with stream_attribute w ->
        let acc = match cur with None -> acc | Some c -> String.concat " " (List.rev c) :: acc in
        targets (Some [ Qppm_parse.drop (String.length stream_attribute) w ]) acc rest
    | w :: rest -> (
        match cur with Some c -> targets (Some (w :: c)) acc rest | None -> targets None acc rest)
  in
  let rec before acc = function
    | w :: _ as l when Qppm_parse.starts_with stream_attribute w -> (List.rev acc, targets None [] l)
    | w :: rest -> before (w :: acc) rest
    | [] -> (List.rev acc, [])
  in
  before [] words

(* The words `per=N`, `lane=L` and `slot=S` of a layout line, apart from the others. *)
let lane_attributes words =
  let take prefix =
    List.find_map
      (fun w ->
        if Qppm_parse.starts_with prefix w then Some (Qppm_parse.drop (String.length prefix) w) else None)
      words
  in
  let rest =
    List.filter
      (fun w -> not (List.exists (fun p -> Qppm_parse.starts_with p w) [ "per="; "lane="; "slot=" ]))
      words
  in
  let int what s =
    match int_of_string_opt s with Some n -> n | None -> bad "layout: invalid %s=%s" what s
  in
  let per = Option.map (int "per") (take "per=") in
  let lane =
    match (take "lane=", take "slot=") with
    | Some l, Some sl -> Some (l, int "slot" sl)
    | Some l, None -> Some (l, 0)
    | None, Some _ -> bad "layout: slot= without lane="
    | None, None -> None
  in
  (rest, per, lane)

let parse ~declared text =
  let family line =
    let words, per, lane = lane_attributes (fst (split_attribute (Machine_decl.words (String.trim line)))) in
    match words with
    | name :: code :: distance :: (_ :: _ as range) ->
        let range = String.concat " " range in
        let value prefix s =
          if not (Qppm_parse.starts_with prefix s) then bad "layout: expected %s" prefix;
          Qppm_parse.drop (String.length prefix) s
        in
        if (not (valid_name name)) || name = "LogicalAncilla" || Qppm_parse.starts_with "rv_" name then
          bad "layout: invalid or reserved family `%s`" name;
        let d = try int_of_string (value "d=" distance) with Failure _ -> bad "layout: invalid distance" in
        let span = value "wires=[" range in
        if not (Qppm_parse.ends_with ")" span) then bad "layout: expected wires=[lo,hi)";
        let lo, hi =
          match split_endpoints (String.sub span 0 (String.length span - 1)) with
          | Some (a, b) -> (endpoint a, endpoint b)
          | None -> bad "layout: expected two wire endpoints"
        in
        let code = try Code.resolve ~declared code d with Failure s -> bad "layout: %s" s in
        let literal_bad =
          match (lo, hi) with
          | Lit lo, Lit hi -> lo < 0 || hi <= lo
          | Lit lo, _ | _, Lit lo -> lo < 0
          | _ -> false
        in
        if d <= 0 || code.d <> d || code.k <= 0 || literal_bad then bad "layout: invalid code or wire range";
        let wf = Code.check_wf code in
        if not wf.wf_ok then bad "layout: invalid code %s: %s" code.name (String.concat "; " wf.wf_notes);
        { name; code; lo; hi; per = Option.value per ~default:code.k; lane }
    | _ -> bad "layout: expected FAMILY CODE d=D wires=[LO,HI) [per=N] [lane=L slot=S]"
  in
  let fs =
    String.split_on_char '\n' text |> List.map String.trim |> List.filter (( <> ) "") |> List.map family
  in
  validate fs;
  fs

(** Fix declared scalars (`prepare_qec --specialize`) in the endpoints. *)
let specialize bindings fs =
  if bindings = [] then fs
  else
    let env = List.map (fun (n, v) -> (n, Lit v)) bindings in
    List.map (fun f -> { f with lo = fold (subst_idx env f.lo); hi = fold (subst_idx env f.hi) }) fs

(** The last HI equals the program's logical width (normal-form equality), and every endpoint names only
    declared program parameters. *)
let validate_width ?(params = []) fs width =
  List.iter
    (fun f ->
      List.iter
        (fun v ->
          if not (List.mem v params) then
            bad "layout: wire endpoint of family %s mentions `%s`, which is not a declared program parameter"
              f.name v)
        (free_vars (free_vars [] f.lo) f.hi))
    fs;
  let last = (List.hd (List.rev fs)).hi in
  match (width, literal_of last) with
  | Some e, Some n when fold (of_gexpr e) = Lit n -> ()
  | Some e, None when try same (of_gexpr e) last with Refused _ -> false -> ()
  | _ -> bad "layout: program logical width must equal the fixed mapping's complete wire range"

(* Symbolic extremes, binder by binder

   A [term] bounds a wire expression over its enclosing loop binders: every value the
   expression takes while it runs lies in [tlo, thi].  [thi] may name fresh variables
   `rv_fpN`; each comes with an equation (t, h) in [eqs], meaning t + 1 = h.  Eliminating a
   binder v ∈ [lo, hi) bounds v below by lo (`Gexpr.extremes`) and above by a fresh t with
   t + 1 = hi: t is v's largest value, which exists exactly when the loop runs, so the
   bound speaks only of executions, where the empty loop needs no bound. *)
type term = { tlo : idx; thi : idx; eqs : (string * idx) list }

let fresh = ref 0

let fresh_name () =
  incr fresh;
  Printf.sprintf "rv_fp%d" !fresh

let is_fresh v = Qppm_parse.starts_with "rv_fp" v

(** Replace each fresh t by h − 1 (the bound `extremes` gives with no nonempty assumption). *)
let plain term =
  List.fold_left
    (fun e (t, h) -> fold (subst_idx [ (t, fold (Sub (h, Lit 1))) ] e))
    term.thi (List.rev term.eqs)

let eliminate (v, lo, hi) term =
  let tied, free = List.partition (fun (_, h) -> mentions v h) term.eqs in
  let thi =
    List.fold_left
      (fun e (t, h) -> fold (subst_idx [ (t, fold (Sub (h, Lit 1))) ] e))
      term.thi (List.rev tied)
  in
  let tlo =
    if not (mentions v term.tlo) then Some term.tlo
    else Option.map (fun (l, _) -> fold l) (extremes ~v ~lo ~hi term.tlo)
  in
  let upper =
    if not (mentions v thi) then Some (thi, free)
    else
      let t = fresh_name () in
      Option.map (fun (_, h) -> (fold h, free @ [ (t, hi) ])) (extremes ~v ~lo ~hi:(Add (Var t, Lit 1)) thi)
  in
  match (tlo, upper) with Some tlo, Some (thi, eqs) -> Some { tlo; thi; eqs } | _ -> None

(** Binders innermost first, as the compiler keeps them. *)
let eliminate_all binders term =
  try List.fold_left (fun t b -> Option.bind t (eliminate b)) (Some term) binders with Refused _ -> None

let term_of ~binders wire = eliminate_all binders { tlo = fold wire; thi = fold wire; eqs = [] }

(** Prove lhs <= rhs from the equations: t + 1 = h with h a variable n substitutes n := t + 1 everywhere (n ≥
    1 is what the equation says); any other h gives t := h − 1. *)
let discharge ?(extra = []) ?(monus = false) eqs lhs rhs =
  (* the substitution of each equation applies to the facts too: they speak of the same names *)
  let rec go eqs lhs rhs hyps =
    match eqs with
    | [] -> prove_le ~hyps ~monus lhs rhs
    | (t, h) :: rest -> (
        let sub x e = fold (subst_idx [ x ] e) in
        let step s =
          go
            (List.map (fun (t', h') -> (t', sub s h')) rest)
            (sub s lhs) (sub s rhs)
            (List.map (fun (a, b) -> (sub s a, sub s b)) hyps)
        in
        match fold h with
        | Var n when not (is_fresh n) -> step (n, Add (Var t, Lit 1))
        | h -> step (t, fold (Sub (h, Lit 1))))
  in
  try go eqs lhs rhs (extra @ !facts) with Refused _ -> false

(** Does family [f] provably contain every value of [term]? *)
let inside f term = le_facts f.lo term.tlo && discharge term.eqs (Add (term.thi, Lit 1)) f.hi

let family_of fs term = List.find_opt (fun f -> inside f term) fs
let pp_term term = Printf.sprintf "[%s, %s]" (pp term.tlo) (pp (plain term))

(** The operand map of family [f]: wire w ↦ (its blocks, (w − LO) / N, S + (w − LO) mod N), N its wires a
    block and S its slot (k and 0 without attributes). *)
let place f wire =
  let local = fold (Sub (wire, f.lo)) in
  let r = fold (Mod (local, Lit f.per)) in
  (block_name f, fold (Div (local, Lit f.per)), if slot f = 0 then r else fold (Add (Lit (slot f), r)))

(* Path-sensitive family membership.
   `term_of` bounds a wire binder by binder, each binder's extreme taken on its own, so it loses
   the correlation between loop variables (`96 + 6*j + z` with `z < min(6, m - 6*j)` reaches 6*j at
   its largest j and z at its largest trip) and refuses a bound with a conditional.  Here the
   binders stay variables, renamed fresh, and each trip's own range is a fact about them:
   `lo <= v` and `v + 1 <= hi`.  A conditional in a bound or in the wire is split by
   `Nat_inequality.le` into its branches, each branch carrying its condition as a fact.  A family
   contains the wire when `f.lo <= wire` and `wire + 1 <= f.hi` follow from these facts, the
   program's `requires` facts (`facts`) and the naturals.  The facts hold at every trip that runs,
   and an empty loop has no trip to bound, so this is the same statement `inside` makes.
   It is tried only after `term_of` has failed. *)
let pf = ref 0

(* The facts of a trip of binder v' in [lo, hi): `lo <= v'` and `v' + 1 <= hi`, and for a presence
   bound `1 - (1 - e)` (a loop of one trip where e > 0, `of_gpred (PNonzero e)`) also `1 <= e`: a trip
   runs only where the bound is 1. *)
let trip_facts lo v' hi =
  [ (lo, Var v'); (Add (Var v', Lit 1), hi) ]
  @ match hi with Sub (Lit 1, Sub (Lit 1, e)) -> [ (Lit 1, e) ] | _ -> []

(* [e] with each 0/1 guard `1 - x` the hypotheses decide replaced by its value: 0 where they give
   `1 <= x`, 1 where they give `x <= 0` (the GCD step's `if 0 < 3·tr` under `17 <= tr`), so the
   linear search reads the arm the guard selects *)
let decide_guards ~hyps (e : idx) : idx =
  let memo = IndexNodes.create 16 in
  (* `m·x ∸ c` that does not truncate under the hypotheses: (m, x, c) *)
  let exact_multiple a =
    let split =
      match a with Sub (Mul (Lit m, x), Lit c) | Sub (Mul (x, Lit m), Lit c) -> Some (m, x, c) | _ -> None
    in
    match split with
    | Some (m, x, c)
      when m > 0 && c >= 0
           && try prove_le ~hyps ~monus:true (Lit c) (Mul (Lit m, x)) with Refused _ -> false ->
        split
    | _ -> None
  in
  let rec go e =
    match IndexNodes.find_opt memo e with
    | Some r -> r
    | None ->
        let r =
          match e with
          | Sub (Lit 1, x) ->
              let x' = go x in
              if try prove_le ~hyps ~monus:true (Lit 1) x' with Refused _ -> false then Lit 0
              else if try prove_le ~hyps ~monus:true x' (Lit 0) with Refused _ -> false then Lit 1
              else if x' == x then e
              else Sub (Lit 1, x')
          (* (m·x ∸ c) mod k and (k·x ∸ c)/k, k dividing m, where the hypotheses give c <= m·x: the
             step's last slot `3·tr - 1` under `17 <= tr` is 2 mod 3 and has quotient tr - 1 *)
          | Mod (a, Lit k) when k > 0 -> (
              let a' = go a in
              match exact_multiple a' with
              | Some (m, _, c) when m mod k = 0 -> Lit ((k - (c mod k)) mod k)
              | _ -> if a' == a then e else Mod (a', Lit k))
          | Div (a, Lit k) when k > 0 -> (
              let a' = go a in
              match exact_multiple a' with
              | Some (m, x, c) when m = k -> Sub (x, Lit ((c + k - 1) / k))
              | _ -> if a' == a then e else Div (a', Lit k))
          | Add (a, b) ->
              let a' = go a and b' = go b in
              if a' == a && b' == b then e else Add (a', b')
          | Sub (a, b) ->
              let a' = go a and b' = go b in
              if a' == a && b' == b then e else Sub (a', b')
          | Mul (a, b) ->
              let a' = go a and b' = go b in
              if a' == a && b' == b then e else Mul (a', b')
          | _ -> e
        in
        IndexNodes.add memo e r;
        r
  in
  let r = go e in
  if r == e then e else try fold r with Refused _ -> r

let inside_by_facts ?(finite = false) fs ~binders wire =
  let env = ref [] and bound = ref [] in
  List.iter
    (fun (v, lo, hi) ->
      let lo = fold (subst_idx !env lo) and hi = fold (subst_idx !env hi) in
      incr pf;
      let v' = Printf.sprintf "rv_pf%d" !pf in
      env := (v, Var v') :: !env;
      bound := !bound @ trip_facts lo v' hi)
    (List.rev binders);
  let w = fold (subst_idx !env wire) in
  let hyps = !bound @ !facts in
  let w = if finite then decide_guards ~hyps w else w in
  List.find_opt
    (fun f ->
      try
        prove_le ~hyps ~monus:true ~finite ~quotients:finite f.lo w
        && prove_le ~hyps ~monus:true ~finite ~quotients:finite (Add (w, Lit 1)) f.hi
      with Refused _ -> false)
    fs

(** The same decision for a term whose binders are not eliminated yet: [term] speaks of the loop variables
    [binders] (innermost first); they are kept as variables with their trip facts. *)
let inside_term_by_facts fs ~binders (t : term) =
  let env = ref [] and bound = ref [] in
  List.iter
    (fun (v, lo, hi) ->
      let lo = fold (subst_idx !env lo) and hi = fold (subst_idx !env hi) in
      incr pf;
      let v' = Printf.sprintf "rv_pf%d" !pf in
      env := (v, Var v') :: !env;
      bound := !bound @ trip_facts lo v' hi)
    (List.rev binders);
  let sub e = fold (subst_idx !env e) in
  let tlo = sub t.tlo and thi = sub t.thi and eqs = List.map (fun (v, h) -> (v, sub h)) t.eqs in
  let hyps = !bound @ !facts in
  List.find_opt
    (fun f ->
      try
        prove_le ~hyps ~monus:true f.lo tlo && discharge ~extra:!bound ~monus:true eqs (Add (thi, Lit 1)) f.hi
      with Refused _ -> false)
    fs

(* substitution that also goes through a conditional (`subst_idx` refuses `IfLt`) *)

(** A decision about [wire] under the trip facts of [binders] (innermost first, as `inside_by_facts`):
    [decide ~hyps w] receives the renamed wire and the hypotheses (the trip facts and the program's `requires`
    facts). *)
let rec subst_cond (env : (string * idx) list) (e : idx) : idx =
  let go = subst_cond env in
  match e with
  | Var v -> ( match List.assoc_opt v env with Some r -> r | None -> e)
  | Lit _ -> e
  | Add (a, b) -> Add (go a, go b)
  | Sub (a, b) -> Sub (go a, go b)
  | Mul (a, b) -> Mul (go a, go b)
  | Pow (a, b) -> Pow (go a, go b)
  | Div (a, b) -> Div (go a, go b)
  | Mod (a, b) -> Mod (go a, go b)
  | Arr (n, x) -> Arr (n, go x)
  | TableMax (n, x) -> TableMax (n, go x)
  | IfLt (a, b, x, y) -> IfLt (go a, go b, go x, go y)
  | RecBand _ | Sum _ -> e

let by_trip_facts_rn ~binders (decide : hyps:(idx * idx) list -> rn:(idx -> idx) -> bool) =
  (* a bound with a conditional (IfLt) stays as it is: `Nat_inequality` splits it *)
  let fold e = try fold e with Refused _ -> e in
  let env = ref [] and bound = ref [] in
  List.iter
    (fun (v, lo, hi) ->
      let lo = fold (subst_cond !env lo) and hi = fold (subst_cond !env hi) in
      incr pf;
      let v' = Printf.sprintf "rv_pf%d" !pf in
      env := (v, Var v') :: !env;
      bound := !bound @ trip_facts lo v' hi)
    (List.rev binders);
  let rn e = fold (subst_cond !env e) in
  try decide ~hyps:(!bound @ !facts) ~rn with Refused _ -> false

let by_trip_facts ~binders wire (decide : hyps:(idx * idx) list -> idx -> bool) =
  by_trip_facts_rn ~binders (fun ~hyps ~rn -> decide ~hyps (rn wire))

(** [wire + 1 <= count] under the trip facts of [binders]; failing that, with the finite prover's interval
    bounds of the wire's quotients (a part copy's `603 - (5*j/2 + 1)` under `38 <= j`), and with the guards
    the hypotheses decide (`decide_guards`). *)
let below_by_facts ~binders wire count =
  by_trip_facts ~binders wire (fun ~hyps w ->
      prove_le ~hyps ~monus:true (Add (w, Lit 1)) count
      || prove_le ~hyps ~monus:true ~finite:true ~quotients:true (Add (w, Lit 1)) count
      ||
      let w' = decide_guards ~hyps w in
      w' != w && prove_le ~hyps ~monus:true ~finite:true ~quotients:true (Add (w', Lit 1)) count)

(* The wire lies outside [lo, hi): below it or at or above it, at every trip. *)
let outside_by_facts ~binders wire ~lo ~hi =
  by_trip_facts ~binders wire (fun ~hyps w ->
      prove_le ~hyps ~monus:true (Add (w, Lit 1)) lo || prove_le ~hyps ~monus:true hi w)

let defaulted_wires = ref 0

let resolve ?(allow_default = false) fs ~binders wire =
  (* Direct resolution gets one last bounded proof attempt after the
     ordinary family search fails. Whole-footprint classification still uses
     [family_of]/[inside_term_by_facts] with its original proof policy. *)
  let by_facts () =
    match inside_by_facts fs ~binders wire with
    | Some f -> Some f
    | None -> inside_by_facts ~finite:true fs ~binders wire
  in
  let integer_binders = List.map (fun (v, lo, hi) -> (v, (lo, hi))) binders in
  let range = interval integer_binders wire in
  let literal_hit =
    match range with
    | Some (lo, hi) ->
        List.find_opt
          (fun f -> match literal_range f with Some (a, b) -> lo >= a && hi < b | None -> false)
          fs
    | None -> None
  in
  match literal_hit with
  | Some f -> place f wire
  | None when range <> None && is_literal fs -> (
      (* the integer interval is too wide (a loop bound with a conditional, correlated binders):
         the symbolic decision may still place the wire *)
      match by_facts () with
      | Some f -> place f wire
      | None -> bad "layout: wire expression %s crosses a family boundary or is out of range" (pp wire))
  | None -> (
      match
        match Option.bind (term_of ~binders wire) (family_of fs) with Some f -> Some f | None -> by_facts ()
      with
      | Some f -> place f wire
      | None when range <> None ->
          bad "layout: wire expression %s crosses a family boundary or is out of range" (pp wire)
      | None -> (
          (* Under FORMALRV_LAYOUT_DEFAULT_FAMILY=NAME: a wire whose interval cannot be
         established belongs to NAME. Sound only for inputs whose other families are
         addressed by literal wires (the pbc_qppm processor slots); counted.  R1 only:
         the pass chain never takes it ([allow_default] false). *)
          match if allow_default then Sys.getenv_opt "FORMALRV_LAYOUT_DEFAULT_FAMILY" else None with
          | Some name -> (
              match List.find_opt (fun f -> f.name = name) fs with
              | Some f ->
                  incr defaulted_wires;
                  place f wire
              | None -> bad "layout: unknown default family %s" name)
          | None ->
              if Sys.getenv_opt "FORMALRV_LAYOUT_TRACE" = Some "1" then begin
                Printf.eprintf "layout trace: %s under %d facts; binders %s\n%!" (pp wire)
                  (List.length !facts)
                  (String.concat ", "
                     (List.map (fun (v, lo, hi) -> Printf.sprintf "%s in [%s, %s)" v (pp lo) (pp hi)) binders));
                Printf.eprintf "layout trace:   from %s\n%!"
                  (String.concat " < "
                     (List.filteri
                        (fun i _ -> i < 8)
                        (String.split_on_char '\n'
                           (Printexc.raw_backtrace_to_string (Printexc.get_callstack 12)))));
                List.iter
                  (fun (a, b) ->
                    if List.length (free_vars [] a @ free_vars [] b) <= 3 then
                      Printf.eprintf "layout trace:   fact %s <= %s\n%!" (pp a) (pp b))
                  !facts
              end;
              bad
                "layout: cannot establish a single code family for wire %s; use a fixed range or bounded loop"
                (pp wire)))

let code_for fs ~ancilla family =
  if family = "LogicalAncilla" then ancilla
  else
    match List.find_opt (fun f -> block_name f = family) fs with
    | Some f -> f.code
    | None -> bad "layout: unknown family %s" family

(** The `stream-to=T` attributes of a layout text: (cold family, T as written), in line order. T is checked
    against the parsed layout by `Stream_z`, not here. *)
let streams text =
  String.split_on_char '\n' text |> List.map String.trim
  |> List.filter (( <> ) "")
  |> List.concat_map (fun line ->
         match split_attribute (Machine_decl.words line) with
         | name :: _, targets -> List.map (fun t -> (name, t)) targets
         | _ -> [])
