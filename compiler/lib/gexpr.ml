(* ────────────────────────────────────────────────────────────────────────────
   THE TWO INDEX LANGUAGES, AND THE TRANSLATION BETWEEN THEM.

   Mirrors  FormalRV/QParamQEC/OfGExpr.lean.

   GExpr   (.qppm)  TEN arms:  var lit add sub mul div pow mod idx ifLt
   IdxExpr (.qec)   SIX arms:  lit var add sub mul pow      -- NO div, NO mod

   Four of GExpr's ten have NO IMAGE and are REFUSED BY NAME at the exact
   sub-expression.  Nothing here returns `Lit 0`, a ceiling, or a "close
   enough" tree: the failure mode this module exists to prevent is GExpr.eval's
   own — an unknown name reads as 0, silently, and a wire index is off by a
   band with no error anywhere.
   ──────────────────────────────────────────────────────────────────────────── *)

(* ── §1.  The source index language. ─────────────────────────────────────── *)

type gexpr =
  | GVar  of string
  | GLit  of int
  | GAdd  of gexpr * gexpr
  | GSub  of gexpr * gexpr          (* TRUNCATED (monus), both languages agree *)
  | GMul  of gexpr * gexpr
  | GDiv  of gexpr * gexpr          (* no image *)
  | GMod  of gexpr * gexpr          (* no image *)
  | GPow  of gexpr * gexpr
  | GIdx  of string * gexpr         (* array-valued PARAMETER — no image *)
  | GIfLt of gexpr * gexpr * gexpr * gexpr   (* derived image, see §4 *)
  (* A RECORD BAND, READ AS A VALUE: `c[lo, hi)` / `c[lo, hi : s)` / `c[e]`, the LSB-first
     decoding of an already-written record (00_GRAMMAR.md §6-§7).  Mirrors the Lean
     `GExpr.recBand`, arm for arm, so the two languages stay one language.
     ⚠ NO IMAGE, and not because nobody got to it: the value is a decoded RUN-TIME REGISTER and
     `idx` is an algebra over PARAMETERS.  Refused by name in §5. *)
  | GRecBand of gexpr * gexpr * gexpr       (* lo, hi, stride — no image *)
  (* ★★★ **A BOUNDED SUM — `Σ v < e . body`, THE BINDER BOUND BY THE NODE.**
     [!!!] IT EXISTS BECAUSE `trips * body` IS NOT A LAW.  A loop's resource
       column is `Σ_{v=lo}^{hi-1} body(v)`, and multiplying is valid only when
       `body` does not mention `v`.  The corpus's columns did mention it:
       `70_Gidney2025`'s `gLoop1` declared `magicT: W1*((w1-1)*((2^i-1)*7)+…)`
       with `i` the INNER power-product binder, and `50_Shor`'s `qftInv` declared
       `magicT: n*(i*(tSynth[i-s+2]+…))` with BOTH `i` and `s` free — names the
       reader's own quantifiers then captured, so the declared count was a
       different number from the one the loop spends.
     ★ WHERE A BINDER-FREE CEILING EXISTS this arm is not used: `bound_over_e`
       closes `2^i` and `n/2^s` at their dominating endpoint and the column stays
       a product.  This is for the residue — an ARRAY-VALUED PARAMETER read at
       the binder (`tSynth[i-s+2]`), which no endpoint bounds and no ceiling this
       language can write dominates.
     ⚠ NO IMAGE IN `IdxExpr`, and deliberately: this arm reaches the `resource`
       and `ensures` COLUMNS only, never a wire index.  Refused by name in §5. *)
  (* ★ THE SPELLING IS THE ONE THE TREE ALREADY HAS.  `QParamSpec/QParamParser.lean`
     reads `Σ v < e . body` into `SExpr.sum` (with capture-aware substitution), the
     GE2021 corpus already writes `3*(Σ i < W . czMasked(…))` in a `resource` line,
     and the range is `[0, e)`.  ⚠ A `sum(v, lo, hi, e)` of my own would have been a
     second syntax for one idea AND would have carried COMMAS into a `.qppm`
     `resource` value, which `QParamPPM/File.lean` splits on without depth — a
     SILENT truncation to `sum(rv_i`.  So the range is normalised to `[0, hi-lo)`
     where the node is BUILT, and the printed form has no comma in it. *)
  | GSum of string * gexpr * gexpr        (* binder, bound, body — no image *)

type gpred =
  | PIsZero  of gexpr
  | PNonzero of gexpr
  | PTestBit of gexpr * gexpr       (* (e >> k) % 2 = 1 — no image, blocked twice *)

(* ── §2.  The target index language.  Six arms.  This is the whole algebra. ─ *)

(* ── ★★ THE TARGET LANGUAGE GAINS DIVISION, REMAINDER AND TABLE READS. ────────

   These three arms are why ten of the nineteen corpus programs did not compile.
   Every refusal traced to the same sentence - `IdxExpr` is `lit|var|add|sub|mul|pow`
   and nothing else - reached by three different routes:

     GPred.testBit   `(e >> k) % 2 = 1`, which IS `(e / 2^k) mod 2` and so needs
                     BOTH.  Blocked 10_DJ, ex_DJ, 20_Grover, ex_Grover, 50_Shor,
                     ex_Shor, 93_PauliCond and 94_PauliCall.
     GExpr.div/mod   `mmStep` and the `cc*` constant-arithmetic family.
     GExpr.idx       `tSynth[j+1]` - an ARRAY-VALUED PARAMETER.  Blocked 40_Lookup
                     and ex_Lookup.

   ⚠⚠ THE OLD REFUSALS WERE CORRECT, AND THE FIX IS NOT TO WEAKEN THEM.  Floor
     division genuinely is not expressible from the other six; the answer is to ADD
     it, not to approximate it.  What the refusals were protecting against was a
     SILENT wrong answer - `Lit 0`, a ceiling, a "close enough" tree - and none of
     that changes: `Div` and `Mod` mean exactly floor division and remainder, and
     `Arr` is an UNINTERPRETED read that evaluates only where the witness supplies
     the element.

   ⚠ A DIVISOR OF ZERO IS NOT DEFINED AWAY.  `idx_eval` raises rather than returning
     0, because a zero here would be a wire index that is silently wrong - the exact
     failure mode this module was written to prevent.

   ⚠ THE LEAN `IdxExpr` DOES NOT HAVE THESE ARMS.  A `.qec` printing `e / 2^k` has
     no reader on that side yet, so the eight files these unblock compile and check
     here and do not round-trip.  Named, not papered over. *)
type idx =
  | Lit of int
  | Var of string
  | Add of idx * idx
  | Sub of idx * idx                (* TRUNCATED, exactly as GSub *)
  | Mul of idx * idx
  | Pow of idx * idx
  | Div of idx * idx                (* FLOOR division *)
  | Mod of idx * idx                (* remainder, `a - b*(a/b)` *)
  (* An array-valued PARAMETER read: `tSynth[j+1]`.  Uninterpreted - it is a name
     the source supplies and the compiler never invents a value for. *)
  | Arr of string * idx

(* ── §3.  Evaluation — for the witness points and for testing only. ───────── *)

let rec idx_eval (env : string -> int) : idx -> int = function
  | Lit n -> n
  | Var v -> env v
  | Add (a, b) -> idx_eval env a + idx_eval env b
  | Sub (a, b) -> max 0 (idx_eval env a - idx_eval env b)   (* MONUS *)
  | Mul (a, b) -> idx_eval env a * idx_eval env b
  | Pow (a, b) ->
      let base = idx_eval env a and e = idx_eval env b in
      let rec go acc k = if k <= 0 then acc else go (acc * base) (k - 1) in
      go 1 e
  | Div (a, b) ->
      let x = idx_eval env a and y = idx_eval env b in
      if y = 0 then failwith "index division by zero" else x / y
  | Mod (a, b) ->
      let x = idx_eval env a and y = idx_eval env b in
      if y = 0 then failwith "index remainder by zero" else x mod y
  (* ★ KEYED BY THE PRINTED ELEMENT, so a witness can bind `tSynth[2]` and an
     unbound one raises exactly as an unbound scalar does - the checkers already
     report that as an aborted walk rather than collecting fewer sites. *)
  | Arr (nm, e) -> env (Printf.sprintf "%s[%d]" nm (idx_eval env e))

(* ── §4.  Iverson brackets, built from lit/add/sub/mul ALONE.

   ltI x y = 1 - (1 - (y - x)).  Under monus `1 - k` is in {0,1} ALWAYS, so
   this is 1 exactly when x < y and 0 otherwise — structurally, for every pair.

   ⚠ THE NAIVE INDICATOR DOES NOT WORK.  `[i >= n] = (i-(n-1)) - (i-n)` is the
     encoding PlacementLimit.lean §1 refutes; it is wrong already at n = 0.
     `ltI` is not one of several arrangements of monus that happen to work.  ── *)

let one = Lit 1

(** `1` iff `x < y`. *)
let lt_i (x : idx) (y : idx) : idx = Sub (one, Sub (one, Sub (y, x)))

(** `1` iff the bracket `b` is `0`. *)
let not_i (b : idx) : idx = Sub (one, b)

(** ★★★ COLLECT LIKE TERMS IN A SUM — `a*X + b*X` is `(a+b)*X`.

    ⚠ THIS IS DELIBERATELY **NOT** PART OF [fold], AND THE SEPARATION IS THE POINT.  [fold]`s own
    docstring says it is "a PRINTER-side simplification, not a normaliser", and every `.qppm` in
    the corpus is byte-compared against `progc --check`; a normaliser wired into [fold] would move
    those bytes.  This is applied ONLY where the R2 band/ancilla cursors advance, so it can reach
    the `.sysprog` and nothing above it.

    WHY IT MATTERS.  `fresh_bits` sets each band base to the accumulated `mr_next`, which grows by
    one term per allocation, so n bands carry O(n) terms each and the emitted file is O(n^2) in
    bytes.  Measured on `50_Shor` at d = 3: the longest operand is 33 033 characters over 83
    top-level terms of which only 38 are DISTINCT — one 60-character subterm appears NINE times.
    At d = 27 the check count is 91x, the quadratic is ~8300x, and a lowering ran 17 hours and
    then died.

    ⚠ SOUND, NOT MERELY CONVENIENT: it rewrites by distributivity over natural numbers and never
    identifies two expressions that differ.  Order of first appearance is preserved so the output
    is deterministic and diffable. *)
let collect_sum (e : idx) : idx =
  let rec terms e acc = match e with Add (a, b) -> terms a (terms b acc) | _ -> e :: acc in
  let split t =
    match t with
    | Mul (m, Lit k) -> (m, k)
    | Mul (Lit k, m) -> (m, k)
    | Lit k -> (Lit 1, k)
    | _ -> (t, 1)
  in
  let ts = terms e [] in
  (* first-appearance order, coefficients summed *)
  let order = ref [] and tbl = Hashtbl.create 16 in
  List.iter
    (fun t ->
      let m, k = split t in
      match Hashtbl.find_opt tbl m with
      | Some c -> Hashtbl.replace tbl m (c + k)
      | None -> Hashtbl.add tbl m k; order := m :: !order)
    ts;
  let rebuild m =
    let k = match Hashtbl.find_opt tbl m with Some c -> c | None -> 0 in
    match (m, k) with
    | _, 0 -> None
    | Lit 1, _ -> Some (Lit k)
    | _, 1 -> Some m
    | _ -> Some (Mul (m, Lit k))
  in
  match List.filter_map rebuild (List.rev !order) with
  | [] -> Lit 0
  | x :: tl -> List.fold_left (fun acc y -> Add (acc, y)) x tl


(** `1` iff `x = y`.  Two-sided: neither is below the other. *)
let eq_i (x : idx) (y : idx) : idx = Mul (not_i (lt_i x y), not_i (lt_i y x))

(* ── §5.  ★ THE TRANSLATION.  Six arms map 1:1; four are refused BY NAME. ── *)

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

let rec of_gexpr (e : gexpr) : idx =
  match e with
  | GVar v -> Var v
  | GLit n -> Lit n
  | GAdd (a, b) -> Add (of_gexpr a, of_gexpr b)
  | GSub (a, b) -> Sub (of_gexpr a, of_gexpr b)
  | GMul (a, b) -> Mul (of_gexpr a, of_gexpr b)
  | GPow (a, b) -> Pow (of_gexpr a, of_gexpr b)
  (* §C: the ONE derived arm.  ifLt x y a b = [x<y]*a + (1-[x<y])*b.
     ⚠ THE ENCODING DUPLICATES x AND y (ltI appears twice), so a d-deep nest in
       guard position is 2^d copies and IdxExpr has no `let`.  The corpus has
       four ifLt sites, all in 70_Gidney2025, none nested. *)
  | GIfLt (x, y, a, b) ->
      let x' = of_gexpr x and y' = of_gexpr y in
      let g = lt_i x' y' in
      Add (Mul (g, of_gexpr a), Mul (not_i (lt_i x' y'), of_gexpr b))
  (* ── the four refusals.  Each names its constructor and says WHY. ── *)
  (* ★ THE THREE FORMER REFUSALS, NOW IMAGES.  Each maps to the arm added for it;
     none of them approximates. *)
  | GDiv (a, b) -> Div (of_gexpr a, of_gexpr b)
  | GMod (a, b) -> Mod (of_gexpr a, of_gexpr b)
  | GIdx (name, e) -> Arr (name, of_gexpr e)
  (* ── the ONE refusal that remains.  A record band read is the decoding of a RUN-TIME
     REGISTER; `idx` has no register, so there is nothing to map it to and a `Lit 0` here
     would be exactly the silent wrong answer this module exists to prevent. *)
  | GRecBand (_, _, _) ->
      refuse
        "GRecBand REFUSED — a record band read (c[lo,hi : s)) decodes a RUN-TIME REGISTER, and idx is an algebra over PARAMETERS with no register in it.  A Lit 0 here would be the silent wrong index this module exists to prevent"
  | GSum (v, _, _) ->
      refuse
        "GSum REFUSED - a bounded sum `\xce\xa3 %s < ...` is a RESOURCE COLUMN, not a wire index.  A bounded sum has no image in `IdxExpr` (lit|var|add|sub|mul|pow|div|mod|arr), and collapsing one to its body or to `trips * body` is exactly the capture defect the arm exists to retire" v

and of_gpred (p : gpred) : idx =
  match p with
  (* §D: both derived, both landing in {0,1} — which is what iteProg REQUIRES of
     a guard, because it uses the guard as a LOOP BOUND.  A guard that ever
     evaluated to 2 would run the body twice and charge twice, silently. *)
  | PIsZero e -> eq_i (of_gexpr e) (Lit 0)
  | PNonzero e -> lt_i (Lit 0) (of_gexpr e)
  (* ★ `testBit e k` IS `(e / 2^k) mod 2 = 1`, written out.  It was blocked TWICE -
     once for div, once for mod - and both arms now exist, so the identity the Lean
     side pins as `testBit_is_shift_mod` is exactly what is emitted.  The result is
     already in {0,1}, which is what `iteProg` requires of a guard. *)
  | PTestBit (e, k) ->
      Mod (Div (of_gexpr e, Pow (Lit 2, of_gexpr k)), Lit 2)

(* ── §6.  Printing — the target syntax, as the .qec grammar writes it. ────── *)

(* Precedence: 0 = +/-, 1 = *, 2 = ^, 3 = atom. *)
let rec pp_prec (p : int) (e : idx) : string =
  let paren need s = if need then "(" ^ s ^ ")" else s in
  match e with
  | Lit n -> string_of_int n
  | Var v -> v
  | Add (a, b) -> paren (p > 0) (pp_prec 0 a ^ " + " ^ pp_prec 1 b)
  | Sub (a, b) -> paren (p > 0) (pp_prec 0 a ^ " - " ^ pp_prec 1 b)
  | Mul (a, b) -> paren (p > 1) (pp_prec 1 a ^ "*" ^ pp_prec 2 b)
  | Div (a, b) -> paren (p > 1) (pp_prec 1 a ^ "/" ^ pp_prec 2 b)
  | Mod (a, b) -> paren (p > 1) (pp_prec 1 a ^ "%" ^ pp_prec 2 b)
  | Arr (nm, e) -> nm ^ "[" ^ pp_prec 0 e ^ "]"
  | Pow (a, b) -> paren (p > 2) (pp_prec 3 a ^ "^" ^ pp_prec 3 b)

let pp (e : idx) : string = pp_prec 0 e

(* ── §7.  Constant folding.  ⚠ USED ONLY FOR PRINTING BAND WIDTHS, never for
   rewriting a program's indices: this module never normalises, re-associates or
   cancels anything, so what goes in comes out with the same tree shape. ────── *)

let rec fold (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | Add (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y -> Lit (x + y)
      | Lit 0, y | y, Lit 0 -> y
      (* ★ RE-ASSOCIATE A TRAILING LITERAL: `(x + 7) + 1` is `x + 8`.  Without
         this a declared total printed as `cbase + 7 + 1`, which is right and
         unreadable — and these declarations exist to be READ. *)
      | Add (x, Lit m), Lit n -> Add (x, Lit (m + n))
      | Lit n, Add (x, Lit m) -> Add (x, Lit (m + n))
      | a', b' -> Add (a', b'))
  | Sub (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y -> Lit (max 0 (x - y))
      | a', Lit 0 -> a'
      (* ★★ A TRAILING LITERAL SURVIVES A SUBTRACTION: `(x + a) - b` is `x + (a - b)` when
         `a >= b`.  The `Add` branch above already re-associates `(x + 7) + 1` into `x + 8` and
         says why — these declarations exist to be READ — but the mirror case was missing, so a
         band index emitted as `(rec + m + 3 - 2)*24` and STAYED that shape.

         ⚠ IT IS NOT ONLY COSMETIC.  Terms of that form are what a gadget's `t_bits` is built
         from — an unrolled sum over patches, one term per logical qubit — and because
         `rec + m + 3 - 2` and `rec + m + 1` are different SYNTAX, nothing downstream can see
         that two such terms share a monomial.  Folding here is what lets [collect_sum] collect.

         ⚠ THE GUARD `a >= b` IS REQUIRED, not defensive: subtraction is MONUS, so for `a < b`
         the value is `max 0 (x + a - b)`, which is NOT `x + (a - b)` for any natural `a - b`. *)
      | Add (x, Lit m), Lit n when m >= n -> if m = n then x else Add (x, Lit (m - n))
      (* ★★★ MONUS: `0 - x` IS `0`, FOR EVERY `x`.  Absent, and it is the single
         most expensive omission in this function.

         `lt_i x y = 1 - (1 - (y - x))`, so `lt_i X 0` — "X < 0", legitimately always
         false — emits `1 - (1 - (0 - X))` and STAYS that size, carrying the whole of
         `X` in a subterm that is identically zero.  `eq_i X 0` is a product of two
         such brackets, which is how `.prog`'s `if C = 0` guards reach the artifact as
         `1 - (1 - (1 - (1 - (0 - X))))` nested six deep.  The encoding is CORRECT (it
         is `PlacementLimit.lean` §1's, not one of the arrangements that only looks
         right); it was simply never simplified.

         Measured on `50_Shor` at d = 3: 233 of these in the `.sysprog` and a longest
         emitted timestamp of 33 760 characters, which the serial clock then re-embeds
         in every later timestamp. *)
      | Lit 0, _ -> Lit 0
      (* ★ CANCELLATION.  `(x + c) - x` is `c`, and without this rule a band
         width printed as `count=#ab + 5 - #ab` — arithmetically right and
         unreadable, which for an instruction whose whole job is to state a
         demand explicitly is a defect in the artifact, not in the arithmetic.
         ⚠ Only syntactic equality: this is a PRINTER-side simplification, not a
         normaliser, and it must never claim two different expressions are one. *)
      | Add (x, c), y when x = y -> c
      | Add (c, x), y when x = y -> c
      (* `(x + a) - (x + b)` is `a - b` — the shape a band width takes when both
         ends are offsets from one base.  It printed as
         `#ab + 47 - (#ab + 42)`. *)
      | Add (x, a), Add (y, b) when x = y -> fold (Sub (a, b))
      | Add (a, x), Add (b, y) when x = y -> fold (Sub (a, b))
      (* THE GUARD CLAMP IS IDEMPOTENT, AND NOTHING COLLAPSED IT.

         `1 - (1 - x)` is `min x 1` under TRUNCATED subtraction (see the `Sub` comment at the
         top of this file: both languages agree it is monus).  `min (min x 1) 1 = min x 1`, so
         the clamp is IDEMPOTENT and a nest of them is one of them.

         `.prog`'s `if C = 0` guards lower to this shape, and every nesting level roughly
         DOUBLES the subterm.  Measured on `50_Shor` at d = 3 before this rule: the idiom occurs
         233 times in the `.sysprog`, nested up to SIX deep on a single line, and the longest
         emitted timestamp was 33 760 characters.  The serial clock then re-embeds each of those
         trees in every LATER timestamp, so the cost is quadratic in ops and it is what made a
         d = 27 lowering run 17 hours and then die.

         ⚠ IT IS A SIMPLIFICATION, NOT A NORMALISER.  Like the cancellation rules above it fires
         on a SYNTACTIC shape and never claims two different expressions are one: `min x 1` and
         `min (min x 1) 1` ARE the same function, which is why this is sound rather than merely
         convenient.

         ⚠ NO `.qppm` CONTAINS THIS IDIOM (checked corpus-wide), so `progc --check` is
         unaffected; it moves `.qec` and `.sysprog` bytes only. *)
      | Lit 1, Sub (Lit 1, (Sub (Lit 1, Sub (Lit 1, _)) as inner)) -> inner
      | a', b' when a' = b' -> Lit 0
      | a', b' -> Sub (a', b'))
  | Mul (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y -> Lit (x * y)
      | Lit 0, _ | _, Lit 0 -> Lit 0
      | Lit 1, y | y, Lit 1 -> y
      | a', b' -> Mul (a', b'))
  | Pow (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y ->
          let rec go acc k = if k <= 0 then acc else go (acc * x) (k - 1) in
          Lit (go 1 y)
      | a', Lit 1 -> a'
      | _, Lit 0 -> Lit 1
      | a', b' -> Pow (a', b'))
  | Div (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y when y <> 0 -> Lit (x / y)
      | a', Lit 1 -> a'
      | a', b' -> Div (a', b'))
  | Mod (a, b) -> (
      match (fold a, fold b) with
      | Lit x, Lit y when y <> 0 -> Lit (x mod y)
      | _, Lit 1 -> Lit 0
      | a', b' -> Mod (a', b'))
  | Arr (nm, e) -> Arr (nm, fold e)

(* ── §8.  Simultaneous substitution of index variables. ──────────────────────

   ★ ONE COPY, SHARED BY EVERY RAIL.  `Rules2.subst_idx` and a local `subst` in
   `Sys_ast.totals_env` were the same nine lines twice, and R1 had NONE — so the
   R1 call arm advanced the caller's cursors by the callee's widths IN THE CALLEE'S
   FORMAL NAMES.  `nparH(m, …)` left the program's syndrome cursor at `n*144`,
   which the grounded walk then read at the DEFAULT `n=3` (a witness the artifact
   never declared) and reported an overlap between `/j=0` and `/nparH/i=3` that
   does not exist.  Three copies of a helper is how one rail ends up without it.

   ⚠ SIMULTANEOUS, NOT SEQUENTIAL.  A formal is replaced by its argument as one
   step; the argument itself is NOT re-substituted.  `f(n, base)` called from a
   body whose own formal is `n` must map the callee's `n` to the caller's `n` and
   stop — re-scanning would chase `n ↦ n ↦ …`.  Names absent from `env` stay
   free, which is exactly what a caller's own formals should do. *)
(** {b THE ADD-SPINE NORMALISER} - flatten, sum the literals, rebuild.

    [!!!] THE ARTIFACTS WERE UNREADABLE AND THE READER COULD NOT LOAD THEM.  A
      declared width printed as `48 + (3 + (96 + (6 + (144 + ...` for HUNDREDS of
      terms; the longest single line in the corpus was 565,635 characters, and the
      whole `.qec` + `.sysprog` set was 152 MB.  `QParamQEC/IdxRead.lean`'s `lexAux`
      recurses once per token, so reading one crashed Lean with a NATIVE stack
      overflow (exit 0xC0000409, a build failure with no file and no line).

    [!!] `fold` CANNOT DO THIS AND MUST NOT LEARN TO.  Its `Add` arm re-associates
      only a TRAILING literal (`(x + 7) + 1`), so a right-nested chain whose
      literals are interleaved with symbolic terms never collapses.  But `Ppmc`
      prints through `fold`, and `progc --check` is 20 of 22 BYTE-IDENTICAL against
      the Lean emitter - a smarter shared `fold` changes all 20.  So this lives
      apart and is used by the `.qec` and `.sysprog` PRINTERS only, where there is
      no byte-identity obligation and the artifacts are read by people.

    [!] ONLY ACROSS `Add`.  `Sub` here is TRUNCATED (`Lit (max 0 (x - y))`), so
      re-associating one is NOT sound: `(a - b) + c` and `a - (b - c)` differ
      whenever `b > a`.  Every other constructor is walked, never reassociated.

    [!] THE SYMBOLIC TERMS ARE LEFT-NESTED, which is also why the parentheses go:
      `pp_prec` prints an `Add`'s LEFT argument at precedence 0, so `x + y + z`
      needs none while the right-nested `x + (y + z)` does. *)
let rec norm (e : idx) : idx =
  match e with
  | Lit _ | Var _ -> e
  | Add _ ->
      let rec spine (x : idx) (acc : idx list) : idx list =
        match x with Add (a, b) -> spine a (spine b acc) | _ -> norm x :: acc
      in
      let ts = spine e [] in
      (* [!!] AND LIKE TERMS ARE COLLECTED, which is where the rest of the size was.
         `50_Shor.sysprog`'s worst line read
             `(m - 1)*144 + (m - 1)*9 + (m - 1)*144 + ... + bits*1320 + bits*6504 + ...`
         - 40,303 `+` and 31,441 `*` in ONE line, over NINE distinct names.  Summing
         literals alone left it at 449,698 characters because almost every term is a
         `Mul`, not a `Lit`.  `a*p + a*q = a*(p + q)` is distributivity over the
         naturals, so this is exact.
         [!] GROUPED BY SYNTACTIC EQUALITY OF THE SYMBOLIC FACTOR, never by anything
           cleverer: `fold`'s own rule for this file is that a printer-side
           simplification "must never claim two different expressions are one".
         [!] FIRST-OCCURRENCE ORDER IS PRESERVED, so the output is deterministic and a
           re-run of the compiler is byte-stable. *)
      let split (t : idx) : idx option * int =
        match t with
        | Lit k -> (None, k)
        | Mul (a, Lit k) -> (Some a, k)
        | Mul (Lit k, a) -> (Some a, k)
        | t -> (Some t, 1)
      in
      let lit = ref 0 and keys = ref [] in
      List.iter
        (fun t ->
          match split t with
          | None, k -> lit := !lit + k
          | Some a, k -> (
              match List.find_opt (fun (a', _) -> a' = a) !keys with
              | Some (_, r) -> r := !r + k
              | None -> keys := (a, ref k) :: !keys))
        ts;
      let sym =
        List.filter_map
          (fun (a, r) ->
            if !r = 0 then None else if !r = 1 then Some a else Some (Mul (a, Lit !r)))
          (List.rev !keys)
      in
      let k = !lit in
      (match (sym, k) with
       | [], _ -> Lit k
       | t :: rest, 0 -> List.fold_left (fun a x -> Add (a, x)) t rest
       | t :: rest, _ ->
           Add (List.fold_left (fun a x -> Add (a, x)) t rest, Lit k))
  | Sub (a, b) -> Sub (norm a, norm b)
  | Mul (a, b) -> Mul (norm a, norm b)
  | Pow (a, b) -> Pow (norm a, norm b)
  | Div (a, b) -> Div (norm a, norm b)
  | Mod (a, b) -> Mod (norm a, norm b)
  | Arr (n, i) -> Arr (n, norm i)

let rec subst_idx (env : (string * idx) list) (x : idx) : idx =
  match x with
  | Var v -> (match List.assoc_opt v env with Some e -> e | None -> Var v)
  | Lit _ -> x
  | Add (a, b) -> Add (subst_idx env a, subst_idx env b)
  | Sub (a, b) -> Sub (subst_idx env a, subst_idx env b)
  | Mul (a, b) -> Mul (subst_idx env a, subst_idx env b)
  | Pow (a, b) -> Pow (subst_idx env a, subst_idx env b)
  | Div (a, b) -> Div (subst_idx env a, subst_idx env b)
  | Mod (a, b) -> Mod (subst_idx env a, subst_idx env b)
  | Arr (nm, e) -> Arr (nm, subst_idx env e)

(** Does [v] occur free in [x]?  ★ ONE COPY, next to the one substitution.
    A loop rule that lays trips out as `base + (v - lo) * W` is sound only when
    `W` does not mention `v`; this is the question it asks before it commits. *)
let rec mentions (v : string) (x : idx) : bool =
  match x with
  | Var u -> String.equal u v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      mentions v a || mentions v b
  | Arr (_, e) -> mentions v e

(* ── §8b.  ★★ BOUNDING A WIDTH THAT VARIES WITH ITS LOOP BINDER. ─────────────

   Every loop rule in this compiler lays trips out as `base + (v - lo)*W` and
   advances the cursor by `(hi - lo)*W`.  That is sound exactly when no trip is
   wider than `W`.  The corpus has widths that mention the binder, each wrong
   in its own way before this section existed:

     50_Shor   `qftInv`   `for 0 <= s < i`,  W = tSynth[i-s+2]*24  (a TABLE)
     80_CainXu `qclaCarry` `for 1 <= s < lg`, W = (n/2^s - 1)*5904 (SHRINKING)
     70_Gidney `lookup…`   `for 0 <= i < k`,  W = 378+(2^i-1)*2952 (GROWING)
     70_Gidney `gLoop1`    `for 0 <= j < W1`, W = [p]*w1*168 + [¬p]*(m-j*w1)*168
                                                                    (MIXED)

   ⚠⚠ A SHRINKING WIDTH OVERLAPS.  Trip s ends at `(s+1)*W(s)`; trip s+1
     starts at `(s+1)*W(s+1)`, which is EARLIER when W(s+1) < W(s).  The
     CainXu tree reduction's trips were laid on top of each other, and no
     check saw it because the header carried `s` and the grounded walk stopped
     at "parameter `s` has no witness value" before it reached the first band.
     A growing width does not overlap, but its advance `(hi-lo)*W(v)` puts `v`
     into the caller's cursor, where nothing binds it — the same abort, one
     unit later.

   ★ THE PITCH IS THE WIDEST TRIP, FOUND BY POLARITY.  `extremes` walks the
     expression carrying a (low, high) pair over `v ∈ [lo, hi)`: `+` and `*`
     take like from like; monus and floor division take the high of the left
     operand against the LOW of the right; `k^e` for a literal `k >= 1` follows
     the exponent; a remainder is at most its left operand; a table read of the
     binder has NO bound and gets NONE — the caller refuses by name rather than
     guess.  For a width monotone in `v` this is exactly the endpoint trip; for
     the mixed Iverson pair `[p]*A + [¬p]*B` it is `A + B` with each branch at
     its own worst trip — a BOUND, never wrong, and on `gLoop1` a loose one:
     the partial-window branch `(m - j*w1)` is priced at `j = 0`, i.e. `m`.
     Over-declaring is the accepted direction (the `.qec` resource line is a
     worst-case bound); the exact total is a Σ this index language cannot
     write.  ⚠ Every use of a pitch that is not the trip's own width is
     REPORTED (`Rules1.pitched`, R2's guard note), so no header is read as
     tight that is not. *)

(** `Some (l, h)`: binder-free `l`, `h` with `l <= x[v] <= h` for every `v` in
    `[lo, hi)` (over ℕ with monus and floor division); `None`: `x` reads a table
    at the binder, which no endpoint bounds. *)
let rec extremes ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : (idx * idx) option =
  let go = extremes ~v ~lo ~hi in
  let both f a b =
    match (go a, go b) with Some a', Some b' -> Some (f a' b') | _ -> None
  in
  match x with
  | Lit _ -> Some (x, x)
  | Var u -> if String.equal u v then Some (lo, fold (Sub (hi, Lit 1))) else Some (x, x)
  | Add (a, b) -> both (fun (la, ha) (lb, hb) -> (Add (la, lb), Add (ha, hb))) a b
  | Mul (a, b) -> both (fun (la, ha) (lb, hb) -> (Mul (la, lb), Mul (ha, hb))) a b
  | Sub (a, b) -> both (fun (la, ha) (lb, hb) -> (Sub (la, hb), Sub (ha, lb))) a b
  | Div (a, b) -> both (fun (la, ha) (lb, hb) -> (Div (la, hb), Div (ha, lb))) a b
  | Pow (a, b) -> (
      if not (mentions v x) then Some (x, x)
      else if not (mentions v b) then
        (* x^b is monotone in x for every b >= 0 (x^0 = 1 throughout). *)
        Option.map (fun (la, ha) -> (Pow (la, b), Pow (ha, b))) (go a)
      else
        match a with
        | Lit k when k >= 1 ->
            Option.map (fun (lb, hb) -> (Pow (a, lb), Pow (a, hb))) (go b)
        | _ -> None)
  (* ★★ A REMAINDER IS BOUNDED BY ITS MODULUS, NOT ONLY BY ITS DIVIDEND.
     `x % 2 <= 1` however large `x` is — the dividend-only bound is what made
     93_PauliCond's loop period read `cst*25 ns` where the truth is `25` — and,
     more importantly, `a^(2^(m-1-j)) % N <= N - 1` is a bound where the DIVIDEND
     has none at all: `Pow` is not monotone in a symbolic base, so 50_Shor's
     `for j < m` period was unboundable and the whole unit REFUSED.

     ⚠ IT IS THE `idx` SEMANTICS THAT LICENSES THIS, and only those.  `idx_eval`
       RAISES on a zero modulus ("index remainder by zero"), so an expression that
       has a value at all has `b >= 1` and `a mod b <= b - 1` holds at every
       environment where the question is asked.  ⚠⚠ The `GExpr` mirror
       (`Prog.extremes_e`) must NOT copy this: `Prog.eval_e` defines `x % 0 = x`,
       so there the dividend is the only sound bound.
     ⚠ A MODULUS THAT ITSELF VARIES WITH THE BINDER bounds nothing binder-free,
       and falls back to the dividend. *)
  | Mod (a, b) ->
      let by_mod = if mentions v b then None else Some (fold (Sub (b, Lit 1))) in
      let by_div = Option.map (fun (_, ha) -> ha) (go a) in
      if not (mentions v x) then Some (x, x)
      else
        let pick h1 h2 =
          match (fold h1, fold h2) with
          | Lit p, Lit q -> Lit (min p q)
          | Lit p, _ -> Lit p
          | _, Lit q -> Lit q
          | _ -> h2
        in
        (match (by_div, by_mod) with
         | Some h1, Some h2 -> Some (Lit 0, pick h1 h2)
         | Some h, None | None, Some h -> Some (Lit 0, h)
         | None, None -> None)
  | Arr (_, e) -> if mentions v e then None else Some (x, x)

(** `Some b`: a binder-free `b` with `x[v] <= b` for every `v` in `[lo, hi)`;
    `None`: no endpoint is known to dominate. *)
let bound_over ~(v : string) ~(lo : idx) ~(hi : idx) (x : idx) : idx option =
  if not (mentions v x) then Some x
  else Option.map (fun (_, h) -> fold h) (extremes ~v ~lo ~hi x)
