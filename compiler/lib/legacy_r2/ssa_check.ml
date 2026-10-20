(* ────────────────────────────────────────────────────────────────────────────
   ★★ THE SSA CHECKER — "every classical bit has a unique index" IS CHECKED,
      NOT ASSERTED.                                                      [A8d]

   Owner, 2026-08-31: *"Make sure the all classical bits have unique index (SSA),
   including classical bits that store syndromes for decoding, Classical bits
   that store all measurements."*

   The compiler allocates bands from monotone cursors, which makes disjointness
   TRUE BY CONSTRUCTION **within one context** — and that argument is exactly the
   one that failed.  It says nothing about:

     · a gadget CALLED TWICE (two call sites, one body),
     · a gadget called inside a LOOP (one call site, many trips),
     · two gadgets whose bases the caller advanced wrongly.

   Measured before the fix: `MeasAdder`'s `gidneyInterior(i)` decoded
   `c[9912,9936)` on EVERY trip.  The by-construction argument was true and the
   program was still wrong.

   So this module GROUNDS the program at a witness point — expanding every loop
   and inlining every call, which is legal here precisely because it is a CHECK
   and not the artifact — and reports every overlapping pair by name.

   ⚠ THE GROUNDED FORM IS NOT THE PROGRAM.  It exists for this check and is
     thrown away.  The artifact stays parametric; `nodes` is unchanged.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Qec_ast

(* The optimized walk denotes naturals too. Refusal must reach the report's
   WALK ABORTED path; machine-word wraparound is never an address or trip count. *)
let arithmetic action =
  try action () with Gexpr.Refused message -> failwith ("SSA arithmetic: " ^ message)
let natural n = if n < 0 then failwith "SSA arithmetic: negative natural value" else n
let natural_add a b = arithmetic (fun () -> Gexpr.checked_add a b)
let natural_mul a b = arithmetic (fun () -> Gexpr.checked_mul a b)
let natural_pow a b = arithmetic (fun () -> Gexpr.checked_pow a b)
let call_depth name = failwith ("SSA check: call depth exhausted at `" ^ name ^ "`")
let unknown_call name = failwith ("SSA check: undeclared callee `" ^ name ^ "`")

(* ── §1.  Grounding.  Loops expand, calls inline, against a witness env. ─── *)

type env = (string * int) list

let lookup (e : env) (v : string) : int =
  match List.assoc_opt v e with
  | Some n -> n
  | None ->
      (* ⚠ NOT 0.  An unbound parameter reading as zero is the failure mode this
         whole project keeps paying for: every band would collapse to the same
         place and the checker would report overlaps that are artefacts of its
         own default.  Raise instead. *)
      failwith (Printf.sprintf "SSA check: parameter `%s` has no witness value" v)

(* ★ A GADGET WALKED ALONE GROUNDS ITS FORMALS AT THE WITNESS WHERE THE WITNESS
   SPEAKS, AND AT ZERO ELSEWHERE.  Every per-gadget walk below (the LIBRARY case:
   one body, one base, caller not in the file) binds the gadget's formals in front
   of the witness so they shadow it.

   ⚠⚠ THEY WERE ALL BOUND TO ZERO, AND ZERO IS NOT A BASE FOR A MODULUS.  Shor's
     `modMulInPlace(bits, N, …)` calls `modMulConst(bits, N, (N - ainv) % N, …)`;
     with the formal `N` at 0 the walk stopped at "index remainder by zero" — four
     gadgets, three checks, twelve of the fifteen aborts left on the artifact —
     while the witness the file declares says `N=3, bits=3, ainv=2`.  And a loop
     of `bits` trips at `bits = 0` runs no trip: the walk "completed" having
     looked at nothing.  A formal the witness does NOT name (`base`, `rv_synbase`,
     `cst`, `ctrl`) is a placement or a constant the caller supplies, and zero is
     the honest library base for it, exactly as before.

   ★ THIS IS STRICTLY MORE WALK, NOT LESS.  Same abort on any name still unbound;
     more trips run, more bands compared; the negative controls are untouched
     because their gadgets' formals are not witness names.

   ⚠⚠⚠ AND ONLY A FORMAL THE FILE ITSELF DECLARES AS A PARAMETER MAY TAKE ONE.
     Matching EVERY formal against the witness binds by coincidence of spelling,
     and `Main.witness` is a DEFAULT list for files that declare no witness: it
     names `a`, `b`, `n`, `w`, `k`, `s` because some artifact once used those.
     Measured: `jointZZ(a, b)` over `program[q: 3]` was walked at the default's
     `a = 5`, so the walk read `data[45]` — patch 5 of a three-patch register — and
     `check_declared` reported

       gadget jointZZ DECLARES data: 27 BUT ACCESSES data[45] at gadget jointZZ/rv_s=0

     about a call the program never makes: it calls `jointZZ(0,1)` and `jointZZ(1,2)`,
     and `jointZZ.qppm` declares `params n` — `a` and `b` are WIRE POSITIONS the
     caller chooses, not parameters.  `loop_call`'s `seam(a, b)` was the same
     invented violation.  A VIOLATION THE CHECKER INVENTS IS WORSE THAN A CHECK
     THAT SAYS LESS.
   ★ [params] IS THE FILE'S OWN `params` LINE, and it is exactly the discriminator.
     `Shor.qppm:12` declares `params m, bits, N, a, ainv, rec` and its gadgets
     take those names ON PURPOSE (`modMulInPlace(bits, N, a, ainv)`), so `N = 3`
     reaches the formal and `(N - ainv) % N` no longer divides by zero;
     `modmult.qppm:6` declares `params n, bits, base, cst, N, flag, a, ainv` and
     gets the same; `jointZZ` declares neither `a` nor `b` and keeps zero. *)
let gadget_env ~(params : string list) (formals : string list) (witness : env) : env =
  List.map
    (fun v ->
      ( v
      , if List.mem v params then
          match List.assoc_opt v witness with Some n -> n | None -> 0
        else 0 ))
    formals
  @ witness

(* ★★ AN ABORT IS NEVER THE NOTE THAT GETS DROPPED.  Each check shows at most a
   handful of its notes and summarises the rest as "... and K more"; the notes are
   collected in walk order, and a walk that aborted appends its abort LAST — after
   every overlap, double write or unbacked use it found on the way.  So exactly the
   note that says "this verdict is partial, and here is the name that stopped it"
   was the first to fall under the cap, and a reader counting `WALK ABORTED` lines
   across the corpus under-counted by however many checks had five findings first.
   The cap applies to findings; an abort always prints, and does not count. *)
let is_abort_note (n : string) : bool =
  let p = "WALK ABORTED" in
  String.length n >= String.length p && String.sub n 0 (String.length p) = p

let cap_notes (n : int) (xs : string list) : string list =
  let shown = ref 0 and dropped = ref 0 in
  let kept =
    List.filter
      (fun x ->
        if is_abort_note x then true
        else if !shown < n then (incr shown; true)
        else (incr dropped; false))
      xs
  in
  if !dropped = 0 then kept else kept @ [ Printf.sprintf "... and %d more" !dropped ]

(* A report whose only notes are aborts has found NOTHING WRONG and proved nothing
   either way — see §4's "INCONCLUSIVE IS NOT VIOLATED"; this is that test, shared. *)
let only_aborts (notes : string list) : bool =
  notes <> [] && List.for_all is_abort_note notes

(* ── §1a.  ★★ GROUNDING IS O(1) PER VISIT, NOT O(SIZE OF THE PRINTED INDEX).

   ⚠⚠⚠ THE WALK NEVER FINISHED ON Shor ONCE IT STOPPED ABORTING.  With every
   producer leak fixed the grounded walks reached the program body — and stayed
   there for over ten minutes.  Measured: a band base in the body of `for j` is a
   107,500-node tree.  `fold` is a printer-side simplifier BY DESIGN ("what goes in
   comes out with the same tree shape", Gexpr §7): a cursor is the SUM of every
   preceding statement's width, a callee's width is the sum tree of ITS callees',
   and nothing collects `n*6504 + n*6504` into `n*13008`.  The artifact prints it
   (a 477,031-character line in the baseline `.sysprog`) and nobody had ever read
   it, because until now the walk aborted on the first unbound name.

   `idx_eval` walks the tree on EVERY evaluation, and `check_bits` evaluated the
   base of a band once PER BIT — 48 × 10^5 node visits per extraction band, times
   every trip of every loop.  Ten minutes was the cost of a check that had
   become reachable.

   ★ THE FIX IS ON THE CHECKER, NOT ON THE PRINTER.  Normalising `fold` would
     change every printed index of every artifact to buy a checker speed-up; the
     checker instead grounds through a NORMAL FORM of its own — a polynomial over
     opaque atoms, computed once per expression OBJECT (gadget and loop bodies are
     revisited as the same values, so a memo keyed on physical identity is hit on
     every visit after the first) and evaluated in O(#monomials).  The 107,500
     nodes become a handful of monomials.

   ★ IT IS THE SAME NUMBER.  `idx_eval` is a homomorphism from `Add`/`Mul` into
     the naturals (a commutative semiring), so
     collecting like terms and distributing products preserves the value; `Sub`,
     `Pow`, `Div`, `Mod`, `Arr` are kept as ATOMS over normalised arguments and
     evaluated by exactly `idx_eval`'s arm — monus, floor, remainder, the same
     "division by zero" failure text.  The one cancellation, `(P+Q) - (P+R)`
     to `Q - R` on common monomials, is the identity `(p+q) ∸ (p+r) = q ∸ r` of
     the naturals, which `fold` already relies on syntactically.  An unbound name
     raises the same "no witness value" failure. Checked arithmetic refuses any
     unrepresentable intermediate result; normalisation may therefore refuse
     conservatively even when a differently ordered evaluation would fit.
   ⚠ MEMO BY IDENTITY, NEVER BY STRUCTURE.  A structural key would compare two
     10^5-node trees on every probe, which is the cost being removed. ──────── *)

type atom =
  | AVar of string
  | ASub of poly * poly
  | APow of poly * poly
  | ADiv of poly * poly
  | AMod of poly * poly
  | AArr of string * poly
  | ATableMax of string * poly
  | ASum of string * poly * poly

(* A monomial is a sorted atom list (a product); a polynomial a list of
   (monomial, coefficient) sorted by monomial, every coefficient non-zero. *)
and poly = (atom list * int) list

let pconst (n : int) : poly = if natural n = 0 then [] else [ ([], n) ]

let rec padd (a : poly) (b : poly) : poly =
  match (a, b) with
  | [], x | x, [] -> x
  | (ma, ca) :: ra, (mb, cb) :: rb ->
      let c = compare ma mb in
      if c = 0 then
        let k = natural_add ca cb in
        if k = 0 then padd ra rb else (ma, k) :: padd ra rb
      else if c < 0 then (ma, ca) :: padd ra b
      else (mb, cb) :: padd a rb

let pmul (a : poly) (b : poly) : poly =
  List.fold_left
    (fun acc (ma, ca) ->
      List.fold_left
        (fun acc (mb, cb) -> padd acc [ (List.sort compare (ma @ mb), natural_mul ca cb) ])
        acc b)
    [] a

let patom (t : atom) : poly = [ ([ t ], 1) ]

(* `(P+Q) - (P+R)` → `(Q, R)`: strip the monomials the two sides share, to the
   extent of the smaller (positive) coefficient. *)
let rec pcancel (a : poly) (b : poly) : poly * poly =
  match (a, b) with
  | [], _ | _, [] -> (a, b)
  | (ma, ca) :: ra, (mb, cb) :: rb ->
      let c = compare ma mb in
      if c = 0 && ca > 0 && cb > 0 then
        let k = min ca cb in
        let ra', rb' = pcancel ra rb in
        let keep m c r = if c = 0 then r else (m, c) :: r in
        (keep ma (ca - k) ra', keep mb (cb - k) rb')
      else if c <= 0 then
        let ra', b' = pcancel ra b in
        ((ma, ca) :: ra', b')
      else
        let a', rb' = pcancel a rb in
        (a', (mb, cb) :: rb')

let rec norm (x : idx) : poly =
  match x with
  | Lit n -> pconst n
  | Var v -> patom (AVar v)
  | Add (a, b) -> padd (norm a) (norm b)
  | Mul (a, b) -> pmul (norm a) (norm b)
  | Sub (a, b) -> (
      let a' = norm a and b' = norm b in
      match (a', b') with
      | _, [] -> a'
      | [], _ -> []
      | [ ([], x) ], [ ([], y) ] -> pconst (max 0 (x - y))
      | _ ->
          let a'', b'' = pcancel a' b' in
          if b'' = [] then a'' else if a'' = [] then [] else patom (ASub (a'', b'')))
  | Pow (a, b) -> (
      match (norm a, norm b) with
      | [ ([], x) ], [ ([], y) ] ->
          pconst (natural_pow x y)
      | a', [ ([], 1) ] -> a'
      | _, [] -> pconst 1
      | a', b' -> patom (APow (a', b')))
  | Div (a, b) -> (
      match (norm a, norm b) with
      | [ ([], x) ], [ ([], y) ] when y <> 0 -> pconst (x / y)
      | a', [ ([], 1) ] -> a'
      | a', b' -> patom (ADiv (a', b')))
  | Mod (a, b) -> (
      match (norm a, norm b) with
      | [ ([], x) ], [ ([], y) ] when y <> 0 -> pconst (x mod y)
      | _, [ ([], 1) ] -> []
      | a', b' -> patom (AMod (a', b')))
  | Arr (nm, e) -> patom (AArr (nm, norm e))
  | TableMax (nm, e) -> patom (ATableMax (nm, norm e))
  | Sum (w, n, b) -> patom (ASum (w, norm n, norm b))
  | IfLt _ | RecBand _ -> Gexpr.no_index_image x

(* ── §1b.  ★ A DIVISION BY ZERO NAMES ITS DIVISOR. ────────────────────────

   ⚠⚠ "index division by zero" TOLD THE READER NOTHING ACTIONABLE.  Fifteen of
   CainXu2026’s walk aborts and fifteen of GE2021’s read exactly that, in
   `qclaRunwayAdd`, `cxLaAt`, `cxMultiplication` and their twins — and the zero is
   never a literal in the source.  It is a FORMAL that `gadget_env` grounded at 0
   because the witness does not name it, so the finding is "this artifact’s witness
   is missing parameter X", the same class as an unbound name, and it was the one
   class whose message did not say WHICH name.  A checker that knows the divisor
   and prints none of it makes the reader re-run the compiler to find out.
   ★ The normal form keeps the divisor as a polynomial over opaque atoms, so it can
     be printed — collected, which is usually SHORTER than the source expression. *)
let rec pp_poly (p : poly) : string =
  match p with
  | [] -> "0"
  | _ -> String.concat " + " (List.map pp_mono p)

and pp_mono ((m, c) : atom list * int) : string =
  match (m, c) with
  | [], _ -> string_of_int c
  | _, 1 -> String.concat "*" (List.map pp_atom m)
  | _, _ -> string_of_int c ^ "*" ^ String.concat "*" (List.map pp_atom m)

and pp_atom (t : atom) : string =
  match t with
  | AVar v -> v
  | ASub (a, b) -> "(" ^ pp_poly a ^ " - " ^ pp_poly b ^ ")"
  | APow (a, b) -> "(" ^ pp_poly a ^ ")^(" ^ pp_poly b ^ ")"
  | ADiv (a, b) -> "(" ^ pp_poly a ^ ")/(" ^ pp_poly b ^ ")"
  | AMod (a, b) -> "(" ^ pp_poly a ^ ")%(" ^ pp_poly b ^ ")"
  | AArr (nm, e) -> nm ^ "[" ^ pp_poly e ^ "]"
  | ATableMax (nm, e) -> "tablemax(" ^ nm ^ ", " ^ pp_poly e ^ ")"
  | ASum (w, n, b) -> "(\xce\xa3 " ^ w ^ " < " ^ pp_poly n ^ " . " ^ pp_poly b ^ ")"

let rec pev (env : string -> int) (p : poly) : int =
  List.fold_left
    (fun acc (m, c) -> natural_add acc
      (natural_mul c (List.fold_left (fun r t -> natural_mul r (aev env t)) 1 m)))
    0 p

and aev (env : string -> int) (t : atom) : int =
  match t with
  | ATableMax (nm, bound) ->
      arithmetic (fun () -> Gexpr.idx_eval (fun name -> natural (env name))
        (TableMax (nm, Lit (pev env bound))))
  | AVar v -> natural (env v)
  | ASum (w, n, b) ->
      let upper = pev env n in
      let rec go i acc = if i >= upper then acc else
        go (i + 1) (natural_add acc (pev (fun x -> if x = w then i else env x) b)) in
      go 0 0
  | ASub (a, b) -> max 0 (pev env a - pev env b)                      (* MONUS *)
  | APow (a, b) ->
      let base = pev env a and e = pev env b in
      natural_pow base e
  | ADiv (a, b) ->
      let x = pev env a and y = pev env b in
      if y = 0 then
        failwith
          (Printf.sprintf
             "index division by zero — the divisor `%s` grounds to 0 (a formal the witness does not name is bound to 0)"
             (pp_poly b))
      else x / y
  | AMod (a, b) ->
      let x = pev env a and y = pev env b in
      if y = 0 then
        failwith
          (Printf.sprintf
             "index remainder by zero — the modulus `%s` grounds to 0 (a formal the witness does not name is bound to 0)"
             (pp_poly b))
      else x mod y
  (* ★ A TABLE READ ABORTS BY ITS OWN NAME.  `tSynth[k]`, `Tbar[0]`, `Tanf[0]` are
     ARRAY-VALUED parameters — synthesis and lookup tables the source indexes and
     no witness in the corpus tabulates.  Reported as "parameter `tSynth[4]` has
     no witness value" they read as one more leaked scalar and were counted with
     the binder leaks this checker exists to catch.  They are a different class:
     the walk needs a TABLE the artifact does not carry, and the note says so. *)
  | AArr (nm, e) -> (
      let k = pev env e in
      let elt = Printf.sprintf "%s[%d]" nm k in
      (* A listing table is part of the artifact: it grounds its own reads. *)
      match Hashtbl.find_opt Sys_ast.listing_tables nm with
      | Some entries when k >= 0 && k < Array.length entries -> entries.(k)
      | Some _ -> failwith (Printf.sprintf "SSA check: listing table read `%s` out of range" elt)
      | None ->
      try natural (env elt)
      with Failure _ ->
        failwith
          (Printf.sprintf
             "SSA check: array-valued parameter `%s` has no witness table (the walk needs `%s`)"
             nm elt))

(* The memo: a structural hash (bounded — it reads a prefix of the tree, never
   the whole of it) to a bucket searched by PHYSICAL equality. *)
let memo : (int, (idx * poly) list ref) Hashtbl.t = Hashtbl.create 65536

let norm_memo (x : idx) : poly =
  match x with
  | Lit n -> pconst n
  | Var v -> patom (AVar v)
  | _ -> (
      let h = Hashtbl.hash_param 40 400 x in
      let bucket =
        match Hashtbl.find_opt memo h with
        | Some b -> b
        | None ->
            let b = ref [] in
            Hashtbl.replace memo h b;
            b
      in
      match List.find_opt (fun (y, _) -> y == x) !bucket with
      | Some (_, p) -> p
      | None ->
          let p = norm x in
          bucket := (x, p) :: !bucket;
          p)

let ev (e : env) (x : idx) : int = pev (lookup e) (norm_memo x)

(** ★★★ **THE TWO PHYSICAL-ANCILLA OFFSETS A CALL INSTALLS.**      [owner, 2026-09-04]

    A gadget addresses its OWN ancillas from zero and the call site supplies the base
    — the same convention its syndrome bits and classical bits already followed.  So
    descending into a callee adds that base to the callee's ancilla indices, exactly
    as `call_bit_offsets` does for its bands.

    ⚠⚠ AND FOR ONE GADGET THAT IS NOT THE WHOLE STORY.  `surfaceRoundLogicalAncilla`
      maintains a code block that ITSELF lives in the `ancilla` register, at a base
      the CALLER owns and passes in as `dbase`.  Adding the frame base to that too
      would move a block that never moved: the block's own `request_ancilla` was
      emitted by the caller, at the caller's index.

    ★ SO THE SPLIT IS BY REGISTER TAG, NOT BY POSITION.  The maintained block is
      tagged `RAncPatch` (a logical patch, which is what it is) and the round's own
      ancillas `RAnc`; both print `ancilla`, so nothing in the artifact changes.
      `fst` is the offset for a FRAME-LOCAL site, `snd` for a CALLER-OWNED one, and
      for every other gadget in the tree the two are equal.

    ⚠ THE EXTRACTION GADGETS PREDATE THE `rv_` CONVENTION and carry their bases as
      `(dbase, abase, cbase)` with no `#pa` appended, so the uniform "last argument
      is the base" rule would read `cbase` — a SYNDROME base — as an ancilla one. *)
let is_extraction_gadget (nm : string) : bool =
  Sys_ast.extraction_role nm <> None

let call_anc_offsets (off : int) (nm : string) (args : idx list) (e : env) : int * int =
  if is_extraction_gadget nm then
    ((match args with _ :: ab :: _ -> natural_add off (ev e ab) | _ -> off), off)
  else
    let o = match List.rev args with pa :: _ -> natural_add off (ev e pa) | [] -> off in
    (o, o)

(** A reached physical site must be nonempty. Inclusive width is `(hi+1)-lo` in naturals;
    `(hi-lo)+1` would silently invent a qubit for an empty or reversed workspace. Such an
    operand aborts this SSA walk with a named shape error, rather than passing vacuously. *)
let site_width (e : env) (st : Sys_ast.site) : int =
  match st.Sys_ast.shi with
  | None -> 1
  | Some h ->
      let lower=ev e st.Sys_ast.sidx and upper=ev e h in
      if upper < lower then failwith "SSA shape: empty or reversed physical range";
      natural_add (upper-lower) 1

(** Which of the two a site answers to.  ⚠ `RSurg` is a DATA qubit the merge adds and
    is drawn from the gadget's own cursor, so it is frame-local like `RAnc`. *)
let anc_off (off : int) (offp : int) (r : Sys_ast.reg) : int =
  match r with Sys_ast.RAncPatch -> offp | _ -> off

(* ★★ AN UNGROUNDABLE R1.6 GUARD IS WALKED ONCE, NOT ABORTED ON.

   R1.6 (`Rules1.lower_in`, the `Ite` arm, :676-687) emits `if p then x else y` as
   TWO one-trip loops — `for 0 <= rv_g<n> < [p]` and `for 0 <= rv_e<n> < 1 - [p]`
   — and lowers BOTH branches against the SAME context, so both reserve their own
   bands and the two branch layouts are DISJOINT by construction.  `Qec_ast.
   totals_env` (:680) and `Rules2.lower` (:797) already price a guard at
   `trips = 1` for exactly that reason.

   ⚠⚠ THE WALK ABORTED WHOLESALE ON A BRACKET IT COULD NOT GROUND.
     `Lookup.qec:427` / `:460` guard on `T[tOff + base]/2^(W - 1 - j)%2` — a
     read of the QROM lookup TABLE.  That is DATA, not geometry: no witness in
     this corpus tabulates `T` and none should have to.  Those two lines are the
     ONLY occurrences of `T[` in that whole `.qec`, both of them guard bounds, so
     the datum was needed for nothing else — and `ev e hi` raising on it took the
     walks of both `unaryQROM*` gadgets down with it.  Same for `Tbar` and `Tanf`
     on the three papers.
   ★ THE FALLBACK IS ONE TRIP PER BRANCH, which is what the producer reserved and
     is STRICTLY MORE than aborting: the branch bodies get walked, at their own
     reserved bands, and cannot collide with anything by construction.

   ⚠⚠ AND THE BRACKET IS STILL USED WHEN IT GROUNDS — measured, not assumed.
     I first made this arm UNCONDITIONAL (one trip per branch always), on the
     argument that a conditional's untaken branch is laid out and so is still an
     obligation.  It is, but the rule does not terminate: a RECURSIVE gadget's
     base case IS a guard.  `CainXu2026.qppm:2214`'s `unaryQROMSegCoh` calls
     itself at `d-1` under `if d != 0`, so forcing the taken branch made the walk
     recurse to the fuel limit and report `call depth exhausted at
     `unaryQROMSegCoh` — the gadget table is cyclic` about a gadget that is not.
     A completed walk turned into an aborted one: a REGRESSION, and one abort
     traded for eight.  So the bracket wins wherever the artifact can state it. *)
let trip_range (e : env) (v : string) (lo : idx) (hi : idx) : int * int =
  let extent = arithmetic (fun () -> Loop_reservation.admit
    ~guard_candidate:(Qec_ast.is_guard_binder v) ~lo ~hi) in
  if not (Loop_reservation.singleton extent) then (ev e lo, ev e hi)
  else
    (* The actual lower endpoint must be known even for a proven singleton. *)
    let l = ev e lo in
    try (l, ev e hi) with Failure _ -> (l, natural_add l 1)


(** A band the program writes, with a label saying where it came from. *)
type site = { s_lo : int; s_hi : int; s_what : string }

let gadget_of (f : qec_file) (nm : string) : gadget option =
  List.find_opt (fun (g : gadget) -> String.equal g.gname nm) f.gadgets

(** Collect every syndrome band and every ancilla band, grounded.
    [fuel] bounds call nesting so a cyclic table cannot hang the checker. *)
(** ★★ THE OFFSETS A CALL ADDS.                                     [owner 1,3]

    Gadget bodies use LOCAL index spaces starting at 0 — `ancilla[0]`,
    `syndrome[0]`, `c[0]` — so a walk that merely substituted formals would see
    every gadget writing the same bits.  The base is carried HERE instead, and
    added on descent: that is the composition the local-index convention
    depends on, and without it the convention would be unverifiable. *)
(* FOUR OFFSETS, ONE PER REGISTER.  `o_lanc` was missing and the logical-ancilla
   band was collected at offset ZERO, so two call chains' encoded ancillas both
   resolved to `LogicalAncilla[3,4)`. *)
type offs = { o_syn : int; o_rec : int; o_anc : int; o_lanc : int }

let no_offs = { o_syn = 0; o_rec = 0; o_anc = 0; o_lanc = 0 }

(* ⚠ FOUR LISTS, BECAUSE FOUR REGISTERS.  `LogicalAncilla` and `ancilla` are two
   index spaces at this layer; collecting them into one reported
   `LogicalAncilla[0,1)` overlapping `ancilla[0,5)` — two bands in different
   registers, both correctly starting at zero. *)
let rec collect (f : qec_file) (e : env) (o : offs) (fuel : int) (path : string)
    (syn : site list ref) (rec_ : site list ref) (anc : site list ref)
    (lanc : site list ref) (p : prog) : unit =
  match p with
  | Skip -> ()
  | Seq (a, b) -> collect f e o fuel path syn rec_ anc lanc a; collect f e o fuel path syn rec_ anc lanc b
  | ForRange (v, lo, hi, body) ->
      let l, h = trip_range e v lo hi in
      for i = l to h - 1 do
        collect f ((v, i) :: e) o fuel (Printf.sprintf "%s/%s=%d" path v i) syn rec_ anc lanc body
      done
  (* ⚠ A GUARD DOES NOT NARROW THE RESOURCE SET.  Whether the outcome fires is a
     RUNTIME fact and SSA is a static one: two guarded blocks writing one band
     collide on the run where both fire, so the walk descends unconditionally. *)
  | Guard (_, body) -> collect f e o fuel (path ^ "/when") syn rec_ anc lanc body
  | Call (nm, args) -> (
      if fuel <= 0 then
        failwith
          (Printf.sprintf
             "SSA check: call depth exhausted at `%s` — the gadget table is cyclic" nm)
      else
        match gadget_of f nm with
        | None -> unknown_call nm
        | Some g ->
            (* ⚠⚠ A REGISTER FORMAL IS NOT AN INDEX, AND EVALUATING IT ABORTS THE WALK.
               A gadget now declares the register it addresses - `Surface[3] Q` - and the call
               passes `Q`.  Binding that pair like an index formal calls `ev e (Var "Q")`, `Q`
               is in no environment, `lookup` raises, and the walk is abandoned by the
               `try ... with Failure _` at the top level.  It does not go red: it collects
               FEWER SITES AND STILL SAYS OK.  Measured when it happened: 4 syndrome bands
               became 1 and 176 ancilla allocations became 64, both reported as passes.
               ★ So the register pair is DROPPED before zipping - it carries no index. *)
            (* ⚠⚠ STRIP EVERY TRAILING REGISTER PAIR, NOT ONE.  A gadget declares TWO
               now - the data blocks and the encoded ancillas - and dropping only the
               last pair left `LogicData` bound as an index formal and shifted every
               base read below by one slot.  Measured: the syndrome base was taken
               from the LOGICAL-ANCILLA argument, so two unrelated call chains in
               `gidAdder` both resolved to `syndrome[240,288)` and the checker
               reported an overlap that is not in the artifact. *)
            let rec strip fs as_ =
              match fs, as_ with
              | FFam _ :: fs', _ :: as_' -> strip fs' as_'
              | _ -> (fs, as_)
            in
            let formals, args =
              let fs, as_ = strip (List.rev g.gformals) (List.rev args) in
              (List.rev fs, List.rev as_)
            in
            let formals =
              List.map (function FIdx v -> v | FFam (_, _, v) -> v) formals
            in
            let n = min (List.length formals) (List.length args) in
            let e' =
              List.init n (fun i -> (List.nth formals i, ev e (List.nth args i))) @ e
            in
            (* the call's tail after stripping the two registers are now `rv_ancbase, rv_synbase, rv_recbase`,
               the register having been dropped just above *)
            let o' =
              match List.rev args with
              | cr :: cb :: lab :: ab :: _ ->
                  { o_anc = natural_add o.o_anc (ev e ab)
                  ; o_lanc = natural_add o.o_lanc (ev e lab)
                  ; o_syn = natural_add o.o_syn (ev e cb)
                  ; o_rec = natural_add o.o_rec (ev e cr) }
              | _ -> o
            in
            collect f e' o' (fuel - 1) (path ^ "/" ^ nm) syn rec_ anc lanc g.gbody)
  | Stmt s -> (
      let add ?(off = 0) r lo hi what =
        let a = natural_add off (ev e lo) and b = natural_add off (ev e hi) in
        if b > a then r := { s_lo = a; s_hi = b; s_what = path ^ " " ^ what } :: !r
      in
      match s with
      (* ⚠ SEPARATE REGISTERS ARE SEPARATE INDEX SPACES.  `syndrome[5]` and
         `c[5]` are different bits; collecting them in one list would report
         every coincidence as a collision. *)
      | Extract (_, Some si) ->
          add ~off:o.o_syn syn si.edst.lo si.edst.hi "extract";
          Option.iter (fun b -> add ~off:o.o_anc anc b.lo b.hi "extract workspace") si.eanc
      (* ★ A MEASUREMENT RECORD IS A CLASSICAL BIT TOO.  Owner: SSA covers
         *"Classical bits that store all measurements"*, not only syndromes —
         so a logical measurement's outcome band is collected here, against the
         same cursor, and a measurement colliding with a syndrome is caught. *)
      | MeasLogical (_, b) -> add ~off:o.o_rec rec_ b.lo b.hi "meas-logical"
      | ParityRec (_, _, _, _, b) -> add ~off:o.o_rec rec_ b.lo b.hi "parity"
      (* ⚠ A DECODE READS; IT DOES NOT WRITE.  Counting its band as an
         assignment would report every decode as a collision with the extract
         that fed it — the checker would be all false positives. *)
      | Decode (_, _) -> ()
      | Alloc (APhys, b) -> add ~off:o.o_anc anc b.lo b.hi "alloc"
      (* The logical register has its own base offset only where a call supplies one;
         at this layer it is gadget-local exactly as the physical one is. *)
      | Alloc (ALogical, b) -> add ~off:o.o_lanc lanc b.lo b.hi "alloc LogicalAncilla"
      (* ⚠⚠ A MERGE'S `anc` FIELD IS A REFERENCE, NOT AN ALLOCATION, AND
         COUNTING IT AS ONE MAKES THE CHECKER REPORT ITS OWN ARTEFACT.
         `MergeOp.manc` names the band the PRECEDING `alloc` created — the
         surface reads `merged2 T0 = merge ... with anc[10,15)` precisely so a
         reader can see WHICH allocation the seam uses.  Collecting both gave
         118 "ANCILLA OVERLAP [210,215) merge-anc vs [210,215) alloc" — the same
         band against itself, on every merge in the corpus.
         ★ The house rule this cost: when you build both the producer and its
           checker, adversarially verify the CHECKER first. *)
      | MergeOp (_, Some m) -> add ~off:o.o_rec rec_ m.mout.lo m.mout.hi "seam checks"
      | MergeOp (_, None) -> ()
      (* ⚠ AND A MAGIC'S DESTINATION IS A REFERENCE TOO — the SAME defect one
         statement over, and it surfaced the moment R1 started naming a
         destination at all.  R1 emits the pair

             alloc ancilla[42,43)
             1 magic |T> -> ancilla[42,43)

         so the `alloc` brings the helper patch online and the `magic` says the
         factory's state lands ON it.  Collecting both reported the band against
         itself at every injection site in the corpus.
         ★ Same house rule, paid twice: verify the CHECKER first. *)
      | Magic (_, _, _) -> ()
      | _ -> ())

(* ── §2.  The check. ─────────────────────────────────────────────────────── *)

type report = { ok : bool; n_syn : int; n_anc : int; notes : string list }

let overlaps (label : string) (ss : site list) : string list =
  (* Sort by low end, then a single sweep: an overlap can only be with the
     previous site once sorted, provided we carry the running maximum. *)
  let ss = List.sort (fun a b -> compare a.s_lo b.s_lo) ss in
  let rec go acc prev = function
    | [] -> List.rev acc
    | x :: tl -> (
        match prev with
        | Some p when x.s_lo < p.s_hi ->
            go
              (Printf.sprintf "%s OVERLAP [%d,%d) %s  vs  [%d,%d) %s" label p.s_lo
                 p.s_hi p.s_what x.s_lo x.s_hi x.s_what
              :: acc)
              (Some (if x.s_hi > p.s_hi then x else p))
              tl
        | _ -> go acc (Some x) tl)
  in
  go [] None ss

(** Does this file write any classical band at all? *)
let rec writes_bands (p : prog) : bool =
  match p with
  | Stmt (Extract (_, Some _)) | Stmt (MeasLogical _) -> true
  | Stmt _ | Skip | Call _ -> false
  | Seq (a, b) -> writes_bands a || writes_bands b
  | ForRange (_, _, _, b) | Guard (_, b) -> writes_bands b

let check ?(file_params : string list = []) (f : qec_file) (witness : env) : report =
  (* ⚠⚠ TWO INDEPENDENT WALKS, AND MIXING THEM IS A CHECKER DEFECT.
     The program walk reaches a gadget AT ITS REAL BASE (through the call); the
     per-gadget walk reaches the same body AT BASE ZERO.  Collecting both into
     one list makes every gadget collide with itself — 613 "violations" on
     MeasAdder that were entirely the checker's own doing.

     · THE PROGRAM WALK is the real claim: every band the whole program writes
       is written once.
     · THE PER-GADGET WALK is the strongest statement available about a LIBRARY,
       whose caller is not in the file: within one body, at one base, the bands
       are disjoint.  It cannot see cross-call collisions, and does not claim to. *)
  let notes = ref [] and nsyn = ref 0 and nanc = ref 0 in
  let run label e p =
    let syn = ref [] and rec_ = ref [] and anc = ref [] and lanc = ref [] in
    (* ⚠⚠⚠ THE ABORT WAS SWALLOWED.  `with Failure _ -> ()` let a walk that stopped
       at "parameter `i` has no witness value" report whatever bands it had
       collected up to that line as if it had seen the whole program — and the
       per-gadget walks below, each stopped at its own first unbound name, showed
       up only as `INCONCLUSIVE — the walk did not complete` with no name.  The
       four R2 walks record the message; this one now does the same, under the
       same label, so a producer that leaks a name is told WHICH name. *)
    (try collect f e no_offs 64 label syn rec_ anc lanc p
     with Failure m ->
       notes :=
         !notes
         @ [ (if label = "" then "WALK ABORTED - " ^ m
              else Printf.sprintf "WALK ABORTED in %s - %s" label m) ]);
    nsyn := !nsyn + List.length !syn + List.length !rec_;
    nanc := !nanc + List.length !anc + List.length !lanc;
    notes := !notes @ overlaps ("SYNDROME " ^ label) !syn
             @ overlaps ("C-REGISTER " ^ label) !rec_
             @ overlaps ("ANCILLA " ^ label) !anc
             @ overlaps ("LOGICALANCILLA " ^ label) !lanc
  in
  (* (1) the program, if there is one. *)
  run "" witness f.body;
  (* (2) each gadget on its own, at base zero — the LIBRARY case. *)
  List.iter
    (fun (g : gadget) ->
      let formals = List.map (function FIdx v -> v | FFam (_, _, v) -> v) g.gformals in
      run ("gadget " ^ g.gname) (gadget_env ~params:file_params formals witness) g.gbody)
    f.gadgets;
  let cap = cap_notes in
  (* ★ A PASS ON ZERO BANDS IS NOT A PASS. *)
  (* ★★ VACUITY IS NOT A FINDING WHEN THE WALK ABORTED.  The anti-vacuity note
     exists so a check that saw NOTHING cannot report OK; it was prepended
     unconditionally, and a walk that stopped at its first op therefore produced
     the note list `["VACUOUS: …"; "WALK ABORTED …"]`, which is not `only_aborts`,
     so the verdict printed VIOLATED over ZERO walked items:
         CLASSICAL SSA VIOLATED - 0 bits written, only 0 distinct, 0 read
     on CainXu2026, Gidney2025 and GE2021 — a violation asserted about a
     program the checker never read, which is exactly the mis-statement §4 calls
     worse than no report.  ⚠ THIS IS NOT A WEAKENING: the abort still makes the
     check NOT OK (the note list is non-empty either way); only the WORD changes,
     from a claim about the artifact to a statement about the walk.  With no
     abort, an empty walk is still VACUOUS and still fails. *)
  let vacuous =
    !nsyn = 0
    && (not (List.exists is_abort_note !notes))
    && (writes_bands f.body
        || List.exists (fun (g : gadget) -> writes_bands g.gbody) f.gadgets)
  in
  { ok = !notes = [] && not vacuous
  ; n_syn = !nsyn
  ; n_anc = !nanc
  ; notes =
      (if vacuous then
         [ "VACUOUS: the file writes syndrome bands but the walk collected none" ]
       else [])
      @ cap 6 !notes }

let report_pretty (r : report) : string =
  if r.ok then
    Printf.sprintf "SSA OK — %d syndrome bands, %d ancilla bands, all pairwise disjoint"
      r.n_syn r.n_anc
  else if only_aborts r.notes then
    (* ★ INCONCLUSIVE IS NOT VIOLATED (§4).  No band overlapped any other; the
       walk stopped before it had seen them all.  Still not OK. *)
    Printf.sprintf "SSA INCONCLUSIVE — %d syndrome bands, %d ancilla bands (no overlap found; the walk did not complete)
      %s"
      r.n_syn r.n_anc (String.concat "
      " r.notes)
  else
    Printf.sprintf "SSA VIOLATED — %d syndrome bands, %d ancilla bands
      %s"
      r.n_syn r.n_anc (String.concat "
      " r.notes)

(* ── §3.  ★★ THE NEGATIVE CONTROL.                                     [B8b]

   A checker that has only ever said OK is indistinguishable from one that
   cannot say anything else.  This builds the defect the checker exists to
   catch — two call sites of one gadget at the SAME base, which is exactly what
   `MeasAdder` did before the fix — and asserts it goes RED.

   ⚠ IT MUST ALSO GO GREEN on the repaired version, or "red" would just mean
     "the checker rejects everything". ────────────────────────────────────── *)

let negative_control () : string =
  let g : gadget =
    { gtotals = { t_bits = Lit 24; t_anc = Lit 0; t_qubits = Lit 1 }
    ; grequires = []; gmagic_in = []
    ; gname = "g"
    ; gformals = [ FIdx "rv_ancbase"; FIdx "rv_synbase" ]
    ; gbody =
        Stmt
          (Extract
             ( Lit 3
             , Some { eblk = { fam = "LogicData"; blk = Lit 0; log = Lit 0 }
                    ; edst = { lo = Var "rv_synbase"; hi = Add (Var "rv_synbase", Lit 24) }
                    ; eblocks = 1; eanc = None; eparents = None; ephase = None; erange = None } )) }
  in
  let mk body =
    { params = []; witness = []; codes = []; fsurgery = []; merged_decls = []; gadgets = [ g ]
    ; prog_formals = []; prog_q = None; prog_c = None; prog_anc = None
    ; body; ftotals = Qec_ast.totals_of body }
  in
  (* BROKEN: both call sites pass base 0. *)
  let broken = mk (Seq (Call ("g", [ Lit 0; Lit 0 ]), Call ("g", [ Lit 0; Lit 0 ]))) in
  (* REPAIRED: the second advances by the callee's width. *)
  let fixed = mk (Seq (Call ("g", [ Lit 0; Lit 0 ]), Call ("g", [ Lit 0; Lit 24 ]))) in
  let rb = check broken [] and rf = check fixed [] in
  Printf.sprintf
    "negative control: two calls at the SAME base -> %s ; advanced by the callee's      width -> %s"
    (if rb.ok then "OK  ⚠⚠ THE CHECKER IS BLIND" else "VIOLATED (correct)")
    (if rf.ok then "OK (correct)" else "VIOLATED  ⚠⚠ THE CHECKER REJECTS A GOOD PROGRAM")

(* ── §4.  ★★ ANCILLA SSA — STRICT.  EVERY INDEX IS ALLOCATED EXACTLY ONCE.

   Owner, 2026-08-31: *"All qubits are Virtual, so reuse might happen at Hardware
   level, but never happen for ancilla qubits/classical bits."*

   ⚠⚠ I FIRST IMPLEMENTED THIS AS A LIVENESS CHECK — "an index may be reused once
     its previous holder is measured" — on the argument that a syndrome round
     destroys its ancillas' state so the qubits are free again.  THAT ARGUMENT IS
     ABOUT THE HARDWARE AND IT IS WRONG ABOUT THIS IR.  A `.sysprog` names
     VIRTUAL qubits supplied by the machine; reuse is a decision the hardware
     allocator makes later, with its own liveness analysis and its own schedule.
     Baking it in here would:
       · make the program text depend on an allocation choice nobody stated,
       · make "the ancillas are disjoint" unstatable — the property would be
         conditional on a schedule the artifact does not carry,
       · and silently constrain the scheduler, since two operations on one index
         can never run concurrently no matter what the dependence graph says.

   ★ SO THE INVARIANT IS THE SIMPLE ONE: an ancilla index appears in at most one
     allocation, over the whole program.  Same rule as the classical bits, for
     the same reason, and it is checkable without reference to any schedule.

   `QEC/Parametric/Lower.lean` already states the house model in these words:
   *"unlimited virtual ancillas, so no reuse and no scheduling constraint."*  ── *)

type anc_report = { a_ok : bool; a_allocs : int; a_distinct : int; a_notes : string list }

(** ⚠⚠ THE WALK MUST GROUND THE PROGRAM, NOT COMPARE SYMBOLS.

    Comparing the printed index caught `a[#ab]` in `probe` against `a[#ab]` in
    `kickbackCX` and called it a collision.  They are not the same qubit: `#ab`
    is a FORMAL, bound to a different base at each call site, and that is the
    whole mechanism by which two gadgets get disjoint ancillas.  A symbolic
    comparison sees the mechanism and reports it as the defect.

    So calls are expanded and loops are unrolled against a witness, exactly as
    the classical-bit walk does, and distinctness is checked on INTEGERS. *)
let check_ancillas ?(file_params : string list = []) (f : Sys_ast.sys_file) (witness : env) : anc_report =
  let open Sys_ast in
  let seen : (int, string) Hashtbl.t = Hashtbl.create 4096 in
  let notes = ref [] and allocs = ref 0 and distinct = ref 0 in
  let gad nm = List.find_opt (fun (g : gadget) -> String.equal g.gname nm) f.gadgets in
  let rec walk ?(off = 0) ?(offp = 0) (e : env) (fuel : int) (path : string) (p : prog) : unit =
    match p with
    | Skip -> ()
    | Seq (a, b) -> walk ~off ~offp e fuel path a; walk ~off ~offp e fuel path b
    | ForRange (v, lo, hi, _, b) ->
        let l, h = trip_range e v lo hi in
        for i = l to h - 1 do
          walk ~off ~offp ((v, i) :: e) fuel (Printf.sprintf "%s/%s=%d" path v i) b
        done
    (* ⚠ UNCONDITIONALLY — see `collect`: a guard is runtime, SSA is static. *)
    | Guard (_, b) | GuardNot (_, b) -> walk ~off ~offp e fuel (path ^ "/when") b
    (* A dispatch is static: the walk runs the arm its selector picks. *)
    | Case (sel, arms) -> (match List.assoc_opt (ev e sel) arms with
        | Some b -> walk ~off ~offp e fuel (path ^ "/case") b | None -> ())
    | Call (nm, args, _) -> (
        if fuel <= 0 then call_depth nm
        else
          match gad nm with
          | None -> unknown_call nm
          | Some g ->
              let n = List.length g.gformals in
              if n <> List.length args then failwith ("SSA check: wrong call arity at `" ^ nm ^ "`");
              let e' =
                List.init n (fun i -> (List.nth g.gformals i, ev e (List.nth args i))) @ witness
              in
              (* ⚠ THE POSITION DEPENDS ON THE CALLEE, and `shift_pa` already
                 encodes the same split: `surfaceRound` predates the `#pa`
                 convention and takes `(dbase, abase, cbase)`, so its ancilla
                 base is argument 1; every other call appends `#pa` last.
                 Reading the last argument for surfaceRound took its SYNDROME
                 base as an ancilla base — and it happened to be 0, so every
                 extraction appeared to collide with its caller.
                 ★ ONE RULE, ONE PLACE: `call_anc_offsets`. *)
              let off', offp' = call_anc_offsets off nm args e in
              walk ~off:off' ~offp:offp' e' (fuel - 1) (path ^ "/" ^ nm) g.gbody)
    | Op o -> (
        match o.kind with
        | RequestAncilla n ->
            (* ⚠⚠ A REQUEST COVERS ITS WHOLE COUNT, AND THIS MARKED ONLY THE BASE.
               `request_ancilla count=9 ancilla[0]` claims qubits 0..8, so a later
               allocation landing on any of `1..8` is a COLLISION — and this check,
               which exists to find exactly that, saw only index 0 and reported the
               other eight as never allocated.  `check_requests` already expanded the
               count on its side; the two now agree, and the artifact says the range
               out loud (`Sys_ast.op_line`).
               An ungroundable count aborts the walk: checking only the base would
               not establish anything about the complete request. *)
            let w = max 1 (ev e n) in
            List.iter
              (fun (st : Sys_ast.site) ->
                (* ★ THE REGISTER IS PART OF THE IDENTITY.  `a[7]` and `ap[7]` are
                   a physical qubit and a whole logical patch; keying on the
                   index alone made every extraction collide with the patch
                   allocation that preceded it. *)
                (* ONE REGISTER, ONE KEY.  `RAncPatch` and `RAnc` print as `ancilla`
                   and now draw from one cursor, so keying them apart would hide a
                   collision between a patch and a physical ancilla - which is the
                   whole reason the two spaces were merged rather than just renamed. *)
                let k0 = natural_mul (natural_add (anc_off off offp st.sreg) (ev e st.sidx)) 2 in
                for j = 0 to w - 1 do
                  let k = natural_add k0 (natural_mul j 2) in
                  incr allocs;
                  match Hashtbl.find_opt seen k with
                  | Some where ->
                      notes :=
                        (* ONE REGISTER, ONE NAME - in the DIAGNOSTIC too.  It said
                           `a[…]`/`ap[…]`, two abbreviations for a register the listing
                           calls `ancilla`, so the message named something the artifact
                           does not contain. *)
                        Printf.sprintf "ancilla[%d] ALLOCATED TWICE — at %s and at %s"
                          (k / 2) where path
                        :: !notes
                  | None -> incr distinct; Hashtbl.replace seen k path
                done)
              o.sites
        (* ★★★ **THE FACTORY WORKSPACE IS AN ALLOCATION AND IS CHECKED FOR
           FRESHNESS.**                                                [2026-09-04]

           ⚠⚠⚠ IT WAS INVISIBLE TO THIS WALK.  `request_magic … with
             ancilla[227:1045]` claims 819 qubits for the whole distillation, and
             this check looked only at `o.sites` — the nine-qubit OUTPUT PORT.  So
             `qclaInitG`'s two trips could consume the SAME 819 factory identities
             and report `ANCILLA SSA OK`.  It is the other half of the rebase
             defect: the producer forgot to move the band, and the checker could
             not have seen it if it had.
           ⚠ THE EXTENT COMES FROM THE SITE, not from a `count=` field: a
             workspace is emitted as ONE block site carrying its own `shi`. *)
        | RequestMagic _ ->
            List.iter
              (fun (st : Sys_ast.site) ->
                let k0 = natural_mul (natural_add (anc_off off offp st.sreg) (ev e st.sidx)) 2 in
                let w = site_width e st in
                for j = 0 to w - 1 do
                  let k = natural_add k0 (natural_mul j 2) in
                  incr allocs;
                  match Hashtbl.find_opt seen k with
                  | Some where ->
                      notes :=
                        Printf.sprintf
                          "ancilla[%d] ALLOCATED TWICE — factory workspace at %s and at %s"
                          (k / 2) where path
                        :: !notes
                  | None -> incr distinct; Hashtbl.replace seen k path
                done)
              o.work
        | _ -> ())
  in
  (try walk witness 64 "program" f.body
   with Failure m -> notes := ("WALK ABORTED - " ^ m) :: !notes);
  (* ⚠⚠ A LIBRARY HAS NO PROGRAM BODY, so the walk above sees nothing and the
     report reads "OK — 0 allocations": a GREEN CHECK THAT CHECKED NOTHING.  Six
     of nine artifacts are libraries.  Each gadget is therefore also walked on
     its own, at base zero — the strongest statement available about a body whose
     caller is not in the file. *)
  List.iter
    (fun (g : gadget) ->
      Hashtbl.reset seen;
      try walk (gadget_env ~params:file_params g.gformals witness) 64 ("gadget " ^ g.gname) g.gbody
      with Failure m ->
        notes := (Printf.sprintf "WALK ABORTED in gadget %s - %s" g.gname m) :: !notes)
    f.gadgets;
  let cap = cap_notes in
  (* ★ A PASS ON ZERO ALLOCATIONS IS NOT A PASS. *)
  let uses_anc =
    let rec u = function
      | Op { kind = RequestAncilla _; _ } -> true
      | Op _ | Skip | Call _ -> false
      | Seq (a, b) -> u a || u b
      | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> u b
      | Case (_, arms) -> List.exists (fun (_, b) -> u b) arms
    in
    u f.body || List.exists (fun (g : gadget) -> u g.gbody) f.gadgets
  in
  (* ★★ VACUITY IS NOT A FINDING WHEN THE WALK ABORTED.  The anti-vacuity note
     exists so a check that saw NOTHING cannot report OK; it was prepended
     unconditionally, and a walk that stopped at its first op therefore produced
     the note list `["VACUOUS: …"; "WALK ABORTED …"]`, which is not `only_aborts`,
     so the verdict printed VIOLATED over ZERO walked items:
         CLASSICAL SSA VIOLATED - 0 bits written, only 0 distinct, 0 read
     on CainXu2026, Gidney2025 and GE2021 — a violation asserted about a
     program the checker never read, which is exactly the mis-statement §4 calls
     worse than no report.  ⚠ THIS IS NOT A WEAKENING: the abort still makes the
     check NOT OK (the note list is non-empty either way); only the WORD changes,
     from a claim about the artifact to a statement about the walk.  With no
     abort, an empty walk is still VACUOUS and still fails. *)
  let vacuous = !allocs = 0 && uses_anc && not (List.exists is_abort_note !notes) in
  { a_ok = !notes = [] && not vacuous
  ; a_allocs = !allocs
  (* ⚠ A RUNNING TOTAL, NOT `Hashtbl.length seen`.  The table is RESET between
     the per-gadget walks (each gadget is its own namespace), so reading its
     length at the end reported only the LAST gadget's — "2979 allocations, 150
     distinct, none reused", three numbers that cannot all be true.  A report
     that contradicts itself is worse than no report. *)
  ; a_distinct = !distinct
  ; a_notes =
      (if vacuous then
         [ "VACUOUS: the listing allocates ancillas but the walk collected none" ]
       else [])
      @ cap 4 (List.rev !notes) }

(* ★★ INCONCLUSIVE IS NOT VIOLATED.  `a_ok` folds in the WALK-ABORTED notes, so a
   run that never got far enough to compare anything printed as a VIOLATION — and
   printed it with `%d allocations, only %d distinct` at two EQUAL numbers
   ("33247 allocations, only 33247 distinct").  That is the self-contradicting
   report §4's own comment says is worse than no report, in a second instance.
   A walk that aborted has found no overlap and proves nothing either way; say so,
   and reserve VIOLATED for an actual repeated index. *)
let anc_aborted (r : anc_report) : bool = List.exists is_abort_note r.a_notes

let anc_report_pretty (r : anc_report) : string =
  if r.a_ok then
    Printf.sprintf "ANCILLA SSA OK — %d allocations, %d distinct indices, none reused"
      r.a_allocs r.a_distinct
  else if r.a_distinct = r.a_allocs && anc_aborted r then
    Printf.sprintf "ANCILLA SSA INCONCLUSIVE — %d allocations, %d distinct (no overlap found; the walk did not complete)
      %s"
      r.a_allocs r.a_distinct (String.concat "
      " r.a_notes)
  else
    Printf.sprintf "ANCILLA SSA VIOLATED — %d allocations, only %d distinct
      %s"
      r.a_allocs r.a_distinct (String.concat "
      " r.a_notes)

(** ★ NEGATIVE CONTROL FOR THE ANCILLA CHECK.  Same discipline as the classical
    one: build the defect it exists to catch and assert it goes RED. *)
let negative_control_anc () : string =
  let open Sys_ast in
  let g : gadget =
    let bd = Op (mk (RequestAncilla (Lit 1)) ~sites:[ { sreg = RAnc; sidx = Var "rv_pabase"; shi = None; spauli = None } ]) in
    { gname = "g"; gformals = [ "rv_pabase" ]; gspan = Lit 0; gbody = bd
    ; gtotals = Sys_ast.totals_of bd }
  in
  let mk_f body =
    { mhdr = []; mblock = []; sblock = []; params = []; witness = []; gadgets = [ g ]; body; ftotals = Sys_ast.totals_of body }
  in
  let broken = mk_f (Seq (Call ("g", [ Lit 0 ], Lit 0), Call ("g", [ Lit 0 ], Lit 0))) in
  let fixed = mk_f (Seq (Call ("g", [ Lit 0 ], Lit 0), Call ("g", [ Lit 1 ], Lit 0))) in
  Printf.sprintf
    "ancilla control: two calls at the SAME physical base -> %s ; distinct bases -> %s"
    (if (check_ancillas broken []).a_ok then "OK  ⚠⚠ BLIND" else "VIOLATED (correct)")
    (if (check_ancillas fixed []).a_ok then "OK (correct)" else "VIOLATED  ⚠⚠ REJECTS GOOD")

(* ── §5.  ★★ SCHEDULE MONOTONICITY — the evaluation-order class, guarded.

   Within a straight-line block the emitted timestamps must be NON-DECREASING in
   program order.

   ⚠⚠ THIS EXISTS BECAUSE OF A DEFECT NO COUNT COULD SEE.  OCaml evaluates
     `a :: b` RIGHT TO LEFT, and the emitter stamps times with a MUTATING clock
     (`tick`).  Writing

         Op (mk Route ~at:(tick c ...)) :: List.map (fun q -> Op (mk CZ ~at:(tick c ...))) supp

     therefore stamped the GATES first and the ROUTE after: the merge emitted
     `route @2225` licensing `CZ @2075..@2175` — the corridor granted AFTER the
     operations it authorises, which is B4a inverted.  Every resource count,
     every SSA check and every seam obligation stayed green, because none of them
     reads a timestamp.

   ★ THE FIX IS A `let` SEQUENCE, and `map_ordered` is NOT enough: it orders
     WITHIN a list, and the defect is BETWEEN the head and the tail.  This check
     is what makes the distinction enforceable rather than remembered. ───────── *)

type sched_report = { s_ok : bool; s_ops : int; s_notes : string list }

let check_schedule (f : Sys_ast.sys_file) : sched_report =
  let open Sys_ast in
  let notes = ref [] and ops = ref 0 in
  let scan (label : string) (p : prog) : unit =
    (* `prev` threads through program order; a loop body is scanned once, which
       is right because the body's own times are relative. *)
    let prev = ref None in
    let rec go (q : prog) : unit =
      match q with
      | Skip | Call _ -> ()
      | Seq (a, b) -> go a; go b
      | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
      | Case (_, arms) -> List.iter (fun (_, b) -> go b) arms
      | Op o ->
          incr ops;
          (* ★ A TWO-QUBIT GATE ON ONE QUBIT IS NOT A GATE.  `CX q q` CLEARS the
             wire, and nothing else in this suite reads gate operands — a self-CNOT
             was emitted into every round of every merge and every check stayed
             green.  Cheap to test, so tested. *)
          (match o.kind, o.sites with
           | Sys_ast.Gate2q g, [ x; y ] when x = y ->
               notes :=
                 Printf.sprintf "SELF-GATE in %s: `%s` with both operands %s[%s]" label g
                   (Sys_ast.reg_pretty x.Sys_ast.sreg)
                   (Gexpr.pp (Gexpr.fold x.Sys_ast.sidx))
                 :: !notes
           | _ -> ());
          (match Gexpr.fold o.at, !prev with
           | Gexpr.Lit t, Some (pt, pk) when t < pt ->
               notes :=
                 Printf.sprintf
                   "TIME GOES BACKWARDS in %s: `%s` at @%d follows `%s` at @%d"
                   label (Sys_ast.opkind_pretty o.kind) t pk pt
                 :: !notes
           | Gexpr.Lit t, _ -> prev := Some (t, Sys_ast.opkind_pretty o.kind)
           (* a symbolic time is not comparable; skip rather than guess *)
           | _, _ -> ())
    in
    go p
  in
  List.iter (fun (g : gadget) -> scan ("gadget " ^ g.gname) g.gbody) f.gadgets;
  scan "program" f.body;
  let cap = cap_notes in
  { s_ok = !notes = []; s_ops = !ops; s_notes = cap 4 (List.rev !notes) }

let sched_report_pretty (r : sched_report) : string =
  if r.s_ok then
    Printf.sprintf "SCHEDULE OK - %d ops, times non-decreasing in program order" r.s_ops
  else
    Printf.sprintf "SCHEDULE VIOLATED - %d ops
      %s" r.s_ops
      (String.concat "
      " r.s_notes)

(* ── §5.  ★★ THE CLASSICAL BITS OF THE *SYSTEM* LISTING.       [owner's (3)] ──

   §1's walk checks the `.qec`'s bands.  `check_ancillas` checks the listing's
   qubits.  NOTHING CHECKED THE LISTING'S CLASSICAL BITS — and that is where
   several defects were living at once, every one of them invisible to a count:

     · `mr_next` (R2's own cursor for the bits the `.qec` does not declare —
       the seam's syndrome, the idle pass's syndrome) starts at gadget-local
       ZERO, and so does the band R1 allocated for the same gadget's `extract`.
       `jointZZ` therefore emitted `decode <- syndrome[0:6]` for its seam and
       `decode <- syndrome[0:48]` for its extraction: the seam's six bits sit
       INSIDE the extraction's forty-eight.
     · `surfaceRound` takes a `cbase` formal AND NEVER USES IT.  Its eight
       checks write `syndrome[0:1] .. syndrome[7:1]` at every call site, so the
       three trips of `for rv_r < 3: call surfaceRound(_, _, rv_r*8)` all wrote
       the same eight bits — the loop rule's whole purpose defeated by a dead
       parameter.
     · a merge's connection-row check wrote ONE bit on all `rounds` trips.

   The check is the same discipline as the other two: GROUND the program
   (unroll loops, expand calls, compose the base offsets), key on INTEGERS, and
   compare sets.  It reports two things a count cannot see —

     WRITTEN TWICE  a bit assigned by two different measurements (SSA), and
     READ UNWRITTEN a bit a decoder or a frame update consumes that no
                    measurement in the listing ever produced.

   ⚠ The offsets are looked up BY FORMAL NAME, not by position.  The positional
     convention differs between `surfaceRound` (which predates it) and every
     `rv_`-suffixed gadget, and reading the wrong argument as a base is exactly
     how the ancilla walk once reported every extraction colliding with its
     caller. ─────────────────────────────────────────────────────────────────── *)

type bit_report =
  { b_ok : bool; b_writes : int; b_distinct : int; b_reads : int; b_notes : string list }

(** The classical base a call passes for each register, looked up by FORMAL NAME. *)
let call_bit_offsets (g : Sys_ast.gadget) (args : idx list) (e : env) (o : offs) : offs =
  let arg_named (names : string list) : int option =
    let rec go i = function
      | [] -> None
      | f :: r ->
          if List.mem f names && i < List.length args then Some (ev e (List.nth args i))
          else go (i + 1) r
    in
    go 0 g.Sys_ast.gformals
  in
  { o with
    o_syn =
      natural_add o.o_syn (match arg_named [ "rv_synbase"; "cbase" ] with Some v -> v | None -> 0)
  ; o_rec = natural_add o.o_rec (match arg_named [ "rv_recbase" ] with Some v -> v | None -> 0) }

(* ── §5a.  ★★ THE WRITTEN SET IS A BITSET; A DEFECT IS NAMED BY A SECOND WALK.

   ⚠⚠⚠ Shor GROUNDS TO ~1.2 × 10^8 CLASSICAL BIT WRITES at its declared
     witness (m=4, bits=3, rec=19), and this check kept one `(int, string)
     Hashtbl.t` entry per written bit and one `(int * string)` list cell per read
     bit: several gigabytes and 160 s — AFTER §1a had made grounding cheap.  The
     check was right; its bookkeeping was sized for the nine small artifacts it
     had ever reached, and Shor was the first one large enough to need it.

   ★ THE SET OF WRITTEN KEYS IS A CHUNKED BITSET — 2^20 bits per chunk, a chunk
     allocated on first touch, so a sparse index space costs one chunk per region
     it touches and a dense one costs a bit per key.  Membership is a bit test;
     the chunk last touched is cached, because a band's bits are consecutive.
   ★ THE FIRST WRITER'S PATH IS NOT STORED PER BIT.  It is needed for at most the
     five collisions the report shows, and the walk is DETERMINISTIC — so when
     the first walk of a root has found a collision, a SECOND walk of that root
     recovers the first writer of exactly those keys.  Only a defective artifact
     pays for the second walk.
   ★ LIKEWISE THE READS.  The first walk records read keys in a second bitset;
     the sweep is `reads \ writes` as a chunk-wise byte comparison, and only when
     it is non-empty is the root walked once more to count the unwritten READ
     EVENTS and name the first three consumers, in walk order.
   ★ THE REPORT IS THE SAME REPORT: the same notes in the same order with the
     same counts.  `distinct` is the number of bits newly set per root, the
     `... and N more` tails count EVENTS (a bit written three times is two
     notes), reads are checked against the writes of the same root and against
     the set at the END of that root — never temporally, exactly as before. ─── *)

(** A set of ints as 2^20-bit chunks allocated on demand. *)
module Bitset = struct
  let chunk_bits = 20
  let chunk_bytes = 1 lsl (chunk_bits - 3)
  let off_mask = (1 lsl chunk_bits) - 1

  type t = { tbl : (int, Bytes.t) Hashtbl.t; mutable last_id : int; mutable last : Bytes.t }

  let create () = { tbl = Hashtbl.create 64; last_id = min_int; last = Bytes.empty }
  let reset t = Hashtbl.reset t.tbl; t.last_id <- min_int; t.last <- Bytes.empty

  let find t (id : int) : Bytes.t option =
    if id = t.last_id then Some t.last
    else
      match Hashtbl.find_opt t.tbl id with
      | Some b as r -> t.last_id <- id; t.last <- b; r
      | None -> None

  let mem t (k : int) : bool =
    match find t (k asr chunk_bits) with
    | None -> false
    | Some b ->
        let off = k land off_mask in
        Char.code (Bytes.unsafe_get b (off lsr 3)) land (1 lsl (off land 7)) <> 0

  (** Set bit `k`; `true` when it was not set before. *)
  let add t (k : int) : bool =
    let id = k asr chunk_bits in
    let b =
      match find t id with
      | Some b -> b
      | None ->
          let b = Bytes.make chunk_bytes '\000' in
          Hashtbl.replace t.tbl id b; t.last_id <- id; t.last <- b; b
    in
    let off = k land off_mask in
    let byte = off lsr 3 and bit = 1 lsl (off land 7) in
    let c = Char.code (Bytes.unsafe_get b byte) in
    if c land bit <> 0 then false
    else (Bytes.unsafe_set b byte (Char.unsafe_chr (c lor bit)); true)

  (** Is some member of `a` absent from `b`?  Chunk-wise, byte-wise. *)
  let exists_not_in (a : t) (b : t) : bool =
    let r = ref false in
    Hashtbl.iter
      (fun id ba ->
        if not !r then
          match Hashtbl.find_opt b.tbl id with
          | None -> r := Bytes.exists (fun c -> c <> '\000') ba
          | Some bb ->
              let i = ref 0 in
              while (not !r) && !i < chunk_bytes do
                if Char.code (Bytes.unsafe_get ba !i) land lnot (Char.code (Bytes.unsafe_get bb !i)) <> 0
                then r := true;
                incr i
              done)
      a.tbl;
    !r
end

(* Bands of the record registers. A source record register cell is mutable memory in
   source coordinates: a store overwrites it and nothing declares its width, so it is
   neither an SSA bit nor bounded by a declaration. *)
let measured (bands : Sys_ast.rec_band list) : Sys_ast.rec_band list =
  List.filter (fun (b : Sys_ast.rec_band) ->
    match b.rreg with Sys_ast.CSrc _ -> false | _ -> true) bands

let check_bits ?(file_params : string list = []) (f : Sys_ast.sys_file) (witness : env) : bit_report =
  let open Sys_ast in
  (* key = index*2 + register tag.  ★ THE REGISTER IS PART OF THE IDENTITY:
     `syndrome[7]` and `c[7]` are different bits in different registers. *)
  let written = Bitset.create () and read = Bitset.create () in
  let nw = ref 0 and distinct = ref 0 and nr = ref 0 in
  (* The report keeps the first five notes in full and counts the rest. *)
  let shown = ref [] and total_notes = ref 0 in
  (* Findings shown so far — an abort is shown unconditionally and is not one
     (`cap_notes`); the two sinks below keep this count, not `List.length !shown`. *)
  let nonabort_shown = ref 0 in
  let note (s : string) =
    incr total_notes;
    if is_abort_note s then shown := s :: !shown
    else if !nonabort_shown < 5 then (incr nonabort_shown; shown := s :: !shown)
  in
  let gad nm = List.find_opt (fun (g : gadget) -> String.equal g.gname nm) f.gadgets in
  (* ★ THE BASE IS GROUNDED ONCE PER BAND, and the per-bit key is arithmetic on
     it.  `key o e b i` re-evaluated `b.rbase` for every `i` of the band — 48
     evaluations of one base per extraction band, and that base is the cursor
     tree §1a describes. *)
  let band_base (o : offs) (e : env) (b : rec_band) : int =
    (* ★ KEYED ON THE PRINTED REGISTER.  `CSeam` prints as `syndrome`, so it
       shares an index space with `CSyn` and must share a key — treating the two
       tags as two registers would make exactly the collision this check exists
       for invisible. *)
    natural_add (match b.rreg with CSyn | CSeam | CScratch -> o.o_syn | CRec -> o.o_rec
      | CSrc _ -> invalid_arg "a source record register cell has no record key") (ev e b.rbase)
  in
  let key (b : rec_band) (base : int) (i : int) =
    natural_add (natural_mul (natural_add base i) 2) (match b.rreg with CSyn | CSeam -> 0 | CRec | CScratch -> 1
      | CSrc _ -> invalid_arg "a source record register cell has no record key")
  in
  let show k = (if k mod 2 = 0 then "syndrome[" else "c[") ^ string_of_int (k / 2) ^ "]" in
  (* One walk, three uses: `on_write`/`on_read` receive every grounded bit key
     with the path that names it, in walk order. *)
  let rec walk (on_write : int -> string -> unit) (on_read : int -> string -> unit)
      (o : offs) (e : env) (fuel : int) (path : string) (p : prog) : unit =
    match p with
    | Skip -> ()
    | Seq (a, b) -> walk on_write on_read o e fuel path a; walk on_write on_read o e fuel path b
    | ForRange (v, lo, hi, _, b) ->
        let l, h = trip_range e v lo hi in
        for i = l to h - 1 do
          walk on_write on_read o ((v, i) :: e) fuel (Printf.sprintf "%s/%s=%d" path v i) b
        done
    | Guard (_, b) | GuardNot (_, b) -> walk on_write on_read o e fuel (path ^ "/when") b
    | Case (sel, arms) -> (match List.assoc_opt (ev e sel) arms with
        | Some b -> walk on_write on_read o e fuel (path ^ "/case") b | None -> ())
    | Call (nm, args, _) -> (
        if fuel <= 0 then call_depth nm
        else
          match gad nm with
          | None -> unknown_call nm
          | Some g ->
              let n = List.length g.gformals in
              if n <> List.length args then failwith ("SSA check: wrong call arity at `" ^ nm ^ "`");
              let e' =
                List.init n (fun i -> (List.nth g.gformals i, ev e (List.nth args i))) @ witness
              in
              walk on_write on_read (call_bit_offsets g args e o) e' (fuel - 1)
                (path ^ "/" ^ nm) g.gbody)
    | Op op ->
        List.iter
          (fun (b : rec_band) ->
            let w = ev e b.rlen and base = band_base o e b in
            for i = 0 to w - 1 do on_write (key b base i) path done)
          (measured op.writes);
        List.iter
          (fun (b : rec_band) ->
            let w = ev e b.rlen and base = band_base o e b in
            for i = 0 to w - 1 do on_read (key b base i) path done)
          (measured op.reads)
  in
  let ignore2 _ _ = () in
  (* The unwritten reads, across roots: the first three named, all counted. *)
  let unwritten_shown = ref [] and n_unwritten = ref 0 in
  (* ★ ONE ROOT: the collecting walk, then the diagnostic walks it calls for. *)
  let root (name : string) (base : env) (p : prog) : unit =
    Bitset.reset written; Bitset.reset read;
    (* collisions this walk saw, oldest last: (key, second writer) — only those
       that will be shown; every one is counted. *)
    let pending = ref [] in
    let on_write k path =
      incr nw;
      if Bitset.add written k then incr distinct
      else begin
        incr total_notes;
        if !nonabort_shown + List.length !pending < 5 then pending := (k, path) :: !pending
      end
    in
    let on_read k _ = incr nr; ignore (Bitset.add read k) in
    let aborted =
      try walk on_write on_read no_offs base 64 name p; None with Failure m -> Some m
    in
    if !pending <> [] then begin
      (* ★ THE SECOND WALK: the first writer of each colliding key.  The walk is
         deterministic, so it collides at the same points — and aborts at the
         same point, which is after every collision the first walk reported. *)
      let first : (int, string) Hashtbl.t = Hashtbl.create 8 in
      List.iter (fun (k, _) -> if not (Hashtbl.mem first k) then Hashtbl.replace first k "") !pending;
      let on_write k path =
        match Hashtbl.find_opt first k with
        | Some "" -> Hashtbl.replace first k path
        | _ -> ()
      in
      (try walk on_write ignore2 no_offs base 64 name p with Failure _ -> ());
      List.iter
        (fun (k, second) ->
          let where =
            match Hashtbl.find_opt first k with
            | Some w when w <> "" -> w
            | _ -> "(a first writer the second walk did not reach)"
          in
          incr nonabort_shown;
          shown := Printf.sprintf "%s WRITTEN TWICE - at %s and at %s" (show k) where second :: !shown)
        (List.rev !pending)
    end;
    (match aborted with
     | Some m ->
         note ((if name = "program" then "WALK ABORTED - " else Printf.sprintf "WALK ABORTED in %s - " name) ^ m)
     | None -> ());
    (* ★ EVERY BIT READ MUST HAVE BEEN WRITTEN — checked against the writes of the
       SAME ROOT, and getting that wrong was my own defect twice over.  Checking
       against the set at the END of all the walks compared a library's first
       gadget's reads against its LAST gadget's writes, and reported all 19,089
       reads unwritten: a checker whose own bookkeeping is off does not report
       "I could not tell", it reports a catastrophe. *)
    if Bitset.exists_not_in read written then begin
      (* ★ THE THIRD WALK: count the unwritten read EVENTS and name the first
         three consumers, against the root's complete set of writes. *)
      let on_read k path =
        if not (Bitset.mem written k) then begin
          incr n_unwritten;
          if List.length !unwritten_shown < 3 then unwritten_shown := (k, path) :: !unwritten_shown
        end
      in
      try walk ignore2 on_read no_offs base 64 name p with Failure _ -> ()
    end
  in
  (* AN ABORTED WALK MUST SAY SO.  `with Failure _ -> ()` swallowed the reason and
     left the checker reporting whatever it had collected so far - a SMALLER number,
     printed as a pass.  Measured: two artifacts reported `0 bits written ... all
     produced` because the walk threw on the first unbound name and the guard that
     caught it was anti-vacuity, not this. *)
  root "program" witness f.body;
  (* ⚠ A LIBRARY HAS NO PROGRAM BODY — the same hole `check_ancillas` had, and it
     is why several of the nine artifacts would otherwise report "OK - 0 bits". *)
  if f.body = Skip then
    List.iter
      (fun (g : gadget) ->
        root ("gadget " ^ g.gname) (gadget_env ~params:file_params g.gformals witness) g.gbody)
      f.gadgets;
  List.iter
    (fun (k, where) ->
      note (Printf.sprintf "%s READ UNWRITTEN - consumed at %s, produced by nothing" (show k) where))
    (List.rev !unwritten_shown);
  if !n_unwritten > 3 then
    note (Printf.sprintf "... and %d more unwritten reads" (!n_unwritten - 3));
  let notes =
    let dropped = !total_notes - List.length !shown in
    List.rev !shown
    @ (if dropped > 0 then [ Printf.sprintf "... and %d more" dropped ] else [])
  in
  (* ★ A PASS ON ZERO BITS IS NOT A PASS. *)
  let uses_bits =
    let rec u = function
      | Op o -> o.writes <> [] || o.reads <> []
      | Skip | Call _ -> false
      | Seq (a, b) -> u a || u b
      | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> u b
      | Case (_, arms) -> List.exists (fun (_, b) -> u b) arms
    in
    u f.body || List.exists (fun (g : gadget) -> u g.gbody) f.gadgets
  in
  (* ★★ VACUITY IS NOT A FINDING WHEN THE WALK ABORTED.  The anti-vacuity note
     exists so a check that saw NOTHING cannot report OK; it was prepended
     unconditionally, and a walk that stopped at its first op therefore produced
     the note list `["VACUOUS: …"; "WALK ABORTED …"]`, which is not `only_aborts`,
     so the verdict printed VIOLATED over ZERO walked items:
         CLASSICAL SSA VIOLATED - 0 bits written, only 0 distinct, 0 read
     on CainXu2026, Gidney2025 and GE2021 — a violation asserted about a
     program the checker never read, which is exactly the mis-statement §4 calls
     worse than no report.  ⚠ THIS IS NOT A WEAKENING: the abort still makes the
     check NOT OK (the note list is non-empty either way); only the WORD changes,
     from a claim about the artifact to a statement about the walk.  With no
     abort, an empty walk is still VACUOUS and still fails. *)
  let vacuous = !nw = 0 && uses_bits && not (List.exists is_abort_note !shown) in
  { b_ok = !total_notes = 0 && not vacuous
  ; b_writes = !nw
  ; b_distinct = !distinct
  ; b_reads = !nr
  ; b_notes =
      (if vacuous then
         [ "VACUOUS: the listing writes classical bands but the walk collected none" ]
       else [])
      @ notes }

let bit_report_pretty (r : bit_report) : string =
  if r.b_ok then
    Printf.sprintf
      "CLASSICAL SSA OK - %d bits written, %d distinct, %d read, all produced" r.b_writes
      r.b_distinct r.b_reads
  else if r.b_writes = r.b_distinct && only_aborts r.b_notes then
    (* ★ INCONCLUSIVE IS NOT VIOLATED (§4).  It printed `%d bits written, only %d
       distinct` at two EQUAL numbers when the walk had merely stopped. *)
    Printf.sprintf
      "CLASSICAL SSA INCONCLUSIVE - %d bits written, %d distinct, %d read (no double write found; the walk did not complete)\n      %s"
      r.b_writes r.b_distinct r.b_reads
      (String.concat "\n      " r.b_notes)
  else
    Printf.sprintf
      "CLASSICAL SSA VIOLATED - %d bits written, only %d distinct, %d read\n      %s"
      r.b_writes r.b_distinct r.b_reads
      (String.concat "\n      " r.b_notes)

(** ★ NEGATIVE CONTROL.  Two defects built by hand, each asserted RED — and the
    clean twin asserted GREEN, because a checker that reddens on everything says
    as little as one that reddens on nothing. *)
let negative_control_bits () : string =
  let open Sys_ast in
  let bnd reg base len = { rreg = reg; rbase = Lit base; rlen = Lit len } in
  let meas at b = Op (mk (Measure BZ) ~at:(Lit at) ~sites:[] ~writes:[ b ]) in
  let dec at b = Op (mk (DecodeSyndrome (Lit 1)) ~at:(Lit at) ~reads:[ b ]) in
  let file body =
    { mhdr = []; mblock = []; sblock = []; params = []; witness = []; gadgets = []; body; ftotals = Sys_ast.totals_of body }
  in
  let clean =
    file (seq_all [ meas 0 (bnd CSyn 0 1); meas 1 (bnd CSyn 1 1); dec 2 (bnd CSyn 0 2) ])
  in
  let twice =
    file (seq_all [ meas 0 (bnd CSyn 0 1); meas 1 (bnd CSyn 0 1); dec 2 (bnd CSyn 0 1) ])
  in
  let orphan = file (seq_all [ meas 0 (bnd CSyn 0 1); dec 2 (bnd CSyn 0 4) ]) in
  let r0 = check_bits clean [] and r1 = check_bits twice [] and r2 = check_bits orphan [] in
  Printf.sprintf
    "NEGATIVE CONTROL (classical bits)\n  clean listing         -> %s\n  same bit measured 2x  -> %s\n  decode of 3 orphans   -> %s\n  => %s"
    (if r0.b_ok then "GREEN" else "RED (WRONG)")
    (if r1.b_ok then "GREEN (WRONG)" else "RED")
    (if r2.b_ok then "GREEN (WRONG)" else "RED")
    (if r0.b_ok && (not r1.b_ok) && not r2.b_ok then "the check can say both words"
     else "BROKEN CHECKER")

(* ── §6.  ★★ THE PRINCIPLE ITSELF, MADE ENFORCEABLE.          [owner's M2] ──

   Owner, 2026-09-01: *"All Resource declared at the gadget level, only data qubit
   can be reused."*  And earlier: *"Every time you use Ancilla qubits, You need a
   system call that request ancilla qubits!!"*

   That is TWO obligations, and only ONE of them was checked.

     (a) EVERY REQUEST IS UNIQUE.  `check_ancillas` does this: it walks every
         `request_ancilla`, grounds the index, and reports a repeat.
     (b) EVERY USE IS BACKED BY A REQUEST.  Nothing did this.

   ⚠⚠ AND THE GUARD THAT LOOKED LIKE (b) WAS STRUCTURALLY DEAD.  `check_guards`
     asked `cnt.allocs > cnt.requests` — but `count_file` has ONE arm,

         | RequestAncilla _ -> { a with requests = a.requests + 1
                               ;      allocs   = a.allocs + 1 }

     so the test is `n > n` and can never be true.  It was a real check when
     `alloc_ancilla` was a separate instruction; deleting that instruction (the
     owner's call, and the right one — it was pure redundancy) left the guard
     comparing a number with itself.  Nothing noticed, because a check that
     cannot fire looks exactly like a check that keeps passing.

   ★ DATA IS THE ONE EXEMPTION, AND IT IS WRITTEN AS AN EXEMPTION.  `RData` and
     `RPatch` are the program's own qubits: they are reused, that is what makes
     them data, and the principle says so in as many words.  Every OTHER register
     is virtual, handed out by the VM, and must trace to a request.  The negative
     control below asserts the exemption FIRES — a checker that let data through
     by accident and a checker that exempts it on purpose are indistinguishable
     until you test the difference. ─────────────────────────────────────────── *)

type req_report =
  { r_ok : bool; r_uses : int; r_requested : int; r_exempt : int; r_notes : string list }

(** The index space a register belongs to, or `None` when it is DATA and exempt.
    ⚠ `RAnc` and `RSurg` SHARE a space — both are handed out by `fresh_pa` from one
      cursor, so keying them apart would let a syndrome ancilla and a surgery
      ancilla collide unseen.  That collision is not hypothetical: it is the
      self-CNOT `shift_pa` once produced. *)
let reg_class : Sys_ast.reg -> int option = function
  | Sys_ast.RData | Sys_ast.RPatch -> None          (* ★ the one exemption *)
  | Sys_ast.RAnc | Sys_ast.RSurg | Sys_ast.RAncPatch -> Some 0
  | Sys_ast.RSyn -> Some 2

let check_requests ?(file_params : string list = []) (f : Sys_ast.sys_file) (witness : env) : req_report =
  let open Sys_ast in
  let held : (int, string) Hashtbl.t = Hashtbl.create 8192 in
  let notes = ref [] and uses = ref 0 and reqd = ref 0 and exempt = ref 0 in
  let gad nm = List.find_opt (fun (g : gadget) -> String.equal g.gname nm) f.gadgets in
  let key (off : int) (offp : int) (e : env) (st : site) : int option =
    match reg_class st.sreg with
    | None -> None
    | Some cls -> Some (natural_add (natural_mul (natural_add (anc_off off offp st.sreg) (ev e st.sidx)) 4) cls)
  in
  let show k =
    let cls = k mod 4 and i = k / 4 in
    (match cls with 0 -> "ancilla[" | 1 -> "ancilla[" | _ -> "syndrome[")
    ^ string_of_int i ^ "]"
  in
  let rec walk ?(off = 0) ?(offp = 0) (e : env) (fuel : int) (path : string) (p : prog) : unit =
    match p with
    | Skip -> ()
    | Seq (a, b) -> walk ~off ~offp e fuel path a; walk ~off ~offp e fuel path b
    | ForRange (v, lo, hi, _, b) ->
        let l, h = trip_range e v lo hi in
        for i = l to h - 1 do
          walk ~off ~offp ((v, i) :: e) fuel (Printf.sprintf "%s/%s=%d" path v i) b
        done
    (* ⚠ UNCONDITIONALLY — see `collect`: a guard is runtime, SSA is static. *)
    | Guard (_, b) | GuardNot (_, b) -> walk ~off ~offp e fuel (path ^ "/when") b
    (* A dispatch is static: the walk runs the arm its selector picks. *)
    | Case (sel, arms) -> (match List.assoc_opt (ev e sel) arms with
        | Some b -> walk ~off ~offp e fuel (path ^ "/case") b | None -> ())
    | Call (nm, args, _) -> (
        if fuel <= 0 then call_depth nm
        else
          match gad nm with
          | None -> unknown_call nm
          | Some g ->
              let n = List.length g.gformals in
              if n <> List.length args then failwith ("SSA check: wrong call arity at `" ^ nm ^ "`");
              let e' =
                List.init n (fun i -> (List.nth g.gformals i, ev e (List.nth args i))) @ witness
              in
              (* Same convention `check_ancillas` uses, from the same one place:
                 `surfaceRound` predates the `rv_` convention and carries its ancilla
                 frame base second, and its maintained block is the CALLER's. *)
              let off', offp' = call_anc_offsets off nm args e in
              walk ~off:off' ~offp:offp' e' (fuel - 1) (path ^ "/" ^ nm) g.gbody)
    | Op o ->
        (match o.kind with
         | RequestAncilla n ->
             (* ⚠⚠ A REQUEST COVERS ITS WHOLE COUNT, AND THIS MARKED ONLY THE BASE.
                `request_ancilla count=9 ancilla[0]` reserves qubits 0..8; marking
                just `ancilla[0]` left the other eight looking unrequested the moment
                anything addressed them.  Invisible until patches became ranges of
                the one `ancilla` register - before that every request was count=1 in
                the space this check walks, so base-only was accidentally right. *)
             let w = max 1 (ev e n) in
             List.iter
               (fun st ->
                 match key off offp e st with
                 | Some k -> incr reqd; for i = 0 to w - 1 do Hashtbl.replace held (natural_add k (natural_mul i 4)) path done
                 | None ->
                     notes :=
                       Printf.sprintf
                         "REQUEST NAMES A DATA REGISTER at %s — `request_ancilla` hands out         VIRTUAL resource; a data qubit is the program's own and is not the VM's to give"
                         path
                       :: !notes)
               o.sites
         (* ★★ A DRAW CLAIMS ITS WORKSPACE.  `request_magic … with ancilla[a:b]` is
            the syscall that takes those qubits, so they are HELD from here exactly
            as `request_ancilla`'s are — the port itself is claimed by the `alloc`
            that precedes it and needs no second arm.
            ⚠⚠ WITHOUT THIS THE RELEASE THAT CLOSES THE WORKSPACE READ AS A USE OF
              SOMETHING NOBODY REQUESTED, so a listing that pairs its draws and
              releases correctly still reported `VIRTUAL RESOURCE VIOLATED`, and
              819 qubits per draw were charged to nothing on the other side. *)
         | RequestMagic _ ->
             List.iter
               (fun (st : site) ->
                 match key off offp e st with
                 | Some k0 ->
                     let w = site_width e st in
                     incr reqd;
                     for j = 0 to w - 1 do Hashtbl.replace held (natural_add k0 (natural_mul j 4)) path done
                 | None -> ())
               o.work
         | _ ->
             (* ★ `consumes` COUNTS AS A USE.  Measuring a qubit out is using it, and
                a listing that measures a wire it never requested is exactly the
                defect this check exists for. *)
             (* ⚠⚠ A USE OF A BLOCK IS A USE OF EVERY QUBIT IN IT.  `request_magic …
                ancilla[756:764]` lands a distilled state on a whole nine-qubit patch; checking
                only `756` would pass a listing whose magic patch is eight qubits wider than
                anything the program requested.  The extent is on the site now
                (`Sys_ast.site.shi`), so the check can see it. *)
             List.iter
               (fun (st : site) ->
                 match key off offp e st with
                 | None -> incr exempt
                 | Some k0 ->
                     let w = site_width e st in
                     for j = 0 to w - 1 do
                       let k = natural_add k0 (natural_mul j 4) in
                       incr uses;
                       if not (Hashtbl.mem held k) then
                         notes :=
                           Printf.sprintf "%s USED WITHOUT REQUEST — named by `%s` at %s" (show k)
                             (opkind_pretty o.kind) path
                           :: !notes
                     done)
               (o.sites @ o.consumes @ o.work))
  in
  (* AN ABORTED WALK MUST SAY SO.  `with Failure _ -> ()` swallowed the reason and
     left the checker reporting whatever it had collected so far - a SMALLER number,
     printed as a pass.  Measured: two artifacts reported `0 bits written ... all
     produced` because the walk threw on the first unbound name and the guard that
     caught it was anti-vacuity, not this. *)
  (try walk witness 64 "program" f.body
   with Failure m -> notes := ("WALK ABORTED - " ^ m) :: !notes);
  (* A LIBRARY HAS NO PROGRAM BODY — each gadget is also walked alone, at base zero. *)
  if f.body = Skip then
    List.iter
      (fun (g : gadget) ->
        Hashtbl.reset held;
        try walk (gadget_env ~params:file_params g.gformals witness) 64 ("gadget " ^ g.gname) g.gbody
        with Failure m ->
          notes := (Printf.sprintf "WALK ABORTED in gadget %s - %s" g.gname m) :: !notes)
      f.gadgets;
  let cap = cap_notes in
  let uses_any =
    let rec u = function
      | Op o -> o.sites <> [] || o.consumes <> []
      | Skip | Call _ -> false
      | Seq (a, b) -> u a || u b
      | ForRange (_, _, _, _, b) | Guard (_, b) | GuardNot (_, b) -> u b
      | Case (_, arms) -> List.exists (fun (_, b) -> u b) arms
    in
    u f.body || List.exists (fun (g : gadget) -> u g.gbody) f.gadgets
  in
  (* ★★ VACUITY IS NOT A FINDING WHEN THE WALK ABORTED.  The anti-vacuity note
     exists so a check that saw NOTHING cannot report OK; it was prepended
     unconditionally, and a walk that stopped at its first op therefore produced
     the note list `["VACUOUS: …"; "WALK ABORTED …"]`, which is not `only_aborts`,
     so the verdict printed VIOLATED over ZERO walked items:
         CLASSICAL SSA VIOLATED - 0 bits written, only 0 distinct, 0 read
     on CainXu2026, Gidney2025 and GE2021 — a violation asserted about a
     program the checker never read, which is exactly the mis-statement §4 calls
     worse than no report.  ⚠ THIS IS NOT A WEAKENING: the abort still makes the
     check NOT OK (the note list is non-empty either way); only the WORD changes,
     from a claim about the artifact to a statement about the walk.  With no
     abort, an empty walk is still VACUOUS and still fails. *)
  let vacuous =
    !uses = 0 && !exempt = 0 && uses_any && not (List.exists is_abort_note !notes)
  in
  { r_ok = !notes = [] && not vacuous
  ; r_uses = !uses
  ; r_requested = !reqd
  ; r_exempt = !exempt
  ; r_notes =
      (if vacuous then [ "VACUOUS: the listing names qubits but the walk collected none" ] else [])
      @ cap 4 (List.rev !notes) }

let req_report_pretty (r : req_report) : string =
  if r.r_ok then
    Printf.sprintf
      "VIRTUAL RESOURCE OK - %d uses of %d requested, all backed; %d data uses exempt"
      r.r_uses r.r_requested r.r_exempt
  else if only_aborts r.r_notes then
    (* ★ INCONCLUSIVE IS NOT VIOLATED (§4), here too.  Every use the walk reached
       was backed by a request; it printed VIOLATED because the walk stopped. *)
    Printf.sprintf
      "VIRTUAL RESOURCE INCONCLUSIVE - %d uses, %d requested, %d data exempt (every use walked was backed; the walk did not complete)
      %s"
      r.r_uses r.r_requested r.r_exempt
      (String.concat "
      " r.r_notes)
  else
    Printf.sprintf
      "VIRTUAL RESOURCE VIOLATED - %d uses, %d requested, %d data exempt\n      %s" r.r_uses
      r.r_requested r.r_exempt
      (String.concat "\n      " r.r_notes)

(** ★ NEGATIVE CONTROL.  THREE cases, and the third is the one that matters: a DATA
    qubit used without a request must stay GREEN, because data is the exemption the
    principle grants.  Without that case a checker that simply never looked at data
    and a checker that exempts it deliberately give identical output. *)
let negative_control_requests () : string =
  let open Sys_ast in
  let anc i = { sreg = RAnc; sidx = Lit i; shi = None; spauli = None } in
  let dat i = { sreg = RData; sidx = Lit i; shi = None; spauli = None } in
  let req st = Op (mk (RequestAncilla (Lit 1)) ~at:(Lit 0) ~sites:[ st ]) in
  let use st = Op (mk (Gate1q "H") ~at:(Lit 1) ~sites:[ st ]) in
  let file body =
    { mhdr = []; mblock = []; sblock = []; params = []; witness = []; gadgets = []; body; ftotals = Sys_ast.totals_of body }
  in
  let clean = file (seq_all [ req (anc 0); use (anc 0) ]) in
  let unreq = file (seq_all [ req (anc 0); use (anc 1) ]) in
  let dataok = file (seq_all [ use (dat 7); use (dat 7) ]) in
  let r0 = check_requests clean [] and r1 = check_requests unreq []
  and r2 = check_requests dataok [] in
  Printf.sprintf
    "NEGATIVE CONTROL (virtual resource)\n  request then use      -> %s\n  use without request   -> %s\n  DATA reused, no req   -> %s\n  => %s"
    (if r0.r_ok then "GREEN" else "RED (WRONG)")
    (if r1.r_ok then "GREEN (WRONG)" else "RED")
    (if r2.r_ok then "GREEN" else "RED (WRONG — the data exemption is not firing)")
    (if r0.r_ok && (not r1.r_ok) && r2.r_ok then
       "backed uses pass, unbacked fail, and DATA IS EXEMPT ON PURPOSE"
     else "BROKEN CHECKER")

(* ── §7.  ★★ THE DECLARATION, MADE FALSIFIABLE.               [owner's M1] ──

   Owner: *"In gadget/program declaration, no matter at .qec layer or .sysprog
   layer, there should be declaration of the total number of classical bits,
   total number of ancilla qubits, total number of qubits used in this gadget.
   This is helpful for reviewing/checking our SSA convention/index bounding, also
   helpful for our resource verification."*

   ⚠⚠ THE DECLARATION WAS COMPUTED FROM THE BODY, SO IT COULD NOT DISAGREE WITH
     IT.  `gtotals = totals_of body` walks the body symbolically and prints the
     answer; the header then "declares" what the body just told it.  That is a
     REPORT, not a CHECK — every one of the owner's three uses for it (reviewing
     the SSA convention, bounding indices, verifying resource) needs a number
     that CAN be wrong, and this one cannot.

   ★ SO CHECK IT THE OTHER WAY.  Ground the body — unroll every loop, expand
     every call, evaluate every index to an integer — and COUNT the distinct
     resources it actually consumes.  That is an independent computation: the
     declaration comes from a symbolic max/sum over band expressions, this comes
     from a set of integers.  When they disagree, one of them is wrong, and the
     artifact says which.

   ⚠ ONE-SIDED ON PURPOSE.  Over-declaring is a BOUND and is accepted;
     under-declaring is a unit whose registers do not hold what its body writes.
     The forbidden direction is the one that gets reported. ────────────────── *)

type decl_report =
  { d_ok : bool; d_units : int; d_checked : int; d_notes : string list }

(** Which declared bound an access must respect.  ★ The four the owner named: data
    (the reusable resource), ancilla (everything the VM hands out), and the two
    classical registers. *)
type bcls = BData | BAnc | BC | BSyn

let bcls_name = function
  | BData -> "data" | BAnc -> "ancilla" | BC -> "c" | BSyn -> "syndrome"

let bcls_of_reg : Sys_ast.reg -> bcls = function
  | Sys_ast.RData | Sys_ast.RPatch -> BData
  | Sys_ast.RAnc | Sys_ast.RSurg | Sys_ast.RAncPatch -> BAnc
  | Sys_ast.RSyn -> BSyn

let bcls_of_creg : Sys_ast.creg -> bcls = function
  | Sys_ast.CRec | Sys_ast.CScratch -> BC
  | Sys_ast.CSyn | Sys_ast.CSeam -> BSyn
  | Sys_ast.CSrc _ -> invalid_arg "the source record register declares no bound"

let bound_of (t : Sys_ast.totals) : bcls -> idx = function
  | BData -> t.Sys_ast.t_data
  | BAnc -> t.Sys_ast.t_anc
  | BC -> t.Sys_ast.t_c
  | BSyn -> t.Sys_ast.t_syn

(** ★★ EVERY ACCESS IS INSIDE THE DECLARED BOUND.

    Owner: *"This enforces you check that all your access are within the index bound,
    and also enforce you follow your SSA rule."*

    That is the check, stated exactly: ground the unit — unroll every loop, expand
    every call, evaluate every index to an integer — and confirm each one is below
    what the header declares for its register.

    ⚠ THIS REPLACES A CHECK THAT COULD NOT FAIL.  The previous version compared the
      declaration against a COUNT of what the body consumed, and the declaration was
      itself computed by walking the body — two numbers derived from the same walk,
      which is not a check.  A BOUND is different in kind: `anc: 8` is a claim about
      every index in the unit, and an access at 9 refutes it.

    ⚠ AND IT IS THE SSA RULE TOO, WHICH IS WHY ONE NUMBER SUFFICES.  A unit that stays
      under a bound of `N` and never repeats an index (`check_ancillas`,
      `check_bits`) is a unit that uses exactly `N` distinct virtual resources.
      Neither half implies the other: bounded-with-reuse and unbounded-without-reuse
      are both possible, and both are refused. *)
let check_declared ?(file_params : string list = []) (f : Sys_ast.sys_file) (witness : env) : decl_report =
  let open Sys_ast in
  let notes = ref [] and units = ref 0 and checked = ref 0 in
  let gad nm = List.find_opt (fun (g : gadget) -> String.equal g.gname nm) f.gadgets in
  let unit_ (name : string) (decl : totals) (base : env) (p : prog) : unit =
    incr units;
    let seen : (string, unit) Hashtbl.t = Hashtbl.create 16 in
    (* ⚠⚠ THE BOUND WAS FOLDED ON EVERY ACCESS.  `fold (bound_of decl cls)` inside
       `hit` re-simplified the unit's declared total per hit — and the program's
       declared total is the same uncollected cursor tree §1a describes, so
       Shor spent over 400 s folding one constant 10^8 times.  Folded once per
       unit and register here; the test is unchanged. *)
    (* ★★★ **THE WITNESS IS SUBSTITUTED INTO THE DECLARED BOUND FIRST.**
                                                                 [2026-09-04]
       ⚠⚠⚠ WITHOUT IT THIS CHECK WAS INERT ON EVERY PARAMETRIC UNIT.  The
         accesses below are GROUNDED (`ev e st.sidx`) and the bound was not, so a
         header like `ancilla: W*18 + 243` stayed an `Add` node, `| Lit n` never
         matched, and the fallthrough `| _ -> ()` passed it — silently, on exactly
         the units whose bands are worth checking.  `Lookup` reported `INDEX
         BOUNDS OK` while its recursive callee wrote `ancilla[8685]` against a
         declaration that grounds to 261.
       ★ THE FALLTHROUGH IS KEPT for a bound still symbolic AFTER substitution —
         a parameter the witness does not name is genuinely ungrounded, and the
         stated rule ("skipped, not guessed") applies to that case and only that
         case. *)
    let bound =
      Array.map (fun c -> fold (subst_idx (List.map (fun (k, v) -> (k, Lit v)) base)
                                  (bound_of decl c)))
        [| BData; BAnc; BC; BSyn |]
    in
    let bound_of_cls = function BData -> bound.(0) | BAnc -> bound.(1) | BC -> bound.(2) | BSyn -> bound.(3) in
    let hit (cls : bcls) (i : int) (where : string) : unit =
      incr checked;
      match bound_of_cls cls with
      | Lit n when i >= n ->
          (* One note per (unit, register): a unit that overruns one bound usually
             overruns it thousands of times, and a thousand copies of one fact is
             not more information than one. *)
          let k = name ^ "/" ^ bcls_name cls in
          if not (Hashtbl.mem seen k) then begin
            Hashtbl.replace seen k ();
            notes :=
              Printf.sprintf "%s DECLARES %s: %d BUT ACCESSES %s[%d] at %s" name
                (bcls_name cls) n (bcls_name cls) i where
              :: !notes
          end
      (* A symbolic bound cannot be tested at one witness point without claiming more
         than the witness supports.  Skipped, not guessed. *)
      | _ -> ()
    in
    let rec walk ?(off = 0) ?(offp = 0) (o : offs) (e : env) (fuel : int) (path : string)
        (q : prog) : unit =
      match q with
      | Skip -> ()
      | Seq (a, b) -> walk ~off ~offp o e fuel path a; walk ~off ~offp o e fuel path b
      | ForRange (v, lo, hi, _, b) ->
          let l, h = trip_range e v lo hi in
          for i = l to h - 1 do
            walk ~off ~offp o ((v, i) :: e) fuel (Printf.sprintf "%s/%s=%d" path v i) b
          done
      | Guard (_, b) | GuardNot (_, b) -> walk ~off ~offp o e fuel (path ^ "/when") b
      | Case (sel, arms) -> (match List.assoc_opt (ev e sel) arms with
          | Some b -> walk ~off ~offp o e fuel (path ^ "/case") b | None -> ())
      | Call (nm, args, _) -> (
          if fuel <= 0 then call_depth nm
          else
            match gad nm with
            | None -> unknown_call nm
            | Some g ->
                let n = List.length g.gformals in
              if n <> List.length args then failwith ("SSA check: wrong call arity at `" ^ nm ^ "`");
                let e' =
                  List.init n (fun i -> (List.nth g.gformals i, ev e (List.nth args i))) @ witness
                in
                let off', offp' = call_anc_offsets off nm args e in
                walk ~off:off' ~offp:offp' (call_bit_offsets g args e o) e' (fuel - 1)
                  (path ^ "/" ^ nm) g.gbody)
      | Op op ->
          List.iter
            (fun (st : site) ->
              let cls = bcls_of_reg st.sreg in
              (* ⚠ THE CALL OFFSET APPLIES ONLY TO VIRTUAL RESOURCE.  Data is addressed
                 globally — a gadget's `data[a*9]` is an absolute wire, which is why
                 `dbase` is a formal and not a base. *)
              let base = (if cls = BData then 0 else anc_off off offp st.sreg) in
              hit cls (natural_add base (ev e st.sidx)) path;
              (* ⚠ AND ITS LAST QUBIT.  A block's base can sit inside the declaration while its
                 top runs past it; testing only the base is testing the half that never fails. *)
              (match st.shi with
               | Some h -> hit cls (natural_add base (ev e h)) path
               | None -> ()))
            (op.sites @ op.consumes);
          List.iter
            (fun (b : rec_band) ->
              let cls = bcls_of_creg b.rreg in
              let w = ev e b.rlen in
              let bse = natural_add (match b.rreg with CRec -> o.o_rec | _ -> o.o_syn) (ev e b.rbase) in
              if w > 0 then hit cls (natural_add bse (w - 1)) path)
            (measured (op.writes @ op.reads))
    in
    try walk no_offs base 64 name p
    with Failure m -> notes := (Printf.sprintf "WALK ABORTED in %s - %s" name m) :: !notes
  in
  List.iter
    (fun (g : gadget) ->
      unit_ ("gadget " ^ g.gname) g.gtotals (gadget_env ~params:file_params g.gformals witness) g.gbody)
    f.gadgets;
  if f.body <> Skip then unit_ "program" f.ftotals witness f.body;
  let cap = cap_notes in
  { d_ok = !notes = []; d_units = !units; d_checked = !checked
  ; d_notes = cap 5 (List.rev !notes) }

let decl_report_pretty (r : decl_report) : string =
  if r.d_ok then
    Printf.sprintf "INDEX BOUNDS OK - %d unit(s), %d accesses all inside their declaration"
      r.d_units r.d_checked
  else if only_aborts r.d_notes then
    (* ★ INCONCLUSIVE IS NOT VIOLATED (§4).  No access walked was outside its
       declaration; the units the walk did not finish are named by the aborts. *)
    Printf.sprintf
      "INDEX BOUNDS INCONCLUSIVE - %d unit(s), %d accesses inside their declaration (the walk did not complete)
      %s"
      r.d_units r.d_checked (String.concat "
      " r.d_notes)
  else
    Printf.sprintf "INDEX BOUNDS VIOLATED - %d unit(s), %d accesses\n      %s" r.d_units
      r.d_checked (String.concat "\n      " r.d_notes)

(** ★ NEGATIVE CONTROL.  An access one past the declaration must go RED, the same
    access inside it GREEN, and a generous declaration GREEN — the check is a BOUND,
    and one that also rejected a roomy declaration would be enforcing a different
    rule than the one stated. *)
let negative_control_declared () : string =
  let open Sys_ast in
  let anc i = { sreg = RAnc; sidx = Lit i; shi = None; spauli = None } in
  let body hi =
    seq_all
      [ Op (mk (RequestAncilla (Lit 1)) ~at:(Lit 0) ~sites:[ anc 0 ])
      ; Op (mk (Gate1q "H") ~at:(Lit 1) ~sites:[ anc hi ]) ]
  in
  let mk_file (declared : int) (hi : int) : sys_file =
    let t = { t_data = Lit 0; t_anc = Lit declared; t_c = Lit 0; t_syn = Lit 0 } in
    { mhdr = []; mblock = []; sblock = []; params = []; witness = []
    ; gadgets = [ { gname = "g"; gformals = []; gspan = Lit 0; gbody = body hi; gtotals = t } ]
    ; body = Skip; ftotals = t }
  in
  let inside = check_declared (mk_file 4 3) [] in
  let over = check_declared (mk_file 4 4) [] in
  let roomy = check_declared (mk_file 99 3) [] in
  Printf.sprintf
    "NEGATIVE CONTROL (index bounds)\n  declares 4, touches 3 -> %s\n  declares 4, touches 4 -> %s\n  declares 99, touches 3-> %s\n  => %s"
    (if inside.d_ok then "GREEN" else "RED (WRONG)")
    (if over.d_ok then "GREEN (WRONG)" else "RED")
    (if roomy.d_ok then "GREEN" else "RED (WRONG - a bound may be generous)")
    (if inside.d_ok && (not over.d_ok) && roomy.d_ok then
       "an access one past the declaration is caught; a roomy bound is allowed"
     else "BROKEN CHECKER")
