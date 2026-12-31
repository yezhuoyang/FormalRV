(* L2b: every call of a round helper names one block (`local-rounds`). *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Listing_walk
open Round_helper_check
open Helper_check

(* L2b: `local-rounds`: every call of a round helper that uses the exemption names one block

   With `local-rounds`, a round helper's gates on `dbase + i` (i < n) may go unrouted, which is
   sound only when the window [b, b + n) its call names, b the block argument and n the size
   of the helper's code (never a frame width), is exactly one block of that code.

   Which helpers.  A round helper whose every check is a face of one planar patch of its block
   (Expand_checks.local_round, read here from the declaration and the helper's phase) and whose listing body has a two-qubit gate that L1 passes
   by the exemption and not by a route (`walk_line`'s `on_exempt`: read from the listing).  A
   helper whose every gate has its route is not exempt, and its calls are not read here.

   What is proved, for every call of such a helper, under the facts of the loops and dispatch
   arms around it and the unit's carried `requires` (its unquantified comparisons; for a data
   call they do not prove, also its quantified conjuncts `∀ v < h . x REL y`, each at the binders
   of the loops around the call whose trips are proved below h, and then the cases of the
   truncated subtractions in those loops' bounds, a loop bound `min(K, E)` being printed so):
     - a data-register helper: for a data family F of the helper's code, base(F) its offset
       in the `.qec` program layout (the earlier families' counts times their codes' sizes,
       as `Qec_families.admit` lays them out) and count(F) its declared count,
         b - base(F) = n * P,   base(F) <= b,   b + n <= base(F) + n * count(F),
       that is b = base(F) + k * n with 0 <= k < count(F) ("inside the family's extent").
       In a layout whose data families all have the helper's code, when the last bound is not
       proved: a window proved to end past the register (b + n > n * the sum of the counts)
       is refused; otherwise the first two are still required and the call is counted apart
       ("aligned only": b = k * n at a block boundary of the single-code data register;
       that k is below the register's block count is not proved here).  For that verdict
       two more facts are required and proved: the listing's program header prints a data
       width equal to n * the sum of the counts, and the calling gadget's header prints a
       data frame not above it (the VM bounds data operands by those printed widths);
     - a logical-ancilla helper: the calling unit holds the window as one encoded block:
         (a) the helper's code is the file's code (the code of every logical-ancilla block,
             Expand_env.code_of_family), and a request the listing declares as a block
             (`request_ancilla ... patch`: one site carrying the patch tag, which P3 puts
             on a maintained logical-ancilla block and on nothing else), in a scope around
             the call, of a range [r, r + c)
             with c = n * Q, b - r = n * P, r <= b, b + n <= r + c, complete (its reset) by
             the call's start; or the batches of such a request, each tagged;
         (b) every operation that may give ancillas back is apart from the window in space,
             or starts after the call's last end, or ends before that request starts: every
             `release_ancilla` of the unit (whatever its site tag; one that prints no
             ancilla site may give back anything), every operation with a `consumes` list
             or a workspace (`with ...`: it is allocated over its range), and every call (the ranges its callee may release, read from
             the callee's body; a callee that is not summarized may release anything), in
             the call's own trip of the loops they share and in every earlier and later trip
             of each of them.  A release is one node of the listing: nothing is skipped by
             comparing operands.
   A unit that rebinds a name in scope (a loop binder that is a formal, a parameter or an
   enclosing binder) proves nothing: the facts are read by name.  Every name L2b makes itself
   (a renamed binder, a trip, a step) has the reserved form rv_l2b...; a unit in which any
   name has that form proves nothing either, so a made name cannot meet a name of the unit.  The same holds for the whole listing: L2b
   reads callees' headers and bodies, so a reserved name anywhere in the listing (any unit's
   header, binder or numeric field) makes every call unproved.
   Whatever is not proved is reported in `rb_unproved`, by helper; the caller refuses, or
   compiles that helper with its routes (Sysc.compile).  Nothing is listed and accepted.

   P, Q are integer polynomials over the listing's atoms: the normal form of a difference
   (`Sysc_prove.poly`, split on its undecided truncated subtractions by `Sysc_prove.prove`)
   has every coefficient divisible by n in every case; the bounds are `Sysc_prove.geq`.
   Times: an operation in trip v of a loop runs at its printed time plus the periods (or the
   declared steps) of the earlier trips; the loops two operations share have the same trip.
   Read from the listing and the `.qec`'s declarations alone (not from P2's block_base, nor
   from K6's comparison with the ASC). *)
(* The data register the `.qec` declares: the sum over the program's data families, in their
   declaration order, of count times the size of the family's code (Qec_families.admit's
   layout: contiguous from 0). *)
let data_layout_total (q : Qec_ast.qec_file) : idx =
  List.fold_left (fun acc -> function
    | Qec_ast.FFam (ty, count, name) when name <> "LogicalAncilla" ->
        (match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
         | Some b -> fold (Add (acc, Mul (count, Lit b.Code.n)))
         | None -> refusal "the program family `%s` has the undeclared code `%s`" name ty)
    | _ -> acc) (Lit 0) q.Qec_ast.prog_formals

(* The listing's program header prints exactly that width (equal at every valuation). *)
let header_data_width_is_layout (q : Qec_ast.qec_file) (f : S.sys_file) : bool =
  let w = fold f.S.ftotals.S.t_data and total = data_layout_total q in
  (match lit_diff w total with Some d -> d = 0 | None -> false) || Sysc_prove.equal w total

type round_block_counts =
  { rb_data_extent : int     (* data calls inside a data family's extent: b = base + k*n, 0 <= k < count *)
  ; rb_data_aligned : int    (* data calls block-aligned only, in a data register of the helper's code alone *)
  ; rb_held : int            (* logical-ancilla calls on one encoded block the unit holds *)
  ; rb_routed : int          (* calls of planar round helpers that route every gate: not exempt, not read *)
  ; rb_unproved : (string * string) list   (* (helper, the first call of it that is not proved) *)
  ; rb_partial : bool }      (* only the named units were read (a tool): never an acceptance *)

(* Does round helper [g]'s listing body use the exemption?  L1's own walk of it with the
   exemption allowed: a gate it passes without a completed route.  A body the walk refuses
   counts as using it (L1 refuses it too).  A helper with a check that is not a face of one
   planar patch of its block never does. *)
let uses_exemption ~(machine : M.t) ~(code : Code.block) (f : S.sys_file) (g : S.gadget) : bool =
  Expand_env.is_round_helper g.S.gname && Expand_checks.local_round code g.S.gname &&
  let used = ref false in
  (try walk_line ~local:(round_local ~local_rounds:true code g.S.gname) ~on_exempt:(fun () -> used := true)
         machine g.S.gname (flatten g.S.gname (Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g)) (fun _ -> ())
   with Refusal _ -> used := true);
  !used

(* A name L2b makes for a loop, new where it is put: [base], or the first of `base_2`, `base_3`,
   ... that no expression of [among] mentions ([not_new] counts the times [base] was taken).  Two
   trips of a loop, or two statements' copies of one loop, under one name would be one variable
   to the prover, which would then prove them apart from nothing: the name is tested, not
   assumed. *)
let made_name (not_new : int ref) (base : string) (among : idx list) : string =
  let mentioned n = List.exists (fun e -> List.mem n (Sysc_ir.expr_vars e)) among in
  if not (mentioned base) then base else begin
    incr not_new;
    let rec next k = let n = Printf.sprintf "%s_%d" base k in if mentioned n then next (k + 1) else n in
    next 2
  end

(* `div-blocks`: a block argument (x / m) * n, in a family of [count] blocks of size n at base 0, is
   one of its blocks when x < count * m: x / m < count, so its window [(x / m) * n, (x / m + 1) * n)
   is block-aligned and inside the family.  The prover cannot reach this through the quotient.
   A logical index read through the logicals per block (a yoked stream-in: the logical at `base + k`
   of a block of 194, Gidney2025 F30). *)
let div_blocks = ref false

(* `site-blocks`: L2b also reads a formal every call of its gadget passes one literal (G25 F30) *)
let site_blocks = ref false
let divided_block ~(geq : idx -> idx -> bool) ~(n : int) (b : idx) (base : idx) (count : idx) : bool =
  !div_blocks && fold base = Lit 0
  && (match fold b with
      | Mul (Div (x, Lit m), Lit k) | Mul (Lit k, Div (x, Lit m)) when k = n && m > 0 ->
          geq (Mul (count, Lit m)) (Add (x, Lit 1))
      | _ -> false)

let round_blocks ?(only : string list option) ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) : round_block_counts =
  let data_extent = ref 0 and data_aligned = ref 0 and held = ref 0 and routed = ref 0 in
  let failed : (string * string) list ref = ref [] in
  (* SYSC_L2B_ALL=1 (diagnosis): every call that is not proved is printed, and the calls of a
     helper are read on after its first failure.  The verdict is the same: `rb_unproved` keeps the
     first failure of each helper.  The four counts are not those of a normal run after a failure
     (the later calls of that helper are read and counted); such a pass is never accepted. *)
  let diag_all = Sys.getenv_opt "SYSC_L2B_ALL" = Some "1" in
  let fail (helper : string) fmt =
    Printf.ksprintf (fun m -> if diag_all then prerr_endline ("[l2b all] " ^ m);
      if not (List.mem_assoc helper !failed) then failed := (helper, m) :: !failed) fmt in
  let trace = Sys.getenv_opt "SYSC_L2B_TRACE" = Some "1" in
  let c0 = Sysc_prove.empty () in
  (* the facts a >= b as a context: their normal forms in the empty context, and again in that
     context (where a subtraction the facts decide is exact, as it is in a goal); every fact of
     the second kind holds wherever the first ones do *)
  let st_ctx = ref 0.0 and st_n = ref 0 and st_geq = Array.make 4 0.0 and st_gn = Array.make 4 0 in
  (* [again]: one more reading of the facts under the context so far (a fact about `(a - b) - c`
     is exact only under a context that already reads the fact deciding `a - b` exactly) *)
  let mk_ctx ?(again = false) (facts : (idx * idx) list) : Sysc_prove.ctx =
    let t0 = Unix.gettimeofday () in incr st_n;
    Fun.protect ~finally:(fun () -> st_ctx := !st_ctx +. Unix.gettimeofday () -. t0) @@ fun () ->
    let seen = Hashtbl.create 16 in
    let add c p =
      let k = Sysc_prove.pkey p in
      if Sysc_prove.nonneg p || Hashtbl.mem seen k then c else (Hashtbl.replace seen k (); Sysc_prove.extend c p) in
    let under base c = List.fold_left (fun c (a, b) -> add c (Sysc_prove.psub (Sysc_prove.poly base a) (Sysc_prove.poly base b))) c facts in
    let c1 = under c0 c0 in
    let c2 = under c1 c1 in
    if again then under c2 c2 else c2 in
  let with_flag (r : bool ref) (v : bool) (k : unit -> bool) =
    let saved = !r in r := v; Fun.protect ~finally:(fun () -> r := saved) k in
  (* a - b a literal >= 0: as exact linear forms, or as the prover's normal forms in the empty
     context (which identify sums and products the printer spells differently) *)
  let lit_ge (a : idx) (b : idx) : bool =
    match lit_diff a b with
    | Some d -> d >= 0
    | None ->
        let d = Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b) in
        Sysc_prove.Mono.for_all (fun m _ -> m = []) d && Sysc_prove.nonneg d in
  (* a >= b with no proof search: the normal form of a - b has no negative coefficient (every
     atom is a natural number) *)
  let plain_ge (a : idx) (b : idx) : bool =
    lit_ge a b || Sysc_prove.nonneg (Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b)) in
  (* a literal lower bound of an expression: the constant of its normal form when no
     coefficient is negative (every atom is a natural number) *)
  let lower (e : idx) : int =
    let p = Sysc_prove.poly c0 (fold e) in
    if Sysc_prove.nonneg p then (match Sysc_prove.Mono.find_opt [] p with Some k -> k | None -> 0) else 0 in
  (* the costly facts only for a small goal without sums (their nested proofs grow with the
     sums' bodies: a time over table-driven trips) *)
  let small (a : idx) (b : idx) : bool =
    let d = Sysc_prove.psub (Sysc_prove.poly c0 a) (Sysc_prove.poly c0 b) in
    Sysc_prove.Mono.cardinal d <= 16
    && Sysc_prove.Mono.for_all (fun m _ -> List.for_all (fun k -> not (String.length k > 4 && String.sub k 0 4 = "{sum")) m) d in
  let rec reads_pow (e : idx) : bool = match e with
    | Pow _ -> true
    | Lit _ | Var _ -> false
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) -> reads_pow a || reads_pow b
    | Arr (_, a) | TableMax (_, a) -> reads_pow a
    | IfLt (a, b, c, d) -> reads_pow a || reads_pow b || reads_pow c || reads_pow d
    | RecBand (a, b, c) -> reads_pow a || reads_pow b || reads_pow c
    | Sum (_, n, b) -> reads_pow n || reads_pow b in
  (* a >= b in a context, by tiers: the prover, plainly; then with every truncated subtraction
     kept a natural atom; then with its costly facts, and for a goal that reads a power of two
     once more with a fact times `2^e - 1` (`Sysc_prove.pow_products`: blocks laid out in k rows
     of `2^(k-1) - 1`, Gidney2025's `powerProductRelease`).  In the empty context, the prover's
     own retry *)
  let tiers (c : Sysc_prove.ctx) : (idx -> idx -> bool) list =
    if c == c0 then
      [ (fun a b -> Sysc_prove.geq a b)
      ; (fun a b -> small a b && with_flag Sysc_prove.strong true (fun () -> Sysc_prove.geq a b)) ]
    else
      [ (fun a b -> Sysc_prove.geq ~ctx:c a b)
      ; (fun a b -> with_flag Sysc_prove.use_monus_facts false (fun () -> Sysc_prove.geq ~ctx:c a b))
      ; (fun a b -> small a b && with_flag Sysc_prove.strong true (fun () ->
            Sysc_prove.geq ~ctx:c a b
            || ((reads_pow a || reads_pow b)
                && with_flag Sysc_prove.pow_products true (fun () -> Sysc_prove.geq ~ctx:c a b)))) ] in
  (* one of the goals a >= b, each in its context, at tier k *)
  let run (goals : (Sysc_prove.ctx * idx * idx) list) (k : int) : bool =
    List.exists (fun (c, a, b) -> match List.nth_opt (tiers c) k with
      | Some f -> let t0 = Unix.gettimeofday () in let r = f a b in
          st_geq.(k) <- st_geq.(k) +. Unix.gettimeofday () -. t0; st_gn.(k) <- st_gn.(k) + 1; r
      | None -> false) goals in
  let any_geq (goals : (Sysc_prove.ctx * idx * idx) list) : bool =
    List.exists (fun (_, a, b) -> lit_ge a b) goals || List.exists (run goals) [ 0; 1; 2 ] in
  let geq (c : Sysc_prove.ctx) (a : idx) (b : idx) : bool = any_geq [ (c, a, b) ] in
  (* time per kind of attempt (SYSC_L2B_STATS) *)
  let st_kind : (string, int * float) Hashtbl.t = Hashtbl.create 16 in
  let kind (k : string) (f : unit -> bool) : bool =
    let t0 = Unix.gettimeofday () in
    let r = f () in
    let n, s = Option.value ~default:(0, 0.0) (Hashtbl.find_opt st_kind k) in
    Hashtbl.replace st_kind k (n + 1, s +. Unix.gettimeofday () -. t0); r in
  (* the cheap attempts on a disjunction of goals, then the costly ones: in the full context
     and in the loops' facts alone (a smaller pool, within which the prover multiplies facts by
     atoms: `d*2^k >= 2^k` from d >= 1) *)
  let quick (goals : (Sysc_prove.ctx * idx * idx) list) : bool =
    List.exists (fun (_, a, b) -> lit_ge a b) goals || run goals 0 in
  (* the same, and which goal it proved (the same goals are put, in the same order) *)
  let quick_which (goals : (Sysc_prove.ctx * idx * idx) list) : int option =
    let find f = let rec go i = function [] -> None | g :: r -> if f g then Some i else go (i + 1) r in go 0 goals in
    match find (fun (_, a, b) -> lit_ge a b) with
    | Some i -> Some i
    | None -> find (fun g -> run [ g ] 0) in
  (* Space: an operation's range is above a window or below it, two goals of which one is asked
     for.  The side the operation was last proved on (the operation and the trip case; else the
     side of the attempt before) is put first: a goal that fails costs a search, one that holds
     does not, and the disjunction of the two has the same value in either order. *)
  let side_of : (int * string, bool) Hashtbl.t = Hashtbl.create 256 and side_last = ref false in
  let deep (goals : Sysc_prove.ctx -> (Sysc_prove.ctx * idx * idx) list) (ctx : Sysc_prove.ctx) (lean : Sysc_prove.ctx Lazy.t) : bool =
    run (goals ctx) 1
    || (let l = Lazy.force lean in run (goals l) 0 || run (goals l) 1 || run (goals l) 2)
    || run (goals ctx) 2 in
  (* a - b = n * P at every valuation the context allows, P an integer polynomial *)
  let congruent (c : Sysc_prove.ctx) (n : int) (a : idx) (b : idx) : bool =
    let a = fold a and b = fold b in
    (match lit_diff a b with Some d -> d mod n = 0 | None -> false)
    || Sysc_prove.prove ~depth:4 c (fun c ->
         let d = Sysc_prove.psub (Sysc_prove.poly c a) (Sysc_prove.poly c b) in
         (Sysc_prove.Mono.for_all (fun _ k -> k mod n = 0) d, [ d ])) in
  (* a goal in the context, else at every valuation (a fact the context adds can decide a
     subtraction into a form the prover relates less well: `2^(d - 1 + 1)` against
     `2*2^(d - 1)` where d >= 1) *)
  let geq' ctx a b = geq ctx a b || (ctx != c0 && geq c0 a b) in
  let congruent' ctx k a b = congruent ctx k a b || (ctx != c0 && congruent c0 k a b) in
  (* two expressions equal at every valuation: folded to one literal, or by the prover *)
  let same (a : idx) (b : idx) : bool =
    (match lit_diff (fold a) (fold b) with Some d -> d = 0 | None -> false) || Sysc_prove.equal a b in
  (* the data families in the program's declaration order (Qec_families.admit's layout):
     (code name, base, count) *)
  let families =
    let offset = ref (Lit 0) in
    List.filter_map (function
      | Qec_ast.FFam (ty, count, name) when name <> "LogicalAncilla" ->
          (match List.find_opt (fun (b : Code.block) -> b.Code.name = ty) q.Qec_ast.codes with
           | Some b ->
               let base = !offset in
               offset := fold (Add (base, Mul (count, Lit b.Code.n)));
               Some (ty, base, count)
           | None -> refusal "the program family `%s` has the undeclared code `%s`" name ty)
      | _ -> None) q.Qec_ast.prog_formals in
  let gadgets : (string, S.gadget) Hashtbl.t = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace gadgets g.S.gname g) f.S.gadgets;
  let gadget (callee : string) : S.gadget = match Hashtbl.find_opt gadgets callee with
    | Some g -> g
    | None -> refusal "a call of `%s`, which the listing does not define" callee in
  let bodies : (string, S.prog) Hashtbl.t = Hashtbl.create 64 in
  let body_of (g : S.gadget) : S.prog = match Hashtbl.find_opt bodies g.S.gname with
    | Some b -> b
    | None -> let b = Sys_census.gadget_body_for_export ~gadgets:f.S.gadgets g in Hashtbl.replace bodies g.S.gname b; b in
  (* a callee's formals bound to a call's arguments *)
  let bind (g : S.gadget) (args : idx list) : (string * idx) list =
    if List.length g.S.gformals <> List.length args then
      refusal "a call of `%s` passes %d arguments for %d formals" g.S.gname (List.length args) (List.length g.S.gformals);
    List.combine g.S.gformals args in
  let span_at (callee : string) (args : idx list) : idx =
    let g = gadget callee in fold (subst_idx (bind g args) g.S.gspan) in
  (* A formal every call of its gadget passes one literal, as an equality (G25 F30: a call that the streaming pass
     moved into a hot family, `cx(2, 4, 1) @ shift(4)`, names its window through its formals and its data base).
     A gadget runs only through its calls (`S.Call`, the listing's one way of running a gadget), so the fact holds
     wherever the unit runs; a gadget with no call reads none. *)
  let site_values : (string, (string * idx) list) Hashtbl.t Lazy.t = lazy begin
    let sites : (string, idx list) Hashtbl.t = Hashtbl.create 64 in
    let rec walk = function
      | S.Skip | S.Op _ -> ()
      | S.Seq (a, b) -> walk a; walk b
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> walk b
      | S.Case (_, arms) -> List.iter (fun (_, b) -> walk b) arms
      | S.Call (n, args, _) -> Hashtbl.add sites n (List.map fold args) in
    walk f.S.body;
    List.iter (fun (g : S.gadget) -> walk g.S.gbody) f.S.gadgets;
    let values = Hashtbl.create 64 in
    List.iter (fun (g : S.gadget) ->
        match Hashtbl.find_all sites g.S.gname with
        | [] -> ()
        | calls ->
            let fixed = List.filteri (fun i _ -> i < List.length g.S.gformals) g.S.gformals
              |> List.mapi (fun i x -> (i, x))
              |> List.filter_map (fun (i, x) ->
                  match List.map (fun args -> List.nth_opt args i) calls with
                  | Some (Lit v) :: rest when List.for_all (( = ) (Some (Lit v))) rest -> Some (x, Lit v)
                  | _ -> None) in
            Hashtbl.replace values g.S.gname fixed) f.S.gadgets;
    values end in
  (* a unit's carried precondition: its unconditional comparisons, as facts a >= b *)
  let requires_of (name : string) : (idx * idx) list =
    (if not !site_blocks then [] else
     List.concat_map (fun (x, v) -> [ (Var x, v); (v, Var x) ])
       (Option.value ~default:[] (Hashtbl.find_opt (Lazy.force site_values) name)))
    @
    match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) q.Qec_ast.gadgets with
    | None -> []
    | Some g -> List.concat_map (fun (cl : Requires.clause) -> match cl with
        | { Requires.qvars = []; premise = []; disj = [ a ] } ->
            let x = a.Requires.lhs and y = a.Requires.rhs in
            (match a.Requires.rel with
             | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
             | Requires.Le -> [ (y, x) ]
             | Requires.Eq -> [ (y, x); (x, y) ]
             | Requires.Ne -> [])
        | _ -> []) g.Qec_ast.grequires in
  (* a unit's quantified conjuncts with no premise and one comparison, `∀ v_1 < h_1 . ... . x REL y`:
     instantiated at the loops around a call (`instances`, in `calls` below) *)
  let quantified_of (name : string) : Requires.clause list =
    (* only sums, products, differences, quotients, remainders and powers of names and literals: a
       conjunct that reads a bounded sum is not instantiated (the substitution does not rename a
       sum's binder, so a term named like it would be captured), nor one with a table read *)
    let rec plain = function
      | Lit _ | Var _ -> true
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> plain a && plain b
      | _ -> false in
    match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) q.Qec_ast.gadgets with
    | None -> []
    | Some g -> List.filter (fun (cl : Requires.clause) ->
        cl.Requires.qvars <> [] && cl.Requires.premise = []
        && (match cl.Requires.disj with
            | [ a ] -> plain a.Requires.lhs && plain a.Requires.rhs
            | _ -> false)
        && List.for_all (fun (_, bound) -> plain bound) cl.Requires.qvars) g.Qec_ast.grequires in
  (* the helpers whose listing body uses the exemption *)
  let exempt : (string, bool) Hashtbl.t = Hashtbl.create 8 in
  let exempt_helper (callee : string) : bool = match Hashtbl.find_opt exempt callee with
    | Some r -> r
    | None -> let r = uses_exemption ~machine ~code f (gadget callee) in Hashtbl.replace exempt callee r; r in
  let anc (s : S.site) = match s.S.sreg with S.RAnc | S.RAncPatch -> true | _ -> false in
  (* the listing's declaration of an encoded block: a request or release of one site that
     carries the patch tag (printed `patch`, Sys_lines.op_line) *)
  let tagged (o : S.op) = match o.S.sites with [ { S.spauli = Some _; _ } ] -> true | _ -> false in
  (* the ancilla ranges [lo, lo + len) an operation gives back: a release's site and count,
     and the sites of a `consumes` list *)
  let gives_back (o : S.op) : (idx * idx) list =
    let width (s : S.site) = match s.S.shi with None -> Lit 1 | Some h -> fold (Add (Sub (h, s.S.sidx), Lit 1)) in
    (match o.S.kind with
     | S.ReleaseAncilla count ->
         List.concat_map (fun (s : S.site) -> if not (anc s) then [] else
           (s.S.sidx, count) :: (match s.S.shi with
             | Some h when lit_diff (Add (h, Lit 1)) (Add (s.S.sidx, count)) <> Some 0 -> [ (s.S.sidx, width s) ]
             | _ -> [])) o.S.sites
     | _ -> [])
    @ List.filter_map (fun (s : S.site) -> if anc s then Some (s.S.sidx, width s) else None) (o.S.consumes @ o.S.work) in
  (* a release that prints no ancilla site: which ancillas it gives back is not read *)
  let gives_anything (o : S.op) : bool = match o.S.kind with
    | S.ReleaseAncilla _ -> not (List.exists anc o.S.sites)
    | _ -> false in
  (* the printed site [sidx : shi] is exactly [count] qubits wide (N3) *)
  let site_is (s : S.site) (count : idx) : bool = match s.S.shi with
    | Some h -> same (Add (h, Lit 1)) (Add (s.S.sidx, count))
    | None -> same count (Lit 1) in
  let loop_facts v lo hi = [ (Var v, lo); (hi, Add (Var v, Lit 1)) ] in
  let arm_facts sel k =
    [ (sel, Lit k); (Lit k, sel) ]
    @ (match fold sel, k with
       | Sub (Lit 1, Sub (Lit 1, x)), 1 -> [ (x, Lit 1) ]
       | Sub (Lit 1, Sub (Lit 1, x)), 0 -> [ (Lit 0, x) ]
       | _ -> []) in
  (* What a call may give back: per unit, ranges [lo, hi) over its formals.
     Every range the unit's body gives back (its releases and `consumes`, and its callees'
     ranges at their arguments) is either `f + k .. f + k'` for a formal f and literals, kept
     per formal, or is proved inside the unit's own ancilla frame [rv_anc, its header's
     ancilla extent).  A unit that calls itself gives back inside its frame alone, by
     induction on the depth of its calls: every range of its body, and the frame of every
     self call at its arguments, is proved inside the frame.  None: not summarized (a unit
     without a frame that needs one, a range not proved inside it, a cycle of several units,
     a rebound name). *)
  let summaries : (string, (idx * idx) list option) Hashtbl.t = Hashtbl.create 16 in
  let rec summary (stack : string list) (name : string) : (idx * idx) list option =
    match Hashtbl.find_opt summaries name with
    | Some s -> s
    | None when List.mem name stack -> None
    | None ->
        let g = gadget name in
        let formals = g.S.gformals in
        let frame = if List.mem Sysc_alloc.frame_anc formals
          then Some (Var Sysc_alloc.frame_anc, g.S.gtotals.S.t_anc) else None in
        let unknown = ref false and self = ref false in
        let need : ((idx * idx) list * idx * idx) list ref = ref [] in
        let rec walk scope facts = function
          | S.Skip -> ()
          | S.Seq (a, b) -> walk scope facts a; walk scope facts b
          | S.Op o ->
              if gives_anything o then unknown := true;
              List.iter (fun (lo, len) -> need := (facts, lo, fold (Add (lo, len))) :: !need) (gives_back o)
          | S.ForRange (v, lo, hi, _, b) ->
              if List.mem v scope then unknown := true;
              walk (v :: scope) (loop_facts v lo hi @ facts) b
          | S.Guard (_, b) | S.GuardNot (_, b) -> walk scope facts b
          | S.Case (sel, arms) -> List.iter (fun (k, b) -> walk scope (arm_facts sel k @ facts) b) arms
          | S.Call (h, args, _) when h = name ->
              self := true;
              (match frame with
               | Some (lo, hi) -> let env = bind g args in need := (facts, subst_idx env lo, subst_idx env hi) :: !need
               | None -> unknown := true)
          | S.Call (h, args, _) ->
              (match summary (name :: stack) h with
               | None -> unknown := true
               | Some hs -> let env = bind (gadget h) args in
                   List.iter (fun (lo, hi) -> need := (facts, subst_idx env lo, subst_idx env hi) :: !need) hs) in
        walk (formals @ f.S.params) [] (body_of g);
        let result =
          if !unknown then None else begin
            let per : (string, int * int) Hashtbl.t = Hashtbl.create 4 in
            let direct (_, lo, hi) =
              if !self then false else
              match List.find_map (fun fm -> match lit_diff lo (Var fm), lit_diff hi (Var fm) with
                  | Some a, Some z -> Some (fm, a, z) | _ -> None) formals with
              | Some (fm, a, z) ->
                  let a0, z0 = Option.value ~default:(a, z) (Hashtbl.find_opt per fm) in
                  Hashtbl.replace per fm (min a a0, max z z0); true
              | None -> false in
            let rest = List.filter (fun x -> not (direct x)) !need in
            let hulls = Hashtbl.fold (fun fm (a, z) acc -> (fold (Add (Var fm, Lit a)), fold (Add (Var fm, Lit z))) :: acc) per [] in
            if rest = [] then Some hulls else
            match frame with
            | None -> None
            | Some (flo, fhi) ->
                let req = requires_of name in
                let ctxs : ((idx * idx) list * Sysc_prove.ctx) list ref = ref [] in
                let ctx_of facts = match List.find_opt (fun (k, _) -> k == facts) !ctxs with
                  | Some (_, c) -> c
                  | None -> let c = mk_ctx (facts @ req) in ctxs := (facts, c) :: !ctxs; c in
                if List.for_all (fun (facts, lo, hi) ->
                    let c = ctx_of facts in geq' c lo flo && geq' c fhi hi) rest
                then Some ((flo, fhi) :: hulls) else None
          end in
        if trace then Printf.eprintf "[l2b] what `%s` may give back: %s\n%!" name (match result with
          | None -> "not summarized"
          | Some hs -> "[" ^ String.concat "; " (List.map (fun (lo, hi) -> pp lo ^ " .. " ^ pp hi) hs) ^ "]");
        Hashtbl.replace summaries name result; result in
  (* N5: a name of L2b's reserved form anywhere in the listing: a file parameter, the program
     header, and of every gadget its formals, its header's frame and span, its loop binders,
     and every numeric field of its body (times, counts, sites, workspaces, record bands, loop
     bounds and periods, selectors, call arguments: Sys_ast.map_indices visits them all).  L2b
     reads callees' spans, frames and bodies, so the guard is on the whole listing: with such
     a name no unit proves anything. *)
  let listing_reserved : string option =
    let hit = ref None in
    let name v = if !hit = None && Expand_env.has_prefix "rv_l2b" v then hit := Some v in
    let ex (e : idx) = List.iter name (Sysc_ir.expr_vars e) in
    let rec binders = function
      | S.ForRange (v, _, _, _, b) -> name v; binders b
      | S.Seq (a, b) -> binders a; binders b
      | S.Guard (_, b) | S.GuardNot (_, b) -> binders b
      | S.Case (_, arms) -> List.iter (fun (_, b) -> binders b) arms
      | _ -> () in
    let unit_names (formals : string list) (tot : S.totals) (span : idx) (body : S.prog) =
      List.iter name formals;
      List.iter ex [ tot.S.t_data; tot.S.t_anc; tot.S.t_c; tot.S.t_syn; span ];
      binders body;
      ignore (S.map_indices (fun e -> ex e; e) body) in
    List.iter name f.S.params;
    List.iter (fun (g : S.gadget) -> unit_names g.S.gformals g.S.gtotals g.S.gspan g.S.gbody) f.S.gadgets;
    unit_names [] f.S.ftotals (Lit 0) f.S.body;
    !hit in
  (* B3: the listing's program header prints the data width of the `.qec` layout *)
  let header_ok = lazy (header_data_width_is_layout q f) in
  let layout_total = lazy (data_layout_total q) in
  (* The names L2b makes are numbered by the loop they stand for (its node in the unit, `F.Loop`):
     another statement's binder renamed apart `rv_l2br<node>_<binder>`, a loop's two trips
     `rv_l2bw<node>` and `rv_l2bd<node>`, the binder of the sum of a loop's steps
     `rv_l2bstep<node>`.  A node is a unit's own count, so the names made in a unit do not depend
     on the units read before it (numbered by a counter over the whole listing, an atom's
     number, and with it its place in the prover's order of atoms, would move with the order of
     reading), and the same two statements get the same facts every time they are compared.
     In one attempt a loop is renamed at most once (the call's own copy keeps the listing's
     binder) and has one pair of trips, and the listing has no name of these forms (B1), so the
     names are new where they are put: `made_name` tests that against the facts and scopes they
     join and takes another name if not ([not_new] counts it, printed with SYSC_L2B_STATS beside
     the names made: 0 on every listing so far).  A count above 0 is not an error: the attempt
     goes on under the other name, and the count shows a loop renamed twice in one attempt.  No
     table here or in the prover is keyed by a made name with a value its facts decide: `apart`,
     `lates`, `prefix_ctxs` and `instance_memo` are keyed by nodes, a context's memo is its own,
     and the prover's atom tables are functions of their keys. *)
  let made_names = ref 0 and not_new = ref 0 in
  let made base among = incr made_names; made_name not_new base among in
  let fact_exprs (facts : (idx * idx) list) : idx list = List.concat_map (fun (a, b) -> [ a; b ]) facts in
  (* the windows proved apart from an operation in space, and the trips proved in sequence *)
  let apart : (string, bool) Hashtbl.t = Hashtbl.create 256 in
  let unit_ name (formals : string list) (data_frame : idx) (body : S.prog) =
    let requires = requires_of name in
    (* every statement's scopes, outermost first: a loop (its node, binder, bounds, period), a
       dispatch arm (its dispatch's node, selector, arm) or a guard *)
    let module F = struct
      type frame = Loop of int * string * idx * idx * idx | Arm of int * idx * int | Guard of int
      (* an operation that may give ancillas back: its node, its scopes, its ranges
         (lo, length; None: anything), its start and its duration (None: not known) *)
      type event = { eid : int; eframes : frame list; eranges : (idx * idx) list option Lazy.t
                   ; eat : idx; edur : idx option; ewhat : string }
      type request = { qframes : frame list; qat : idx }
    end in
    let node = ref 0 in
    let calls = ref [] and requests = ref [] and batches = ref [] and events = ref [] in
    let rebound = ref listing_reserved in
    (* B1: every name L2b makes has the form rv_l2b...; a unit in which any name has that form
       (a formal, a parameter, a binder, a name an expression reads) proves nothing *)
    let reserved (es : idx list) =
      List.iter (fun e -> List.iter (fun v ->
        if Expand_env.has_prefix "rv_l2b" v && !rebound = None then rebound := Some v) (Sysc_ir.expr_vars e)) es in
    reserved (List.map (fun v -> Var v) (formals @ f.S.params));
    let site_exprs (ss : S.site list) = List.concat_map (fun (s : S.site) ->
      s.S.sidx :: (match s.S.shi with Some h -> [ h ] | None -> [])) ss in
    let rec walk scope frames = function
      | S.Skip -> ()
      | S.Seq (a, b) -> walk scope frames a; walk scope frames b
      | S.Op o ->
          reserved (o.S.at :: (match o.S.kind with S.RequestAncilla c | S.ReleaseAncilla c -> [ c ] | _ -> [])
                    @ site_exprs (o.S.sites @ o.S.work @ o.S.consumes));
          incr node;
          let fr = List.rev frames in
          (match o.S.kind, o.S.sites with
           | S.RequestAncilla count, [ s ] when anc s && tagged o && site_is s count ->
               requests := (fr, s.S.sidx, count, o.S.at) :: !requests
           | _ -> ());
          if gives_anything o then
            events := { F.eid = !node; eframes = fr; eranges = lazy None; eat = o.S.at; edur = Some (Lit 0)
                      ; ewhat = Printf.sprintf "`%s` without an ancilla site at %s ns" (S.opkind_pretty o.S.kind) (pp o.S.at) } :: !events;
          (match gives_back o with
           | [] -> ()
           | rs -> events := { F.eid = !node; eframes = fr; eranges = lazy (Some rs); eat = o.S.at
                             ; edur = (match o.S.kind with S.ReleaseAncilla _ -> Some (Lit 0) | _ -> None)
                             ; ewhat = Printf.sprintf "`%s` of ancilla[%s] at %s ns" (S.opkind_pretty o.S.kind)
                                 (String.concat ", " (List.map (fun (lo, len) -> pp lo ^ " +" ^ pp len) rs)) (pp o.S.at) } :: !events)
      | S.ForRange (v, lo, hi, per, b) ->
          if List.mem v scope && !rebound = None then rebound := Some v;
          reserved [ Var v; lo; hi; per ];
          incr node;
          let fr = F.Loop (!node, v, lo, hi, per) in
          (* a batched request: one tagged request per trip, from the first trip (P6's split) *)
          (match b with
           | S.Op ({ S.kind = S.RequestAncilla amount; S.sites = [ site ]; _ } as o)
             when fold lo = Lit 0 && anc site && tagged o && site_is site amount ->
               batches := (List.rev frames, fr, v, hi, amount, site.S.sidx, o.S.at) :: !batches
           | _ -> ());
          walk (v :: scope) (fr :: frames) b
      | S.Guard (_, b) | S.GuardNot (_, b) -> incr node; walk scope (F.Guard !node :: frames) b
      | S.Case (sel, arms) ->
          reserved [ sel ];
          incr node;
          let id = !node in
          List.iter (fun (k, b) -> walk scope (F.Arm (id, sel, k) :: frames) b) arms
      | S.Call (callee, args, at) ->
          reserved (at :: args);
          incr node;
          let fr = List.rev frames in
          calls := (fr, callee, args, at, !node) :: !calls;
          events := { F.eid = !node; eframes = fr
                    ; eranges = lazy (Option.map (fun hs ->
                        let env = bind (gadget callee) args in
                        List.map (fun (lo, hi) -> let lo = fold (subst_idx env lo) in (lo, fold (Sub (subst_idx env hi, lo)))) hs)
                        (summary [] callee))
                    ; eat = at; edur = Some (span_at callee args)
                    ; ewhat = Printf.sprintf "the call of `%s` at %s ns" callee (pp at) } :: !events in
    walk (formals @ f.S.params) [] body;
    let same_frame a b = match a, b with
      | F.Loop (i, _, _, _, _), F.Loop (j, _, _, _, _) | F.Guard i, F.Guard j -> i = j
      | F.Arm (i, _, k), F.Arm (j, _, l) -> i = j && k = l
      | _ -> false in
    (* the scopes two statements share, and what is left of each *)
    let rec split xs ys = match xs, ys with
      | x :: xs', y :: ys' when same_frame x y -> let s, a, b = split xs' ys' in (x :: s, a, b)
      | _ -> ([], xs, ys) in
    (* the other statement runs in a dispatch arm the call's own dispatch excludes: in one
       execution of that dispatch only (the same trip of every loop around it) *)
    let exclusive xs ys = match xs, ys with
      | F.Arm (i, _, k) :: _, F.Arm (j, _, l) :: _ -> i = j && k <> l
      | _ -> false in
    let facts_of frames = List.concat_map (function
      | F.Loop (_, v, lo, hi, _) -> loop_facts v lo hi
      | F.Arm (_, sel, k) -> arm_facts sel k
      | F.Guard _ -> []) frames in
    let is_loop = function F.Loop _ -> true | _ -> false in
    (* The unit's quantified conjuncts at the loops around a point.  Each variable v of a conjunct
       `∀ v < h . ...` takes a term proved below the bound (term + 1 <= h, under the scopes' own
       facts and the unconditional conjuncts): a binder of an enclosing loop, the first trip 0, or
       the last trip h - 1 (a peeled or unrolled trip has no binder in scope).  The conjunct's
       comparison at those terms is then a fact there, as `requires_of` gives the unquantified
       ones.  The conjunct speaks of the unit's formals and its own variables only, so a term is
       put for a variable and nothing else is renamed.  Every assignment is a prover call per
       variable: a conjunct with more than 64 assignments (terms to the power of its variables)
       is not instantiated. *)
    let quantified = quantified_of name in
    let instance_memo : (string, (idx * idx) list) Hashtbl.t = Hashtbl.create 16 in
    let instances ?(case : (idx * idx) list = []) (frames : F.frame list) : (idx * idx) list =
      if quantified = [] then [] else
      let binders = List.filter_map (function F.Loop (_, v, _, _, _) -> Some (Var v) | _ -> None) frames in
      let key = String.concat "," (List.map (function
        | F.Loop (i, _, _, _, _) -> "l" ^ string_of_int i
        | F.Guard i -> "g" ^ string_of_int i
        | F.Arm (i, _, k) -> Printf.sprintf "a%d:%d" i k) frames) in
      (* under the facts of a case (`cases_prove`) the instances are found afresh *)
      match (if case = [] then Hashtbl.find_opt instance_memo key else None) with
      | Some r -> r
      | None ->
          let ctx = mk_ctx (facts_of frames @ requires @ case) in
          let few (cl : Requires.clause) =
            let terms = List.length binders + 2 in
            List.fold_left (fun acc _ -> if acc > 64 then acc else acc * terms) 1 cl.Requires.qvars <= 64 in
          let r = List.concat_map (fun (cl : Requires.clause) ->
            if not (few cl) then [] else
            let rec assign env = function
              | [] ->
                  let at e = fold (subst_idx env e) in
                  (match cl.Requires.disj with
                   | [ a ] ->
                       let x = at a.Requires.lhs and y = at a.Requires.rhs in
                       (match a.Requires.rel with
                        | Requires.Lt -> [ (y, Add (x, Lit 1)) ]
                        | Requires.Le -> [ (y, x) ]
                        | Requires.Eq -> [ (y, x); (x, y) ]
                        | Requires.Ne -> [])
                   | _ -> [])
              | (v, bound) :: rest ->
                  let h = fold (subst_idx env bound) in
                  List.concat_map (fun w ->
                    if geq' ctx h (Add (w, Lit 1)) then assign ((v, w) :: env) rest else [])
                    (binders @ [ Lit 0; fold (Sub (h, Lit 1)) ]) in
            assign [] cl.Requires.qvars) quantified in
          if case = [] then Hashtbl.replace instance_memo key r; r in
    (* The cases of the truncated subtractions in the bounds of the loops around a point.  A loop
       bound `min(K, E)` is printed with presences (`1 - (1 - (a - b))`); as a fact it bounds
       nothing until a - b is decided.  For the subtractions a - b of those bounds, inner ones
       first and at most three ([goal] is not tried with more), [goal] is proved in both cases of
       each, a >= b + 1 and b >= a (every natural valuation is in one), under the case's facts,
       which decide the subtraction where the bounds read it (`mk_ctx` reads the facts under one
       another, so a case of `(a - b) - c` is read under the case of `a - b`).  A presence
       `1 - e` is not a case of its own: it is 0 or 1 once e is decided. *)
    let cases_prove (frames : F.frame list) (goal : (idx * idx) list -> bool) : bool =
      let subs = ref [] in
      let rec walk = function
        | Sub (a, b) ->
            walk a; walk b;
            if a <> Lit 1 && not (List.mem (a, b) !subs) then subs := (a, b) :: !subs
        | Add (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> walk a; walk b
        | _ -> () in
      List.iter (function F.Loop (_, _, lo, hi, _) -> walk (fold lo); walk (fold hi) | _ -> ()) frames;
      let subs = List.rev !subs in
      subs <> [] && List.length subs <= 3 &&
      let rec go case = function
        | [] -> goal case
        | (a, b) :: rest -> go ((a, Add (b, Lit 1)) :: case) rest && go ((b, a) :: case) rest in
      go [] subs in
    let frame_exprs (frames : F.frame list) : idx list = List.concat_map (function
      | F.Loop (_, v, lo, hi, per) -> [ Var v; lo; hi; per ]
      | F.Arm (_, sel, _) -> [ sel ]
      | F.Guard _ -> []) frames in
    (* another statement's own scopes, with their binders renamed apart from the call's; [among]:
       the expressions the renamed scopes join *)
    let rename ~(among : idx list) (frames : F.frame list) : (string * idx) list * F.frame list =
      let among = among @ frame_exprs frames in
      List.fold_left (fun (env, acc) fr -> match fr with
        | F.Loop (i, v, lo, hi, per) ->
            let v' = made (Printf.sprintf "rv_l2br%d_%s" i v) (List.map snd env @ among) in
            let s e = subst_idx env e in
            ((v, Var v') :: env, acc @ [ F.Loop (i, v', s lo, s hi, subst_idx ((v, Var v') :: env) per) ])
        | F.Arm (i, sel, k) -> (env, acc @ [ F.Arm (i, subst_idx env sel, k) ])
        | F.Guard _ -> (env, acc @ [ fr ])) ([], []) frames in
    (* the offset of a trip within its loops, at least 0, and at most this *)
    let offset_max frames = List.fold_left (fun acc fr -> match fr with
      | F.Loop (_, v, lo, hi, per) ->
          if Sysc_ir.at_most_one lo hi then acc
          else if S.declared_step v per then
            Add (acc, Sum ("rv_l2bstep", Sub (hi, lo), subst_idx [ (v, Add (lo, Var "rv_l2bstep")) ] per))
          else Add (acc, Mul (Sub (Var v, lo), per))
      | _ -> acc) (Lit 0) frames in
    (* the offset of a trip within its loops, at least this *)
    let offset_min frames = List.fold_left (fun acc fr -> match fr with
      | F.Loop (_, v, lo, hi, per) ->
          if Sysc_ir.at_most_one lo hi || S.declared_step v per then acc
          else Add (acc, Mul (Sub (Var v, lo), per))
      | _ -> acc) (Lit 0) frames in
    (* the scopes of a statement from loop [id] inwards (the loop first), and those before it *)
    let rec from id = function
      | [] -> []
      | (F.Loop (i, _, _, _, _) :: _) as l when i = id -> l
      | _ :: rest -> from id rest in
    let rec before id = function
      | [] -> []
      | F.Loop (i, _, _, _, _) :: _ when i = id -> []
      | fr :: rest -> fr :: before id rest in
    let frame_ids frames = String.concat "," (List.map (function
      | F.Loop (i, _, _, _, _) | F.Guard i -> string_of_int i
      | F.Arm (i, _, k) -> Printf.sprintf "%d:%d" i k) frames) in
    let reads v e = List.mem v (Sysc_ir.expr_vars e) in
    (* an upper bound of e over a loop's range, free of its binder (Gexpr.bound_over, as C6's
       span check bounds an end over a loop) *)
    let over v lo hi e =
      if not (reads v e) then Some e else
      match Gexpr.bound_over ~v ~lo ~hi e with
      | Some b when not (reads v b) -> Some (fold b)
      | _ -> None in
    (* the latest end, over every trip of the scopes [frames] (outermost first; [outer]: the
       facts around them), of an operation that ends at [finish] in its own trip.  A loop of
       period P over [lo, hi): the bound of the end over the range, plus (hi - lo - 1) * P.  A
       declared trip clock: trip v starts at the sum C(v) of the steps before it, so when the
       end fits the trip's own step the loop ends by the sum of all its steps (C6's rule), and
       else by that sum plus the bound of the end. *)
    let latest (outer : (idx * idx) list) (frames : F.frame list) (finish : idx) : idx option =
      let rec go facts = function
        | [] -> Some (fold finish)
        | F.Arm (_, sel, k) :: rest -> go (arm_facts sel k @ facts) rest
        | F.Guard _ :: rest -> go facts rest
        | F.Loop (i, v, lo, hi, per) :: rest ->
            let facts' = loop_facts v lo hi @ facts in
            (match go facts' rest with
             | None -> None
             | Some e ->
                 if Sysc_ir.at_most_one lo hi then Some (fold (subst_idx [ (v, lo) ] e))
                 else if S.declared_step v per then begin
                   (* the binder of a sum, bound there and nowhere free: the same loop summed twice
                      is the same sum; a loop does not nest in itself, and its bounds and step are
                      the listing's, which has no name of this form (B1) *)
                   let u = Printf.sprintf "rv_l2bstep%d" i in
                   let total = Sum (u, Sub (hi, lo), subst_idx [ (v, Add (lo, Var u)) ] per) in
                   if geq (mk_ctx facts') per e then Some (fold total)
                   else Option.map (fun b -> fold (Add (b, total))) (over v lo hi e)
                 end else
                   Option.map (fun b -> fold (Add (b, Mul (Sub (Sub (hi, lo), Lit 1), per)))) (over v lo hi e)) in
      go outer frames in
    (* the latest end of a statement over the scopes it does not share with another one
       ([shared]: how many scopes they share), computed once *)
    let lates : (string, idx option) Hashtbl.t = Hashtbl.create 64 in
    let late (key : string) (frames : F.frame list) (shared : int) (finish : idx) : idx option =
      let key = Printf.sprintf "%s|%d" key shared in
      match Hashtbl.find_opt lates key with
      | Some r -> r
      | None ->
          let outer = List.filteri (fun i _ -> i < shared) frames and own = List.filteri (fun i _ -> i >= shared) frames in
          let r = latest (facts_of outer @ requires) own finish in
          Hashtbl.replace lates key r; r in
    (* the facts of a prefix of the call's scopes, as a context, by its length *)
    let prefix_ctxs : (string, Sysc_prove.ctx) Hashtbl.t = Hashtbl.create 16 in
    let prefix_ctx (frames : F.frame list) : Sysc_prove.ctx =
      let key = frame_ids frames in
      match Hashtbl.find_opt prefix_ctxs key with
      | Some c -> c
      | None -> let c = mk_ctx (facts_of frames @ requires) in Hashtbl.replace prefix_ctxs key c; c in
    (* an operation ends within the step of its own trip of loop [id] (plus [slack]): every
       later trip of that loop then starts after it.  In the operation's own scopes. *)
    let seq_key (key : string) (id : int) (slack : int) : string = Printf.sprintf "%s|seq|%s|%d|%d" name key id slack in
    let rec within_trip (key : string) (frames : F.frame list) (id : int) (finish : idx) (slack : int) : bool =
      (slack <> 0 && within_trip key frames id finish 0) ||
      let key = seq_key key id slack in
      match Hashtbl.find_opt apart key with
      | Some r -> r
      | None ->
          let r = match from id frames with
            | (F.Loop (_, v, lo, hi, per) as l) :: inner ->
                let facts = facts_of (before id frames @ [ l ]) @ requires in
                let ctx = mk_ctx (facts_of frames @ requires) in
                let step = fold (Add (per, Lit slack)) in
                let plain = [ (ctx, step, fold (Add (finish, offset_max inner))) ] in
                quick plain
                || (match latest facts inner finish with
                    | Some e ->
                        let c = mk_ctx facts in
                        any_geq ((c, step, e) :: (if reads v per then [] else match over v lo hi e with
                          | Some b -> [ (c, step, b) ] | None -> []))
                    | None -> false)
                || run plain 1 || run plain 2
            | _ -> false in
          Hashtbl.replace apart key r; r in
    (* `within_trip key _ id _ slack` is already answered, with true, for every slack: its answer
       without slack is kept and is true (the first thing `within_trip` reads).  No goal is put. *)
    let within_trip_known (key : string) (id : int) : bool =
      Hashtbl.find_opt apart (seq_key key id 0) = Some true in
    let go (cframes, callee, args, at, cid) =
      match Expand_env.round_helper_info callee with
      | Some k when Expand_checks.local_round code callee ->
          if not (exempt_helper callee) then incr routed
          else if List.mem_assoc callee !failed && not diag_all then ()
          else begin
          let n = (Expand_env.helper_code code callee).Code.n in
          let b = match args with b :: _ -> fold b
            | [] -> refusal "%s: a call of `%s` has no block argument" name callee in
          let window = Printf.sprintf "%s: `%s(%s, ...)`" name callee (pp b) in
          match !rebound with
          | Some v -> fail callee "%s: the name `%s` is rebound in scope or has L2b's reserved form (rv_l2b...) somewhere in the listing, so no fact is read" window v
          | None ->
          let cfacts = facts_of cframes @ requires in
          let cctx = mk_ctx cfacts in
          (* [lo, lo + c) holds the window, block-aligned *)
          let aligned ctx (lo : idx) (c : idx) =
            congruent' ctx n b lo && geq' ctx b lo && geq' ctx (Add (lo, c)) (Add (b, Lit n)) in
          if not k.Expand_env.hport then begin
            let hc = (Expand_env.helper_code code callee).Code.name in
            let fams = if families = [] then [ (hc, Lit 0, Lit 0) ] else families in
            let uniform = List.for_all (fun (ty, _, _) -> ty = hc) fams in
            let mine = List.filter (fun (ty, _, _) -> ty = hc) fams in
            (* the data register's end in a layout of this code alone: n times the families' counts *)
            let total = List.fold_left (fun acc (_, _, count) -> Add (acc, Mul (count, Lit n))) (Lit 0) fams in
            if List.exists (fun (_, base, count) ->
                   aligned cctx base (Mul (count, Lit n))
                   || divided_block ~geq:(geq' cctx) ~n b base count) mine then incr data_extent
            (* In a layout of several codes only (there is no aligned-only verdict there, so these
               attempts can only turn a refusal into a proof): the unit's quantified conjuncts at
               the loops around the call, then the cases of those loops' bounds.  A layout of the
               helper's code alone goes on to the aligned-only verdict unchanged. *)
            else if not uniform
                 && (let more = instances cframes in
                     let inside ctx = List.exists (fun (_, base, count) -> aligned ctx base (Mul (count, Lit n))) mine in
                     (more <> [] && inside (mk_ctx (cfacts @ more)))
                     || cases_prove cframes (fun case ->
                          inside (mk_ctx ~again:true (cfacts @ case @ instances ~case cframes))))
            then incr data_extent
            else if uniform && families <> [] && geq' cctx (Add (b, Lit n)) (Add (total, Lit 1)) then
              fail callee "%s does not name one block: its window [b, b + %d) is proved to end past the data register [0, %s) of the code `%s`" window n (pp (fold total)) hc
            else if uniform
                 && List.exists (fun (_, base, _) -> congruent' cctx n b base && (fold base = Lit 0 || geq' cctx b base)) mine
            then begin
              (* B3: "inside the register" is left to the VM's register bound, which is the
                 width the listing prints.  So the aligned-only verdict needs that width tied to
                 the `.qec`: the program header's data width equal to the families' total, and
                 the calling unit's own data frame (a gadget's header) proved not to exceed it. *)
              let lt = Lazy.force layout_total in
              if not (Lazy.force header_ok) then
                fail callee "%s is aligned only, and the listing's program header prints the data width %s, not proved equal to the data register %s of the `.qec` families" window
                  (pp (fold f.S.ftotals.S.t_data)) (pp lt)
              else if name <> "program" && not (geq' (mk_ctx requires) lt data_frame) then
                fail callee "%s is aligned only, and the unit's header prints the data frame %s, not proved within the data register %s of the `.qec` families" window
                  (pp (fold data_frame)) (pp lt)
              else incr data_aligned
            end
            else if uniform then
              fail callee "%s does not name one block: its block argument is not a data block base of the code `%s` (size %d)" window hc n
            else
              fail callee "%s does not name one block: its window [b, b + %d) is not proved to be a block inside a data family of the code `%s` (b = base + k*%d, 0 <= k < count)" window n hc n
          end else if (Expand_env.helper_code code callee).Code.name <> code.Code.name then
            (* a requested patch is a block of the file's code: the language gives every
               logical-ancilla block that code (Expand_env.code_of_family), and the listing
               prints no other for a `patch` request *)
            fail callee "%s does not name one encoded block the unit holds: the helper's code `%s` is not the code `%s` of the listing's patch requests" window
              (Expand_env.helper_code code callee).Code.name code.Code.name
          else begin
            let span = span_at callee args in
            (* the call's last end, in the trip of its own scopes *)
            let c_end_of cown = fold (Add (Add (at, offset_max cown), span)) in
            (* (a) the declared block requests around the call that hold the window and are
               complete by its start *)
            let enclosing oframes =
              let shared, _, oown = split cframes oframes in
              oown = [] && List.length shared = List.length oframes in
            let found =
              List.filter_map (fun (oframes, r, count, rat) ->
                  if enclosing oframes && congruent' cctx n count (Lit 0) && aligned cctx r count
                     && geq' cctx at (Add (rat, Lit machine.M.reset_ns))
                  then Some { F.qframes = oframes; qat = rat } else None) !requests
              @ List.filter_map (fun (oframes, fr, v, trips, amount, first, rat) ->
                  if not (enclosing oframes) then None else
                  let at0 e = fold (subst_idx [ (v, Lit 0) ] e) and at1 e = fold (subst_idx [ (v, Lit 1) ] e) in
                  match lit_diff (at1 first) (at0 first), fr with
                  | Some l, F.Loop (_, _, _, _, per) when l >= 1 ->
                      (* the batches of [r, r + count): trip v requests min(l, count - v*l) at r + v*l *)
                      let r = at0 first in
                      let step = Mul (Var v, Lit l) in
                      let trips_of count = Add (Sub (Lit 1, Sub (Lit 1, count)), Div (Sub (count, Lit 1), Lit l)) in
                      (* count from the trips of a literal loop, else the count the amount names *)
                      let named = function
                        | Sub (Lit l1, Sub (Lit l2, Sub (c, st))) when l1 = l && l2 = l && same st step -> Some c
                        | _ -> None in
                      let count = match named amount with Some c -> Some c | None -> named (fold amount) in
                      (match count with
                       | Some count
                         when same first (Add (r, step)) && same trips (trips_of count)
                              && congruent' cctx n count (Lit 0) && aligned cctx r count
                              (* the last batch is reset by the call's start *)
                              && geq' cctx at (Add (Add (rat, Mul (Sub (trips, Lit 1), per)), Lit machine.M.reset_ns))
                              && not (S.declared_step v per) ->
                           Some { F.qframes = oframes; qat = rat }
                       | _ -> None)
                  | _ -> None) !batches in
            (* (b) an operation that may give ancillas back, against the window and one request *)
            let undisturbed (rq : F.request) : string option =
              let bad = ref None in
              let ok = List.for_all (fun (x : F.event) ->
                  let shared, cown, oown = split cframes x.F.eframes in
                  let ranges = lazy (Lazy.force x.F.eranges) in
                  let nothing = lazy (Lazy.force ranges = Some []) in
                  (* a scope of the call's own that the window does not read and that surely runs
                     (a loop of literal bounds, lo < hi) adds no fact a result can depend on *)
                  let own_ids = frame_ids (List.filter (function
                    | F.Loop (_, v, lo, hi, _) ->
                        let runs = match fold lo, fold hi with Lit a, Lit z -> a < z | _ -> false in
                        List.mem v (Sysc_ir.expr_vars b) || not runs
                    | _ -> true) cown) in
                  let key case = Printf.sprintf "%s|%s|%d|%s|%d|%s|%s|%s" name callee n (pp b) x.F.eid case (frame_ids shared) own_ids in
                  (* the operation reads a binder of the call's own scopes that its own scopes do
                     not bind: a free name the call's facts would capture *)
                  let captured = lazy (
                    let binders = List.filter_map (function F.Loop (_, v, _, _, _) -> Some v | _ -> None) in
                    let own = binders x.F.eframes in
                    match List.filter (fun v -> not (List.mem v own)) (binders cown) with
                    | [] -> false
                    | theirs ->
                        let reads e = List.exists (fun v -> List.mem v (Sysc_ir.expr_vars e)) theirs in
                        reads x.F.eat || (match x.F.edur with Some d -> reads d | None -> false)
                        || (match Lazy.force ranges with
                            | Some rs -> List.exists (fun (lo, len) -> reads lo || reads len) rs | None -> false)) in
                  (* space, cached: every range of the operation apart from the window *)
                  let space case (ctx : Sysc_prove.ctx Lazy.t) lean (on : idx -> idx) (b' : idx) ~(deeply : bool) : bool option =
                    match Hashtbl.find_opt apart (key case) with
                    | Some r -> Some r
                    | None ->
                        (match Lazy.force ranges with
                         | None -> Hashtbl.replace apart (key case) false; Some false
                         | Some rs ->
                             let goals (lo, len) c = let lo = on lo and len = on len in
                               [ (c, lo, Add (b', Lit n)); (c, b', Add (lo, len)) ] in
                             let which = if case = "same" then "same" else "trip" in
                             let tried = Hashtbl.mem apart (key case ^ "|quick") in
                             let quick_sides r =
                               let below = Option.value ~default:!side_last (Hashtbl.find_opt side_of (x.F.eid, case)) in
                               let gs = goals r (Lazy.force ctx) in
                               match quick_which (if below then List.rev gs else gs) with
                               | Some i -> let below = if i = 1 then not below else below in
                                   Hashtbl.replace side_of (x.F.eid, case) below; side_last := below; true
                               | None -> false in
                             if not tried && kind ("space quick " ^ which) (fun () -> List.for_all quick_sides rs)
                             then (Hashtbl.replace apart (key case) true; Some true)
                             else begin
                               (* the quick attempt failed: not tried again for this window *)
                               Hashtbl.replace apart (key case ^ "|quick") false;
                               if not deeply then None
                               else begin
                                 let r = kind ("space deep " ^ which) (fun () ->
                                   List.for_all (fun r -> deep (goals r) (Lazy.force ctx) lean || any_geq (goals r c0)) rs) in
                                 Hashtbl.replace apart (key case) r; Some r
                               end
                             end) in
                  let same_trip () =
                    exclusive cown oown || Lazy.force nothing ||
                    let env, oown' = rename ~among:(fact_exprs cfacts) oown in
                    (* built when a goal is put to it: most operations are answered from `apart`
                       or by the plain comparison of the bounded times *)
                    let ctx = lazy (if oown' = [] then cctx else mk_ctx (cfacts @ facts_of oown')) in
                    let s e = subst_idx env e in
                    let xat = s x.F.eat in
                    let c_end = c_end_of cown in
                    let lean = lazy (mk_ctx (facts_of (List.filter is_loop (cframes @ oown')))) in
                    (* after the call's last end, or over before the request starts *)
                    let time c =
                      if x.F.eid = cid then [] else
                      (c, xat, c_end) :: (match x.F.edur with
                        | Some d -> [ (c, rq.F.qat, Add (Add (xat, offset_max oown'), s d)) ]
                        | None -> []) in
                    (* the same, with the latest end over every trip of the scopes that are
                       not shared (an end bounded over its loops, as C6 bounds a span) *)
                    let bounded c =
                      if x.F.eid = cid then [] else
                      let k = List.length shared in
                      (match late (Printf.sprintf "c%d" cid) cframes k (Add (at, span)) with
                       | Some e -> [ (c, xat, e) ] | None -> [])
                      @ (match x.F.edur with
                         | Some d -> (match late (Printf.sprintf "e%d" x.F.eid) x.F.eframes k (Add (x.F.eat, d)) with
                             | Some e -> [ (c, rq.F.qat, e) ] | None -> [])
                         | None -> []) in
                    (* without search; in the facts of the shared scopes alone (the ends read no
                       other binder); in all the facts *)
                    let bounded_plain = lazy (List.exists (fun (_, a, b) -> plain_ge a b) (bounded c0)) in
                    let bounded_quick = lazy (quick (bounded (prefix_ctx shared))) in
                    let bounded_deep = lazy (any_geq (bounded (Lazy.force ctx))) in
                    (* A disjunction, so its value does not depend on the order; the order is by what an
                       attempt costs when it fails and how often it holds (Gidney2025 accx and
                       GidneyEkera2021): after the quick space attempt, the bounded times in the
                       shared scopes' facts, space deeply, the bounded times in all the facts, and
                       last the times themselves (their quick attempt held for no operation of
                       either program and cost a search each) *)
                    kind "time bounded, plain" (fun () -> Lazy.force bounded_plain)
                    ||
                    (match space "same" ctx lean s b ~deeply:false with
                     | Some true -> true
                     | found ->
                         kind "time bounded, quick" (fun () -> Lazy.force bounded_quick)
                         || (found = None && space "same" ctx lean s b ~deeply:true = Some true)
                         || kind "time bounded, deep" (fun () -> Lazy.force bounded_deep)
                         || kind "time quick" (fun () -> quick (time (Lazy.force ctx)))
                         || kind "time deep" (fun () -> deep time (Lazy.force ctx) lean)) in
                  (* another trip of a loop both are in: the loop's trip w for the earlier of
                     the two, w + d (d >= 1) for the later; the scopes inside the loop are read
                     at their own trips *)
                  let other_trip l dir =
                    match l with
                    | F.Loop (lid, v, lo, hi, per) ->
                        Lazy.force nothing
                        ||
                        (* in sequence: the earlier one ends within its trip's step *)
                        let in_sequence () = kind "trip in sequence" (fun () -> match dir with
                            | `Later -> within_trip (Printf.sprintf "c%d" cid) cframes lid (Add (at, span)) (lower x.F.eat)
                            | `Earlier ->
                                List.exists (function F.Loop (i, _, _, _, _) -> i = lid | _ -> false) rq.F.qframes
                                && (match x.F.edur with
                                    | Some d -> within_trip (Printf.sprintf "e%d" x.F.eid) x.F.eframes lid (Add (x.F.eat, d)) (lower rq.F.qat)
                                    | None -> false)) in
                        let inner = List.tl (from lid shared) in
                        let outer = before lid shared in
                        (* the loop's two trips, new among the scopes and facts they join *)
                        let around = fact_exprs (facts_of outer @ requires) @ frame_exprs (l :: inner @ cown @ oown) in
                        let w = made (Printf.sprintf "rv_l2bw%d" lid) around in
                        let d = made (Printf.sprintf "rv_l2bd%d" lid) (Var w :: around) in
                        let later = Add (Var w, Var d) in
                        let vc, vr = match dir with `Later -> Var w, later | `Earlier -> later, Var w in
                        let on env = function
                          | F.Loop (i, x, lo, hi, per) -> F.Loop (i, x, subst_idx env lo, subst_idx env hi, subst_idx env per)
                          | F.Arm (i, sel, k) -> F.Arm (i, subst_idx env sel, k)
                          | fr -> fr in
                        let ec = [ (v, vc) ] and er = [ (v, vr) ] in
                        (* the call's scopes inside the loop, at its trip; the operation's, at
                           its trip, renamed apart *)
                        let cin = List.map (on ec) (inner @ cown) in
                        let dfacts = [ (Var d, Lit 1); (Var w, lo); (hi, Add (later, Lit 1)) ] in
                        let env1, renamed = rename ~among:(fact_exprs (facts_of outer @ facts_of cin @ requires @ dfacts))
                            (List.map (on er) (inner @ oown)) in
                        let sr e = subst_idx env1 (subst_idx er e) and sc e = subst_idx ec e in
                        let ctx = lazy (mk_ctx (facts_of outer @ facts_of cin @ requires @ facts_of renamed @ dfacts)) in
                        let lean = lazy (mk_ctx (facts_of (List.filter is_loop (outer @ cin @ renamed)) @ dfacts)) in
                        let trip x = if S.declared_step v per then None else Some (Mul (Sub (x, lo), per)) in
                        let b' = sc b and xat = sr x.F.eat in
                        let c_end = fold (Add (Add (Add (sc at, (match trip vc with Some o -> o | None ->
                            Sum ("rv_l2bstep", Sub (hi, lo), subst_idx [ (v, Add (lo, Var "rv_l2bstep")) ] per))),
                          offset_max cin), sc span)) in
                        let start = fold (Add (Add (xat, (match trip vr with Some o -> o | None -> Lit 0)), offset_min renamed)) in
                        let case = Printf.sprintf "%s%d" (match dir with `Later -> "+" | `Earlier -> "-") lid in
                        (* the operation, in an earlier trip, is over before the request of the call's
                           own trip starts (a request inside the loop: each trip has its own).  The
                           times are compared as printed, so a part both read cancels (a unit whose
                           times all start with one symbolic term), where `in_sequence` compares the
                           operation's end with a literal bound of the request's start *)
                        let before_request c = match dir, x.F.edur, trip vc, trip vr with
                          | `Earlier, Some dx, Some oc, Some ox
                            when List.exists (function F.Loop (i, _, _, _, _) -> i = lid | _ -> false) rq.F.qframes ->
                              let rq_in = List.map (on ec) (List.tl (from lid rq.F.qframes)) in
                              [ (c, fold (Add (Add (sc rq.F.qat, oc), offset_min rq_in)),
                                 fold (Add (Add (Add (xat, ox), offset_max renamed), sr dx))) ]
                          | _ -> [] in
                        let time c = (c, start, c_end) :: before_request c in
                        (* `in_sequence ()` is already known to hold (the call, or the operation, was
                           found to end within its trip's step for an operation before this one):
                           the space attempt, which is put first below and costs a search when it
                           fails, is not made.  The disjunction below has the same value. *)
                        let in_sequence_known = match dir with
                          | `Later -> within_trip_known (Printf.sprintf "c%d" cid) lid
                          | `Earlier ->
                              List.exists (function F.Loop (i, _, _, _, _) -> i = lid | _ -> false) rq.F.qframes
                              && x.F.edur <> None
                              && within_trip_known (Printf.sprintf "e%d" x.F.eid) lid in
                        in_sequence_known ||
                        (match space case ctx lean sr b' ~deeply:false with
                         | Some true -> true
                         | found ->
                             in_sequence ()
                             || kind "trip time quick" (fun () -> quick (time (Lazy.force ctx)))
                             || (found = None && space case ctx lean sr b' ~deeply:true = Some true)
                             || kind "trip time deep" (fun () -> deep time (Lazy.force ctx) lean))
                    | _ -> true in
                  let loops = List.filter (function
                    | F.Loop (_, _, lo, hi, _) -> not (Sysc_ir.at_most_one lo hi) | _ -> false) shared in
                  let case = ref "the same trip" in
                  let trip l dir =
                    other_trip l dir || (case := Printf.sprintf "%s trip of the loop over %s"
                      (match dir with `Later -> "a later" | `Earlier -> "an earlier")
                      (match l with F.Loop (_, v, _, _, _) -> v | _ -> "?"); false) in
                  let r = not (Lazy.force captured) && same_trip () && List.for_all (fun l -> trip l `Later && trip l `Earlier) loops in
                  if not r then begin
                    bad := Some (Printf.sprintf "%s (in %s)" x.F.ewhat !case);
                    if trace then begin
                      Printf.eprintf "[l2b]   %s: %s (%s) may give back a qubit of the window while it is held" window x.F.ewhat
                        (String.concat " / " (List.map (function
                           | F.Loop (_, v, lo, hi, per) -> Printf.sprintf "%s in [%s,%s) every %s" v (pp lo) (pp hi) (pp per)
                           | F.Arm (_, s, k) -> Printf.sprintf "case %s=%d" (pp s) k | F.Guard _ -> "guard") x.F.eframes));
                      prerr_newline () end
                  end;
                  r) (List.rev !events) in
              if ok then None else !bad in
            match found with
            | [] ->
                fail callee "%s does not name one encoded block the unit holds: no `request_ancilla ... patch` of a range of %d*Q ancillas around the call holds its window [b, b + %d) at a block boundary and is complete by the call's start" window n n
            | _ ->
                let reasons = List.map undisturbed found in
                if List.mem None reasons then incr held
                else fail callee "%s does not name one encoded block the unit holds: %s is not proved apart from its window [b, b + %d) in space, nor after the call's end, nor before the block's request" window
                    (match reasons with Some m :: _ -> m | _ -> "an operation") n
          end
          end
      | _ -> () in
    List.iter go (List.rev !calls) in
  let wanted n = match only with Some l -> List.mem n l | None -> true in
  List.iter (fun (g : S.gadget) -> if wanted g.S.gname then
    prof "L2b" g.S.gname (fun () -> unit_ g.S.gname g.S.gformals g.S.gtotals.S.t_data (body_of g))) f.S.gadgets;
  if wanted "program" then prof "L2b" "program" (fun () -> unit_ "program" [] f.S.ftotals.S.t_data f.S.body);
  if Sys.getenv_opt "SYSC_L2B_STATS" = Some "1" then
    (Printf.eprintf "[l2b stats] names made for loops %d, not new where put %d\n%!" !made_names !not_new;
     Printf.eprintf "[l2b stats] contexts %d (%.1f s); tier 0: %d (%.1f s), tier 1: %d (%.1f s), tier 2: %d (%.1f s)\n%!"
      !st_n !st_ctx st_gn.(0) st_geq.(0) st_gn.(1) st_geq.(1) st_gn.(2) st_geq.(2);
     List.iter (fun (k, (n, s)) -> Printf.eprintf "[l2b stats]   %-28s %6d  %8.1f s\n%!" k n s)
       (List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) st_kind [])));
  { rb_data_extent = !data_extent; rb_data_aligned = !data_aligned; rb_held = !held; rb_routed = !routed
  ; rb_unproved = List.rev !failed; rb_partial = only <> None }

(* What [round_blocks] reads, as a digest.  Of the listing: its parameters, gadgets, body and
   totals; not its header, its machine block or its contract block, nor its witness.  Of the .qec:
   its codes, its gadgets' names and requires and the program's formals.  The machine and the
   code.  And the state it reads outside its arguments: the file's codes (a round helper's name is
   read with them), `local-rounds`, explicit maintenance, the units' requires, the listing tables,
   the prover's three switches and the division switch its normal forms read
   (`Gexpr.tight_division`).  Two calls with equal digests read equal values, so their judgements
   are equal.  Marshal writes sharing, so two equal values that share differently have different
   digests: the comparison can only err towards judging again.  A value that cannot be marshalled
   has no digest. *)
let round_blocks_reads ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) : Digest.t option =
  let sorted tbl = List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) tbl []) in
  try Some (Digest.string (Marshal.to_string
    ( (f.S.params, f.S.gadgets, f.S.body, f.S.ftotals)
    , (q.Qec_ast.codes
      , List.map (fun (g : Qec_ast.gadget) -> (g.Qec_ast.gname, g.Qec_ast.grequires)) q.Qec_ast.gadgets
      , q.Qec_ast.prog_formals)
    , (machine, code)
    , (!Expand_env.file_codes, !Expand_checks.local_rounds, !Expand_maintenance.explicit_maintenance
      , sorted Expand_env.unit_requires, sorted Sys_ast.listing_tables)
    , (!Sysc_prove.strong, !Sysc_prove.pow_products, !Sysc_prove.use_monus_facts, !Gexpr.tight_division) ) []))
  with Invalid_argument _ | Failure _ -> None

(* L2b's judgement of [f].  [kept]: a judgement already made, with the digest of what it read.
   When [f] reads the same (equal digests) that judgement is returned and the check does not run
   again; else, and whenever a diagnosis switch of the check is set, the check runs.  A partial
   judgement (a tool's) is never kept. *)
let round_blocks_or_kept ?(kept : (Digest.t * round_block_counts) option) ~(machine : M.t) ~(code : Code.block)
    (q : Qec_ast.qec_file) (f : S.sys_file) : round_block_counts * [ `Kept | `Judged ] =
  let diagnosis = List.exists (fun v -> Sys.getenv_opt v = Some "1")
      [ "SYSC_L2B_ALL"; "SYSC_L2B_TRACE"; "SYSC_L2B_STATS" ] in
  match kept with
  | Some (d, b) when not diagnosis && not b.rb_partial && round_blocks_reads ~machine ~code q f = Some d ->
      (b, `Kept)
  | _ -> (round_blocks ~machine ~code q f, `Judged)

let reset () =
  div_blocks := false; site_blocks := false
