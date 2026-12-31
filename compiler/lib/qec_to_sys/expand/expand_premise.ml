(* P2 expand, the constructions that a paper relies on and does not give. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_stmt

(* The premise layer (docs/design/PREMISE_LAYER.md), `premise=NAME`: the constructions the paper relies on and
   does not demonstrate, each lowered to one operation priced by the machine file's `spec premise.NAME`.  The
   kinds a premise may name, and what each replaces:
   - `bridged_measure`: a merge of factors on two or more blocks with its extraction, decodes and split
     (Pinnacle F19, any-support measurement across bridged blocks in one cycle);
   - `in_block_measure`: a surgery on one block with its extraction, decodes and split (Pinnacle F18, the in-block
     gadget system measuring any logical Pauli of the block in a cycle);
   - `one_round_prep`: a |0> or |+> preparation of a fresh block, or of an existing one (a reset), whose
     re-encoding becomes one SE round (Zhou2025 F18, resting on correlated decoding).
   The outcome decode of a measurement stays the compiler's; the premise writes the records the
   construction wrote. *)
let premise_kinds =
  [
    "bridged_measure";
    "in_block_measure";
    "one_round_prep";
    "pipelined_round";
    "expected_fixup";
    "clifford_frame";
  ]

(* `pipelined_round`'s round: one SE round, over the whole block (no member range, no phase) *)
let one_plain_round (rounds : idx) (st : Qec_ast.extract_site) =
  lit_eq rounds (Lit 1) && st.Qec_ast.erange = None && st.Qec_ast.ephase = None

let premises : string list ref = ref []
let premise_on (k : string) = List.mem k !premises

(* `premise=NAME@CODE`: the kind lowers only a construction whose blocks are all of code CODE *)
let premise_codes : (string * string) list ref = ref []

let premise_code_ok (k : string) (codes : Code.block list) =
  match List.assoc_opt k !premise_codes with
  | None -> true
  | Some c -> List.for_all (fun (b : Code.block) -> b.Code.name = c) codes

let premise_counts : (string, int) Hashtbl.t = Hashtbl.create 4

(* What a premise replaced, by unit, for L2's demand census (Sysc_listing): `merge:NAME` (its extraction),
   `syndrome:LO` (the syndrome decode it swallowed), `prep:LO` (a fresh block's preparation), `prep:FAMILY:PATCH`
   (an existing block's) *)
let premised : (string * string, unit) Hashtbl.t = Hashtbl.create 16

let premise_noted (k : string) =
  Hashtbl.replace premise_counts k (1 + Option.value ~default:0 (Hashtbl.find_opt premise_counts k))

(* The qubits of the blocks the factors name, each block whole, in order: the caller passes one factor a block. *)
let premise_blocks (e : env) (fs : Qec_ast.lfactor list) : qubit list =
  List.concat_map
    (fun (f : Qec_ast.lfactor) -> List.init (factor_code e f).Code.n (fun i -> block_qubit e f i))
    fs

(* `clifford_frame` (IonQ: docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, "Run-time block frames"): a quarter rotation
   inside a block, composed into the block's run-time Clifford frame by the controller and not executed.  The
   premise holds the block for its declared latency, so the block's later operations, the `via frame`
   measurements that read the frame among them, wait for it.  It replaces nothing of the compiler's:
   without the premise the statement is refused, and the program is lowered without block frames. *)
let () =
  expand_clifford_frame :=
    fun e axis ->
      match axis with
      | [] -> refuse "a run-time Clifford frame with no factor"
      | f :: _ ->
          if not (premise_on "clifford_frame") then
            refuse
              "a run-time Clifford frame (`frame clifford`) lowers only to the premise clifford_frame \
               (`--opt premise=clifford_frame`, declared `spec premise.clifford_frame` in the machine file)";
          if not (premise_code_ok "clifford_frame" [ factor_code e f ]) then
            refuse "a run-time Clifford frame on a block of a code the premise clifford_frame does not cover";
          premise_noted "clifford_frame";
          Op (Premise ("clifford_frame", premise_blocks e [ f ], []))

(* The blocks a merge's factors name, decided as the merge's own lowering decides them (Qec_ast.distinct_block_slots:
   a factor's block counts on its first occurrence, `first` 1 or 0 or an index expression of the call's values):
   the factors surely first, and at most one whose block may or may not be an earlier factor's, with the 0/1
   expression that says which.  None: two or more such factors, left to the compiler's own lowering. *)
let premise_slots (tgt : Qec_ast.ltarget) : (Qec_ast.lfactor list * (Qec_ast.lfactor * idx) option) option =
  let slots, _ = Qec_ast.distinct_block_slots tgt in
  let sure = List.filter_map (fun (f, first, _) -> if fold first = Lit 1 then Some f else None) slots in
  match List.filter (fun (_, first, _) -> match fold first with Lit (0 | 1) -> false | _ -> true) slots with
  | [] -> Some (sure, None)
  | [ (f, first, _) ] -> Some (sure, Some (f, fold first))
  | _ -> None

let qband (b : Qec_ast.band) : band = BQ (Rec, fold b.Qec_ast.lo, width_of b)

(* `expected_fixup` (Jacinto2026's fix-ups after a CCZ injection): a guard whose body corrects by surgery (it
   merges), its merge's name keying it for L2 *)
let rec first_merge_name : Qec_ast.prog -> string option = function
  | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) -> Some m.Qec_ast.mname
  | Qec_ast.Seq (a, b) -> ( match first_merge_name a with Some n -> Some n | None -> first_merge_name b)
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> first_merge_name b
  | _ -> None

let rec merge_factors : Qec_ast.prog -> Qec_ast.lfactor list = function
  | Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some _)) -> tgt
  | Qec_ast.Seq (a, b) -> merge_factors a @ merge_factors b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> merge_factors b
  | _ -> []

let fixup_guard : Qec_ast.prog -> bool = function
  | Qec_ast.Guard (sels, b) ->
      sels <> []
      && List.for_all (function Qec_ast.SelNot _ -> false | _ -> true) sels
      && first_merge_name b <> None
  | _ -> false

(* the run of such guards at the head of [items], and what follows it *)
let rec fixup_run (items : Qec_ast.prog list) : Qec_ast.prog list * Qec_ast.prog list =
  match items with
  | g :: rest when fixup_guard g ->
      let run, after = fixup_run rest in
      (g :: run, after)
  | rest -> ([], rest)

(* `premise=NAME:GADGET`, the `call` kind: each call of GADGET, or of a copy of it (a unit named GADGET or
   GADGET__…), becomes one `premise name=NAME` priced by `spec premise.NAME` (an operation the paper prices as a
   whole: Gidney2025's addition, lookup and phaseup times).  The operation holds every data qubit the callee's
   body touches, its callees' included, so nothing can use them while it runs; it writes, at its end, every
   record band of the c register the callee writes (a superset of those read outside it).  The callee's own
   ancillas, factory states and syndrome decodes are what it replaces: its workspace is the declared one.  Each
   address is taken over the callee's loops as a hull, which needs it affine in the loop indices, with literal
   loop bounds once the call's values are in: otherwise the call is refused, naming the address. *)
let premise_calls : (string * string) list ref = ref []

let premise_call_for (callee : string) : string option =
  List.find_map
    (fun (name, g) ->
      let n = String.length g in
      if callee = g || (String.length callee > n + 2 && String.sub callee 0 (n + 2) = g ^ "__") then Some name
      else None)
    !premise_calls

(* the expression split into its part without a literal term (and that part's signature, which keys it) and that
   term *)
let split_const (e : idx) : idx * string * int =
  let s, c = Linear_terms.split (Polynomial_forms.simplify e) in
  (Polynomial_forms.simplify (Sub (e, Lit c)), s, c)

(* whether [e] grows ([up]) or shrinks (not [up]) with each of [vars] (an address, a loop bound): sums,
   products by a factor free of them, a truncated difference (the subtrahend the other way), a floor quotient
   by a divisor free of them; terms free of them either way *)
let rec monotone_in ?(up = true) (vars : string list) (e : idx) : bool =
  let free x = not (List.exists (fun v -> Gexpr.mentions v x) vars) in
  free e
  ||
  match e with
  | Var _ -> up
  | Add (a, b) -> monotone_in ~up vars a && monotone_in ~up vars b
  | Mul (a, b) -> (free a && monotone_in ~up vars b) || (free b && monotone_in ~up vars a)
  | Sub (a, b) -> monotone_in ~up vars a && monotone_in ~up:(not up) vars b
  | Div (a, b) -> free b && monotone_in ~up vars a
  | Pow (Lit b, x) when b >= 1 -> monotone_in ~up vars x
  | _ -> false

(* [high] - [low] as a number, when the two differ by a constant once every truncated difference is taken as a
   true one: monus is 1-Lipschitz, so that span bounds the true one, and the hull starting at the true [low] covers
   every value (multi-family data addresses `(rv_database + k - 1280)*625`) *)
let span (high : idx) (low : idx) : int option =
  let module M = Map.Make (String) in
  let rec lin (e : idx) : int M.t * int =
    match fold e with
    | Lit c -> (M.empty, c)
    | Var v -> (M.singleton v 1, 0)
    | Add (a, b) ->
        let x, c = lin a and y, d = lin b in
        (M.union (fun _ p q -> Some (p + q)) x y, c + d)
    | Sub (a, b) ->
        let x, c = lin a and y, d = lin b in
        (M.union (fun _ p q -> Some (p + q)) x (M.map (fun k -> -k) y), c - d)
    | Mul (Lit k, x) | Mul (x, Lit k) ->
        let y, c = lin x in
        (M.map (fun j -> k * j) y, k * c)
    | x -> (M.singleton ("(" ^ pp x ^ ")") 1, 0)
  in
  let x, c = lin high and y, d = lin low in
  let clean m = M.filter (fun _ k -> k <> 0) m in
  match Polynomial_forms.simplify (Sub (high, low)) with
  | Lit w -> Some w
  | _ -> if M.equal ( = ) (clean x) (clean y) && c >= d then Some (c - d) else None

(* [e] with every read of a listing table (`Sys_ast.listing_tables`, `rvCatLayers`) at a literal index as its value *)
let rec tables_in (e : idx) : idx =
  let r = tables_in in
  match e with
  | Lit _ | Var _ -> e
  | Add (a, b) -> Add (r a, r b)
  | Sub (a, b) -> Sub (r a, r b)
  | Mul (a, b) -> Mul (r a, r b)
  | Pow (a, b) -> Pow (r a, r b)
  | Div (a, b) -> Div (r a, r b)
  | Mod (a, b) -> Mod (r a, r b)
  | Arr (n, i) -> (
      let i = fold (r i) in
      match (i, Hashtbl.find_opt Sys_ast.listing_tables n) with
      | Lit k, Some tbl when k >= 0 && k < Array.length tbl -> Lit tbl.(k)
      | _ -> Arr (n, i))
  | TableMax (n, b) -> TableMax (n, r b)
  | IfLt (a, b, c, d) -> IfLt (r a, r b, r c, r d)
  | RecBand _ | Sum _ -> e

(* a literal bound of [e] from its shape alone (a truncated difference is at most its minuend, a remainder below
   its divisor), whatever its variables: a presence loop's `1 - (…)` or `x % 2` *)
let rec upper_literal (e : idx) : int option =
  match fold e with
  | Lit c -> Some c
  | Sub (a, _) -> upper_literal a
  | Mod (_, Lit m) when m > 0 -> Some (m - 1)
  | Add (a, b) -> (
      match (upper_literal a, upper_literal b) with Some x, Some y -> Some (x + y) | _ -> None)
  | Mul (a, b) -> (
      match (upper_literal a, upper_literal b) with Some x, Some y -> Some (x * y) | _ -> None)
  | Div (a, Lit d) when d > 0 -> Option.map (fun x -> x / d) (upper_literal a)
  | Arr (n, _) | TableMax (n, _) ->
      (* a listing table's largest entry *)
      Option.map (Array.fold_left max 0) (Hashtbl.find_opt Sys_ast.listing_tables n)
  | _ -> None

let lower_premise_calls ~(code : Code.block) ~(units : unit_ list) : unit_ list =
  if !premise_calls = [] then units
  else begin
    let by_name = Hashtbl.create 64 in
    List.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
    let lowered = ref [] and fresh = ref 0 in
    (* the hulls of one call: (space, the address without its literal term) -> the least and the largest literal *)
    let note (tbl : (string * string, idx * int * int) Hashtbl.t) space (lo : idx) (width : int) =
      let sym, s, c = split_const lo in
      let key = (space, s) in
      match Hashtbl.find_opt tbl key with
      | Some (s, a, b) -> Hashtbl.replace tbl key (s, min a c, max b (c + width))
      | None -> Hashtbl.replace tbl key (sym, c, c + width)
    in
    (* the sites and record bands of a call of [u] with [args] (in the caller's names), inside the loops [outer]
       (binder, least start, largest end); the body is walked once, its expressions substituted as they are read *)
    let rec collect ~(depth : int) ~(what : string) ~(outer : (string * idx * idx) list)
        ~(seen : (string, unit) Hashtbl.t) (u : unit_) (args : idx list) (frame : idx)
        (qs : (string * string, idx * int * int) Hashtbl.t)
        (bs : (string * string, idx * int * int) Hashtbl.t) : unit =
      if depth > 64 then refuse "premise call `%s`: calls nested deeper than 64" what;
      if List.length args <> List.length u.uformals then
        refuse "premise call `%s`: `%s` takes %d values, %d given" what u.uname (List.length u.uformals)
          (List.length args);
      let hull loops (x : idx) : idx * int =
        let x = fold x in
        (* each loop index at the end of its range where the address is least, and where it is most *)
        let ends =
          List.filter_map
            (fun (v, lo, hi) ->
              if not (Gexpr.mentions v x) then None
              else
                let last = fold (Sub (hi, Lit 1)) in
                if monotone_in [ v ] x then Some (v, lo, last)
                else if monotone_in ~up:false [ v ] x then Some (v, last, lo)
                else
                  refuse "premise call `%s`: the address %s in `%s` neither grows nor shrinks with %s" what
                    (pp x) u.uname v)
            loops
        in
        let low = fold (subst_env (List.map (fun (v, a, _) -> (v, a)) ends) x)
        and high = fold (subst_env (List.map (fun (v, _, b) -> (v, b)) ends) x) in
        match span high low with
        | Some w -> (Polynomial_forms.simplify low, w)
        | None ->
            refuse "premise call `%s`: the address %s in `%s` spans %s, not a number" what (pp x) u.uname
              (pp (Polynomial_forms.simplify (Sub (high, low))))
      in
      let rec go env loops (p : prog) =
        let sub x = fold (tables_in (subst_env env x)) in
        match p with
        | Skip | Def _ | IDef _ -> ()
        | Seq _ -> List.iter (go env loops) (items p)
        | For (v, lo, hi, b) -> (
            (* a binder of its own, apart from the loops of the callers around it; its bounds over the loops
               around it, the least start and the largest end, so every trip it may make is covered *)
            incr fresh;
            let v' = Printf.sprintf "%s#%d" v !fresh in
            let lo = sub lo and hi = sub hi in
            let lo', hi' =
              match (fold lo, upper_literal hi) with
              (* a loop of at most a few trips by its bound's shape (a presence loop): all of them *)
              | Lit l, Some h when not (List.for_all (fun (x, _, _) -> monotone_in [ x ] hi) loops) ->
                  (Lit l, Lit (max l h))
              | _ ->
                  let least_most (e : idx) (most : bool) =
                    fold
                      (subst_env
                         (List.filter_map
                            (fun (x, l, h) ->
                              if not (Gexpr.mentions x e) then None
                              else
                                let last = fold (Sub (h, Lit 1)) in
                                if monotone_in [ x ] e then Some (x, if most then last else l)
                                else if monotone_in ~up:false [ x ] e then Some (x, if most then l else last)
                                else
                                  refuse
                                    "premise call `%s`: the loop over %s in `%s` has the bound %s, which \
                                     neither grows nor shrinks with %s"
                                    what v u.uname (pp e) x)
                            loops)
                         e)
                  in
                  (least_most lo false, least_most hi true)
            in
            (* a bound that is no number at the call (a presence loop on a value of the caller, `1 - (…)`):
               its shape's bound, so every trip it may make is covered *)
            let hi' =
              match (span hi' lo', fold lo', upper_literal hi') with
              | Some _, _, _ -> hi'
              | None, Lit l, Some h -> Lit (max l h)
              | _ -> hi'
            in
            match span hi' lo' with
            | Some 0 -> ()
            | Some _ -> go ((v, Var v') :: env) (loops @ [ (v', lo', hi') ]) b
            | None ->
                refuse "premise call `%s`: the loop over %s in `%s` has %s trips, not a number at the call"
                  what v u.uname
                  (pp (Polynomial_forms.simplify (Sub (hi', lo')))))
        | Guard (_, b) | GuardNot (_, b) -> go env loops b
        | Cases (_, arms) -> List.iter (fun (_, b) -> go env loops b) arms
        | Call (n, a) when is_round_helper n -> (
            (* a round of a data block (its base the first value): that block's qubits; a port's round is on
               logical ancillas, the callee's own *)
            match (round_helper_info n, List.map sub a) with
            | Some { hport = false; _ }, d :: _ ->
                let lo, w = hull loops d in
                note qs "data" lo (w + (helper_code code n).Code.n - 1)
            | _ -> ())
        | Call (n, a) -> (
            match Hashtbl.find_opt by_name n with
            | None -> refuse "premise call `%s`: `%s` calls `%s`, which is no unit" what u.uname n
            | Some c ->
                (* its values may name the loops around it: those loops stay around its body.  A call met again
                    with the same values in the same loops adds nothing *)
                let a = List.map sub a in
                let key =
                  String.concat ";"
                    ((n :: List.map pp a)
                    @ List.concat_map
                        (fun (v, l, h) -> if List.exists (Gexpr.mentions v) a then [ v; pp l; pp h ] else [])
                        loops)
                in
                if not (Hashtbl.mem seen key) then begin
                  Hashtbl.replace seen key ();
                  let cframe =
                    match List.find_index (( = ) qec_rec_frame) c.uformals with
                    | Some i -> List.nth a i
                    | None -> Lit 0
                  in
                  collect ~depth:(depth + 1) ~what ~outer:loops ~seen c a cframe qs bs
                end)
        | Op o ->
            List.iter
              (function
                | QD x ->
                    let lo, w = hull loops (sub x) in
                    note qs "data" lo w
                | QG _ | QA _ | QP _ -> ())
              (op_qubits o);
            let written =
              match o with
              | Meas (_, _, r) -> [ r ]
              | Parity (_, _, _, _, d, _) -> [ d ]
              | Premise (_, _, w) -> w
              | _ -> []
            in
            List.iter
              (function
                | BQ (Rec, lo, n) -> (
                    let lo, w = hull loops (Add (frame, sub lo)) in
                    match fold (sub n) with
                    | Lit k when k > 0 -> note bs "c" lo (w + k - 1)
                    | Lit _ -> ()
                    | k ->
                        refuse "premise call `%s`: a record band of `%s` has width %s, not a number" what
                          u.uname (pp k))
                | BQ (Syn, _, _) | BI _ | BS _ | BA _ -> ())
              written
      in
      go (List.combine u.uformals args) outer u.ubody
    in
    (* the hulls, those whose starts differ by a number (`span`, the truncated differences of a multi-family
       address taken as true ones) joined into one, so that no two ranges of an operation can overlap unseen *)
    let merged (tbl : (string * string, idx * int * int) Hashtbl.t) =
      let entries =
        List.sort compare (Hashtbl.fold (fun (_, k) (sym, lo, hi) acc -> (k, (sym, lo, hi)) :: acc) tbl [])
        |> List.map snd
      in
      let join (groups : (idx * int * int) list) ((sym, lo, hi) : idx * int * int) =
        (* a group: its base, and the least and largest offsets from it *)
        let start = Polynomial_forms.simplify (Add (sym, Lit lo)) in
        let rec go = function
          | [] -> [ (start, 0, hi - lo) ]
          | (base, a, b) :: rest -> (
              match (span start base, span base start) with
              | Some d, _ -> (base, min a d, max b (d + hi - lo)) :: rest
              | None, Some d -> (start, 0, max (hi - lo) (d + b)) :: rest
              | None, None -> (base, a, b) :: go rest)
        in
        go groups
      in
      List.map (fun (base, a, b) -> (base, a, b)) (List.fold_left join [] entries)
    in
    let lower_unit (caller : unit_) : unit_ =
      let frame = if List.mem qec_rec_frame caller.uformals then Var qec_rec_frame else Lit 0 in
      let rec go = function
        | Call (n, args) as p -> (
            match (premise_call_for n, Hashtbl.find_opt by_name n) with
            | Some name, Some callee ->
                let what = Printf.sprintf "%s in %s" n caller.uname in
                let qs = Hashtbl.create 16 and bs = Hashtbl.create 16 in
                let cframe =
                  match List.find_index (( = ) qec_rec_frame) callee.uformals with
                  | Some i -> List.nth args i
                  | None -> Lit 0
                in
                collect ~depth:0 ~what ~outer:[] ~seen:(Hashtbl.create 64) callee args cframe qs bs;
                if Hashtbl.length qs = 0 then
                  refuse "premise call `%s`: the callee touches no data qubit, so the operation has no site"
                    what;
                let sites =
                  List.concat_map
                    (fun (sym, lo, hi) ->
                      List.init (hi - lo + 1) (fun i -> QD (fold (Add (sym, Lit (lo + i))))))
                    (merged qs)
                in
                let bands =
                  List.map
                    (fun (sym, lo, hi) ->
                      BQ (Rec, Polynomial_forms.simplify (Sub (Add (sym, Lit lo), frame)), Lit (hi - lo + 1)))
                    (merged bs)
                in
                premise_noted name;
                lowered := name :: !lowered;
                Printf.eprintf
                  "[sysc] premise %s: call of `%s` in `%s`: %d data qubits held (%s), %d record bands written\n\
                   %!"
                  name n caller.uname (List.length sites)
                  (String.concat ", "
                     (List.map
                        (fun (sym, lo, hi) -> Printf.sprintf "data[%s + %d .. %d]" (pp sym) lo hi)
                        (merged qs)))
                  (List.length bands);
                Hashtbl.replace premised (caller.uname, "call:" ^ n) ();
                Op (Premise (name, sites, bands))
            | Some _, None -> refuse "premise call: `%s` (called in `%s`) is no unit" n caller.uname
            | None, _ -> p)
        | Seq _ as p -> seq_all (List.map go (items p))
        | For (v, lo, hi, b) -> For (v, lo, hi, go b)
        | Guard (r, b) -> Guard (r, go b)
        | GuardNot (r, b) -> GuardNot (r, go b)
        | Cases (s, arms) -> Cases (s, List.map (fun (j, b) -> (j, go b)) arms)
        | p -> p
      in
      { caller with ubody = go caller.ubody }
    in
    (* the units the run reaches from the program, not through a premise: only their calls are lowered; a gadget
       that is itself a premise, or that only a premise's body calls, keeps its body (nothing runs it) *)
    let reached = Hashtbl.create 64 in
    let rec reach (u : unit_) =
      if not (Hashtbl.mem reached u.uname) then begin
        Hashtbl.replace reached u.uname ();
        let rec calls = function
          | Call (n, _) -> if premise_call_for n = None then Option.iter reach (Hashtbl.find_opt by_name n)
          | Seq _ as p -> List.iter calls (items p)
          | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> calls b
          | Cases (_, arms) -> List.iter (fun (_, b) -> calls b) arms
          | _ -> ()
        in
        calls u.ubody
      end
    in
    List.iter (fun (u : unit_) -> if u.uprogram then reach u) units;
    let out = List.map (fun (u : unit_) -> if Hashtbl.mem reached u.uname then lower_unit u else u) units in
    List.iter
      (fun (name, g) ->
        if not (List.mem name !lowered) then
          Printf.eprintf "[sysc] premise %s: no call of `%s` (or a copy) was found\n%!" name g)
      !premise_calls;
    out
  end

let reset () =
  premises := [];
  premise_codes := [];
  premise_calls := [];
  Hashtbl.reset premise_counts;
  Hashtbl.reset premised
