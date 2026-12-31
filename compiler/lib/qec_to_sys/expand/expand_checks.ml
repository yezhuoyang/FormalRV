(* P2 expand, the checks of a round: one check's circuit, how the checks are grouped, and the order of their ladders. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders

(* Templates *)

(* One check of the declared code (design 4.2). *)
let rec check_circuit ~(anc : qubit) ~(dq : int -> qubit) ~(out : band) (h : Code.oper) : prog =
  let prep, ladder, meas = check_parts ~anc ~dq ~out h in
  seq_all (prep @ ladder @ meas)

and check_parts ~(anc : qubit) ~(dq : int -> qubit) ~(out : band) (h : Code.oper) :
    prog list * prog list * prog list =
  let kind = Code.uniform_kind h in
  let general = h.Code.negative || not (kind = Some Code.PX || kind = Some Code.PZ) in
  let read_x = general || kind = Some Code.PX in
  let prep =
    (if read_x then [ Op (G1 ("H", anc)) ] else []) @ if h.Code.negative then [ Op (G1 ("Z", anc)) ] else []
  in
  let ladder =
    if general then List.map (fun (i, p) -> Op (G2 (ctrl_gate p, anc, dq i))) h.Code.sites
    else if kind = Some Code.PX then List.map (fun i -> Op (G2 ("CNOT", anc, dq i))) (Code.support h)
    else List.map (fun i -> Op (G2 ("CNOT", dq i, anc))) (Code.support h)
  in
  (prep, ladder, [ Op (Meas ((if read_x then Sys_ast.BX else Sys_ast.BZ), anc, out)) ])

(* Optimization `colour-rounds` (off by default, design 4.6a): a round's checks are emitted
   colour by colour, a greedy colouring (largest degree first) of the graph in which two
   checks conflict when their supports share a qubit.  Declared order puts neighbouring rows
   next to each other, so program-order list scheduling chains them row after row; in colour
   order every check of one colour is independent of the others and they run together.  The
   stabilizers commute (A1), so the order of their measurements is immaterial; each check
   keeps its index j (ancilla abase + j, outcome cbase + j), and C2 matches checks by the
   outcome they write. *)
let colour_rounds = ref false

(* Optimization `route-rounds` (off by default, design 4.6a): a round requests every check
   ancilla first, then runs every preparation, every ladder (colour order) and every
   measurement, so its gates form one run that P4 covers with one route over the round's
   qubits (when that fits the machine's route capacity).  Program order on every shared
   qubit is the colour order's, so the round is the colour-ordered round; C2 checks the
   grouped round as a whole against the measurement of every declared row. *)
let route_rounds = ref false

(* Optimization `round-major` (off by default, design 4.6a): an extraction over several
   parent blocks runs round by round, every present block's round in each, instead of all
   rounds of one block and then the next.  The present slots name distinct blocks
   (Qec_ast.distinct_block_slots gives a later slot on an equal block presence 0), and every
   call keeps its own ancilla and syndrome slice, so the two orders differ only by commuting
   operations on disjoint qubits and records; the blocks' rounds may then run together. *)
let round_major = ref false

(* The live check ancillas a round helper's contract allows (contract qubits - n), when
   declared: the grouped round holds every check ancilla at once, so it is emitted only
   when they fit; otherwise the round keeps one check at a time. *)
let round_room : (string -> int option) ref = ref (fun _ -> None)

(* Optimization `parallel-decode` (off by default, design 4.6a): a syndrome decode whose band is
   k whole block slots (k * rounds * |S| bits, as an extraction lays them out) becomes k
   decode jobs, one per block, in a loop whose trips read disjoint slots; with
   `pipeline-loops` the jobs run on separate decoders at once.  Every job is still charged
   its input transfer at the decoder bandwidth, its latency, one decoder, and the classical
   rate, so the machine's decoder count bounds the parallelism. *)
let parallel_decode = ref false

(* `independent-decodes` (with `parallel-decode`): the per-block jobs' loop is marked independent
   (`trips_independent`), so its trips start together without `pipeline-loops` (Beverland2022 F29: a word's
   W + 1 target blocks decoded one after another at the decoder latency each).  Trip v reads the slot
   [lo + v*slot, lo + (v + 1)*slot) and writes nothing, so trips touch disjoint records; the decoders they
   hold together are the machine's to bound, and the VM charges and checks them.  Such a loop is pipelined
   (Sysc_schedule) even without `pipeline-loops`. *)
let independent_decodes = ref false
let decode_binders : (string, unit) Hashtbl.t = Hashtbl.create 8

(* `parallel-decode` in a multi-family file: the syndrome bands (by unit and start) whose
   extraction gives every parent block, fixed or member, the same number of checks per round.
   Such a band is whole slots of that size, one per block, and its decode is cut into one job
   per slot as in a single-code file; a band of mixed codes stays one job.  Filled by
   `expand_extract_multi`; L3 checks afterwards that every decode band is tiled by its writes. *)
let uniform_syndrome : (string * string, int) Hashtbl.t = Hashtbl.create 64

(* Optimization `cell-decode` (with `parallel-decode`; off unless named): the decode of an
   extraction is cut by the independent parts of what was extracted.  `parallel-decode` cuts it
   by parent block where every parent has the same number of checks a round.  With this option an
   extraction whose parents are all surely present and literal in number is cut slot by slot,
   whatever their codes, and a slot whose extracted checks fall into decode cells
   (`Code.decode_cells`: runs of consecutive checks that share no qubit with the other runs) is
   cut cell by cell: one job per cell, reading that cell's bits of every round.  A cell's
   syndrome comes from qubits no other cell's does, as a block's does; a decoder of an inner
   patch of a concatenated block is a patch's decoder.  The jobs read exactly the bits the one
   job read (L3 tiles them by the rounds' writes), and each is charged by its own bits and names
   the round helper that wrote them, so that a streamed job's window is that of its own block's
   rounds (`Service_demand.stream_decodes`): a block with slow rounds needs fewer decoders to keep
   pace than the compile's shortest round would charge it.  It
   applies when the extraction's rounds are a literal and some slot has cells; otherwise the
   decode is as without the option.  Idle maintenance and its contract are not changed.
   Gidney2025: without it a copy between a yoked block and a hot patch decodes ten rounds of the
   block's 34,680 inner checks as one job, 0.57 ms through one decoder after the last round; the block's
   289 inner patches are cells of 120 checks. *)
let cell_decode = ref false

(* an extraction's syndrome layout, kept for its decode (by unit and band start): the band's
   width, and per slot its presence, its offset in the band, its checks a round, its cell and
   the round helper the extraction calls on it *)
type decode_slot = { ds_first : idx; ds_slice : idx; ds_per : int; ds_cell : int option; ds_round : string }

let decode_plans : (string * string, idx * decode_slot list) Hashtbl.t = Hashtbl.create 64

(* the cell of a code's extracted checks (by code name and phase) *)
let cell_memo : (string * string option, int option) Hashtbl.t = Hashtbl.create 8

let decode_cell (code : Code.block) (phase : string option) : int option =
  let k = (code.Code.name, phase) in
  match Hashtbl.find_opt cell_memo k with
  | Some c -> c
  | None ->
      let c = try Code.decode_cells (Code.phase_checks code phase) with Failure _ -> None in
      Hashtbl.replace cell_memo k c;
      c

(* Binders of the loops that extract a family merge's members, member v's block at a
   (possibly nonlinear) function of v.  The canonical product requires the members to be
   distinct blocks (`blocks=distinct(family,block)`), so two trips' member blocks are
   disjoint wherever the program is defined; scheduling may use it, and the report states it
   as a side condition. *)
let family_binders : (string, unit) Hashtbl.t = Hashtbl.create 8

(* Optimization `cat-checks` (off by default, design 4.6a): a family merge's product check
   is measured through a cat state of one check qubit per member plus a root, instead of
   one check qubit laddering onto every member in turn.  The cat is prepared in
   ceil(log2 m) doubling layers (layer l: CNOT k_i -> k_{i + 2^l}), each member's ladder
   runs from its own cat qubit, every cat qubit is read in X into an invented record band,
   and one record parity writes the declared outcome.  The layer count is read from a
   listing table indexed by the cat size (the syntax has no logarithm).
   A merge of literal factors only (no family, no dispatched index) whose product has more than
   2 * cat_chunk sites is measured the same way: its ladder, in factor order, is cut into
   chunks of cat_chunk gates (more when the cat's parity, m + 1 bits in one frame update,
   would exceed the machine's classical capacity), chunk c laddered from cat qubit c (the
   root carries chunk 0 and the rows' signs), the cat of literal size read in literal
   ceil(log2 m) layers. *)
let cat_checks = ref false
let cat_chunk = 4

(* `seam-layer` (off by default, with `cat-checks`; GidneyEkera2021 F18, Gidney2025 F22, Jacinto2026 F14): the cat has
   one qubit per site of the product, not one per block, so its checks meet the data in a single layer of gates
   and the row ladders leave the path.  The cat's preparation and readout touch only its own qubits, which is what
   lets `seam-rounds` run them beside the blocks' rounds.  The cost is qubits: (sites of the product) per round. *)
let seam_layer = ref false

(* `seam-rounds` (Sysc_seam_rounds): a merge's product checks and its extraction in one loop *)
let seam_rounds = ref false

(* the last cat round expanded: its loop binder and its preparation, which `seam-rounds` staggers *)
let seam_cat : (string * prog) option ref = ref None

(* Binders of loops the compiler builds as matchings: every trip touches qubits no other trip
   of the same loop touches (a cat layer: sources i < 2^l, targets i + 2^l). *)
let transversal_layers_ref = ref false
let independent_binders : (string, unit) Hashtbl.t = Hashtbl.create 8

(* Whether a loop's trips touch separate blocks by construction: a binder recorded here, or under
   `transversal-layers` the member loops `Transversal_rules.lower_fanout_ghz` prints, or a loop the pass `parallel-copies`
   renamed.  Scheduling hints; the VM decides. *)
let trips_independent (v : string) =
  Hashtbl.mem independent_binders v
  || (!transversal_layers_ref && String.starts_with ~prefix:"rv_ghz" v)
  || String.starts_with ~prefix:"partrip_" v

let cat_layers_table = "rvCatLayers"
let cat_pow_table = "rvPow2"

let ensure_cat_table () =
  if not (Hashtbl.mem Sys_ast.listing_tables cat_layers_table) then
    Sys_ast.register_table cat_layers_table (Array.init 65537 ceil_log2);
  (* a layer's stride 2^l read from a table: a trip clock sums table reads (DECLARED_TRIP_CLOCKS),
     not powers of its index, so each layer is charged its own width *)
  if not (Hashtbl.mem Sys_ast.listing_tables cat_pow_table) then
    Sys_ast.register_table cat_pow_table (Array.init 41 (fun l -> 1 lsl l))

let family_conditions : string list ref = ref []

(* The members of a family name different blocks.  Only then may they run together
   (`family_binders`, the cat); otherwise they run one after another, and P6 orders them by their
   accesses.  The number of families proved so is reported.  Proved in one of two ways:

   - linearly: patch(v + d) - patch(v) is exactly c d with c <> 0 (Sysc_lin's linear forms; a
     patch that reads v through a quotient, a remainder or a table has no such form);
   - from the unit's carried precondition (every call establishes it): a clause
     `forall m < B . forall n < B . m <> n -> g(m) <> g(n)`, when the patch is R + g(u) with R free
     of v and u an argument injective in v (v + c, or A - (v + c) with the subtraction exact on
     the family's range) that stays below B on that range.  GE2021's lookup targets
     `posBase + posStride*(u % segLen) + segStride*(u / segLen)`, u = W - (j + 1), are distinct
     by exactly such a clause (finding F43: without this rule they run one after another). *)
let families_proved = ref 0

(* `clone-requires`: a clone-by-value copy (`Split_residues`, named `g__x_v1_y_v2048`) has its formals
   substituted in its body while its carried `requires` still names them, so a clause about `x` says
   nothing about the body.  These are the literal values the copy's name records, for reading its clauses
   (Beverland2022 F20: without them its lookup leaf's targets are not told apart: no cat, one probe per
   round). *)
let clone_requires = ref false

let clone_literals (unit_name : string) : (string * idx) list =
  if not !clone_requires then []
  else
    let tail =
      let n = String.length unit_name in
      let rec find i =
        if i + 1 >= n then None
        else if unit_name.[i] = '_' && unit_name.[i + 1] = '_' then Some (i + 2)
        else find (i + 1)
      in
      match find 0 with Some i -> String.sub unit_name i (n - i) | None -> ""
    in
    let rec pairs = function
      | x :: v :: rest when String.length v >= 2 && v.[0] = 'v' -> (
          match int_of_string_opt (String.sub v 1 (String.length v - 1)) with
          | Some k -> (x, Lit k) :: pairs rest
          | None -> pairs (v :: rest))
      | _ :: rest -> pairs rest
      | [] -> []
    in
    pairs (String.split_on_char '_' tail)

(* The copy's formals bound to an expression its name records only as a hash (`segStride_ecb5a3b`), with
   that hash. *)
let clone_expression_formals (unit_name : string) : (string * string) list =
  if not !clone_requires then []
  else
    let n = String.length unit_name in
    let rec find i =
      if i + 1 >= n then None
      else if unit_name.[i] = '_' && unit_name.[i + 1] = '_' then Some (i + 2)
      else find (i + 1)
    in
    let tail = match find 0 with Some i -> String.sub unit_name i (n - i) | None -> "" in
    let hex c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') in
    let rec names = function
      | x :: v :: rest
        when String.length v >= 2 && v.[0] = 'e' && String.for_all hex (String.sub v 1 (String.length v - 1))
        ->
          (x, String.sub v 1 (String.length v - 1)) :: names rest
      | _ :: rest -> names rest
      | [] -> []
    in
    names (String.split_on_char '_' tail)

(* Whether [c] is the expression a copy's name records as [hex] (`Split_residues.apply`'s `fact_name`). *)
let names_hash (hex : string) (c : idx) : bool =
  List.exists (fun e -> Printf.sprintf "%x" (Hashtbl.hash (pp e) land 0xffffff) = hex) [ c; fold c ]

(* [g] with each such formal replaced by what the copy's own body [p] has in its place, kept only when the
   copy's name records that expression (so a formal is never bound to a value it does not have):
   - the coefficient on the same factor: `segStride*e` of the clause and `(cm + 2049)*e` of the merge make
     segStride = cm + 2049;
   - the divisor of the same quotient or remainder: `u/segLen` of the clause and `u/gSep` of the merge make
     segLen = gSep.
   A binding can expose the next (`segStride*(u/segLen)` needs segLen first), so the formals are tried again
   while one is bound. *)
let bind_expression_formals (unit_name : string) (p : idx) (g : idx) : idx =
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let rec subterms e =
    e
    ::
    (match e with
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> subterms a @ subterms b
    | _ -> [])
  in
  let factors = function Mul (a, b) -> [ (a, b); (b, a) ] | _ -> [] in
  let targets = List.concat_map factors (summands p) in
  let quotients e =
    List.filter_map (function Div (a, d) | Mod (a, d) -> Some (fold a, d) | _ -> None) (subterms (fold e))
  in
  let candidates g x =
    List.concat_map
      (fun t ->
        List.concat_map
          (fun (c, e) ->
            if fold c = Var x then
              List.filter_map (fun (c', e') -> if fold e' = fold e then Some c' else None) targets
            else [])
          (factors t))
      (summands (fold g))
    @ List.concat_map
        (fun (a, d) ->
          if fold d = Var x then
            List.filter_map (fun (a', c) -> if a' = a then Some c else None) (quotients p)
          else [])
        (quotients g)
  in
  let rec bind g pending =
    let bound, g =
      List.fold_left
        (fun (bound, g) (x, hex) ->
          match List.find_opt (names_hash hex) (candidates g x) with
          | Some c -> (x :: bound, fold (subst_idx [ (x, c) ] g))
          | None -> (bound, g))
        ([], g) pending
    in
    if bound = [] then g else bind g (List.filter (fun (x, _) -> not (List.mem x bound)) pending)
  in
  bind g (clone_expression_formals unit_name)

(* `literal-members`: a family of literal range whose patch is R + h(v), R free of v and h naming v and
   literals only, has distinct members when h takes distinct values over the range, each counted
   (`Sysc_prove.eval_bounded`, natural arithmetic as the VM's).  GE2021's leaf write
   `(9 - (j + 1))%4 + (9 - (j + 1))/4*7` at a point: no linear form, and its copy's `requires` names
   formals the copy lacks: without this rule its 9 members run one after another on one check qubit. *)
let literal_members = ref false
let max_enumerated_members = 4096

let members_enumerated (fn : Qec_ast.fan) (p : idx) : bool =
  !literal_members
  &&
  match (fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi) with
  | Lit lo, Lit hi when hi - lo >= 2 && hi - lo <= max_enumerated_members -> (
      let v = fn.Qec_ast.fbinder in
      let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
      let h = List.filter (fun t -> List.mem v (expr_vars t)) (summands p) in
      h <> []
      && List.for_all (fun t -> List.for_all (( = ) v) (expr_vars t)) h
      &&
      let seen = Hashtbl.create 64 in
      try
        for x = lo to hi - 1 do
          let n =
            List.fold_left
              (fun s t -> s + Sysc_prove.eval_bounded (fun y -> if y = v then x else failwith "free") t)
              0 h
          in
          if Hashtbl.mem seen n then raise Exit;
          Hashtbl.replace seen n ()
        done;
        true
      with _ -> false)
  | _ -> false

(* `cat-labels` (with `cat-checks` and `seam-layer`): a family merge over a literal range whose members are literal
   blocks and labels once the index is written out, several of them logicals of one block (a code with k > 1),
   goes through the cat as a family of distinct blocks does: a cat qubit for every site of every member, so a
   round's contact with the data is not one member after another on the check qubit.  The members of one label
   whose index and block move by constant steps are one loop: its trips act on different blocks and different cat
   qubits, the same row in each.  The loops of different labels act on the same blocks, and P6 orders them.
   Cain-Xu's table write on [[468, 36, 20]]: X on an ancilla and on the set bits of a 2,048-bit word, 59 blocks
   of 36 labels; one `fanLadderX` call a bit on the check qubit takes 452.6 ms a round. *)
let cat_labels = ref false

(* the cat qubits of the members up to which C2 simulates a labelled family at its own size
   (FORMALRV_LABELLED_SIM_CELLS) *)
let labelled_sim_cells () =
  match Option.bind (Sys.getenv_opt "FORMALRV_LABELLED_SIM_CELLS") int_of_string_opt with
  | Some n when n >= 1 -> n
  | _ -> 1600

(* SYSC_LABELLED_PLANT: a planted fault in a labelled family's own emission, for the controls of
   test/qec_to_sys/cat_labels.ml: 1 drops one contact of its last run, 2 puts its last run on the blocks after its own *)
let labelled_plant () =
  match Sys.getenv_opt "SYSC_LABELLED_PLANT" with Some "1" -> 1 | Some "2" -> 2 | _ -> 0

(* the members as (index, block, label), in index order: each a literal and no (block, label) twice; else None *)
let labelled_members (fn : Qec_ast.fan) : (int * int * int) list option =
  match (fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi) with
  | Lit lo, Lit hi when hi > lo && hi - lo <= max_enumerated_members -> (
      let at v x = fold (subst_idx [ (fn.Qec_ast.fbinder, Lit v) ] x) in
      let seen = Hashtbl.create 64 in
      try
        Some
          (List.init (hi - lo) (fun i ->
               let v = lo + i in
               match (at v fn.Qec_ast.ffactor.Qec_ast.patch, at v fn.Qec_ast.ffactor.Qec_ast.logical) with
               | Lit b, Lit j when not (Hashtbl.mem seen (b, j)) ->
                   Hashtbl.replace seen (b, j) ();
                   (v, b, j)
               | _ -> raise Exit))
      with Exit | Gexpr.Refused _ -> None)
  | _ -> None

(* the members of each label as runs (label, first index, index step, first block, block step > 0, count):
   member t of a run has index v0 + dv t and block b0 + db t.  A run is read from its least block upwards, so
   the data and the cat qubits of its trips rise with t and only the index may fall. *)
let label_runs (members : (int * int * int) list) : (int * int * int * int * int * int) list =
  let labels = List.sort_uniq compare (List.map (fun (_, _, j) -> j) members) in
  List.concat_map
    (fun j ->
      let ms =
        List.sort
          (fun (_, a) (_, b) -> compare a b)
          (List.filter_map (fun (v, b, l) -> if l = j then Some (v, b) else None) members)
      in
      let rec go acc cur = function
        | [] -> List.rev (match cur with None -> acc | Some r -> r :: acc)
        | (v, b) :: rest -> (
            match cur with
            | None -> go acc (Some (j, v, 0, b, 0, 1)) rest
            | Some (_, v0, _, b0, _, 1) -> go acc (Some (j, v0, v - v0, b0, b - b0, 2)) rest
            | Some (_, v0, dv, b0, db, n) when v = v0 + (dv * n) && b = b0 + (db * n) ->
                go acc (Some (j, v0, dv, b0, db, n + 1)) rest
            | Some r -> go (r :: acc) (Some (j, v, 0, b, 0, 1)) rest)
      in
      go [] None ms)
    labels

let members_injective ?(unit_name = "") (fn : Qec_ast.fan) : bool =
  let v = fn.Qec_ast.fbinder and d = "rv_member_gap" in
  let p = fold fn.Qec_ast.ffactor.Qec_ast.patch in
  let p' = fold (subst_idx [ (v, Add (Var v, Var d)) ] p) in
  let linear =
    match Linear_facts.fsub (Linear_bounds.form_of p') (Linear_bounds.form_of p) with
    | [ (x, c) ], 0 -> x = d && c <> 0
    | _ -> false
  in
  let mentions e = List.mem v (expr_vars e) in
  let by_requires () =
    match Hashtbl.find_opt unit_requires unit_name with
    | None -> false
    | Some r ->
        (* lo <= v <= hi - 1 and the unit's unconditional comparisons, for the second prover *)
        let c0 = Sysc_prove.empty () in
        let pv = Sysc_prove.poly c0 (Var v) in
        let ctx =
          List.fold_left
            (fun c (x, y) ->
              Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
            (Sysc_prove.extend
               (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 fn.Qec_ast.flo)))
               (Sysc_prove.psub
                  (Sysc_prove.psub (Sysc_prove.poly c0 fn.Qec_ast.fhi) pv)
                  (Sysc_prove.pconst 1)))
            (Linear_bounds.ge_pairs r)
        in
        let geq a b = try Sysc_prove.geq ~ctx a b with _ -> false in
        (* the arguments of the quotients and remainders of the patch, and v itself *)
        let args = ref [ Var v ] in
        let rec scan (e : idx) =
          match e with
          | Div (a, b) | Mod (a, b) ->
              if mentions a && not (List.mem a !args) then args := a :: !args;
              scan a;
              scan b
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) ->
              scan a;
              scan b
          | _ -> ()
        in
        scan p;
        let injective_arg u =
          match fold u with
          | Var x -> x = v
          | (Add (Var x, c) | Add (c, Var x)) when x = v -> not (mentions c)
          | Sub (a, w) when not (mentions a) -> (
              match fold w with
              | Var x when x = v -> geq a w
              | (Add (Var x, c) | Add (c, Var x)) when x = v && not (mentions c) -> geq a w
              | _ -> false)
          | _ -> false
        in
        let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
        (* with `clone-requires`, only the summands of g(u) that mention v: g(u) = A + h(u) with A free of v,
           so the clause's g(m) <> g(n) for m <> n is h(m) <> h(n), and the patch B + h(v), B free of v, is
           injective whatever A is (a copy's formal standing alone, `posBase`, need not be bound) *)
        let keys e =
          List.filter_map
            (fun t ->
              if !clone_requires && not (mentions t) then None else Some (Polynomial_forms.canon_key (fold t)))
            (summands (fold e))
        in
        List.exists
          (fun (cl : Requires.clause) ->
            match cl with
            | {
             Requires.qvars = [ (m, b1); (n, b2) ];
             premise = [ { Requires.rel = Requires.Ne; lhs = pl; rhs = pr } ];
             disj = [ { Requires.rel = Requires.Ne; lhs = gl; rhs = gr } ];
            }
              when fold b1 = fold b2
                   && ((fold pl = Var m && fold pr = Var n) || (fold pl = Var n && fold pr = Var m))
                   && fold gr = fold (subst_idx [ (m, Var n) ] gl) ->
                let gl = subst_idx (clone_literals unit_name) gl in
                (* the quantifier's bound too: a copy's `W_v16` makes `∀ m < W` range below 16 *)
                let b1 = fold (subst_idx (clone_literals unit_name) b1) in
                List.exists
                  (fun u ->
                    injective_arg u
                    && geq b1 (Add (u, Lit 1))
                    &&
                    let gk = keys (bind_expression_formals unit_name p (subst_idx [ (m, u) ] gl)) in
                    (* the patch is g(u) plus summands free of v *)
                    let rest =
                      List.fold_left
                        (fun rest k ->
                          match rest with
                          | None -> None
                          | Some ts ->
                              let rec drop = function
                                | [] -> None
                                | t :: r ->
                                    if Polynomial_forms.canon_key (fold t) = k then Some r
                                    else Option.map (fun r -> t :: r) (drop r)
                              in
                              drop ts)
                        (Some (summands p))
                        gk
                    in
                    match rest with Some ts -> List.for_all (fun t -> not (mentions t)) ts | None -> false)
                  !args
            | _ -> false)
          r
  in
  (* linear once the unit's requires make its truncated subtractions exact (`F - 1376` with
     `1376 <= F` carried): under those facts and lo <= v, 1 <= d, v + d <= hi - 1, the patch at
     v + d is the patch at v plus a nonzero multiple of d (Exact_forms.exact reads a subtraction
     linearly only where the facts prove it does not truncate) *)
  let linear_exact () =
    match Hashtbl.find_opt unit_requires unit_name with
    | None -> false
    | Some r -> (
        let ge, ne = Linear_bounds.facts_of_requires r in
        try
          Linear_bounds.with_facts ~ge ~ne (fun () ->
              let lo = Exact_forms.exact (fold fn.Qec_ast.flo)
              and hi = Exact_forms.exact (fold fn.Qec_ast.fhi) in
              let range =
                [
                  Linear_facts.fsub ([ (v, 1) ], 0) lo;
                  ([ (d, 1) ], -1);
                  Linear_facts.fsub hi ([ (v, 1); (d, 1) ], 1);
                ]
              in
              Linear_bounds.with_facts ~ge:range (fun () ->
                  match Linear_facts.fsub (Exact_forms.exact p') (Exact_forms.exact p) with
                  | [ (x, c) ], 0 -> x = d && c <> 0
                  | _ -> false))
        with _ -> false)
  in
  let by_exact = (not linear) && linear_exact () in
  let by_req = (not linear) && (not by_exact) && by_requires () in
  let by_enum = (not linear) && (not by_exact) && (not by_req) && members_enumerated fn p in
  let ok = linear || by_exact || by_req || by_enum in
  if Sys.getenv_opt "SYSC_FAMILY_TRACE" <> None then
    Printf.eprintf "[family] %s: members over %s, patch %s: %s\n%!" unit_name v (pp p)
      (if linear then "distinct (linear)"
       else if by_exact then "distinct (linear, its subtractions exact by the unit's requires)"
       else if by_req then "distinct (by the unit's requires)"
       else if by_enum then "distinct (every member's block counted)"
       else "not proved distinct: serial");
  if ok then incr families_proved;
  ok

let colour_order ?(checks : Code.oper list option) (code : Code.block) : int list =
  let stabs = Array.of_list (Option.value ~default:code.Code.stabs checks) in
  let n = Array.length stabs in
  let holders = Hashtbl.create 1024 in
  Array.iteri
    (fun j (h : Code.oper) ->
      List.iter
        (fun q -> Hashtbl.replace holders q (j :: Option.value ~default:[] (Hashtbl.find_opt holders q)))
        (Code.support h))
    stabs;
  let nbrs =
    Array.init n (fun j ->
        List.sort_uniq compare
          (List.filter
             (fun k -> k <> j)
             (List.concat_map
                (fun q -> Option.value ~default:[] (Hashtbl.find_opt holders q))
                (Code.support stabs.(j)))))
  in
  let by_degree =
    List.stable_sort (fun a b -> compare (List.length nbrs.(b)) (List.length nbrs.(a))) (List.init n Fun.id)
  in
  let colour = Array.make n (-1) in
  List.iter
    (fun j ->
      let used = List.filter_map (fun k -> if colour.(k) >= 0 then Some colour.(k) else None) nbrs.(j) in
      let rec least c = if List.mem c used then least (c + 1) else c in
      colour.(j) <- least 0)
    by_degree;
  List.stable_sort (fun a b -> compare colour.(a) colour.(b)) (List.init n Fun.id)

(* Optimization `layered-rounds` (with `route-rounds`, design 4.6a): the grouped round's
   ladders are emitted step by step.  Each check's gates get steps greedily, in a check order
   chosen among a few candidates for the fewest steps: a gate takes the least step its
   check's ancilla and its data qubit have free and that follows every gate of an earlier
   check that acts on the same data qubit with another Pauli (CNOT target: X; control or CZ:
   Z; CY target: Y).  Gates of one Pauli on a qubit commute, so on every qubit the operations
   that do not commute keep the check order, and the round is the checks run one after
   another in that order, up to commuting gates; C2 checks exactly that.  The check order is
   also the ancillas' definition order. *)
let layered_rounds = ref false

(* `reset-once`: a destructive readout followed at once by a `prepare` of the same block keeps one
   re-encoding, the `prepare`'s.  The readout's own 27 rounds would protect a block about to be reset. *)
let reset_once = ref false
let read_before_reset = ref false

(* the readouts that keep no rounds of their own, per unit and band, for the listing's demand (L2) *)
let reads_before_reset : (string * string, unit) Hashtbl.t = Hashtbl.create 16

(* `merge-prep`: a fresh block prepared right before a merge takes it (J26 F21, the merged-code argument:
   the merge's own rounds establish the block's checks, so the preparation keeps only its physical layer) *)
let merge_prep = ref false
let prep_before_merge = ref false
let preps_before_merge : (string * string, unit) Hashtbl.t = Hashtbl.create 16

(* `transversal-layers` (`expand_transversal`) *)
let transversal_layers = transversal_layers_ref

(* The machine's route capacity: a layered round is emitted only when its qubits fit one route
   (step-major order puts few consecutive gates on shared qubits, so P4's per-bundle routes
   would otherwise route nearly every gate on its own). *)
let route_capacity = ref max_int

(* Optimization `heavy-route` (with `route-rounds`; off unless named): a grouped round too large
   for one route, so not layered as a whole, runs its heavy checks (more than [heavy_weight]
   sites) after the others and packed.  The heavy checks' ancillas are defined after the light
   checks' operations, so P4 gives the heavy gates a run of their own and one route over their
   qubits, which must fit one route; their ladders are emitted step by step, as `layered-rounds`
   emits a whole round's (`layer_ladders`).  Without it P4 routes each heavy check's ladder on
   its own, and a qubit is in one live route at a time: two heavy checks that share a qubit run
   their whole ladders one after the other.  On every qubit the operations that do not commute
   keep the checks' definition order (the light checks, then the heavy ones in the layering's
   order), so the round is the checks run one after another in that order; C2 checks exactly
   that (`Round_templates.check_helper`), and L1 the timed round.
   Gidney2025's yoked block [[34969,194,44]]: 62 checks of 176 sites over 5,739 qubits; its
   round takes 37,325 ns, four ladders of 8,800 ns in a row. *)
let heavy_route = ref false
let heavy_weight = 16

(* Optimization `local-rounds` (off by default): a syndrome round
   inside one patch is not routed.  The rule, general over codes and helpers: a two-qubit gate
   of a round helper whose two operands both lie in that helper's own patch extraction (a
   data qubit `dbase + i`, i < n of the helper's own code, in the helper's block register, or
   a check ancilla the helper requests itself) needs no route.  Every other two-qubit gate,
   in particular every gate with an operand outside the patch, still needs a completed route.
   P4 applies it (Sysc_syscall.patch_local); C4 (Sysc_check.syscalls) and L1
   (Round_helper_check.check_round) derive the same operand set from the helper's own name, code
   and requests, independently.  P2 is unchanged: the templates it chooses (and the route
   capacity that gates `layered-rounds`) are the same with the option on or off.
   Scope: the rule holds only for a helper whose checks each lie in one patch (`local_round`
   below, read from the code's declaration and the helper's phase alone): the code is one
   planar patch, or its block is tiled into equal planar patches and every check the helper
   measures is a face of one of them (a yoked block's inner phase).  A helper with a check that
   couples several patches, or reaches across its block (the yoked outer phase), keeps every
   route with the option on. *)
let local_rounds = ref false

(* One planar patch: w * w = n, every check of every phase a face of it. *)
let planar_patch (c : Code.block) : bool =
  let n = c.Code.n in
  let w = int_of_float (Float.round (sqrt (float_of_int n))) in
  w >= 1 && w * w = n && Code.faces_of_tiles ~n ~w c.Code.stabs

(* The checks of round helper [name] (every check of its code, or its phase's) are faces of
   tiles of one width: the widths tried are every w >= 1 whose square divides n.  A code that is
   one planar patch passes with w * w = n; a yoked block's inner phase (its checks inside d x d
   patches laid out patch by patch) with w = d; its outer phase, whose checks join patches, with
   none. *)
let local_round (code : Code.block) (name : string) : bool =
  (* a contact variant's contacts reach the caller's cat qubits: it keeps its route *)
  (not (Hashtbl.mem contact_variants name))
  &&
  let c = helper_code code name in
  let n = c.Code.n in
  let rec widths w acc =
    if w * w > n then acc else widths (w + 1) (if n mod (w * w) = 0 then w :: acc else acc)
  in
  let checks = helper_checks code name in
  List.exists (fun w -> Code.faces_of_tiles ~n ~w checks) (widths 1 [])

(* `local-rounds`: the round helpers that keep every route in this compile.  L2b
   (Round_blocks.round_blocks) did not prove that some call of each names one block of its code
   that the calling unit holds, so the rule does not apply to them: `Sysc.compile` compiles
   again with them here.  Empty unless that happened. *)
let routed_helpers : string list ref = ref []

(* `local-rounds` applies to round helper [name] (its own code, else the file's [code]). *)
let patch_local_helper (code : Code.block) (name : string) : bool =
  !local_rounds && is_round_helper name && (not (List.mem name !routed_helpers)) && local_round code name

(* C4's rule for unit [name]: the code to read the rule from, or None when the rule is off or the
   unit is a round helper that keeps its routes (C4 then requires a route for every gate of it). *)
let c4_local_rounds (code : Code.block) (name : string) : Code.block option =
  if !local_rounds && not (List.mem name !routed_helpers) then Some code else None

(* The file's code while `local-rounds` is on (set with it by `Sysc.compile`), for a pass that
   has no code at hand (P6's contract cap). *)
let local_rounds_code : Code.block option ref = ref None

(* Hook-safe ladders (docs/design/STIM_LER_EXPORT.md, "Hook order").  A
   fault on a check's ancilla between two of its gates spreads the check's Pauli onto the data
   qubits the ladder has still to reach (a hook).  After two gates of a weight-4 face that is a
   pair of data qubits, and when the pair lies along a logical of the same Pauli, hooks build that
   logical from half as many faults: the d = 27 rounds compiled in declared order measure 14
   against Z̄ (Stim's shortest graph-like error), their Z checks laddering one row's two sites
   last while Z̄ runs along a row.  A face's ladder therefore takes last two sites that lie across
   its Pauli's logical: one column when that logical runs along a row of the tile, one row when it
   runs along a column (the N and Z orders of a surface patch).
   Read from the declaration alone, as `Code.faces_of_tiles` reads tiles: the tile width is one whose
   faces the checks are, and the direction is where the code's declared logicals of the check's
   Pauli meet a tile, in two or more sites of one row or of one column.  A check that is not a
   weight-4 face, has mixed letters or a sign, or whose Pauli's logicals run in no single
   direction keeps its declared order.  The gates of one check commute, so the order changes no
   measured operator: C2 and L1 compare each check's simulated outcome and are unchanged. *)

(* [checks] in hook-safe ladder order, each with whether its order was set here *)
let hook_safe (code : Code.block) (checks : Code.oper list) : (Code.oper * bool) list =
  match Code.face_width code.Code.n checks with
  | None -> List.map (fun h -> (h, false)) checks
  | Some w ->
      let dir = function
        | Code.PX -> Code.logical_direction code ~w Code.PX
        | Code.PZ -> Code.logical_direction code ~w Code.PZ
        | _ -> None
      in
      let dx = dir Code.PX and dz = dir Code.PZ in
      List.map
        (fun (h : Code.oper) ->
          let d = match Code.uniform_kind h with Some Code.PX -> dx | Some Code.PZ -> dz | _ -> None in
          match (d, Code.uniform_kind h) with
          | Some d, Some p when (not h.Code.negative) && List.length h.Code.sites = 4 ->
              let supp = List.sort compare (Code.support h) in
              let base = List.hd supp / (w * w) * (w * w) in
              let r x = (x - base) / w and c x = (x - base) mod w in
              (* first the two sites of one column (logical along a row) or of one row *)
              let key x = if d = `Row then (c x, r x) else (r x, c x) in
              let ordered = List.sort (fun a b -> compare (key a) (key b)) supp in
              ({ h with Code.sites = List.map (fun i -> (i, p)) ordered }, true)
          | _ -> (h, false))
        checks

(* [split j]: the number of leading gates of check j's ladder that run before the rest (its
   hook-safe first pair), or None when its gates may run in any order; either part of a split
   ladder may go first, and the one that finishes sooner does.  The constraint costs steps: a
   round is its checks one after another, so on a data qubit the gates of one Pauli wait for the
   other's, and with every ladder split one step more (GE2021's machine, d = 27: 1,125 ns instead
   of 1,075 ns; d = 5 unchanged, d = 7 25 ns).  Neither a uniform choice per Pauli (the textbook
   schedules) nor reordering the last checks first removed it; the textbook four-step round
   interleaves X and Z checks in no order of the checks, which C2 and L1 refuse. *)
let layer_ladders ?(split : int -> int option = fun _ -> None) (stabs : Code.oper array)
    (orders : int list list) (ladder : int -> (int * char * prog) list) : int list * (int * int * prog) list =
  let run order =
    let occupied = Hashtbl.create 4096 and last = Hashtbl.create 4096 in
    let placed = ref [] and depth = ref 0 in
    List.iter
      (fun j ->
        let lb (q, c, _) =
          List.fold_left
            (fun m c' ->
              if c' = c then m else max m (Option.value ~default:0 (Hashtbl.find_opt last (q, c'))))
            0 [ 'X'; 'Y'; 'Z' ]
        in
        let all = ladder j in
        (* the steps a group order gets: each group after the one before, each gate at the least step
         its data qubit and the check's ancilla have free (the gates of one check have distinct data
         qubits, so only the ancilla's steps are tracked here) *)
        let steps groups =
          let taken = Hashtbl.create 8 in
          List.rev
            (snd
               (List.fold_left
                  (fun (floor, acc) group ->
                    let gates = List.stable_sort (fun a b -> compare (lb a) (lb b)) group in
                    List.fold_left
                      (fun (top, acc) ((q, _, _) as g) ->
                        let rec free t =
                          if Hashtbl.mem taken t || Hashtbl.mem occupied (q, t) then free (t + 1) else t
                        in
                        let t = free (max (lb g) floor + 1) in
                        Hashtbl.replace taken t ();
                        (max top t, (t, g) :: acc))
                      (floor, acc) gates)
                  (0, []) groups))
        in
        let finish l = List.fold_left (fun m (t, _) -> max m t) 0 l in
        (* a hook-safe ladder keeps its two pairs apart; either pair may go first *)
        let chosen =
          match split j with
          | Some k ->
              let a = List.filteri (fun i _ -> i < k) all and b = List.filteri (fun i _ -> i >= k) all in
              let first = steps [ a; b ] and second = steps [ b; a ] in
              if finish second < finish first then second else first
          | None -> steps [ all ]
        in
        List.iter
          (fun (t, (q, c, op)) ->
            Hashtbl.replace occupied (q, t) ();
            Hashtbl.replace last (q, c) (max t (Option.value ~default:0 (Hashtbl.find_opt last (q, c))));
            depth := max !depth t;
            placed := (t, j, op) :: !placed)
          chosen)
      order;
    (!depth, List.rev !placed)
  in
  let best = ref None in
  List.iter
    (fun order ->
      let d, placed = run order in
      match !best with Some (d', _, _) when d' <= d -> () | _ -> best := Some (d, order, placed))
    orders;
  ignore stabs;
  match !best with
  | Some (_, order, placed) -> (order, List.stable_sort (fun (a, _, _) (b, _, _) -> compare a b) placed)
  | None -> ([], [])

let reset () =
  transversal_layers_ref := false;
  read_before_reset := false;
  prep_before_merge := false;
  colour_rounds := false;
  route_rounds := false;
  round_major := false;
  parallel_decode := false;
  independent_decodes := false;
  Hashtbl.reset decode_binders;
  cell_decode := false;
  Hashtbl.reset decode_plans;
  Hashtbl.reset cell_memo;
  Hashtbl.reset uniform_syndrome;
  Hashtbl.reset family_binders;
  cat_checks := false;
  Hashtbl.reset independent_binders;
  family_conditions := [];
  families_proved := 0;
  literal_members := false;
  cat_labels := false;
  layered_rounds := false;
  reset_once := false;
  Hashtbl.reset reads_before_reset;
  merge_prep := false;
  seam_layer := false;
  seam_rounds := false;
  seam_cat := None;
  Hashtbl.reset preps_before_merge;
  clone_requires := false;
  transversal_layers := false;
  route_capacity := max_int;
  heavy_route := false;
  local_rounds := false;
  routed_helpers := [];
  local_rounds_code := None
