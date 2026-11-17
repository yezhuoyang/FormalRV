(* C2: the template checker (obligations 1 and 2; design 4.2).

   Translation validation of the emitted VPC against the declared code, by
   stabilizer simulation with symbolic outcomes (Sysc_stab):

   - every check of every round helper: the emitted circuit, run on its fresh
     ancilla and on physical Choi pairs of the data it touches, must leave
     exactly the state of "measure the declared signed stabilizer row, outcome =
     the bit it writes" -- for every input, not only code states;
   - every merge: the emitted round loop, unrolled at the declared distance,
     after the helper's |+> preparation and followed by the split, must leave
     exactly the state of "measure P = the product of the declared
     representatives, outcome = the parity of the last check pair", for every
     identification of its symbolic block indices (aliasing included).

   Equality is of stabilizer groups with affine signs: every generator of the
   specification's group must lie in the implementation's group with the same
   sign, once the specification's outcome is replaced by the implementation's.
   Both states are pure on the same data and reference qubits, so containment is
   equality; in particular every ancilla ends in product with the data. *)

open Gexpr
open Sysc_ir
module T = Sysc_stab

exception Mismatch of string
let mismatch fmt = Printf.ksprintf (fun s -> raise (Mismatch s)) fmt

let subst_env env e = if env = [] then fold e else fold (subst_idx (List.map (fun (v, n) -> (v, Lit n)) env) e)
let lit_of env e = match subst_env env e with Lit n -> n | e -> mismatch "index `%s` is not literal in a template" (pp e)

let ck env e = Sysc_lin.canon_key (subst_env env e)

let raw_key env = function
  | QD e -> "d:" ^ ck env e
  | QP e -> "p:" ^ ck env e
  | QA e -> "a:" ^ ck env e
  | QG (g, e) -> g ^ ":" ^ ck env e

let bkey env = function
  | BQ (k, lo, _) | BA (k, lo, _) -> ckind_pretty k ^ ":" ^ ck env lo
  | BI (g, lo, _) -> g ^ ":" ^ ck env lo
  | BS (r, i) -> "src:" ^ Qppm_ast.creg_pretty r ^ ck env i

(* The straight-line operations of a fragment, loops unrolled at literal bounds. *)
let rec unroll env (p : prog) : (op * (string * int) list) list =
  match p with
  | Skip | Def _ | IDef _ -> []
  | Op o -> [ (o, env) ]
  | Seq (a, b) -> unroll env a @ unroll env b
  | For (v, lo, hi, b) ->
      let lo = lit_of env lo and hi = lit_of env hi in
      (* a group defined in the body is fresh on every trip (P4/P5 allocate it per trip) *)
      let defs = fold_prog (fun acc -> function Def (g, _, _) | IDef (g, _, _) -> g :: acc | _ -> acc) [] b in
      List.concat_map (fun i ->
        let b = if defs = [] then b else
          Sysc_opt.rename_groups (fun g -> if List.mem g defs then Printf.sprintf "%s#%s%d" g v i else g) b in
        unroll ((v, i) :: env) b) (List.init (max 0 (hi - lo)) (fun k -> lo + k))
  | Guard _ | GuardNot _ | Call _ | Cases _ -> mismatch "a template fragment contains a guard, a call or a case"

type sim = { t : T.t; data : string list; outs : (string, T.aff) Hashtbl.t }

(* Run a fragment.  `key` names each qubit; `is_data` says which names carry
   input data (and so get a Choi reference); every other qubit starts in |0>. *)
(* Classical control in a simulated fragment (`product-ladders`, S1 phase 2a):
   - a source record cell (`src:` key) that no operation wrote reads `source key`, a value of
     the instance (the host input it stands for); without `source` it is refused as before;
   - an operation whose environment binds `?g` to k runs under guard k of `guards`: its bands,
     one bit each, must hold constant values when the operation is reached (records computed
     from source cells and constants), and it runs only when all are 1 (all 0 when `negated k`).
     A guard on a measured
     (random) record is refused: the simulation does not branch. *)
let guard_name = "?g"
(* SYSC_C2_TRACE=1 (diagnostic): the size of each simulated fragment and the time of its comparison *)
let c2_trace = Sys.getenv_opt "SYSC_C2_TRACE" = Some "1"
(* [recycle]: a fresh qubit whose last operation measures it is reset to |0> after that measurement (an
   affine sign update: the measured qubit is in product with the rest) and its tableau index serves the next
   fresh qubit, so the tableau holds the data, their references and the fresh qubits live at once, not every
   check ancilla of every round (an LP24 merge: 6,689 fresh qubits, a tableau of 10,025 for 1,668 data).  Only
   for a fragment whose state is compared on the data and references alone (`against`: check_merge and the family
   instances). *)
(* A simulation in two phases.  [prepare] evaluates every name the fragment uses (qubit keys, record keys, guard
   bands, the bits a parity reads, source cells): index normalization (Sysc_lin, Gexpr) shares memo tables, so it
   runs on the caller's domain.  [run] is the tableau work on those strings alone, so the runs of independent
   fragments may go in parallel (Work_pool).  A name that does not evaluate keeps its error, raised when its
   operation runs, as a single pass raised it. *)
type step =
  | SG1 of string * string                          (* a gate on a qubit key *)
  | SG2 of string * string * string
  | SMeas of Sys_ast.basis * string * string        (* basis, qubit key, record key *)
  | SPar of string list * string                    (* the read bits (their XOR), the destination *)
  | SNop
  | SFail of exn                                    (* a name that does not evaluate, or an operation C2 refuses *)

type plan = {
  p_data : string list; p_fresh : string list; p_plus : string list;
  p_steps : step array;
  p_guards : (string * bool, exn) result list array;  (* each operation's guard bits and the value each must hold *)
  p_retires : (string * Sys_ast.basis) list array;
  p_nfresh : int; p_recycle : bool;
  p_source : (string, (bool, exn) result) Hashtbl.t;   (* the source cells the fragment reads *)
}

let prepare ~(key : (string * int) list -> qubit -> string) ~(is_data : string -> bool)
    ?(plus = []) ?(source : (string -> bool) option) ?(guards : (int -> band list) option)
    ?(negated : int -> bool = fun _ -> false) ?(recycle = false)
    (ops : (op * (string * int) list) list) : plan =
  (* each operand's key, computed once (a data key normalizes a symbolic address: computed per pass and per
     operand, it was most of an LP24 merge's check) *)
  let ops_a = Array.of_list ops in
  let op_keys = Array.map (fun (o, env) -> List.map (fun q -> (q, key env q)) (op_qubits o)) ops_a in
  (* `is_data` once per key (it is read per operand below) *)
  let is_data =
    let seen = Hashtbl.create 1024 in
    fun k -> match Hashtbl.find_opt seen k with
      | Some b -> b
      | None -> let b = is_data k in Hashtbl.replace seen k b; b in
  (* the keys in first-use order; a table for membership (a list scan per operand was
     quadratic in the fragment's size) *)
  let plus = List.map (fun q -> key [] q) plus in
  let keys = ref [] and seen = Hashtbl.create 1024 in
  let note k = if not (Hashtbl.mem seen k) then (Hashtbl.replace seen k (); keys := k :: !keys) in
  List.iter note plus;
  Array.iter (List.iter (fun (_, k) -> note k)) op_keys;
  let keys = List.rev !keys in
  let data = List.filter is_data keys and fresh = List.filter (fun k -> not (is_data k)) keys in
  (* recycling: each fresh key's last operation (-1: the `plus` preparation), and the keys an operation retires
     (its last use, a measurement of that qubit) *)
  let last = Hashtbl.create 1024 in
  if recycle then begin
    List.iter (fun k -> Hashtbl.replace last k (-1)) plus;
    Array.iteri (fun i ks -> List.iter (fun (_, k) -> if not (is_data k) then Hashtbl.replace last k i) ks) op_keys
  end;
  let retires = Array.make (Array.length ops_a) [] in
  if recycle then
    Hashtbl.iter (fun k i -> if i >= 0 then match fst ops_a.(i) with
        | Meas (b, q, _) when List.assq q op_keys.(i) = k -> retires.(i) <- (k, b) :: retires.(i)
        | _ -> ()) last;
  (* the fresh indices needed: all of them, or (recycling) the most live at once *)
  let nfresh =
    if not recycle then List.length fresh
    else begin
      let live = Hashtbl.create 1024 and peak = ref 0 and cur = ref 0 in
      let use k = if not (is_data k) && not (Hashtbl.mem live k) then (Hashtbl.replace live k (); incr cur; peak := max !peak !cur) in
      List.iter use plus;
      Array.iteri (fun i ks ->
          List.iter (fun (_, k) -> use k) ks;
          List.iter (fun (k, _) -> Hashtbl.remove live k; decr cur) retires.(i)) op_keys;
      !peak
    end in
  (* a source record cell (`src:` key) that no operation wrote reads `source key` *)
  let src = Hashtbl.create 8 in
  let read k = (match source with
    (* a `mask=record` member's bit, a record of the unit written before the merge, reads the same way *)
    | Some f when (String.starts_with ~prefix:"src:" k || String.starts_with ~prefix:(ckind_pretty Rec ^ ":") k)
                  && not (Hashtbl.mem src k) ->
        Hashtbl.replace src k (try Ok (f k) with e -> Error e)
    | _ -> ()); k in
  let guard_bits env = List.concat_map (fun (x, gid) ->
      if x <> guard_name then []
      else match guards with
        | None -> [ Error (Mismatch "a guarded operation in a fragment without guards") ]
        | Some g ->
            match g gid with
            | exception e -> [ Error e ]
            | bands -> let want = not (negated gid) in List.map (fun b ->
                try Ok (read (match b with
                  | BQ (_, _, l) | BA (_, _, l) | BI (_, _, l) when lit_of env l <> 1 ->
                      mismatch "a guard on a band of several bits is not simulated"
                  | b -> bkey env b), want)
                with e -> Error e) bands) env in
  let step i (o, env) =
    let k q = List.assq q op_keys.(i) in
    try match o with
    | G1 (g, q) -> SG1 (g, k q)
    | G2 (g, a, b) -> SG2 (g, k a, k b)
    | Meas (b, q, r) -> SMeas (b, k q, bkey env r)
    | Parity (_, _, _, bs, _, _) when List.length bs > 1 ->
        (* the AND of several bands' parities is not affine in the outcomes *)
        mismatch "a record parity over %d bands (a conjunction) is not simulated" (List.length bs)
    | Parity (v, n, mask, bs, dst, _) ->
        (* the destination bit is the XOR of every read bit whose mask is 1 *)
        let reads = ref [] in
        for w = 0 to lit_of env n - 1 do
          let env' = (v, w) :: env in
          if lit_of env' mask <> 0 then
            List.iter (fun b ->
              let base, len = match b with
                | BQ (_, lo, l) | BA (_, lo, l) | BI (_, lo, l) -> (lo, lit_of env' l)
                | BS (_, i) -> (i, 1) in
              for k = 0 to len - 1 do
                reads := read (bkey env' (match b with
                  | BQ (c, _, _) -> BQ (c, Add (base, Lit k), Lit 1)
                  | BA (c, _, _) -> BA (c, Add (base, Lit k), Lit 1)
                  | BI (g, _, _) -> BI (g, Add (base, Lit k), Lit 1)
                  | BS (r, _) -> BS (r, base))) :: !reads
              done) bs
        done;
        SPar (List.rev !reads, bkey env dst)
    | Frame _ | Decode _ -> SNop
    | o -> mismatch "unexpected operation in a template fragment: %s" (op_pretty o)
    with e -> SFail e in
  { p_data = data; p_fresh = fresh; p_plus = plus; p_steps = Array.mapi step ops_a
  ; p_guards = Array.map (fun (_, env) -> guard_bits env) ops_a; p_retires = retires; p_nfresh = nfresh
  ; p_recycle = recycle; p_source = src }

let run (p : plan) : sim =
  let nd = List.length p.p_data in
  let t = T.create (p.p_nfresh + 2 * nd) in
  let index = Hashtbl.create 32 in
  List.iteri (fun i k -> Hashtbl.replace index k i) p.p_data;
  let free = ref [] and next = ref (2 * nd) in
  if not p.p_recycle then List.iteri (fun i k -> Hashtbl.replace index k (2 * nd + i)) p.p_fresh;
  (* data i ~ reference nd + i: the Choi state, in one pass over the rows *)
  T.apply_gates t (Array.of_list (List.concat (List.init nd (fun i -> T.rgates1 "H" i @ T.rgates2 "CNOT" i (nd + i)))));
  let ixk k =
    match Hashtbl.find_opt index k with
    | Some i -> i
    | None ->
        (* recycling: a fresh qubit's first use takes a free index (|0>) or the next one *)
        let i = match !free with i :: r -> free := r; i | [] -> let i = !next in incr next; i in
        Hashtbl.replace index k i; i in
  List.iter (fun k -> T.h t (ixk k)) p.p_plus;
  let outs = Hashtbl.create 16 in
  let read_bit (k : string) : T.aff option = match Hashtbl.find_opt outs k with
    | Some a -> Some a
    | None ->
        (match Hashtbl.find_opt p.p_source k with
         | Some (Ok b) -> Some (T.aconst b)
         | Some (Error e) -> raise e
         | None -> None) in
  let runs i = List.for_all (function
      | Error e -> raise e
      | Ok (k, want) ->
          match read_bit k with
          | Some { T.c; vs = [] } -> c = want
          | Some _ -> mismatch "a guard reads %s, a measured record: the simulation does not branch" k
          | None -> mismatch "a guard reads %s, which the fragment never wrote" k) p.p_guards.(i) in
  (* consecutive gates are applied in one pass over the rows (Sysc_stab.apply_gates); any other operation, and
     the end, applies the gates before it *)
  let pending = ref [] in
  let flush () = if !pending <> [] then (T.apply_gates t (Array.of_list (List.rev !pending)); pending := []) in
  Array.iteri (fun pos s ->
    let ran = runs pos in
    (match s with SG1 _ | SG2 _ -> () | _ -> flush ());
    (if ran then match s with
    | SG1 (g, q) -> pending := List.rev_append (T.rgates1 g (ixk q)) !pending
    | SG2 (g, a, b) -> pending := List.rev_append (T.rgates2 g (ixk a) (ixk b)) !pending
    | SMeas (b, q, r) ->
        let pl = match b with Sys_ast.BX -> Code.PX | Sys_ast.BZ -> Code.PZ in
        Hashtbl.replace outs r (T.measure t [ (ixk q, pl) ])
    | SPar (reads, dst) ->
        let acc = List.fold_left (fun acc k -> match read_bit k with
            | Some a -> T.axor acc a
            | None -> mismatch "a record parity reads %s, which the fragment never wrote" k) (T.aconst false) reads in
        Hashtbl.replace outs dst acc
    | SNop -> ()
    | SFail e -> raise e);
    (* recycling: the qubits this operation measured for the last time, back to |0>: an X-basis outcome turned
       into a Z one by H, then X^m (m its outcome) flips the sign of every row with Z there.  A measurement its
       guard skipped measured nothing: that qubit is not recycled. *)
    if ran && p.p_retires.(pos) <> [] then flush ();
    if ran then List.iter (fun (k, b) ->
        let i = Hashtbl.find index k in
        let m = match s with SMeas (_, _, r) -> (match Hashtbl.find_opt outs r with
            | Some m -> m | None -> mismatch "a recycled qubit's outcome was not recorded") | _ -> assert false in
        if b = Sys_ast.BX then T.h t i;
        Array.iter (fun (r : T.row) -> if T.get r.T.z i then r.T.s <- T.axor r.T.s m) t.T.rows;
        Hashtbl.remove index k;
        free := i :: !free) p.p_retires.(pos)) p.p_steps;
  flush ();
  if c2_trace then begin
    let lens = Array.map (fun (r : T.row) -> List.length r.T.s.T.vs) t.T.rows in
    Printf.eprintf "[c2 sim] %d data, %d fresh qubits (tableau n = %d), %d ops, %d variables; sign lengths max %d, total %d\n%!"
      nd (List.length p.p_fresh) t.T.n (Array.length p.p_steps) t.T.next_var (Array.fold_left max 0 lens) (Array.fold_left ( + ) 0 lens)
  end;
  { t; data = p.p_data; outs }

let simulate ~(key : (string * int) list -> qubit -> string) ~(is_data : string -> bool)
    ?(plus = []) ?(source : (string -> bool) option) ?(guards : (int -> band list) option)
    ?(negated : int -> bool = fun _ -> false) ?(recycle = false)
    (ops : (op * (string * int) list) list) : sim =
  run (prepare ~key ~is_data ~plus ?source ?guards ~negated ~recycle ops)

(* Compare with "measure the signed observable `obs` on the same data". *)
let against ~(what : string) (sim : sim) (obs : (string * Code.pauli) list) (negative : bool) (outcome : T.aff) =
  let nd = List.length sim.data in
  let index = Hashtbl.create (2 * nd) in
  List.iteri (fun i k -> Hashtbl.replace index k i) sim.data;
  List.iter (fun (k, _) -> if not (Hashtbl.mem index k) then
    mismatch "%s: the observable acts on %s, which the emitted circuit never touches" what k) obs;
  let spec = T.create (2 * nd) in
  (* the Choi state, in one pass over the rows: H on data i, then CNOT to its reference *)
  T.apply_gates spec (Array.of_list (List.concat (List.init nd (fun i -> T.rgates1 "H" i @ T.rgates2 "CNOT" i (nd + i)))));
  let pos k = Hashtbl.find index k in
  let w = T.measure spec ~negative (List.map (fun (k, p) -> (pos k, p)) obs) in
  let wv = match w.T.vs with [ v ] -> v | _ -> mismatch "%s: the specification's outcome is not random" what in
  let subst (a : T.aff) =
    if List.mem wv a.T.vs then T.axor { a with T.vs = List.filter (( <> ) wv) a.T.vs } outcome else a in
  (* the finished simulation read by qubit, once: every required stabilizer acts on the data and
     references only (indices below 2 nd), and each query then reads its own qubits' columns *)
  let cols = T.columns sim.t ~upto:(2 * nd) in
  for r = spec.T.n to 2 * spec.T.n - 1 do
    let row = spec.T.rows.(r) in
    let sites = T.row_sites row spec.T.n in
    (* spec index i < nd is data i and nd + i its reference: the same indices in the impl *)
    match T.sign_of_cols sim.t cols sites with
    | None -> mismatch "%s: the emitted circuit does not keep a required stabilizer (an ancilla may stay entangled with the data)" what
    | Some s ->
        let expect = subst row.T.s in
        if s <> expect then
          mismatch "%s: a required stabilizer has sign %s in the emitted circuit but %s in the specification"
            what (T.aff_pretty s) (T.aff_pretty expect)
  done

(* ---- round helpers ---- *)

(* `contact-rounds`: a variant's body less its contacts, which must be its first operations, exactly the
   registry's (each from cat qubit kbase + j onto site i), with no other operation on a cat qubit: then each
   contact precedes every operation of a check on its qubit, as in the trip before the move *)
let contact_offset (q : qubit) (base : string) : int option = match q with
  | QD e | QP e ->
      (match (try Some (Sysc_lin.fsub (Sysc_lin.form_of e) (Sysc_lin.form_of (Var base))) with _ -> None) with
       | Some ([], k) -> Some k | _ -> None)
  | _ -> None
let without_contacts (u : unit_) (contacts : (string * int * int) list) : prog =
  let on_cat q = match q with QP _ -> contact_offset q "kbase" <> None | _ -> false in
  let rec lead acc = function
    | Op (G2 (g, (QP _ as k), q)) :: rest when on_cat k ->
        (match contact_offset k "kbase", contact_offset q "dbase" with
         | Some j, Some i -> lead ((g, i, j) :: acc) rest
         | _ -> mismatch "%s: a contact does not reach a site of the block" u.uname)
    | rest -> (List.rev acc, rest) in
  let found, rest = lead [] (Sysc_ir.items u.ubody) in
  if found <> contacts then
    mismatch "%s: its first operations are not its %d contacts" u.uname (List.length contacts);
  let rec stray = function
    | Op (G1 (_, q)) | Op (Meas (_, q, _)) -> on_cat q
    | Op (G2 (_, a, b)) -> on_cat a || on_cat b
    | Seq (a, b) -> stray a || stray b
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> stray b
    | Cases (_, arms) -> List.exists (fun (_, b) -> stray b) arms
    | _ -> false in
  if List.exists stray rest then
    mismatch "%s: a contact after a check's operation: a contact must come before every operation of the round" u.uname;
  seq_all rest
let rec check_helper (code : Code.block) (u : unit_) : int =
  match Hashtbl.find_opt Sysc_expand.contact_variants u.uname with
  | Some (base, contacts) -> check_helper code { u with uname = base; ubody = without_contacts u contacts }
  | None ->
  (* A phase's round helper (`surfaceRound__<phase>`) is matched against exactly that phase's
     checks, in declared order: its check j is the phase's j-th declared check. *)
  let port = match Sysc_expand.round_helper_kind u.uname with Some (p, _) -> p | None -> false in
  let checks = Sysc_expand.helper_checks code u.uname in
  let items = Sysc_ir.items in
  let body = items u.ubody in
  let defs = List.filter_map (function Def (a, _, _) -> Some a | _ -> None) body in
  let n_defs = List.length defs in
  (* a round whose checks are not each an ancilla's definition followed by its own operations:
     two definitions in a row (`route-rounds`: every ancilla first; `heavy-route`: the light
     checks' ancillas and operations, then the heavy checks' ancillas and theirs) *)
  let grouped =
    let rec adjacent = function Def _ :: Def _ :: _ -> true | _ :: rest -> adjacent rest | [] -> false in
    n_defs > 1 && adjacent body in
  let chunks =
    if not grouped then
      List.fold_left (fun acc it -> match it, acc with
        | Def _, _ -> [ it ] :: acc
        | _, c :: rest -> (c @ [ it ]) :: rest
        | _, [] -> mismatch "%s: an operation before any check ancilla" u.uname) [] body |> List.rev
    else begin
      (* `route-rounds`: every ancilla first, then the operations (`heavy-route`: in two such
         blocks).  Each operation acts on exactly one check ancilla, defined before it, and is
         returned to that check; the grouped round equals the checks one after another, in
         the order of their definitions, when every qubit sees its operations in the checks'
         order (the two circuits then have one dependency graph). *)
      let rank = Hashtbl.create (2 * n_defs + 1) in
      List.iteri (fun i a -> if Hashtbl.mem rank a then mismatch "%s: ancilla `%s` defined twice" u.uname a;
                   Hashtbl.replace rank a i) defs;
      let per = Array.make n_defs [] in
      let last = Hashtbl.create 1024 in
      let defined = Hashtbl.create (2 * n_defs + 1) in
      List.iteri (fun pos it -> match it with
        | Def (a, _, _) -> Hashtbl.replace defined a ()
        | Op o ->
            let qs = match o with
              | G1 (_, x) | Meas (_, x, _) -> [ x ]
              | G2 (_, x, y) -> [ x; y ]
              | _ -> mismatch "%s: operation %d of a grouped round is not a gate or measurement" u.uname pos in
            let owners = List.sort_uniq compare (List.filter_map (function
              | QG (a, _) ->
                  if not (Hashtbl.mem defined a) && Hashtbl.mem rank a then
                    mismatch "%s: operation %d uses the check ancilla `%s` before its definition" u.uname pos a;
                  Some (match Hashtbl.find_opt rank a with
                  | Some r -> r | None -> mismatch "%s: `%s` is not a check ancilla of the round" u.uname a)
              | _ -> None) qs) in
            let r = match owners with
              | [ r ] -> r
              | _ -> mismatch "%s: operation %d of a grouped round must act on one check ancilla" u.uname pos in
            (* the Pauli the operation applies to each of its qubits ('O': not a Pauli
               action); operations of one Pauli on a qubit commute, so only operations of
               different ones must keep the checks' order *)
            let cls = match o with
              | G2 ("CNOT", _, _) -> [ 'Z'; 'X' ]
              | G2 ("CY", _, _) -> [ 'Z'; 'Y' ]
              | G2 ("CZ", _, _) -> [ 'Z'; 'Z' ]
              | _ -> List.map (fun _ -> 'O') qs in
            List.iter2 (fun q c -> let k = raw_key [] q in
              List.iter (fun c' ->
                if c' <> c || c = 'O' then
                  match Hashtbl.find_opt last (k, c') with
                  | Some r' when r' > r -> mismatch "%s: qubit %s sees check %d after check %d" u.uname k r r'
                  | _ -> ()) [ 'X'; 'Y'; 'Z'; 'O' ];
              Hashtbl.replace last (k, c) (max r (Option.value ~default:r (Hashtbl.find_opt last (k, c))))) qs cls;
            per.(r) <- it :: per.(r)
        | _ -> mismatch "%s: item %d of a grouped round is not an operation" u.uname pos) body;
      List.mapi (fun r a -> List.nth (List.filter (function Def (b, _, _) -> b = a | _ -> false) body) 0
                            :: List.rev per.(r)) defs
    end in
  if List.length chunks <> List.length checks then
    mismatch "%s: %d checks emitted for %d declared" u.uname (List.length chunks) (List.length checks);
  let is_data k = String.length k > 2 && (String.sub k 0 2 = "d:" || String.sub k 0 2 = "p:") in
  (* A check is identified by the one outcome it writes, not by its position (a round may be
     emitted in any order, `colour-rounds`); every declared check must be written exactly once. *)
  let n = List.length checks in
  let seen = Array.make n false in
  let index = Hashtbl.create (2 * n + 1) in
  List.iter (fun j -> Hashtbl.replace index ("syndrome:" ^ Sysc_lin.canon_key (Lit j)) j) (List.init n Fun.id);
  List.iteri (fun pos chunk ->
    let sim = simulate ~key:raw_key ~is_data (unroll [] (seq_all chunk)) in
    let j, out = match List.of_seq (Hashtbl.to_seq sim.outs) with
      | [ (k, o) ] ->
          let j = match Hashtbl.find_opt index k with
            | Some j -> j
            | None -> mismatch "%s: emitted check %d writes %s, not a declared syndrome bit" u.uname pos k in
          if seen.(j) then mismatch "%s: check %d is emitted twice" u.uname j;
          seen.(j) <- true; (j, o)
      | _ -> mismatch "%s: emitted check %d must write exactly one syndrome bit" u.uname pos in
    let h = List.nth checks j in
    let site i = (if port then "p:" else "d:") ^ Sysc_lin.canon_key (Add (Var "dbase", Lit i)) in
    if List.length sim.data <> List.length h.Code.sites then
      mismatch "%s: check %d touches %d data qubits, its row has weight %d" u.uname j
        (List.length sim.data) (List.length h.Code.sites);
    against ~what:(Printf.sprintf "%s check %d (%s)" u.uname j (Code.oper_pretty h)) sim
      (List.map (fun (i, p) -> (site i, p)) h.Code.sites) h.Code.negative out) chunks;
  List.length chunks

(* ---- merges ---- *)

let rec partitions = function
  | [] -> [ [] ]
  | x :: rest -> List.concat_map (fun p ->
      ([ x ] :: p) :: List.mapi (fun i _ -> List.mapi (fun j b -> if i = j then x :: b else b) p) p)
      (partitions rest)

(* Side conditions a merge needs and the .qec defers to its source (`commuting=required`):
   an identification of blocks under which the declared product is not an observable. *)
let obligations : string list ref = ref []

exception Undefined of string

(* The emitted loop is a deterministic function of the code and the merge's shape: each
   factor's letter, logical index and register, which factors name the same block, which
   blocks may be equal at all, and the rounds.  Two merges of one shape simulate
   isomorphically, so each shape is checked once; a cached result records the undefined
   identifications by block position and is rendered with each instance's own blocks. *)
let shape_memo : (string, int * int list list list) Hashtbl.t = Hashtbl.create 64

(* A data block's identity: its patch, and in a multi-code file (P2-sys) its family too, since two
   families never share a block. *)
let block_key (c : Sysc_expand.merge_cert) (f : Qec_ast.lfactor) : string =
  match c.Sysc_expand.mc_multi with
  | None -> Sysc_lin.canon_key f.Qec_ast.patch
  | Some _ -> f.Qec_ast.lfam ^ "/" ^ Sysc_lin.canon_key f.Qec_ast.patch

(* The distinct data blocks of a merge, in first-occurrence order: key, family and patch. *)
let data_blocks (c : Sysc_expand.merge_cert) : (string * (string * idx)) list =
  List.fold_left (fun acc (_, f, _) ->
    if Sysc_expand.is_port f then acc else
    let k = block_key c f in
    if List.mem_assoc k acc then acc else acc @ [ (k, (f.Qec_ast.lfam, f.Qec_ast.patch)) ]) [] c.Sysc_expand.mc_factors

let may_equal (a : idx) (b : idx) =
  let ta, ca = Sysc_lin.exact (fold a) and tb, cb = Sysc_lin.exact (fold b) in
  not (ta = tb && ca <> cb)
let may_equal_blocks ((fa, a) : string * idx) ((fb, b) : string * idx) = fa = fb && may_equal a b

(* Each factor's code (the file's one code, or its family's) and its block's data address. *)
let factor_codes (code : Code.block) (c : Sysc_expand.merge_cert) : (Code.block * idx) list =
  match c.Sysc_expand.mc_multi with
  | None -> List.map (fun (_, f, _) -> (code, Mul (f.Qec_ast.patch, Lit code.Code.n))) c.Sysc_expand.mc_factors
  | Some m -> List.combine m.Sysc_expand.mcodes m.Sysc_expand.mbases

let merge_shape (c : Sysc_expand.merge_cert) : string =
  let blocks = data_blocks c in
  let pos_of f = let k = block_key c f in
    let rec go i = function [] -> -1 | (x, _) :: r -> if x = k then i else go (i + 1) r in go 0 blocks in
  (* A port (logical-ancilla block) enters the simulation only through which factors
     name the same port: its key is its first-occurrence position among the merge's
     ports, not its address. *)
  let ports = List.fold_left (fun acc (_, f, _) ->
    if not (Sysc_expand.is_port f) then acc else
    let k = Sysc_lin.canon_key f.Qec_ast.patch in if List.mem k acc then acc else acc @ [ k ])
    [] c.Sysc_expand.mc_factors in
  let ppos k = let rec go i = function [] -> -1 | x :: r -> if x = k then i else go (i + 1) r in go 0 ports in
  let factors = String.concat ";" (List.map (fun (_, f, j) ->
    Printf.sprintf "%s%d%s" (Qppm_ast.pkind_pretty f.Qec_ast.lkind) j
      (if Sysc_expand.is_port f then "p" ^ string_of_int (ppos (Sysc_lin.canon_key f.Qec_ast.patch))
       else "@" ^ string_of_int (pos_of f))) c.Sysc_expand.mc_factors) in
  let eqs = String.concat "" (List.concat_map (fun (_, x) ->
    List.map (fun (_, y) -> if may_equal_blocks x y then "1" else "0") blocks) blocks) in
  (* a multi-code merge's shape includes each factor's code *)
  let codes = match c.Sysc_expand.mc_multi with
    | None -> ""
    | Some m -> "|" ^ String.concat "," (List.map (fun (b : Code.block) -> b.Code.name) m.Sysc_expand.mcodes) in
  (* and how each factor is measured: a merge is checked once per construction, not only per
     product (`mc_build`) *)
  Printf.sprintf "%s|%s|r%d|%b%s|%s" factors eqs c.mc_rounds c.mc_commuting codes c.Sysc_expand.mc_build

let render_condition (c : Sysc_expand.merge_cert) (part : int list list) : string =
  let blocks = Array.of_list (List.map fst (data_blocks c)) in
  String.concat " and " (List.filter_map (fun cls -> match cls with
    | _ :: _ :: _ -> Some (String.concat " = " (List.map (fun i -> blocks.(i)) cls)) | _ -> None) part)

let record_undefined (c : Sysc_expand.merge_cert) (parts : int list list list) =
  List.iter (fun part ->
    let cond = render_condition c part in
    if c.Sysc_expand.mc_commuting then
      mismatch "%s: the .qec claims the merge's factors commute, but their product is not an \
                observable when %s" c.mc_unit cond
    else
      obligations := Printf.sprintf "%s: a merge is defined only when not (%s); the .qec defers \
                                     this (commuting=required) to its source preconditions" c.mc_unit cond
                     :: !obligations) parts

(* A merge's check under one identification of its blocks, prepared (every name evaluated, on the caller's
   domain, under the unit's facts) to run on any domain: the simulation's plan, the records of the last check
   pair, and the declared observable and sign (or what evaluating them raised, raised where the check reads them). *)
type merge_job = {
  mj_unit : string; mj_what : string; mj_plan : plan; mj_lasts : (string, exn) result array;
  mj_obs : ((string * Code.pauli) list * bool, exn) result }

(* The identifications a merge is checked under (as block positions, for `record_undefined`), each prepared;
   a preparation that fails is the last one *)
let prepare_merge (code : Code.block) (c : Sysc_expand.merge_cert) : (int list list * (merge_job, exn) result) list =
  let codes = factor_codes code c in
  let positions = List.map fst (data_blocks c) in
  let pos k = let rec go i = function [] -> -1 | x :: r -> if x = k then i else go (i + 1) r in go 0 positions in
  (* Data blocks are the patch expressions of data factors (with their family, multi-code); ports
     never alias. *)
  let blocks = List.sort_uniq compare (List.filter_map (fun (_, f, _) ->
    if Sysc_expand.is_port f then None else Some (block_key c f)) c.Sysc_expand.mc_factors) in
  if List.length blocks > 5 then mismatch "%s: a merge over more than five symbolic data blocks" c.mc_unit;
  (* Every data index a factor names, as (block, offset): qubit i of a factor's block at its
     address plus i, its own code's n qubits. *)
  let where = Hashtbl.create 64 in
  List.iter2 (fun (_, f, _) ((fc : Code.block), base) ->
    if not (Sysc_expand.is_port f) then
      for i = 0 to fc.Code.n - 1 do
        Hashtbl.replace where ("d:" ^ Sysc_lin.canon_key (Add (base, Lit i)))
          (block_key c f, i)
      done) c.mc_factors codes;
  let port_keys = Hashtbl.create 64 in
  List.iter (List.iter (fun (q, _) -> match q with
    | QG _ -> Hashtbl.replace port_keys (raw_key [] q) () | _ -> ())) c.mc_sites;
  (* Only identifications that can hold: two blocks whose exact linear forms have the same
     variable part and different constants are never equal. *)
  let patch_of = data_blocks c in
  let possible part = List.for_all (fun cls ->
    List.for_all (fun a -> List.for_all (fun b ->
      a = b || may_equal_blocks (List.assoc a patch_of) (List.assoc b patch_of)) cls) cls) part in
  (* A parametric merge is simulated with its blocks distinct; its other instances
     (other representatives, identified blocks) follow by the template lemma. *)
  let partitions =
    if c.Sysc_expand.mc_parametric then [ List.map (fun b -> [ b ]) blocks ]
    else List.filter possible (partitions blocks) in
  let prepare_part part =
    let rep b = List.hd (List.find (fun cls -> List.mem b cls) part) in
    let key env q =
      let k = raw_key env q in
      match Hashtbl.find_opt where k with
      | Some (b, i) -> Printf.sprintf "B[%s]#%d" (rep b) i
      | None -> k in
    let is_data k = (String.length k > 2 && String.sub k 0 2 = "B[") || Hashtbl.mem port_keys k in
    let split = (Meas (Sys_ast.BZ, c.mc_helper, BI ("split", Lit 0, Lit 1)), []) in
    let plan = prepare ~key ~is_data ~plus:[ c.mc_helper ] ~recycle:true (unroll [] c.mc_loop @ [ split ]) in
    let s, lo = c.mc_parity in
    let r = c.mc_rounds in
    let last j = try Ok ("c:" ^ ck [ (s, r - 1) ] (Add (lo, Lit (2 * (r - 1) + j)))) with e -> Error e in
    (* The declared product: the signed rows, multiplied site by site with the
       phase kept (X Z = -iY, Z X = iY, ...).  It is an observable only when the
       total phase is real. *)
    let mul p q = match p, q with
      | Code.PX, Code.PZ -> Some Code.PY, 3 | Code.PZ, Code.PX -> Some Code.PY, 1
      | Code.PX, Code.PY -> Some Code.PZ, 1 | Code.PY, Code.PX -> Some Code.PZ, 3
      | Code.PY, Code.PZ -> Some Code.PX, 1 | Code.PZ, Code.PY -> Some Code.PX, 3
      | _ -> None, 0 in
    let obs () =
      let obs, phase = List.fold_left2 (fun (acc, ph) ((_, f, j), (fc, _)) sites ->
        let row = Sysc_expand.factor_row fc f.Qec_ast.lkind j in
        List.fold_left (fun (acc, ph) (q, p) ->
          let k = key [] q in
          match List.assoc_opt k acc with
          | None -> (acc @ [ (k, p) ], ph)
          | Some p' ->
              let r, dph = mul p' p in
              let acc = List.remove_assoc k acc in
              ((match r with Some r -> acc @ [ (k, r) ] | None -> acc), ph + dph))
          (acc, ph + (if row.Code.negative then 2 else 0)) sites) ([], 0)
          (List.combine c.mc_factors codes) c.mc_sites in
      let negative = match phase mod 4 with
        | 0 -> false | 2 -> true
        | _ -> raise (Undefined (String.concat "," (List.map fst obs))) in
      (obs, negative) in
    let what = Printf.sprintf "%s merge (blocks %s)" c.mc_unit
        (String.concat " | " (List.map (String.concat " = ") part)) in
    { mj_unit = c.mc_unit; mj_what = what; mj_plan = plan; mj_lasts = [| last 0; last 1 |]
    ; mj_obs = (try Ok (obs ()) with e -> Error e) } in
  let rec go = function
    | [] -> []
    | part :: rest ->
        let at = List.map (List.map pos) part in
        match prepare_part part with
        | job -> (at, Ok job) :: go rest
        | exception e -> [ (at, Error e) ] in
  go partitions

(* the simulation and comparison of a prepared partition: its times *)
let run_merge (j : merge_job) : float * float =
  let t0 = Unix.gettimeofday () in
  let sim = run j.mj_plan in
  let t1 = Unix.gettimeofday () in
  let last i = match j.mj_lasts.(i) with
    | Error e -> raise e
    | Ok k -> (match Hashtbl.find_opt sim.outs k with
        | Some o -> o
        | None ->
            (* name the cell and some record cells the rounds did write, to tell a missing write
               from an address read in another form *)
            let written = Hashtbl.fold (fun k _ acc ->
                if String.length k > 2 && String.sub k 0 2 = "c:" then k :: acc else acc) sim.outs [] in
            let cut s = if String.length s <= 160 then s else String.sub s 0 160 ^ "..." in
            let shown = List.filteri (fun i _ -> i < 4) (List.sort compare written) in
            mismatch "%s: the merge's last check pair is not written (%s; %d record cells written%s)"
              j.mj_what (cut k) (List.length written)
              (if shown = [] then "" else ", e.g. " ^ String.concat " " (List.map cut shown))) in
  let outcome = T.axor (last 0) (last 1) in
  let obs, negative = match j.mj_obs with Ok r -> r | Error e -> raise e in
  if obs = [] then begin
    if outcome <> T.aconst negative then
      mismatch "%s: the product is the identity but the reported outcome is %s" j.mj_what (T.aff_pretty outcome)
  end else against ~what:j.mj_what sim obs negative outcome;
  (t1 -. t0, Unix.gettimeofday () -. t1)

(* ---- family merges and cat checks, as emitted ----

   The certificate of a family merge (above) is built at one member.  Here the statements P2
   emits for the merge itself (the rounds with their family loops, the cat preparation and
   reads, the decode and parities of the tail) are simulated at small instances: family sizes
   1, 2 and 3 with every mask pattern the parameters can produce, the blocks distinct.  At
   each instance the emitted circuit must measure the product of the fixed factors and of
   the members whose mask is 1, with the declared outcome.  Larger families follow by the
   uniformity of the template (the doubling layers of the cat and the per-member ladders),
   which is the part this check does not cover. *)
(* the instances simulated with members sharing a block *)
let shared_instances = ref 0
(* `cat-labels`: the families simulated at their first members only, and the contacts read of their whole emissions *)
let truncated_families = ref 0
let contacts_read = ref 0

(* `cat-labels`, a family too large to simulate at its own size: its emitted rounds are read gate by gate.  In
   every round, each member selected by a source cell has the controlled Paulis of its declared row on its
   declared block, each once from a cat qubit and nothing else under its guard, and every member of the range is
   there.  With the same emission simulated at the family's first members
   (`family_instances`), what is left unchecked of the whole merge is that the cat of its size is prepared and
   read as the simulated one is.  Only a `mask=input` family of one code is read; another is an obligation. *)
let check_contacts (code : Code.block) (c : Sysc_expand.merge_cert) (fn : Qec_ast.fan) : unit =
  incr truncated_families;
  match fn.Qec_ast.fsrc, fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi with
  | Some fsrc, Lit lo, Lit hi when fn.Qec_ast.finput && fn.Qec_ast.frec = None && c.Sysc_expand.mc_multi = None ->
      let member = fn.Qec_ast.ffactor in
      let n = code.Code.n in
      let eval sub e = idx_eval (fun x -> match List.assoc_opt x sub with Some k -> k | None -> 0) e in
      (* a round's contacts under each source cell *)
      let cells : (int, (int * string) list ref) Hashtbl.t = Hashtbl.create 4096 in
      let flush () =
        if Hashtbl.length cells > 0 then begin
          let base = eval [] fsrc in
          for v = lo to hi - 1 do
            let sub = [ (fn.Qec_ast.fbinder, v) ] in
            let row = Sysc_expand.factor_row code member.Qec_ast.lkind (eval sub member.Qec_ast.logical) in
            let want = List.sort compare (List.map (fun (q, p) ->
                (eval sub member.Qec_ast.patch * n + q, Sysc_expand.ctrl_gate p)) row.Code.sites) in
            let got = match Hashtbl.find_opt cells (base + (v - lo)) with
              | Some l -> List.sort compare !l | None -> [] in
            if got <> want then
              mismatch "%s: member %d of the family merge has %d contacts under its source cell, not the %d of its declared row"
                c.mc_unit v (List.length got) (List.length want);
            contacts_read := !contacts_read + List.length got
          done;
          if Hashtbl.length cells <> hi - lo then
            mismatch "%s: the family merge has contacts under %d source cells for %d members" c.mc_unit (Hashtbl.length cells) (hi - lo);
          Hashtbl.reset cells
        end in
      let rec walk ~top sub guard (p : prog) = match p with
        | Seq _ -> List.iter (walk ~top sub guard) (Sysc_ir.items p)
        | For (v, a, b, body) ->
            (* the loop over the rounds is the outermost one: each round is read on its own *)
            for i = eval sub a to eval sub b - 1 do
              walk ~top:false ((v, i) :: List.remove_assoc v sub) guard body;
              if top then flush ()
            done
        | Guard ([ BS (_, cell) ], body) when guard = None -> walk ~top sub (Some (eval sub cell)) body
        | Guard _ | GuardNot _ | Cases _ | Call _ ->
            mismatch "%s: the rounds of the family merge hold a statement the contact reading does not know" c.mc_unit
        | Op (G2 (g, QG _, QD d)) ->
            (match guard with
             | Some cell ->
                 let l = match Hashtbl.find_opt cells cell with
                   | Some l -> l | None -> let l = ref [] in Hashtbl.replace cells cell l; l in
                 l := (eval sub d, g) :: !l
             | None -> ())
        | Op (G2 (_, _, QD _)) -> mismatch "%s: a contact of the family merge is not controlled by a cat qubit" c.mc_unit
        | _ -> () in
      (try walk ~top:true [] None c.mc_emitted; flush ()
       with Gexpr.Refused m | Failure m -> mismatch "%s: the family merge's contacts do not evaluate (%s)" c.mc_unit m)
  | _ ->
      obligations := Printf.sprintf "%s: a family merge simulated at its first members only; its whole emission is not read \
                                     (not a `mask=input` family of one code over a literal range)" c.mc_unit :: !obligations

let family_instances (code : Code.block) (c : Sysc_expand.merge_cert) : int =
  match c.Sysc_expand.mc_fan with
  | None -> 0
  | Some fn when Sysc_expand.is_port fn.Qec_ast.ffactor -> 0
  | Some whole ->
      (* `cat-labels`: the family simulated and its emitted statements (`mc_sim`): the merge's own, or the same
         emission at the first members of a family too large to simulate, whose whole emission is then read
         gate by gate (`check_contacts`) *)
      let fn, emitted = match c.Sysc_expand.mc_sim with Some (f, p) -> (f, p) | None -> (whole, c.mc_emitted) in
      if fn != whole then check_contacts code c whole;
      (* each factor's own code (a multi-family file: its family's), and the address of the
         members' family: the certified member's block address less its block index times n *)
      let codes = match c.Sysc_expand.mc_multi with
        | Some m -> Array.of_list m.Sysc_expand.mcodes
        | None -> Array.make (List.length c.mc_factors) code in
      let mcode = codes.(c.mc_fixed) in
      let n = mcode.Code.n in
      let family_base : idx = match c.Sysc_expand.mc_multi with
        | None -> Lit 0
        | Some m ->
            let rp, _, _ = List.nth c.mc_factors c.mc_fixed in
            Sub (List.nth m.Sysc_expand.mbases c.mc_fixed, Mul (rp, Lit n)) in
      let fixed = List.filteri (fun i _ -> i < c.mc_fixed) c.mc_factors
      and fixed_sites = List.filteri (fun i _ -> i < c.mc_fixed) c.mc_sites in
      let member = fn.Qec_ast.ffactor in
      (* the variables the shape of the family depends on, and every other free variable *)
      let binders = fold_prog (fun acc -> function
        | For (v, _, _, _) -> v :: acc | Op (Parity (v, _, _, _, _, _)) -> v :: acc | _ -> acc) [] emitted in
      let seen = Hashtbl.create 32 in
      ignore (Sysc_opt.map_idx_prog (fun e -> List.iter (fun v -> Hashtbl.replace seen v ()) (expr_vars e); e) emitted);
      let shape = List.sort_uniq compare (List.filter (fun v -> v <> fn.Qec_ast.fbinder && not (List.mem v binders))
        (List.concat_map expr_vars ([ fn.Qec_ast.flo; fn.Qec_ast.fhi; fn.Qec_ast.fmask; member.Qec_ast.patch; member.Qec_ast.logical ]
                                    @ List.map (fun (p, _, _) -> p) fixed))) in
      let others = List.filter (fun v -> not (List.mem v shape) && not (List.mem v binders))
          (Hashtbl.fold (fun v () acc -> v :: acc) seen []) in
      (* A family of literal size above 3 (a specialized register width) has no instance of
         size 1 to 3, and its cat is written out for that size: it is simulated at its own size,
         at the all-zero mask, the all-ones mask and two sampled ones (`words` picks what a
         source table's words read as; 0 is the small-instance mode). *)
      let literal_size = match fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi with
        | Lit a, Lit b -> b - a > 3
        | _ -> false in
      let words = ref 0 in
      let table name k = match Hashtbl.find_opt Sys_ast.listing_tables name with
        | Some t when k >= 0 && k < Array.length t -> t.(k)
        | Some _ -> mismatch "%s: a table read outside `%s`" c.mc_unit name
        | None ->                                        (* a source table: any value *)
            (match !words with
             | 0 -> Hashtbl.hash (name, k) land 7
             | 1 -> 0                                     (* every word zero: no member present *)
             | 2 -> (1 lsl 40) - 1                        (* every low bit set: every member present *)
             | seed -> Hashtbl.hash (name, k, seed)) in   (* sampled words *)
      let env_of assign v = match List.assoc_opt v assign with
        | Some x -> x
        | None ->
            match String.index_opt v '[' with
            | Some i -> table (String.sub v 0 i) (int_of_string (String.sub v (i + 1) (String.length v - i - 2)))
            | None -> 0 in
      (* around every literal divisor K of the member's patch or index (K - 3 .. K, 2K - 1), so that
         members straddle a block boundary of a code with several logicals per block *)
      let divisors = ref [] and divided = ref [] in
      let rec divs (e : idx) = match e with
        | Div (a, Lit k) | Mod (a, Lit k) ->
            if k >= 2 then (divisors := k :: !divisors; divided := expr_vars a @ !divided); divs a
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> divs a; divs b
        | _ -> () in
      divs (fold member.Qec_ast.patch); divs (fold member.Qec_ast.logical);
      let straddle = List.concat_map (fun k -> List.filter (fun x -> x >= 0) [ k - 3; k - 2; k - 1; k; 2 * k - 1 ])
          (List.sort_uniq compare !divisors) in
      (* the straddling values only for the variables under such a divisor: another variable (an
         exponent, a table size) at 1479 would not evaluate *)
      let small = if List.length shape <= 4 then [ 0; 1; 2; 3; 5; 6; 7; 11 ] else [ 1; 2; 3 ] in
      let values_of v = if List.mem v !divided then List.sort_uniq compare (small @ straddle) else small in
      let rec assignments = function
        | [] -> [ [] ]
        | v :: rest -> List.concat_map (fun a -> List.map (fun x -> (v, x) :: a) (values_of v)) (assignments rest) in
      (* a wide shape: seeded random valuations over the same values instead of every one *)
      let candidates =
        if List.length shape <= 6 then assignments shape
        else begin
          let st = Random.State.make [| 20261005 |] in
          let pick v = let vs = values_of v in List.nth vs (Random.State.int st (List.length vs)) in
          List.init 20000 (fun _ -> List.map (fun v -> (v, pick v)) shape)
        end in
      (* an instance per size, mask pattern and partition of the members into blocks (members may
         share a block: a code with several logicals per block); the fixed factors' blocks are
         distinct from each other and from the members' *)
      let t_sel = Unix.gettimeofday () in
      let chosen : (int * int list * int list, (string * int) list * int) Hashtbl.t = Hashtbl.create 16 in
      let taken = Hashtbl.create 4 in
      List.iter (fun mode ->
      words := mode;
      List.iter (fun assign ->
          if literal_size && Hashtbl.mem taken mode then () else
          try
            let env = env_of assign in
            let lo = idx_eval env fn.Qec_ast.flo and hi = idx_eval env fn.Qec_ast.fhi in
            let size = hi - lo in
            if size >= 1 && (size <= 3 || literal_size) then begin
              let at v e = idx_eval (fun x -> if x = fn.Qec_ast.fbinder then v else env x) e in
              (* a family whose members are selected by source cells or records does not read its mask's
                 value (below): where the mask does not evaluate (a bit of a word wider than a machine
                 integer, in a copy with the width pinned) the instance is still taken, one per mode *)
              let masks = try List.init size (fun i -> at (lo + i) fn.Qec_ast.fmask)
                with _ when c.Sysc_expand.mc_sim <> None && (fn.Qec_ast.finput || fn.Qec_ast.frec <> None) ->
                  List.init size (fun i -> if i < mode then 1 else 0) in
              let mblocks = List.init size (fun i -> at (lo + i) member.Qec_ast.patch) in
              (* a fixed factor's block: its family and index (blocks of two families never meet) *)
              let fblocks = List.filter_map (fun (p, (f : Qec_ast.lfactor), _) ->
                  if Sysc_expand.is_port f then None else Some (f.Qec_ast.lfam, idx_eval env p)) fixed in
              let mblocks_f = List.map (fun b -> (member.Qec_ast.lfam, b)) mblocks in
              (* member i's class: the first member on its block *)
              let partition = List.map (fun b ->
                  let rec first i = function [] -> i | x :: r -> if x = b then i else first (i + 1) r in
                  first 0 mblocks) mblocks in
              if List.for_all (fun m -> m = 0 || m = 1) masks
                 && List.length (List.sort_uniq compare fblocks) = List.length fblocks
                 && not (List.exists (fun b -> List.mem b mblocks_f) fblocks)
                 && not (Hashtbl.mem chosen (size, masks, partition)) then begin
                Hashtbl.replace chosen (size, masks, partition) (assign, mode);
                Hashtbl.replace taken mode ()
              end
            end
          with _ -> ()) candidates) (if literal_size then [ 1; 2; 3; 4 ] else [ 0 ]);
      if Hashtbl.length chosen = 0 then
        obligations := Printf.sprintf "%s: no instance of the family merge was found to simulate (%d shape \
                                       variables)" c.mc_unit (List.length shape) :: !obligations;
      if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
        Printf.eprintf "[sysc]     family %s: %d candidates, %d shape variables, %d instances chosen in %.1f s\n%!"
          c.mc_unit (List.length candidates) (List.length shape) (Hashtbl.length chosen) (Unix.gettimeofday () -. t_sel);
      let t_sim = Unix.gettimeofday () in
      let t_inst = ref 0.0 and t_run = ref 0.0 and n_ops = ref 0 in
      let checked = ref 0 in
      (* an instance whose indices do not evaluate (a power of two at a sampled exponent, a
         product past the machine integer: `Gexpr.Refused`) is not simulated; counted, and an
         obligation when no instance of the family remains *)
      let unevaluated = ref 0 in
      (* every instance is prepared here, in order (its names evaluated: Sysc_lin and Gexpr share memo tables); the
         simulations and comparisons then run in parallel (Work_pool) and are counted in that order.  The first
         instance that fails ends the preparation, as it ended the check. *)
      let t_prep = ref 0.0 and items = ref [] and stopped = ref false in
      Hashtbl.iter (fun (size, masks, partition) (assign, mode) ->
        if not !stopped then begin
        words := mode;
        try
        let shared = List.exists2 (fun i cls -> i <> cls) (List.init size Fun.id) partition in
        (* every other variable at a value of its own, so that unrelated addresses differ *)
        let assign = assign @ List.mapi (fun i v -> (v, 1000 * (i + 1))) others in
        let env = env_of assign in
        let rec resolve (e : idx) : idx = match e with
          | Arr (t, i) -> (match fold (resolve i) with Lit k -> Lit (table t k) | j -> Arr (t, j))
          | TableMax (t, b) -> (match fold (resolve b) with
              | Lit k -> Lit (List.fold_left (fun a i -> max a (table t i)) 0 (List.init (max k 0) Fun.id))
              | j -> TableMax (t, j))
          | Add (a, b) -> Add (resolve a, resolve b) | Sub (a, b) -> Sub (resolve a, resolve b)
          | Mul (a, b) -> Mul (resolve a, resolve b) | Div (a, b) -> Div (resolve a, resolve b)
          | Mod (a, b) -> Mod (resolve a, resolve b) | Pow (a, b) -> Pow (resolve a, resolve b)
          | e -> e in
        let base = List.map (fun (v, x) -> (v, Lit x)) assign in
        let close_sym sub e = fold (resolve (fold (subst_idx sub e))) in
        (* an index whose names all have literal values is evaluated directly (the same natural
           as substituting and folding; a name without a value, a table maximum or an overflow
           takes the symbolic path, which refuses as before) *)
        let close sub e =
          match (try Some (idx_eval (fun x -> match List.assoc_opt x sub with
                             | Some (Lit k) -> k
                             | Some _ -> raise Exit
                             | None -> (match String.index_opt x '[' with
                                 | Some i -> table (String.sub x 0 i) (int_of_string (String.sub x (i + 1) (String.length x - i - 2)))
                                 | None -> raise Exit)) e)
                 with _ -> None) with
          | Some k when k >= 0 -> Lit k
          | _ -> close_sym sub e in
        let literal sub e = match close sub e with
          | Lit k -> k | e -> mismatch "%s: `%s` is not a literal at a family instance" c.mc_unit (pp e) in
        (* the guards met while instantiating: id -> negated?, its bands, closed at the instance *)
        let guard_tbl : (int, bool * band list) Hashtbl.t = Hashtbl.create 4 in
        let rec inst sub (p : prog) : (op * (string * int) list) list = match p with
          | Guard (bs, b) | GuardNot (bs, b) ->
              let gid = Hashtbl.length guard_tbl in
              let bs = match Sysc_opt.map_idx_prog (close sub) (Guard (bs, Skip)) with
                | Guard (bs, _) -> bs | _ -> bs in
              Hashtbl.replace guard_tbl gid ((match p with GuardNot _ -> true | _ -> false), bs);
              List.map (fun (o, env) -> (o, (guard_name, gid) :: env)) (inst sub b)
          | Skip | Def _ | IDef _ -> []
          | Op o -> (match Sysc_opt.map_idx_prog (close sub) (Op o) with Op x -> [ (x, []) ] | _ -> [])
          | Seq _ -> List.concat_map (inst sub) (Sysc_ir.items p)
          | For (v, lo, hi, b) ->
              let lo = literal sub lo and hi = literal sub hi in
              let defs = fold_prog (fun acc -> function Def (g, _, _) | IDef (g, _, _) -> g :: acc | _ -> acc) [] b in
              List.concat_map (fun i ->
                let b = if defs = [] then b else
                  Sysc_opt.rename_groups (fun g -> if List.mem g defs then Printf.sprintf "%s#%s%d" g v i else g) b in
                inst ((v, Lit i) :: List.remove_assoc v sub) b) (List.init (max 0 (hi - lo)) (fun k -> lo + k))
          | Call (name, args) when Sysc_expand.is_dispatch_helper name -> inline_call sub name args
          | Guard _ | Call _ | Cases _ -> mismatch "%s: the rounds of a family merge contain a guard, a call or a case" c.mc_unit
        (* a representative helper's call, by its own semantics: the alternative the (literal)
           selector names, its formals bound to the arguments; an argument `rv_base_g + x` names
           cell x of the caller's group g (the check qubit, a workspace, a port block).  The helper
           itself is checked against the declared rows by `check_dispatch`. *)
        and inline_call sub name args =
          let u = match Hashtbl.find_opt Sysc_expand.dispatch_units name with
            | Some u -> u | None -> mismatch "%s: the helper `%s` is not available to C2" c.mc_unit name in
          let bind = try List.combine u.uformals args
            with Invalid_argument _ -> mismatch "%s: a call of `%s` with the wrong arity" c.mc_unit name in
          let sel = literal sub (List.assoc "sel" bind) in
          let arm = match u.ubody with
            | Cases (Var "sel", arms) -> (match List.assoc_opt sel arms with
                | Some b -> b | None -> mismatch "%s: `%s` has no alternative %d" c.mc_unit name sel)
            | _ -> mismatch "%s: `%s` is not a dispatch on its selector" c.mc_unit name in
          let formals = List.remove_assoc "sel" bind in
          (* an operand written `formal + literal` (every operand of a ladder arm): the formal's
             argument is resolved once per call, to a literal cell or to a cell of a group, and
             each gate only adds its literal.  The same qubit as the general path below, which
             substituted, folded and re-read the whole index for every gate of every arm. *)
          let resolved : (string, [ `Cell of int | `Group of string * int ] option) Hashtbl.t = Hashtbl.create 4 in
          let resolve_formal (f : string) = match Hashtbl.find_opt resolved f with
            | Some r -> r
            | None ->
                let r = match List.assoc_opt f formals with
                  | None -> None
                  | Some arg ->
                      let e = fold arg in
                      (match List.filter Sysc_expand.is_base_var (expr_vars e) with
                       | [] -> (match close sub e with Lit k -> Some (`Cell k) | _ -> None)
                       | [ bv ] ->
                           let x = fold (subst_idx [ (bv, Lit 0) ] e) in
                           if Sysc_lin.fsub (Sysc_lin.form_of e) (Sysc_lin.form_of x) <> ([ (bv, 1) ], 0) then None
                           else (match close sub x with
                             | Lit k -> Some (`Group (Sysc_expand.group_of_base_var bv, k)) | _ -> None)
                       | _ -> None) in
                Hashtbl.replace resolved f r; r in
          let fast (q : qubit) : qubit option =
            let split (e : idx) = match e with
              | Var f -> Some (f, 0)
              | Add (Var f, Lit k) | Add (Lit k, Var f) -> Some (f, k)
              | _ -> None in
            match q with
            | QD e | QP e ->
                (match split e with
                 | Some (f, k) when k >= 0 ->
                     (match resolve_formal f with
                      | Some (`Cell b) -> Some (match q with QD _ -> QD (Lit (b + k)) | _ -> QP (Lit (b + k)))
                      | Some (`Group (g, b)) -> Some (QG (g, Lit (b + k)))
                      | None -> None)
                 | _ -> None)
            | _ -> None in
          let qubit (q : qubit) : qubit =
            match fast q with Some r -> r | None ->
            let e = match q with QD e | QP e -> fold (subst_idx formals e)
              | _ -> mismatch "%s: `%s` names a group of its own" c.mc_unit name in
            match List.filter Sysc_expand.is_base_var (expr_vars e) with
            | [] -> (match q with QD _ -> QD (close sub e) | _ -> QP (close sub e))
            | [ bv ] ->
                let x = fold (subst_idx [ (bv, Lit 0) ] e) in
                if Sysc_lin.fsub (Sysc_lin.form_of e) (Sysc_lin.form_of x) <> ([ (bv, 1) ], 0) then
                  mismatch "%s: `%s` names a cell of a group not as base + offset" c.mc_unit (pp e);
                QG (Sysc_expand.group_of_base_var bv, close sub x)
            | _ -> mismatch "%s: `%s` names two groups" c.mc_unit (pp e) in
          List.concat_map (function
            | Op (G1 (g, q)) -> [ (G1 (g, qubit q), []) ]
            | Op (G2 (g, a, b)) -> [ (G2 (g, qubit a, qubit b), []) ]
            | Op (Frame _) -> []
            | o -> mismatch "%s: `%s` holds an operation C2 does not inline: %s" c.mc_unit name
                     (String.concat "; " (Sysc_ir.prog_lines "" o))) (Sysc_ir.items arm) in
        let q_close = function
          | QD e -> QD (close base e) | QG (g, e) -> QG (g, close base e)
          | QA e -> QA (close base e) | QP e -> QP (close base e) in
        let helper = q_close c.mc_helper in
        let t0 = Unix.gettimeofday () in
        let ops = inst base emitted @ [ (Meas (Sys_ast.BZ, helper, BI ("split", Lit 0, Lit 1)), []) ] in
        t_inst := !t_inst +. (Unix.gettimeofday () -. t0); n_ops := !n_ops + List.length ops;
        let key env q = raw_key env q in
        let port_keys = Hashtbl.create 64 in
        List.iter (List.iter (fun (q, _) -> match q with
          | QG _ -> Hashtbl.replace port_keys (raw_key [] (q_close q)) () | _ -> ())) fixed_sites;
        let is_data k = (String.length k > 2 && String.sub k 0 2 = "d:") || Hashtbl.mem port_keys k in
        (* the declared product at this instance: the fixed factors, then the present members *)
        let lo = idx_eval env fn.Qec_ast.flo in
        (* a source cell reads a value of this instance: any value (the circuit must be right
           for every host input), fixed per instance mode like a source table's *)
        let source k = Hashtbl.hash (k, !words) land 1 = 1 in
        (* `mask=input`: member i is present when its source cell reads 1, the very bit the
           emitted guard reads (the same key as the simulator's), not the mask's value *)
        let masks = match fn.Qec_ast.frec with
          | Some frec -> List.init size (fun i ->
              let sub = (fn.Qec_ast.fbinder, Lit (lo + i)) :: base in
              let cell = literal sub (Add (frec, Sub (Var fn.Qec_ast.fbinder, fn.Qec_ast.flo))) in
              if source (bkey [] (BQ (Rec, Lit cell, Lit 1))) then 1 else 0)
          | None ->
          if not fn.Qec_ast.finput then masks else
          match fn.Qec_ast.fsrc with
          | None -> mismatch "%s: a `mask=input` family names no source cell" c.mc_unit
          | Some fsrc -> List.init size (fun i ->
              let sub = (fn.Qec_ast.fbinder, Lit (lo + i)) :: base in
              let cell = literal sub (Add (fsrc, Sub (Var fn.Qec_ast.fbinder, fn.Qec_ast.flo))) in
              if source (bkey [] (BS (Qppm_ast.C, Lit cell))) then 1 else 0) in
        let rows =
          List.mapi (fun i ((_, f, j), sites) ->
            (Sysc_expand.factor_row codes.(i) f.Qec_ast.lkind j, List.map (fun (q, p) -> (raw_key [] (q_close q), p)) sites))
            (List.combine fixed fixed_sites)
          @ List.concat (List.mapi (fun i mask ->
              if mask = 0 then [] else begin
                let sub = (fn.Qec_ast.fbinder, Lit (lo + i)) :: base in
                let patch = literal sub member.Qec_ast.patch and j = literal sub member.Qec_ast.logical in
                let row = Sysc_expand.factor_row mcode member.Qec_ast.lkind j in
                let fbase = literal sub family_base in
                [ (row, List.map (fun (q, p) -> ("d:" ^ Sysc_lin.canon_key (Lit (fbase + patch * n + q)), p)) row.Code.sites) ]
              end) masks) in
        let mul p q = match p, q with
          | Code.PX, Code.PZ -> Some Code.PY, 3 | Code.PZ, Code.PX -> Some Code.PY, 1
          | Code.PX, Code.PY -> Some Code.PZ, 1 | Code.PY, Code.PX -> Some Code.PZ, 3
          | Code.PY, Code.PZ -> Some Code.PX, 1 | Code.PZ, Code.PY -> Some Code.PX, 3
          | _ -> None, 0 in
        let t_obs = Unix.gettimeofday () in
        let obs, phase = List.fold_left (fun (acc, ph) ((row : Code.oper), sites) ->
          List.fold_left (fun (acc, ph) (k, p) ->
            match List.assoc_opt k acc with
            | None -> (acc @ [ (k, p) ], ph)
            | Some p0 ->
                let r, dph = mul p0 p in
                let acc = List.remove_assoc k acc in
                ((match r with Some r -> acc @ [ (k, r) ] | None -> acc), ph + dph))
            (acc, ph + (if row.Code.negative then 2 else 0)) sites) ([], 0) rows in
        if phase mod 2 = 0 then begin
          let what = Printf.sprintf "%s family merge as emitted (%d members, mask %s)" c.mc_unit size
              (String.concat "" (List.map string_of_int masks)) in
          let t1 = Unix.gettimeofday () in
          let plan = prepare ~key ~is_data ~plus:[ helper ] ~source ~guards:(fun k -> snd (Hashtbl.find guard_tbl k))
            ~negated:(fun k -> fst (Hashtbl.find guard_tbl k)) ~recycle:true ops in
          t_prep := !t_prep +. (Unix.gettimeofday () -. t1);
          let s, plo = c.mc_parity in
          let r = c.mc_rounds in
          (* the last check pair's records: a key that does not evaluate fails where its read did *)
          let last_key j = try Ok ("c:" ^ Sysc_lin.canon_key (close ((s, Lit (r - 1)) :: base) (Add (plo, Lit (2 * (r - 1) + j)))))
            with e -> Error e in
          let negative = phase mod 4 = 2 in
          items := `Run (what, plan, [| last_key 0; last_key 1 |], obs, negative, shared, t1 -. t_obs) :: !items
        end
        with
        | Gexpr.Refused _ -> items := `Refused :: !items
        | e -> stopped := true; items := `Fail e :: !items
        end) chosen;
      let items = List.rev !items in
      let results = Work_pool.map_results (function
        | `Run (what, plan, lasts, obs, negative, _, _) ->
            let t1 = Unix.gettimeofday () in
            let sim = run plan in
            let t2 = Unix.gettimeofday () in
            let last j = match lasts.(j) with
              | Error e -> raise e
              | Ok k -> (match Hashtbl.find_opt sim.outs k with
                  | Some o -> o | None -> mismatch "%s: the last check pair is not written" what) in
            let outcome = T.axor (last 0) (last 1) in
            (if obs = [] then begin
               if outcome <> T.aconst negative then mismatch "%s: the product is the identity but the outcome is not constant" what
             end else against ~what sim obs negative outcome);
            (t2 -. t1, Unix.gettimeofday () -. t2)
        | `Refused | `Fail _ -> (0.0, 0.0)) items in
      List.iter2 (fun item res -> match item, res with
        | `Refused, _ | `Run _, Error (Gexpr.Refused _) -> incr unevaluated
        | `Fail e, _ | `Run _, Error e -> raise e
        | `Run (_, _, _, obs, _, shared, built), Ok (simulated, compared) ->
            t_run := !t_run +. simulated +. compared;
            if c2_trace then Printf.eprintf "[c2 fam] %s: observable %d sites, built in %.1f s; simulated in %.1f s; compared in %.1f s\n%!"
                c.mc_unit (List.length obs) built simulated compared;
            incr checked;
            if shared then incr shared_instances) items results;
      if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
        Printf.eprintf "[sysc]     family %s: %d instances simulated in %.1f s (instantiation %.1f s, %d operations; preparation %.1f s; simulation and comparison %.1f s on %d domains)\n%!"
          c.mc_unit !checked (Unix.gettimeofday () -. t_sim) !t_inst !n_ops !t_prep !t_run Work_pool.jobs;
      if !checked = 0 && !unevaluated > 0 then
        obligations := Printf.sprintf "%s: none of the %d chosen instances of the family merge could be evaluated (an index past the machine integer at the sampled values)" c.mc_unit !unevaluated
                       :: !obligations;
      !checked

(* ---- representative helpers ----

   Alternative j of a ladder helper must be, exactly, the controlled Pauli of the
   declared row K[j] from the check qubit `cq`: one CNOT/CY/CZ per site of the row (X/Y/Z)
   onto `dbase + site` in the right register, no site twice, and a Z on `cq` iff the row
   is negative.  Controlled Paulis with one control and distinct targets commute and
   compose to the controlled product, so the alternative is controlled-K[j]; the merge
   round around the call is checked (at representative 0) as an ordinary merge, and its
   correctness uses only that its ladder is a controlled logical of the declared code.
   Alternative j of a frame helper must be one frame update on exactly the sites and
   axes of K[j].  Rows are read here from `Code`, independently of P2; a Y row is the
   product of the X and Z rows with its phase recomputed. *)
let declared_row (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : (int * Code.pauli) list * bool =
  let row k = match Code.logical_row code k j with
    | Some r -> r | None -> mismatch "code `%s` declares no representative %d" code.Code.name j in
  match kind with
  | Qppm_ast.X -> let r = row Code.PX in (List.sort compare r.Code.sites, r.Code.negative)
  | Qppm_ast.Z -> let r = row Code.PZ in (List.sort compare r.Code.sites, r.Code.negative)
  | Qppm_ast.Y ->
      let a = row Code.PX and b = row Code.PZ in
      (* i X Z, site by site: X.Z = -iY, Z.X = iY, X.Y = iZ, ... with the phase counted in quarter turns *)
      let mul p q = match p, q with
        | Code.PX, Code.PZ -> Some Code.PY, 3 | Code.PZ, Code.PX -> Some Code.PY, 1
        | Code.PX, Code.PY -> Some Code.PZ, 1 | Code.PY, Code.PX -> Some Code.PZ, 3
        | Code.PY, Code.PZ -> Some Code.PX, 1 | Code.PZ, Code.PY -> Some Code.PX, 3
        | p, q when p = q -> None, 0
        | _ -> None, 0 in
      let qs = List.sort_uniq compare (List.map fst a.Code.sites @ List.map fst b.Code.sites) in
      let phase = ref (1 + (if a.Code.negative then 2 else 0) + (if b.Code.negative then 2 else 0)) in
      let ta = Hashtbl.create 64 and tb = Hashtbl.create 64 in
      List.iter (fun (q, p) -> Hashtbl.replace ta q p) a.Code.sites;
      List.iter (fun (q, p) -> Hashtbl.replace tb q p) b.Code.sites;
      let sites = List.filter_map (fun q ->
        match Hashtbl.find_opt ta q, Hashtbl.find_opt tb q with
        | Some p, None | None, Some p -> Some (q, p)
        | Some p, Some p' -> let r, k = mul p p' in phase := !phase + k; Option.map (fun r -> (q, r)) r
        | None, None -> None) qs in
      (match !phase mod 4 with
       | 0 -> (sites, false) | 2 -> (sites, true)
       | _ -> mismatch "logical Y of code `%s` at index %d is not Hermitian" code.Code.name j)

let dispatch_kind (name : string) : Qppm_ast.pkind * bool =
  let prefix = List.find (fun p -> Sysc_expand.has_prefix p name)
      [ Sysc_expand.ladder_prefix; Sysc_expand.fan_prefix; Sysc_expand.frame_prefix; Sysc_expand.cover_prefix ] in
  let rest = String.sub name (String.length prefix) (String.length name - String.length prefix) in
  let kind = match rest.[0] with 'X' -> Qppm_ast.X | 'Y' -> Qppm_ast.Y | 'Z' -> Qppm_ast.Z
    | _ -> mismatch "%s: unknown Pauli kind" name in
  let port = Sysc_expand.has_prefix "LogicalAncilla" (String.sub rest 1 (String.length rest - 1)) in
  (kind, port)

(* The site of `dbase + q` in the helper's register, as an integer q. *)
let block_offset ~(port : bool) (what : string) (q : qubit) : int =
  let e = match q, port with
    | QD e, false | QP e, true -> e
    | _ -> mismatch "%s: a target outside the block's register" what in
  match e with
  | Add (Var "dbase", Lit c) -> c
  | Var "dbase" -> 0
  | _ ->
      match Sysc_lin.exact (fold e) with
      | [ ("dbase", 1) ], c -> c
      | _ -> mismatch "%s: target `%s` is not dbase + a literal site" what (pp e)

(* ---- fan-out ladders: the arm rule (C2 and L1) ----

   An arm of a `fanLadder` helper, as its operations in order, over the controls cq (`FCq`)
   and the workspace cells cw + i (`FCw i`).  The walk keeps, per control x, the bit s(x):
   s(cq) = 1 and every cell 0 on entry (the caller passes a workspace in |0>, its rule).

     CNOT a -> b, both controls, b <> cq    s(b) := s(b) xor s(a)
     C-P a -> block site t                   requires s(a) = 1; collects (t, P)
     Z cq                                    the sign
     anything else                           refused

   and at the end every cell is 0 again, the collected sites are the declared row with no
   site twice, and Z is on cq iff the row is negative.  Why that is controlled-(+-K[j]) on cq
   with the workspace back to |0>: on the controls' computational basis, in the branch
   cq = c every control x holds s(x) * c (a CNOT permutes basis states by xor, and a
   controlled Pauli is diagonal on its control), so a C-P from a control with s = 1 applies
   P^c to its site; the sites are distinct and Paulis on distinct sites commute
   (Ladder.ctrl_list_prod; the sign, Ladder.ctrl_neg); at the end the cells hold 0 * c.  The
   block lies in another register than the controls (data), or, for a LogicalAncilla block,
   apart from them by the caller's allocation (C5), as for cq.  Returns the cells used (the
   workspace width the caller must provide). *)
type fan_ctl = FCq | FCw of int
type fan_op = FCopy of fan_ctl * fan_ctl | FCtrl of fan_ctl * (int * Code.pauli) | FSign of fan_ctl

let fan_arm (what : string) (sites : (int * Code.pauli) list) (negative : bool) (ops : fan_op list) : int =
  let cells : (int, bool) Hashtbl.t = Hashtbl.create 16 in
  let width = ref 0 in
  let get = function FCq -> true | FCw i -> width := max !width (i + 1); Option.value ~default:false (Hashtbl.find_opt cells i) in
  let got = ref [] and signs = ref 0 in
  List.iter (function
    | FCopy (_, FCq) -> mismatch "%s: a CNOT onto cq" what
    | FCopy (a, (FCw i as b)) ->
        if a = b then mismatch "%s: a CNOT from a cell onto itself" what;
        Hashtbl.replace cells i (get a <> get b)
    | FCtrl (a, site) ->
        if not (get a) then mismatch "%s: a controlled Pauli from a control that does not hold cq" what;
        got := site :: !got
    | FSign FCq -> incr signs
    | FSign _ -> mismatch "%s: the sign is not on cq" what) ops;
  Hashtbl.iter (fun i v -> if v then mismatch "%s: workspace cell %d is not returned to |0>" what i) cells;
  let got = List.sort compare !got in
  if List.length (List.sort_uniq compare (List.map fst got)) <> List.length got then
    mismatch "%s: a site is targeted twice" what;
  if got <> sites then mismatch "%s: the ladder is not the declared row" what;
  if !signs <> (if negative then 1 else 0) then
    mismatch "%s: %d Z on cq for a %s row" what !signs (if negative then "negative" else "positive");
  !width

(* each checked fan helper's workspace width (the cells its arms use), for the callers' rule *)
let fan_used : (string, int) Hashtbl.t = Hashtbl.create 8

let check_dispatch (code : Code.block) (u : unit_) : int =
  (* a multi-code file's helper names its code (`...__<Code>`) *)
  let code = Sysc_expand.tagged_code code u.uname in
  let kind, port = dispatch_kind u.uname in
  let ladder = Sysc_expand.has_prefix Sysc_expand.ladder_prefix u.uname in
  let fan = Sysc_expand.has_prefix Sysc_expand.fan_prefix u.uname in
  let cover = Sysc_expand.has_prefix Sysc_expand.cover_prefix u.uname in
  let alts = match u.ubody with
    | Cases (Var "sel", alts) -> alts
    | _ -> mismatch "%s: a representative helper must be one case on its selector" u.uname in
  if List.map fst alts <> List.init code.Code.k Fun.id then
    mismatch "%s: the alternatives must be the representatives 0..%d, once each" u.uname (code.Code.k - 1);
  List.iter (fun (j, body) ->
    let what = Printf.sprintf "%s alternative %d" u.uname j in
    let sites, negative = declared_row code kind j in
    let ops = List.map (function Op o -> o | _ -> mismatch "%s: a non-operation" what) (Sysc_ir.items body) in
    if fan then begin
      (* a control: cq, or cw + a literal (read syntactically where it is written so; an arm has
         thousands of gates and a helper over a thousand arms) *)
      let ctl = function
        | QP (Var "cq") -> Some FCq
        | QP (Var "cw") -> Some (FCw 0)
        | QP (Add (Var "cw", Lit c)) | QP (Add (Lit c, Var "cw")) when c >= 0 -> Some (FCw c)
        | QP (Add (Var "dbase", Lit _)) | QP (Var "dbase") -> None
        | QP e -> (match Sysc_lin.exact (fold e) with
            | [ ("cw", 1) ], c when c >= 0 -> Some (FCw c) | _ -> None)
        | _ -> None in
      let letter = function "CNOT" -> Code.PX | "CY" -> Code.PY | "CZ" -> Code.PZ
        | g -> mismatch "%s: gate %s is not a controlled Pauli" what g in
      let fops = List.map (fun o -> match o with
        | G2 (g, a, b) ->
            (match ctl a, (if g = "CNOT" then ctl b else None) with
             | Some ca, Some cb -> FCopy (ca, cb)
             | Some ca, None -> FCtrl (ca, (block_offset ~port what b, letter g))
             | None, _ -> mismatch "%s: unexpected %s" what (op_pretty o))
        | G1 ("Z", a) -> (match ctl a with
            | Some ca -> FSign ca | None -> mismatch "%s: unexpected %s" what (op_pretty o))
        | o -> mismatch "%s: unexpected %s" what (op_pretty o)) ops in
      let w = fan_arm what sites negative fops in
      Hashtbl.replace fan_used u.uname (max w (Option.value ~default:0 (Hashtbl.find_opt fan_used u.uname)))
    end else if cover then begin
      (* the layer that lays the block at `cw` over the row: its sites q_0 < q_1 < .., one CNOT
         between `cw + i` and `dbase + q_i`, the cover the control for an X row and the target for
         a Z row, and nothing else (`Sysc_expand.cover_helper`) *)
      let letter = match kind with Qppm_ast.X -> Code.PX | Qppm_ast.Z -> Code.PZ
        | Qppm_ast.Y -> mismatch "%s: a covering layer of Y rows" what in
      if negative || List.exists (fun (_, p) -> p <> letter) sites then
        mismatch "%s: the row is not a positive product of its letter alone" what;
      let cell q = match q with
        | QP e -> (match Sysc_lin.exact (fold e) with
            | [ ("cw", 1) ], c when c >= 0 -> c
            | _ -> mismatch "%s: `%s` is not cw + a covering qubit" what (pp e))
        | _ -> mismatch "%s: a covering qubit outside the ancilla register" what in
      let got = List.map (function
        | G2 ("CNOT", a, b) ->
            if letter = Code.PX then (cell a, block_offset ~port:false what b) else (cell b, block_offset ~port:false what a)
        | o -> mismatch "%s: unexpected %s" what (op_pretty o)) ops in
      if List.sort compare got <> List.mapi (fun i (q, _) -> (i, q)) sites then
        mismatch "%s: the layer is not the declared row, covering qubit i on its i-th site" what
    end else if ladder then begin
      let letter = function "CNOT" -> Code.PX | "CY" -> Code.PY | "CZ" -> Code.PZ
        | g -> mismatch "%s: gate %s is not a controlled Pauli" what g in
      let is_cq = function QP (Var "cq") -> true | _ -> false in
      let gates, rest = List.partition (function G2 _ -> true | _ -> false) ops in
      let got = List.map (function
        | G2 (g, c, t) when is_cq c -> (block_offset ~port what t, letter g)
        | o -> mismatch "%s: %s is not controlled by cq" what (op_pretty o)) gates in
      let got = List.sort compare got in
      if List.length (List.sort_uniq compare (List.map fst got)) <> List.length got then
        mismatch "%s: a site is targeted twice" what;
      if got <> sites then mismatch "%s: the ladder is not the declared row" what;
      (match rest with
       | [] -> if negative then mismatch "%s: the row is negative and no Z corrects the sign" what
       | [ G1 ("Z", c) ] when is_cq c ->
           if not negative then mismatch "%s: a Z on cq for a positive row" what
       | _ -> mismatch "%s: unexpected operations besides the ladder" what)
    end else begin
      match ops with
      | [ Frame (_, fs) ] ->
          let ax = function Sys_ast.PaX -> Code.PX | Sys_ast.PaY -> Code.PY | Sys_ast.PaZ -> Code.PZ in
          let got = List.sort compare (List.map (fun (q, a) -> (block_offset ~port what q, ax a)) fs) in
          if got <> sites then
            mismatch "%s: the frame update is not the declared row" what
      | _ -> mismatch "%s: a frame alternative must be one frame update" what
    end) alts;
  List.length alts

(* The callers' rule of the fan helpers: a fan call's workspace argument `cw` is the base
   `rv_base_g` of a group g that this unit defines before the call, in scope at the call (a
   group defined in a loop body or an arm is fresh per trip and visible there only), of literal
   width at least the cells the helper's arms use (`fan_used`), and that nothing else in the
   unit touches: no operation on g's qubits and no index mentioning its base but the `cw`
   arguments of fan calls.  A defined group is fresh, so |0> (P4 requests it); each fan call
   returns it to |0> (the arm rule); so by induction it is |0> at every call.  Its
   disjointness from cq and the blocks is the allocation's (C5), as cq's is. *)
let check_fan_callers (u : unit_) : unit =
  if Sysc_expand.is_dispatch_helper u.uname then () else
  let what = u.uname in
  let is_fan name = Sysc_expand.has_prefix Sysc_expand.fan_prefix name in
  (* the fan workspaces: the groups whose base a fan call passes as `cw` *)
  let bases : (string, string) Hashtbl.t = Hashtbl.create 8 in
  ignore (fold_prog (fun () -> function
    | Def (g, _, GPhys) -> Hashtbl.replace bases (Sysc_expand.base_var g) g
    | _ -> ()) () u.ubody);
  let fans : (string, unit) Hashtbl.t = Hashtbl.create 4 in
  ignore (fold_prog (fun () -> function
    | Call (name, [ _; _; _; cw ]) when is_fan name ->
        (match fold cw with
         | Var v when Hashtbl.mem bases v -> Hashtbl.replace fans (Hashtbl.find bases v) ()
         | cw -> mismatch "%s: the workspace `%s` of a call of %s is not the base of a group the unit defines"
                   what (pp cw) name)
    | Call (name, _) when is_fan name -> mismatch "%s: a call of %s without its four arguments" what name
    | _ -> ()) () u.ubody);
  if Hashtbl.length fans > 0 then begin
    let named e = List.filter_map (fun v -> match Hashtbl.find_opt bases v with
      | Some g when Hashtbl.mem fans g -> Some g | _ -> None) (expr_vars e) in
    let unnamed where e = match named e with
      | [] -> () | g :: _ -> mismatch "%s: the fan workspace %s is named in %s" what g where in
    (* the place is printed only for a refusal: printing every operation of a unit for each of
       its indices took 50 minutes on a large program (F56) *)
    let unnamed_at (where : unit -> string) e = match named e with
      | [] -> () | g :: _ -> mismatch "%s: the fan workspace %s is named in %s" what g (where ()) in
    let defined : (string, idx) Hashtbl.t = Hashtbl.create 8 in
    let rec go (p : prog) = match p with
      | Skip | IDef _ -> ()
      | Def (g, w, _) -> unnamed "a group width" w; Hashtbl.replace defined g w
      | Seq _ -> List.iter go (Sysc_ir.items p)
      | Op o ->
          List.iter (function
            | QG (g, _) when Hashtbl.mem fans g ->
                mismatch "%s: an operation on the fan workspace %s: %s" what g (op_pretty o)
            | _ -> ()) (op_qubits o);
          ignore (Sysc_opt.map_idx_prog (fun e -> unnamed_at (fun () -> "`" ^ op_pretty o ^ "`") e; e) p)
      | For (_, lo, hi, b) -> unnamed "a loop bound" lo; unnamed "a loop bound" hi; scoped b
      | Guard (bs, b) -> ignore (Sysc_opt.map_idx_prog (fun e -> unnamed "a guard" e; e) (Guard (bs, Skip))); scoped b
      | GuardNot (bs, b) -> ignore (Sysc_opt.map_idx_prog (fun e -> unnamed "a guard" e; e) (GuardNot (bs, Skip))); scoped b
      | Cases (sel, arms) -> unnamed "a selector" sel; List.iter (fun (_, b) -> scoped b) arms
      | Call (name, [ sel; cq; dbase; cw ]) when is_fan name ->
          List.iter (unnamed ("a call of " ^ name ^ " outside `cw`")) [ sel; cq; dbase ];
          let g = match fold cw with Var v -> Hashtbl.find bases v | _ -> assert false in
          let w = match Hashtbl.find_opt defined g with
            | Some w -> w
            | None -> mismatch "%s: the workspace %s of a call of %s is not defined before it, in its scope" what g name in
          let need = match Hashtbl.find_opt fan_used name with
            | Some n -> n
            | None -> mismatch "%s: the fan helper %s was not checked" what name in
          (match fold w with
           | Lit n when n >= need -> ()
           | w -> mismatch "%s: the workspace %s of width %s is narrower than the %d cells %s uses" what g (pp w) need name)
      | Call (name, args) -> List.iter (unnamed ("a call of " ^ name)) args
    and scoped b =
      let saved = Hashtbl.copy defined in
      go b;
      Hashtbl.reset defined; Hashtbl.iter (Hashtbl.replace defined) saved in
    go u.ubody
  end

(* ---- the pass ---- *)

type report = { helper_checks : int; merges : int; merge_cases : int; family_cases : int; unverified : string list
              ; side_conditions : string list
              ; dispatch_alternatives : int; dispatched_merges : int; parametric_merges : int }

(* A unit's merges are judged under the facts of its carried `requires`, as its later passes are
   (Sysc.compile, `decide_presences`): a placed gadget's blocks `Hot2[rv_database + 2 - 1376]` and
   `Hot2[rv_database + 3 - 1376]` are two blocks, not one clamped to zero, once the carried
   `1376 <= rv_database + 2` is known. *)
let under_unit_facts (unit_name : string) (k : unit -> 'a) : 'a =
  match Hashtbl.find_opt Sysc_expand.unit_requires unit_name with
  | None -> k ()
  | Some r -> let ge, ne = Sysc_lin.facts_of_requires r in Sysc_lin.with_facts ~ge ~ne k

(* Every merge, its shape checked once (`shape_memo`): the identifications of each new shape are prepared in
   order, under the unit's facts; their simulations and comparisons run in parallel (Work_pool); the results are
   read in order.  The first merge whose preparation fails ends the preparation, and the check fails at the first
   failure in that order, as the sequential check did. *)
let check_merges (code : Code.block) (certs : Sysc_expand.merge_cert list) : int =
  let pending = Hashtbl.create 16 and items = ref [] and stopped = ref false in
  List.iter (fun (c : Sysc_expand.merge_cert) ->
    if not !stopped then
      match under_unit_facts c.mc_unit (fun () ->
          let key = merge_shape c in
          if Hashtbl.mem shape_memo key || Hashtbl.mem pending key then `Seen (c, key)
          else begin
            let t0 = Unix.gettimeofday () in
            let parts = prepare_merge code c in
            Hashtbl.replace pending key ();
            `New (c, key, parts, Unix.gettimeofday () -. t0)
          end) with
      | item ->
          (match item with
           | `New (_, _, parts, _) when List.exists (fun (_, j) -> Result.is_error j) parts -> stopped := true
           | _ -> ());
          items := item :: !items
      | exception e -> stopped := true; items := `Fail e :: !items) certs;
  let items = List.rev !items in
  let jobs = List.concat_map (function `New (_, _, parts, _) -> List.map snd parts | _ -> []) items in
  let results = ref (Work_pool.map_results (function Ok j -> run_merge j | Error e -> raise e) jobs) in
  let next () = match !results with r :: rest -> results := rest; r | [] -> assert false in
  List.fold_left (fun cases item ->
    match item with
    | `Fail e -> raise e
    | `Seen (c, key) ->
        let n, parts = Hashtbl.find shape_memo key in
        record_undefined c parts; cases + n
    | `New (c, key, parts, prepared) ->
        let ran = ref 0.0 in
        let undefined = List.fold_left (fun acc (at, _) ->
            match next () with
            | Ok (s, k) -> ran := !ran +. s +. k; acc
            | Error (Undefined _) -> at :: acc
            | Error e -> raise e) [] parts in
        let r = (List.length parts, List.rev undefined) in
        if Sys.getenv_opt "SYSC_PROFILE" = Some "1" then
          Printf.eprintf "[c2] %s: shape %s: prepared in %.1f s, simulated and compared in %.1f s\n%!" c.Sysc_expand.mc_unit
            (if String.length key > 80 then String.sub key 0 80 else key) prepared !ran;
        Hashtbl.replace shape_memo key r;
        record_undefined c (snd r); cases + fst r) 0 items

(* A surgery window's rows, as emitted (Sysc_expand.extract_window): each row's circuit, simulated
   alone with every qubit but its check qubit carrying data, measures exactly its signed row (the
   data of the bound blocks and the window band; mixed letters take `check_circuit`'s general
   path).  Returns the rows checked.  The rows are prepared in order (their names evaluated), then
   simulated and compared in parallel (Work_pool); the first row that fails, in order, fails the check. *)
(* `layered-windows`: the rows' circuits read from the round unit's body as emitted (its group of
   check qubits, then operations).  Every operation acts on exactly one row's check qubit and is
   returned to that row.  Row r precedes row r' when an operation of r comes before an operation of
   r' of another Pauli on a common qubit (operations of one Pauli on a qubit commute); with no cycle
   the body is the rows' circuits one after another in a topological order, up to commuting
   operations, and each row's circuit is its operations in body order. *)
let window_rows_of_body (c : Sysc_expand.window_cert) (body : prog) : prog array =
  let what = Printf.sprintf "%s: window `%s`" c.Sysc_expand.wc_unit c.Sysc_expand.wc_name in
  let rows = Array.of_list c.Sysc_expand.wc_rows in
  let n = Array.length rows in
  let owner = Hashtbl.create (2 * n + 1) in
  Array.iteri (fun j (_, anc, _, _) -> Hashtbl.replace owner (raw_key [] anc) j) rows;
  let per = Array.make n [] in
  let seen : (string * char, int list) Hashtbl.t = Hashtbl.create 4096 in
  let before : (int * int, unit) Hashtbl.t = Hashtbl.create 4096 in
  List.iteri (fun pos it -> match it with
    | Def (_, _, GPhys) when pos = 0 -> ()
    | Op o ->
        let qs = match o with
          | G1 (_, x) | Meas (_, x, _) -> [ x ]
          | G2 (_, x, y) -> [ x; y ]
          | _ -> mismatch "%s: operation %d of the round is not a gate or measurement" what pos in
        let r = match List.sort_uniq compare (List.filter_map (fun q -> Hashtbl.find_opt owner (raw_key [] q)) qs) with
          | [ r ] -> r
          | _ -> mismatch "%s: operation %d of the round must act on exactly one row's check qubit" what pos in
        let cls = match o with
          | G2 ("CNOT", _, _) -> [ 'Z'; 'X' ]
          | G2 ("CY", _, _) -> [ 'Z'; 'Y' ]
          | G2 ("CZ", _, _) -> [ 'Z'; 'Z' ]
          | _ -> List.map (fun _ -> 'O') qs in
        List.iter2 (fun q cl -> let k = raw_key [] q in
          List.iter (fun cl' ->
            if cl' <> cl || cl = 'O' then
              List.iter (fun r' -> if r' <> r then Hashtbl.replace before (r', r) ())
                (Option.value ~default:[] (Hashtbl.find_opt seen (k, cl')))) [ 'X'; 'Y'; 'Z'; 'O' ];
          let l = Option.value ~default:[] (Hashtbl.find_opt seen (k, cl)) in
          if not (List.mem r l) then Hashtbl.replace seen (k, cl) (r :: l)) qs cls;
        per.(r) <- it :: per.(r)
    | _ -> mismatch "%s: item %d of the round is neither its check qubits nor an operation" what pos) (Sysc_ir.items body);
  Array.iteri (fun j l -> if l = [] then mismatch "%s: row %d has no operation in the round" what j) per;
  let indeg = Array.make n 0 and succ = Array.make n [] in
  Hashtbl.iter (fun (a, b) () -> indeg.(b) <- indeg.(b) + 1; succ.(a) <- b :: succ.(a)) before;
  let ready = ref (List.filter (fun i -> indeg.(i) = 0) (List.init n Fun.id)) and done_ = ref 0 in
  while !ready <> [] do
    let i = List.hd !ready in
    ready := List.tl !ready; incr done_;
    List.iter (fun b -> indeg.(b) <- indeg.(b) - 1; if indeg.(b) = 0 then ready := b :: !ready) succ.(i)
  done;
  if !done_ <> n then mismatch "%s: the rows' operations interleave in no order of the rows (non-commuting gates cross)" what;
  Array.map (fun l -> seq_all (List.rev l)) per

let check_window ?(body : prog option) (c : Sysc_expand.window_cert) : int =
  let rows = match body with
    | None -> c.Sysc_expand.wc_rows
    | Some b ->
        let chunks = window_rows_of_body c b in
        List.mapi (fun j (_, anc, sites, negative) -> (chunks.(j), anc, sites, negative)) c.Sysc_expand.wc_rows in
  let rec prep j = function
    | [] -> []
    | (chunk, anc, sites, negative) :: rest ->
        let what = Printf.sprintf "%s: window `%s` row %d" c.Sysc_expand.wc_unit c.Sysc_expand.wc_name j in
        (* every qubit but the check qubit carries data: a gate on a qubit outside the row shows *)
        match (let anc = raw_key [] anc in prepare ~key:raw_key ~is_data:(fun k -> k <> anc) (unroll [] chunk)) with
        | plan ->
            let obs = try Ok (List.map (fun (q, p) -> (raw_key [] q, p)) sites) with e -> Error e in
            Ok (what, plan, List.length sites, obs, negative) :: prep (j + 1) rest
        | exception e -> [ Error e ] in
  let checked = prep 0 rows in
  List.iter (function Ok () -> () | Error e -> raise e) (Work_pool.map_results (function
    | Error e -> raise e
    | Ok (what, plan, nsites, obs, negative) ->
        let sim = run plan in
        let out = match List.of_seq (Hashtbl.to_seq_values sim.outs) with
          | [ o ] -> o | _ -> mismatch "%s: the row writes %d outcomes, one expected" what (Hashtbl.length sim.outs) in
        if List.length sim.data <> nsites then
          mismatch "%s: the circuit touches %d of the row's %d qubits" what (List.length sim.data) nsites;
        against ~what sim (match obs with Ok o -> o | Error e -> raise e) negative out) checked);
  List.length c.Sysc_expand.wc_rows

(* A round unit of products under selectors ([guards]: the rows under a record, with the record): its rows with
   every such row measured, with none, and at four draws.  The one operation under a row's record is the H that
   prepares its check qubit.  At a valuation where the record is 0 the H is not run: the row must then be its
   check qubit, fresh in |0>, as the control of every gate of the row (CNOT, CY or CZ from it) with no other
   gate on it before its readout, so that the row acts on nothing; the other rows are checked as a window's
   rows are. *)
let check_masked_window (guards : (int * band) list) (body : prog) (c : Sysc_expand.window_cert) : int =
  let rows = Array.of_list guards in
  let ng = Array.length rows in
  let index = Hashtbl.create 64 in
  Array.iteri (fun g (_, cell) -> Hashtbl.replace index cell g) rows;
  let decide (value : bool array) (it : prog) : prog = match it with
    | Guard ([ b ], (Op (G1 ("H", _)) as op)) ->
        (match Hashtbl.find_opt index b with
         | Some g -> if value.(g) then op else Skip
         | None -> mismatch "%s: a preparation under a record that is no selector of the unit" c.Sysc_expand.wc_unit)
    | Guard _ | GuardNot _ | Cases _ | Call _ | For _ ->
        mismatch "%s: a guard that is not one H under one record, a loop, a call or a case" c.Sysc_expand.wc_unit
    | it -> it in
  let certs = Array.of_list c.Sysc_expand.wc_rows in
  let st = Random.State.make [| 20261114 |] in
  let valuations = Array.make ng true :: Array.make ng false :: List.init 4 (fun _ -> Array.init ng (fun _ -> Random.State.bool st)) in
  List.fold_left (fun a value ->
      let off = List.filter_map (fun g -> if value.(g) then None else Some (fst rows.(g))) (List.init ng Fun.id) in
      let chunks = window_rows_of_body c (seq_all (List.map (decide value) (Sysc_ir.items body))) in
      List.iter (fun j ->
          let _, anc, _, _ = certs.(j) in
          List.iter (function
              | Op (G2 (("CNOT" | "CY" | "CZ"), ctl, _)) when ctl = anc -> ()
              | Op (Meas (_, q, _)) when q = anc -> ()
              | _ -> mismatch "%s: window `%s` row %d, its record 0: an operation that is not a gate controlled by its check qubit or its readout"
                       c.Sysc_expand.wc_unit c.Sysc_expand.wc_name j) (Sysc_ir.items chunks.(j))) off;
      let on = List.filteri (fun j _ -> not (List.mem j off))
          (List.mapi (fun j (_, anc, sites, negative) -> (chunks.(j), anc, sites, negative)) c.Sysc_expand.wc_rows) in
      ignore (check_window { c with Sysc_expand.wc_rows = on; wc_layered = false });
      a + List.length c.Sysc_expand.wc_rows) 0 valuations

let window_rows = ref 0

(* ---- `extractors`: the round units and the merges of Sysc_expand's section "the canonical extractor" ----

   A round unit (Sysc_expand.ext_cert).  Every guard of its body is one two-qubit gate under one of the unit's
   guard cells.  At a valuation of the cells the body with its guards decided is a window's layered round unit, and
   is read as one (`check_window`): every operation on one row's check qubit, the rows' operations of different
   Paulis in an order of the rows on every qubit, each row's circuit measuring the row's connected sites.  Read at
   no cell, at every cell and at sampled valuations: a guarded gate is one gate of its row's ladder, so the sites
   of a row are connected one by one.

   A merge as emitted (Sysc_expand.ext_emitted) is run on a stabilizer state, at four patterns of its source
   cells, its first slots when it has more than four.  The slots' blocks start in the +1 eigenstate of every
   logical and check of the other letter, the product's letter's checks measured.  The statements are run as
   written: the guards' parities on the source cells, one round (each call measuring its unit's rows at the
   operands the call passes, connected by the cells the call names), the round's outcome parity, the readout of
   the edges, the corrections under their records and cells.  Then:
   - the outcome bit is the value of the product (times X on the bridge to the first slot left out);
   - every logical's conjugate row is as it was: +1 when it commutes with the product, and the product of two
     that do not;
   - a check of the product's letter has its first value, a check of the other letter the parity of the readouts
     of its connected edges. *)
let extractor_rows = ref 0
let extractor_merges = ref 0
(* the merges of more than four slots, run at their first three *)
let extractor_first_slots = ref 0
(* SYSC_EXTRACTOR_PLANT (the controls of test/extractor_merge.ml): 1 a guarded gate under the wrong cell in the
   unit read, 2 the merge run with one guard cell flipped, 3 the merge run without the split's corrections *)
let extractor_plant () = match Sys.getenv_opt "SYSC_EXTRACTOR_PLANT" with Some "1" -> 1 | Some "2" -> 2 | Some "3" -> 3 | _ -> 0

let check_extractor_unit (units : unit_ list) (c : Sysc_expand.ext_cert) : int =
  let u = match List.find_opt (fun (u : unit_) -> u.uname = c.Sysc_expand.xc_unit) units with
    | Some u -> u | None -> mismatch "%s: the extractor's round unit is not among the units" c.Sysc_expand.xc_unit in
  let ng = Array.length c.Sysc_expand.xc_ext.Lp_extractor.guards in
  let guard_of = Hashtbl.create 256 in
  for g = 0 to ng - 1 do Hashtbl.replace guard_of (c.Sysc_expand.xc_cell g) g done;
  let planted = ref (extractor_plant () = 1) in
  let decide (value : bool array) (it : prog) : prog = match it with
    | Guard ([ b ], (Op (G2 _) as op)) ->
        (match Hashtbl.find_opt guard_of b with
         | Some g ->
             let g = if !planted then (planted := false; (g + 1) mod ng) else g in
             if value.(g) then op else Skip
         | None -> mismatch "%s: a gate under a record that is no guard cell of the unit" u.uname)
    | Guard _ | GuardNot _ | Cases _ | Call _ | For _ -> mismatch "%s: a guard that is not one gate under one cell, a loop, a call or a case" u.uname
    | it -> it in
  let guards = List.length (List.filter (function Guard _ -> true | _ -> false) (Sysc_ir.items u.ubody)) in
  if c.Sysc_expand.xc_baked <> None && guards > 0 then mismatch "%s: a guard in the unit of a slot of fixed factors" u.uname;
  let cert (value : bool array) =
    { Sysc_expand.wc_unit = u.uname; wc_name = "extractor"; wc_layered = true
    ; wc_rows = Array.to_list (Array.map (fun (anc, sites, guarded, _) ->
          (Skip, anc, List.filter (fun (q, _) -> match List.assoc_opt q guarded with Some g -> value.(g) | None -> true) sites, false))
          c.Sysc_expand.xc_rows) } in
  let st = Random.State.make [| 20261113 |] in
  let valuations =
    if guards = 0 then [ Array.make ng true ]
    else Array.make ng false :: Array.make ng true :: List.init 4 (fun _ -> Array.init ng (fun _ -> Random.State.bool st)) in
  List.fold_left (fun a value ->
      let was = !planted in
      let body = seq_all (List.map (decide value) (Sysc_ir.items u.ubody)) in
      planted := was;
      a + check_window ~body (cert value)) 0 valuations

let check_extractor_merge (m : Sysc_expand.ext_emitted) : unit =
  let xm = m.Sysc_expand.xe_merge in
  let x = xm.Sysc_expand.xm_ext in
  let what = Printf.sprintf "%s: the merge `%s`" m.Sysc_expand.xe_unit m.Sysc_expand.xe_name in
  let code = x.Lp_extractor.code in
  let n = code.Code.n and ne = Array.length x.Lp_extractor.edges and nv = Lp_extractor.vertices x in
  let ns = Array.length xm.Sysc_expand.xm_slots in
  let k = if ns <= 4 then ns else 3 in
  if k < ns then incr extractor_first_slots;
  let letter = Surgery_algebra.code_pauli x.Lp_extractor.letter in
  let other = if letter = Code.PX then Code.PZ else Code.PX in
  let rec resolve (e : idx) : idx = match e with
    | Arr (t, i) ->
        (match fold (resolve i), Hashtbl.find_opt Sys_ast.listing_tables t with
         | Lit j, Some a when j >= 0 && j < Array.length a -> Lit a.(j)
         | j, _ -> Arr (t, j))
    | Add (a, b) -> Add (resolve a, resolve b) | Sub (a, b) -> Sub (resolve a, resolve b)
    | Mul (a, b) -> Mul (resolve a, resolve b) | Div (a, b) -> Div (resolve a, resolve b)
    | Mod (a, b) -> Mod (resolve a, resolve b)
    | e -> e in
  let close sub e = fold (resolve (fold (subst_idx sub e))) in
  let akey sub e = Sysc_lin.canon_key (close sub e) in
  let lit sub e = match close sub e with Lit j -> j | e -> mismatch "%s: `%s` is not a number" what (pp e) in
  let qkey sub = function
    | QD e -> "D:" ^ akey sub e
    | QG (g, e) -> "A:" ^ akey sub (Add (Var (Sysc_expand.base_var g), e))
    | QA e | QP e -> "A:" ^ akey sub e in
  (* a record cell: an invented group's, or one a unit names by an absolute index; a source cell; the merge's own
     outcome band in the unit's `.qec` frame *)
  let cell ?(absolute = false) sub (b : band) (i : int) = match b with
    | BI (g, lo, _) -> "R:" ^ akey sub (Add (Var (Sysc_expand.base_var g), Add (lo, Lit i)))
    | BS (_, e) -> "S:" ^ akey sub (Add (e, Lit i))
    | BQ (Rec, lo, _) -> (if absolute then "R:" else "Q:") ^ akey sub (Add (lo, Lit i))
    | BQ (Syn, lo, _) | BA (_, lo, _) -> "Y:" ^ akey sub (Add (lo, Lit i)) in
  let width sub (b : band) = match b with
    | BS _ -> 1
    | BQ (_, _, w) | BI (_, _, w) | BA (_, _, w) -> lit sub w in
  (* the calls of a round, by slot: the slot is read from the edges the call names *)
  let calls = Hashtbl.create 8 in
  let rec find_calls sub (p : prog) = match p with
    | Seq _ -> List.iter (find_calls sub) (Sysc_ir.items p)
    | For (v, lo, _, b) -> find_calls ((v, lo) :: sub) b
    | Call (name, args) when List.exists (fun (c : Sysc_expand.ext_cert) -> c.Sysc_expand.xc_unit = name) !Sysc_expand.extractor_certs ->
        let u = Hashtbl.find Sysc_expand.dispatch_units name in
        let bind = try List.combine u.uformals (List.map (close sub) args)
          with Invalid_argument _ -> mismatch "%s: a call of `%s` with the wrong number of operands" what name in
        let pbase = akey [] (List.assoc "pbase" bind) in
        let slot = List.find_opt (fun s -> akey [] (Add (Var (Sysc_expand.base_var xm.Sysc_expand.xm_group), Lit (s * ne))) = pbase) (List.init ns Fun.id) in
        (match slot with
         | Some s when not (Hashtbl.mem calls s) -> Hashtbl.replace calls s (name, bind)
         | _ -> mismatch "%s: a call of `%s` on edges that are no slot's, or a slot called twice in a round" what name)
    | _ -> () in
  find_calls [] m.Sysc_expand.xe_rounds;
  if Hashtbl.length calls <> ns then mismatch "%s: %d of its %d slots are called in a round" what (Hashtbl.length calls) ns;
  Array.iteri (fun s (sl : Sysc_expand.ext_slot) ->
      let name, _ = Hashtbl.find calls s in
      if name <> sl.Sysc_expand.xs_unit then mismatch "%s: slot %d calls `%s`, its unit is `%s`" what s name sl.Sysc_expand.xs_unit) xm.Sysc_expand.xm_slots;
  let port s = Sysc_expand.is_port xm.Sysc_expand.xm_slots.(s).Sysc_expand.xs_factor in
  let data_key s i =
    let _, bind = Hashtbl.find calls s in
    (if port s then "A:" else "D:") ^ akey [] (Add (List.assoc "dbase" bind, Lit i)) in
  let edge_key s e = "A:" ^ akey [] (Add (Var (Sysc_expand.base_var xm.Sysc_expand.xm_group), Lit (s * ne + e))) in
  let bridge_key b = "A:" ^ akey [] (Add (Var (Sysc_expand.base_var xm.Sysc_expand.xm_group), Lit (ns * ne + b))) in
  let bridges = if k < ns then k else ns - 1 in
  let lrow = Array.of_list (if letter = Code.PX then code.Code.log_x else code.Code.log_z)
  and conj = Array.of_list (if letter = Code.PX then code.Code.log_z else code.Code.log_x) in
  let conj_sites = Lp_extractor.conjugate_sites x in
  let stabs = Array.of_list code.Code.stabs in
  let pattern (mode : int) =
    let st = Random.State.make [| 20261113; mode |] in
    let qidx : (string, int) Hashtbl.t = Hashtbl.create 4096 in
    let add key = if Hashtbl.mem qidx key then mismatch "%s: two of its qubits are one (%s)" what key else Hashtbl.replace qidx key (Hashtbl.length qidx) in
    for s = 0 to k - 1 do
      for i = 0 to n - 1 do add (data_key s i) done;
      for e = 0 to ne - 1 do add (edge_key s e) done
    done;
    for b = 0 to bridges - 1 do add (bridge_key b) done;
    let t = T.create (Hashtbl.length qidx) in
    let q key = Hashtbl.find qidx key in
    (* the slots' blocks: +1 on every operator of the other letter, the product's letter's checks measured *)
    let first = Hashtbl.create 1024 in
    for s = 0 to k - 1 do
      if other = Code.PX then for i = 0 to n - 1 do T.h t (q (data_key s i)) done;
      Array.iteri (fun ci (h : Code.oper) ->
          if Code.uniform_kind h = Some letter then
            Hashtbl.replace first (s, ci) (T.measure t ~negative:h.Code.negative (List.map (fun (i, p) -> (q (data_key s i), p)) h.Code.sites))) stabs
    done;
    (* the source cells of the slots run, and each slot's selected labels *)
    let bools : (string, bool) Hashtbl.t = Hashtbl.create 1024 and affs : (string, T.aff) Hashtbl.t = Hashtbl.create 4096 in
    let selected = Array.init k (fun s ->
        let sl = xm.Sysc_expand.xm_slots.(s) in
        let mask = Array.make x.Lp_extractor.labels false in
        List.iter (fun (j, c) -> match c with
            | None -> mask.(j) <- true
            | Some b ->
                let v = match mode with 0 -> false | 1 -> true | _ -> Random.State.bool st in
                Hashtbl.replace bools (cell [] b 0) v; mask.(j) <- v) sl.Sysc_expand.xs_labels;
        mask) in
    let planted = ref (extractor_plant () = 2) in
    (* the guard cells of the slots left out are not computed (a wide product has thousands) *)
    let left_out = Hashtbl.create 1024 in
    for s = k to ns - 1 do
      let sl = xm.Sysc_expand.xm_slots.(s) in
      if sl.Sysc_expand.xs_block <> None then
        for g = 0 to Array.length x.Lp_extractor.guards - 1 do
          Hashtbl.replace left_out (cell [] (BI (xm.Sysc_expand.xm_cells, Lit (sl.Sysc_expand.xs_guards + g), Lit 1)) 0) ()
        done
    done;
    let readout : (string, T.aff) Hashtbl.t = Hashtbl.create 1024 in
    let skipped = ref 0 in
    let value ?absolute sub (b : band) (i : int) : [ `B of bool | `A of T.aff | `None ] =
      let key = cell ?absolute sub b i in
      match Hashtbl.find_opt bools key with
      | Some v -> `B v
      | None -> (match Hashtbl.find_opt affs key with Some a -> `A a | None -> `None) in
    let product = List.concat (List.init k (fun s ->
        List.concat (List.filteri (fun j _ -> selected.(s).(j)) (Array.to_list (Array.map (fun (r : Code.oper) ->
            List.map (fun (i, pl) -> (q (data_key s i), pl)) r.Code.sites) (Array.sub lrow 0 x.Lp_extractor.labels))))))
      @ (if k < ns then [ (q (bridge_key (k - 1)), Code.PX) ] else []) in
    (* a qubit in two selected rows of a slot cancels *)
    let product = List.filter_map (fun (i, pl) ->
        if List.length (List.filter (fun (i', _) -> i' = i) product) mod 2 = 1 then Some (i, pl) else None)
        (List.sort_uniq compare product) in
    (* the product's value in the round's state: read before the first edge is read out (the readout follows the
       last round; with slots left out the product holds the bridge to the first of them) *)
    let measured : T.aff option option ref = ref None in
    let frame_names = [ (Sysc_expand.frame_name ?tag:(Sysc_expand.code_tag code) x.Lp_extractor.letter ~port:false [], false)
                      ; (Sysc_expand.frame_name ?tag:(Sysc_expand.code_tag code) x.Lp_extractor.letter ~port:true [], true) ] in
    let rec exec ?(cond : T.aff option) sub (p : prog) : unit = match p with
      | Skip | Def _ | IDef _ -> ()
      | Seq _ -> List.iter (exec ?cond sub) (Sysc_ir.items p)
      | For (v, lo, hi, b) ->
          let lo = lit sub lo and hi = lit sub hi in
          let hi = if List.mem v m.Sysc_expand.xe_binders then min hi (lo + 1) else hi in
          for i = lo to hi - 1 do exec ?cond ((v, Lit i) :: sub) b done
      | Op (G1 _ | G2 _ | Decode _) -> ()
      | Op (Meas (basis, qb, dst)) ->
          (match Hashtbl.find_opt qidx (qkey sub qb) with
           | Some i ->
               if !measured = None then measured := Some (T.sign_of t product);
               let a = T.measure t [ (i, (match basis with Sys_ast.BX -> Code.PX | Sys_ast.BZ -> Code.PZ)) ] in
               Hashtbl.replace affs (cell sub dst 0) a; Hashtbl.replace readout (qkey sub qb) a
           | None -> ())
      | Op (Parity (_, _, _, [ BS _ ], dst, _)) when Hashtbl.mem left_out (cell sub dst 0) -> ()
      | Op (Parity (v, count, mask, [ b ], dst, _)) ->
          let count = lit sub count in
          let all_bool = ref true and acc_b = ref false and acc_a = ref (T.aconst false) and missing = ref 0 in
          for tt = 0 to count - 1 do
            let sub = (v, Lit tt) :: sub in
            if lit sub mask mod 2 = 1 then
              for i = 0 to width sub b - 1 do
                match value sub b i with
                | `B x -> acc_b := !acc_b <> x
                | `A a -> all_bool := false; acc_a := T.axor !acc_a a
                | `None -> incr missing
              done
          done;
          if !missing > 0 then begin
            (* cells of the slots left out: a parity of theirs alone is left out, the outcome's is read without them *)
            if k = ns then mismatch "%s: a parity reads %d records that nothing wrote" what !missing;
            if cell sub dst 0 = "Q:" ^ akey [] xm.Sysc_expand.xm_out.Qec_ast.lo then skipped := !missing;
            if !all_bool then () else Hashtbl.replace affs (cell sub dst 0) (if !acc_b then T.aflip !acc_a else !acc_a)
          end else if !all_bool then begin
            let v = if !planted then (planted := false; not !acc_b) else !acc_b in
            Hashtbl.replace bools (cell sub dst 0) v
          end else Hashtbl.replace affs (cell sub dst 0) (if !acc_b then T.aflip !acc_a else !acc_a)
      | Op _ -> mismatch "%s: an operation its statements are not read to hold" what
      | Guard (bands, body) ->
          let run = ref true and c = ref cond in
          List.iter (fun b ->
              if width sub b <> 1 then mismatch "%s: a guard on a band of several records" what;
              match value sub b 0 with
              | `B v -> if not v then run := false
              | `A a -> (match !c with None -> c := Some a | Some _ -> mismatch "%s: a guard on two measured records" what)
              | `None -> if k = ns then mismatch "%s: a guard reads a record that nothing wrote" what else run := false) bands;
          if !run then exec ?cond:!c sub body
      | Call (name, args) when Hashtbl.mem Sysc_expand.extractor_unit_records name ->
          let u = Hashtbl.find Sysc_expand.dispatch_units name in
          let bind = List.combine u.uformals (List.map (close sub) args) in
          let c = List.find (fun (c : Sysc_expand.ext_cert) -> c.Sysc_expand.xc_unit = name) !Sysc_expand.extractor_certs in
          let pbase = akey [] (List.assoc "pbase" bind) in
          let s = List.find (fun s -> akey [] (Add (Var (Sysc_expand.base_var xm.Sysc_expand.xm_group), Lit (s * ne))) = pbase) (List.init ns Fun.id) in
          if s < k then
            Array.iter (fun (_, sites, guarded, out) ->
                let sites = List.filter_map (fun (qb, pl) ->
                    let on = match List.assoc_opt qb guarded with
                      | None -> true
                      | Some g ->
                          (match value ~absolute:true bind (c.Sysc_expand.xc_cell g) 0 with
                           | `B v -> v
                           | _ -> mismatch "%s: slot %d reads a guard cell that no parity of source cells wrote" what s) in
                    if not on then None else
                    match Hashtbl.find_opt qidx (qkey bind qb) with
                    | Some i -> Some (i, pl)
                    | None -> mismatch "%s: slot %d names a qubit outside its block, its edges and its bridges (%s)" what s (qkey bind qb)) sites in
                Hashtbl.replace affs (cell ~absolute:true bind out 0) (T.measure t sites)) c.Sysc_expand.xc_rows
      | Call (name, [ label; base ]) when List.mem_assoc name frame_names ->
          let prefix = if List.assoc name frame_names then "A:" else "D:" in
          let label = lit sub label in
          (match Hashtbl.find_opt qidx (prefix ^ akey sub base) with
           | None -> if k = ns then mismatch "%s: a correction on a block that is no slot's" what
           | Some _ when extractor_plant () = 3 -> ()
           | Some _ ->
               let a = match cond with Some a -> a | None -> T.aconst true in
               List.iter (fun (i, pl) -> T.apply_pauli_if t (Hashtbl.find qidx (prefix ^ akey sub (Add (base, Lit i)))) pl a) lrow.(label).Code.sites)
      | Call (name, _) when Sysc_expand.is_round_helper name -> ()
      | Call (name, _) -> mismatch "%s: a call of `%s`" what name
      | GuardNot _ | Cases _ -> mismatch "%s: a negated guard or a case" what in
    exec [] m.Sysc_expand.xe_open;
    exec [] m.Sysc_expand.xe_rounds;
    (* the outcome of the round run *)
    let outcome = match Hashtbl.find_opt affs ("Q:" ^ akey [] xm.Sysc_expand.xm_out.Qec_ast.lo) with
      | Some a -> a | None -> mismatch "%s: the first round writes no outcome" what in
    if k < ns && !skipped <> (ns - k) * nv then
      mismatch "%s: the outcome's parity reads %d records of the slots left out, their vertex checks are %d" what !skipped ((ns - k) * nv);
    (match (match !measured with Some m -> m | None -> T.sign_of t product) with
     | Some a when a = outcome -> ()
     | Some _ -> mismatch "%s: the outcome is not the product's value (pattern %d)" what mode
     | None -> mismatch "%s: the product is not measured (pattern %d)" what mode);
    exec [] m.Sysc_expand.xe_split;
    (* the conjugates, after the corrections *)
    let zero = T.aconst false in
    let odd = ref [] in
    for s = 0 to k - 1 do
      let value = Lp_extractor.guard_values x selected.(s) in
      Array.iteri (fun i (r : Code.oper) ->
          let sites = List.map (fun (qd, pl) -> (q (data_key s qd), pl)) r.Code.sites in
          let connected = List.length (List.filter (fun (_, g) -> value.(g)) conj_sites.(i)) in
          if connected mod 2 = 1 then odd := (s, i, sites) :: !odd
          else if T.sign_of t sites <> Some zero then
            mismatch "%s: the conjugate of logical %d of slot %d is not kept (pattern %d)" what i s mode) conj
    done;
    (match List.rev !odd with
     | [] -> ()
     | (_, _, first) :: rest ->
         List.iter (fun (s, i, sites) ->
             if T.sign_of t (first @ sites) <> Some zero then
               mismatch "%s: the product of two conjugates (logical %d of slot %d with the first) is not kept (pattern %d)" what i s mode) rest);
    (* the checks: the product's letter's as first measured, the other letter's the parity of the readouts of
       their connected edges *)
    for s = 0 to k - 1 do
      let value = Lp_extractor.guard_values x selected.(s) in
      let edges = Hashtbl.create 256 in
      Array.iter (fun (c : Lp_extractor.check) ->
          Array.iteri (fun j g -> if g >= 0 && value.(g) then Hashtbl.add edges c.Lp_extractor.cindex c.Lp_extractor.cedges.(j)) c.Lp_extractor.cguards)
        x.Lp_extractor.checks;
      Array.iteri (fun ci (h : Code.oper) ->
          let sites = List.map (fun (i, pl) -> (q (data_key s i), pl)) h.Code.sites in
          let want = match Hashtbl.find_opt first (s, ci) with
            | Some a -> a
            | None -> List.fold_left (fun a e -> match Hashtbl.find_opt readout (edge_key s e) with
                | Some r -> T.axor a r
                | None -> mismatch "%s: an edge of slot %d is not read" what s) zero (Hashtbl.find_all edges ci) in
          if T.sign_of t ~negative:h.Code.negative sites <> Some want then
            mismatch "%s: check %d of slot %d is not as the readouts leave it (pattern %d)" what ci s mode) stabs
    done in
  List.iter pattern [ 0; 1; 2; 3 ]

let check ~(code : Code.block) (units : unit_ list) : report =
  let helper_checks = Sysc_ir.timed_hook "C2 round helpers" (fun () -> List.fold_left (fun a u ->
    if Sysc_expand.is_round_helper u.uname then a + check_helper code u else a) 0 units) in
  let certs = !Sysc_expand.merge_certs in
  obligations := [];
  shared_instances := 0;
  truncated_families := 0; contacts_read := 0;
  Hashtbl.reset shape_memo;
  let merge_cases = Sysc_ir.timed_hook "C2 merges" (fun () -> check_merges code certs) in
  let family_cases = Sysc_ir.timed_hook "C2 families as emitted" (fun () ->
    List.fold_left (fun a c -> a + under_unit_facts c.Sysc_expand.mc_unit (fun () -> family_instances code c)) 0 certs) in
  Hashtbl.reset fan_used;
  let dispatch_alternatives = Sysc_ir.timed_hook "C2 representatives" (fun () -> List.fold_left (fun a u ->
    if Sysc_expand.is_dispatch_helper u.uname then a + check_dispatch code u else a) 0 units) in
  Sysc_ir.timed_hook "C2 fan callers" (fun () -> List.iter check_fan_callers units);
  window_rows := Sysc_ir.timed_hook "C2 surgery windows" (fun () ->
    List.fold_left (fun a c ->
        let body = if not c.Sysc_expand.wc_layered then None else
            match List.find_opt (fun (u : unit_) -> u.uname = c.Sysc_expand.wc_unit) units with
            | Some u -> Some u.ubody
            | None -> mismatch "%s: the window's round unit is not among the units" c.Sysc_expand.wc_unit in
        match body, Hashtbl.find_opt Sysc_expand.window_unit_guards c.Sysc_expand.wc_unit with
        | Some b, Some guards -> a + check_masked_window guards b c
        | None, Some _ -> mismatch "%s: products under selectors outside `layered-windows`" c.Sysc_expand.wc_unit
        | _, None -> a + check_window ?body c) 0 !Sysc_expand.window_certs);
  extractor_rows := Sysc_ir.timed_hook "C2 extractor units" (fun () ->
    List.fold_left (fun a c -> a + check_extractor_unit units c) 0 !Sysc_expand.extractor_certs);
  Sysc_ir.timed_hook "C2 extractor merges" (fun () ->
    extractor_first_slots := 0;
    List.iter check_extractor_merge !Sysc_expand.extractor_emitted;
    extractor_merges := List.length !Sysc_expand.extractor_emitted);
  (* A parametric merge's product must be Hermitian at every instance: proved when the
     .qec says commuting=proved, otherwise a condition on the source. *)
  List.iter (fun c ->
    if c.Sysc_expand.mc_parametric && not c.Sysc_expand.mc_commuting then
      obligations := Printf.sprintf "%s: a merge with a symbolic logical index is defined only where its                                      factors commute; the .qec defers this (commuting=required) to its                                      source preconditions" c.Sysc_expand.mc_unit :: !obligations) certs;
  { helper_checks; merges = List.length certs; merge_cases; family_cases; unverified = !Sysc_expand.unverified
  ; side_conditions = List.sort_uniq compare !obligations
  ; dispatch_alternatives
  ; dispatched_merges = List.length (List.filter (fun c -> c.Sysc_expand.mc_dispatched) certs)
  ; parametric_merges = List.length (List.filter (fun c -> c.Sysc_expand.mc_parametric) certs) }

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  obligations := [];
  Hashtbl.reset shape_memo;
  shared_instances := 0;
  truncated_families := 0; contacts_read := 0;
  Hashtbl.reset fan_used;
  window_rows := 0;
  extractor_rows := 0; extractor_merges := 0; extractor_first_slots := 0
