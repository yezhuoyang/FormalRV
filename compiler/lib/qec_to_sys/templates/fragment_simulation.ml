(* C2, the simulation of a straight-line fragment on a stabilizer state. *)

open Gexpr
open Sysc_ir
module T = Sysc_stab

exception Mismatch of string

let mismatch fmt = Printf.ksprintf (fun s -> raise (Mismatch s)) fmt

let subst_env env e =
  if env = [] then fold e else fold (subst_idx (List.map (fun (v, n) -> (v, Lit n)) env) e)

let lit_of env e =
  match subst_env env e with Lit n -> n | e -> mismatch "index `%s` is not literal in a template" (pp e)

let ck env e = Polynomial_forms.canon_key (subst_env env e)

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
      let defs =
        fold_prog (fun acc -> function Def (g, _, _) | IDef (g, _, _) -> g :: acc | _ -> acc) [] b
      in
      List.concat_map
        (fun i ->
          let b =
            if defs = [] then b
            else
              Unit_rewrites.rename_groups
                (fun g -> if List.mem g defs then Printf.sprintf "%s#%s%d" g v i else g)
                b
          in
          unroll ((v, i) :: env) b)
        (List.init (max 0 (hi - lo)) (fun k -> lo + k))
  | Guard _ | GuardNot _ | Call _ | Cases _ ->
      mismatch "a template fragment contains a guard, a call or a case"

type sim = { t : T.t; data : string list; outs : (string, T.aff) Hashtbl.t }

(* Run a fragment.  `key` names each qubit; `is_data` says which names carry
   input data (and so get a Choi reference); every other qubit starts in |0>. *)
(* Classical control in a simulated fragment (`product-ladders`, S1 phase 2a):
   - a source record cell (`src:` key) that no operation wrote reads `source key`, a value of
     the instance (the host input it stands for); without `source` it is refused;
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
  | SG1 of string * string (* a gate on a qubit key *)
  | SG2 of string * string * string
  | SMeas of Sys_ast.basis * string * string (* basis, qubit key, record key *)
  | SPar of string list * string (* the read bits (their XOR), the destination *)
  | SNop
  | SFail of exn (* a name that does not evaluate, or an operation C2 refuses *)

type plan = {
  p_data : string list;
  p_fresh : string list;
  p_plus : string list;
  p_steps : step array;
  p_guards : (string * bool, exn) result list array;
      (* each operation's guard bits and the value each must hold *)
  p_retires : (string * Sys_ast.basis) list array;
  p_nfresh : int;
  p_recycle : bool;
  p_source : (string, (bool, exn) result) Hashtbl.t; (* the source cells the fragment reads *)
}

let prepare ~(key : (string * int) list -> qubit -> string) ~(is_data : string -> bool) ?(plus = [])
    ?(source : (string -> bool) option) ?(guards : (int -> band list) option)
    ?(negated : int -> bool = fun _ -> false) ?(recycle = false) (ops : (op * (string * int) list) list) :
    plan =
  (* each operand's key, computed once (a data key normalizes a symbolic address: computed per pass and per
     operand, it would be most of an LP24 merge's check) *)
  let ops_a = Array.of_list ops in
  let op_keys = Array.map (fun (o, env) -> List.map (fun q -> (q, key env q)) (op_qubits o)) ops_a in
  (* `is_data` once per key (it is read per operand below) *)
  let is_data =
    let seen = Hashtbl.create 1024 in
    fun k ->
      match Hashtbl.find_opt seen k with
      | Some b -> b
      | None ->
          let b = is_data k in
          Hashtbl.replace seen k b;
          b
  in
  (* the keys in first-use order; a table for membership (a list scan per operand is
     quadratic in the fragment's size) *)
  let plus = List.map (fun q -> key [] q) plus in
  let keys = ref [] and seen = Hashtbl.create 1024 in
  let note k =
    if not (Hashtbl.mem seen k) then (
      Hashtbl.replace seen k ();
      keys := k :: !keys)
  in
  List.iter note plus;
  Array.iter (List.iter (fun (_, k) -> note k)) op_keys;
  let keys = List.rev !keys in
  let data = List.filter is_data keys and fresh = List.filter (fun k -> not (is_data k)) keys in
  (* recycling: each fresh key's last operation (-1: the `plus` preparation), and the keys an operation retires
     (its last use, a measurement of that qubit) *)
  let last = Hashtbl.create 1024 in
  if recycle then begin
    List.iter (fun k -> Hashtbl.replace last k (-1)) plus;
    Array.iteri
      (fun i ks -> List.iter (fun (_, k) -> if not (is_data k) then Hashtbl.replace last k i) ks)
      op_keys
  end;
  let retires = Array.make (Array.length ops_a) [] in
  if recycle then
    Hashtbl.iter
      (fun k i ->
        if i >= 0 then
          match fst ops_a.(i) with
          | Meas (b, q, _) when List.assq q op_keys.(i) = k -> retires.(i) <- (k, b) :: retires.(i)
          | _ -> ())
      last;
  (* the fresh indices needed: all of them, or (recycling) the most live at once *)
  let nfresh =
    if not recycle then List.length fresh
    else begin
      let live = Hashtbl.create 1024 and peak = ref 0 and cur = ref 0 in
      let use k =
        if (not (is_data k)) && not (Hashtbl.mem live k) then (
          Hashtbl.replace live k ();
          incr cur;
          peak := max !peak !cur)
      in
      List.iter use plus;
      Array.iteri
        (fun i ks ->
          List.iter (fun (_, k) -> use k) ks;
          List.iter
            (fun (k, _) ->
              Hashtbl.remove live k;
              decr cur)
            retires.(i))
        op_keys;
      !peak
    end
  in
  (* a source record cell (`src:` key) that no operation wrote reads `source key` *)
  let src = Hashtbl.create 8 in
  let read k =
    (match source with
    (* a `mask=record` member's bit, a record of the unit written before the merge, reads the same way *)
    | Some f
      when (String.starts_with ~prefix:"src:" k || String.starts_with ~prefix:(ckind_pretty Rec ^ ":") k)
           && not (Hashtbl.mem src k) ->
        Hashtbl.replace src k (try Ok (f k) with e -> Error e)
    | _ -> ());
    k
  in
  let guard_bits env =
    List.concat_map
      (fun (x, gid) ->
        if x <> guard_name then []
        else
          match guards with
          | None -> [ Error (Mismatch "a guarded operation in a fragment without guards") ]
          | Some g -> (
              match g gid with
              | exception e -> [ Error e ]
              | bands ->
                  let want = not (negated gid) in
                  List.map
                    (fun b ->
                      try
                        Ok
                          ( read
                              (match b with
                              | (BQ (_, _, l) | BA (_, _, l) | BI (_, _, l)) when lit_of env l <> 1 ->
                                  mismatch "a guard on a band of several bits is not simulated"
                              | b -> bkey env b),
                            want )
                      with e -> Error e)
                    bands))
      env
  in
  let step i (o, env) =
    let k q = List.assq q op_keys.(i) in
    try
      match o with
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
              List.iter
                (fun b ->
                  let base, len =
                    match b with
                    | BQ (_, lo, l) | BA (_, lo, l) | BI (_, lo, l) -> (lo, lit_of env' l)
                    | BS (_, i) -> (i, 1)
                  in
                  for k = 0 to len - 1 do
                    reads :=
                      read
                        (bkey env'
                           (match b with
                           | BQ (c, _, _) -> BQ (c, Add (base, Lit k), Lit 1)
                           | BA (c, _, _) -> BA (c, Add (base, Lit k), Lit 1)
                           | BI (g, _, _) -> BI (g, Add (base, Lit k), Lit 1)
                           | BS (r, _) -> BS (r, base)))
                      :: !reads
                  done)
                bs
          done;
          SPar (List.rev !reads, bkey env dst)
      | Frame _ | Decode _ -> SNop
      | o -> mismatch "unexpected operation in a template fragment: %s" (op_pretty o)
    with e -> SFail e
  in
  {
    p_data = data;
    p_fresh = fresh;
    p_plus = plus;
    p_steps = Array.mapi step ops_a;
    p_guards = Array.map (fun (_, env) -> guard_bits env) ops_a;
    p_retires = retires;
    p_nfresh = nfresh;
    p_recycle = recycle;
    p_source = src;
  }

let run (p : plan) : sim =
  let nd = List.length p.p_data in
  let t = T.create (p.p_nfresh + (2 * nd)) in
  let index = Hashtbl.create 32 in
  List.iteri (fun i k -> Hashtbl.replace index k i) p.p_data;
  let free = ref [] and next = ref (2 * nd) in
  if not p.p_recycle then List.iteri (fun i k -> Hashtbl.replace index k ((2 * nd) + i)) p.p_fresh;
  (* data i ~ reference nd + i: the Choi state, in one pass over the rows *)
  T.apply_gates t
    (Array.of_list (List.concat (List.init nd (fun i -> T.rgates1 "H" i @ T.rgates2 "CNOT" i (nd + i)))));
  let ixk k =
    match Hashtbl.find_opt index k with
    | Some i -> i
    | None ->
        (* recycling: a fresh qubit's first use takes a free index (|0>) or the next one *)
        let i =
          match !free with
          | i :: r ->
              free := r;
              i
          | [] ->
              let i = !next in
              incr next;
              i
        in
        Hashtbl.replace index k i;
        i
  in
  List.iter (fun k -> T.h t (ixk k)) p.p_plus;
  let outs = Hashtbl.create 16 in
  let read_bit (k : string) : T.aff option =
    match Hashtbl.find_opt outs k with
    | Some a -> Some a
    | None -> (
        match Hashtbl.find_opt p.p_source k with
        | Some (Ok b) -> Some (T.aconst b)
        | Some (Error e) -> raise e
        | None -> None)
  in
  let runs i =
    List.for_all
      (function
        | Error e -> raise e
        | Ok (k, want) -> (
            match read_bit k with
            | Some { T.c; vs = [] } -> c = want
            | Some _ -> mismatch "a guard reads %s, a measured record: the simulation does not branch" k
            | None -> mismatch "a guard reads %s, which the fragment never wrote" k))
      p.p_guards.(i)
  in
  (* consecutive gates are applied in one pass over the rows (Sysc_stab.apply_gates); any other operation, and
     the end, applies the gates before it *)
  let pending = ref [] in
  let flush () =
    if !pending <> [] then (
      T.apply_gates t (Array.of_list (List.rev !pending));
      pending := [])
  in
  Array.iteri
    (fun pos s ->
      let ran = runs pos in
      (match s with SG1 _ | SG2 _ -> () | _ -> flush ());
      (if ran then
         match s with
         | SG1 (g, q) -> pending := List.rev_append (T.rgates1 g (ixk q)) !pending
         | SG2 (g, a, b) -> pending := List.rev_append (T.rgates2 g (ixk a) (ixk b)) !pending
         | SMeas (b, q, r) ->
             let pl = match b with Sys_ast.BX -> Code.PX | Sys_ast.BZ -> Code.PZ in
             Hashtbl.replace outs r (T.measure t [ (ixk q, pl) ])
         | SPar (reads, dst) ->
             let acc =
               List.fold_left
                 (fun acc k ->
                   match read_bit k with
                   | Some a -> T.axor acc a
                   | None -> mismatch "a record parity reads %s, which the fragment never wrote" k)
                 (T.aconst false) reads
             in
             Hashtbl.replace outs dst acc
         | SNop -> ()
         | SFail e -> raise e);
      (* recycling: the qubits this operation measured for the last time, back to |0>: an X-basis outcome turned
       into a Z one by H, then X^m (m its outcome) flips the sign of every row with Z there.  A measurement its
       guard skipped measured nothing: that qubit is not recycled. *)
      if ran && p.p_retires.(pos) <> [] then flush ();
      if ran then
        List.iter
          (fun (k, b) ->
            let i = Hashtbl.find index k in
            let m =
              match s with
              | SMeas (_, _, r) -> (
                  match Hashtbl.find_opt outs r with
                  | Some m -> m
                  | None -> mismatch "a recycled qubit's outcome was not recorded")
              | _ -> assert false
            in
            if b = Sys_ast.BX then T.h t i;
            Array.iter (fun (r : T.row) -> if T.get r.T.z i then r.T.s <- T.axor r.T.s m) t.T.rows;
            Hashtbl.remove index k;
            free := i :: !free)
          p.p_retires.(pos))
    p.p_steps;
  flush ();
  if c2_trace then begin
    let lens = Array.map (fun (r : T.row) -> List.length r.T.s.T.vs) t.T.rows in
    Printf.eprintf
      "[c2 sim] %d data, %d fresh qubits (tableau n = %d), %d ops, %d variables; sign lengths max %d, total %d\n\
       %!"
      nd (List.length p.p_fresh) t.T.n (Array.length p.p_steps) t.T.next_var (Array.fold_left max 0 lens)
      (Array.fold_left ( + ) 0 lens)
  end;
  { t; data = p.p_data; outs }

let simulate ~(key : (string * int) list -> qubit -> string) ~(is_data : string -> bool) ?(plus = [])
    ?(source : (string -> bool) option) ?(guards : (int -> band list) option)
    ?(negated : int -> bool = fun _ -> false) ?(recycle = false) (ops : (op * (string * int) list) list) : sim
    =
  run (prepare ~key ~is_data ~plus ?source ?guards ~negated ~recycle ops)

(* Compare with "measure the signed observable `obs` on the same data". *)
let against ~(what : string) (sim : sim) (obs : (string * Code.pauli) list) (negative : bool)
    (outcome : T.aff) =
  let nd = List.length sim.data in
  let index = Hashtbl.create (2 * nd) in
  List.iteri (fun i k -> Hashtbl.replace index k i) sim.data;
  List.iter
    (fun (k, _) ->
      if not (Hashtbl.mem index k) then
        mismatch "%s: the observable acts on %s, which the emitted circuit never touches" what k)
    obs;
  let spec = T.create (2 * nd) in
  (* the Choi state, in one pass over the rows: H on data i, then CNOT to its reference *)
  T.apply_gates spec
    (Array.of_list (List.concat (List.init nd (fun i -> T.rgates1 "H" i @ T.rgates2 "CNOT" i (nd + i)))));
  let pos k = Hashtbl.find index k in
  let w = T.measure spec ~negative (List.map (fun (k, p) -> (pos k, p)) obs) in
  let wv =
    match w.T.vs with [ v ] -> v | _ -> mismatch "%s: the specification's outcome is not random" what
  in
  let subst (a : T.aff) =
    if List.mem wv a.T.vs then T.axor { a with T.vs = List.filter (( <> ) wv) a.T.vs } outcome else a
  in
  (* the finished simulation read by qubit, once: every required stabilizer acts on the data and
     references only (indices below 2 nd), and each query then reads its own qubits' columns *)
  let cols = T.columns sim.t ~upto:(2 * nd) in
  for r = spec.T.n to (2 * spec.T.n) - 1 do
    let row = spec.T.rows.(r) in
    let sites = T.row_sites row spec.T.n in
    (* spec index i < nd is data i and nd + i its reference: the same indices in the impl *)
    match T.sign_of_cols sim.t cols sites with
    | None ->
        mismatch
          "%s: the emitted circuit does not keep a required stabilizer (an ancilla may stay entangled with \
           the data)"
          what
    | Some s ->
        let expect = subst row.T.s in
        if s <> expect then
          mismatch "%s: a required stabilizer has sign %s in the emitted circuit but %s in the specification"
            what (T.aff_pretty s) (T.aff_pretty expect)
  done
