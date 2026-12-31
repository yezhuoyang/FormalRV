(* The windowed stage of a gadget against the serial stage it was lowered from (the `surgery-windows` pass,
   Surgery_windows_pass, is not trusted: this check reads its output, not its plan).

   The surgery certificate (Qec_surgery_certificate) says that every window measures the products its statement
   lists. It does not say that those are the products of the loop the window replaced, each once, nor that a
   later statement reads the bit of the product it read before. This check does, gadget by gadget, at the logical
   level: both stages of a gadget are run as lists of logical operations with every loop expanded (a gadget gets
   windows only in loops of literal bounds), and the two lists must be the same up to the order of operations
   that share nothing.

   A logical operation is a measurement of a Pauli product (a serial merge, one product of a window, a logical
   readout), a preparation, a magic state, a Pauli frame update or a store into a source record; the statements
   that only realize one (physical ancilla, extraction rounds, decodes, splits) are not operations. What an
   operation acts on are resources: a logical qubit of a data block, a logical qubit of a fresh LogicalAncilla
   block, the outcome of a measurement, a cell of a source record. Two operations that share no resource
   commute, so two lists are the same program when, for every resource, the operations on it are the same
   in the same order (the projections of a trace determine it). That is what is compared.

   Two measured products and frames also commute when each acts by one and the same Pauli letter on every
   resource they share (two X products on one qubit, an X frame behind an X product). So on a resource the
   order is compared between runs only: a run is the operations that follow one another on it with one letter,
   and two stages agree on it when they have the same runs in the same order, each the same operations in any
   order. Two operations that do not commute meet on a resource where they are not in one run, so their order
   is still compared there.

   Names that the two stages do not share are made canonical first:
   - a fresh LogicalAncilla block (the pass moves port blocks into a band of its own) is named by how it was
     created and by the operations that pair a block of its band with a data qubit: their letters, the data
     qubit, and the operations before the run they are in on that qubit; then, while that tells more blocks
     apart, by the operations it shares with other fresh blocks under their names.  Blocks left with one name
     are numbered in the order they are created.
   - an outcome is named by a resource its measurement acts on (a fresh block's qubit when it has one, else the
     least) and the measurement's place there: the operations before its run, and how many of its kind and
     letter came before it in the run.  A read is resolved to the measurement that wrote the bits it reads (a
     serial merge's outcome is its last two record bits, a window's product j is bit j of its outcome band).
   The names decide only whether two stages are found the same: under any names that are unique in a stage, equal
   runs on every resource give a renaming of fresh blocks and outcomes that carries one stage to the other.

   A family merge (`* PROD j .. if MASK`) is one measurement: its fixed factors, and every member of its range
   under the letter `X if MASK at j`, the mask as text (a table of the program's input is not known here, and
   a letter under a condition commutes as the letter does). A loop of at most one trip on such a mask
   (`for g < MASK % 2`) is its body under that condition.

   A product whose factors all carry one record selector (`Z[..]^c[..]`: measured when the record is 1, the
   identity when it is 0) is the product under that record as a condition, as a merge under `when c[..]:` is.
   Two things about fresh blocks under conditions follow from what a condition means, and are applied to both
   stages before they are compared:
   - a block may be created under a guard when every operation on it is under that guard; whether its creation is
     under the guard is not compared (a block created and never used is nothing);
   - a block prepared in a product state (`prepare |+> -> LogicalAncilla[..)`) is as many qubits as it has labels,
     each prepared alone: a qubit that an operation names is a creation of its own, and one that none names is
     not compared (a pass may make the fresh qubits of several trips labels of one block);
   - a measurement on qubits of fresh blocks alone is under every condition that all the other operations on
     those qubits are under, when every reader of its outcome is under them too: where one of them fails, the
     qubits are as they were created, nothing else is acted on and nothing reads the outcome.
   So a fix-up written `when c: { x in |+>; M(P1 Z_x); M(X_x P2); M(Z_x); frames }` and the same with x created
   and read out outside the condition and the two products under the selector c are one list of operations.

   A window's products act at once, so they must share no operand. A product on labels the code's declared
   symmetry leaves out (the residual rows a window of such a code also measures) is left out of the comparison,
   and any other operation on such a label is refused. A call is a barrier: no operation moves across it, and
   the calls of the two stages must agree in name and in the arguments before the frame bases. `rv_database` is
   read as 0, which is checked on the calls of the file. A statement this check does not model, a loop bound or
   an operand that is not a literal after expansion, or a record band it cannot resolve the same way in both
   stages, refuses the gadget: nothing is passed by default. *)

open Gexpr
open Qec_ast
open Qec_shift

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun m -> raise (Unsupported m)) fmt

(* an operand before naming: a data qubit, or a qubit of a LogicalAncilla block (created in the unit: creation
   and block of its band; or not) *)
type operand =
  | OData of string * int * int
  | OFresh of int * int * int (* creation, block of its band, label *)
  | OOuter of string * int * int (* a LogicalAncilla block no statement of the unit creates *)

(* what an operation reads: an outcome of the unit, a source cell, or record bits nothing of the unit writes *)
type read =
  | ROut of int
  | RSrc of string
  | RRec of string
  | RIn of string (* a condition on the program's input, as text: no resource *)

type op = {
  kind : string; (* with its literal payload *)
  ops : (operand * string) list (* operand and role (the Pauli letter) *);
  reads : (read * bool) list (* what it reads, negated or not: selectors and enclosing guards *);
  writes : string option (* the source cell it stores into *);
  outcome : int option (* the outcome it defines *);
  barrier : int; (* the calls before it *)
  idle : bool;
}
(* a window's product on residual labels only *)

type run = {
  ops_ : op list;
  creations : (int * string) list;
  calls : string list;
  windows : int;
  products : int;
  idle_fresh :
    int list (* the creations that are prepared qubits on labels the declared symmetry leaves out *);
}

let lit_of env (e : idx) : int option =
  match try fold (subst_idx env e) with Refused _ -> e with Lit n -> Some n | _ -> None

let need what env e =
  match lit_of env e with
  | Some n -> n
  | None ->
      unsupported "%s `%s` is not a literal after expansion" what
        (pp (try fold (subst_idx env e) with Refused _ -> e))

(* a source cell's index: its terms (anything but the constant) and its constant; within a unit every cell of a
   register must have the same terms, so that two different names are two different cells *)
let cell_name env (r : Qppm_ast.creg) (i : idx) : string * string =
  let c, terms = Qec_surgery_certificate.block_form (try fold (subst_idx env i) with Refused _ -> i) in
  let t = String.concat " + " (List.map (fun (e, k) -> Printf.sprintf "%d*(%s)" k (pp e)) terms) in
  (Qppm_ast.creg_pretty r ^ "{" ^ t ^ "}", Printf.sprintf "%s[%s + %d]" (Qppm_ast.creg_pretty r) t c)

(* the logical operations of a unit body, in program order *)
let enumerate ?(frame_bases : string -> int list option = fun _ -> None) ~(residual : (string * int) list)
    (body : prog) : run =
  let out = ref [] and creations = ref [] and calls = ref [] and ncalls = ref 0 in
  let noutcomes = ref 0 and ncreations = ref 0 and windows = ref 0 and products = ref 0 in
  let lanc : (int, int * int) Hashtbl.t = Hashtbl.create 256 in
  (* block -> creation, block of its band *)
  let writers : (int * int, int) Hashtbl.t = Hashtbl.create 1024 in
  (* record band -> outcome *)
  let cell_terms : (string, string) Hashtbl.t = Hashtbl.create 4 in
  let seam = ref None in
  let stores = ref 0 and open_parities = ref 0 in
  let guarded : (int * (read * bool) list) list ref = ref [] in
  (* a creation under a guard, with its conditions *)
  (* a block prepared in a product state: its state and the conditions of its preparation; the creation of each of
     its labels an operation names; the creations of labels the declared symmetry leaves out *)
  let prepared : (int, string * (read * bool) list * int) Hashtbl.t = Hashtbl.create 256 in
  let qubits : (int * int * int, int) Hashtbl.t = Hashtbl.create 256 and preparations = ref 0 in
  let idle_creation : (int, unit) Hashtbl.t = Hashtbl.create 4 in
  let idle_label fam l = match List.assoc_opt fam residual with Some kc -> l >= kc | None -> false in
  let operand ?(selected = false) env (f : lfactor) : operand * string =
    let b = need "a block index" env f.patch and l = need "a logical index" env f.logical in
    let role sel = Qppm_ast.pkind_pretty f.lkind ^ sel in
    if f.lsel <> None && not selected then unsupported "a record-selected factor";
    if f.lfam = areg_pretty ALogical then
      match (Hashtbl.find_opt lanc b, Hashtbl.find_opt prepared b) with
      | Some (c, off), _ -> (OFresh (c, off, l), role "")
      | None, Some (kind, conds, gen) ->
          let c =
            match Hashtbl.find_opt qubits (b, l, gen) with
            | Some c -> c
            | None ->
                let c = !ncreations in
                incr ncreations;
                if conds <> [] then guarded := (c, conds) :: !guarded;
                if idle_label f.lfam l then Hashtbl.replace idle_creation c ();
                creations := (c, kind) :: !creations;
                Hashtbl.replace qubits (b, l, gen) c;
                c
          in
          (OFresh (c, 0, 0), role "")
      | None, None -> (OOuter (f.lfam, b, l), role "")
    else (OData (f.lfam, b, l), role "")
  in
  let text env e =
    pp
      (let e = subst_idx env e in
       try fold e with Refused _ -> e)
  in
  let cell env r i =
    let terms, name = cell_name env r i in
    let reg = Qppm_ast.creg_pretty r in
    (match Hashtbl.find_opt cell_terms reg with
    | Some t when t <> terms ->
        unsupported "source cells of `%s` with two symbolic bases (%s and %s)" reg t terms
    | _ -> Hashtbl.replace cell_terms reg terms);
    name
  in
  let rec read env (s : csel) : read * bool =
    match s with
    | SelNot t ->
        let r, n = read env t in
        (r, not n)
    | SelSrc (r, i) -> (RSrc (cell env r i), false)
    | SelSeam -> (
        match !seam with
        | Some o -> (ROut o, false)
        | None -> unsupported "a seam selector with no merge before it")
    | SelBits (reg, b, _) -> (
        let lo = need "a record band" env b.lo and hi = need "a record band" env b.hi in
        match (reg, Hashtbl.find_opt writers (lo, hi)) with
        | CRec, Some o -> (ROut o, false)
        | _ ->
            ( RRec (Printf.sprintf "%s[%d,%d)" (match reg with CRec -> "c" | CSyn -> "syndrome") lo hi),
              false ))
  in
  (* a product's operands and, when its factors all carry one selector, that selector as a condition *)
  let product env (t : ltarget) : (operand * string) list * (read * bool) list =
    match t with
    | f :: rest when f.lsel <> None ->
        if List.exists (fun (g : lfactor) -> g.lsel <> f.lsel) rest then
          unsupported "a product with factors under different selectors";
        (List.map (operand ~selected:true env) t, [ read env (Option.get f.lsel) ])
    | _ -> (List.map (operand env) t, [])
  in
  let emit ?(idle = false) ?writes ?outcome ~conds kind ops reads =
    out := { kind; ops; reads = reads @ conds; writes; outcome; barrier = !ncalls; idle } :: !out
  in
  let fresh_outcome bands =
    let o = !noutcomes in
    incr noutcomes;
    List.iter (fun b -> Hashtbl.replace writers b o) bands;
    o
  in
  let measure ?(idle = false) ~conds kind ops bands =
    let o = fresh_outcome bands in
    emit ~idle ~outcome:o ~conds kind ops [];
    o
  in
  (* A creation is not an operation of its own: a use is resolved to the last creation of its block before it, and
     the creation's kind is in the block's name, so a block used before it is created, or created in another
     state, has another name. *)
  let create ~conds env kind (b : band) =
    let lo = need "a LogicalAncilla band" env b.lo and hi = need "a LogicalAncilla band" env b.hi in
    let c = !ncreations in
    incr ncreations;
    if conds <> [] then guarded := (c, conds) :: !guarded;
    creations := (c, Printf.sprintf "%s x%d" kind (hi - lo)) :: !creations;
    for i = lo to hi - 1 do
      Hashtbl.remove prepared i;
      Hashtbl.replace lanc i (c, i - lo)
    done
  in
  let prepare ~conds env kind (b : band) =
    let lo = need "a LogicalAncilla band" env b.lo and hi = need "a LogicalAncilla band" env b.hi in
    incr preparations;
    for i = lo to hi - 1 do
      Hashtbl.remove lanc i;
      Hashtbl.replace prepared i (kind, conds, !preparations)
    done
  in
  let stmt ~conds env (s : stmt) =
    match s with
    | Alloc _ | PrepPlus _ | Request _ | Release | Decode _ | Extract _ | Split _ | ExtractSurgery _
    | SplitSurgery _ ->
        ()
    | MergeOp (t, Some m) when m.mfan = None ->
        let hi = need "a merge's record band" env m.mout.hi in
        let ops, under = product env t in
        seam := Some (measure ~conds:(conds @ under) "measure" ops [ (hi - 2, hi) ])
    | MergeOp (t, Some ({ mfan = Some fn; _ } as m)) ->
        if fn.frec <> None then unsupported "a family merge selected by records";
        let hi = need "a merge's record band" env m.mout.hi in
        let a = need "a family bound" env fn.flo and b = need "a family bound" env fn.fhi in
        let outer = List.remove_assoc fn.fbinder env in
        let members =
          List.init
            (max 0 (b - a))
            (fun i ->
              let at = (fn.fbinder, Lit (a + i)) :: outer in
              let x, role = operand at fn.ffactor in
              (x, role ^ " if " ^ text at fn.fmask))
        in
        let all = List.map (operand env) t @ members in
        let seen = Hashtbl.create 64 in
        List.iter
          (fun (o, _) ->
            if Hashtbl.mem seen o then unsupported "a family merge names an operand twice";
            Hashtbl.replace seen o ())
          all;
        seam := Some (measure ~conds "measure" all [ (hi - 2, hi) ])
    | MergeOp _ -> unsupported "a merge without its block"
    | Surgery x ->
        incr windows;
        let lo = need "a window's outcome band" env x.sout.lo in
        let family =
          match x.pfam with
          | None -> []
          | Some (v, flo, fhi, t) ->
              let a = need "a family bound" env flo and b = need "a family bound" env fhi in
              List.init (max 0 (b - a)) (fun i -> ((v, Lit (a + i)) :: env, t))
        in
        let all = List.map (fun t -> (env, t)) x.products @ family in
        let seen = Hashtbl.create 64 in
        List.iteri
          (fun j (env', t) ->
            let ops, under = product env' t in
            List.iter
              (fun (o, _) ->
                if Hashtbl.mem seen o then
                  unsupported "window `%s`: two of its products share an operand" x.wname;
                Hashtbl.replace seen o ())
              ops;
            let idle =
              ops <> []
              && List.for_all
                   (fun (o, _) ->
                     match o with
                     | OData (f, _, l) | OOuter (f, _, l) -> idle_label f l
                     | OFresh (c, _, l) -> idle_label (areg_pretty ALogical) l || Hashtbl.mem idle_creation c)
                   ops
            in
            incr products;
            ignore (measure ~idle ~conds:(conds @ under) "measure" ops [ (lo + j, lo + j + 1) ]))
          all
    | Magic (k, n, Some b) ->
        create ~conds env (Printf.sprintf "%d %s" (need "a magic count" env n) (Qec_print.magic_pretty k)) b
    | Magic (_, _, None) -> unsupported "a magic state without a destination"
    | PrepState (p, (PFresh b | PFreshOf (_, b))) -> prepare ~conds env (Qec_print.pstate_pretty p) b
    | PrepState (p, PLogical f) ->
        emit ~conds ("prepare " ^ Qec_print.pstate_pretty p) [ (fst (operand env f), "reset") ] []
    | Frame t -> emit ~conds "frame" (List.map (operand env) t) []
    | CondFrame (ss, t) -> emit ~conds "frame" (List.map (operand env) t) (List.map (read env) ss)
    | CondMerge (ss, a, b) ->
        let o = fresh_outcome [] in
        seam := Some o;
        emit ~outcome:o ~conds "selective merge"
          (List.map
             (fun f ->
               let x, r = operand env f in
               (x, "first " ^ r))
             a
          @ List.map
              (fun f ->
                let x, r = operand env f in
                (x, "second " ^ r))
              b)
          (List.map (read env) ss)
    | MeasLogical (f, b) ->
        let lo = need "a readout band" env b.lo and hi = need "a readout band" env b.hi in
        ignore (measure ~conds "read out" [ operand env f ] [ (lo, hi) ])
    | StoreSrc (r, i, sel) ->
        incr stores;
        emit ~writes:(cell env r i) ~conds "store" [] [ read env sel ]
    | ParityRec (v, n, m, ss, b) -> (
        (* a parity of source cells is a classical operation with an outcome of its own: it acts on its record band,
           and its mask and what its selectors read over its range are part of what it is.  Over a literal range
           every cell it reads is a read; over a symbolic one (a word width left a formal) the range and the
           selectors are in its name, and the unit must not store into the source register (checked after the walk),
           so no store can have moved across it *)
        let lo = need "a parity's band" env b.lo
        and hi = need "a parity's band" env b.hi in
        let env' = List.remove_assoc v env in
        let text = text env' in
        if List.exists (function SelSrc _ -> false | _ -> true) ss then
          unsupported "a record parity over records";
        let o = fresh_outcome [ (lo, hi) ] in
        match lit_of env n with
        | Some count ->
            let reads = List.concat (List.init count (fun i -> List.map (read ((v, Lit i) :: env')) ss)) in
            emit ~outcome:o ~conds ("parity " ^ text m) [ (OOuter ("c", lo, hi - lo), "written") ] reads
        | None ->
            incr open_parities;
            let cells =
              String.concat " "
                (List.map
                   (function
                     | SelSrc (r, i) -> Printf.sprintf "%s[%s]" (Qppm_ast.creg_pretty r) (text i) | _ -> "")
                   ss)
            in
            emit ~outcome:o ~conds
              (Printf.sprintf "parity over %s < %s of %s and %s" v (text n) cells (text m))
              [ (OOuter ("c", lo, hi - lo), "written") ]
              [])
    | PpmRot _ -> unsupported "a rotation"
    | Transversal _ | TransversalFan _ -> unsupported "a transversal gate"
    | CatMeasure _ -> unsupported "a cat-state measurement"
    | CliffordFrame _ -> unsupported "a run-time Clifford frame"
    | MergeBatch _ -> unsupported "a merge batch"
  in
  let rec walk ~conds env (p : prog) =
    match p with
    | Skip -> ()
    | Stmt s -> stmt ~conds env s
    | Seq (a, b) ->
        walk ~conds env a;
        walk ~conds env b
    | Guard (ss, b) -> walk ~conds:(conds @ List.map (read env) ss) env b
    | ForRange (v, lo, hi, b) -> (
        let outer = List.remove_assoc v env in
        match (lit_of env lo, lit_of env hi, try fold (subst_idx env hi) with Refused _ -> hi) with
        | Some 0, None, (Mod (_, Lit 2) as bound) ->
            (* at most one trip, taken when the bound is 1: the body under that condition *)
            walk ~conds:(conds @ [ (RIn (text env bound), false) ]) ((v, Lit 0) :: outer) b
        | _ ->
            let l = need "a loop bound" env lo and h = need "a loop bound" env hi in
            for x = l to h - 1 do
              walk ~conds ((v, Lit x) :: outer) b
            done)
    | Call (name, args) ->
        (* the arguments but the four frame bases: by the callee's formals when the file is at hand ([compare_files]);
           else the arguments before the last four *)
        let n = List.length args in
        let shown =
          match frame_bases name with
          | Some hidden -> List.filteri (fun i _ -> not (List.mem i hidden)) args
          | None -> List.filteri (fun i _ -> i < n - 4) args
        in
        calls :=
          Printf.sprintf "%s(%s)" name
            (String.concat ", "
               (List.map (fun a -> pp (try fold (subst_idx env a) with Refused _ -> a)) shown))
          :: !calls;
        incr ncalls
  in
  walk ~conds:[] [ (data_base_formal, Lit 0) ] body;
  if !stores > 0 && !open_parities > 0 then
    unsupported "a record parity over a symbolic range in a unit that stores into the source register";
  (* fresh blocks under conditions (the header): the operations on each fresh qubit, and the readers of each outcome *)
  let ops = Array.of_list (List.rev !out) in
  let on : (int * int * int, int list) Hashtbl.t = Hashtbl.create 256
  and readers : (int, int list) Hashtbl.t = Hashtbl.create 256 in
  Array.iteri
    (fun i (o : op) ->
      List.iter
        (function
          | OFresh (c, b, l), _ ->
              Hashtbl.replace on (c, b, l) (i :: Option.value ~default:[] (Hashtbl.find_opt on (c, b, l)))
          | _ -> ())
        o.ops;
      List.iter
        (function
          | ROut x, _ -> Hashtbl.replace readers x (i :: Option.value ~default:[] (Hashtbl.find_opt readers x))
          | _ -> ())
        o.reads)
    ops;
  Array.iteri
    (fun i (o : op) ->
      let qubits = List.filter_map (function OFresh (c, b, l), _ -> Some (c, b, l) | _ -> None) o.ops in
      if (o.kind = "measure" || o.kind = "read out") && o.ops <> [] && List.length qubits = List.length o.ops
      then begin
        let others =
          List.sort_uniq compare
            (List.filter (fun j -> j <> i) (List.concat_map (fun q -> Hashtbl.find on q) qubits))
        in
        match others with
        | [] -> ()
        | j :: rest ->
            let common =
              List.filter (fun r -> List.for_all (fun k -> List.mem r ops.(k).reads) rest) ops.(j).reads
            in
            let missing = List.filter (fun r -> not (List.mem r o.reads)) common in
            let read_under =
              match o.outcome with
              | Some x ->
                  List.for_all
                    (fun k -> List.for_all (fun r -> List.mem r ops.(k).reads) missing)
                    (Option.value ~default:[] (Hashtbl.find_opt readers x))
              | None -> true
            in
            if missing <> [] && read_under then ops.(i) <- { o with reads = o.reads @ missing }
      end)
    ops;
  List.iter
    (fun (c, conds) ->
      Hashtbl.iter
        (fun (c', _, _) users ->
          if c' = c then
            List.iter
              (fun k ->
                if not (List.for_all (fun r -> List.mem r ops.(k).reads) conds) then
                  unsupported "a fresh block created under a guard is used outside it")
              users)
        on)
    !guarded;
  {
    ops_ = Array.to_list ops;
    creations = List.rev !creations;
    calls = List.rev !calls;
    windows = !windows;
    products = !products;
    idle_fresh = Hashtbl.fold (fun c () acc -> c :: acc) idle_creation [];
  }

(* a resource under its canonical name *)
let data_name f b l = Printf.sprintf "%s[%d][%d]" f b l

(* The letter by which an operation acts on an operand, when it is a measured product or a frame: two such
   operations commute on a resource where their letters are the same (a member of a family merge has its letter
   under a condition, `X if ..`, and commutes as X does). *)
let pauli_letter (o : op) (role : string) : char option =
  if (o.kind = "measure" || o.kind = "frame") && role <> "" then
    match role.[0] with ('X' | 'Y' | 'Z') as c -> Some c | _ -> None
  else None

(* The place of an operation on a resource: the operations before its run, and how many of its signature (its
   kind and letter) came before it in the run.  Two stages that differ on a resource only by the order inside a
   run give every operation the same place, as long as the operations of one signature keep their order. *)
type place = {
  mutable total : int;
  mutable letter : char option;
  mutable start : int;
  mutable first : string option;
  mutable more : (string, int) Hashtbl.t option;
}

let rank (p : place) s =
  match (p.more, p.first) with
  | Some h, _ -> Option.value ~default:0 (Hashtbl.find_opt h s)
  | None, Some f when f = s -> 1
  | None, _ -> 0

let peek (places : (string, place) Hashtbl.t) x letter s =
  match Hashtbl.find_opt places x with
  | None -> (0, 0)
  | Some p -> if letter = None || p.letter <> letter then (p.total, 0) else (p.start, rank p s)

let step (places : (string, place) Hashtbl.t) x letter s =
  let p =
    match Hashtbl.find_opt places x with
    | Some p -> p
    | None ->
        let p = { total = 0; letter = None; start = 0; first = None; more = None } in
        Hashtbl.replace places x p;
        p
  in
  if letter = None || p.letter <> letter then begin
    p.start <- p.total;
    p.letter <- letter;
    p.first <- None;
    p.more <- None
  end;
  let k = rank p s in
  (match (p.more, p.first) with
  | Some h, _ -> Hashtbl.replace h s (k + 1)
  | None, None -> p.first <- Some s
  | None, Some f ->
      let h = Hashtbl.create 8 in
      Hashtbl.replace h f 1;
      Hashtbl.replace h s (k + 1);
      p.more <- Some h);
  p.total <- p.total + 1;
  (p.start, k)

(* a long list of operands under one digest *)
let brief (parts : string list) =
  if List.length parts <= 16 then String.concat " " parts
  else
    Printf.sprintf "%s .. %d operands {%s}" (List.hd parts) (List.length parts)
      (Digest.to_hex (Digest.string (String.concat " " parts)))

(* The operations on each resource under canonical names, as runs, latest first: a run is the operations that
   follow one another on the resource with one Pauli letter (any other operation is a run of its own). *)
let histories (r : run) : (string, (char option * string list) list) Hashtbl.t =
  let ops = List.filter (fun o -> not o.idle) r.ops_ in
  (* The creations' names.  First, the operations that pair one of a creation's blocks with a data qubit: their
     kind and letters, the qubit, and the operations before the run they are in on it (not their place inside the
     run, which a cut loop changes for the measurements of one letter on a shared control).  Then, while that
     tells more creations apart, the operations a creation shares with other creations, under those creations'
     names (the two ancillas of a fix-up: one meets a control every trip measures, the other its own target).
     Creations left with one name are numbered in the order they are created. *)
  let count : (string, place) Hashtbl.t = Hashtbl.create 1024 in
  let pairs : (int, string list) Hashtbl.t = Hashtbl.create 256 in
  let shared = ref [] in
  List.iter
    (fun o ->
      let datas =
        List.filter_map
          (fun (x, role) -> match x with OData (f, b, l) -> Some (data_name f b l, role) | _ -> None)
          o.ops
      in
      let at =
        List.map
          (fun (d, role) ->
            let start, _ = step count d (pauli_letter o role) (o.kind ^ " " ^ role) in
            Printf.sprintf "%s %s#%d" role d start)
          datas
      in
      let fresh =
        List.filter_map
          (fun (x, role) -> match x with OFresh (c, off, l) -> Some (c, off, l, role) | _ -> None)
          o.ops
      in
      if at <> [] && fresh <> [] then begin
        let at = brief at in
        List.iter
          (fun (c, off, l, role) ->
            Hashtbl.replace pairs c
              (Printf.sprintf "%s: %d.%d %s with %s" o.kind off l role at
              :: Option.value ~default:[] (Hashtbl.find_opt pairs c)))
          fresh
      end;
      if List.length (List.sort_uniq compare (List.map (fun (c, _, _, _) -> c) fresh)) > 1 then
        shared := (o.kind, fresh) :: !shared)
    ops;
  let digest l = Digest.to_hex (Digest.string (String.concat "\n" (List.sort compare l))) in
  let names : (int, string) Hashtbl.t = Hashtbl.create 256 in
  List.iter
    (fun (c, kind) ->
      Hashtbl.replace names c
        (Printf.sprintf "%s {%s}" kind (digest (Option.value ~default:[] (Hashtbl.find_opt pairs c)))))
    r.creations;
  let distinct () =
    let t = Hashtbl.create 256 in
    Hashtbl.iter (fun _ n -> Hashtbl.replace t n ()) names;
    Hashtbl.length t
  in
  let rec refine rounds told =
    if rounds > 0 && told < List.length r.creations then begin
      let beside : (int, string list) Hashtbl.t = Hashtbl.create 256 in
      List.iter
        (fun (kind, fresh) ->
          List.iter
            (fun (c, off, l, role) ->
              let others =
                List.filter_map
                  (fun (c', off', l', role') ->
                    if c' = c then None
                    else Some (Printf.sprintf "%s .%d[%d] %s" (Hashtbl.find names c') off' l' role'))
                  fresh
              in
              Hashtbl.replace beside c
                (Printf.sprintf "%s: %d.%d %s beside %s" kind off l role
                   (String.concat " " (List.sort compare others))
                :: Option.value ~default:[] (Hashtbl.find_opt beside c)))
            fresh)
        !shared;
      let next =
        List.map
          (fun (c, kind) ->
            ( c,
              match Hashtbl.find_opt beside c with
              | Some l -> Printf.sprintf "%s {%s}" kind (digest (Hashtbl.find names c :: l))
              | None -> Hashtbl.find names c ))
          r.creations
      in
      List.iter (fun (c, n) -> Hashtbl.replace names c n) next;
      let now = distinct () in
      if now > told then refine (rounds - 1) now
    end
  in
  refine 8 (distinct ());
  let seen : (string, int) Hashtbl.t = Hashtbl.create 256
  and many : (string, int) Hashtbl.t = Hashtbl.create 256 in
  List.iter
    (fun (c, _) ->
      let n = Hashtbl.find names c in
      Hashtbl.replace many n (1 + Option.value ~default:0 (Hashtbl.find_opt many n)))
    r.creations;
  List.iter
    (fun (c, _) ->
      let n = Hashtbl.find names c in
      if Hashtbl.find many n > 1 then begin
        let k = Option.value ~default:0 (Hashtbl.find_opt seen n) in
        Hashtbl.replace seen n (k + 1);
        Hashtbl.replace names c (Printf.sprintf "%s #%d" n k)
      end)
    r.creations;
  let operand = function
    | OData (f, b, l) -> data_name f b l
    | OFresh (c, off, l) -> Printf.sprintf "fresh %s .%d[%d]" (Hashtbl.find names c) off l
    | OOuter (f, b, l) -> Printf.sprintf "outer %s[%d][%d]" f b l
  in
  let hist : (string, (char option * string list) list) Hashtbl.t = Hashtbl.create 4096 in
  let places : (string, place) Hashtbl.t = Hashtbl.create 4096 in
  let push x letter text s =
    ignore (step places x letter s);
    Hashtbl.replace hist x
      (match Hashtbl.find_opt hist x with
      | Some ((l, items) :: rest) when letter <> None && l = letter -> (l, text :: items) :: rest
      | Some runs -> (letter, [ text ]) :: runs
      | None -> [ (letter, [ text ]) ])
  in
  (* every fresh block is a resource, used or not *)
  List.iter (fun (c, _) -> push ("fresh " ^ Hashtbl.find names c) None "created" "created") r.creations;
  let outcomes : (int, string) Hashtbl.t = Hashtbl.create 1024 in
  List.iter
    (fun o ->
      let named = List.sort compare (List.map (fun (x, role) -> (operand x, role)) o.ops) in
      (* a condition on the input is in the operation's text and is no resource: nothing writes it *)
      let reads =
        List.sort compare
          (List.map
             (fun (rd, neg) ->
               ( (match rd with
                 | ROut i -> (
                     match Hashtbl.find_opt outcomes i with
                     | Some n -> n
                     | None -> unsupported "a read of an outcome before its measurement")
                 | RSrc c -> "source " ^ c
                 | RRec b -> "records " ^ b
                 | RIn c -> "input " ^ c),
                 neg,
                 match rd with RIn _ -> false | _ -> true ))
             o.reads)
      in
      let text =
        Printf.sprintf "@%d %s %s%s%s" o.barrier o.kind
          (brief (List.map (fun (x, role) -> role ^ ":" ^ x) named))
          (if reads = [] then ""
           else
             " reading "
             ^ String.concat " " (List.map (fun (x, neg, _) -> (if neg then "not " else "") ^ x) reads))
          (match o.writes with Some c -> " into source " ^ c | None -> "")
      in
      (* the operands, each once, with the operation's letter and signature there *)
      let operands =
        List.fold_left
          (fun acc (x, role) ->
            let l = pauli_letter o role and s = o.kind ^ " " ^ role in
            match acc with
            | (x', l', s') :: rest when x' = x -> (x, (if l = l' then l else None), s' ^ " " ^ role) :: rest
            | _ -> (x, l, s) :: acc)
          [] named
      in
      let held = List.filter_map (fun (x, _, resource) -> if resource then Some x else None) reads in
      let own =
        match o.outcome with
        | None -> []
        | Some i ->
            (* on a fresh operand when it has one: a data qubit may hold other measurements of its kind and letter
               in the same run, in an order a cut loop changes *)
            let least = List.rev operands in
            let is_fresh (x, _, _) = String.length x > 6 && String.sub x 0 6 = "fresh " in
            let anchor, letter, s =
              match (List.filter is_fresh least, least, held) with
              | a :: _, _, _ | [], a :: _, _ -> a
              | [], [], x :: _ -> (x, None, o.kind)
              | [], [], [] -> unsupported "a measurement of nothing"
            in
            let start, k = peek places anchor letter s in
            let name =
              if letter = None then Printf.sprintf "outcome of %s#%d" anchor start
              else Printf.sprintf "outcome of %s#%d.%d %s" anchor start k s
            in
            Hashtbl.replace outcomes i name;
            [ name ]
      in
      List.iter (fun (x, l, s) -> push x l text s) operands;
      List.iter
        (fun x -> push x None text o.kind)
        (List.sort_uniq compare (held @ own @ match o.writes with Some c -> [ "source " ^ c ] | None -> [])))
    ops;
  hist

type verdict = {
  unit_name : string;
  serial_ops : int;
  windowed_ops : int;
  windows_ : int;
  products_ : int;
  resources : int;
  result : (unit, string) result;
}

(* the labels a code's declared symmetry leaves out, per family of the program *)
let residual_of (f : qec_file) : (string * int) list =
  List.filter_map
    (function
      | FFam (code, _, fam) ->
          List.find_map
            (function
              | SSym y when String.lowercase_ascii y.ycode = String.lowercase_ascii code ->
                  Some (fam, y.ystride * y.yorder)
              | _ -> None)
            f.fsurgery
      | FIdx _ -> None)
    f.prog_formals

(* every call passes the data base through, or 0, and the program passes 0 *)
let database_zero (f : qec_file) : bool =
  let pos = Hashtbl.create 64 in
  List.iter
    (fun (g : gadget) ->
      let names = List.filter_map (function FIdx x -> Some x | _ -> None) g.gformals in
      List.iteri (fun i x -> if x = data_base_formal then Hashtbl.replace pos g.gname i) names)
    f.gadgets;
  let ok = ref true in
  let rec walk inside (p : prog) =
    match p with
    | Call (n, args) -> (
        match Hashtbl.find_opt pos n with
        | Some i -> (
            match Option.map fold (List.nth_opt args i) with
            | Some (Lit 0) -> ()
            | Some (Var v) when inside && v = data_base_formal -> ()
            | _ -> ok := false)
        | None -> ())
    | Seq (a, b) ->
        walk inside a;
        walk inside b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk inside b
    | Skip | Stmt _ -> ()
  in
  walk false f.body;
  List.iter (fun (g : gadget) -> walk true g.gbody) f.gadgets;
  !ok

let rec has_window (p : prog) : bool =
  match p with
  | Stmt (Surgery _) -> true
  | Seq (a, b) -> has_window a || has_window b
  | ForRange (_, _, _, b) | Guard (_, b) -> has_window b
  | Skip | Stmt _ | Call _ -> false

(* a serial operation on a residual label, or a windowed one outside a window's idle products *)
let residual_operation ~(residual : (string * int) list) (r : run) : string option =
  let idle_label fam l = match List.assoc_opt fam residual with Some kc -> l >= kc | None -> false in
  List.find_map
    (fun o ->
      if o.idle then None
      else
        List.find_map
          (fun (x, _) ->
            match x with
            | (OData (f, b, l) | OOuter (f, b, l)) when idle_label f l ->
                Some (Printf.sprintf "%s on %s[%d][%d]" o.kind f b l)
            | OFresh (_, _, l) when idle_label (areg_pretty ALogical) l ->
                Some (Printf.sprintf "%s on label %d of a fresh block" o.kind l)
            | OFresh (c, _, _) when List.mem c r.idle_fresh ->
                Some (Printf.sprintf "%s on a residual label of a prepared block" o.kind)
            | _ -> None)
          o.ops)
    r.ops_

let compare_bodies ?frame_bases ~(residual : (string * int) list) ~(name : string) (serial : prog)
    (windowed : prog) : verdict =
  let blank =
    {
      unit_name = name;
      serial_ops = 0;
      windowed_ops = 0;
      windows_ = 0;
      products_ = 0;
      resources = 0;
      result = Ok ();
    }
  in
  let bases side = Option.map (fun f -> f side) frame_bases in
  (* one stage at a time: the serial stage's operations are dropped once its histories are built (a table write of
     1,024 words is four million operations a stage) *)
  let stage side body =
    let r = enumerate ?frame_bases:(bases side) ~residual body in
    let ops = List.length (List.filter (fun o -> not o.idle) r.ops_) in
    ( ops,
      r.calls,
      r.windows,
      r.products,
      residual_operation ~residual r,
      try Ok (histories r) with Unsupported m -> Error m )
  in
  match stage `Serial serial with
  | exception Unsupported m -> { blank with result = Error ("not compared: " ^ m) }
  | serial_ops, s_calls, _, _, s_residual, hs -> (
      match stage `Windowed windowed with
      | exception Unsupported m -> { blank with result = Error ("not compared: " ^ m) }
      | windowed_ops, w_calls, windows_, products_, w_residual, hw -> (
          let counted = { blank with serial_ops; windowed_ops; windows_; products_ } in
          match (s_residual, w_residual) with
          | Some m, _ -> { counted with result = Error ("the serial stage acts on a residual label: " ^ m) }
          | None, Some m ->
              {
                counted with
                result =
                  Error ("the windowed stage acts on a residual label outside a window's own rows: " ^ m);
              }
          | None, None -> (
              if s_calls <> w_calls then
                {
                  counted with
                  result =
                    Error
                      (Printf.sprintf "the calls differ (%d and %d)" (List.length s_calls)
                         (List.length w_calls));
                }
              else
                match (hs, hw) with
                | Error m, _ | _, Error m -> { counted with result = Error ("not compared: " ^ m) }
                | Ok hs, Ok hw ->
                    let keys h = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) h []) in
                    let ks = keys hs and kw = keys hw in
                    (* the runs of a resource in order, each run's operations sorted *)
                    let runs h k =
                      List.rev_map
                        (fun (l, items) -> (l, List.sort compare items))
                        (Option.value ~default:[] (Hashtbl.find_opt h k))
                    in
                    let differ =
                      List.find_map
                        (fun k ->
                          let a = runs hs k and b = runs hw k in
                          if a = b then None
                          else
                            let flat = List.concat_map snd in
                            let rec first i = function
                              | x :: xs, y :: ys ->
                                  if x = y then first (i + 1) (xs, ys)
                                  else
                                    Printf.sprintf
                                      "operation %d is `%s` in the serial stage and `%s` in the windowed one"
                                      i x y
                              | x :: _, [] ->
                                  Printf.sprintf "operation %d, `%s`, is missing in the windowed stage" i x
                              | [], y :: _ ->
                                  Printf.sprintf "operation %d, `%s`, is not in the serial stage" i y
                              | [], [] ->
                                  "the same operations in other runs: an operation between two of one letter"
                            in
                            Some (Printf.sprintf "on %s: %s" k (first 0 (flat a, flat b))))
                        (List.sort_uniq compare (ks @ kw))
                    in
                    {
                      counted with
                      resources = List.length ks;
                      result = (match differ with Some m -> Error m | None -> Ok ());
                    })))

(** Every gadget of [windowed] that holds a window, and the program body if it does, against the gadget of
    that name in [serial]. The serial file is the same source lowered with the same options less the window
    pass. *)
let compare_files ~(serial : qec_file) ~(windowed : qec_file) : (verdict list, string) result =
  if not (database_zero serial && database_zero windowed) then
    Error "a call passes a data base other than its own or 0"
  else
    let residual = residual_of windowed in
    (* the positions of a gadget's frame bases among its formals: a call's arguments there are where its callee's
       bands start, which a callee with windows moves *)
    let bases (f : qec_file) =
      let t = Hashtbl.create 64 in
      List.iter
        (fun (g : gadget) ->
          Hashtbl.replace t g.gname
            (List.concat
               (List.mapi
                  (fun i -> function
                    | FIdx x
                      when List.mem x [ anc_base_formal; lanc_base_formal; syn_base_formal; rec_base_formal ]
                      ->
                        [ i ]
                    | _ -> [])
                  g.gformals)))
        f.gadgets;
      Hashtbl.find_opt t
    in
    let serial_bases = bases serial and windowed_bases = bases windowed in
    let frame_bases = function `Serial -> serial_bases | `Windowed -> windowed_bases in
    let body name =
      if name = "program" then Some serial.body
      else
        Option.map
          (fun (g : gadget) -> g.gbody)
          (List.find_opt (fun (g : gadget) -> g.gname = name) serial.gadgets)
    in
    let one name w =
      match body name with
      | None ->
          {
            unit_name = name;
            serial_ops = 0;
            windowed_ops = 0;
            windows_ = 0;
            products_ = 0;
            resources = 0;
            result = Error "no gadget of this name in the serial stage";
          }
      | Some s -> compare_bodies ~frame_bases ~residual ~name s w
    in
    Ok
      (List.filter_map
         (fun (g : gadget) -> if has_window g.gbody then Some (one g.gname g.gbody) else None)
         windowed.gadgets
      @ if has_window windowed.body then [ one "program" windowed.body ] else [])
