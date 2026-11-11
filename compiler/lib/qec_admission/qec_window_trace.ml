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

   Names that the two stages do not share are made canonical first:
   - a fresh LogicalAncilla block (the pass moves port blocks into a band of its own) is named by how it was
     created and by the operations that pair a block of its band with a data qubit: their letters, the data
     qubit, and how many operations acted on that qubit before. A block never paired with a data qubit is named
     by the order of its creation among such blocks. Two creations with one name are refused.
   - an outcome is named by the least resource its measurement acts on and the number of operations on that
     resource before it; a read is resolved to the measurement that wrote the bits it reads (a serial merge's
     outcome is its last two record bits, a window's product j is bit j of its outcome band).

   A window's products act at once, so they must share no operand. A product on labels the code's declared
   symmetry leaves out (the residual rows a window of such a code also measures) is left out of the comparison,
   and any other operation on such a label is refused. A call is a barrier: no operation moves across it, and
   the calls of the two stages must agree in name and in the arguments before the frame bases. `rv_database` is
   read as 0, which is checked on the calls of the file. A statement this check does not model, a loop bound or
   an operand that is not a literal after expansion, or a record band it cannot resolve the same way in both
   stages, refuses the gadget: nothing is passed by default. *)

open Gexpr
open Qec_ast

exception Unsupported of string
let unsupported fmt = Printf.ksprintf (fun m -> raise (Unsupported m)) fmt

(* an operand before naming: a data qubit, or a qubit of a LogicalAncilla block (created in the unit: creation
   and block of its band; or not) *)
type operand =
  | OData of string * int * int
  | OFresh of int * int * int          (* creation, block of its band, label *)
  | OOuter of string * int * int       (* a LogicalAncilla block no statement of the unit creates *)

(* what an operation reads: an outcome of the unit, a source cell, or record bits nothing of the unit writes *)
type read = ROut of int | RSrc of string | RRec of string

type op =
  { kind : string                        (* with its literal payload *)
  ; ops : (operand * string) list        (* operand and role (the Pauli letter) *)
  ; reads : (read * bool) list           (* what it reads, negated or not: selectors and enclosing guards *)
  ; writes : string option               (* the source cell it stores into *)
  ; outcome : int option                 (* the outcome it defines *)
  ; barrier : int                        (* the calls before it *)
  ; idle : bool }                        (* a window's product on residual labels only *)

type run = { ops_ : op list; creations : (int * string) list; calls : string list; windows : int; products : int }

let lit_of env (e : idx) : int option = match (try fold (subst_idx env e) with Refused _ -> e) with Lit n -> Some n | _ -> None
let need what env e = match lit_of env e with
  | Some n -> n
  | None -> unsupported "%s `%s` is not a literal after expansion" what (pp (try fold (subst_idx env e) with Refused _ -> e))

(* a source cell's index: its terms (anything but the constant) and its constant; within a unit every cell of a
   register must have the same terms, so that two different names are two different cells *)
let cell_name env (r : Qppm_ast.creg) (i : idx) : string * string =
  let c, terms = Qec_surgery_certificate.block_form (try fold (subst_idx env i) with Refused _ -> i) in
  let t = String.concat " + " (List.map (fun (e, k) -> Printf.sprintf "%d*(%s)" k (pp e)) terms) in
  (Qppm_ast.creg_pretty r ^ "{" ^ t ^ "}", Printf.sprintf "%s[%s + %d]" (Qppm_ast.creg_pretty r) t c)

(* the logical operations of a unit body, in program order *)
let enumerate ~(residual : (string * int) list) (body : prog) : run =
  let out = ref [] and creations = ref [] and calls = ref [] and ncalls = ref 0 in
  let noutcomes = ref 0 and ncreations = ref 0 and windows = ref 0 and products = ref 0 in
  let lanc : (int, int * int) Hashtbl.t = Hashtbl.create 256 in         (* block -> creation, block of its band *)
  let writers : (int * int, int) Hashtbl.t = Hashtbl.create 1024 in     (* record band -> outcome *)
  let cell_terms : (string, string) Hashtbl.t = Hashtbl.create 4 in
  let seam = ref None in
  let stores = ref 0 and open_parities = ref 0 in
  let idle_label fam l = match List.assoc_opt fam residual with Some kc -> l >= kc | None -> false in
  let operand env (f : lfactor) : operand * string =
    let b = need "a block index" env f.patch and l = need "a logical index" env f.logical in
    let role sel = Qppm_ast.pkind_pretty f.lkind ^ sel in
    if f.lsel <> None then unsupported "a record-selected factor";
    if f.lfam = areg_pretty ALogical then
      (match Hashtbl.find_opt lanc b with
       | Some (c, off) -> (OFresh (c, off, l), role "")
       | None -> (OOuter (f.lfam, b, l), role ""))
    else (OData (f.lfam, b, l), role "") in
  let cell env r i =
    let terms, name = cell_name env r i in
    let reg = Qppm_ast.creg_pretty r in
    (match Hashtbl.find_opt cell_terms reg with
     | Some t when t <> terms -> unsupported "source cells of `%s` with two symbolic bases (%s and %s)" reg t terms
     | _ -> Hashtbl.replace cell_terms reg terms);
    name in
  let rec read env (s : csel) : read * bool = match s with
    | SelNot t -> let r, n = read env t in (r, not n)
    | SelSrc (r, i) -> (RSrc (cell env r i), false)
    | SelSeam -> (match !seam with Some o -> (ROut o, false) | None -> unsupported "a seam selector with no merge before it")
    | SelBits (reg, b, _) ->
        let lo = need "a record band" env b.lo and hi = need "a record band" env b.hi in
        (match reg, Hashtbl.find_opt writers (lo, hi) with
         | CRec, Some o -> (ROut o, false)
         | _ -> (RRec (Printf.sprintf "%s[%d,%d)" (match reg with CRec -> "c" | CSyn -> "syndrome") lo hi), false)) in
  let emit ?(idle = false) ?writes ?outcome ~conds kind ops reads =
    out := { kind; ops; reads = reads @ conds; writes; outcome; barrier = !ncalls; idle } :: !out in
  let fresh_outcome bands = let o = !noutcomes in incr noutcomes; List.iter (fun b -> Hashtbl.replace writers b o) bands; o in
  let measure ?(idle = false) ~conds kind ops bands =
    let o = fresh_outcome bands in
    emit ~idle ~outcome:o ~conds kind ops []; o in
  (* A creation is not an operation of its own: a use is resolved to the last creation of its block before it, and
     the creation's kind is in the block's name, so a block used before it is created, or created in another
     state, has another name. *)
  let create ~conds env kind (b : band) =
    if conds <> [] then unsupported "a fresh block created under a guard";
    let lo = need "a LogicalAncilla band" env b.lo and hi = need "a LogicalAncilla band" env b.hi in
    let c = !ncreations in incr ncreations;
    creations := (c, Printf.sprintf "%s x%d" kind (hi - lo)) :: !creations;
    for i = lo to hi - 1 do Hashtbl.replace lanc i (c, i - lo) done in
  let stmt ~conds env (s : stmt) = match s with
    | Alloc _ | PrepPlus _ | Request _ | Release | Decode _ | Extract _ | Split _ | ExtractSurgery _ | SplitSurgery _ -> ()
    | MergeOp (t, Some m) when m.mfan = None ->
        let hi = need "a merge's record band" env m.mout.hi in
        seam := Some (measure ~conds "measure" (List.map (operand env) t) [ (hi - 2, hi) ])
    | MergeOp _ -> unsupported "a merge without its block, or with a fan"
    | Surgery x ->
        incr windows;
        let lo = need "a window's outcome band" env x.sout.lo in
        let family = match x.pfam with
          | None -> []
          | Some (v, flo, fhi, t) ->
              let a = need "a family bound" env flo and b = need "a family bound" env fhi in
              List.init (max 0 (b - a)) (fun i -> ((v, Lit (a + i)) :: env, t)) in
        let all = List.map (fun t -> (env, t)) x.products @ family in
        let seen = Hashtbl.create 64 in
        List.iteri (fun j (env', t) ->
            let ops = List.map (operand env') t in
            List.iter (fun (o, _) ->
                if Hashtbl.mem seen o then unsupported "window `%s`: two of its products share an operand" x.wname;
                Hashtbl.replace seen o ()) ops;
            let idle = ops <> [] && List.for_all (fun (o, _) -> match o with
                | OData (f, _, l) | OOuter (f, _, l) -> idle_label f l
                | OFresh (_, _, l) -> idle_label (areg_pretty ALogical) l) ops in
            incr products;
            ignore (measure ~idle ~conds "measure" ops [ (lo + j, lo + j + 1) ])) all
    | Magic (k, n, Some b) -> create ~conds env (Printf.sprintf "%d %s" (need "a magic count" env n) (Qec_print.magic_pretty k)) b
    | Magic (_, _, None) -> unsupported "a magic state without a destination"
    | PrepState (p, PFresh b) -> create ~conds env (Qec_print.pstate_pretty p) b
    | PrepState (p, PLogical f) -> emit ~conds ("prepare " ^ Qec_print.pstate_pretty p) [ (fst (operand env f), "reset") ] []
    | Frame t -> emit ~conds "frame" (List.map (operand env) t) []
    | CondFrame (ss, t) -> emit ~conds "frame" (List.map (operand env) t) (List.map (read env) ss)
    | CondMerge (ss, a, b) ->
        let o = fresh_outcome [] in
        seam := Some o;
        emit ~outcome:o ~conds "selective merge"
          (List.map (fun f -> let x, r = operand env f in (x, "first " ^ r)) a @ List.map (fun f -> let x, r = operand env f in (x, "second " ^ r)) b)
          (List.map (read env) ss)
    | MeasLogical (f, b) ->
        let lo = need "a readout band" env b.lo and hi = need "a readout band" env b.hi in
        ignore (measure ~conds "read out" [ operand env f ] [ (lo, hi) ])
    | StoreSrc (r, i, sel) -> incr stores; emit ~writes:(cell env r i) ~conds "store" [] [ read env sel ]
    | ParityRec (v, n, m, ss, b) ->
        (* a parity of source cells is a classical operation with an outcome of its own: it acts on its record band,
           and its mask and what its selectors read over its range are part of what it is.  Over a literal range
           every cell it reads is a read; over a symbolic one (a word width left a formal) the range and the
           selectors are in its name, and the unit must not store into the source register (checked after the walk),
           so no store can have moved across it *)
        let lo = need "a parity's band" env b.lo and hi = need "a parity's band" env b.hi in
        let env' = List.remove_assoc v env in
        let text e = pp (try fold (subst_idx env' e) with Refused _ -> subst_idx env' e) in
        if List.exists (function SelSrc _ -> false | _ -> true) ss then unsupported "a record parity over records";
        let o = fresh_outcome [ (lo, hi) ] in
        (match lit_of env n with
         | Some count ->
             let reads = List.concat (List.init count (fun i -> List.map (read ((v, Lit i) :: env')) ss)) in
             emit ~outcome:o ~conds ("parity " ^ text m) [ (OOuter ("c", lo, hi - lo), "written") ] reads
         | None ->
             incr open_parities;
             let cells = String.concat " " (List.map (function
                 | SelSrc (r, i) -> Printf.sprintf "%s[%s]" (Qppm_ast.creg_pretty r) (text i) | _ -> "") ss) in
             emit ~outcome:o ~conds (Printf.sprintf "parity over %s < %s of %s and %s" v (text n) cells (text m))
               [ (OOuter ("c", lo, hi - lo), "written") ] [])
    | PpmRot _ -> unsupported "a rotation"
    | Transversal _ -> unsupported "a transversal gate"
    | MergeBatch _ -> unsupported "a merge batch" in
  let rec walk ~conds env (p : prog) = match p with
    | Skip -> ()
    | Stmt s -> stmt ~conds env s
    | Seq (a, b) -> walk ~conds env a; walk ~conds env b
    | Guard (ss, b) -> walk ~conds:(conds @ List.map (read env) ss) env b
    | ForRange (v, lo, hi, b) ->
        let l = need "a loop bound" env lo and h = need "a loop bound" env hi in
        for x = l to h - 1 do walk ~conds ((v, Lit x) :: List.remove_assoc v env) b done
    | Call (name, args) ->
        (* the arguments before the four frame bases *)
        let n = List.length args in
        let shown = List.filteri (fun i _ -> i < n - 4) args in
        calls := Printf.sprintf "%s(%s)" name (String.concat ", " (List.map (fun a -> pp (try fold (subst_idx env a) with Refused _ -> a)) shown)) :: !calls;
        incr ncalls in
  walk ~conds:[] [ (data_base_formal, Lit 0) ] body;
  if !stores > 0 && !open_parities > 0 then unsupported "a record parity over a symbolic range in a unit that stores into the source register";
  { ops_ = List.rev !out; creations = List.rev !creations; calls = List.rev !calls; windows = !windows; products = !products }

(* a resource under its canonical name *)
let data_name f b l = Printf.sprintf "%s[%d][%d]" f b l

(* The operations on each resource, latest first, under canonical names. *)
let histories (r : run) : (string, string list) Hashtbl.t =
  let ops = List.filter (fun o -> not o.idle) r.ops_ in
  (* the creations' names: the operations that pair one of their blocks with a data qubit *)
  let count : (string, int) Hashtbl.t = Hashtbl.create 1024 in
  let pairs : (int, string list) Hashtbl.t = Hashtbl.create 256 in
  List.iter (fun o ->
      let datas = List.filter_map (fun (x, role) -> match x with OData (f, b, l) -> Some (data_name f b l, role) | _ -> None) o.ops in
      let at = List.map (fun (d, role) -> Printf.sprintf "%s %s#%d" role d (Option.value ~default:0 (Hashtbl.find_opt count d))) datas in
      List.iter (fun (d, _) -> Hashtbl.replace count d (1 + Option.value ~default:0 (Hashtbl.find_opt count d))) datas;
      if at <> [] then
        List.iter (fun (x, role) -> match x with
            | OFresh (c, off, l) ->
                Hashtbl.replace pairs c (Printf.sprintf "%s: %d.%d %s with %s" o.kind off l role (String.concat " " at)
                                         :: Option.value ~default:[] (Hashtbl.find_opt pairs c))
            | _ -> ()) o.ops) ops;
  let names : (int, string) Hashtbl.t = Hashtbl.create 256 and taken : (string, int) Hashtbl.t = Hashtbl.create 256 in
  let alone = ref 0 in
  List.iter (fun (c, kind) ->
      let name = match Hashtbl.find_opt pairs c with
        | Some l -> Printf.sprintf "%s {%s}" kind (Digest.to_hex (Digest.string (String.concat "\n" (List.sort compare l))))
        | None -> incr alone; Printf.sprintf "%s alone#%d" kind !alone in
      (match Hashtbl.find_opt taken name with
       | Some c' -> unsupported "two fresh blocks cannot be told apart (creations %d and %d: %s)" c' c kind
       | None -> Hashtbl.replace taken name c);
      Hashtbl.replace names c name) r.creations;
  let operand = function
    | OData (f, b, l) -> data_name f b l
    | OFresh (c, off, l) -> Printf.sprintf "fresh %s .%d[%d]" (Hashtbl.find names c) off l
    | OOuter (f, b, l) -> Printf.sprintf "outer %s[%d][%d]" f b l in
  let hist : (string, string list) Hashtbl.t = Hashtbl.create 4096 in
  let lengths : (string, int) Hashtbl.t = Hashtbl.create 4096 in
  let length x = Option.value ~default:0 (Hashtbl.find_opt lengths x) in
  let push x letter =
    Hashtbl.replace hist x (letter :: Option.value ~default:[] (Hashtbl.find_opt hist x));
    Hashtbl.replace lengths x (1 + length x) in
  (* every fresh block is a resource, used or not *)
  List.iter (fun (c, _) -> push ("fresh " ^ Hashtbl.find names c) "created") r.creations;
  let outcomes : (int, string) Hashtbl.t = Hashtbl.create 1024 in
  List.iter (fun o ->
      let named = List.sort compare (List.map (fun (x, role) -> (operand x, role)) o.ops) in
      let reads = List.sort compare (List.map (fun (rd, neg) ->
          ((match rd with
              | ROut i -> (match Hashtbl.find_opt outcomes i with Some n -> n | None -> unsupported "a read of an outcome before its measurement")
              | RSrc c -> "source " ^ c
              | RRec b -> "records " ^ b), neg)) o.reads) in
      let letter = Printf.sprintf "@%d %s %s%s%s" o.barrier o.kind
          (String.concat " " (List.map (fun (x, role) -> role ^ ":" ^ x) named))
          (if reads = [] then "" else " reading " ^ String.concat " " (List.map (fun (x, neg) -> (if neg then "not " else "") ^ x) reads))
          (match o.writes with Some c -> " into source " ^ c | None -> "") in
      let own = match o.outcome with
        | None -> []
        | Some i ->
            let anchor = match named, reads with
              | (x, _) :: _, _ -> x
              | [], (x, _) :: _ -> x
              | [], [] -> unsupported "a measurement of nothing" in
            let name = Printf.sprintf "outcome of %s#%d" anchor (length anchor) in
            Hashtbl.replace outcomes i name; [ name ] in
      let touched = List.sort_uniq compare (List.map fst named @ List.map fst reads @ own
                                            @ (match o.writes with Some c -> [ "source " ^ c ] | None -> [])) in
      List.iter (fun x -> push x letter) touched) ops;
  hist

type verdict = { unit_name : string; serial_ops : int; windowed_ops : int; windows_ : int; products_ : int; resources : int
               ; result : (unit, string) result }

(* the labels a code's declared symmetry leaves out, per family of the program *)
let residual_of (f : qec_file) : (string * int) list =
  List.filter_map (function
      | FFam (code, _, fam) ->
          List.find_map (function
              | SSym y when String.lowercase_ascii y.ycode = String.lowercase_ascii code -> Some (fam, y.ystride * y.yorder)
              | _ -> None) f.fsurgery
      | FIdx _ -> None) f.prog_formals

(* every call passes the data base through, or 0, and the program passes 0 *)
let database_zero (f : qec_file) : bool =
  let pos = Hashtbl.create 64 in
  List.iter (fun (g : gadget) ->
      let names = List.filter_map (function FIdx x -> Some x | _ -> None) g.gformals in
      List.iteri (fun i x -> if x = data_base_formal then Hashtbl.replace pos g.gname i) names) f.gadgets;
  let ok = ref true in
  let rec walk inside (p : prog) = match p with
    | Call (n, args) ->
        (match Hashtbl.find_opt pos n with
         | Some i -> (match Option.map fold (List.nth_opt args i) with
             | Some (Lit 0) -> ()
             | Some (Var v) when inside && v = data_base_formal -> ()
             | _ -> ok := false)
         | None -> ())
    | Seq (a, b) -> walk inside a; walk inside b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk inside b
    | Skip | Stmt _ -> () in
  walk false f.body;
  List.iter (fun (g : gadget) -> walk true g.gbody) f.gadgets;
  !ok

let rec has_window (p : prog) : bool = match p with
  | Stmt (Surgery _) -> true
  | Seq (a, b) -> has_window a || has_window b
  | ForRange (_, _, _, b) | Guard (_, b) -> has_window b
  | Skip | Stmt _ | Call _ -> false

(* a serial operation on a residual label, or a windowed one outside a window's idle products *)
let residual_operation ~(residual : (string * int) list) (r : run) : string option =
  let idle_label fam l = match List.assoc_opt fam residual with Some kc -> l >= kc | None -> false in
  List.find_map (fun o ->
      if o.idle then None
      else List.find_map (fun (x, _) -> match x with
          | OData (f, b, l) | OOuter (f, b, l) when idle_label f l -> Some (Printf.sprintf "%s on %s[%d][%d]" o.kind f b l)
          | OFresh (_, _, l) when idle_label (areg_pretty ALogical) l -> Some (Printf.sprintf "%s on label %d of a fresh block" o.kind l)
          | _ -> None) o.ops) r.ops_

let compare_bodies ~(residual : (string * int) list) ~(name : string) (serial : prog) (windowed : prog) : verdict =
  let blank = { unit_name = name; serial_ops = 0; windowed_ops = 0; windows_ = 0; products_ = 0; resources = 0; result = Ok () } in
  match enumerate ~residual serial, enumerate ~residual windowed with
  | exception Unsupported m -> { blank with result = Error ("not compared: " ^ m) }
  | s, w ->
      let counted = { blank with serial_ops = List.length s.ops_; windowed_ops = List.length (List.filter (fun o -> not o.idle) w.ops_)
                               ; windows_ = w.windows; products_ = w.products } in
      (match residual_operation ~residual s, residual_operation ~residual w with
       | Some m, _ -> { counted with result = Error ("the serial stage acts on a residual label: " ^ m) }
       | None, Some m -> { counted with result = Error ("the windowed stage acts on a residual label outside a window's own rows: " ^ m) }
       | None, None ->
           if s.calls <> w.calls then
             { counted with result = Error (Printf.sprintf "the calls differ (%d and %d)" (List.length s.calls) (List.length w.calls)) }
           else
             match histories s, histories w with
             | exception Unsupported m -> { counted with result = Error ("not compared: " ^ m) }
             | hs, hw ->
                 let keys h = List.sort compare (Hashtbl.fold (fun k _ acc -> k :: acc) h []) in
                 let ks = keys hs and kw = keys hw in
                 let differ = List.find_map (fun k ->
                     let a = List.rev (Option.value ~default:[] (Hashtbl.find_opt hs k))
                     and b = List.rev (Option.value ~default:[] (Hashtbl.find_opt hw k)) in
                     if a = b then None
                     else
                       let rec first i = function
                         | x :: xs, y :: ys -> if x = y then first (i + 1) (xs, ys) else Printf.sprintf "operation %d is `%s` in the serial stage and `%s` in the windowed one" i x y
                         | x :: _, [] -> Printf.sprintf "operation %d, `%s`, is missing in the windowed stage" i x
                         | [], y :: _ -> Printf.sprintf "operation %d, `%s`, is not in the serial stage" i y
                         | [], [] -> "" in
                       Some (Printf.sprintf "on %s: %s" k (first 0 (a, b)))) (List.sort_uniq compare (ks @ kw)) in
                 { counted with resources = List.length ks
                              ; result = (match differ with Some m -> Error m | None -> Ok ()) })

(** Every gadget of [windowed] that holds a window, and the program body if it does, against the gadget of that
    name in [serial]. The serial file is the same source lowered with the same options less the window pass. *)
let compare_files ~(serial : qec_file) ~(windowed : qec_file) : (verdict list, string) result =
  if not (database_zero serial && database_zero windowed) then Error "a call passes a data base other than its own or 0"
  else
    let residual = residual_of windowed in
    let body name = if name = "program" then Some serial.body
      else Option.map (fun (g : gadget) -> g.gbody) (List.find_opt (fun (g : gadget) -> g.gname = name) serial.gadgets) in
    let one name w = match body name with
      | None -> { unit_name = name; serial_ops = 0; windowed_ops = 0; windows_ = 0; products_ = 0; resources = 0
                ; result = Error "no gadget of this name in the serial stage" }
      | Some s -> compare_bodies ~residual ~name s w in
    Ok (List.filter_map (fun (g : gadget) -> if has_window g.gbody then Some (one g.gname g.gbody) else None) windowed.gadgets
        @ (if has_window windowed.body then [ one "program" windowed.body ] else []))
