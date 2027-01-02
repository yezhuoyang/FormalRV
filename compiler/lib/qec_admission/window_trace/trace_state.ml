(* What the walk over a gadget's stage keeps (Operation_trace): the operations so far, the creation that every
   fresh block comes from, and the outcome that every record band holds. *)

open Gexpr
open Qec_ast
open Logical_operation

type conditions = (read * bool) list

type t = {
  residual : (string * int) list; (* Logical_operation.idle_label *)
  (* latest first *)
  mutable operations : op list;
  mutable creations : (int * string) list;
  mutable calls : string list;
  mutable guarded : (int * conditions) list; (* the creations under a guard, with its conditions *)
  mutable ncalls : int;
  mutable noutcomes : int;
  mutable ncreations : int;
  mutable preparations : int;
  mutable windows : int;
  mutable products : int;
  mutable stores : int;
  mutable open_parities : int; (* record parities over a symbolic range *)
  mutable seam : int option; (* the outcome of the last merge *)
  created : (int, int * int) Hashtbl.t; (* LogicalAncilla block -> creation, block of its band *)
  prepared : (int, string * conditions * int) Hashtbl.t;
      (* a block prepared in a product state: the state, the conditions and the number of its preparation *)
  qubits : (int * int * int, int) Hashtbl.t;
      (* block, label, preparation -> the creation of that label, made when an operation first names it *)
  idle_creation : (int, unit) Hashtbl.t; (* such creations of labels the declared symmetry leaves out *)
  writers : (int * int, int) Hashtbl.t; (* record band -> outcome *)
  cell_terms : (string, string) Hashtbl.t; (* source register -> the symbolic part of its cells' indices *)
}

let create ~residual : t =
  {
    residual;
    operations = [];
    creations = [];
    calls = [];
    guarded = [];
    ncalls = 0;
    noutcomes = 0;
    ncreations = 0;
    preparations = 0;
    windows = 0;
    products = 0;
    stores = 0;
    open_parities = 0;
    seam = None;
    created = Hashtbl.create 256;
    prepared = Hashtbl.create 256;
    qubits = Hashtbl.create 256;
    idle_creation = Hashtbl.create 4;
    writers = Hashtbl.create 1024;
    cell_terms = Hashtbl.create 4;
  }

(* ---- expressions under the binders' values ---- *)

let folded env (e : idx) : idx = try fold (subst_idx env e) with Refused _ -> e
let lit_of env (e : idx) : int option = match folded env e with Lit n -> Some n | _ -> None

let need what env e =
  match lit_of env e with
  | Some n -> n
  | None -> unsupported "%s `%s` is not a literal after expansion" what (pp (folded env e))

let band_of what env (b : band) =
  let lo = need what env b.lo in
  let hi = need what env b.hi in
  (lo, hi)

let text env (e : idx) : string =
  let e = subst_idx env e in
  pp (try fold e with Refused _ -> e)

(* a source cell's index: its terms (anything but the constant) and its constant; within a unit every cell of a
   register must have the same terms, so that two different names are two different cells *)
let cell_name env (r : Qppm_ast.creg) (i : idx) : string * string =
  let c, terms = Qec_surgery_certificate.block_form (folded env i) in
  let t = String.concat " + " (List.map (fun (e, k) -> Printf.sprintf "%d*(%s)" k (pp e)) terms) in
  (Qppm_ast.creg_pretty r ^ "{" ^ t ^ "}", Printf.sprintf "%s[%s + %d]" (Qppm_ast.creg_pretty r) t c)

(* ---- what an operation acts on and reads ---- *)

(* a new creation of [kind], under [conds] *)
let new_creation (t : t) ~(conds : conditions) kind : int =
  let c = t.ncreations in
  t.ncreations <- c + 1;
  if conds <> [] then t.guarded <- (c, conds) :: t.guarded;
  t.creations <- (c, kind) :: t.creations;
  c

let operand ?(selected = false) (t : t) env (f : lfactor) : operand * string =
  let b = need "a block index" env f.patch in
  let l = need "a logical index" env f.logical in
  let letter = Qppm_ast.pkind_pretty f.lkind in
  if f.lsel <> None && not selected then unsupported "a record-selected factor";
  if f.lfam <> areg_pretty ALogical then (OData (f.lfam, b, l), letter)
  else
    match (Hashtbl.find_opt t.created b, Hashtbl.find_opt t.prepared b) with
    | Some (c, off), _ -> (OFresh (c, off, l), letter)
    | None, Some (kind, conds, preparation) ->
        let c =
          match Hashtbl.find_opt t.qubits (b, l, preparation) with
          | Some c -> c
          | None ->
              let c = new_creation t ~conds kind in
              if idle_label ~residual:t.residual f.lfam l then Hashtbl.replace t.idle_creation c ();
              Hashtbl.replace t.qubits (b, l, preparation) c;
              c
        in
        (OFresh (c, 0, 0), letter)
    | None, None -> (OOuter (f.lfam, b, l), letter)

let cell (t : t) env r i : string =
  let terms, name = cell_name env r i in
  let reg = Qppm_ast.creg_pretty r in
  (match Hashtbl.find_opt t.cell_terms reg with
  | Some other when other <> terms ->
      unsupported "source cells of `%s` with two symbolic bases (%s and %s)" reg other terms
  | _ -> Hashtbl.replace t.cell_terms reg terms);
  name

let rec read (t : t) env (s : csel) : read * bool =
  match s with
  | SelNot s ->
      let r, n = read t env s in
      (r, not n)
  | SelSrc (r, i) -> (RSrc (cell t env r i), false)
  | SelSeam -> (
      match t.seam with
      | Some o -> (ROut o, false)
      | None -> unsupported "a seam selector with no merge before it")
  | SelBits (reg, b, _) -> (
      let lo, hi = band_of "a record band" env b in
      match (reg, Hashtbl.find_opt t.writers (lo, hi)) with
      | CRec, Some o -> (ROut o, false)
      | _ ->
          (RRec (Printf.sprintf "%s[%d,%d)" (match reg with CRec -> "c" | CSyn -> "syndrome") lo hi), false))

(* a product's operands and, when its factors all carry one selector, that selector as a condition *)
let product (t : t) env (factors : ltarget) : (operand * string) list * conditions =
  match factors with
  | f :: rest when f.lsel <> None ->
      if List.exists (fun (g : lfactor) -> g.lsel <> f.lsel) rest then
        unsupported "a product with factors under different selectors";
      (List.map (operand ~selected:true t env) factors, [ read t env (Option.get f.lsel) ])
  | _ -> (List.map (operand t env) factors, [])

(* ---- operations ---- *)

let emit ?(idle = false) ?writes ?outcome (t : t) ~(conds : conditions) kind ops reads : unit =
  t.operations <-
    { kind; ops; reads = reads @ conds; writes; outcome; barrier = t.ncalls; idle } :: t.operations

(* a new outcome, held in the record bands [bands] *)
let fresh_outcome (t : t) bands : int =
  let o = t.noutcomes in
  t.noutcomes <- o + 1;
  List.iter (fun b -> Hashtbl.replace t.writers b o) bands;
  o

let measure ?(idle = false) (t : t) ~conds kind ops bands : int =
  let o = fresh_outcome t bands in
  emit ~idle ~outcome:o t ~conds kind ops [];
  o

(* A creation is not an operation of its own: a use is resolved to the last creation of its block before it, and
   the creation's kind is in the block's name, so a block used before it is created, or created in another
   state, has another name. *)
let create_blocks (t : t) ~conds env kind (b : band) : unit =
  let lo, hi = band_of "a LogicalAncilla band" env b in
  let c = new_creation t ~conds (Printf.sprintf "%s x%d" kind (hi - lo)) in
  for i = lo to hi - 1 do
    Hashtbl.remove t.prepared i;
    Hashtbl.replace t.created i (c, i - lo)
  done

let prepare_blocks (t : t) ~conds env kind (b : band) : unit =
  let lo, hi = band_of "a LogicalAncilla band" env b in
  t.preparations <- t.preparations + 1;
  for i = lo to hi - 1 do
    Hashtbl.remove t.created i;
    Hashtbl.replace t.prepared i (kind, conds, t.preparations)
  done
