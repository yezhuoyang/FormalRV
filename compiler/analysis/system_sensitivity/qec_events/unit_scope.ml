(* One .qec unit while its events are extracted, and the operands of its statements: wires, records and bands at the
   values of the names in scope.

   Data block q is wire 2q; logical-ancilla blocks are local to their call frame and fresh at each allocation (odd
   wires, as in ppm_extract).  Program qubits are the blocks of LogicData, from the macro's placement 0.  With
   [intern_data], every block of a family other than the fresh-block families is its own wire, a block holding several
   logical qubits included (operations on one block never overlap), and a logical-ancilla block allocated outside this
   unit is fresh on first use.  The fresh-block families are `LogicalAncilla` and `LogicalAncilla@CODE` (blocks of a
   declared code); their blocks are numbered in one frame, so an index names one block whatever its code. *)

open Formalrv_compile
open Event_index
open Event_services
open Qec_ast

type env = (string * slot) list

type t = {
  arrays : string -> int -> int option;
  unknown : string list; (* tables whose cells are not available *)
  globals : env; (* the program's parameters *)
  gadgets : (string, gadget) Hashtbl.t;
  codes : (string, string) Hashtbl.t; (* a family's code *)
  intern_data : bool;
  crossing : bool; (* a run of statements composed with other units: it names its bands *)
  wide_parity : int;
  wide_inputs : bool;
  records : Unit_records.t;
  bands : Record_bands.t;
  log : Event_log.t;
  data_wires : (string * int, int) Hashtbl.t;
  data_names : (int, string * int) Hashtbl.t option; (* receives each interned data wire's family and block *)
  outside : (int, unit) Hashtbl.t option; (* receives each ancilla wire used here and allocated elsewhere *)
  mutable frames : int;
  mutable calls : int;
  invocations : (string, int) Hashtbl.t;
  mutable envelopes : int; (* decisions on an input that is not available, taken at their largest *)
}

(* an open merge or surgery: its blocks are joined until its split *)
type joint = {
  name : string;
  wires : int list;
  joint_reads : int list;
  outcome : int * int; (* the band of its outcome *)
  code : string;
}

(* the logical-ancilla blocks of a call frame, each with the number of its allocation *)
type ancillas = { mutable allocated : int; blocks : (int, int) Hashtbl.t }

(* the point of a walk over the unit *)
type scope = {
  env : env;
  frame : int; (* the call's *)
  stack : string list; (* the gadgets around, innermost first *)
  ancillas : ancillas;
  joints : joint list ref;
  reads : int list; (* the records of the guards around *)
}

let frame_scope (u : t) ~stack ~reads (env : env) : scope =
  u.frames <- u.frames + 1;
  {
    env;
    frame = u.frames;
    stack;
    ancillas = { allocated = 0; blocks = Hashtbl.create 16 };
    joints = ref [];
    reads;
  }

let with_name (s : scope) name (i : int) : scope =
  { s with env = (name, Known (const i)) :: List.remove_assoc name s.env }

(* ---- Values *)

let symbolic (u : t) (s : scope) e = Event_index.symbolic ~arrays:u.arrays ~unknown:u.unknown s.env e

let value (u : t) (s : scope) e =
  try symbolic u s e
  with Withheld x -> refuse "unavailable input %s determines a QEC operand, bound or record" x

let plain (u : t) (s : scope) what e = natural what (value u s e)
let band (u : t) (s : scope) (b : band) = (plain u s "band" b.lo, plain u s "band" b.hi)
let rounds (u : t) (s : scope) e = plain u s "rounds" e

(* ---- Blocks *)

(* an operand on the whole of a block *)
let whole_block (family : string) (block : Gexpr.idx) : lfactor =
  { lfam = family; patch = block; logical = Gexpr.Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None }

let allocate (s : scope) : int =
  s.ancillas.allocated <- s.ancillas.allocated + 1;
  s.ancillas.allocated

let allocate_block (s : scope) (block : int) : int =
  let instance = allocate s in
  Hashtbl.replace s.ancillas.blocks block instance;
  instance

let data_wire (u : t) (family : string) (block : int) : int =
  match Hashtbl.find_opt u.data_wires (family, block) with
  | Some w -> w
  | None ->
      let w = 2 * Hashtbl.length u.data_wires in
      Hashtbl.add u.data_wires (family, block) w;
      Option.iter (fun names -> Hashtbl.replace names w (family, block)) u.data_names;
      w

(* A fresh block (`LogicalAncilla`, or `LogicalAncilla@CODE` of a declared code) is the ancilla wire that its `alloc`
   made: the two forms share one numbering, so the index alone names the block. *)
let ancilla_wire (u : t) (s : scope) (block : int) : int =
  match Hashtbl.find_opt s.ancillas.blocks block with
  | Some instance -> anc_wire s.frame instance
  | None when u.intern_data ->
      let w = anc_wire s.frame (allocate_block s block) in
      Option.iter (fun outside -> Hashtbl.replace outside w ()) u.outside;
      w
  | None -> refuse "logical ancilla %d used before it is allocated" block

let wire (u : t) (s : scope) (f : lfactor) : int =
  let ancilla = is_lanc f.lfam in
  if u.intern_data && not ancilla then data_wire u f.lfam (plain u s "data block" f.patch)
  else if plain u s "logical index" f.logical <> 0 then
    refuse "logical index in %s: multi-logical blocks are unsupported" f.lfam
  else if ancilla then ancilla_wire u s (plain u s "logical-ancilla block" f.patch)
  else if f.lfam = "LogicData" then 2 * plain u s "data block" f.patch
  else refuse "unsupported QEC family %s" f.lfam

let ancilla_wires (u : t) (s : scope) (lo, hi) : int list =
  if hi < lo then refuse "the logical-ancilla blocks [%d,%d) end before they start" lo hi;
  List.init (hi - lo) (fun i -> ancilla_wire u s (lo + i))

(* A family of fresh blocks of a declared code names its code; no formal declares it. *)
let code_of (u : t) (family : string) : string =
  match lanc_code family with
  | Some code -> code
  | None -> Option.value ~default:"Surface" (Hashtbl.find_opt u.codes family)

(* The code of a joint operation: a non-surface family's when one takes part. *)
let joint_code (u : t) (operands : ltarget) : string =
  List.fold_left
    (fun code (f : lfactor) -> match code_of u f.lfam with "Surface" -> code | other -> other)
    "Surface" operands

(* ---- Records *)

let source_cell (u : t) (s : scope) reg index =
  Unit_records.source_cell u.records reg ~index (value u s index)

(* the records of the bits [lo, hi) of a band: what this unit wrote of them, and in a run of statements the rest by name *)
let band_reads (u : t) (s : scope) reg range : int list =
  let written =
    List.map (fun (_, b) -> Record_bands.current b) (Record_bands.meeting u.bands (s.frame, reg) range)
  in
  let before (lo, hi) = Unit_records.named u.records (Band_read (reg, lo, hi)) in
  written @ if u.crossing then List.map before (Record_bands.gaps u.bands (s.frame, reg) range) else []

let rec selector (u : t) (s : scope) : csel -> int list = function
  | SelBits (reg, b, _) -> band_reads u s reg (plain u s "record band" b.lo, plain u s "record band" b.hi)
  | SelSeam -> (
      match !(s.joints) with
      | m :: _ ->
          List.map
            (fun (_, b) -> Record_bands.current b)
            (Record_bands.meeting u.bands (s.frame, CRec) m.outcome)
      | [] -> refuse "seam selector outside a merge")
  | SelSrc (reg, i) -> [ source_cell u s reg i ]
  | SelNot sel -> selector u s sel

let selectors (u : t) (s : scope) sels : int list = List.concat_map (selector u s) sels

(* the records that select the factors of an operand *)
let factor_reads (u : t) (s : scope) (operand : ltarget) : int list =
  selectors u s (List.filter_map (fun (f : lfactor) -> f.lsel) operand)

(* The records of bands that [wires] write at once, each under its register. *)
let written (u : t) (s : scope) (bands : (creg * (int * int)) list) (wires : int list) : int list =
  let write (reg, range) =
    let raw = Unit_records.fresh u.records in
    Record_bands.write u.bands (s.frame, reg) range ~raw wires;
    raw
  in
  let name (reg, (lo, hi)) = Unit_records.named u.records (Band_write (reg, lo, hi)) in
  let raw = List.map write bands in
  raw @ if u.crossing then List.map name bands else []
