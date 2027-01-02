(* P2 expand, the constructions that a paper relies on and does not give. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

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
let clifford_frame (e : env) : Qec_ast.ltarget -> prog = function
  | [] -> refuse "a run-time Clifford frame with no factor"
  | f :: _ ->
      if not (premise_on "clifford_frame") then
        refuse
          "a run-time Clifford frame (`frame clifford`) lowers only to the premise clifford_frame (`--opt \
           premise=clifford_frame`, declared `spec premise.clifford_frame` in the machine file)";
      if not (premise_code_ok "clifford_frame" [ factor_code e f ]) then
        refuse "a run-time Clifford frame on a block of a code the premise clifford_frame does not cover";
      premise_noted "clifford_frame";
      Op (Premise ("clifford_frame", premise_blocks e [ f ], []))

let qband (b : Qec_ast.band) : band = BQ (Rec, fold b.Qec_ast.lo, width_of b)

(* `expected_fixup` (Jacinto2026's fix-ups after a CCZ injection): a guard whose body corrects by surgery (it
   merges), its merge's name keying it for L2 *)
let rec first_merge_name : Qec_ast.prog -> string option = function
  | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) -> Some m.Qec_ast.mname
  | Qec_ast.Seq (a, b) -> ( match first_merge_name a with Some n -> Some n | None -> first_merge_name b)
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> first_merge_name b
  | _ -> None

(* `premise=NAME:GADGET`: each call of GADGET, or of a copy of it (a unit named GADGET or GADGET__…), is the premise
   NAME (`Premise_calls`). *)
let premise_calls : (string * string) list ref = ref []

let premise_call_for (callee : string) : string option =
  List.find_map
    (fun (name, g) ->
      let n = String.length g in
      if callee = g || (String.length callee > n + 2 && String.sub callee 0 (n + 2) = g ^ "__") then Some name
      else None)
    !premise_calls

let reset () =
  premises := [];
  premise_codes := [];
  premise_calls := [];
  Hashtbl.reset premise_counts;
  Hashtbl.reset premised
