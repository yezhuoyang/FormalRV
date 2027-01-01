(* passes.ml — the `.prog` -> `.qppm` front end as a chain of passes.

       P0 load     `use` expansion + parse                  Progc.load_prog, Prog.parse_file
       P1 check    well-formedness of the parsed source     Prog_check
       P2 elaborate record bases, control, reversal         Progc.elaborate
       P3 dict     circuit -> rotation IR                   Pass_dict
       P4 merge    Clifford merge inside runs               Pass_merge
       P5 select   rotation -> template                     Pass_select
       P6 alloc    template -> indexed PPM                  Pass_alloc
       P7 account  resource columns                         Ppmc.counts_with
       P8 emit     spec transport + print                   Progc.assemble

   `to_ppm` below is P6 ∘ P5 ∘ P4 ∘ P3, and it is the production lowering:
   `Progc.compile_path` calls it for every body. *)

open Prog

(** Every intermediate result, kept for dumping and for validators. *)
type trace =
  { rot : Pass_dict.rot_ir
  ; merged : Pass_dict.rot_ir
  ; tmpl : Pass_select.tmpl_ir
  ; ppm : Qppm_ast.ast }

let trace (c : circ) : trace =
  let rot = Compile_profile.stage "P3.dictionary" (fun () -> Pass_dict.run c) in
  let merged = Compile_profile.stage "P4.merge" (fun () -> Pass_merge.run rot) in
  let tmpl = Compile_profile.stage "P5.select" (fun () -> Pass_select.run merged) in
  let ppm = Compile_profile.stage "P6.allocate" (fun () -> Pass_alloc.run tmpl) in
  { rot; merged; tmpl; ppm }

let to_ppm (c : circ) : Qppm_ast.ast = (trace c).ppm

(* Comparison modulo `App` association (no printer and no semantics observes
   it; validators compare ASTs with it). *)

open Qppm_ast

(** Flatten every `App` spine into a right-nested sequence and drop `Nop`s and the blocks
    around nothing, at every depth.  Two ASTs with equal `flat` render to the same text. *)
let rec flat (p : ast) : ast =
  let rec spine acc = function
    | App (a, b) -> spine (spine acc a) b
    | Nop -> acc
    | x -> ( match flat x with Nop -> acc | x -> x :: acc)
  in
  let around b block = match flat b with Nop -> Nop | b -> block b in
  match p with
  | App _ | Nop -> seq_all (List.rev (spine [] p))
  | Cond (c, b) -> around b (fun b -> Cond (c, b))
  | CondNot (c, b) -> around b (fun b -> CondNot (c, b))
  (* the printer's rule: a placed identity call prints as the call with a shift map *)
  | Embed (o, Call (nm, args, MapId)) -> Call (nm, args, MapShift o)
  | Embed (o, b) -> around b (fun b -> Embed (o, b))
  | ForRange (v, lo, hi, b) -> around b (fun b -> ForRange (v, lo, hi, b))
  | ForRangeH (v, lo, hi, b) -> around b (fun b -> ForRangeH (v, lo, hi, b))
  | ForRangeDown (v, hi, b) -> around b (fun b -> ForRangeDown (v, hi, b))
  | Ite (p, x, y) -> ( match flat x, flat y with Nop, Nop -> Nop | x, y -> Ite (p, x, y))
  | x -> x

let same_modulo_association (a : ast) (b : ast) : bool = flat a = flat b
