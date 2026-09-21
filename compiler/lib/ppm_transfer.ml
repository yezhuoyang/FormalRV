(* A library composition of existing PPM operations, not a language primitive.
   The destination's previous logical state is discarded. Both wires already
   belong to encoded data blocks; this does not initialize a physical code block. *)
open Gexpr
open Qppm_ast

exception Invalid of string

let validate ~records ~qubits ~source ~destination ~record_base =
  if qubits<=0 || source<0 || destination<0 || source>=qubits || destination>=qubits then
    raise(Invalid "transfer: source and destination must be within the declared logical data register");
  if source=destination then raise(Invalid "transfer: source and destination must be distinct logical wires");
  if record_base<0 then raise(Invalid "transfer: record base must be nonnegative");
  ignore(checked_add record_base records)

let move_and_reset ~qubits ~source ~destination ~record_base =
  validate ~records:3 ~qubits ~source ~destination ~record_base;
  let factor kind wire = {reg=Q;kind;qubit=GLit wire} in
  let record offset = {creg=C;cidx=GLit(checked_add record_base offset)} in
  let frame offset kind wire = Cond(record offset,FrameP[factor kind wire]) in
  seq_all [
    MeasP([factor Z destination],record 0);
    frame 0 X destination;
    MeasP([factor X source;factor X destination],record 1);
    MeasP([factor Z source],record 2);
    frame 1 Z destination;
    frame 2 X destination;
    frame 2 X source]

(* Prepare an encoded logical |+> destination, then project/correct ZZ to +1.
   The source is retained: this is the isometry |b> -> |b,b>, not two independent
   copies of an unknown quantum state. *)
let split_z ~qubits ~source ~destination ~record_base =
  validate ~records:2 ~qubits ~source ~destination ~record_base;
  let factor kind wire = {reg=Q;kind;qubit=GLit wire} in
  let record offset = {creg=C;cidx=GLit(checked_add record_base offset)} in
  seq_all [
    MeasP([factor X destination],record 0);
    Cond(record 0,FrameP[factor Z destination]);
    MeasP([factor Z source;factor Z destination],record 1);
    Cond(record 1,FrameP[factor X destination])]

(* On the correlated ZZ=+1 subspace this reverses split_z, including phase
   kickback from operations diagonal on the destination. The destination is
   retained in the encoded |+> state, not physically released. *)
let erase_z_branch ~qubits ~source ~destination ~record_base =
  validate ~records:1 ~qubits ~source ~destination ~record_base;
  let factor kind wire = {reg=Q;kind;qubit=GLit wire} in
  let record = {creg=C;cidx=GLit record_base} in
  seq_all [
    MeasP([factor X destination],record);
    Cond(record,FrameP[factor Z source]);
    Cond(record,FrameP[factor Z destination])]
