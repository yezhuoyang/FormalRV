(* The three codes of the IonQ device (arXiv:2609.05625v1, `tab:architecture-qec-codes`,
   `tab:memory-code-schedule-instances`) as declared code blocks.

   Q102 and Q66 are generalized-bicycle codes: their checks are built from the printed polynomials
   by the rule of the bicycle codes already in the repository (`Pinnacle_code.support_rows`:
   H_X = [A | B], H_Z = [B^T | A^T]). The logical basis of Q102 is the weight-reduced symplectic basis
   of the Walking Cat architecture (arXiv:2604.19481, tables `tab:Symp_X_Totoro` and
   `tab:Symp_Z_Totoro`), transcribed from its polynomial tables with the shifts applied. The paper
   prints no basis of Q66: [q66] takes one from the names of the paper's own representative table
   (`Cat_measure_certificate.basis_of_table`), so that those names are its logical operators. C6 is
   Knill's [[6,2,2]] code; the paper says it is a generalized-bicycle code and prints two of its
   logical operators but not its checks: [c6] is the bicycle code of lift 3 with a = b = 1 + x, which
   has them. `Code.check_wf` checks every block: commuting checks, k = n - rank, a symplectic basis.
   No distance is checked here: 9, 10 and 2 are the papers' figures.

   Entry points: [q102], [q66], [q66_algebraic], [c6], [read_table]. *)
open Formalrv_compile

let bicycle ~name ~distance ~lift ~a ~b ~k : Code.block =
  let n = 2 * lift in
  let hx, hz = Pinnacle_code.support_rows { Pinnacle.n; k; distance; lift; a; b; gadget = 0; bridge = 0 } in
  {
    Code.name;
    n;
    k;
    d = distance;
    stabs = List.map (Code.uniform Code.PX) hx @ List.map (Code.uniform Code.PZ) hz;
    log_x = [];
    log_z = [];
    phases = [];
    tgates = [];
  }

let checked (b : Code.block) : Code.block =
  let report = Code.check_wf b in
  if not report.wf_ok then failwith (b.name ^ ": " ^ String.concat "; " report.wf_notes);
  b

(* Supports of the 22 logical X rows and the 22 logical Z rows of Q102, qubits 0 to 101. *)
let q102_x =
  [
    [ 5; 18; 21; 42; 75; 78; 85; 89; 99 ];
    [ 19; 24; 30; 35; 42; 72; 77; 78; 90 ];
    [ 11; 24; 27; 48; 54; 81; 84; 91; 95 ];
    [ 11; 14; 21; 22; 32; 42; 55; 68; 71; 85 ];
    [ 5; 6; 14; 21; 22; 23; 28; 72; 77; 100 ];
    [ 5; 25; 28; 35; 36; 46; 69; 82; 85; 99 ];
    [ 15; 31; 39; 40; 41; 47; 72; 96; 99 ];
    [ 8; 9; 15; 31; 52; 61; 80; 84; 99 ];
    [ 5; 14; 21; 37; 46; 71; 75; 86; 95 ];
    [ 13; 19; 23; 33; 39; 46; 48; 55; 76; 90 ];
    [ 9; 19; 20; 24; 25; 30; 36; 53; 72; 89 ];
    [ 10; 19; 20; 23; 26; 30; 33; 40; 76; 94 ];
    [ 9; 15; 30; 31; 36; 63; 72; 76; 80; 89 ];
    [ 2; 5; 29; 36; 39; 46; 62; 69; 86; 96 ];
    [ 1; 8; 15; 18; 42; 49; 58; 75; 82; 99 ];
    [ 5; 11; 26; 27; 32; 59; 68; 72; 76; 85 ];
    [ 22; 29; 32; 39; 46; 49; 55; 62; 79; 89 ];
    [ 14; 18; 21; 28; 38; 49; 51; 71; 82; 92; 95 ];
    [ 2; 18; 27; 34; 35; 36; 37; 72; 83; 95 ];
    [ 5; 6; 13; 48; 49; 56; 69; 96; 100 ];
    [ 24; 33; 36; 39; 48; 63; 72; 78; 84; 90; 99 ];
    [ 4; 11; 14; 38; 45; 48; 54; 71; 78; 95 ];
  ]

let q102_z =
  [
    [ 1; 12; 27; 37; 50; 59; 66; 75; 81 ];
    [ 9; 13; 20; 23; 50; 56; 77; 80; 93 ];
    [ 6; 7; 12; 45; 54; 60; 65; 93; 100 ];
    [ 11; 12; 17; 50; 54; 59; 65; 70; 98 ];
    [ 3; 7; 14; 17; 44; 71; 74; 87; 101 ];
    [ 1; 12; 16; 43; 66; 73; 82; 92; 101 ];
    [ 6; 23; 30; 47; 53; 56; 63; 87; 90; 97 ];
    [ 1; 4; 17; 38; 51; 58; 61; 81; 91; 101 ];
    [ 1; 34; 51; 54; 57; 58; 67; 88; 95; 98 ];
    [ 6; 13; 17; 44; 56; 57; 64; 65; 100 ];
    [ 0; 10; 14; 21; 24; 57; 78; 81; 94 ];
    [ 1; 8; 12; 16; 44; 52; 88; 93; 94 ];
    [ 1; 4; 31; 41; 45; 58; 61; 74; 88 ];
    [ 10; 34; 37; 51; 67; 86; 92; 93; 94 ];
    [ 3; 12; 50; 52; 58; 61; 64; 65; 70; 74 ];
    [ 0; 10; 27; 34; 57; 60; 67; 91; 94; 101 ];
    [ 14; 18; 21; 34; 45; 49; 56; 66; 67; 101 ];
    [ 3; 7; 34; 43; 57; 64; 73; 83; 92 ];
    [ 17; 31; 34; 47; 60; 70; 80; 81; 88; 91 ];
    [ 3; 6; 7; 10; 44; 56; 65; 74; 94; 97; 100; 101 ];
    [ 3; 21; 57; 64; 67; 71; 74; 77; 78; 87 ];
    [ 3; 14; 22; 29; 43; 51; 65; 66; 73; 74; 86; 101 ];
  ]

let q102 : Code.block Lazy.t =
  lazy
    (let b = bicycle ~name:"Q102" ~distance:9 ~lift:51 ~a:[ 22; 26; 37; 50 ] ~b:[ 19; 28; 29; 35 ] ~k:22 in
     checked
       {
         b with
         log_x = List.map (Code.uniform Code.PX) q102_x;
         log_z = List.map (Code.uniform Code.PZ) q102_z;
       })

(* A block with an algebraic basis, for a code whose paper prints none: logical X rows that complete
   the X checks to the kernel of the Z checks, and their dual Z rows. *)
let with_algebraic_basis (b : Code.block) : Code.block =
  let module A = Surgery_algebra in
  let supports kind =
    List.filter_map
      (fun (o : Code.oper) ->
        if Code.uniform_kind o = Some kind then Some (A.bits_of b.n (List.map fst o.sites)) else None)
      b.stabs
  in
  let xrows = supports Code.PX and zrows = supports Code.PZ in
  let pivots, _ = A.rref b.n xrows in
  let span = ref (List.map (fun (row, _, _) -> row) pivots) in
  let dimension = ref (List.length pivots) and chosen = ref [] in
  List.iter
    (fun row ->
      if List.length !chosen < b.k then begin
        let extended = row :: !span in
        let rank = A.rank extended b.n in
        if rank > !dimension then (
          span := extended;
          dimension := rank;
          chosen := row :: !chosen)
      end)
    (A.null_space b.n zrows);
  let xs = List.rev !chosen in
  if List.length xs <> b.k then failwith (b.name ^ ": the quotient basis has the wrong dimension");
  let dual = A.solver b.n (xrows @ xs) in
  let zs =
    List.init b.k (fun i ->
        match dual.solve [ List.length xrows + i ] with
        | Some row -> row
        | None -> failwith (b.name ^ ": the logical pairing system is inconsistent"))
  in
  checked
    {
      b with
      log_x = List.map (fun row -> Code.uniform Code.PX (A.ones b.n row)) xs;
      log_z = List.map (fun row -> Code.uniform Code.PZ (A.ones b.n row)) zs;
    }

let q66_checks = lazy (bicycle ~name:"Q66" ~distance:10 ~lift:33 ~a:[ 0; 1; 3; 10 ] ~b:[ 0; 1; 8 ] ~k:4)

(** Q66 with an algebraic basis: the code alone, before the paper's table is read. *)
let q66_algebraic : Code.block Lazy.t = lazy (with_algebraic_basis (Lazy.force q66_checks))

(** The paper's table of Q66 representatives: one row a line, `table class target logical weight word`. *)
type row = { table : string; cls : int; target : string; logical : string; weight : int; word : string }

let read_table (path : string) : row list =
  let ic = open_in path in
  let rec go acc =
    match input_line ic with
    | exception End_of_file ->
        close_in ic;
        List.rev acc
    | l -> (
        match String.split_on_char ' ' (String.trim l) with
        | [ table; cls; target; logical; weight; word ] ->
            go
              ({ table; cls = int_of_string cls; target; logical; weight = int_of_string weight; word } :: acc)
        | [ "" ] -> go acc
        | _ ->
            close_in ic;
            failwith ("Q66 representatives: malformed line `" ^ l ^ "`"))
  in
  go []

let named (rows : row list) : Cat_measure_certificate.named list =
  List.map (fun r -> { Cat_measure_certificate.label = r.logical; word = r.word }) rows

(** Q66 with the basis that the names of the paper's table refer to. *)
let q66 (rows : row list) : Code.block =
  let b = Lazy.force q66_algebraic in
  match Cat_measure_certificate.basis_of_table b (named rows) with
  | Some (log_x, log_z) -> checked { b with log_x; log_z }
  | None -> failwith "Q66: the names of the table do not span the logical Pauli operators"

(** C6: the bicycle code of lift 3 with a = b = 1 + x; logical qubit 0 on the even qubits, 1 on the odd. The
    signs make the four operators the paper prints the logical ones: X_0 = XIXIXI, Z_1 = IZIZIZ, Y_0 = YIYIYI
    and Y_1 = IYIYIY (so Z_0 = -ZIZIZI and X_1 = -IXIXIX). *)
let c6 : Code.block Lazy.t =
  lazy
    (let b = bicycle ~name:"C6" ~distance:2 ~lift:3 ~a:[ 0; 1 ] ~b:[ 0; 1 ] ~k:2 in
     checked
       {
         b with
         log_x = [ Code.oper_of_word "XIXIXI"; Code.oper_of_word ~negative:true "IXIXIX" ];
         log_z = [ Code.oper_of_word ~negative:true "ZIZIZI"; Code.oper_of_word "IZIZIZ" ];
       })
