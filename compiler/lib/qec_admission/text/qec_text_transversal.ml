(* The .qec reader: transversal gates (docs/design/TRANSVERSAL_GATES.md) and Clifford frames. *)

open Qec_ast
open Gexpr
open Qec_text_operands
open Qec_text_scope

(* the operands of a gate, separated by spaces *)
let operands (text : string) : string list = List.filter (( <> ) "") (Qppm_parse.split_top ' ' text)

(* A row is written as a Pauli factor, `X[F[e][l]]`: its letter, then one bracket group. *)
let is_row (word : string) : bool = String.length word > 2 && word.[1] = '[' && String.contains "XYZ" word.[0]

let whole_block ~(expected : string) (text : string) : lfactor =
  let family, index = block_address ~expected text in
  block_factor family index

(* A block and the logical rows it is laid over (docs/design/COVER_ACCESS_PROPOSAL.md): X rows after the block,
   which is then the control, or Z rows before it. *)
let covered_rows (scope : t) (gate : string) (words : string list) : lfactor list =
  let form = "`transversal CX F[a] X[G[b][j]] ..` or `transversal CX Z[G[b][j]] .. F[a]`" in
  let laid_over cover rows kind ~otherwise =
    let rows = target scope.families (String.concat " " rows) in
    if not (List.for_all (fun (f : lfactor) -> f.lkind = kind && f.lsel = None) rows) then
      bad (otherwise ^ form);
    cover_operands (whole_block ~expected:"a transversal gate acts on blocks FAMILY[index]" cover) kind rows
  in
  if gate <> "CX" then bad ("a block and logical rows take `transversal CX`: " ^ form);
  match (words, List.rev words) with
  | cover :: (_ :: _ as rows), _ when (not (is_row cover)) && List.for_all is_row rows ->
      laid_over cover rows Qppm_ast.X ~otherwise:"after the block, the rows are X rows: "
  | _, cover :: (_ :: _ as rows) when (not (is_row cover)) && List.for_all is_row rows ->
      laid_over cover (List.rev rows) Qppm_ast.Z ~otherwise:"before the block, the rows are Z rows: "
  | _ -> bad ("a transversal gate on logical rows is " ^ form)

(* `transversal CX|CZ|XCX F[e1] F[e2]`, `transversal H|S|Sdg F[e]`, or a block and logical rows *)
let gate (scope : t) (text : string) : prog =
  no_open_merge scope "a transversal gate inside an active merge";
  match operands (drop 12 text) with
  | [] -> bad "a transversal gate names its gate and its blocks"
  | tgate :: words ->
      let tblocks =
        if List.exists is_row words then covered_rows scope tgate words
        else
          let blocks =
            List.map (whole_block ~expected:"a transversal gate acts on blocks FAMILY[index]") words
          in
          match (tgate, blocks) with
          | ("CX" | "CZ" | "XCX"), [ _; _ ] | ("H" | "S" | "Sdg"), [ _ ] -> blocks
          | _ -> bad "a transversal gate is `transversal CX|CZ|XCX F[a] F[b]` or `transversal H|S|Sdg F[a]`"
      in
      Stmt (Transversal { tgate; tblocks })

(* `transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]`: a block laid over the union of a family's
   rows (docs/design/COVER_ACCESS_PROPOSAL.md, D), the family written as in a merge *)
let gate_over_family (scope : t) (text : string) : prog =
  no_open_merge scope "a transversal gate inside an active merge";
  let form = "`transversal CX F[a] PROD v from LO to HI if MASK . X[G[b][j]]`" in
  let head, family =
    match split " PROD " (drop 12 text) with
    | [ head; family ] -> (head, family)
    | _ -> bad ("a block laid over a family of rows is " ^ form)
  in
  let ucover =
    match operands head with
    | [ "CX"; b ] -> whole_block ~expected:("the covering block is FAMILY[index]: " ^ form) b
    | _ -> bad ("a block laid over a family of rows is " ^ form)
  in
  let v, rest = pair " from " family in
  let lo, rest = pair " to " rest in
  let hi, rest = pair " if " rest in
  let mask, member = pair " . " rest in
  let ffactor =
    match target scope.families member with
    | [ f ] when f.lkind = Qppm_ast.X && f.lsel = None -> f
    | _ -> bad ("the family names one X row: " ^ form)
  in
  let ufan =
    {
      fbinder = identifier v;
      flo = expr lo;
      fhi = expr hi;
      fmask = expr mask;
      ffactor;
      finput = false;
      fsrc = None;
      frec = None;
    }
  in
  Stmt (TransversalFan { ugate = "CX"; ucover; ufan })

(* `frame clifford on F[b] [-]P`: every factor of P on F[b] *)
let clifford_frame (scope : t) (text : string) : prog =
  let on, axis =
    match List.filter (( <> ) "") (List.map trim (Qppm_parse.split_top ' ' (drop 18 text))) with
    | on :: axis -> (on, String.concat " " axis)
    | [] -> bad "`frame clifford on` names a block"
  in
  let family, index = block_address ~expected:"the block of a Clifford frame is FAMILY[index]" on in
  let cfneg, axis = if prefix "-" axis then (true, drop 1 axis) else (false, axis) in
  let cfaxis = target scope.families axis in
  if cfaxis = [] then bad "a Clifford frame has a Pauli product";
  if not (List.for_all (fun (f : lfactor) -> f.lfam = family && fold f.patch = fold index) cfaxis) then
    bad ("every factor of a Clifford frame is on its block " ^ on);
  Stmt (CliffordFrame { cfneg; cfaxis })
