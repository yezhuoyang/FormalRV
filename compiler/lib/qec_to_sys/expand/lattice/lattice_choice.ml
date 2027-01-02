(* Which merges lattice surgery measures, and by which construction. *)

open Gexpr
open Expand_env
open Expand_operands

(* `lattice-surgery` *)
let enabled = ref false

type construction = {
  surgery : Seam_surgery.t;  (** a family's with its representative members *)
  unread : Seam_surgery.t option;  (** a family's with no member read, for the near edges *)
  turned : bool array;  (** the fixed factors that are turned *)
}

(* A family's bus is built with so many representative members, and certified with every pattern of them read or not; its
   units are the same for every member. *)
let representatives = 3
let memo : (string, (Seam_surgery.t * Seam_surgery.t option) option) Hashtbl.t = Hashtbl.create 4

(* An X or Z factor on logical 0 *)
let fits (f : Qec_ast.lfactor) : bool =
  (f.lkind = Qppm_ast.X || f.lkind = Qppm_ast.Z) && fold f.logical = Lit 0 && f.lsel = None

(* A family whose mask is read at run time keeps the canonical product, and so does one under explicit maintenance, which
   would maintain the members it reads with their undeformed checks. *)
let family_fits (fan : Qec_ast.fan) : bool = not (fan.finput || !Expand_maintenance.explicit_maintenance)

(* Blocks of one code, distinct as far as their patches tell *)
let one_code_on_distinct_blocks (e : env) (fixed : Qec_ast.ltarget) (factors : Qec_ast.ltarget) : bool =
  let codes = List.map (fun f -> (factor_code e f).Code.name) factors in
  let blocks = List.map (fun (f : Qec_ast.lfactor) -> (is_port f, pp (fold f.patch))) fixed in
  List.for_all (String.equal (List.hd codes)) codes
  && List.compare_lengths (List.sort_uniq compare blocks) blocks = 0

(* The product's letter: the members', else the more common one, else the first factor's *)
let letter_of (fixed : Qec_ast.ltarget) (fan : Qec_ast.fan option) : Qppm_ast.pkind =
  let count letter = List.length (List.filter (fun (f : Qec_ast.lfactor) -> f.lkind = letter) fixed) in
  match fan with
  | Some fan -> fan.ffactor.lkind
  | None ->
      let order = compare (count Qppm_ast.X) (count Qppm_ast.Z) in
      if order > 0 then Qppm_ast.X else if order < 0 then Qppm_ast.Z else (List.hd fixed).lkind

(* The certified construction for [fixed] blocks, and for a family that with no member read *)
let build ~(family : bool) ~(fixed : int) (view : int -> Code.block) (letter : Code.pauli) :
    Seam_surgery.t * Seam_surgery.t option =
  let certified surgery =
    Seam_surgery.certify surgery;
    surgery
  in
  if family then begin
    let blocks = fixed + representatives in
    let codes = Array.init blocks view in
    let all = (1 lsl representatives) - 1 in
    let reading mask =
      let coupled = Array.init blocks (fun i -> i < fixed || mask land (1 lsl (i - fixed)) <> 0) in
      Seam_surgery.bus codes letter ~coupled
    in
    for mask = 0 to all do
      Seam_surgery.certify (reading mask)
    done;
    (reading all, Some (reading 0))
  end
  else
    match fixed with
    | 1 -> (certified (Seam_surgery.build (view 0) letter), None)
    | 2 -> (certified (Seam_surgery.build ~b:(view 1) (view 0) letter), None)
    | _ -> (certified (Seam_surgery.bus (Array.init fixed view) letter), None)

(** The construction of a merge, where lattice surgery measures it. *)
let construction (e : env) (fixed : Qec_ast.ltarget) (fan : Qec_ast.fan option) : construction option =
  let factors = fixed @ List.map (fun (fan : Qec_ast.fan) -> fan.ffactor) (Option.to_list fan) in
  if
    (not !enabled) || e.families <> None || fixed = []
    || (not (List.for_all fits factors && Option.fold ~none:true ~some:family_fits fan))
    || not (one_code_on_distinct_blocks e fixed factors)
  then None
  else begin
    let code = factor_code e (List.hd factors) in
    let letter = letter_of fixed fan in
    let turned = Array.of_list (List.map (fun (f : Qec_ast.lfactor) -> f.lkind <> letter) fixed) in
    let pauli = if letter = Qppm_ast.Z then Code.PZ else Code.PX in
    let count = Array.length turned and family = fan <> None in
    let view i = if i < count && turned.(i) then Seam_surgery.hadamard code else code in
    let turns = String.concat "" (Array.to_list (Array.map (fun turn -> if turn then "H" else "-") turned)) in
    let key =
      String.concat "/" [ code.name; Code.pauli_pretty pauli; turns; (if family then "fan" else "") ]
    in
    let built =
      match Hashtbl.find_opt memo key with
      | Some known -> known
      | None ->
          let built =
            try Some (build ~family ~fixed:count view pauli) with Seam_surgery.Refused _ -> None
          in
          Hashtbl.replace memo key built;
          built
    in
    Option.map (fun (surgery, unread) -> { surgery; unread; turned }) built
  end

let reset () =
  enabled := false;
  Hashtbl.reset memo
