(* C2, merges: a merge measures its declared product, under every identification of its blocks. *)

open Gexpr
open Sysc_ir
module T = Sysc_stab
open Fragment_simulation

(* Merges *)

let rec partitions = function
  | [] -> [ [] ]
  | x :: rest ->
      List.concat_map
        (fun p ->
          ([ x ] :: p) :: List.mapi (fun i _ -> List.mapi (fun j b -> if i = j then x :: b else b) p) p)
        (partitions rest)

(* Side conditions a merge needs and the .qec defers to its source (`commuting=required`):
   an identification of blocks under which the declared product is not an observable. *)
let obligations : string list ref = ref []

exception Undefined of string

(* The emitted loop is a deterministic function of the code and the merge's shape: each
   factor's letter, logical index and register, which factors name the same block, which
   blocks may be equal at all, and the rounds.  Two merges of one shape simulate
   isomorphically, so each shape is checked once; a cached result records the undefined
   identifications by block position and is rendered with each instance's own blocks. *)
let shape_memo : (string, int * int list list list) Hashtbl.t = Hashtbl.create 64

(* A data block's identity: its patch, and in a multi-code file (P2-sys) its family too, since two
   families never share a block. *)
let block_key (c : Expand_env.merge_cert) (f : Qec_ast.lfactor) : string =
  match c.Expand_env.mc_multi with
  | None -> Polynomial_forms.canon_key f.Qec_ast.patch
  | Some _ -> f.Qec_ast.lfam ^ "/" ^ Polynomial_forms.canon_key f.Qec_ast.patch

(* The distinct data blocks of a merge, in first-occurrence order: key, family and patch. *)
let data_blocks (c : Expand_env.merge_cert) : (string * (string * idx)) list =
  List.fold_left
    (fun acc (_, f, _) ->
      if Expand_operands.is_port f then acc
      else
        let k = block_key c f in
        if List.mem_assoc k acc then acc else acc @ [ (k, (f.Qec_ast.lfam, f.Qec_ast.patch)) ])
    [] c.Expand_env.mc_factors

let may_equal (a : idx) (b : idx) =
  let ta, ca = Exact_forms.exact (fold a) and tb, cb = Exact_forms.exact (fold b) in
  not (ta = tb && ca <> cb)

let may_equal_blocks ((fa, a) : string * idx) ((fb, b) : string * idx) = fa = fb && may_equal a b

(* Each factor's code (the file's one code, or its family's) and its block's data address. *)
let factor_codes (code : Code.block) (c : Expand_env.merge_cert) : (Code.block * idx) list =
  match c.Expand_env.mc_multi with
  | None -> List.map (fun (_, f, _) -> (code, Mul (f.Qec_ast.patch, Lit code.Code.n))) c.Expand_env.mc_factors
  | Some m -> List.combine m.Expand_env.mcodes m.Expand_env.mbases

let merge_shape (c : Expand_env.merge_cert) : string =
  let blocks = data_blocks c in
  let pos_of f =
    let k = block_key c f in
    let rec go i = function [] -> -1 | (x, _) :: r -> if x = k then i else go (i + 1) r in
    go 0 blocks
  in
  (* A port (logical-ancilla block) enters the simulation only through which factors
     name the same port: its key is its first-occurrence position among the merge's
     ports, not its address. *)
  let ports =
    List.fold_left
      (fun acc (_, f, _) ->
        if not (Expand_operands.is_port f) then acc
        else
          let k = Polynomial_forms.canon_key f.Qec_ast.patch in
          if List.mem k acc then acc else acc @ [ k ])
      [] c.Expand_env.mc_factors
  in
  let ppos k =
    let rec go i = function [] -> -1 | x :: r -> if x = k then i else go (i + 1) r in
    go 0 ports
  in
  let factors =
    String.concat ";"
      (List.map
         (fun (_, f, j) ->
           Printf.sprintf "%s%d%s"
             (Qppm_ast.pkind_pretty f.Qec_ast.lkind)
             j
             (if Expand_operands.is_port f then
                "p" ^ string_of_int (ppos (Polynomial_forms.canon_key f.Qec_ast.patch))
              else "@" ^ string_of_int (pos_of f)))
         c.Expand_env.mc_factors)
  in
  let eqs =
    String.concat ""
      (List.concat_map
         (fun (_, x) -> List.map (fun (_, y) -> if may_equal_blocks x y then "1" else "0") blocks)
         blocks)
  in
  (* a multi-code merge's shape includes each factor's code *)
  let codes =
    match c.Expand_env.mc_multi with
    | None -> ""
    | Some m -> "|" ^ String.concat "," (List.map (fun (b : Code.block) -> b.Code.name) m.Expand_env.mcodes)
  in
  (* and how each factor is measured: a merge is checked once per construction, not only per
     product (`mc_build`) *)
  Printf.sprintf "%s|%s|r%d|%b%s|%s" factors eqs c.mc_rounds c.mc_commuting codes c.Expand_env.mc_build

let render_condition (c : Expand_env.merge_cert) (part : int list list) : string =
  let blocks = Array.of_list (List.map fst (data_blocks c)) in
  String.concat " and "
    (List.filter_map
       (fun cls ->
         match cls with
         | _ :: _ :: _ -> Some (String.concat " = " (List.map (fun i -> blocks.(i)) cls))
         | _ -> None)
       part)

let record_undefined (c : Expand_env.merge_cert) (parts : int list list list) =
  List.iter
    (fun part ->
      let cond = render_condition c part in
      if c.Expand_env.mc_commuting then
        mismatch
          "%s: the .qec claims the merge's factors commute, but their product is not an observable when %s"
          c.mc_unit cond
      else
        obligations :=
          Printf.sprintf
            "%s: a merge is defined only when not (%s); the .qec defers this (commuting=required) to its \
             source preconditions"
            c.mc_unit cond
          :: !obligations)
    parts

(* A merge's check under one identification of its blocks, prepared (every name evaluated, on the caller's
   domain, under the unit's facts) to run on any domain: the simulation's plan, the records of the last check
   pair, and the declared observable and sign (or what evaluating them raised, raised where the check reads them). *)
type merge_job = {
  mj_unit : string;
  mj_what : string;
  mj_plan : plan;
  mj_lasts : (string, exn) result array;
  mj_obs : ((string * Code.pauli) list * bool, exn) result;
}

(* The identifications a merge is checked under (as block positions, for `record_undefined`), each prepared;
   a preparation that fails is the last one *)
let prepare_merge (code : Code.block) (c : Expand_env.merge_cert) :
    (int list list * (merge_job, exn) result) list =
  let codes = factor_codes code c in
  let positions = List.map fst (data_blocks c) in
  let pos k =
    let rec go i = function [] -> -1 | x :: r -> if x = k then i else go (i + 1) r in
    go 0 positions
  in
  (* Data blocks are the patch expressions of data factors (with their family, multi-code); ports
     never alias. *)
  let blocks =
    List.sort_uniq compare
      (List.filter_map
         (fun (_, f, _) -> if Expand_operands.is_port f then None else Some (block_key c f))
         c.Expand_env.mc_factors)
  in
  if List.length blocks > 5 then mismatch "%s: a merge over more than five symbolic data blocks" c.mc_unit;
  (* Every data index a factor names, as (block, offset): qubit i of a factor's block at its
     address plus i, its own code's n qubits. *)
  let where = Hashtbl.create 64 in
  List.iter2
    (fun (_, f, _) ((fc : Code.block), base) ->
      if not (Expand_operands.is_port f) then
        for i = 0 to fc.Code.n - 1 do
          Hashtbl.replace where ("d:" ^ Polynomial_forms.canon_key (Add (base, Lit i))) (block_key c f, i)
        done)
    c.mc_factors codes;
  let port_keys = Hashtbl.create 64 in
  List.iter
    (List.iter (fun (q, _) -> match q with QG _ -> Hashtbl.replace port_keys (raw_key [] q) () | _ -> ()))
    c.mc_sites;
  (* Only identifications that can hold: two blocks whose exact linear forms have the same
     variable part and different constants are never equal. *)
  let patch_of = data_blocks c in
  let possible part =
    List.for_all
      (fun cls ->
        List.for_all
          (fun a ->
            List.for_all
              (fun b -> a = b || may_equal_blocks (List.assoc a patch_of) (List.assoc b patch_of))
              cls)
          cls)
      part
  in
  (* A parametric merge is simulated with its blocks distinct; its other instances
     (other representatives, identified blocks) follow by the template lemma. *)
  let partitions =
    if c.Expand_env.mc_parametric then [ List.map (fun b -> [ b ]) blocks ]
    else List.filter possible (partitions blocks)
  in
  let prepare_part part =
    let rep b = List.hd (List.find (fun cls -> List.mem b cls) part) in
    let key env q =
      let k = raw_key env q in
      match Hashtbl.find_opt where k with Some (b, i) -> Printf.sprintf "B[%s]#%d" (rep b) i | None -> k
    in
    let is_data k = (String.length k > 2 && String.sub k 0 2 = "B[") || Hashtbl.mem port_keys k in
    let split = (Meas (Sys_ast.BZ, c.mc_helper, BI ("split", Lit 0, Lit 1)), []) in
    let plan = prepare ~key ~is_data ~plus:[ c.mc_helper ] ~recycle:true (unroll [] c.mc_loop @ [ split ]) in
    let s, lo = c.mc_parity in
    let r = c.mc_rounds in
    let last j = try Ok ("c:" ^ ck [ (s, r - 1) ] (Add (lo, Lit ((2 * (r - 1)) + j)))) with e -> Error e in
    (* The declared product: the signed rows, multiplied site by site with the
       phase kept (X Z = -iY, Z X = iY, ...).  It is an observable only when the
       total phase is real. *)
    let mul p q =
      match (p, q) with
      | Code.PX, Code.PZ -> (Some Code.PY, 3)
      | Code.PZ, Code.PX -> (Some Code.PY, 1)
      | Code.PX, Code.PY -> (Some Code.PZ, 1)
      | Code.PY, Code.PX -> (Some Code.PZ, 3)
      | Code.PY, Code.PZ -> (Some Code.PX, 1)
      | Code.PZ, Code.PY -> (Some Code.PX, 3)
      | _ -> (None, 0)
    in
    let obs () =
      let obs, phase =
        List.fold_left2
          (fun (acc, ph) ((_, f, j), (fc, _)) sites ->
            let row = Expand_operands.factor_row fc f.Qec_ast.lkind j in
            List.fold_left
              (fun (acc, ph) (q, p) ->
                let k = key [] q in
                match List.assoc_opt k acc with
                | None -> (acc @ [ (k, p) ], ph)
                | Some p' ->
                    let r, dph = mul p' p in
                    let acc = List.remove_assoc k acc in
                    ((match r with Some r -> acc @ [ (k, r) ] | None -> acc), ph + dph))
              (acc, ph + if row.Code.negative then 2 else 0)
              sites)
          ([], 0) (List.combine c.mc_factors codes) c.mc_sites
      in
      let negative =
        match phase mod 4 with
        | 0 -> false
        | 2 -> true
        | _ -> raise (Undefined (String.concat "," (List.map fst obs)))
      in
      (obs, negative)
    in
    let what =
      Printf.sprintf "%s merge (blocks %s)" c.mc_unit
        (String.concat " | " (List.map (String.concat " = ") part))
    in
    {
      mj_unit = c.mc_unit;
      mj_what = what;
      mj_plan = plan;
      mj_lasts = [| last 0; last 1 |];
      mj_obs = (try Ok (obs ()) with e -> Error e);
    }
  in
  let rec go = function
    | [] -> []
    | part :: rest -> (
        let at = List.map (List.map pos) part in
        match prepare_part part with job -> (at, Ok job) :: go rest | exception e -> [ (at, Error e) ])
  in
  go partitions

(* the simulation and comparison of a prepared partition: its times *)
let run_merge (j : merge_job) : float * float =
  let t0 = Unix.gettimeofday () in
  let sim = run j.mj_plan in
  let t1 = Unix.gettimeofday () in
  let last i =
    match j.mj_lasts.(i) with
    | Error e -> raise e
    | Ok k -> (
        match Hashtbl.find_opt sim.outs k with
        | Some o -> o
        | None ->
            (* name the cell and some record cells the rounds did write, to tell a missing write
               from an address read in another form *)
            let written =
              Hashtbl.fold
                (fun k _ acc -> if String.length k > 2 && String.sub k 0 2 = "c:" then k :: acc else acc)
                sim.outs []
            in
            let cut s = if String.length s <= 160 then s else String.sub s 0 160 ^ "..." in
            let shown = List.filteri (fun i _ -> i < 4) (List.sort compare written) in
            mismatch "%s: the merge's last check pair is not written (%s; %d record cells written%s)"
              j.mj_what (cut k) (List.length written)
              (if shown = [] then "" else ", e.g. " ^ String.concat " " (List.map cut shown)))
  in
  let outcome = T.axor (last 0) (last 1) in
  let obs, negative = match j.mj_obs with Ok r -> r | Error e -> raise e in
  if obs = [] then begin
    if outcome <> T.aconst negative then
      mismatch "%s: the product is the identity but the reported outcome is %s" j.mj_what
        (T.aff_pretty outcome)
  end
  else against ~what:j.mj_what sim obs negative outcome;
  (t1 -. t0, Unix.gettimeofday () -. t1)

let reset () =
  obligations := [];
  Hashtbl.reset shape_memo
