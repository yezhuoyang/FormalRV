(* Surgery windows, the shapes: each is generated once and reused. *)

open Gexpr
open Qec_ast
open Window_affine

(* Shapes and the pass's state *)

(* a window shape: its declarations, system name, ancilla (parts and bridges) and merged rows of one round *)
type shape = { decls : surgery_decl list; sys : string; anc : int; rows : int }

(* Imported declarations remain serialized, including when no window is selected.
   Neither an imported provider nor a generated shape may shadow another declaration. *)
let append_declarations existing added =
  let key = function
    | SPart p -> ("part", p.pname)
    | SSystem s -> ("system", s.sname)
    | SSym y -> ("symmetry", y.yname)
    | SCat c -> ("cat", c.cname)
  in
  List.fold_left
    (fun acc d ->
      match List.find_opt (fun old -> key old = key d) acc with
      | None -> acc @ [ d ]
      | Some old when old = d -> acc
      | Some _ ->
          let kind, name = key d in
          failwith (Printf.sprintf "conflicting surgery %s declaration: %s" kind name))
    existing added

(* shapes are generated once per process: [plan] and [apply] see the same shapes under the same names *)
let shape_cache : (string, shape) Hashtbl.t = Hashtbl.create 8

(* `lp-windows`: per system, the declared rows its slots measure beside the products (slot, row), in the order
   of the system's products after the trips' *)
let shape_extras : (string, (int * (Qppm_ast.pkind * int)) list) Hashtbl.t = Hashtbl.create 8

type env = {
  code : Code.block;
  port_code : Code.block option;
  orbits : Surgery_windows.orbits;
  shift : Surgery_generator.shift;
  data : string;
  wires : int;
      (* wires a data block holds (Lowering_context.data_per_block): the code's k unless laid out narrower *)
  idle : (unit, string) result;
      (* the residual labels of the data code hold no wire of the file ([residual_idle]) *)
  db_zero : bool; (* every call passes rv_database through from the program's 0 *)
  cap : int;
  mutable order : string list;
  mutable used : string list;
  mutable count : int; (* window statements, which number the windows' names *)
  mutable windows : int; (* windows run: a statement in a loop over a run of blocks is one per trip *)
  mutable log : string list;
  mutable unit_name : string; (* the unit being rewritten, for the log *)
}

(* `lp-windows`: the layers and parallel copies of a thickened window *)
let lp_layers () =
  match Option.bind (Sys.getenv_opt "FORMALRV_LP_LAYERS") int_of_string_opt with Some n -> n | None -> 1

let lp_copies () =
  match Option.bind (Sys.getenv_opt "FORMALRV_LP_COPIES") int_of_string_opt with Some n -> n | None -> 1

let rows_of (code_of : string -> Code.block) (parts : surgery_part list) (slots : string list) =
  List.fold_left
    (fun acc pn ->
      let p = List.find (fun (p : surgery_part) -> p.pname = pn) parts in
      acc + List.length (code_of p.pcode).stabs
      + List.length (List.filter (function PrNew _ | PrFlux _ -> true | _ -> false) p.prows))
    0 slots

(* The labels of a code from [kc] up hold no wire of the file: every logical index it names on a block of the
   families is a literal below kc or a remainder by a literal at most kc (the two forms R1 writes a wire's label
   in; a layout of at most kc wires a block, `prepare_qec --wires-per-block`, gives the second). *)
let residual_idle (file : qec_file) ~(families : string list) ~(kc : int) : (unit, string) result =
  let bad = ref None in
  let see where (f : lfactor) =
    if !bad = None && List.mem f.lfam families then
      match fold_ f.logical with
      | Lit j when j < kc -> ()
      | Mod (_, Lit p) when p <= kc -> ()
      | e -> bad := Some (Printf.sprintf "%s names the label %s of a %s block" where (Gexpr.pp e) f.lfam)
  in
  let rec walk where (p : prog) =
    match p with
    | Stmt s -> List.iter (see where) (try Qec_operand_families.factors s with Refused _ -> [])
    | Seq (a, b) ->
        walk where a;
        walk where b
    | ForRange (_, _, _, b) | Guard (_, b) -> walk where b
    | _ -> ()
  in
  walk "the program" file.body;
  List.iter (fun (g : gadget) -> walk ("gadget " ^ g.gname) g.gbody) file.gadgets;
  match !bad with None -> Ok () | Some m -> Error m

(* A window of a code with residual pairs also measures the declared residual rows on its columns and rows. It
   is built only when those labels are idle in the whole file, so that the rows act on logical qubits no
   statement addresses. *)
let residual_rows env sys (extras : (int * (Qppm_ast.pkind * int)) list) =
  if extras <> [] then begin
    (match env.idle with
    | Ok () -> ()
    | Error m ->
        raise
          (Lp_merged_codes.Refused
             (Printf.sprintf
                "%s: the window also measures %d declared residual rows, and %s; lay the program out on the \
                 canonical labels (--wires-per-block %d)"
                sys (List.length extras) m (env.orbits.nfree * env.orbits.ell))));
    Hashtbl.replace shape_extras sys extras
  end

(* The shape of a star whose ports have the factors [kinds] (sorted, one part each after the data part).  A
   port's part depends on the port code, its factor and the thickening only, so every window with that port
   declares it under one name and the file holds it once (append_declarations refuses two different parts of one
   name): one round unit and one certificate for the ports of every window. *)
let port_name (pc : Code.block) (factors : (Qppm_ast.pkind * int) list) : string =
  let pp = Qppm_ast.pkind_pretty in
  let tag =
    match factors with
    | [ (l, i) ] -> Printf.sprintf "%s%d" (pp l) i
    | (l, i) :: rest
      when List.for_all2
             (fun (l', i') j -> l' = l && i' = i + j)
             rest
             (List.init (List.length rest) (fun j -> j + 1)) ->
        Printf.sprintf "%s%dto%d" (pp l) i (i + List.length rest)
    | fl ->
        "M"
        ^ String.sub
            (Digest.to_hex
               (Digest.string
                  (String.concat "," (List.map (fun (l, i) -> Printf.sprintf "%s%d" (pp l) i) fl))))
            0 10
  in
  Printf.sprintf "LpPort%s%s_%dx%d" tag pc.Code.name (lp_layers ()) (lp_copies ())

(* [kinds]: the factors of each port part after the data part, in the builder's order: one factor a part for a
   star (`Lp_merged_codes.build_star`), the factors of a port block for `Lp_merged_codes.build_ports` *)
let star_shape code_of (pc : Code.block) (kinds : (Qppm_ast.pkind * int) list list)
    (st : Lp_merged_codes.star) : shape =
  let parts, system =
    match st.Lp_merged_codes.parts with
    | d :: ps when List.length ps = List.length kinds ->
        let shared = List.map2 (fun (p : surgery_part) fl -> (p.pname, port_name pc fl)) ps kinds in
        ( d :: List.map (fun (p : surgery_part) -> { p with pname = List.assoc p.pname shared }) ps,
          {
            st.Lp_merged_codes.ssystem with
            srows =
              List.map
                (function
                  | SrSlot (lo, hi, n) when List.mem_assoc n shared -> SrSlot (lo, hi, List.assoc n shared)
                  | r -> r)
                st.Lp_merged_codes.ssystem.srows;
          } )
    | ps -> (ps, st.Lp_merged_codes.ssystem)
  in
  let slots =
    List.concat_map (function SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> []) system.srows
  in
  let anc =
    st.Lp_merged_codes.bridges
    + List.fold_left
        (fun acc pn -> acc + (List.find (fun (p : surgery_part) -> p.pname = pn) parts).pancilla)
        0 slots
  in
  {
    decls = List.map (fun p -> SPart p) parts @ [ SSystem system ];
    sys = system.sname;
    anc;
    rows =
      rows_of code_of parts slots
      + List.length (List.filter (function SrFlux _ -> true | _ -> false) system.srows);
  }

(* the window of a shape, generated once: single products on the data block, or two-body products with a port *)
let shape_of env letter labels (port : (Qppm_ast.pkind * int) option) : shape =
  let key =
    Printf.sprintf "%s/%s|%s|%s|%s" env.code.name
      (match env.port_code with Some c -> c.name | None -> "-")
      (Qppm_ast.pkind_pretty letter)
      (String.concat "," (List.map string_of_int labels))
      (match port with None -> "-" | Some (l, i) -> Printf.sprintf "%s%d" (Qppm_ast.pkind_pretty l) i)
  in
  if not (List.mem key env.order) then env.order <- env.order @ [ key ];
  match Hashtbl.find_opt shape_cache key with
  | Some s -> s
  | None ->
      let name =
        Printf.sprintf "W%s%s%d" (Qppm_ast.pkind_pretty letter)
          (if port = None then "" else "P")
          (Hashtbl.length shape_cache)
      in
      let code_of n =
        if n = env.code.name then env.code
        else
          match env.port_code with
          | Some c when c.name = n -> c
          | _ -> failwith ("surgery-windows: no code " ^ n)
      in
      let s =
        match port with
        | None when !(Optional_passes.lp_windows.cell) ->
            let kc = env.orbits.nfree * env.orbits.ell in
            let b =
              Lp_merged_codes.build ~kc ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) env.code
                (List.map (fun l -> [ (letter, l) ]) labels)
            in
            residual_rows env b.Lp_merged_codes.system.sname
              (List.map
                 (function
                   | [ f ] -> (0, f)
                   | _ ->
                       raise
                         (Lp_merged_codes.Refused
                            (name ^ ": the window also measures a product of declared rows")))
                 b.Lp_merged_codes.extra);
            {
              decls = [ SPart b.Lp_merged_codes.part; SSystem b.Lp_merged_codes.system ];
              sys = b.Lp_merged_codes.system.sname;
              anc = b.Lp_merged_codes.part.pancilla;
              rows = rows_of code_of [ b.Lp_merged_codes.part ] [ b.Lp_merged_codes.part.pname ];
            }
        | Some (pl, pi) when !(Optional_passes.lp_windows.cell) ->
            let pc =
              match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code"
            in
            let kc = env.orbits.nfree * env.orbits.ell in
            let st =
              Lp_merged_codes.build_star ~kc
                ~port_kc:(if pc.name = env.code.name then kc else pc.k)
                ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) env.code pc
                (List.map (fun l -> ((letter, l), (pl, pi))) labels)
            in
            residual_rows env st.Lp_merged_codes.ssystem.sname st.Lp_merged_codes.sextra;
            star_shape code_of pc [ [ (pl, pi) ] ] st
        | None ->
            let b, _ =
              Surgery_generator.build_sym ~shift:env.shift ~name env.code
                (List.map (fun l -> [ (letter, l) ]) labels)
            in
            let w = b.Surgery_generator.window in
            {
              decls = [ SPart w.part; SSystem w.system ];
              sys = w.system.sname;
              anc = w.part.pancilla;
              rows = rows_of code_of [ w.part ] [ w.part.pname ];
            }
        | Some (pl, pi) ->
            let pc =
              match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code"
            in
            let t = List.length labels in
            let w =
              Surgery_generator.generate_system
                ~shift:(fun s -> if s = 0 then Some env.shift else None)
                ~name
                (env.code :: List.init t (fun _ -> pc))
                (List.mapi (fun j l -> [ (0, letter, l); (j + 1, pl, pi) ]) labels)
            in
            let slots =
              List.concat_map
                (function SrSlot (lo, hi, p) -> List.init (hi - lo) (fun _ -> p) | _ -> [])
                w.bsystem.srows
            in
            let anc =
              w.bsystem.sbridges
              + List.fold_left
                  (fun acc pn -> acc + (List.find (fun (p : surgery_part) -> p.pname = pn) w.parts).pancilla)
                  0 slots
            in
            {
              decls = List.map (fun p -> SPart p) w.parts @ [ SSystem w.bsystem ];
              sys = w.bsystem.sname;
              anc;
              rows = rows_of code_of w.parts slots;
            }
      in
      Hashtbl.replace shape_cache key s;
      s

(* `joint-windows`: the window of products with different letters and ports on one data block, generated once:
   each item a data letter and label and, for a two-body product, its port's factor (all items with a port, or
   none).  None when the builder refuses the set or the window would also measure a declared residual row. *)
let joint_shape env (items : (Qppm_ast.pkind * int * (Qppm_ast.pkind * int) option) list) : shape option =
  let pp = Qppm_ast.pkind_pretty in
  let key =
    Printf.sprintf "%s/%s|J|%s" env.code.name
      (match env.port_code with Some c -> c.name | None -> "-")
      (String.concat ","
         (List.map
            (fun (l, s, p) ->
              Printf.sprintf "%s%d%s" (pp l) s
                (match p with None -> "" | Some (pl, pi) -> Printf.sprintf ":%s%d" (pp pl) pi))
            items))
  in
  let found =
    match Hashtbl.find_opt shape_cache key with
    | Some s -> Some s
    | None ->
        let ported = List.for_all (fun (_, _, p) -> p <> None) items in
        let name = Printf.sprintf "WJ%s%d" (if ported then "P" else "") (Hashtbl.length shape_cache) in
        let code_of n =
          if n = env.code.name then env.code
          else
            match env.port_code with
            | Some c when c.name = n -> c
            | _ -> failwith ("surgery-windows: no code " ^ n)
        in
        let kc = env.orbits.nfree * env.orbits.ell in
        let built =
          try
            if ported then begin
              let pc =
                match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code"
              in
              let st =
                Lp_merged_codes.build_star ~kc
                  ~port_kc:(if pc.name = env.code.name then kc else pc.k)
                  ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) env.code pc
                  (List.map (fun (l, s, p) -> ((l, s), Option.get p)) items)
              in
              if st.Lp_merged_codes.sextra <> [] then None
              else
                Some
                  (star_shape code_of pc
                     (List.map
                        (fun f -> [ f ])
                        (List.sort_uniq compare (List.map (fun (_, _, p) -> Option.get p) items)))
                     st)
            end
            else if List.exists (fun (_, _, p) -> p <> None) items then None
            else begin
              let b =
                Lp_merged_codes.build ~kc ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) env.code
                  (List.map (fun (l, s, _) -> [ (l, s) ]) items)
              in
              if b.Lp_merged_codes.extra <> [] then None
              else
                Some
                  {
                    decls = [ SPart b.Lp_merged_codes.part; SSystem b.Lp_merged_codes.system ];
                    sys = b.Lp_merged_codes.system.sname;
                    anc = b.Lp_merged_codes.part.pancilla;
                    rows = rows_of code_of [ b.Lp_merged_codes.part ] [ b.Lp_merged_codes.part.pname ];
                  }
            end
          with Lp_merged_codes.Refused _ -> None
        in
        Option.iter (Hashtbl.replace shape_cache key) built;
        built
  in
  if found <> None && not (List.mem key env.order) then env.order <- env.order @ [ key ];
  found

(* `shared-ports`: the window of products of a data block's labels with labels of port blocks, a port block with
   the factors of several products: each item a data letter and label, the port block (0, 1, ..) and its factor
   there.  Generated once. *)
let ports_shape env (items : (Qppm_ast.pkind * int * (int * (Qppm_ast.pkind * int))) list) : shape =
  let pp = Qppm_ast.pkind_pretty in
  let key =
    Printf.sprintf "%s/%s|S|%s" env.code.name
      (match env.port_code with Some c -> c.name | None -> "-")
      (String.concat ","
         (List.map (fun (l, s, (sl, (pl, pi))) -> Printf.sprintf "%s%d:%d.%s%d" (pp l) s sl (pp pl) pi) items))
  in
  if not (List.mem key env.order) then env.order <- env.order @ [ key ];
  match Hashtbl.find_opt shape_cache key with
  | Some s -> s
  | None ->
      let pc = match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code" in
      let name = Printf.sprintf "WSP%d" (Hashtbl.length shape_cache) in
      let code_of n =
        if n = env.code.name then env.code
        else if n = pc.name then pc
        else failwith ("surgery-windows: no code " ^ n)
      in
      let kc = env.orbits.nfree * env.orbits.ell in
      let st =
        Lp_merged_codes.build_ports ~kc
          ~port_kc:(if pc.name = env.code.name then kc else pc.k)
          ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) env.code pc
          (List.map (fun (l, s, p) -> ((l, s), p)) items)
      in
      residual_rows env st.Lp_merged_codes.ssystem.sname st.Lp_merged_codes.sextra;
      (* the builder's port parts: the distinct factor lists of the port blocks, sorted *)
      let nslots = 1 + List.fold_left (fun acc (_, _, (sl, _)) -> max acc sl) (-1) items in
      let facs =
        List.init nslots (fun sl ->
            List.filter_map (fun (_, _, (sl', f)) -> if sl' = sl then Some f else None) items)
      in
      let s = star_shape code_of pc (List.sort_uniq compare facs) st in
      Hashtbl.replace shape_cache key s;
      s

(* `shared-ports`: the window that reads out the labels 0 .. n - 1 of a port block in one letter.  Generated once. *)
let readout_shape env (letter : Qppm_ast.pkind) (n : int) : shape =
  let pc = match env.port_code with Some c -> c | None -> failwith "surgery-windows: no port code" in
  let key = Printf.sprintf "%s|R|%s|%d" pc.name (Qppm_ast.pkind_pretty letter) n in
  if not (List.mem key env.order) then env.order <- env.order @ [ key ];
  match Hashtbl.find_opt shape_cache key with
  | Some s -> s
  | None ->
      let name = Printf.sprintf "WR%s%d" (Qppm_ast.pkind_pretty letter) (Hashtbl.length shape_cache) in
      let kc = if pc.name = env.code.name then env.orbits.nfree * env.orbits.ell else pc.k in
      let b =
        Lp_merged_codes.build ~kc ~name ~layers:(lp_layers ()) ~copies:(lp_copies ()) pc
          (List.init n (fun j -> [ (letter, j) ]))
      in
      if b.Lp_merged_codes.extra <> [] then
        raise
          (Lp_merged_codes.Refused
             (name ^ ": the readout of a port block also measures a declared residual row"));
      let s =
        {
          decls = [ SPart b.Lp_merged_codes.part; SSystem b.Lp_merged_codes.system ];
          sys = b.Lp_merged_codes.system.sname;
          anc = b.Lp_merged_codes.part.pancilla;
          rows = rows_of (fun _ -> pc) [ b.Lp_merged_codes.part ] [ b.Lp_merged_codes.part.pname ];
        }
      in
      Hashtbl.replace shape_cache key s;
      s

(* the data wire of one data factor: patch = W / k and logical = W % k, or both literal; rv_database read as 0
   when every call passes it through from 0 *)
let wire_of env (f : lfactor) : idx option =
  if f.lfam <> env.data then None
  else
    let z e = if env.db_zero then fold_ (subst_idx [ ("rv_database", Lit 0) ] e) else fold_ e in
    let k = env.wires in
    match (z f.patch, z f.logical) with
    | Div (w, Lit k1), Mod (w', Lit k2) when k1 = k && k2 = k && w = w' -> Some w
    | Lit p, Lit l -> Some (Lit ((p * k) + l))
    | _ -> None
