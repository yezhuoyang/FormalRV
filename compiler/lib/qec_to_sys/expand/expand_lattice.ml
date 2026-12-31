(* P2 expand, merges measured by lattice surgery. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Expand_maintenance
open Expand_rotations
open Expand_windows

(* Lattice surgery (`lattice-surgery`)

   A canonical merge of logicals 0 of planar blocks of one code, X or Z, is measured by lattice surgery
   (Seam_surgery, built from the declarations and certified: the rows commute, they measure the product
   and nothing else, the merged code keeps the other logicals, the byproducts are right).  The `.qec` is
   unchanged; this is its lowering.
   - One block or two: the seam strip.  Two of different letters: B is turned by H on every qubit around
     the merge, its code then the Hadamard view of A's (Seam_surgery.hadamard), so the product is of one
     letter.
   - Three or more, or a family (a fan): the bus, w rows deep along every block, one segment a block; a
     factor of the other letter is turned as above; a family's members are the segments after the fixed
     factors', each read or not as its mask says (member_present, member_absent): a member not read is left
     alone, and the bus keeps its own near edge along it.  As in the canonical extraction, a member's slots
     are decoded whether or not it is read (L3's masked slots: decoded, never written); the product reads
     only the slots written.  A mask read at run time (`mask=input`), or explicit maintenance (which would
     maintain the members read with their undeformed checks), keeps the canonical product.  A family is built with [fan_members]
     representative members and certified with every pattern of them read or not; its units are the same
     for every member.
   The ladder or cat of the canonical product spreads one fault along the logical (Stim: circuit distance
   1); these checks are low weight and measured every round (distance d, docs/design/STIM_LER_EXPORT.md,
   "Lattice surgery").
   The rows go to round units as a surgery window's (C2 checks each row's circuit as a window row's,
   Window_templates.check_window): each block's own checks (deformed where they meet the ancilla) and its
   faces with the ancilla; on a bus, each segment's faces, the faces past the last segment and a member's
   near edge when it is not read, a bus segment being the block of its units.  The strip or bus qubits a
   unit reaches outside its block are its bridge sites.  For a Z product the ancilla is Hadamard-rotated
   into the windows' convention: prepared |0>, its letters exchanged, read in Z.
   - The merge prepares the ancilla and turns the blocks of the other letter.
   - The extraction runs the merged rounds: the blocks' own rows into the declared syndrome band,
     slot-major as the canonical extraction lays it out (a member's in its slot), the other units' rows
     into an invented band; each round writes its product's parity to the outcome band's even bit and the
     helper's X (|+>: 0) to its odd bit, so the last two bits read the product, as the canonical merge's
     do.
   - The split reads the ancilla in Z, decodes it, reads the helper in Z as the canonical split does, turns
     the blocks back and applies each byproduct (a block's logical of the product's letter: its factor's
     own letter once turned back) on the parity of its line; a member's line is the first block's riser,
     the run along the bus to its segment (a prefix of segment parities) and its own riser. *)
let lattice_surgery = ref false
let lattice_memo : (string, (Seam_surgery.t * Seam_surgery.t option) option) Hashtbl.t = Hashtbl.create 4

(* the round units that measure blocks' own checks (deformed where they meet the ancilla), with whether
   each block is an encoded ancilla: L2 counts a call as a round of each *)
let lattice_block_units : (string, bool list) Hashtbl.t = Hashtbl.create 4

(* every lattice round unit: one layered round, routed as one (P4, `route-rounds`) *)
let lattice_units : (string, unit) Hashtbl.t = Hashtbl.create 4
let is_lattice_unit n = Hashtbl.mem lattice_units n

(* the representative members a family's bus is built and certified with *)
let fan_members = 3

let lattice_factor_ok (f : Qec_ast.lfactor) =
  (f.Qec_ast.lkind = Qppm_ast.X || f.Qec_ast.lkind = Qppm_ast.Z)
  && fold f.Qec_ast.logical = Lit 0
  && f.Qec_ast.lsel = None

(* The construction of a merge, when lattice surgery measures it: the construction (a family's with its
   representative members), the same with no member read (a family's near edges), and which fixed factors
   are turned *)
let lattice_of (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) =
  if (not !lattice_surgery) || e.families <> None || tgt = [] then None
  else
    let fan = m.Qec_ast.mfan in
    let factors = tgt @ match fan with Some fn -> [ fn.Qec_ast.ffactor ] | None -> [] in
    (* a family whose mask is read at run time keeps the canonical product, and so does one under explicit
     maintenance (it would maintain the members it reads with their undeformed checks) *)
    if
      (not (List.for_all lattice_factor_ok factors))
      || match fan with Some fn -> fn.Qec_ast.finput || !explicit_maintenance | None -> false
    then None
    else
      let codes = List.map (factor_code e) factors in
      let c0 = List.hd codes in
      (* one code; distinct blocks as far as their patches tell *)
      let keys = List.map (fun f -> (is_port f, pp (fold f.Qec_ast.patch))) tgt in
      if
        List.exists (fun (c : Code.block) -> c.Code.name <> c0.Code.name) codes
        || List.length (List.sort_uniq compare keys) <> List.length keys
      then None
      else
        let nfix = List.length tgt in
        let count l = List.length (List.filter (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind = l) tgt) in
        (* the product's letter: the members', else the more common one, else the first factor's *)
        let letter =
          match fan with
          | Some fn -> fn.Qec_ast.ffactor.Qec_ast.lkind
          | None ->
              if count Qppm_ast.X > count Qppm_ast.Z then Qppm_ast.X
              else if count Qppm_ast.Z > count Qppm_ast.X then Qppm_ast.Z
              else (List.hd tgt).Qec_ast.lkind
        in
        let turned = Array.of_list (List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind <> letter) tgt) in
        let l = if letter = Qppm_ast.Z then Code.PZ else Code.PX in
        let view i = if i < nfix && turned.(i) then Seam_surgery.hadamard c0 else c0 in
        let key =
          Printf.sprintf "%s/%s/%s/%s" c0.Code.name (Code.pauli_pretty l)
            (String.concat "" (Array.to_list (Array.map (fun b -> if b then "H" else "-") turned)))
            (if fan = None then "" else "fan")
        in
        let built =
          match Hashtbl.find_opt lattice_memo key with
          | Some x -> x
          | None ->
              let x =
                try
                  Some
                    (match fan with
                    | None when nfix <= 2 ->
                        let t =
                          if nfix = 1 then Seam_surgery.build c0 l else Seam_surgery.build ~b:(view 1) c0 l
                        in
                        Seam_surgery.certify t;
                        (t, None)
                    | None ->
                        let t = Seam_surgery.bus (Array.init nfix view) l in
                        Seam_surgery.certify t;
                        (t, None)
                    | Some _ ->
                        let k = nfix + fan_members in
                        let codes = Array.init k view in
                        let pattern mask =
                          Seam_surgery.bus codes l
                            ~coupled:(Array.init k (fun i -> i < nfix || mask land (1 lsl (i - nfix)) <> 0))
                        in
                        for mask = 0 to (1 lsl fan_members) - 1 do
                          Seam_surgery.certify (pattern mask)
                        done;
                        (pattern ((1 lsl fan_members) - 1), Some (pattern 0)))
                with Seam_surgery.Refused _ -> None
              in
              Hashtbl.replace lattice_memo key x;
              x
        in
        Option.map (fun (t, edge) -> (t, edge, turned)) built

(* The round unit of [rows] of [t] (each with whether the product reads it): its block is [home] (merged
   indices in local order), the ancilla qubits it reaches outside them its bridges ([bridges]: the strip's,
   every one), offsets from [seg_first]; registered once by name, as a surgery window's round unit (C2
   checks its rows) *)
let lattice_template (e : env) ~(wname : string) (t : Seam_surgery.t) ~(name : string -> string)
    ~(homes : (int array * bool) list) ~(own : bool) ~(part : int * int) ~(seg_first : int)
    ?(split : int option) ?(bands : (string * int) list option) (rows : (Code.oper * bool) list) : ltemplate =
  let ab = Seam_surgery.anc_base t in
  let o = Seam_surgery.other t.Seam_surgery.letter in
  let prod = List.map snd rows and rows = List.map fst rows in
  let homes = List.filter (fun (h, _) -> h <> [||]) homes in
  let port = match homes with (_, p) :: _ -> p | [] -> false in
  let starts =
    List.rev (snd (List.fold_left (fun (k, acc) (h, _) -> (k + Array.length h, k :: acc)) (0, []) homes))
  in
  let n = List.fold_left (fun k (h, _) -> k + Array.length h) 0 homes and p0, pc = part in
  let n0 = match homes with (h, _) :: _ -> Array.length h | [] -> 0 in
  let local = Hashtbl.create 64 in
  List.iter2 (fun (h, _) s -> Array.iteri (fun j q -> Hashtbl.replace local q (s + j)) h) homes starts;
  for a = 0 to pc - 1 do
    Hashtbl.replace local (p0 + a) (n + a)
  done;
  let outside =
    List.sort_uniq compare
      (List.concat_map
         (fun (h : Code.oper) -> List.filter (fun q -> not (Hashtbl.mem local q)) (List.map fst h.Code.sites))
         rows)
  in
  if List.exists (fun q -> q < ab) outside then
    refuse "%s: a lattice round unit reaches another block's data" e.unit_name;
  List.iteri (fun j q -> Hashtbl.replace local q (n + pc + j)) outside;
  let rs =
    Array.of_list
      (List.map
         (fun (h : Code.oper) ->
           {
             h with
             Code.sites =
               List.map
                 (fun (q, p) ->
                   (Hashtbl.find local q, if q >= ab && o = Code.PX then Seam_surgery.swap p else p))
                 h.Code.sites;
           })
         rows)
  in
  let nb = List.length outside and nr = Array.length rs in
  let tprod =
    List.filter_map (fun (k, p) -> if p then Some k else None) (List.mapi (fun k p -> (k, p)) prod)
  in
  let row_text (h : Code.oper) =
    String.concat "" (List.map (fun (q, p) -> Printf.sprintf "%s%d" (Code.pauli_pretty p) q) h.Code.sites)
  in
  let bands =
    match (bands, split) with
    | Some b, _ -> b
    | None, Some k -> [ ("cbase", k); ("cbase2", nr - k) ]
    | None, None -> [ ("cbase", nr) ]
  in
  let shape =
    match (homes, bands) with
    | ([] | [ _ ]), [ _ ] -> Printf.sprintf "%d/%d/%d/%b/-" n pc nb port
    | ([] | [ _ ]), [ (_, k); _ ] -> Printf.sprintf "%d/%d/%d/%b/%d" n pc nb port k
    | _ ->
        Printf.sprintf "%s/%d/%d/%s"
          (String.concat "," (List.map (fun (h, p) -> Printf.sprintf "%d%b" (Array.length h) p) homes))
          pc nb
          (String.concat "," (List.map (fun (f, k) -> Printf.sprintf "%s%d" f k) bands))
  in
  let unit =
    name
      (String.sub
         (Digest.to_hex (Digest.string (String.concat "|" (shape :: List.map row_text (Array.to_list rs)))))
         0 8)
  in
  if not (Hashtbl.mem dispatch_units unit) then begin
    let code = t.Seam_surgery.codes.(0) in
    let wpart =
      {
        Qec_ast.pname = unit;
        pcode = code.Code.name;
        psites = 0;
        pancilla = pc;
        pcokernel = 0;
        prows = [];
        pfamily = None;
      }
    in
    register_window_unit e wname wpart ~n:n0 ~base:rs ~news:[||] ~unit ~nb ~port;
    (* the VM reserves every home's qubits: a pair unit's second block counts in its `qubits` *)
    (match Hashtbl.find_opt window_units unit with
    | Some u -> u.wu_more <- n - n0
    | None -> ());
    (* the block at dbase (a pair's second at dbase2), the strip or the unit's bus segment as its part
       ancilla at pbase, the qubits it reaches beyond them as bridges *)
    let qubit i =
      if i < n then begin
        let k = List.length (List.filter (fun s -> s <= i) starts) - 1 in
        let a = fold (Add (Var (if k = 0 then "dbase" else "dbase2"), Lit (i - List.nth starts k))) in
        if snd (List.nth homes k) then QP a else QD a
      end
      else if i < n + pc then QP (fold (Add (Var "pbase", Lit (i - n))))
      else QP (Var (bq_formal (i - n - pc)))
    in
    let wk = "sw" in
    (* a unit of a block's own checks and its faces writes the first to `cbase` (the declared band) and
       the rest to `cbase2` (an invented band); a pair writes B's own checks to `cbaseB` between them *)
    let band_of j =
      let rec go k = function
        | [] -> refuse "%s: a lattice unit row past its bands" unit
        | (f, c) :: rest -> if j < k + c then (f, j - k) else go (k + c) rest
      in
      go 0 bands
    in
    let out j =
      let f, off = band_of j in
      BQ (Syn, fold (Add (Var f, Lit off)), Lit 1)
    in
    let crows =
      List.mapi
        (fun j (h : Code.oper) ->
          ( check_circuit ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(out j) h,
            QG (wk, Lit j),
            List.map (fun (q, p) -> (qubit q, p)) h.Code.sites,
            h.Code.negative ))
        (Array.to_list rs)
    in
    window_certs := { wc_unit = unit; wc_name = wname; wc_rows = crows; wc_layered = true } :: !window_certs;
    (* one layered round, as the round helper's and `layered-windows`': the preparations, the ladders by
       step (a row of three or four keeps its last pair together, the hook it was ordered for), the
       measurements *)
    let parts = Array.mapi (fun j h -> check_parts ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(out j) h) rs in
    let index = Hashtbl.create 1024 in
    for i = 0 to n + pc + nb - 1 do
      Hashtbl.replace index (qubit i) i
    done;
    let site q =
      match Hashtbl.find_opt index q with
      | Some i -> i
      | None -> refuse "%s: a lattice round ladder names %s, outside its unit" unit (qubit_pretty q)
    in
    let ladder j =
      let _, l, _ = parts.(j) in
      List.map
        (fun op ->
          match op with
          | Op (G2 (g, a, b)) when a = QG (wk, Lit j) ->
              (site b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
          | Op (G2 (_, a, _)) -> (site a, 'Z', op)
          | _ -> refuse "%s: a lattice round ladder holds a non-gate operation" unit)
        l
    in
    let last_pair j =
      let k = List.length rs.(j).Code.sites in
      if k >= 3 then Some (k - 2) else None
    in
    let support_key j = match Code.support rs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
    let by f = List.stable_sort (fun a b -> compare (f a) (f b)) (List.init nr Fun.id) in
    let candidates =
      [
        List.init nr Fun.id;
        List.rev (List.init nr Fun.id);
        by support_key;
        by (fun j -> -support_key j);
        by (fun j -> (Code.uniform_kind rs.(j) = Some Code.PZ, support_key j));
        by (fun j -> (Code.uniform_kind rs.(j) = Some Code.PX, support_key j));
      ]
    in
    let order, placed = layer_ladders ~split:last_pair rs candidates ladder in
    (* the measurements band by band, the block's own rows first: where no call shows the invented band
       above the declared one (the optional fact), P6 keeps the bands apart in time but still runs each
       band's measurements together *)
    let by_band = List.map (fun (f, _) -> List.filter (fun j -> fst (band_of j) = f) order) bands in
    let body =
      List.concat_map
        (fun j ->
          let p, _, _ = parts.(j) in
          p)
        order
      @ List.map (fun (_, _, op) -> op) placed
      @ List.concat_map
          (fun j ->
            let _, _, m = parts.(j) in
            m)
          (List.concat by_band)
    in
    let bqs = List.init nb bq_formal in
    (* the frame facts every call establishes, which let P6 tell the unit's qubits apart: the part ancilla
       and the bridges inside the strip or bus, a bridge before the part ancilla (a previous bus column)
       below it and one after it above it, and the bridges in increasing order (without them two bridges,
       or a bridge and a part-ancilla qubit, might be one qubit, and P6 runs their gates one at a time) *)
    let rels = List.map (fun q -> q - ab - seg_first) outside in
    (match Hashtbl.find_opt window_units unit with
    | Some u ->
        u.wu_bands <- (match bands with [ _ ] -> [] | b -> b);
        (* the invented band above the declared ones (and a pair's B above A's): without it P6
                    cannot tell a write of one from one of another and runs the measurements one at a
                    time.  Inside a gadget only `frame-order` shows it (the bands are at the invented and
                    the `.qec` frame), so it is optional.  A pair's second block, an encoded ancilla:
                    the frame above it, and its order against the strip where every call agrees *)
        let declared = List.filter (fun (f, _) -> f <> "cbase2") bands in
        let second = match homes with [ _; (h, true) ] -> Some (Array.length h) | _ -> None in
        u.wu_optional <-
          ((if List.mem_assoc "cbase2" bands then List.map (fun (f, k) -> ("cbase2", f, Lit k)) declared
            else [])
          @ (match declared with [ (_, ka); ("cbaseB", _) ] -> [ ("cbaseB", "cbase", Lit ka) ] | _ -> [])
          @
          match second with
          | Some n2 ->
              ("dbase2", "wtop", Lit 0) :: ("pbase", "dbase2", Lit n2)
              :: List.map (fun q -> (q, "dbase2", Lit n2)) bqs
          | None -> []);
        u.wu_facts <-
          (match second with Some n2 -> [ ("rv_anc", "dbase2", Lit n2) ] | None -> [])
          @ ("wtop", "pbase", Lit pc)
            :: List.concat
                 (List.mapi
                    (fun j (q, rel) ->
                      ("wtop", q, Lit 1)
                      :: (if rel < 0 then [ ("pbase", q, Lit 1) ] else [ (q, "pbase", Lit pc) ])
                      @ if j = 0 then [] else [ (q, bq_formal (j - 1), Lit 1) ])
                    (List.combine bqs rels))
    | None -> ());
    Hashtbl.replace dispatch_units unit
      {
        uname = unit;
        uformals =
          [ "dbase"; "pbase"; "cbase"; "wtop" ]
          @ List.map fst (List.tl bands)
          @ (if List.length homes > 1 then [ "dbase2" ] else [])
          @ bqs;
        ubody = seq_all (Def (wk, Lit nr, GPhys) :: body);
        uprogram = false;
      };
    Hashtbl.replace lattice_units unit ();
    if own then Hashtbl.replace lattice_block_units unit (List.map snd homes)
  end;
  {
    tunit = unit;
    trows = nr;
    tprod;
    tbridges = List.map (fun q -> q - ab - seg_first) outside;
    tbands = bands;
  }

(* a call of a lattice round unit on segment [seg] (the strip: 0), whose first qubit is its part ancilla *)
let lattice_call ?(more : idx list = []) ?(dbase2 : idx option) (l : lattice) (tp : ltemplate) ~(dbase : idx)
    ~(seg : idx) ~(cbase : idx) : prog =
  let g = Var (base_var l.lgroup) in
  let first = fold (Add (g, Mul (seg, Lit l.lsegq))) in
  (* a bridge before the segment (its previous column) is below the segment's first qubit *)
  let at r = if r >= 0 then fold (Add (first, Lit r)) else fold (Sub (first, Lit (-r))) in
  if List.length more <> List.length tp.tbands - 1 then invalid_arg "lattice_call: a unit's bands";
  Call
    ( tp.tunit,
      [ dbase; first; cbase; fold (Add (g, l.lsize)) ]
      @ more
      @ (match dbase2 with Some d -> [ d ] | None -> [])
      @ List.map at tp.tbridges )

(* H on every qubit of the turned fixed factors *)
let lattice_turn (e : env) (l : lattice) : prog list =
  let n = l.lt.Seam_surgery.codes.(0).Code.n in
  List.concat
    (List.mapi
       (fun b f -> if l.lturned.(b) then List.init n (fun q -> Op (G1 ("H", block_qubit e f q))) else [])
       (Array.to_list l.lfixed))

let expand_lattice_merge ?(folds : band list = []) (e : env) (t : Seam_surgery.t)
    (edge : Seam_surgery.t option) (turned : bool array) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) :
    prog =
  let r = rounds_of e in
  require_width "canonical surgery ancilla" m.manc (Lit 1);
  require_width "canonical surgery outcomes" m.mout (Lit (2 * r));
  let gh, oh = anc_group e m.manc in
  let fixed = Array.of_list tgt in
  let nfix = Array.length fixed in
  let code = t.Seam_surgery.codes.(0) in
  let n = code.Code.n and w = t.Seam_surgery.w in
  let ab = Seam_surgery.anc_base t in
  let wname = fresh e "seam" in
  (* the rows of [parts], part by part, each with whether the product reads it *)
  let rows_of (t : Seam_surgery.t) parts =
    List.concat_map
      (fun p ->
        List.filter_map
          (fun i ->
            if t.Seam_surgery.part.(i) = p then
              Some (t.Seam_surgery.rows.(i), List.mem i t.Seam_surgery.product)
            else None)
          (List.init (Array.length t.Seam_surgery.rows) Fun.id))
      parts
  in
  let block_home b = Array.init n (fun q -> (b * n) + q) in
  let letter = Code.pauli_pretty t.Seam_surgery.letter in
  let units, merged, pair, member, tail, size, segq =
    match t.Seam_surgery.bus with
    | None ->
        (* the strip, the part ancilla of every unit; units named by their shape *)
        let shape = (if nfix = 1 then "1" else if turned.(1) then "2H" else "2") ^ letter in
        let tp b p role tag =
          let port = is_port fixed.(b) in
          match rows_of t [ p ] with
          | [] -> None
          | rows ->
              Some
                ( role,
                  lazy
                    (lattice_template e ~wname t
                       ~homes:[ (block_home b, port) ]
                       ~own:(p = Seam_surgery.Own b) ~part:(ab, w) ~seg_first:0 rows
                       ~name:(fun _ ->
                         Printf.sprintf "seamRound_%s_%s%s_%s" code.Code.name shape
                           (if port then "_port" else "")
                           tag)) )
        in
        let units =
          List.filter_map Fun.id
            ([ tp 0 (Seam_surgery.Own 0) (LOwn 0) "A" ]
            @ (if nfix = 2 then [ tp 1 (Seam_surgery.Own 1) (LOwn 1) "B" ] else [])
            @ [ tp 0 (Seam_surgery.Face 0) (LFaces 0) "Anew" ]
            @ if nfix = 2 then [ tp 1 (Seam_surgery.Face 1) (LFaces 1) "Bnew" ] else [])
        in
        (* a block's own checks and its faces in one unit: one call a block a round where the block's slot is
           surely present *)
        let merged =
          Array.init nfix (fun b ->
              let own = rows_of t [ Seam_surgery.Own b ] and faces = rows_of t [ Seam_surgery.Face b ] in
              if own = [] || faces = [] then None
              else
                let port = is_port fixed.(b) in
                Some
                  (lazy
                    (lattice_template e ~wname t
                       ~homes:[ (block_home b, port) ]
                       ~own:true ~part:(ab, w) ~seg_first:0 ~split:(List.length own) (own @ faces)
                       ~name:(fun _ ->
                         Printf.sprintf "seamRound_%s_%s%s_%s" code.Code.name shape
                           (if port then "_port" else "")
                           (if b = 0 then "Ablock" else "Bblock")))))
        in
        (* both blocks' own checks and faces in one unit: one call a round, layered as one round of the
           merged patch, where both slots are surely present (the blocks' units run one after another
           otherwise: they share the strip) *)
        let pair =
          if nfix <> 2 then None
          else
            let own b = rows_of t [ Seam_surgery.Own b ] and faces b = rows_of t [ Seam_surgery.Face b ] in
            if own 0 = [] || own 1 = [] then None
            else
              let ports = (is_port fixed.(0), is_port fixed.(1)) in
              Some
                (lazy
                  (lattice_template e ~wname t
                     ~homes:[ (block_home 0, fst ports); (block_home 1, snd ports) ]
                     ~own:true ~part:(ab, w) ~seg_first:0
                     ~bands:
                       [
                         ("cbase", List.length (own 0));
                         ("cbaseB", List.length (own 1));
                         ("cbase2", List.length (faces 0) + List.length (faces 1));
                       ]
                     (own 0 @ own 1 @ faces 0 @ faces 1)
                     ~name:(fun _ ->
                       Printf.sprintf "seamRound_%s_%s_pair%s%s" code.Code.name shape
                         (if fst ports then "_portA" else "")
                         (if snd ports then "_portB" else ""))))
        in
        (units, merged, pair, None, None, Lit w, 0)
    | Some bus ->
        let segq = bus.Seam_surgery.depth * (bus.Seam_surgery.gap + w)
        and tailq = bus.Seam_surgery.depth * bus.Seam_surgery.gap in
        let segs = bus.Seam_surgery.segs in
        let unit ?split (t : Seam_surgery.t) ~seg ~home ~port ~own ~part parts tag =
          match rows_of t parts with
          | [] -> None
          | rows ->
              Some
                (lattice_template e ~wname t
                   ~homes:[ (home, port) ]
                   ~own ~part ~seg_first:(seg * segq) ?split rows
                   ~name:(fun digest ->
                     Printf.sprintf "busRound_%s_%s_%s%s_%s" code.Code.name letter tag
                       (if port && home <> [||] then "_port" else "")
                       digest))
        in
        let seg_part b = (ab + (b * segq), segq) in
        (* a block's own checks (the declared band), and its faces with the bus and its segment's faces (the
           invented band); the last fixed block of a bus that is not a family's takes the faces past the last
           segment too *)
        let block_units (t : Seam_surgery.t) b ~port ~last =
          let get = function Some x -> x | None -> refuse "%s: a lattice block without rows" e.unit_name in
          [
            ( LOwn b,
              lazy
                (get
                   (unit t ~seg:b ~home:(block_home b) ~port ~own:true ~part:(seg_part b)
                      [ Seam_surgery.Own b ] "own")) );
            ( LFaces b,
              lazy
                (get
                   (unit t ~seg:b ~home:(block_home b) ~port ~own:false
                      ~part:(if last then (ab + (b * segq), segq + tailq) else seg_part b)
                      ([ Seam_surgery.Face b; Seam_surgery.Seg b ]
                      @ if last then [ Seam_surgery.Tail ] else [])
                      "faces")) );
          ]
        in
        let family = m.Qec_ast.mfan <> None in
        let units =
          List.concat
            (List.init nfix (fun b ->
                 block_units t b ~port:(is_port fixed.(b)) ~last:((not family) && b = nfix - 1)))
        in
        let own_count b = List.length (rows_of t [ Seam_surgery.Own b ]) in
        (* a block's own checks, its faces and its segment's in one unit *)
        let block_unit (t : Seam_surgery.t) b ~port ~last =
          unit t ~seg:b ~home:(block_home b) ~port ~own:true ~split:(own_count b)
            ~part:(if last then (ab + (b * segq), segq + tailq) else seg_part b)
            ([ Seam_surgery.Own b; Seam_surgery.Face b; Seam_surgery.Seg b ]
            @ if last then [ Seam_surgery.Tail ] else [])
            "block"
        in
        let merged =
          Array.init nfix (fun b ->
              Some
                (lazy
                  (match block_unit t b ~port:(is_port fixed.(b)) ~last:((not family) && b = nfix - 1) with
                  | Some x -> x
                  | None -> refuse "%s: a lattice block without rows" e.unit_name)))
        in
        let member, tail, size =
          match (m.Qec_ast.mfan, edge) with
          | Some fn, Some te ->
              let port = is_port fn.Qec_ast.ffactor in
              let get = function
                | Some x -> x
                | None -> refuse "%s: a family's member has no lattice units" e.unit_name
              in
              (* every representative member's units are one shape *)
              let of_member b =
                {
                  m_own =
                    get
                      (unit t ~seg:b ~home:(block_home b) ~port ~own:true ~part:(seg_part b)
                         [ Seam_surgery.Own b ] "own");
                  m_read =
                    get
                      (unit t ~seg:b ~home:(block_home b) ~port ~own:false ~part:(seg_part b)
                         [ Seam_surgery.Face b; Seam_surgery.Seg b ]
                         "faces");
                  m_unread =
                    get
                      (unit te ~seg:b ~home:[||] ~port:false ~own:false ~part:(seg_part b)
                         [ Seam_surgery.Edge b; Seam_surgery.Seg b ]
                         "edge");
                }
              in
              let mem = of_member nfix in
              for b = nfix + 1 to nfix + fan_members - 1 do
                if of_member b <> mem then
                  refuse "%s: a family's members differ in their lattice units" e.unit_name
              done;
              let tail =
                unit t ~seg:segs ~home:[||] ~port:false ~own:false
                  ~part:(ab + (segs * segq), tailq)
                  [ Seam_surgery.Tail ] "tail"
              in
              let members = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
              (Some mem, tail, fold (Add (Mul (Add (Lit nfix, members), Lit segq), Lit tailq)))
          | _ -> (None, None, Lit (Seam_surgery.anc_size t))
        in
        (units, merged, None, member, tail, size, segq)
  in
  let g = fresh e "strip" in
  let l =
    {
      lt = t;
      lfixed = fixed;
      lfan = m.Qec_ast.mfan;
      lturned = turned;
      lgroup = g;
      lsize = size;
      lsegq = segq;
      lunits = units;
      lmerged = merged;
      lpair = pair;
      lmember = member;
      ltail = tail;
      lout = m.mout;
      lsyn = None;
      ldecodes = [];
      lfold = folds;
      lraw = None;
    }
  in
  e.seam <-
    Some
      {
        helper = QG (gh, oh);
        parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (r - 1)))), Lit 2);
        target = tgt;
        mname = Some m.mname;
        fan = m.Qec_ast.mfan;
        more_helpers = [];
        lattice = Some l;
      };
  seq_all (lattice_turn e l @ [ Def (g, size, GPhys) ])

let expand_lattice_extract (e : env) (l : lattice) (rounds : idx) (site : Qec_ast.extract_site option) : prog
    =
  let st = match site with Some st -> st | None -> refuse "an extraction must name its syndrome band" in
  if st.Qec_ast.erange <> None then
    refuse "%s: `over` on the extraction of a lattice merge is not lowered" e.unit_name;
  let nfix = Array.length l.lfixed in
  let per = List.length l.lt.Seam_surgery.codes.(0).Code.stabs in
  let last_name, last_parents =
    match e.seam with Some s -> (s.mname, Some s.target) | None -> (None, None)
  in
  let plan =
    match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name ~last_parents site with
    | Ok p -> p
    | Error m -> refuse "%s" m
  in
  let slots, parents = Qec_extraction_targets.slots plan in
  let slot_of (f : Qec_ast.lfactor) =
    match
      List.find_opt
        (fun ((g : Qec_ast.lfactor), _, _) ->
          g.Qec_ast.lfam = f.Qec_ast.lfam && fold g.Qec_ast.patch = fold f.Qec_ast.patch)
        slots
    with
    | Some (_, first, prefix) -> (first, prefix)
    | None ->
        refuse "%s: a lattice merge's extraction does not cover block %s" e.unit_name
          (pp (fold f.Qec_ast.patch))
  in
  if List.length slots <> nfix then
    refuse "%s: a lattice merge's extraction must cover its %d blocks" e.unit_name nfix;
  let members = match l.lfan with Some fn -> fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) | None -> Lit 0 in
  (* the declared band counts a block with a distinct-block presence 1 under the canonical product's
     `blocks=distinct` (as the canonical extraction accepts it, with the assumption reported) *)
  let required = fold (Mul (Add (Lit nfix, members), Mul (rounds, Lit per))) in
  let b = st.Qec_ast.edst in
  if not (lit_eq (width_of b) required) then begin
    if lit_eq (fold (bound_all_presence (fold (width_of b)))) required then
      family_conditions :=
        Printf.sprintf
          "%s: a lattice extraction band counts its blocks assuming they are distinct (the canonical \
           product's `blocks=distinct`)"
          e.unit_name
        :: !family_conditions
    else require_width "lattice extraction syndrome band" b required
  end;
  let syn = fresh e "s" and tmp = fresh e "seamp" and rr = fresh e "rv_r" and mp = fresh e "seamm" in
  let cbase = fold (Add (qframe e Syn, b.Qec_ast.lo)) in
  let decl prefix = fold (Add (cbase, Add (Mul (rounds, Mul (prefix, Lit per)), Mul (Var rr, Lit per)))) in
  (* the members' faces in two loops, the even members and the odd ones (two neighbours share a bus column;
     two members two apart share nothing, so each loop's trips are independent); each loop's slots are a
     region of their own, round by round, so that L3 reads each loop's writes as one band *)
  let evens = fold (Div (Add (members, Lit 1), Lit 2)) and odds = fold (Div (members, Lit 2)) in
  let count parity = if parity = 0 then evens else odds in
  let mslots = fold (Add (evens, odds)) in
  let rank parity j = if parity = 0 then j else fold (Add (evens, j)) in
  (* the rows a unit writes to the invented band, and those of them the product reads (a unit of a block's
     own checks and its faces writes its own checks to the declared band) *)
  let invented (tp : ltemplate) =
    if List.mem_assoc "cbase2" tp.tbands then band_at tp "cbase2" else (0, tp.trows)
  in
  let inv_rows (tp : ltemplate) = snd (invented tp) in
  let inv_prod (tp : ltemplate) =
    let k0, c = invented tp in
    List.filter_map (fun k -> if k >= k0 && k < k0 + c then Some (k - k0) else None) tp.tprod
  in
  (* the strip's two blocks surely present: one unit for both *)
  let pair =
    match l.lpair with
    | Some lz when List.for_all (fun bk -> fold (fst (slot_of l.lfixed.(bk))) = Lit 1) [ 0; 1 ] ->
        Some (Lazy.force lz)
    | _ -> None
  in
  (* the invented band: a region per unit (a member's region every member's), its rounds one after another *)
  (* a fixed block whose slot is surely present: one unit of its own checks and faces *)
  let merged bk =
    match l.lmerged.(bk) with
    | Some lz when fold (fst (slot_of l.lfixed.(bk))) = Lit 1 -> Some (Lazy.force lz)
    | _ -> None
  in
  (* each block's faces, by the unit that writes them *)
  let faces =
    if pair <> None then []
    else
      List.filter_map
        (fun (p, tp) ->
          match p with
          | LFaces bk -> Some (p, match merged bk with Some mt -> mt | None -> Lazy.force tp)
          | LOwn _ -> None)
        l.lunits
  in
  let regions =
    (match pair with Some pt -> [ (`Pair, Lit (inv_rows pt)) ] | None -> [])
    @ List.map (fun (p, tp) -> (`Fixed p, Lit (inv_rows tp))) faces
    @ (match l.lmember with
      | Some mb ->
          List.concat_map
            (fun p ->
              [
                (`Read p, fold (Mul (count p, Lit (inv_rows mb.m_read))));
                (`Unread p, fold (Mul (count p, Lit mb.m_unread.trows)));
              ])
            [ 0; 1 ]
      | None -> [])
    @ match l.ltail with Some tp -> [ (`Tail, Lit tp.trows) ] | None -> []
  in
  let starts = Hashtbl.create 8 in
  let total =
    List.fold_left
      (fun acc (key, width) ->
        Hashtbl.replace starts key acc;
        fold (Add (acc, Mul (rounds, width))))
      (Lit 0) regions
  in
  let off_unit key (tp : ltemplate) = fold (Add (Hashtbl.find starts key, Mul (Var rr, Lit (inv_rows tp)))) in
  let off_member key parity (tp : ltemplate) j =
    fold (Add (Hashtbl.find starts key, Mul (Add (Mul (Var rr, count parity), j), Lit (inv_rows tp))))
  in
  let abs off = fold (Add (Var (base_var syn), off)) in
  (* the fixed blocks: a block whose slot is surely present in one unit of its own checks and faces;
     another's own checks under its presence, apart, and its faces; the even blocks' faces and then the odd
     blocks' (two neighbours on a bus share a column) *)
  let own_calls =
    if pair <> None then []
    else
      List.filter_map
        (fun (p, tp) ->
          match p with
          | LOwn bk when merged bk = None ->
              let first, prefix = slot_of l.lfixed.(bk) in
              Some
                (when_present e first
                   (lattice_call l (Lazy.force tp)
                      ~dbase:(block_base e l.lfixed.(bk))
                      ~seg:(Lit bk) ~cbase:(decl prefix)))
          | _ -> None)
        l.lunits
  in
  let face_calls =
    List.map
      (fun (p, tp) ->
        match p with
        | LFaces bk -> (
            match merged bk with
            | Some mt ->
                lattice_call l mt
                  ~dbase:(block_base e l.lfixed.(bk))
                  ~seg:(Lit bk)
                  ~cbase:(decl (snd (slot_of l.lfixed.(bk))))
                  ~more:[ abs (off_unit (`Fixed p) tp) ]
            | None ->
                lattice_call l tp
                  ~dbase:(block_base e l.lfixed.(bk))
                  ~seg:(Lit bk)
                  ~cbase:(abs (off_unit (`Fixed p) tp)))
        | LOwn _ -> Skip)
      (List.stable_sort
         (fun (a, _) (b, _) ->
           compare
             (match a with LFaces x | LOwn x -> x land 1)
             (match b with LFaces x | LOwn x -> x land 1))
         faces)
    @
    match pair with
    | Some pt ->
        [
          lattice_call l pt
            ~dbase:(block_base e l.lfixed.(0))
            ~dbase2:(block_base e l.lfixed.(1))
            ~seg:(Lit 0)
            ~cbase:(decl (snd (slot_of l.lfixed.(0))))
            ~more:[ decl (snd (slot_of l.lfixed.(1))); abs (off_unit `Pair pt) ];
        ]
    | None -> []
  in
  let tail_call =
    match l.ltail with
    | Some tp ->
        let segs = fold (Add (Lit nfix, members)) in
        [ lattice_call l tp ~dbase:(Lit 0) ~seg:segs ~cbase:(abs (off_unit `Tail tp)) ]
    | None -> []
  in
  (* the product: per round, the parities of its parts, then of those *)
  (* a block's own rows the product reads: the separate unit's, or the first band of its merged one *)
  let own_prod bk tp =
    let in_band (t : ltemplate) f =
      let k0, c = band_at t f in
      List.filter_map (fun k -> if k >= k0 && k < k0 + c then Some (k - k0) else None) t.tprod
    in
    match pair with
    | Some pt -> in_band pt (if bk = 0 then "cbase" else "cbaseB")
    | None -> ( match merged bk with Some mt -> in_band mt "cbase" | None -> (Lazy.force tp).tprod)
  in
  let declared =
    List.concat_map
      (fun (p, tp) ->
        match p with
        | LOwn bk when own_prod bk tp <> [] && bk > 0 && pair = None ->
            (* its rows are written under its presence *)
            refuse "%s: a lattice product reads block %d's own rows" e.unit_name bk
        | LOwn bk when own_prod bk tp <> [] ->
            let prod = own_prod bk tp in
            let _, prefix = slot_of l.lfixed.(bk) in
            [
              (fun dst ->
                parity_of_bits e prod dst ~at:(fun k len ->
                    BQ
                      ( Syn,
                        fold
                          (Add
                             ( b.Qec_ast.lo,
                               Add (Mul (rounds, Mul (prefix, Lit per)), Add (Mul (Var rr, Lit per), k)) )),
                        len )));
            ]
        | _ -> [])
      l.lunits
  in
  let invented =
    List.filter_map
      (fun (key, tp) ->
        if inv_prod tp = [] then None
        else
          Some
            (fun dst ->
              parity_of_bits e (inv_prod tp) dst ~at:(fun k len ->
                  BI (syn, fold (Add (off_unit key tp, k)), len))))
      ((match pair with Some pt -> [ (`Pair, pt) ] | None -> [])
      @ List.map (fun (p, tp) -> (`Fixed p, tp)) faces
      @ match l.ltail with Some tp -> [ (`Tail, tp) ] | None -> [])
  in
  (* a family: each member's own checks (every member's unit apart from the others'), then in pairs its faces
     and segment when it is read, its near edge and segment when it is not; the parity of the rows it wrote
     goes to [mp], the product reads those *)
  let member_calls, fan_parts =
    match (l.lfan, l.lmember) with
    | Some fn, Some mb ->
        let lead tp = inv_prod tp = List.init (List.length (inv_prod tp)) Fun.id in
        if not (lead mb.m_read && lead mb.m_unread) then
          refuse "%s: a member's lattice units do not lead with the product's rows" e.unit_name;
        let factor_at at =
          {
            fn.Qec_ast.ffactor with
            Qec_ast.patch = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.ffactor.Qec_ast.patch);
            logical = Lit 0;
          }
        in
        (* a member read, or not, as a 0/1 presence `1 - (1 - y)` (the mask is 0 or 1, so the same count):
           P5 reserves a presence's frame at its bound, so the frames of the calls do not depend on the mask
           (as the mask itself, `m/2^v % 2` times a later trip's index is a product P5's facts check cannot
           bound) *)
        let mask_at at = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.fmask) in
        let read at body = when_present e (Sub (Lit 1, Sub (Lit 1, mask_at at))) body
        and unread at body = when_present e (Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, mask_at at)))) body in
        (* each loop's trips touch qubits no other trip of the loop touches (a member's block and its own bus
           segment and columns: the own checks of two members, and the faces of two members two apart, share
           none) and each trip gets a frame of its own (P5): a matching, as a cat layer is *)
        let independent v =
          if members_injective ~unit_name:e.unit_name fn then begin
            Hashtbl.replace family_binders v ();
            Hashtbl.replace independent_binders v ()
          end
        in
        let own_loop =
          let v = fresh e "rv_fan" in
          independent v;
          let idx = fold (Sub (Var v, fn.Qec_ast.flo)) in
          For
            ( v,
              fn.Qec_ast.flo,
              fn.Qec_ast.fhi,
              read (Var v)
                (lattice_call l mb.m_own
                   ~dbase:(block_base e (factor_at (Var v)))
                   ~seg:(fold (Add (Lit nfix, idx)))
                   ~cbase:(decl (fold (Add (parents, idx))))) )
        in
        let pair_loop ~read:read_ parity =
          let j = fresh e "rv_pair" in
          independent j;
          let idx = fold (Add (Mul (Lit 2, Var j), Lit parity)) in
          let slot = rank parity (Var j) in
          let at = fold (Add (fn.Qec_ast.flo, idx)) in
          let s = fold (Add (Lit nfix, idx)) in
          let key, tp = if read_ then (`Read parity, mb.m_read) else (`Unread parity, mb.m_unread) in
          let call =
            lattice_call l tp
              ~dbase:(if read_ then block_base e (factor_at at) else Lit 0)
              ~seg:s
              ~cbase:(abs (off_member key parity tp (Var j)))
          in
          let bit =
            Op
              (Parity
                 ( fresh e "rv_parity",
                   Lit 1,
                   Lit 1,
                   [ BI (syn, off_member key parity tp (Var j), Lit (List.length tp.tprod)) ],
                   BI (mp, fold (Add (Mul (Var rr, mslots), slot)), Lit 1),
                   Lit (List.length tp.tprod) ))
          in
          For
            ( j,
              Lit 0,
              (if parity = 0 then evens else odds),
              (if read_ then read else unread) at (seq_all [ call; bit ]) )
        in
        ( [
            own_loop;
            pair_loop ~read:true 0;
            pair_loop ~read:true 1;
            pair_loop ~read:false 0;
            pair_loop ~read:false 1;
          ],
          [
            (fun dst ->
              Op
                (Parity
                   ( fresh e "rv_parity",
                     Lit 1,
                     Lit 1,
                     [ BI (mp, fold (Mul (Var rr, mslots)), members) ],
                     dst,
                     members )));
          ] )
    | _ -> ([], [])
  in
  let parts = declared @ invented @ fan_parts in
  let kp = List.length parts in
  if kp = 0 then refuse "%s: a lattice merge whose product reads no row" e.unit_name;
  let helper =
    match e.seam with Some s -> s.helper | None -> refuse "a lattice extraction with no open merge"
  in
  let out k = BQ (Rec, fold (Add (l.lout.Qec_ast.lo, Add (Mul (Var rr, Lit 2), Lit k))), Lit 1) in
  let tbit j = BI (tmp, fold (Add (Mul (Var rr, Lit kp), Lit j)), Lit 1) in
  (* with held frames that flip the product: the rounds' raw products apart, corrected at the split (where
     reading the frames' conditions holds no round) *)
  let raw = if l.lfold = [] then None else Some (fresh e "seamraw") in
  let product_dst = match raw with Some g -> BI (g, Var rr, Lit 1) | None -> out 0 in
  let product =
    List.mapi (fun j part -> part (tbit j)) parts
    @ [
        Op
          (Parity
             ( fresh e "rv_parity",
               Lit 1,
               Lit 1,
               [ BI (tmp, fold (Mul (Var rr, Lit kp)), Lit kp) ],
               product_dst,
               Lit kp ));
      ]
  in
  l.lraw <- Option.map (fun g -> (g, rounds)) raw;
  l.lsyn <- Some (syn, rounds, b);
  (* the invented band's decode, held for the split: a job per unit's region and, in a member's region,
     per member, each one unit's rows over the merge's rounds, as a block's own checks are decoded block
     by block (a decoder per tile keeping pace); one job for the whole band would stream every member's
     rows through one decoder. A member's rows lie round by round, so its job reads them strided (a
     literal round count; else its region is one job). *)
  let held_jobs =
    List.concat_map
      (fun (key, width) ->
        let s = Hashtbl.find starts key in
        match (key, l.lmember, fold rounds) with
        | _, _, _ when fold width = Lit 0 -> []
        | (`Read p | `Unread p), Some mb, Lit r when r >= 1 && r <= 256 ->
            let rows = match key with `Read _ -> inv_rows mb.m_read | _ -> mb.m_unread.trows in
            let j = fresh e "rv_job" in
            [
              For
                ( j,
                  Lit 0,
                  count p,
                  Op
                    (Decode
                       ( rounds,
                         List.init r (fun k ->
                             BI
                               ( syn,
                                 fold (Add (s, Mul (Add (Mul (Lit k, count p), Var j), Lit rows))),
                                 Lit rows )),
                         None )) );
            ]
        | _ -> [ Op (Decode (rounds, [ BI (syn, s, fold (Mul (rounds, width))) ], None)) ])
      regions
  in
  (* the coupled blocks are measured by their own units every round: covered, whatever their presence *)
  let covered =
    List.filter_map
      (fun (f : Qec_ast.lfactor) -> if is_port f then None else Some (Lit 1, f.Qec_ast.patch))
      (Array.to_list l.lfixed)
  in
  seq_all
    ([ IDef (syn, total, Syn); IDef (tmp, fold (Mul (rounds, Lit kp)), Rec) ]
    @ (match raw with Some g -> [ IDef (g, rounds, Rec) ] | None -> [])
    @ (if l.lfan = None then [] else [ IDef (mp, fold (Mul (rounds, mslots)), Rec) ])
    @ [
        For
          ( rr,
            Lit 0,
            rounds,
            (* the tail before the members: its frame is then the round's own, not one past every member's
                    presence-dependent width (which P5's facts check has to bound) *)
            seq_all
              (own_calls @ face_calls @ tail_call @ member_calls @ product
              @ [ Op (Meas (Sys_ast.BX, helper, out 1)) ]) );
        (l.ldecodes <- held_jobs;
         Skip);
        idle_maintenance e rounds covered;
      ])

let expand_lattice_split (e : env) (l : lattice) (site : Qec_ast.split_site option) : prog =
  let s = match e.seam with Some s -> s | None -> refuse "a lattice split with no open merge" in
  (match Qec_split_binding.validate ~last_name:s.mname ~last_parents:(Some s.target) site with
  | Ok () -> ()
  | Error m -> refuse "%s" m);
  e.seam <- None;
  let t = l.lt in
  let nfix = Array.length l.lfixed in
  let rd = fresh e "seamrd" and v = fresh e "rv_read" in
  (* a strip's readout written out (a loop is a barrier of P6: it would wait for the classical work before it,
     a decoder latency) *)
  let measure_at i = Op (Meas (Sys_ast.BZ, QG (l.lgroup, i), BI (rd, i, Lit 1))) in
  let read =
    [
      IDef (rd, l.lsize, Rec);
      (match fold l.lsize with
      | Lit k when k <= 64 -> seq_all (List.init k (fun i -> measure_at (Lit i)))
      | _ -> For (v, Lit 0, l.lsize, measure_at (Var v)));
      Op (Decode (Lit 1, [ BI (rd, Lit 0, l.lsize) ], None));
    ]
  in
  let r = fresh e "o" in
  let helper = [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, s.helper, BI (r, Lit 0, Lit 1))) ] in
  let factor (f : Qec_ast.lfactor) = { f with Qec_ast.logical = Lit 0 } in
  (* the fixed blocks' byproducts: the parity of each line, then (once turned back) the frame *)
  let fixed_by = List.filter (fun (bk, line) -> bk < nfix && line <> []) t.Seam_surgery.byproduct in
  let by = fresh e "sby" in
  let fixed_par, fixed_frames =
    if fixed_by = [] then ([], [])
    else
      ( IDef (by, Lit (List.length fixed_by), Rec)
        :: List.mapi
             (fun j (_, line) ->
               parity_of_bits e ~at:(fun k len -> BI (rd, k, len)) line (BI (by, Lit j, Lit 1)))
             fixed_by,
        List.mapi
          (fun j (bk, _) ->
            let cond = BI (by, Lit j, Lit 1) and tgt = [ factor l.lfixed.(bk) ] in
            if !defer_frames then (
              e.held <- e.held @ [ { hcond = cond; htgt = tgt; hemit = window_frame_calls e cond } ];
              Skip)
            else window_frame_calls e cond tgt)
          fixed_by )
  in
  (* a member's: the first block's riser, the run along row [run_row] of the segments before its own (a
     prefix of segment parities), its riser *)
  let member_par, member_frames =
    match (l.lfan, t.Seam_surgery.bus) with
    | Some fn, Some bus ->
        let depth = bus.Seam_surgery.depth and segw = bus.Seam_surgery.gap + t.Seam_surgery.w in
        let members = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
        let nseg = fold (Add (Lit nfix, members)) in
        (* a record parity's bands are ANDed, so each sum below reads one band: [pr] holds, a segment j at
           2j, the prefix (the first block's riser and the run up to j) and at 2j + 1 segment j's run;
           [mr], a member at 2i, the prefix at its segment and at 2i + 1 its riser *)
        let pr = fresh e "sbpre" and mr = fresh e "sbris" and mb = fresh e "sbm" in
        let j = fresh e "rv_seg" and x = fresh e "rv_parity" and vv = fresh e "rv_fan" in
        let idx = fold (Sub (Var vv, fn.Qec_ast.flo)) in
        let seg = fold (Add (Lit nfix, idx)) in
        let riser0 = bus.Seam_surgery.riser.(0) and riser = bus.Seam_surgery.riser.(nfix) in
        (* a riser is never empty: a block's logical of the other letter ends on a face of its interface *)
        if riser0 = [] || riser = [] then refuse "%s: a lattice riser is empty" e.unit_name;
        let one band dst = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], dst, Lit 1)) in
        ( [
            IDef (pr, fold (Mul (nseg, Lit 2)), Rec);
            IDef (mr, fold (Mul (members, Lit 2)), Rec);
            IDef (mb, members, Rec);
            parity_of_bits e ~at:(fun k len -> BI (rd, k, len)) riser0 (BI (pr, Lit 0, Lit 1));
            For
              ( j,
                Lit 0,
                fold (Sub (nseg, Lit 1)),
                seq_all
                  [
                    Op
                      (Parity
                         ( x,
                           Lit segw,
                           Lit 1,
                           [
                             BI
                               ( rd,
                                 fold
                                   (Add
                                      ( Mul (Add (Mul (Var j, Lit segw), Var x), Lit depth),
                                        Lit bus.Seam_surgery.run_row )),
                                 Lit 1 );
                           ],
                           BI (pr, fold (Add (Mul (Var j, Lit 2), Lit 1)), Lit 1),
                           Lit segw ));
                    Op
                      (Parity
                         ( fresh e "rv_parity",
                           Lit 1,
                           Lit 1,
                           [ BI (pr, fold (Mul (Var j, Lit 2)), Lit 2) ],
                           BI (pr, fold (Mul (Add (Var j, Lit 1), Lit 2)), Lit 1),
                           Lit 2 ));
                  ] );
            For
              ( vv,
                fn.Qec_ast.flo,
                fn.Qec_ast.fhi,
                member_present e fn (Var vv)
                  (seq_all
                     [
                       one (BI (pr, fold (Mul (seg, Lit 2)), Lit 1)) (BI (mr, fold (Mul (idx, Lit 2)), Lit 1));
                       parity_of_bits e
                         ~at:(fun k len -> BI (rd, fold (Add (Mul (seg, Lit l.lsegq), k)), len))
                         riser
                         (BI (mr, fold (Add (Mul (idx, Lit 2), Lit 1)), Lit 1));
                       Op
                         (Parity
                            ( fresh e "rv_parity",
                              Lit 1,
                              Lit 1,
                              [ BI (mr, fold (Mul (idx, Lit 2)), Lit 2) ],
                              BI (mb, idx, Lit 1),
                              Lit 2 ));
                     ]) );
          ],
          let v2 = fresh e "rv_fan" in
          let f2 =
            {
              fn.Qec_ast.ffactor with
              Qec_ast.patch =
                fold (subst_idx [ (fn.Qec_ast.fbinder, Var v2) ] fn.Qec_ast.ffactor.Qec_ast.patch);
              logical = Lit 0;
            }
          in
          [
            For
              ( v2,
                fn.Qec_ast.flo,
                fn.Qec_ast.fhi,
                member_present e fn (Var v2)
                  (window_frame_calls e (BI (mb, fold (Sub (Var v2, fn.Qec_ast.flo)), Lit 1)) [ f2 ]) );
          ] )
    | _ -> ([], [])
  in
  (* the outcome of each round: its raw product and the held frames' conditions that flip it *)
  let corrections =
    match l.lraw with
    | None -> []
    | Some (g, rounds) ->
        let k = 1 + List.length l.lfold in
        let c = fresh e "seamfix" and v = fresh e "rv_fix" in
        let one band dst = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], dst, band_len band)) in
        let bit r j = BI (c, fold (Add (Mul (r, Lit k), Lit j)), Lit 1) in
        let round r =
          seq_all
            ((one (BI (g, r, Lit 1)) (bit r 0) :: List.mapi (fun j cond -> one cond (bit r (j + 1))) l.lfold)
            @ [
                Op
                  (Parity
                     ( fresh e "rv_parity",
                       Lit 1,
                       Lit 1,
                       [ BI (c, fold (Mul (r, Lit k)), Lit k) ],
                       BQ (Rec, fold (Add (l.lout.Qec_ast.lo, Mul (r, Lit 2))), Lit 1),
                       Lit k ));
              ])
        in
        (* one loop, as the rounds write the band's other bits (L3 reads the band as tiled by the two) *)
        [ IDef (c, fold (Mul (rounds, Lit k)), Rec); For (v, Lit 0, rounds, round (Var v)) ]
  in
  seq_all
    (read @ helper @ fixed_par @ member_par @ lattice_turn e l @ fixed_frames @ member_frames @ corrections
   @ l.ldecodes)

let reset () =
  lattice_surgery := false;
  Hashtbl.reset lattice_memo;
  Hashtbl.reset lattice_block_units;
  Hashtbl.reset lattice_units
