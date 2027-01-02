(* The units of lattice surgery: which merges fit one, its template and its calls. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Expand_maintenance
open Window_slots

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

let reset () =
  lattice_surgery := false;
  Hashtbl.reset lattice_memo;
  Hashtbl.reset lattice_block_units;
  Hashtbl.reset lattice_units
