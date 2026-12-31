(* Lattice surgery: the merge. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Lattice_templates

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
