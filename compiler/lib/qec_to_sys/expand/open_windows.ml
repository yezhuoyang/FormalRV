(* Opening a window: the rounds that measure the products of a surgery. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Window_slots

let open_window (e : env) ~(sys : string) ~(wname : string) ~(products : Qec_ast.ltarget list)
    ~(blocks : (string * idx) list) ~(sanc : Qec_ast.band) ~(sout : Qec_ast.band) : prog =
  if Hashtbl.mem windows (e.unit_name, wname) then
    refuse "%s: surgery window `%s` opened twice" e.unit_name wname;
  let decl what f =
    match List.find_map f !file_surgery with
    | Some x -> x
    | None -> refuse "%s: %s is not declared" e.unit_name what
  in
  let s =
    decl
      ("system `" ^ sys ^ "`")
      (function Qec_ast.SSystem s when s.Qec_ast.sname = sys -> Some s | _ -> None)
  in
  let nslots = List.length blocks in
  let blocks = Array.of_list blocks in
  let parts = Array.make nslots None in
  List.iter
    (function
      | Qec_ast.SrSlot (lo, hi, p) ->
          let part =
            decl
              ("part `" ^ p ^ "`")
              (function Qec_ast.SPart q when q.Qec_ast.pname = p -> Some q | _ -> None)
          in
          for i = lo to hi - 1 do
            if i < 0 || i >= nslots || parts.(i) <> None then
              refuse "%s: window `%s`: slot %d of system `%s` is outside its %d bound blocks or bound twice"
                e.unit_name wname i sys nslots;
            parts.(i) <- Some part
          done
      | _ -> ())
    s.Qec_ast.srows;
  let parts =
    Array.mapi
      (fun i p ->
        match p with Some p -> p | None -> refuse "%s: window `%s`: slot %d has no part" e.unit_name wname i)
      parts
  in
  let bridged = Hashtbl.create 8 in
  List.iter
    (function
      | Qec_ast.SrBridge (b, l) ->
          if b < 0 || b >= s.Qec_ast.sbridges then
            refuse "%s: window `%s`: bridge %d outside %d" e.unit_name wname b s.Qec_ast.sbridges;
          List.iter
            (fun key ->
              Hashtbl.replace bridged key (b :: Option.value ~default:[] (Hashtbl.find_opt bridged key)))
            l
      | _ -> ())
    s.Qec_ast.srows;
  let w_parts = Array.fold_left (fun a (p : Qec_ast.surgery_part) -> a + p.Qec_ast.pancilla) 0 parts in
  let template =
    match products with
    | (f :: _) :: _ -> { f with Qec_ast.lsel = None }
    | _ -> refuse "%s: window `%s` measures no product" e.unit_name wname
  in
  (* Products under selectors (`Z[..]^c[..]`, one record bit on every factor of a product): the product is
     measured when its record is 1 and left out when it is 0.  Left out, the new checks at the information
     vertices of its factors are not measured (Qec_surgery_certificate A-T7): in the round units their gates
     run under the record.  Such a vertex is the one a bridge of the product joins, so a unit takes one record
     per bridge site.  Every product of the window is then under a selector, and the window is unthickened. *)
  let selector (t : Qec_ast.ltarget) =
    match t with
    | { Qec_ast.lsel = Some sel; _ } :: rest -> (
        if List.exists (fun (g : Qec_ast.lfactor) -> g.Qec_ast.lsel <> Some sel) rest then
          refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
        match sel with
        | Qec_ast.SelBits (Qec_ast.CRec, b, _) when lit_eq (width_of b) (Lit 1) ->
            Some (`Rec (fold (Add (qframe e Rec, b.Qec_ast.lo))))
        | Qec_ast.SelSrc (r, i) -> Some (`Src (r, fold i))
        | _ ->
            refuse
              "%s: window `%s`: a product's selector is not one record bit or one cell of the source register"
              e.unit_name wname)
    | t ->
        if List.exists (fun (g : Qec_ast.lfactor) -> g.Qec_ast.lsel <> None) t then
          refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
        None
  in
  let selectors = List.map selector products in
  let masked = List.exists Option.is_some selectors in
  if masked && List.exists Option.is_none selectors then
    refuse "%s: window `%s`: products under selectors beside products under none" e.unit_name wname;
  (* the selectors of a window are all record bits, or all cells of one source register: a round unit's formal
     `gq<j>` is then a record's address (unit `.._m`) or a cell's index (unit `.._ms<register>`) *)
  let source = List.find_map (function Some (`Src (r, _)) -> Some r | _ -> None) selectors in
  if
    masked
    && List.exists
         (function Some (`Rec _) -> source <> None | Some (`Src (r, _)) -> Some r <> source | None -> false)
         selectors
  then
    refuse "%s: window `%s`: products under record bits beside products under source cells" e.unit_name wname;
  let selectors = List.map (Option.map (function `Rec a -> a | `Src (_, i) -> i)) selectors in
  let mark =
    match source with _ when not masked -> "" | None -> "_m" | Some r -> "_ms" ^ Qppm_ast.creg_pretty r
  in
  if masked && List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.Qec_ast.srows then
    refuse "%s: window `%s`: products under selectors in a thickened window" e.unit_name wname;
  let aoff = ref 0 and roff = ref 0 in
  let slots =
    Array.mapi
      (fun sl (part : Qec_ast.surgery_part) ->
        let fam, blk = blocks.(sl) in
        let f = { template with Qec_ast.lfam = fam; patch = blk; logical = Lit 0; lkind = Qppm_ast.Z } in
        check_family e f;
        let code = factor_code e f in
        if code.Code.name <> part.Qec_ast.pcode then
          refuse "%s: window `%s`: slot %d is bound to a `%s` block, its part `%s` is on `%s`" e.unit_name
            wname sl code.Code.name part.Qec_ast.pname part.Qec_ast.pcode;
        let n = code.Code.n in
        let news =
          List.filter_map
            (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None)
            part.Qec_ast.prows
        in
        (* the slot's bridge sites, local ids in first-use order (two new checks naming one bridge
         share its id) *)
        let bsites = ref [] in
        (* a system with flux rows (a thickened window): the slot's bridges in increasing order, so that a slot
         whose bridges are one run of the window's takes them by one base *)
        let thick = List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.Qec_ast.srows in
        if thick then begin
          let mine = Hashtbl.create 64 in
          List.iter
            (function
              | Qec_ast.SrBridge (b, l) ->
                  if List.exists (fun (sl', _) -> sl' = sl) l then Hashtbl.replace mine b ()
              | Qec_ast.SrFlux (o, _, bs) when o = sl -> List.iter (fun b -> Hashtbl.replace mine b ()) bs
              | _ -> ())
            s.Qec_ast.srows;
          bsites :=
            List.mapi
              (fun j b -> (b, j))
              (List.sort compare (Hashtbl.fold (fun b () acc -> b :: acc) mine []))
        end;
        let local_tbl = Hashtbl.create 64 in
        List.iter (fun (b, j) -> Hashtbl.replace local_tbl b j) !bsites;
        let local b =
          match Hashtbl.find_opt local_tbl b with
          | Some j -> j
          | None ->
              let j = List.length !bsites in
              bsites := !bsites @ [ (b, j) ];
              Hashtbl.replace local_tbl b j;
              j
        in
        let pattern =
          List.mapi
            (fun i _ ->
              ( i,
                List.map local
                  (List.sort_uniq compare (Option.value ~default:[] (Hashtbl.find_opt bridged (sl, i)))) ))
            news
        in
        let anc k = n + k and bsite j = n + part.Qec_ast.pancilla + j in
        let sorted sites = List.sort (fun (a, _) (b, _) -> compare a b) sites in
        (* the code's checks with the part's deforms, once per part (every slot of a part shares them: a window of
         1,456 port slots would search the part's rows once per check and slot, for hours) *)
        let base =
          match Hashtbl.find_opt deformed_checks part.Qec_ast.pname with
          | Some b -> b
          | None ->
              let pairs =
                List.filter_map
                  (function Qec_ast.PrDeform (j, k) -> Some (j, k) | _ -> None)
                  part.Qec_ast.prows
              in
              let deforms =
                try
                  Surgery_algebra.group_deformations ~checks:(List.length code.Code.stabs)
                    ~ancilla:part.Qec_ast.pancilla pairs
                with Invalid_argument m -> refuse "%s: window `%s`: %s" e.unit_name wname m
              in
              let b =
                Array.of_list
                  (List.mapi
                     (fun i (h : Code.oper) ->
                       {
                         h with
                         Code.sites = sorted (h.Code.sites @ List.map (fun k -> (anc k, Code.PZ)) deforms.(i));
                       })
                     code.Code.stabs)
              in
              Hashtbl.replace deformed_checks part.Qec_ast.pname b;
              b
        in
        let news =
          List.map2
            (fun (neg, site, ancs) (_, js) ->
              {
                Code.negative = neg;
                sites =
                  sorted
                    ((match site with Some (l, q) -> [ (q, Surgery_algebra.code_pauli l) ] | None -> [])
                    @ List.map (fun k -> (anc k, Code.PX)) ancs
                    @ List.map (fun j -> (bsite j, Code.PX)) js);
              })
            news pattern
        in
        (* the part's flux rows (Z on part ancilla alone), after its new checks: indices of new checks are kept;
         then the system's flux rows of this slot (Z on its part ancilla and on bridge qubits) *)
        let sys_flux =
          List.filter_map
            (function
              | Qec_ast.SrFlux (o, ancs, bs) when o = sl ->
                  Some
                    {
                      Code.negative = false;
                      sites =
                        sorted
                          (List.map (fun k -> (anc k, Code.PZ)) ancs
                          @ List.map (fun b -> (bsite (local b), Code.PZ)) bs);
                    }
              | _ -> None)
            s.Qec_ast.srows
        in
        let news =
          news
          @ List.filter_map
              (function
                | Qec_ast.PrFlux ks ->
                    Some { Code.negative = false; sites = sorted (List.map (fun k -> (anc k, Code.PZ)) ks) }
                | _ -> None)
              part.Qec_ast.prows
          @ sys_flux
        in
        (* the slot's rows are the shared base then its news; no copy of the base per slot (a window of 4,440 LP24
         slots would hold 17M copied rows) *)
        let nrows = Array.length base + List.length news in
        let port = is_port f in
        let shape =
          String.concat ""
            (List.filter_map
               (fun (i, js) ->
                 if js = [] then None
                 else Some (Printf.sprintf "_n%db%s" i (String.concat "b" (List.map string_of_int js))))
               pattern)
        in
        (* with system flux rows the unit's rows depend on them too, and a thickened slot's bridge pattern is long:
         the shape is named by a digest of the pattern and of those rows in the slot's local bridge ids *)
        let shape =
          if sys_flux = [] then shape
          else
            "_s"
            ^ String.sub
                (Digest.to_hex
                   (Digest.string
                      (shape ^ "|"
                      ^ String.concat ";"
                          (List.map
                             (fun (h : Code.oper) ->
                               String.concat "," (List.map (fun (q, _) -> string_of_int q) h.Code.sites))
                             sys_flux)
                      ^ "|"
                      ^
                      match !bsites with
                      | [] -> ""
                      | (b0, _) :: _ ->
                          String.concat "," (List.map (fun (b, _) -> string_of_int (b - b0)) !bsites))))
                0 12
        in
        let unit =
          Printf.sprintf "surgeryRound_%s%s%s%s" part.Qec_ast.pname (if port then "_port" else "") shape mark
        in
        let nb = List.length !bsites in
        (* the record of each bridge site: the selector of the product with a factor on this block whose
         information qubit (where the declared X and Z rows of its label meet) is the data site of the new
         check that holds the bridge site *)
        let masks =
          if not masked then [||]
          else begin
            let info l =
              let xs = Code.support (List.nth code.Code.log_x l) in
              match List.filter (fun q -> List.mem q xs) (Code.support (List.nth code.Code.log_z l)) with
              | [ q ] -> q
              | _ ->
                  refuse
                    "%s: window `%s`: the declared X and Z rows of label %d of `%s` do not meet on one qubit"
                    e.unit_name wname l code.Code.name
            in
            let of_site = Hashtbl.create 64 in
            List.iter2
              (fun (t : Qec_ast.ltarget) sel ->
                List.iter
                  (fun (g : Qec_ast.lfactor) ->
                    if g.Qec_ast.lfam = fam && lit_eq g.Qec_ast.patch blk then
                      match fold g.Qec_ast.logical with
                      | Lit l -> Hashtbl.replace of_site (info l) (Option.get sel)
                      | _ -> refuse "%s: window `%s`: a symbolic label under a selector" e.unit_name wname)
                  t)
              products selectors;
            let m = Array.make nb None in
            List.iter2
              (fun (_, site, _) (_, js) ->
                List.iter
                  (fun j ->
                    match Option.bind site (fun (_, q) -> Hashtbl.find_opt of_site q) with
                    | Some r -> m.(j) <- Some r
                    | None ->
                        refuse
                          "%s: window `%s`: a bridge site on a new check that is no information vertex of a \
                           product"
                          e.unit_name wname)
                  js)
              (List.filter_map
                 (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None)
                 part.Qec_ast.prows)
              pattern;
            Array.map
              (function
                | Some r -> r
                | None -> refuse "%s: window `%s`: a bridge site of no new check" e.unit_name wname)
              m
          end
        in
        let bqbase =
          if thick && nb > 0 then
            let b0 = fst (List.hd !bsites) in
            Some (Array.of_list (List.map (fun (b, _) -> b - b0) !bsites))
          else None
        in
        register_window_unit ?bqbase e wname part ~n ~base ~news:(Array.of_list news) ~unit ~nb ~port;
        let x =
          {
            ws_part = part;
            ws_factor = f;
            ws_n = n;
            ws_checks = List.length code.Code.stabs;
            ws_aoff = !aoff;
            ws_roff = !roff;
            ws_bsites = Array.of_list (List.map fst !bsites);
            ws_masks = masks;
            ws_source = source;
            ws_unit = unit;
            ws_base = base;
            ws_news = Array.of_list news;
          }
        in
        aoff := !aoff + part.Qec_ast.pancilla;
        roff := !roff + nrows;
        x)
      parts
  in
  let w_anc = w_parts + s.Qec_ast.sbridges in
  require_width "surgery window ancilla band" sanc (Lit w_anc);
  require_width "surgery window outcome band" sout (Lit s.Qec_ast.smeasures);
  let g, off = anc_group e sanc in
  Hashtbl.replace windows (e.unit_name, wname)
    {
      w_sys = s;
      w_slots = slots;
      w_group = g;
      w_off = off;
      w_parts;
      w_anc;
      w_rows = !roff;
      w_out = sout;
      w_targets = products;
      w_graph = None;
      w_syn = None;
      w_decoded = false;
    };
  Skip
