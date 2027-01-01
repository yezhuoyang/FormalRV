(* `zone-to-use` (.qppm -> .qppm, optional, with --point; CainXu2026 F22): an address
   zone that every window shares, sized to one window's zone.

   CainXu2026's lookup windows share one address zone (`define zoneBase(addrZone, wExp,
   wMul, k) = addrZone`), but its specifications still reserve a zone per window, `numWinMul*zoneStride(wExp, wMul)`
   logical qubits (35,112 at the paper point, of which 84 are used).  This pass reads the reservation as the one zone
   it is:

   - shared.  The program defines `zoneBase` as its first parameter (no window reads its own zone) and reserves the
     zone as `M*zoneStride(args)`, both evaluated at the point; the register of the base parameter whose width there
     is M strides (a name that ends in `Zone`) is the zone.  Anything else is left as it was.
   - used.  Every wire the program touches in the zone (`Compact_layout.footprint`, an interval over-approximation
     over the whole body, a loop of at most `unroll` trips at numeric bounds walked trip by trip so a level index is
     a number where its inner range reads it) lies in its first stride.  FORMALRV_ZONE_TRACE=1 prints every address
     that reaches past it.
   - moved.  Every base at or above the zone's end moves down by the (M - 1) strides it frees, as literals in the
     program and the gadget bodies (`Compact_layout.moved_gadgets`); the register shrinks with them.  Every
     footprint is read again at the new values and must be the old one moved with its register.
   - restated.  Every `X*zoneStride(` of the specification text becomes `zoneStride(`: each conjunct that reserved M
     zones now reserves the one, so the carried preconditions hold at the moved calls.  A restated `requires` and a
     restated `ensures` region are implied by the ones they replace; a restated `assumes` region assumes less.  The
     restated specification is this pass's claim, resting on the footprints (the program never touches the rest of
     the zone), not on the stored Lean proofs, which are of the specification as written.

   Test: compiler/test/qppm_passes/zone_to_use_tests.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.zone_to_use.cell)
let point : (string * int) list ref = ref []

type report = {
  mutable zone : string;
  mutable reserved : int; (* the zone's width at the point, logical qubits *)
  mutable stride : int; (* one window's zone *)
  mutable used : int; (* the wires the program touches in it, an interval hull *)
  mutable before : int;
  mutable after : int;
  mutable restated : int; (* `X*zoneStride(` occurrences restated *)
  mutable notes : string list;
}

(* the trip count up to which a loop's footprint is walked trip by trip *)
let unroll = 64
let stride_name = "zoneStride"
let base_name = "zoneBase"

(* `X*zoneStride(` -> `zoneStride(`, X an identifier: the reservation of X zones, read as the one they share. *)
let one_zone (text : string) : string * int =
  let b = Buffer.create (String.length text) and n = String.length text and count = ref 0 in
  let key = stride_name ^ "(" in
  let k = String.length key in
  let i = ref 0 in
  while !i < n do
    if !i + k <= n && String.sub text !i k = key && (!i = 0 || not (Requires.is_ident_char text.[!i - 1]))
    then begin
      (* drop a preceding `IDENT*` already copied to the buffer *)
      let cur = Buffer.contents b in
      let m = String.length cur in
      let j = ref (m - 1) in
      while !j >= 0 && cur.[!j] = ' ' do
        decr j
      done;
      if !j >= 0 && cur.[!j] = '*' then begin
        let e = ref (!j - 1) in
        while !e >= 0 && cur.[!e] = ' ' do
          decr e
        done;
        let s = ref !e in
        while !s >= 0 && Requires.is_ident_char cur.[!s] do
          decr s
        done;
        if !s < !e then begin
          Buffer.clear b;
          Buffer.add_string b (String.sub cur 0 (!s + 1));
          incr count
        end
      end;
      Buffer.add_string b key;
      i := !i + k
    end
    else (
      Buffer.add_char b text.[!i];
      incr i)
  done;
  (Buffer.contents b, !count)

(* the first `IDENT*zoneStride(ARGS)` of the text whose IDENT and args are program parameters *)
let reservation (params : string list) (text : string) : (string * string) option =
  let key = stride_name ^ "(" in
  let k = String.length key and n = String.length text in
  let rec scan i =
    if i + k > n then None
    else if String.sub text i k = key && i > 0 && not (Requires.is_ident_char text.[i - 1]) then begin
      let close = try String.index_from text (i + k) ')' with Not_found -> -1 in
      let before = String.trim (String.sub text (max 0 (i - 40)) (i - max 0 (i - 40))) in
      let m = String.length before in
      if close < 0 || m < 2 || before.[m - 1] <> '*' then scan (i + k)
      else begin
        let e = m - 2 in
        let e =
          let r = ref e in
          while !r >= 0 && before.[!r] = ' ' do
            decr r
          done;
          !r
        in
        let s =
          let r = ref e in
          while !r >= 0 && Requires.is_ident_char before.[!r] do
            decr r
          done;
          !r
        in
        let mult = String.sub before (s + 1) (e - s) in
        let args = String.sub text (i + k) (close - i - k) in
        let names = List.map String.trim (String.split_on_char ',' args) in
        if mult <> "" && List.mem mult params && List.for_all (fun a -> List.mem a params) names then
          Some (mult, stride_name ^ "(" ^ args ^ ")")
        else scan (i + k)
      end
    end
    else scan (i + 1)
  in
  scan 0

let apply ~(source : string) (f : qppm_file) : string * qppm_file * report =
  let rep =
    { zone = ""; reserved = 0; stride = 0; used = 0; before = 0; after = 0; restated = 0; notes = [] }
  in
  let leave m =
    rep.notes <- m :: rep.notes;
    (source, f, rep)
  in
  let at x = match List.assoc_opt x !point with Some v -> v | None -> raise Not_found in
  let eval_text defs s =
    match Requires.expr (Requires.expand defs s) with
    | Some e -> ( try Some (idx_eval at (fold e)) with _ -> None)
    | None -> None
  in
  let defs = Requires.defines_of_text source in
  match (List.assoc_opt base_name defs, f.prog_body, f.prog_qubits) with
  | None, _, _ -> leave "no `zoneBase` definition: no shared zone"
  | Some d, _, _ when match d.Requires.dparams with p :: _ -> String.trim d.Requires.dbody <> p | [] -> true
    ->
      leave "`zoneBase` reads more than its first parameter: the windows' zones are their own"
  | _, None, _ | _, _, None -> leave "no program header"
  | Some _, Some body, Some nq -> (
      match reservation f.params source with
      | None -> leave "no reservation `M*zoneStride(...)` of program parameters"
      | Some (mult, stride_text) -> (
          match ((try Some (at mult) with Not_found -> None), eval_text defs stride_text) with
          | None, _ | _, None ->
              leave ("the reservation " ^ mult ^ "*" ^ stride_text ^ " has no value at the point")
          | Some m, Some stride -> (
              rep.stride <- stride;
              let values = List.map (fun (n, v) -> (n, (v, v))) !point in
              let bases =
                List.filter_map
                  (fun n ->
                    if Compact_layout.is_base n then Option.map (fun v -> (n, v)) (List.assoc_opt n !point)
                    else None)
                  f.params
              in
              let sorted = List.sort_uniq compare (List.map snd bases) in
              let next v = List.find_opt (fun w -> w > v) sorted in
              let zone =
                List.find_opt
                  (fun (n, v) ->
                    String.ends_with ~suffix:"Zone" n
                    && match next v with Some w -> w - v = m * stride | None -> false)
                  bases
              in
              match zone with
              | None -> leave (Printf.sprintf "no `...Zone` register of %d x %d qubits at the point" m stride)
              | Some (zname, z) -> (
                  let zend = Option.get (next z) in
                  rep.zone <- zname;
                  rep.reserved <- zend - z;
                  try
                    let top =
                      match Compact_layout.ev values nq with
                      | a, b when a = b -> a
                      | _ -> raise (Compact_layout.Opaque "the register's size")
                    in
                    rep.before <- top;
                    let stmts = Compact_layout.items body in
                    let trace = Sys.getenv_opt "FORMALRV_ZONE_TRACE" = Some "1" in
                    let seen = Hashtbl.create 16 in
                    let leaf g q (a, b) =
                      if trace && b >= z + stride && a < zend && not (Hashtbl.mem seen (g, Gexpr.pp q)) then begin
                        Hashtbl.replace seen (g, Gexpr.pp q) ();
                        Printf.eprintf "zone-to-use trace: %s: q[%s] in [%d, %d]\n%!" g (Gexpr.pp q) a b
                      end
                    in
                    let prints = List.map (Compact_layout.footprint ~leaf ~unroll f values) stmts in
                    let touched =
                      List.concat_map
                        (List.filter_map (fun (a, b) ->
                             if b < z || a >= zend then None else Some (max a z, min b (zend - 1))))
                        prints
                    in
                    if Sys.getenv_opt "FORMALRV_ZONE_TRACE" = Some "1" then
                      List.iteri
                        (fun i ivs ->
                          List.iter
                            (fun (a, b) ->
                              if b >= z && a < zend then
                                Printf.eprintf "zone-to-use trace: statement %d touches [%d, %d]\n%!" i a b)
                            ivs)
                        prints;
                    rep.used <- List.fold_left (fun m (_, b) -> max m (b - z + 1)) 0 touched;
                    if rep.used > stride then
                      leave
                        (Printf.sprintf "the program touches %d wires of the zone, more than one stride (%d)"
                           rep.used stride)
                    else if m <= 1 then leave "the zone is one stride already"
                    else begin
                      let shift = (m - 1) * stride in
                      let moved =
                        List.filter_map (fun (n, v) -> if v >= zend then Some (n, v - shift) else None) bases
                      in
                      let new_values =
                        List.map
                          (fun (n, i) ->
                            match List.assoc_opt n moved with Some v -> (n, (v, v)) | None -> (n, i))
                          values
                      in
                      (* every wire at or above the zone's end moved with its register; none straddles it *)
                      let move (a, b) =
                        if a >= zend then Some (a - shift, b - shift)
                        else if b < zend then Some (a, b)
                        else None
                      in
                      let expected = List.map (fun ivs -> List.map move ivs) prints in
                      if List.exists (List.exists (( = ) None)) expected then
                        leave "a statement's footprint straddles the zone's end"
                      else begin
                        let expected =
                          List.map (fun ivs -> Compact_layout.merge_ivs (List.map Option.get ivs)) expected
                        in
                        let again =
                          List.map
                            (fun s ->
                              Compact_layout.merge_ivs (Compact_layout.footprint ~unroll f new_values s))
                            stmts
                        in
                        if expected <> again then
                          leave "an address does not move with its base: left as it was"
                        else begin
                          let sub = List.map (fun (n, v) -> (n, Lit v)) moved in
                          let text, restated = one_zone source in
                          rep.restated <- restated;
                          rep.after <- top - shift;
                          ( text,
                            {
                              f with
                              gadgets = Compact_layout.moved_gadgets f moved;
                              prog_body = Some (map_exprs (Prog.subst_e sub) body);
                              prog_qubits = Some (Lit (top - shift));
                            },
                            rep )
                        end
                      end
                    end
                  with Compact_layout.Opaque msg -> leave ("left as it was: " ^ msg)))))
