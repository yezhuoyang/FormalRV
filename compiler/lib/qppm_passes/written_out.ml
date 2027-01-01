(* `written-out`: a program without loops, index conditions and arguments.

   Every loop is its trips one after the other, every `if` is the arm that is taken, and a gadget has a
   copy for each list of arguments that it is called with.  No index is then an expression, so a program
   whose loops a later stage cannot follow compiles this way, at the cost of its length. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.written_out.cell)

(* the greatest number of statements that is written *)
let budget = 4_000

(* `alpha!2!0`: the copy of `alpha` for the arguments 2 and 0 *)
let copy_name name args = String.concat "!" (name :: List.map string_of_int args)

(** The program so; [None] when a bound, a condition or an argument is not a number, when a gadget calls
    itself, and when there are more than [budget] statements. A gadget that no call reaches stays as it is:
    the words of the rotations are such, which the next stage calls. *)
let apply (file : qppm_file) : qppm_file option =
  let left = ref budget and copies = ref [] and opened = ref [] in
  let one p =
    decr left;
    if !left < 0 then raise Index_range.Unknown;
    p
  in
  let join a b = match (a, b) with Nop, p | p, Nop -> p | _ -> App (a, b) in
  let guarded c = function Nop -> Nop | b -> one (c b) in
  let rec run env p : ast =
    let number = Index_range.value env in
    let at e = fold (subst_idx (List.map (fun (v, n) -> (v, Lit n)) env) (of_gexpr e)) in
    let site (c : csite) = { c with cidx = at c.cidx } in
    let trips v first count nth b =
      let rec from k =
        if k >= count then Nop
        else
          let trip = run ((v, nth first k) :: env) b in
          decr left;
          join trip (from (k + 1))
      in
      if count > budget then raise Index_range.Unknown else from 0
    in
    match p with
    | App (a, b) ->
        let a = run env a in
        join a (run env b)
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        let first = number lo in
        trips v first (number hi - first) ( + ) b
    | ForRangeDown (v, hi, b) ->
        let count = number hi in
        trips v (count - 1) count ( - ) b
    | Ite (c, a, b) -> run env (if Wires_in_range.holds env c then a else b)
    | Cond (c, b) ->
        let c = site c in
        guarded (fun b -> Cond (c, b)) (run env b)
    | CondNot (c, b) ->
        let c = site c in
        guarded (fun b -> CondNot (c, b)) (run env b)
    | Embed (shift, b) ->
        let shift = Lit (number shift) in
        guarded (fun b -> Embed (shift, b)) (run env b)
    | Call (name, args, place) ->
        let place = match place with MapId -> MapId | MapShift e -> MapShift (Lit (number e)) in
        one (Call (copy name (List.map number args), [], place))
    | Nop -> Nop
    | MeasP _ | ParityC _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _ | Rot _ ->
        one (map_exprs at p)
  (* the name of the copy of a gadget for these arguments, made at the first call *)
  and copy name args =
    let gname = copy_name name args in
    if List.mem gname !opened then raise Index_range.Unknown;
    if not (List.exists (fun g -> g.gname = gname) !copies) then begin
      let g = match find_gadget file name with Some g -> g | None -> raise Index_range.Unknown in
      opened := gname :: !opened;
      let gbody = run (List.combine g.gparams args) g.gbody in
      opened := List.tl !opened;
      copies := { gname; gparams = []; gbody } :: !copies
    end;
    gname
  in
  let program = Option.value file.prog_body ~default:Nop in
  match run [] program with
  | body ->
      let called = Option.value (Wires_in_range.callers_first file program) ~default:[] in
      let others = List.filter (fun g -> not (List.memq g called)) file.gadgets in
      Some { file with prog_body = Some body; gadgets = others @ List.rev !copies }
  | exception (Index_range.Unknown | Refused _ | Invalid_argument _) -> None
