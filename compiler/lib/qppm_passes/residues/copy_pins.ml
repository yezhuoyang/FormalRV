(* The pins of the window copies (`--opt window-copies`): the values that hold for a copy at the parameter point
   alone.  The lowered copy carries each as `requires x = v`, which the staged compiler assumes and
   check_qec_requires evaluates at the point. *)

(** of each copy: formals and values *)
type t = (string * (string * int) list) list

let made : t ref = ref []

(** Values of the copy [name]; those of all its calls are kept. *)
let add (name : string) (values : (string * int) list) : unit =
  let known = Option.value ~default:[] (List.assoc_opt name !made) in
  if values <> [] then made := (name, List.sort_uniq compare (known @ values)) :: List.remove_assoc name !made

(* the names of each gadget's formals in [source], with their names in [normalized] *)
let renamed_formals (source : Qppm_ast.qppm_file) (normalized : Qppm_ast.qppm_file) =
  let pair (g : Qppm_ast.gadget) (n : Qppm_ast.gadget) =
    if g.gname <> n.gname || List.length g.gparams <> List.length n.gparams then
      failwith ("window copies: the normalized program does not match the source at gadget " ^ g.gname);
    (g.gname, List.combine g.gparams n.gparams)
  in
  if List.length source.gadgets <> List.length normalized.gadgets then
    failwith "window copies: the normalized program has other gadgets than the source";
  List.map2 pair source.gadgets normalized.gadgets

let equal_to (x : string) (v : int) : Requires.clause =
  { qvars = []; premise = []; disj = [ { rel = Eq; lhs = Gexpr.Var x; rhs = Gexpr.Lit v } ] }

(** [file] with the pins on its copies. A pin names a formal of the copy in [source] (the program R1 lowered),
    but the lowering's hygiene renames a formal that shadows a program parameter (`numMults` -> `qecParam145`,
    Qppm_hygiene), so a pin written with the source name would state a fact about the program parameter. Each
    pin is written with the formal's name in [normalized] ([source] after Qppm_admission's normalization, the
    gadgets in the same order); a pin whose formal the lowered gadget no longer has is not carried (a weaker
    precondition) and is returned with the copy's name. A copy with pins that was not lowered is refused. *)
let attach ~(source : Qppm_ast.qppm_file) ~(normalized : Qppm_ast.qppm_file) (pins : t)
    (file : Qec_ast.qec_file) : Qec_ast.qec_file * (string * string) list =
  let renamed = renamed_formals source normalized in
  List.iter
    (fun (copy, _) ->
      if not (List.exists (fun (g : Qec_ast.gadget) -> g.gname = copy) file.gadgets) then
        failwith ("window copies: copy " ^ copy ^ " has pins but was not lowered"))
    pins;
  let dropped = ref [] in
  let with_pins (g : Qec_ast.gadget) values =
    let kept = Qec_call_arguments.scalar_names g.gformals in
    let names = Option.value ~default:[] (List.assoc_opt g.gname renamed) in
    let clause (x, v) =
      match List.assoc_opt x names with
      | Some y when List.mem y kept -> Some (equal_to y v)
      | _ ->
          dropped := (g.gname, Printf.sprintf "%s = %d" x v) :: !dropped;
          None
    in
    let clauses = List.filter_map clause values in
    { g with grequires = g.grequires @ List.filter (fun c -> not (List.mem c g.grequires)) clauses }
  in
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) -> Option.fold ~none:g ~some:(with_pins g) (List.assoc_opt g.gname pins))
      file.gadgets
  in
  ({ file with gadgets }, List.rev !dropped)
