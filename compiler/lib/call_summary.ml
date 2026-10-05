open Gexpr
open Qec_ast

exception Refused of string
let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

type signature = { parameters : string list; data_family : string; logical_family : string }
type role = DataBase | PhysicalBase | LogicalBase | SyndromeBase | RecordBase
  | DataFamily | LogicalFamily
let roles = [DataBase;PhysicalBase;LogicalBase;SyndromeBase;RecordBase;DataFamily;LogicalFamily]
let role_name s = function
  | DataBase -> data_base_formal | PhysicalBase -> anc_base_formal
  | LogicalBase -> lanc_base_formal | SyndromeBase -> syn_base_formal | RecordBase -> rec_base_formal
  | DataFamily -> s.data_family | LogicalFamily -> s.logical_family
let names s = s.parameters @ List.map (role_name s) roles
let signature ~parameters ~data_family ~logical_family =
  let s={parameters;data_family;logical_family} in
  let rec unique seen = function
    | [] -> ()
    | name::rest ->
        if List.mem name seen then refuse "call interface: duplicate source/generated formal `%s`" name;
        unique (name::seen) rest in
  unique [] (names s); s

type t = { interface : signature; resources : Resource_frame.t }
let create interface (resources:Resource_frame.t) =
  (* Widths are relative sizes. Hidden placement bases are installed only on
     entry, after the caller has instantiated and reserved these sizes. *)
  List.iter (fun (space,width) ->
    List.iter (fun role ->
      let name=role_name interface role in
      if mentions name width then
        refuse "call summary: %s width depends on hidden placement base `%s`" space name)
      [DataBase;PhysicalBase;LogicalBase;SyndromeBase;RecordBase])
    ["syndrome",resources.syndrome;"physical",resources.physical;
     "logical",resources.logical;"records",resources.records];
  {interface;resources}
let formals summary = names summary.interface
let parameters summary = summary.interface.parameters
let widths summary = summary.resources
let declaration ~code ~data_blocks ~logical_blocks summary =
  List.map (fun name -> FIdx name) summary.interface.parameters @
    List.map (fun role -> match role with
      | DataFamily -> FFam(code,data_blocks,role_name summary.interface role)
      | LogicalFamily -> FFam(code,logical_blocks,role_name summary.interface role)
      | DataBase | PhysicalBase | LogicalBase | SyndromeBase | RecordBase ->
          FIdx(role_name summary.interface role)) roles

type invocation =
  { actuals : idx list; substitution : (string * idx) list; final : Resource_frame.t }
let instantiate ~actuals ~data_base ~(start:Resource_frame.t)
    ~data_family ~logical_family ~self_rank summary =
  let parameters=summary.interface.parameters in
  if List.length actuals <> List.length parameters then
    refuse "call interface: %d actual arguments for %d source formals"
      (List.length actuals) (List.length parameters);
  let substitution=List.combine parameters actuals in
  let argument = function
    | DataBase -> data_base | PhysicalBase -> start.physical | LogicalBase -> start.logical
    | SyndromeBase -> start.syndrome | RecordBase -> start.records
    | DataFamily -> Var data_family | LogicalFamily -> Var logical_family in
  { substitution;
    actuals=actuals @ List.map argument roles;
    final=Resource_frame.call ~start ~bindings:substitution ~self_rank summary.resources }
let bindings invocation = invocation.substitution
let arguments invocation = invocation.actuals
let finish invocation = invocation.final
