open Gexpr
open Qec_ast
open Qec_shift

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

(* `source`: the gadget has the optional source-frame base `rv_srcbase` (Qec_shift.src_base_formal), placed
   right after its source formals so the seven standard roles keep their positions from the end. *)
type signature = { parameters : string list; data_family : string; logical_family : string; source : bool }

type role =
  | SourceBase
  | DataBase
  | PhysicalBase
  | LogicalBase
  | SyndromeBase
  | RecordBase
  | DataFamily
  | LogicalFamily

let standard_roles =
  [ DataBase; PhysicalBase; LogicalBase; SyndromeBase; RecordBase; DataFamily; LogicalFamily ]

let roles_of s = (if s.source then [ SourceBase ] else []) @ standard_roles

let role_name s = function
  | SourceBase -> src_base_formal
  | DataBase -> data_base_formal
  | PhysicalBase -> anc_base_formal
  | LogicalBase -> lanc_base_formal
  | SyndromeBase -> syn_base_formal
  | RecordBase -> rec_base_formal
  | DataFamily -> s.data_family
  | LogicalFamily -> s.logical_family

let names s = s.parameters @ List.map (role_name s) (roles_of s)
let with_source s source = { s with source }

let signature ~parameters ~data_family ~logical_family =
  let s = { parameters; data_family; logical_family; source = false } in
  let rec unique seen = function
    | [] -> ()
    | name :: rest ->
        if List.mem name seen then refuse "call interface: duplicate source/generated formal `%s`" name;
        unique (name :: seen) rest
  in
  unique [] (names s);
  s

type t = { interface : signature; resources : Resource_frame.t }

let create interface (resources : Resource_frame.t) =
  (* Widths are relative sizes. Hidden placement bases are installed only on
     entry, after the caller has instantiated and reserved these sizes. *)
  List.iter
    (fun (space, width) ->
      List.iter
        (fun role ->
          let name = role_name interface role in
          if mentions name width then
            refuse "call summary: %s width depends on hidden placement base `%s`" space name)
        [ SourceBase; DataBase; PhysicalBase; LogicalBase; SyndromeBase; RecordBase ])
    [
      ("syndrome", resources.syndrome);
      ("physical", resources.physical);
      ("logical", resources.logical);
      ("records", resources.records);
      ("source", resources.source);
    ];
  if (not interface.source) && resources.source <> Lit 0 then
    refuse "call summary: source cells used, but the interface has no `%s`" src_base_formal;
  { interface; resources }

let formals summary = names summary.interface
let parameters summary = summary.interface.parameters
let widths summary = summary.resources

let declaration ~code ~data_blocks ~logical_blocks summary =
  List.map (fun name -> FIdx name) summary.interface.parameters
  @ List.map
      (fun role ->
        match role with
        | DataFamily -> FFam (code, data_blocks, role_name summary.interface role)
        | LogicalFamily -> FFam (code, logical_blocks, role_name summary.interface role)
        | SourceBase | DataBase | PhysicalBase | LogicalBase | SyndromeBase | RecordBase ->
            FIdx (role_name summary.interface role))
      (roles_of summary.interface)

type invocation = { actuals : idx list; substitution : (string * idx) list; final : Resource_frame.t }

let has_source summary = summary.interface.source

let instantiate ?(source_base = Lit 0) ~actuals ~data_base ~(start : Resource_frame.t) ~data_family
    ~logical_family ~self_rank summary =
  let parameters = summary.interface.parameters in
  if List.length actuals <> List.length parameters then
    refuse "call interface: %d actual arguments for %d source formals" (List.length actuals)
      (List.length parameters);
  let substitution = List.combine parameters actuals in
  let argument = function
    | SourceBase -> fold (Add (source_base, start.source))
    | DataBase -> data_base
    | PhysicalBase -> start.physical
    | LogicalBase -> start.logical
    | SyndromeBase -> start.syndrome
    | RecordBase -> start.records
    | DataFamily -> Var data_family
    | LogicalFamily -> Var logical_family
  in
  {
    substitution;
    actuals = actuals @ List.map argument (roles_of summary.interface);
    final = Resource_frame.call ~start ~bindings:substitution ~self_rank summary.resources;
  }

let bindings invocation = invocation.substitution
let arguments invocation = invocation.actuals
let finish invocation = invocation.final
