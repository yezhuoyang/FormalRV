open Formalrv_compile
open Gexpr

let rec literal env = function
  | Var name as x -> ( match List.assoc_opt name env with Some value -> value | None -> x)
  | Lit _ as x -> x
  | Add (a, b) -> Add (literal env a, literal env b)
  | Sub (a, b) -> Sub (literal env a, literal env b)
  | Mul (a, b) -> Mul (literal env a, literal env b)
  | Pow (a, b) -> Pow (literal env a, literal env b)
  | Div (a, b) -> Div (literal env a, literal env b)
  | Mod (a, b) -> Mod (literal env a, literal env b)
  | Arr (n, a) -> Arr (n, literal env a)
  | TableMax (n, a) -> TableMax (n, literal env a)
  | (IfLt _ | RecBand _ | Sum _) as e -> no_index_image e

let () =
  let atoms = [ Lit 0; Lit 3; Var "x"; Var "y"; Var "z" ] in
  let terms =
    atoms
    @ List.concat_map
        (fun a ->
          List.concat_map
            (fun b -> [ Add (a, b); Sub (a, b); Mul (a, b); Pow (a, b); Div (a, b); Mod (a, b) ])
            atoms)
        atoms
    @ List.concat_map (fun a -> [ Arr ("T", a); TableMax ("T", a) ]) atoms
  in
  let envs = [ []; [ ("x", Lit 7) ]; [ ("x", Var "y"); ("y", Lit 4) ]; [ ("x", Lit 3); ("x", Lit 5) ] ] in
  let count = ref 0 in
  List.iter
    (fun env ->
      let memo = IndexNodes.create 32 in
      List.iter
        (fun a ->
          List.iter
            (fun b ->
              let expression = Add (a, b) in
              incr count;
              if subst_idx ~memo env expression <> literal env expression then
                failwith "substitution differs from literal oracle")
            terms)
        terms)
    envs;
  let leaf = Var "clock" in
  let rec doubling depth expression =
    if depth = 0 then expression else doubling (depth - 1) (Add (expression, expression))
  in
  let shared = doubling 32 leaf in
  if subst_idx [ ("absent", Lit 1) ] shared != shared then failwith "unchanged DAG was copied";
  let original = Add (Var "x", shared) in
  (match subst_idx [ ("x", Lit 9) ] original with
  | Add (Lit 9, kept) when kept == shared -> ()
  | _ -> failwith "unmodified child was copied");
  Printf.printf
    "substitution sharing: %d literal comparisons, depth-32 unchanged DAG and selective path copying passed\n"
    !count
