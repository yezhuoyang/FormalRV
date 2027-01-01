open Formalrv_compile
open Gexpr
open Sys_ast

let zero = { t_data = Lit 0; t_anc = Lit 0; t_c = Lit 0; t_syn = Lit 0 }
let expression = ref (Var "local")

let () =
  for _ = 1 to 32 do
    expression := Add (!expression, !expression)
  done

let op = Op (mk (Gate1q "H") ~at:!expression)
let gadget = { gname = "inner"; gformals = [ "local" ]; gspan = !expression; gtotals = zero; gbody = op }

let source body =
  {
    mhdr = [];
    mblock = [];
    sblock = [];
    params = [];
    witness = [];
    gadgets = [ gadget ];
    ftotals = zero;
    body;
  }

let rejects f =
  match f () with
  | () -> failwith "scope cache accepted an escaped scalar"
  | exception Sys_scope.Invalid _ -> ()

let rejects_render f =
  match f () with _ -> failwith "renderer accepted an escaped scalar" | exception Invalid_argument _ -> ()

let () =
  Sys_scope.validate (source Skip);
  rejects (fun () -> Sys_scope.validate (source op));
  let scoped = ForRange ("local", Lit 0, Lit 2, Lit 1, op) in
  Sys_scope.validate (source scoped);
  rejects (fun () -> Sys_scope.validate (source (Seq (scoped, op))));
  rejects (fun () -> Sys_scope.validate (source (Seq (scoped, ForRange ("other", Lit 0, Lit 0, Lit 1, op)))));
  Sys_scope.validate { (source op) with params = [ "local" ]; gadgets = [] };
  rejects (fun () -> Sys_scope.validate { (source op) with gadgets = [] });
  rejects (fun () -> Sys_scope.validate (source (Op (mk (Gate1q "H") ~at:(Lit (-1))))));
  let copy = Marshal.from_string (Marshal.to_string !expression []) 0 in
  let copied_op = Op (mk (Gate1q "H") ~at:copy) in
  Sys_scope.validate (source (ForRange ("local", Lit 0, Lit 2, Lit 1, copied_op)));
  rejects (fun () -> Sys_scope.validate (source (Seq (scoped, copied_op))));
  rejects (fun () ->
      Sys_scope.validate (source (Seq (scoped, ForRange ("other", Lit 0, Lit 0, Lit 1, copied_op)))));
  let wide = seq_all (List.init 20000 (fun n -> Op (mk (Gate1q "H") ~at:(Add (!expression, Lit n))))) in
  Sys_scope.validate { (source wide) with params = [ "local" ]; gadgets = [] };
  rejects (fun () -> Sys_scope.validate { (source wide) with gadgets = [] });
  ignore (Sys_render.render (source Skip));
  rejects_render (fun () -> Sys_render.render (source op));
  ignore (Sys_render.render (source scoped));
  rejects_render (fun () -> Sys_render.render (source (Seq (scoped, op))));
  ignore (Sys_render.render { (source wide) with params = [ "local" ]; gadgets = [] });
  rejects_render (fun () -> Sys_render.render { (source wide) with gadgets = [] });
  assert (!Sys_ast.render_printer = None);
  print_endline
    "system scope cache: shared depth-32 expressions, 20000 offsets, changed scopes, empty bodies, file \
     isolation and negative literals passed";
  if Array.length Sys.argv = 2 then begin
    let input = open_in_bin Sys.argv.(1) in
    let file : sys_file = Marshal.from_channel input in
    close_in input;
    let started = Sys.time () in
    Sys_scope.validate file;
    Printf.printf "saved whole-file scope check: %.3fs, %d gadgets\n%!"
      (Sys.time () -. started)
      (List.length file.gadgets)
  end
