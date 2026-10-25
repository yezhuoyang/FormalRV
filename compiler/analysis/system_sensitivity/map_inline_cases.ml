open Formalrv_compile
open Gexpr
open Prog

let require label b = if not b then failwith ("map-inline: " ^ label)
let v x = Var x
let gadget name params body =
  {dname=name;dparams=params;dwidth=Lit 1000;dcwidth=Lit 1000;dbody=body}
let bank_map =
  let rail=Mod(v idx_var,Lit 3) and bit=Div(v idx_var,Lit 3) in
  MGen(Add(Mul(Sub(Lit 1,rail),Add(v "a",bit)),
    Add(Mul(Mod(rail,Lit 2),Add(v "b",bit)),Mul(Div(rail,Lit 2),Add(v "c",bit)))))
let mapped = gadget "mapped" ["n";"a";"b";"c";"rec"]
  (CCall("inner",[v "n";v "rec"],bank_map))
let inner = gadget "inner" ["n";"rec"]
  (CForRange("i",Lit 0,v "n",
    CSeq(CCCX(Mul(Lit 3,v "i"),Add(Mul(Lit 3,v "i"),Lit 1),
      Add(Mul(Lit 3,v "i"),Lit 2)),
      CSeq(CMeasure(Add(Mul(Lit 3,v "i"),Lit 2),Add(v "rec",v "i")),
        CCif(Add(v "rec",v "i"),CX_(Mul(Lit 3,v "i")))))))
let extract file args =
  let options={Source_events.unitary_options with unitary_only=false} in
  let out=Source_events.extract options ~arrays:(fun _ _ -> None) file
    ~gadget:"mapped" ~arguments:(List.map (fun n -> Source_events.Value n) args) in
  Array.map (fun (e:Source_events.event) -> e.gate,e.quantum,e.reads,e.writes) out.events
let refuses label f =
  match f () with _ -> failwith ("map-inline: did not refuse " ^ label)
  | exception Map_inline.Refused _ -> ()

let () =
  let original={empty_prog_file with fgadgets=[mapped;inner]} in
  let normalized,r=Map_inline.apply original in
  require "mapped call was expanded" (r.inlined_calls=1);
  for n=1 to 12 do
    let args=[n;0;50;100;200] in
    require "three banks and record addresses agree" (extract original args=extract normalized args)
  done;
  (* The caller's i is frozen in the actual and map, while the callee binds i. *)
  let inner=gadget "inner" ["n";"rec"]
    (CForRange("i",Lit 0,Lit 3,CX_(Add(v "n",v "i")))) in
  let mapped=gadget "mapped" ["n";"a";"b";"c";"rec"]
    (CForRange("i",Lit 1,v "n",CCall("inner",[v "i";v "rec"],
      MGen(Add(Mul(v idx_var,Lit 2),v "i"))))) in
  (* The callee binder that would capture is renamed, and only it: the events agree. *)
  let capture={empty_prog_file with fgadgets=[mapped;inner]} in
  let renamed,_=Map_inline.apply capture in
  for n=2 to 12 do require "callee binder renamed apart from a caller actual"
    (extract capture [n;0;0;0;0]=extract renamed [n;0;0;0;0]) done;
  let inner_j=gadget "inner" ["n";"rec"]
    (CForRange("j",Lit 0,Lit 3,CX_(Add(v "n",v "j")))) in
  let distinct={empty_prog_file with fgadgets=[mapped;inner_j]} in
  let normalized,_=Map_inline.apply distinct in
  for n=2 to 12 do require "caller and callee binders apart"
    (extract distinct [n;0;0;0;0]=extract normalized [n;0;0;0;0]) done;
  let mapped_ci=gadget "mapped" ["n";"a";"b";"c";"rec"]
    (CForRange("i",Lit 1,v "n",CCall("inner",[Lit 2;v "rec"],
      MGen(Add(Mul(v idx_var,Lit 2),v "i"))))) in
  let placed={empty_prog_file with fgadgets=[mapped_ci;inner]} in
  let renamed,_=Map_inline.apply placed in
  for n=2 to 12 do require "callee binder renamed apart from the placement"
    (extract placed [n;0;0;0;0]=extract renamed [n;0;0;0;0]) done;
  let inner=gadget "inner" ["n";"rec"]
    (CEmbed(Lit 7,CX_(Sum("i",Lit 2,Add(v "n",v "i"))))) in
  let sums={distinct with fgadgets=[mapped;inner]} in
  let normalized,_=Map_inline.apply sums in
  for n=2 to 9 do require "sum binder and nested embedding"
    (extract sums [n;0;0;0;0]=extract normalized [n;0;0;0;0]) done;
  (* Lean Circ.instantiate retains the caller loop environment. For global_n=3,
     a two-trip loop shadowing global_n followed by this mapped H(global_n)
     elaborates to H(0);H(2), not H(6);H(6). Refuse the ambiguous scope instead
     of treating the callee's implicit read as a lexical global. *)
  let global_inner=gadget "global_inner" [] (CH(v "global_n")) in
  let global_caller=gadget "global_caller" ["global_n"]
    (CForRange("global_n",Lit 0,Lit 2,
      CCall("global_inner",[],MGen(Mul(v idx_var,Lit 2))))) in
  let global_file={empty_prog_file with fparams=["global_n"];
    fgadgets=[global_caller;global_inner]} in
  refuses "callee ambient read captured by caller binder"
    (fun () -> Map_inline.apply global_file);
  let formal_caller={global_caller with dbody=
    CCall("global_inner",[],MGen(Mul(v idx_var,Lit 2)))} in
  refuses "callee ambient read captured by caller formal"
    (fun () -> Map_inline.apply {global_file with fgadgets=[formal_caller;global_inner]});
  let transit=gadget "transit" [] (CCall("global_inner",[],map_id)) in
  let transitive={global_caller with dbody=CForRange("global_n",Lit 0,Lit 2,
    CCall("transit",[],MGen(Mul(v idx_var,Lit 2))))} in
  refuses "transitive callee ambient read"
    (fun () -> Map_inline.apply {global_file with fgadgets=[transitive;transit;global_inner]});
  let affine_shadow={global_caller with dbody=CForRange("global_n",Lit 0,Lit 2,
    CCall("global_inner",[],map_id))} in
  let trigger=gadget "trigger" [] (CCall("global_inner",[],MGen(Mul(v idx_var,Lit 2)))) in
  refuses "retained affine call after unrelated normalization"
    (fun () -> Map_inline.apply {global_file with fgadgets=[affine_shadow;trigger;global_inner]});
  let explicit_inner=gadget "explicit_inner" ["global_n"] (CH(v "global_n")) in
  let explicit_caller={global_caller with dbody=CForRange("global_n",Lit 0,Lit 2,
    CCall("explicit_inner",[v "global_n"],MGen(Mul(v idx_var,Lit 2))))} in
  ignore(Map_inline.apply {global_file with fgadgets=[explicit_caller;explicit_inner]});
  (* Negative control: the production fallback formerly treating a non-affine
     index expression as an offset cannot pass this source-event comparison. *)
  let bad={original with fgadgets=[{(List.hd original.fgadgets) with
    dbody=CCall("inner",[v "n";v "rec"],MGen(Add(v idx_var,v "a")))};
    List.nth original.fgadgets 1]} in
  require "bad affine surrogate detected"
    (extract original [3;0;50;100;200] <> extract bad [3;0;50;100;200]);
  let affine_file={empty_prog_file with fgadgets=[gadget "plain" [] (CX_(Lit 2))]} in
  require "affine file byte-level AST identity" (fst(Map_inline.apply affine_file)=affine_file);
  refuses "table map" (fun () -> Map_inline.apply {original with fgadgets=
    [{(List.hd original.fgadgets) with dbody=CCall("inner",[Lit 1;Lit 0],MTable [Lit 0])};
     List.nth original.fgadgets 1]});
  refuses "mapped recursion" (fun () -> Map_inline.apply {empty_prog_file with fgadgets=
    [gadget "recursive" [] (CCall("recursive",[],MGen(Mul(v idx_var,Lit 2))))]});
  refuses "node limit" (fun () -> Map_inline.apply ~node_limit:1 original);
  (* The actual imported arithmetic is checked through the shared stage reader;
     this test checks placements and record wiring, not its semantic theorem. *)
  let rec find_root dir =
    if Sys.file_exists (Filename.concat dir "FormalRV/Audit/Gidney2025/Gidney2025.prog") then dir else
    let parent=Filename.dirname dir in
    if parent=dir then failwith "cannot locate Gidney source" else find_root parent in
  (* the program's `use` lines name repository paths: it is loaded from the repository root *)
  Sys.chdir (find_root (Sys.getcwd ()));
  let source=Progc.load_prog "FormalRV/Audit/Gidney2025/Gidney2025.prog" |> Prog.parse_file in
  let wrapper=gadget "mapped" ["n";"a";"b";"c";"rec"]
    (CCall("gidneyAddNoCarry",[v "n";v "rec"],bank_map)) in
  let source={source with fgadgets=wrapper::source.fgadgets} in
  let source=Progc.elaborate source in
  let normalized,_=Map_inline.apply source in
  for n=2 to 24 do require "shared measured adder placement"
    (extract source [n;0;50;100;200]=extract normalized [n;0;50;100;200]) done;
  Printf.printf "Map normalization: finite source-event, record, capture and refusal checks passed.\n";
  (match Array.to_list Sys.argv with
   | [_] -> ()
   | [_;"--check-source";path] ->
       let file=Progc.load_prog path |> Prog.parse_file |> Progc.elaborate in
       let _,report=Map_inline.apply file in
       Printf.printf "Source scope accepted: %s; %d mapped calls, %d visited nodes.\n"
         path report.inlined_calls report.visited_nodes
   | _ -> failwith "usage: map_inline_cases [--check-source SOURCE.prog]")
