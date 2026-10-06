open Formalrv_compile
open Gexpr
open Qec_ast
let code=Code.steane
let failures=ref []
let check name ok=if not ok then failures:=name :: !failures
let b lo width={lo=Lit lo;hi=Lit(lo+width)}
let site={eblk={fam="LogicData";blk=Lit 0;log=Lit 0};eblocks=1;
  edst=b 10 6;eanc=Some(b 20 6);eparents=None; ephase = None; erange = None}
let rejected site = match Rules2.lower (Rules2.ctx2_of code) (Stmt(Extract(Lit 1,Some site))) with
  | _ -> false | exception Rules2.Refuse2 _ -> true
let () =
  check "exact extraction bands remain accepted" (not(rejected site));
  check "short workspace refused" (rejected {site with eanc=Some(b 20 5)});
  check "oversized workspace refused" (rejected {site with eanc=Some(b 20 7)});
  check "short syndrome band refused" (rejected {site with edst=b 10 5});
  check "oversized syndrome band refused" (rejected {site with edst=b 10 7});
  let parent : lfactor={lfam="LogicData";patch=Lit 0;logical=Lit 0;
    lkind=Qppm_ast.Z;bound_depth=0; lsel = None} in
  check "aliased parents require one check set"
    (not(rejected {site with eparents=Some[parent;parent];eblocks=2}));
  check "distinct parents require two check sets"
    (not(rejected {site with eparents=Some[parent;{parent with patch=Lit 1}];eblocks=2;
      edst=b 10 12;eanc=Some(b 20 12)}));
  let width=Mul(Lit 6,Var "rounds") in
  let symbolic={site with edst={lo=Lit 10;hi=Add(Lit 10,width)};
    eanc=Some{lo=Lit 20;hi=Add(Lit 20,width)}} in
  check "symbolic round count preserves exact syndrome and workspace extents"
    (match Rules2.lower (Rules2.ctx2_of code) (Stmt(Extract(Var "rounds",Some symbolic))) with
     | _ -> true | exception Rules2.Refuse2 _ -> false);
  if !failures<>[] then failwith(String.concat "\n" (List.rev !failures));
  print_endline "extraction extent controls passed"
