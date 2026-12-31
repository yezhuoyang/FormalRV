(* `split-parities`: the steps write the parity that the one operation writes, for every value of the records, and
   none of them reads more than the link carries. *)
open Formalrv_expr
open Formalrv_syntax
open Formalrv_qec_to_sys
open Gexpr
open Sysc_ir

let result = 100

(* the result of [p] on these records, by group and place; [reads]: the most that an operation may read *)
let run ~reads env records p =
  let place env = function
    | BQ (_, lo, len) -> ("c", Index_range.value env lo, Index_range.value env len)
    | BI (group, lo, len) -> (group, Index_range.value env lo, Index_range.value env len)
    | _ -> failwith "no other record"
  in
  let bit env b =
    let group, lo, len = place env b in
    List.fold_left ( lxor ) 0 (List.init len (fun k -> Hashtbl.find records (group, lo + k)))
  in
  let rec go env = function
    | Seq _ as p -> List.iter (go env) (items p)
    | For (v, lo, hi, b) ->
        for n = Index_range.value env lo to Index_range.value env hi - 1 do
          go ((v, n) :: env) b
        done
    | IDef _ -> ()
    | Op (Parity (v, n, mask, bands, written, bits)) ->
        assert (reads = 0 || Index_range.value env bits <= reads);
        let term k =
          let env = (v, k) :: env in
          if Index_range.value env mask mod 2 = 1 && List.for_all (fun b -> bit env b = 1) bands then 1 else 0
        in
        let group, at, _ = place env written in
        Hashtbl.replace records (group, at)
          (List.fold_left ( lxor ) 0 (List.init (Index_range.value env n) term))
    | _ -> failwith "no other statement"
  in
  go env p;
  Hashtbl.find records ("c", result)

let same name ~split n parity =
  let steps = Split_parities.apply ~reads:2 parity in
  if steps <> parity <> split then failwith (name ^ if split then ": it was not split" else ": it was split");
  for word = 0 to 255 do
    let records () =
      let t = Hashtbl.create 32 in
      for k = 0 to 31 do
        Hashtbl.replace t ("c", k) (word * (2654435761 lsr (k mod 17)) land 1)
      done;
      t
    in
    if
      run ~reads:0 [ ("n", n) ] (records ()) parity
      <> run ~reads:(if split then 2 else 0) [ ("n", n) ] (records ()) steps
    then failwith (Printf.sprintf "%s: another parity of the records %d" name word)
  done

let () =
  let v = Var "v" and written = BQ (Rec, Lit result, Lit 1) in
  let bit e = BQ (Rec, e, Lit 1) and pair e = BQ (Rec, e, Lit 2) in
  let parity n mask bands bits = Op (Parity ("v", n, mask, bands, written, bits)) in
  same "two records" ~split:false 0 (parity (Lit 2) (Lit 1) [ bit v ] (Lit 2));
  same "three records" ~split:true 0 (parity (Lit 3) (Lit 1) [ bit v ] (Lit 3));
  same "pairs under a mask" ~split:true 0 (parity (Lit 5) (Mod (v, Lit 2)) [ pair (Mul (v, Lit 3)) ] (Lit 10));
  same "two records in one term" ~split:true 0
    (parity (Lit 4) (Lit 1) [ bit v; bit (Add (v, Lit 7)) ] (Lit 8));
  for n = 1 to 7 do
    same "a count that is a variable" ~split:true n (parity (Var "n") (Lit 1) [ bit v ] (Var "n"))
  done;
  same "a term that is too wide" ~split:false 0 (parity (Lit 2) (Lit 1) [ BQ (Rec, v, Lit 3) ] (Lit 6));
  print_endline "split parities keep their value"
