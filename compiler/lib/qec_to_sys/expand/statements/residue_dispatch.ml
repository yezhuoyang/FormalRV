(* P2 expand: native surgery readouts serialize finite dispatch using existing zero/one-trip loops. Recover that
   dispatch only for a complete, ordered residue partition whose arms close their windows and do not read their dummy
   loop binders. Cases already gives P5 one shared maximum-width workspace and C5 structural exclusivity; neither the
   physical protocol nor the allocation checker changes. *)

open Gexpr
open Qec_ast

(* The readout's factor and its window's name, when the arm is one surgery readout of one factor, from its ancillas
   to its split, and then at most the store of its outcome and the frame that reads it back. *)
let readout (body : Qec_ast.prog) : (lfactor * string) option =
  match Qec_magic_in.flatten body with
  | Stmt (Alloc (APhys, anc))
    :: Stmt (Surgery s)
    :: Stmt (Alloc (APhys, checks))
    :: Stmt (ExtractSurgery (name, rounds, using, syn))
    :: Stmt (Decode (rs, Some (CSyn, syndrome)))
    :: Stmt (Decode (rc, Some (CRec, out)))
    :: Stmt (SplitSurgery (products, pfam, split, _))
    :: tail
    when s.pfam = None && s.bfam = None && s.sanc = anc && using = checks && name = s.wname && split = name
         && products = s.products && pfam = None && syndrome = syn && out = s.sout
         && fold rs = fold rounds
         && fold rc = fold rounds -> (
      let returned =
        match tail with
        | [] | [ Stmt (StoreSrc _) ] -> true
        | [ Stmt (StoreSrc (r, i, _)); Stmt (CondFrame ([ SelSrc (r', i') ], _)) ] -> r = r' && i = i'
        | _ -> false
      in
      match (s.products, s.blocks) with
      | [ [ f ] ], [ (family, patch) ] when returned && f.lsel = None && family = f.lfam && patch = f.patch ->
          Some (f, s.wname)
      | _ -> None)
  | _ -> None

(* The body of a loop that does not read its index [v]. *)
let unread_index (v : string) (body : Qec_ast.prog) : bool =
  List.for_all
    (function Stmt s -> not (List.exists (Gexpr.mentions v) (Qec_scalar_scope.statement s)) | _ -> false)
    (Qec_magic_in.flatten body)

(** The selector, its arms in order, and the statements after them: [k] loops, loop j of one trip where
    `selector = j`, each the readout of logical qubit j of one block of a code of [k] logical qubits. *)
let recover (e : Expand_env.env) (items : Qec_ast.prog list) :
    (idx * (int * Qec_ast.prog) list * Qec_ast.prog list) option =
  let rec collect ~selector ~k j first names acc rest =
    if j = k then Some (selector, List.rev acc, rest)
    else
      match rest with
      | ForRange (v, Lit 0, hi, body) :: rest
        when (not (Gexpr.mentions v selector))
             && fold hi = fold (idx_equal selector (Lit j))
             && unread_index v body -> (
          match readout body with
          | Some (f, name)
            when (not (List.mem name names))
                 && fold f.logical = Lit j
                 && (Expand_env.factor_code e f).Code.k = k
                 &&
                 match first with
                 | None -> true
                 | Some first -> f.lfam = first.lfam && f.patch = first.patch && f.lkind = first.lkind ->
              collect ~selector ~k (j + 1) (Some f) (name :: names) ((j, body) :: acc) rest
          | _ -> None)
      | _ -> None
  in
  match items with
  | ForRange (_, Lit 0, hi, _) :: _ -> (
      match fold hi with
      | Sub (Lit 1, (Mod (_, Lit k) as selector)) when k > 1 -> collect ~selector ~k 0 None [] [] items
      | _ -> None)
  | _ -> None
