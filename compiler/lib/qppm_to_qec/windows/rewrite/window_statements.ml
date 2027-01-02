(* The statements of a surgery window, and the bands that they take from the tail of the unit. *)

open Gexpr
open Qec_ast
open Window_affine
open Window_shapes
open Window_ports

(* The window's ancilla, the check ancilla and the syndrome of its extraction, its outcomes, and the readout of
   its ancilla *)
type bands = { sanc : band; chk : band; syn : band; sout : band; rd : band }

(* The products, listed or as a family over a range, and the blocks that the window holds *)
type members = {
  products : ltarget list;
  blocks : (string * idx) list;
  fam : (string * idx * idx * ltarget) option;
  bfam : (string * idx * idx * string * idx) option;
}

let listed products blocks : members = { products; blocks; fam = None; bfam = None }

let write ~(rounds : idx) (shape : shape) (wname : string) { products; blocks; fam; bfam }
    { sanc; chk; syn; sout; rd } : prog list =
  [
    Stmt (Alloc (APhys, sanc));
    Stmt
      (Surgery
         {
           sys = shape.sys;
           wname;
           products;
           blocks;
           pfam = fam;
           bfam;
           sanc;
           sout;
           scommuting = true;
           sdistinct = true;
         });
    Stmt (Alloc (APhys, chk));
    Stmt (ExtractSurgery (wname, rounds, chk, syn));
    Stmt (Decode (rounds, Some (CSyn, syn)));
    Stmt (Decode (rounds, Some (CRec, sout)));
    Stmt (SplitSurgery (products, fam, wname, rd));
  ]

(* The name of a new statement, which runs as [windows] windows *)
let new_name env (shape : shape) ~(windows : int) : string =
  env.count <- env.count + 1;
  env.windows <- env.windows + windows;
  if not (List.mem shape.sys env.used) then env.used <- env.used @ [ shape.sys ];
  Printf.sprintf "%s_%d" shape.sys env.count

let log env form = Printf.ksprintf (fun line -> env.log <- line :: env.log) form

(* The bands of a window written alone *)
let take_bands cur ~(nrounds : int) (shape : shape) ~(outcomes : unit -> band) : bands =
  let sanc = take cur `P shape.anc in
  let chk = take cur `P shape.rows in
  let syn = take cur `S (nrounds * shape.rows) in
  let sout = outcomes () in
  let rd = take cur `R shape.anc in
  { sanc; chk; syn; sout; rd }

(* The bands of the windows of one period, in a loop of [copies] periods over [binder].  A window is given by
   its shape, its first trip in the period and its number of trips; a period has [trips] trips.  Also the
   outcomes of all periods, one bit a trip. *)
let take_periodic cur ~nrounds ~copies ~binder ~trips ~(outcomes : unit -> band) windows : band * bands list =
  let sum size = List.fold_left (fun sum ((shape : shape), _, _) -> sum + size shape) 0 windows in
  let cells = sum (fun s -> s.anc + s.rows)
  and syndromes = sum (fun s -> nrounds * s.rows)
  and readouts = sum (fun s -> s.anc) in
  let phys = take cur `P (copies * cells) in
  let syns = take cur `S (copies * syndromes) in
  let outs = outcomes () in
  let rds = take cur `R (copies * readouts) in
  let at (b : band) pitch offset width =
    let first = Option.get (lit b.lo) + offset in
    let from c = fold_ (Add (Mul (Lit pitch, Var binder), Lit c)) in
    { lo = from first; hi = from (first + width) }
  in
  let next (cell, syndrome, readout) ((shape : shape), first, n) =
    let rows = nrounds * shape.rows in
    ( (cell + shape.anc + shape.rows, syndrome + rows, readout + shape.anc),
      {
        sanc = at phys cells cell shape.anc;
        chk = at phys cells (cell + shape.anc) shape.rows;
        syn = at syns syndromes syndrome rows;
        sout = at outs trips first n;
        rd = at rds readouts readout shape.anc;
      } )
  in
  (outs, snd (List.fold_left_map next (0, 0, 0) windows))
