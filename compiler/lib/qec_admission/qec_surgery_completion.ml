(* Admission of the complete canonical surgery region emitted by Local_plan.
   Preparation and band extents have their own checks. This gate prevents an
   incomplete region from claiming the resources of the verified protocol. *)
open Qec_ast
open Gexpr

type phase =
  | Closed
  | Parent of ltarget * merged_blk
  | ParentDecode of ltarget * merged_blk * band
  | OutcomeDecode of ltarget * merged_blk
  | SplitReady of ltarget * merged_blk

exception Invalid of string

let validate ?code_of_family ~code file =
  let require_closed = function
    | Closed -> ()
    | _ -> raise (Invalid "canonical surgery is incomplete at a control-region boundary")
  in
  let same_rounds target r =
    fold r
    = Lit
        (match code_of_family with
        | None -> Code.rounds code
        | Some resolve -> Qec_families.rounds resolve target)
  in
  let rec scan phase = function
    | Skip -> phase
    | Seq (a, b) -> scan (scan phase a) b
    | ForRange (_, _, _, body) | Guard (_, body) ->
        require_closed phase;
        require_closed (scan Closed body);
        Closed
    | Call _ ->
        require_closed phase;
        Closed
    | Stmt statement -> (
        match (phase, statement) with
        | Closed, MergeOp (target, Some merged) -> Parent (target, merged)
        | Closed, MergeBatch (products, Some merged) -> Parent (List.concat products, merged)
        | Parent (target, merged), Extract (r, Some site)
          when same_rounds target r && site.eblk.fam = merged.mname
               && fold site.eblk.blk = Lit 0
               && fold site.eblk.log = Lit 0
               && (site.eparents = None || site.eparents = Some target) ->
            ParentDecode (target, merged, site.edst)
        | ParentDecode (target, merged, records), Decode (r, Some (CSyn, band))
          when same_rounds target r && band = records ->
            OutcomeDecode (target, merged)
        | OutcomeDecode (target, merged), Decode (r, Some (CRec, band))
          when same_rounds target r && band = merged.mout ->
            SplitReady (target, merged)
        | SplitReady (target, merged), Split (Some site) when site.sblk = merged.mname && site.yields = target
          ->
            Closed
        | Closed, Split _ -> raise (Invalid "split has no complete canonical surgery region")
        | Closed, _ -> Closed
        | _ ->
            raise
              (Invalid
                 "canonical surgery requires parent extraction, its syndrome decoder, the full \
                  connection-check decoder, and matching split in that order"))
  in
  try
    List.iter (fun gadget -> require_closed (scan Closed gadget.gbody)) file.gadgets;
    require_closed (scan Closed file.body);
    Ok ()
  with Invalid message -> Error message
