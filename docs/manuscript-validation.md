# Manuscript validation

The last available corrected manuscript snapshot has 296 source-linked
validation marks: 176 **verified**, 120 **relative**, and no active
**partial** marks. Two links point into the reusable Ramsey-space library.
These counts include the detail links, not just theorem-level labels.
The final marker-only review promoted 32 previously conservative relative
labels to direct verified labels: the principal Halpern–Läuchli, both
Milliken, and both Ellentuck endpoints, and exact supporting statements.
The remaining relative markers identify representation and interface
lemmas, many appearing only in the inline review detail layer. The
protected strong-density theorem is marked relative to its induced
ordered forest and linked to the checked composition equivalences.
This is a distinction of mathematical statement correspondence, not of
kernel trust or the presence of unfinished proofs.
The snapshot is the December 29, 22:15:44 manuscript with the validation
patch applied; it pins the proof source commit
`410a5aed83568e53d04be8a75c054916c4c34069` and the audited Ramsey-space
commit `cbe9de967d2b7e404fa9b1e37c5b6d0b941e4474`. Two obsolete review
TODOs and five partial marks were removed or replaced, and the original
authors' comments and revised exposition were preserved.

- [Current anchor index](../scripts/current_manuscript_anchors.json):
  frozen exact source paths, line numbers, declaration names, blob hashes,
  and status. The manuscript fingerprint identifies the snapshot without
  publishing the manuscript itself.
- [Historical supplementary crosswalk](../scripts/manuscript_linked_declarations.json):
  2,239 declarations with exact source blobs and named axiom checks.
  Its older status labels record intermediate development, not unfinished
  proof obligations in the latest manuscript.
- [Release audit](release-audit.md): current evidence and boundaries.
- [Historical validation notes](manuscript-validation-history.md):
  preserved chronological record, including superseded intermediate statuses.

The scripts check the active anchor snapshot separately from the historical
crosswalk. The marker status is an editorial mathematical judgment;
checking a source location and the transitive axioms of a declaration
cannot by itself establish equivalence to prose. Relative markers make
that boundary explicit. Unmarked material is not claimed to be formalized.

For the paper, keep hyperlinks pinned to immutable commits. Each link is independently checked against the exact declaration line and
source blob. The manifest contains the manuscript fingerprint and both
pinned revisions. Before freezing an arXiv submission,
repeat the anchor extraction on the final typeset source and update the
publication revision pins only after all release checks pass.
