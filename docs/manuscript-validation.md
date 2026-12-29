# Manuscript validation

The last available corrected manuscript snapshot has 293 source-linked
validation marks: 141 **verified**, 152 **relative**, and no active
**partial** marks. Two links point into the reusable Ramsey-space library.
These counts include the detail links, not just theorem-level labels.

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

For the paper, keep hyperlinks pinned to immutable commits. The existing
links remain valid after adding public facade modules; their source blobs
and anchor lines have not changed. Before freezing an arXiv submission,
repeat the anchor extraction on the final typeset source and update the
publication revision pins only after all release checks pass.
