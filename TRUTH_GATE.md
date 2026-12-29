# Truth gate

Read this before changing a formal statement or publishing a claim about this repository.

The companion paper is a conditional reduction. It does not prove global regularity for 3D Navier–Stokes. The Lean kernel only checks that a proof establishes the formal proposition; the author still has to decide whether that proposition matches the paper.

## Files

- Semantics.lean defines formal_claim from the main theorem and writes paper_claim separately from the paper's wording. The theorem intended_correspondence proves that the two are equivalent.
- truth-gate.lock.json records hashes of both statements and the paper, the base commit, the toolchain, and the approval status.
- scripts/verify-lock.sh builds the project and checks the lock and all theorem axioms. The Truth gate workflow runs it on pull requests and on pushes to main.

Defining paper_claim as formal_claim, or as an alias that unfolds to it, would make the correspondence meaningless. The checker rejects such aliases and rejects a correspondence proved only by reflexivity. It also rejects sorry, admit, native_decide, and axioms other than propext, Classical.choice, and Quot.sound.

## Review

The current transcription is **PENDING AUTHOR APPROVAL**. A passing technical check does not mean Benjamin Stanley Frohman has approved it. Do not merge or publish this transcription as approved until he approves or corrects it.

If the paper statement or either Lean statement changes, present the change to the author for review and update the lock only with his approval. Never claim that this repository solves the Navier–Stokes Millennium problem.
