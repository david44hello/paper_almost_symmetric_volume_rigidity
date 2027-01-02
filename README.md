# The Croke–Dairbekov–Sharafutdinov (2000) Conjecture Holds for Almost Locally Symmetric Manifolds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/RNVBX.KTJJJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25859674  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25855933

## Abstract

Croke, Dairbekov, and Sharafutdinov (2000) conjectured that for negatively curved metrics longer closed geodesics force larger volume, and Burns and Katok (1985) conjectured that the marked length spectrum determines a closed negatively curved manifold up to isometry. First, for closed oriented N (n ≥ 3) with −κ ≤ sec_N ≤ −1 and |∇ R_N| ≤ ε(n,κ), any closed oriented M with a degree-one map f:M → N non-shortening closed curves satisfies vol M ≥ vol N, with equality iff f is homotopic to an isometry (no curvature assumption on M, ε independent of volume or topology). With Hamenstädt's and D'Ambrosio's volume theorems, this settles Burns–Katok on uniform C³ neighborhoods of all closed negatively curved rank-one locally symmetric manifolds (n ≥ 3, largest curvature normalized to −1), and shows compact domains of any size in the universal cover of N are strict minimal fillings. Second, near any closed negatively curved rank-one locally symmetric (N₀,g₀) (n ≥ 4), we prove marked length rigidity for C⁰-close metrics and almost-minimal-entropy manifolds under a lower curvature bound, plus pointed equivariant Gromov–Hausdorff precompactness for arbitrary negatively curved targets. Third, we prove a scale-free direction-sphere diameter rigidity criterion in nonpositive curvature without pinching or Anosov assumptions (cₙ/√(κ) for n ≥ 4, c₄ = 4.4). Fourth, calling a closed negatively curved N strictly minimal if [N] is the unique least-volume integral n-cycle in its class in the quotient of the injective hull of its universal cover by π₁(N), we prove that strict minimality is an open condition (C⁰-stable under two-sided negative curvature bounds) and holds for all closed negatively curved locally symmetric and almost locally symmetric manifolds (n ≥ 3)—giving, with D'Ambrosio's volume theorem, open sets of rigid metrics in every dimension n ≥ 4 on closed manifolds not homotopy equivalent to any closed locally symmetric manifold. For every closed negatively curved (N,g₀), [N] is the strict minimum among cycles of its class near N, so vol(g) ≥ vol(g₀) for all g ≤ (1+ε)g₀ whose marked lengths are at least those of g₀; along a C² path of negatively curved metrics starting at a strictly minimal one, the volume conjecture can fail only at or after a metric with a second minimizer far from N. The same stability holds for compact domains compared with all currents with the same boundary, and every compact domain of volume below v(n,κ) in a complete simply connected manifold with −κ ≤ sec ≤ −1 is strictly minimal regardless of shape. An appendix adapts the minimax height centre via moving walls to give an explicit entropy-free proof of surface and hyperbolic rigidity. In general the Burns–Katok conjecture remains open for n ≥ 4 and the volume conjecture for n ≥ 3.

## Contents

- `paper/almost_symmetric_volume_rigidity_v3.pdf`: the paper (v3, 49 pages).
- `paper/almost_symmetric_volume_rigidity_v3.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization files (see `lean/README.md`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 02:10:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982559** (`2027-01-01 02:31:52 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 03:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982566** (`2027-01-01 03:46:12 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 07:10:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982593** (`2027-01-01 07:39:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
