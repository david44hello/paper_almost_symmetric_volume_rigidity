# The Croke–Dairbekov–Sharafutdinov (2000) Conjecture Holds for Almost Locally Symmetric Manifolds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/RNVBX.KTJJJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25857235  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25855933

## Abstract

Croke, Dairbekov, and Sharafutdinov (2000) conjectured that for negatively curved metrics longer closed geodesics force larger volume, and Burns and Katok (1985) conjectured that the marked length spectrum determines a closed negatively curved manifold up to isometry. Let N be a closed oriented Riemannian manifold of dimension n ≥ 3 satisfying −κ ≤ sec_N ≤ −1 and |∇ R_N| ≤ ε, where ε > 0 depends only on n and κ. We prove that if M is any closed oriented Riemannian manifold with a continuous map f : M → N of degree one such that every closed curve c in M is at least as long as the closed geodesic of N in the free homotopy class of f ∘ c, then vol M ≥ vol N, with equality if and only if f is homotopic to an isometry. No curvature assumption is placed on M, and ε does not depend on the volume or topology of N. Combined with Hamenstädt's volume theorem (for κ < 4) and D'Ambrosio's theorem that equal marked lengths force equal volumes (for general κ), this settles the Burns–Katok conjecture for all such targets N, providing uniform C^3 neighborhoods of rigid metrics around every closed negatively curved rank-one locally symmetric manifold of dimension n ≥ 3 normalized to largest sectional curvature −1. The same method shows that compact domains of arbitrary size in the universal cover of N are strict minimal fillings against all compact fillings (not necessarily orientable or connected), with closeness independent of the domain. Second, for every closed negatively curved rank-one locally symmetric manifold (N_0, g_0) of dimension n ≥ 4, we prove that a negatively curved metric on N_0 that is C^0-close to g_0 with a lower curvature bound, or any closed negatively curved manifold N with π_1(N) ≅ π_1(N_0) having almost minimal volume entropy h(N)^n vol(N) and a lower curvature bound in units of h(N)^2, is determined by its marked length spectrum among all closed negatively curved manifolds, with closeness depending on (N_0, g_0) and on the curvature bound; we also show that for any closed negatively curved target the universal covers of all negatively curved competitors with the same marked length spectrum form a precompact family in the pointed equivariant Gromov–Hausdorff topology. Third, supplying the closing step for the C^0-close and almost-minimal-entropy rigidity theorems, we prove a scale-free direction-sphere diameter criterion without curvature pinching: two closed nonpositively curved manifolds M, N of dimension n ≥ 4 with −κ ≤ sec_N ≤ 0 and a smooth strict contact reversal-commuting geodesic-flow conjugacy are isometric whenever each projected direction sphere has diameter less than c_n / √κ (with c_4 = 4.4), without assuming Anosov flows. Finally, an appendix adapts this minimax height-centre construction using moving totally geodesic walls to give, starting from a C^1 conjugacy of the geodesic flows, a short explicit area-nonincreasing (and in higher dimensions volume-nonincreasing) map proving Otal and Croke's (1990) theorem for surfaces and hyperbolic rigidity in all dimensions without entropy. Both the Burns–Katok conjecture for n ≥ 4 and the Croke–Dairbekov–Sharafutdinov conjecture for n ≥ 3 remain open in general.

## Contents

- `paper/almost_symmetric_volume_rigidity_v2.pdf`: the paper (v2, 33 pages).
- `paper/almost_symmetric_volume_rigidity_v2.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 02:10:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982559** (`2027-01-01 02:31:52 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_almost_symmetric_volume_rigidity/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 03:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982566** (`2027-01-01 03:46:12 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
