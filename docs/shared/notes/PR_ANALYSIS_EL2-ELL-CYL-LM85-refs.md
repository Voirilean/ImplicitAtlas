# Lockhart–McOwen [LM85] and the card PR_ANALYSIS_EL2-ELL-CYL

R. B. Lockhart, R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), no. 3, 409–447.
PDF: `docs/shared/papers/Lockhart-McOwen-1985-EllipticOperatorsNoncompactManifolds.pdf`
(NUMDAM `ASNSP_1985_4_12_3_409_0`). Cited by Pardon (B.5.2, p. 145–146) for the top row of (B.5.8).

| LM85 | content | used in |
| --- | --- | --- |
| §1 (1.1)–(1.4) | weighted Sobolev norms on a manifold with one cylindrical end, closure of `C₀^∞` | CYL-END, CYL-BAN |
| Thm 1.1 | translation invariant operator: Fredholm iff `δ ∉ D_A` (discrete set of indicial values) | CYL-MODEL |
| §2 (2.1)–(2.3) | full cylinder: isomorphism, inverse `R_δ(λ)` | CYL-MODEL |
| §2 (2.4) | a priori inequality on the full cylinder | CYL-MODEL |
| §2 p. 420–421 | parametrix `T = ψ₁P₁φ₁ + ψ₂Rφ₂`, `A T = I + K`, `K` compact (Rellich) | CYL-CORE, CYL-FRED |
| Thm 1.3/1.4 | boundary problems (not needed: no boundary condition on the glued surface) | — |
| Thm 6.1/6.2 | `A` asymptotic to `A_∞`: `A = Ã + E`, `E` small; Fredholm for the same `δ` | CYL-FRED (`fredholmCondition_add_small`) |
| Thm 8.1 | several ends with different weights | CYL-FRED |

DAG of the split of `PR_ANALYSIS_EL2-ELL-CYL` (sink = parent card):
TOOLS, RELLICH → END, CORE → BAN, MODEL → OP → FRED → parent.
