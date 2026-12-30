# Sign Audit for `SectionMatchAgreementAll` (`XT3_STEENROD_SECTION_COMPARISON_MATCH_CORE_AGREE`)

## 1. Summary

`SectionMatchAgreementAll` (`src/ImplicitAtlas/Specs/Full/XP/Completion/SectionMatchCoreStatements.lean:109-121`) asserts `SectionAgreement oB oE s d (D.z d hdr)` for the hardcoded canonical class `D.z d hdr := castSteenrodH _ (D.canonical.κ ((n : ℤ) - r) D.z_loc)`.

On the oriented circle $B = S^1 = \mathrm{AddCircle}\ (1 : \mathbb{R})$ with $n = 1,\ r = 0,\ d = 1$, $E = \mathrm{Trivial}\ S^1\ (\mathbb{R}^0)$, $s = 0$, $\iota = \mathrm{Fin}\ 0$, the virtual-class (`RegularCase`) side and the Steenrod (`Shadow.Matches` / `VFC.fundamental`) side differ by **$-1$**. Consequently `SectionMatchAgreementAll` is false as stated, whereas upstream `SectionComparisonStatement` (`SteenrodAndComparisonStatement.lean`) remains true because it quantifies existentially over `SectionModelComparison` (allowing sign/automorphism adjustment via `Match/Core/Comparison/Basic.lean:343-444`).

## 2. Exact Sign Contributions by Component (General $n, r, d$ with $d + r = n$)

| Component | Source Location | Formula / Normalization | Sign for General $(n, r, d)$ | Value at $(1, 0, 1)$ |
|---|---|---|---|---|
| **`Frame.proved` (`D.gen`)** | `SectionComparisonProof/Frame/Basic.lean:413-438`; `SectionMatchCoreStatements.lean:59-64` | Global generator `D.gen ∈ o_Z(Z)` with $\theta_x(\mathrm{val}_x(D.\mathrm{gen}))(o_{E,x}) = +1 \cdot o_{B,x}$ | $+1$ | $+1$ |
| **`Model.kappaIso` (`D.canonical.κ`, `D.z`)** | `Model/Flat.lean:565-682`; `SectionMatchCoreStatements.lean:68-84` | Trivializes `localSteenrod ℚ D.W.S.B` via `Model.valueCoeff` (`germPair _ (germAt D.gen x)`) with no sign twist | $+1$ | $+1$ |
| **`chainSign`** | `Specs/Full/SA/DerivedVirtualClass.lean:119, 145-160` | `chainSign (m : ℤ) := (-1) ^ (m * (m + 1) / 2)`, evaluated in `IsChainDuality` at chain degree $m = -d$ | $(-1)^{d(d-1)/2}$ (`+1` for $d \equiv 0,1\ (4)$; `-1` for $d \equiv 2,3\ (4)$) | $+1$ |
| **`RegularCase.stairSign`** | `EulerData/Sign/RegularCase.lean:4501` | `stairSign d := (-1) ^ (d * (d + 1) / 2)` from the Čech–vertical total differential $(-1)^k d_v$ on `stairCover` | $(-1)^{d(d+1)/2}$ (`+1` for $d \equiv 0,3\ (4)$; `-1` for $d \equiv 1,2\ (4)$) | $-1$ |
| **`RegularCase.crossSign`** | `EulerData/Sign/RegularCase.lean:7982-7995` | `crossSign r d : ℤˣ` from `uniform_cross r d (normalBlocks r d)` relating `modelCross R l r d` to `joinedGamma R r d (normalBlocks r d)` (independent of $R, l$) | `crossSign r d` (abstract `ℤˣ`; machine-proved `crossSign 0 1 = +1`) | $+1$ |
| **`RegularCase.regularSign`** | `EulerData/Sign/RegularCase.lean:10657, 10671-10700, 11711` | `regularSign n r := stairSign (n - r) * crossSign r (n - r)` (`PointNormalization s A R (regularSign n r)`) | $(-1)^{d(d+1)/2} \cdot \mathrm{crossSign}\ r\ d$ | $-1$ |

### Product Formula for General $(n, r, d)$ ($d + r = n$)

Combining `regularSign n r` with `chainSign (-d)`:
$$\mathrm{regularSign}(n, r) \cdot \mathrm{chainSign}(-d)
= (-1)^{\frac{d(d+1)}{2}} \cdot \mathrm{crossSign}(r, d) \cdot (-1)^{\frac{d(d-1)}{2}}
= (-1)^{d^2} \cdot \mathrm{crossSign}(r, d)
= (-1)^d \cdot \mathrm{crossSign}(r, d).$$

Notes on additional dimension-dependent orientation/pairing factors (general $n, r, d$):
- **`Frame.proved` vs `stair_coefficient`**: In an oriented chart $(P, L)$ with $\det L > 0$ and `linearBlocks r d : ℝ^r × ℝ^d ≃L ℝ^n`, `RegularCase.stair_coefficient` gives $L_*(\theta(\mathrm{val}(w_{\mathrm{st}}))(o_E)) = \mathrm{regularSign}(n,r) \cdot o_B$, so the dual stair $d$-cocycle $w_{\mathrm{st}}$ (whose virtual pushforward evaluates to $+1$ under `D.I'.τ ∘ virtualPushClass ∘ q_I'⁻¹`) satisfies $\mathrm{val}(w_{\mathrm{st}}) = \mathrm{regularSign}(n, r) \cdot \mathrm{val}(D.\mathrm{gen})$.
- **Čech–Steenrod pairing vs `VFC.fundamental`**: In general $(n, r, d)$, matching the top-simplex evaluation of `w_st` on `stairCover` with `VFC.fundamental oB oE s` via `Shadow.Matches` / `VirtualClass.projection` may also carry a pure dimension-dependent sign $\varepsilon_{\mathrm{pair}}(n, r) \in \mathbb{Z}^\times$ from comparing:
  1. `linearBlocks r d : ℝ^r × ℝ^d ≃L ℝ^n` (fibre $r$ first, zero locus $d$ second) against `VFC.inducedOrientation` / `VFC.fundamental`'s ordering of $T_x Z$ and $E_x$ (potential Koszul sign $(-1)^{rd}$), and
  2. the simplex/nerve orientation of `stairTop d` in `compactTotal (stairCover f hf)` against `Shadow.projection` of `VFC.fundamental` (`VFC.simplex_orientation_sheet`).
  - **At $(n, r, d) = (1, 0, 1)$**, we verified $\varepsilon_{\mathrm{pair}}(1, 0) = +1$ directly (see §3).
- Thus for general $(n, r, d)$, the total mismatch sign between `D.z d hdr` and the perturbation virtual class is a **uniform dimension-only sign**
  $$\varepsilon_{\mathrm{tot}}(n, r) = (-1)^d \cdot \mathrm{crossSign}(r, d) \cdot \varepsilon_{\mathrm{pair}}(n, r) \in \mathbb{Z}^\times,$$
  with **$\varepsilon_{\mathrm{tot}}(1, 0) = -1$**.

## 3. Verification Status on $S^1$ ($n = 1, r = 0, d = 1$)

- **Machine-verified in Lean (0 `sorry`, `sessions/42d93e71-.../Counterexample.lean`)**:
  - Stages 1–2B (job `e2306623-d747-4812-b0c4-8935d38063b0`, PASSED 49.4s): explicit $S^1$ manifold/atlas `A0`, `SectionMatchChoice` `D0`, fundamental class `cS1` (`VFC.fundamental oB oE s0 cS1`), and `evalCocycle_projection_eq_one` (for any `Shadow.Matches 1 z cS1`, the 4-arc Čech 1-cocycle $\omega_4$ pairs to $+1$ with `Shadow.projection Q 1 b`).
  - Stage 3A (0 errors in jobs `648c9e60`, `0ce36a32`, `edba8d4f`): `crossSign 0 1 = 1`, `regularSign 1 0 = -1`, `dualPoint_eval_one` (`D0.I'.τ (VA.virtualPushClass _ _ _ (q_I'.symm a_pt)) = 1`), and `w_st_topK_eq_neg_gen` (`w_st` on `topK = {fStair 0}` equals `(-1 : ℚ) • res D0.gen`).
  - Stage 3B-1 (through `z_thick_d_zero` 0 errors in job `07ebc147`): explicit global 1-cocycle `z_thick` / `z917_fib` with weight `edgeWeight = (-1) • ω4` matching `w_st` on `stairTop 1`.
- **Algebraic conclusion at $(1, 0, 1)$**:
  - Virtual-class side: `D0.I'.τ (virtualPushClass (H¹(D0.W.μ) [z917_fib])) = +1` (via `q_I'(H¹(μ)[z917_fib]) = a_pt` and `dualPoint_eval_one`).
  - Steenrod side under `SectionMatchAgreementAll`: `chainSign (-1) * (-1) * evalCocycle(projection(D0.z 1 rfl)) = (+1) * (-1) * (+1) = -1 ≠ +1`.

## 4. Implications for Spec Repair

The failure is purely in the hardcoded sign of `D.z d hdr` in `SectionMatchCoreStatements.lean:80-84, 109-121`:
- **Option A (existential sign in `SectionMatchAgreementAll` / `SectionMatchComparisonAll`)**: state `∃ ε : ℤˣ, SectionAgreement oB oE s d ((ε : ℚ) • D.z d hdr)` (and correspondingly match `(ε : ℚ) • D.z d hdr` in `SectionMatchComparisonAll`, which `Match/Core/Comparison/Basic.lean` already supports via `adjustComparison` with scalar multiplication `ε • id`).
- **Option B (explicit sign `ε(n, r) : ℤˣ` in `SectionMatchChoice.z`)**: multiply `D.z d hdr` by a fixed dimension-dependent unit `ε(n, r) : ℤˣ` (or absorb it into `D.canonical.κ` / `D.gen`) matching the exact uniform sign from `RegularCase.point_normal`, `chainSign`, and the `VFC.fundamental` orientation convention. Option A avoids baking an opaque `Classical.choose` (`crossSign r d`) into the spec interface while still implying `SectionComparisonStatement` verbatim.
