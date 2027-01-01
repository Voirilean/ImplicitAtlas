> **说明**：本文档仅供参考；其中 `EquivariantLocalStage` 为尚未证明的显式前提。

# Additive Design Specification for Card C-b (`XT3_GW_ATLAS_ORIENT_GEOM`): `AnchorData` Transport & `Γ_I`-Equivariant Smooth Orientation

## Overview

This document specifies a **purely additive** (zero modifications to existing `AnchorData`, `CompatibleAt`, `LocalModelsAnchored`, `LocalStage`, or any existing `Specs` file) strengthening of `SmoothOrient.IndexFrame.GeometryStages.LocalStage` for Card C-b (`XT3_GW_ATLAS_ORIENT_GEOM`) that:
1. Closes both the **cross-component** and **single-component** `Γ_I`-equivariance gaps of `LocalStage`;
2. Directly implies the original `LocalStage` (`equivariantLocalStage_implies_localStage`);
3. Directly produces the **exact** `Γ_I`-equivariant continuous orientation on `Vertical.smoothPart` required as the premise of Card C-a (`XT3_GW_ATLAS_ORIENT_TOPO`, matching `src/Targets/XT3_GW_ATLAS_ORIENT_TOPO.lean` character-for-character);
4. Places **all** trimmed new target definitions directly in `src/Targets/XT3_GW_ATLAS_ORIENT_GEOM.lean` using ONLY transparent `def`/`theorem` declarations (ZERO new `structure` or `inductive` types), so `src/ImplicitAtlas/Impl/Full/GW/AtlasOrientGeom/Main.lean` never imports `Targets.*` yet `@Main.proved` unifies with `verify_XT3_GW_ATLAS_ORIENT_GEOM` by `isDefEq`.

**Explicit Premise & Proof Responsibility:**
- `EquivariantLocalStage` is an **as-yet-unproved explicit premise** of `XT3_GW_ATLAS_ORIENT_GEOM`. Whether and how `EquivariantLocalStage` itself will be proved will be decided only after `XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_LOCAL_ANCHOR` yields its outcome. `ANCHOR` and all of its subcards are untouched.
- `SmoothAt e z → SmoothAt e_γ (T z)` is **proved inside Card C-b (`XT3_GW_ATLAS_ORIENT_GEOM`) itself** by replacing the witness representative `r` with the `γ`-acted representative `StableThickened.act γ r` and `κ` with `ρ_γ ∘ κ` (`fun v => ChartEquivariance.actCoeff γ (κ v)`), while keeping the holomorphic curve family `(ℓ, P, Div, O, b)` and map family `U` unchanged.

---

## 1. Structural Gap in `LocalStage` & Both Countermodels

### 1.1 Exact Structural Gap

In `src/ImplicitAtlas/Specs/Full/GW/SmoothOrientGeometryStages.lean`:
- `AnchorData` (lines 24–62) takes `(k, coeffBasis, H0, H1, z, a)` — it **never mentions the witness chart `e`** and **never compares `z` with `γ • z`**.
- `LocalModelsAnchored` (lines 101–122) connects `AnchorData` to `e` **only** via the same-point clause:
  ```lean
  ∀ hz : SmoothAt e z, ∀ L, Between e (r z ⟨e, hz⟩) z L →
    ∃ D₂ : AnchorData (m := m) k coeffBasis H0 H1 z (a z ⟨e, hz⟩),
      CompatibleAt D₂ D₁ L
  ```
  where `(H0, H1)` are existentially quantified separately per `(e, x, z)` and the group action `γ • ·` never appears anywhere.

### 1.2 Countermodel (a): `γ` Swapping Two Connected Components `C₁, C₂` of `smoothPart` (Odd `m`)

Suppose `m = vdim + d` is odd (equivalently `d = dim E_I` is odd, since `vdim` is always even in GW) and `smoothPart` has two disjoint connected components `C₁, C₂` with `γ • C₁ = C₂`.
Given **any** valid witness `(k, coeffBasis, r, a, href, hloc)` of `LocalModelsAnchored J β α m`, construct a modified witness that is unchanged outside `C₂`, and **on `C₂` only** applies the central involution `S := -LinearEquiv.refl ℝ (Par m)`:
- `a' z h := (a z h).change S`;
- For `(e, x)` with `x ∈ C₂`: shrink `U` to the path-component of `x` in `U ∩ C₂`, replace `(f z).frame` by `(first S d).trans (f z).frame`, and in `D₁, D₂` replace `r_base ↦ -r_base` and `π ↦ -π` (leaving `r, N, b, P, R, H0, H1, ι, ψ, q_map, θ` unchanged).

Because `-id` commutes with every `L : Par m ≃ₗ[ℝ] Par m`, fixes `0`, and leaves `q.2.2` untouched, **every single field of `LocalModelsAnchored` continues to hold**. Yet `det(-id_{Par m}) = (-1)^m = -1` flips `ModelAt.sign` on `C₂` while fixing `C₁`. Hence `LocalModelsAnchored` cannot fix the relative `Γ_I`-sign across swapped components.

### 1.3 Countermodel (b): `γ` Mapping a Single Connected Component `C` to Itself (All Parities of `m`, Fixed Point OR Free Involution)

Even when `smoothPart` is a **single connected component `C`** with `γ(C) = C` and `m` is **even or odd**, `LocalModelsAnchored` still fails to derive `σ(e_γ, γ • z) = sign(det(actCoeff γ)) · σ(e, z)`:

1. **Abstract/model-theoretic failure (single component, both fixed point and free involution):**
   - Along any path in `C` connecting `z` to `γ • z` covered by witness charts `e = e₀, e₁, ..., e_N = e_γ`, `LocalModelsAnchored + AlignStage + Naturality + Constancy` only computes the **topological orientation transport sign** `ε_top(γ) ∈ {+1, -1}` of `T_γ : C → C` along `C` — it **never compares `ε_top(γ)` with `sign(det(actCoeff γ))`**, because `CompatibleAt` inside `LocalModelsAnchored` only compares two representatives at the **same** point `z` with `D₁.N.coeff w₁.1.2 = D₂.N.coeff w₂.1.2` (no `actCoeff γ` factor ever enters).
   - **Fixed-point instance on `C`:** On `C ≃ ℝ²` (`m = 2`, `d = 2`), with `T_γ = +id` on `C` (`ε_top(γ) = +1`) and `det(actCoeff γ) = -1` on `E_I`, every local smooth-chart transition and every `LocalModelsAnchored` witness is satisfied (`a_{e_γ}(z).sign = +a_e(z).sign`), yet `Γ_I`-equivariance requires `a_{e_γ}(z).sign = -a_e(z).sign`.
   - **Free-involution instance on `C`:** On `C = ℂ \ {0}` (`m = 2`, `d = 2`) with free involution `T_γ(w) = -w` (`det dT_γ = +1`, `ε_top(γ) = +1`) and `det(actCoeff γ) = -1` on `E_I`, `LocalModelsAnchored` yields `σ(e_γ, -z) = +σ(e, z)` along paths in `ℂ \ {0}`, whereas `Γ_I`-equivariance requires `-σ(e, z)`.
2. **Lean proof-theoretic failure on the actual GW space (even for fixed `C`):**
   - Extracting `D₁` for `(e, z)` and `D₁'` for `(e_γ, γ • z)` from `LocalModelsAnchored` yields separately existentially quantified types `(H0, H1)` and `(H0', H1')` — `CompatibleAt D₁' (actAnchor D₁ γ) id` is **not even well-typed**.
   - Even if `H0 = H0'` and `H1 = H1'`, at a fixed point `γ • z = z` with non-scalar chart differential `L = d(e ∘ γ⁻¹ ∘ e⁻¹)(e z)`, `LocalModelsAnchored` is invariant under conjugating `r_base, π` at `r z` by any `M ∈ GL(m, ℝ)` not commuting with `L` and at every chart `e` by `L_e⁻¹ ∘ M ∘ L_e`, preserving every same-point `CompatibleAt` while breaking `γ`-transport compatibility.

---

## 2. Trimmed Target Architecture (All New `def`s Inside `targetCode`)

`src/Targets/XT3_GW_ATLAS_ORIENT_GEOM.lean` contains **ONLY** the definitions actually referenced by the target statement (`RealExactAnchor` and `ChartPinnedReadout` are excluded from the target and preserved only as background notes in Appendix A).

All new definitions live in `namespace ImplicitAtlas.Targets.XT3_GW_ATLAS_ORIENT_GEOM` as transparent `def`/`theorem` declarations (ZERO new `structure` or `inductive` types):

### 2.1 Constructive `γ`-Transport of `ModelAt` and `AnchorData` (Zero Extra Hypotheses)

Using merged `ImplicitAtlas.Impl.Full.GW.ChartEquivariance.{actCoeff, regular_act, movingIdentification_smul, pulledForm_smul_of_moving, thickAut_act}`:
- `act_mem_locus` (`theorem`): `x ∈ Vertical.locus J β α → γ • x ∈ Vertical.locus J β α`.
- `coeffParEquiv coeffBasis γ : Par d ≃ₗ[ℝ] Par d := (coeffBasis.trans (actCoeff γ)).trans coeffBasis.symm`.
- `rebaseCoeff m R : Q m d ≃ₗ[ℝ] Q m d := (LinearEquiv.refl ℝ (Par m)).prod ((LinearEquiv.refl ℝ Marks).prod R)`.
  Block-diagonal determinant: `LinearMap.det (rebaseCoeff m R).toLinearMap = LinearMap.det R.toLinearMap` (for **all** `m, d`, zero Koszul sign).
- `actModelAt a coeffBasis γ : ModelAt m d := a.rebase (rebaseCoeff m (coeffParEquiv coeffBasis γ).symm)`.
  By `XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE`:
  `(actModelAt a coeffBasis γ).value = EL.orientationRayValue a.value (LinearMap.det (actCoeff γ).toLinearMap)⁻¹`,
  hence **`(actModelAt a coeffBasis γ).sign = sign(det(actCoeff γ)) · a.sign`**.
- `actVerticalCover`, `actVerticalModel`, `actVerticalChart`, `actVerticalChart_center`, and **`actAnchor D γ`**:
  Constructs `AnchorData k coeffBasis H0 H1 ⟨γ • z.val, act_mem_locus γ z.2⟩ (actModelAt a coeffBasis γ)` directly from `D : AnchorData k coeffBasis H0 H1 z a`:
  - `r' := StableThickened.act γ D.r` (`hclass` by `D.hclass`, `hnodes := D.hnodes`);
  - `N'` keeps `U, E, Y, ξ, η` identical and sets `N'.coeff := D.N.coeff.trans (actCoeff γ)`;
  - `b'` keeps `toCoordinates` and `F := D.b.F` identical, sets `φ' t i z := γ i • D.b.φ t i z`, with `b'.center = D.b.center` propositionally (`actVerticalChart_center`);
  - `P := D.P`, `R := D.R`, `H0, H1, ι, ψ, q_map, r_base` are **identical** to `D`; `π, θ` are composed with `LinearEquiv.ofEq _ _ hker`;
  - `hFrame00` and `hFrameExtra` hold because `coeffBasis ((coeffParEquiv coeffBasis γ).symm t) = (actCoeff γ).symm (coeffBasis t)`, canceling `actCoeff γ` in `N'.coeff.symm`;
  - `hFrameBase` and `hFrameKer` hold identically (using `map_zero` on `t = 0`).

### 2.2 Additive Equivariant Interface: `EquivariantLocalModelsAnchored` / `EquivariantLocalStage`

`EquivariantLocalModelsAnchored` preserves **every single field** of `LocalModelsAnchored` verbatim, and conjoins ONE additive clause right inside `∀ z ∈ U, ∃ H0 H1 D₁`:
```lean
∀ (γ : ThickenedMap.Gamma α)
  (T : ↥(Vertical.locus J β α) ≃ₜ ↥(Vertical.locus J β α))
  (_ : ∀ y, (T y).val = γ • y.val)
  (_ : SmoothAt e z)
  (hz' : SmoothAt (T.symm.toPartialHomeomorph.trans e) (T z))
  (L' : Par m ≃ₗ[ℝ] Par m),
  Between (T.symm.toPartialHomeomorph.trans e)
    (r (T z) ⟨T.symm.toPartialHomeomorph.trans e, hz'⟩) (T z) L' →
  ∃ D₂' : AnchorData (m := m) k coeffBasis H0 H1
      ⟨γ • z.val, act_mem_locus γ z.2⟩
      (a (T z) ⟨T.symm.toPartialHomeomorph.trans e, hz'⟩),
    CompatibleAt D₂' (actAnchor D₁ γ) L'
```
Why this clause is **minimal, type-exact, and `isDefEq`-safe**:
- `D₂'` uses the **same** `(H0, H1)` as `D₁` (and `actAnchor D₁ γ`), so `CompatibleAt D₂' (actAnchor D₁ γ) L'` is well-typed without needing extra `e0, e1` equivalences.
- `D₂'` lives over `z' = ⟨γ • z.val, act_mem_locus γ z.2⟩` (note `z' = T z` by `Subtype.ext`), and targets the reference model `a (T z) ⟨e_γ, hz'⟩`.
- Everything remains **existentially** quantified (no universal quantification over arbitrary unpinned `LocalExactData`).
- Because ALL new definitions are pure `def`/`theorem` (zero `structure`/`inductive`), `src/ImplicitAtlas/Impl/Full/GW/AtlasOrientGeom/Main.lean` never imports `Targets.*` — it defines its own copies of the helper `def`s and proves `Main.proved`, which unifies with `verify_XT3_GW_ATLAS_ORIENT_GEOM` by `isDefEq`.

---

## 3. Resolution of `hEuc` in the C-a/C-b Bridge (Completely Eliminated)

When composing Card C-a (`XT3_GW_ATLAS_ORIENT_TOPO`) with Card C-b (`XT3_GW_ATLAS_ORIENT_GEOM`), no extra local-Euclideanness premise `hEuc` is needed:
1. `Vertical.RegularityPackage data β D` (`src/ImplicitAtlas/Specs/Full/GW/GromovWitten.lean`) yields `(hReg.2 c hc1 τ hτ).1 I : Vertical.OpenOriented (τ I) c` (`src/ImplicitAtlas/Specs/Full/GW/VerticalRegularity.lean:72-82`).
2. `Vertical.OpenOriented (τ I) c` explicitly provides:
   ```lean
   ∃ Y₀ : Type, ∃ _ : TopologicalSpace Y₀, ∃ e₀ : ↥R ≃ₜ Y₀,
     AN.LocallyEuclideanOfDimension (Set.univ : Set Y₀) m.toNat ∧ ...
   ```
3. By definition (`src/ImplicitAtlas/Specs/Full/AN/GluingOrientation.lean:48-54`), `AN.LocallyEuclideanOfDimension (Set.univ : Set Y₀) m` is invariant under homeomorphisms: given **any** `(Y : Type) [TopologicalSpace Y]` and `e : ↥R ≃ₜ Y`, composing with `φ := e.symm.trans e₀ : Y ≃ₜ Y₀` directly yields `AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m.toNat` with zero extra assumptions.

---

## 4. Audit of All Mainline Declarations Used by Card C-b

| # | Role in Proof | Card Code | Exact Full Mainline Declaration Name | Mainline File Path | Mainline Status | Notes |
|---|---|---|---|---|---|---|
| (i) | Align (`AlignStage`) | `XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_ALIGN` | `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.Main.proved` | `src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/SmoothOrientSign/GeometryAlign/Main.lean` | **COMPLETED (merged)** | `theorem proved : AlignStage` |
| (ii) | Transition (`ChartTransition`) | `XT3_GW_REG_SMOOTH_ORIENT_TRANSITION` | `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition.Main.proved` | `src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/SmoothOrientTransition/Main.lean` | **COMPLETED (merged)** | `theorem proved : ImplicitAtlas.Full.GW.SmoothOrient.ChartTransition` |
| (iii) | Naturality | `XT3_GW_REG_SMOOTH_ORIENT_SIGN_NATURALITY` | `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Naturality.Main.proved` | `src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/SmoothOrientSign/Naturality/Main.lean` | **COMPLETED (merged)** | `theorem proved : Naturality` |
| (iv) | Constancy | `XT3_GW_REG_SMOOTH_ORIENT_SIGN_CONSTANCY` | `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Constancy.Main.proved` | `src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/SmoothOrientSign/Constancy/Main.lean` | **COMPLETED (merged)** | `theorem proved : Constancy` |
| (v) | `SIGN_REBASE` | `XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE` | `ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main.proved` | `src/ImplicitAtlas/Impl/Full/GW/SmoothOrientSignRebase/Main.lean` | **In acceptance / pending merge** | Do not submit formal `finish` until merged; do not re-prove inside `AtlasOrientGeom` |
| (vi) | `ORIENT_CRITERION` (+ assembly helpers) | `XT3_GW_REG_ORIENT_CRITERION` | `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Main.proved` (plus `SmoothOrientAssemble.Main.{small_thickened, exists_det_equiv, coeff_homeo}`) | `src/ImplicitAtlas/Impl/Full/GW/AtlasRegularity/OrientCriterion/Main.lean` (and `.../SmoothOrientAssemble/Main.lean`) | **COMPLETED (merged)** | Positive-det gluing criterion |
| (vii) | `ChartEquivariance` | `XT3_GW_CHART_EQUIVARIANCE` | `ImplicitAtlas.Impl.Full.GW.ChartEquivariance.{actCoeff, regular_act, movingIdentification_smul, pulledForm_smul_of_moving, thickAut_act}`, `ChartEquivariance.act_continuous`, `ChartEquivariance.Basic.proved` | `src/ImplicitAtlas/Impl/Full/GW/ChartEquivariance/{Regular,Topology,Basic}.lean` | **COMPLETED (merged)** | Used in `actAnchor` and `SmoothAt e z → SmoothAt e_γ (T z)` |

---

## 5. Two-Way Reduction Blueprint

### 5.1 Reduction (i): `EquivariantLocalStage → LocalStage`
Project out the first conjunct (`hcompat`) of each `z ∈ U` witness, keeping `(k, coeffBasis, r, a, href, U, E', H', I', K', f, D₁)` unchanged.

### 5.2 Reduction (ii): `ChartExistence → EquivariantLocalStage → AtlasOrientGeomStatement` (Feeding Card C-a)
Fix `I : Finset Idx`, `α := FinFam data I`, `d := finrank ℝ (Coeff α)`, `m := (vdim + d).toNat`, `R := Vertical.locus J β α`.
1. **Witness chart equivariance (`SmoothAt e z → SmoothAt e_γ (T z)`) — proved inside Card C-b itself:**
   - For any `γ : ThickenedMap.Gamma α`, construct `T : ↥R ≃ₜ ↥R` with `(T y).val = γ • y.val` via `ChartEquivariance.Basic.proved` / `ChartEquivariance.act_continuous` and `ChartEquivariance.regular_act`.
   - Given `SmoothAt e z` (`src/ImplicitAtlas/Specs/Full/GW/SmoothOrientStages.lean:40-63`) with witness `(ℓ, P, Div, O, b, κ, U)`, form `e_γ := T.symm.toPartialHomeomorph.trans e` at `T z`.
   - **Keep the holomorphic curve family `(ℓ, P, Div, O, b)` and map family `U` completely unchanged.**
   - **Replace the witness representative `r` at each `v ∈ O` with `StableThickened.act γ r`** and **replace `κ` with `ρ_γ ∘ κ` (`fun v => ChartEquivariance.actCoeff γ (κ v)`)**. Since `actCoeff γ` is a real linear automorphism, `C¹`-regularity and derivative injectivity at `e_γ (T z) = e z` follow immediately.
2. **Chart transitions:** Apply merged `ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientTransition.Main.proved`.
3. **Sign function `σ(e, z)` with `Γ_I`-equivariance:**
   - Apply explicit premise `EquivariantLocalStage` to obtain `(k, coeffBasis, r, a, href, hloc)`, define `σ(e, z) : ℤˣ := (a z ⟨e, hz⟩).sign * sign(det L)`.
   - Same-point transition compatibility & local constancy follow from `GeometryAlign.Main.proved`, `Naturality.Main.proved`, `Constancy.Main.proved`, and `SmoothOrientSignRebase.Main.proved`.
   - `Γ_I`-equivariance `σ(e_γ, T z) = sign(det(actCoeff γ)) · σ(e, z)` follows from the additive clause `CompatibleAt D₂' (actAnchor D₁ γ) L'` via `GeometryAlign.Main.proved` + `Naturality.Main.proved` + `SmoothOrientSignRebase.Main.proved`.
4. **Gluing to a `Γ_I`-equivariant continuous orientation on `e '' Vertical.smoothPart`:**
   - Flip witness charts by `exists_det_equiv`, apply `OrientCriterion.Main.proved` to obtain `f_ℤ`, fix a generator `g₀` at `0 ∈ Coeff α`, and set `f x := g₀.symm.trans (f_ℤ x)`.
   - Use the degree formula for real linear automorphisms on local relative homology (`AN.SingHom.relMap` multiplies the local orientation generator by `sign(det)`) together with `σ(e_γ, T z) = sign(det(actCoeff γ)) · σ(e, z)` to obtain `AN.SingHom.relMap T hmapsY m.toNat (f x v) = f ⟨T x.val, hx'⟩ (AN.SingHom.relMap ρ hmapsE d v)`.

---

## 6. Four Hand-Calculated Verification Cases

In all four cases, `D₁` has `ModelAt` `a₁` with `a₁.sign = s₁ ∈ {+1, -1}`, `e` is a witness chart at `z`, `e_γ = T.symm.trans e` at `T z`, `L = Between e (r z) z L`, and `L' = Between e_γ (r (T z)) (T z) L'`.

- **Case (a) (`m = 1, d = 1`, both odd):** `actCoeff γ = -id_ℝ`, `T_γ(y) = -y`, `L = id`, `L' = -id_ℝ`, `det(rebaseCoeff 1 (-id_ℝ)) = -1` (no Koszul sign). `σ(e_γ, 0) = -s₁ = sign(det(actCoeff γ)) · σ(e, 0)`. **PASS.**
- **Case (b) (`det ρ(γ) = -1`, `m = 2, d = 2`):** `actCoeff γ = diag(-1, 1)`, `T_γ(y₁, y₂) = (-y₁, y₂)`, `L' = diag(-1, 1)`. `(actModelAt a₁).sign = -s₁`, `(a (-1, 0)).sign = +s₁`, `σ(e_γ, (-1, 0)) = -s₁`. **PASS.**
- **Case (c) (`γ(C) = C`, single component):** Both fixed-point (`T_γ = diag(-1, 1)` on `ℝ²`) and free-involution (`T_γ(w) = -w` on `ℂ \ {0}`) cases match `sign(det dT_γ⁻¹) = sign(det(actCoeff γ))` and rule out the inconsistent `det(actCoeff γ) = -1` countermodels. **PASS.**
- **Case (d) (`γ(C₁) = C₂`, swapped components, `m = 1, d = 1`):** `CompatibleAt D₂' (actAnchor D₁ γ) L'` forces `((a (-1)).change (-id_ℝ)).sign = -s₁`, uniquely pinning `(a (-1)).sign = +s₁` and ruling out the `-id` swapped-component countermodel of §1.2. **PASS.**

---

## Appendix A: Future `ANCHOR` Re-Split Pinning Notes (Excluded from C-b `targetCode`)

> **NOTE:** `RealExactAnchor` and `ChartPinnedReadout` are **NOT** part of `src/Targets/XT3_GW_ATLAS_ORIENT_GEOM.lean`, because `AlignStage` suffices for C-b's sign proof. They are recorded here solely as background design notes for any future work on `ANCHOR` / `EquivariantLocalStage`.

1. **`RealExactAnchor D`:** additive predicate outside `AnchorData` asserting injectivity of `(D.π, D.θ)`, exactness `ker(D.r_base + D.ψ) = range(D.π, D.θ)`, and surjectivity of `D.r_base + D.ψ` (invariant under `actAnchor`).
2. **`ChartPinnedReadout tf z D`:** additive predicate tying `D.π` to the coefficient readout differential `fderiv ℝ (fun v => φ (tf.κ_Q v)) (e z) (D.π w) = φ (D.N.coeff w.1.2)` of a `ThreeMarkChartFamily e x`. Under `StableThickened.act γ`, transporting `tf` to `tf_γ` replaces `κ_Q` by `(actCoeff γ) ∘ κ_Q` while keeping `(Q, O_Q, a_Q, U_Q)` fixed, so `actAnchor D γ` is automatically the geometric pinned anchor of `(e_γ, T z)`.
