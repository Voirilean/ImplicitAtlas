# Refutation of `XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_RINV` (`FloerPathKersSmoothRightInv`)

## Summary

- **Card**: `implicit-atlas:XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_RINV` (`C.13.5b.2.1 · 光滑端常映射对的一致 L² 粘合右逆`)
- **Specification**: `FloerPathKersSmoothRightInv` in `src/ImplicitAtlas/Specs/Full/EL/FloerGluingPathDeformKersSplit.lean` (lines 78–98)
- **Verdict**: **Unconditionally false** (`FloerPathKersSmoothRightInv → False`).
- **Root Cause**: Identical missing neck $W^{k,2}$-regularity hypothesis to the previously refuted `FloerGluingRightInv` (`XT3_FA2_HOFER_GLUE_LINEAR_SURJ_RINV`, later replaced by `FloerGluingRightInvReg` in `src/ImplicitAtlas/Specs/Full/EL/FloerGluingSurjRegSplit.lean`).
- **Lean 4 Counterexample**: `Counterexample.lean` (`CounterexampleKersRinv.refute_FloerPathKersSmoothRightInv : FloerPathKersSmoothRightInv → False`, zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]`; verified via `vl.sh check --kind LEAN --path scratch/Counterexample.lean`, job `43e0bf00-9b33-4810-ad4f-716165782d1b`, state `PASSED`, sha256 `96200ae3252276f2b9daf153ae5bfb0f6697aeb56318f8b09bee7121304b7e01`).

---

## Exact Root Cause

In `src/ImplicitAtlas/Specs/Full/EL/FloerGluingPathDeformKersSplit.lean` (lines 78–98), `FloerPathKersSmoothRightInv` asserts that for every smooth end-constant matching pair `(m₁, m₂)` (with $k \ge 6$ by `FloerCylinderPath.admissible`), every tube `A : FloerTube q`, and every pair of compact stabilizations `(C₁, C₂)`, there exist $C > 0$ and $L_0 \in \mathbb{R}$ such that for all $L \ge L_0$, every pregluing diagram `d` with `d.L2Sub = ⊤`, and every glued stabilization `(L₃, e)`:
```lean
∀ (y : d.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
  d.glued.tgt.rel y η →
  (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
  ∃ w : Aux (C₁.n + C₂.n) × d.glued.W,
    stabilizedValue d.glued.op L₃ w = y ∧
    gluedL2NormSq d hL2 (stdAuxInnerProduct (C₁.n + C₂.n)) w ≤
      C * (gluingNeckFormNorm d A η) ^ 2
```

However:

1. **Target space regularity is $W^{k-1,2,\delta}$**: `d.glued.Y` is a class realization of `d.glued.tgt.choice.targetCarrier`, which only requires local and cylindrical-end weak derivatives up to order $k - 1$ (for $k = 6$, this is $W^{5,2}$).
2. **`gluingNeckFormNorm` evaluates the $W^{k,2}$ norm**: `gluingNeckFormNorm d A η` is defined as `chartSobolevNormVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η)` (order $k$, not $k - 1$ or $0$).
3. **`chartSobolevNorm` returns `0` when $f \notin W^{k,2}$**: In `WeakDerivatives.lean` (lines 128–138), when `¬ IsChartSobolev gluingNeckBox k 2 f`, the infimum over weak jets is `⊤ : ℝ≥0∞`, so `chartSobolevENorm = ⊤` and `chartSobolevNorm = ENNReal.toReal ⊤ = 0`.
4. **Missing regularity hypothesis**: Unlike `FloerGluingRightInvReg`, `FloerPathKersSmoothRightInv` does **not** assume `IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η)`.

Restricting to `IsSmoothEndConstantMap` and `stdAuxInnerProduct` does **not** avoid this obstruction, because the regularity gap is on the right-hand side `η ∈ d.glued.tgt.choice.targetCarrier` (independent of how smooth the base cylinder maps `u₁, u₂` are).

---

## Explicit Mathematical Counterexample (Formalized in `Counterexample.lean`)

1. **Target manifold**: Flat 2-torus $T^2 = (\mathbb{R}/\mathbb{Z})^2$ with standard constant symplectic form $\omega = dx \wedge dy$ and standard constant compatible almost complex structure $J_0(v_1, v_2) = (-v_2, v_1)$.
2. **Nondegenerate periodic orbit**: Take $H : T^2 \to \mathbb{R}$ given locally near $(0, 0)$ by $H(x, y) = \frac{\pi}{4}\rho(x)\rho(y)(x^2 + y^2)$ (where $\rho$ is a smooth cutoff equal to $1$ on $[-1/6, 1/6]$ and $0$ outside $[-1/5, 1/5]$). Its Hamiltonian flow near $(0, 0)$ is rigid rotation by angle $\frac{\pi}{2} t$; hence the constant loop $p_0(t) \equiv (0, 0)$ is a nondegenerate $1$-periodic orbit (return map derivative $(w_1, w_2) \mapsto (w_2, -w_1)$ has no eigenvalue $1$).
3. **Smooth end-constant matching pair**: Constant path `constPath` ($H_s \equiv H$, $J_s \equiv J_0$), constant cylinder map `constCylMap` ($u(t, s) \equiv (0, 0)$), Sobolev order $k = 6$, and admissible exponential weight $\delta \in (0, 1)$ produced by `FloerEndMap.floerEndAnalysis`. Using `Preglue.exists_modelledDatum`, `Preglue.proved`, and `Linear.Stab.proved`, we obtain a modelled datum `m`, a compact stabilization `C`, and for sufficiently large $L$, a pregluing diagram `d` (with `d.L2Sub = ⊤`) and a glued stabilization `(L₃, e)`. Because `u₁ = u₂ ≡ (0, 0)`, the preglued map is also identically $(0, 0)$ everywhere.
4. **Test $(0, 1)$-form $\eta \in W^{5,2} \setminus W^{6,2}$**: Define
   $$g(s) := \mathbf{1}_{s \ge 0} \cdot \beta(s) \cdot s^5,$$
   where $\beta \in C_c^\infty(\mathbb{R})$ satisfies $\beta \equiv 1$ on $[-1/2, 1/2]$ and $\beta \equiv 0$ for $|s| \ge 1$. Set
   $$\eta(t, s)(v_0, v_1) := g(s) \cdot (v_1, -v_0).$$
   - $\eta$ is $(J_0, j)$-antilinear, $1$-periodic in $t$, and vanishes identically for $|s| > 1$ (in particular for $|s| > 2$).
   - Since $g \in C^4(\mathbb{R})$ with piecewise-smooth bounded $5$-th weak derivative $g^{(5)}(s) = \mathbf{1}_{s \ge 0} (\beta(s) s^5)^{(5)}$, $\eta$ lies in `d.glued.tgt.choice.targetCarrier` ($W^{5,2,\delta}$) and represents an element `y : d.glued.Y`.
   - Since $g(s) = s^5 > 0$ on $(1/4, 1/2)$, $\eta$ does not vanish a.e., so by `targetModel_rel_ae_eq`, `y ≠ 0`.
   - On the other hand, $g^{(5)}$ has a jump discontinuity of height $120$ at $s = 0$, so by testing against $\varphi_N(t, s) = \chi(t) \rho(Ns)$ as $N \to \infty$, $(t, s) \mapsto g(s)$ is **not** in $W^{6,2}(\text{gluingNeckBox})$. Hence `chartSobolevNorm gluingNeckBox 6 2 (fun y => g (y 1)) = ENNReal.toReal ⊤ = 0`, and therefore `gluingNeckFormNorm d torusTube etaBad = 0`.
5. **Contradiction**: Applying `FloerPathKersSmoothRightInv` to `(y, etaBad)` yields `w : Aux (C.n + C.n) × d.glued.W` with
   $$\text{stabilizedValue}\;d.\text{glued.op}\;L_3\;w = y \qquad\text{and}\qquad \text{gluedL2NormSq}\;d\;hL_2\;(\text{stdAuxInnerProduct}\;\_)\;w \le C \cdot 0^2 = 0.$$
   By positive definiteness of `stdAuxInnerProduct` and `d.inner`, this forces $w = 0$, hence $y = 0$, contradicting $y \neq 0$.

---

## Suggested Spec Fix

In `src/ImplicitAtlas/Specs/Full/EL/FloerGluingPathDeformKersSplit.lean`:

- **Option A (minimal, mirrors `FloerGluingRightInvReg`)**: Add the regularity assumption
  ```lean
  IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) →
  ```
  to `FloerPathKersSmoothRightInv` (between `(∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →` and `∃ w, ...`). Note that the curried downstream statements `FloerPathKersSmoothStabHom` and `FloerPathKersFixedWeightLocal` only apply this right inverse to smooth / $W^{k,2}$ neck-supported error forms arising from cutoff commutators, so they should remain compatible with this hypothesis (check exact usage in `KERS_STAB` and `KERS_LOCAL`).
- **Option B (stronger analytic norm matching target space)**: Replace `gluingNeckFormNorm d A η` with the $W^{k-1,2}$ (or $L^2$) neck norm `chartSobolevNormVec gluingNeckBox 0 2 (gluingNeckTubeExpr d A η)` (or order `k - 1`), which is genuinely finite on every `η ∈ d.glued.tgt.choice.targetCarrier` and matches [FH93, Prop. 9] / Pardon §C.7 directly (where the elliptic right inverse maps $L^2 \to W^{1,2} \hookrightarrow L^2$, or $W^{k-1,2} \to W^{k,2}$).
