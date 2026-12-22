import Mathlib
import ImplicitAtlas.Specs.SectionRegular

/-!
# Finite regular covers of a compact zero set (Pardon, Definition 5.3.1 and 3.1.1 (x))

Let `s` be a smooth section of a smooth vector bundle `E → B` over a boundaryless manifold `B`
modelled on `ℝⁿ`, whose zero set is compact.  We construct a finite family of obstruction spaces
and a thickening `D` (Definition 5.3.1) which is a *regular cover* of `s` (Definition 3.1.1 (x)):
every zero `x` of `s` lies, at the zero obstruction parameter, in the regular locus of the
thickened equation for some single index.

Construction (Pardon §5.3, proof of Proposition 5.3.2 / Lemma 5.3.3): choose finitely many
trivializations `e_y` of `E` whose base sets cover the zero set, take as obstruction spaces the
model fibres `ℝʳ` of these trivializations and as local bundle maps the inverse frames
`L_y v = e_y⁻¹(y, v)`, which are smooth over the base set (`contMDiffOn_trivFrame`).
Near a zero `x` lying in the base set of `e_y`, the thickened equation for the single index `y`,
read in the chart of `B` at `x` and the trivialization of `E` at `x`, is
`(u, w) ↦ s̃(u) + g(u) w`, where `g(u)` is the coordinate change from `e_y` to the trivialization
at `x`, a linear isomorphism depending smoothly on `u`.  Its joint derivative at `(0, 0)` is
`Ds̃(0) ∘ fst + g(0) ∘ snd`, which is onto because `g(0)` is an isomorphism
(`surjective_thickVertical_single`).  Only the continuity of `g` is needed for the derivative
computation (`hasFDerivAt_apply_snd`): the variation of `g` in the base direction is killed by
`w = 0`.

This is the first half of `SectionTheorem`; the atlas structure on the thickenings is built
elsewhere.
-/

open Bundle Filter Set
open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.PhaseOne

section Auxiliary

variable {V W W' Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- If `g` is continuous at `a₀`, then `(v, w) ↦ g v (Λ w)` is differentiable at `(a₀, 0)` with
derivative `(v, w) ↦ g a₀ (Λ w)`: the variation of `g` in the `v`-direction contributes
`‖g v - g a₀‖ ‖Λ w‖`, which is `o(‖(v, w) - (a₀, 0)‖)` since `‖w‖ ≤ ‖(v, w) - (a₀, 0)‖`. -/
theorem hasFDerivAt_apply_snd {g : V → (W →L[ℝ] Z)} {a₀ : V} (Λ : W' →L[ℝ] W)
    (hg : ContinuousAt g a₀) :
    HasFDerivAt (fun u : V × W' => g u.1 (Λ u.2))
      (((g a₀).comp Λ).comp (ContinuousLinearMap.snd ℝ V W')) (a₀, 0) := by
  rw [hasFDerivAt_iff_tendsto]
  show Tendsto (fun u : V × W' => ‖u - (a₀, 0)‖⁻¹ *
      ‖g u.1 (Λ u.2) - g a₀ (Λ 0) - g a₀ (Λ (u.2 - 0))‖) (nhds (a₀, 0)) (nhds 0)
  have hsub : ∀ u : V × W', ‖u - (a₀, 0)‖⁻¹ *
      ‖g u.1 (Λ u.2) - g a₀ (Λ 0) - g a₀ (Λ (u.2 - 0))‖ ≤ ‖Λ‖ * ‖g u.1 - g a₀‖ := by
    intro u
    have h1 : g u.1 (Λ u.2) - g a₀ (Λ 0) - g a₀ (Λ (u.2 - 0)) = (g u.1 - g a₀) (Λ u.2) := by
      simp [ContinuousLinearMap.sub_apply]
    rw [h1]
    have h2 : ‖u.2‖ ≤ ‖u - (a₀, 0)‖ := by
      have := norm_snd_le (u - (a₀, 0))
      simpa using this
    by_cases hu : u = (a₀, 0)
    · subst hu
      simp
    · have hnz : ‖u - (a₀, 0)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu)
      calc ‖u - (a₀, 0)‖⁻¹ * ‖(g u.1 - g a₀) (Λ u.2)‖
          ≤ ‖u - (a₀, 0)‖⁻¹ * (‖g u.1 - g a₀‖ * (‖Λ‖ * ‖u.2‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ‖(g u.1 - g a₀) (Λ u.2)‖ ≤ ‖g u.1 - g a₀‖ * ‖Λ u.2‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖g u.1 - g a₀‖ * (‖Λ‖ * ‖u.2‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
        _ ≤ ‖u - (a₀, 0)‖⁻¹ * (‖g u.1 - g a₀‖ * (‖Λ‖ * ‖u - (a₀, 0)‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)) (by positivity)
        _ = ‖Λ‖ * ‖g u.1 - g a₀‖ := by
            rw [← mul_assoc (‖g u.1 - g a₀‖) ‖Λ‖ (‖u - (a₀, 0)‖), mul_left_comm,
              inv_mul_cancel₀ hnz, mul_one, mul_comm]
  have hA : ContinuousAt (fun u : V × W' => g u.1) (a₀, 0) := hg.comp continuousAt_fst
  have hB : ContinuousAt (fun _ : V × W' => g a₀) (a₀, 0) := continuousAt_const
  have hgt : Tendsto (fun u : V × W' => ‖g u.1 - g a₀‖) (nhds (a₀, 0)) (nhds 0) := by
    have h : Tendsto (fun u : V × W' => ‖g u.1 - g a₀‖) (nhds (a₀, 0))
        (nhds (‖g a₀ - g a₀‖)) := (hA.sub hB).norm
    rw [sub_self, norm_zero] at h
    exact h
  have hgt2 : Tendsto (fun u : V × W' => ‖Λ‖ * ‖g u.1 - g a₀‖) (nhds (a₀, 0)) (nhds 0) := by
    have := hgt.const_mul ‖Λ‖
    rwa [mul_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgt2
    (Eventually.of_forall fun u => by positivity) (Eventually.of_forall fun u => hsub u)

/-- Splitting off the second variable and adding a first-variable term preserves surjectivity of
the second piece. -/
theorem surjective_comp_add_snd (P : V →L[ℝ] Z) {Q : W →L[ℝ] Z} (hQ : Function.Surjective Q) :
    Function.Surjective (P.comp (ContinuousLinearMap.fst ℝ V W) +
      Q.comp (ContinuousLinearMap.snd ℝ V W)) := by
  intro z
  obtain ⟨w, hw⟩ := hQ z
  refine ⟨(0, w), ?_⟩
  show P 0 + Q w = z
  rw [map_zero, zero_add]
  exact hw

end Auxiliary

section Main

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

variable {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- The thickened equation for a single index `a`: `s x + L a x (e a)`. -/
theorem thickEq_singleton (a : ι) (x : B) (w : Obs k {a}) :
    thickEq s D {a} x w = s x + D.L a x (w ⟨a, Finset.mem_singleton_self a⟩) := by
  unfold thickEq
  rw [Finset.sum_eq_single_of_mem
    (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι)) (Finset.mem_univ _)]
  intro b _ hb
  exact absurd (Subtype.ext (Finset.mem_singleton.mp b.property)) hb

omit [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] in
/-- The inverse frame of a trivialization, as a bundle map `B × ℝʳ → E`, is smooth over the
base set of the trivialization. -/
theorem contMDiffOn_trivFrame (b : B) :
    ContMDiffOn (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
      (fun p : B × VFC.Rn r =>
        TotalSpace.mk' (VFC.Rn r) p.1 ((trivializationAt (VFC.Rn r) E b).symmL ℝ p.1 p.2))
      {p | p.1 ∈ (trivializationAt (VFC.Rn r) E b).baseSet} := by
  intro p hp
  have h1 : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r))
      (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
      (fun q : B × VFC.Rn r =>
        TotalSpace.mk' (VFC.Rn r) q.1 ((trivializationAt (VFC.Rn r) E b).symmL ℝ q.1 q.2)) p := by
    refine ((trivializationAt (VFC.Rn r) E b).contMDiffAt_iff
      (f := fun q : B × VFC.Rn r =>
        TotalSpace.mk' (VFC.Rn r) q.1 ((trivializationAt (VFC.Rn r) E b).symmL ℝ q.1 q.2))
      (x₀ := p) (by rw [(trivializationAt (VFC.Rn r) E b).source_eq]; exact hp)).2
      ⟨contMDiffAt_fst, ?_⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards
      [((trivializationAt (VFC.Rn r) E b).open_baseSet.preimage continuous_fst).mem_nhds hp]
    with q hq
    exact congrArg Prod.snd ((trivializationAt (VFC.Rn r) E b).apply_mk_symm hq q.2)
  exact h1.contMDiffWithinAt

/-- If `φ` is differentiable at `u₀` and `g` is continuous at `u₀`, then
`u ↦ φ u.1 + g u.1 (u.2 a)` is differentiable at `(u₀, 0)` with derivative
`Dφ(u₀) ∘ fst + (g u₀ ∘ proj a) ∘ snd`. -/
theorem hasFDerivAt_thickShape {ι : Type} (a : ι) {φ : VFC.Rn n → VFC.Rn r}
    {g : VFC.Rn n → (VFC.Rn r →L[ℝ] VFC.Rn r)} (u₀ : VFC.Rn n)
    (hφ : DifferentiableAt ℝ φ u₀) (hg : ContinuousAt g u₀) :
    HasFDerivAt (fun u : VFC.Rn n × Obs (fun _ : ι => r) {a} =>
        φ u.1 + g u.1 (u.2 ⟨a, Finset.mem_singleton_self a⟩))
      (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ) (fderiv ℝ φ u₀)
          (ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a})) +
        ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
          (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ) (g u₀)
            (ContinuousLinearMap.proj (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι))))
          (ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a})))
      (u₀, 0) := by
  have h1 : HasFDerivAt (fun u : VFC.Rn n × Obs (fun _ : ι => r) {a} => φ u.1)
      (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ) (fderiv ℝ φ u₀)
        (ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a}))) (u₀, 0) :=
    (HasFDerivAt.comp (f := Prod.fst) (u₀, 0) hφ.hasFDerivAt
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a}))))
  exact h1.add (hasFDerivAt_apply_snd
    (Λ := (ContinuousLinearMap.proj (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι)) :
      Obs (fun _ : ι => r) {a} →L[ℝ] VFC.Rn r)) hg)

/-- **Regularity at a zero.**  Let `e` be a trivialization in the atlas whose base set contains
`x`, and let the single-index thickening have `L a = symmL` of `e`.  Then the joint derivative of
the thickened equation at `(x, 0)` is onto: in the chart of `B` at `x` and the trivialization at
`x`, the equation is `s̃(u) + g(u) e` with `g(u)` the coordinate change from `e` to the
trivialization at `x`, and `g` at the base point is an isomorphism.  No vanishing of `s` at `x`
is needed. -/
theorem surjective_thickVertical_single (D : Thickening n r E (fun _ : ι => r)) (a : ι)
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (x : B)
    (hxe : x ∈ e.baseSet) (hL : ∀ y' z, D.L a y' z = e.symmL ℝ y' z) :
    Function.Surjective (thickVertical s D {a} (x, 0)) := by
  have hfix : (chartAt (VFC.Rn n) x).symm ((chartAt (VFC.Rn n) x) x) = x :=
    (chartAt (VFC.Rn n) x).left_inv (mem_chart_source (VFC.Rn n) x)
  -- the chart inverse is smooth near the chart point
  have hsymm : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞
      (fun u : VFC.Rn n => (chartAt (VFC.Rn n) x).symm u) (chartAt (VFC.Rn n) x x) :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n)).contMDiffAt
      ((chartAt (VFC.Rn n) x).open_target.mem_nhds (mem_chart_target (VFC.Rn n) x))
  -- the section read in the trivialization at `x` is smooth
  have hsec : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r) ∞
      (fun u => (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r) u (s u))).2) x :=
    (Bundle.contMDiffAt_section (s := fun u => s u) x).1 (s.contMDiff_toFun x)
  have hsec' : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r) ∞
      (fun u => (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r) u (s u))).2)
      ((chartAt (VFC.Rn n) x).symm ((chartAt (VFC.Rn n) x) x)) := by
    rw [hfix]
    exact hsec
  have hφ : DifferentiableAt ℝ (fun u => (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r)
      ((chartAt (VFC.Rn n) x).symm u) (s ((chartAt (VFC.Rn n) x).symm u)))).2)
      (chartAt (VFC.Rn n) x x) := by
    have h := ContMDiffAt.comp (x := chartAt (VFC.Rn n) x x)
      (f := fun u : VFC.Rn n => (chartAt (VFC.Rn n) x).symm u) hsec' hsymm
    rw [contMDiffAt_iff_contDiffAt] at h
    exact h.differentiableAt (by exact_mod_cast le_top)
  -- the coordinate change from `e` to the trivialization at `x`, read in the chart, is continuous
  have hopen : IsOpen ((chartAt (VFC.Rn n) x).target ∩ (chartAt (VFC.Rn n) x).symm ⁻¹'
      (e.baseSet ∩ (trivializationAt (VFC.Rn r) E x).baseSet)) :=
    (chartAt (VFC.Rn n) x).continuousOn_symm.isOpen_inter_preimage
      (chartAt (VFC.Rn n) x).open_target
      (e.open_baseSet.inter (trivializationAt (VFC.Rn r) E x).open_baseSet)
  have hmem : (chartAt (VFC.Rn n) x).target ∩ (chartAt (VFC.Rn n) x).symm ⁻¹'
      (e.baseSet ∩ (trivializationAt (VFC.Rn r) E x).baseSet) ∈ nhds (chartAt (VFC.Rn n) x x) := by
    refine hopen.mem_nhds ⟨mem_chart_target (VFC.Rn n) x, ?_⟩
    show (chartAt (VFC.Rn n) x).symm ((chartAt (VFC.Rn n) x) x) ∈
      e.baseSet ∩ (trivializationAt (VFC.Rn r) E x).baseSet
    rw [hfix]
    exact ⟨hxe, FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x⟩
  have hf1 : ContMDiffOn 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞
      (fun u : VFC.Rn n => (chartAt (VFC.Rn n) x).symm u) ((chartAt (VFC.Rn n) x).target) :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n))
  have hg : ContinuousAt (fun u => (↑(Trivialization.coordChangeL ℝ e
        (trivializationAt (VFC.Rn r) E x) ((chartAt (VFC.Rn n) x).symm u)) :
        VFC.Rn r →L[ℝ] VFC.Rn r)) (chartAt (VFC.Rn n) x x) := by
    have hg1 : ContMDiffOn 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r →L[ℝ] VFC.Rn r) ∞
        (fun b : B => (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x) b) :
          VFC.Rn r →L[ℝ] VFC.Rn r)) (e.baseSet ∩ (trivializationAt (VFC.Rn r) E x).baseSet) :=
      contMDiffOn_coordChangeL e (trivializationAt (VFC.Rn r) E x)
    have hcomp := ContMDiffOn.comp hg1 (hf1.mono inter_subset_left) inter_subset_right
    exact (hcomp.contMDiffAt hmem).continuousAt
  -- the derivative of the thickened equation
  have hderiv : HasFDerivAt (fun u : VFC.Rn n × Obs (fun _ : ι => r) {a} =>
      (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r) ((chartAt (VFC.Rn n) x).symm u.1)
        (thickEq s D {a} ((chartAt (VFC.Rn n) x).symm u.1) u.2))).2)
      (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
        (fderiv ℝ (fun u => (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r)
          ((chartAt (VFC.Rn n) x).symm u) (s ((chartAt (VFC.Rn n) x).symm u)))).2)
        (chartAt (VFC.Rn n) x x))
        (ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a})) +
        ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
          (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
            (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x) x) :
              VFC.Rn r →L[ℝ] VFC.Rn r)
            (ContinuousLinearMap.proj (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι))))
          (ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a})))
      (chartAt (VFC.Rn n) x x, 0) := by
    have h' := hasFDerivAt_thickShape (ι := ι) a (u₀ := chartAt (VFC.Rn n) x x)
      (φ := fun u => (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x).symm u) (s ((chartAt (VFC.Rn n) x).symm u)))).2)
      (g := fun u => (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x)
        ((chartAt (VFC.Rn n) x).symm u)) : VFC.Rn r →L[ℝ] VFC.Rn r))
      hφ hg
    simp only [hfix] at h'
    refine h'.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun u : VFC.Rn n => (chartAt (VFC.Rn n) x).symm u)
        (chartAt (VFC.Rn n) x x) :=
      hf1.continuousOn.continuousAt
        ((chartAt (VFC.Rn n) x).open_target.mem_nhds (mem_chart_target (VFC.Rn n) x))
    have hyof : ContinuousAt (fun u : VFC.Rn n × Obs (fun _ : ι => r) {a} =>
        (chartAt (VFC.Rn n) x).symm u.1) (chartAt (VFC.Rn n) x x, 0) :=
      hc.comp (f := Prod.fst) continuousAt_fst
    have hΩ : (fun u : VFC.Rn n × Obs (fun _ : ι => r) {a} => (chartAt (VFC.Rn n) x).symm u.1) ⁻¹'
        (e.baseSet ∩ (trivializationAt (VFC.Rn r) E x).baseSet) ∈
        nhds (chartAt (VFC.Rn n) x x, 0) := by
      refine hyof.preimage_mem_nhds
        ((e.open_baseSet.inter (trivializationAt (VFC.Rn r) E x).open_baseSet).mem_nhds ?_)
      show (chartAt (VFC.Rn n) x).symm ((chartAt (VFC.Rn n) x) x) ∈
        e.baseSet ∩ (trivializationAt (VFC.Rn r) E x).baseSet
      rw [hfix]
      exact ⟨hxe, FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x⟩
    filter_upwards [hΩ] with u hu
    have hy : (chartAt (VFC.Rn n) x).symm u.1 ∈ (trivializationAt (VFC.Rn r) E x).baseSet := hu.2
    show (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r) ((chartAt (VFC.Rn n) x).symm u.1)
        (thickEq s D {a} ((chartAt (VFC.Rn n) x).symm u.1) u.2))).2 =
      (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r) ((chartAt (VFC.Rn n) x).symm u.1)
        (s ((chartAt (VFC.Rn n) x).symm u.1)))).2 +
      (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x)
          ((chartAt (VFC.Rn n) x).symm u.1)) : VFC.Rn r →L[ℝ] VFC.Rn r)
        (u.2 ⟨a, Finset.mem_singleton_self a⟩)
    rw [thickEq_singleton, hL]
    have hlm : ∀ z, (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x).symm u.1) z)).2 =
        (trivializationAt (VFC.Rn r) E x).linearMapAt ℝ ((chartAt (VFC.Rn n) x).symm u.1) z := by
      intro z
      rw [Trivialization.linearMapAt_apply, if_pos hy]
    rw [ContinuousLinearEquiv.coe_coe,
      Trivialization.coordChangeL_apply e (trivializationAt (VFC.Rn r) E x) hu,
      ← Trivialization.symmL_apply ℝ]
    simp only [hlm, map_add]
  -- surjectivity of the derivative
  have hT : thickVertical s D {a} (x, 0) =
      ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
        (fderiv ℝ (fun u => (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r)
          ((chartAt (VFC.Rn n) x).symm u) (s ((chartAt (VFC.Rn n) x).symm u)))).2)
        (chartAt (VFC.Rn n) x x))
        (ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a})) +
        ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
          (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
            (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x) x) :
              VFC.Rn r →L[ℝ] VFC.Rn r)
            (ContinuousLinearMap.proj (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι))))
          (ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs (fun _ : ι => r) {a})) :=
    HasFDerivAt.fderiv hderiv
  rw [hT]
  have hQ : Function.Surjective ((ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
      (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x) x) :
        VFC.Rn r →L[ℝ] VFC.Rn r)
      (ContinuousLinearMap.proj (⟨a, Finset.mem_singleton_self a⟩ : ↥({a} : Finset ι))) :
        Obs (fun _ : ι => r) {a} →L[ℝ] VFC.Rn r)) := by
    intro z
    refine ⟨fun _ => (Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x) x).symm z, ?_⟩
    show (↑(Trivialization.coordChangeL ℝ e (trivializationAt (VFC.Rn r) E x) x) :
        VFC.Rn r →L[ℝ] VFC.Rn r) ((fun (_ : ↥({a} : Finset ι)) => (Trivialization.coordChangeL ℝ e
          (trivializationAt (VFC.Rn r) E x) x).symm z) ⟨a, Finset.mem_singleton_self a⟩) = z
    rw [ContinuousLinearEquiv.coe_coe]
    exact ContinuousLinearEquiv.apply_symm_apply _ z
  exact surjective_comp_add_snd _ hQ

variable [T2Space B]

omit [T2Space B] in
/-- **Pardon, Definition 5.3.1 and 3.1.1 (x).**  A smooth section with compact zero set over a
boundaryless manifold has a thickening by finitely many obstruction spaces which is a regular
cover: every zero is, at the zero obstruction parameter, a regular point of the thickened
equation for some finite index set. -/
theorem finiteRegularCover (hc : IsCompact (VFC.zeros s)) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (D : Thickening n r E k), regularCover s D := by
  classical
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun y : B => (trivializationAt (VFC.Rn r) E y).baseSet)
    (fun y => (trivializationAt (VFC.Rn r) E y).open_baseSet)
    (fun x _ => mem_iUnion.mpr ⟨x, FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x⟩)
  refine ⟨t.card, fun _ => r, ⟨fun a => (trivializationAt (VFC.Rn r) E (t.equivFin.symm a : B)).baseSet,
    fun a => (trivializationAt (VFC.Rn r) E (t.equivFin.symm a : B)).open_baseSet,
    fun a y => ↑((trivializationAt (VFC.Rn r) E (t.equivFin.symm a : B)).symmL ℝ y), ?_⟩, ?_⟩
  · intro a
    exact (contMDiffOn_trivFrame (t.equivFin.symm a : B)).congr fun p _ => rfl
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    have hca : (t.equivFin.symm (t.equivFin ⟨y, hy⟩) : B) = y := by
      rw [Equiv.symm_apply_apply]
    refine ⟨{t.equivFin ⟨y, hy⟩}, ?_, ?_⟩
    · rw [mem_thickSpace_zero _ _ _ x hx]
      intro b hb
      rw [Finset.mem_singleton.mp hb]
      show x ∈ (trivializationAt (VFC.Rn r) E (t.equivFin.symm (t.equivFin ⟨y, hy⟩) : B)).baseSet
      rw [hca]
      exact hxy
    · rw [mem_thickRegular]
      refine surjective_thickVertical_single _ _ (t.equivFin ⟨y, hy⟩)
        (trivializationAt (VFC.Rn r) E y) x hxy ?_
      intro y' z
      show (((trivializationAt (VFC.Rn r) E (t.equivFin.symm (t.equivFin ⟨y, hy⟩) : B)).symmL ℝ y') z) = _
      rw [hca]

end Main

end ImplicitAtlas.PhaseOne

end
