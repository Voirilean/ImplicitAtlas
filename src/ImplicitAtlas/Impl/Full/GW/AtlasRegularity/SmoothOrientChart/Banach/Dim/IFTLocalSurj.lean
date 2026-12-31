import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Local Surjective Banach Implicit Function Theorem

Given a `C¹` submersion `F : E → H` between Banach spaces with `F 0 = 0` and
finite-dimensional kernel of dimension `k`, constructs a continuous injective
parametrization `γ : O → E` of `{w ∈ B | F w = 0}` near `0` that is also
locally surjective onto `{w ∈ B | F w = 0}` near `0`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim

abbrev Par (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Banach implicit function theorem producing a local continuous injective parametrization `γ`
of `{w ∈ B | F w = 0}` near `0` that is also locally surjective onto `{w ∈ B | F w = 0}`. -/
theorem banach_ift_local_surj
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {B : Set E} (hB_open : IsOpen B) (h0B : (0 : E) ∈ B)
    {F : E → H} (hF0 : F 0 = 0) (hF_cd : ContDiffOn ℝ 1 F B)
    (hsurj : Function.Surjective (fderiv ℝ F 0))
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ F 0))) :
    let k := Module.finrank ℝ (LinearMap.ker (fderiv ℝ F 0))
    ∃ (O : Set (Par k)) (γ : Par k → E),
      IsOpen O ∧ (0 : Par k) ∈ O ∧ γ 0 = 0 ∧
      (∀ v ∈ O, γ v ∈ B ∧ F (γ v) = 0) ∧
      ContinuousOn γ O ∧ Set.InjOn γ O ∧
      ∀ U_O : Set (Par k), IsOpen U_O → (0 : Par k) ∈ U_O → U_O ⊆ O →
        ∃ V : Set E, IsOpen V ∧ (0 : E) ∈ V ∧
          ∀ w ∈ V, w ∈ B → F w = 0 → ∃ v ∈ U_O, γ v = w := by
  classical
  intro k
  let L : E →L[ℝ] H := fderiv ℝ F 0
  let K : Subspace ℝ E := LinearMap.ker L
  haveI : FiniteDimensional ℝ K := hfin
  let b : Basis (Fin k) ℝ K := Module.finBasisOfFinrankEq ℝ K rfl
  have hext : ∀ j : Fin k, ∃ g : E →L[ℝ] ℝ, ∀ x : K, g x = b.coord j x := by
    intro j
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq K (b.coord j).toContinuousLinearMap
    exact ⟨g, hg⟩
  choose lam hlam using hext
  let p : E →L[ℝ] Par k :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi lam)
  have hp_ker : ∀ x : K, ∀ j : Fin k, (p x) j = b.coord j x := by
    intro x j
    change ((EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => lam i x)) j = b.coord j x
    simp [hlam]
  let Φ : E → Par k × H := fun w => (p w, F w)
  let DΦ : E →L[ℝ] Par k × H := p.prod L
  have hDΦ_ker : LinearMap.ker DΦ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hpw : p w = 0 := congrArg Prod.fst hw
    have hLw : L w = 0 := congrArg Prod.snd hw
    let wk : K := ⟨w, hLw⟩
    have hwk : wk = 0 := by
      apply b.ext_elem
      intro j
      have hj : p w j = 0 := congrArg (fun v : Par k => v j) hpw
      have hcoord : (b.repr wk) j = p w j := by
        rw [← Basis.coord_apply, ← hp_ker wk j]
      simp [hcoord, hj]
    exact congrArg Subtype.val hwk
  have hDΦ_range : LinearMap.range DΦ = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨v, h⟩
    obtain ⟨w₀, hw₀⟩ := hsurj h
    let kvec : K := ∑ j : Fin k, ((v - p w₀) j) • b j
    refine ⟨w₀ + kvec.val, ?_⟩
    apply Prod.ext
    · change p (w₀ + kvec.val) = v
      ext j
      rw [map_add, PiLp.add_apply, hp_ker kvec j]
      simp only [kvec, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, PiLp.sub_apply]
      ring
    · change L (w₀ + kvec.val) = h
      rw [map_add, hw₀, kvec.property, add_zero]
  let eL : E ≃L[ℝ] Par k × H := ContinuousLinearEquiv.ofBijective DΦ hDΦ_ker hDΦ_range
  have hF_at : ContDiffAt ℝ 1 F 0 := hF_cd.contDiffAt (hB_open.mem_nhds h0B)
  have hF_strict : HasStrictFDerivAt F L 0 := hF_at.hasStrictFDerivAt le_rfl
  have hΦ_strict : HasStrictFDerivAt Φ (eL : E →L[ℝ] Par k × H) 0 :=
    p.hasStrictFDerivAt.prod hF_strict
  let φ := hΦ_strict.toPartialHomeomorph Φ
  have h0_src : (0 : E) ∈ φ.source := hΦ_strict.mem_toPartialHomeomorph_source
  have hΦ0 : Φ 0 = (0, 0) := by
    change (p 0, F 0) = (0, 0)
    simp [hF0]
  have hφ0 : φ 0 = (0, 0) := hΦ0
  have h0_tgt : ((0 : Par k), (0 : H)) ∈ φ.target := by
    rw [← hφ0]
    exact φ.map_source h0_src
  let W : Set (Par k × H) := φ.target ∩ φ.symm ⁻¹' B
  have hW_open : IsOpen W := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hB_open
  have h0_W : ((0 : Par k), (0 : H)) ∈ W := by
    refine ⟨h0_tgt, ?_⟩
    show φ.symm (0, 0) ∈ B
    rw [← hφ0, φ.left_inv h0_src]
    exact h0B
  let ι : Par k →L[ℝ] Par k × H := ContinuousLinearMap.inl ℝ (Par k) H
  let O : Set (Par k) := ι ⁻¹' W
  let γ : Par k → E := fun v => φ.symm (v, 0)
  have hO_open : IsOpen O := hW_open.preimage ι.continuous
  have h0_O : (0 : Par k) ∈ O := h0_W
  have hγ0 : γ 0 = 0 := by
    show φ.symm (0, 0) = 0
    rw [← hφ0, φ.left_inv h0_src]
  have hΦ_γ : ∀ v ∈ O, Φ (γ v) = (v, 0) := by
    intro v hv
    have h := φ.right_inv hv.1
    simpa [φ, γ] using h
  have hγ_mem_F : ∀ v ∈ O, γ v ∈ B ∧ F (γ v) = 0 := fun v hv =>
    ⟨hv.2, congrArg Prod.snd (hΦ_γ v hv)⟩
  have hγ_cont : ContinuousOn γ O :=
    φ.continuousOn_symm.comp ι.continuous.continuousOn (fun v hv => hv.1)
  have hγ_inj : Set.InjOn γ O := by
    intro v₁ hv₁ v₂ hv₂ h
    have hp1 : p (γ v₁) = v₁ := congrArg Prod.fst (hΦ_γ v₁ hv₁)
    have hp2 : p (γ v₂) = v₂ := congrArg Prod.fst (hΦ_γ v₂ hv₂)
    rw [← hp1, ← hp2, h]
  refine ⟨O, γ, hO_open, h0_O, hγ0, hγ_mem_F, hγ_cont, hγ_inj, ?_⟩
  intro U_O hUO_open h0_UO _
  refine ⟨φ.source ∩ p ⁻¹' U_O, φ.open_source.inter (hUO_open.preimage p.continuous),
    ⟨h0_src, by simpa using h0_UO⟩, ?_⟩
  intro w hw _ hFw
  refine ⟨p w, hw.2, ?_⟩
  have hφw : φ w = (p w, 0) := by
    change (p w, F w) = (p w, 0)
    rw [hFw]
  show φ.symm (p w, 0) = w
  rw [← hφw]
  exact φ.left_inv hw.1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Dim
end
