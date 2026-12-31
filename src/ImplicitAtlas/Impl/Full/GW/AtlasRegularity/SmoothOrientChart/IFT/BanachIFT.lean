import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Banach Implicit Function Theorem for Finite-Dimensional Kernel

Given Banach spaces `E`, `H`, an open neighborhood `B` of `0 : E`, and a `C¹` map `F : E → H`
with `F 0 = 0`, surjective derivative `fderiv ℝ F 0`, and `m`-dimensional kernel, we construct
an open neighborhood `O` of `0 : EuclideanSpace ℝ (Fin m)` and a `C¹` map `γ : EuclideanSpace ℝ (Fin m) → E`
parametrizing `{w ∈ B | F w = 0}` near `0` with injective derivative landing in `ker (fderiv ℝ F 0)`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT

abbrev Par (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- Output of the Banach implicit function theorem at `0 : E` for a `C¹` submersion
with `m`-dimensional kernel. -/
structure BanachIFTData {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (B : Set E) (F : E → H) (m : ℕ) where
  O : Set (Par m)
  isOpen_O : IsOpen O
  zero_mem_O : (0 : Par m) ∈ O
  γ : Par m → E
  γ_zero : γ 0 = 0
  γ_mem : ∀ v ∈ O, γ v ∈ B
  F_γ : ∀ v ∈ O, F (γ v) = 0
  injOn_γ : Set.InjOn γ O
  contDiffOn_γ : ContDiffOn ℝ 1 γ O
  deriv_inj : Function.Injective (fderiv ℝ γ 0)
  deriv_ker : ∀ δ : Par m, fderiv ℝ F 0 (fderiv ℝ γ 0 δ) = 0

/-- Banach implicit function theorem for a `C¹` submersion `F : E → H` with `m`-dimensional kernel. -/
theorem banach_ift {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {B : Set E} (hB_open : IsOpen B) (h0B : (0 : E) ∈ B)
    {F : E → H} (hF0 : F 0 = 0) (hF_cd : ContDiffOn ℝ 1 F B)
    (hsurj : Function.Surjective (fderiv ℝ F 0))
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ F 0)))
    {m : ℕ} (hrank : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F 0)) = m) :
    Nonempty (BanachIFTData B F m) := by
  classical
  let L : E →L[ℝ] H := fderiv ℝ F 0
  let K : Subspace ℝ E := LinearMap.ker L
  haveI : FiniteDimensional ℝ K := hfin
  -- Choose a basis of `K` and extend each coordinate functional to `E →L[ℝ] ℝ` via Hahn-Banach.
  let b : Basis (Fin m) ℝ K := Module.finBasisOfFinrankEq ℝ K hrank
  have hext : ∀ j : Fin m, ∃ g : E →L[ℝ] ℝ, ∀ x : K, g x = b.coord j x := by
    intro j
    obtain ⟨g, hg, _⟩ := exists_extension_norm_eq K (b.coord j).toContinuousLinearMap
    exact ⟨g, hg⟩
  choose lam hlam using hext
  let p : E →L[ℝ] Par m :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi lam)
  have hp_ker : ∀ x : K, ∀ j : Fin m, (p x) j = b.coord j x := by
    intro x j
    change ((EuclideanSpace.equiv (Fin m) ℝ).symm (fun i => lam i x)) j = b.coord j x
    simp [hlam]
  -- Define `Φ(w) = (p w, F w)` and its derivative `DΦ = p.prod L : E →L[ℝ] Par m × H`.
  let Φ : E → Par m × H := fun w => (p w, F w)
  let DΦ : E →L[ℝ] Par m × H := p.prod L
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
      have hj : p w j = 0 := congrArg (fun v : Par m => v j) hpw
      have hcoord : (b.repr wk) j = p w j := by
        rw [← Basis.coord_apply, ← hp_ker wk j]
      simp [hcoord, hj]
    exact congrArg Subtype.val hwk
  have hDΦ_range : LinearMap.range DΦ = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨v, h⟩
    obtain ⟨w₀, hw₀⟩ := hsurj h
    let k : K := ∑ j : Fin m, ((v - p w₀) j) • b j
    refine ⟨w₀ + k.val, ?_⟩
    apply Prod.ext
    · change p (w₀ + k.val) = v
      ext j
      rw [map_add, PiLp.add_apply, hp_ker k j]
      simp only [k, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, PiLp.sub_apply]
      ring
    · change L (w₀ + k.val) = h
      rw [map_add, hw₀, k.property, add_zero]
  let eL : E ≃L[ℝ] Par m × H := ContinuousLinearEquiv.ofBijective DΦ hDΦ_ker hDΦ_range
  have heL_apply : ∀ w : E, eL w = (p w, L w) := fun _ => rfl
  -- Strict differentiability and C¹ regularity of `Φ` at `0`.
  have hF_at : ContDiffAt ℝ 1 F 0 := hF_cd.contDiffAt (hB_open.mem_nhds h0B)
  have hF_strict : HasStrictFDerivAt F L 0 := hF_at.hasStrictFDerivAt le_rfl
  have hΦ_strict : HasStrictFDerivAt Φ (eL : E →L[ℝ] Par m × H) 0 :=
    p.hasStrictFDerivAt.prod hF_strict
  have hΦ_cd : ContDiffAt ℝ 1 Φ 0 := (p.contDiff.contDiffAt).prod hF_at
  -- Local inverse `φ` of `Φ` around `0`.
  let φ := hΦ_strict.toPartialHomeomorph Φ
  have h0_src : (0 : E) ∈ φ.source := hΦ_strict.mem_toPartialHomeomorph_source
  have hΦ0 : Φ 0 = (0, 0) := by
    change (p 0, F 0) = (0, 0)
    simp [hF0]
  have hφ0 : φ 0 = (0, 0) := hΦ0
  have h0_tgt : ((0 : Par m), (0 : H)) ∈ φ.target := by
    rw [← hφ0]
    exact φ.map_source h0_src
  have hinv_strict : HasStrictFDerivAt φ.symm (eL.symm : Par m × H →L[ℝ] E) (0, 0) := by
    have h := hΦ_strict.to_localInverse
    change HasStrictFDerivAt φ.symm (eL.symm : Par m × H →L[ℝ] E) (Φ 0) at h
    rwa [hΦ0] at h
  have hinv_cd_at : ContDiffAt ℝ 1 φ.symm (0, 0) := by
    have h := hΦ_cd.to_localInverse hΦ_strict.hasFDerivAt le_rfl
    change ContDiffAt ℝ 1 φ.symm (Φ 0) at h
    rwa [hΦ0] at h
  -- Extract an open neighborhood `W ⊆ φ.target` of `(0, 0)` where `φ.symm` is `C¹` and lands in `B`.
  obtain ⟨U₁, hU₁_nhds, hU₁_cd⟩ := hinv_cd_at.contDiffOn le_rfl (by simp)
  obtain ⟨W₁, hW₁_sub, hW₁_open, h0_W₁⟩ := mem_nhds_iff.mp hU₁_nhds
  let W : Set (Par m × H) := W₁ ∩ φ.target ∩ (φ.target ∩ φ.symm ⁻¹' B)
  have hW_open : IsOpen W := by
    refine (hW₁_open.inter φ.open_target).inter ?_
    exact φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hB_open
  have h0_W : ((0 : Par m), (0 : H)) ∈ W := by
    refine ⟨⟨h0_W₁, h0_tgt⟩, h0_tgt, ?_⟩
    show φ.symm (0, 0) ∈ B
    rw [← hφ0, φ.left_inv h0_src]
    exact h0B
  -- Restrict `φ.symm` to `v ↦ (v, 0)`.
  let ι : Par m →L[ℝ] Par m × H := ContinuousLinearMap.inl ℝ (Par m) H
  let O : Set (Par m) := ι ⁻¹' W
  let γ : Par m → E := fun v => φ.symm (v, 0)
  have hO_open : IsOpen O := hW_open.preimage ι.continuous
  have h0_O : (0 : Par m) ∈ O := h0_W
  have hγ0 : γ 0 = 0 := by
    show φ.symm (0, 0) = 0
    rw [← hφ0, φ.left_inv h0_src]
  have hγ_mem : ∀ v ∈ O, γ v ∈ B := fun v hv => hv.2.2
  have hΦ_γ : ∀ v ∈ O, Φ (γ v) = (v, 0) := by
    intro v hv
    have htgt : (v, (0 : H)) ∈ φ.target := hv.1.2
    have h := φ.right_inv htgt
    simpa [φ, γ] using h
  have hF_γ : ∀ v ∈ O, F (γ v) = 0 := fun v hv => congrArg Prod.snd (hΦ_γ v hv)
  have hp_γ : ∀ v ∈ O, p (γ v) = v := fun v hv => congrArg Prod.fst (hΦ_γ v hv)
  have hinj_γ : Set.InjOn γ O := by
    intro v₁ hv₁ v₂ hv₂ h
    rw [← hp_γ v₁ hv₁, ← hp_γ v₂ hv₂, h]
  have hγ_cd : ContDiffOn ℝ 1 γ O := by
    have hW_cd : ContDiffOn ℝ 1 φ.symm W := hU₁_cd.mono (fun z hz => hW₁_sub hz.1.1)
    exact hW_cd.comp ι.contDiff.contDiffOn (fun v hv => hv)
  have hγ_fderiv : HasFDerivAt γ (eL.symm.toContinuousLinearMap.comp ι) 0 := by
    have h := HasFDerivAt.comp (0 : Par m)
      (show HasFDerivAt φ.symm (eL.symm : Par m × H →L[ℝ] E) (ι 0) from hinv_strict.hasFDerivAt)
      (ι.hasFDerivAt (x := (0 : Par m)))
    exact h
  have hγ_fderiv_eq : fderiv ℝ γ 0 = eL.symm.toContinuousLinearMap.comp ι := hγ_fderiv.fderiv
  have hderiv_inj : Function.Injective (fderiv ℝ γ 0) := by
    rw [hγ_fderiv_eq]
    intro δ₁ δ₂ h
    have h1 : eL.symm (δ₁, 0) = eL.symm (δ₂, 0) := h
    exact congrArg Prod.fst (eL.symm.injective h1)
  have hderiv_ker : ∀ δ : Par m, fderiv ℝ F 0 (fderiv ℝ γ 0 δ) = 0 := by
    intro δ
    rw [hγ_fderiv_eq]
    change (eL (eL.symm (δ, 0))).2 = 0
    simp
  exact ⟨{
    O := O
    isOpen_O := hO_open
    zero_mem_O := h0_O
    γ := γ
    γ_zero := hγ0
    γ_mem := hγ_mem
    F_γ := hF_γ
    injOn_γ := hinj_γ
    contDiffOn_γ := hγ_cd
    deriv_inj := hderiv_inj
    deriv_ker := hderiv_ker
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.IFT
