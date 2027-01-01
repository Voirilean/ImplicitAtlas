import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.LpTarget
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.DensityAway
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.CoordIndep

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.PerturbationExists
open scoped Manifold ContDiff BigOperators

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main

/-- Pardon §9.2 · 有限点集外支撑的满扰动存在：
给定伪全纯稳定映射 `a`、有限点集 `S ⊆ a.domain.curve.C` 以及余核比较公理 `CokernelComparison`，
存在有限维光滑扰动族 `lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u`，
其支撑远离特殊点集与 `S`，且在任意垂直模型与局部坐标下均覆盖光滑余核。 -/
theorem proved
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (β : H₂ X) (g n : ℕ) (a : StableMap J β g n) (S : Set a.domain.curve.C) (hS : S.Finite)
    (hCC : CokernelComparison (unthickened (atlas := atlas) a)) :
    ∃ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
      IsPerturbation (unthickened (atlas := atlas) a) lam ∧
      (∃ O : Set a.domain.curve.N, IsOpen O ∧ a.domain.curve.ν ⁻¹' S ⊆ O ∧
        ∀ e, ∀ z ∈ O, lam e z = 0) ∧
      ∀ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model (unthickened (atlas := atlas) a) k₀ p₀)
        (c : Vertical.Coordinates M), HitsSmoothCokernel (a := unthickened a) c lam := by
  obtain ⟨⟨k₀, p₀, M₀, ⟨b₀⟩⟩, hcomp⟩ := hCC
  have hadm : AdmissibleExponents 1 (3 : ℝ) := ⟨le_rfl, by norm_num, by norm_num⟩
  obtain ⟨hF, hiff⟩ := hcomp k₀ p₀ M₀ b₀.toCoordinates M₀.H 1 (3 : ℝ) hadm
  obtain ⟨m, χ, hχ_sob, δ, hδ_pos, hball⟩ := exists_cokernel_perturbation_ball a b₀ hF
  let F : Set a.domain.curve.N := a.domain.curve.ν ⁻¹' (specialPoints a.domain ∪ S)
  have hF_fin : F.Finite := finite_preimage_union a hS
  choose φ O_i hφ_form hφ_cd hOi_open hF_sub_Oi hφ_zero hφ_sob hφ_close using
    fun i => exists_smooth_approx_away M₀.H (hχ_sob i) hF_fin hδ_pos
  let O : Set a.domain.curve.N := ⋂ i : Fin m, O_i i
  have hO_open : IsOpen O := isOpen_iInter_of_finite hOi_open
  have hF_sub_O : F ⊆ O := Set.subset_iInter hF_sub_Oi
  have hspec_sub_O : a.domain.curve.ν ⁻¹' specialPoints a.domain ⊆ O :=
    (Set.preimage_mono Set.subset_union_left).trans hF_sub_O
  have hS_sub_O : a.domain.curve.ν ⁻¹' S ⊆ O :=
    (Set.preimage_mono Set.subset_union_right).trans hF_sub_O
  let lam : (Fin m → ℝ) →ₗ[ℝ]
      NormalizedSections J (unthickened (atlas := atlas) a).domain
        (unthickened (atlas := atlas) a).u :=
    { toFun := fun e => ∑ i : Fin m, e i • φ i
      map_add' := fun e₁ e₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r e => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hlam_zero : ∀ e, ∀ z ∈ O, lam e z = 0 := by
    intro e z hz
    funext v
    have heval : ∀ (T : Finset (Fin m)),
        (∑ i ∈ T, e i • φ i) z v = ∑ i ∈ T, e i • φ i z v := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih => simp [Finset.sum_insert hi, ih]
    change (∑ i : Fin m, e i • φ i) z v = 0
    rw [heval]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz_i : z ∈ O_i i := Set.mem_iInter.mp hz i
    rw [hφ_zero i z hz_i]
    simp
  have hlam_smooth : ∀ e, SmoothForm (unthickened (atlas := atlas) a) (lam e) := by
    intro e
    have hlam_sob : SobolevForm M₀.H 1 (3 : ℝ) (lam e) :=
      sobolevForm_sum Finset.univ M₀.H (fun i => e i • φ i)
        fun i _ => sobolevForm_smul M₀.H (e i) (hφ_sob i)
    refine ⟨hlam_sob.1, M₀.H, fun l' i' j' => ?_⟩
    have htarget_eq : M₀.H.target (lam e) l' i' j' =
        fun y => ∑ i : Fin m, e i * M₀.H.target (φ i) l' i' j' y := by
      funext y
      simp only [Cover.target, Cover.components, lam, LinearMap.coe_mk, AddHom.coe_mk]
      have heval : ∀ (T : Finset (Fin m)) (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z),
          (∑ i ∈ T, e i • φ i) z v = ∑ i ∈ T, e i • φ i z v := by
        intro T z v
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih => simp [Finset.sum_insert hi, ih]
      rw [heval, map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
    rw [htarget_eq]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (hφ_cd i l' i' j')
  have hpert : IsPerturbation (unthickened (atlas := atlas) a) lam :=
    ⟨hlam_smooth, O, hO_open, hspec_sub_O, hlam_zero⟩
  have hsob_hit : HitsSobolevCokernel M₀.H 1 (3 : ℝ) b₀.toCoordinates lam :=
    hball φ hφ_sob hφ_close
  have hsmooth_b₀ : HitsSmoothCokernel (a := unthickened (atlas := atlas) a) b₀.toCoordinates lam :=
    (hiff m lam hpert).mp hsob_hit
  refine ⟨m, lam, hpert, ⟨O, hO_open, hS_sub_O, hlam_zero⟩, ?_⟩
  intro k₁ p₁ M₁ c₁
  exact hitsSmoothCokernel_of_eq a b₀.toCoordinates c₁ hsmooth_b₀

end ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main
end
