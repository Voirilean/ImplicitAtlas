import ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.SiteSelect
import ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.EvalFamily

/-!
# Construction of `Sites w`, `σ.Good`, Uniform Bound, and Pregluing Compatibility

Combines `SiteSelect` and `EvalFamily` to construct `σ : AtlasFamily.Sites w`
satisfying `σ.Good`, a uniform operator norm bound `‖σ.L p‖ ≤ C` near `0`,
and pregluing compatibility `σ.L p (w.pre p κ) = κ`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.SitesBuild

variable {I : Context} {g : G I} {w : W g}

/-- Construct `σ : Sites w` together with `σ.Good`, uniform operator norm bound on `σ.L`,
and pregluing compatibility `σ.L p (w.pre p κ) = κ`. -/
lemma exists_good_sites (hg : g.Good) (hw : w.Good)
    (hUnique : CentralUnique w)
    (hFred0 : IsFredholmOperator (w.f 0).D)
    (hSurj0 : Function.Surjective (fun ξ => ((w.f 0).D ξ, g.q (w.coeff 0 ξ)))) :
    ∃ σ : Sites w, σ.Good ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
        ‖σ.L p‖ ≤ C ∧ ∀ κ : w.K, σ.L p (w.pre p κ) = κ := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI hfinK : FiniteDimensional ℝ w.K :=
    ((fredholmCondition_iff_isFredholmOperator (w.f 0).D).mpr hFred0).2.1
  obtain ⟨ev, B, C_coeff, hC_coeff, hB, hev⟩ := EvalFamily.exists_ev_family hg hw
  have hev0 := hev.self_of_nhds
  -- Step 1: choose `small ≤ g.E'` complementing `R ⊓ g.E'` inside `g.E'`
  let cK : w.K →ₗ[ℝ] g.D.S.E := (w.coeff 0).toLinearMap.comp (BasedDirections (w.f 0).F).subtype
  have hqK_surj : Function.Surjective ((EvalFamily.qLin g).comp cK) := by
    intro z
    obtain ⟨ξ, hξ⟩ := hSurj0 (0, z)
    have hDξ : ξ ∈ BasedDirections (w.f 0).F := congrArg Prod.fst hξ
    exact ⟨⟨ξ, hDξ⟩, congrArg Prod.snd hξ⟩
  have hsup : LinearMap.range cK ⊔ g.E' = ⊤ := by
    rw [eq_top_iff]
    intro e _
    obtain ⟨κ, hκ⟩ := hqK_surj (EvalFamily.qLin g e)
    change EvalFamily.qLin g (cK κ) = EvalFamily.qLin g e at hκ
    have hker : e - cK κ ∈ g.E' := by
      rw [← EvalFamily.ker_qLin, LinearMap.mem_ker, map_sub, hκ, sub_self]
    have hsplit : cK κ + (e - cK κ) = e := add_sub_cancel _ _
    rw [← hsplit]
    exact Submodule.add_mem_sup ⟨κ, rfl⟩ hker
  obtain ⟨small, hsmall_le, hsmall_surj, hsmall_ker⟩ :=
    SiteSelect.exists_small_complement cK g.E' hsup
  -- Step 2: separate `K₀ = ker cK` using `CentralUnique w`
  let K₀ : Submodule ℝ w.K := LinearMap.ker cK
  let evK₀ : ↥g.fixed → K₀ →ₗ[ℝ] I.V := fun z =>
    ((ev 0 z).toLinearMap.comp (BasedDirections (w.f 0).F).subtype).comp K₀.subtype
  have hsep : ∀ κ : K₀, (∀ z : ↥g.fixed, evK₀ z κ = 0) → κ = 0 := by
    intro κ hκ
    apply Subtype.ext
    apply hUnique κ.val κ.property
    intro z
    have hz := hκ z
    change ev 0 z κ.val.val = 0 at hz
    rwa [hev0.2.2 z κ.val.val] at hz
  obtain ⟨q, sub, hbijK₀⟩ := SiteSelect.exists_sites_on_kernel
    (Module.finrank ℝ K₀) evK₀ rfl hsep
  let s : g.Sites := ⟨Module.finrank ℝ K₀, q, sub, small, hsmall_le⟩
  haveI : IsClosed (s.small : Set g.D.S.E) := s.small.closed_of_finiteDimensional
  haveI : ∀ i, IsClosed (s.sub i : Set I.V) := fun i => (s.sub i).closed_of_finiteDimensional
  -- Step 3: bijectivity of `siteEvaluation` on `w.K`
  let f₁ : w.K →ₗ[ℝ] ((i : Fin s.h) → I.V ⧸ s.sub i) :=
    LinearMap.pi fun i => (s.sub i).mkQ.comp ((ev 0 (s.q i)).toLinearMap.comp (BasedDirections (w.f 0).F).subtype)
  let f₂ : w.K →ₗ[ℝ] g.D.S.E ⧸ s.small := s.small.mkQ.comp cK
  have hf₁_bij : Function.Bijective (f₁.comp (LinearMap.ker f₂).subtype) := by
    let eK : LinearMap.ker f₂ ≃ₗ[ℝ] K₀ := LinearEquiv.ofEq _ _ hsmall_ker
    have hcomp : (f₁.comp (LinearMap.ker f₂).subtype : LinearMap.ker f₂ → ((i : Fin s.h) → I.V ⧸ s.sub i)) =
        (fun κ : K₀ => fun i : Fin s.h => (s.sub i).mkQ (evK₀ (s.q i) κ)) ∘ eK := rfl
    rw [hcomp]
    exact hbijK₀.comp eK.bijective
  have hbij : Function.Bijective (f₁.prod f₂) :=
    SiteSelect.bijective_prod_of_surj_ker f₁ f₂ hsmall_surj hf₁_bij
  let e₀ : w.K ≃ₗ[ℝ] g.Obs s := LinearEquiv.ofBijective (f₁.prod f₂) hbij
  let unpackCLM : g.Obs s →L[ℝ] w.K := LinearMap.toContinuousLinearMap e₀.symm.toLinearMap
  let σ : Sites w := {
    s := s
    unpack := e₀.symm.toLinearMap
    ev := ev
    L := fun p => unpackCLM.comp (siteEvaluation s (ev p) (w.coeff p))
  }
  have hobs0 : ∀ κ : w.K, σ.obs 0 κ.val = e₀ κ := fun _ => rfl
  -- Step 4: prove `σ.Good`, uniform norm bound, and `σ.L p (w.pre p κ) = κ`
  have hGood : σ.Good := by
    refine ⟨?_, ?_, ?_⟩
    · intro κ _
      change σ.unpack (σ.obs 0 κ.val) = κ
      rw [hobs0]
      exact e₀.symm_apply_apply κ
    · intro y _
      change σ.obs 0 (σ.unpack y).val = y
      rw [hobs0]
      exact e₀.apply_symm_apply y
    · filter_upwards [hev] with p hp
      exact ⟨hp.2.2, fun _ => rfl⟩
  let qSubCLM (i : Fin s.h) : I.V →L[ℝ] I.V ⧸ s.sub i :=
    LinearMap.toContinuousLinearMap (s.sub i).mkQ
  let qSmallCLM : g.D.S.E →L[ℝ] g.D.S.E ⧸ s.small :=
    LinearMap.toContinuousLinearMap s.small.mkQ
  let M_pi : ℝ := ∑ i : Fin s.h, ‖qSubCLM i‖ * B (s.q i)
  let M_coef : ℝ := ‖qSmallCLM‖ * C_coeff
  let C_L : ℝ := 1 + ‖unpackCLM‖ * max M_pi M_coef
  have hM_pi : 0 ≤ M_pi :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (hB _)
  have hM_coef : 0 ≤ M_coef :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hC_coeff.le
  have hC_L : 0 < C_L := by
    have : 0 ≤ ‖unpackCLM‖ * max M_pi M_coef :=
      mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (le_trans hM_coef (le_max_right _ _))
    dsimp only [C_L]
    linarith
  refine ⟨σ, hGood, C_L, hC_L, ?_⟩
  filter_upwards [hev, hw.2.2.2.2.2] with p hp hwp
  refine ⟨?_, ?_⟩
  · -- Uniform operator norm bound on `σ.L p`
    refine ContinuousLinearMap.opNorm_le_bound _ hC_L.le fun ξ => ?_
    have hpi_apply : ‖(ContinuousLinearMap.pi (fun i : Fin s.h =>
        (qSubCLM i).comp (ev p (s.q i)))) ξ‖ ≤ M_pi * ‖ξ‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_pi (norm_nonneg ξ))]
      intro i
      have hi : ‖qSubCLM i (ev p (s.q i) ξ)‖ ≤ (‖qSubCLM i‖ * B (s.q i)) * ‖ξ‖ := by
        calc ‖qSubCLM i (ev p (s.q i) ξ)‖
            ≤ ‖qSubCLM i‖ * ‖ev p (s.q i) ξ‖ := (qSubCLM i).le_opNorm _
          _ ≤ ‖qSubCLM i‖ * (‖ev p (s.q i)‖ * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left ((ev p (s.q i)).le_opNorm _)
                (ContinuousLinearMap.opNorm_nonneg _)
          _ ≤ ‖qSubCLM i‖ * (B (s.q i) * ‖ξ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp.2.1 _) (norm_nonneg _))
                (ContinuousLinearMap.opNorm_nonneg _)
          _ = _ := (mul_assoc _ _ _).symm
      have hle_sum : ‖qSubCLM i‖ * B (s.q i) ≤ M_pi :=
        Finset.single_le_sum (fun j _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (hB _))
          (Finset.mem_univ i)
      exact hi.trans (mul_le_mul_of_nonneg_right hle_sum (norm_nonneg ξ))
    have hcoef_apply : ‖perturbationProjection (w.coeff p) s.small ξ‖ ≤ M_coef * ‖ξ‖ := by
      calc ‖qSmallCLM (w.coeff p ξ)‖
          ≤ ‖qSmallCLM‖ * ‖w.coeff p ξ‖ := qSmallCLM.le_opNorm _
        _ ≤ ‖qSmallCLM‖ * (‖w.coeff p‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left ((w.coeff p).le_opNorm _)
              (ContinuousLinearMap.opNorm_nonneg _)
        _ ≤ ‖qSmallCLM‖ * (C_coeff * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp.1 (norm_nonneg _))
              (ContinuousLinearMap.opNorm_nonneg _)
        _ = M_coef * ‖ξ‖ := (mul_assoc _ _ _).symm
    have hsite_apply : ‖siteEvaluation s (ev p) (w.coeff p) ξ‖ ≤ max M_pi M_coef * ‖ξ‖ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨hpi_apply.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        hcoef_apply.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
    calc ‖σ.L p ξ‖
        ≤ ‖unpackCLM‖ * ‖siteEvaluation s (ev p) (w.coeff p) ξ‖ := unpackCLM.le_opNorm _
      _ ≤ ‖unpackCLM‖ * (max M_pi M_coef * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left hsite_apply (ContinuousLinearMap.opNorm_nonneg _)
      _ = (‖unpackCLM‖ * max M_pi M_coef) * ‖ξ‖ := (mul_assoc _ _ _).symm
      _ ≤ C_L * ‖ξ‖ := mul_le_mul_of_nonneg_right (by dsimp only [C_L]; linarith) (norm_nonneg _)
  · -- Pregluing compatibility: `σ.L p (w.pre p κ) = κ`
    intro κ
    have hins := hwp.2.2.1 κ
    have hobs_eq : σ.obs p (w.pre p κ) = σ.obs 0 κ.val := by
      apply Prod.ext
      · funext i
        change (s.sub i).mkQ (ev p (s.q i) (w.pre p κ)) = (s.sub i).mkQ (ev 0 (s.q i) κ.val)
        rw [hp.2.2 (s.q i) (w.pre p κ), hev0.2.2 (s.q i) κ.val]
        have hd2 : (s.q i).val.2 ∈ disk 2 :=
          Metric.ball_subset_ball (by norm_num) (s.q i).property.1
        have hcf := hins.2.1 (s.q i).val.1 (s.q i).val.2 hd2
        have hfld := (g.frame (s.q i).val.1 (s.q i).val.2).injective hcf
        rw [hfld]
      · change s.small.mkQ (w.coeff p (w.pre p κ)) = s.small.mkQ (w.coeff 0 κ.val)
        rw [hins.1]
    change σ.unpack (σ.obs p (w.pre p κ)) = κ
    rw [hobs_eq, hobs0]
    exact e₀.symm_apply_apply κ

end ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.SitesBuild
