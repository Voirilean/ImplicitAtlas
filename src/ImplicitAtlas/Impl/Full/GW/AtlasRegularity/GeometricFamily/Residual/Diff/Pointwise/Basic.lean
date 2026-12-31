import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.LamAndForm

/-!
# Pardon B.8.2 · Pointwise Directional Derivative Linearity & Algebraic `(0,1)`-Form Condition

Proves `ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff.UniformPointwiseDiff`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open Topology Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.Basic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

/-- Pointwise differentiability implies `diffForm w p ξ ζ z v = fderiv ℝ F_{z,v} ξ ζ`. -/
lemma diffForm_eq_fderiv {I : Context} {g : G I} {w : W g} {p : g.D.P} {ξ : (w.f p).X}
    {z : g.D.Riem p} {v : ℂ}
    (hd : DifferentiableAt ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ) (ζ : (w.f p).X) :
    diffForm w p ξ ζ z v = fderiv ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ ζ := by
  unfold diffForm
  have hline : HasDerivAt (fun t : ℝ => ξ + t • ζ) ζ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • ζ) ((1 : ℝ) • ζ) 0 := (hasDerivAt_id (0 : ℝ)).smul_const ζ
    simpa using h1.const_add ξ
  have hcomp : HasDerivAt (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ)) z v)
      (fderiv ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ ζ) 0 := by
    have h0 : ξ + (0 : ℝ) • ζ = ξ := by simp
    have hfd : HasFDerivAt (fun ξ' => w.form p ((w.f p).F ξ') z v)
        (fderiv ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ) (ξ + (0 : ℝ) • ζ) := by
      simpa [h0] using hd.hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.deriv

/-- Main theorem for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_POINTWISE`. -/
theorem proved : UniformPointwiseDiff := by
  intro I g w hg hw hmp
  rcases hw.2.2.2.2.1 with ⟨C_emb, r_emb, hC_emb, hr_emb, hEmb_ev⟩
  rcases hmp with ⟨R_mp, C_mp, idx, hR_mp, _, hMP_ev⟩
  let R : ℝ := min (r_emb / 2) (R_mp / 2)
  have hR_pos : 0 < R := lt_min (half_pos hr_emb) (half_pos hR_mp)
  refine ⟨R, hR_pos, ?_⟩
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ_nhds, hw.2.2.2.2.2, hEmb_ev, hMP_ev] with p hp hGood_p hEmb_p hMP_p
  rcases hGood_p with ⟨hSp, hEq, _, _, _⟩
  rcases hMP_p with ⟨ζ, hζ⟩
  intro ξ hξR
  have hξ_r : ‖ξ‖ < r_emb := by
    have : ‖ξ‖ ≤ r_emb / 2 := le_trans hξR (min_le_left _ _)
    linarith
  have hξ_mp : ‖ξ‖ < 2 * R_mp := by
    have : ‖ξ‖ ≤ R_mp / 2 := le_trans hξR (min_le_right _ _)
    linarith
  have hξ_dom : ξ ∈ w.dom p := (hEmb_p ξ).1 (le_of_lt hξ_r)
  have hdiff_all : ∀ (z : g.D.Riem p) (v : ℂ),
      DifferentiableAt ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ := fun z v => by
    by_cases hreg : ((g.D.norm p).ν z).val ∈ g.D.reg
    · exact differentiableAt_form_reg hg hp hSp hEq hC_emb hEmb_p
        (fun i => ⟨(hζ i).1, fun ξ' hξ' => ⟨((hζ i).2 ξ' hξ').1, ((hζ i).2 ξ' hξ').2.1⟩⟩)
        hξ_r hξ_mp z hreg v
    · have hzero : (fun ξ' => w.form p ((w.f p).F ξ') z v) = fun _ => (0 : I.V) := by
        ext ξ'
        have hT := (hSp.2.2.2.1 ((w.f p).F ξ')).1 z
        rw [hT.2.1 hreg]; rfl
      rw [hzero]
      exact differentiableAt_const 0
  refine ⟨hξ_dom, ?_, ?_, ?_⟩
  · intro ζ₁ ζ₂ z v
    rw [diffForm_eq_fderiv (hdiff_all z v) (ζ₁ + ζ₂),
        diffForm_eq_fderiv (hdiff_all z v) ζ₁,
        diffForm_eq_fderiv (hdiff_all z v) ζ₂, map_add]
  · intro c ζ' z v
    rw [diffForm_eq_fderiv (hdiff_all z v) (c • ζ'),
        diffForm_eq_fderiv (hdiff_all z v) ζ', map_smul]
  · intro ζ' z
    let q := (g.D.norm p).ν z
    have hdiff_t : ∀ v : ℂ, DifferentiableAt ℝ (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z v) 0 :=
      fun v => by
        have hline : HasDerivAt (fun t : ℝ => ξ + t • ζ') ζ' 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ').const_add ξ
        have h0 : ξ + (0 : ℝ) • ζ' = ξ := by simp
        have hfd : HasFDerivAt (fun ξ' => w.form p ((w.f p).F ξ') z v)
            (fderiv ℝ (fun ξ' => w.form p ((w.f p).F ξ') z v) ξ) (ξ + (0 : ℝ) • ζ') := by
          simpa [h0] using (hdiff_all z v).hasFDerivAt
        exact (hfd.comp_hasDerivAt (0 : ℝ) hline).differentiableAt
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨{
        toFun := diffForm w p ξ ζ' z
        map_add' := fun v₁ v₂ => by
          unfold diffForm
          have hfun : (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z (v₁ + v₂)) =
              (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z v₁ +
                w.form p ((w.f p).F (ξ + t • ζ')) z v₂) := by
            ext t
            obtain ⟨l, hl⟩ := ((hSp.2.2.2.1 ((w.f p).F (ξ + t • ζ'))).1 z).1
            rw [hl, map_add]
          rw [hfun, deriv_add (hdiff_t v₁) (hdiff_t v₂)]
        map_smul' := fun c v => by
          dsimp only [RingHom.id_apply]
          unfold diffForm
          have hfun : (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z (c • v)) =
              (fun t : ℝ => c • w.form p ((w.f p).F (ξ + t • ζ')) z v) := by
            ext t
            obtain ⟨l, hl⟩ := ((hSp.2.2.2.1 ((w.f p).F (ξ + t • ζ'))).1 z).1
            rw [hl, map_smul]
          rw [hfun, deriv_const_smul c (hdiff_t v)] }, rfl⟩
    · intro hnotreg
      ext v
      unfold diffForm
      have hzero : (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z v) = fun _ => (0 : I.V) := by
        ext t
        have hT := (hSp.2.2.2.1 ((w.f p).F (ξ + t • ζ'))).1 z
        rw [hT.2.1 hnotreg]; rfl
      rw [hzero, deriv_const]; rfl
    · intro v
      unfold diffForm
      have hfun : (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z (Complex.I * v)) =
          (fun t : ℝ => -(I.J.ac.endo (g.u p q)) (w.form p ((w.f p).F (ξ + t • ζ')) z v)) := by
        ext t
        exact ((hSp.2.2.2.1 ((w.f p).F (ξ + t • ζ'))).1 z).2.2 v
      rw [hfun]
      let L : I.V →L[ℝ] I.V := I.J.ac.endo (g.u p q)
      have hclm : HasDerivAt
          (fun t : ℝ => -(L (w.form p ((w.f p).F (ξ + t • ζ')) z v)))
          (-(L (deriv (fun t : ℝ => w.form p ((w.f p).F (ξ + t • ζ')) z v) 0))) 0 :=
        (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hdiff_t v).hasDerivAt).neg
      exact hclm.deriv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.Basic
end
