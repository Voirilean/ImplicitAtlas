import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Basic

/-!
# Parent Reduction for `AtlasFamily.Residual`

Combines the four independent sub-goals in `AtlasFamilyResidual` (`ZeroResidualBound`,
`KernelLinearizedBound`, `PregluedSmallBound`, `UniformDifferentialBound`) together with
a direct proof of `Tendsto (family I g w σ).rate (𝓝 0) (𝓝 0)` from `0 < g.D.δ < 1`
to establish `ImplicitAtlas.Full.GW.AtlasFamily.Residual`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open Topology Filter AN

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Basic

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

private lemma gwErrorRate_nonneg {d : ℕ} (δ : ℝ) (α : Fin d → ℂ) (yNorm : ℝ) (hy : 0 ≤ yNorm) :
    0 ≤ gwErrorRate δ α yNorm := by
  unfold gwErrorRate
  apply add_nonneg hy
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact le_of_lt (Real.exp_pos _)

private lemma gwErrorRate_term_eq {δ : ℝ} (hδ : δ < 1) (z : ℂ) :
    (if z = 0 then (0 : ℝ) else Real.exp (-(1 - δ) * (FloerMorse.glueLength ‖z‖ / 6))) =
      ‖z‖ ^ ((1 - δ) / 6) := by
  have hε : 0 < (1 - δ) / 6 := by linarith
  by_cases hz : z = 0
  · subst hz
    simp [Real.zero_rpow (ne_of_gt hε)]
  · rw [if_neg hz]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [Real.rpow_def_of_pos hpos, FloerMorse.glueLength]
    congr 1
    ring

private lemma rate_tendsto_zero {I : Context} {g : G I} {w : W g} (σ : Sites w)
    (hδ : g.D.δ < 1) :
    Tendsto (family I g w σ).rate (𝓝 0) (𝓝 0) := by
  have hε : 0 < (1 - g.D.δ) / 6 := by linarith
  have hrate_eq : (family I g w σ).rate =
      fun p : (family I g w σ).P =>
        ‖p.2‖ + ∑ i : Fin (family I g w σ).nodes, ‖p.1 i‖ ^ ((1 - g.D.δ) / 6) := by
    funext p
    simp only [Neck.Family.rate, gwErrorRate, family]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact gwErrorRate_term_eq hδ (p.1 i)
  rw [hrate_eq]
  have hcont : Continuous (fun p : (family I g w σ).P =>
      ‖p.2‖ + ∑ i : Fin (family I g w σ).nodes, ‖p.1 i‖ ^ ((1 - g.D.δ) / 6)) := by
    refine continuous_snd.norm.add ?_
    refine continuous_finset_sum Finset.univ fun i _ => ?_
    exact (((continuous_apply i).comp continuous_fst).norm).rpow_const fun _ => Or.inr (le_of_lt hε)
  have hzero :
      (‖((0 : (family I g w σ).P).2)‖ +
        ∑ i : Fin (family I g w σ).nodes, ‖((0 : (family I g w σ).P).1) i‖ ^ ((1 - g.D.δ) / 6)) = 0 := by
    simp [Real.zero_rpow (ne_of_gt hε)]
  have ht := hcont.tendsto 0
  rw [hzero] at ht
  exact ht

theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.Residual := by
  intro I g w σ hg hw hi
  have hδ : 0 < g.D.δ ∧ g.D.δ < 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, a, b, _⟩ := hg.1
    exact ⟨a, b⟩
  obtain ⟨C₁, hC₁, h1⟩ := Zero.Basic.proved I g w σ hg hw hi
  obtain ⟨C₂, hC₂, h2⟩ := Lin.Basic.proved I g w σ hg hw hi
  have hsmall := Small.Basic.proved I g w σ hg hw hi
  have hdiff := Diff.Basic.proved I g w σ hg hw hi
  have hpre : GWPregluingBounds (𝓝 0) w.f (w.f 0).F w.pre g.D.δ Prod.fst Prod.snd := by
    refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
    filter_upwards [h1, h2] with p hp1 hp2
    have hrate_nn : 0 ≤ (family I g w σ).rate p :=
      gwErrorRate_nonneg g.D.δ p.1 ‖p.2‖ (norm_nonneg p.2)
    refine ⟨?_, ?_⟩
    · exact hp1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hrate_nn)
    · intro κ
      exact (hp2 κ).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hrate_nn) (norm_nonneg κ))
  exact ⟨hpre, rate_tendsto_zero σ hδ.2, hsmall, hdiff⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Basic
