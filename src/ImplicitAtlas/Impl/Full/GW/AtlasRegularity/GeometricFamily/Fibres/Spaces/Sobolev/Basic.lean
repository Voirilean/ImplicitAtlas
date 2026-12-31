import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CollarCover

/-!
# Uniform Sobolev Embedding for GW Atlas Family Fibres

Assembles `core_sobolev_bound` and `neck_sobolev_bound` into
`ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces.UniformSobolevBound`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces
open Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic

theorem proved : UniformSobolevBound := by
  intro I g hg
  obtain ⟨C_core, hC_core, hcore⟩ := core_sobolev_bound hg
  obtain ⟨C_neck, hC_neck, hneck⟩ := neck_sobolev_bound hg
  have hΩ_open : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let C : ℝ := max 1 (max C_core C_neck)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_core_le : C_core ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_neck_le : C_neck ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, Filter.mem_of_superset (hΩ_open.mem_nhds h0) fun p hp w e r hsrc => ?_⟩
  have he_le : ‖e‖ ≤ C * Real.sqrt r := by
    rcases hsrc with ⟨_, a_sq, b_sq, hcomp, hcyl, hr_eq⟩
    have ha_nn : 0 ≤ ∑ i, a_sq i := Finset.sum_nonneg fun i _ => compactSq_nonneg (hcomp i)
    have hb_nn : 0 ≤ ∑ j, b_sq j := Finset.sum_nonneg fun j _ => cylSq_nonneg (hcyl j)
    have he_sq : ‖e‖ ^ 2 ≤ r := by linarith
    calc ‖e‖ = Real.sqrt (‖e‖ ^ 2) := (Real.sqrt_sq (norm_nonneg e)).symm
      _ ≤ 1 * Real.sqrt r := by rw [one_mul]; exact Real.sqrt_le_sqrt he_sq
      _ ≤ C * Real.sqrt r := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg r)
  refine ⟨he_le, fun i z hz l hl => ?_, fun j => ?_⟩
  · exact ((hcore p hp w e r hsrc i).2 z hz l hl).trans
      (mul_le_mul_of_nonneg_right hC_core_le (Real.sqrt_nonneg r))
  · obtain ⟨c, hconst, hc_le, hbd⟩ := hneck p hp w e r hsrc j
    refine ⟨c, hconst, hc_le.trans (mul_le_mul_of_nonneg_right hC_neck_le (Real.sqrt_nonneg r)),
      fun b y hval l hl => (hbd b y hval l hl).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_neck_le (Real.exp_pos _).le) (Real.sqrt_nonneg r)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Basic
