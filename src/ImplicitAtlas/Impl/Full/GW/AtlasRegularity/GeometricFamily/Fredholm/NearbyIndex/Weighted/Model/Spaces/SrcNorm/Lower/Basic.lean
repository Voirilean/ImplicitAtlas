import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.NeckBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.EndTail

/-!
# Source-Norm Lower Bound for the Weighted Model Embedding

Proves `proved`: for every good geometric family `g` and good realization `w`, near `0 : g.D.P`
there exists `C₁ > 0` such that `C₁ * ‖ξ.1‖ ≤ srcNorm A.dummyData g.D.k (A.srcMap w ξ)` for all
`ξ : FrozenSubspace w p`, where `A = modelWeightedAtlasData hg hp`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Basic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 1600000

theorem proved :
    ∀ (I : Context) [Nontrivial I.V] (g : G I) (w : W g) (hg : g.Good), w.Good →
      ∀ᶠ p in nhds (0 : g.D.P), ∀ (hp : p ∈ g.D.Ω),
        let A := modelWeightedAtlasData hg hp
        ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ξ : ↥(FrozenSubspace w p),
          C₁ * ‖ξ.1‖ ≤ srcNorm A.dummyData g.D.k (A.srcMap w ξ) := by
  intro I _ g w hg hw
  filter_upwards [hw.2.2.2.2.2] with p hp_good hp
  intro A
  have hsp : w.SpacesAt p := hp_good.1
  have hnode_bd : ∀ j : Fin g.D.N, ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ↥(FrozenSubspace w p)) (r : ℝ),
      CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (w.fld p ξ.1) j)
        (g.nodeFrame j (w.fld p ξ.1 (g.c.pair p j 0))) r →
      r ≤ C * (srcNorm A.dummyData g.D.k (A.srcMap w ξ)) ^ 2 := by
    intro j
    by_cases hj : p.1 j = 0
    · exact end_piece_bound w hg hp hsp j hj
    · obtain ⟨C, hC, hbd⟩ := neck_piece_bound w hg hp hsp j hj
      refine ⟨C, hC, fun ξ r hCyl => ?_⟩
      have h1 := hbd ξ r hCyl
      have hNp0 : 0 ≤ A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 :=
        core_norm_nonneg g.D.k (A.srcMap w ξ).1
      have hNp_le := puncturedSobolevNorm_le_srcNorm A.dummyData g.D.k (A.srcMap w ξ)
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNp0 hNp_le 2) hC)
  choose C_node hC_node_nn hC_node_bd using hnode_bd
  let K : ℝ := (g.c.m : ℝ) * (2 : ℝ) ^ (g.D.k + 1) + ∑ j : Fin g.D.N, C_node j
  have hK_nn : 0 ≤ K := add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hC_node_nn j)
  let C₁ : ℝ := 1 / (Real.sqrt K + 1)
  have hden_pos : 0 < Real.sqrt K + 1 := by linarith [Real.sqrt_nonneg K]
  refine ⟨C₁, div_pos one_pos hden_pos, fun ξ => ?_⟩
  set N_src := srcNorm A.dummyData g.D.k (A.srcMap w ξ)
  have hN_src0 : 0 ≤ N_src :=
    (core_norm_nonneg g.D.k (A.srcMap w ξ).1).trans
      (puncturedSobolevNorm_le_srcNorm A.dummyData g.D.k (A.srcMap w ξ))
  have hsq : ‖ξ.1‖ ^ 2 ≤ K * N_src ^ 2 := by
    obtain ⟨_, a, b, ha, hb, heq⟩ := hsp.2.2.1 ξ.1
    have hcoeff : w.coeff p ξ.1 = 0 := ξ.2.1
    rw [hcoeff, norm_zero, zero_pow (by norm_num), zero_add] at heq
    have ha_le : ∑ i : Fin g.c.m, a i ≤ ((g.c.m : ℝ) * (2 : ℝ) ^ (g.D.k + 1)) * N_src ^ 2 := by
      have h1 : ∀ i : Fin g.c.m, a i ≤ (2 : ℝ) ^ (g.D.k + 1) * N_src ^ 2 := fun i => by
        have hci := (core_isChartSobolevVec_and_bound w hg hp ξ i (ha i)).2
        have hNp0 : 0 ≤ A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1 :=
          core_norm_nonneg g.D.k (A.srcMap w ξ).1
        have hNp_le := puncturedSobolevNorm_le_srcNorm A.dummyData g.D.k (A.srcMap w ξ)
        exact hci.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNp0 hNp_le 2) (by positivity))
      calc ∑ i : Fin g.c.m, a i
          ≤ ∑ _i : Fin g.c.m, (2 : ℝ) ^ (g.D.k + 1) * N_src ^ 2 := Finset.sum_le_sum fun i _ => h1 i
        _ = (g.c.m : ℝ) * ((2 : ℝ) ^ (g.D.k + 1) * N_src ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ((g.c.m : ℝ) * (2 : ℝ) ^ (g.D.k + 1)) * N_src ^ 2 := by ring
    have hb_le : ∑ j : Fin g.D.N, b j ≤ (∑ j : Fin g.D.N, C_node j) * N_src ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hC_node_bd j ξ (b j) (hb j)
    rw [heq]
    dsimp [K]
    linarith
  have hnorm_le : ‖ξ.1‖ ≤ Real.sqrt K * N_src := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg ξ.1), Real.sqrt_mul hK_nn, Real.sqrt_sq hN_src0] at h1
    exact h1
  have hnorm_le' : ‖ξ.1‖ ≤ (Real.sqrt K + 1) * N_src := by nlinarith
  dsimp [C₁]
  rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Basic
