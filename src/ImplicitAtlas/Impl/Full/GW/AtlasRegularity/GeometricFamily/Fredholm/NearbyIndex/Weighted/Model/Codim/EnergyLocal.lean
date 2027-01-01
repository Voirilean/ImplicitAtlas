import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.Basic

/-!
# Local Sobolev Regularity on `inner` and `buffer`

Pulls back `modelChart_local_sobolev` via `endToDisc` to every `inner g p c`, and then via
`LocalChanges g p` to every `buffer g p a`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (isChartSobolevVec_restrict)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
  (viewed LocalChanges)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {p : g.D.P}

private lemma pullback_endToDisc {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {S V : Set PlaneCoord} {z₀ : PlaneCoord}
    (hS : IsOpen S) (hz₀ : z₀ ∈ S) (hV : IsOpen V) (hzV : endToDisc z₀ ∈ V)
    {f g : PlaneCoord → ι → ℝ}
    (hg_c : ContinuousOn g V) (hg_s : IsChartSobolevVec V k 2 g)
    (heq : ∀ y ∈ S, endToDisc y ∈ V → f y = g (endToDisc y)) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ S ∧
      ContinuousOn f W ∧ IsChartSobolevVec W k 2 f := by
  obtain ⟨U₁, V₁, Ψ, hU₁, hzU₁, hV₁, _, hmaps₁, hmaps₂, hleft₁, hright₁, hΨ_sm, _, _⟩ :=
    endToDisc_local_inverse z₀
  let U : Set PlaneCoord := U₁ ∩ S ∩ endToDisc ⁻¹' V
  have hU_open : IsOpen U := (hU₁.inter hS).inter (hV.preimage endToDisc_contDiff.continuous)
  have him_U : endToDisc '' U = (V₁ ∩ Ψ ⁻¹' S) ∩ V := by
    apply Subset.antisymm
    · rintro _ ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, rfl⟩
      exact ⟨⟨hmaps₁ hy1, by show Ψ (endToDisc y) ∈ S; rw [hleft₁ hy1]; exact hy2⟩, hy3⟩
    · rintro w ⟨⟨hw1, hw2⟩, hw3⟩
      exact ⟨Ψ w, ⟨⟨hmaps₂ hw1, hw2⟩, by show endToDisc (Ψ w) ∈ V; rw [hright₁ hw1]; exact hw3⟩,
        hright₁ hw1⟩
  have hinv_U : HasSmoothChartInverse U endToDisc := by
    rw [HasSmoothChartInverse, him_U]
    exact ⟨((hΨ_sm 0).continuousOn.isOpen_inter_preimage hV₁ hS).inter hV, Ψ,
      fun r => (hΨ_sm r).mono (inter_subset_left.trans inter_subset_left),
      hleft₁.mono (inter_subset_left.trans inter_subset_left)⟩
  obtain ⟨W, hW, hzW, hWU, hfc, hfs⟩ := local_pullback_mul (f := f) (M := fun _ => (1 : Matrix ι ι ℝ))
    hU_open hV ⟨⟨hzU₁, hz₀⟩, hzV⟩
    (fun r => endToDisc_contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
    (fun _ hy => hy.2) hinv_U
    (fun _ => contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => contDiffOn_const)
    hg_c hg_s (fun y hy => by dsimp only; rw [Matrix.one_mulVec]; exact heq y hy.1.2 hy.2)
  exact ⟨W, hW, hzW, hWU.trans (inter_subset_left.trans inter_subset_right), hfc, hfs⟩

lemma viewed_inner_local_sobolev (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {v : g.Field p} {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e)
    (hcore : ∀ a : ModelChart g p,
      ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y))))
        ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) ∧
      s.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)]
        (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y)))))
    (hv_end : ∀ (e : NodeEnd g p) (y : PlaneCoord),
      y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
      g.neckField p v e.1.1 e.1.2 y = s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y)
    (c : Patch g) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ inner g p c) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ inner g p c ∧
      ContinuousOn (viewed g p v c) W ∧ IsChartSobolevVec W g.D.k 2 (viewed g p v c) := by
  let A := modelWeightedAtlasData hg hp
  rcases c with l | ⟨j, b⟩
  · have hz₀_tgt : z₀ ∈ (A.S.chart (.inl l)).target := Metric.ball_subset_ball (by norm_num) hz₀
    have hreg : ((g.D.norm p).ν ((A.S.chart (.inl l)).symm z₀)).val ∈ g.D.reg := by
      have := ((hg.2.1.2 p hp).2.2.2.1 l).2 z₀ hz₀_tgt |>.1
      simpa [A, modelWeightedAtlasData, modelChartSystem, modelChart, coreDiskChart] using this
    obtain ⟨W, hW, hzW, _, hFc, hFs⟩ :=
      modelChart_local_sobolev hg hp hs hρ hcore hv_end (.inl l) hz₀_tgt hreg
    refine ⟨W ∩ inner g p (.inl l), hW.inter Metric.isOpen_ball, ⟨hzW, hz₀⟩, inter_subset_right, ?_, ?_⟩
    · exact (hFc.mono inter_subset_left).congr fun z hz => by
        have hch : (A.S.chart (.inl l)) ((A.S.chart (.inl l)).symm z) = z :=
          (A.S.chart (.inl l)).right_inv (Metric.ball_subset_ball (by norm_num) hz.2)
        change g.frame l z _ = g.frame l ((A.S.chart (.inl l)) ((A.S.chart (.inl l)).symm z)) _
        rw [hch]; rfl
    · refine isChartSobolevVec_congr_ae (hW.inter Metric.isOpen_ball)
        (isChartSobolevVec_restrict W _ (hW.inter Metric.isOpen_ball) inter_subset_left g.D.k 2 hFs)
        ((ae_restrict_mem (hW.inter Metric.isOpen_ball).measurableSet).mono fun z hz => ?_)
      have hch : (A.S.chart (.inl l)) ((A.S.chart (.inl l)).symm z) = z :=
        (A.S.chart (.inl l)).right_inv (Metric.ball_subset_ball (by norm_num) hz.2)
      change g.frame l ((A.S.chart (.inl l)) ((A.S.chart (.inl l)).symm z)) _ = g.frame l z _
      rw [hch]; rfl
  · by_cases hj : p.1 j = 0
    · let e : NodeEnd g p := ⟨(j, b), hj⟩
      have hpos : 0 < z₀ 1 := hz₀.2.1
      have hdisc : endToDisc z₀ ∈ (A.S.chart (.inr (.inl e))).target := by
        change endToDisc z₀ ∈ disk 1
        simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc, Real.exp_lt_one_iff]
        linarith
      have hreg : ((g.D.norm p).ν ((A.S.chart (.inr (.inl e))).symm (endToDisc z₀))).val ∈ g.D.reg := by
        rw [show (A.S.chart (.inr (.inl e))).symm (endToDisc z₀) = g.c.cyl p j b z₀ from
          nodeDiscMap_endToDisc hg hp e hpos]
        exact ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 z₀ ⟨by linarith, Or.inl hj⟩).2.1
      obtain ⟨V, hV, hzV, _, hFc, hFs⟩ :=
        modelChart_local_sobolev hg hp hs hρ hcore hv_end (.inr (.inl e)) hdisc hreg
      have hS_open : IsOpen (AtlasFamilyFibresPieces.inner g p (.inr (j, b))) := by
        have : AtlasFamilyFibresPieces.inner g p (.inr (j, b)) = {y : PlaneCoord | 0 < y 1} := by
          ext y; simp [AtlasFamilyFibresPieces.inner, hj]
        rw [this]
        exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      exact pullback_endToDisc hS_open hz₀ hV hzV hFc hFs fun y hy _ => by
        have hmap : (A.S.chart (.inr (.inl e))).symm (endToDisc y) = g.c.cyl p j b y :=
          nodeDiscMap_endToDisc hg hp e hy.2.1
        change _ = A.srcTriv (.inr (.inl e)) ((A.S.chart (.inr (.inl e))).symm (endToDisc y)) _
        rw [hmap]; rfl
    · have hb : b = true := hz₀.1.resolve_left hj
      subst hb
      let j' : {j : Fin g.D.N // p.1 j ≠ 0} := ⟨j, hj⟩
      have hpos : 0 < z₀ 1 := hz₀.2.1
      have hlt : z₀ 1 < 6 * length (p.1 j) := hz₀.2.2.resolve_left hj
      have hdisc : endToDisc z₀ ∈ (A.S.chart (.inr (.inr j'))).target := by
        change ‖p.1 j‖ < ‖endToDisc z₀‖ ∧ ‖endToDisc z₀‖ < 1
        rw [norm_endToDisc]
        refine ⟨?_, Real.exp_lt_one_iff.mpr (by linarith)⟩
        have hlen : -(6 * length (p.1 j)) = Real.log ‖p.1 j‖ := by
          unfold length; ring
        rw [← Real.exp_log (norm_pos_iff.mpr hj), ← hlen, Real.exp_lt_exp]
        linarith
      have hreg : ((g.D.norm p).ν ((A.S.chart (.inr (.inr j'))).symm (endToDisc z₀))).val ∈ g.D.reg := by
        rw [show (A.S.chart (.inr (.inr j'))).symm (endToDisc z₀) = g.c.cyl p j true z₀ from
          neckAnnulusMap_endToDisc hg hp j' hpos hlt]
        exact ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 z₀ ⟨by linarith, Or.inr (by linarith)⟩).2.1
      obtain ⟨V, hV, hzV, _, hFc, hFs⟩ :=
        modelChart_local_sobolev hg hp hs hρ hcore hv_end (.inr (.inr j')) hdisc hreg
      have hS_open : IsOpen (AtlasFamilyFibresPieces.inner g p (.inr (j, true))) := by
        have : AtlasFamilyFibresPieces.inner g p (.inr (j, true)) =
            {y : PlaneCoord | 0 < y 1 ∧ y 1 < 6 * length (p.1 j)} := by
          ext y; simp [AtlasFamilyFibresPieces.inner, hj]
        rw [this]
        exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
      exact pullback_endToDisc hS_open hz₀ hV hzV hFc hFs fun y hy _ => by
        have hmap : (A.S.chart (.inr (.inr j'))).symm (endToDisc y) = g.c.cyl p j true y :=
          neckAnnulusMap_endToDisc hg hp j' hy.2.1 (hy.2.2.resolve_left hj)
        change _ = A.srcTriv (.inr (.inr j')) ((A.S.chart (.inr (.inr j'))).symm (endToDisc y)) _
        rw [hmap]; rfl

lemma viewed_buffer_local_sobolev (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {v : g.Field p} {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e)
    (hcore : ∀ a : ModelChart g p,
      ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y))))
        ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) ∧
      s.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)]
        (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y)))))
    (hv_end : ∀ (e : NodeEnd g p) (y : PlaneCoord),
      y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
      g.neckField p v e.1.1 e.1.2 y = s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y)
    (hc : LocalChanges g p) (a : Patch g) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ buffer g p a) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧
      ContinuousOn (viewed g p v a) W ∧ IsChartSobolevVec W g.D.k 2 (viewed g p v a) := by
  obtain ⟨b, W₀, V₀, Φ, Ψ, M, hz₀W₀, hV₀, htr, hM, _, hcompat⟩ := hc a z₀ hz₀
  obtain ⟨hW₀, hV₀_open, hmaps_Φ, hmaps_Ψ, hleft, hright, hΦ_sm, hΨ_sm⟩ := htr
  obtain ⟨V₁, hV₁, hΦz₀, _, hgc, hgs⟩ :=
    viewed_inner_local_sobolev hg hp hs hρ hcore hv_end b (hV₀ (hmaps_Φ hz₀W₀))
  let U : Set PlaneCoord := W₀ ∩ Φ ⁻¹' V₁
  have hU_open : IsOpen U := hΦ_sm.continuousOn.isOpen_inter_preimage hW₀ hV₁
  have him_U : Φ '' U = V₀ ∩ V₁ := by
    apply Subset.antisymm
    · rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩; exact ⟨hmaps_Φ hy1, hy2⟩
    · rintro w ⟨hw1, hw2⟩
      exact ⟨Ψ w, ⟨hmaps_Ψ hw1, by show Φ (Ψ w) ∈ V₁; rw [hright hw1]; exact hw2⟩, hright hw1⟩
  have hinv_U : HasSmoothChartInverse U Φ := by
    rw [HasSmoothChartInverse, him_U]
    exact ⟨hV₀_open.inter hV₁, Ψ,
      fun r => (hΨ_sm.mono inter_subset_left).of_le (by exact_mod_cast le_top),
      hleft.mono inter_subset_left⟩
  have heq : EqOn (viewed g p v a) (fun y => (M y).mulVec (viewed g p v b (Φ y))) U := by
    intro y hy
    obtain ⟨hlift, hfr, _⟩ := hcompat y hy.1
    change frame g p a y (v ((g.D.norm p).ν (lift g p a y))) =
      (M y).mulVec (frame g p b (Φ y) (v ((g.D.norm p).ν (lift g p b (Φ y)))))
    rw [hlift]
    exact hfr _
  obtain ⟨W, hW, hzW, _, hfc, hfs⟩ := local_pullback_mul hU_open hV₁ ⟨hz₀W₀, hΦz₀⟩
    (fun r => (hΦ_sm.mono inter_subset_left).of_le (by exact_mod_cast le_top))
    (fun _ hy => hy.2) hinv_U
    (fun r => (hM.mono inter_subset_left).of_le (by exact_mod_cast le_top))
    hgc hgs heq
  exact ⟨W, hW, hzW, hfc, hfs⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
