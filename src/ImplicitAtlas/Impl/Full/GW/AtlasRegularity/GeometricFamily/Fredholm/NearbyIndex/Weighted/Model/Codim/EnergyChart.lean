import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.EnergyChartUtil
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Sources

/-!
# Local Sobolev Regularity in Model Charts

Proves local continuity and `W^{k,2}` regularity of the reconstructed field `v` from
`Field.lean` on every end strip and every chart of `modelChartSystem` at regular points.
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
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded (sobolevVec_add)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (end_ball)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {p : g.D.P}

lemma endStrip_local_sobolev (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {v : g.Field p} {ρ : NodeEnd g p → PlaneCoord → I.R}
    (hρ : ∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e)
    (hv_end : ∀ (e : NodeEnd g p) (y : PlaneCoord),
      y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
      g.neckField p v e.1.1 e.1.2 y = s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y)
    (e : NodeEnd g p) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) :
    ∃ r > 0, closedBall y₀ r ⊆ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
      ContinuousOn (g.neckField p v e.1.1 e.1.2) (ball y₀ r) ∧
      IsChartSobolevVec (ball y₀ r) g.D.k 2 (g.neckField p v e.1.1 e.1.2) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  have hstrip_open : IsOpen (D.endData e).region.strip :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  obtain ⟨r, hr, hcb⟩ := (Metric.nhds_basis_closedBall (x := y₀)).mem_iff.mp (hstrip_open.mem_nhds hy₀)
  have hsub : ball y₀ r ⊆ (D.endData e).region.strip := ball_subset_closedBall.trans hcb
  have hk1 : 1 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  obtain ⟨_, _, hend⟩ := end_ball (D := D) e hk1 hcb
  have hρ_ball : IsChartSobolevVec (ball y₀ r) g.D.k 2 (ρ e) :=
    isChartSobolevVec_congr_ae isOpen_ball (hend (s.2.2 e) (hs.2.2.1 e)).1
      (ae_restrict_of_ae_restrict_of_subset hsub (hρ e).2)
  let M : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
    fun y => Real.exp (-g.D.δ * (y 1 - 1)) • (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ)
  have hM : ∀ m : ℕ, ContDiffOn ℝ m (fun y i j => M y i j) univ := fun m =>
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
      have hexp : ContDiffOn ℝ m (fun y : PlaneCoord => Real.exp (-g.D.δ * (y 1 - 1))) univ :=
        (contDiffOn_const.mul (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffOn).sub
          contDiffOn_const)).exp
      by_cases hij : i = j
      · subst hij; simpa [M] using hexp
      · simpa [M, hij] using (contDiffOn_const : ContDiffOn ℝ m (fun _ : PlaneCoord => (0 : ℝ)) univ)
  have hrc : IsChartRelCompact (ball y₀ r) univ :=
    ⟨(isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      subset_univ _⟩
  obtain ⟨_, _, hmul⟩ := matrixMultiplier (G.UnitFrame (I := I)) univ isOpen_univ M hM g.D.k 2
    ⟨by norm_num, by norm_num⟩ (ball y₀ r) isOpen_ball hrc
  have hsmul : IsChartSobolevVec (ball y₀ r) g.D.k 2
      (fun y => Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y) := by
    have h1 := (hmul (ρ e) hρ_ball).1
    have heq : (fun y => (M y).mulVec (ρ e y)) = fun y => Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y := by
      funext y; ext i; simp [M, Matrix.mulVec, dotProduct, Matrix.one_apply]
    rwa [heq] at h1
  have hadd := sobolevVec_add isOpen_ball (isChartSobolevVec_const_ball g.D.k y₀ r (s.2.1 e)) hsmul
  refine ⟨r, hr, hcb, ?_, ?_⟩
  · have hcont_rhs : ContinuousOn (fun y => s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y) (ball y₀ r) :=
      continuousOn_const.add
        ((Real.continuousOn_exp.comp
          (continuousOn_const.mul (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn).sub
            continuousOn_const)) (mapsTo_univ _ _)).smul ((hρ e).1.mono hsub))
    exact hcont_rhs.congr fun y hy => hv_end e y (hsub hy)
  · exact isChartSobolevVec_congr_ae isOpen_ball hadd
      ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy => (hv_end e y (hsub hy)).symm)

lemma modelChart_local_sobolev (hg : g.Good) (hp : p ∈ g.D.Ω)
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
    (a : ModelChart g p) {z₀ : PlaneCoord}
    (hz₀ : z₀ ∈ ((modelWeightedAtlasData hg hp).S.chart a).target)
    (hreg : ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm z₀)).val ∈ g.D.reg) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧
      W ⊆ ((modelWeightedAtlasData hg hp).S.chart a).target ∧
      ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y)))) W ∧
      IsChartSobolevVec W g.D.k 2 (fun y => (modelWeightedAtlasData hg hp).srcTriv a
          (((modelWeightedAtlasData hg hp).S.chart a).symm y)
          (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y)))) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  let F : ModelChart g p → PlaneCoord → I.R := fun c z =>
    A.srcTriv c ((A.S.chart c).symm z) (v ((g.D.norm p).ν ((A.S.chart c).symm z)))
  have transfer : ∀ (b : ModelChart g p) (V : Set PlaneCoord),
      IsOpen V → z₀ ∈ A.S.overlap a b → A.S.change a b z₀ ∈ V →
      V ⊆ (A.S.chart b).target → ContinuousOn (F b) V → IsChartSobolevVec V g.D.k 2 (F b) →
      ∃ W : Set PlaneCoord, IsOpen W ∧ z₀ ∈ W ∧ W ⊆ (A.S.chart a).target ∧
        ContinuousOn (F a) W ∧ IsChartSobolevVec W g.D.k 2 (F a) := by
    intro b V hV hz_ov hch_V hV_tgt hFb_c hFb_s
    have hch_sm : ∀ r : ℕ, ContDiffOn ℝ r (A.S.change a b) (A.S.overlap a b) :=
      fun r => A.smoothAtlas r a b
    have hch_inv_sm : ∀ r : ℕ, ContDiffOn ℝ r (A.S.change b a) (A.S.overlap b a) :=
      fun r => A.smoothAtlas r b a
    have hmaps_ov : MapsTo (A.S.change a b) (A.S.overlap a b) (A.S.overlap b a) := fun z hz =>
      let hz2 : (A.S.chart a).symm z ∈ (A.S.chart b).source := hz.2
      ⟨(A.S.chart b).map_source hz2, by
        change (A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z)) ∈ (A.S.chart a).source
        rw [(A.S.chart b).left_inv hz2]; exact (A.S.chart a).map_target hz.1⟩
    have hmaps_ov' : MapsTo (A.S.change b a) (A.S.overlap b a) (A.S.overlap a b) := fun w hw =>
      let hw2 : (A.S.chart b).symm w ∈ (A.S.chart a).source := hw.2
      ⟨(A.S.chart a).map_source hw2, by
        change (A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w)) ∈ (A.S.chart b).source
        rw [(A.S.chart a).left_inv hw2]; exact (A.S.chart b).map_target hw.1⟩
    have hleft_ov : LeftInvOn (A.S.change b a) (A.S.change a b) (A.S.overlap a b) := fun z hz => by
      have hz2 : (A.S.chart a).symm z ∈ (A.S.chart b).source := hz.2
      change (A.S.chart a) ((A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z))) = z
      rw [(A.S.chart b).left_inv hz2, (A.S.chart a).right_inv hz.1]
    have hright_ov : LeftInvOn (A.S.change a b) (A.S.change b a) (A.S.overlap b a) := fun w hw => by
      have hw2 : (A.S.chart b).symm w ∈ (A.S.chart a).source := hw.2
      change (A.S.chart b) ((A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w))) = w
      rw [(A.S.chart a).left_inv hw2, (A.S.chart b).right_inv hw.1]
    let U : Set PlaneCoord := A.S.overlap a b ∩ (A.S.change a b) ⁻¹' V
    have hU_open : IsOpen U := (hch_sm 0).continuousOn.isOpen_inter_preimage (A.openOverlaps a b) hV
    have hU_sub : U ⊆ A.S.overlap a b := inter_subset_left
    have him_U : A.S.change a b '' U = A.S.overlap b a ∩ V := by
      apply Subset.antisymm
      · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact ⟨hmaps_ov hz1, hz2⟩
      · rintro w ⟨hw1, hw2⟩
        exact ⟨A.S.change b a w, ⟨hmaps_ov' hw1, by show A.S.change a b (A.S.change b a w) ∈ V; rw [hright_ov hw1]; exact hw2⟩,
          hright_ov hw1⟩
    have hinv_U : HasSmoothChartInverse U (A.S.change a b) := by
      rw [HasSmoothChartInverse, him_U]
      exact ⟨(A.openOverlaps b a).inter hV, A.S.change b a,
        fun r => (hch_inv_sm r).mono inter_subset_left, hleft_ov.mono hU_sub⟩
    let M : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
      fun z => A.src.trans b a ((A.S.chart a).symm z)
    have hM_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun z i j => M z i j) U := fun r =>
      ((A.smoothSrc r b a).comp ((hch_sm r).mono hU_sub) (hmaps_ov.mono_left hU_sub)).congr fun z hz => by
        have hz2 : (A.S.chart a).symm z ∈ (A.S.chart b).source := (hU_sub hz).2
        change A.src.trans b a ((A.S.chart a).symm z) =
          A.src.trans b a ((A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z)))
        rw [(A.S.chart b).left_inv hz2]
    have heq : EqOn (F a) (fun z => (M z).mulVec (F b (A.S.change a b z))) U := fun z hz => by
      have hz2 : (A.S.chart a).symm z ∈ (A.S.chart b).source := (hU_sub hz).2
      have hsymm : (A.S.chart b).symm (A.S.change a b z) = (A.S.chart a).symm z :=
        (A.S.chart b).left_inv hz2
      change A.srcTriv a ((A.S.chart a).symm z) _ =
        (A.src.trans b a ((A.S.chart a).symm z)).mulVec
          (A.srcTriv b ((A.S.chart b).symm (A.S.change a b z)) _)
      rw [hsymm]
      exact A.srcTriv_trans b a ((A.S.chart a).symm z) hz2 ((A.S.chart a).map_target (hU_sub hz).1) _
    obtain ⟨W, hW, hzW, hWU, hFc, hFs⟩ := local_pullback_mul hU_open hV ⟨hz_ov, hch_V⟩
      (fun r => (hch_sm r).mono hU_sub) (fun _ hz => hz.2) hinv_U hM_sm hFb_c hFb_s heq
    exact ⟨W, hW, hzW, hWU.trans (hU_sub.trans fun _ hz => hz.1), hFc, hFs⟩
  set x₀ := (A.S.chart a).symm z₀
  by_cases hx_core : x₀ ∈ D.coreSurf
  · obtain ⟨b, hx₀_src_b, hb_core⟩ := A.S.core_cover x₀
    have hw₀ : A.S.change a b z₀ ∈ D.puncturedCore b :=
      ⟨hb_core, by
        change (A.S.chart b).symm ((A.S.chart b) x₀) ∉ D.excisedSurf
        rw [(A.S.chart b).left_inv hx₀_src_b]; exact hx_core⟩
    have hFb_s : IsChartSobolevVec (D.puncturedCore b) g.D.k 2 (F b) :=
      isChartSobolevVec_congr_ae (isOpen_puncturedCore_model hg hp b) (hs.1.2 b) (hcore b).2
    exact transfer b (D.puncturedCore b) (isOpen_puncturedCore_model hg hp b)
      ⟨hz₀, hx₀_src_b⟩ hw₀ (fun _ hw => (subset_closure.trans (A.S.relCompact_core b).2) hw.1)
      (hcore b).1 hFb_s
  · have hx_exc : x₀ ∈ D.excisedSurf := not_not.mp hx_core
    obtain ⟨e, w₀, hw₀_exc, hwb_e⟩ := mem_iUnion.mp hx_exc
    let eIdx : ModelChart g p := .inr (.inl e)
    have hw₀_tgt : w₀ ∈ (A.S.chart eIdx).target := (D.endData e).excised_sub hw₀_exc
    have hx₀_src_e : x₀ ∈ (A.S.chart eIdx).source := hwb_e ▸ (A.S.chart eIdx).map_target hw₀_tgt
    have hx₀_reg' : ((g.D.norm p).ν ((A.S.chart (A.endGeom e).chartIdx).symm w₀)).val ∈ g.D.reg := by
      change ((g.D.norm p).ν ((D.S.chart (D.endData e).chartIdx).symm w₀)).val ∈ g.D.reg
      rw [hwb_e]; exact hreg
    obtain ⟨y₀, hy₀_strip, hy₀_eq⟩ := A.excised_subset_end e w₀ hw₀_exc hx₀_reg'
    have hpos₀ : 0 < y₀ 1 := by linarith [show 1 < y₀ 1 from hy₀_strip]
    have hend_tgt : endToDisc y₀ ∈ (A.S.chart eIdx).target := by
      change endToDisc y₀ ∈ Metric.ball (0 : PlaneCoord) 1
      rw [Metric.mem_ball, dist_zero_right, ← norm_planeToC, planeToC_endToDisc_eq_exp,
        Complex.norm_eq_abs, Complex.abs_exp]
      exact Real.exp_lt_one_iff.mpr (by rw [endExpArg_re]; nlinarith [Real.pi_pos])
    have hw₀_eq : w₀ = endToDisc y₀ := by
      have hsymm : (A.S.chart eIdx).symm w₀ = (A.S.chart eIdx).symm (endToDisc y₀) := by
        rw [show (A.S.chart eIdx).symm w₀ = g.c.cyl p e.1.1 e.1.2 y₀ from hy₀_eq]
        exact (nodeDiscMap_endToDisc hg hp e hpos₀).symm
      have h := congrArg (A.S.chart eIdx) hsymm
      rwa [(A.S.chart eIdx).right_inv hw₀_tgt, (A.S.chart eIdx).right_inv hend_tgt] at h
    obtain ⟨r, hr, hcb, hneck_c, hneck_s⟩ := endStrip_local_sobolev hg hp hs hρ hv_end e hy₀_strip
    obtain ⟨U₁, V₁, Ψ, hU₁, hy₀U₁, hV₁, hw₀V₁, hmaps₁, hmaps₂, hleft₁, hright₁, hΨ_sm, _, _⟩ :=
      endToDisc_local_inverse y₀
    let V₂ : Set PlaneCoord := (V₁ ∩ Ψ ⁻¹' (ball y₀ r)) ∩ (A.S.chart eIdx).target
    have hV₂_open : IsOpen V₂ :=
      ((hΨ_sm 0).continuousOn.isOpen_inter_preimage hV₁ isOpen_ball).inter
        (modelChart_isOpen_target hg hp eIdx)
    have hw₀V₂ : w₀ ∈ V₂ :=
      ⟨⟨hw₀_eq ▸ hw₀V₁, by show Ψ w₀ ∈ ball y₀ r; rw [hw₀_eq, hleft₁ hy₀U₁]; exact mem_ball_self hr⟩,
        hw₀_tgt⟩
    have him_V₂ : Ψ '' V₂ = U₁ ∩ ball y₀ r ∩ endToDisc ⁻¹' (A.S.chart eIdx).target := by
      apply Subset.antisymm
      · rintro _ ⟨z, ⟨⟨hz1, hz2⟩, hz3⟩, rfl⟩
        exact ⟨⟨hmaps₂ hz1, hz2⟩, by show endToDisc (Ψ z) ∈ (A.S.chart eIdx).target; rw [hright₁ hz1]; exact hz3⟩
      · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
        exact ⟨endToDisc y, ⟨⟨hmaps₁ hy1, by show Ψ (endToDisc y) ∈ ball y₀ r; rw [hleft₁ hy1]; exact hy2⟩, hy3⟩,
          hleft₁ hy1⟩
    have hinv_V₂ : HasSmoothChartInverse V₂ Ψ := by
      rw [HasSmoothChartInverse, him_V₂]
      refine ⟨(hU₁.inter isOpen_ball).inter
        ((modelChart_isOpen_target hg hp eIdx).preimage endToDisc_contDiff.continuous),
        endToDisc, fun m => endToDisc_contDiff.contDiffOn.of_le (by exact_mod_cast le_top),
        hright₁.mono (inter_subset_left.trans inter_subset_left)⟩
    let M₁ : PlaneCoord → Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ := fun _ => 1
    have hM₁ : ∀ m : ℕ, ContDiffOn ℝ m (fun z i j => M₁ z i j) V₂ := fun _ =>
      contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => contDiffOn_const
    have heq_e : EqOn (F eIdx) (fun z => (M₁ z).mulVec (g.neckField p v e.1.1 e.1.2 (Ψ z))) V₂ := by
      intro z hz; dsimp only [M₁]; rw [Matrix.one_mulVec]
      have hpos : 0 < (Ψ z) 1 := by
        linarith [show 1 < (Ψ z) 1 from (ball_subset_closedBall.trans hcb hz.1.2)]
      have hmap : (A.S.chart eIdx).symm z = g.c.cyl p e.1.1 e.1.2 (Ψ z) := by
        calc (A.S.chart eIdx).symm z
            = nodeDiscMap hg hp e (endToDisc (Ψ z)) := by rw [hright₁ hz.1.1]; rfl
          _ = g.c.cyl p e.1.1 e.1.2 (Ψ z) := nodeDiscMap_endToDisc hg hp e hpos
      change A.srcTriv eIdx ((A.S.chart eIdx).symm z) _ = _
      rw [hmap]; rfl
    have hΨ_V₂ : ∀ m : ℕ, ContDiffOn ℝ m Ψ V₂ :=
      fun m => (hΨ_sm m).mono (inter_subset_left.trans inter_subset_left)
    have hmaps_V₂ : MapsTo Ψ V₂ (ball y₀ r) := fun _ hz => hz.1.2
    obtain ⟨W_e, hW_e, hw₀W_e, hW_e_sub, hFe_c, hFe_s⟩ :=
      local_pullback_mul (ι := G.UnitFrame (I := I)) (U := V₂) (V := ball y₀ r) (z₀ := w₀)
        (Φ := Ψ) (M := M₁) (f := F eIdx) (g := g.neckField p v e.1.1 e.1.2)
        hV₂_open isOpen_ball hw₀V₂ hΨ_V₂ hmaps_V₂ hinv_V₂ hM₁ hneck_c hneck_s heq_e
    have hch_eq : A.S.change a eIdx z₀ = w₀ := by
      have hwb' : (A.S.chart eIdx).symm w₀ = x₀ := by
        have hidx : (D.endData e).chartIdx = eIdx := rfl
        have hS : D.S = A.S := rfl
        exact hS ▸ hidx ▸ hwb_e
      change (A.S.chart eIdx) x₀ = w₀
      rw [← hwb', (A.S.chart eIdx).right_inv hw₀_tgt]
    have hFe_c' : ContinuousOn (F eIdx) W_e := hFe_c
    have hFe_s' : IsChartSobolevVec W_e g.D.k 2 (F eIdx) := hFe_s
    exact transfer eIdx W_e hW_e ⟨hz₀, hx₀_src_e⟩ (hch_eq.symm ▸ hw₀W_e)
      (hW_e_sub.trans inter_subset_right) hFe_c' hFe_s'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
