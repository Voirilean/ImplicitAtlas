import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim.FieldLocal

/-!
# Global Geometric Field Assembly `reconstruct_field`

Assembles the local core representative `coreVal` and the `1`-periodic end remainders `ρ`
into a genuine field `v : g.Field p` satisfying all chart, end, node, tip, and point constraints.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {p : g.D.P}

lemma reconstruct_field {w : W g} (hg : g.Good) (hp : p ∈ g.D.Ω)
    {s : SrcTuple (modelWeightedAtlasData hg hp).dummyData}
    (hs : s ∈ srcSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    (hnode : ∀ j : {j : Fin g.D.N // p.1 j = 0},
      s.2.1 ⟨(j.1, true), j.2⟩ = s.2.1 ⟨(j.1, false), j.2⟩)
    (htip : ∀ i : Fin g.D.S.stab.ℓ, ∃ l : Fin g.c.m,
      ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
      g.c.pos p l z = g.tip p i ∧
      ∃ v : I.V, v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i)) ∧
        IsPointValue (modelWeightedAtlasData hg hp).S s.1 (.inl l) (g.c.patch p l z)
          (g.frame l z v))
    (hpt : ∀ i : Fin I.r, ∃ l : Fin g.c.m,
      ∃ z ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl l),
      g.c.pos p l z = w.pts p 0 i ∧
      IsPointValue (modelWeightedAtlasData hg hp).S s.1 (.inl l) (g.c.patch p l z) 0) :
    ∃ (v : g.Field p) (ρ : NodeEnd g p → PlaneCoord → I.R),
      (∀ e, ContinuousOn (ρ e) ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip ∧
        s.2.2 e =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip] ρ e ∧
        ∀ (m : ℤ) (y : PlaneCoord),
          y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
          ρ e (y + (m : ℝ) • planeDir 0) = ρ e y) ∧
      (∀ a : ModelChart g p,
        ContinuousOn (fun y => (modelWeightedAtlasData hg hp).srcTriv a
            (((modelWeightedAtlasData hg hp).S.chart a).symm y)
            (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y))))
          ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) ∧
        s.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)]
          (fun y => (modelWeightedAtlasData hg hp).srcTriv a
            (((modelWeightedAtlasData hg hp).S.chart a).symm y)
            (v ((g.D.norm p).ν (((modelWeightedAtlasData hg hp).S.chart a).symm y))))) ∧
      (∀ (e : NodeEnd g p) (y : PlaneCoord),
        y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip →
        g.neckField p v e.1.1 e.1.2 y = s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y) ∧
      (∀ e : NodeEnd g p, g.nodeFrame e.1.1 (v (g.c.pair p e.1.1 0)) = s.2.1 e) ∧
      (∀ i : Fin g.D.S.stab.ℓ, v (g.tip p i) ∈ g.D.S.stab.D.tangent (g.u p (g.tip p i))) ∧
      (∀ i : Fin I.r, v (w.pts p 0 i) = 0) := by
  classical
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  obtain ⟨coreVal, hcore_pv, hcore_ca⟩ := exists_coreVal hg hp hs
  choose ρ hρc hρae hρper using fun e : NodeEnd g p => exists_endRem hg hp hs e
  -- Helper: linear equiv and value on an end strip `1 < y 1`
  let endEquiv (e : NodeEnd g p) (y : PlaneCoord) : I.V ≃ₗ[ℝ] I.R :=
    (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1)).trans (g.nodeFrame e.1.1)
  let endVal (e : NodeEnd g p) (y : PlaneCoord) : I.V :=
    (endEquiv e y).symm (s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y)
  have hendVal_well : ∀ (e : NodeEnd g p) {y₁ y₂ : PlaneCoord},
      y₁ ∈ (D.endData e).region.strip → y₂ ∈ (D.endData e).region.strip →
      g.c.cyl p e.1.1 e.1.2 y₁ = g.c.cyl p e.1.1 e.1.2 y₂ → endVal e y₁ = endVal e y₂ := by
    intro e y₁ y₂ hy₁ hy₂ hcyl
    have h1 : nodeDiscMap hg hp e (endToDisc y₁) = nodeDiscMap hg hp e (endToDisc y₂) := by
      rw [nodeDiscMap_endToDisc hg hp e (by linarith [show 1 < y₁ 1 from hy₁]),
        nodeDiscMap_endToDisc hg hp e (by linarith [show 1 < y₂ 1 from hy₂]), hcyl]
    have hd1 : endToDisc y₁ ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
      exact Real.exp_lt_one_iff.mpr (by linarith [show 1 < y₁ 1 from hy₁])
    have hd2 : endToDisc y₂ ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
      exact Real.exp_lt_one_iff.mpr (by linarith [show 1 < y₂ 1 from hy₂])
    have hed : endToDisc y₁ = endToDisc y₂ := by
      have hi1 := (A.S.chart (.inr (.inl e))).right_inv (Metric.ball_subset_ball (by norm_num) hd1)
      have hi2 := (A.S.chart (.inr (.inl e))).right_inv (Metric.ball_subset_ball (by norm_num) hd2)
      change (A.S.chart (.inr (.inl e))) (nodeDiscMap hg hp e (endToDisc y₁)) = endToDisc y₁ at hi1
      change (A.S.chart (.inr (.inl e))) (nodeDiscMap hg hp e (endToDisc y₂)) = endToDisc y₂ at hi2
      rw [← hi1, h1, hi2]
    obtain ⟨m, rfl⟩ := (endToDisc_eq_iff y₁ y₂).mp hed
    have h1eq : (y₂ + (m : ℝ) • planeDir 0) 1 = y₂ 1 := by simp [planeDir, EuclideanSpace.single_apply]
    have hρeq : ρ e (y₂ + (m : ℝ) • planeDir 0) = ρ e y₂ := hρper e m y₂ hy₂
    have hpt_eq : g.c.endPt p e.1.1 e.1.2 (y₂ + (m : ℝ) • planeDir 0) = g.c.endPt p e.1.1 e.1.2 y₂ :=
      congrArg (g.D.norm p).ν hcyl
    dsimp only [endVal, endEquiv]
    rw [hpt_eq, h1eq, hρeq]
  -- Define `v : g.Field p` on `g.D.C p`
  let v : g.Field p := fun q =>
    if hreg : q.val ∈ g.D.reg then
      let z := ((g.D.norm p).onto q).choose
      if hz : z ∈ D.coreSurf then coreVal z
      else
        have hex : ∃ e : NodeEnd g p, ∃ y ∈ (D.endData e).region.strip,
            z = g.c.cyl p e.1.1 e.1.2 y := by
          have hz_exc : z ∈ D.excisedSurf := not_not.mp hz
          obtain ⟨e, w, hw, hwz⟩ := mem_iUnion.mp hz_exc
          have hreg_w : ((g.D.norm p).ν ((D.S.chart (D.endData e).chartIdx).symm w)).val ∈ g.D.reg := by
            rw [hwz, ((g.D.norm p).onto q).choose_spec]; exact hreg
          obtain ⟨y, hy, hyz⟩ := A.excised_subset_end e w hw hreg_w
          exact ⟨e, y, hy, hwz.symm.trans hyz⟩
        endVal hex.choose hex.choose_spec.choose
    else
      have hsing : ∃ j : Fin g.D.N, p.1 j = 0 ∧ q = g.c.pair p j 0 :=
        ((hg.2.2.1.2 p hp).1 q).mp hreg
      (g.nodeFrame hsing.choose).symm (s.2.1 ⟨(hsing.choose, true), hsing.choose_spec.1⟩)
  -- Property 1: on `D.coreSurf`, `v (ν z) = coreVal z`
  have hv_core : ∀ z ∈ D.coreSurf, v ((g.D.norm p).ν z) = coreVal z := by
    intro z hzc
    have hreg : ((g.D.norm p).ν z).val ∈ g.D.reg := A.coreSurf_reg z (by
      intro e he; exact hzc (mem_iUnion.mpr ⟨e, he⟩))
    simp only [v, dif_pos hreg]
    have hz_eq : ((g.D.norm p).onto ((g.D.norm p).ν z)).choose = z :=
      (g.D.norm p).unique_lift _ z (by rw [((g.D.norm p).onto _).choose_spec]; exact hreg)
        ((g.D.norm p).onto _).choose_spec
    rw [dif_pos (hz_eq.symm ▸ hzc), hz_eq]
  -- Property 2: on each end strip, `g.neckField p v e.1.1 e.1.2 y = s.2.1 e + exp(-δ(y1-1)) • ρ e y`
  have hv_end : ∀ (e : NodeEnd g p) (y : PlaneCoord),
      y ∈ (D.endData e).region.strip →
      g.neckField p v e.1.1 e.1.2 y = s.2.1 e + Real.exp (-g.D.δ * (y 1 - 1)) • ρ e y := by
    intro e y hy
    have hreg : (g.c.endPt p e.1.1 e.1.2 y).val ∈ g.D.reg := A.end_strip_cover e y hy
    by_cases hzc : g.c.cyl p e.1.1 e.1.2 y ∈ D.coreSurf
    · have hvy : v (g.c.endPt p e.1.1 e.1.2 y) = coreVal (g.c.cyl p e.1.1 e.1.2 y) :=
        hv_core _ hzc
      have hy_col : y ∈ (D.endData e).collar := by
        refine ⟨by simpa [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData,
          WeightedAtlasData.toData, WeightedEndGeom.toCylindricalEnd, modelEndGeom,
          EndDirection.region, CylinderRegion.distance, sub_pos] using hy, ?_⟩
        by_contra hge
        have hy2 : 2 ≤ y 1 := by
          simp only [D, A, modelWeightedAtlasData, WeightedAtlasData.dummyData,
            WeightedAtlasData.toData, WeightedEndGeom.toCylindricalEnd, modelEndGeom,
            EndDirection.region, CylinderRegion.distance, not_lt] at hge
          linarith
        apply hzc
        refine mem_iUnion.mpr ⟨e, endToDisc y, ?_, ?_⟩
        · change endToDisc y ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
          simp only [Metric.mem_closedBall, dist_zero_right, norm_endToDisc, Real.exp_le_exp]
          linarith
        · exact nodeDiscMap_endToDisc hg hp e (by linarith [show 1 < y 1 from hy])
      change g.anchored p e.1.1 e.1.2 y (v (g.c.endPt p e.1.1 e.1.2 y)) = _
      rw [hvy]
      exact collar_agree hg hp hs hcore_ca hρc hρae e hy_col
    · have hveq : v (g.c.endPt p e.1.1 e.1.2 y) = endVal e y := by
        simp only [v, dif_pos hreg]
        have hz_eq : ((g.D.norm p).onto (g.c.endPt p e.1.1 e.1.2 y)).choose =
            g.c.cyl p e.1.1 e.1.2 y :=
          (g.D.norm p).unique_lift _ _ (by rw [((g.D.norm p).onto _).choose_spec]; exact hreg)
            ((g.D.norm p).onto _).choose_spec
        rw [dif_neg (by rwa [hz_eq])]
        refine (fun (hex : ∃ e' : NodeEnd g p, ∃ y' ∈ (D.endData e').region.strip,
            ((g.D.norm p).onto (g.c.endPt p e.1.1 e.1.2 y)).choose = g.c.cyl p e'.1.1 e'.1.2 y') => ?_) ⟨e, y, hy, hz_eq⟩
        have he_eq : hex.choose = e := by
          by_contra hne
          have hmem_fd : ∀ (e' : NodeEnd g p) (w : PlaneCoord),
              w ∈ (D.endData e').region.strip → endToDisc w ∈ (D.endData e').filledDisc := by
            intro e' w hw
            by_cases h2 : w 1 < 2
            · exact Or.inr ⟨w, ⟨show 0 < w 1 - 1 by linarith [show 1 < w 1 from hw],
                show w 1 - 1 < 1 by linarith⟩, rfl⟩
            · refine Or.inl ?_
              change endToDisc w ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
              simp only [Metric.mem_closedBall, dist_zero_right, norm_endToDisc, Real.exp_le_exp]
              linarith [not_lt.mp h2]
          have h1 : g.c.cyl p e.1.1 e.1.2 y ∈ (D.endData e).filledDiscSurf :=
            ⟨endToDisc y, hmem_fd e y hy,
              nodeDiscMap_endToDisc hg hp e (by linarith [show 1 < y 1 from hy])⟩
          have h2 : g.c.cyl p e.1.1 e.1.2 y ∈ (D.endData hex.choose).filledDiscSurf := by
            have hcy := hz_eq.symm.trans hex.choose_spec.choose_spec.2
            have hy' := hex.choose_spec.choose_spec.1
            exact ⟨endToDisc hex.choose_spec.choose, hmem_fd hex.choose _ hy',
              (nodeDiscMap_endToDisc hg hp hex.choose
                (by linarith [show 1 < hex.choose_spec.choose 1 from hy'])).trans hcy.symm⟩
          exact Set.disjoint_left.mp (A.ends_disjoint hne) h2 h1
        have hcy := hz_eq.symm.trans hex.choose_spec.choose_spec.2
        have hy' := hex.choose_spec.choose_spec.1
        have haux : ∀ (e' : NodeEnd g p) (y' : PlaneCoord), e' = e →
            y' ∈ (D.endData e').region.strip →
            g.c.cyl p e.1.1 e.1.2 y = g.c.cyl p e'.1.1 e'.1.2 y' →
            endVal e' y' = endVal e y := by
          rintro e' y' rfl hy' hcy'; exact hendVal_well e' hy' hy hcy'.symm
        exact haux hex.choose hex.choose_spec.choose he_eq hy' hcy
      change endEquiv e y (v (g.c.endPt p e.1.1 e.1.2 y)) = _
      rw [hveq]
      exact (endEquiv e y).apply_symm_apply _
  -- Property 3: at each node, `g.nodeFrame e.1.1 (v (g.c.pair p e.1.1 0)) = s.2.1 e`
  have hv_node : ∀ e : NodeEnd g p, g.nodeFrame e.1.1 (v (g.c.pair p e.1.1 0)) = s.2.1 e := by
    intro e
    have hsing : (g.c.pair p e.1.1 0).val ∉ g.D.reg :=
      ((hg.2.2.1.2 p hp).1 _).mpr ⟨e.1.1, e.2, rfl⟩
    simp only [v, dif_neg hsing]
    set h := ((hg.2.2.1.2 p hp).1 (g.c.pair p e.1.1 0)).mp hsing
    have hj_eq : h.choose = e.1.1 := by
      by_contra hne
      have h0a : (0 : ℂ × ℂ) ∈ ann (p.1 h.choose) 2 := by simp [ann, h.choose_spec.1]
      have h0b : (0 : ℂ × ℂ) ∈ ann (p.1 e.1.1) 2 := by simp [ann, e.2]
      exact Set.disjoint_left.mp ((hg.2.2.1.2 p hp).2.1 h.choose e.1.1 hne)
        ⟨0, h0a, h.choose_spec.2.symm⟩ ⟨0, h0b, rfl⟩
    have hval_eq : ∀ (j : Fin g.D.N) (hj : p.1 j = 0), j = e.1.1 →
        g.nodeFrame e.1.1 ((g.nodeFrame j).symm (s.2.1 ⟨(j, true), hj⟩)) =
          s.2.1 ⟨(e.1.1, true), e.2⟩ := by
      rintro j hj rfl
      exact (g.nodeFrame e.1.1).apply_symm_apply _
    rw [hval_eq h.choose h.choose_spec.1 hj_eq]
    rcases e with ⟨⟨j, b⟩, hj⟩
    cases b
    · exact hnode ⟨j, hj⟩
    · rfl
  refine ⟨v, ρ, fun e => ⟨hρc e, hρae e, hρper e⟩, fun a => ?_, hv_end, hv_node, ?_, ?_⟩
  · have heqOn : EqOn
        (fun y => A.srcTriv a ((A.S.chart a).symm y) (coreVal ((A.S.chart a).symm y)))
        (fun y => A.srcTriv a ((A.S.chart a).symm y) (v ((g.D.norm p).ν ((A.S.chart a).symm y))))
        (D.puncturedCore a) := fun y hy => congrArg _ (hv_core _ hy.2).symm
    refine ⟨(hcore_ca a).1.congr (fun y hy => (heqOn hy).symm), ?_⟩
    filter_upwards [(hcore_ca a).2, ae_restrict_mem (isOpen_puncturedCore_model hg hp a).measurableSet]
      with y hy1 hyU
    exact hy1.trans (heqOn hyU)
  · intro i
    obtain ⟨l, z, hz, hpos, v₀, hv₀_tan, hpv₀⟩ := htip i
    have hzc : g.c.patch p l z ∈ D.coreSurf := hz.2
    have hzsrc : g.c.patch p l z ∈ (A.S.chart (.inl l)).source :=
      ⟨z, Metric.ball_subset_ball (by norm_num) hz.1, rfl⟩
    have hpvc := hcore_pv (.inl l) (g.c.patch p l z) hzsrc hzc
    have hchart : A.S.chart (.inl l) (g.c.patch p l z) = z :=
      (A.S.chart (.inl l)).right_inv (Metric.ball_subset_ball (by norm_num) hz.1)
    have htriv : A.srcTriv (.inl l) (g.c.patch p l z) (coreVal (g.c.patch p l z)) =
        g.frame l z (coreVal (g.c.patch p l z)) := by
      change g.frame l (A.S.chart (.inl l) (g.c.patch p l z)) _ = _
      rw [hchart]
    rw [htriv] at hpvc
    have heqv : coreVal (g.c.patch p l z) = v₀ :=
      (g.frame l z).injective (pointValue_unique hpvc hpv₀)
    have htip_eq : v (g.tip p i) = coreVal (g.c.patch p l z) := by
      rw [← hpos]; exact hv_core _ hzc
    rw [htip_eq, heqv]; exact hv₀_tan
  · intro i
    obtain ⟨l, z, hz, hpos, hpv₀⟩ := hpt i
    have hzc : g.c.patch p l z ∈ D.coreSurf := hz.2
    have hzsrc : g.c.patch p l z ∈ (A.S.chart (.inl l)).source :=
      ⟨z, Metric.ball_subset_ball (by norm_num) hz.1, rfl⟩
    have hpvc := hcore_pv (.inl l) (g.c.patch p l z) hzsrc hzc
    have hchart : A.S.chart (.inl l) (g.c.patch p l z) = z :=
      (A.S.chart (.inl l)).right_inv (Metric.ball_subset_ball (by norm_num) hz.1)
    have htriv : A.srcTriv (.inl l) (g.c.patch p l z) (coreVal (g.c.patch p l z)) =
        g.frame l z (coreVal (g.c.patch p l z)) := by
      change g.frame l (A.S.chart (.inl l) (g.c.patch p l z)) _ = _
      rw [hchart]
    rw [htriv] at hpvc
    have heqv : coreVal (g.c.patch p l z) = 0 :=
      (g.frame l z).injective (by rw [map_zero]; exact pointValue_unique hpvc hpv₀)
    rw [← hpos, hv_core _ hzc, heqv]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Codim
