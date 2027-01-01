import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.EndDisc

/-!
# Bubble End Target Energy

Proves `∃ r, energy g p (.inr (j, b)) (reconstructedSec hg hp coreRep endRep) r` for every
node bubble end (`p.1 j = 0`), by splitting the half-cylinder period `[0, 1) × [0, ∞)` into
the compact box `(0, 1) × (0, 2)` and the weighted tail `(0, 1) × (2, ∞)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000

private lemma secondCountable_planeCoord : SecondCountableTopology PlaneCoord :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology

private lemma integrableOn_list_sum {α : Type*} {U : Set PlaneCoord}
    (L : List α) (f : α → PlaneCoord → ℝ)
    (hL : ∀ a ∈ L, IntegrableOn (f a) U volume) :
    IntegrableOn (fun y => (L.map fun a => f a y).sum) U volume := by
  induction L with
  | nil => exact integrable_zero _ _ _
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hL a (List.mem_cons_self _ _)).add
      (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))

private lemma aestronglyMeasurable_list_sum {α : Type*} {U : Set PlaneCoord}
    (L : List α) (f : α → PlaneCoord → ℝ)
    (hL : ∀ a ∈ L, AEStronglyMeasurable (f a) (volume.restrict U)) :
    AEStronglyMeasurable (fun y => (L.map fun a => f a y).sum) (volume.restrict U) := by
  induction L with
  | nil => exact aestronglyMeasurable_const
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hL a (List.mem_cons_self _ _)).add
      (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))

private lemma list_sum_mul_right {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map f).sum * c = (L.map fun a => f a * c).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [add_mul, ih]

private lemma endTail_weightedFinite {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)] endRep e)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (j : Fin g.D.N) (h0 : p.1 j = 0) (b : Bool)
    {Gj : List (Fin 2) → PlaneCoord → Row I → ℝ}
    (hcont : ContinuousOn (viewed g p (reconstructedSec hg hp coreRep endRep) (.inr (j, b)))
      PieceKind.bubbleEnd.region.strip)
    (hG : HasCovJet PieceKind.bubbleEnd.region.strip 0 (g.D.k - 1)
      (viewed g p (reconstructedSec hg hp coreRep endRep) (.inr (j, b))) Gj) :
    weightedFinite (volume.restrict {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ 2 < y 1})
      (g.D.k - 1) g.D.δ PieceKind.bubbleEnd.region.distance
      (pieceJets 0 (viewed g p (reconstructedSec hg hp coreRep endRep) (.inr (j, b))) Gj) := by
  let e : NodeEnd g p := ⟨(j, b), h0⟩
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  let sec := reconstructedSec hg hp coreRep endRep
  let reg0 : CylinderRegion := PieceKind.bubbleEnd.region
  let reg1 : CylinderRegion := (D.endData e).region
  let U_tail : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < 1 ∧ 2 < y 1}
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have h1 : 1 ≤ g.D.k - 1 := by omega
  have h0c : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1c : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hUt_open : IsOpen U_tail :=
    (isOpen_lt continuous_const h0c).inter
      ((isOpen_lt h0c continuous_const).inter (isOpen_lt continuous_const h1c))
  have hUt_sub_strip : U_tail ⊆ reg0.strip := fun y hy => lt_trans (by norm_num) hy.2.2
  have hUt_sub_win : U_tail ⊆ endWindow reg1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2.1], (mem_endStrip_iff hg hp e y).mpr (by linarith [hy.2.2])⟩
  have hUt_endToDisc : MapsTo endToDisc U_tail (disk 1) := fun y hy => by
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith [hy.2.2])
  let v : PlaneCoord → I.R := tgtWeighted D g.D.δ (1 / 2) t e
  have hv_sob : IsChartSobolevVec (endWindow reg1) (g.D.k - 1) 2 v :=
    fun c => isChartSobolev_of_isEndSobolev_window h1 (ht.2.1 e c)
  obtain ⟨G_v, hG_v, hint_v⟩ := hasCovJet_of_isChartSobolevVec (isOpen_endWindow reg1) hv_sob
  have hG_v_tail : HasCovJet U_tail 0 (g.D.k - 1) v G_v :=
    hasCovJet_mono hUt_sub_win hUt_open.measurableSet hG_v
  haveI : SecondCountableTopology PlaneCoord := secondCountable_planeCoord
  have hGv_meas : ∀ (w : List (Fin 2)), w.length ≤ g.D.k - 1 → ∀ c : G.UnitFrame (I := I),
      AEStronglyMeasurable (fun y => G_v w y c) (volume.restrict U_tail) := by
    intro w hw c
    cases w with
    | nil =>
      obtain ⟨Gv_c, hGv_c⟩ := hv_sob c
      have h00 := hGv_c (0, 0) (by simp [chartMultiIndices])
      have hv_m : AEStronglyMeasurable (fun y => v y c) (volume.restrict U_tail) :=
        (h00.2.aestronglyMeasurable.congr h00.1.symm).mono_measure
          (Measure.restrict_mono hUt_sub_win le_rfl)
      exact hv_m.congr ((hG_v_tail [] (Nat.zero_le _)).mono fun y hy => congrFun hy c)
    | cons d w' =>
      rcases hG_v_tail (d :: w') hw with ⟨mid, _, hdm⟩
      exact ((chartWeakCovDeriv_zero_iff d mid _).mp hdm c).2.1.aestronglyMeasurable
  have hint_v_comp : ∀ (w : List (Fin 2)), w.length ≤ g.D.k - 1 → ∀ c : G.UnitFrame (I := I),
      IntegrableOn (fun y => (G_v w y c) ^ 2) U_tail volume := by
    intro w hw c
    have hsub_int : IntegrableOn (fun x => ∑ m ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 v G_v x m) ^ 2) U_tail volume := hint_v.mono_set hUt_sub_win
    refine hsub_int.mono' (hGv_meas w hw c |>.pow 2) ?_
    cases w with
    | nil =>
      filter_upwards [hG_v_tail [] (Nat.zero_le _)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h0le : (v y c) ^ 2 ≤ (pieceJets 0 v G_v y 0) ^ 2 := by
        rw [pieceJets_zero_sq, sub_zero, frameNormSq]
        exact Finset.single_le_sum (f := fun c' => (v y c') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      rw [← congrFun hy c]
      exact h0le.trans (Finset.single_le_sum (f := fun m => (pieceJets 0 v G_v y m) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    | cons d w' =>
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      let u : Fin (d :: w').length → Fin 2 := fun i => (d :: w').get i
      have hof : List.ofFn u = d :: w' := List.ofFn_get (d :: w')
      have hterm : (G_v (d :: w') y c) ^ 2 ≤ (pieceJets 0 v G_v y (d :: w').length) ^ 2 := by
        have hlen_succ : (d :: w').length = w'.length + 1 := rfl
        rw [hlen_succ, pieceJets_succ_sq, covTensorNormSq]
        refine (Finset.single_le_sum (f := fun c' => (G_v (d :: w') y c') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ c)).trans ?_
        have := Finset.single_le_sum (f := fun u' : Fin (w'.length + 1) → Fin 2 =>
            frameNormSq (G_v (List.ofFn u') y))
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u)
        dsimp only at this
        rwa [hof] at this
      exact hterm.trans (Finset.single_le_sum (f := fun m => (pieceJets 0 v G_v y m) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw)))
  -- Unweighted `u_vec` and its jet `G_u` on `U_tail`.
  let u_vec : PlaneCoord → Row I → ℝ := fun y r =>
    if r.1 = 1 then v y r.2
    else ∑ c : G.UnitFrame (I := I), nodeJDisc hg hp e (endToDisc y) r.2 c * v y c
  let G_u : List (Fin 2) → PlaneCoord → Row I → ℝ := fun w y r =>
    if r.1 = 1 then G_v w y r.2
    else ∑ c : G.UnitFrame (I := I),
      leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) r.2 c) (fun w' z (_ : Unit) => G_v w' z c) w y ()
  have hG_u : HasCovJet U_tail 0 (g.D.k - 1) u_vec G_u := by
    have hcomp : ∀ r : Row I, HasCovJet U_tail 0 (g.D.k - 1)
        (fun y (_ : Unit) => u_vec y r) (fun w y (_ : Unit) => G_u w y r) := by
      intro ⟨d, m⟩
      fin_cases d
      · have hterm : ∀ c : G.UnitFrame (I := I),
            HasCovJet U_tail 0 (g.D.k - 1)
              (fun y (_ : Unit) => nodeJDisc hg hp e (endToDisc y) m c * v y c)
              (leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
                (fun w' z (_ : Unit) => G_v w' z c)) := fun c => by
          have ha_sm : ContDiffOn ℝ ∞ (fun z => nodeJDisc hg hp e (endToDisc z) m c) U_tail :=
            (contDiffOn_nodeJDisc hg hp e m c).comp contDiff_endToDisc'.contDiffOn hUt_endToDisc
          have hv_c : HasCovJet U_tail 0 (g.D.k - 1)
              (fun y (_ : Unit) => v y c) (fun w' y (_ : Unit) => G_v w' y c) := by
            intro w hw
            induction w with
            | nil => exact (hG_v_tail [] hw).mono fun y hy => funext fun _ => congrFun hy c
            | cons d' w' ih =>
              rcases hG_v_tail (d' :: w') hw with ⟨mid, hmid, hd'⟩
              have hmeq := chartWeakCovWord_zero_ae_unique hUt_open w' EventuallyEq.rfl
                (hG_v_tail w' (Nat.le_of_succ_le hw)) hmid
              refine ⟨fun y _ => G_v w' y c, ih (Nat.le_of_succ_le hw), ?_⟩
              rw [chartWeakCovDeriv_zero_iff]; intro _
              exact chartWeakDeriv_congr (hmeq.symm.mono fun y hy => congrFun hy c)
                EventuallyEq.rfl ((chartWeakCovDeriv_zero_iff d' mid _).mp hd' c)
          simpa [smul_eq_mul] using hasCovJet_smul_smooth hUt_open ha_sm hv_c
        have hfin : ∀ S : Finset (G.UnitFrame (I := I)),
            HasCovJet U_tail 0 (g.D.k - 1)
              (fun y (_ : Unit) => ∑ c ∈ S, nodeJDisc hg hp e (endToDisc y) m c * v y c)
              (fun w y (_ : Unit) => ∑ c ∈ S,
                leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
                  (fun w' z (_ : Unit) => G_v w' z c) w y ()) := by
          intro S
          classical
          refine Finset.induction_on S ?_ (fun c S hc ih => ?_)
          · have h0 := hasCovJet_const hUt_open (k := g.D.k - 1) (fun (_ : Unit) => (0 : ℝ))
            have h0eq : (fun w : List (Fin 2) => if w = [] then (fun (_ : PlaneCoord) (_ : Unit) => (0 : ℝ)) else 0) =
                fun _ _ _ => (0 : ℝ) := by funext w y _; split_ifs <;> rfl
            rw [h0eq] at h0
            simpa using h0
          · have hadd := hasCovJet_add hUt_open (hterm c) ih
            have hf_eq : (fun x => (fun (_ : Unit) => nodeJDisc hg hp e (endToDisc x) m c * v x c) +
                (fun (_ : Unit) => ∑ c' ∈ S, nodeJDisc hg hp e (endToDisc x) m c' * v x c')) =
                (fun y (_ : Unit) => ∑ c' ∈ insert c S, nodeJDisc hg hp e (endToDisc y) m c' * v y c') := by
              funext y u; cases u; simp [Pi.add_apply, Finset.sum_insert hc]
            have hG_eq' : (fun w x =>
                leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
                  (fun w' z (_ : Unit) => G_v w' z c) w x +
                (fun (_ : Unit) => ∑ c' ∈ S, leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c')
                  (fun w' z (_ : Unit) => G_v w' z c') w x ())) =
                (fun w y (_ : Unit) => ∑ c' ∈ insert c S,
                  leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c')
                    (fun w' z (_ : Unit) => G_v w' z c') w y ()) := by
              funext w y u; cases u; simp [Pi.add_apply, Finset.sum_insert hc]
            rwa [hf_eq, hG_eq'] at hadd
        simpa [u_vec, G_u] using hfin Finset.univ
      · intro w hw
        induction w with
        | nil =>
          exact (hG_v_tail [] hw).mono fun y hy => funext fun _ => by simpa [u_vec, G_u] using congrFun hy m
        | cons d' w' ih =>
          rcases hG_v_tail (d' :: w') hw with ⟨mid, hmid, hd'⟩
          have hmeq := chartWeakCovWord_zero_ae_unique hUt_open w' EventuallyEq.rfl
            (hG_v_tail w' (Nat.le_of_succ_le hw)) hmid
          refine ⟨fun y _ => G_u w' y (1, m), ih (Nat.le_of_succ_le hw), ?_⟩
          rw [chartWeakCovDeriv_zero_iff]; intro _
          simpa [G_u] using chartWeakDeriv_congr (hmeq.symm.mono fun y hy => congrFun hy m)
            EventuallyEq.rfl ((chartWeakCovDeriv_zero_iff d' mid _).mp hd' m)
    intro w hw
    induction w with
    | nil =>
      filter_upwards [ae_all_iff.mpr fun r => hcomp r [] hw] with y hy
      funext r; exact congrFun (hy r) ()
    | cons d' w' ih =>
      refine ⟨G_u w', ih (Nat.le_of_succ_le hw), ?_⟩
      rw [chartWeakCovDeriv_zero_iff]; intro r
      rcases hcomp r (d' :: w') hw with ⟨mid, hmid, hd'⟩
      have hmeq := chartWeakCovWord_zero_ae_unique hUt_open w' EventuallyEq.rfl
        (hcomp r w' (Nat.le_of_succ_le hw)) hmid
      exact chartWeakDeriv_congr (hmeq.symm.mono fun y hy => congrFun hy ())
        EventuallyEq.rfl ((chartWeakCovDeriv_zero_iff d' mid _).mp hd' ())
  -- L² integrability of `G_u w y r` on `U_tail`.
  have hint_u : ∀ (w : List (Fin 2)), w.length ≤ g.D.k - 1 → ∀ r : Row I,
      IntegrableOn (fun y => (G_u w y r) ^ 2) U_tail volume := by
    intro w hw ⟨d, m⟩
    fin_cases d
    · have hterm_int : ∀ c : G.UnitFrame (I := I),
          IntegrableOn (fun y => (leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
            (fun w' z (_ : Unit) => G_v w' z c) w y ()) ^ 2) U_tail volume := by
        intro c
        have ha_sm : ContDiffOn ℝ ∞ (fun z => nodeJDisc hg hp e (endToDisc z) m c) U_tail :=
          (contDiffOn_nodeJDisc hg hp e m c).comp contDiff_endToDisc'.contDiffOn hUt_endToDisc
        have hdom_list : ∀ p' ∈ wordSplits w,
            IntegrableOn (fun y => (dirDerivWord p'.1 (fun z => nodeJDisc hg hp e (endToDisc z) m c) y *
              G_v p'.2 y c) ^ 2) U_tail volume := by
          intro p' hp'
          obtain ⟨C, _, hCb⟩ := dirDerivWord_comp_endToDisc_bounded (contDiffOn_nodeJDisc hg hp e m c) p'.1
          have hp2_len : p'.2.length ≤ g.D.k - 1 := by
            have := wordSplits_length_sum w p' hp'; omega
          have hda_m := (contDiffOn_dirDerivWord hUt_open ha_sm p'.1).continuousOn.aestronglyMeasurable
            (μ := volume) hUt_open.measurableSet
          refine ((hint_v_comp p'.2 hp2_len c).const_mul (C ^ 2)).mono'
            ((hda_m.mul (hGv_meas p'.2 hp2_len c)).pow 2) ?_
          filter_upwards [ae_restrict_mem hUt_open.measurableSet] with y hyU
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          exact mul_le_mul_of_nonneg_right
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCb y hyU.2.2.le) 2)
            (sq_nonneg _)
        have hsum_int : IntegrableOn (fun y => ((wordSplits w).length : ℝ) *
            ((wordSplits w).map fun p' => (dirDerivWord p'.1 (fun z => nodeJDisc hg hp e (endToDisc z) m c) y *
              G_v p'.2 y c) ^ 2).sum) U_tail volume :=
          (integrableOn_list_sum (wordSplits w) _ hdom_list).const_mul _
        have hlj_meas : AEStronglyMeasurable
            (fun y => (leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
              (fun w' z (_ : Unit) => G_v w' z c) w y ()) ^ 2) (volume.restrict U_tail) :=
          (aestronglyMeasurable_list_sum (wordSplits w) _ fun p' hp' => by
            have hp2_len : p'.2.length ≤ g.D.k - 1 := by
              have := wordSplits_length_sum w p' hp'; omega
            exact ((contDiffOn_dirDerivWord hUt_open ha_sm p'.1).continuousOn.aestronglyMeasurable
              hUt_open.measurableSet).mul (hGv_meas p'.2 hp2_len c)).pow 2
        refine hsum_int.mono' hlj_meas ?_
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_list_sum_le (wordSplits w) _
      have hdom : IntegrableOn (fun y => (Fintype.card (G.UnitFrame (I := I)) : ℝ) *
          ∑ c : G.UnitFrame (I := I), (leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
            (fun w' z (_ : Unit) => G_v w' z c) w y ()) ^ 2) U_tail volume :=
        (integrable_finset_sum _ fun c _ => hterm_int c).const_mul _
      have hGu_meas : AEStronglyMeasurable (fun y => (G_u w y (0, m)) ^ 2) (volume.restrict U_tail) := by
        cases w with
        | nil =>
          have hmeas_u : AEStronglyMeasurable (fun y => u_vec y (0, m)) (volume.restrict U_tail) := by
            refine Finset.aestronglyMeasurable_sum _ fun c _ => ?_
            have ha_sm := (contDiffOn_nodeJDisc hg hp e m c).comp contDiff_endToDisc'.contDiffOn hUt_endToDisc
            obtain ⟨Gv_c, hGv_c⟩ := hv_sob c
            have h00 := hGv_c (0, 0) (by simp [chartMultiIndices])
            have hv_m : AEStronglyMeasurable (fun y => v y c) (volume.restrict U_tail) :=
              (h00.2.aestronglyMeasurable.congr h00.1.symm).mono_measure
                (Measure.restrict_mono hUt_sub_win le_rfl)
            exact (ha_sm.continuousOn.aestronglyMeasurable hUt_open.measurableSet).mul hv_m
          exact (hmeas_u.congr ((hG_u [] (Nat.zero_le _)).mono fun y hy => congrFun hy (0, m))).pow 2
        | cons d' w' =>
          rcases hG_u (d' :: w') hw with ⟨mid, _, hdm⟩
          exact ((chartWeakCovDeriv_zero_iff d' mid _).mp hdm (0, m)).2.1.aestronglyMeasurable.pow 2
      refine hdom.mono' hGu_meas ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq := sq_finset_sum_le (Finset.univ : Finset (G.UnitFrame (I := I)))
        (fun c => leibnizJet (fun z => nodeJDisc hg hp e (endToDisc z) m c)
          (fun w' z (_ : Unit) => G_v w' z c) w y ())
      simpa only [G_u, Fin.zero_ne_one, ↓reduceIte, Finset.card_univ] using hsq
    · simpa [G_u] using hint_v_comp w hw m
  -- Multiply `u_vec` by `a_exp(y) = Real.exp (-g.D.δ * (y 1 - 1))`.
  let a_exp : PlaneCoord → ℝ := fun y => Real.exp (-g.D.δ * (y 1 - 1))
  have ha_exp_sm : ContDiffOn ℝ ∞ a_exp U_tail :=
    (Real.contDiff_exp.comp (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const))).contDiffOn
  let G_tail : List (Fin 2) → PlaneCoord → Row I → ℝ := leibnizJet a_exp G_u
  have hG_tail : HasCovJet U_tail 0 (g.D.k - 1) (fun y => a_exp y • u_vec y) G_tail :=
    hasCovJet_smul_smooth hUt_open ha_exp_sm hG_u
  have hae_viewed : (fun y => a_exp y • u_vec y) =ᵐ[volume.restrict U_tail]
      viewed g p sec (.inr (j, b)) := by
    have hUt_sub_reg1 : U_tail ⊆ reg1.strip := fun y hy =>
      (mem_endStrip_iff hg hp e y).mpr (by linarith [hy.2.2])
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUt_sub_reg1 (hend_ae e),
      ae_restrict_mem hUt_open.measurableSet] with y hy hyU
    have hy1 : 1 < y 1 := by linarith [hyU.2.2]
    have hy_strip : y ∈ reg1.strip := (mem_endStrip_iff hg hp e y).mpr hy1
    have hdist : reg1.distance y = y 1 - 1 := rfl
    have hveq : ∀ c, a_exp y * v y c = endRep e y c := fun c => by
      have hwgt : D.endWeight g.D.δ (1 / 2) e = g.D.δ := rfl
      change Real.exp (-g.D.δ * (y 1 - 1)) * (Real.exp (D.endWeight g.D.δ (1 / 2) e * reg1.distance y) * t.2 e y c) =
        endRep e y c
      rw [hwgt, hdist, ← mul_assoc, ← Real.exp_add, show -g.D.δ * (y 1 - 1) + g.D.δ * (y 1 - 1) = 0 by ring,
        Real.exp_zero, one_mul]
      exact congrFun hy c
    funext ⟨d, m⟩
    fin_cases d
    · change (a_exp y • u_vec y) (0, m) = viewed g p sec (.inr e.1) y (0, m)
      rw [viewed_end_zero_eq hg hp hcore_compat hend_per hcollar e hy1 m]
      simp only [Pi.smul_apply, smul_eq_mul, u_vec, Fin.zero_eta, Fin.isValue, Fin.zero_ne_one,
        ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hveq c]; ring
    · have hread := reconstructedSec_end_readout hg hp hcore_compat hend_per hcollar e hy_strip
      change a_exp y * v y m = (g.anchored p j b y (sec (g.c.cyl p j b y)
        (g.deriv p (g.c.cyl p j b) y (planeDir 1)))) m
      rw [hveq m]; exact (congrFun hread m).symm
  have hG_eq_tail : ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
      Gj w =ᵐ[volume.restrict U_tail] G_tail w := fun w hw =>
    HasCovJet.ae_unique hUt_open hae_viewed.symm
      (hasCovJet_mono hUt_sub_strip hUt_open.measurableSet hG) hG_tail w hw
  have hG_tail_wt : ∀ (w : List (Fin 2)), w.length ≤ g.D.k - 1 → ∀ r : Row I,
      IntegrableOn (fun y => (G_tail w y r) ^ 2 * Real.exp (2 * g.D.δ * reg0.distance y))
        U_tail volume := by
    intro w hw r
    have hterm_wt : ∀ p' ∈ wordSplits w,
        IntegrableOn (fun y => (dirDerivWord p'.1 a_exp y * G_u p'.2 y r) ^ 2 *
          Real.exp (2 * g.D.δ * reg0.distance y)) U_tail volume := by
      intro p' hp'
      obtain ⟨C, hC⟩ := dirDerivWord_exp_tail g.D.δ p'.1
      have hp2 : p'.2.length ≤ g.D.k - 1 := by
        have := wordSplits_length_sum w p' hp'; omega
      have heq_fn : (fun y => (dirDerivWord p'.1 a_exp y * G_u p'.2 y r) ^ 2 *
          Real.exp (2 * g.D.δ * reg0.distance y)) =
          fun y => (C ^ 2 * Real.exp (2 * g.D.δ)) * (G_u p'.2 y r) ^ 2 := by
        funext y
        rw [hC y]
        have hdist0 : reg0.distance y = y 1 - 0 := rfl
        rw [hdist0]
        have hexp_mul : Real.exp (-g.D.δ * (y 1 - 1)) ^ 2 * Real.exp (2 * g.D.δ * (y 1 - 0)) =
            Real.exp (2 * g.D.δ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        calc (C * Real.exp (-g.D.δ * (y 1 - 1)) * G_u p'.2 y r) ^ 2 * Real.exp (2 * g.D.δ * (y 1 - 0))
            = C ^ 2 * (Real.exp (-g.D.δ * (y 1 - 1)) ^ 2 * Real.exp (2 * g.D.δ * (y 1 - 0))) *
                G_u p'.2 y r ^ 2 := by ring
          _ = C ^ 2 * Real.exp (2 * g.D.δ) * G_u p'.2 y r ^ 2 := by rw [hexp_mul]
      rw [heq_fn]
      exact (hint_u p'.2 hp2 r).const_mul _
    have hsum_wt : IntegrableOn (fun y => ((wordSplits w).length : ℝ) *
        ((wordSplits w).map fun p' => (dirDerivWord p'.1 a_exp y * G_u p'.2 y r) ^ 2 *
          Real.exp (2 * g.D.δ * reg0.distance y)).sum) U_tail volume :=
      (integrableOn_list_sum (wordSplits w) _ hterm_wt).const_mul _
    have hmeas_wt : AEStronglyMeasurable
        (fun y => (G_tail w y r) ^ 2 * Real.exp (2 * g.D.δ * reg0.distance y))
        (volume.restrict U_tail) := by
      have hgt_m : AEStronglyMeasurable (fun y => G_tail w y r) (volume.restrict U_tail) := by
        cases w with
        | nil =>
          exact ((continuous_apply r).comp_continuousOn (hcont.mono hUt_sub_strip)).aestronglyMeasurable
              hUt_open.measurableSet
            |>.congr (ae_restrict_of_ae_restrict_of_subset hUt_sub_strip
              ((hG [] hw).mono fun y hy => congrFun hy r))
            |>.congr ((hG_eq_tail [] hw).mono fun y hy => congrFun hy r)
        | cons d' w' =>
          rcases hG_tail (d' :: w') hw with ⟨mid, _, hdm⟩
          exact ((chartWeakCovDeriv_zero_iff d' mid _).mp hdm r).2.1.aestronglyMeasurable
      exact (hgt_m.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul reg0.continuous_distance)).aestronglyMeasurable
    refine hsum_wt.mono' hmeas_wt ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    rw [← list_sum_mul_right, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sq_list_sum_le (wordSplits w)
      (fun p' => dirDerivWord p'.1 a_exp y * G_u p'.2 y r))
      (Real.exp_pos (2 * g.D.δ * reg0.distance y)).le
  have hsum_tail : IntegrableOn (fun y => (∑ m ∈ Finset.range (g.D.k - 1 + 1),
      (pieceJets 0 (viewed g p sec (.inr (j, b))) G_tail y m) ^ 2) *
      Real.exp (2 * g.D.δ * reg0.distance y)) U_tail volume := by
    have heq_s : (fun y => (∑ m ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (viewed g p sec (.inr (j, b))) G_tail y m) ^ 2) *
        Real.exp (2 * g.D.δ * reg0.distance y)) =
        fun y => ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (viewed g p sec (.inr (j, b))) G_tail y m) ^ 2 *
            Real.exp (2 * g.D.δ * reg0.distance y) := by
      funext y; rw [Finset.sum_mul]
    rw [heq_s]
    refine integrable_finset_sum _ fun m hm => ?_
    have hm_le : m ≤ g.D.k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    cases m with
    | zero =>
      have h0_eq : (fun y => (pieceJets 0 (viewed g p sec (.inr (j, b))) G_tail y 0) ^ 2 *
          Real.exp (2 * g.D.δ * reg0.distance y)) =ᵐ[volume.restrict U_tail]
          fun y => ∑ r : Row I, (G_tail [] y r) ^ 2 * Real.exp (2 * g.D.δ * reg0.distance y) := by
        filter_upwards [hae_viewed, hG_tail [] (Nat.zero_le _)] with y h1y h2y
        rw [pieceJets_zero_sq, sub_zero, frameNormSq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← h1y, h2y]
      exact (integrable_finset_sum _ fun r _ => hG_tail_wt [] (Nat.zero_le _) r).congr h0_eq.symm
    | succ m' =>
      have hsucc_eq : (fun y => (pieceJets 0 (viewed g p sec (.inr (j, b))) G_tail y (m' + 1)) ^ 2 *
          Real.exp (2 * g.D.δ * reg0.distance y)) =
          fun y => ∑ u : Fin (m' + 1) → Fin 2, ∑ r : Row I,
            (G_tail (List.ofFn u) y r) ^ 2 * Real.exp (2 * g.D.δ * reg0.distance y) := by
        funext y
        rw [pieceJets_succ_sq, covTensorNormSq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by simp only [frameNormSq, Finset.sum_mul]
      rw [hsucc_eq]
      refine integrable_finset_sum _ fun u _ => integrable_finset_sum _ fun r _ => ?_
      exact hG_tail_wt (List.ofFn u) (by rw [List.length_ofFn]; exact hm_le) r
  have hpj_eq_tail : (fun x => (∑ m ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (viewed g p sec (.inr (j, b))) G_tail x m) ^ 2) *
        Real.exp (2 * g.D.δ * reg0.distance x)) =ᵐ[volume.restrict U_tail]
      (fun x => (∑ m ∈ Finset.range (g.D.k - 1 + 1),
        (pieceJets 0 (viewed g p sec (.inr (j, b))) Gj x m) ^ 2) *
        Real.exp (2 * g.D.δ * reg0.distance x)) := by
    have hall : ∀ᵐ x ∂(volume.restrict U_tail),
        ∀ m ∈ Finset.range (g.D.k - 1 + 1),
          ∀ u : Fin m → Fin 2, Gj (List.ofFn u) x = G_tail (List.ofFn u) x := by
      refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm => ae_all_iff.mpr fun u => ?_
      exact hG_eq_tail (List.ofFn u) (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    filter_upwards [hall] with x hx
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    cases m with
    | zero => rfl
    | succ m' =>
      rw [pieceJets_succ_sq, pieceJets_succ_sq]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [hx (m' + 1) hm u]
  exact hsum_tail.congr_fun_ae hpj_eq_tail

theorem energy_bubbleEnd {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    {endRep : NodeEnd g p → PlaneCoord → I.R}
    (hcore_cont : ∀ c, ContinuousOn (coreRep c) ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c))
    (hcore_ae : ∀ c, t.1 c =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore c)] coreRep c)
    (hcore_compat : ∀ c d y, y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore c →
      ((modelWeightedAtlasData hg hp).S.chart c).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart d).source →
      (modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y) ∈
        (modelWeightedAtlasData hg hp).dummyData.puncturedCore d →
      coreRep d ((modelWeightedAtlasData hg hp).S.chart d (((modelWeightedAtlasData hg hp).S.chart c).symm y)) =
        ((modelWeightedAtlasData hg hp).tgt.trans c d (((modelWeightedAtlasData hg hp).S.chart c).symm y)).mulVec
          (coreRep c y))
    (hend_cont : ∀ e, ContinuousOn (endRep e) (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip))
    (hend_per : ∀ e y, y ∈ (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip) →
      endRep e (y + planeDir 0) = endRep e y)
    (hend_ae : ∀ e, t.2 e =ᵐ[volume.restrict (((modelWeightedAtlasData hg hp).dummyData.endData e).region.strip)] endRep e)
    (hcollar : ∀ e y, y ∈ ((modelWeightedAtlasData hg hp).dummyData.endData e).collar →
      coreRep ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
        (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
      (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec (endRep e y))
    (j : Fin g.D.N) (h0 : p.1 j = 0) (b : Bool) :
    ∃ r : ℝ, energy g p (.inr (j, b)) (reconstructedSec hg hp coreRep endRep) r := by
  let sec := reconstructedSec hg hp coreRep endRep
  let reg0 : CylinderRegion := PieceKind.bubbleEnd.region
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hstrip_buf : reg0.strip ⊆ buffer g p (.inr (j, b)) := fun y hy => ⟨hy.le, Or.inl h0⟩
  have hstrip_wide : reg0.strip ⊆ wide (p.1 j) := fun y hy => Fibres.Cover.valid_mem_wide (hstrip_buf hy)
  have hcont : ContinuousOn (viewed g p sec (.inr (j, b))) reg0.strip := fun z hz => by
    obtain ⟨W, hWo, hzW, hWc, _⟩ := viewed_local_sobolev hg hp ht hcore_cont hcore_ae hcore_compat
      hend_cont hend_per hend_ae hcollar (.inr (j, b)) (hstrip_buf hz)
    exact ((hWc z hzW).continuousAt (hWo.mem_nhds hzW)).continuousWithinAt
  have hper : IsPeriodicIn reg0 (viewed g p sec (.inr (j, b))) :=
    (ae_restrict_iff' reg0.isOpen_strip.measurableSet).mpr
      (ae_of_all _ fun y hy => viewed_cyl_periodic hg hp sec j b (hstrip_wide hy))
  have hloc : IsChartSobolevLocVec reg0.strip (g.D.k - 1) 2 (viewed g p sec (.inr (j, b))) :=
    localFromCover fun z hz => by
      obtain ⟨W, hWo, hzW, _, hWs⟩ := viewed_local_sobolev hg hp ht hcore_cont hcore_ae hcore_compat
        hend_cont hend_per hend_ae hcollar (.inr (j, b)) (hstrip_buf hz)
      exact ⟨W, hzW, hWo, hWs⟩
  obtain ⟨Gj, hG⟩ := glueOrdered reg0.isOpen_strip hloc
  have h0c : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1c : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  let U_comp : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 2}
  let U_tail : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < 1 ∧ 2 < y 1}
  have hUc_open : IsOpen U_comp :=
    (isOpen_lt continuous_const h0c).inter
      ((isOpen_lt h0c continuous_const).inter
        ((isOpen_lt continuous_const h1c).inter (isOpen_lt h1c continuous_const)))
  have hUc_sub_strip : U_comp ⊆ reg0.strip := fun y hy => hy.2.2.1
  let K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 2}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const h0c).inter
      ((isClosed_le h0c continuous_const).inter
        ((isClosed_le continuous_const h1c).inter (isClosed_le h1c continuous_const)))
  have hK_sub_ball : K ⊆ Metric.closedBall (0 : PlaneCoord) 3 := by
    intro y hy; rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    exact le_of_sq_le_sq (by rw [hnorm]; nlinarith [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]) (by norm_num)
  have hUc_cl_sub_K : closure U_comp ⊆ K :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩) hK_closed
  have hUc_cl_cpt : IsCompact (closure U_comp) :=
    (isCompact_closedBall (0 : PlaneCoord) 3).of_isClosed_subset isClosed_closure
      (hUc_cl_sub_K.trans hK_sub_ball)
  have hUc_cl_buf : closure U_comp ⊆ buffer g p (.inr (j, b)) :=
    hUc_cl_sub_K.trans fun y hy => ⟨hy.2.2.1, Or.inl h0⟩
  obtain ⟨_, hUc_sob⟩ := sobolev_of_compact_in_buffer hg hp ht hcore_cont hcore_ae hcore_compat
    hend_cont hend_per hend_ae hcollar (.inr (j, b)) hUc_open hUc_cl_cpt hUc_cl_buf
  obtain ⟨G_box, hG_box, hint_box⟩ := hasCovJet_of_isChartSobolevVec hUc_open hUc_sob
  have hwt_comp : weightedFinite (volume.restrict U_comp) (g.D.k - 1) g.D.δ reg0.distance
      (pieceJets 0 (viewed g p sec (.inr (j, b))) Gj) := by
    have hG_eq : ∀ w : List (Fin 2), w.length ≤ g.D.k - 1 →
        Gj w =ᵐ[volume.restrict U_comp] G_box w := fun w hw =>
      wordUnique hUc_open w (restrictWord reg0.isOpen_strip hUc_open hUc_sub_strip (hG w hw)) (hG_box w hw)
    have hpj_eq : (fun x => ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (viewed g p sec (.inr (j, b))) Gj x m) ^ 2) =ᵐ[volume.restrict U_comp]
        (fun x => ∑ m ∈ Finset.range (g.D.k - 1 + 1),
          (pieceJets 0 (viewed g p sec (.inr (j, b))) G_box x m) ^ 2) := by
      have hall : ∀ᵐ x ∂(volume.restrict U_comp),
          ∀ m ∈ Finset.range (g.D.k - 1 + 1),
            ∀ u : Fin m → Fin 2, Gj (List.ofFn u) x = G_box (List.ofFn u) x := by
        refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun m hm => ae_all_iff.mpr fun u => ?_
        exact hG_eq (List.ofFn u) (by rw [List.length_ofFn]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      filter_upwards [hall] with x hx
      refine Finset.sum_congr rfl fun m hm => ?_
      cases m with
      | zero => rfl
      | succ m' =>
        rw [pieceJets_succ_sq, pieceJets_succ_sq]
        refine Finset.sum_congr rfl fun u _ => ?_; rw [hx (m' + 1) hm u]
    refine (hint_box.const_mul (Real.exp (2 * g.D.δ * 2))).mono' ?_ ?_
    · refine (hint_box.aestronglyMeasurable.congr hpj_eq.symm).mul ?_
      exact (Real.continuous_exp.comp (continuous_const.mul reg0.continuous_distance)).aestronglyMeasurable
    · filter_upwards [hpj_eq, ae_restrict_mem hUc_open.measurableSet] with x hx hxU
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Real.exp_pos _).le), hx, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by change x 1 - 0 ≤ 2; linarith [hxU.2.2.2]) (by linarith))
  have hwt_tail : weightedFinite (volume.restrict U_tail) (g.D.k - 1) g.D.δ reg0.distance
      (pieceJets 0 (viewed g p sec (.inr (j, b))) Gj) :=
    endTail_weightedFinite hg hp ht hcore_compat hend_per hend_ae hcollar j h0 b hcont hG
  have hper_ae : (reg0.period : Set PlaneCoord) =ᵐ[volume] ((U_comp ∪ U_tail) : Set PlaneCoord) := by
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · have hdiff : reg0.period \ (U_comp ∪ U_tail) ⊆
          {y : PlaneCoord | y 0 = 0} ∪
            ({y : PlaneCoord | y 1 = 0} ∪ {y : PlaneCoord | y 1 = 2}) := by
        rintro y ⟨⟨h0le, h0lt, h1le⟩, hnU⟩
        by_cases h0eq : y 0 = 0
        · exact Or.inl h0eq
        · by_cases h1eq0 : y 1 = 0
          · exact Or.inr (Or.inl h1eq0)
          · by_cases h1eq2 : y 1 = 2
            · exact Or.inr (Or.inr h1eq2)
            · have h0gt : 0 < y 0 := lt_of_le_of_ne h0le (Ne.symm h0eq)
              have h1gt : 0 < y 1 := lt_of_le_of_ne h1le (Ne.symm h1eq0)
              rcases lt_or_gt_of_ne h1eq2 with hlt2 | hgt2
              · exact (hnU (Or.inl ⟨h0gt, h0lt, h1gt, hlt2⟩)).elim
              · exact (hnU (Or.inr ⟨h0gt, h0lt, hgt2⟩)).elim
      exact measure_mono_null hdiff
        (measure_union_null (volume_coord_eq_zero 0 0)
          (measure_union_null (volume_coord_eq_zero 1 0) (volume_coord_eq_zero 1 2)))
    · have hsub : U_comp ∪ U_tail ⊆ reg0.period := by
        rintro y (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1.le, h2, h3.le⟩
        · exact ⟨h1.le, h2, show (0 : ℝ) ≤ y 1 by linarith⟩
      rw [Set.diff_eq_empty.mpr hsub]; simp
  have hwt_per : weightedFinite (volume.restrict reg0.period) (g.D.k - 1) g.D.δ reg0.distance
      (pieceJets 0 (viewed g p sec (.inr (j, b))) Gj) := by
    rw [Measure.restrict_congr_set hper_ae]
    exact IntegrableOn.union hwt_comp hwt_tail
  refine ⟨frameNormSq (0 : Vec I) + weightedIntegral (volume.restrict reg0.period)
      (g.D.k - 1) g.D.δ reg0.distance (pieceJets 0 (viewed g p sec (.inr (j, b))) Gj), ?_⟩
  simp only [energy, localSq, if_pos h0, OpenPiece]
  exact ⟨hcont, hper, trivial, Gj, hG, hwt_per, rfl⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
