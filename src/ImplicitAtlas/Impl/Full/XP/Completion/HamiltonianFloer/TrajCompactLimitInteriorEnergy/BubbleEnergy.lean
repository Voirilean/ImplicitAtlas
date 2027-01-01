import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy.MainEnergy
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ActivityMeasure
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.GraphLimit
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2400000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitInteriorSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

section SubadditivityZero

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

omit [FiniteDimensional ℝ E] in
theorem floerEnergyOn_eq_floerActivityOn_of_n_eq_zero
    {σ : AN.FloerHamiltonianSimplex M.symp 0}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)} {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (S : Set a.tree.Preimage) :
    floerEnergyOn σ a S = floerActivityOn σ a S := by
  unfold floerActivityOn morseVariationOn morseVelocityNorm
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero,
    MeasureTheory.lintegral_zero, Finset.sum_const_zero, add_zero]

theorem floerEnergyOn_le_finset_cover_of_n_eq_zero
    {σ : AN.FloerHamiltonianSimplex M.symp 0}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)} {k : ℕ}
    (a : FloerTrajectory σ γm γp k) {ι : Type*} (t : Finset ι)
    (U : ι → Set a.tree.Preimage) (hU : ∀ j ∈ t, IsOpen (U j))
    (S : Set a.tree.Preimage) (hS : S ⊆ ⋃ j ∈ t, U j) :
    floerEnergyOn σ a.toData S ≤ ∑ j ∈ t, floerEnergyOn σ a.toData (U j) := by
  letI : MeasurableSpace a.tree.Preimage := borel a.tree.Preimage
  haveI : BorelSpace a.tree.Preimage := ⟨rfl⟩
  have hopen : IsOpen (⋃ j ∈ t, U j) := isOpen_biUnion fun j hj => hU j hj
  have h1 : floerEnergyOn σ a.toData S ≤ ActivityMeasure.floerActivityMeasure a (⋃ j ∈ t, U j) := by
    rw [ActivityMeasure.floerActivityMeasure_apply a hopen.measurableSet,
      floerEnergyOn_eq_floerActivityOn_of_n_eq_zero]
    exact ActivityMeasure.floerActivityOn_mono a.toData hS
  calc floerEnergyOn σ a.toData S
      ≤ ActivityMeasure.floerActivityMeasure a (⋃ j ∈ t, U j) := h1
    _ ≤ ∑ j ∈ t, ActivityMeasure.floerActivityMeasure a (U j) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ j ∈ t, floerEnergyOn σ a.toData (U j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ActivityMeasure.floerActivityMeasure_apply a (hU j hj).measurableSet,
          ← floerEnergyOn_eq_floerActivityOn_of_n_eq_zero]

end SubadditivityZero

section CurvePatchLift

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}

theorem exists_curvePatch_lift {A : DM.CurveCharts} (dm : Genus0DMData D.curves A)
    (S : FloerMarkedSeq D x) (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (C0 : FloerInteriorC0Limit S Dom ML) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ P : DM.CurvePatch 0 (2 + S.r), GW.CurvePatchHolomorphic P ∧ Continuous P.total ∧
      ∃ b0 : P.B, Nonempty (GW.MarkedCurve.Iso (P.obj b0).val Dom.L_lim.markedCurve.val) ∧
        ∃ b : ℕ → P.B, Tendsto b atTop (𝓝 b0) ∧
          ∀ᶠ m in atTop,
            Nonempty (GW.MarkedCurve.Iso (P.obj (b m)).val (S.L (c0Seq C0 m)).markedCurve.val) := by
  classical
  have hsr : DM.stableRange 0 (2 + S.r) := by
    unfold DM.stableRange; have := S.r_pos; omega
  have hatlas := dm.atlas S.r hsr
  have hhol := dm.holomorphic S.r hsr
  letI := D.curves.curves 0 (2 + S.r)
  letI := D.curves.points 0 (2 + S.r)
  obtain ⟨-, -, -, -, -, hx, -, -⟩ := hatlas
  have hx' := hx (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)
  have hhol' := hhol (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)
  generalize A 0 (2 + S.r) hsr
    (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve) = P at hx' hhol'
  obtain ⟨⟨b0, hb0⟩, -, hbo, htc, -⟩ := hx'
  have he0 : Nonempty (GW.MarkedCurve.Iso (P.obj b0).val Dom.L_lim.markedCurve.val) := by
    obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ (P.obj b0) Dom.L_lim.markedCurve).1
      (show DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) (P.obj b0) = _ from hb0)
    obtain ⟨e, -⟩ := (DM.iso_mem_iff).1 hf
    exact ⟨e⟩
  haveI : (𝓝 b0).IsCountablyGenerated := by
    rw [← (chartAt (DM.BaseModel 0 (2 + S.r)) b0).symm_map_nhds_eq (mem_chart_source _ b0)]
    haveI : (𝓝 (chartAt (DM.BaseModel 0 (2 + S.r)) b0 b0)).IsCountablyGenerated := by
      change (𝓝 (chartAt (Fin (3 * 0 + (2 + S.r) - 3) → ℂ) b0 b0)).IsCountablyGenerated
      exact Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated
    exact Filter.map.isCountablyGenerated _ _
  obtain ⟨V, hV⟩ := (𝓝 b0).exists_antitone_basis
  let y : ℕ → DM.StableClasses 0 (2 + S.r) :=
    fun m => DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) (S.L (c0Seq C0 m)).markedCurve
  have hy_conv : Tendsto y atTop
      (𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)) := by
    rw [Dom.base_eq]
    exact S.conv.comp (c0Seq_strictMono C0).tendsto_atTop
  have hy : ∀ k, ∀ᶠ m in atTop, y m ∈ P.base '' V k := by
    intro k
    refine hy_conv.eventually (p := fun t => t ∈ P.base '' V k) ?_
    show P.base '' V k ∈ 𝓝 (DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) Dom.L_lim.markedCurve)
    rw [← hb0]
    exact hbo.image_mem_nhds (hV.toHasBasis.mem_of_mem trivial)
  let μ : ℕ → ℕ := fun m => Nat.findGreatest (fun k => y m ∈ P.base '' V k) m
  let b : ℕ → P.B := fun m => if h : y m ∈ P.base '' V (μ m) then h.choose else b0
  have hb : ∀ k, ∀ᶠ m in atTop, b m ∈ V k ∧ P.base (b m) = y m := by
    intro k
    filter_upwards [hy k, eventually_ge_atTop k] with m hm hkm
    have h1 : k ≤ μ m := Nat.le_findGreatest hkm hm
    have h2 : y m ∈ P.base '' V (μ m) :=
      Nat.findGreatest_spec (P := fun k => y m ∈ P.base '' V k) hkm hm
    have h3 : b m = h2.choose := dif_pos h2
    rw [h3]
    exact ⟨hV.antitone h1 h2.choose_spec.1, h2.choose_spec.2⟩
  refine ⟨P, hhol', htc, b0, he0, b, ?_, ?_⟩
  · exact hV.toHasBasis.tendsto_right_iff.2 fun k _ => (hb k).mono fun _ h => h.1
  · refine (hb 0).mono fun m hm => ?_
    obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ (P.obj (b m)) (S.L (c0Seq C0 m)).markedCurve).1
      (show DM.DMcoarsePoint (DM.markedRelation 0 (2 + S.r)) (P.obj (b m)) = y m from hm.2)
    obtain ⟨e, -⟩ := (DM.iso_mem_iff).1 hf
    exact ⟨e⟩

private lemma curveMk_eq_of_non_nodal_bubble {k : ℕ} (T : AN.FloerCylinderTree k)
    (c₀ : T.Branch) (hc₀ : c₀ ≠ T.main (T.pieceOf c₀)) (x₀ : AN.RiemannSphere)
    (hx_nn : ∀ (nd : Fin T.nBubble) (s : Fin 2), (c₀, x₀) ≠ T.bubbleNode nd s)
    {q : T.Preimage} (hq : T.curveMk q = T.curveMk (c₀, x₀)) :
    q = (c₀, x₀) := by
  have hrel : Relation.EqvGen T.GlueRel q (c₀, x₀) := Quotient.exact hq
  have hglue_ne : ∀ a b : T.Preimage, T.GlueRel a b → a ≠ (c₀, x₀) ∧ b ≠ (c₀, x₀) := by
    intro a b hab
    rcases hab with ⟨nd, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
    · exact ⟨(hx_nn nd 0).symm, (hx_nn nd 1).symm⟩
    · constructor
      · intro h
        have h1 : T.main j = c₀ := congrArg Prod.fst h
        have hp : T.pieceOf c₀ = j := by rw [← h1, T.main_piece]
        exact hc₀ (by rw [hp]; exact h1.symm)
      · intro h
        have h1 : T.main ⟨j.val + 1, hj⟩ = c₀ := congrArg Prod.fst h
        have hp : T.pieceOf c₀ = ⟨j.val + 1, hj⟩ := by rw [← h1, T.main_piece]
        exact hc₀ (by rw [hp]; exact h1.symm)
  have hrec : ∀ a b : T.Preimage, Relation.EqvGen T.GlueRel a b →
      (a = (c₀, x₀) → b = (c₀, x₀)) ∧ (b = (c₀, x₀) → a = (c₀, x₀)) := by
    intro a b h
    induction h with
    | rel a b hab =>
      exact ⟨fun ha => (hglue_ne a b hab).1 ha |>.elim, fun hb => (hglue_ne a b hab).2 hb |>.elim⟩
    | refl _ => exact ⟨id, id⟩
    | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
    | trans _ _ _ _ _ ih1 ih2 => exact ⟨fun h => ih2.1 (ih1.1 h), fun h => ih1.2 (ih2.2 h)⟩
  exact (hrec q (c₀, x₀) hrel).2 rfl

private lemma const_on_ball_of_discrete {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {f : ℂ → α} {r : ℝ} (hr : 0 < r) (hf : ContinuousOn f (Metric.ball (0 : ℂ) r))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) : f z = f 0 := by
  by_contra hne
  have hconn := (convex_ball (0 : ℂ) r).isPreconnected
  have h1 : IsOpen (f ⁻¹' {f 0} ∩ Metric.ball (0 : ℂ) r) := by
    have := hf.isOpen_inter_preimage Metric.isOpen_ball (isOpen_discrete ({f 0} : Set α))
    simpa only [Set.inter_comm] using this
  have h2 : IsOpen (f ⁻¹' ({f 0}ᶜ) ∩ Metric.ball (0 : ℂ) r) := by
    have := hf.isOpen_inter_preimage Metric.isOpen_ball (isOpen_discrete ({f 0}ᶜ : Set α))
    simpa only [Set.inter_comm] using this
  have hcov : Metric.ball (0 : ℂ) r ⊆
      (f ⁻¹' {f 0} ∩ Metric.ball (0 : ℂ) r) ∪ (f ⁻¹' ({f 0}ᶜ) ∩ Metric.ball (0 : ℂ) r) := by
    intro w hw
    by_cases h : f w = f 0
    · exact Or.inl ⟨h, hw⟩
    · exact Or.inr ⟨h, hw⟩
  obtain ⟨w, -, ⟨hw1, -⟩, ⟨hw2, -⟩⟩ := hconn _ _ h1 h2 hcov
    ⟨0, Metric.mem_ball_self hr, rfl, Metric.mem_ball_self hr⟩ ⟨z, hz, hne, hz⟩
  exact hw2 hw1

private lemma not_branchPoint_of_non_nodal_bubble {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (c₀ : T.Branch) (hc₀ : c₀ ≠ T.main (T.pieceOf c₀))
    (x₀ : AN.RiemannSphere)
    (hx_nn : ∀ (nd : Fin T.nBubble) (s : Fin 2), (c₀, x₀) ≠ T.bubbleNode nd s) :
    L.presentation.normal.symm (c₀, x₀) ∉ L.markedCurve.val.curve.branchPoints := by
  rintro ⟨p₁, hne, hν⟩
  have hc : T.curveMk (L.presentation.normal p₁) = T.curveMk (c₀, x₀) := by
    rw [← L.presentation.commute p₁]
    change L.presentation.curve (L.markedCurve.val.curve.ν p₁) = _
    rw [← hν]
    change L.presentation.curve (L.presentation.marked.curve.ν (L.presentation.normal.symm (c₀, x₀))) = _
    rw [L.presentation.commute, Homeomorph.apply_symm_apply]
  have hq := curveMk_eq_of_non_nodal_bubble T c₀ hc₀ x₀ hx_nn hc
  have hp : p₁ = L.presentation.normal.symm (c₀, x₀) :=
    L.presentation.normal.injective (hq.trans (L.presentation.normal.apply_symm_apply _).symm)
  exact hne hp.symm

private lemma intoUniversal_injective_of_rigid {g m : ℕ} (M : DM.StableMarked g m)
    (hrigid : Subsingleton (DM.automorphismGroup (DM.markedRelation g m) M.val)) :
    Function.Injective (GW.intoUniversal M) := by
  intro x y hxy
  have hrel := Quotient.exact (s := DM.UniversalCurve.setoid (DM.markedRelation g m)) hxy
  obtain ⟨f, hf_iso, hf_mark, hfx⟩ := hrel
  let g_aut : DM.automorphismGroup (DM.markedRelation g m) M.val := ⟨f, hf_iso, hf_mark⟩
  have hg1 : g_aut = 1 := Subsingleton.elim g_aut 1
  have hfeq : f x = x := by
    have := congrArg (fun a : DM.automorphismGroup (DM.markedRelation g m) M.val => a.1 x) hg1
    exact this
  exact hfeq.symm.trans hfx

end CurvePatchLift

section BubbleEnergyConvergence

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {σ : AN.FloerHamiltonianSimplex M.symp 0}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last 0)}
  {D : GraphMetric (GraphSpace X 0)} {x : ℕ → FloerModuli σ γm γp}

private lemma floerSimplex_zero_eq (p q : AN.FloerSimplex 0) : p = q :=
  Subtype.ext (funext fun j => Fin.elim0 j)

private lemma exists_valid_large_s {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (hcf : GW.ContinuousFibres D.curves)
    (j : Fin k) (endPt : AN.RiemannSphere)
    (hend : endPt = T.negEnd j ∨ endPt = T.posEnd j) (R ε : ℝ) (hε : 0 < ε) :
    letI := D.curves.points 0 (2 + r)
    ∃ y : AN.RiemannSphere,
      Valid T (T.main j, y) ∧
      dist (L.point (T.main j, y)) (L.point (T.main j, endPt)) < ε ∧
      R < |(coords T (T.main j, y)).2| := by
  letI := D.curves.points 0 (2 + r)
  have hcont_pt : Continuous (fun y : AN.RiemannSphere => L.point (T.main j, y)) := by
    have h1 : (fun y : AN.RiemannSphere => L.point (T.main j, y)) =
        fun y => GW.intoUniversal L.markedCurve
          (L.markedCurve.val.curve.ν (L.presentation.normal.symm (T.main j, y))) := by
      ext y
      unfold FloerAuxMarks.point
      have hcomm := L.presentation.commute (L.presentation.normal.symm (T.main j, y))
      rw [Homeomorph.apply_symm_apply] at hcomm
      rw [← hcomm, Homeomorph.symm_apply_apply]
      rfl
    rw [h1]
    exact ((hcf 0 (2 + r) L.markedCurve).comp L.markedCurve.val.curve.isQuotientMap.continuous).comp
      (L.presentation.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id))
  haveI : T2Space AN.RiemannSphere := AN.riemannSphereSurface.hausdorff
  let K_box : Set AN.RiemannSphere :=
    (fun q : ℝ × ℝ => (ActivityMeasure.mainHomeo T j).symm
      (OnePoint.some (Complex.exp ((q.2 : ℂ) + Complex.I * (q.1 : ℂ))))) ''
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-|R| - 1) (|R| + 1))
  have hK_compact : IsCompact K_box := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    have h_exp : Continuous (fun q : ℝ × ℝ =>
        Complex.exp ((q.2 : ℂ) + Complex.I * (q.1 : ℂ))) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))
    exact (ActivityMeasure.mainHomeo T j).symm.continuous.comp (OnePoint.continuous_coe.comp h_exp)
  have hK_closed : IsClosed K_box := hK_compact.isClosed
  have hend_not_mem : endPt ∉ K_box := by
    rintro ⟨q, -, hq⟩
    dsimp only at hq
    rw [ActivityMeasure.mainHomeo_symm_eq] at hq
    have hprop := ((T.mainEquiv j).symm ((q.1 : AN.AngleCircle), q.2)).2
    rcases hend with rfl | rfl
    · exact hprop.1 hq
    · exact hprop.2 hq
  let U : Set AN.RiemannSphere :=
    K_boxᶜ ∩ {y : AN.RiemannSphere | dist (L.point (T.main j, y)) (L.point (T.main j, endPt)) < ε}
  have hU_open : IsOpen U :=
    hK_closed.isOpen_compl.inter (isOpen_lt (hcont_pt.dist continuous_const) continuous_const)
  have hend_mem : endPt ∈ U := ⟨hend_not_mem, by simp [hε]⟩
  have hne : (U ∩ ({T.negEnd j, T.posEnd j} : Set AN.RiemannSphere)ᶜ).Nonempty := by
    haveI : (𝓝[≠] endPt).NeBot := neBot_nhdsNE_surface endPt
    have hU' : U \ {T.negEnd j, T.posEnd j} ∈ 𝓝[≠] endPt := by
      have hother : ∃ z : AN.RiemannSphere, z ≠ endPt ∧ ({T.negEnd j, T.posEnd j} : Set AN.RiemannSphere) = {endPt, z} := by
        rcases hend with rfl | rfl
        · exact ⟨T.posEnd j, (T.negEnd_ne_posEnd j).symm, rfl⟩
        · exact ⟨T.negEnd j, T.negEnd_ne_posEnd j, Set.pair_comm _ _⟩
      obtain ⟨z, hz_ne, hz_eq⟩ := hother
      have hopen2 : IsOpen (U \ {z}) := hU_open.sdiff isClosed_singleton
      have hmem2 : endPt ∈ U \ {z} := ⟨hend_mem, hz_ne.symm⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen2.mem_nhds hmem2), self_mem_nhdsWithin] with y hy1 hy2
      refine ⟨hy1.1, ?_⟩
      rw [hz_eq]
      rintro (rfl | rfl)
      · exact hy2 rfl
      · exact hy1.2 rfl
    obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem hU'
    exact ⟨y, hy1, hy2⟩
  obtain ⟨y, ⟨hyK, hy_dist⟩, hy_ends⟩ := hne
  have hy_ne : y ≠ T.negEnd j ∧ y ≠ T.posEnd j := by
    simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hy_ends
  have hval : Valid T (T.main j, y) := by
    unfold Valid
    rw [T.main_piece j, AN.cylinderDomain]
    simp only [↓reduceIte, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact hy_ne
  refine ⟨y, hval, hy_dist, ?_⟩
  by_contra hle
  push_neg at hle
  apply hyK
  let c_y : AN.Cylinder := T.mainEquiv j ⟨y, hy_ne⟩
  have hc_y_eq : c_y = coords T (T.main j, y) := by
    unfold coords; rw [T.main_piece j]; rfl
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let t₀ : ℝ := Quotient.out c_y.1
  let m_t : ℤ := ⌊t₀ / (2 * Real.pi)⌋
  let t_r : ℝ := t₀ - (m_t : ℝ) * (2 * Real.pi)
  have ht_r_mem : t_r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hfl1 : (m_t : ℝ) * (2 * Real.pi) ≤ t₀ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hfl2 : t₀ < ((m_t : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    exact ⟨by dsimp only [t_r]; linarith, by dsimp only [t_r]; linarith⟩
  have ht_r_eq : (t_r : AN.AngleCircle) = c_y.1 := by
    have h1 : (t_r : AN.AngleCircle) = (t₀ : AN.AngleCircle) - ((m_t : ℝ) * (2 * Real.pi) : AN.AngleCircle) := by
      simp only [t_r, QuotientAddGroup.mk_sub]
    have hm0 : ((m_t : ℝ) * (2 * Real.pi) : AN.AngleCircle) = 0 := by
      rw [show (m_t : ℝ) * (2 * Real.pi) = m_t • (2 * Real.pi) by rw [zsmul_eq_mul]]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨m_t, rfl⟩
    rw [h1, hm0, sub_zero]
    exact Quotient.out_eq c_y.1
  refine ⟨(t_r, c_y.2), ⟨ht_r_mem, ?_, ?_⟩, ?_⟩
  · rw [hc_y_eq]; linarith [le_abs_self R, neg_le_abs R, (abs_le.mp hle).1]
  · rw [hc_y_eq]; linarith [le_abs_self R, neg_le_abs R, (abs_le.mp hle).2]
  · dsimp only
    rw [ActivityMeasure.mainHomeo_symm_eq T j (t_r, c_y.2), ht_r_eq]
    exact congrArg Subtype.val ((T.mainEquiv j).symm_apply_apply ⟨y, hy_ne⟩)

theorem bubble_ball_energy_tendsto_zero {A : DM.CurveCharts}
    (dm : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (S : FloerMarkedSeq D x) (hNC : S.NoConcentration)
    (Dom : FloerDomainLimit S) (ML : FloerMorseLimit S Dom)
    (GT : FloerGraphTarget σ) (C0 : FloerInteriorC0Limit S Dom ML)
    (c₀ : Dom.tree.Branch) (hc₀ : c₀ ≠ Dom.tree.main (Dom.tree.pieceOf c₀))
    (x₀ : AN.RiemannSphere)
    (hx_nn : ∀ (nd : Fin Dom.tree.nBubble) (s : Fin 2), (c₀, x₀) ≠ Dom.tree.bubbleNode nd s)
    (hconst : ∀ y₁ y₂ : AN.RiemannSphere,
      C0.map (Dom.tree.pieceOf c₀) c₀ y₁ = C0.map (Dom.tree.pieceOf c₀) c₀ y₂) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ r₀ : ℝ, 0 < r₀ ∧
      Tendsto (fun m =>
        let a := (S.rep (c0Seq C0 m)).1.2
        floerEnergyOn σ a.toData
          {q : a.tree.Preimage |
            dist ((S.L (c0Seq C0 m)).point q) (Dom.L_lim.point (c₀, x₀)) < r₀})
        atTop (𝓝 0) := by
  classical
  letI := D.curves.points 0 (2 + S.r)
  letI := GT.normE
  letI := GT.spaceE
  letI := GT.fdE
  letI := GT.topX
  letI := GT.chartX
  letI := GT.topP
  letI := GT.compactP
  letI := GT.t2P
  letI : T2Space GT.X_big := GT.M_big.hausdorff
  let i₀ : Fin Dom.k := Dom.tree.pieceOf c₀
  let q₀ : Dom.tree.Preimage := (c₀, x₀)
  let t_star : AN.AngleCircle := (Dom.tree.cylinder i₀ c₀ x₀).1
  let s_star : ℝ := (Dom.tree.cylinder i₀ c₀ x₀).2
  let X₀ : X := C0.map i₀ c₀ x₀
  -- Step 1: Universal curve patch and holomorphic disc chart around `q₀`.
  obtain ⟨P, hP_hol, hP_tot, b0, ⟨e0⟩, b, hb_tend, he_ev⟩ :=
    exists_curvePatch_lift dm S Dom ML C0
  let p₀ : (P.obj b0).val.curve.N := e0.lift.symm (Dom.L_lim.presentation.normal.symm q₀)
  have hp₀_nb : p₀ ∉ (P.obj b0).val.curve.branchPoints := by
    intro hbp
    rcases hbp with ⟨p₁, hne, hν⟩
    apply not_branchPoint_of_non_nodal_bubble Dom.L_lim c₀ hc₀ x₀ hx_nn
    refine ⟨e0.lift p₁, fun heq => hne ?_, ?_⟩
    · have h_eq : e0.lift p₀ = e0.lift p₁ := by
        simpa [p₀] using heq
      exact e0.lift.injective h_eq
    · have h1 := e0.hom_ν p₁
      have h2 := e0.hom_ν p₀
      rw [Diffeomorph.apply_symm_apply] at h2
      rw [← h1, ← h2, hν]
  obtain ⟨Dc, -, hDc0⟩ := exists_discChart P hP_hol b0 p₀ hp₀_nb Set.univ isOpen_univ (Set.mem_univ _)
  -- Step 2: Pick a fixed parameter `θ ∈ GT.T_param` lifting the unique simplex point `vertex 0`.
  obtain ⟨θ, hθ⟩ := GT.paramMap_surj (AN.FloerSimplex.vertex 0)
  -- Step 3: Local facts on `(GT.M_big, GT.J_big)` and small-energy / NoConcentration parameters.
  have hLocBig : GW.LocalFacts GT.J_big :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic.proved GT.M_big GT.J_big
  obtain ⟨δ_mv, C_mv, hδ_mv, hC_mv, hMV⟩ := hLocBig.meanValue
  let ε : ℝ := min (1 / 4) (Real.sqrt (δ_mv / (4 * GT.C_upper)) / 2)
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) ?_
    exact half_pos (Real.sqrt_pos.2 (div_pos hδ_mv (mul_pos (by norm_num) GT.C_upper_pos)))
  have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_sq : GT.C_upper * (2 * ε) ^ 2 ≤ δ_mv / 4 := by
    have h1 : 2 * ε ≤ Real.sqrt (δ_mv / (4 * GT.C_upper)) := by
      have := min_le_right (1 / 4 : ℝ) (Real.sqrt (δ_mv / (4 * GT.C_upper)) / 2)
      linarith
    have h2 : (2 * ε) ^ 2 ≤ δ_mv / (4 * GT.C_upper) := by
      calc (2 * ε) ^ 2 ≤ (Real.sqrt (δ_mv / (4 * GT.C_upper))) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
        _ = δ_mv / (4 * GT.C_upper) :=
            Real.sq_sqrt (le_of_lt (div_pos hδ_mv (mul_pos (by norm_num) GT.C_upper_pos)))
    have hCpos : 0 < GT.C_upper := GT.C_upper_pos
    calc GT.C_upper * (2 * ε) ^ 2 ≤ GT.C_upper * (δ_mv / (4 * GT.C_upper)) :=
          mul_le_mul_of_nonneg_left h2 hCpos.le
      _ = δ_mv / 4 := by field_simp [hCpos.ne']; ring
  let η : ℝ≥0∞ := ENNReal.ofReal (δ_mv / (2 * GT.C_upper))
  have hη_pos : 0 < η :=
    ENNReal.ofReal_pos.2 (div_pos hδ_mv (mul_pos (by norm_num) GT.C_upper_pos))
  obtain ⟨δ_nc, hδ_nc, hNC_ev⟩ := hNC η hη_pos
  -- Limit disc map `q_lim : ℂ → Dom.tree.Preimage`.
  let q_lim : ℂ → Dom.tree.Preimage :=
    fun z => Dom.L_lim.presentation.normal (e0.lift (Dc.lam b0 z))
  have hq_lim_0 : q_lim 0 = q₀ := by
    simp [q_lim, hDc0, p₀]
  have hq_lim_pt : ∀ z ∈ Metric.ball (0 : ℂ) Dc.r,
      Dom.L_lim.point (q_lim z) = P.total (Dc.ψ z b0) := by
    intro z hz
    have h1 : Dom.L_lim.point (q_lim z) =
        GW.intoUniversal Dom.L_lim.markedCurve
          (Dom.L_lim.markedCurve.val.curve.ν (e0.lift (Dc.lam b0 z))) := by
      unfold FloerAuxMarks.point q_lim
      rw [← Dom.L_lim.presentation.commute, Homeomorph.symm_apply_apply]
      rfl
    rw [h1, ← e0.hom_ν, intoUniversal_iso e0, ← total_pt, Dc.pt_lam b0 Dc.mem_V z hz]
  have hq_lim_branch : ∀ z ∈ Metric.ball (0 : ℂ) Dc.r, (q_lim z).1 = c₀ := by
    have hcont : ContinuousOn (fun z => (q_lim z).1) (Metric.ball (0 : ℂ) Dc.r) :=
      continuous_fst.comp_continuousOn
        (Dom.L_lim.presentation.normal.continuous.comp_continuousOn
          (e0.lift.continuous.comp_continuousOn (Dc.hol_lam b0 Dc.mem_V).continuousOn))
    intro z hz
    exact (const_on_ball_of_discrete Dc.pos hcont hz).trans (congrArg Prod.fst hq_lim_0)
  have hq_lim_punct : ∀ z ∈ Metric.ball (0 : ℂ) Dc.r, q_lim z ∈ Dom.tree.puncturedNorm i₀ := by
    intro z hz
    have hbr : (q_lim z).1 = c₀ := hq_lim_branch z hz
    refine ⟨by simp [AN.FloerCylinderTree.PieceNorm, hbr, i₀], ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> intro h
    · exact hc₀ (hbr.symm.trans (congrArg Prod.fst h))
    · exact hc₀ (hbr.symm.trans (congrArg Prod.fst h))
  -- Choose `ρ > 0` with `2 * ρ < Dc.r` so `q_lim` stays inside `δ_nc / 2` of `q₀`.
  have hcont_tot0 : ContinuousAt (fun z : ℂ => P.total (Dc.ψ z b0)) 0 := by
    have hc : ContinuousAt (fun q : ℂ × P.B => P.total (Dc.ψ q.1 q.2)) (0, b0) :=
      hP_tot.continuousAt.comp (Dc.cont.continuousAt
        ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨Metric.mem_ball_self Dc.pos, Dc.mem_V⟩))
    have hpair : ContinuousAt (fun z : ℂ => (z, b0)) 0 :=
      (continuous_id.prod_mk continuous_const).continuousAt
    exact ContinuousAt.comp (f := fun z : ℂ => (z, b0))
      (g := fun q : ℂ × P.B => P.total (Dc.ψ q.1 q.2)) hc hpair
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_ball⟩ := Metric.continuousAt_iff.1 hcont_tot0 (δ_nc / 2) (half_pos hδ_nc)
  let ρ : ℝ := min (Dc.r / 4) (ρ₁ / 3)
  have hρ_pos : 0 < ρ := lt_min (by linarith [Dc.pos]) (by linarith)
  have h2ρ_lt_r : 2 * ρ < Dc.r := by
    have := min_le_left (Dc.r / 4) (ρ₁ / 3)
    linarith [Dc.pos]
  have h2ρ_lt_ρ₁ : 2 * ρ < ρ₁ := by
    have := min_le_right (Dc.r / 4) (ρ₁ / 3)
    linarith
  have hcb2ρ_sub : Metric.closedBall (0 : ℂ) (2 * ρ) ⊆ Metric.ball (0 : ℂ) Dc.r :=
    Metric.closedBall_subset_ball h2ρ_lt_r
  have hq_lim_dist : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * ρ),
      dist (Dom.L_lim.point (q_lim z)) (Dom.L_lim.point q₀) < δ_nc / 2 := by
    intro z hz
    rw [hq_lim_pt z (hcb2ρ_sub hz), ← hq_lim_0, hq_lim_pt 0 (Metric.mem_ball_self Dc.pos)]
    exact hρ₁_ball (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) h2ρ_lt_ρ₁)
  -- Step 4: Obtain tail threshold `M₁` where `b m ∈ Dc.V`, `e_m` exists, and `hNC` holds.
  have hbase_ev : ∀ᶠ m in atTop,
      b m ∈ Dc.V ∧
      Nonempty (GW.MarkedCurve.Iso (P.obj (b m)).val (S.L (c0Seq C0 m)).markedCurve.val) ∧
      (∀ z : DM.PointedClasses 0 (2 + S.r),
        floerActivityOn σ (S.rep (c0Seq C0 m)).1.2.toData
          {q : (S.rep (c0Seq C0 m)).1.2.tree.Preimage |
            dist ((S.L (c0Seq C0 m)).point q) z < δ_nc} ≤ η) := by
    refine (hb_tend.eventually (Dc.isOpen_V.mem_nhds Dc.mem_V)).and ?_
    refine he_ev.and ?_
    exact (c0Seq_strictMono C0).tendsto_atTop.eventually hNC_ev
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.1 hbase_ev
  let e_seq : ∀ m : ℕ, GW.MarkedCurve.Iso (P.obj (b (m + M₁))).val
      (S.L (c0Seq C0 (m + M₁))).markedCurve.val :=
    fun m => (hM₁ (m + M₁) (Nat.le_add_left M₁ m)).2.1.some
  let ψ_seq : ∀ m : ℕ, ℂ → (S.rep (c0Seq C0 (m + M₁))).1.2.tree.Preimage :=
    fun m z => (S.L (c0Seq C0 (m + M₁))).presentation.normal
      ((e_seq m).lift (Dc.lam (b (m + M₁)) z))
  have hb_V : ∀ m : ℕ, b (m + M₁) ∈ Dc.V :=
    fun m => (hM₁ (m + M₁) (Nat.le_add_left M₁ m)).1
  have hNC_seq : ∀ m : ℕ, ∀ z : DM.PointedClasses 0 (2 + S.r),
      floerActivityOn σ (S.rep (c0Seq C0 (m + M₁))).1.2.toData
        {q : (S.rep (c0Seq C0 (m + M₁))).1.2.tree.Preimage |
          dist ((S.L (c0Seq C0 (m + M₁))).point q) z < δ_nc} ≤ η :=
    fun m => (hM₁ (m + M₁) (Nat.le_add_left M₁ m)).2.2
  have hψ_pt : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) Dc.r,
      (S.L (c0Seq C0 (m + M₁))).point (ψ_seq m z) = P.total (Dc.ψ z (b (m + M₁))) := by
    intro m z hz
    have h1 : (S.L (c0Seq C0 (m + M₁))).point (ψ_seq m z) =
        GW.intoUniversal (S.L (c0Seq C0 (m + M₁))).markedCurve
          ((S.L (c0Seq C0 (m + M₁))).markedCurve.val.curve.ν
            ((e_seq m).lift (Dc.lam (b (m + M₁)) z))) := by
      unfold FloerAuxMarks.point ψ_seq
      rw [← (S.L (c0Seq C0 (m + M₁))).presentation.commute, Homeomorph.symm_apply_apply]
      rfl
    rw [h1, ← (e_seq m).hom_ν, intoUniversal_iso (e_seq m), ← total_pt,
      Dc.pt_lam (b (m + M₁)) (hb_V m) z hz]
  have hψ_branch : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) Dc.r,
      (ψ_seq m z).1 = (ψ_seq m 0).1 := by
    intro m
    have hcont : ContinuousOn (fun z => (ψ_seq m z).1) (Metric.ball (0 : ℂ) Dc.r) :=
      continuous_fst.comp_continuousOn
        ((S.L (c0Seq C0 (m + M₁))).presentation.normal.continuous.comp_continuousOn
          ((e_seq m).lift.continuous.comp_continuousOn (Dc.hol_lam _ (hb_V m)).continuousOn))
    intro z hz
    exact const_on_ball_of_discrete Dc.pos hcont hz
  have hψ_tend : ∀ {α : ℕ → ℕ}, Tendsto α atTop atTop →
      ∀ {z : ℕ → ℂ} {z₀ : ℂ}, Tendsto z atTop (𝓝 z₀) → z₀ ∈ Metric.ball (0 : ℂ) Dc.r →
      Tendsto (fun k => (S.L (c0Seq C0 (α k + M₁))).point (ψ_seq (α k) (z k)))
        atTop (𝓝 (Dom.L_lim.point (q_lim z₀))) := by
    intro α hα z z₀ hz hz₀
    have hb_sub : Tendsto (fun k => b (α k + M₁)) atTop (𝓝 b0) :=
      hb_tend.comp ((tendsto_add_atTop_nat M₁).comp hα)
    have htd := tendsto_disc P hP_tot Dc hb_sub hz hz₀
    have hlim_eq : GW.intoUniversal (P.obj b0) ((P.obj b0).val.curve.ν (Dc.lam b0 z₀)) =
        Dom.L_lim.point (q_lim z₀) := by
      rw [hq_lim_pt z₀ hz₀, ← total_pt, Dc.pt_lam b0 Dc.mem_V z₀ hz₀]
    rw [← hlim_eq]
    refine htd.congr' ?_
    filter_upwards [hz.eventually (Metric.isOpen_ball.mem_nhds hz₀)] with k hzk
    rw [← total_pt, Dc.pt_lam (b (α k + M₁)) (hb_V (α k)) (z k) hzk, ← hψ_pt (α k) (z k) hzk]
  -- Step 5: Uniform control on `closedBall 0 (2 * ρ)`: `dist < δ_nc`, `Valid`, piece match,
  -- and `(t, s - sShift - s_star)` within `ε`.
  have hunif_ev : ∀ᶠ m in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * ρ),
      dist ((S.L (c0Seq C0 (m + M₁))).point (ψ_seq m z)) (Dom.L_lim.point q₀) < δ_nc ∧
      Valid (S.rep (c0Seq C0 (m + M₁))).1.2.tree (ψ_seq m z) ∧
      (S.rep (c0Seq C0 (m + M₁))).1.2.tree.pieceOf (ψ_seq m z).1 =
        Dom.pieceIdx (c0Time C0 (m + M₁)) i₀ ∧
      dist (coords (S.rep (c0Seq C0 (m + M₁))).1.2.tree (ψ_seq m z)).1 t_star < ε ∧
      |(coords (S.rep (c0Seq C0 (m + M₁))).1.2.tree (ψ_seq m z)).2 -
        (Dom.sShift (c0Time C0 (m + M₁)) i₀ + s_star)| < ε := by
    by_contra hnot
    obtain ⟨α, hα_mono, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hnot)
    push_neg at hbad
    choose z hz_cb hz_bad using hbad
    haveI : FirstCountableTopology ℂ := UniformSpace.firstCountableTopology ℂ
    obtain ⟨z_star, hz_star_cb, β, hβ_mono, hz_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) (2 * ρ)).tendsto_subseq hz_cb
    let γ : ℕ → ℕ := α ∘ β
    have hγ_top : Tendsto γ atTop atTop := hα_mono.tendsto_atTop.comp hβ_mono.tendsto_atTop
    have hz_star_r : z_star ∈ Metric.ball (0 : ℂ) Dc.r := hcb2ρ_sub hz_star_cb
    have hpt_tend : Tendsto (fun k => (S.L (c0Seq C0 (γ k + M₁))).point (ψ_seq (γ k) (z (β k))))
        atTop (𝓝 (Dom.L_lim.point (q_lim z_star))) :=
      hψ_tend hγ_top hz_tend hz_star_r
    -- First show `dist < δ_nc` eventually.
    have h1_ev : ∀ᶠ k in atTop,
        dist ((S.L (c0Seq C0 (γ k + M₁))).point (ψ_seq (γ k) (z (β k))))
          (Dom.L_lim.point q₀) < δ_nc := by
      have hd0 : dist (Dom.L_lim.point (q_lim z_star)) (Dom.L_lim.point q₀) < δ_nc :=
        lt_trans (hq_lim_dist z_star hz_star_cb) (half_lt_self hδ_nc)
      exact (hpt_tend.dist tendsto_const_nhds).eventually (Iio_mem_nhds hd0)
    -- Next show `Valid` eventually (using `exists_valid_large_s` if not).
    have h2_ev : ∀ᶠ k in atTop,
        Valid (S.rep (c0Seq C0 (γ k + M₁))).1.2.tree (ψ_seq (γ k) (z (β k))) := by
      by_contra hnot_v
      obtain ⟨δ_s, hδ_s_mono, hnv⟩ := extraction_of_frequently_atTop (not_eventually.1 hnot_v)
      let τ : ℕ → ℕ := fun l => γ (δ_s l)
      have hτ_top : Tendsto τ atTop atTop := hγ_top.comp hδ_s_mono.tendsto_atTop
      have hpt_sub : Tendsto (fun l => (S.L (c0Seq C0 (τ l + M₁))).point (ψ_seq (τ l) (z (β (δ_s l)))))
          atTop (𝓝 (Dom.L_lim.point (q_lim z_star))) :=
        hpt_tend.comp hδ_s_mono.tendsto_atTop
      -- For each `l`, `ψ_seq (τ l) (z (β (δ_s l)))` is not `Valid`, so it is a `negEnd` or `posEnd`
      -- on some main branch `j_l`. Approximate it by a `Valid` point with huge `|s|`.
      have hex_approx : ∀ l : ℕ, ∃ q' : (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree.Preimage,
          Valid (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree q' ∧
          dist ((S.L (c0Seq C0 (τ l + M₁))).point q')
            ((S.L (c0Seq C0 (τ l + M₁))).point (ψ_seq (τ l) (z (β (δ_s l))))) <
            1 / ((l : ℝ) + 1) ∧
          |Dom.sShift (c0Time C0 (τ l + M₁)) i₀| + |s_star| + 10 <
            |(coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree q').2| := by
        intro l
        set T_l := (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree
        set q_l := ψ_seq (τ l) (z (β (δ_s l)))
        have hnv_l : ¬ Valid T_l q_l := hnv l
        unfold Valid AN.cylinderDomain at hnv_l
        split_ifs at hnv_l with hmain
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_not] at hnv_l
          let j_l := T_l.pieceOf q_l.1
          obtain ⟨y, hy_val, hy_dist, hy_big⟩ := exists_valid_large_s
            (S.L (c0Seq C0 (τ l + M₁))) hcf j_l q_l.2 hnv_l
            (|Dom.sShift (c0Time C0 (τ l + M₁)) i₀| + |s_star| + 10)
            (1 / ((l : ℝ) + 1)) (by positivity)
          refine ⟨(T_l.main j_l, y), hy_val, ?_, hy_big⟩
          have hq_eq : (T_l.main j_l, q_l.2) = q_l := Prod.ext hmain.symm rfl
          rwa [hq_eq] at hy_dist
        · exact (hnv_l (Set.mem_univ _)).elim
      choose q' hq'_val hq'_dist hq'_big using hex_approx
      have hq'_pt : Tendsto (fun l => (S.L (c0Seq C0 (τ l + M₁))).point (q' l))
          atTop (𝓝 (Dom.L_lim.point (q_lim z_star))) := by
        rw [Metric.tendsto_nhds] at hpt_sub ⊢
        intro r hr
        have hinv : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        filter_upwards [hpt_sub (r / 2) (half_pos hr),
          hinv.eventually (Iio_mem_nhds (half_pos hr))] with l hl1 hl2
        exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith [hq'_dist l])
      have hφ_top : Tendsto (fun l => c0Time C0 (τ l + M₁)) atTop atTop :=
        (c0Time_strictMono C0).tendsto_atTop.comp ((tendsto_add_atTop_nat M₁).comp hτ_top)
      have hpunct := Dom.punctured_tendsto i₀ (q_lim z_star) (hq_lim_punct z_star hz_star_r)
        (fun l => c0Time C0 (τ l + M₁)) hφ_top q' hq'_val hq'_pt
      have hs_eq : (Dom.tree.cylinder i₀ (q_lim z_star).1 (q_lim z_star).2).2 = s_star := by
        have hbr : (q_lim z_star).1 = c₀ := hq_lim_branch z_star hz_star_r
        have hcyl := ActivityMeasure.cylinder_const_of_bubble Dom.tree c₀ hc₀
          (q_lim z_star).2 x₀
        exact congrArg Prod.snd (by
          change Dom.tree.cylinder i₀ (q_lim z_star).1 (q_lim z_star).2 = Dom.tree.cylinder i₀ c₀ x₀
          rw [hbr]; exact hcyl)
      have hs_tend := hpunct.2.2
      rw [hs_eq] at hs_tend
      obtain ⟨l, hl⟩ := (hs_tend.eventually (Metric.ball_mem_nhds s_star (by norm_num : (0 : ℝ) < 1))).exists
      rw [Real.dist_eq] at hl
      have hbig := hq'_big l
      have htri : |(coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2| ≤
          |(coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2 -
            Dom.sShift (c0Time C0 (τ l + M₁)) i₀| +
          |Dom.sShift (c0Time C0 (τ l + M₁)) i₀| := by
        have := abs_add_le
          ((coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2 -
            Dom.sShift (c0Time C0 (τ l + M₁)) i₀)
          (Dom.sShift (c0Time C0 (τ l + M₁)) i₀)
        simpa only [sub_add_cancel] using this
      have htri2 : |(coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2 -
            Dom.sShift (c0Time C0 (τ l + M₁)) i₀| ≤
          |((coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2 -
            Dom.sShift (c0Time C0 (τ l + M₁)) i₀) - s_star| + |s_star| := by
        have := abs_add_le
          (((coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2 -
            Dom.sShift (c0Time C0 (τ l + M₁)) i₀) - s_star) s_star
        simpa only [sub_add_cancel] using this
      change |((coords (S.rep (c0Seq C0 (τ l + M₁))).1.2.tree (q' l)).2 -
        Dom.sShift (c0Time C0 (τ l + M₁)) i₀) - s_star| < 1 at hl
      linarith
    -- Now extract tail threshold `K₀` where `Valid` holds and apply `Dom.punctured_tendsto`.
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 h2_ev
    let φ_sub : ℕ → ℕ := fun k => c0Time C0 (γ (k + K₀) + M₁)
    have hφ_sub : Tendsto φ_sub atTop atTop :=
      (c0Time_strictMono C0).tendsto_atTop.comp
        ((tendsto_add_atTop_nat M₁).comp (hγ_top.comp (tendsto_add_atTop_nat K₀)))
    have hpt_sub : Tendsto (fun k =>
        (S.L (c0Seq C0 (γ (k + K₀) + M₁))).point (ψ_seq (γ (k + K₀)) (z (β (k + K₀)))))
        atTop (𝓝 (Dom.L_lim.point (q_lim z_star))) :=
      hpt_tend.comp (tendsto_add_atTop_nat K₀)
    have hpunct := Dom.punctured_tendsto i₀ (q_lim z_star) (hq_lim_punct z_star hz_star_r)
      φ_sub hφ_sub (fun k => ψ_seq (γ (k + K₀)) (z (β (k + K₀))))
      (fun k => hK₀ (k + K₀) (Nat.le_add_left K₀ k)) hpt_sub
    have hcyl_eq : Dom.tree.cylinder i₀ (q_lim z_star).1 (q_lim z_star).2 = (t_star, s_star) := by
      have hbr : (q_lim z_star).1 = c₀ := hq_lim_branch z_star hz_star_r
      rw [hbr]
      exact ActivityMeasure.cylinder_const_of_bubble Dom.tree c₀ hc₀ (q_lim z_star).2 x₀
    have ht_ev : ∀ᶠ k in atTop,
        dist (coords (S.rep (c0Seq C0 (γ (k + K₀) + M₁))).1.2.tree
          (ψ_seq (γ (k + K₀)) (z (β (k + K₀))))).1 t_star < ε := by
      have h1 := hpunct.2.1
      rw [hcyl_eq] at h1
      exact (Metric.tendsto_nhds.1 h1) ε hε_pos
    have hs_ev : ∀ᶠ k in atTop,
        |(coords (S.rep (c0Seq C0 (γ (k + K₀) + M₁))).1.2.tree
          (ψ_seq (γ (k + K₀)) (z (β (k + K₀))))).2 -
          (Dom.sShift (c0Time C0 (γ (k + K₀) + M₁)) i₀ + s_star)| < ε := by
      have h1 := hpunct.2.2
      rw [hcyl_eq] at h1
      filter_upwards [(Metric.tendsto_nhds.1 h1) ε hε_pos] with k hk
      rw [Real.dist_eq] at hk
      change |((coords (S.rep (c0Seq C0 (γ (k + K₀) + M₁))).1.2.tree
          (ψ_seq (γ (k + K₀)) (z (β (k + K₀))))).2 -
          Dom.sShift (c0Time C0 (γ (k + K₀) + M₁)) i₀) - s_star| < ε at hk
      rwa [sub_sub] at hk
    obtain ⟨k, ⟨hk1, hk_p⟩, hk_t, hk_s⟩ :=
      ((((tendsto_add_atTop_nat K₀).eventually h1_ev).and hpunct.1).and (ht_ev.and hs_ev)).exists
    exact not_lt_of_ge (hz_bad (β (k + K₀)) hk1 (hK₀ (k + K₀) (Nat.le_add_left K₀ k)) hk_p hk_t) hk_s
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1 hunif_ev
  -- Step 6: Shift by `idx m := m + M₂ + M₁` so every index `m : ℕ` satisfies all uniform bounds.
  let idx : ℕ → ℕ := fun m => m + M₂ + M₁
  let e_g : ∀ m : ℕ, GW.MarkedCurve.Iso (P.obj (b (idx m))).val
      (S.L (c0Seq C0 (idx m))).markedCurve.val :=
    fun m => e_seq (m + M₂)
  let ψ_g : ∀ m : ℕ, ℂ → (S.rep (c0Seq C0 (idx m))).1.2.tree.Preimage :=
    fun m => ψ_seq (m + M₂)
  let c_g : ∀ m : ℕ, (S.rep (c0Seq C0 (idx m))).1.2.tree.Branch :=
    fun m => (ψ_g m 0).1
  let φ_g : ∀ m : ℕ, ℂ → AN.RiemannSphere :=
    fun m z => (ψ_g m z).2
  let p_g : ∀ m : ℕ, Fin (S.rep (c0Seq C0 (idx m))).1.1 :=
    fun m => Dom.pieceIdx (c0Time C0 (idx m)) i₀
  let s₀_g : ℕ → ℝ := fun m => Dom.sShift (c0Time C0 (idx m)) i₀ + s_star
  have hψ_g_eq : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) Dc.r, ψ_g m z = (c_g m, φ_g m z) := by
    intro m z hz
    exact Prod.ext (hψ_branch (m + M₂) z hz) rfl
  have hc_g_piece : ∀ m : ℕ, (S.rep (c0Seq C0 (idx m))).1.2.tree.pieceOf (c_g m) = p_g m := by
    intro m
    exact (hM₂ (m + M₂) (Nat.le_add_left M₂ m) 0 (Metric.mem_closedBall_self (by linarith))).2.2.1
  have hφ_hol : ∀ m : ℕ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (φ_g m) (Metric.ball (0 : ℂ) (2 * ρ)) := by
    intro m
    have hsub_r : Metric.ball (0 : ℂ) (2 * ρ) ⊆ Metric.ball (0 : ℂ) Dc.r :=
      Metric.ball_subset_ball h2ρ_lt_r.le
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z => (e_g m).lift (Dc.lam (b (idx m)) z)) (Metric.ball (0 : ℂ) (2 * ρ)) :=
      (e_g m).lift.contMDiff.comp_contMDiffOn
        ((Dc.hol_lam _ (hb_V (m + M₂))).mono hsub_r)
    have h2 := (S.L (c0Seq C0 (idx m))).presentation.forwardHolomorphic (c_g m)
    exact h2.comp h1 fun z hz => hψ_branch (m + M₂) z (hsub_r hz)
  have hφ_inj : ∀ m : ℕ, Set.InjOn (φ_g m) (Metric.ball (0 : ℂ) (2 * ρ)) := by
    intro m z₁ hz₁ z₂ hz₂ heq
    have hz₁r : z₁ ∈ Metric.ball (0 : ℂ) Dc.r := Metric.ball_subset_ball h2ρ_lt_r.le hz₁
    have hz₂r : z₂ ∈ Metric.ball (0 : ℂ) Dc.r := Metric.ball_subset_ball h2ρ_lt_r.le hz₂
    have hψ_eq : ψ_g m z₁ = ψ_g m z₂ := by
      rw [hψ_g_eq m z₁ hz₁r, hψ_g_eq m z₂ hz₂r, heq]
    have hlam_eq : Dc.lam (b (idx m)) z₁ = Dc.lam (b (idx m)) z₂ :=
      (e_g m).lift.injective ((S.L (c0Seq C0 (idx m))).presentation.normal.injective hψ_eq)
    have hφ1 := Dc.φ_ψ (b (idx m)) (hb_V (m + M₂)) z₁ hz₁r
    have hφ2 := Dc.φ_ψ (b (idx m)) (hb_V (m + M₂)) z₂ hz₂r
    rw [← Dc.pt_lam _ (hb_V (m + M₂)) z₁ hz₁r] at hφ1
    rw [← Dc.pt_lam _ (hb_V (m + M₂)) z₂ hz₂r] at hφ2
    rw [← hφ1, ← hφ2, hlam_eq]
  -- Define the lifted `J_big`-holomorphic maps `v_g : ℕ → ℂ → GT.X_big`.
  let v_g : ℕ → ℂ → GT.X_big := fun m z =>
    let a := (S.rep (c0Seq C0 (idx m))).1.2
    GT.mkPoint (a.building.map (p_g m) (c_g m) (φ_g m z))
      (a.tree.cylinder (p_g m) (c_g m) (φ_g m z)).1
      ((a.tree.cylinder (p_g m) (c_g m) (φ_g m z)).2 - s₀_g m) θ
  have hv_props : ∀ m : ℕ,
      GW.HolomorphicOn GT.J_big (v_g m) (Metric.ball (0 : ℂ) (2 * ρ)) ∧
      (∀ (K : Set ℂ), MeasurableSet K → K ⊆ Metric.ball (0 : ℂ) (2 * ρ) →
        floerEnergyOn σ (S.rep (c0Seq C0 (idx m))).1.2.toData
          ((fun y => (c_g m, y)) '' (φ_g m '' K)) ≤
          ENNReal.ofReal GT.C_lower * GW.localEnergy GT.J_big (v_g m) K) ∧
      GW.localEnergy GT.J_big (v_g m) (Metric.ball (0 : ℂ) (2 * ρ)) ≤ ENNReal.ofReal δ_mv := by
    intro m
    let a := (S.rep (c0Seq C0 (idx m))).1.2
    have hθ_m : GT.paramMap θ = a.line.line (p_g m) (s₀_g m) :=
      hθ.trans (floerSimplex_zero_eq _ _)
    have hdom_m : ∀ z ∈ Metric.ball (0 : ℂ) (2 * ρ),
        φ_g m z ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (p_g m) (c_g m) := by
      intro z hz
      have hval := (hM₂ (m + M₂) (Nat.le_add_left M₂ m) z (Metric.ball_subset_closedBall hz)).2.1
      have hbr : (ψ_g m z).1 = c_g m := hψ_branch (m + M₂) z (Metric.ball_subset_ball h2ρ_lt_r.le hz)
      have hpc : a.tree.pieceOf (ψ_g m z).1 = p_g m := by rw [hbr]; exact hc_g_piece m
      unfold Valid at hval
      change (ψ_g m z).2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
        (a.tree.pieceOf (ψ_g m z).1) (ψ_g m z).1 at hval
      rwa [hpc, hbr] at hval
    have hcoords_g : ∀ z ∈ Metric.ball (0 : ℂ) (2 * ρ),
        a.tree.cylinder (p_g m) (c_g m) (φ_g m z) = coords a.tree (ψ_g m z) := by
      intro z hz
      have hbr : (ψ_g m z).1 = c_g m := hψ_branch (m + M₂) z (Metric.ball_subset_ball h2ρ_lt_r.le hz)
      have hpc : a.tree.pieceOf (ψ_g m z).1 = p_g m := by rw [hbr]; exact hc_g_piece m
      unfold coords
      rw [hpc, hbr]
    have hs_lt1 : ∀ z ∈ Metric.ball (0 : ℂ) (2 * ρ),
        |(a.tree.cylinder (p_g m) (c_g m) (φ_g m z)).2 - s₀_g m| < 1 := by
      intro z hz
      rw [hcoords_g z hz]
      have hsε := (hM₂ (m + M₂) (Nat.le_add_left M₂ m) z (Metric.ball_subset_closedBall hz)).2.2.2.2
      exact lt_trans hsε (lt_trans hε_lt_half (by norm_num))
    have hgt := GT.holomorphic_and_energy a (p_g m) (s₀_g m) θ hθ_m (c_g m) (hc_g_piece m)
      (Metric.ball (0 : ℂ) (2 * ρ)) Metric.isOpen_ball (φ_g m) (hφ_hol m) (hφ_inj m)
      hdom_m hs_lt1
    refine ⟨hgt.1, hgt.2.1, ?_⟩
    have hub := hgt.2.2 t_star (s₀_g m) ε hε_pos hε_lt_half fun _ z hz => by
      rw [hcoords_g z hz]
      have hm := hM₂ (m + M₂) (Nat.le_add_left M₂ m) z (Metric.ball_subset_closedBall hz)
      exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩
    have himg_sub : (fun y => (c_g m, y)) '' (φ_g m '' Metric.ball (0 : ℂ) (2 * ρ)) ⊆
        {q : a.tree.Preimage | dist ((S.L (c0Seq C0 (idx m))).point q) (Dom.L_lim.point q₀) < δ_nc} := by
      rintro q ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hqeq : (c_g m, φ_g m z) = ψ_g m z :=
        (hψ_g_eq m z (Metric.ball_subset_ball h2ρ_lt_r.le hz)).symm
      change dist ((S.L (c0Seq C0 (idx m))).point (c_g m, φ_g m z)) (Dom.L_lim.point q₀) < δ_nc
      rw [hqeq]
      exact (hM₂ (m + M₂) (Nat.le_add_left M₂ m) z (Metric.ball_subset_closedBall hz)).1
    have hE_le_η : floerEnergyOn σ a.toData
        ((fun y => (c_g m, y)) '' (φ_g m '' Metric.ball (0 : ℂ) (2 * ρ))) ≤ η := by
      rw [floerEnergyOn_eq_floerActivityOn_of_n_eq_zero]
      exact (ActivityMeasure.floerActivityOn_mono a.toData himg_sub).trans
        (hNC_seq (m + M₂) (Dom.L_lim.point q₀))
    calc GW.localEnergy GT.J_big (v_g m) (Metric.ball (0 : ℂ) (2 * ρ))
        ≤ ENNReal.ofReal GT.C_upper *
            (floerEnergyOn σ a.toData
              ((fun y => (c_g m, y)) '' (φ_g m '' Metric.ball (0 : ℂ) (2 * ρ))) +
              ENNReal.ofReal ((2 * ε) ^ 2)) := hub
      _ ≤ ENNReal.ofReal GT.C_upper * (η + ENNReal.ofReal ((2 * ε) ^ 2)) :=
            mul_le_mul_left' (add_le_add_right hE_le_η _) _
      _ = ENNReal.ofReal (GT.C_upper * (δ_mv / (2 * GT.C_upper) + (2 * ε) ^ 2)) := by
            rw [← ENNReal.ofReal_add (le_of_lt (div_pos hδ_mv (mul_pos (by norm_num) GT.C_upper_pos)))
              (sq_nonneg _), ← ENNReal.ofReal_mul GT.C_upper_pos.le]
      _ ≤ ENNReal.ofReal δ_mv := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hCne : GT.C_upper ≠ 0 := GT.C_upper_pos.ne'
            have h1 : GT.C_upper * (δ_mv / (2 * GT.C_upper)) = δ_mv / 2 := by
              field_simp [hCne]; ring
            rw [mul_add, h1]
            linarith [hε_sq, hδ_mv]
  -- Step 7: Uniform energy density bound on `Metric.ball 0 ρ` via `hMV`, then compactness
  -- + pointwise convergence to the constant `GT.mkPoint X₀ t_star 0 θ` yields local energy → 0.
  let B : ℝ := C_mv * δ_mv / ρ ^ 2
  have hv_bdd : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) ρ, GW.energyDensity GT.J_big (v_g m) z ≤ B := by
    intro m z hz
    have hsub : Metric.ball z ρ ⊆ Metric.ball (0 : ℂ) (2 * ρ) := by
      intro w hw
      rw [Metric.mem_ball] at hz hw ⊢
      calc dist w 0 ≤ dist w z + dist z 0 := dist_triangle w z 0
        _ < ρ + ρ := add_lt_add hw hz
        _ = 2 * ρ := by ring
    have hhol_z : GW.HolomorphicOn GT.J_big (v_g m) (Metric.ball z ρ) :=
      ⟨(hv_props m).1.1.mono hsub, fun w hw => (hv_props m).1.2 w (hsub hw)⟩
    have hE_z : GW.localEnergy GT.J_big (v_g m) (Metric.ball z ρ) ≤ ENNReal.ofReal δ_mv := by
      calc GW.localEnergy GT.J_big (v_g m) (Metric.ball z ρ)
          ≤ GW.localEnergy GT.J_big (v_g m) (Metric.ball (0 : ℂ) (2 * ρ)) :=
            MeasureTheory.lintegral_mono_set hsub
        _ ≤ ENNReal.ofReal δ_mv := (hv_props m).2.2
    have hmv_z := hMV (v_g m) z ρ hρ_pos hhol_z hE_z
    have htoReal : (GW.localEnergy GT.J_big (v_g m) (Metric.ball z ρ)).toReal ≤ δ_mv := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_z
      rwa [ENNReal.toReal_ofReal hδ_mv.le] at this
    calc GW.energyDensity GT.J_big (v_g m) z
        ≤ C_mv * (GW.localEnergy GT.J_big (v_g m) (Metric.ball z ρ)).toReal / ρ ^ 2 := hmv_z
      _ ≤ C_mv * δ_mv / ρ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htoReal hC_mv.le) (sq_nonneg _)
  have hv_ptwise : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      Tendsto (fun m => v_g m z) atTop (𝓝 (GT.mkPoint X₀ t_star 0 θ)) := by
    intro z hz
    have hzr : z ∈ Metric.ball (0 : ℂ) Dc.r :=
      Metric.ball_subset_ball (by linarith [h2ρ_lt_r]) hz
    have h2ρ : z ∈ Metric.ball (0 : ℂ) (2 * ρ) :=
      Metric.ball_subset_ball (by linarith) hz
    have hpt_z : Tendsto (fun m => (S.L (c0Seq C0 (idx m))).point (ψ_g m z))
        atTop (𝓝 (Dom.L_lim.point (q_lim z))) :=
      hψ_tend ((tendsto_add_atTop_nat M₂)) tendsto_const_nhds hzr
    have hval_z : ∀ m, Valid (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z) :=
      fun m => (hM₂ (m + M₂) (Nat.le_add_left M₂ m) z (Metric.ball_subset_closedBall h2ρ)).2.1
    have hidx_top : Tendsto idx atTop atTop :=
      (tendsto_add_atTop_nat M₁).comp (tendsto_add_atTop_nat M₂)
    have hX_tend : Tendsto (fun m =>
        (S.rep (c0Seq C0 (idx m))).1.2.building.value (ψ_g m z)) atTop (𝓝 X₀) := by
      have h1 := C0.value_tendsto i₀ (q_lim z) (hq_lim_punct z hzr)
        idx hidx_top (fun m => ψ_g m z) hval_z hpt_z
      have hX_eq : C0.map i₀ (q_lim z).1 (q_lim z).2 = X₀ := by
        have hbr : (q_lim z).1 = c₀ := hq_lim_branch z hzr
        rw [hbr]
        exact hconst (q_lim z).2 x₀
      rwa [hX_eq] at h1
    have hpunct_z := Dom.punctured_tendsto i₀ (q_lim z) (hq_lim_punct z hzr)
      (fun m => c0Time C0 (idx m))
      ((c0Time_strictMono C0).tendsto_atTop.comp hidx_top)
      (fun m => ψ_g m z) hval_z hpt_z
    have hcyl_z : Dom.tree.cylinder i₀ (q_lim z).1 (q_lim z).2 = (t_star, s_star) := by
      have hbr : (q_lim z).1 = c₀ := hq_lim_branch z hzr
      rw [hbr]
      exact ActivityMeasure.cylinder_const_of_bubble Dom.tree c₀ hc₀ (q_lim z).2 x₀
    have ht_tend := hpunct_z.2.1
    rw [hcyl_z] at ht_tend
    have hs_tend : Tendsto (fun m =>
        (coords (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z)).2 - s₀_g m)
        atTop (𝓝 (0 : ℝ)) := by
      have h1 := hpunct_z.2.2
      rw [hcyl_z] at h1
      have h2 := h1.sub_const s_star
      rw [sub_self] at h2
      refine h2.congr fun m => ?_
      show (coords (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z)).2 -
          Dom.sShift (c0Time C0 (idx m)) i₀ - s_star =
        (coords (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z)).2 -
          (Dom.sShift (c0Time C0 (idx m)) i₀ + s_star)
      ring
    have hprod := hX_tend.prod_mk_nhds (ht_tend.prod_mk_nhds (hs_tend.prod_mk_nhds (tendsto_const_nhds (x := θ))))
    have hmk := (GT.mkPoint_cont.tendsto (X₀, t_star, (0 : ℝ), θ)).comp hprod
    refine hmk.congr fun m => ?_
    have hbr : (ψ_g m z).1 = c_g m := hψ_branch (m + M₂) z hzr
    have hpc : (S.rep (c0Seq C0 (idx m))).1.2.tree.pieceOf (ψ_g m z).1 = p_g m := by
      rw [hbr]; exact hc_g_piece m
    have hval_eq : (S.rep (c0Seq C0 (idx m))).1.2.building.value (ψ_g m z) =
        (S.rep (c0Seq C0 (idx m))).1.2.building.map (p_g m) (c_g m) (φ_g m z) := by
      unfold AN.FloerSmoothBuilding.value
      rw [hpc, hbr]
    have hcyl_eq : coords (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z) =
        (S.rep (c0Seq C0 (idx m))).1.2.tree.cylinder (p_g m) (c_g m) (φ_g m z) := by
      unfold coords
      rw [hpc, hbr]
    change GT.mkPoint ((S.rep (c0Seq C0 (idx m))).1.2.building.value (ψ_g m z))
        (coords (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z)).1
        ((coords (S.rep (c0Seq C0 (idx m))).1.2.tree (ψ_g m z)).2 - s₀_g m) θ = _
    rw [hval_eq, hcyl_eq]
  have hv_energy_zero : Tendsto
      (fun m => GW.localEnergy GT.J_big (v_g m) (Metric.closedBall (0 : ℂ) (ρ / 2)))
      atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun α hα_mono => ?_
    have hhol_α : ∀ k, GW.HolomorphicOn GT.J_big (v_g (α k)) (Metric.ball (0 : ℂ) ρ) := fun k =>
      ⟨(hv_props (α k)).1.1.mono (Metric.ball_subset_ball (by linarith)),
       fun w hw => (hv_props (α k)).1.2 w (Metric.ball_subset_ball (by linarith) hw)⟩
    obtain ⟨β, v_lim, hβ_mono, _, hv_unif, hv_en⟩ :=
      hLocBig.compactness (Metric.ball (0 : ℂ) ρ) Metric.isOpen_ball
        (fun k => v_g (α k)) B hhol_α (fun k z hz => hv_bdd (α k) z hz)
    have hv_lim_const : ∀ z ∈ Metric.ball (0 : ℂ) ρ, v_lim z = GT.mkPoint X₀ t_star 0 θ := by
      intro z hz
      by_contra hne
      haveI : CompactSpace GT.X_big := GT.M_big.compact
      haveI : T2Space GT.X_big := GT.M_big.hausdorff
      obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation (Ne.symm hne)
      obtain ⟨K, ⟨hK_mem, hK_closed⟩, hK_sub⟩ := (closed_nhds_basis _).mem_iff.1 (hUo.mem_nhds h1)
      let N : Set (GT.X_big × GT.X_big) :=
        (Kᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ U)
      have hN_open : IsOpen N :=
        (hK_closed.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hUo)
      have hN_diag : Set.diagonal GT.X_big ⊆ N := by
        rintro ⟨y, y'⟩ hy
        have heq : y = y' := hy
        subst heq
        rcases Classical.em (y ∈ K) with hcl | hcl
        · exact Or.inr ⟨Set.mem_univ _, hK_sub hcl⟩
        · exact Or.inl ⟨hcl, Set.mem_univ _⟩
      have hconv_z : Tendsto (fun k => v_g (α (β k)) z) atTop (𝓝 (GT.mkPoint X₀ t_star 0 θ)) :=
        (hv_ptwise z hz).comp (hα_mono.tendsto_atTop.comp hβ_mono.tendsto_atTop)
      have hev_N := hv_unif {z} isCompact_singleton (Set.singleton_subset_iff.2 hz) N hN_open hN_diag
      obtain ⟨k, hk1, hk2⟩ :=
        ((hconv_z.eventually hK_mem).and hev_N).exists
      have hmem := hk2 z (Set.mem_singleton z)
      rcases hmem with ⟨hnotcl, -⟩ | ⟨-, hvU⟩
      · exact hnotcl hk1
      · exact Set.disjoint_left.1 hdisj hvU h2
    have hE_lim_zero : GW.localEnergy GT.J_big v_lim (Metric.closedBall (0 : ℂ) (ρ / 2)) = 0 := by
      unfold GW.localEnergy
      have hz : ∫⁻ w in Metric.closedBall (0 : ℂ) (ρ / 2),
            ENNReal.ofReal (GW.energyDensity GT.J_big v_lim w) =
          ∫⁻ _ in Metric.closedBall (0 : ℂ) (ρ / 2), (0 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_closedBall (ae_of_all _ fun w hw => ?_)
        have hwb : w ∈ Metric.ball (0 : ℂ) ρ :=
          Metric.closedBall_subset_ball (by linarith) hw
        have he : v_lim =ᶠ[𝓝 w] fun _ => GT.mkPoint X₀ t_star 0 θ := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hwb] with u hu
          exact hv_lim_const u hu
        have h0 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, GT.E_big) v_lim w (1 : ℂ) : GT.E_big) = 0 := by
          rw [he.mfderiv_eq, mfderiv_const]; rfl
        have h1 : GW.energyDensity GT.J_big v_lim w = 0 := by
          have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, GT.E_big) v_lim w (1 : ℂ) :
              TangentSpace 𝓘(ℝ, GT.E_big) (v_lim w)) = 0 := h0
          unfold GW.energyDensity
          rw [h2, _root_.map_zero, LinearMap.zero_apply]
        rw [h1, ENNReal.ofReal_zero]
      exact hz.trans lintegral_zero
    refine ⟨β, hβ_mono, ?_⟩
    have hconv := hv_en (Metric.closedBall (0 : ℂ) (ρ / 2)) (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (by linarith))
    rwa [hE_lim_zero] at hconv
  -- Step 8: Find `r₀ > 0` whose universal-curve ball is eventually captured by `φ_g m '' closedBall 0 (ρ / 2)`.
  have hcap : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ m in atTop,
      {q : (S.rep (c0Seq C0 (idx m))).1.2.tree.Preimage |
        dist ((S.L (c0Seq C0 (idx m))).point q) (Dom.L_lim.point q₀) < r₀} ⊆
      (fun y => (c_g m, y)) '' (φ_g m '' Metric.closedBall (0 : ℂ) (ρ / 2)) := by
    by_contra hnot
    push_neg at hnot
    have hbad : ∀ k : ℕ, ∃ m ≥ k, ∃ q : (S.rep (c0Seq C0 (idx m))).1.2.tree.Preimage,
        dist ((S.L (c0Seq C0 (idx m))).point q) (Dom.L_lim.point q₀) < 1 / ((k : ℝ) + 1) ∧
        q ∉ (fun y => (c_g m, y)) '' (φ_g m '' Metric.closedBall (0 : ℂ) (ρ / 2)) := by
      intro k
      have hk := hnot (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨m, hmk, hnot_sub⟩ := (Filter.frequently_atTop.1 (not_eventually.1 hk)) k
      obtain ⟨q, hq_in, hq_out⟩ := Set.not_subset.1 hnot_sub
      exact ⟨m, hmk, q, hq_in, hq_out⟩
    choose ms hms q_bad hq_dist hq_out using hbad
    have hms_top : Tendsto ms atTop atTop :=
      tendsto_atTop_mono hms tendsto_id
    have hidx_top : Tendsto idx atTop atTop :=
      (tendsto_add_atTop_nat M₁).comp (tendsto_add_atTop_nat M₂)
    have hb_sub : Tendsto (fun k => b (idx (ms k))) atTop (𝓝 b0) :=
      hb_tend.comp (hidx_top.comp hms_top)
    haveI := P.geom.base_hausdorff
    haveI := P.geom.total_hausdorff
    haveI : FirstCountableTopology P.T := ⟨fun y => by
      rw [← (chartAt (DM.TotalModel 0 (2 + S.r)) y).symm_map_nhds_eq (mem_chart_source _ y)]
      haveI : (𝓝 (chartAt (DM.TotalModel 0 (2 + S.r)) y y)).IsCountablyGenerated := by
        unfold DM.TotalModel
        exact Metric.nhds_basis_ball_inv_nat_succ.isCountablyGenerated
      exact Filter.map.isCountablyGenerated _ _⟩
    let w_bad : ∀ k : ℕ, (P.obj (b (idx (ms k)))).val.curve.N :=
      fun k => (e_g (ms k)).lift.symm ((S.L (c0Seq C0 (idx (ms k)))).presentation.normal.symm (q_bad k))
    have hcomp := P.proper _ hb_sub.isCompact_insert_range
    obtain ⟨y0, -, σ_s, hσ_mono, hy0⟩ := hcomp.tendsto_subseq
      (x := fun k => pt P (b (idx (ms k))) (w_bad k)) (fun k => by
        rw [Set.mem_preimage, proj_pt]
        exact Or.inr ⟨k, rfl⟩)
    have hproj : P.F.proj y0 = b0 := by
      have h1 := (P.F.proj_continuous.tendsto y0).comp hy0
      have h2 : Tendsto (fun k => b (idx (ms (σ_s k)))) atTop (𝓝 b0) :=
        hb_sub.comp hσ_mono.tendsto_atTop
      refine tendsto_nhds_unique (h1.congr fun k => ?_) h2
      exact proj_pt P _ _
    obtain ⟨p_lim, hp_lim⟩ := exists_pt_eq P b0 y0 hproj
    have htot_lim : P.total y0 = Dom.L_lim.point q₀ := by
      have h1 : Tendsto (fun k => P.total (pt P (b (idx (ms (σ_s k)))) (w_bad (σ_s k))))
          atTop (𝓝 (P.total y0)) := (hP_tot.tendsto y0).comp hy0
      have h2 : Tendsto (fun k => (S.L (c0Seq C0 (idx (ms (σ_s k))))).point (q_bad (σ_s k)))
          atTop (𝓝 (Dom.L_lim.point q₀)) := by
        rw [Metric.tendsto_nhds]
        intro r hr
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((σ_s k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
        filter_upwards [hinv.eventually (Iio_mem_nhds hr)] with k hk
        exact lt_trans (hq_dist (σ_s k)) hk
      have heq_fun : ∀ k, P.total (pt P (b (idx (ms (σ_s k)))) (w_bad (σ_s k))) =
          (S.L (c0Seq C0 (idx (ms (σ_s k))))).point (q_bad (σ_s k)) := by
        intro k
        rw [total_pt, ← intoUniversal_iso (e_g (ms (σ_s k))), (e_g (ms (σ_s k))).hom_ν]
        unfold w_bad FloerAuxMarks.point
        rw [Diffeomorph.apply_symm_apply]
        have hcomm := (S.L (c0Seq C0 (idx (ms (σ_s k))))).presentation.commute
          ((S.L (c0Seq C0 (idx (ms (σ_s k))))).presentation.normal.symm (q_bad (σ_s k)))
        rw [Homeomorph.apply_symm_apply] at hcomm
        rw [← hcomm, Homeomorph.symm_apply_apply]
        rfl
      exact tendsto_nhds_unique (h1.congr heq_fun) h2
    -- By rigidity of `Dom.L_lim.markedCurve` and `p₀ ∉ branchPoints`, `p_lim = p₀`.
    have hp_lim_eq : p_lim = p₀ := by
      have hiu : GW.intoUniversal Dom.L_lim.markedCurve
          (Dom.L_lim.markedCurve.val.curve.ν (e0.lift p_lim)) =
          GW.intoUniversal Dom.L_lim.markedCurve
            (Dom.L_lim.markedCurve.val.curve.ν (e0.lift p₀)) := by
        rw [← e0.hom_ν p_lim, ← e0.hom_ν p₀, intoUniversal_iso e0, intoUniversal_iso e0,
          ← total_pt, ← total_pt, hp_lim, htot_lim, ← hq_lim_0,
          hq_lim_pt 0 (Metric.mem_ball_self Dc.pos), ← Dc.pt_lam b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos),
          hDc0]
      have hν_eq := intoUniversal_injective_of_rigid Dom.L_lim.markedCurve Dom.L_lim_rigid hiu
      have hν_eq' : (P.obj b0).val.curve.ν p_lim = (P.obj b0).val.curve.ν p₀ := by
        apply e0.hom.injective
        rw [e0.hom_ν p_lim, e0.hom_ν p₀, hν_eq]
      by_contra hne
      exact hp₀_nb ⟨p_lim, Ne.symm hne, hν_eq'.symm⟩
    have hy0_eq : y0 = Dc.ψ 0 b0 := by
      rw [← hp_lim, hp_lim_eq, ← hDc0, Dc.pt_lam b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos)]
    have hy0_W : y0 ∈ Dc.W := by
      rw [hy0_eq]; exact Dc.mem_W b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos)
    have hy0_φ : Dc.φ y0 ∈ Metric.ball (0 : ℂ) (ρ / 2) := by
      rw [hy0_eq, Dc.φ_ψ b0 Dc.mem_V 0 (Metric.mem_ball_self Dc.pos)]
      exact Metric.mem_ball_self (half_pos hρ_pos)
    have hφ_tend : Tendsto (fun k => Dc.φ (pt P (b (idx (ms (σ_s k)))) (w_bad (σ_s k))))
        atTop (𝓝 (Dc.φ y0)) :=
      (Dc.cont_φ.continuousAt (Dc.isOpen_W.mem_nhds hy0_W)).tendsto.comp hy0
    obtain ⟨k, hkW, hkφ⟩ :=
      ((hy0.eventually (Dc.isOpen_W.mem_nhds hy0_W)).and
        (hφ_tend.eventually (Metric.isOpen_ball.mem_nhds hy0_φ))).exists
    have hlam := Dc.eq_lam (b (idx (ms (σ_s k)))) (hb_V (ms (σ_s k) + M₂)) (w_bad (σ_s k)) hkW
    let z_k : ℂ := Dc.φ (pt P (b (idx (ms (σ_s k)))) (w_bad (σ_s k)))
    have hz_cb : z_k ∈ Metric.closedBall (0 : ℂ) (ρ / 2) := Metric.ball_subset_closedBall hkφ
    have hz_r : z_k ∈ Metric.ball (0 : ℂ) Dc.r := hlam.1
    have hq_eq : (c_g (ms (σ_s k)), φ_g (ms (σ_s k)) z_k) = q_bad (σ_s k) := by
      rw [← hψ_g_eq (ms (σ_s k)) z_k hz_r]
      change (S.L (c0Seq C0 (idx (ms (σ_s k))))).presentation.normal
        ((e_g (ms (σ_s k))).lift (Dc.lam (b (idx (ms (σ_s k)))) z_k)) = q_bad (σ_s k)
      rw [hlam.2]
      unfold w_bad
      rw [Diffeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact hq_out (σ_s k) ⟨φ_g (ms (σ_s k)) z_k, ⟨z_k, hz_cb, rfl⟩, hq_eq⟩
  -- Step 9: Conclude `floerEnergyOn → 0` on the `r₀`-ball via `GT.holomorphic_and_energy` lower bound.
  obtain ⟨r₀, hr₀_pos, hcap_ev⟩ := hcap
  refine ⟨r₀, hr₀_pos, ?_⟩
  rw [← tendsto_add_atTop_iff_nat M₁, ← tendsto_add_atTop_iff_nat M₂]
  have hrhs_tend : Tendsto (fun m =>
      ENNReal.ofReal GT.C_lower * GW.localEnergy GT.J_big (v_g m) (Metric.closedBall (0 : ℂ) (ρ / 2)))
      atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hv_energy_zero (a := ENNReal.ofReal GT.C_lower)
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hcap_ev] with m hm
  have h1 : floerEnergyOn σ (S.rep (c0Seq C0 (idx m))).1.2.toData
      {q : (S.rep (c0Seq C0 (idx m))).1.2.tree.Preimage |
        dist ((S.L (c0Seq C0 (idx m))).point q) (Dom.L_lim.point q₀) < r₀} ≤
      floerEnergyOn σ (S.rep (c0Seq C0 (idx m))).1.2.toData
        ((fun y => (c_g m, y)) '' (φ_g m '' Metric.closedBall (0 : ℂ) (ρ / 2))) := by
    rw [floerEnergyOn_eq_floerActivityOn_of_n_eq_zero, floerEnergyOn_eq_floerActivityOn_of_n_eq_zero]
    exact ActivityMeasure.floerActivityOn_mono _ hm
  exact h1.trans ((hv_props m).2.1 (Metric.closedBall (0 : ℂ) (ρ / 2))
    measurableSet_closedBall (Metric.closedBall_subset_ball (by linarith)))

end BubbleEnergyConvergence

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEnergy
end
