import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.JetBridge
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

/-!
# Target Map Compatibility, Collar Gluing, and Core Disk Sobolev Membership

Proves:
1. Open-subset monotonicity for weak derivatives, covariant jets, and chart Sobolev spaces.
2. Openness of `A.dummyData.puncturedCore a` and `A.dummyData.puncturedOverlap a b`.
3. Punctured compatibility (`IsPuncturedCompatible`) of `(A.tgtMap w η).1`.
4. Collar gluing of `A.tgtMap w η` on every bubble end.
5. `IsChartSobolevVec` on core disk charts `a = .inl i`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

/-! ### 1. Open-subset restriction for weak derivatives, covariant jets, and `IsChartSobolev` -/

lemma isChartTestFunction_mono {V U : Set PlaneCoord} (hVU : V ⊆ U)
    {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction V φ) :
    IsChartTestFunction U φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩

lemma tsupport_fderiv_apply_subset {φ : PlaneCoord → ℝ} (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hnot
  have hev : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ φ x = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  exact hx (by simp [hfd])

lemma chartWeakDeriv_mono_open {V U : Set PlaneCoord} (_hV : IsOpen V) (hU : IsOpen U)
    (hVU : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have h1 := h.2.2 φ (isChartTestFunction_mono hVU hφ)
  have hL : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hVU fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have hR : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hVU fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← hL, ← hR]
  exact h1

lemma chartWeakDerivWord_mono_open {V U : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
    (hVU : V ⊆ U) :
    ∀ {w : List PlaneCoord} {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: _, _, _, ⟨mid, hmid, hd⟩ =>
      ⟨mid, chartWeakDerivWord_mono_open hV hU hVU hmid, chartWeakDeriv_mono_open hV hU hVU hd⟩

lemma isChartSobolev_mono_open {V U : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
    (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) :
    IsChartSobolev V k p f := by
  rcases hf with ⟨G, hG⟩
  refine ⟨G, fun ab hab => ?_⟩
  rcases hG ab hab with ⟨hw, hmeas, hlp⟩
  refine ⟨chartWeakDerivWord_mono_open hV hU hVU hw,
    hmeas.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  exact lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)) hlp

lemma isChartSobolevVec_mono_open {ι : Type*} [Fintype ι] {V U : Set PlaneCoord}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k p f) :
    IsChartSobolevVec V k p f :=
  fun m => isChartSobolev_mono_open hV hU hVU (hf m)

lemma chartWeakCovDeriv_mono_open {ι : Type*} [Fintype ι] {V U : Set PlaneCoord}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U)
    {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ} {d : Fin 2} {f g : PlaneCoord → ι → ℝ}
    (h : chartWeakCovDeriv U Γ d f g) :
    chartWeakCovDeriv V Γ d f g := by
  rcases h with ⟨h', hh', heq⟩
  exact ⟨h', fun i => chartWeakDeriv_mono_open hV hU hVU (hh' i),
    ae_restrict_of_ae_restrict_of_subset hVU heq⟩

lemma chartWeakCovWord_mono_open {ι : Type*} [Fintype ι] {V U : Set PlaneCoord}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U)
    {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ} :
    ∀ {w : List (Fin 2)} {f g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U Γ w f g → chartWeakCovWord V Γ w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: _, _, _, ⟨mid, hmid, hd⟩ =>
      ⟨mid, chartWeakCovWord_mono_open hV hU hVU hmid, chartWeakCovDeriv_mono_open hV hU hVU hd⟩

lemma hasCovJet_mono_open {ι : Type*} [Fintype ι] {V U : Set PlaneCoord}
    (hV : IsOpen V) (hU : IsOpen U) (hVU : V ⊆ U)
    {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ} {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {G : List (Fin 2) → PlaneCoord → ι → ℝ} (hG : HasCovJet U Γ k f G) :
    HasCovJet V Γ k f G :=
  fun w hw => chartWeakCovWord_mono_open hV hU hVU (hG w hw)

/-! ### 2. Openness of `puncturedCore` and `puncturedOverlap` -/

lemma isClosed_excisedSurf {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    let A := modelWeightedAtlasData hg hp
    IsClosed (⋃ e : NodeEnd g p,
      ((A.S.chart (A.endGeom e).chartIdx).symm '' (A.endGeom e).excised)) := by
  let A := modelWeightedAtlasData hg hp
  refine isClosed_iUnion_of_finite fun e => ?_
  have hcomp : IsCompact (((A.S.chart (A.endGeom e).chartIdx).symm) '' (A.endGeom e).excised) :=
    (A.endGeom e).isCompact_excised.image_of_continuousOn
      ((A.contMDiffOn_symm (A.endGeom e).chartIdx).continuousOn.mono (A.endGeom e).excised_sub)
  exact hcomp.isClosed

lemma isOpen_puncturedCore {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) := by
  let A := modelWeightedAtlasData hg hp
  have hopen_core : IsOpen (A.S.core a) := modelCore_isOpen g p a
  have hsub : A.S.core a ⊆ (A.S.chart a).target :=
    subset_closure.trans (modelCore_relCompact hg hp a).2
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.core a) :=
    (A.contMDiffOn_symm a).continuousOn.mono hsub
  exact hcont.isOpen_inter_preimage hopen_core (isClosed_excisedSurf hg hp).isOpen_compl

lemma isOpen_puncturedOverlap {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : ModelChart g p) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedOverlap a b) := by
  let A := modelWeightedAtlasData hg hp
  have hopen_ov : IsOpen (A.S.overlap a b) := A.openOverlaps a b
  have hsub : A.S.overlap a b ⊆ (A.S.chart a).target := fun _ hy => hy.1
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.overlap a b) :=
    (A.contMDiffOn_symm a).continuousOn.mono hsub
  exact hcont.isOpen_inter_preimage hopen_ov (isClosed_excisedSurf hg hp).isOpen_compl

/-! ### 3. Punctured compatibility and collar gluing of `A.tgtMap w η` -/

lemma tgtMap_isPuncturedCompatible {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) :
    (modelWeightedAtlasData hg hp).dummyData.IsPuncturedCompatible
      (modelWeightedAtlasData hg hp).dummyData.tgt
      ((modelWeightedAtlasData hg hp).tgtMap w η).1 := by
  let A := modelWeightedAtlasData hg hp
  intro a b
  refine (ae_restrict_iff' (isOpen_puncturedOverlap hg hp a b).measurableSet).mpr
    (Filter.Eventually.of_forall fun y hy => ?_)
  have hy_tgt : y ∈ (A.S.chart a).target := hy.1.1
  have hz_a : (A.S.chart a).symm y ∈ (A.S.chart a).source := (A.S.chart a).map_target hy_tgt
  have hz_b : (A.S.chart a).symm y ∈ (A.S.chart b).source := hy.1.2
  have hlinv : (A.S.chart b).symm (A.S.chart b ((A.S.chart a).symm y)) = (A.S.chart a).symm y :=
    (A.S.chart b).left_inv hz_b
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := htgt.1 ((A.S.chart a).symm y)
  have hanti_l : ∀ v : ℂ,
      l (Complex.I * v) = -I.J.ac.endo (g.u p ((g.D.norm p).ν ((A.S.chart a).symm y))) (l v) := by
    intro v; simpa [hl] using hanti v
  have htrans := A.tgtTriv_trans a b ((A.S.chart a).symm y) hz_a hz_b l hanti_l
  change A.tgtTriv b ((A.S.chart b).symm (A.S.chart b ((A.S.chart a).symm y)))
      (w.form p η ((A.S.chart b).symm (A.S.chart b ((A.S.chart a).symm y)))
        (A.tgtVec b ((A.S.chart b).symm (A.S.chart b ((A.S.chart a).symm y))))) =
    (A.tgt.trans a b ((A.S.chart a).symm y)).mulVec
      (A.tgtTriv a ((A.S.chart a).symm y)
        (w.form p η ((A.S.chart a).symm y) (A.tgtVec a ((A.S.chart a).symm y))))
  rw [hlinv, hl]
  exact htrans

lemma tgtMap_collar_glue {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) :
    ∀ e : NodeEnd g p,
      ∀ᵐ y ∂(volume.restrict ((modelWeightedAtlasData hg hp).dummyData.endData e).collar),
        ((modelWeightedAtlasData hg hp).tgtMap w η).1
            ((modelWeightedAtlasData hg hp).dummyData.endData e).chartIdx
            (((modelWeightedAtlasData hg hp).dummyData.endData e).change y) =
          (((modelWeightedAtlasData hg hp).dummyData.endData e).tgtFrame y).mulVec
            (((modelWeightedAtlasData hg hp).tgtMap w η).2 e y) := by
  let A := modelWeightedAtlasData hg hp
  intro e
  refine (ae_restrict_iff' (A.endGeom e).isOpen_collar.measurableSet).mpr
    (Filter.Eventually.of_forall fun y hy => ?_)
  have hchg : (A.S.chart (A.endGeom e).chartIdx).symm ((A.endGeom e).change y) =
      g.c.cyl p e.1.1 e.1.2 y := A.end_change_eq e y hy
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := htgt.1 (g.c.cyl p e.1.1 e.1.2 y)
  have hanti_l : ∀ v : ℂ,
      l (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (l v) := by
    intro v; simpa [hl] using hanti v
  have hframe := A.end_tgtFrame_eq e y hy l hanti_l
  change A.tgtTriv (A.endGeom e).chartIdx
      ((A.S.chart (A.endGeom e).chartIdx).symm ((A.endGeom e).change y))
      (w.form p η ((A.S.chart (A.endGeom e).chartIdx).symm ((A.endGeom e).change y))
        (A.tgtVec (A.endGeom e).chartIdx
          ((A.S.chart (A.endGeom e).chartIdx).symm ((A.endGeom e).change y)))) =
    ((A.endGeom e).tgtFrame y).mulVec
      (g.anchored p e.1.1 e.1.2 y
        (w.form p η (g.c.cyl p e.1.1 e.1.2 y) (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))))
  rw [hchg, hl]
  exact hframe

/-! ### 4. Core disk chart Sobolev membership (`a = .inl i`) -/

lemma tgtMap_sobolev_core {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) (i : Fin g.c.m) :
    IsChartSobolevVec ((modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl i))
      (g.D.k - 1) 2 (((modelWeightedAtlasData hg hp).tgtMap w η).1 (.inl i)) := by
  let A := modelWeightedAtlasData hg hp
  rcases htgt.2 with ⟨a_sq, _, hcomp, _, _⟩
  rcases hcomp i with ⟨hcont, J, hJ, hfin, _⟩
  have h12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  have hJ1 : HasCovJet (disk 1) 0 (g.D.k - 1) (g.coreForm p (w.form p η) i) J :=
    hasCovJet_mono_open Metric.isOpen_ball Metric.isOpen_ball h12 hJ
  have hint : IntegrableOn
      (fun x => ∑ j ∈ Finset.range ((g.D.k - 1) + 1),
        (pieceJets 0 (g.coreForm p (w.form p η) i) J x j) ^ 2)
      (disk 1) volume := by
    have hfin' : IntegrableOn
        (fun x => (∑ j ∈ Finset.range ((g.D.k - 1) + 1),
          (pieceJets 0 (g.coreForm p (w.form p η) i) J x j) ^ 2) *
          Real.exp (2 * (0 : ℝ) * (0 : ℝ)))
        (disk 1) volume := hfin
    simpa [mul_zero, Real.exp_zero, mul_one] using hfin'
  have hsob_disk : IsChartSobolevVec (disk 1) (g.D.k - 1) 2 ((A.tgtMap w η).1 (.inl i)) := by
    intro m
    have hcore_eq : (fun y => (A.tgtMap w η).1 (.inl i) y m) =ᵐ[volume.restrict (disk 1)]
        (fun y => g.coreForm p (w.form p η) i y (0, m)) := by
      refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        (Filter.Eventually.of_forall fun y hy => ?_)
      have hy2 : y ∈ disk 2 := h12 hy
      have hrinv : coreDiskChart hg hp i (g.c.patch p i y) = y :=
        (coreDiskChart hg hp i).right_inv hy2
      change g.frame i (coreDiskChart hg hp i (g.c.patch p i y))
          (w.form p η (g.c.patch p i y)
            (g.deriv p (g.c.patch p i) (coreDiskChart hg hp i (g.c.patch p i y)) (planeDir 0))) m =
        g.frame i y (w.form p η (g.c.patch p i y) (g.deriv p (g.c.patch p i) y (planeDir 0))) m
      rw [hrinv]
    have hsob0 : IsChartSobolev (disk 1) (g.D.k - 1) 2
        (fun y => g.coreForm p (w.form p η) i y (0, m)) :=
      (isChartSobolev_of_hasCovJet Metric.isOpen_ball (hcont.mono h12) hJ1 hint (0, m)).1
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (disk 1) Metric.isOpen_ball
      (g.D.k - 1) 2 isSobolevExponent_two _ _ hcore_eq.symm hsob0).1
  exact isChartSobolevVec_mono_open (isOpen_puncturedCore hg hp (.inl i))
    Metric.isOpen_ball (fun _ hy => hy.1) hsob_disk

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem
