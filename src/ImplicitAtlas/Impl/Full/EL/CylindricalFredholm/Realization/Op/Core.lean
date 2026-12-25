import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Local

/-!
# The operator in the core charts

The weak first derivatives of a punctured Sobolev section exist on every punctured chart target,
they give the weak equation of the chart operator, and on the punctured cores the image is bounded
in the Sobolev space of one order less.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

open MeasureTheory Set Filter Matrix
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (addJet congrJet)
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
  (chartNorm_add_le isChartSobolevVec_restrict)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_unique extWd_congr extLocInt_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (unitMultiIndex unit_weakDeriv jet_shift)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
  (chartSobolevNorm_mono_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (chart_inverse change_mem)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exponent_two : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩

theorem locInt_continuousOn_mul {U : Set PlaneCoord} (hU : IsOpen U) {a f : PlaneCoord → ℝ}
    (ha : ContinuousOn a U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => a x * f x) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    (hf.integrableOn_compact_subset hK hKc).continuousOn_mul (ha.mono hK) hKc

theorem locInt_sum {α : Type*} {U : Set PlaneCoord} (s : Finset α) (f : α → PlaneCoord → ℝ)
    (h : ∀ a ∈ s, LocallyIntegrableOn (f a) U volume) :
    LocallyIntegrableOn (fun x => ∑ a ∈ s, f a x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (fun x => ∑ a ∈ (∅ : Finset α), f a x) = fun _ => (0 : ℝ) := by
      funext x; simp
    rw [e]
    exact (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U
  | @insert a s ha ih =>
    have e : (fun x => ∑ b ∈ insert a s, f b x) = f a + fun x => ∑ b ∈ s, f b x := by
      funext x
      simp [Finset.sum_insert ha]
    rw [e]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem locInt_pi {U : Set PlaneCoord} {u : PlaneCoord → ι → ℝ}
    (h : ∀ i, LocallyIntegrableOn (fun x => u x i) U volume) :
    LocallyIntegrableOn u U volume := by
  intro x hx
  choose s hs hi using fun i => h i x hx
  refine ⟨⋂ i, s i, Filter.iInter_mem.2 hs, ?_⟩
  have e : u = fun y => ∑ i, u y i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext y j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  refine integrable_finset_sum _ fun i _ => Integrable.smul_const ?_ _
  exact IntegrableOn.mono_set (hi i) (iInter_subset s i)

/-- The weak equation from the weak first derivatives, for smooth coefficients. -/
theorem weakEquation_of_weakDeriv (D : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) (u : PlaneCoord → ι → ℝ) (du : Fin 2 → PlaneCoord → ι → ℝ)
    (η : PlaneCoord → ι → ℝ)
    (hu : ∀ d i, chartWeakDeriv U (planeDir d) (fun x => u x i) (fun x => du d x i))
    (hη : ∀ᵐ x ∂volume.restrict U, η x = D.onJet x (u x) (fun d => du d x)) :
    D.WeakEquation U u η := by
  have hAc : ∀ d i j, ContinuousOn (fun x => D.A x d i j) U := fun d i j =>
    (hD.1 d i j 0).continuousOn
  have hBc : ∀ i j, ContinuousOn (fun x => D.B x i j) U := fun i j => (hD.2.1 i j 0).continuousOn
  have hul : LocallyIntegrableOn u U volume := locInt_pi fun i => (hu 0 i).1
  have hon : ∀ x i, D.onJet x (u x) (fun d => du d x) i =
      (∑ d : Fin 2, ∑ j, D.A x d i j * du d x j) + ∑ j, D.B x i j * u x j := by
    intro x i
    simp only [ChartFirstOrder.onJet, Pi.add_apply, Finset.sum_apply, Matrix.mulVec]
    rfl
  have hηl : LocallyIntegrableOn η U volume := by
    refine extLocInt_congr (locInt_pi fun i => ?_) (EventuallyEq.symm hη)
    have e : (fun x => D.onJet x (u x) (fun d => du d x) i) = fun x =>
        (∑ d : Fin 2, ∑ j, D.A x d i j * du d x j) + ∑ j, D.B x i j * u x j :=
      funext fun x => hon x i
    rw [e]
    refine (locInt_sum _ _ fun d _ => locInt_sum _ _ fun j _ => ?_).add
      (locInt_sum _ _ fun j _ => ?_)
    · exact locInt_continuousOn_mul hU (hAc d i j) (hu d j).2.1
    · exact locInt_continuousOn_mul hU (hBc i j) (hu 0 j).1
  refine ⟨hul, hηl, fun b φ hφ => ?_⟩
  set ψ : Fin 2 → ι → PlaneCoord → ℝ := fun d a y => D.A y d b a * φ y with hψ
  have hψt : ∀ d a, IsChartTestFunction U (ψ d a) := by
    intro d a
    refine ⟨fun m => ?_, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact ((hD.1 d b a m).contDiffAt (hU.mem_nhds (hφ.2.2 hx))).mul (hφ.1 m).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp [hψ, image_eq_zero_of_nmem_tsupport hy]
  have hadj : ∀ x a, D.adjointTest b φ x a =
      D.B x b a * φ x - ∑ d : Fin 2, fderiv ℝ (ψ d a) x (planeDir d) := by
    intro x a
    have e : ∀ d : Fin 2, (fun y => ∑ c, D.A y d c a * (if c = b then φ y else 0)) = ψ d a := by
      intro d
      funext y
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hψ]
    unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
    simp only [e]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have I1 : ∀ a, IntegrableOn (fun x => D.B x b a * u x a * φ x) U volume := fun a =>
    hφ.integrableOn_mul hU (locInt_continuousOn_mul hU (hBc b a) (hu 0 a).1)
  have I2 : ∀ d a, IntegrableOn (fun x => u x a * fderiv ℝ (ψ d a) x (planeDir d)) U volume :=
    fun d a => (test_fderiv (hψt d a) _).integrableOn_mul hU (hu d a).1
  have I3 : ∀ d a, IntegrableOn (fun x => du d x a * ψ d a x) U volume := fun d a =>
    (hψt d a).integrableOn_mul hU (hu d a).2.1
  have L : (∫ x in U, ∑ a, u x a * D.adjointTest b φ x a) =
      ∑ a, ((∫ x in U, D.B x b a * u x a * φ x) + ∑ d : Fin 2, ∫ x in U, du d x a * ψ d a x) := by
    have e : (fun x => ∑ a, u x a * D.adjointTest b φ x a) = fun x =>
        ∑ a, (D.B x b a * u x a * φ x -
          ∑ d : Fin 2, u x a * fderiv ℝ (ψ d a) x (planeDir d)) := by
      funext x
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hadj, mul_sub, Finset.mul_sum]
      congr 1
      ring
    have I4 : ∀ a ∈ (Finset.univ : Finset ι), Integrable (fun x => D.B x b a * u x a * φ x -
        ∑ d : Fin 2, u x a * fderiv ℝ (ψ d a) x (planeDir d)) (volume.restrict U) :=
      fun a _ => (I1 a).sub (integrable_finset_sum _ fun d _ => I2 d a)
    rw [e, integral_finset_sum _ I4]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_sub (I1 a) (integrable_finset_sum _ fun d _ => I2 d a),
      integral_finset_sum _ (fun d _ => I2 d a), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [(hu d a).2.2 (ψ d a) (hψt d a), neg_neg]
  have R : (∫ x in U, η x b * φ x) =
      ∫ x in U, ∑ a, (D.B x b a * u x a * φ x + ∑ d : Fin 2, du d x a * ψ d a x) := by
    refine integral_congr_ae ?_
    filter_upwards [hη] with x hx
    rw [hx, hon]
    have e1 : (∑ d : Fin 2, ∑ a, D.A x d b a * du d x a) * φ x =
        ∑ a, ∑ d : Fin 2, du d x a * ψ d a x := by
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hψ]
      ring
    have e2 : (∑ a, D.B x b a * u x a) * φ x = ∑ a, D.B x b a * u x a * φ x :=
      Finset.sum_mul _ _ _
    rw [add_mul, e1, e2, Finset.sum_add_distrib, add_comm]
  change (∫ x in U, ∑ a, u x a * D.adjointTest b φ x a) - (∫ x in U, η x b * φ x) = 0
  have I5 : ∀ a ∈ (Finset.univ : Finset ι), Integrable (fun x => D.B x b a * u x a * φ x +
      ∑ d : Fin 2, du d x a * ψ d a x) (volume.restrict U) :=
    fun a _ => (I1 a).add (integrable_finset_sum _ fun d _ => I3 d a)
  rw [L, R, integral_finset_sum _ I5, sub_eq_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_add (I1 a) (integrable_finset_sum _ fun d _ => I3 d a),
    integral_finset_sum _ (fun d _ => I3 d a)]

theorem puncturedCore_eq (D : CylindricalEllipticData ι) (a : D.A) :
    D.puncturedCore a = D.S.core a ∩ D.puncturedTarget a := by
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (D.S.relCompact_core a).2 (subset_closure h1), h2⟩
  · rintro ⟨h1, _, h2⟩
    exact ⟨h1, h2⟩

section

variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ} (hD : D.Admissible k δb δm)

include hD

theorem isOpen_punctured (a : D.A) : IsOpen (D.puncturedTarget a) :=
  D.isOpen_puncturedTarget_of_separated hD.separatedAtlas a

theorem isOpen_puncturedCore (a : D.A) : IsOpen (D.puncturedCore a) := by
  rw [puncturedCore_eq]
  exact (D.S.isOpen_core a).inter (isOpen_punctured hD a)

theorem order_pos : 0 < k := lt_of_lt_of_le (by norm_num) hD.order

/-- Near every point of a punctured chart target, a punctured Sobolev section is of class
`W^{k,2}`. -/
theorem local_section {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection D.src k 2 s) (a : D.A) {y : PlaneCoord}
    (hy : y ∈ D.puncturedTarget a) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ y ∈ W ∧ W ⊆ D.puncturedTarget a ∧
      IsChartSobolevVec W k 2 (s a) := by
  obtain ⟨b, hxb, hcore⟩ := D.S.core_cover ((D.S.chart a).symm y)
  have hyab : y ∈ D.S.overlap a b := ⟨hy.1, hxb⟩
  set φ := D.S.change a b with hφ
  have hφc : ContinuousOn φ (D.S.overlap a b) := (hD.smoothAtlas 0 a b).continuousOn
  set U : Set PlaneCoord := (D.S.overlap a b ∩ φ ⁻¹' D.S.core b) ∩ D.puncturedTarget a with hU
  have hUo : IsOpen U :=
    (hφc.isOpen_inter_preimage (hD.openOverlaps a b) (D.S.isOpen_core b)).inter
      (isOpen_punctured hD a)
  have hyU : y ∈ U := ⟨⟨hyab, hcore⟩, hy⟩
  have hUab : U ⊆ D.S.overlap a b := fun z hz => hz.1.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo y hyU
  set W : Set PlaneCoord := Metric.ball y (r / 2) with hW
  have hWo : IsOpen W := Metric.isOpen_ball
  have hr2 : (0 : ℝ) < r / 2 := by positivity
  have hcl : closure W = Metric.closedBall y (r / 2) := closure_ball y hr2.ne'
  have hWU : IsChartRelCompact W U := by
    refine ⟨?_, ?_⟩
    · rw [hcl]
      exact isCompact_closedBall _ _
    · rw [hcl]
      exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hWsubU : W ⊆ U := subset_closure.trans hWU.2
  have hVo : IsOpen (D.puncturedCore b) := isOpen_puncturedCore hD b
  have hmaps : MapsTo φ U (D.puncturedCore b) := by
    intro z hz
    refine ⟨hz.1.2, ?_⟩
    have hz2 : (D.S.chart a).symm z ∈ (D.S.chart b).source := hz.1.1.2
    have : (D.S.chart b).symm (φ z) = (D.S.chart a).symm z := (D.S.chart b).left_inv hz2
    rw [this]
    exact hz.2.2
  have hinv := chart_inverse D.S hD.openOverlaps hD.smoothAtlas a b hUo hUab
  obtain ⟨C, _, V', hV'o, hV'V, _, hpull⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.pullback ι U (D.puncturedCore b) hUo hVo φ
      (fun m => (hD.smoothAtlas m a b).mono hUab) hmaps hinv k 2 exponent_two W hWo hWU
  have hsb : IsChartSobolevVec V' k 2 (s b) :=
    isChartSobolevVec_restrict _ _ hV'o (subset_closure.trans hV'V.2) k 2 (hs.2 b)
  have hcomp := (hpull (s b) hsb).1
  set M : PlaneCoord → Matrix ι ι ℝ := fun z => D.src.trans b a ((D.S.chart a).symm z) with hM
  have hMs : ∀ m : ℕ, ContDiffOn ℝ m (fun z i j => M z i j) U := by
    intro m
    have h1 := hD.smoothSrc m b a
    have h2 : MapsTo φ U (D.S.overlap b a) := fun z hz => (change_mem D.S a b (hUab hz)).1
    refine (h1.comp ((hD.smoothAtlas m a b).mono hUab) h2).congr fun z hz => ?_
    have hz2 : (D.S.chart a).symm z ∈ (D.S.chart b).source := hz.1.1.2
    have e : (D.S.chart b).symm (φ z) = (D.S.chart a).symm z := (D.S.chart b).left_inv hz2
    funext i j
    change D.src.trans b a ((D.S.chart a).symm z) i j =
      D.src.trans b a ((D.S.chart b).symm (φ z)) i j
    rw [e]
  obtain ⟨CM, _, hmul⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier ι U hUo M hMs k 2
      exponent_two W hWo hWU
  have hprod := (hmul _ hcomp).1
  have hae : (fun z => (M z).mulVec (s b (φ z))) =ᵐ[volume.restrict W] s a := by
    have hsub : W ⊆ D.puncturedOverlap a b := fun z hz =>
      ⟨(hWsubU hz).1.1, (hWsubU hz).2.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs.1 a b),
      ae_restrict_mem hWo.measurableSet] with z hz hzW
    have hza : (D.S.chart a).symm z ∈ (D.S.chart a).source :=
      (D.S.chart a).map_target (hWsubU hzW).2.1
    have hzb : (D.S.chart a).symm z ∈ (D.S.chart b).source := (hWsubU hzW).1.1.2
    have hz' : s b (φ z) = (D.src.trans a b ((D.S.chart a).symm z)).mulVec (s a z) := hz
    rw [hz', Matrix.mulVec_mulVec]
    change (D.src.trans b a ((D.S.chart a).symm z) *
      D.src.trans a b ((D.S.chart a).symm z)).mulVec (s a z) = s a z
    rw [D.src.trans_comp a b a _ hza hzb hza, D.src.trans_self a _ hza, Matrix.one_mulVec]
  refine ⟨W, hWo, Metric.mem_ball_self hr2, fun z hz => (hWsubU hz).2, fun i => ?_⟩
  obtain ⟨G, hG⟩ := hprod i
  refine ⟨G, congrJet W k 2 _ _ G ?_ hG⟩
  filter_upwards [hae] with z hz
  exact congrFun hz i

/-- The weak first derivatives of a punctured Sobolev section. -/
theorem exists_weakDeriv {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection D.src k 2 s) (a : D.A) (d : Fin 2) (i : ι) :
    ∃ g, chartWeakDeriv (D.puncturedTarget a) (planeDir d) (fun y => s a y i) g := by
  refine weakDeriv_of_local (isOpen_punctured hD a) fun y hy => ?_
  obtain ⟨W, hWo, hyW, hWU, h⟩ := local_section hD hs a hy
  obtain ⟨G, hG⟩ := h i
  exact ⟨W, hWo, hyW, hWU, _, unit_weakDeriv (order_pos hD) hG d⟩

end

theorem sobVec_add {W : Set PlaneCoord} (hW : IsOpen W) {k : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec W k 2 f) (hg : IsChartSobolevVec W k 2 g) :
    IsChartSobolevVec W k 2 (fun x => f x + g x) ∧
      chartSobolevNormVec W k 2 (fun x => f x + g x) ≤
        chartSobolevNormVec W k 2 f + chartSobolevNormVec W k 2 g := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨F, hF⟩ := hf i
    obtain ⟨G, hG⟩ := hg i
    exact ⟨_, addJet W hW k 2 exponent_two _ _ F G hF hG⟩
  · unfold chartSobolevNormVec
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      chartNorm_add_le W hW k 2 exponent_two _ _ (hf i) (hg i)

theorem sobVec_nonneg (W : Set PlaneCoord) (k : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ chartSobolevNormVec W k 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- The chart operator is bounded from `W^{k,2}` to `W^{k-1,2}` on a punctured core. -/
theorem core_bound {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) (a : D.A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PlaneCoord → ι → ℝ,
      IsChartSobolevVec (D.puncturedCore a) k 2 u →
      ∀ du : Fin 2 → PlaneCoord → ι → ℝ,
      (∀ d i, chartWeakDeriv (D.puncturedCore a) (planeDir d) (fun x => u x i)
        (fun x => du d x i)) →
      IsChartSobolevVec (D.puncturedCore a) (k - 1) 2
          (fun x => (D.op a).onJet x (u x) (fun d => du d x)) ∧
        chartSobolevNormVec (D.puncturedCore a) (k - 1) 2
            (fun x => (D.op a).onJet x (u x) (fun d => du d x)) ≤
          C * chartSobolevNormVec (D.puncturedCore a) k 2 u := by
  set W := D.puncturedCore a with hW
  set U := (D.S.chart a).target with hU
  have hUo : IsOpen U := D.S.isOpen_target a
  have hWo : IsOpen W := isOpen_puncturedCore hD a
  have hWcore : W ⊆ D.S.core a := fun z hz => hz.1
  have hWU : IsChartRelCompact W U := by
    have h := D.S.relCompact_core a
    exact ⟨h.1.of_isClosed_subset isClosed_closure (closure_mono hWcore),
      (closure_mono hWcore).trans h.2⟩
  have hA : ∀ d : Fin 2, ∀ m : ℕ, ContDiffOn ℝ m (fun x i j => (D.op a).A x d i j) U :=
    fun d m => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => (hD.core_elliptic a).1 d i j m
  have hB : ∀ m : ℕ, ContDiffOn ℝ m (fun x i j => (D.op a).B x i j) U :=
    fun m => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => (hD.core_elliptic a).2.1 i j m
  choose CA hCA0 hCA using fun d : Fin 2 =>
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier ι U hUo
      (fun x => (D.op a).A x d) (hA d) (k - 1) 2 exponent_two W hWo hWU
  obtain ⟨CB, hCB0, hCB⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier ι U hUo
      (fun x => (D.op a).B x) hB (k - 1) 2 exponent_two W hWo hWU
  have hk : 0 < k := order_pos hD
  have hk1 : k - 1 + 1 = k := by omega
  refine ⟨CA 0 + CA 1 + CB, by linarith [hCA0 0, hCA0 1], fun u hu du hdu => ?_⟩
  choose G hG using hu
  set v : Fin 2 → PlaneCoord → ι → ℝ := fun d x i => G i (unitMultiIndex d) x with hv
  have hshift : ∀ d : Fin 2, IsChartSobolevVec W (k - 1) 2 (v d) ∧
      chartSobolevNormVec W (k - 1) 2 (v d) ≤ chartSobolevNormVec W k 2 u := by
    intro d
    have h : ∀ i, HasChartWeakJet W (k - 1 + 1) 2 (fun x => u x i) (G i) := fun i => by
      rw [hk1]
      exact hG i
    refine ⟨fun i => ⟨_, (jet_shift hWo exponent_two (h i) d).1⟩, ?_⟩
    refine Finset.sum_le_sum fun i _ => ?_
    have := (jet_shift hWo exponent_two (h i) d).2
    rw [hk1] at this
    exact this
  have hlow : IsChartSobolevVec W (k - 1) 2 u ∧
      chartSobolevNormVec W (k - 1) 2 u ≤ chartSobolevNormVec W k 2 u := by
    have h := fun i => chartSobolevNorm_mono_order hWo (Nat.sub_le k 1) exponent_two
      (f := fun x => u x i) ⟨G i, hG i⟩
    exact ⟨fun i => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩
  have hz : ∀ d : Fin 2, IsChartSobolevVec W (k - 1) 2 (fun x => ((D.op a).A x d).mulVec (v d x)) ∧
      chartSobolevNormVec W (k - 1) 2 (fun x => ((D.op a).A x d).mulVec (v d x)) ≤
        CA d * chartSobolevNormVec W k 2 u := fun d =>
    ⟨(hCA d _ (hshift d).1).1, (hCA d _ (hshift d).1).2.trans
      (mul_le_mul_of_nonneg_left (hshift d).2 (hCA0 d).le)⟩
  have hzB : IsChartSobolevVec W (k - 1) 2 (fun x => ((D.op a).B x).mulVec (u x)) ∧
      chartSobolevNormVec W (k - 1) 2 (fun x => ((D.op a).B x).mulVec (u x)) ≤
        CB * chartSobolevNormVec W k 2 u :=
    ⟨(hCB _ hlow.1).1, (hCB _ hlow.1).2.trans (mul_le_mul_of_nonneg_left hlow.2 hCB0.le)⟩
  have h01 := sobVec_add hWo (hz 0).1 (hz 1).1
  have h012 := sobVec_add hWo h01.1 hzB.1
  have hbound : chartSobolevNormVec W (k - 1) 2 (fun x =>
      ((D.op a).A x 0).mulVec (v 0 x) + ((D.op a).A x 1).mulVec (v 1 x) +
        ((D.op a).B x).mulVec (u x)) ≤ (CA 0 + CA 1 + CB) * chartSobolevNormVec W k 2 u := by
    refine h012.2.trans ?_
    calc _ ≤ (CA 0 * chartSobolevNormVec W k 2 u + CA 1 * chartSobolevNormVec W k 2 u) +
          CB * chartSobolevNormVec W k 2 u :=
          add_le_add (h01.2.trans (add_le_add (hz 0).2 (hz 1).2)) hzB.2
      _ = _ := by ring
  have hae : (fun x => ((D.op a).A x 0).mulVec (v 0 x) + ((D.op a).A x 1).mulVec (v 1 x) +
        ((D.op a).B x).mulVec (u x)) =ᵐ[volume.restrict W]
      fun x => (D.op a).onJet x (u x) (fun d => du d x) := by
    have h : ∀ᵐ x ∂volume.restrict W, ∀ d i, du d x i = v d x i := by
      refine ae_all_iff.2 fun d => ae_all_iff.2 fun i => ?_
      exact extWd_unique hWo (hdu d i) (unit_weakDeriv hk (hG i) d)
    filter_upwards [h] with x hx
    have e : ∀ d, du d x = v d x := fun d => funext fun i => hx d i
    simp only [ChartFirstOrder.onJet, Fin.sum_univ_two, e]
  have hfin : IsChartSobolevVec W (k - 1) 2
      (fun x => (D.op a).onJet x (u x) (fun d => du d x)) := by
    intro i
    obtain ⟨F, hF⟩ := h012.1 i
    refine ⟨F, congrJet W (k - 1) 2 _ _ F ?_ hF⟩
    filter_upwards [hae] with x hx
    exact congrFun hx i
  refine ⟨hfin, le_trans (le_of_eq ?_) hbound⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  congr 2
  have hjet : ∀ F, HasChartWeakJet W (k - 1) 2
      (fun x => (D.op a).onJet x (u x) (fun d => du d x) i) F ↔
      HasChartWeakJet W (k - 1) 2 (fun x => (((D.op a).A x 0).mulVec (v 0 x) +
        ((D.op a).A x 1).mulVec (v 1 x) + ((D.op a).B x).mulVec (u x)) i) F := by
    intro F
    constructor
    · intro hF
      refine congrJet W (k - 1) 2 _ _ F ?_ hF
      filter_upwards [hae] with x hx
      exact (congrFun hx i).symm
    · intro hF
      refine congrJet W (k - 1) 2 _ _ F ?_ hF
      filter_upwards [hae] with x hx
      exact congrFun hx i
  exact iInf_congr fun F => iInf_congr_Prop (hjet F) fun _ => rfl

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
