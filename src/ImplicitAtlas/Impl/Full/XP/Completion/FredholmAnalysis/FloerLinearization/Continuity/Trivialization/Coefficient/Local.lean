import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Base
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic

/-!
Local Sobolev membership of `y ↦ A(y 1, u₀ y, u₁ y) (ξ y)` in the patches of `u₁`.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff Topology ENNReal

theorem sob_congr {U : Set PlaneCoord} (hU : MeasurableSet U) {k : ℕ} {f f' : PlaneCoord → ℝ}
    (h : EqOn f f' U) (hf : IsChartSobolev U k 2 f) : IsChartSobolev U k 2 f' := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab =>
    ⟨word_congr_left ((ae_restrict_mem hU).mono h) _ _ (hG ab hab).1, (hG ab hab).2⟩⟩

theorem sob_restrict_ball {z : PlaneCoord} {r r' : ℝ} (h : ball z r ⊆ ball z r') {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev (ball z r') k 2 f) :
    IsChartSobolev (ball z r) k 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨_root_.ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict
    isOpen_ball isOpen_ball h _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono h le_rfl)⟩⟩

/-- Sobolev membership on a relatively compact open set is local on its closure. -/
theorem sob_of_cover {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω)) {k : ℕ}
    {F : PlaneCoord → ℝ}
    (h : ∀ z ∈ closure Ω, ∃ r : ℝ, 0 < r ∧ IsChartSobolev (ball z r) k 2 F) :
    IsChartSobolev Ω k 2 F := by
  classical
  have h' : ∀ z : closure Ω, ∃ r : ℝ, 0 < r ∧ ∃ G, HasChartWeakJet (ball z.1 r) k 2 F G := by
    intro z
    obtain ⟨r, hr, hF⟩ := h z.1 z.2
    exact ⟨r, hr, hF⟩
  choose r hr G hG using h'
  obtain ⟨t, ht⟩ := hΩc.elim_finite_subcover (fun z : closure Ω => ball z.1 (r z))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr _)⟩)
  have hcov : ∀ y ∈ Ω, ∃ z ∈ t, y ∈ ball z.1 (r z) := by
    intro y hy
    have := ht (subset_closure hy)
    simpa only [mem_iUnion, exists_prop] using this
  have hex : ∀ ab : ℕ × ℕ, ∃ g : PlaneCoord → ℝ, ab ∈ chartMultiIndices k →
      chartWeakDerivMulti Ω ab F g ∧ Memℒp g 2 (volume.restrict Ω) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices k
    swap
    · exact ⟨0, fun h' => absurd h' hab⟩
    have hV : ∀ z : closure Ω, IsOpen (Ω ∩ ball z.1 (r z)) := fun z => hΩ.inter isOpen_ball
    have hr' : ∀ z : closure Ω,
        chartWeakDerivWord (Ω ∩ ball z.1 (r z)) (chartDirectionWord ab) F (G z ab) := fun z =>
      _root_.ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict
        (hV z) isOpen_ball inter_subset_right _ _ _ (hG z ab hab).1
    obtain ⟨g, hg⟩ := word_of_local hΩ F (chartDirectionWord ab) (by
      intro y hy
      obtain ⟨z, -, hz⟩ := hcov y hy
      exact ⟨Ω ∩ ball z.1 (r z), hV z, ⟨hy, hz⟩, inter_subset_left, G z ab, hr' z⟩)
    have hae : ∀ z : closure Ω, g =ᵐ[volume.restrict (Ω ∩ ball z.1 (r z))] G z ab := by
      intro z
      exact word_unique (hV z) _ _ _ _
        (_root_.ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict
        (hV z) hΩ inter_subset_left _ _ _ hg) (hr' z)
    have hsub : Ω ⊆ ⋃ z ∈ t, Ω ∩ ball z.1 (r z) := by
      intro y hy
      obtain ⟨z, hzt, hz⟩ := hcov y hy
      exact mem_iUnion₂.2 ⟨z, hzt, hy, hz⟩
    have hm : AEStronglyMeasurable g (volume.restrict Ω) := by
      have h1 : AEStronglyMeasurable g
          (volume.restrict (⋃ z : t, Ω ∩ ball z.1.1 (r z.1))) := by
        refine aestronglyMeasurable_iUnion_iff.2 fun z => ?_
        exact (((hG z.1 ab hab).2.1.mono_measure
          (Measure.restrict_mono inter_subset_right le_rfl)).congr (hae z.1).symm)
      refine h1.mono_measure (Measure.restrict_mono (fun y hy => ?_) le_rfl)
      obtain ⟨z, hzt, hz⟩ := mem_iUnion₂.1 (hsub hy)
      exact mem_iUnion.2 ⟨⟨z, hzt⟩, hz⟩
    refine ⟨g, fun _ => ⟨hg, memL2_of_sq hm ?_⟩⟩
    have hsum : ∫⁻ y in Ω, ENNReal.ofReal ((g y) ^ 2) ≤
        ∑ z ∈ t, ∫⁻ y in Ω ∩ ball z.1 (r z), ENNReal.ofReal ((g y) ^ 2) := by
      have h1 : ∀ s : Finset (closure Ω), ∫⁻ y in (⋃ z ∈ s, Ω ∩ ball z.1 (r z)),
          ENNReal.ofReal ((g y) ^ 2) ≤
          ∑ z ∈ s, ∫⁻ y in Ω ∩ ball z.1 (r z), ENNReal.ofReal ((g y) ^ 2) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.set_biUnion_insert]
          exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
      exact (lintegral_mono_set hsub).trans (h1 t)
    refine lt_of_le_of_lt hsum (ENNReal.sum_lt_top.2 fun z _ => ?_)
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_))
      (lt_of_le_of_lt (lintegral_mono_set inter_subset_right) (sq_finite (hG z ab hab).2))
    filter_upwards [hae z] with y hy
    rw [hy]
  choose g hg using hex
  exact ⟨g, fun ab hab => hg ab hab⟩

/-- Coordinates `(s, v₀, v₁)` as a flat tuple. -/
def decode (n : ℕ) : (Fin (1 + (n + n)) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.proj (Fin.castAdd (n + n) (0 : Fin 1))).prod
    ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd 1 (Fin.castAdd n i))).prod
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd 1 (Fin.natAdd n i))))

theorem decode_append (n : ℕ) (s : ℝ) (v₀ v₁ : Fin n → ℝ) :
    decode n (Fin.append (fun _ : Fin 1 => s) (Fin.append v₀ v₁)) = (s, v₀, v₁) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · show Fin.append (fun _ : Fin 1 => s) (Fin.append v₀ v₁) (Fin.castAdd (n + n) 0) = s
    rw [Fin.append_left]
  · show Fin.append (fun _ : Fin 1 => s) (Fin.append v₀ v₁) (Fin.natAdd 1 (Fin.castAdd n i)) = v₀ i
    rw [Fin.append_right, Fin.append_left]
  · show Fin.append (fun _ : Fin 1 => s) (Fin.append v₀ v₁) (Fin.natAdd 1 (Fin.natAdd n i)) = v₁ i
    rw [Fin.append_right, Fin.append_right]

/-- The chart variables `(s, e₁, e₂)` of the coefficient from the flat tuple. -/
def chartVar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) : (Fin (1 + (n + n)) → ℝ) →L[ℝ] ℝ × E × E :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (decode n)).prod
    (((e.symm : (Fin n → ℝ) →L[ℝ] E).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (decode n)))).prod
      ((e.symm : (Fin n → ℝ) →L[ℝ] E).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (decode n)))))

theorem chartVar_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ)) (s : ℝ) (v₀ v₁ : E) :
    chartVar e (Fin.append (fun _ : Fin 1 => s) (Fin.append (e v₀) (e v₁))) = (s, v₀, v₁) := by
  show ((decode n _).1, e.symm (decode n _).2.1, e.symm (decode n _).2.2) = _
  rw [decode_append]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

section Datum

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (P₀ P₁ : FloerCylinderPath T p q) (h₀ : P₀.admissible k δ) (h₁ : P₁.admissible k δ)
  (u₀ u₁ : FloerCylinderMap T p q) (w₀ : u₀.weighted k δ) (w₁ : u₁.weighted k δ)
  (O : Set (ℝ × T.M × T.M)) (A : ℝ → T.M → T.M → (T.E →L[ℝ] T.E))

set_option maxHeartbeats 1600000 in
include w₀ w₁ in
theorem local_near (hO : IsOpen O)
    (hA : ∀ a b : T.M, ContDiffOn ℝ ∞ (coeffChart A a b) (coeffSet O a b))
    (hmem : ∀ y : PlaneCoord, (y 1, u₀.outward true y, u₁.outward true y) ∈ O)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k) (ξ : PlaneCoord → T.E)
    (hξ : (floerDatum P₀ h₀ u₀ w₀).raw.IsLocalSobolev m ξ)
    (P : FloerPatch (floerDatum P₁ h₁ u₁ w₁).raw) (z : PlaneCoord) (hz : z ∈ closure P.region)
    (j : Fin P.dim) :
    ∃ r : ℝ, 0 < r ∧ IsChartSobolev (ball z r) m 2
      (fun y => P.expr
        (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y)) y j) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.finite
  set fr : T.E ≃L[ℝ] (Fin P.dim → ℝ) := P.frame with hfr
  set n := Module.finrank ℝ T.E with hn
  set e : T.E ≃L[ℝ] (Fin n → ℝ) :=
    (Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv with he
  set a : T.M := u₀.outward true z with ha
  set b : T.M := P.base with hb
  have hc0 := outward_cont u₀ true
  have hc1 := outward_cont u₁ true
  have hzb : u₁.outward true z ∈ (extChartAt T.I b).source := P.inPatch hz
  have hS : IsOpen {y : PlaneCoord | u₀.outward true y ∈ (extChartAt T.I a).source ∧
      u₁.outward true y ∈ (extChartAt T.I b).source} :=
    ((isOpen_extChartAt_source (I := T.I) a).preimage hc0).inter
      ((isOpen_extChartAt_source (I := T.I) b).preimage hc1)
  obtain ⟨R0, hR0, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨mem_extChartAt_source _, hzb⟩
  obtain ⟨R, hR, hRS⟩ : ∃ R : ℝ, 0 < R ∧ ∀ y ∈ closedBall z R,
      u₀.outward true y ∈ (extChartAt T.I a).source ∧
      u₁.outward true y ∈ (extChartAt T.I b).source :=
    ⟨R0 / 2, by linarith, fun y hy => hsub (closedBall_subset_ball (by linarith) hy)⟩
  have hcl : closure (ball z R) ⊆ closedBall z R := closure_ball_subset_closedBall
  let Q : FloerPatch (floerDatum P₀ h₀ u₀ w₀).raw :=
    { base := a
      dim := n
      frame := e
      region := ball z R
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall z R).of_isClosed_subset isClosed_closure hcl
      inPatch := fun w hw => (hRS w (hcl hw)).1 }
  set g : PlaneCoord → Fin n → ℝ := fun y => Q.expr ξ y with hg
  have hgS : ∀ i, IsChartSobolev (ball z R) m 2 (fun y => g y i) := hξ Q
  have hhalf : closedBall z (R / 2) ⊆ closedBall z R := closedBall_subset_closedBall (by linarith)
  set f : PlaneCoord → Fin (1 + (n + n)) → ℝ := fun y =>
    Fin.append (fun _ : Fin 1 => y 1)
      (Fin.append (e (extChartAt T.I a (u₀.outward true y)))
        (e (extChartAt T.I b (u₁.outward true y)))) with hf
  have hfc : ContinuousOn f (closedBall z R) := by
    have h0 : ContinuousOn (fun y => e (extChartAt T.I a (u₀.outward true y))) (closedBall z R) :=
      e.continuous.comp_continuousOn ((continuousOn_extChartAt (I := T.I) a).comp
        hc0.continuousOn fun y hy => (hRS y hy).1)
    have h1 : ContinuousOn (fun y => e (extChartAt T.I b (u₁.outward true y))) (closedBall z R) :=
      e.continuous.comp_continuousOn ((continuousOn_extChartAt (I := T.I) b).comp
        hc1.continuousOn fun y hy => (hRS y hy).2)
    refine continuousOn_pi.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [hf, Fin.append_left]
      exact cont1.continuousOn
    · simp only [hf, Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact continuousOn_pi.1 h0 i
      · simp only [Fin.append_right]
        exact continuousOn_pi.1 h1 i
  have hfS : ∀ i, IsChartSobolev (ball z (R / 2)) m 2 (fun y => f y i) := by
    intro i
    have h0 := coord_sobolev (floerDatum P₀ h₀ u₀ w₀).raw (floerDatum P₀ h₀ u₀ w₀).weighted.1
      true a e z (r := R / 2) (fun y hy => (hRS y (hhalf hy)).1)
    have h1 := coord_sobolev (floerDatum P₁ h₁ u₁ w₁).raw (floerDatum P₁ h₁ u₁ w₁).weighted.1
      true b e z (r := R / 2) (fun y hy => (hRS y (hhalf hy)).2)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [hf, Fin.append_left]
      exact sob_smooth isOpen_ball isBounded_ball ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
    · simp only [hf, Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact sob_order hmk (h0 i)
      · simp only [Fin.append_right]
        exact sob_order hmk (h1 i)
  set C := chartVar e with hC
  set W : Set (ℝ × (Fin (1 + (n + n)) → ℝ)) := (fun x => C x.2) ⁻¹' coeffSet O a b with hW
  have hWo : IsOpen W := (isOpen_coeffSet hO a b).preimage (C.continuous.comp continuous_snd)
  set Φ : ℝ × (Fin (1 + (n + n)) → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin P.dim → ℝ) := fun x =>
    (fr : T.E →L[ℝ] (Fin P.dim → ℝ)).comp
      ((coeffChart A a b (C x.2)).comp (e.symm : (Fin n → ℝ) →L[ℝ] T.E)) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ W := by
    have h1 : ContDiffOn ℝ ∞ (fun x : ℝ × (Fin (1 + (n + n)) → ℝ) => coeffChart A a b (C x.2)) W :=
      (hA a b).comp (C.contDiff.comp contDiff_snd).contDiffOn (fun x hx => hx)
    exact contDiffOn_const.clm_comp (h1.clm_comp contDiffOn_const)
  set K : Set (ℝ × (Fin (1 + (n + n)) → ℝ)) := (fun y => (y 0, f y)) '' closedBall z (R / 2)
    with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (cont0.continuousOn.prod (hfc.mono hhalf))
  have hvar : ∀ y, C (f y) = (y 1, extChartAt T.I a (u₀.outward true y),
      extChartAt T.I b (u₁.outward true y)) := fun y => chartVar_append e _ _ _
  have hKW : K ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := hRS y (hhalf hy)
    show C (f y) ∈ coeffSet O a b
    rw [hvar]
    refine ⟨(extChartAt T.I a).map_source hy'.1, (extChartAt T.I b).map_source hy'.2, ?_⟩
    show (y 1, (extChartAt T.I a).symm (extChartAt T.I a (u₀.outward true y)),
      (extChartAt T.I b).symm (extChartAt T.I b (u₁.outward true y))) ∈ O
    rw [(extChartAt T.I a).left_inv hy'.1, (extChartAt T.I b).left_inv hy'.2]
    exact hmem y
  have hVU : IsChartRelCompact (ball z (R / 4)) (ball z (R / 2)) := by
    have h1 : closure (ball z (R / 4)) ⊆ closedBall z (R / 4) := closure_ball_subset_closedBall
    exact ⟨(isCompact_closedBall z (R / 4)).of_isClosed_subset isClosed_closure h1,
      h1.trans (closedBall_subset_ball (by linarith))⟩
  have hRb : (∑ i, chartSobolevENorm (ball z (R / 2)) m 2 (fun y => f y i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun i _ => (enorm_ne_top (hfS i)).lt_top).ne
  obtain ⟨Cm, -, hmul⟩ := Multiplier.linearMultiplier (1 + (n + n)) n P.dim m hm
    (ball z (R / 2)) (ball z (R / 4)) isOpen_ball isOpen_ball hVU W K hWo hKc hKW Φ hΦs _ hRb
  have hres := (hmul f g
    ((hfc.mono hhalf).mono ball_subset_closedBall)
    (fun y hy => ⟨y, ball_subset_closedBall hy, rfl⟩) le_rfl
    (fun i => by
      refine sob_restrict_ball ?_ (hgS i)
      exact ball_subset_ball (by linarith))).1 j
  refine ⟨R / 4, by linarith, sob_congr measurableSet_ball (fun y hy => ?_) hres⟩
  have hy' := hRS y (ball_subset_closedBall (ball_subset_ball (by linarith : R / 4 ≤ R) hy))
  have hge : e.symm (g y) = T.toCoords a (u₀.outward true y) (ξ y) :=
    e.symm_apply_apply _
  show fr (coeffChart A a b (C (f y)) (e.symm (g y))) j =
    fr (T.toCoords b (u₁.outward true y)
      (A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y))) j
  rw [hvar, hge, coeffChart_toCoords A a b (y 1) hy'.1 hy'.2]

include w₀ w₁ in
theorem local_sob (hO : IsOpen O)
    (hA : ∀ a b : T.M, ContDiffOn ℝ ∞ (coeffChart A a b) (coeffSet O a b))
    (hmem : ∀ y : PlaneCoord, (y 1, u₀.outward true y, u₁.outward true y) ∈ O)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k) (ξ : PlaneCoord → T.E)
    (hξ : (floerDatum P₀ h₀ u₀ w₀).raw.IsLocalSobolev m ξ) :
    (floerDatum P₁ h₁ u₁ w₁).raw.IsLocalSobolev m
      (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (ξ y)) := by
  intro P j
  exact sob_of_cover P.isOpen_region P.isCompact_closure fun z hz =>
    local_near P₀ P₁ h₀ h₁ u₀ u₁ w₀ w₁ O A hO hA hmem hm hmk ξ hξ P z hz j

end Datum

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient
