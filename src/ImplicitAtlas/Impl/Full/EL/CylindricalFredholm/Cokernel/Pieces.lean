import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport

/-!
# The bounded operators which build the pieces of the parametrix

Extension by zero, the section given by a compactly supported function in a chart, the expression
of such a section on the collar of an end, the push forward of a function near a point of the
collar into the core chart, and the periodization of a compactly supported function on an end.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel

open ImplicitAtlas.Full.EL MeasureTheory Set Filter Metric Matrix
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse
  hasSmoothChartInverse_id)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (gluedTopology continuousOn_chart_symm t2Space_glued)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (chart_inverse change_mem)
open scoped ENNReal Topology ContDiff Manifold

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Extension by zero -/

theorem jet_univ {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U m 2 f G)
    (f0 : ∀ y ∉ K, f y = 0) : HasChartWeakJet univ m 2 f (fun ab => K.indicator (G ab)) := by
  intro ab hab
  have hVo : IsOpen (Kᶜ) := hK.isOpen_compl
  have hz : chartWeakDerivWord (Kᶜ) (chartDirectionWord ab) f (fun _ => 0) := by
    have e : (fun _ : PlaneCoord => (0:ℝ)) =ᵐ[volume.restrict (Kᶜ)] f :=
      (ae_restrict_mem hVo.measurableSet).mono fun y hy => (f0 y hy).symm
    exact (chartWeakDerivWord_congr _ _ e _).1 (word_zero _ _)
  set V : Fin 2 → Set PlaneCoord := ![U, Kᶜ] with hV
  set J : Fin 2 → PlaneCoord → ℝ := ![G ab, fun _ => 0] with hJ
  have hVopen : ∀ a, IsOpen (V a) := fun a => by
    fin_cases a
    · exact hU
    · exact hVo
  have cov : ∀ y, ∃ a, y ∈ V a := fun y => by
    by_cases hy : y ∈ K
    · exact ⟨0, hKU hy⟩
    · exact ⟨1, hy⟩
  have hjet : ∀ a, chartWeakDerivWord (V a) (chartDirectionWord ab) f (J a) := fun a => by
    fin_cases a
    · exact (h ab hab).1
    · exact hz
  obtain ⟨H, hH, he⟩ := glue_word V hVopen cov f _ J hjet
  have e1 : H =ᵐ[volume.restrict U] G ab := he 0
  have e2 : H =ᵐ[volume.restrict (Kᶜ)] fun _ => 0 := he 1
  have eH : H =ᵐ[volume.restrict univ] K.indicator (G ab) := by
    rw [Measure.restrict_univ]
    have a1 := (ae_restrict_iff' hU.measurableSet).1 e1
    have a2 := (ae_restrict_iff' hVo.measurableSet).1 e2
    filter_upwards [a1, a2] with y h1 h2
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      exact h1 (hKU hy)
    · rw [indicator_of_not_mem hy]
      exact h2 hy
  refine ⟨word_target hH eH, ?_⟩
  rw [Measure.restrict_univ, memℒp_indicator_iff_restrict hK.measurableSet]
  exact (h ab hab).2.mono_measure (Measure.restrict_mono hKU le_rfl)

theorem vec_univ {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {m : ℕ}
    {f : PlaneCoord → ι → ℝ} (h : IsChartSobolevVec U m 2 f) (f0 : ∀ y ∉ K, f y = 0) :
    IsChartSobolevVec univ m 2 f ∧ chartSobolevNormVec univ m 2 f ≤
      (chartMultiIndices m).card * chartSobolevNormVec U m 2 f := by
  have key : ∀ i, IsChartSobolev univ m 2 (fun y => f y i) ∧
      chartSobolevNorm univ m 2 (fun y => f y i) ≤
        (chartMultiIndices m).card * chartSobolevNorm U m 2 (fun y => f y i) := by
    intro i
    obtain ⟨G, hG⟩ := h i
    have hj := jet_univ hU hK hKU hG fun y hy => by rw [f0 y hy, Pi.zero_apply]
    refine ⟨⟨_, hj⟩, (cnorm_le_sum isOpen_univ hj).trans ?_⟩
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ab hab => ?_
    refine le_trans ?_ (le_cnorm hU (h i) (fun ab hab => (hG ab hab).1) hab).2
    refine ENNReal.toReal_mono (hG ab hab).2.eLpNorm_ne_top ?_
    rw [Measure.restrict_univ, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hKU le_rfl)
  refine ⟨fun i => (key i).1, ?_⟩
  unfold chartSobolevNormVec
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (key i).2

/-! ### Transport from one function -/

theorem transport_pt (m : ℕ) {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (P : (PlaneCoord → ι → ℝ) → Prop) (g : (PlaneCoord → ι → ℝ) → PlaneCoord → ι → ℝ)
    (H : ∀ x ∈ closure U, ∃ Ω : Set PlaneCoord, IsOpen Ω ∧ x ∈ Ω ∧
      ∃ (Φ : PlaneCoord → PlaneCoord) (M : PlaneCoord → Matrix ι ι ℝ),
        (∀ r : ℕ, ContDiffOn ℝ r Φ Ω) ∧ HasSmoothChartInverse Ω Φ ∧
        (∀ r : ℕ, ContDiffOn ℝ r (fun z i i' => M z i i') Ω) ∧
        ∀ f, P f → ∀ z ∈ Ω, g f z = M z *ᵥ f (Φ z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, P f → IsChartSobolevVec univ m 2 f →
      IsChartSobolevVec U m 2 (g f) ∧
        chartSobolevNormVec U m 2 (g f) ≤ C * chartSobolevNormVec univ m 2 f := by
  classical
  choose Ω hΩo hxΩ Φ M hΦ hinv hM hg using H
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover (fun x : closure U => Ω x.1 x.2)
    (fun x => hΩo _ _) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxΩ _ _⟩)
  obtain ⟨C, hC, h⟩ := transport (κ := t) m U hU hUc (fun j => Ω j.1.1 j.1.2) (fun j => hΩo _ _)
    (fun x hx => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hxj⟩)
    (fun j => Φ j.1.1 j.1.2) (fun j => hΦ _ _) (fun j => hinv _ _) (fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => mapsTo_univ _ _) (fun j => M j.1.1 j.1.2) (fun j => hM _ _)
  refine ⟨C * Fintype.card t, mul_nonneg hC (Nat.cast_nonneg _), fun f hP hf => ?_⟩
  obtain ⟨h1, h2⟩ := h (fun _ => f) (fun _ => hf) (g f) fun j =>
    (ae_restrict_mem (hΩo _ _).measurableSet).mono fun z hz => hg _ _ f hP z hz
  refine ⟨h1, h2.trans_eq ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-! ### Sections supported in one chart -/

variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

theorem smooth_trans (hD : D.Admissible k δb δm) {T : BundleCocycle D.S ι} (hT : T.IsSmooth)
    (b a : D.A) {Ω : Set PlaneCoord} (hΩ : Ω ⊆ D.S.overlap a b) (r : ℕ) :
    ContDiffOn ℝ r (fun z i j => T.trans b a ((D.S.chart a).symm z) i j) Ω := by
  have h1 := hT r b a
  have h2 : MapsTo (D.S.change a b) Ω (D.S.overlap b a) := fun z hz =>
    (change_mem D.S a b (hΩ hz)).1
  refine (h1.comp ((hD.smoothAtlas r a b).mono hΩ) h2).congr fun z hz => ?_
  have hz' : z ∈ (D.S.chart a).target ∧ (D.S.chart a).symm z ∈ (D.S.chart b).source :=
    mem_overlap.1 (hΩ hz)
  have e : (D.S.chart b).symm (D.S.change a b z) = (D.S.chart a).symm z :=
    (D.S.chart b).left_inv hz'.2
  funext i j
  change T.trans b a ((D.S.chart a).symm z) i j =
    T.trans b a ((D.S.chart b).symm (D.S.change a b z)) i j
  rw [e]

/-- The image of a compact part of a chart in the surface. -/
theorem compact_chart (a : D.A) {K : Set PlaneCoord} (hK : IsCompact K)
    (hKa : K ⊆ (D.S.chart a).target) :
    letI := gluedTopology D.S
    IsCompact ((D.S.chart a).symm '' K) := by
  letI := gluedTopology D.S
  exact hK.image_of_continuousOn ((continuousOn_chart_symm D.S a).mono hKa)

theorem open_away (hD : D.Admissible k δb δm) (a c : D.A) {K : Set PlaneCoord} (hK : IsCompact K)
    (hKa : K ⊆ (D.S.chart a).target) :
    IsOpen ((D.S.chart c).target ∩ (D.S.chart c).symm ⁻¹' ((D.S.chart a).symm '' K)ᶜ) := by
  letI := gluedTopology D.S
  haveI := t2Space_glued D.S hD.openOverlaps hD.smoothAtlas hD.separatedAtlas
  exact (continuousOn_chart_symm D.S c).isOpen_inter_preimage (D.S.isOpen_target c)
    (compact_chart a hK hKa).isClosed.isOpen_compl

theorem section_zero (a c : D.A) (T : BundleCocycle D.S ι) {K : Set PlaneCoord}
    {h : PlaneCoord → ι → ℝ} (h0 : ∀ w ∉ K, h w = 0) {z : PlaneCoord}
    (hz : (D.S.chart c).symm z ∉ (D.S.chart a).symm '' K) : chartSection D a T h c z = 0 := by
  unfold chartSection
  split_ifs with hs
  · have : h (D.S.chart a ((D.S.chart c).symm z)) = 0 :=
      h0 _ fun hm => hz ⟨_, hm, (D.S.chart a).left_inv hs⟩
    rw [this, Matrix.mulVec_zero]
  · rfl

theorem section_push (hD : D.Admissible k δb δm) {T : BundleCocycle D.S ι} (hT : T.IsSmooth)
    (a c : D.A) (m : ℕ) {K : Set PlaneCoord} (hK : IsCompact K) (hKa : K ⊆ (D.S.chart a).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ, (∀ w ∉ K, h w = 0) →
      IsChartSobolevVec univ m 2 h →
      IsChartSobolevVec (D.puncturedCore c) m 2 (chartSection D a T h c) ∧
        chartSobolevNormVec (D.puncturedCore c) m 2 (chartSection D a T h c) ≤
          C * chartSobolevNormVec univ m 2 h := by
  have hsub : D.puncturedCore c ⊆ D.S.core c := fun y hy => hy.1
  refine transport_pt m (isOpen_puncturedCore hD c)
    ((D.S.relCompact_core c).1.of_isClosed_subset isClosed_closure (closure_mono hsub))
    (fun h => ∀ w ∉ K, h w = 0) (fun h => chartSection D a T h c) fun x hx => ?_
  have hxt : x ∈ (D.S.chart c).target := (D.S.relCompact_core c).2 (closure_mono hsub hx)
  by_cases h1 : (D.S.chart c).symm x ∈ (D.S.chart a).symm '' K
  · have hxo : x ∈ D.S.overlap c a := by
      obtain ⟨w, hw, e⟩ := h1
      refine mem_overlap.2 ⟨hxt, ?_⟩
      rw [← e]
      exact (D.S.chart a).map_target (hKa hw)
    refine ⟨D.S.overlap c a, hD.openOverlaps c a, hxo, D.S.change c a,
      fun z => T.trans a c ((D.S.chart c).symm z), fun r => hD.smoothAtlas r c a,
      chart_inverse D.S hD.openOverlaps hD.smoothAtlas c a (hD.openOverlaps c a) subset_rfl,
      fun r => smooth_trans hD hT a c subset_rfl r, fun h _ z hz => ?_⟩
    have hs := (mem_overlap.1 hz).2
    show chartSection D a T h c z = _
    unfold chartSection
    rw [if_pos hs]
    rfl
  · have hO := open_away hD a c hK hKa
    refine ⟨_, hO, ⟨hxt, h1⟩, id, fun _ => 0, fun r => contDiff_id.contDiffOn,
      hasSmoothChartInverse_id _ hO, fun r => contDiffOn_const, fun h h0 z hz => ?_⟩
    rw [Matrix.zero_mulVec]
    exact section_zero a c T h0 hz.2

/-! ### The collar of an end -/

/-- All the properties of the collar of an end. -/
structure Gluing (D : CylindricalEllipticData ι) (e : D.E) (w ε : ℝ) : Prop where
  w_pos : 0 < w
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  collar_eq : (D.endData e).collar = (D.endData e).region.collarStrip w
  mem : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).change y ∈ (D.S.chart (D.endData e).chartIdx).target
  smooth : ∀ m : ℕ, ContDiffOn ℝ m (D.endData e).change
    ((D.endData e).region.extCollarStrip w ε)
  bij : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    Function.Bijective (fderiv ℝ (D.endData e).change y)
  inj : ∀ y₁ ∈ (D.endData e).region.extCollarStrip w ε,
    ∀ y₂ ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).change y₁ = (D.endData e).change y₂ ↔
      ∃ m : ℤ, y₁ = y₂ + (m : ℝ) • planeDir 0
  src_smooth : ∀ m : ℕ, ContDiffOn ℝ m (fun y => fun i j => (D.endData e).srcFrame y i j)
    ((D.endData e).region.extCollarStrip w ε)
  tgt_smooth : ∀ m : ℕ, ContDiffOn ℝ m (fun y => fun i j => (D.endData e).tgtFrame y i j)
    ((D.endData e).region.extCollarStrip w ε)
  src_unit : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, IsUnit ((D.endData e).srcFrame y)
  tgt_unit : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, IsUnit ((D.endData e).tgtFrame y)
  src_per : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).srcFrame (y + planeDir 0) = (D.endData e).srcFrame y
  tgt_per : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).tgtFrame (y + planeDir 0) = (D.endData e).tgtFrame y
  excised : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).change y ∈ (D.endData e).excised ↔ w ≤ (D.endData e).region.distance y

theorem exists_gluing (hD : D.Admissible k δb δm) (e : D.E) : ∃ w ε : ℝ, Gluing D e w ε := by
  obtain ⟨w, ε, hw, hε, hε1, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := hrest
  exact ⟨w, ε, ⟨hw, hε, hε1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

theorem contDiff_distance (e : D.E) : ContDiff ℝ ∞ (D.endData e).region.distance := by
  have h : (D.endData e).region.distance = fun y =>
      sg (D.endData e).direction * (y 1 - (D.endData e).start) := funext (distance_eq e)
  rw [h]
  exact contDiff_dist _ _

theorem distance_shift (e : D.E) (y : PlaneCoord) (c : ℝ) :
    (D.endData e).region.distance (y + c • planeDir 0) = (D.endData e).region.distance y :=
  CylinderRegion.distance_add_period _ _ _

/-- The expression on the collar, in the frame `Fr` and with weight `e^{ρ d}`, of the section
given by `h` in the chart `a`. -/
def pull (D : CylindricalEllipticData ι) (e : D.E) (w ε : ℝ) (a : D.A) (T : BundleCocycle D.S ι)
    (Fr : PlaneCoord → Matrix ι ι ℝ) (ρ : ℝ) (h : PlaneCoord → ι → ℝ) : PlaneCoord → ι → ℝ :=
  fun y => if -ε < (D.endData e).region.distance y ∧ (D.endData e).region.distance y < w then
    Real.exp (ρ * (D.endData e).region.distance y) • ((Fr y)⁻¹ *ᵥ
      chartSection D a T h (D.endData e).chartIdx ((D.endData e).change y)) else 0

theorem pull_periodic (e : D.E) {w ε : ℝ} (hc : Gluing D e w ε) (a : D.A)
    (T : BundleCocycle D.S ι) (Fr : PlaneCoord → Matrix ι ι ℝ)
    (hFp : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, Fr (y + planeDir 0) = Fr y)
    (ρ : ℝ) (h : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    pull D e w ε a T Fr ρ h (y + planeDir 0) = pull D e w ε a T Fr ρ h y := by
  have d : (D.endData e).region.distance (y + planeDir 0) = (D.endData e).region.distance y := by
    have := distance_shift e y 1
    rwa [one_smul] at this
  unfold pull
  rw [d]
  split_ifs with hy
  · have hext : y ∈ (D.endData e).region.extCollarStrip w ε :=
      ⟨hy.1, by have := hc.ε_pos; linarith [hy.2]⟩
    have hext' : y + planeDir 0 ∈ (D.endData e).region.extCollarStrip w ε := by
      refine ⟨?_, ?_⟩ <;> rw [d]
      exacts [hext.1, hext.2]
    have e1 : (D.endData e).change (y + planeDir 0) = (D.endData e).change y :=
      (hc.inj _ hext' _ hext).2 ⟨1, by rw [Int.cast_one, one_smul]⟩
    rw [e1, hFp y hext]
  · rfl

theorem pull_bound (hD : D.Admissible k δb δm) (e : D.E) {w ε : ℝ} (hc : Gluing D e w ε) (a : D.A)
    {T : BundleCocycle D.S ι} (hT : T.IsSmooth) (Fr : PlaneCoord → Matrix ι ι ℝ)
    (hFr : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => Fr y i j)
      ((D.endData e).region.extCollarStrip w ε))
    (hFu : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, IsUnit (Fr y))
    (hFp : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, Fr (y + planeDir 0) = Fr y)
    (ρ : ℝ) (m : ℕ) {K : Set PlaneCoord} (hK : IsCompact K) (hKa : K ⊆ (D.S.chart a).target)
    (b : ℝ) (hb0 : 0 < b) (hbw : b < w)
    (hav : ∀ y, b ≤ (D.endData e).region.distance y → (D.endData e).region.distance y < w →
      (D.S.chart (D.endData e).chartIdx).symm ((D.endData e).change y) ∉
        (D.S.chart a).symm '' K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ, (∀ z ∉ K, h z = 0) →
      IsChartSobolevVec univ m 2 h →
      IsEndSobolevVec (D.endData e).region m (pull D e w ε a T Fr ρ h) ∧
        endSobolevNormVec (D.endData e).region m (pull D e w ε a T Fr ρ h) ≤
          C * chartSobolevNormVec univ m 2 h := by
  obtain ⟨σ, hσ, hdist, hstrip, -, hper⟩ :=
    region_affine (D.endData e).direction (D.endData e).start
  set d := (D.endData e).region.distance with hd
  set b' := (D.endData e).chartIdx with hb'
  have hdist' : ∀ y, d y = σ * (y 1 - (D.endData e).start) := hdist
  have dc : Continuous d := (contDiff_distance e).continuous
  have zero : ∀ h : PlaneCoord → ι → ℝ, (∀ z ∉ K, h z = 0) → ∀ y, b ≤ d y →
      pull D e w ε a T Fr ρ h y = 0 := by
    intro h h0 y hy
    unfold pull
    split_ifs with hcond
    · rw [section_zero a b' T h0 (hav y hy hcond.2), Matrix.mulVec_zero, smul_zero]
    · rfl
  have tr : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : PlaneCoord → ι → ℝ, (∀ z ∉ K, h z = 0) →
      IsChartSobolevVec univ m 2 h →
      IsChartSobolevVec (window σ (D.endData e).start b) m 2 (pull D e w ε a T Fr ρ h) ∧
        chartSobolevNormVec (window σ (D.endData e).start b) m 2 (pull D e w ε a T Fr ρ h) ≤
          C * chartSobolevNormVec univ m 2 h := by
    refine transport_pt m (isOpen_window _ _ _) (isCompact_closure_window _ _ _ hσ) _ _
      fun x hx => ?_
    have hx0 : 0 ≤ d x := by
      have : closure (window σ (D.endData e).start b) ⊆ {y | 0 ≤ d y} :=
        closure_minimal (fun y hy => by
          show 0 ≤ d y
          rw [hdist']
          exact hy.2.1.le) (isClosed_le continuous_const dc)
      exact this hx
    by_cases hxb : b < d x
    · have hO : IsOpen {y | b < d y} := isOpen_lt continuous_const dc
      refine ⟨_, hO, hxb, id, fun _ => 0, fun r => contDiff_id.contDiffOn,
        hasSmoothChartInverse_id _ hO, fun r => contDiffOn_const, fun h h0 z hz => ?_⟩
      rw [Matrix.zero_mulVec]
      exact zero h h0 z (le_of_lt hz)
    have hxe : x ∈ (D.endData e).region.extCollarStrip w ε := by
      refine ⟨?_, ?_⟩
      · show -ε < d x
        linarith [hc.ε_pos]
      · show d x < w + ε
        linarith [hc.ε_pos, not_lt.1 hxb]
    have hx1 : -ε < d x ∧ d x < w := ⟨hxe.1, lt_of_le_of_lt (not_lt.1 hxb) hbw⟩
    set V : Set PlaneCoord := {y | -ε < d y ∧ d y < w} with hV
    have hVo : IsOpen V := (isOpen_lt continuous_const dc).inter (isOpen_lt dc continuous_const)
    have hVe : V ⊆ (D.endData e).region.extCollarStrip w ε := fun y hy =>
      ⟨hy.1, by
        show d y < w + ε
        linarith [hy.2, hc.ε_pos]⟩
    have ccont : ContinuousOn (D.endData e).change V := ((hc.smooth 0).mono hVe).continuousOn
    by_cases hp : (D.S.chart b').symm ((D.endData e).change x) ∈ (D.S.chart a).symm '' K
    swap
    · have hO : IsOpen (V ∩ (D.endData e).change ⁻¹' ((D.S.chart b').target ∩
          (D.S.chart b').symm ⁻¹' ((D.S.chart a).symm '' K)ᶜ)) :=
        ccont.isOpen_inter_preimage hVo (open_away hD a b' hK hKa)
      refine ⟨_, hO, ⟨hx1, hc.mem x hxe, hp⟩, id, fun _ => 0, fun r => contDiff_id.contDiffOn,
        hasSmoothChartInverse_id _ hO, fun r => contDiffOn_const, fun h h0 z hz => ?_⟩
      rw [Matrix.zero_mulVec]
      show pull D e w ε a T Fr ρ h z = 0
      unfold pull
      rw [if_pos (show -ε < (D.endData e).region.distance z ∧
        (D.endData e).region.distance z < w from hz.1), ← hb', section_zero a b' T h0 hz.2.2,
        Matrix.mulVec_zero, smul_zero]
    obtain ⟨W, W', τ, hW, hW', hxW, hWe, hτ, hmap, -, hl, hr⟩ :=
      local_inverse ((D.endData e).region.isOpen_extCollarStrip w ε) hc.smooth hc.bij hxe
    set Ω : Set PlaneCoord := (W ∩ V) ∩ (D.endData e).change ⁻¹' D.S.overlap b' a with hΩ
    have hΩo : IsOpen Ω :=
      (ccont.mono inter_subset_right).isOpen_inter_preimage (hW.inter hVo) (hD.openOverlaps b' a)
    have hΩW : Ω ⊆ W := fun y hy => hy.1.1
    have hΩe : Ω ⊆ (D.endData e).region.extCollarStrip w ε := hΩW.trans hWe
    have hxo : (D.endData e).change x ∈ D.S.overlap b' a := by
      obtain ⟨u, hu, eq⟩ := hp
      refine mem_overlap.2 ⟨hc.mem x hxe, ?_⟩
      rw [← eq]
      exact (D.S.chart a).map_target (hKa hu)
    have hΩm : MapsTo (D.endData e).change Ω (D.S.overlap b' a) := fun y hy => hy.2
    have hinv1 : HasSmoothChartInverse Ω (D.endData e).change :=
      restrict_inverse hW' hτ hmap hl hr hΩo hΩW
    have hinv : HasSmoothChartInverse Ω (D.S.change b' a ∘ (D.endData e).change) :=
      comp_hasInverse hinv1 (chart_inverse D.S hD.openOverlaps hD.smoothAtlas b' a
        (hD.openOverlaps b' a) subset_rfl) hΩm
    have hch : ∀ r : ℕ, ContDiffOn ℝ r (D.endData e).change Ω := fun r => (hc.smooth r).mono hΩe
    refine ⟨Ω, hΩo, ⟨⟨hxW, hx1⟩, hxo⟩, D.S.change b' a ∘ (D.endData e).change,
      fun y => Real.exp (ρ * d y) • ((Fr y)⁻¹ *
        T.trans a b' ((D.S.chart b').symm ((D.endData e).change y))),
      fun r => (hD.smoothAtlas r b' a).comp (hch r) hΩm, hinv, fun r => ?_,
      fun h _ z hz => ?_⟩
    · have hinvF : ContDiffOn ℝ r (fun y i j => (Fr y)⁻¹ i j) Ω := by
        refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
        refine contDiffOn_inv (m := Fr) (fun i j => ?_) (fun y hy => ?_) i j
        · exact (contDiffOn_pi.1 (contDiffOn_pi.1 (hFr r) i) j).mono hΩe
        · exact ((Matrix.isUnit_iff_isUnit_det _).1 (hFu y (hΩe hy))).ne_zero
      have htr : ContDiffOn ℝ r (fun y i j =>
          T.trans a b' ((D.S.chart b').symm ((D.endData e).change y)) i j) Ω :=
        (smooth_trans hD hT a b' subset_rfl r).comp (hch r) hΩm
      have hex : ContDiffOn ℝ r (fun y => Real.exp (ρ * d y)) Ω :=
        (Real.contDiff_exp.comp (contDiff_const.mul
          (contDiff_infty.1 (contDiff_distance e) r))).contDiffOn
      refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      refine hex.mul (ContDiffOn.sum fun l _ => ?_)
      exact (contDiffOn_pi.1 (contDiffOn_pi.1 hinvF i) l).mul
        (contDiffOn_pi.1 (contDiffOn_pi.1 htr l) j)
    · have hs := (mem_overlap.1 hz.2).2
      show pull D e w ε a T Fr ρ h z = _
      unfold pull
      rw [if_pos (show -ε < (D.endData e).region.distance z ∧
        (D.endData e).region.distance z < w from hz.1.2), ← hb']
      unfold chartSection
      rw [if_pos hs, Matrix.smul_mulVec_assoc, Matrix.mulVec_mulVec]
      rfl
  obtain ⟨C, hC, htr⟩ := tr
  set n : ℕ := (chartMultiIndices m).card with hn
  refine ⟨n * C, mul_nonneg (Nat.cast_nonneg _) hC, fun h h0 hh => ?_⟩
  obtain ⟨h1, h2⟩ := htr h h0 hh
  have comp : ∀ i, IsEndSobolev (D.endData e).region m (fun y => pull D e w ε a T Fr ρ h y i) ∧
      endSobolevNorm (D.endData e).region m (fun y => pull D e w ε a T Fr ρ h y i) ≤
        n * chartSobolevNorm (window σ (D.endData e).start b) m 2
          (fun y => pull D e w ε a T Fr ρ h y i) := by
    intro i
    have := end_of_window (D.endData e).direction (D.endData e).start σ hstrip
      (fun y hy => ⟨(hper y hy).1, (hper y hy).2.1⟩) m
      (f := fun y => pull D e w ε a T Fr ρ h y i)
      (fun y => congrFun (pull_periodic e hc a T Fr hFp ρ h y) i) b hb0
      (fun y hy => congrFun (zero h h0 y (by rw [hdist']; exact hy)) i) (h1 i)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  refine ⟨fun i => (comp i).1, ?_⟩
  refine le_trans (Finset.sum_le_sum fun i _ => (comp i).2) ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ### Push forward from a ball in the collar -/

/-- A ball on which the coordinate change of an end is invertible. -/
structure BallChart (D : CylindricalEllipticData ι) (e : D.E) (y₀ : PlaneCoord) (r : ℝ)
    (τ : PlaneCoord → PlaneCoord) : Prop where
  open_image : ∀ s : ℝ, s ≤ r → IsOpen ((D.endData e).change '' ball y₀ s)
  smooth : ∀ m : ℕ, ContDiffOn ℝ m τ ((D.endData e).change '' ball y₀ r)
  left : ∀ y ∈ ball y₀ r, τ ((D.endData e).change y) = y

theorem exists_ballChart (e : D.E) {w ε : ℝ} (hc : Gluing D e w ε) {y₀ : PlaneCoord}
    (hy : y₀ ∈ (D.endData e).region.extCollarStrip w ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ τ, ∀ r ≤ r₀, BallChart D e y₀ r τ ∧
      ball y₀ r ⊆ (D.endData e).region.extCollarStrip w ε := by
  obtain ⟨W, W', τ, hW, hW', hyW, hWe, hτ, hmap, hmap', hl, hr⟩ :=
    local_inverse ((D.endData e).region.isOpen_extCollarStrip w ε) hc.smooth hc.bij hy
  obtain ⟨r₀, hr₀, hb⟩ := Metric.isOpen_iff.1 hW y₀ hyW
  refine ⟨r₀, hr₀, τ, fun r hr' => ?_⟩
  have hsub : ball y₀ r ⊆ W := (ball_subset_ball hr').trans hb
  have img : ∀ s ≤ r, (D.endData e).change '' ball y₀ s = W' ∩ τ ⁻¹' ball y₀ s := by
    intro s hs
    have hs' : ball y₀ s ⊆ W := (ball_subset_ball hs).trans hsub
    ext x
    constructor
    · rintro ⟨y, hy', rfl⟩
      refine ⟨hmap (hs' hy'), ?_⟩
      show τ _ ∈ ball y₀ s
      rw [hl y (hs' hy')]
      exact hy'
    · rintro ⟨hx, h'⟩
      exact ⟨τ x, h', hr x hx⟩
  refine ⟨⟨fun s hs => ?_, fun m => ?_, fun y hy' => hl y (hsub hy')⟩, hsub.trans hWe⟩
  · rw [img s hs]
    exact (hτ 0).continuousOn.isOpen_inter_preimage hW' isOpen_ball
  · rw [img r le_rfl]
    exact (hτ m).mono inter_subset_left

/-- The function in the core chart given by `v` in the frame `Fr` near a point of the collar. -/
def push (D : CylindricalEllipticData ι) (e : D.E) (y₀ : PlaneCoord) (r : ℝ)
    (τ : PlaneCoord → PlaneCoord) (Fr : PlaneCoord → Matrix ι ι ℝ) (v : PlaneCoord → ι → ℝ) :
    PlaneCoord → ι → ℝ :=
  letI := Classical.decPred (· ∈ (D.endData e).change '' ball y₀ r)
  fun z => if z ∈ (D.endData e).change '' ball y₀ r then Fr (τ z) *ᵥ v (τ z) else 0

theorem push_zero (e : D.E) {y₀ : PlaneCoord} {r : ℝ} {τ : PlaneCoord → PlaneCoord}
    (hb : BallChart D e y₀ r τ) (Fr : PlaneCoord → Matrix ι ι ℝ) {v : PlaneCoord → ι → ℝ}
    (hv : ∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0) :
    ∀ z ∉ (D.endData e).change '' closedBall y₀ (3 * r / 4), push D e y₀ r τ Fr v z = 0 := by
  intro z hz
  unfold push
  split_ifs with h
  · obtain ⟨y, hy, rfl⟩ := h
    rw [hb.left y hy, hv y fun hm => hz ⟨y, hm, rfl⟩, Matrix.mulVec_zero]
  · rfl

theorem push_apply (e : D.E) {y₀ : PlaneCoord} {r : ℝ} {τ : PlaneCoord → PlaneCoord}
    (hb : BallChart D e y₀ r τ) (Fr : PlaneCoord → Matrix ι ι ℝ) (v : PlaneCoord → ι → ℝ)
    {y : PlaneCoord} (hy : y ∈ ball y₀ r) :
    push D e y₀ r τ Fr v ((D.endData e).change y) = Fr y *ᵥ v y := by
  unfold push
  rw [if_pos (mem_image_of_mem _ hy), hb.left y hy]

theorem push_bound (e : D.E) {w ε : ℝ} (hc : Gluing D e w ε) {y₀ : PlaneCoord} {r : ℝ}
    (hr : 0 < r) {τ : PlaneCoord → PlaneCoord} (hb : BallChart D e y₀ r τ)
    (hball : ball y₀ r ⊆ (D.endData e).region.extCollarStrip w ε)
    (Fr : PlaneCoord → Matrix ι ι ℝ)
    (hFr : ∀ m : ℕ, ContDiffOn ℝ m (fun y i j => Fr y i j)
      ((D.endData e).region.extCollarStrip w ε)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PlaneCoord → ι → ℝ, (∀ y ∉ closedBall y₀ (3 * r / 4), v y = 0) →
      IsChartSobolevVec univ m 2 v →
      IsChartSobolevVec univ m 2 (push D e y₀ r τ Fr v) ∧
        chartSobolevNormVec univ m 2 (push D e y₀ r τ Fr v) ≤
          C * chartSobolevNormVec univ m 2 v := by
  set f := (D.endData e).change with hf
  have h78 : 7 * r / 8 < r := by linarith
  have h34 : 3 * r / 4 < 7 * r / 8 := by linarith
  set U : Set PlaneCoord := f '' ball y₀ (7 * r / 8) with hU
  set Ω : Set PlaneCoord := f '' ball y₀ r with hΩ
  have hUo : IsOpen U := hb.open_image _ h78.le
  have hΩo : IsOpen Ω := hb.open_image _ le_rfl
  have fc : ContinuousOn f (closedBall y₀ (7 * r / 8)) :=
    ((hc.smooth 0).continuousOn).mono ((closedBall_subset_ball h78).trans hball)
  have hcpt : IsCompact (f '' closedBall y₀ (7 * r / 8)) :=
    (isCompact_closedBall _ _).image_of_continuousOn fc
  have hcl : closure U ⊆ f '' closedBall y₀ (7 * r / 8) :=
    closure_minimal (image_subset _ ball_subset_closedBall) hcpt.isClosed
  have hinv : HasSmoothChartInverse Ω τ := by
    have img : τ '' Ω = ball y₀ r := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hb.left y hy]
        exact hy
      · exact ⟨f y, mem_image_of_mem _ hy, hb.left y hy⟩
    refine ⟨by rw [img]; exact isOpen_ball, f, fun n => ?_, fun z hz => ?_⟩
    · rw [img]
      exact (hc.smooth n).mono hball
    · obtain ⟨y, hy, rfl⟩ := hz
      rw [hb.left y hy]
  have hτm : MapsTo τ Ω (ball y₀ r) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hb.left y hy]
    exact hy
  have tr : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PlaneCoord → ι → ℝ, True → IsChartSobolevVec univ m 2 v →
      IsChartSobolevVec U m 2 (push D e y₀ r τ Fr v) ∧
        chartSobolevNormVec U m 2 (push D e y₀ r τ Fr v) ≤
          C * chartSobolevNormVec univ m 2 v := by
    refine transport_pt m hUo (hcpt.of_isClosed_subset isClosed_closure hcl) _ _ fun x hx => ?_
    have hxΩ : x ∈ Ω := image_subset _ (closedBall_subset_ball h78) (hcl hx)
    refine ⟨Ω, hΩo, hxΩ, τ, fun z => Fr (τ z), hb.smooth, hinv, fun n => ?_,
      fun v _ z hz => ?_⟩
    · exact (hFr n).comp (hb.smooth n) (hτm.mono_right hball)
    · unfold push
      rw [if_pos hz]
  obtain ⟨C, hC, htr⟩ := tr
  refine ⟨(chartMultiIndices m).card * C, mul_nonneg (Nat.cast_nonneg _) hC, fun v hv hvs => ?_⟩
  obtain ⟨h1, h2⟩ := htr v trivial hvs
  have hK : IsCompact (f '' closedBall y₀ (3 * r / 4)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (fc.mono (closedBall_subset_closedBall h34.le))
  obtain ⟨h3, h4⟩ := vec_univ hUo hK.isClosed (image_subset _ (closedBall_subset_ball h34)) h1
    (push_zero e hb Fr hv)
  refine ⟨h3, h4.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-! ### Periodization -/

/-- The periodization in the angular variable. -/
def per (v : PlaneCoord → ι → ℝ) : PlaneCoord → ι → ℝ :=
  fun y i => ∑' n : ℤ, v (y + (n : ℝ) • planeDir 0) i

theorem per_periodic (v : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    per v (y + planeDir 0) = per v y := by
  funext i
  have e : ∀ n : ℤ, v (y + planeDir 0 + (n : ℝ) • planeDir 0) i =
      (fun m : ℤ => v (y + (m : ℝ) • planeDir 0) i) (Equiv.addRight (1:ℤ) n) := by
    intro n
    simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_smul, one_smul]
    rw [add_assoc, add_comm (planeDir 0)]
  unfold per
  simp only [e]
  exact (Equiv.addRight (1:ℤ)).tsum_eq fun m : ℤ => v (y + (m : ℝ) • planeDir 0) i

theorem shift_coord (y : PlaneCoord) (c : ℝ) : (y + c • planeDir 0 : PlaneCoord) 0 = y 0 + c :=
  coord_add_smul y c

/-- Only the translates in a window contribute to the periodization near the support. -/
theorem per_window {v : PlaneCoord → ι → ℝ} {y₀ : PlaneCoord} {ρ : ℝ} (hρ : ρ < 1)
    (hv : ∀ y ∉ closedBall y₀ ρ, v y = 0) {y : PlaneCoord} (a : ℝ) (ha : |y 0 - a| < 3 / 2) :
    per v y = fun i => ∑ n ∈ Finset.Icc (⌊y₀ 0 - a⌋ - 3) (⌊y₀ 0 - a⌋ + 4),
      v (y + (n : ℝ) • planeDir 0) i := by
  funext i
  refine tsum_eq_sum fun n hn => ?_
  have : y + (n : ℝ) • planeDir 0 ∉ closedBall y₀ ρ := by
    intro hm
    refine hn ?_
    rw [mem_closedBall, dist_eq_norm] at hm
    have h1 := (abs_coord_le (y + (n : ℝ) • planeDir 0 - y₀) 0).trans hm
    have e : (y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0 = y 0 + n - y₀ 0 := by
      have : (y + (n : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0 =
          (y + (n : ℝ) • planeDir 0 : PlaneCoord) 0 - y₀ 0 := rfl
      rw [this, shift_coord]
    rw [e] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    obtain ⟨h4, h5⟩ := abs_lt.1 ha
    have f1 := Int.floor_le (y₀ 0 - a)
    have f2 := Int.lt_floor_add_one (y₀ 0 - a)
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : (⌊y₀ 0 - a⌋ : ℝ) - 3 ≤ n := by linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ⌊y₀ 0 - a⌋ + 4 := by linarith
      exact_mod_cast this
  rw [hv _ this, Pi.zero_apply]

theorem per_bound (e : D.E) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y₀ : PlaneCoord) (ρ : ℝ), ρ < 1 → ∀ v : PlaneCoord → ι → ℝ,
      (∀ y ∉ closedBall y₀ ρ, v y = 0) → IsChartSobolevVec univ m 2 v →
      IsEndSobolevVec (D.endData e).region m (per v) ∧
        endSobolevNormVec (D.endData e).region m (per v) ≤
          C * chartSobolevNormVec univ m 2 v := by
  obtain ⟨σ, hσ, hdist, hstrip, -, hper⟩ :=
    region_affine (D.endData e).direction (D.endData e).start
  set d := (D.endData e).region.distance with hd
  set N := (D.endData e).start with hN
  have hdist' : ∀ y, d y = σ * (y 1 - N) := hdist
  set n : ℕ := (chartMultiIndices m).card with hn
  refine ⟨(n : ℝ) * (n * 8), by positivity, fun y₀ ρ hρ v hv hvs => ?_⟩
  set b : ℝ := max (d y₀ + 1) 1 with hb
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  set t : Finset ℤ := Finset.Icc (⌊y₀ 0 - 0⌋ - 3) (⌊y₀ 0 - 0⌋ + 4) with ht
  have tcard : t.card = 8 := by
    rw [ht, Int.card_Icc]
    omega
  have far : ∀ y, b ≤ σ * (y 1 - N) → per v y = 0 := by
    intro y hy
    funext i
    have : ∀ j : ℤ, v (y + (j : ℝ) • planeDir 0) i = 0 := by
      intro j
      have : y + (j : ℝ) • planeDir 0 ∉ closedBall y₀ ρ := by
        intro hm
        rw [mem_closedBall] at hm
        have h1 := distance_lip (D := D) e (y + (j : ℝ) • planeDir 0) y₀
        rw [distance_shift] at h1
        have h2 := (le_abs_self _).trans (h1.trans hm)
        have h3 : d y₀ + 1 ≤ d y := by
          rw [hdist' y]
          exact (le_max_left _ _).trans hy
        rw [← hd] at h2
        linarith
      rw [hv _ this, Pi.zero_apply]
    simp only [per, this, tsum_zero, Pi.zero_apply]
  have key : ∀ i, IsChartSobolev (window σ N b) m 2 (fun y => per v y i) ∧
      chartSobolevNorm (window σ N b) m 2 (fun y => per v y i) ≤
        (n : ℝ) * 8 * chartSobolevNorm univ m 2 (fun y => v y i) := by
    intro i
    have hW := isOpen_window σ N b
    obtain ⟨G, hG⟩ := hvs i
    have hj : ∀ j ∈ t, IsWordJet (window σ N b) m (fun y => v (y + (j : ℝ) • planeDir 0) i)
        (fun ab y => G ab (y + (j : ℝ) • planeDir 0)) := by
      intro j _ ab hab
      exact word_restrict isOpen_univ hW (subset_univ _) _ _ _
        (word_translate isOpen_univ _ (fun _ => by simp) _ (hG ab hab).1)
    have hsum := IsWordJet.sum hW t _ _ hj
    have eq : (fun y => ∑ j ∈ t, v (y + (j : ℝ) • planeDir 0) i) =ᵐ[volume.restrict
        (window σ N b)] fun y => per v y i := by
      refine (ae_restrict_mem hW.measurableSet).mono fun y hy => ?_
      symm
      refine tsum_eq_sum fun j hj => ?_
      have : y + (j : ℝ) • planeDir 0 ∉ closedBall y₀ ρ := by
        intro hm
        refine hj ?_
        rw [mem_closedBall, dist_eq_norm] at hm
        have h2 := (abs_coord_le (y + (j : ℝ) • planeDir 0 - y₀) 0).trans hm
        have e' : (y + (j : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0 = y 0 + j - y₀ 0 := by
          have : (y + (j : ℝ) • planeDir 0 - y₀ : PlaneCoord) 0 =
              (y + (j : ℝ) • planeDir 0 : PlaneCoord) 0 - y₀ 0 := rfl
          rw [this, shift_coord]
        rw [e'] at h2
        obtain ⟨h3, h4⟩ := abs_le.1 h2
        have f1 := Int.floor_le (y₀ 0 - 0)
        have f2 := Int.lt_floor_add_one (y₀ 0 - 0)
        have y1 := hy.1.1
        have y2 := hy.1.2
        refine Finset.mem_Icc.2 ⟨?_, ?_⟩
        · have : (⌊y₀ 0 - 0⌋ : ℝ) - 3 ≤ j := by linarith
          exact_mod_cast this
        · have : (j : ℝ) ≤ ⌊y₀ 0 - 0⌋ + 4 := by linarith
          exact_mod_cast this
      rw [hv _ this, Pi.zero_apply]
    have mem : ∀ ab ∈ chartMultiIndices m, ∀ j : ℤ,
        Memℒp (fun y => G ab (y + (j : ℝ) • planeDir 0)) 2 (volume.restrict (window σ N b)) := by
      intro ab hab j
      have h := (hG ab hab).2
      rw [Measure.restrict_univ] at h
      exact (h.comp_measurePreserving (mp_add _)).restrict _
    have hjet : HasChartWeakJet (window σ N b) m 2 (fun y => per v y i)
        (fun ab y => ∑ j ∈ t, G ab (y + (j : ℝ) • planeDir 0)) := fun ab hab =>
      ⟨(chartWeakDerivWord_congr _ _ eq _).1 (hsum ab hab),
        memℒp_finset_sum _ fun j _ => mem ab hab j⟩
    refine ⟨⟨_, hjet⟩, (cnorm_le_sum hW hjet).trans ?_⟩
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ab hab => ?_
    have le1 := le_cnorm isOpen_univ (hvs i) (fun ab hab => (hG ab hab).1) hab
    have fin : eLpNorm (G ab) 2 volume ≠ ⊤ := by
      have := le1.1.eLpNorm_ne_top
      rwa [Measure.restrict_univ] at this
    have le2 : (eLpNorm (G ab) 2 volume).toReal ≤ chartSobolevNorm univ m 2 (fun y => v y i) := by
      have := le1.2
      rwa [Measure.restrict_univ] at this
    have e1 : (fun y => ∑ j ∈ t, G ab (y + (j : ℝ) • planeDir 0)) =
        ∑ j ∈ t, fun y => G ab (y + (j : ℝ) • planeDir 0) := by
      funext y
      rw [Finset.sum_apply]
    have step : eLpNorm (fun y => ∑ j ∈ t, G ab (y + (j : ℝ) • planeDir 0)) 2
        (volume.restrict (window σ N b)) ≤ ∑ _j ∈ t, eLpNorm (G ab) 2 volume := by
      rw [e1]
      refine (eLpNorm_sum_le (fun j _ => (mem ab hab j).1) (by norm_num)).trans
        (Finset.sum_le_sum fun j _ => ?_)
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
      have h := (hG ab hab).2
      rw [Measure.restrict_univ] at h
      exact eLpNorm_comp_measurePreserving h.1 (mp_add _)
    refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun _ _ => fin.lt_top).ne step).trans ?_
    rw [ENNReal.toReal_sum fun _ _ => fin, Finset.sum_const, nsmul_eq_mul, tcard]
    exact mul_le_mul_of_nonneg_left le2 (by positivity)
  have comp : ∀ i, IsEndSobolev (D.endData e).region m (fun y => per v y i) ∧
      endSobolevNorm (D.endData e).region m (fun y => per v y i) ≤
        (n : ℝ) * (n * 8) * chartSobolevNorm univ m 2 (fun y => v y i) := by
    intro i
    have := end_of_window (D.endData e).direction N σ hstrip
      (fun y hy => ⟨(hper y hy).1, (hper y hy).2.1⟩) m (f := fun y => per v y i)
      (fun y => congrFun (per_periodic v y) i) b hb0
      (fun y hy => congrFun (far y hy) i) (key i).1
    rw [Finset.sum_const, nsmul_eq_mul] at this
    refine ⟨this.1, this.2.trans ?_⟩
    rw [mul_assoc, ← hn]
    refine mul_le_mul_of_nonneg_left ((key i).2.trans_eq ?_) (Nat.cast_nonneg _)
    ring
  refine ⟨fun i => (comp i).1, ?_⟩
  unfold endSobolevNormVec chartSobolevNormVec
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (comp i).2

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
