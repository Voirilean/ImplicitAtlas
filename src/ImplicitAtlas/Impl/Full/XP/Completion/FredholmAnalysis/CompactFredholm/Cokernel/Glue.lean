import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Transporting a local expression to a section over the compact normalization

A local expression in one chart with compact support in that chart defines a section of the bundle
over all charts.  The construction is compatible with the chart changes, preserves classical
differentiability and Sobolev regularity, and depends only on the class of the local expression.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open MeasureTheory Set Metric Filter Matrix
open scoped ENNReal Topology Classical

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

theorem mem_overlap {a b : A} {y : PlaneCoord} :
    y ∈ B.S.overlap a b ↔ y ∈ (B.S.chart a).target ∧ (B.S.chart a).symm y ∈ (B.S.chart b).source := by
  unfold ChartSystem.overlap
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  rfl

/-- The section defined by the expression `u` in the chart `c`. -/
def glue (T : BundleCocycle B.S ι) (c : A) (u : PlaneCoord → ι → ℝ) : SectionFamily A ι :=
  fun b y => if y ∈ B.S.overlap b c then
    (T.trans c b ((B.S.chart b).symm y)) *ᵥ u (B.S.change b c y) else 0

theorem glue_add (T : BundleCocycle B.S ι) (c : A) (u u' : PlaneCoord → ι → ℝ) (b : A)
    (y : PlaneCoord) :
    glue B T c (fun z => u z + u' z) b y = glue B T c u b y + glue B T c u' b y := by
  unfold glue
  split_ifs
  · exact Matrix.mulVec_add _ _ _
  · rw [add_zero]

theorem glue_smul (T : BundleCocycle B.S ι) (c : A) (r : ℝ) (u : PlaneCoord → ι → ℝ) (b : A)
    (y : PlaneCoord) : glue B T c (fun z => r • u z) b y = r • glue B T c u b y := by
  unfold glue
  split_ifs
  · exact Matrix.mulVec_smul _ _ _
  · rw [smul_zero]

theorem glue_self (T : BundleCocycle B.S ι) (c : A) (u : PlaneCoord → ι → ℝ) {y : PlaneCoord}
    (hy : y ∈ (B.S.chart c).target) : glue B T c u c y = u y := by
  have hx : (B.S.chart c).symm y ∈ (B.S.chart c).source := (B.S.chart c).map_target hy
  have h : y ∈ B.S.overlap c c := (mem_overlap B).2 ⟨hy, hx⟩
  have e : B.S.change c c y = y := (B.S.chart c).right_inv hy
  unfold glue
  rw [if_pos h, e, T.trans_self c _ hx, Matrix.one_mulVec]

theorem glue_compat (T : BundleCocycle B.S ι) (c : A) (u : PlaneCoord → ι → ℝ) (b b' : A)
    {y : PlaneCoord} (hy : y ∈ B.S.overlap b b') :
    glue B T c u b' (B.S.change b b' y) =
      (T.trans b b' ((B.S.chart b).symm y)) *ᵥ glue B T c u b y := by
  obtain ⟨h1, h2, h3⟩ := extChange_back B b b' hy
  obtain ⟨hyt, hxb'⟩ := (mem_overlap B).1 hy
  set x := (B.S.chart b).symm y with hx
  have hxb : x ∈ (B.S.chart b).source := (B.S.chart b).map_target hyt
  have m1 : B.S.change b b' y ∈ B.S.overlap b' c ↔ x ∈ (B.S.chart c).source := by
    rw [mem_overlap, h3]
    exact ⟨fun h => h.2, fun h => ⟨(B.S.chart b').map_source hxb', h⟩⟩
  have m2 : y ∈ B.S.overlap b c ↔ x ∈ (B.S.chart c).source := by
    rw [mem_overlap]
    exact ⟨fun h => h.2, fun h => ⟨hyt, h⟩⟩
  have e : B.S.change b' c (B.S.change b b' y) = B.S.change b c y := by
    show (B.S.chart c) ((B.S.chart b').symm (B.S.change b b' y)) = (B.S.chart c) x
    rw [h3]
  unfold glue
  by_cases hc : x ∈ (B.S.chart c).source
  · rw [if_pos (m1.2 hc), if_pos (m2.2 hc), h3, e, Matrix.mulVec_mulVec,
      T.trans_comp c b b' x hc hxb hxb']
  · rw [if_neg (fun h => hc (m1.1 h)), if_neg (fun h => hc (m2.1 h)), Matrix.mulVec_zero]

theorem glue_compatible (T : BundleCocycle B.S ι) (c : A) (u : PlaneCoord → ι → ℝ) :
    IsCompatibleFamily B.S T (glue B T c u) := fun a b =>
  (ae_restrict_iff' (B.hasOpenOverlaps a b).measurableSet).mpr
    (Eventually.of_forall fun _ hy => glue_compat B T c u a b hy)

/-- The part of the chart `b` consisting of the points whose `c`-coordinate lies in `K`. -/
def reach (c b : A) (K : Set PlaneCoord) : Set PlaneCoord :=
  {y | ∃ z ∈ K, (B.S.chart c).symm z = (B.S.chart b).symm y}

theorem reach_overlap {c b : A} {K : Set PlaneCoord} (hK : K ⊆ (B.S.chart c).target)
    {y : PlaneCoord} (hy : y ∈ (B.S.chart b).target) (h : y ∈ reach B c b K) :
    y ∈ B.S.overlap b c ∧ B.S.change b c y ∈ K := by
  obtain ⟨z, hz, e⟩ := h
  have hzs : (B.S.chart c).symm z ∈ (B.S.chart c).source := (B.S.chart c).map_target (hK hz)
  refine ⟨(mem_overlap B).2 ⟨hy, e ▸ hzs⟩, ?_⟩
  show (B.S.chart c) ((B.S.chart b).symm y) ∈ K
  rw [← e, (B.S.chart c).right_inv (hK hz)]
  exact hz

theorem mem_reach {c b : A} {K : Set PlaneCoord} {y : PlaneCoord} (hy : y ∈ B.S.overlap b c)
    (h : B.S.change b c y ∈ K) : y ∈ reach B c b K := by
  obtain ⟨_, hs⟩ := (mem_overlap B).1 hy
  exact ⟨_, h, (B.S.chart c).left_inv hs⟩

theorem isOpen_compl_reach (c b : A) {K : Set PlaneCoord} (hK : IsCompact K)
    (hKt : K ⊆ (B.S.chart c).target) :
    IsOpen ((B.S.chart b).target \ reach B c b K) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  set K' : Set (B.S.chart c).target := Subtype.val ⁻¹' K with hK'
  have himg : Subtype.val '' K' = K := by
    rw [hK', Subtype.image_preimage_coe]
    exact inter_eq_right.2 hKt
  have hK'c : IsCompact K' :=
    Topology.IsInducing.subtypeVal.isCompact_iff.2 (by rw [himg]; exact hK)
  have hC := B.separatedAtlas c b
  have hsub : K' ×ˢ ({⟨y, hy.1⟩} : Set (B.S.chart b).target) ⊆
      {p : (B.S.chart c).target × (B.S.chart b).target |
        (B.S.chart c).symm p.1 = (B.S.chart b).symm p.2}ᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ h
    refine hy.2 ⟨z, hz, ?_⟩
    have hw' : (w : PlaneCoord) = y := congrArg Subtype.val (mem_singleton_iff.1 hw)
    rw [← hw']
    exact h
  obtain ⟨U, V, _, hV, hKU, hyV, hUV⟩ :=
    generalized_tube_lemma hK'c isCompact_singleton hC.isOpen_compl hsub
  have hVimg : IsOpen (Subtype.val '' V) :=
    (B.S.isOpen_target b).isOpenMap_subtype_val V hV
  refine mem_of_superset (hVimg.mem_nhds ⟨⟨y, hy.1⟩, hyV rfl, rfl⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨w.2, fun ⟨z, hz, e⟩ => ?_⟩
  exact hUV (mk_mem_prod (hKU (show (⟨z, hKt hz⟩ : (B.S.chart c).target) ∈ K' from hz)) hw) e

theorem glue_eq_zero (T : BundleCocycle B.S ι) {c b : A} {K : Set PlaneCoord}
    {u : PlaneCoord → ι → ℝ} (hu : ∀ z ∉ K, u z = 0) {y : PlaneCoord}
    (h : y ∉ reach B c b K) : glue B T c u b y = 0 := by
  unfold glue
  split_ifs with ho
  · rw [hu _ (fun hz => h (mem_reach B ho hz)), Matrix.mulVec_zero]
  · rfl

theorem trans_smooth_change (T : BundleCocycle B.S ι) (hT : T.IsSmooth) (c b : A) (m : ℕ) :
    ContDiffOn ℝ m (fun y => fun i j => T.trans c b ((B.S.chart b).symm y) i j)
      (B.S.overlap b c) := by
  have hmaps : MapsTo (B.S.change b c) (B.S.overlap b c) (B.S.overlap c b) := fun y hy =>
    (extChange_back B b c hy).2.1
  refine ((hT m c b).comp (B.smoothAtlas m b c) hmaps).congr fun y hy => ?_
  have h3 := (extChange_back B b c hy).2.2
  funext i j
  show T.trans c b ((B.S.chart b).symm y) i j =
    T.trans c b ((B.S.chart c).symm (B.S.change b c y)) i j
  rw [h3]

theorem glue_smooth (T : BundleCocycle B.S ι) (hT : T.IsSmooth) (c b : A) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKt : K ⊆ (B.S.chart c).target) {u : PlaneCoord → ι → ℝ}
    (hu : ∀ z ∉ K, u z = 0) (m : ℕ) (hus : ContDiffOn ℝ m u (B.S.chart c).target) :
    ContDiffOn ℝ m (glue B T c u b) (B.S.chart b).target := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : y ∈ reach B c b K
  · have ho := (reach_overlap B hKt hy h).1
    have hopen := B.hasOpenOverlaps b c
    have hmaps : MapsTo (B.S.change b c) (B.S.overlap b c) (B.S.chart c).target := fun z hz =>
      (extChange_back B b c hz).2.1.1
    have h1 : ContDiffOn ℝ m (fun z => u (B.S.change b c z)) (B.S.overlap b c) :=
      hus.comp (B.smoothAtlas m b c) hmaps
    have h2 : ContDiffOn ℝ m (fun z => (T.trans c b ((B.S.chart b).symm z)) *ᵥ
        u (B.S.change b c z)) (B.S.overlap b c) := by
      refine contDiffOn_pi.2 fun i => ?_
      show ContDiffOn ℝ m (fun z => ∑ j, T.trans c b ((B.S.chart b).symm z) i j *
        u (B.S.change b c z) j) (B.S.overlap b c)
      exact ContDiffOn.sum fun j _ =>
        (contDiffOn_pi.1 (contDiffOn_pi.1 (trans_smooth_change B T hT c b m) i) j).mul
          (contDiffOn_pi.1 h1 j)
    refine (h2.contDiffAt (hopen.mem_nhds ho)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ho] with z hz
    exact if_pos hz
  · refine (contDiffAt_const (c := (0 : ι → ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_reach B c b hK hKt).mem_nhds ⟨hy, h⟩] with z hz
    exact glue_eq_zero B T hu hz.2

theorem glue_ae (T : BundleCocycle B.S ι) (c a : A) {u u' : PlaneCoord → ι → ℝ}
    (hu : ∀ z ∉ B.S.core c, u z = 0) (hu' : ∀ z ∉ B.S.core c, u' z = 0)
    (h : u =ᵐ[volume.restrict (B.S.core c)] u') :
    glue B T c u a =ᵐ[volume.restrict (B.S.chart a).target] glue B T c u' a := by
  set V := B.S.overlap a c ∩ B.S.change a c ⁻¹' B.S.core c with hV
  have hVo : IsOpen V := (B.smoothAtlas 0 a c).continuousOn.isOpen_inter_preimage
    (B.hasOpenOverlaps a c) (B.S.isOpen_core c)
  have h1 := extAe_change B a c (S := B.S.core c) (V := V) inter_subset_left
    (B.S.isOpen_core c).measurableSet hVo.measurableSet (fun y hy => hy.2) h
  refine (ae_restrict_iff' (B.S.isOpen_target a).measurableSet).mpr ?_
  filter_upwards [(ae_restrict_iff' hVo.measurableSet).1 h1] with y hy _
  unfold glue
  split_ifs with ho
  · by_cases hc : B.S.change a c y ∈ B.S.core c
    · rw [hy ⟨ho, hc⟩]
    · rw [hu _ hc, hu' _ hc]
  · rfl

theorem isChartSobolevVec_zero (U : Set PlaneCoord) (m : ℕ) :
    IsChartSobolevVec U m 2 (fun _ : PlaneCoord => (0 : ι → ℝ)) :=
  fun _ => ⟨_, zeroJet U m 2⟩

theorem chartSobolevNormVec_nonneg (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ chartSobolevNormVec U m 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem chartSobolevNormVec_zero (U : Set PlaneCoord) (hU : IsOpen U) (m : ℕ) :
    chartSobolevNormVec U m 2 (fun _ : PlaneCoord => (0 : ι → ℝ)) = 0 := by
  have hp : IsSobolevExponent 2 := by
    constructor <;> norm_num
  exact Finset.sum_eq_zero fun _ _ => chartNorm_zero U hU m 2 hp

/-- The glued section is in `W^{m,2}` on every core, with a bound chosen before the expression. -/
theorem glue_bound (T : BundleCocycle B.S ι) (hT : T.IsSmooth) (c b : A) {K V : Set PlaneCoord}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hVc : V ⊆ B.S.core c) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord → ι → ℝ, (∀ z ∉ K, u z = 0) → IsChartSobolevVec V m 2 u →
      IsChartSobolevVec (B.S.core b) m 2 (glue B T c u b) ∧
        chartSobolevNormVec (B.S.core b) m 2 (glue B T c u b) ≤
          C * chartSobolevNormVec V m 2 u := by
  have hp : IsSobolevExponent 2 := by
    constructor <;> norm_num
  have hKt : K ⊆ (B.S.chart c).target := hKV.trans (hVc.trans (extCore_sub B c))
  have hcore := B.S.relCompact_core b
  set Ω0 := B.S.overlap b c ∩ B.S.change b c ⁻¹' V with hΩ0
  set Ω1 := (B.S.chart b).target \ reach B c b K with hΩ1
  have hΩ0o : IsOpen Ω0 := (B.smoothAtlas 0 b c).continuousOn.isOpen_inter_preimage
    (B.hasOpenOverlaps b c) hV
  have hΩ1o : IsOpen Ω1 := isOpen_compl_reach B c b hK hKt
  have hF0 : IsCompact (closure (B.S.core b) \ Ω1) := hcore.1.diff hΩ1o
  have hF0sub : closure (B.S.core b) \ Ω1 ⊆ Ω0 := by
    rintro y ⟨hy, hn⟩
    have hyt := hcore.2 hy
    have hr : y ∈ reach B c b K := by
      by_contra hr
      exact hn ⟨hyt, hr⟩
    obtain ⟨ho, hc⟩ := reach_overlap B hKt hyt hr
    exact ⟨ho, hKV hc⟩
  obtain ⟨B0, hB0o, hF0B0, hB0sub, hB0c⟩ :=
    exists_open_between_and_isCompact_closure hF0 hΩ0o hF0sub
  have hF1 : IsCompact (closure (B.S.core b) \ B0) := hcore.1.diff hB0o
  have hF1sub : closure (B.S.core b) \ B0 ⊆ Ω1 := by
    rintro y ⟨hy, hn⟩
    by_contra h
    exact hn (hF0B0 ⟨hy, h⟩)
  obtain ⟨B1, hB1o, hF1B1, hB1sub, hB1c⟩ :=
    exists_open_between_and_isCompact_closure hF1 hΩ1o hF1sub
  set Ω : Bool → Set PlaneCoord := fun j => bif j then Ω0 else Ω1 with hΩ
  set Φ : Bool → PlaneCoord → PlaneCoord := fun j => bif j then B.S.change b c else id with hΦd
  set V' : Bool → Set PlaneCoord := fun j => bif j then V else univ with hV'
  set Bv : Bool → Set PlaneCoord := fun j => bif j then B0 else B1 with hBvd
  set M : Bool → PlaneCoord → Matrix ι ι ℝ := fun j => bif j then
    (fun z => T.trans c b ((B.S.chart b).symm z)) else (fun _ => 0) with hMd
  have hΩo : ∀ j, IsOpen (Ω j) := fun j => by cases j <;> assumption
  have hΦ : ∀ (j : Bool) (r : ℕ), ContDiffOn ℝ r (Φ j) (Ω j) := by
    intro j r
    cases j
    · exact contDiffOn_id
    · exact (B.smoothAtlas r b c).mono inter_subset_left
  have hinv : ∀ j, HasSmoothChartInverse (Ω j) (Φ j) := by
    intro j
    cases j
    · refine ⟨?_, id, fun _ => contDiffOn_id, fun _ _ => rfl⟩
      show IsOpen (id '' Ω1)
      rw [image_id]
      exact hΩ1o
    · exact chart_inverse B.S B.hasOpenOverlaps B.smoothAtlas b c hΩ0o inter_subset_left
  have hV'o : ∀ j, IsOpen (V' j) := fun j => by
    cases j
    · exact isOpen_univ
    · exact hV
  have hm : ∀ j, MapsTo (Φ j) (Ω j) (V' j) := fun j => by
    cases j
    · exact fun _ _ => mem_univ _
    · exact fun z hz => hz.2
  have hB : ∀ j, IsOpen (Bv j) ∧ IsChartRelCompact (Bv j) (Ω j) := fun j => by
    cases j
    · exact ⟨hB1o, hB1c, hB1sub⟩
    · exact ⟨hB0o, hB0c, hB0sub⟩
  have hM : ∀ (j : Bool) (r : ℕ), ContDiffOn ℝ r (fun z i i' => M j z i i') (Ω j) := by
    intro j r
    cases j
    · exact contDiffOn_const (c := fun _ _ : ι => (0 : ℝ))
    · exact (trans_smooth_change B T hT c b r).mono inter_subset_left
  have hcov : B.S.core b ⊆ ⋃ j, Bv j := by
    intro y hy
    refine mem_iUnion.2 ?_
    by_cases h : y ∈ B0
    · exact ⟨true, h⟩
    · exact ⟨false, hF1B1 ⟨subset_closure hy, h⟩⟩
  obtain ⟨C, hC, hglue⟩ := localPieces_uniform (ι := ι) (κ := Bool) m 2 hp (B.S.core b)
    (B.S.isOpen_core b) Ω hΩo Φ hΦ hinv V' hV'o hm Bv hB M hM hcov
  refine ⟨C, hC, fun u hu huV => ?_⟩
  set f : Bool → PlaneCoord → ι → ℝ := fun j => bif j then u else fun _ => 0 with hfd
  have hf : ∀ j, IsChartSobolevVec (V' j) m 2 (f j) := fun j => by
    cases j
    · exact isChartSobolevVec_zero _ _
    · exact huV
  have hag : ∀ (j : Bool) (i : ι), (fun z => glue B T c u b z i) =ᵐ[volume.restrict (Bv j)]
      (fun z => (M j z).mulVec (f j (Φ j z)) i) := by
    intro j i
    refine (ae_restrict_mem (hB j).1.measurableSet).mono fun z hz => ?_
    have hzΩ : z ∈ Ω j := (hB j).2.2 (subset_closure hz)
    cases j
    · have hz1 : z ∈ Ω1 := hzΩ
      show glue B T c u b z i = ((0 : Matrix ι ι ℝ).mulVec 0) i
      rw [glue_eq_zero B T hu hz1.2, Matrix.mulVec_zero]
    · have hz0 : z ∈ Ω0 := hzΩ
      show glue B T c u b z i =
        ((T.trans c b ((B.S.chart b).symm z)).mulVec (u (B.S.change b c z))) i
      unfold glue
      rw [if_pos hz0.1]
  refine ⟨(localPieces (ι := ι) (κ := Bool) m 2 hp (B.S.core b) (B.S.isOpen_core b) Ω hΩo Φ hΦ
    hinv V' hV'o hm Bv hB M hM f hf _ hag hcov).1, ?_⟩
  refine (hglue f hf _ hag).trans_eq ?_
  have h0 : chartSobolevNormVec (V' false) m 2 (f false) = 0 :=
    chartSobolevNormVec_zero univ isOpen_univ m
  rw [Fintype.sum_bool, h0, add_zero]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

end
