import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic

/-!
# Banach realizations and bounded point values on the compact normalization

The glued topology of the chart system is compact Hausdorff, the source and target cocycles are
smooth for it, and the section Banach and point value analyses then give the two statements.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

open ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal Topology

section Glued

variable {Surf A : Type} (S : ChartSystem Surf A)

/-- The topology glued from the charts. -/
@[reducible] def gluedTopology : TopologicalSpace Surf where
  IsOpen W := ∀ a, IsOpen ((S.chart a).target ∩ (S.chart a).symm ⁻¹' W)
  isOpen_univ a := by
    simpa only [Set.preimage_univ, Set.inter_univ] using S.isOpen_target a
  isOpen_inter U V hU hV a := by
    have h : (S.chart a).target ∩ (S.chart a).symm ⁻¹' (U ∩ V) =
        ((S.chart a).target ∩ (S.chart a).symm ⁻¹' U) ∩
          ((S.chart a).target ∩ (S.chart a).symm ⁻¹' V) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      tauto
    rw [h]
    exact (hU a).inter (hV a)
  isOpen_sUnion s hs a := by
    have h : (S.chart a).target ∩ (S.chart a).symm ⁻¹' (⋃₀ s) =
        ⋃ W ∈ s, (S.chart a).target ∩ (S.chart a).symm ⁻¹' W := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sUnion, Set.mem_iUnion,
        exists_prop]
      constructor
      · rintro ⟨h1, W, hW, h2⟩
        exact ⟨W, hW, h1, h2⟩
      · rintro ⟨W, hW, h1, h2⟩
        exact ⟨h1, W, hW, h2⟩
    rw [h]
    exact isOpen_biUnion fun W hW => hs W hW a

variable (ho : S.HasOpenOverlaps) (hs : S.IsSmoothAtlas)

include ho in
theorem isOpen_chart_source (a : A) :
    letI := gluedTopology S
    IsOpen (S.chart a).source := by
  letI := gluedTopology S
  intro b
  have h := ho b a
  unfold ChartSystem.overlap at h
  rwa [PartialEquiv.trans_source, PartialEquiv.symm_source] at h

include ho hs in
theorem isOpen_chart_preimage (a : A) (V : Set PlaneCoord) (hV : IsOpen V) :
    letI := gluedTopology S
    IsOpen ((S.chart a).source ∩ S.chart a ⁻¹' V) := by
  letI := gluedTopology S
  intro b
  have hc : ContinuousOn (S.change b a) (S.overlap b a) := (hs 0 b a).continuousOn
  have h := hc.isOpen_inter_preimage (ho b a) hV
  have e : (S.chart b).target ∩ (S.chart b).symm ⁻¹' ((S.chart a).source ∩ S.chart a ⁻¹' V) =
      S.overlap b a ∩ S.change b a ⁻¹' V := by
    unfold ChartSystem.overlap ChartSystem.change
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto
  rw [e]
  exact h

theorem continuousOn_chart_symm (a : A) :
    letI := gluedTopology S
    ContinuousOn (S.chart a).symm (S.chart a).target := by
  letI := gluedTopology S
  rw [continuousOn_open_iff (S.isOpen_target a)]
  intro W hW
  exact hW a

include ho hs in
theorem continuousOn_chart (a : A) :
    letI := gluedTopology S
    ContinuousOn (S.chart a) (S.chart a).source := by
  letI := gluedTopology S
  rw [continuousOn_open_iff (isOpen_chart_source S ho a)]
  intro V hV
  exact isOpen_chart_preimage S ho hs a V hV

theorem compactSpace_glued [Finite A] :
    letI := gluedTopology S
    CompactSpace Surf := by
  letI := gluedTopology S
  refine ⟨?_⟩
  have h : (Set.univ : Set Surf) = ⋃ a, (S.chart a).symm '' closure (S.core a) := by
    refine Set.Subset.antisymm (fun x _ => ?_) (Set.subset_univ _)
    obtain ⟨a, ha, hc⟩ := S.core_cover x
    exact Set.mem_iUnion.mpr ⟨a, S.chart a x, subset_closure hc, (S.chart a).left_inv ha⟩
  rw [h]
  exact isCompact_iUnion fun a => (S.relCompact_core a).1.image_of_continuousOn
    ((continuousOn_chart_symm S a).mono (S.relCompact_core a).2)

include ho hs in
theorem t2Space_glued (hsep : S.IsSeparatedAtlas) :
    letI := gluedTopology S
    T2Space Surf := by
  letI := gluedTopology S
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, ha, -⟩ := S.core_cover x
  obtain ⟨b, hb, -⟩ := S.core_cover y
  let px : (S.chart a).target := ⟨S.chart a x, (S.chart a).map_source ha⟩
  let py : (S.chart b).target := ⟨S.chart b y, (S.chart b).map_source hb⟩
  have hmem : (px, py) ∈ {p : (S.chart a).target × (S.chart b).target |
      (S.chart a).symm p.1 = (S.chart b).symm p.2}ᶜ := by
    intro h
    apply hxy
    have h' : (S.chart a).symm (S.chart a x) = (S.chart b).symm (S.chart b y) := h
    rwa [(S.chart a).left_inv ha, (S.chart b).left_inv hb] at h'
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    isOpen_prod_iff.mp (hsep a b).isOpen_compl px py hmem
  refine ⟨(S.chart a).source ∩ S.chart a ⁻¹' (Subtype.val '' u),
    (S.chart b).source ∩ S.chart b ⁻¹' (Subtype.val '' v),
    isOpen_chart_preimage S ho hs a _ ((S.isOpen_target a).isOpenMap_subtype_val u hu),
    isOpen_chart_preimage S ho hs b _ ((S.isOpen_target b).isOpenMap_subtype_val v hv),
    ⟨ha, px, hxu, rfl⟩, ⟨hb, py, hyv, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨hza, p, hpu, hp⟩ ⟨hzb, q, hqv, hq⟩
  have hmem' : (p, q) ∈ u ×ˢ v := ⟨hpu, hqv⟩
  apply huv hmem'
  show (S.chart a).symm (p : PlaneCoord) = (S.chart b).symm (q : PlaneCoord)
  rw [hp, hq, (S.chart a).left_inv hza, (S.chart b).left_inv hzb]

include ho hs in
theorem smoothNormalizedAtlas_glued {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : BundleCocycle S ι) (hT : T.IsSmooth) :
    letI := gluedTopology S
    SmoothNormalizedAtlas S T := by
  letI := gluedTopology S
  exact ⟨fun a => ⟨isOpen_chart_source S ho a, continuousOn_chart S ho hs a,
      continuousOn_chart_symm S a⟩,
    fun a b => ⟨fun r => hs r a b, fun r => hT r a b⟩⟩

end Glued

section Target

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

theorem change_back (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    B.S.change b a (B.S.change a b y) = y ∧ B.S.change a b y ∈ B.S.overlap b a := by
  unfold ChartSystem.overlap at hy ⊢
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at hy ⊢
  obtain ⟨h1, h2⟩ := hy
  have h3 : (B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y)) = (B.S.chart a).symm y :=
    (B.S.chart b).left_inv h2
  refine ⟨?_, (B.S.chart b).map_source h2, ?_⟩
  · show B.S.chart a ((B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y))) = y
    rw [h3, (B.S.chart a).right_inv h1]
  · show (B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y)) ∈ (B.S.chart a).source
    rw [h3]
    exact (B.S.chart a).map_target h1

theorem fderiv_change_ne_zero (a b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap a b) :
    (fderiv ℝ (B.S.change a b) y (planeDir 0)) 0 ^ 2 +
      (fderiv ℝ (B.S.change a b) y (planeDir 0)) 1 ^ 2 ≠ 0 := by
  intro h
  have h0 : (fderiv ℝ (B.S.change a b) y (planeDir 0)) 0 = 0 := by
    nlinarith [sq_nonneg ((fderiv ℝ (B.S.change a b) y (planeDir 0)) 0),
      sq_nonneg ((fderiv ℝ (B.S.change a b) y (planeDir 0)) 1)]
  have h1 : (fderiv ℝ (B.S.change a b) y (planeDir 0)) 1 = 0 := by
    nlinarith [sq_nonneg ((fderiv ℝ (B.S.change a b) y (planeDir 0)) 0),
      sq_nonneg ((fderiv ℝ (B.S.change a b) y (planeDir 0)) 1)]
  have hz : fderiv ℝ (B.S.change a b) y (planeDir 0) = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hf : DifferentiableAt ℝ (B.S.change a b) y :=
    ((B.smoothAtlas 1 a b).contDiffAt ((B.hasOpenOverlaps a b).mem_nhds hy)).differentiableAt
      le_rfl
  have hg : DifferentiableAt ℝ (B.S.change b a) (B.S.change a b y) :=
    ((B.smoothAtlas 1 b a).contDiffAt
      ((B.hasOpenOverlaps b a).mem_nhds (change_back B a b hy).2)).differentiableAt le_rfl
  have hid : (fun z => B.S.change b a (B.S.change a b z)) =ᶠ[𝓝 y] id := by
    filter_upwards [(B.hasOpenOverlaps a b).mem_nhds hy] with z hz
    exact (change_back B a b hz).1
  have hc : (fderiv ℝ (B.S.change b a) (B.S.change a b y)).comp
      (fderiv ℝ (B.S.change a b) y) = ContinuousLinearMap.id ℝ PlaneCoord := by
    have h2 := fderiv_comp y hg hf
    have h3 : fderiv ℝ (B.S.change b a ∘ B.S.change a b) y = fderiv ℝ id y := hid.fderiv_eq
    rw [← h2, h3, fderiv_id]
  have h4 := congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L (planeDir 0)) hc
  simp only [ContinuousLinearMap.comp_apply, hz, map_zero, ContinuousLinearMap.id_apply] at h4
  have h5 := congrArg (fun v : PlaneCoord => v 0) h4
  simp [planeDir] at h5

/-- The target cocycle is determined by the source cocycle, hence smooth. -/
theorem smooth_target : B.F.IsSmooth := by
  intro m a b
  let c0 : PlaneCoord → ℝ := fun y => (fderiv ℝ (B.S.change a b) y (planeDir 0)) 0
  let c1 : PlaneCoord → ℝ := fun y => (fderiv ℝ (B.S.change a b) y (planeDir 0)) 1
  have hD : ContDiffOn ℝ m (fun y => fderiv ℝ (B.S.change a b) y (planeDir 0))
      (B.S.overlap a b) := by
    have h1 : ContDiffOn ℝ m (fderiv ℝ (B.S.change a b)) (B.S.overlap a b) :=
      (B.smoothAtlas (m + 1) a b).fderiv_of_isOpen (B.hasOpenOverlaps a b) (by norm_cast)
    exact h1.clm_apply contDiffOn_const
  have hc0 : ContDiffOn ℝ m c0 (B.S.overlap a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hD
  have hc1 : ContDiffOn ℝ m c1 (B.S.overlap a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hD
  have hn : ContDiffOn ℝ m (fun y => (c0 y ^ 2 + c1 y ^ 2)⁻¹) (B.S.overlap a b) :=
    ((hc0.pow 2).add (hc1.pow 2)).inv fun y hy => fderiv_change_ne_zero B a b hy
  have hmaps : Set.MapsTo (B.S.change a b) (B.S.overlap a b) (B.S.chart b).target := by
    intro y hy
    have h := (change_back B a b hy).2
    unfold ChartSystem.overlap at h
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source] at h
    exact h.1
  have hJ : ∀ i k : ι, ContDiffOn ℝ m (fun y => B.J.J b (B.S.change a b y) i k)
      (B.S.overlap a b) := by
    intro i k
    have h := contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m b) i) k
    exact h.comp (B.smoothAtlas m a b) hmaps
  have hT : ∀ k j : ι, ContDiffOn ℝ m
      (fun y => B.T.trans a b ((B.S.chart a).symm y) k j) (B.S.overlap a b) := fun k j =>
    contDiffOn_pi.mp (contDiffOn_pi.mp (B.smoothT m a b) k) j
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  have hgoal : ContDiffOn ℝ m (fun y => (c0 y ^ 2 + c1 y ^ 2)⁻¹ *
      ∑ k : ι, (c0 y * (1 : Matrix ι ι ℝ) i k + c1 y * B.J.J b (B.S.change a b y) i k) *
        B.T.trans a b ((B.S.chart a).symm y) k j) (B.S.overlap a b) :=
    hn.mul (ContDiffOn.sum fun k _ =>
      ((hc0.mul contDiffOn_const).add (hc1.mul (hJ i k))).mul (hT k j))
  refine hgoal.congr fun y hy => ?_
  have hsq : B.J.J b (B.S.change a b y) * B.J.J b (B.S.change a b y) = -1 :=
    B.J.sq b _ (hmaps hy)
  have hz := B.zeroOne a b y hy
  have hne : c0 y ^ 2 + c1 y ^ 2 ≠ 0 := fderiv_change_ne_zero B a b hy
  change (c0 y • (1 : Matrix ι ι ℝ) - c1 y • B.J.J b (B.S.change a b y)) *
    B.F.trans a b ((B.S.chart a).symm y) = B.T.trans a b ((B.S.chart a).symm y) at hz
  have key : (c0 y • (1 : Matrix ι ι ℝ) + c1 y • B.J.J b (B.S.change a b y)) *
      (c0 y • 1 - c1 y • B.J.J b (B.S.change a b y)) =
      (c0 y ^ 2 + c1 y ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hsq, smul_neg, smul_smul, sub_neg_eq_add]
    rw [add_smul, sq, sq]
    module
  have hF : B.F.trans a b ((B.S.chart a).symm y) =
      (c0 y ^ 2 + c1 y ^ 2)⁻¹ •
        ((c0 y • (1 : Matrix ι ι ℝ) + c1 y • B.J.J b (B.S.change a b y)) *
          B.T.trans a b ((B.S.chart a).symm y)) := by
    rw [← hz, ← Matrix.mul_assoc, key, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  rw [hF]
  simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply]

end Target

section Norms

/-- A function vanishing almost everywhere has chart norm zero. -/
theorem chartSobolevNorm_eq_zero_of_ae {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] 0) : chartSobolevNorm U k 2 f = 0 := by
  have h0 : chartWeakDeriv U (planeDir 0) 0 0 ∧ chartWeakDeriv U (planeDir 1) 0 0 := by
    constructor <;>
    · refine ⟨(locallyIntegrable_zero).locallyIntegrableOn U,
        (locallyIntegrable_zero).locallyIntegrableOn U, fun φ _ => ?_⟩
      simp
  have hw : ∀ w : List PlaneCoord, (∀ v ∈ w, v = planeDir 0 ∨ v = planeDir 1) →
      chartWeakDerivWord U w f 0 := by
    intro w
    induction w with
    | nil => exact fun _ => hf
    | cons v w ih =>
      intro h
      refine ⟨0, ih fun u hu => h u (List.mem_cons_of_mem v hu), ?_⟩
      rcases h v (List.mem_cons_self v w) with rfl | rfl
      · exact h0.1
      · exact h0.2
  have hj : HasChartWeakJet U k 2 f (fun _ => 0) := by
    intro ab _
    refine ⟨hw _ fun v hv => ?_, MeasureTheory.Memℒp.zero⟩
    unfold chartDirectionWord at hv
    rcases List.mem_append.mp hv with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (List.eq_of_mem_replicate h)
  have hn : chartSobolevNormPow U k 2 f = 0 := by
    refine le_antisymm ?_ bot_le
    refine (iInf₂_le (fun _ => (0 : PlaneCoord → ℝ)) hj).trans (le_of_eq ?_)
    simp [chartJetNormPow]
  unfold chartSobolevNorm chartSobolevENorm
  rw [hn]
  simp

end Norms

section Main

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sobolevNorm_eq_zero_of_core (S : ChartSystem Surf A) (k : ℕ) (s : SectionFamily A ι)
    (h : ∀ a, s a =ᵐ[volume.restrict (S.core a)] 0) : sobolevNorm S k 2 s = 0 := by
  unfold sobolevNorm chartSobolevNormVec
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun i _ => ?_
  refine chartSobolevNorm_eq_zero_of_ae ?_
  filter_upwards [h a] with x hx
  rw [hx]
  rfl

theorem realization_exists (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ)
    [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf] (hS : SmoothNormalizedAtlas S T) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W), CompleteSpace W ∧
      Nonempty (SobolevRealization S T k 2 W) := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hf : SectionBanachFacts S T k 2 :=
    Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach.sectionBanachAnalysis
      S T hS k 2 hp
  obtain ⟨n, m, hr⟩ := sectionBanachExists_of_facts hf hp
  letI := n
  letI := m
  let V : Submodule ℝ (SectionFamily A ι) := sectionSubmodule hf.1
  let q : V →ₗ[ℝ] NormalizedClasses S T k 2 :=
    { toFun := fun s => sectionClass S T k 2 ⟨s.1, s.2⟩
      map_add' := fun s t => (hr.2.2.1 ⟨s.1, s.2⟩ ⟨t.1, t.2⟩ ⟨(s + t).1, (s + t).2⟩ rfl).symm
      map_smul' := fun c s => (hr.2.2.2 c ⟨s.1, s.2⟩ ⟨(c • s).1, (c • s).2⟩ rfl).symm }
  have hq : LinearMap.range q = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine Quotient.inductionOn (motive := fun x => ∃ s, q s = x) x fun s => ?_
    exact ⟨⟨s.1, s.2⟩, rfl⟩
  obtain ⟨g, hg⟩ := q.exists_rightInverse_of_surjective hq
  have hqg : ∀ x, q (g x) = x := fun x => LinearMap.congr_fun hg x
  have hnorm : ∀ x, ‖x‖ = sobolevNorm S k 2 (g x).1 := by
    intro x
    conv_lhs => rw [← hqg x]
    exact hr.2.1 ⟨(g x).1, (g x).2⟩
  refine ⟨NormalizedClasses S T k 2, n, m, hr.1, ⟨
    { sec := V.subtype.comp g
      mem := fun x => (g x).2
      inj := ?_
      surj := ?_
      norm_equiv := ?_ }⟩⟩
  · intro x hx
    have h0 : sobolevNorm S k 2 (g x).1 = 0 := sobolevNorm_eq_zero_of_core S k _ hx
    exact norm_eq_zero.mp ((hnorm x).trans h0)
  · intro s hs
    refine ⟨q ⟨s, hs⟩, fun a => ?_⟩
    have h : sectionClass S T k 2 ⟨(g (q ⟨s, hs⟩)).1, (g (q ⟨s, hs⟩)).2⟩ =
        sectionClass S T k 2 ⟨s, hs⟩ := hqg (q ⟨s, hs⟩)
    have h' := (sectionClass_eq_iff S T k 2 _ _).mp h a
    exact h'.filter_mono
      (ae_mono (Measure.restrict_mono (subset_closure.trans (S.relCompact_core a).2) le_rfl))
  · refine ⟨1, 1, one_pos, one_pos, fun x => ?_⟩
    rw [one_mul, hnorm x]
    exact ⟨le_rfl, le_rfl⟩

theorem points_exist (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ)
    [TopologicalSpace Surf] [CompactSpace Surf] [T2Space Surf] (hS : SmoothNormalizedAtlas S T)
    (hk : IsStandingOrder k) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : SobolevRealization S T k 2 W) (a : A) (z : Surf) (hz : z ∈ (S.chart a).source) :
    ∃ ev : W →L[ℝ] (ι → ℝ), IsPointEvaluation S R.sec a z ev.toLinearMap := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hk' : ChartSobolevPointwiseCondition k 0 2 := by
    unfold ChartSobolevPointwiseCondition
    have h6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [Nat.cast_zero, sub_zero, ENNReal.toReal_ofNat]
    linarith
  obtain ⟨-, ⟨n, m, hr⟩, hrest⟩ :=
    Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.sectionPointAnalysis
      S T hS k 2 hp hk'
  letI := n
  letI := m
  have hev : AllSectionEvaluations S T k 2 := (hrest hr).1
  obtain ⟨ev₀, hev₀, -⟩ := hev a z hz
  obtain ⟨c₁, c₂, -, -, hc⟩ := R.norm_equiv
  let q : W →ₗ[ℝ] NormalizedClasses S T k 2 :=
    { toFun := fun x => sectionClass S T k 2 ⟨R.sec x, R.mem x⟩
      map_add' := fun x y => (hr.2.2.1 ⟨R.sec x, R.mem x⟩ ⟨R.sec y, R.mem y⟩
        ⟨R.sec (x + y), R.mem (x + y)⟩ (map_add R.sec x y).symm).symm
      map_smul' := fun c x => (hr.2.2.2 c ⟨R.sec x, R.mem x⟩ ⟨R.sec (c • x), R.mem (c • x)⟩
        (map_smul R.sec c x).symm).symm }
  have hq : ∀ x, ‖q x‖ ≤ c₂ * ‖x‖ := fun x =>
    le_of_eq_of_le (hr.2.1 ⟨R.sec x, R.mem x⟩) (hc x).2
  refine ⟨ev₀.comp (q.mkContinuous c₂ hq), fun w => ?_⟩
  exact hev₀ ⟨R.sec w, R.mem w⟩

end Main

/-- **PR_ANALYSIS_EL2-ELL-NORM-BAN.**  Banach realizations of the Sobolev sections of the source
and target bundles of the compact normalization, and bounded point values on every source
realization. -/
theorem banach_and_points :
    ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
        BanachRealizationExists B k ∧ PointEvaluationsExist B k := by
  intro Surf A ι _ _ _ B k _
  letI := gluedTopology B.S
  haveI := compactSpace_glued B.S
  haveI := t2Space_glued B.S B.hasOpenOverlaps B.smoothAtlas B.separatedAtlas
  have hT := smoothNormalizedAtlas_glued B.S B.hasOpenOverlaps B.smoothAtlas B.T B.smoothT
  have hF := smoothNormalizedAtlas_glued B.S B.hasOpenOverlaps B.smoothAtlas B.F
    (smooth_target B)
  refine ⟨fun _ => ⟨realization_exists B.S B.T k hT, realization_exists B.S B.F (k - 1) hF⟩,
    fun hk W _ _ _ R a z hz => ?_⟩
  exact points_exist B.S B.T k hT hk W R a z hz

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
