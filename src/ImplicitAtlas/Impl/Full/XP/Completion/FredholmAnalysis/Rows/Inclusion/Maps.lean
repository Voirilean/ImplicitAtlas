import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Spaces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.DiscOp
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Basic

/-!
# The ordinary operator and the two vertical maps
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (chartNorm_add_le chartNorm_smul)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm (weakImageBound)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (period_le_strip)
open scoped ENNReal Topology Matrix

/-! ### Lifting maps of representatives -/

/-- A bounded linear map of representatives between realizations descends to the realizations and
is exact on representatives. -/
theorem exists_clm_of_rep {S T : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup T]
    [Module ℝ T] {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {relX : X → S → Prop} {relY : Y → T → Prop} {cX : Set S} {cY : Set T}
    {nX : S → ℝ} {nY : T → ℝ} (hX : IsClassRealization X relX cX nX)
    (hY : IsClassRealization Y relY cY nY) (L : S → T) (hLadd : ∀ s t, L (s + t) = L s + L t)
    (hLsmul : ∀ (c : ℝ) s, L (c • s) = c • L s) (hL : ∀ s ∈ cX, L s ∈ cY) (C : ℝ)
    (hb : ∀ s ∈ cX, nY (L s) ≤ C * nX s) :
    ∃ f : X →L[ℝ] Y, ∀ x s, relX x s → relY (f x) (L s) := by
  choose t ht using hX.exists_rep
  choose g hg using fun x => hY.surj (L (t x)) (hL _ (hX.rep_mem x _ (ht x)))
  have key : ∀ x s, relX x s → relY (g x) (L s) := by
    intro x s hs
    have h0 : relX 0 (s + (-1 : ℝ) • t x) := by
      have h := hX.rel_add _ _ _ _ hs (hX.rel_smul (-1) _ _ (ht x))
      rwa [neg_one_smul ℝ x, add_neg_cancel] at h
    have hn : nX (s + (-1 : ℝ) • t x) = 0 := by
      rw [← hX.norm_rep _ _ h0, norm_zero]
    have hmem := hX.rep_mem _ _ h0
    obtain ⟨y, hy⟩ := hY.surj _ (hL _ hmem)
    have hy0 : y = 0 := by
      refine norm_le_zero_iff.1 ?_
      rw [hY.norm_rep _ _ hy]
      simpa only [hn, mul_zero] using hb _ hmem
    rw [hy0] at hy
    have h := hY.rel_add _ _ _ _ (hg x) hy
    rw [add_zero, ← hLadd] at h
    have e : t x + (s + (-1 : ℝ) • t x) = s := by
      rw [neg_one_smul]
      abel
    rwa [e] at h
  have gadd : ∀ x x', g (x + x') = g x + g x' := by
    intro x x'
    have h := key (x + x') _ (hX.rel_add _ _ _ _ (ht x) (ht x'))
    rw [hLadd] at h
    exact hY.unique _ _ _ h (hY.rel_add _ _ _ _ (hg x) (hg x'))
  have gsmul : ∀ (c : ℝ) x, g (c • x) = c • g x := by
    intro c x
    have h := key (c • x) _ (hX.rel_smul c _ _ (ht x))
    rw [hLsmul] at h
    exact hY.unique _ _ _ h (hY.rel_smul c _ _ (hg x))
  let M : X →ₗ[ℝ] Y :=
    { toFun := g
      map_add' := gadd
      map_smul' := gsmul }
  refine ⟨M.mkContinuous C fun x => ?_, fun x s hs => key x s hs⟩
  show ‖g x‖ ≤ C * ‖x‖
  rw [hY.norm_rep _ _ (hg x), hX.norm_rep _ _ (ht x)]
  exact hb _ (hX.rep_mem _ _ (ht x))

/-! ### Null lemmas -/

theorem end_ae_zero {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) (h0 : endSobolevNorm (dir.region N) k f = 0) :
    ∀ᵐ y ∂volume.restrict (stripOf dir N), f y = 0 := by
  have h1 := eLpNorm_le_endNorm hk hf
  rw [h0, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h1
  obtain ⟨hp, F, hF⟩ := hf
  have h00 := zero_mem_multiIndices k
  have h00' : f =ᵐ[volume.restrict (stripOf dir N)] F (0, 0) := (hF _ h00).1
  have hm : AEStronglyMeasurable f (volume.restrict (dir.region N).period) :=
    (endJet_memLp hk hF h00).aestronglyMeasurable.congr
      (h00'.filter_mono (ae_mono (period_le_strip dir N))).symm
  rw [eLpNorm_eq_zero_iff hm two_ne_zero] at h1
  filter_upwards [ae_strip_of_period h1, ae_eq_redPeriod hp] with y h2 h3
  rw [← h3]
  exact h2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem endVec_ae_zero {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → ι → ℝ} (hf : IsEndSobolevVec (dir.region N) k f)
    (h0 : endSobolevNormVec (dir.region N) k f = 0) :
    ∀ᵐ y ∂volume.restrict (stripOf dir N), f y = 0 := by
  have h : ∀ i, ∀ᵐ y ∂volume.restrict (stripOf dir N), f y i = 0 := fun i =>
    end_ae_zero hk (hf i) ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ => endNorm_nonneg _ _ _).1 h0 i (Finset.mem_univ i))
  filter_upwards [ae_all_iff.2 h] with y hy
  exact funext hy

theorem sobVec_ae_zero {k : ℕ} {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec bubbleDisc k 2 f)
    (h0 : chartSobolevNormVec bubbleDisc k 2 f = 0) :
    f =ᵐ[volume.restrict bubbleDisc] 0 := by
  have h : ∀ i, ∀ᵐ y ∂volume.restrict bubbleDisc, f y i = 0 := by
    intro i
    have hn : chartSobolevNorm bubbleDisc k 2 (fun x => f x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).1 h0 i
        (Finset.mem_univ i)
    have h1 := eLpNorm_le_sobolevNorm isOpen_bubbleDisc (hf i)
    rw [hn, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff (sobolev_aesm (hf i)) two_ne_zero] at h1
    exact h1
  filter_upwards [ae_all_iff.2 h] with y hy
  exact funext hy

theorem sobVec_norm_eq_zero {k : ℕ} {f : PlaneCoord → ι → ℝ}
    (h : f =ᵐ[volume.restrict bubbleDisc] 0) : chartSobolevNormVec bubbleDisc k 2 f = 0 := by
  rw [← sobolevNormVec_zero (ι := ι) (k := k) isOpen_bubbleDisc]
  refine Finset.sum_congr rfl fun i _ => chartSobolevNorm_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-! ### Linear combinations -/

theorem sobolev_lincomb {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {κ : Type*} (s : Finset κ)
    (a : κ → ℝ) (f : κ → PlaneCoord → ℝ) (hf : ∀ c ∈ s, IsChartSobolev U k 2 (f c)) :
    IsChartSobolev U k 2 (fun x => ∑ c ∈ s, a c * f c x) ∧
      chartSobolevNorm U k 2 (fun x => ∑ c ∈ s, a c * f c x) ≤
        ∑ c ∈ s, |a c| * chartSobolevNorm U k 2 (f c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨sobolev_zero,
      (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_zero U hU k 2
        exponentTwo).le⟩
  | insert hc ih =>
    obtain ⟨h1, h2⟩ := ih fun c hcs => hf c (Finset.mem_insert_of_mem hcs)
    have h0 := hf _ (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hc]
    refine ⟨sobolev_add hU (sobolev_smul _ h0) h1, ?_⟩
    refine (chartNorm_add_le U hU k 2 exponentTwo _ _ (sobolev_smul _ h0) h1).trans
      (add_le_add (le_of_eq ?_) h2)
    exact chartNorm_smul U hU k 2 exponentTwo _ _ h0

/-! ### Linearity of the vertical maps on representatives -/

variable (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)

/-- The free constant of the included representative. -/
def srcConst (m : Option ℝ) (f : PlaneCoord → ι → ℝ) : ι → ℝ :=
  match m with
  | none => f 0
  | some _ => 0

/-- The remainder of the included representative. -/
def srcRem (m : Option ℝ) (δ : ℝ) (dir : EndDirection) (N : ℝ) (f : PlaneCoord → ι → ℝ)
    (y : PlaneCoord) : ι → ℝ :=
  match m with
  | none => Real.exp (δ * (dir.region N).distance y) • (f (bubbleParam dir N y) - f 0)
  | some _ => f y

theorem incSrcRep_eq (u : OrdinaryTuple D) :
    incSrcRep D δb δm u = (u.1,
      fun e => srcConst (ordinaryEndModel D δb δm e) (u.2 e),
      fun e => srcRem (ordinaryEndModel D δb δm e) δb (D.endData e).direction (D.endData e).start
        (u.2 e)) := by
  refine Prod.ext rfl (Prod.ext (funext fun e => ?_) (funext fun e => funext fun y => ?_))
  · show (incSrcRep D δb δm u).2.1 e = _
    unfold incSrcRep srcConst
    cases ordinaryEndModel D δb δm e <;> rfl
  · show (incSrcRep D δb δm u).2.2 e y = _
    have h : ordinarySrcExpr D δb δm u e y = srcExprOf (ordinaryEndModel D δb δm e)
        (D.endData e).direction (D.endData e).start (u.2 e) y := by
      unfold ordinarySrcExpr srcExprOf
      cases ordinaryEndModel D δb δm e <;> rfl
    unfold incSrcRep srcRem
    simp only [h]
    cases ordinaryEndModel D δb δm e <;> rfl

theorem incSrcRep_add (u v : OrdinaryTuple D) :
    incSrcRep D δb δm (u + v) = incSrcRep D δb δm u + incSrcRep D δb δm v := by
  rw [incSrcRep_eq, incSrcRep_eq, incSrcRep_eq]
  refine Prod.ext rfl (Prod.ext (funext fun e => ?_) (funext fun e => funext fun y => ?_))
  · show srcConst (ordinaryEndModel D δb δm e) (u.2 e + v.2 e) =
      srcConst (ordinaryEndModel D δb δm e) (u.2 e) +
        srcConst (ordinaryEndModel D δb δm e) (v.2 e)
    unfold srcConst
    cases ordinaryEndModel D δb δm e
    · rfl
    · exact (add_zero _).symm
  · show srcRem (ordinaryEndModel D δb δm e) δb _ _ (u.2 e + v.2 e) y =
      srcRem (ordinaryEndModel D δb δm e) δb _ _ (u.2 e) y +
        srcRem (ordinaryEndModel D δb δm e) δb _ _ (v.2 e) y
    unfold srcRem
    cases ordinaryEndModel D δb δm e
    · simp only [Pi.add_apply]
      rw [← smul_add]
      congr 1
      abel
    · rfl

theorem incSrcRep_smul (c : ℝ) (u : OrdinaryTuple D) :
    incSrcRep D δb δm (c • u) = c • incSrcRep D δb δm u := by
  rw [incSrcRep_eq, incSrcRep_eq]
  refine Prod.ext rfl (Prod.ext (funext fun e => ?_) (funext fun e => funext fun y => ?_))
  · show srcConst (ordinaryEndModel D δb δm e) (c • u.2 e) =
      c • srcConst (ordinaryEndModel D δb δm e) (u.2 e)
    unfold srcConst
    cases ordinaryEndModel D δb δm e
    · rfl
    · exact (smul_zero _).symm
  · show srcRem (ordinaryEndModel D δb δm e) δb _ _ (c • u.2 e) y =
      c • srcRem (ordinaryEndModel D δb δm e) δb _ _ (u.2 e) y
    unfold srcRem
    cases ordinaryEndModel D δb δm e
    · simp only [Pi.smul_apply]
      rw [← smul_sub, smul_comm]
    · rfl

theorem incTgtRep_add (u v : OrdinaryTuple D) :
    incTgtRep D (u + v) = incTgtRep D u + incTgtRep D v := by
  refine Prod.ext rfl (funext fun e => funext fun y => ?_)
  show (incTgtRep D (u + v)).2 e y = (incTgtRep D u).2 e y + (incTgtRep D v).2 e y
  rw [incTgtRep_snd, incTgtRep_snd, incTgtRep_snd]
  exact tgtExprOf_add _ _ _ _

theorem incTgtRep_smul (c : ℝ) (u : OrdinaryTuple D) :
    incTgtRep D (c • u) = c • incTgtRep D u := by
  refine Prod.ext rfl (funext fun e => funext fun y => ?_)
  show (incTgtRep D (c • u)).2 e y = c • (incTgtRep D u).2 e y
  rw [incTgtRep_snd, incTgtRep_snd]
  exact tgtExprOf_smul _ _ _ _

variable {D k δb δm}

theorem endWeight_of_model (e : D.E) :
    (∀ J A, (D.endData e).spectral = .bubble J A → D.endWeight δb δm e = δb) ∧
    (∀ mo, (D.endData e).spectral = .main mo → D.endWeight δb δm e = δm) := by
  constructor
  · intro J A h
    unfold CylindricalEllipticData.endWeight
    rw [h]
    rfl
  · intro mo h
    unfold CylindricalEllipticData.endWeight
    rw [h]
    rfl

theorem model_bubble (e : D.E) {J : Matrix ι ι ℝ} {A} (h : (D.endData e).spectral = .bubble J A) :
    ordinaryEndModel D δb δm e = none := by
  unfold ordinaryEndModel comparisonWeights
  rw [h]

theorem model_main (e : D.E) {mo} (h : (D.endData e).spectral = .main mo) :
    ordinaryEndModel D δb δm e = some δm := by
  unfold ordinaryEndModel comparisonWeights
  rw [h]

/-! ### Boundedness of the vertical maps -/

theorem incSrc_bound (hD : D.Admissible k δb δm) (hpb : PullbackNormBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ ordinarySrcSections D k δb δm,
      incSrcRep D δb δm u ∈ srcSections D k δb δm ∧
      srcNorm D k (incSrcRep D δb δm u) ≤ C * ordinarySrcNorm D k δb δm u := by
  have hδ : δb ∈ Ioo (0 : ℝ) 1 := hD.weights.1
  obtain ⟨C, hC, h⟩ := hpb.2 k hD.order δb hδ.1 hδ.2
  refine ⟨max 1 C, le_trans zero_le_one (le_max_left _ _), fun u hu => ?_⟩
  rw [ordSrcSections_iff] at hu
  have hend : ∀ e : D.E,
      IsEndSobolevVec (D.endData e).region k (srcRem (ordinaryEndModel D δb δm e) δb
        (D.endData e).direction (D.endData e).start (u.2 e)) ∧
      (∑ i, |srcConst (ordinaryEndModel D δb δm e) (u.2 e) i|) +
          endSobolevNormVec (D.endData e).region k (srcRem (ordinaryEndModel D δb δm e) δb
            (D.endData e).direction (D.endData e).start (u.2 e)) ≤
        max 1 C * nrmS (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start k
          (u.2 e) := by
    intro e
    have hp := hu.2.1 e
    revert hp
    cases ordinaryEndModel D δb δm e with
    | none =>
      intro hp
      have hcomp : ∀ i, ContinuousOn (fun x => u.2 e x i) bubbleDisc := fun i =>
        (continuous_apply i).comp_continuousOn hp.2
      have hi := fun i => (h (D.endData e).direction (D.endData e).start).1 (fun x => u.2 e x i)
        (hcomp i) (hp.1 i)
      refine ⟨fun i => (hi i).1, ?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 C)
        (sobolevNormVec_nonneg _ _ _))
      show (∑ i, |u.2 e 0 i|) + ∑ i, endSobolevNorm (D.endData e).region k
          (discRemainder (D.endData e).direction (D.endData e).start δb (fun x => u.2 e x i)) ≤
        C * ∑ i, chartSobolevNorm bubbleDisc k 2 (fun x => u.2 e x i)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hi i).2.1
    | some δ =>
      intro hp
      refine ⟨hp, ?_⟩
      have h0 : (∑ i, |srcConst (some δ) (u.2 e) i|) = 0 :=
        Finset.sum_eq_zero fun i _ => abs_zero
      rw [h0, zero_add]
      exact le_mul_of_one_le_left (endNormVec_nonneg _ _ _) (le_max_left 1 C)
  constructor
  · refine ⟨hu.1, fun e he => ?_, fun e => ?_, fun e => ?_⟩
    · rw [incSrcRep_eq]
      show srcConst (ordinaryEndModel D δb δm e) (u.2 e) = 0
      revert he
      cases hs : (D.endData e).spectral with
      | bubble J A => exact fun he => he.elim
      | main mo =>
        intro _
        rw [model_main e hs]
        rfl
    · rw [incSrcRep_eq]
      exact (hend e).1
    · filter_upwards [hu.2.2 e] with y hy
      rw [srcEndExpr_incSrcRep]
      have h' : ordinarySrcExpr D δb δm u e y = srcExprOf (ordinaryEndModel D δb δm e)
          (D.endData e).direction (D.endData e).start (u.2 e) y := by
        unfold ordinarySrcExpr srcExprOf
        cases ordinaryEndModel D δb δm e <;> rfl
      rw [h']
      exact hy
  · rw [ordSrcNorm_eq, incSrcRep_eq]
    show D.puncturedSobolevNorm k 2 u.1 + ∑ e,
        ((∑ i, |srcConst (ordinaryEndModel D δb δm e) (u.2 e) i|) +
          endSobolevNormVec (D.endData e).region k (srcRem (ordinaryEndModel D δb δm e) δb
            (D.endData e).direction (D.endData e).start (u.2 e))) ≤ _
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (le_mul_of_one_le_left (core_norm_nonneg _ _) (le_max_left 1 C))
      (Finset.sum_le_sum fun e _ => (hend e).2)

theorem incTgt_bound (hD : D.Admissible k δb δm) (hpb : PullbackNormBound) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ ordinaryTgtSections D k δb δm,
      incTgtRep D η ∈ tgtSections D k δb δm ∧
      tgtNorm D k δb δm (incTgtRep D η) ≤ C * ordinaryTgtNorm D k δb δm η := by
  have hδ : δb ∈ Ioo (0 : ℝ) 1 := hD.weights.1
  obtain ⟨C, hC, h⟩ := hpb.2 k hD.order δb hδ.1 hδ.2
  have hend : ∀ e : D.E, ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ f : PlaneCoord → ι → ℝ,
      PreT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1) f →
      IsEndSobolevVec (D.endData e).region (k - 1) (fun y =>
          Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) •
          tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start f y) ∧
      endSobolevNormVec (D.endData e).region (k - 1) (fun y =>
          Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) •
          tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start f y) ≤
        Ce * nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start (k - 1)
          f := by
    intro e
    cases hs : (D.endData e).spectral with
    | main mo =>
      refine ⟨1, zero_le_one, fun f hf => ?_⟩
      rw [model_main e hs] at hf ⊢
      rw [(endWeight_of_model e).2 mo hs, one_mul]
      exact ⟨hf, le_rfl⟩
    | bubble J A =>
      refine ⟨∑ i, C * (1 + ∑ c, |J i c|), Finset.sum_nonneg fun i _ => mul_nonneg hC.le
        (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)), fun f hf => ?_⟩
      rw [model_bubble e hs] at hf ⊢
      rw [(endWeight_of_model e).1 J A hs]
      set N := chartSobolevNormVec bubbleDisc (k - 1) 2 f with hN
      have hfN : ∀ c, chartSobolevNorm bubbleDisc (k - 1) 2 (fun x => f x c) ≤ N := fun c =>
        sobolevNorm_le_vec f c
      have hcomp : ∀ i, IsEndSobolev (D.endData e).region (k - 1) (fun y =>
            Real.exp (δb * (D.endData e).region.distance y) *
              bubbleTargetPull (D.endData e).direction (D.endData e).start J f y i) ∧
          endSobolevNorm (D.endData e).region (k - 1) (fun y =>
            Real.exp (δb * (D.endData e).region.distance y) *
              bubbleTargetPull (D.endData e).direction (D.endData e).start J f y i) ≤
            C * (1 + ∑ c, |J i c|) * N := by
        intro i
        obtain ⟨hJs, hJn⟩ := sobolev_lincomb isOpen_bubbleDisc (k := k - 1) Finset.univ
          (fun c => -J i c) (fun c x => f x c) fun c _ => hf c
        set ω : Fin 2 → PlaneCoord → ℝ := fun d x =>
          if d = 0 then f x i else ∑ c, -J i c * f x c with hω
        have hω0 : ω 0 = fun x => f x i := by
          funext x
          simp [hω]
        have hω1 : ω 1 = fun x => ∑ c, -J i c * f x c := by
          funext x
          simp [hω]
        have hωs : ∀ d, IsChartSobolev bubbleDisc (k - 1) 2 (ω d) := by
          intro d
          fin_cases d
          · show IsChartSobolev bubbleDisc (k - 1) 2 (ω 0)
            rw [hω0]
            exact hf i
          · show IsChartSobolev bubbleDisc (k - 1) 2 (ω 1)
            rw [hω1]
            exact hJs
        have h2 := (h (D.endData e).direction (D.endData e).start).2 ω hωs
        have eg : (fun y => Real.exp (δb * (D.endData e).region.distance y) *
              bubbleTargetPull (D.endData e).direction (D.endData e).start J f y i) =
            fun y => Real.exp (δb * ((D.endData e).direction.region
              (D.endData e).start).distance y) *
              discFormPull (D.endData e).direction (D.endData e).start ω 1 y := by
          funext y
          congr 1
          have e0 : ω 0 (bubbleParam (D.endData e).direction (D.endData e).start y) =
              f (bubbleParam (D.endData e).direction (D.endData e).start y) i := by
            rw [hω0]
          have e1 : ω 1 (bubbleParam (D.endData e).direction (D.endData e).start y) =
              -(J *ᵥ f (bubbleParam (D.endData e).direction (D.endData e).start y)) i := by
            rw [hω1]
            show (∑ c, -J i c * f _ c) = -∑ c, J i c * f _ c
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun c _ => neg_mul _ _
          unfold bubbleTargetPull discFormPull
          rw [Fin.sum_univ_two, e0, e1]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [eg]
        refine ⟨h2.1 1, ?_⟩
        have h3 : endSobolevNorm ((D.endData e).direction.region (D.endData e).start) (k - 1)
              (fun y => Real.exp (δb * ((D.endData e).direction.region
                (D.endData e).start).distance y) *
                discFormPull (D.endData e).direction (D.endData e).start ω 1 y) ≤
            C * ∑ d, chartSobolevNorm bubbleDisc (k - 1) 2 (ω d) :=
          le_trans (Finset.single_le_sum (f := fun j => endSobolevNorm
            ((D.endData e).direction.region (D.endData e).start) (k - 1) (fun y =>
              Real.exp (δb * ((D.endData e).direction.region (D.endData e).start).distance y) *
                discFormPull (D.endData e).direction (D.endData e).start ω j y))
            (fun _ _ => endNorm_nonneg _ _ _) (Finset.mem_univ (1 : Fin 2))) h2.2
        refine h3.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        rw [Fin.sum_univ_two, hω0, hω1, add_mul, one_mul, Finset.sum_mul]
        refine add_le_add (hfN i) (hJn.trans (Finset.sum_le_sum fun c _ => ?_))
        rw [abs_neg]
        exact mul_le_mul_of_nonneg_left (hfN c) (abs_nonneg _)
      refine ⟨fun i => (hcomp i).1, ?_⟩
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => (hcomp i).2
  choose Ce hCe0 hCe using hend
  refine ⟨1 + ∑ e, Ce e, add_nonneg zero_le_one (Finset.sum_nonneg fun e _ => hCe0 e),
    fun η hη => ?_⟩
  rw [ordTgtSections_iff] at hη
  have hw : ∀ e, tgtWeighted D δb δm (incTgtRep D η) e = fun y =>
      Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) •
        tgtExprOf (D.endData e).spectral (D.endData e).direction (D.endData e).start (η.2 e) y := by
    intro e
    funext y
    rw [tgtWeighted, incTgtRep_snd]
  constructor
  · refine ⟨hη.1, fun e => ?_, fun e => ?_⟩
    · rw [hw]
      exact (hCe e _ (hη.2.1 e)).1
    · filter_upwards [hη.2.2 e] with y hy
      rw [incTgtRep_snd]
      exact hy
  · set N := ordinaryTgtNorm D k δb δm η with hN
    have hN0 : ∀ e, nrmT (ordinaryEndModel D δb δm e) (D.endData e).direction (D.endData e).start
        (k - 1) (η.2 e) ≤ N := by
      intro e
      rw [hN, ordTgtNorm_eq]
      refine le_trans ?_ (le_add_of_nonneg_left (core_norm_nonneg _ _))
      exact Finset.single_le_sum (f := fun e => nrmT (ordinaryEndModel D δb δm e)
        (D.endData e).direction (D.endData e).start (k - 1) (η.2 e))
        (fun _ _ => nrmT_nonneg _) (Finset.mem_univ e)
    have hcore : D.puncturedSobolevNorm (k - 1) 2 η.1 ≤ N := by
      rw [hN, ordTgtNorm_eq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => nrmT_nonneg _)
    unfold tgtNorm
    simp only [hw]
    rw [add_mul, one_mul, Finset.sum_mul]
    exact add_le_add hcore (Finset.sum_le_sum fun e _ =>
      ((hCe e _ (hη.2.1 e)).2).trans (mul_le_mul_of_nonneg_left (hN0 e) (hCe0 e)))

/-! ### Norm zero is reflected -/

theorem src_null (hD : D.Admissible k δb δm) (hpb : PullbackNormBound) {u : OrdinaryTuple D}
    (hu : u ∈ ordinarySrcSections D k δb δm) (h : srcNorm D k (incSrcRep D δb δm u) = 0) :
    ordinarySrcNorm D k δb δm u = 0 := by
  have hk := order_one_le hD
  obtain ⟨C, -, hinc⟩ := incSrc_bound hD hpb
  have hrem := (hinc u hu).1.2.2.1
  rw [ordSrcSections_iff] at hu
  rw [incSrcRep_eq] at h hrem
  unfold srcNorm at h
  have hnn : ∀ e : D.E, 0 ≤ (∑ i, |srcConst (ordinaryEndModel D δb δm e) (u.2 e) i|) +
      endSobolevNormVec (D.endData e).region k (srcRem (ordinaryEndModel D δb δm e) δb
        (D.endData e).direction (D.endData e).start (u.2 e)) := fun e =>
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (endNormVec_nonneg _ _ _)
  obtain ⟨hcore, hsum⟩ := (add_eq_zero_iff_of_nonneg (core_norm_nonneg _ _)
    (Finset.sum_nonneg fun e _ => hnn e)).1 h
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hnn e).1 hsum
  rw [ordSrcNorm_eq]
  have hcore' : D.puncturedSobolevNorm k 2 u.1 = 0 := hcore
  rw [hcore', zero_add]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h0 := he e (Finset.mem_univ e)
  have hp := hu.2.1 e
  have hrs : IsEndSobolevVec (D.endData e).region k (srcRem (ordinaryEndModel D δb δm e) δb
      (D.endData e).direction (D.endData e).start (u.2 e)) := hrem e
  revert h0 hp hrs
  cases ordinaryEndModel D δb δm e with
  | none =>
    intro h0 hp hrs
    obtain ⟨hc, hr⟩ := (add_eq_zero_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (endNormVec_nonneg _ _ _)).1 h0
    have hc0 : u.2 e 0 = 0 := funext fun i => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hc i (Finset.mem_univ i))
    show chartSobolevNormVec bubbleDisc k 2 (u.2 e) = 0
    refine sobVec_norm_eq_zero (ae_push (D.endData e).direction (D.endData e).start ?_)
    have h1 := endVec_ae_zero hk hrs hr
    filter_upwards [h1] with y hy
    change Real.exp _ • (u.2 e (bubbleParam (D.endData e).direction (D.endData e).start y) -
      u.2 e 0) = 0 at hy
    rw [hc0, sub_zero, smul_eq_zero] at hy
    exact hy.resolve_left (Real.exp_pos _).ne'
  | some δ =>
    intro h0 _ _
    exact ((add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (endNormVec_nonneg _ _ _)).1 h0).2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
