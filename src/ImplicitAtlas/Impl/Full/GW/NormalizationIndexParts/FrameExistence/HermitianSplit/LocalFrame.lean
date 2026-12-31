import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.OrthogonalProj

/-!
# Smooth local frames and Gram-inverse coordinates for a Hermitian projection

Given a smooth `g`-symmetric projection `P` of constant real rank `r`, constructs around any chart
point `y₀` a smooth local frame `e : Fin r → PlaneCoord → (ι → ℝ)` inside `range P` whose Gram
matrix `G(y)` is invertible on `closedBall y₀ (2 * δ) ⊆ (chart a).target`, together with smooth
coordinate extraction via `G(y).det⁻¹ • G(y).adjugate`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex.FrameParts

lemma contDiffOn_mulVec {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {s : Set E} {M : E → Matrix ι ι ℝ} {v : E → ι → ℝ}
    (hM : ContDiffOn ℝ ∞ (fun y => fun i j => M y i j) s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun y => (M y).mulVec (v y)) s := by
  rw [contDiffOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine ContDiffOn.sum fun j _ => ?_
  exact ((contDiffOn_pi.1 ((contDiffOn_pi.1 hM) i)) j).mul ((contDiffOn_pi.1 hv) j)

lemma contDiffOn_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    {s : Set E} {M : E → Matrix (Fin r) (Fin r) ℝ}
    (hM : ContDiffOn ℝ ∞ (fun y => fun i j => M y i j) s) :
    ContDiffOn ℝ ∞ (fun y => (M y).det) s := by
  have hrewrite : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin r, M y (σ i) i := by
    ext y
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hrewrite]
  refine ContDiffOn.sum fun σ _ => ?_
  have hprod : ∀ t : Finset (Fin r), ContDiffOn ℝ ∞ (fun y => ∏ i ∈ t, M y (σ i) i) s := by
    intro t
    refine Finset.induction_on t (by simpa using (contDiffOn_const (c := (1 : ℝ)))) ?_
    intro a t hat ih
    simp only [Finset.prod_insert hat]
    exact ((contDiffOn_pi.1 ((contDiffOn_pi.1 hM) (σ a))) a).mul ih
  exact contDiffOn_const.mul (hprod Finset.univ)

lemma contDiffOn_matrix_adjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    {s : Set E} {M : E → Matrix (Fin r) (Fin r) ℝ}
    (hM : ContDiffOn ℝ ∞ (fun y => fun i j => M y i j) s) :
    ContDiffOn ℝ ∞ (fun y => fun i j => (M y).adjugate i j) s := by
  rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
  have hrow : ContDiffOn ℝ ∞ (fun y => fun k l => ((M y).updateRow j (Pi.single i (1 : ℝ))) k l) s := by
    rw [contDiffOn_pi]; intro k; rw [contDiffOn_pi]; intro l
    by_cases hkj : k = j
    · subst hkj
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hkj]
      exact (contDiffOn_pi.1 ((contDiffOn_pi.1 hM) k)) l
  simpa [Matrix.adjugate_apply] using contDiffOn_matrix_det hrow

/-- Local smooth frame for `range P` on `closedBall center (2 * radius) ⊆ (chart a).target`. -/
structure LocalFrame {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    (P : SmoothHermitianProj Γ B g r) (a : A) where
  center : PlaneCoord
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset : Metric.closedBall center (2 * radius) ⊆ (B.S.chart a).target
  frame : Fin r → PlaneCoord → ι → ℝ
  frame_smooth : ∀ j, ContDiffOn ℝ ∞ (frame j) (B.S.chart a).target
  frame_in_range : ∀ j, ∀ y ∈ (B.S.chart a).target,
    (P.proj a ((B.S.chart a).symm y)).mulVec (frame j y) = frame j y
  gram_det_ne : ∀ y ∈ Metric.closedBall center (2 * radius),
    (Matrix.of fun i j => g.inner a ((B.S.chart a).symm y) (frame i y) (frame j y)).det ≠ 0

namespace LocalFrame

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
variable {P : SmoothHermitianProj Γ B g r} {a : A} (F : LocalFrame P a)

def gram (y : PlaneCoord) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => g.inner a ((B.S.chart a).symm y) (F.frame i y) (F.frame j y)

def invGram (y : PlaneCoord) : Matrix (Fin r) (Fin r) ℝ :=
  (F.gram y).det⁻¹ • (F.gram y).adjugate

lemma invGram_mul_gram {y : PlaneCoord} (hy : y ∈ Metric.closedBall F.center (2 * F.radius)) :
    F.invGram y * F.gram y = 1 := by
  unfold invGram
  have hdet : (F.gram y).det ≠ 0 := F.gram_det_ne y hy
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

lemma gram_smooth : ContDiffOn ℝ ∞ (fun y => fun i j => F.gram y i j) (B.S.chart a).target := by
  rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
  have hgv := contDiffOn_mulVec (g.smooth a) (F.frame_smooth j)
  simp only [gram, Matrix.of_apply, HermitianMetric.inner, dotProduct]
  refine ContDiffOn.sum fun k _ => ?_
  exact ((contDiffOn_pi.1 (F.frame_smooth i)) k).mul ((contDiffOn_pi.1 hgv) k)

lemma invGram_smooth :
    ContDiffOn ℝ ∞ (fun y => fun i j => F.invGram y i j) (Metric.ball F.center (2 * F.radius)) := by
  have hsub : Metric.ball F.center (2 * F.radius) ⊆ (B.S.chart a).target :=
    Metric.ball_subset_closedBall.trans F.ball_subset
  have hG : ContDiffOn ℝ ∞ (fun y => fun i j => F.gram y i j) (Metric.ball F.center (2 * F.radius)) :=
    F.gram_smooth.mono hsub
  have hdet : ContDiffOn ℝ ∞ (fun y => (F.gram y).det) (Metric.ball F.center (2 * F.radius)) :=
    contDiffOn_matrix_det hG
  have hdet_inv : ContDiffOn ℝ ∞ (fun y => (F.gram y).det⁻¹) (Metric.ball F.center (2 * F.radius)) :=
    hdet.inv fun y hy => F.gram_det_ne y (Metric.ball_subset_closedBall hy)
  have hadj := contDiffOn_matrix_adjugate hG
  exact hdet_inv.smul hadj

lemma linearIndependent_frame {y : PlaneCoord} (hy : y ∈ Metric.closedBall F.center (2 * F.radius)) :
    LinearIndependent ℝ (fun j : Fin r => F.frame j y) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hGc : (F.gram y).mulVec c = 0 := by
    ext i
    simp only [gram, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hsum : ∑ j : Fin r, g.inner a ((B.S.chart a).symm y) (F.frame i y) (F.frame j y) * c j =
        g.inner a ((B.S.chart a).symm y) (F.frame i y) (∑ j : Fin r, c j • F.frame j y) := by
      simp only [HermitianMetric.inner, mulVec_finset_sum, Matrix.mulVec_smul, dotProduct_finset_sum,
        dotProduct_smul, smul_eq_mul, mul_comm]
    rw [hsum, hc]
    simp [HermitianMetric.inner]
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin r) (Fin r) ℝ).mulVec c := (Matrix.one_mulVec c).symm
      _ = (F.invGram y * F.gram y).mulVec c := by rw [F.invGram_mul_gram hy]
      _ = (F.invGram y).mulVec ((F.gram y).mulVec c) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hGc, Matrix.mulVec_zero]
  intro j
  exact congr_fun hc0 j

/-- Coordinate extraction of a vector in `range P` with respect to the local frame `F`. -/
def coordsOf (s : SmoothSection Γ B) (y : PlaneCoord) : Fin r → ℝ :=
  (F.invGram y).mulVec fun j =>
    g.inner a ((B.S.chart a).symm y) (F.frame j y) (s.val a ((B.S.chart a).symm y))

lemma coordsOf_smooth (s : SmoothSection Γ B) :
    ContDiffOn ℝ ∞ (F.coordsOf s) (Metric.ball F.center (2 * F.radius)) := by
  have hsub : Metric.ball F.center (2 * F.radius) ⊆ (B.S.chart a).target :=
    Metric.ball_subset_closedBall.trans F.ball_subset
  have hgs : ContDiffOn ℝ ∞ (fun y => (g.mat a ((B.S.chart a).symm y)).mulVec
      (s.val a ((B.S.chart a).symm y))) (Metric.ball F.center (2 * F.radius)) :=
    contDiffOn_mulVec ((g.smooth a).mono hsub) ((s.smooth a).mono hsub)
  have hrhs : ContDiffOn ℝ ∞ (fun y => fun j : Fin r =>
      g.inner a ((B.S.chart a).symm y) (F.frame j y) (s.val a ((B.S.chart a).symm y)))
      (Metric.ball F.center (2 * F.radius)) := by
    rw [contDiffOn_pi]; intro j
    simp only [HermitianMetric.inner, dotProduct]
    refine ContDiffOn.sum fun k _ => ?_
    exact ((contDiffOn_pi.1 ((F.frame_smooth j).mono hsub)) k).mul ((contDiffOn_pi.1 hgs) k)
  exact contDiffOn_mulVec F.invGram_smooth hrhs

lemma section_eq_sum_coords (s : SmoothSection Γ B)
    (hsP : ∀ z, z ∈ (B.S.chart a).source → (P.proj a z).mulVec (s.val a z) = s.val a z)
    {y : PlaneCoord} (hy : y ∈ Metric.closedBall F.center (2 * F.radius)) :
    s.val a ((B.S.chart a).symm y) = ∑ j : Fin r, F.coordsOf s y j • F.frame j y := by
  have hy_tgt : y ∈ (B.S.chart a).target := F.ball_subset hy
  have hz_src : (B.S.chart a).symm y ∈ (B.S.chart a).source := (B.S.chart a).map_target hy_tgt
  let W := LinearMap.range (P.proj a ((B.S.chart a).symm y)).mulVecLin
  have hmem_f : ∀ j : Fin r, F.frame j y ∈ W := fun j =>
    ⟨F.frame j y, F.frame_in_range j y hy_tgt⟩
  let fW : Fin r → W := fun j => ⟨F.frame j y, hmem_f j⟩
  have hli : LinearIndependent ℝ fW :=
    LinearIndependent.of_comp W.subtype (F.linearIndependent_frame hy)
  let Φ : (Fin r → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c => ∑ j : Fin r, c j • fW j
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by simp [Finset.smul_sum, mul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact funext (Fintype.linearIndependent_iff.1 hli c hc)
  have hdim_eq : Module.finrank ℝ (Fin r → ℝ) = Module.finrank ℝ W := by
    rw [Module.finrank_fin_fun, P.rank_eq a _ hz_src]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).1 hΦ_inj
  have hsW : s.val a ((B.S.chart a).symm y) ∈ W := ⟨s.val a ((B.S.chart a).symm y), hsP _ hz_src⟩
  obtain ⟨c, hc⟩ := hΦ_surj ⟨s.val a ((B.S.chart a).symm y), hsW⟩
  have hs_eq : s.val a ((B.S.chart a).symm y) = ∑ j : Fin r, c j • F.frame j y := by
    have hval := congr_arg Subtype.val hc
    simpa [Φ, fW, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hval.symm
  have hc_eq : F.coordsOf s y = c := by
    unfold coordsOf
    have hrhs : (fun j : Fin r => g.inner a ((B.S.chart a).symm y) (F.frame j y)
        (s.val a ((B.S.chart a).symm y))) = (F.gram y).mulVec c := by
      ext i
      rw [hs_eq]
      calc g.inner a ((B.S.chart a).symm y) (F.frame i y) (∑ j : Fin r, c j • F.frame j y)
          = ∑ j : Fin r, c j * g.inner a ((B.S.chart a).symm y) (F.frame i y) (F.frame j y) := by
              simp only [HermitianMetric.inner, mulVec_finset_sum, Matrix.mulVec_smul,
                dotProduct_finset_sum, dotProduct_smul, smul_eq_mul]
        _ = ((F.gram y).mulVec c) i := by
              simp only [gram, Matrix.mulVec, dotProduct, Matrix.of_apply]
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hrhs, Matrix.mulVec_mulVec, F.invGram_mul_gram hy, Matrix.one_mulVec]
  rw [hc_eq, hs_eq]

end LocalFrame

lemma exists_localFrame {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {r : ℕ}
    (P : SmoothHermitianProj Γ B g r) (a : A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ (B.S.chart a).target) :
    ∃ F : LocalFrame P a, F.center = y₀ := by
  have hz₀ : (B.S.chart a).symm y₀ ∈ (B.S.chart a).source := (B.S.chart a).map_target hy₀
  let W := LinearMap.range (P.proj a ((B.S.chart a).symm y₀)).mulVecLin
  have hdim : Module.finrank ℝ W = r := P.rank_eq a _ hz₀
  let bW : Basis (Fin r) ℝ W := (Module.finBasis ℝ W).reindex (finCongr hdim)
  let v : Fin r → ι → ℝ := fun j => (bW j : ι → ℝ)
  let frame : Fin r → PlaneCoord → ι → ℝ :=
    fun j y => (P.proj a ((B.S.chart a).symm y)).mulVec (v j)
  have hframe_sm : ∀ j, ContDiffOn ℝ ∞ (frame j) (B.S.chart a).target := fun j =>
    contDiffOn_mulVec (P.smooth a) contDiffOn_const
  have hframe_in : ∀ j, ∀ y ∈ (B.S.chart a).target,
      (P.proj a ((B.S.chart a).symm y)).mulVec (frame j y) = frame j y := by
    intro j y hy
    simp only [frame, Matrix.mulVec_mulVec]
    rw [P.idem a _ ((B.S.chart a).map_target hy)]
  have hframe_y₀ : ∀ j, frame j y₀ = v j := by
    intro j
    obtain ⟨w, hw⟩ := (bW j).2
    show (P.proj a ((B.S.chart a).symm y₀)).mulVec (v j) = v j
    have hv : v j = (P.proj a ((B.S.chart a).symm y₀)).mulVec w := hw.symm
    rw [hv, Matrix.mulVec_mulVec, P.idem a _ hz₀]
  let G : PlaneCoord → Matrix (Fin r) (Fin r) ℝ :=
    fun y => Matrix.of fun i j => g.inner a ((B.S.chart a).symm y) (frame i y) (frame j y)
  have hG_sm : ContDiffOn ℝ ∞ (fun y => fun i j => G y i j) (B.S.chart a).target := by
    rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
    have hgv := contDiffOn_mulVec (g.smooth a) (hframe_sm j)
    simp only [G, Matrix.of_apply, HermitianMetric.inner, dotProduct]
    refine ContDiffOn.sum fun k _ => ?_
    exact ((contDiffOn_pi.1 (hframe_sm i)) k).mul ((contDiffOn_pi.1 hgv) k)
  have hdet_y₀ : (G y₀).det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have hsum_ne : ∑ j : Fin r, c j • v j ≠ 0 := by
      intro hzero
      have hW0 : ∑ j : Fin r, c j • bW j = 0 := by
        apply Subtype.ext
        simpa [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hzero
      have hli := Fintype.linearIndependent_iff.1 bW.linearIndependent c hW0
      exact hc_ne (funext hli)
    have hpos := g.inner_self_pos hz₀ hsum_ne
    have hzero_inner : g.inner a ((B.S.chart a).symm y₀) (∑ j : Fin r, c j • v j)
        (∑ j : Fin r, c j • v j) = 0 := by
      have hcalc : g.inner a ((B.S.chart a).symm y₀) (∑ i : Fin r, c i • v i)
          (∑ j : Fin r, c j • v j) = dotProduct c ((G y₀).mulVec c) := by
        calc g.inner a ((B.S.chart a).symm y₀) (∑ i : Fin r, c i • v i) (∑ j : Fin r, c j • v j)
            = ∑ j : Fin r, c j * ∑ i : Fin r, c i * g.inner a ((B.S.chart a).symm y₀) (v i) (v j) := by
                simp only [HermitianMetric.inner, mulVec_finset_sum, Matrix.mulVec_smul,
                  finset_sum_dotProduct, dotProduct_finset_sum, smul_dotProduct, dotProduct_smul,
                  smul_eq_mul]
          _ = ∑ j : Fin r, ∑ i : Fin r, c j * (c i * g.inner a ((B.S.chart a).symm y₀) (v j) (v i)) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [g.inner_comm]
          _ = ∑ i : Fin r, c i * ∑ j : Fin r, g.inner a ((B.S.chart a).symm y₀) (v i) (v j) * c j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = dotProduct c ((G y₀).mulVec c) := by
                simp [G, Matrix.mulVec, dotProduct, Matrix.of_apply, hframe_y₀]
      rw [hcalc, hGc, dotProduct_zero]
    linarith
  have hopen_both : IsOpen ((B.S.chart a).target ∩ {y | (G y).det ≠ 0}) := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have hcont : ContinuousAt (fun z => (G z).det) y :=
      (contDiffOn_matrix_det hG_sm).continuousOn.continuousAt ((B.S.isOpen_target a).mem_nhds hy.1)
    exact Filter.inter_mem ((B.S.isOpen_target a).mem_nhds hy.1)
      (hcont.eventually_ne hy.2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen_both y₀ ⟨hy₀, hdet_y₀⟩
  let δ := ε / 4
  have hδ : 0 < δ := by positivity
  have hsub : Metric.closedBall y₀ (2 * δ) ⊆ Metric.ball y₀ ε := by
    intro y hy
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hy ⊢
    dsimp only [δ] at hy
    linarith
  refine ⟨⟨y₀, δ, hδ, hsub.trans (hball.trans Set.inter_subset_left), frame, hframe_sm, hframe_in,
    fun y hy => (hball (hsub hy)).2⟩, rfl⟩

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit
