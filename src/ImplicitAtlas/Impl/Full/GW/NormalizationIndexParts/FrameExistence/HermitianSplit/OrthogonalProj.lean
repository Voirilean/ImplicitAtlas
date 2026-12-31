import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.HermitianMetric

/-!
# Smooth g-orthogonal complex complement projection

Given `k` smooth `g`-orthonormal complex-independent sections `s : Fin k → SmoothSection Γ B`,
constructs the smooth `g`-orthogonal `J`-invariant projection `P_k` onto `span_ℂ(s_0, …, s_{k-1})⊥`
and proves its compatibility, idempotence, `J`-commutation, `g`-symmetry, smoothness, and real rank.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex.FrameParts

/-- A smooth `g`-symmetric, `J`-commuting, `T`-compatible idempotent projection of constant real rank. -/
structure SmoothHermitianProj (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι) (g : HermitianMetric B) (r : ℕ) where
  proj : A → Γ.N → Matrix ι ι ℝ
  compat : ∀ a b z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart b).source →
    proj b z * B.T.trans a b z = B.T.trans a b z * proj a z
  idem : ∀ a z, z ∈ (B.S.chart a).source → proj a z * proj a z = proj a z
  commJ : ∀ a z, z ∈ (B.S.chart a).source →
    proj a z * B.J.J a (B.S.chart a z) = B.J.J a (B.S.chart a z) * proj a z
  g_symm : ∀ a z, z ∈ (B.S.chart a).source → ∀ u v : ι → ℝ,
    g.inner a z u ((proj a z).mulVec v) = g.inner a z ((proj a z).mulVec u) v
  smooth : ∀ a, ContDiffOn ℝ ∞ (fun y => fun i j => proj a ((B.S.chart a).symm y) i j) (B.S.chart a).target
  rank_eq : ∀ a z, z ∈ (B.S.chart a).source →
    Module.finrank ℝ (LinearMap.range (proj a z).mulVecLin) = r

/-- `k` smooth sections that are pointwise `g`-orthonormal over `ℂ`. -/
structure OrthonormalSections (Γ : NodalCurve) {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι) (g : HermitianMetric B) (k : ℕ) where
  sec : Fin k → SmoothSection Γ B
  ortho : ∀ a z, z ∈ (B.S.chart a).source → ∀ i j : Fin k,
    g.inner a z ((sec i).val a z) ((sec j).val a z) = if i = j then 1 else 0
  orthoJ : ∀ a z, z ∈ (B.S.chart a).source → ∀ i j : Fin k,
    g.inner a z ((sec i).val a z) ((B.J.J a (B.S.chart a z)).mulVec ((sec j).val a z)) = 0

lemma vecMulVec_mulVec {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    (Matrix.vecMulVec u v).mulVec w = (dotProduct v w) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Orthogonal projection onto `span_ℂ(s_0, …, s_{k-1})` in chart `a` at `z`. -/
def spanProjMat {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (a : A) (z : Γ.N) : Matrix ι ι ℝ :=
  ∑ j : Fin k,
    (Matrix.vecMulVec ((os.sec j).val a z) ((g.mat a z).mulVec ((os.sec j).val a z)) +
     Matrix.vecMulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))
       ((g.mat a z).mulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))))

/-- Orthogonal projection onto `span_ℂ(s_0, …, s_{k-1})⊥` in chart `a` at `z`. -/
def orthoProjMat {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (a : A) (z : Γ.N) : Matrix ι ι ℝ :=
  1 - spanProjMat os a z

lemma spanProjMat_mulVec {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (a : A) (z : Γ.N) (w : ι → ℝ) :
    (spanProjMat os a z).mulVec w =
      ∑ j : Fin k,
        (g.inner a z ((os.sec j).val a z) w • (os.sec j).val a z +
         g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) w •
           (B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) := by
  unfold spanProjMat
  rw [sum_mulVec_apply]
  simp only [Matrix.add_mulVec, vecMulVec_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : dotProduct ((g.mat a z).mulVec ((os.sec j).val a z)) w =
      g.inner a z ((os.sec j).val a z) w := by
    rw [g.inner_comm, HermitianMetric.inner, dotProduct_comm]
  have h2 : dotProduct ((g.mat a z).mulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))) w =
      g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) w := by
    rw [g.inner_comm, HermitianMetric.inner, dotProduct_comm]
  rw [h1, h2]

lemma spanProjMat_mulVec_sec {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source)
    (i : Fin k) :
    (spanProjMat os a z).mulVec ((os.sec i).val a z) = (os.sec i).val a z := by
  rw [spanProjMat_mulVec]
  have h : ∀ j : Fin k,
      g.inner a z ((os.sec j).val a z) ((os.sec i).val a z) • (os.sec j).val a z +
      g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) ((os.sec i).val a z) •
        (B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z) =
      if j = i then (os.sec i).val a z else 0 := by
    intro j
    rw [os.ortho a z hz j i, g.inner_J_left hz, os.orthoJ a z hz j i]
    split_ifs with hji
    · subst hji; simp
    · simp
  simp [h]

lemma spanProjMat_mulVec_Jsec {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source)
    (i : Fin k) :
    (spanProjMat os a z).mulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) =
      (B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z) := by
  rw [spanProjMat_mulVec]
  have h : ∀ j : Fin k,
      g.inner a z ((os.sec j).val a z) ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) •
        (os.sec j).val a z +
      g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))
        ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) •
        (B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z) =
      if j = i then (B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z) else 0 := by
    intro j
    rw [os.orthoJ a z hz j i, g.inner_J_J hz, os.ortho a z hz j i]
    split_ifs with hji
    · subst hji; simp
    · simp
  simp [h]

lemma orthoProjMat_mulVec_sec {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source)
    (i : Fin k) :
    (orthoProjMat os a z).mulVec ((os.sec i).val a z) = 0 := by
  unfold orthoProjMat
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, spanProjMat_mulVec_sec os hz i, sub_self]

lemma spanProjMat_idem {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) :
    spanProjMat os a z * spanProjMat os a z = spanProjMat os a z := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  generalize (Pi.single i (1 : ℝ) : ι → ℝ) = w
  conv_lhs => rw [spanProjMat_mulVec os a z w]
  rw [mulVec_finset_sum]
  rw [spanProjMat_mulVec os a z w]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    spanProjMat_mulVec_sec os hz j, spanProjMat_mulVec_Jsec os hz j]

lemma spanProjMat_commJ {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) :
    spanProjMat os a z * B.J.J a (B.S.chart a z) = B.J.J a (B.S.chart a z) * spanProjMat os a z := by
  set J := B.J.J a (B.S.chart a z)
  have hsq : J * J = -1 := B.J.sq a (B.S.chart a z) ((B.S.chart a).map_source hz)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  generalize (Pi.single i (1 : ℝ) : ι → ℝ) = w
  rw [spanProjMat_mulVec os a z (J.mulVec w), spanProjMat_mulVec os a z w, mulVec_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hsq,
    Matrix.neg_mulVec, Matrix.one_mulVec, g.inner_J_J hz, g.inner_J_left hz]
  simp only [neg_smul, smul_neg, neg_neg]
  abel

lemma spanProjMat_g_symm {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (a : A) (z : Γ.N) (u v : ι → ℝ) :
    g.inner a z u ((spanProjMat os a z).mulVec v) =
      g.inner a z ((spanProjMat os a z).mulVec u) v := by
  rw [spanProjMat_mulVec, spanProjMat_mulVec]
  simp only [HermitianMetric.inner, mulVec_finset_sum, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_finset_sum, dotProduct_add, dotProduct_smul, finset_sum_dotProduct, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : dotProduct u ((g.mat a z).mulVec ((os.sec j).val a z)) =
      dotProduct ((os.sec j).val a z) ((g.mat a z).mulVec u) := g.inner_comm a z _ _
  have h4 : dotProduct u ((g.mat a z).mulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))) =
      dotProduct ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) ((g.mat a z).mulVec u) :=
    g.inner_comm a z _ _
  rw [h3, h4]; ring

lemma spanProjMat_compat {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a b : A} {z : Γ.N}
    (ha : z ∈ (B.S.chart a).source) (hb : z ∈ (B.S.chart b).source) :
    spanProjMat os b z * B.T.trans a b z = B.T.trans a b z * spanProjMat os a z := by
  have hov : B.S.chart a z ∈ B.S.overlap a b :=
    (overlap_mem_iff B.S a b _).2 ⟨(B.S.chart a).map_source ha, by rwa [(B.S.chart a).left_inv ha]⟩
  have hJcomm : B.T.trans a b z * B.J.J a (B.S.chart a z) =
      B.J.J b (B.S.chart b z) * B.T.trans a b z := by
    have h := B.J.commute a b (B.S.chart a z) hov
    rwa [(B.S.chart a).left_inv ha, ChartSystem.change, (B.S.chart a).left_inv ha] at h
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  generalize (Pi.single i (1 : ℝ) : ι → ℝ) = w
  rw [spanProjMat_mulVec os b z, spanProjMat_mulVec os a z, mulVec_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (os.sec j).val b z = (B.T.trans a b z).mulVec ((os.sec j).val a z) :=
    (os.sec j).compat a b z ha hb
  have hJs : (B.J.J b (B.S.chart b z)).mulVec ((os.sec j).val b z) =
      (B.T.trans a b z).mulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) := by
    rw [hs, Matrix.mulVec_mulVec, ← hJcomm, ← Matrix.mulVec_mulVec]
  rw [hJs, hs, g.inner_trans ha hb, g.inner_trans ha hb,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma spanProjMat_rank {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) :
    Module.finrank ℝ (LinearMap.range (spanProjMat os a z).mulVecLin) = 2 * k := by
  let Φ : (Fin k × Fin 2 → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c => ∑ j : Fin k,
        (c (j, 0) • (os.sec j).val a z +
         c (j, 1) • (B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))
      map_add' := fun c d => by
        simp only [Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by abel
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_add,
          mul_smul] }
  have hrange : LinearMap.range (spanProjMat os a z).mulVecLin = LinearMap.range Φ := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨fun p => if p.2 = 0 then g.inner a z ((os.sec p.1).val a z) w
        else g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec p.1).val a z)) w, ?_⟩
      change ∑ j : Fin k, _ = (spanProjMat os a z).mulVec w
      rw [spanProjMat_mulVec]
      simp
    · rintro ⟨c, rfl⟩
      refine ⟨Φ c, ?_⟩
      change (spanProjMat os a z).mulVec (Φ c) = Φ c
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, mulVec_finset_sum, Matrix.mulVec_add,
        Matrix.mulVec_smul, spanProjMat_mulVec_sec os hz, spanProjMat_mulVec_Jsec os hz]
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext ⟨i, t⟩
    have h0 : g.inner a z ((os.sec i).val a z) (Φ c) = 0 := by rw [hc]; simp [HermitianMetric.inner]
    have h1 : g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) (Φ c) = 0 := by
      rw [hc]; simp [HermitianMetric.inner]
    fin_cases t
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, HermitianMetric.inner, mulVec_finset_sum,
        Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_finset_sum, dotProduct_add, dotProduct_smul,
        smul_eq_mul] at h0
      have hterm : ∀ j : Fin k,
          c (j, 0) * g.inner a z ((os.sec i).val a z) ((os.sec j).val a z) +
          c (j, 1) * g.inner a z ((os.sec i).val a z)
            ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) =
          if i = j then c (i, 0) else 0 := by
        intro j
        rw [os.ortho a z hz i j, os.orthoJ a z hz i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      change ∑ j : Fin k, (c (j, 0) * g.inner a z ((os.sec i).val a z) ((os.sec j).val a z) +
        c (j, 1) * g.inner a z ((os.sec i).val a z)
          ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))) = 0 at h0
      simpa [hterm] using h0
    · simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, HermitianMetric.inner, mulVec_finset_sum,
        Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_finset_sum, dotProduct_add, dotProduct_smul,
        smul_eq_mul] at h1
      have hterm : ∀ j : Fin k,
          c (j, 0) * g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
            ((os.sec j).val a z) +
          c (j, 1) * g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
            ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) =
          if i = j then c (i, 1) else 0 := by
        intro j
        rw [g.inner_J_left hz, os.orthoJ a z hz i j, g.inner_J_J hz, os.ortho a z hz i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      change ∑ j : Fin k, (c (j, 0) * g.inner a z
          ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) ((os.sec j).val a z) +
        c (j, 1) * g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
          ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))) = 0 at h1
      simpa [hterm] using h1
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp [Fintype.card_prod, mul_comm]

/-- Build the smooth `g`-orthogonal complement projection `P_k` of real rank `finrank - 2k`. -/
def buildOrthoProj {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) :
    SmoothHermitianProj Γ B g (Module.finrank ℝ (ι → ℝ) - 2 * k) where
  proj := orthoProjMat os
  compat a b z ha hb := by
    unfold orthoProjMat
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, spanProjMat_compat os ha hb]
  idem a z hz := by
    unfold orthoProjMat
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      spanProjMat_idem os hz]
    abel
  commJ a z hz := by
    unfold orthoProjMat
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, spanProjMat_commJ os hz]
  g_symm a z _ u v := by
    unfold orthoProjMat
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, HermitianMetric.inner, Matrix.mulVec_sub,
      dotProduct_sub, sub_dotProduct]
    have h := spanProjMat_g_symm os a z u v
    unfold HermitianMetric.inner at h
    linarith
  smooth a := by
    have hJ : ContDiffOn ℝ ∞ (fun y => fun i j => B.J.J a y i j) (B.S.chart a).target :=
      contDiffOn_infty_of_nat (fun m => B.J.smooth m a)
    have hg : ContDiffOn ℝ ∞ (fun y => fun i j => g.mat a ((B.S.chart a).symm y) i j)
        (B.S.chart a).target := g.smooth a
    have hmulVec : ∀ {M : PlaneCoord → Matrix ι ι ℝ} {v : PlaneCoord → ι → ℝ},
        ContDiffOn ℝ ∞ (fun y => fun i j => M y i j) (B.S.chart a).target →
        ContDiffOn ℝ ∞ v (B.S.chart a).target →
        ContDiffOn ℝ ∞ (fun y => (M y).mulVec (v y)) (B.S.chart a).target := fun hM hv => by
      rw [contDiffOn_pi]; intro i; simp only [Matrix.mulVec, dotProduct]
      exact ContDiffOn.sum fun j _ => ((contDiffOn_pi.1 ((contDiffOn_pi.1 hM) i)) j).mul ((contDiffOn_pi.1 hv) j)
    have houter : ∀ {u v : PlaneCoord → ι → ℝ},
        ContDiffOn ℝ ∞ u (B.S.chart a).target → ContDiffOn ℝ ∞ v (B.S.chart a).target →
        ContDiffOn ℝ ∞ (fun y => fun i j => (Matrix.vecMulVec (u y) (v y)) i j) (B.S.chart a).target := fun hu hv => by
      rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
      exact ((contDiffOn_pi.1 hu) i).mul ((contDiffOn_pi.1 hv) j)
    have hspan : ContDiffOn ℝ ∞ (fun y => fun i j => spanProjMat os a ((B.S.chart a).symm y) i j)
        (B.S.chart a).target := by
      have hrewrite : (fun y => fun i j => spanProjMat os a ((B.S.chart a).symm y) i j) =
          fun y => ∑ j : Fin k, fun r c =>
            (Matrix.vecMulVec ((os.sec j).val a ((B.S.chart a).symm y))
                ((g.mat a ((B.S.chart a).symm y)).mulVec ((os.sec j).val a ((B.S.chart a).symm y))) +
              Matrix.vecMulVec ((B.J.J a (B.S.chart a ((B.S.chart a).symm y))).mulVec
                  ((os.sec j).val a ((B.S.chart a).symm y)))
                ((g.mat a ((B.S.chart a).symm y)).mulVec
                  ((B.J.J a (B.S.chart a ((B.S.chart a).symm y))).mulVec
                    ((os.sec j).val a ((B.S.chart a).symm y))))) r c := by
        ext y r c; simp [spanProjMat, Matrix.sum_apply, Finset.sum_apply]
      rw [hrewrite]
      refine ContDiffOn.sum fun j _ => ?_
      have hs := (os.sec j).smooth a
      have hJs := hmulVec hJ hs
      refine ((houter hs (hmulVec hg hs)).add (houter hJs (hmulVec hg hJs))).congr fun y hy => ?_
      ext r c; simp [Matrix.add_apply, (B.S.chart a).right_inv hy]
    refine ((contDiffOn_const (c := fun r c => (1 : Matrix ι ι ℝ) r c)).sub hspan).congr fun y _ => ?_
    ext r c; simp [orthoProjMat, Matrix.sub_apply]
  rank_eq a z hz := by
    have hker : LinearMap.ker (orthoProjMat os a z).mulVecLin =
        LinearMap.range (spanProjMat os a z).mulVecLin := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply, orthoProjMat,
        Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
      exact ⟨fun hv => ⟨v, hv.symm⟩, fun ⟨w, hw⟩ => by rw [← hw, Matrix.mulVec_mulVec, spanProjMat_idem os hz]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker (orthoProjMat os a z).mulVecLin
    rw [hker, spanProjMat_rank os hz] at hrn; omega

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit
