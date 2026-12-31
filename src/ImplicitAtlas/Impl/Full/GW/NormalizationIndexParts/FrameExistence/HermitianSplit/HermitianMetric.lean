import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.Partition

/-!
# Smooth J-invariant Hermitian metric on a compact normalized complex vector bundle

Glues local `J`-averaged Euclidean inner products via a chart-adapted smooth partition of unity
to produce a globally compatible, `C^∞`, symmetric, positive-definite, `J`-invariant metric.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

open scoped ContDiff BigOperators Matrix
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.NodalIndex.FrameParts

/-- A smooth `J`-invariant Hermitian (real symmetric positive-definite) bundle metric. -/
structure HermitianMetric {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) where
  mat : A → Surf → Matrix ι ι ℝ
  symm : ∀ a z, (mat a z)ᵀ = mat a z
  posDef : ∀ a z, z ∈ (B.S.chart a).source → ∀ v : ι → ℝ, v ≠ 0 → 0 < dotProduct v ((mat a z).mulVec v)
  J_inv : ∀ a z, z ∈ (B.S.chart a).source →
    (B.J.J a (B.S.chart a z))ᵀ * mat a z * B.J.J a (B.S.chart a z) = mat a z
  compat : ∀ a c z, z ∈ (B.S.chart a).source → z ∈ (B.S.chart c).source →
    (B.T.trans a c z)ᵀ * mat c z * B.T.trans a c z = mat a z
  smooth : ∀ a, ContDiffOn ℝ ∞ (fun y => fun i j => mat a ((B.S.chart a).symm y) i j) (B.S.chart a).target

namespace HermitianMetric

variable {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
variable {B : CompactNormalizedBundle Surf A ι} (g : HermitianMetric B)

/-- Fibre inner product `⟨u, v⟩_g = uᵀ g v` in chart `a` at `z`. -/
def inner (a : A) (z : Surf) (u v : ι → ℝ) : ℝ :=
  dotProduct u ((g.mat a z).mulVec v)

lemma inner_comm (a : A) (z : Surf) (u v : ι → ℝ) :
    g.inner a z u v = g.inner a z v u := by
  unfold inner
  calc dotProduct u ((g.mat a z).mulVec v)
      = dotProduct (Matrix.vecMul u (g.mat a z)) v := Matrix.dotProduct_mulVec u (g.mat a z) v
    _ = dotProduct ((g.mat a z)ᵀ.mulVec u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct ((g.mat a z).mulVec u) v := by rw [g.symm a z]
    _ = dotProduct v ((g.mat a z).mulVec u) := dotProduct_comm _ _

lemma inner_self_pos {a : A} {z : Surf} (hz : z ∈ (B.S.chart a).source) {v : ι → ℝ} (hv : v ≠ 0) :
    0 < g.inner a z v v :=
  g.posDef a z hz v hv

lemma inner_self_nonneg {a : A} {z : Surf} (hz : z ∈ (B.S.chart a).source) (v : ι → ℝ) :
    0 ≤ g.inner a z v v := by
  by_cases hv : v = 0
  · simp [hv, inner]
  · exact (g.inner_self_pos hz hv).le

lemma inner_J_J {a : A} {z : Surf} (hz : z ∈ (B.S.chart a).source) (u v : ι → ℝ) :
    g.inner a z ((B.J.J a (B.S.chart a z)).mulVec u) ((B.J.J a (B.S.chart a z)).mulVec v) =
      g.inner a z u v := by
  unfold inner
  set J := B.J.J a (B.S.chart a z)
  calc dotProduct (J.mulVec u) ((g.mat a z).mulVec (J.mulVec v))
      = dotProduct (Matrix.vecMul u Jᵀ) ((g.mat a z * J).mulVec v) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = dotProduct u (Jᵀ.mulVec ((g.mat a z * J).mulVec v)) :=
          (Matrix.dotProduct_mulVec u Jᵀ _).symm
    _ = dotProduct u ((Jᵀ * (g.mat a z * J)).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
    _ = dotProduct u ((g.mat a z).mulVec v) := by
          rw [← Matrix.mul_assoc, g.J_inv a z hz]

lemma inner_J_left {a : A} {z : Surf} (hz : z ∈ (B.S.chart a).source) (u v : ι → ℝ) :
    g.inner a z ((B.J.J a (B.S.chart a z)).mulVec u) v =
      -g.inner a z u ((B.J.J a (B.S.chart a z)).mulVec v) := by
  set J := B.J.J a (B.S.chart a z)
  have hsq : J * J = -1 := B.J.sq a (B.S.chart a z) ((B.S.chart a).map_source hz)
  have h := g.inner_J_J hz (J.mulVec u) v
  rw [Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  simp only [inner, neg_dotProduct] at h ⊢
  linarith

lemma inner_J_self {a : A} {z : Surf} (hz : z ∈ (B.S.chart a).source) (v : ι → ℝ) :
    g.inner a z v ((B.J.J a (B.S.chart a z)).mulVec v) = 0 := by
  have h1 := g.inner_J_left hz v v
  rw [g.inner_comm a z _ v] at h1
  linarith

lemma inner_trans {a c : A} {z : Surf} (ha : z ∈ (B.S.chart a).source)
    (hc : z ∈ (B.S.chart c).source) (u v : ι → ℝ) :
    g.inner c z ((B.T.trans a c z).mulVec u) ((B.T.trans a c z).mulVec v) = g.inner a z u v := by
  unfold inner
  set T := B.T.trans a c z
  calc dotProduct (T.mulVec u) ((g.mat c z).mulVec (T.mulVec v))
      = dotProduct (Matrix.vecMul u Tᵀ) ((g.mat c z * T).mulVec v) := by
          rw [← Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
    _ = dotProduct u (Tᵀ.mulVec ((g.mat c z * T).mulVec v)) :=
          (Matrix.dotProduct_mulVec u Tᵀ _).symm
    _ = dotProduct u ((Tᵀ * (g.mat c z * T)).mulVec v) := by
          rw [Matrix.mulVec_mulVec]
    _ = dotProduct u ((g.mat a z).mulVec v) := by
          rw [← Matrix.mul_assoc, g.compat a c z ha hc]

end HermitianMetric

private def metricTerm {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (a b : A) (z : Surf) : Matrix ι ι ℝ :=
  (B.T.trans a b z)ᵀ * B.T.trans a b z +
    (B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a b z)ᵀ * B.T.trans a b z * B.J.J a (B.S.chart a z)

private lemma contDiffOn_matrix_mul {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {s : Set E} {M N : E → Matrix ι ι ℝ}
    (hM : ContDiffOn ℝ ∞ (fun y => fun i j => M y i j) s)
    (hN : ContDiffOn ℝ ∞ (fun y => fun i j => N y i j) s) :
    ContDiffOn ℝ ∞ (fun y => fun i j => (M y * N y) i j) s := by
  rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ =>
    ((contDiffOn_pi.1 ((contDiffOn_pi.1 hM) i)) k).mul ((contDiffOn_pi.1 ((contDiffOn_pi.1 hN) k)) j)

private lemma contDiffOn_matrix_transpose {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {s : Set E} {M : E → Matrix ι ι ℝ}
    (hM : ContDiffOn ℝ ∞ (fun y => fun i j => M y i j) s) :
    ContDiffOn ℝ ∞ (fun y => fun i j => (M y)ᵀ i j) s := by
  rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
  exact (contDiffOn_pi.1 ((contDiffOn_pi.1 hM) j)) i

lemma sum_mulVec_apply {α ι : Type*} [Fintype ι] (s : Finset α) (M : α → Matrix ι ι ℝ) (v : ι → ℝ) :
    (∑ a ∈ s, M a).mulVec v = ∑ a ∈ s, (M a).mulVec v := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma mulVec_finset_sum {α ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (s : Finset α) (v : α → ι → ℝ) :
    M.mulVec (∑ a ∈ s, v a) = ∑ a ∈ s, M.mulVec (v a) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma dotProduct_finset_sum {α ι : Type*} [Fintype ι] (u : ι → ℝ) (s : Finset α) (v : α → ι → ℝ) :
    dotProduct u (∑ a ∈ s, v a) = ∑ a ∈ s, dotProduct u (v a) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

lemma finset_sum_dotProduct {α ι : Type*} [Fintype ι] (s : Finset α) (u : α → ι → ℝ) (v : ι → ℝ) :
    dotProduct (∑ a ∈ s, u a) v = ∑ a ∈ s, dotProduct (u a) v := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma dotProduct_transpose_mul_self_nonneg {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    0 ≤ dotProduct v ((Mᵀ * M).mulVec v) := by
  have h : dotProduct v ((Mᵀ * M).mulVec v) = dotProduct (M.mulVec v) (M.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (M.mulVec v i)

/-- Construct a smooth `J`-invariant Hermitian metric from a partition of unity. -/
def buildHermitianMetric {Surf A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (pu : PartitionOfUnity B) : HermitianMetric B where
  mat a z := ∑ b : A, pu.weight b z • metricTerm B a b z
  symm a z := by
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.transpose_smul]
    congr 1
    unfold metricTerm
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  posDef a z hz v hv := by
    have hsum1 : ∑ b : A, pu.weight b z = 1 := pu.sum_weight z
    obtain ⟨b₀, _, hb₀_pos⟩ : ∃ b ∈ (Finset.univ : Finset A), 0 < pu.weight b z := by
      by_contra hall
      push_neg at hall
      have hle : ∑ b : A, pu.weight b z ≤ 0 :=
        Finset.sum_nonpos fun b hb => hall b hb
      linarith
    have hb₀_src : z ∈ (B.S.chart b₀).source := by
      by_contra hnot
      have := pu.weight_eq_zero_of_not_mem b₀ hnot
      linarith
    have hterm_nonneg : ∀ b : A, 0 ≤ pu.weight b z * dotProduct v ((metricTerm B a b z).mulVec v) := by
      intro b
      refine mul_nonneg (pu.weight_nonneg b z) ?_
      unfold metricTerm
      rw [Matrix.add_mulVec, dotProduct_add]
      have h1 := dotProduct_transpose_mul_self_nonneg (B.T.trans a b z) v
      have h2 : 0 ≤ dotProduct v (((B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a b z)ᵀ *
          B.T.trans a b z * B.J.J a (B.S.chart a z)).mulVec v) := by
        have heq : (B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a b z)ᵀ * B.T.trans a b z *
            B.J.J a (B.S.chart a z) =
            (B.T.trans a b z * B.J.J a (B.S.chart a z))ᵀ *
              (B.T.trans a b z * B.J.J a (B.S.chart a z)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [heq]
        exact dotProduct_transpose_mul_self_nonneg _ v
      linarith
    have hTv_ne : (B.T.trans a b₀ z).mulVec v ≠ 0 := by
      intro hzero
      have hinv := B.T.trans_comp a b₀ a z hz hb₀_src hz
      rw [B.T.trans_self a z hz] at hinv
      have hv0 : v = 0 := by
        calc v = (1 : Matrix ι ι ℝ).mulVec v := (Matrix.one_mulVec v).symm
          _ = (B.T.trans b₀ a z * B.T.trans a b₀ z).mulVec v := by rw [hinv]
          _ = (B.T.trans b₀ a z).mulVec ((B.T.trans a b₀ z).mulVec v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hzero, Matrix.mulVec_zero]
      exact hv hv0
    have hTv_pos : 0 < dotProduct ((B.T.trans a b₀ z).mulVec v) ((B.T.trans a b₀ z).mulVec v) := by
      obtain ⟨i, hi⟩ : ∃ i, (B.T.trans a b₀ z).mulVec v i ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hTv_ne (funext hall)
      have hsq_pos : 0 < (B.T.trans a b₀ z).mulVec v i * (B.T.trans a b₀ z).mulVec v i :=
        mul_self_pos.2 hi
      exact lt_of_lt_of_le hsq_pos (Finset.single_le_sum
        (fun k _ => mul_self_nonneg ((B.T.trans a b₀ z).mulVec v k)) (Finset.mem_univ i))
    have hb₀_term_pos : 0 < pu.weight b₀ z * dotProduct v ((metricTerm B a b₀ z).mulVec v) := by
      refine mul_pos hb₀_pos ?_
      unfold metricTerm
      rw [Matrix.add_mulVec, dotProduct_add]
      have h1 : dotProduct v (((B.T.trans a b₀ z)ᵀ * B.T.trans a b₀ z).mulVec v) =
          dotProduct ((B.T.trans a b₀ z).mulVec v) ((B.T.trans a b₀ z).mulVec v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      have h2 : 0 ≤ dotProduct v (((B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a b₀ z)ᵀ *
          B.T.trans a b₀ z * B.J.J a (B.S.chart a z)).mulVec v) := by
        have heq : (B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a b₀ z)ᵀ * B.T.trans a b₀ z *
            B.J.J a (B.S.chart a z) =
            (B.T.trans a b₀ z * B.J.J a (B.S.chart a z))ᵀ *
              (B.T.trans a b₀ z * B.J.J a (B.S.chart a z)) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [heq]
        exact dotProduct_transpose_mul_self_nonneg _ v
      linarith
    have hsum_eq : dotProduct v ((∑ b : A, pu.weight b z • metricTerm B a b z).mulVec v) =
        ∑ b : A, pu.weight b z * dotProduct v ((metricTerm B a b z).mulVec v) := by
      rw [sum_mulVec_apply, dotProduct_finset_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    rw [hsum_eq]
    exact lt_of_lt_of_le hb₀_term_pos (Finset.single_le_sum (fun b _ => hterm_nonneg b) (Finset.mem_univ b₀))
  J_inv a z hz := by
    set J := B.J.J a (B.S.chart a z)
    have hsq : J * J = -1 := B.J.sq a (B.S.chart a z) ((B.S.chart a).map_source hz)
    have hsqT : Jᵀ * Jᵀ = -1 := by
      calc Jᵀ * Jᵀ = (J * J)ᵀ := (Matrix.transpose_mul J J).symm
        _ = (-1 : Matrix ι ι ℝ)ᵀ := by rw [hsq]
        _ = -1 := by simp
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    unfold metricTerm
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hterm2 : Jᵀ * (Jᵀ * ((B.T.trans a b z)ᵀ * (B.T.trans a b z * (J * J)))) =
        (B.T.trans a b z)ᵀ * B.T.trans a b z := by
      rw [hsq, ← Matrix.mul_assoc Jᵀ, hsqT]
      simp [Matrix.mul_assoc]
    rw [hterm2, add_comm]
  compat a c z ha hc := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    by_cases hb : z ∈ (B.S.chart b).source
    · congr 1
      have hTcomp : B.T.trans c b z * B.T.trans a c z = B.T.trans a b z :=
        B.T.trans_comp a c b z ha hc hb
      have hov_ac : B.S.chart a z ∈ B.S.overlap a c :=
        (overlap_mem_iff B.S a c _).2 ⟨(B.S.chart a).map_source ha, by rwa [(B.S.chart a).left_inv ha]⟩
      have hJcomm : B.T.trans a c z * B.J.J a (B.S.chart a z) =
          B.J.J c (B.S.chart c z) * B.T.trans a c z := by
        have h := B.J.commute a c (B.S.chart a z) hov_ac
        rwa [(B.S.chart a).left_inv ha, ChartSystem.change, (B.S.chart a).left_inv ha] at h
      have hJcommT : (B.T.trans a c z)ᵀ * (B.J.J c (B.S.chart c z))ᵀ =
          (B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a c z)ᵀ := by
        calc (B.T.trans a c z)ᵀ * (B.J.J c (B.S.chart c z))ᵀ
            = (B.J.J c (B.S.chart c z) * B.T.trans a c z)ᵀ := (Matrix.transpose_mul _ _).symm
          _ = (B.T.trans a c z * B.J.J a (B.S.chart a z))ᵀ := by rw [hJcomm]
          _ = (B.J.J a (B.S.chart a z))ᵀ * (B.T.trans a c z)ᵀ := Matrix.transpose_mul _ _
      unfold metricTerm
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      have h1 : (B.T.trans a c z)ᵀ * ((B.T.trans c b z)ᵀ * (B.T.trans c b z * B.T.trans a c z)) =
          (B.T.trans a b z)ᵀ * B.T.trans a b z := by
        rw [hTcomp, ← Matrix.mul_assoc (B.T.trans a c z)ᵀ, ← Matrix.transpose_mul, hTcomp]
      have h2 : (B.T.trans a c z)ᵀ * ((B.J.J c (B.S.chart c z))ᵀ * ((B.T.trans c b z)ᵀ *
          (B.T.trans c b z * (B.J.J c (B.S.chart c z) * B.T.trans a c z)))) =
          (B.J.J a (B.S.chart a z))ᵀ * ((B.T.trans a b z)ᵀ * (B.T.trans a b z * B.J.J a (B.S.chart a z))) := by
        rw [← hJcomm, ← Matrix.mul_assoc (B.T.trans a c z)ᵀ, hJcommT]
        simp only [Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc (B.T.trans a c z)ᵀ, ← Matrix.transpose_mul, hTcomp,
            ← Matrix.mul_assoc (B.T.trans c b z), hTcomp]
      rw [h1, h2]
    · simp [pu.weight_eq_zero_of_not_mem b hb]
  smooth a := by
    classical
    have hsum : (fun y => fun i j =>
        (∑ b : A, pu.weight b ((B.S.chart a).symm y) • metricTerm B a b ((B.S.chart a).symm y)) i j) =
        fun y => ∑ b : A, fun i j =>
          (pu.weight b ((B.S.chart a).symm y) • metricTerm B a b ((B.S.chart a).symm y)) i j := by
      ext y i j
      simp [Matrix.sum_apply, Finset.sum_apply]
    rw [hsum]
    refine ContDiffOn.sum fun b _ => ?_
    have hT : ContDiffOn ℝ ∞ (fun y => fun i j => B.T.trans a b ((B.S.chart a).symm y) i j)
        (B.S.overlap a b) :=
      contDiffOn_infty_of_nat (fun m => B.smoothT m a b)
    have hJ : ContDiffOn ℝ ∞ (fun y => fun i j => B.J.J a y i j) (B.S.chart a).target :=
      contDiffOn_infty_of_nat (fun m => B.J.smooth m a)
    have hJ_ov : ContDiffOn ℝ ∞ (fun y => fun i j => B.J.J a y i j) (B.S.overlap a b) :=
      hJ.mono fun y hy => ((overlap_mem_iff B.S a b y).1 hy).1
    have hTT : ContDiffOn ℝ ∞ (fun y => fun i j =>
        ((B.T.trans a b ((B.S.chart a).symm y))ᵀ * B.T.trans a b ((B.S.chart a).symm y)) i j)
        (B.S.overlap a b) :=
      contDiffOn_matrix_mul (contDiffOn_matrix_transpose hT) hT
    have hJTJ : ContDiffOn ℝ ∞ (fun y => fun i j =>
        ((B.J.J a y)ᵀ * ((B.T.trans a b ((B.S.chart a).symm y))ᵀ *
          B.T.trans a b ((B.S.chart a).symm y)) * B.J.J a y) i j) (B.S.overlap a b) :=
      contDiffOn_matrix_mul (contDiffOn_matrix_mul (contDiffOn_matrix_transpose hJ_ov) hTT) hJ_ov
    have hterm : ContDiffOn ℝ ∞ (fun y => fun i j =>
        ((B.T.trans a b ((B.S.chart a).symm y))ᵀ * B.T.trans a b ((B.S.chart a).symm y) +
          (B.J.J a y)ᵀ * (B.T.trans a b ((B.S.chart a).symm y))ᵀ *
            B.T.trans a b ((B.S.chart a).symm y) * B.J.J a y) i j) (B.S.overlap a b) := by
      have hadd := hTT.add hJTJ
      refine hadd.congr fun y _ => ?_
      ext i j
      simp [Matrix.add_apply, Matrix.mul_assoc]
    have hw : ContDiffOn ℝ ∞ (fun y => pu.weight b ((B.S.chart a).symm y)) (B.S.overlap a b) :=
      (pu.weight_smooth a b).mono fun y hy => ((overlap_mem_iff B.S a b y).1 hy).1
    have hprod : ContDiffOn ℝ ∞ (fun y => pu.weight b ((B.S.chart a).symm y) •
        (fun i j => ((B.T.trans a b ((B.S.chart a).symm y))ᵀ * B.T.trans a b ((B.S.chart a).symm y) +
          (B.J.J a y)ᵀ * (B.T.trans a b ((B.S.chart a).symm y))ᵀ *
            B.T.trans a b ((B.S.chart a).symm y) * B.J.J a y) i j)) (B.S.overlap a b) :=
      hw.smul hterm
    have hext := contDiffOn_extZero_of_support_in_compact B a b
      (pu.isCompact_supp b) (pu.supp_subset b) hprod (fun y hy hnot => by
        have hsrc : (B.S.chart a).symm y ∈ (B.S.chart b).source := ((overlap_mem_iff B.S a b y).1 hy).2
        have h0 := pu.weight_eq_zero_of_not_mem_supp b hsrc hnot
        simp [h0])
    refine hext.congr fun y hy => ?_
    by_cases hov : y ∈ B.S.overlap a b
    · rw [if_pos hov]
      ext i j
      simp [metricTerm, (B.S.chart a).right_inv hy]
    · rw [if_neg hov]
      have hnot_src : (B.S.chart a).symm y ∉ (B.S.chart b).source :=
        fun h => hov ((overlap_mem_iff B.S a b y).2 ⟨hy, h⟩)
      ext i j
      simp [pu.weight_eq_zero_of_not_mem b hnot_src]

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit
