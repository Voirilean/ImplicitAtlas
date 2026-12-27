import ImplicitAtlas.Specs.Full.XP.TrfFitting

/-! # Elementary estimates on geometric complexes -/

open scoped Classical Topology BigOperators
open ImplicitAtlas.Specs.Full.XP.TrfFitting

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization

variable {V : Type} [Fintype V]

lemma face_convex (A : Finset V) : Convex ℝ (face A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1, hy.2.1, mul_one, hab]
  · by_contra hA
    have h1 : x v = 0 := by_contra fun h => hA (hx.2.2 v h)
    have h2 : y v = 0 := by_contra fun h => hA (hy.2.2 v h)
    exact hv (by simp [h1, h2])

lemma face_isClosed (A : Finset V) : IsClosed (face A) := by
  have h : face A = {w : V → ℝ | ∀ v, 0 ≤ w v} ∩ {w | ∑ v, w v = 1} ∩
      ⋂ v, ⋂ (_ : v ∉ A), {w : V → ℝ | w v = 0} := by
    ext w
    simp only [face, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun v hv => by_contra fun h => hv (h3 v h)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun v hv => by_contra fun h => hv (h3 v h)⟩
  rw [h]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · have : {w : V → ℝ | ∀ v, 0 ≤ w v} = ⋂ v, {w : V → ℝ | 0 ≤ w v} := by
      ext w; simp
    rw [this]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (continuous_finset_sum _ fun v _ => continuous_apply v) continuous_const
  · exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const

lemma face_isCompact (A : Finset V) : IsCompact (face A) := by
  refine (isCompact_closedBall (0 : V → ℝ) 1).of_isClosed_subset (face_isClosed A) fun w hw => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro v
  rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 v), ← hw.2.1]
  exact Finset.single_le_sum (fun u _ => hw.1 u) (Finset.mem_univ v)

lemma mem_real {F : Finset (Finset V)} {x : V → ℝ} : x ∈ real F ↔ ∃ A ∈ F, x ∈ face A := by
  simp [real]

lemma face_subset_real {F : Finset (Finset V)} {A : Finset V} (hA : A ∈ F) : face A ⊆ real F :=
  fun _ hx => mem_real.2 ⟨A, hA, hx⟩

lemma real_isCompact (F : Finset (Finset V)) : IsCompact (real F) :=
  F.isCompact_biUnion fun A _ => face_isCompact A

lemma single_mem_face {A : Finset V} {w : V} (h : w ∈ A) : (Pi.single w 1 : V → ℝ) ∈ face A := by
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · rcases eq_or_ne v w with rfl | h'
    · simp
    · simp [h']
  · rw [Finset.sum_pi_single' w (1 : ℝ) Finset.univ, if_pos (Finset.mem_univ w)]
  · rcases eq_or_ne v w with rfl | h'
    · exact h
    · simp [h'] at hv

lemma lin_single {E : Type} [AddCommGroup E] [Module ℝ E] (p : V → E) (w : V) :
    lin p (Pi.single w 1) = p w := by
  unfold lin
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

lemma lin_sub_const {E : Type} [AddCommGroup E] [Module ℝ E] (p : V → E) (t : V → ℝ)
    (ht : ∑ v, t v = 1) (a : E) : lin p t - a = ∑ v, t v • (p v - a) := by
  simp only [lin, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ht, one_smul]

lemma norm_lin_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : V → E)
    {B : Finset V} {t : V → ℝ} (ht : t ∈ face B) (a : E) (c : ℝ)
    (h : ∀ w ∈ B, ‖p w - a‖ ≤ c) : ‖lin p t - a‖ ≤ c := by
  rw [lin_sub_const p t ht.2.1 a]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ v, ‖t v • (p v - a)‖ ≤ t v * c := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht.1 v)]
    by_cases hv : t v = 0
    · simp [hv]
    · exact mul_le_mul_of_nonneg_left (h v (ht.2.2 v hv)) (ht.1 v)
  refine (Finset.sum_le_sum fun v _ => this v).trans ?_
  rw [← Finset.sum_mul, ht.2.1, one_mul]

lemma lin_mem_of_convex {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S)
    (p : V → E) {B : Finset V} {t : V → ℝ} (ht : t ∈ face B) (h : ∀ w ∈ B, p w ∈ S) :
    lin p t ∈ S := by
  have h0 : ∀ v, v ∉ B → t v = 0 := fun v hv => by_contra fun h => hv (ht.2.2 v h)
  have e : lin p t = ∑ v ∈ B, t v • p v := by
    unfold lin
    exact (Finset.sum_subset (Finset.subset_univ B) fun v _ hv => by
      rw [h0 v hv, zero_smul]).symm
  rw [e]
  refine hS.sum_mem (fun v _ => ht.1 v) ?_ h
  rw [← ht.2.1]
  exact Finset.sum_subset (Finset.subset_univ B) fun v _ hv => h0 v hv

/-- The thickness estimate for vector valued vertex data. -/
lemma norm_lin_le_of_thick {W E : Type} [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : W → V → ℝ) (B : Finset W) (κ : ℝ)
    (hκ : ∀ t ∈ face B, ∀ t' ∈ face B, ∀ (u : W → ℝ) (η : ℝ), 0 ≤ η →
      (∀ w ∈ B, ∀ w' ∈ B, |u w - u w'| ≤ η * dist (q w) (q w')) →
      |lin u t - lin u t'| ≤ κ * η * dist (lin q t) (lin q t'))
    (u : W → E) (η : ℝ) (hη : 0 ≤ η)
    (hu : ∀ w ∈ B, ∀ w' ∈ B, ‖u w - u w'‖ ≤ η * dist (q w) (q w'))
    {t t' : W → ℝ} (ht : t ∈ face B) (ht' : t' ∈ face B) :
    ‖lin u t - lin u t'‖ ≤ |κ| * η * dist (lin q t) (lin q t') := by
  obtain ⟨ℓ, hℓ, hv⟩ := exists_dual_vector'' ℝ (lin u t - lin u t')
  have hl : ∀ s : W → ℝ, ℓ (lin u s) = lin (fun w => ℓ (u w)) s := by
    intro s
    simp only [lin, map_sum, map_smul]
  have h1 := hκ t ht t' ht' (fun w => ℓ (u w)) η hη fun w hw w' hw' => by
    rw [← map_sub]
    refine le_trans ?_ (hu w hw w' hw')
    exact (ℓ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)
  rw [← hl, ← hl, ← map_sub, hv] at h1
  have h2 : ‖lin u t - lin u t'‖ ≤ κ * η * dist (lin q t) (lin q t') := by
    have h3 : (‖lin u t - lin u t'‖ : ℝ) ≤ |(‖lin u t - lin u t'‖ : ℝ)| := le_abs_self _
    exact h3.trans (by simpa using h1)
  refine h2.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self κ) hη) dist_nonneg

/-- A map on the unit interval which is Lipschitz on each piece of a finite closed cover. -/
lemma dist_le_of_closed_cover {ι E : Type*} [Finite ι] [PseudoMetricSpace E] (h : ℝ → E)
    (C : ℝ) (hC : 0 ≤ C) (S : ι → Set ℝ) (hS : ∀ i, IsClosed (S i))
    (hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, S i)
    (hlip : ∀ i, ∀ s ∈ S i ∩ Set.Icc 0 1, ∀ t ∈ S i ∩ Set.Icc 0 1,
      dist (h s) (h t) ≤ C * dist s t) : dist (h 0) (h 1) ≤ C := by
  have hc : ContinuousOn h (Set.Icc 0 1) := by
    have h1 : ContinuousOn h (⋃ i, S i ∩ Set.Icc 0 1) := by
      refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun i => (hS i).inter isClosed_Icc) fun i => ?_
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨C, hC⟩) fun s hs t ht => ?_).continuousOn
      exact hlip i s hs t ht
    refine h1.mono fun x hx => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨i, hi, hx⟩
  set A : Set ℝ := {t | dist (h 0) (h t) ≤ C * t} with hA
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · have h2 : IsClosed {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ dist (h 0) (h x) ≤ C * x} :=
        isClosed_Icc.isClosed_le (continuous_dist.comp_continuousOn (continuousOn_const.prod hc))
          (continuousOn_const.mul continuousOn_id)
      have e : A ∩ Set.Icc 0 1 = {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ dist (h 0) (h x) ≤ C * x} := by
        ext x
        exact and_comm
      rw [e]
      exact h2
    · change dist (h 0) (h 0) ≤ C * 0
      rw [dist_self, mul_zero]
    · rintro x ⟨hxA, hx0, hx1⟩ y hy
      have hyx : x < min y 1 := lt_min hy hx1
      have hbad : IsClosed (⋃ i ∈ {i | x ∉ S i}, S i) :=
        (Set.toFinite _).isClosed_biUnion fun i _ => hS i
      have hxbad : x ∉ ⋃ i ∈ {i | x ∉ S i}, S i := by
        simp only [Set.mem_iUnion, not_exists]
        exact fun i hi => hi
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbad.isOpen_compl x hxbad
      set s : ℝ := x + min ε (min y 1 - x) / 2 with hs
      have hm : 0 < min ε (min y 1 - x) := lt_min hε (sub_pos.2 hyx)
      have hsx : x < s := by rw [hs]; linarith
      have hsy : s ≤ min y 1 := by
        have := min_le_right ε (min y 1 - x)
        rw [hs]; linarith
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, hsy.trans (min_le_right _ _)⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov hs01)
      have hxj : x ∈ S j := by
        by_contra hxj
        refine hball (show s ∈ Metric.ball x ε from ?_) (Set.mem_biUnion (x := j) hxj hj)
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left ε (min y 1 - x)
        rw [hs]; linarith
      refine ⟨s, ?_, hsx, hsy.trans (min_le_left _ _)⟩
      change dist (h 0) (h s) ≤ C * s
      have h3 := hlip j x ⟨hxj, hx0, hx1.le⟩ s ⟨hj, hs01⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] at h3
      have h4 : dist (h 0) (h x) ≤ C * x := hxA
      have h5 := dist_triangle (h 0) (h x) (h s)
      nlinarith
  have := hsub (Set.right_mem_Icc.2 zero_le_one)
  simpa [hA] using this

/-- Lipschitz estimates on a closed cover of a complex give a Lipschitz estimate for close points
of the whole realization. -/
lemma dist_le_of_cover_real {E ι : Type*} [PseudoMetricSpace E] [Finite ι]
    {F : Finset (Finset V)} (f : (V → ℝ) → E) (L : ℝ) (hL : 0 ≤ L)
    (P : ι → Set (V → ℝ)) (hP : ∀ i, IsClosed (P i)) (hcov : real F ⊆ ⋃ i, P i)
    (hlip : ∀ i, ∀ y ∈ P i, ∀ z ∈ P i, dist (f y) (f z) ≤ L * dist y z)
    {y z : V → ℝ} (hy : y ∈ real F) (hz : z ∈ real F)
    (hclose : (Fintype.card V : ℝ) * dist y z < 2) :
    dist (f y) (f z) ≤ 2 * L * Fintype.card V * dist y z := by
  have same : ∀ A ∈ F, ∀ a ∈ face A, ∀ b ∈ face A, dist (f a) (f b) ≤ L * dist a b := by
    intro A hA a ha b hb
    have := dist_le_of_closed_cover (fun s => f (AffineMap.lineMap a b s)) (L * dist a b)
      (mul_nonneg hL dist_nonneg) (fun i => (fun s => AffineMap.lineMap a b s) ⁻¹' P i)
      (fun i => (hP i).preimage AffineMap.lineMap_continuous) (fun s hs => ?_) (fun i s hs t ht => ?_)
    · simpa using this
    · have h1 : AffineMap.lineMap a b s ∈ real F :=
        face_subset_real hA ((face_convex A).lineMap_mem ha hb hs)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov h1)
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    · refine (hlip i _ hs.1 _ ht.1).trans_eq ?_
      rw [dist_lineMap_lineMap]
      ring
  obtain ⟨A, hA, hyA⟩ := mem_real.1 hy
  obtain ⟨A', hA', hzA⟩ := mem_real.1 hz
  set m : V → ℝ := fun v => min (y v) (z v) with hm
  set c : ℝ := ∑ v, m v with hc
  have hm0 : ∀ v, 0 ≤ m v := fun v => le_min (hyA.1 v) (hzA.1 v)
  have habs : ∑ v, |y v - z v| = (1 - c) + (1 - c) := by
    have h1 : ∀ v, |y v - z v| = (y v - m v) + (z v - m v) := by
      intro v
      simp only [hm]
      rcases le_total (y v) (z v) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hyA.2.1, hzA.2.1, ← hc]
  have hsum : ∑ v, |y v - z v| ≤ Fintype.card V * dist y z := by
    refine (Finset.sum_le_sum fun v _ => (dist_le_pi_dist y z v : dist (y v) (z v) ≤ dist y z)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcpos : 0 < c := by linarith
  have hc1 : c ≤ 1 := by
    have h0 : 0 ≤ ∑ v, |y v - z v| := Finset.sum_nonneg fun v _ => abs_nonneg _
    linarith
  set w : V → ℝ := fun v => m v / c with hw
  have hwface : ∀ (D : Finset V) (x : V → ℝ), x ∈ face D → (∀ v, m v ≤ x v) → w ∈ face D := by
    intro D x hx hmx
    refine ⟨fun v => div_nonneg (hm0 v) hcpos.le, ?_, fun v hv => ?_⟩
    · simp only [hw]
      rw [← Finset.sum_div, ← hc, div_self hcpos.ne']
    · refine hx.2.2 v fun h0 => hv ?_
      have : m v = 0 := le_antisymm (h0 ▸ hmx v) (hm0 v)
      simp [hw, this]
  have hwA : w ∈ face A := hwface A y hyA fun v => min_le_left _ _
  have hwA' : w ∈ face A' := hwface A' z hzA fun v => min_le_right _ _
  have hdist : ∀ x : V → ℝ, (∑ v, x v = 1) → (∀ v, m v ≤ x v) →
      dist x w ≤ Fintype.card V * dist y z := by
    intro x hx hmx
    have h1 : ∀ v, |x v - w v| ≤ (x v - m v) + (m v / c - m v) := by
      intro v
      have h2 : m v ≤ m v / c := by
        rw [le_div_iff₀ hcpos]
        exact mul_le_of_le_one_right (hm0 v) hc1
      have h3 := hmx v
      simp only [hw]
      rw [abs_le]
      constructor <;> linarith
    have h4 : ∑ v, ((x v - m v) + (m v / c - m v)) = (1 - c) + (1 - c) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hx,
        ← Finset.sum_div, ← hc, div_self hcpos.ne']
    have h5 : 0 ≤ (Fintype.card V : ℝ) * dist y z := mul_nonneg (Nat.cast_nonneg _) dist_nonneg
    rw [dist_pi_le_iff h5]
    intro v
    rw [Real.dist_eq]
    refine (h1 v).trans ?_
    refine (Finset.single_le_sum (f := fun v => (x v - m v) + (m v / c - m v))
      (fun u _ => (abs_nonneg _).trans (h1 u)) (Finset.mem_univ v)).trans ?_
    rw [h4, ← habs]
    exact hsum
  have h1 := same A hA y hyA w hwA
  have h2 := same A' hA' w hwA' z hzA
  have h3 := hdist y hyA.2.1 fun v => min_le_left _ _
  have h4 := hdist z hzA.2.1 fun v => min_le_right _ _
  rw [dist_comm] at h4
  calc dist (f y) (f z) ≤ dist (f y) (f w) + dist (f w) (f z) := dist_triangle _ _ _
    _ ≤ L * (Fintype.card V * dist y z) + L * (Fintype.card V * dist y z) :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 hL))
        (h2.trans (mul_le_mul_of_nonneg_left h4 hL))
    _ = 2 * L * Fintype.card V * dist y z := by ring

/-- Uniform differentiability near a compact set of points of continuous differentiability. -/
lemma uniform_fderiv {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (ψ : E → G) (S : Set E) (hS : IsCompact S)
    (h : ∀ x ∈ S, ContDiffAt ℝ 1 ψ x) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ S, ∀ y ∈ Metric.ball x δ,
      DifferentiableAt ℝ ψ y ∧ ‖fderiv ℝ ψ y - fderiv ℝ ψ x‖ ≤ ε := by
  have h1 : ∀ x : S, ∃ r > (0 : ℝ), ∀ y ∈ Metric.ball (x : E) r,
      DifferentiableAt ℝ ψ y ∧ dist (fderiv ℝ ψ y) (fderiv ℝ ψ x) < ε / 2 := by
    intro x
    have hx := h x x.2
    have h2 : ∀ᶠ y in 𝓝 (x : E), DifferentiableAt ℝ ψ y := by
      filter_upwards [hx.eventually (by decide)] with y hy
      exact hy.differentiableAt le_rfl
    have h3 : ∀ᶠ y in 𝓝 (x : E), dist (fderiv ℝ ψ y) (fderiv ℝ ψ x) < ε / 2 :=
      Metric.tendsto_nhds.1 (hx.fderiv_right (m := 0) (by simp)).continuousAt _ (half_pos hε)
    exact Metric.eventually_nhds_iff_ball.1 (h2.and h3)
  choose r hr h2 using h1
  obtain ⟨δ, hδ, h3⟩ := lebesgue_number_lemma_of_metric hS
    (c := fun x : S => Metric.ball (x : E) (r x)) (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩)
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  obtain ⟨i, hi⟩ := h3 x hx
  have hy' := h2 i y (hi hy)
  have hx' := h2 i x (hi (Metric.mem_ball_self hδ))
  refine ⟨hy'.1, ?_⟩
  rw [← dist_eq_norm]
  have := dist_triangle_right (fderiv ℝ ψ y) (fderiv ℝ ψ x) (fderiv ℝ ψ i)
  linarith [hy'.2, hx'.2]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Linearization

end
