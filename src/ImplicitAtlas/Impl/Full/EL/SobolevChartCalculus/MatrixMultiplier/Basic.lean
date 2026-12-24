import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic

/-! Pardon, arXiv:1309.2370, Appendix B.4 (p. 142, with Remark C.4.2 and B.1.6): multiplication
by a smooth matrix valued function is bounded on the chart Sobolev space `W^{k,p}` of every open
set with compact closure in the domain of smoothness.

The weak derivatives of the product along the words `∂_0^i ∂_1^j` are finite sums of smooth
coefficients (derivatives of the multiplier, independent of the function) times weak derivatives
of the function.  The `∂_1` letters are applied first and the `∂_0` letters afterwards, so no
commutation of weak derivatives is needed. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

/-- A summand of a Leibniz expansion: a coefficient and the multi-index of the derivative of the
function which it multiplies. -/
private abbrev LeibnizTerm : Type := (PlaneCoord → ℝ) × (ℕ × ℕ)

private def evalTerms (L : List LeibnizTerm) (G : ℕ × ℕ → PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  fun x => (L.map fun t => t.1 x * G t.2 x).sum

private def stepTerms (v : PlaneCoord) (e : ℕ × ℕ → ℕ × ℕ) (L : List LeibnizTerm) :
    List LeibnizTerm :=
  (L.map fun t => (t.1, e t.2)) ++ L.map fun t => (fun x => fderiv ℝ t.1 x v, t.2)

private def termsY (a : PlaneCoord → ℝ) : ℕ → List LeibnizTerm
  | 0 => [(a, (0, 0))]
  | j + 1 => stepTerms (planeDir 1) (fun m => (m.1, m.2 + 1)) (termsY a j)

private def termsXY (a : PlaneCoord → ℝ) (j : ℕ) : ℕ → List LeibnizTerm
  | 0 => termsY a j
  | i + 1 => stepTerms (planeDir 0) (fun m => (m.1 + 1, m.2)) (termsXY a j i)

private theorem smooth_dir {U : Set PlaneCoord} (hU : IsOpen U) {b : PlaneCoord → ℝ}
    (hb : ∀ r : ℕ, ContDiffOn ℝ r b U) (v : PlaneCoord) :
    ∀ r : ℕ, ContDiffOn ℝ r (fun x => fderiv ℝ b x v) U := fun r =>
  ((hb (r + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const

private theorem smooth_step {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {e : ℕ × ℕ → ℕ × ℕ} {L : List LeibnizTerm}
    (hL : ∀ t ∈ L, ∀ r : ℕ, ContDiffOn ℝ r t.1 U) :
    ∀ t ∈ stepTerms v e L, ∀ r : ℕ, ContDiffOn ℝ r t.1 U := by
  intro t ht
  simp only [stepTerms, List.mem_append, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ := ht
  · exact hL s hs
  · exact smooth_dir hU (hL s hs) v

private theorem smooth_termsY {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : ∀ r : ℕ, ContDiffOn ℝ r a U) (j : ℕ) :
    ∀ t ∈ termsY a j, ∀ r : ℕ, ContDiffOn ℝ r t.1 U := by
  induction j with
  | zero =>
    intro t ht
    simp only [termsY, List.mem_singleton] at ht
    subst ht
    exact ha
  | succ j ih => exact smooth_step hU ih

private theorem smooth_termsXY {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : ∀ r : ℕ, ContDiffOn ℝ r a U) (j i : ℕ) :
    ∀ t ∈ termsXY a j i, ∀ r : ℕ, ContDiffOn ℝ r t.1 U := by
  induction i with
  | zero => exact smooth_termsY hU ha j
  | succ i ih => exact smooth_step hU ih

private theorem index_termsY (a : PlaneCoord → ℝ) (j : ℕ) :
    ∀ t ∈ termsY a j, t.2.1 = 0 ∧ t.2.2 ≤ j := by
  induction j with
  | zero =>
    intro t ht
    simp only [termsY, List.mem_singleton] at ht
    subst ht
    exact ⟨rfl, le_rfl⟩
  | succ j ih =>
    intro t ht
    simp only [termsY, stepTerms, List.mem_append, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ := ht
    · exact ⟨(ih s hs).1, Nat.succ_le_succ (ih s hs).2⟩
    · exact ⟨(ih s hs).1, (ih s hs).2.trans (Nat.le_succ j)⟩

private theorem index_termsXY (a : PlaneCoord → ℝ) (j i : ℕ) :
    ∀ t ∈ termsXY a j i, t.2.1 ≤ i ∧ t.2.2 ≤ j := by
  induction i with
  | zero =>
    intro t ht
    have h := index_termsY a j t ht
    exact ⟨h.1.le, h.2⟩
  | succ i ih =>
    intro t ht
    simp only [termsXY, stepTerms, List.mem_append, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ := ht
    · exact ⟨Nat.succ_le_succ (ih s hs).1, (ih s hs).2⟩
    · exact ⟨(ih s hs).1.trans (Nat.le_succ i), (ih s hs).2⟩

private theorem directionTest {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hs : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply support_fderiv_subset ℝ
    intro hzero
    exact hx (by simp [hzero])
  refine ⟨?_, hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩
  intro m
  have hd : ContDiff ℝ m (fderiv ℝ φ) := by
    exact (hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)
  exact hd.clm_apply contDiff_const

private theorem weakZero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) := by
  have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume :=
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U
  exact ⟨hz, hz, fun φ _ => by simp⟩

private theorem weakAdd {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  intro φ hφ
  have hd := directionTest hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

/-- One application of the product rule to a Leibniz expansion. -/
private theorem weakEval {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {e : ℕ × ℕ → ℕ × ℕ} {G : ℕ × ℕ → PlaneCoord → ℝ} (L : List LeibnizTerm)
    (hs : ∀ t ∈ L, ∀ r : ℕ, ContDiffOn ℝ r t.1 U)
    (hG : ∀ t ∈ L, chartWeakDeriv U v (G t.2) (G (e t.2))) :
    chartWeakDeriv U v (evalTerms L G) (evalTerms (stepTerms v e L) G) := by
  have e2 : evalTerms (stepTerms v e L) G = fun x => (L.map fun t =>
      t.1 x * G (e t.2) x + G t.2 x * fderiv ℝ t.1 x v).sum := by
    funext x
    simp only [evalTerms, stepTerms, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun t _ => by ring)
  rw [e2]
  clear e2
  induction L with
  | nil => simpa [evalTerms] using weakZero U v
  | cons t L ih =>
    have h1 := weakMultiplier U hU v t.1 (G t.2) (G (e t.2)) (hs t (List.mem_cons_self _ _))
      (hG t (List.mem_cons_self _ _))
    have h2 := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
      (fun s h => hG s (List.mem_cons_of_mem _ h))
    simpa only [evalTerms, List.map_cons, List.sum_cons] using weakAdd hU h1 h2

private theorem lpLocal {U : Set PlaneCoord} {p : ℝ≥0∞} (hp : 1 ≤ p) {a : PlaneCoord → ℝ}
    (ha : Memℒp a p (volume.restrict U)) : LocallyIntegrableOn a U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable hp)

/-- Consecutive entries of a weak jet are weak derivatives of each other. -/
private theorem jetStep {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k p f G) {v : PlaneCoord} {m m' : ℕ × ℕ}
    (hm : m ∈ chartMultiIndices k) (hm' : m' ∈ chartMultiIndices k)
    (hw : chartDirectionWord m' = v :: chartDirectionWord m) :
    chartWeakDeriv U v (G m) (G m') := by
  obtain ⟨ha, hap⟩ := hG m hm
  obtain ⟨hb, _⟩ := hG m' hm'
  unfold chartWeakDerivMulti at ha hb
  rw [hw] at hb
  obtain ⟨c, hc, hd⟩ := hb
  have e := weakWordUnique_ae U hU _ f f (G m) c Filter.EventuallyEq.rfl ha hc
  refine ⟨lpLocal hp.1.le hap, hd.2.1, fun φ hφ => ?_⟩
  rw [← hd.2.2 φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [e] with x hx
  rw [hx]

private theorem mem_indices {k : ℕ} {m : ℕ × ℕ} :
    m ∈ chartMultiIndices k ↔ m.1 + m.2 ≤ k := by
  simp [chartMultiIndices]
  omega

private theorem word_x (m : ℕ × ℕ) :
    chartDirectionWord (m.1 + 1, m.2) = planeDir 0 :: chartDirectionWord m := by
  simp [chartDirectionWord, List.replicate_succ]

private theorem word_y (m : ℕ × ℕ) (h : m.1 = 0) :
    chartDirectionWord (m.1, m.2 + 1) = planeDir 1 :: chartDirectionWord m := by
  simp [chartDirectionWord, h, List.replicate_succ]

/-- `L^p` bounds for a Leibniz expansion with coefficients continuous near the closure. -/
private theorem evalBound {U W : Set PlaneCoord} (hW : IsOpen W) (hK : IsCompact (closure W))
    (hWU : closure W ⊆ U) {p : ℝ≥0∞} (hp : 1 ≤ p) (L : List LeibnizTerm)
    (hs : ∀ t ∈ L, ContinuousOn t.1 U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : ℕ × ℕ → PlaneCoord → ℝ,
      (∀ t ∈ L, Memℒp (G t.2) p (volume.restrict W)) →
      Memℒp (evalTerms L G) p (volume.restrict W) ∧
      ∀ N : ℝ, (∀ t ∈ L, (eLpNorm (G t.2) p (volume.restrict W)).toReal ≤ N) →
        (eLpNorm (evalTerms L G) p (volume.restrict W)).toReal ≤ K * N := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun G _ => ?_⟩
    have e : evalTerms [] G = (0 : PlaneCoord → ℝ) := by
      funext x
      simp [evalTerms]
    rw [e]
    refine ⟨Memℒp.zero, fun N _ => ?_⟩
    simp
  | cons t L ih =>
    obtain ⟨K, hK0, hK1⟩ := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
    have htc := hs t (List.mem_cons_self _ _)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (htc.mono hWU)
    set B' : ℝ := max B 0 with hB'
    have hB0 : 0 ≤ B' := le_max_right _ _
    refine ⟨B' + K, add_nonneg hB0 hK0, fun G hG => ?_⟩
    have hGt := hG t (List.mem_cons_self _ _)
    obtain ⟨hrest, hrestb⟩ := hK1 G (fun s h => hG s (List.mem_cons_of_mem _ h))
    set g : PlaneCoord → ℝ := fun x => t.1 x * G t.2 x with hg
    have hmeas : AEStronglyMeasurable t.1 (volume.restrict W) :=
      (htc.mono (subset_closure.trans hWU)).aestronglyMeasurable hW.measurableSet
    have hbound : ∀ᵐ x ∂(volume.restrict W), ‖g x‖ ≤ B' * ‖G t.2 x‖ := by
      refine ae_restrict_of_forall_mem hW.measurableSet fun x hx => ?_
      simp only [hg, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB x (subset_closure hx)).trans (le_max_left _ _))
        (norm_nonneg _)
    have hgm : Memℒp g p (volume.restrict W) :=
      Memℒp.of_le_mul hGt (hmeas.mul hGt.aestronglyMeasurable) hbound
    have e : evalTerms (t :: L) G = g + evalTerms L G := by
      funext x
      simp [evalTerms, hg]
    rw [e]
    refine ⟨hgm.add hrest, fun N hN => ?_⟩
    have h1 : (eLpNorm g p (volume.restrict W)).toReal ≤ B' * N := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbound p
      have h' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGt.eLpNorm_ne_top) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left (hN t (List.mem_cons_self _ _)) hB0)
    have h2 := hrestb N (fun s h => hN s (List.mem_cons_of_mem _ h))
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hgm.eLpNorm_ne_top, hrest.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hgm.aestronglyMeasurable hrest.aestronglyMeasurable hp)
    rw [ENNReal.toReal_add hgm.eLpNorm_ne_top hrest.eLpNorm_ne_top] at h3
    rw [add_mul]
    exact h3.trans (add_le_add h1 h2)

/-- Boundedness of multiplication by a smooth scalar function, at the level of weak jets. -/
private theorem scalarMultiplier {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hK : IsCompact (closure W)) (hWU : closure W ⊆ U) (k : ℕ) {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {a : PlaneCoord → ℝ} (ha : ∀ r : ℕ, ContDiffOn ℝ r a U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet W k p f G →
      ∃ H : ℕ × ℕ → PlaneCoord → ℝ, HasChartWeakJet W k p (fun x => a x * f x) H ∧
        (chartJetNormPow W k p H ^ (1 / p.toReal)).toReal ≤
          C * (chartJetNormPow W k p G ^ (1 / p.toReal)).toReal := by
  have hWsub : W ⊆ U := subset_closure.trans hWU
  have haW : ∀ r : ℕ, ContDiffOn ℝ r a W := fun r => (ha r).mono hWsub
  choose K hK0 hK1 using fun ab : ℕ × ℕ =>
    evalBound hW hK hWU hp.1.le (termsXY a ab.2 ab.1)
      (fun t ht => (smooth_termsXY hU ha ab.2 ab.1 t ht 0).continuousOn)
  refine ⟨∑ ab ∈ chartMultiIndices k, K ab, Finset.sum_nonneg fun ab _ => hK0 ab, ?_⟩
  intro f G hG
  set H : ℕ × ℕ → PlaneCoord → ℝ := fun ab => evalTerms (termsXY a ab.2 ab.1) G with hH
  have hy : ∀ j, j ≤ k → chartWeakDerivWord W (chartDirectionWord (0, j))
      (fun x => a x * f x) (evalTerms (termsY a j) G) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : f =ᵐ[volume.restrict W] G (0, 0) := (hG (0, 0) (mem_indices.2 (by simp))).1
      show (fun x => a x * f x) =ᵐ[volume.restrict W] evalTerms (termsY a 0) G
      filter_upwards [h0] with x hx
      simp [evalTerms, termsY, hx]
    | succ j ih =>
      intro hj
      have hw : chartDirectionWord (0, j + 1) = planeDir 1 :: chartDirectionWord (0, j) :=
        word_y (0, j) rfl
      rw [hw]
      refine ⟨evalTerms (termsY a j) G, ih (by omega),
        weakEval hW (termsY a j) (smooth_termsY hW haW j) fun t ht => ?_⟩
      have hi := index_termsY a j t ht
      exact jetStep hW hp hG (mem_indices.2 (by omega))
        (mem_indices.2 (show t.2.1 + (t.2.2 + 1) ≤ k by omega)) (word_y t.2 hi.1)
  have hxy : ∀ i j, i + j ≤ k → chartWeakDerivWord W (chartDirectionWord (i, j))
      (fun x => a x * f x) (evalTerms (termsXY a j i) G) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      exact hy j (by omega)
    | succ i ih =>
      intro j hj
      have hw : chartDirectionWord (i + 1, j) = planeDir 0 :: chartDirectionWord (i, j) :=
        word_x (i, j)
      rw [hw]
      refine ⟨evalTerms (termsXY a j i) G, ih j (by omega),
        weakEval hW (termsXY a j i) (smooth_termsXY hW haW j i) fun t ht => ?_⟩
      have hi := index_termsXY a j i t ht
      exact jetStep hW hp hG (mem_indices.2 (by omega))
        (mem_indices.2 (show t.2.1 + 1 + t.2.2 ≤ k by omega)) (word_x t.2)
  have hmem : ∀ ab ∈ chartMultiIndices k, ∀ t ∈ termsXY a ab.2 ab.1,
      t.2 ∈ chartMultiIndices k := by
    intro ab hab t ht
    have h := index_termsXY a ab.2 ab.1 t ht
    have h' := mem_indices.1 hab
    exact mem_indices.2 (by omega)
  have hHm : ∀ ab ∈ chartMultiIndices k, Memℒp (H ab) p (volume.restrict W) :=
    fun ab hab => (hK1 ab G fun t ht => (hG t.2 (hmem ab hab t ht)).2).1
  refine ⟨H, fun ab hab => ⟨hxy ab.1 ab.2 (mem_indices.1 hab), hHm ab hab⟩, ?_⟩
  have hGm : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) p (volume.restrict W) :=
    fun ab hab => (hG ab hab).2
  refine (jetNormBounds W hW k p hp H hHm).2.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ab hab => ?_
  exact (hK1 ab G fun t ht => (hG t.2 (hmem ab hab t ht)).2).2 _ fun t ht =>
    (jetNormBounds W hW k p hp G hGm).1 t.2 (hmem ab hab t ht)

/-- Finite sums of weak jets and the triangle inequality for their norms. -/
private theorem sumJet {α : Type*} (s : Finset α) {W : Set PlaneCoord} (hW : IsOpen W) (k : ℕ)
    {p : ℝ≥0∞} (hp : IsSobolevExponent p) (f : α → PlaneCoord → ℝ)
    (F : α → ℕ × ℕ → PlaneCoord → ℝ) (hF : ∀ j ∈ s, HasChartWeakJet W k p (f j) (F j)) :
    HasChartWeakJet W k p (fun x => ∑ j ∈ s, f j x) (fun ab x => ∑ j ∈ s, F j ab x) ∧
      (chartJetNormPow W k p (fun ab x => ∑ j ∈ s, F j ab x) ^ (1 / p.toReal)).toReal ≤
        ∑ j ∈ s, (chartJetNormPow W k p (F j) ^ (1 / p.toReal)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨zeroJet W k p, ?_⟩
    refine (jetNormBounds W hW k p hp (fun _ _ => (0 : ℝ))
      (fun _ _ => Memℒp.zero)).2.trans ?_
    refine Finset.sum_nonpos fun ab _ => ?_
    have e : (fun _ : PlaneCoord => (0 : ℝ)) = 0 := rfl
    rw [e]
    simp
  | insert ha ih =>
    rename_i a s
    obtain ⟨h1, h2⟩ := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have h0 := hF a (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert ha]
    refine ⟨addJet W hW k p hp _ _ _ _ h0 h1, ?_⟩
    exact (jetNormAdd W hW k p hp (F a) (fun ab x => ∑ j ∈ s, F j ab x)
      (fun ab hab => (h0 ab hab).2) (fun ab hab => (h1 ab hab).2)).trans
        (add_le_add le_rfl h2)

/-- The chart norm is the norm of any weak jet. -/
private theorem norm_eq_jet {W : Set PlaneCoord} (hW : IsOpen W) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet W k p f G) :
    chartSobolevNorm W k p f = (chartJetNormPow W k p G ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae W hW k p f G hG]

/-- Multiplication by a smooth matrix valued function is bounded on `W^{k,p}(W; ℝ^ι)` for every
open `W` with compact closure in the domain of smoothness. -/
theorem matrixMultiplier :
    ∀ (ι : Type) [Fintype ι] (U : Set PlaneCoord), IsOpen U →
      ∀ M : PlaneCoord → Matrix ι ι ℝ, (∀ r : ℕ, ContDiffOn ℝ r (fun x i j => M x i j) U) →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec W k p f →
        IsChartSobolevVec W k p (fun x => (M x).mulVec (f x)) ∧
        chartSobolevNormVec W k p (fun x => (M x).mulVec (f x)) ≤
          C * chartSobolevNormVec W k p f := by
  intro ι _ U hU M hM k p hp W hW hWU
  have hent : ∀ i j : ι, ∀ r : ℕ, ContDiffOn ℝ r (fun x => M x i j) U := fun i j r =>
    contDiffOn_pi.mp (contDiffOn_pi.mp (hM r) i) j
  choose C hC0 hC using fun ij : ι × ι =>
    scalarMultiplier hU hW hWU.1 hWU.2 k hp (hent ij.1 ij.2)
  have hCs : 0 ≤ ∑ i, ∑ j, C (i, j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 (i, j)
  refine ⟨(∑ i, ∑ j, C (i, j)) + 1, by linarith, fun f hf => ?_⟩
  choose G hG using hf
  choose H hH hHb using fun i j : ι => hC (i, j) (fun x => f x j) (G j) (hG j)
  have hrow : ∀ i : ι,
      HasChartWeakJet W k p (fun x => (M x).mulVec (f x) i) (fun ab x => ∑ j, H i j ab x) ∧
        (chartJetNormPow W k p (fun ab x => ∑ j, H i j ab x) ^ (1 / p.toReal)).toReal ≤
          ∑ j, (chartJetNormPow W k p (H i j) ^ (1 / p.toReal)).toReal :=
    fun i => sumJet Finset.univ hW k hp (fun j x => M x i j * f x j) (H i) fun j _ => hH i j
  refine ⟨fun i => ⟨_, (hrow i).1⟩, ?_⟩
  have hnonneg : ∀ j : ι, 0 ≤ chartSobolevNorm W k p fun x => f x j := fun _ =>
    ENNReal.toReal_nonneg
  have hle : ∀ j : ι, chartSobolevNorm W k p (fun x => f x j) ≤ chartSobolevNormVec W k p f :=
    fun j => Finset.single_le_sum (f := fun j => chartSobolevNorm W k p fun x => f x j)
      (fun j _ => hnonneg j) (Finset.mem_univ j)
  have hN : 0 ≤ chartSobolevNormVec W k p f := Finset.sum_nonneg fun j _ => hnonneg j
  have hcomp : ∀ i : ι, chartSobolevNorm W k p (fun x => (M x).mulVec (f x) i) ≤
      (∑ j, C (i, j)) * chartSobolevNormVec W k p f := by
    intro i
    rw [norm_eq_jet hW (hrow i).1, Finset.sum_mul]
    refine (hrow i).2.trans (Finset.sum_le_sum fun j _ => (hHb i j).trans ?_)
    rw [← norm_eq_jet hW (hG j)]
    exact mul_le_mul_of_nonneg_left (hle j) (hC0 (i, j))
  calc chartSobolevNormVec W k p (fun x => (M x).mulVec (f x))
      ≤ ∑ i, (∑ j, C (i, j)) * chartSobolevNormVec W k p f :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = (∑ i, ∑ j, C (i, j)) * chartSobolevNormVec W k p f := by rw [Finset.sum_mul]
    _ ≤ ((∑ i, ∑ j, C (i, j)) + 1) * chartSobolevNormVec W k p f :=
        mul_le_mul_of_nonneg_right (by linarith) hN

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
