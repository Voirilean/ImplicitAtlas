import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Domain
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.PullbackMeasure.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakPullback.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic

/-! Pardon, arXiv:1309.2370v6, Appendix B.4 (p. 142, with Remark C.4.2 and B.1.6): pullback by a
smooth change of coordinates is bounded on the chart Sobolev space `W^{k,p}`.

The weak derivatives of `f ∘ Φ` along any word are finite sums of smooth coefficients (built from
derivatives of `Φ` only) times pulled back weak derivatives of `f`.  The weak chain rule needs both
partial derivatives of every jet entry; `∂_1 ∂_0^a ∂_1^b f = ∂_0^a ∂_1^{b+1} f` is proved from the
symmetry of the second derivatives of test functions. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

private theorem pbTest {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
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

private theorem pbSymm {φ : PlaneCoord → ℝ} (hφ : ∀ m : ℕ, ContDiff ℝ m φ)
    (v w x : PlaneCoord) :
    fderiv ℝ (fun y => fderiv ℝ φ y w) x v = fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
  have h1 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    ((hφ 1).differentiable le_rfl y).hasFDerivAt
  have hd : ContDiff ℝ 1 (fderiv ℝ φ) := (hφ 2).fderiv_right (by exact_mod_cast le_rfl)
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    (hd.differentiable le_rfl x).hasFDerivAt
  have e : ∀ u : PlaneCoord, fderiv ℝ (fun y => fderiv ℝ φ y u) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip u := by
    intro u
    have h := h2.clm_apply (hasFDerivAt_const u x)
    rw [h.fderiv, ContinuousLinearMap.comp_zero, zero_add]
  rw [e w, e v, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact second_derivative_symmetric h1 h2 v w

/-- Weak partial derivatives commute. -/
private theorem pbComm {U : Set PlaneCoord} {v w : PlaneCoord} {h g h' q : PlaneCoord → ℝ}
    (a : chartWeakDeriv U v h g) (b : chartWeakDeriv U w h h') (c : chartWeakDeriv U v h' q) :
    chartWeakDeriv U w g q := by
  refine ⟨a.2.1, c.2.1, fun φ hφ => ?_⟩
  have h1 := a.2.2 _ (pbTest hφ w)
  have h2 := b.2.2 _ (pbTest hφ v)
  have h3 := c.2.2 φ hφ
  have e : (fun x => h x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
      fun x => h x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
    funext x
    rw [pbSymm hφ.1 v w x]
  rw [e] at h1
  linarith

private theorem pbZero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) := by
  have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume :=
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U
  exact ⟨hz, hz, fun φ _ => by simp⟩

private theorem pbAdd {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  intro φ hφ
  have hd := pbTest hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

private theorem pbIndices {k : ℕ} {m : ℕ × ℕ} :
    m ∈ chartMultiIndices k ↔ m.1 + m.2 ≤ k := by
  simp [chartMultiIndices]
  omega

private theorem pbJetStep {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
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
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hap.locallyIntegrable hp.1.le),
    hd.2.1, fun φ hφ => ?_⟩
  rw [← hd.2.2 φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [e] with x hx
  rw [hx]

/-- Both partial derivatives of every entry of a weak jet below the top order. -/
private theorem pbPartials {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k p f G) :
    ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) ∧
      chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  have hx : ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := by
    intro a b h
    refine pbJetStep hU hp hG (pbIndices.2 (show a + b ≤ k by omega))
      (pbIndices.2 (show a + 1 + b ≤ k by omega)) ?_
    simp [chartDirectionWord, List.replicate_succ]
  intro a b h
  refine ⟨hx a b h, ?_⟩
  induction a generalizing b with
  | zero =>
    refine pbJetStep hU hp hG (pbIndices.2 (show 0 + b ≤ k by omega))
      (pbIndices.2 (show 0 + (b + 1) ≤ k by omega)) ?_
    simp [chartDirectionWord, List.replicate_succ]
  | succ a ih =>
    exact pbComm (hx a b (by omega)) (ih b (by omega)) (hx a (b + 1) (by omega))

/-- A summand of the chain rule expansion: a coefficient and a multi-index of `f`. -/
private abbrev PTerm : Type := (PlaneCoord → ℝ) × (ℕ × ℕ)

private def pEval (Φ : PlaneCoord → PlaneCoord) (L : List PTerm)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  fun x => (L.map fun t => t.1 x * G t.2 (Φ x)).sum

private def pStep (Φ : PlaneCoord → PlaneCoord) (v : PlaneCoord) : List PTerm → List PTerm
  | [] => []
  | t :: L => (fun x => fderiv ℝ t.1 x v, t.2) ::
      (fun x => t.1 x * (fderiv ℝ Φ x v) 0, (t.2.1 + 1, t.2.2)) ::
      (fun x => t.1 x * (fderiv ℝ Φ x v) 1, (t.2.1, t.2.2 + 1)) :: pStep Φ v L

private def pTerms (Φ : PlaneCoord → PlaneCoord) : List PlaneCoord → List PTerm
  | [] => [(fun _ => 1, (0, 0))]
  | v :: w => pStep Φ v (pTerms Φ w)

private theorem pStep_mem (Φ : PlaneCoord → PlaneCoord) (v : PlaneCoord) (L : List PTerm)
    (s : PTerm) (hs : s ∈ pStep Φ v L) : ∃ t ∈ L,
      s = (fun x => fderiv ℝ t.1 x v, t.2) ∨
      s = (fun x => t.1 x * (fderiv ℝ Φ x v) 0, (t.2.1 + 1, t.2.2)) ∨
      s = (fun x => t.1 x * (fderiv ℝ Φ x v) 1, (t.2.1, t.2.2 + 1)) := by
  induction L with
  | nil => simp [pStep] at hs
  | cons t L ih =>
    simp only [pStep, List.mem_cons] at hs
    rcases hs with h | h | h | h
    · exact ⟨t, List.mem_cons_self _ _, Or.inl h⟩
    · exact ⟨t, List.mem_cons_self _ _, Or.inr (Or.inl h)⟩
    · exact ⟨t, List.mem_cons_self _ _, Or.inr (Or.inr h)⟩
    · obtain ⟨u, hu, h'⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

private theorem pSmooth {U : Set PlaneCoord} (hU : IsOpen U) {Φ : PlaneCoord → PlaneCoord}
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U) (w : List PlaneCoord) :
    ∀ t ∈ pTerms Φ w, ∀ r : ℕ, ContDiffOn ℝ r t.1 U := by
  induction w with
  | nil =>
    intro t ht r
    simp only [pTerms, List.mem_singleton] at ht
    subst ht
    exact contDiffOn_const
  | cons v w ih =>
    intro s hs r
    obtain ⟨t, ht, h⟩ := pStep_mem Φ v _ s hs
    have hd : ∀ i : Fin 2, ContDiffOn ℝ r (fun x => (fderiv ℝ Φ x v) i) U := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (((hΦ (r + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const)
    rcases h with rfl | rfl | rfl
    · exact ((ih t ht (r + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply
        contDiffOn_const
    · exact (ih t ht r).mul (hd 0)
    · exact (ih t ht r).mul (hd 1)

private theorem pOrder (Φ : PlaneCoord → PlaneCoord) (w : List PlaneCoord) :
    ∀ t ∈ pTerms Φ w, t.2.1 + t.2.2 ≤ w.length := by
  induction w with
  | nil =>
    intro t ht
    simp only [pTerms, List.mem_singleton] at ht
    subst ht
    simp
  | cons v w ih =>
    intro s hs
    obtain ⟨t, ht, h⟩ := pStep_mem Φ v _ s hs
    have := ih t ht
    rw [List.length_cons]
    rcases h with rfl | rfl | rfl
    · show t.2.1 + t.2.2 ≤ _
      omega
    · show t.2.1 + 1 + t.2.2 ≤ _
      omega
    · show t.2.1 + (t.2.2 + 1) ≤ _
      omega

/-- One differentiation of a chain rule expansion. -/
private theorem pWeak {W : Set PlaneCoord} (hW : IsOpen W) {Φ : PlaneCoord → PlaneCoord}
    {v : PlaneCoord} {G : ℕ × ℕ → PlaneCoord → ℝ} (L : List PTerm)
    (hs : ∀ t ∈ L, ∀ r : ℕ, ContDiffOn ℝ r t.1 W)
    (hG : ∀ t ∈ L, chartWeakDeriv W v (fun x => G t.2 (Φ x))
      (fun x => (fderiv ℝ Φ x v) 0 * G (t.2.1 + 1, t.2.2) (Φ x) +
        (fderiv ℝ Φ x v) 1 * G (t.2.1, t.2.2 + 1) (Φ x))) :
    chartWeakDeriv W v (pEval Φ L G) (pEval Φ (pStep Φ v L) G) := by
  induction L with
  | nil => exact pbZero W v
  | cons t L ih =>
    have h1 := weakMultiplier W hW v t.1 _ _ (hs t (List.mem_cons_self _ _))
      (hG t (List.mem_cons_self _ _))
    have h2 := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
      (fun s h => hG s (List.mem_cons_of_mem _ h))
    have h := pbAdd hW h1 h2
    have e1 : pEval Φ (t :: L) G = fun x => t.1 x * G t.2 (Φ x) + pEval Φ L G x := by
      funext x
      simp [pEval]
    have e2 : pEval Φ (pStep Φ v (t :: L)) G = fun x =>
        (t.1 x * ((fderiv ℝ Φ x v) 0 * G (t.2.1 + 1, t.2.2) (Φ x) +
            (fderiv ℝ Φ x v) 1 * G (t.2.1, t.2.2 + 1) (Φ x)) +
          G t.2 (Φ x) * fderiv ℝ t.1 x v) + pEval Φ (pStep Φ v L) G x := by
      funext x
      simp only [pEval, pStep, List.map_cons, List.sum_cons, Prod.mk.eta]
      ring
    rw [e1, e2]
    exact h

/-- `L^p` bounds for a chain rule expansion. -/
private theorem pBound {U W V' : Set PlaneCoord} (hW : IsOpen W) (hK : IsCompact (closure W))
    (hWU : closure W ⊆ U) {p : ℝ≥0∞} (hp : 1 ≤ p) (Φ : PlaneCoord → PlaneCoord)
    {CL : ℝ} (hCL : 0 ≤ CL)
    (hLp : ∀ f : PlaneCoord → ℝ, Memℒp f p (volume.restrict V') →
      Memℒp (fun x => f (Φ x)) p (volume.restrict W) ∧
      eLpNorm (fun x => f (Φ x)) p (volume.restrict W) ≤
        ENNReal.ofReal CL * eLpNorm f p (volume.restrict V'))
    (L : List PTerm) (hs : ∀ t ∈ L, ContinuousOn t.1 U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : ℕ × ℕ → PlaneCoord → ℝ,
      (∀ t ∈ L, Memℒp (G t.2) p (volume.restrict V')) →
      Memℒp (pEval Φ L G) p (volume.restrict W) ∧
      ∀ N : ℝ, (∀ t ∈ L, (eLpNorm (G t.2) p (volume.restrict V')).toReal ≤ N) →
        (eLpNorm (pEval Φ L G) p (volume.restrict W)).toReal ≤ K * N := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun G _ => ?_⟩
    have e : pEval Φ [] G = (0 : PlaneCoord → ℝ) := by
      funext x
      simp [pEval]
    rw [e]
    refine ⟨Memℒp.zero, fun N _ => ?_⟩
    simp
  | cons t L ih =>
    obtain ⟨K, hK0, hK1⟩ := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
    have htc := hs t (List.mem_cons_self _ _)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (htc.mono hWU)
    set B' : ℝ := max B 0 with hB'
    have hB0 : 0 ≤ B' := le_max_right _ _
    refine ⟨B' * CL + K, add_nonneg (mul_nonneg hB0 hCL) hK0, fun G hG => ?_⟩
    have hGV := hG t (List.mem_cons_self _ _)
    obtain ⟨hGt, hGb⟩ := hLp _ hGV
    obtain ⟨hrest, hrestb⟩ := hK1 G (fun s h => hG s (List.mem_cons_of_mem _ h))
    set g : PlaneCoord → ℝ := fun x => t.1 x * G t.2 (Φ x) with hg
    have hmeas : AEStronglyMeasurable t.1 (volume.restrict W) :=
      (htc.mono (subset_closure.trans hWU)).aestronglyMeasurable hW.measurableSet
    have hbound : ∀ᵐ x ∂(volume.restrict W), ‖g x‖ ≤ B' * ‖G t.2 (Φ x)‖ := by
      refine ae_restrict_of_forall_mem hW.measurableSet fun x hx => ?_
      simp only [hg, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB x (subset_closure hx)).trans (le_max_left _ _))
        (norm_nonneg _)
    have hgm : Memℒp g p (volume.restrict W) :=
      Memℒp.of_le_mul hGt (hmeas.mul hGt.aestronglyMeasurable) hbound
    have e : pEval Φ (t :: L) G = g + pEval Φ L G := by
      funext x
      simp [pEval, hg]
    rw [e]
    refine ⟨hgm.add hrest, fun N hN => ?_⟩
    have h0 : (eLpNorm (fun x => G t.2 (Φ x)) p (volume.restrict W)).toReal ≤ CL * N := by
      have h' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGV.eLpNorm_ne_top) hGb
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCL] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left (hN t (List.mem_cons_self _ _)) hCL)
    have h1 : (eLpNorm g p (volume.restrict W)).toReal ≤ B' * (CL * N) := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbound p
      have h' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGt.eLpNorm_ne_top) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0] at h'
      exact h'.trans (mul_le_mul_of_nonneg_left h0 hB0)
    have h2 := hrestb N (fun s h => hN s (List.mem_cons_of_mem _ h))
    have h3 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hgm.eLpNorm_ne_top, hrest.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hgm.aestronglyMeasurable hrest.aestronglyMeasurable hp)
    rw [ENNReal.toReal_add hgm.eLpNorm_ne_top hrest.eLpNorm_ne_top] at h3
    rw [add_mul, mul_assoc]
    exact h3.trans (add_le_add h1 h2)

/-- The chart norm is the norm of any weak jet. -/
private theorem pNorm {W : Set PlaneCoord} (hW : IsOpen W) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet W k p f G) :
    chartSobolevNorm W k p f = (chartJetNormPow W k p G ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae W hW k p f G hG]

/-- Pullback by a smooth coordinate change is bounded on the chart Sobolev spaces. -/
theorem pullback :
    ∀ (ι : Type) [Fintype ι] (U V : Set PlaneCoord), IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      HasSmoothChartInverse U Φ →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∃ V' : Set PlaneCoord, IsOpen V' ∧ IsChartRelCompact V' V ∧
        Set.MapsTo Φ (closure W) V' ∧
        ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec V' k p f →
          IsChartSobolevVec W k p (fun x => f (Φ x)) ∧
          chartSobolevNormVec W k p (fun x => f (Φ x)) ≤ C * chartSobolevNormVec V' k p f := by
  intro ι _ U V hU hV Φ hΦ hmaps hinv k p hp W hW hWU
  obtain ⟨V', hV', hV'V, hWV'⟩ := pullbackDomain U V hV Φ (hΦ 0).continuousOn hmaps W hWU
  obtain ⟨CL, hCL, hLp⟩ := pullbackLpBound U V hU hV Φ hΦ hmaps hinv W hW hWU V' hV' hV'V
    hWV' p hp
  have hWsub : W ⊆ U := subset_closure.trans hWU.2
  have hΦW : ∀ r : ℕ, ContDiffOn ℝ r Φ W := fun r => (hΦ r).mono hWsub
  choose K hK0 hK1 using fun ab : ℕ × ℕ =>
    pBound hW hWU.1 hWU.2 hp.1.le Φ hCL.le hLp (pTerms Φ (chartDirectionWord ab))
      (fun t ht => (pSmooth hU hΦ _ t ht 0).continuousOn)
  have hKs : 0 ≤ ∑ ab ∈ chartMultiIndices k, K ab := Finset.sum_nonneg fun ab _ => hK0 ab
  have scalar : ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet V' k p f G →
      ∃ H : ℕ × ℕ → PlaneCoord → ℝ, HasChartWeakJet W k p (fun x => f (Φ x)) H ∧
        (chartJetNormPow W k p H ^ (1 / p.toReal)).toReal ≤
          (∑ ab ∈ chartMultiIndices k, K ab) *
            (chartJetNormPow V' k p G ^ (1 / p.toReal)).toReal := by
    intro f G hG
    have word : ∀ w : List PlaneCoord, w.length ≤ k →
        chartWeakDerivWord W w (fun x => f (Φ x)) (pEval Φ (pTerms Φ w) G) := by
      intro w
      induction w with
      | nil =>
        intro _
        have h0 : f =ᵐ[volume.restrict V'] G (0, 0) :=
          (hG (0, 0) (pbIndices.2 (by simp))).1
        have hz : (fun x => f x - G (0, 0) x) =ᵐ[volume.restrict V'] (0 : PlaneCoord → ℝ) := by
          filter_upwards [h0] with x hx
          simp [hx]
        have hm : Memℒp (fun x => f x - G (0, 0) x) p (volume.restrict V') :=
          Memℒp.zero.ae_eq hz.symm
        obtain ⟨hm', hb⟩ := hLp _ hm
        rw [eLpNorm_congr_ae hz, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
          eLpNorm_eq_zero_iff hm'.aestronglyMeasurable (zero_lt_one.trans hp.1).ne'] at hb
        show (fun x => f (Φ x)) =ᵐ[volume.restrict W] pEval Φ (pTerms Φ []) G
        filter_upwards [hb] with x hx
        have hx' : f (Φ x) = G (0, 0) (Φ x) := sub_eq_zero.1 hx
        simp [pEval, pTerms, hx']
      | cons v w ih =>
        intro hl
        rw [List.length_cons] at hl
        refine ⟨pEval Φ (pTerms Φ w) G, ih (by omega), ?_⟩
        show chartWeakDeriv W v (pEval Φ (pTerms Φ w) G) (pEval Φ (pStep Φ v (pTerms Φ w)) G)
        refine pWeak hW (pTerms Φ w) (pSmooth hW hΦW w) fun t ht => ?_
        have ho : t.2.1 + t.2.2 + 1 ≤ k := by
          have := pOrder Φ w t ht
          omega
        set g : Fin 2 → PlaneCoord → ℝ :=
          ![G (t.2.1 + 1, t.2.2), G (t.2.1, t.2.2 + 1)] with hg
        have hpart := pbPartials hV' hp hG t.2.1 t.2.2 ho
        have hm : ∀ m : ℕ × ℕ, m.1 + m.2 ≤ k → Memℒp (G m) p (volume.restrict V') :=
          fun m h => (hG m (pbIndices.2 h)).2
        have res := weakPullback U V hU hV Φ hΦ hmaps hinv W hW hWU V' hV' hV'V hWV' p hp
          (G t.2) g (hm t.2 (by omega)) (fun i => by
            fin_cases i
            · exact ⟨hpart.1, hm (t.2.1 + 1, t.2.2) (show t.2.1 + 1 + t.2.2 ≤ k by omega)⟩
            · exact ⟨hpart.2, hm (t.2.1, t.2.2 + 1) (show t.2.1 + (t.2.2 + 1) ≤ k by omega)⟩) v
        simpa only [Fin.sum_univ_two, hg, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons] using res
    set H : ℕ × ℕ → PlaneCoord → ℝ :=
      fun ab => pEval Φ (pTerms Φ (chartDirectionWord ab)) G with hH
    have hlen : ∀ ab : ℕ × ℕ, (chartDirectionWord ab).length = ab.1 + ab.2 := fun ab => by
      simp [chartDirectionWord]
    have hmem : ∀ ab ∈ chartMultiIndices k, ∀ t ∈ pTerms Φ (chartDirectionWord ab),
        t.2 ∈ chartMultiIndices k := by
      intro ab hab t ht
      have h := pOrder Φ _ t ht
      rw [hlen] at h
      exact pbIndices.2 (h.trans (pbIndices.1 hab))
    have hGm : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) p (volume.restrict V') :=
      fun ab hab => (hG ab hab).2
    have hHm : ∀ ab ∈ chartMultiIndices k, Memℒp (H ab) p (volume.restrict W) :=
      fun ab hab => (hK1 ab G fun t ht => hGm t.2 (hmem ab hab t ht)).1
    refine ⟨H, fun ab hab => ⟨word _ ((hlen ab).le.trans (pbIndices.1 hab)), hHm ab hab⟩, ?_⟩
    refine (jetNormBounds W hW k p hp H hHm).2.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ab hab => ?_
    exact (hK1 ab G fun t ht => hGm t.2 (hmem ab hab t ht)).2 _ fun t ht =>
      (jetNormBounds V' hV' k p hp G hGm).1 t.2 (hmem ab hab t ht)
  refine ⟨(∑ ab ∈ chartMultiIndices k, K ab) + 1, by linarith, V', hV', hV'V, hWV',
    fun f hf => ?_⟩
  choose G hG using hf
  choose H hH hHb using fun i : ι => scalar (fun x => f x i) (G i) (hG i)
  refine ⟨fun i => ⟨H i, hH i⟩, ?_⟩
  unfold chartSobolevNormVec
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pNorm hW (hH i), pNorm hV' (hG i)]
  exact (hHb i).trans (mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg)

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
