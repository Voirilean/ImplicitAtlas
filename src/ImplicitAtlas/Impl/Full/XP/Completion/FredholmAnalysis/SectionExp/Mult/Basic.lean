import Mathlib
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Critical.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Limit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Supercritical.Basic

/-!
# Global product estimate `W^{j,p} × W^{j,p} → W^{j,p}` for sections, `j p > 2`

For every chart `a` the closure of the core has two nested thickenings `V a ⊂⊂ U a ⊂⊂ target a`.
The norms of sections on `U a` are bounded by the global norm (`reframe_bound` applied to the
atlas with enlarged cores), and on `V a ⊂⊂ U a` the product is estimated by the weak Leibniz rule,
Hölder's inequality and the chart embeddings.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.SectionAtlas
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.LocalTargets
  (sectionsLocalOnTargets)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeLocal
  (reframe_ae)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.ReframeBound
  (reframe_bound)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart (localChartAnalysis)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product
open MeasureTheory Set
open scoped ENNReal

/-! ### Uniform bounds on relatively compact open subsets of the chart targets -/

theorem local_bound {Surf A ι : Type} [TopologicalSpace Surf] [Fintype A] [Fintype ι]
    [DecidableEq ι] (S : ChartSystem Surf A) (T : BundleCocycle S ι)
    (hS : SmoothNormalizedAtlas S T) (j : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (U : A → Set PlaneCoord) (hU : ∀ a, IsOpen (U a))
    (hUrel : ∀ a, IsChartRelCompact (U a) (S.chart a).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ sobolevSections S T j p, ∀ (a : A) (i : ι),
      IsChartSobolev (U a) j p (fun y => s a y i) ∧
      chartSobolevNorm (U a) j p (fun y => s a y i) ≤ C * sobolevNorm S j p s := by
  have hrel : ∀ a, IsChartRelCompact (S.core a ∪ U a) (S.chart a).target := by
    intro a
    have h1 := S.relCompact_core a
    have h2 := hUrel a
    constructor
    · rw [closure_union]
      exact h1.1.union h2.1
    · rw [closure_union]
      exact union_subset h1.2 h2.2
  let R : ChartSystem Surf A :=
    { chart := S.chart
      isOpen_target := S.isOpen_target
      cover := S.cover
      core := fun a => S.core a ∪ U a
      isOpen_core := fun a => (S.isOpen_core a).union (hU a)
      relCompact_core := hrel
      core_cover := fun x => by
        obtain ⟨a, h, hx⟩ := S.core_cover x
        exact ⟨a, h, Or.inl hx⟩
      regularity := S.regularity
      contDiffOn_change := S.contDiffOn_change }
  let T' : BundleCocycle R ι :=
    { trans := T.trans
      trans_self := T.trans_self
      trans_comp := T.trans_comp
      contDiffOn_trans := T.contDiffOn_trans }
  have hR : SmoothNormalizedAtlas R T' := hS
  have hJ : JointlySmooth T T' T.trans T.trans := by
    have hc : ∀ a : A ⊕ A, unionChart S R a = S.chart (Sum.elim id id a) := by
      rintro (a | a) <;> rfl
    have hg : ∀ a b : A ⊕ A, unionMatrix T T' T.trans T.trans a b =
        T.trans (Sum.elim id id a) (Sum.elim id id b) := by
      rintro (a | a) (b | b) <;> rfl
    unfold JointlySmooth
    dsimp only
    refine ⟨fun a b r => ?_, fun a b x ha hb => ?_, fun a b d x ha hb hd => ?_⟩
    · rw [hc, hc, hg]
      exact ⟨(hS.2 _ _).1 r, (hS.2 _ _).2 r⟩
    · rw [hc] at ha hb
      rw [hg, hg, T.trans_comp _ _ _ x ha hb ha, T.trans_self _ x ha]
    · rw [hc] at ha hb hd
      rw [hg, hg, hg, T.trans_comp _ _ _ x ha hb hd]
  obtain ⟨C, hC, hb⟩ := reframe_bound S R T T' hS hR T.trans T.trans hJ j p hp
  refine ⟨C, hC, fun s hs a i => ?_⟩
  have hloc : IsChartSobolevVec (R.core a) j p (s a) := fun i =>
    sectionsLocalOnTargets S T hS j p hp hs a i (R.core a) (R.isOpen_core a) (hrel a)
  have hae : reframe R T.trans (chooseChart S) s a =ᵐ[volume.restrict (R.core a)] s a := by
    have h := reframe_ae S R T T' hS hR T.trans T.trans hJ (chooseChart S) hs.1 a a
    have hsub : R.core a ⊆ ((R.chart a).symm.trans (S.chart a)).source := by
      intro z hz
      rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
      have hzt : z ∈ (S.chart a).target := (hrel a).2 (subset_closure hz)
      exact ⟨hzt, (S.chart a).map_target hzt⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h,
      ae_restrict_mem (R.isOpen_core a).measurableSet] with z hz hzc
    have hzt : z ∈ (S.chart a).target := (hrel a).2 (subset_closure hzc)
    rw [hz]
    show (T.trans a a ((S.chart a).symm z)).mulVec (s a (S.chart a ((S.chart a).symm z))) = s a z
    rw [(S.chart a).right_inv hzt, T.trans_self a _ ((S.chart a).map_target hzt),
      Matrix.one_mulVec]
  have hvec : chartSobolevNormVec (R.core a) j p (s a) =
      chartSobolevNormVec (R.core a) j p (reframe R T.trans (chooseChart S) s a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (chartCalculus.1 (R.core a) (R.isOpen_core a) j p hp _ _
      (hae.symm.mono fun z hz => congrFun hz i) (hloc i)).2.2
  have hnorm : chartSobolevNormVec (R.core a) j p (s a) ≤ C * sobolevNorm S j p s := by
    rw [hvec]
    refine le_trans ?_ (hb (chooseChart S) s hs)
    exact Finset.single_le_sum (f := fun a =>
      chartSobolevNormVec (R.core a) j p (reframe R T.trans (chooseChart S) s a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
  have hsub : U a ⊆ R.core a := subset_union_right
  refine ⟨isChartSobolevVec_restrict (R.core a) (U a) (hU a) hsub j p hloc i, ?_⟩
  refine (chartSobolevNorm_restrict hsub (hloc i)).trans (le_trans ?_ hnorm)
  exact Finset.single_le_sum (f := fun i => chartSobolevNorm (R.core a) j p fun x => s a x i)
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

/-! ### Bounds for the derivatives of one factor -/

theorem jet_eLpNorm_le {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : V ⊆ U) {j : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U j p f G) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices j) :
    eLpNorm (G ab) p (volume.restrict V) ≤ ENNReal.ofReal (chartSobolevNorm U j p f) := by
  have hmem : ∀ c ∈ chartMultiIndices j, Memℒp (G c) p (volume.restrict U) :=
    fun c hc => (hG c hc).2
  have h1 := (jetNormBounds U hU j p hp G hmem).1 ab hab
  have h2 : chartSobolevNorm U j p f = (chartJetNormPow U j p G ^ (1 / p.toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU j p f G hG]
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hVU le_rfl)).trans ?_
  rw [h2]
  exact (ENNReal.le_ofReal_iff_toReal_le (hmem ab hab).eLpNorm_ne_top ENNReal.toReal_nonneg).2 h1

theorem sup_bound {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (j : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hc : ChartSobolevPointwiseCondition j 0 p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, IsChartSobolev U j p f →
      eLpNorm f ∞ (volume.restrict V) ≤ ENNReal.ofReal (C * chartSobolevNorm U j p f) := by
  have hA := localChartAnalysis
  obtain ⟨C, hC, hbound⟩ := (hA.2.2.2.1 U hU j p hp).2.2 0 hc V hV hVU
  refine ⟨C, hC, fun f hf => ?_⟩
  obtain ⟨F, hF, hfF⟩ := hA.2.2.2.2 U hU j 0 p hp hc f hf
  obtain ⟨hFs, -, hn⟩ := chartCalculus.1 U hU j p hp f F hfF hf
  have hsub : V ⊆ U := subset_closure.trans hVU.2
  have hfFV : f =ᵐ[volume.restrict V] F := ae_restrict_of_ae_restrict_of_subset hsub hfF
  rw [eLpNorm_congr_ae hfFV, eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
  rw [hn]
  exact (hbound F hFs hF x (subset_closure hx)).1

theorem finite_bound {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (j m : ℕ) (hm : m + 1 ≤ j) (p q : ℝ≥0∞)
    (hp : IsSobolevExponent p) (hpq : p ≤ q) (hq : q < ∞)
    (hemb : 1 / p.toReal - ((j : ℝ) - m) / 2 ≤ 1 / q.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet U j p f G → ∀ ab : ℕ × ℕ, ab.1 + ab.2 = m →
      eLpNorm (G ab) q (volume.restrict V) ≤ ENNReal.ofReal (C * chartSobolevNorm U j p f) := by
  have memm : ∀ ab : ℕ × ℕ, ab.1 + ab.2 = m → ab ∈ chartMultiIndices m := by
    intro ab h
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have memj : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ j → ab ∈ chartMultiIndices j := by
    intro ab h
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  rcases lt_trichotomy (((j : ℝ) - m) * p.toReal) 2 with h | h | h
  · have hpr : 1 < p.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne).2 hp.1
      simpa using this
    have hjm : j = m + 1 := by
      by_contra hne
      have h2 : m + 2 ≤ j := by omega
      have h3 : ((m : ℝ) + 2) ≤ j := by exact_mod_cast h2
      have h4 : (2 : ℝ) * p.toReal ≤ ((j : ℝ) - m) * p.toReal :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hjm' : (j : ℝ) - m = 1 := by
      rw [hjm]
      push_cast
      ring
    rw [hjm', one_mul] at h
    rw [hjm'] at hemb
    obtain ⟨C, hC, hs⟩ := Embedding.Subcritical.weakJetStepSubcritical U V hU hV hVU p q hp hpq
      hq h hemb
    refine ⟨C * 3, by positivity, fun f G hG ab hab => ?_⟩
    have h1 := hs j f G hG ab.1 ab.2 (by omega)
    refine h1.trans ?_
    have b1 := jet_eLpNorm_le hU Subset.rfl hp hG (ab.1, ab.2) (memj _ (by dsimp; omega))
    have b2 := jet_eLpNorm_le hU Subset.rfl hp hG (ab.1 + 1, ab.2) (memj _ (by dsimp; omega))
    have b3 := jet_eLpNorm_le hU Subset.rfl hp hG (ab.1, ab.2 + 1) (memj _ (by dsimp; omega))
    refine (mul_le_mul_left' (add_le_add (add_le_add b1 b2) b3) _).trans (le_of_eq ?_)
    have hN : 0 ≤ chartSobolevNorm U j p f := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_add hN hN, ← ENNReal.ofReal_add (add_nonneg hN hN) hN,
      ← ENNReal.ofReal_mul hC.le]
    congr 1
    ring
  · obtain ⟨C, hC, hb⟩ := Embedding.Critical.chartSobolevEmbedLqCritical U V hU hV hVU j m p q
      hp hpq hq h
    exact ⟨C, hC, fun f G hG ab hab => hb f G hG ab (memm ab hab)⟩
  · obtain ⟨C, hC, hb⟩ := Embedding.Supercritical.chartSobolevEmbedLqSupercritical U V hU hV hVU
      j m p q hp hpq hq h
    exact ⟨C, hC, fun f G hG ab hab => hb f G hG ab (memm ab hab)⟩

/-! ### Hölder exponents for two factors carrying `a` and `b` derivatives -/

def expo (p : ℝ≥0∞) (a b : ℕ) : Fin 2 → ℝ≥0∞ :=
  if a = 0 then ![∞, p]
  else if b = 0 then ![p, ∞]
  else ![ENNReal.ofReal (p.toReal * ((a : ℝ) + b) / a),
    ENNReal.ofReal (p.toReal * ((a : ℝ) + b) / b)]

theorem expo_ge {p : ℝ≥0∞} (hp : IsSobolevExponent p) (a b : ℕ) (i : Fin 2) :
    p ≤ expo p a b i := by
  have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  unfold expo
  split_ifs with ha hb
  · fin_cases i <;> simp
  · fin_cases i <;> simp
  · have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    have key : ∀ c : ℝ, 0 < c → c ≤ (a : ℝ) + b →
        p ≤ ENNReal.ofReal (p.toReal * ((a : ℝ) + b) / c) := by
      intro c hc hle
      conv_lhs => rw [← ENNReal.ofReal_toReal hp.2.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left hle hpr
    fin_cases i
    · exact key a ha' (by linarith)
    · exact key b hb' (by linarith)

theorem expo_sum {p : ℝ≥0∞} (hp : IsSobolevExponent p) (a b : ℕ) :
    ∑ i, 1 / (expo p a b i).toReal = 1 / p.toReal := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_trans zero_lt_one hp.1)) hp.2.ne
  rw [Fin.sum_univ_two]
  unfold expo
  split_ifs with ha hb
  · simp
  · simp
  · have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have : (a : ℝ) + b ≠ 0 := by positivity
    field_simp
    ring

/-- The bound needed for a factor carrying `m` derivatives and integrated with exponent `q`. -/
def Bound (U V : Set PlaneCoord) (j : ℕ) (p : ℝ≥0∞) (m : ℕ) (q : ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
    HasChartWeakJet U j p f G → ∀ ab : ℕ × ℕ, ab.1 + ab.2 = m →
    eLpNorm (G ab) q (volume.restrict V) ≤ ENNReal.ofReal (C * chartSobolevNorm U j p f)

theorem Bound.mono {U V : Set PlaneCoord} {j : ℕ} {p : ℝ≥0∞} {m : ℕ} {q : ℝ≥0∞} {C D : ℝ}
    (h : Bound U V j p m q C) (hCD : C ≤ D) : Bound U V j p m q D := fun f G hG ab hab =>
  (h f G hG ab hab).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCD ENNReal.toReal_nonneg))

theorem two_factor {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (j : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hc : ChartSobolevPointwiseCondition j 0 p) (a b : ℕ) (hab : a + b ≤ j) :
    ∃ C : ℝ, 0 < C ∧ Bound U V j p a (expo p a b 0) C ∧ Bound U V j p b (expo p a b 1) C := by
  have hsub : V ⊆ U := subset_closure.trans hVU.2
  obtain ⟨Cs, hCs, hs⟩ := sup_bound hU hV hVU j p hp hc
  have memj : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ j → ab ∈ chartMultiIndices j := by
    intro ab h
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have top : Bound U V j p 0 ∞ Cs := by
    intro f G hG ab hab0
    have hab' : ab = (0, 0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    subst hab'
    have h0 : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) (memj _ (by simp))).1
    rw [← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub h0)]
    exact hs f ⟨G, hG⟩
  have low : ∀ m, m ≤ j → Bound U V j p m p 1 := by
    intro m hm f G hG ab habm
    rw [one_mul]
    exact jet_eLpNorm_le hU hsub hp hG ab (memj ab (by omega))
  by_cases ha : a = 0
  · have e : expo p a b = ![∞, p] := by rw [expo, if_pos ha]
    rw [e, ha]
    refine ⟨Cs + 1, by positivity, ?_, ?_⟩
    · exact top.mono (by linarith)
    · exact (low b (by omega)).mono (by linarith)
  by_cases hb : b = 0
  · have e : expo p a b = ![p, ∞] := by rw [expo, if_neg ha, if_pos hb]
    rw [e, hb]
    refine ⟨Cs + 1, by positivity, ?_, ?_⟩
    · exact (low a (by omega)).mono (by linarith)
    · exact top.mono (by linarith)
  have hpr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne).2 hp.1
    simpa using this
  have finite : ∀ c d : ℕ, c ≠ 0 → d ≠ 0 → c + d ≤ j →
      ∃ C : ℝ, 0 < C ∧ Bound U V j p c (ENNReal.ofReal (p.toReal * ((c : ℝ) + d) / c)) C := by
    intro c d hc0 hd0 hcd
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast Nat.pos_of_ne_zero hc0
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have hcj : (c : ℝ) + d ≤ j := by exact_mod_cast hcd
    have hcpos : (0 : ℝ) < c := by linarith
    have hq : p ≤ ENNReal.ofReal (p.toReal * ((c : ℝ) + d) / c) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hp.2.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hcpos]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hemb : 1 / p.toReal - ((j : ℝ) - c) / 2 ≤
        1 / (ENNReal.ofReal (p.toReal * ((c : ℝ) + d) / c)).toReal := by
      rw [ENNReal.toReal_ofReal (by positivity), one_div_div]
      have hs0 : (0 : ℝ) < p.toReal * ((c : ℝ) + d) := by positivity
      have h2 : (2 : ℝ) ≤ p.toReal * ((c : ℝ) + d) := by
        have : (1 : ℝ) * 2 ≤ p.toReal * ((c : ℝ) + d) :=
          mul_le_mul hpr.le (by linarith) (by norm_num) (by linarith)
        linarith
      have e : 1 / p.toReal = c / (p.toReal * ((c : ℝ) + d)) + d / (p.toReal * ((c : ℝ) + d)) := by
        have : (c : ℝ) + d ≠ 0 := by positivity
        have : p.toReal ≠ 0 := by positivity
        field_simp
      have h3 : (d : ℝ) / (p.toReal * ((c : ℝ) + d)) ≤ d / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
      rw [e]
      linarith
    obtain ⟨C, hC, hb⟩ := finite_bound hU hV hVU j c (by omega) p _ hp hq ENNReal.ofReal_lt_top
      hemb
    exact ⟨C, hC, hb⟩
  obtain ⟨C1, hC1, h1⟩ := finite a b ha hb hab
  obtain ⟨C2, hC2, h2⟩ := finite b a hb ha (by omega)
  have e : expo p a b = ![ENNReal.ofReal (p.toReal * ((a : ℝ) + b) / a),
      ENNReal.ofReal (p.toReal * ((a : ℝ) + b) / b)] := by rw [expo, if_neg ha, if_neg hb]
  rw [e]
  refine ⟨C1 + C2, by positivity, h1.mono (by linarith), ?_⟩
  rw [add_comm (a : ℝ)]
  exact h2.mono (by linarith)

/-! ### The product estimate on a relatively compact open subset -/

theorem product_local {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (j : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hc : ChartSobolevPointwiseCondition j 0 p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : PlaneCoord → ℝ, IsChartSobolev U j p f → IsChartSobolev U j p g →
      IsChartSobolev V j p (fun y => f y * g y) ∧
      chartSobolevNorm V j p (fun y => f y * g y) ≤
        C * chartSobolevNorm U j p f * chartSobolevNorm U j p g := by
  have hsub : V ⊆ U := subset_closure.trans hVU.2
  have hfac : ∀ a b : ℕ, ∃ C : ℝ, 0 < C ∧ (a + b ≤ j →
      Bound U V j p a (expo p a b 0) C ∧ Bound U V j p b (expo p a b 1) C) := by
    intro a b
    by_cases hab : a + b ≤ j
    · obtain ⟨C, hC, h⟩ := two_factor hU hV hVU j p hp hc a b hab
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (hab h).elim⟩
  choose C hC hCb using hfac
  set K : ℝ := ∑ a ∈ Finset.range (j + 1), ∑ b ∈ Finset.range (j + 1), C a b with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => (hC a b).le
  have hCK : ∀ a b, a + b ≤ j → C a b ≤ K := by
    intro a b hab
    have h1 : C a b ≤ ∑ b ∈ Finset.range (j + 1), C a b :=
      Finset.single_le_sum (f := fun b => C a b) (fun b _ => (hC a b).le)
        (Finset.mem_range.2 (by omega))
    exact h1.trans (Finset.single_le_sum
      (f := fun a => ∑ b ∈ Finset.range (j + 1), C a b)
      (fun a _ => Finset.sum_nonneg fun b _ => (hC a b).le) (Finset.mem_range.2 (by omega)))
  refine ⟨(chartMultiIndices j).card * ((2 : ℝ) ^ j * K ^ 2), by positivity, fun f g hf hg => ?_⟩
  obtain ⟨G0, hG0⟩ := hf
  obtain ⟨G1, hG1⟩ := hg
  have hNf : 0 ≤ chartSobolevNorm U j p f := ENNReal.toReal_nonneg
  have hNg : 0 ≤ chartSobolevNorm U j p g := ENNReal.toReal_nonneg
  set G : Fin 2 → (ℕ × ℕ → PlaneCoord → ℝ) := ![G0, G1] with hGdef
  have hG : ∀ i : Fin 2, HasChartWeakJet U j p (![f, g] i) (G i) :=
    Fin.forall_fin_two.2 ⟨hG0, hG1⟩
  set q : (Fin 2 → ℕ × ℕ) → Fin 2 → ℝ≥0∞ :=
    fun ω => expo p ((ω 0).1 + (ω 0).2) ((ω 1).1 + (ω 1).2) with hqdef
  have memj : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ j → ab ∈ chartMultiIndices j := by
    intro ab h
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have main : ∀ α ∈ chartMultiIndices j,
      chartWeakDerivMulti V α (fun y => f y * g y) (Leibniz.multiLeibnizJet 2 G α) ∧
      Memℒp (Leibniz.multiLeibnizJet 2 G α) p (volume.restrict V) ∧
      (eLpNorm (Leibniz.multiLeibnizJet 2 G α) p (volume.restrict V)).toReal ≤
        (2 : ℝ) ^ j * K ^ 2 * chartSobolevNorm U j p f * chartSobolevNorm U j p g := by
    intro α hα
    have hαj : α.1 + α.2 ≤ j := by
      simp only [chartMultiIndices, Finset.mem_filter] at hα
      exact hα.2
    have alloc : ∀ ω : Fin 2 → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
        ((ω 0).1 + (ω 0).2) + ((ω 1).1 + (ω 1).2) ≤ j := by
      intro ω h1 h2
      rw [Fin.sum_univ_two] at h1 h2
      omega
    have bnd : ∀ ω : Fin 2 → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
        ∀ i : Fin 2, eLpNorm (G i (ω i)) (q ω i) (volume.restrict V) ≤
          (![ENNReal.ofReal (K * chartSobolevNorm U j p f),
            ENNReal.ofReal (K * chartSobolevNorm U j p g)] : Fin 2 → ℝ≥0∞) i := by
      intro ω h1 h2
      have h := alloc ω h1 h2
      have hb := hCb _ _ h
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact (hb.1.mono (hCK _ _ h)) f G0 hG0 (ω 0) rfl
      · exact (hb.2.mono (hCK _ _ h)) g G1 hG1 (ω 1) rfl
    have hq : Leibniz.AllocatedHolder V 2 p G α q := by
      intro ω h1 h2
      have h := alloc ω h1 h2
      refine ⟨fun i => expo_ge hp _ _ i, expo_sum hp _ _, fun i => ⟨?_, ?_⟩⟩
      · have hi : (ω i).1 + (ω i).2 ≤ j := by
          revert i
          exact Fin.forall_fin_two.2 ⟨by omega, by omega⟩
        exact ((hG i (ω i) (memj _ hi)).2.mono_measure
          (Measure.restrict_mono hsub le_rfl)).aestronglyMeasurable
      · refine (bnd ω h1 h2 i).trans_lt ?_
        revert i
        exact Fin.forall_fin_two.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
    obtain ⟨hw, hn⟩ := Leibniz.chartWeakLeibnizMultiAllocated U V hU hV hVU 2 two_pos p hp
      (fun _ => j) ![f, g] G hG α (fun _ => hαj) q hq
    have hprod : (fun y => ∏ i : Fin 2, (![f, g] : Fin 2 → PlaneCoord → ℝ) i y) =
        fun y => f y * g y := by
      funext y
      rw [Fin.prod_univ_two]
      rfl
    rw [hprod] at hw
    refine ⟨hw, (Leibniz.allocatedJetNorm V 2 p hp G α q hq).1, ?_⟩
    have h := hn _ bnd
    rw [Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
    rw [← ENNReal.ofReal_mul (mul_nonneg hK0 hNf), ← ENNReal.ofReal_mul (by positivity)] at h
    have h' := ENNReal.toReal_le_of_le_ofReal (by positivity) h
    refine h'.trans ?_
    have h2 : ((2 : ℕ) : ℝ) ^ (α.1 + α.2) ≤ (2 : ℝ) ^ j := by
      exact_mod_cast Nat.pow_le_pow_right two_pos hαj
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
    ring
  have hJ : HasChartWeakJet V j p (fun y => f y * g y) (Leibniz.multiLeibnizJet 2 G) :=
    fun α hα => ⟨(main α hα).1, (main α hα).2.1⟩
  refine ⟨⟨_, hJ⟩, ?_⟩
  have h2 : chartSobolevNorm V j p (fun y => f y * g y) =
      (chartJetNormPow V j p (Leibniz.multiLeibnizJet 2 G) ^ (1 / p.toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae V hV j p _ _ hJ]
  rw [h2]
  refine ((jetNormBounds V hV j p hp _ (fun α hα => (hJ α hα).2)).2).trans ?_
  refine (Finset.sum_le_sum fun α hα => (main α hα).2.2).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### The global estimate -/

theorem mult_bound :
    ∀ (Surf : Type) [TopologicalSpace Surf] [T2Space Surf] [CompactSpace Surf]
      (A κ ρ : Type) [Fintype A] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]
      (S : ChartSystem Surf A) (R : BundleCocycle S ρ), SmoothNormalizedAtlas S R →
    ∀ (j : ℕ) (p : ℝ≥0∞), IsSobolevExponent p → ChartSobolevPointwiseCondition j 0 p →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : SectionFamily A κ) (t : SectionFamily A ρ),
      M ∈ sobolevSections S (ExpSections.coordBundle S κ) j p →
      t ∈ sobolevSections S R j p →
      ∀ (a : A) (c : κ) (d : ρ),
        IsChartSobolev (S.core a) j p (fun y => M a y c * t a y d) ∧
        chartSobolevNorm (S.core a) j p (fun y => M a y c * t a y d) ≤
          C * sobolevNorm S j p M * sobolevNorm S j p t := by
  intro Surf _ _ _ A κ ρ _ _ _ _ _ S R hS j p hp hc
  have thick : ∀ a : A, ∃ δ : ℝ, 0 < δ ∧
      Metric.cthickening δ (closure (S.core a)) ⊆ (S.chart a).target := fun a =>
    (S.relCompact_core a).1.exists_cthickening_subset_open (S.isOpen_target a)
      (S.relCompact_core a).2
  choose δ hδ hδs using thick
  set U : A → Set PlaneCoord := fun a => Metric.thickening (δ a) (closure (S.core a)) with hUdef
  set V : A → Set PlaneCoord := fun a => Metric.thickening (δ a / 2) (closure (S.core a))
    with hVdef
  have hU : ∀ a, IsOpen (U a) := fun a => Metric.isOpen_thickening
  have hV : ∀ a, IsOpen (V a) := fun a => Metric.isOpen_thickening
  have comp : ∀ (a : A) (r : ℝ),
      IsCompact (closure (Metric.thickening r (closure (S.core a)))) := fun a r =>
    ((S.relCompact_core a).1.cthickening (r := r)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening r _)
  have hUrel : ∀ a, IsChartRelCompact (U a) (S.chart a).target := fun a =>
    ⟨comp a _, (Metric.closure_thickening_subset_cthickening _ _).trans (hδs a)⟩
  have hVU : ∀ a, IsChartRelCompact (V a) (U a) := fun a =>
    ⟨comp a _, (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' (hδ a) (half_lt_self (hδ a)) _)⟩
  have hS' : SmoothNormalizedAtlas S (ExpSections.coordBundle S κ) :=
    ⟨hS.1, fun a b => ⟨(hS.2 a b).1, fun r => by
      show ContDiffOn ℝ r (fun _ => fun i j => (1 : Matrix κ κ ℝ) i j) _
      exact contDiffOn_const⟩⟩
  obtain ⟨C1, hC1, h1⟩ := local_bound S (ExpSections.coordBundle S κ) hS' j p hp U hU hUrel
  obtain ⟨C2, hC2, h2⟩ := local_bound S R hS j p hp U hU hUrel
  choose D hD hprod using fun a => product_local (hU a) (hV a) (hVU a) j p hp hc
  have hDsum : 0 ≤ ∑ a, D a := Finset.sum_nonneg fun a _ => hD a
  refine ⟨(∑ a, D a) * C1 * C2, mul_nonneg (mul_nonneg hDsum hC1.le) hC2.le,
    fun M t hM ht a c d => ?_⟩
  obtain ⟨hf, hfn⟩ := h1 M hM a c
  obtain ⟨hg, hgn⟩ := h2 t ht a d
  obtain ⟨hp1, hp2⟩ := hprod a _ _ hf hg
  have hsub : S.core a ⊆ V a :=
    subset_closure.trans (Metric.self_subset_thickening (half_pos (hδ a)) _)
  have hres : IsChartSobolevVec (S.core a) j p
      (fun y (_ : Fin 1) => M a y c * t a y d) :=
    isChartSobolevVec_restrict (V a) (S.core a) (S.isOpen_core a) hsub j p (fun _ => hp1)
  refine ⟨hres 0, ?_⟩
  refine (chartSobolevNorm_restrict hsub hp1).trans (hp2.trans ?_)
  have hDa : D a ≤ ∑ a, D a := Finset.single_le_sum (fun a _ => hD a) (Finset.mem_univ a)
  have hM0 : 0 ≤ sobolevNorm S j p M :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have ht0 : 0 ≤ sobolevNorm S j p t :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc D a * chartSobolevNorm (U a) j p (fun y => M a y c) *
        chartSobolevNorm (U a) j p (fun y => t a y d)
      ≤ (∑ a, D a) * (C1 * sobolevNorm S j p M) * (C2 * sobolevNorm S j p t) := by
        refine mul_le_mul (mul_le_mul hDa hfn ENNReal.toReal_nonneg hDsum) hgn
          ENNReal.toReal_nonneg (mul_nonneg hDsum (mul_nonneg hC1.le hM0))
    _ = (∑ a, D a) * C1 * C2 * sobolevNorm S j p M * sobolevNorm S j p t := by ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Mult

end
