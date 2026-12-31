import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

/-!
# Weak jets of scalar functions on the unit core disk

Estimates used for the core part of the composite defect (Pardon B.7.7): an `L²` bound for all
weak derivatives up to order `k` on the unit disk is stable under sums, multiplication by smooth
functions and differentiation (losing one order), and coefficients which depend smoothly on a
parameter and vanish at the parameter `0` have small derivatives.
-/

noncomputable section
open scoped ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open MeasureTheory Set Filter AN EL DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

theorem isOpen_unitDisk : IsOpen (disk 1) := Metric.isOpen_ball

theorem measurableSet_unitDisk : MeasurableSet (disk 1) := isOpen_unitDisk.measurableSet

theorem isFiniteMeasure_unitDisk : IsFiniteMeasure (volume.restrict (disk 1)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

/-- `f` has weak derivatives up to order `k` on the unit disk, each with squared `L²` norm at most
`R`. -/
def JetBound (k : ℕ) (f : PlaneCoord → ℝ) (R : ℝ) : Prop :=
  ∃ G : List (Fin 2) → PlaneCoord → Unit → ℝ,
    HasCovJet (disk 1) 0 k (fun x _ => f x) G ∧
    ∀ w : List (Fin 2), w.length ≤ k →
      Memℒp (fun x => G w x ()) 2 (volume.restrict (disk 1)) ∧
      ∫ x in disk 1, (G w x ()) ^ 2 ≤ R

theorem JetBound.nonneg {k f R} (h : JetBound k f R) : 0 ≤ R := by
  obtain ⟨G, _, hb⟩ := h
  exact (integral_nonneg fun x => sq_nonneg _).trans (hb [] (Nat.zero_le _)).2

theorem JetBound.mono {k f R S} (h : JetBound k f R) (hRS : R ≤ S) : JetBound k f S := by
  obtain ⟨G, hG, hb⟩ := h
  exact ⟨G, hG, fun w hw => ⟨(hb w hw).1, (hb w hw).2.trans hRS⟩⟩

theorem JetBound.mono_order {k l f R} (h : JetBound k f R) (hl : l ≤ k) : JetBound l f R := by
  obtain ⟨G, hG, hb⟩ := h
  exact ⟨G, fun w hw => hG w (hw.trans hl), fun w hw => hb w (hw.trans hl)⟩

theorem covWord_congr {ι : Type*} [Fintype ι] {U : Set PlaneCoord} {f₁ f₂ : PlaneCoord → ι → ℝ}
    (hf : f₁ =ᵐ[volume.restrict U] f₂) (w : List (Fin 2)) (g : PlaneCoord → ι → ℝ)
    (h : chartWeakCovWord U 0 w f₁ g) : chartWeakCovWord U 0 w f₂ g := by
  induction w generalizing g with
  | nil => exact hf.symm.trans h
  | cons d w ih =>
    obtain ⟨m, hm, hd⟩ := h
    exact ⟨m, ih m hm, hd⟩

theorem JetBound.congr {k f f' R} (h : JetBound k f R) (heq : EqOn f f' (disk 1)) :
    JetBound k f' R := by
  obtain ⟨G, hG, hb⟩ := h
  have hae : (fun x (_ : Unit) => f x) =ᵐ[volume.restrict (disk 1)] fun x _ => f' x := by
    filter_upwards [ae_restrict_mem measurableSet_unitDisk] with x hx
    funext _
    exact heq hx
  exact ⟨G, fun w hw => covWord_congr hae w _ (hG w hw), hb⟩

theorem JetBound.add {k f f' R S} (h : JetBound k f R) (h' : JetBound k f' S) :
    JetBound k (fun x => f x + f' x) (2 * R + 2 * S) := by
  obtain ⟨G, hG, hb⟩ := h
  obtain ⟨H, hH, hc⟩ := h'
  refine ⟨fun w x => G w x + H w x, ?_, fun w hw => ?_⟩
  · exact hasCovJet_add isOpen_unitDisk hG hH
  · have hG2 := (hb w hw).1
    have hH2 := (hc w hw).1
    have hsum : Memℒp (fun x => G w x () + H w x ()) 2 (volume.restrict (disk 1)) := hG2.add hH2
    refine ⟨hsum, ?_⟩
    show ∫ x in disk 1, (G w x () + H w x ()) ^ 2 ≤ 2 * R + 2 * S
    calc ∫ x in disk 1, (G w x () + H w x ()) ^ 2
        ≤ ∫ x in disk 1, (2 * (G w x ()) ^ 2 + 2 * (H w x ()) ^ 2) := by
          refine integral_mono hsum.integrable_sq
            ((hG2.integrable_sq.const_mul 2).add (hH2.integrable_sq.const_mul 2)) fun x => ?_
          change (G w x () + H w x ()) ^ 2 ≤ 2 * (G w x ()) ^ 2 + 2 * (H w x ()) ^ 2
          nlinarith [sq_nonneg (G w x () - H w x ())]
      _ = 2 * (∫ x in disk 1, (G w x ()) ^ 2) + 2 * ∫ x in disk 1, (H w x ()) ^ 2 := by
          rw [integral_add (hG2.integrable_sq.const_mul 2) (hH2.integrable_sq.const_mul 2),
            integral_mul_left, integral_mul_left]
      _ ≤ 2 * R + 2 * S := by
          have h1 := (hb w hw).2
          have h2 := (hc w hw).2
          linarith

theorem jetBound_const (k : ℕ) (c : ℝ) :
    JetBound k (fun _ => c) (c ^ 2 * (volume (disk 1)).toReal) := by
  haveI := isFiniteMeasure_unitDisk
  refine ⟨fun w => if w = [] then fun _ _ => c else 0, ?_, fun w _ => ?_⟩
  · exact hasCovJet_const isOpen_unitDisk (fun _ : Unit => c)
  · by_cases hw : w = []
    · have e : ∀ x, (if w = [] then (fun _ : PlaneCoord => fun _ : Unit => c) else 0) x () = c :=
        fun x => by rw [if_pos hw]
      simp only [e]
      refine ⟨memℒp_const c, ?_⟩
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    · have e : ∀ x, (if w = [] then (fun _ : PlaneCoord => fun _ : Unit => c) else 0) x () = 0 :=
        fun x => by rw [if_neg hw]; rfl
      simp only [e]
      refine ⟨Memℒp.zero', ?_⟩
      have h0 : ∫ _ in disk 1, (0:ℝ) ^ 2 = 0 := by simp
      rw [h0]
      positivity

theorem hasCovJet_finsetSum {α ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    (s : Finset α) (f : α → PlaneCoord → ι → ℝ) (G : α → List (Fin 2) → PlaneCoord → ι → ℝ)
    (h : ∀ a ∈ s, HasCovJet U 0 k (f a) (G a)) :
    HasCovJet U 0 k (fun x => ∑ a ∈ s, f a x) (fun w x => ∑ a ∈ s, G a w x) := by
  induction s using Finset.cons_induction with
  | empty =>
    have h0 := hasCovJet_const (k := k) hU (0 : ι → ℝ)
    simp only [Finset.sum_empty]
    intro w hw
    have := h0 w hw
    by_cases hw0 : w = []
    · simp only [if_pos hw0] at this
      exact this
    · simp only [if_neg hw0] at this
      exact this
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact hasCovJet_add hU (h a (Finset.mem_cons_self _ _))
      (ih fun b hb => h b (Finset.mem_cons_of_mem hb))

theorem JetBound.sum {α : Type*} {k : ℕ} (s : Finset α) (f : α → PlaneCoord → ℝ) (R : α → ℝ)
    (h : ∀ a ∈ s, JetBound k (f a) (R a)) :
    JetBound k (fun x => ∑ a ∈ s, f a x) (s.card * ∑ a ∈ s, R a) := by
  classical
  unfold JetBound at h
  choose! G hG hb using h
  refine ⟨fun w x => ∑ a ∈ s, G a w x, ?_, fun w hw => ?_⟩
  · have e : (fun x (_ : Unit) => ∑ a ∈ s, f a x) =
        fun x => ∑ a ∈ s, (fun _ : Unit => f a x) := by
      funext x u
      rw [Finset.sum_apply]
    rw [e]
    exact hasCovJet_finsetSum isOpen_unitDisk s (fun a x (_ : Unit) => f a x) G hG
  · have hm : ∀ a ∈ s, Memℒp (fun x => G a w x ()) 2 (volume.restrict (disk 1)) :=
      fun a ha => (hb a ha w hw).1
    simp only [Finset.sum_apply]
    have hsum : Memℒp (fun x => ∑ a ∈ s, G a w x ()) 2 (volume.restrict (disk 1)) :=
      memℒp_finset_sum s hm
    refine ⟨hsum, ?_⟩
    calc ∫ x in disk 1, (∑ a ∈ s, G a w x ()) ^ 2
        ≤ ∫ x in disk 1, (s.card : ℝ) * ∑ a ∈ s, (G a w x ()) ^ 2 := by
          refine integral_mono hsum.integrable_sq
            ((integrable_finset_sum s fun a ha => (hm a ha).integrable_sq).const_mul _) fun x => ?_
          exact sum_sq_le_card_mul_sum_sq s (fun a => G a w x ())
      _ = (s.card : ℝ) * ∑ a ∈ s, ∫ x in disk 1, (G a w x ()) ^ 2 := by
          rw [integral_mul_left, integral_finset_sum s fun a ha => (hm a ha).integrable_sq]
      _ ≤ (s.card : ℝ) * ∑ a ∈ s, R a :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => (hb a ha w hw).2)
            (Nat.cast_nonneg _)

theorem wordSplits_length : ∀ w : List (Fin 2), (wordSplits w).length = 2 ^ w.length
  | [] => rfl
  | d :: w => by
    have h : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (L.flatMap fun p => [(d :: p.1, p.2), (p.1, d :: p.2)]).length = 2 * L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    rw [wordSplits, h, wordSplits_length w, List.length_cons, pow_succ']

theorem memℒp_listSum {α : Type*} (l : List α) (f : α → PlaneCoord → ℝ) {μ : Measure PlaneCoord}
    (hf : ∀ a ∈ l, Memℒp (f a) 2 μ) : Memℒp (fun x => (l.map fun a => f a x).sum) 2 μ := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Memℒp.zero'
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a (List.mem_cons_self _ _)).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

theorem integral_listSum_le {α : Type*} (l : List α) (f : α → PlaneCoord → ℝ) (B : ℝ)
    {μ : Measure PlaneCoord} (hi : ∀ a ∈ l, Integrable (f a) μ) (hb : ∀ a ∈ l, ∫ x, f a x ∂μ ≤ B) :
    Integrable (fun x => (l.map fun a => f a x).sum) μ ∧
      ∫ x, (l.map fun a => f a x).sum ∂μ ≤ l.length * B := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨integrable_zero _ _ _, by simp⟩
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (fun b hb' => hi b (List.mem_cons_of_mem _ hb'))
      (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    have ha := hi a (List.mem_cons_self _ _)
    have hab := hb a (List.mem_cons_self _ _)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨ha.add h1, ?_⟩
    rw [integral_add ha h1]
    linarith

theorem JetBound.mul_smooth {k : ℕ} {f a : PlaneCoord → ℝ} {R δ : ℝ} (h : JetBound k f R)
    (ha : ContDiffOn ℝ ∞ a (disk 1))
    (hδ : ∀ w : List (Fin 2), w.length ≤ k → ∀ x ∈ disk 1, |dirDerivWord w a x| ≤ δ) :
    JetBound k (fun x => a x * f x) ((4:ℝ) ^ k * δ ^ 2 * R) := by
  have hR := h.nonneg
  obtain ⟨G, hG, hb⟩ := h
  refine ⟨leibnizJet a G, ?_, fun w hw => ?_⟩
  · exact hasCovJet_smul_smooth isOpen_unitDisk ha hG
  · have hterm : ∀ p ∈ wordSplits w,
        Memℒp (fun x => dirDerivWord p.1 a x * G p.2 x ()) 2 (volume.restrict (disk 1)) ∧
        ∫ x in disk 1, (dirDerivWord p.1 a x * G p.2 x ()) ^ 2 ≤ δ ^ 2 * R := by
      intro p hp
      have hlen := wordSplits_length_sum w p hp
      have h1 : p.1.length ≤ k := by omega
      have h2 : p.2.length ≤ k := by omega
      obtain ⟨hm, hi⟩ := hb p.2 h2
      have haes : AEStronglyMeasurable (dirDerivWord p.1 a) (volume.restrict (disk 1)) :=
        (contDiffOn_dirDerivWord isOpen_unitDisk ha p.1).continuousOn.aestronglyMeasurable
          measurableSet_unitDisk
      have hbd : ∀ᵐ x ∂(volume.restrict (disk 1)),
          ‖dirDerivWord p.1 a x * G p.2 x ()‖ ≤ δ * ‖G p.2 x ()‖ := by
        filter_upwards [ae_restrict_mem measurableSet_unitDisk] with x hx
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs]
        exact hδ p.1 h1 x hx
      have hprod : Memℒp (fun x => dirDerivWord p.1 a x * G p.2 x ()) 2
          (volume.restrict (disk 1)) :=
        Memℒp.of_le_mul (g := fun x => G p.2 x ()) hm (haes.mul hm.aestronglyMeasurable) hbd
      refine ⟨hprod, ?_⟩
      calc ∫ x in disk 1, (dirDerivWord p.1 a x * G p.2 x ()) ^ 2
          ≤ ∫ x in disk 1, δ ^ 2 * (G p.2 x ()) ^ 2 := by
            refine setIntegral_mono_on hprod.integrable_sq (hm.integrable_sq.const_mul _)
              measurableSet_unitDisk fun x hx => ?_
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact sq_le_sq' (abs_le.1 (hδ p.1 h1 x hx)).1 (abs_le.1 (hδ p.1 h1 x hx)).2
        _ = δ ^ 2 * ∫ x in disk 1, (G p.2 x ()) ^ 2 := integral_mul_left _ _
        _ ≤ δ ^ 2 * R := mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    have hmem : Memℒp (fun x => leibnizJet a G w x ()) 2 (volume.restrict (disk 1)) :=
      memℒp_listSum (wordSplits w) (fun p x => dirDerivWord p.1 a x * G p.2 x ())
        fun p hp => (hterm p hp).1
    refine ⟨hmem, ?_⟩
    obtain ⟨hsi, hsb⟩ := integral_listSum_le (wordSplits w)
      (fun p x => (dirDerivWord p.1 a x * G p.2 x ()) ^ 2) (δ ^ 2 * R)
      (μ := volume.restrict (disk 1)) (fun p hp => (hterm p hp).1.integrable_sq)
      (fun p hp => (hterm p hp).2)
    calc ∫ x in disk 1, (leibnizJet a G w x ()) ^ 2
        ≤ ∫ x in disk 1, ((wordSplits w).length : ℝ) *
            ((wordSplits w).map fun p => (dirDerivWord p.1 a x * G p.2 x ()) ^ 2).sum := by
          refine integral_mono hmem.integrable_sq (hsi.const_mul _) fun x => ?_
          exact list_sum_sq_le (wordSplits w) (fun p => dirDerivWord p.1 a x * G p.2 x ())
      _ = ((wordSplits w).length : ℝ) * ∫ x in disk 1,
            ((wordSplits w).map fun p => (dirDerivWord p.1 a x * G p.2 x ()) ^ 2).sum :=
          integral_mul_left _ _
      _ ≤ ((wordSplits w).length : ℝ) * (((wordSplits w).length : ℝ) * (δ ^ 2 * R)) :=
          mul_le_mul_of_nonneg_left hsb (Nat.cast_nonneg _)
      _ ≤ (4:ℝ) ^ k * δ ^ 2 * R := by
          rw [wordSplits_length]
          push_cast
          have e : (2:ℝ) ^ w.length * ((2:ℝ) ^ w.length * (δ ^ 2 * R)) =
              (4:ℝ) ^ w.length * δ ^ 2 * R := by
            rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hw) (sq_nonneg _)) hR

theorem covWord_snoc {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) (m : Fin 2)
    {f h₀ : PlaneCoord → ι → ℝ} (h0 : chartWeakCovWord U 0 [m] f h₀) (w : List (Fin 2))
    (g : PlaneCoord → ι → ℝ) (h : chartWeakCovWord U 0 (w ++ [m]) f g) :
    chartWeakCovWord U 0 w h₀ g := by
  induction w generalizing g with
  | nil => exact chartWeakCovWord_zero_ae_unique hU [m] EventuallyEq.rfl h0 h
  | cons d w ih =>
    rw [List.cons_append] at h
    obtain ⟨v, hv, hd⟩ := h
    exact ⟨v, ih v hv, hd⟩

theorem JetBound.deriv {k : ℕ} {f : PlaneCoord → ℝ} {R : ℝ} (h : JetBound (k+1) f R)
    (hf : ContDiffOn ℝ (1:ℕ) f (disk 1)) (m : Fin 2) :
    JetBound k (fun x => fderiv ℝ f x (planeDir m)) R := by
  obtain ⟨G, hG, hb⟩ := h
  have h0 : chartWeakCovWord (disk 1) 0 [m] (fun x (_ : Unit) => f x)
      (fun x _ => fderiv ℝ f x (planeDir m)) := by
    refine ⟨fun x _ => f x, EventuallyEq.rfl, (chartWeakCovDeriv_zero_iff m _ _).2 fun _ => ?_⟩
    exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.chartWeakDeriv_of_contDiffOn
      isOpen_unitDisk isOpen_unitDisk subset_rfl hf (planeDir m)
  refine ⟨fun w => G (w ++ [m]), fun w hw => ?_, fun w hw => ?_⟩
  · exact covWord_snoc isOpen_unitDisk m h0 w _ (hG (w ++ [m]) (by simpa using hw))
  · exact hb (w ++ [m]) (by simpa using hw)

theorem aesm_of_covJet {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {F : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k F J) (hF : ContinuousOn F U) (w : List (Fin 2)) (hw : w.length ≤ k)
    (i : ι) : AEStronglyMeasurable (fun x => J w x i) (volume.restrict U) := by
  cases w with
  | nil =>
    have h0 : F =ᵐ[volume.restrict U] J [] := hJ [] hw
    have h1 : AEStronglyMeasurable (fun x => F x i) (volume.restrict U) :=
      ((continuous_apply i).comp_continuousOn hF).aestronglyMeasurable hU.measurableSet
    exact h1.congr (h0.mono fun x hx => congrFun hx i)
  | cons d w =>
    obtain ⟨v, _, hd⟩ := hJ (d :: w) hw
    exact ((chartWeakCovDeriv_zero_iff d _ _).1 hd i).2.1.aestronglyMeasurable

theorem covWord_component {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (i : ι)
    {f : PlaneCoord → ι → ℝ} (w : List (Fin 2)) (g : PlaneCoord → ι → ℝ)
    (h : chartWeakCovWord U 0 w f g) :
    chartWeakCovWord U 0 w (fun x (_ : Unit) => f x i) (fun x _ => g x i) := by
  induction w generalizing g with
  | nil => exact h.mono fun x hx => funext fun _ => congrFun hx i
  | cons d w ih =>
    obtain ⟨v, hv, hd⟩ := h
    refine ⟨fun x _ => v x i, ih v hv, (chartWeakCovDeriv_zero_iff d _ _).2 fun _ => ?_⟩
    exact (chartWeakCovDeriv_zero_iff d _ _).1 hd i

theorem compactSq_data {ι : Type} [Fintype ι] {k : ℕ} {F : PlaneCoord → ι → ℝ} {r : ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h : HasWeightedNormSq (volume.restrict (disk 1)) k 0 (fun _ => 0) 0 (pieceJets 0 F J) r) :
    Integrable (fun x => ∑ j ∈ Finset.range (k+1), (pieceJets 0 F J x j) ^ 2)
        (volume.restrict (disk 1)) ∧
      r = ∫ x in disk 1, ∑ j ∈ Finset.range (k+1), (pieceJets 0 F J x j) ^ 2 := by
  have h1 := h.1
  have h2 := h.2
  simp only [weightedFinite, weightedIntegral, mul_zero, zero_mul, Real.exp_zero, mul_one,
    zero_add] at h1 h2
  exact ⟨h1, h2⟩

theorem pieceJets_sq_zero' {ι : Type} [Fintype ι] (F : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (x : PlaneCoord) :
    (pieceJets 0 F J x 0) ^ 2 = ∑ i, (F x i) ^ 2 := by
  simp only [pieceJets, frameNormSq, sub_zero]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem pieceJets_sq_succ' {ι : Type} [Fintype ι] (F : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (x : PlaneCoord) (n : ℕ) :
    (pieceJets 0 F J x (n+1)) ^ 2 = ∑ v : Fin (n+1) → Fin 2, ∑ i, (J (List.ofFn v) x i) ^ 2 := by
  simp only [pieceJets, covTensorNormSq, frameNormSq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem unitDisk_subset : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)

theorem jetBound_of_compactSq {ι : Type} [Fintype ι] {k : ℕ} {F : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k F r) (i : ι) : JetBound k (fun x => F x i) r := by
  obtain ⟨hcont, J, hJ, hw⟩ := h
  obtain ⟨hint, hr⟩ := compactSq_data hw
  have hJ1 : HasCovJet (disk 1) 0 k F J := hasCovJet_mono unitDisk_subset measurableSet_unitDisk hJ
  refine ⟨fun w x _ => J w x i, fun w hw' => covWord_component i w _ (hJ1 w hw'),
    fun w hw' => ?_⟩
  have hpt : ∀ᵐ x ∂(volume.restrict (disk 1)),
      (J w x i) ^ 2 ≤ ∑ j ∈ Finset.range (k+1), (pieceJets 0 F J x j) ^ 2 := by
    rcases hn : w.length with _ | n
    · have hw0 : w = [] := List.length_eq_zero.1 hn
      subst hw0
      have h0 : F =ᵐ[volume.restrict (disk 1)] J [] := hJ1 [] (Nat.zero_le _)
      filter_upwards [h0] with x hx
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => (pieceJets 0 F J x j) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_range.2 (Nat.succ_pos k)))
      show (J [] x i) ^ 2 ≤ (pieceJets 0 F J x 0) ^ 2
      rw [pieceJets_sq_zero', ← hx]
      exact Finset.single_le_sum (f := fun i => (F x i) ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
    · obtain ⟨v, hv⟩ : ∃ v : Fin (n+1) → Fin 2, List.ofFn v = w := by
        rw [← hn]; exact ⟨w.get, List.ofFn_get w⟩
      refine Eventually.of_forall fun x => ?_
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => (pieceJets 0 F J x j) ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_range.2 (show n+1 < k+1 by omega)))
      show (J w x i) ^ 2 ≤ (pieceJets 0 F J x (n+1)) ^ 2
      rw [pieceJets_sq_succ', ← hv]
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun v : Fin (n+1) → Fin 2 => ∑ i, (J (List.ofFn v) x i) ^ 2)
        (fun v _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ v))
      exact Finset.single_le_sum (f := fun i => (J (List.ofFn v) x i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have hm : Memℒp (fun x => J w x i) 2 (volume.restrict (disk 1)) := by
    have haes := aesm_of_covJet isOpen_unitDisk hJ1 (hcont.mono unitDisk_subset) w hw' i
    rw [memℒp_two_iff_integrable_sq haes]
    refine Integrable.mono' hint (haes.pow 2) ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hm, ?_⟩
  rw [hr]
  exact integral_mono_ae hm.integrable_sq hint hpt

theorem compactSq_le_of_jetBound {ι : Type} [Fintype ι] {k : ℕ} {F : PlaneCoord → ι → ℝ}
    {r B : ℝ} (h : CompactSq k F r) (hB : ∀ i, JetBound k (fun x => F x i) B) :
    r ≤ (∑ j ∈ Finset.range (k+1), (2:ℝ) ^ j) * (Fintype.card ι) * B := by
  obtain ⟨_, J, hJ, hw⟩ := h
  obtain ⟨_, hr⟩ := compactSq_data hw
  have hJ1 : HasCovJet (disk 1) 0 k F J := hasCovJet_mono unitDisk_subset measurableSet_unitDisk hJ
  unfold JetBound at hB
  choose H hH hb using hB
  have hcomp : ∀ i (w : List (Fin 2)), w.length ≤ k →
      (fun x => J w x i) =ᵐ[volume.restrict (disk 1)] fun x => H i w x () := by
    intro i w hw'
    have h1 := covWord_component i w _ (hJ1 w hw')
    have h2 := chartWeakCovWord_zero_ae_unique isOpen_unitDisk w EventuallyEq.rfl h1 (hH i w hw')
    exact h2.mono fun x hx => congrFun hx ()
  have hterm : ∀ j ∈ Finset.range (k+1),
      (fun x => (pieceJets 0 F J x j) ^ 2) =ᵐ[volume.restrict (disk 1)]
        fun x => ∑ v : Fin j → Fin 2, ∑ i, (H i (List.ofFn v) x ()) ^ 2 := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hall : ∀ᵐ x ∂(volume.restrict (disk 1)), ∀ (v : Fin j → Fin 2) (i : ι),
        J (List.ofFn v) x i = H i (List.ofFn v) x () := by
      rw [ae_all_iff]
      intro v
      rw [ae_all_iff]
      intro i
      exact hcomp i (List.ofFn v) (by simpa using hjk)
    cases j with
    | zero =>
      have h0 : F =ᵐ[volume.restrict (disk 1)] J [] := hJ1 [] (Nat.zero_le _)
      filter_upwards [hall, h0] with x hx hx0
      rw [pieceJets_sq_zero', Fintype.sum_unique
        (fun v : Fin 0 → Fin 2 => ∑ i, (H i (List.ofFn v) x ()) ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := hx default i
      simp only [List.ofFn_zero] at e ⊢
      rw [← e, ← hx0]
    | succ n =>
      filter_upwards [hall] with x hx
      rw [pieceJets_sq_succ']
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => by rw [hx v i]
  have hsq : ∀ i (w : List (Fin 2)), w.length ≤ k →
      Integrable (fun x => (H i w x ()) ^ 2) (volume.restrict (disk 1)) :=
    fun i w hw' => (hb i w hw').1.integrable_sq
  have hlen : ∀ j ∈ Finset.range (k+1), ∀ v : Fin j → Fin 2, (List.ofFn v).length ≤ k :=
    fun j hj v => by simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hint : ∀ j ∈ Finset.range (k+1),
      Integrable (fun x => (pieceJets 0 F J x j) ^ 2) (volume.restrict (disk 1)) := by
    intro j hj
    exact (integrable_finset_sum _ fun v _ => integrable_finset_sum _ fun i _ =>
      hsq i _ (hlen j hj v)).congr (hterm j hj).symm
  have hval : ∀ j ∈ Finset.range (k+1),
      ∫ x in disk 1, (pieceJets 0 F J x j) ^ 2 ≤ (2:ℝ) ^ j * (Fintype.card ι) * B := by
    intro j hj
    rw [integral_congr_ae (hterm j hj), integral_finset_sum _ fun v _ =>
      integrable_finset_sum _ fun i _ => hsq i _ (hlen j hj v)]
    calc ∑ v : Fin j → Fin 2, ∫ x in disk 1, ∑ i, (H i (List.ofFn v) x ()) ^ 2
        ≤ ∑ _v : Fin j → Fin 2, (Fintype.card ι : ℝ) * B := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [integral_finset_sum _ fun i _ => hsq i _ (hlen j hj v)]
          calc ∑ i, ∫ x in disk 1, (H i (List.ofFn v) x ()) ^ 2
              ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (hb i _ (hlen j hj v)).2
            _ = (Fintype.card ι : ℝ) * B := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2:ℝ) ^ j * (Fintype.card ι) * B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun]
          simp [mul_assoc]
  rw [hr, integral_finset_sum _ hint, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum hval

theorem chartWeakDerivWord_of_covWord {U : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (w : List (Fin 2)) (g : PlaneCoord → Unit → ℝ)
    (h : chartWeakCovWord U 0 w (fun x _ => f x) g) :
    chartWeakDerivWord U (w.map planeDir) f (fun x => g x ()) := by
  induction w generalizing g with
  | nil => exact h.mono fun x hx => congrFun hx ()
  | cons d w ih =>
    obtain ⟨v, hv, hd⟩ := h
    exact ⟨fun x => v x (), ih v hv, (chartWeakCovDeriv_zero_iff d _ _).1 hd ()⟩

theorem contDiffOn_one_of_jetBound {k : ℕ} (hk : 3 ≤ k) {f : PlaneCoord → ℝ} {R : ℝ}
    (h : JetBound k f R) (hf : ContinuousOn f (disk 1)) : ContDiffOn ℝ (1:ℕ) f (disk 1) := by
  obtain ⟨G, hG, hb⟩ := h
  have hS : IsChartSobolev (disk 1) k 2 f := by
    refine ⟨fun ab x => G (List.replicate ab.1 0 ++ List.replicate ab.2 1) x (), fun ab hab => ?_⟩
    have hle : (List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 1).length ≤ k := by
      simp only [chartMultiIndices, Finset.mem_filter] at hab
      simpa using hab.2
    refine ⟨?_, (hb _ hle).1⟩
    have h1 := chartWeakDerivWord_of_covWord _ _ (hG _ hle)
    simpa [chartWeakDerivMulti, chartDirectionWord, List.map_append, List.map_replicate] using h1
  have hp : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  have hc : ChartSobolevPointwiseCondition k 1 2 := by
    unfold ChartSobolevPointwiseCondition
    have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
    simp only [ENNReal.toReal_ofNat, Nat.cast_one]
    linarith
  obtain ⟨F, hF, hae⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      (disk 1) isOpen_unitDisk k 1 2 hp hc f hS
  have heq := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.eqOn_of_ae_eq_open
    isOpen_unitDisk hf hF.continuousOn hae
  exact hF.congr heq

/-! ### Coefficients which vanish at the parameter `0` -/

section Param

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Iterated derivative of `F` along plane directions only. -/
def paramWord (F : P × PlaneCoord → ℝ) : List (Fin 2) → P × PlaneCoord → ℝ
  | [] => F
  | d :: w => fun q => fderiv ℝ (paramWord F w) q (0, planeDir d)

theorem contDiffOn_paramWord {U : Set (P × PlaneCoord)} (hU : IsOpen U) {F : P × PlaneCoord → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) : ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (paramWord F w) U
  | [] => hF
  | d :: w => by
    have hw := contDiffOn_paramWord hU hF w
    have hfd := hw.fderiv_of_isOpen hU (m := ∞) (by simp)
    exact hfd.clm_apply contDiffOn_const

theorem dirDerivWord_eq_paramWord {U : Set (P × PlaneCoord)} (hU : IsOpen U)
    {F : P × PlaneCoord → ℝ} (hF : ContDiffOn ℝ ∞ F U) (p : P) (w : List (Fin 2))
    (x : PlaneCoord) (hx : (p, x) ∈ U) :
    dirDerivWord w (fun y => F (p, y)) x = paramWord F w (p, x) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    have hopen : IsOpen ((fun y : PlaneCoord => (p, y)) ⁻¹' U) :=
      hU.preimage (continuous_const.prod_mk continuous_id)
    have hnear : dirDerivWord w (fun y => F (p, y)) =ᶠ[𝓝 x] fun y => paramWord F w (p, y) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy => ih y hy
    have hd : DifferentiableAt ℝ (paramWord F w) (p, x) :=
      ((contDiffOn_paramWord hU hF w).contDiffAt (hU.mem_nhds hx)).differentiableAt
        (mod_cast le_top)
    show fderiv ℝ (dirDerivWord w fun y => F (p, y)) x (planeDir d) =
      fderiv ℝ (paramWord F w) (p, x) (0, planeDir d)
    rw [hnear.fderiv_eq]
    have hc := hd.hasFDerivAt.comp x (hasFDerivAt_prod_mk_right (𝕜 := ℝ) p x)
    change fderiv ℝ (paramWord F w ∘ fun y => (p, y)) x (planeDir d) = _
    rw [hc.fderiv]
    rfl

theorem dirDerivWord_eq_zero {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (h0 : ∀ x ∈ U, a x = 0) (w : List (Fin 2)) : ∀ x ∈ U, dirDerivWord w a x = 0 := by
  induction w with
  | nil => exact h0
  | cons d w ih =>
    intro x hx
    have h1 : dirDerivWord w a =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => ih y hy
    show fderiv ℝ (dirDerivWord w a) x (planeDir d) = 0
    rw [h1.fderiv_eq, fderiv_const_apply]
    rfl

theorem eventually_small_dirDerivWord {U : Set (P × PlaneCoord)} (hU : IsOpen U)
    {F : P × PlaneCoord → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hmem : ∀ x ∈ disk 2, ((0:P), x) ∈ U)
    (h0 : ∀ x ∈ disk 2, F (0, x) = 0) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (0:P), ContDiffOn ℝ ∞ (fun y => F (p, y)) (disk 1) ∧
      ∀ w : List (Fin 2), w.length ≤ k → ∀ x ∈ disk 1,
        |dirDerivWord w (fun y => F (p, y)) x| ≤ δ := by
  set K : Set PlaneCoord := Metric.closedBall 0 1 with hKdef
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK2 : K ⊆ disk 2 := Metric.closedBall_subset_ball (by norm_num)
  have h1K : disk 1 ⊆ K := Metric.ball_subset_closedBall
  have hin : ∀ᶠ p in 𝓝 (0:P), ∀ x ∈ K, (p, x) ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x hx => hU.mem_nhds (hmem x (hK2 hx))
  have hsmall : ∀ᶠ p in 𝓝 (0:P), ∀ w ∈ {w : List (Fin 2) | w.length ≤ k}, ∀ x ∈ K,
      |paramWord F w (p, x)| ≤ δ := by
    refine (List.finite_length_le (Fin 2) k).eventually_all.2 fun w _ => ?_
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxU := hmem x (hK2 hx)
    have hc : ContinuousAt (fun z : P × PlaneCoord => |paramWord F w z|) (0, x) :=
      ((contDiffOn_paramWord hU hF w).continuousOn.continuousAt (hU.mem_nhds hxU)).abs
    have hz : paramWord F w ((0:P), x) = 0 := by
      rw [← dirDerivWord_eq_paramWord hU hF 0 w x hxU]
      exact dirDerivWord_eq_zero Metric.isOpen_ball h0 w x (hK2 hx)
    refine hc.eventually (eventually_le_nhds ?_)
    show |paramWord F w ((0:P), x)| < δ
    rw [hz, abs_zero]
    exact hδ
  filter_upwards [hin, hsmall] with p hp hs
  refine ⟨?_, fun w hw x hx => ?_⟩
  · exact hF.comp (contDiff_const.prod contDiff_id).contDiffOn fun y hy => hp y (h1K hy)
  · rw [dirDerivWord_eq_paramWord hU hF p w x (hp x (h1K hx))]
    exact hs w hw x (h1K hx)

end Param

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
