import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Core
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Transport
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakLeibniz
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.End

/-!
# Helpers for the Exponential-Weight Leibniz Bridge on the Positive End Tail
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

lemma pieceJets_sq_succ' {ι : Type} [Fintype ι] (v : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) (n : ℕ) :
    (pieceJets v f J y (n + 1)) ^ 2 =
      ∑ u : Fin (n + 1) → Fin 2, ∑ m : ι, (J (List.ofFn u) y m) ^ 2 := by
  simp only [pieceJets, covTensorNormSq, frameNormSq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma list_sum_sq_le (L : List ℝ) :
    L.sum ^ 2 ≤ (L.length : ℝ) * (L.map fun x => x ^ 2).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    by_cases hL : L.length = 0
    · cases L with
      | nil => simp
      | cons _ _ => simp at hL
    · have hpos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
      have hid : (L.length : ℝ) * (((L.length : ℝ) + 1) * (a ^ 2 + (L.map fun x => x ^ 2).sum) -
          (a + L.sum) ^ 2) =
          ((L.length : ℝ) * a - L.sum) ^ 2 +
          ((L.length : ℝ) + 1) * ((L.length : ℝ) * (L.map fun x => x ^ 2).sum - L.sum ^ 2) := by
        ring
      have hkey : 0 ≤ (L.length : ℝ) * (((L.length : ℝ) + 1) * (a ^ 2 + (L.map fun x => x ^ 2).sum) -
          (a + L.sum) ^ 2) := by
        rw [hid]
        nlinarith [sq_nonneg ((L.length : ℝ) * a - L.sum), ih]
      nlinarith

def expCoeff (α : ℝ) : List (Fin 2) → ℝ
  | [] => 1
  | d :: u => if d = 0 then 0 else α * expCoeff α u

lemma abs_expCoeff_le (α : ℝ) : ∀ {k : ℕ} (u : List (Fin 2)), u.length ≤ k →
    |expCoeff α u| ≤ (max 1 |α|) ^ k
  | k, [], _ => by
    simp only [expCoeff, abs_one]
    exact one_le_pow₀ (le_max_left 1 |α|)
  | k, d :: u, hlen => by
    cases k with
    | zero => simp at hlen
    | succ k =>
      simp only [expCoeff]
      split_ifs
      · simp only [abs_zero]
        exact pow_nonneg (le_trans zero_le_one (le_max_left 1 |α|)) _
      · rw [abs_mul, pow_succ']
        have ih := abs_expCoeff_le (k := k) α u (by simp only [List.length_cons] at hlen; omega)
        exact mul_le_mul (le_max_right 1 |α|) ih (abs_nonneg _)
          (le_trans zero_le_one (le_max_left 1 |α|))

lemma partialWord_exp (α : ℝ) : ∀ (u : List (Fin 2)) (y : PlaneCoord),
    partialWord u (fun z : PlaneCoord => Real.exp (α * (z 1 - 1))) y =
      expCoeff α u * Real.exp (α * (y 1 - 1))
  | [], y => by simp [partialWord, expCoeff]
  | d :: u, y => by
    rw [partialWord, show partialWord u (fun z : PlaneCoord => Real.exp (α * (z 1 - 1))) =
      fun z => expCoeff α u * Real.exp (α * (z 1 - 1)) from funext (partialWord_exp α u)]
    have hproj : HasFDerivAt (fun z : PlaneCoord => z 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hfd : HasFDerivAt (fun z : PlaneCoord => expCoeff α u * Real.exp (α * (z 1 - 1)))
        (expCoeff α u • (Real.exp (α * (y 1 - 1)) • (α • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) y :=
      ((hproj.sub_const 1).const_mul α).exp.const_mul (expCoeff α u)
    dsimp only
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (planeDir d) = planeDir d 1 from rfl]
    fin_cases d <;> simp [expCoeff, planeDir] <;> ring

lemma partialWord_zero : ∀ (u : List (Fin 2)) (y : PlaneCoord),
    partialWord u (fun _ : PlaneCoord => (0 : ℝ)) y = 0
  | [], _ => rfl
  | d :: u, y => by
    rw [partialWord, show partialWord u (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 from
      funext (partialWord_zero u), fderiv_const]
    rfl

lemma leibnizTerms_length : ∀ (w : List (Fin 2)),
    (leibnizTerms w).length = 2 ^ w.length
  | [] => rfl
  | d :: w => by
    simp only [leibnizTerms, List.length_append, List.length_map, List.length_cons,
      leibnizTerms_length w, pow_succ]
    ring

def subConstJet {ι : Type} (v : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) : List (Fin 2) → PlaneCoord → ι → ℝ
  | [], y => f y - v
  | d :: w, y => J (d :: w) y

lemma hasCovJet_sub_const {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} (v : ι → ℝ) {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) :
    HasCovJet U 0 k (fun y => f y - v) (subConstJet v f J) := by
  intro w
  induction w with
  | nil =>
    intro _; exact EventuallyEq.rfl
  | cons d w ih =>
    intro hlen
    cases w with
    | nil =>
      obtain ⟨h₀, hh₀, hd, hwd, heq⟩ := hJ [d] hlen
      refine ⟨fun y => h₀ y - v, hh₀.mono fun y hy => by simp [hy], hd, fun i => ?_,
        heq.mono fun x hx => by simpa [subConstJet] using hx⟩
      have hc : chartWeakDeriv U (planeDir d) (fun _ : PlaneCoord => -v i) (fun _ => 0) := by
        simpa [fderiv_const] using chartWeakDeriv_of_contDiffOn hU (contDiffOn_const (c := -v i)) d
      simpa [sub_eq_add_neg] using chartWeakDeriv_add hU (planeDir d) (hwd i) hc
    | cons d' u =>
      obtain ⟨h, hcov, hd, hwd, heq⟩ := hJ (d :: d' :: u) hlen
      have hlen' : (d' :: u).length ≤ k := by simp only [List.length_cons] at hlen ⊢; omega
      have ih' := ih hlen'
      have h_eq : h =ᵐ[volume.restrict U] J (d' :: u) :=
        wordUnique hU (d' :: u) hcov (hJ (d' :: u) hlen')
      refine ⟨J (d' :: u), ih', hd, fun i => ?_,
        heq.mono fun x hx => by simpa [subConstJet] using hx⟩
      exact chartWeakDeriv_congr_left (h_eq.mono fun y hy => congrFun hy i) (hwd i)

def endOpenPeriod : Set PlaneCoord :=
  {y | 0 < y 0 ∧ y 0 < 1 ∧ 1 < y 1}

lemma isOpen_endOpenPeriod : IsOpen endOpenPeriod := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := continuous_apply 0
  have h1 : Continuous fun y : PlaneCoord => y 1 := continuous_apply 1
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt continuous_const h1))

lemma endOpenPeriod_subset_strip :
    endOpenPeriod ⊆ (EndDirection.positive.region 1).strip :=
  fun _ hy => hy.2.2

lemma restrict_endPeriod_eq :
    volume.restrict (EndDirection.positive.region 1).period = volume.restrict endOpenPeriod := by
  apply Measure.restrict_congr_set
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {y : PlaneCoord | ¬ ((EndDirection.positive.region 1).period y = endOpenPeriod y)} ⊆
      {y : PlaneCoord | y 0 = 0} ∪ {y : PlaneCoord | y 1 = 1} := by
    intro y hy
    simp only [mem_setOf_eq, eq_iff_iff] at hy
    by_contra h
    simp only [mem_union, mem_setOf_eq, not_or] at h
    exact hy ⟨fun ⟨h0, h1, h2⟩ => ⟨lt_of_le_of_ne h0 (Ne.symm h.1), h1, lt_of_le_of_ne h2 (Ne.symm h.2)⟩,
      fun ⟨h0, h1, h2⟩ => ⟨h0.le, h1, h2.le⟩⟩
  exact measure_mono_null hsub (measure_union_null (volume_coord_eq_zero 0 0) (volume_coord_eq_zero 1 1))

lemma subConstJet_sq_le_pieceJets {ι : Type} [Fintype ι]
    (v : ι → ℝ) (f : PlaneCoord → ι → ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (y : PlaneCoord) (m : ι) :
    (subConstJet v f J w y m) ^ 2 ≤ (pieceJets v f J y w.length) ^ 2 := by
  cases w with
  | nil =>
    simp only [subConstJet, List.length_nil, pieceJets,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), frameNormSq]
    exact Finset.single_le_sum (f := fun i : ι => (f y i - v i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  | cons d u =>
    simp only [subConstJet, List.length_cons]
    rw [pieceJets_sq_succ']
    let fn : Fin (u.length + 1) → Fin 2 := fun i => (d :: u).get i
    have hof : List.ofFn fn = d :: u := List.ofFn_get (d :: u)
    have h1 : (J (d :: u) y m) ^ 2 ≤ ∑ i : ι, (J (List.ofFn fn) y i) ^ 2 := by
      rw [hof]
      exact Finset.single_le_sum (f := fun i : ι => (J (d :: u) y i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
    exact h1.trans (Finset.single_le_sum
      (f := fun q : Fin (u.length + 1) → Fin 2 => ∑ i : ι, (J (List.ofFn q) y i) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ fn))

def expDiagMat {ι : Type} [DecidableEq ι] (α : ℝ) (y : PlaneCoord) (i j : ι) : ℝ :=
  if i = j then Real.exp (α * (y 1 - 1)) else 0

lemma expDiagMat_contDiffOn {ι : Type} [DecidableEq ι] (α : ℝ) (U : Set PlaneCoord) (i j : ι) :
    ContDiffOn ℝ ∞ (fun y => expDiagMat α y i j) U := by
  by_cases hij : i = j
  · simp only [expDiagMat, hij, ↓reduceIte]
    have haff : ContDiff ℝ ∞ (fun y : PlaneCoord => α * (y 1 - 1)) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const)
    exact (Real.contDiff_exp.comp haff).contDiffOn
  · simp only [expDiagMat, hij, ↓reduceIte]
    exact contDiffOn_const

lemma leibnizJet_expDiagMat {ι : Type} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (K : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (y : PlaneCoord) (m : ι) :
    Residual.Small.leibnizJet (expDiagMat α) K w y m =
      ((leibnizTerms w).map fun p =>
        expCoeff α p.1 * Real.exp (α * (y 1 - 1)) * K p.2 y m).sum := by
  unfold Residual.Small.leibnizJet
  congr 1; apply List.map_congr_left; intro p _
  rw [Finset.sum_eq_single m]
  · simp only [expDiagMat, ↓reduceIte, partialWord_exp]
  · intro j _ hjm
    simp only [expDiagMat, show m ≠ j from Ne.symm hjm, ↓reduceIte, partialWord_zero, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ m) hm

lemma list_map_sum_le_const {α : Type*} (L : List α) (f : α → ℝ) (M : ℝ)
    (h : ∀ p ∈ L, f p ≤ M) : (L.map f).sum ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := h p (List.mem_cons_self _ _)
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    linarith

lemma list_map_sum_nonneg {α : Type*} (L : List α) (f : α → ℝ)
    (h : ∀ p ∈ L, 0 ≤ f p) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h p (List.mem_cons_self _ _)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma list_map_sum_mono {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ p ∈ L, f p ≤ g p) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h p (List.mem_cons_self _ _)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma list_map_sum_integrable {α : Type*} {μ : Measure PlaneCoord}
    (L : List α) (f : α → PlaneCoord → ℝ) (h : ∀ p ∈ L, Integrable (f p) μ) :
    Integrable (fun y => (L.map fun p => f p y).sum) μ := by
  induction L with
  | nil =>
    change Integrable (fun _ : PlaneCoord => (0 : ℝ)) μ
    exact integrable_zero PlaneCoord ℝ μ
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h p (List.mem_cons_self _ _)).add (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma list_map_sum_integral_le {α : Type*} {μ : Measure PlaneCoord}
    (L : List α) (f : α → PlaneCoord → ℝ) (M : ℝ)
    (h : ∀ p ∈ L, Integrable (f p) μ ∧ ∫ y, f p y ∂μ ≤ M) :
    ∫ y, (L.map fun p => f p y).sum ∂μ ≤ (L.length : ℝ) * M := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp := h p (List.mem_cons_self _ _)
    have hL := list_map_sum_integrable L f fun q hq => (h q (List.mem_cons_of_mem _ hq)).1
    rw [integral_add hp.1 hL]
    have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    linarith

lemma chartWeakDerivWord_mono {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : V ⊆ U) :
    ∀ (l : List PlaneCoord) (f₁ f₂ : PlaneCoord → ℝ),
      chartWeakDerivWord U l f₁ f₂ → chartWeakDerivWord V l f₁ f₂
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | v :: l, f₁, _, ⟨h', hh', hd⟩ =>
    ⟨h', chartWeakDerivWord_mono hU hVU l f₁ h' hh', chartWeakDeriv_mono hU hVU v hd⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
