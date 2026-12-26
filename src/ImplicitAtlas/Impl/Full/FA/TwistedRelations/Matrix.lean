import Mathlib
import ImplicitAtlas.Specs.Full.FA.NovikovNerve

/-!
# Matrix maps between Novikov modules

The twisted resolution maps (7.7.3) are given by a matrix of coefficients,
`x ↦ (q ↦ ∑ᶠ p, x p * K p q)`.  This file records what is needed about such maps: under the
finiteness properties `Good` (which come from Definition 7.2.1 (iv)–(v)) they preserve the Novikov
modules, are linear, shift degrees, are bounded for the action filtration, compose by matrix
multiplication and commute with the `R[[H]]`-action when the matrix is `H`-invariant.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.TwistedRelations

open scoped Classical

variable {R T T' T'' : Type*} [CommRing R]

/-- The map given by the coefficient matrix `K`. -/
def mat (K : T → T' → R) (x : T → R) : T' → R := fun q => ∑ᶠ p, x p * K p q

/-- The product of two coefficient matrices. -/
def matComp (K : T → T' → R) (K' : T' → T'' → R) : T → T'' → R :=
  fun p r => ∑ᶠ q, K p q * K' q r

/-- Finiteness properties of a coefficient matrix of degree `d`. -/
structure Good (gr : T → ℤ) (a : T → ℝ) (gr' : T' → ℤ) (a' : T' → ℝ) (d : ℤ)
    (K : T → T' → R) : Prop where
  deg : ∀ p q, K p q ≠ 0 → gr' q = gr p + d
  bdd : ∃ L : ℝ, ∀ p q, K p q ≠ 0 → L ≤ a' q - a p
  fin : ∀ p (M : ℝ), {q | K p q ≠ 0 ∧ a' q < M}.Finite

theorem exists_of_mat_ne {K : T → T' → R} {x : T → R} {q : T'} (h : mat K x q ≠ 0) :
    ∃ p, x p ≠ 0 ∧ K p q ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  by_cases hp : x p = 0
  · simp [hp]
  · rw [hc p hp, mul_zero]

namespace Good

variable {gr : T → ℤ} {a : T → ℝ} {gr' : T' → ℤ} {a' : T' → ℝ} {gr'' : T'' → ℤ} {a'' : T'' → ℝ}
  {d d' : ℤ} {K : T → T' → R} {K' : T' → T'' → R}

theorem finite_support (h : Good gr a gr' a' d K) {x : T → R} (hx : x ∈ novikovSeries gr a)
    (q : T') : (Function.support fun p => x p * K p q).Finite := by
  obtain ⟨L, hL⟩ := h.bdd
  refine (hx.2 (a' q - L + 1)).subset ?_
  intro p hp
  have hxp : x p ≠ 0 := left_ne_zero_of_mul hp
  have hK : K p q ≠ 0 := right_ne_zero_of_mul hp
  have := hL p q hK
  exact ⟨hxp, by linarith⟩

theorem mem (h : Good gr a gr' a' d K) {x : T → R} (hx : x ∈ novikovSeries gr a) :
    mat K x ∈ novikovSeries gr' a' := by
  refine ⟨?_, fun M => ?_⟩
  · refine (hx.1.image (fun n => n + d)).subset ?_
    rintro n ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hK⟩ := exists_of_mat_ne hq
    exact ⟨gr p, ⟨p, hp, rfl⟩, (h.deg p q hK).symm⟩
  · obtain ⟨L, hL⟩ := h.bdd
    refine ((hx.2 (M - L)).biUnion fun p _ => h.fin p M).subset ?_
    rintro q ⟨hq, hqM⟩
    obtain ⟨p, hp, hK⟩ := exists_of_mat_ne hq
    have := hL p q hK
    exact Set.mem_biUnion (show p ∈ {t | x t ≠ 0 ∧ a t < M - L} from ⟨hp, by linarith⟩) ⟨hK, hqM⟩

theorem add (h : Good gr a gr' a' d K) {x y : T → R} (hx : x ∈ novikovSeries gr a)
    (hy : y ∈ novikovSeries gr a) : mat K (x + y) = mat K x + mat K y := by
  funext q
  simp only [mat, Pi.add_apply, add_mul]
  exact finsum_add_distrib (h.finite_support hx q) (h.finite_support hy q)

theorem smul (h : Good gr a gr' a' d K) (r : R) {x : T → R} (hx : x ∈ novikovSeries gr a) :
    mat K (r • x) = r • mat K x := by
  funext q
  simp only [mat, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (mul_finsum _ _ (h.finite_support hx q)).symm

theorem piece (h : Good gr a gr' a' d K) {k : ℤ} {x : T → R} (hx : x ∈ novikovPiece R gr a k) :
    mat K x ∈ novikovPiece R gr' a' (k + d) := by
  refine ⟨h.mem hx.1, fun q hq => ?_⟩
  by_contra hc
  obtain ⟨p, hp, hK⟩ := exists_of_mat_ne hc
  have hpk : gr p = k := by
    by_contra e
    exact hp (hx.2 p e)
  exact hq (by rw [h.deg p q hK, hpk])

theorem filtration (h : Good gr a gr' a' d K) :
    ∃ C : ℝ, ∀ M : ℝ, ∀ x ∈ novikovFiltration R gr a M,
      mat K x ∈ novikovFiltration R gr' a' (M - C) := by
  obtain ⟨L, hL⟩ := h.bdd
  refine ⟨-L, fun M x hx => ⟨h.mem hx.1, fun q hq => ?_⟩⟩
  obtain ⟨p, hp, hK⟩ := exists_of_mat_ne hq
  have := hL p q hK
  have := hx.2 p hp
  linarith

/-- Composition of matrix maps is matrix multiplication. -/
theorem mat_mat (h : Good gr a gr' a' d K) (h' : Good gr' a' gr'' a'' d' K') {x : T → R}
    (hx : x ∈ novikovSeries gr a) : mat K' (mat K x) = mat (matComp K K') x := by
  funext r
  obtain ⟨L, hL⟩ := h.bdd
  obtain ⟨L', hL'⟩ := h'.bdd
  let P0 : Finset T := (hx.2 (a'' r - L' - L + 1)).toFinset
  let Q0 : Finset T' := P0.biUnion fun p => (h.fin p (a'' r - L' + 1)).toFinset
  have key : ∀ p q, x p ≠ 0 → K p q ≠ 0 → K' q r ≠ 0 → p ∈ P0 ∧ q ∈ Q0 := by
    intro p q hp hK hK'
    have h1 := hL p q hK
    have h2 := hL' q r hK'
    have hpP : p ∈ P0 := (Set.Finite.mem_toFinset _).mpr ⟨hp, by linarith⟩
    refine ⟨hpP, Finset.mem_biUnion.mpr ⟨p, hpP, (Set.Finite.mem_toFinset _).mpr ⟨hK, ?_⟩⟩⟩
    linarith
  have left : mat K' (mat K x) r = ∑ q ∈ Q0, ∑ p ∈ P0, x p * K p q * K' q r := by
    show (∑ᶠ q, mat K x q * K' q r) = _
    rw [finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : K' q r = 0
      · simp [hq]
      · show (∑ᶠ p, x p * K p q) * K' q r = _
        rw [finsum_eq_sum_of_support_subset _ (s := P0), Finset.sum_mul]
        intro p hp
        exact (key p q (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp) hq).1
    · intro q hq
      have h1 : mat K x q ≠ 0 := left_ne_zero_of_mul hq
      have h2 : K' q r ≠ 0 := right_ne_zero_of_mul hq
      obtain ⟨p, hp, hK⟩ := exists_of_mat_ne h1
      exact (key p q hp hK h2).2
  have right : mat (matComp K K') x r = ∑ p ∈ P0, ∑ q ∈ Q0, x p * K p q * K' q r := by
    show (∑ᶠ p, x p * matComp K K' p r) = _
    rw [finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : x p = 0
      · simp [hp]
      · show x p * (∑ᶠ q, K p q * K' q r) = _
        rw [finsum_eq_sum_of_support_subset _ (s := Q0), Finset.mul_sum]
        · exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
        · intro q hq
          exact (key p q hp (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)).2
    · intro p hp
      have h1 : x p ≠ 0 := left_ne_zero_of_mul hp
      have h2 : matComp K K' p r ≠ 0 := right_ne_zero_of_mul hp
      have h3 : ∃ q, K p q ≠ 0 ∧ K' q r ≠ 0 := by
        by_contra hc
        push_neg at hc
        apply h2
        refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
        by_cases hq : K p q = 0
        · simp [hq]
        · rw [hc q hq, mul_zero]
      obtain ⟨q, hK, hK'⟩ := h3
      exact (key p q h1 hK hK').1
  rw [left, right, Finset.sum_comm]

/-- The support of `p ↦ x p * (K K') p r` is finite. -/
theorem finite_support_comp (h : Good gr a gr' a' d K) (h' : Good gr' a' gr'' a'' d' K')
    {x : T → R} (hx : x ∈ novikovSeries gr a) (r : T'') :
    (Function.support fun p => x p * matComp K K' p r).Finite := by
  obtain ⟨L, hL⟩ := h.bdd
  obtain ⟨L', hL'⟩ := h'.bdd
  refine (hx.2 (a'' r - L' - L + 1)).subset ?_
  intro p hp
  have h1 : x p ≠ 0 := left_ne_zero_of_mul hp
  have h2 : matComp K K' p r ≠ 0 := right_ne_zero_of_mul hp
  have h3 : ∃ q, K p q ≠ 0 ∧ K' q r ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply h2
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_cases hq : K p q = 0
    · simp [hq]
    · rw [hc q hq, mul_zero]
  obtain ⟨q, hK, hK'⟩ := h3
  have := hL p q hK
  have := hL' q r hK'
  exact ⟨h1, by linarith⟩

/-- An `H`-invariant coefficient matrix commutes with the `R[[H]]`-action. -/
theorem novikovAct_comm {H : Type*} [Group H] [MulAction H T] [MulAction H T']
    (h : Good gr a gr' a' d K) (Γa : H → ℝ) (ha : ∀ (g : H) (p : T), a (g • p) = Γa g + a p)
    (hK : ∀ (g : H) p q, K (g • p) (g • q) = K p q)
    {c : H → R} (hc : ∀ M : ℝ, {g | c g ≠ 0 ∧ Γa g < M}.Finite)
    {x : T → R} (hx : x ∈ novikovSeries gr a) :
    mat K (novikovAct c x) = novikovAct c (mat K x) := by
  funext q
  obtain ⟨L, hL⟩ := h.bdd
  obtain ⟨m, hm⟩ := exists_lowerBound hx.2
  have hinv : ∀ (g : H) (p : T), a (g⁻¹ • p) = a p - Γa g := by
    intro g p
    have := ha g (g⁻¹ • p)
    rw [smul_inv_smul] at this
    linarith
  let G0 : Finset H := (hc (a' q - L - m + 1)).toFinset
  let P0 : Finset T := G0.biUnion fun g =>
    (hx.2 (a' q - L - Γa g + 1)).toFinset.image fun t => g • t
  have key : ∀ g p, c g ≠ 0 → x (g⁻¹ • p) ≠ 0 → K p q ≠ 0 → g ∈ G0 ∧ p ∈ P0 := by
    intro g p hg hp hKp
    have h1 := hL p q hKp
    have h2 := hm _ hp
    rw [hinv] at h2
    have hgG : g ∈ G0 := (Set.Finite.mem_toFinset _).mpr ⟨hg, by linarith⟩
    refine ⟨hgG, Finset.mem_biUnion.mpr ⟨g, hgG, Finset.mem_image.mpr ⟨g⁻¹ • p, ?_,
      smul_inv_smul g p⟩⟩⟩
    refine (Set.Finite.mem_toFinset _).mpr ⟨hp, ?_⟩
    rw [hinv]
    linarith
  have left : mat K (novikovAct c x) q = ∑ p ∈ P0, ∑ g ∈ G0, c g * x (g⁻¹ • p) * K p q := by
    show (∑ᶠ p, novikovAct c x p * K p q) = _
    rw [finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : K p q = 0
      · simp [hp]
      · show (∑ᶠ g, c g * x (g⁻¹ • p)) * K p q = _
        rw [finsum_eq_sum_of_support_subset _ (s := G0), Finset.sum_mul]
        intro g hg
        exact (key g p (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg) hp).1
    · intro p hp
      have h1 : novikovAct c x p ≠ 0 := left_ne_zero_of_mul hp
      have h2 : K p q ≠ 0 := right_ne_zero_of_mul hp
      have h3 : ∃ g, c g ≠ 0 ∧ x (g⁻¹ • p) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply h1
        refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
        by_cases hg : c g = 0
        · simp [hg]
        · rw [hcon g hg, mul_zero]
      obtain ⟨g, hg, hxg⟩ := h3
      exact (key g p hg hxg h2).2
  have inner : ∀ g : H, mat K x (g⁻¹ • q) = ∑ᶠ p, x (g⁻¹ • p) * K p q := by
    intro g
    have h1 : mat K x (g⁻¹ • q) = ∑ᶠ p, x p * K (g • p) q := by
      refine finsum_congr fun p => ?_
      have := hK g p (g⁻¹ • q)
      rw [smul_inv_smul] at this
      rw [this]
    rw [h1, ← finsum_comp_equiv (MulAction.toPerm g) (f := fun p => x (g⁻¹ • p) * K p q)]
    refine finsum_congr fun p => ?_
    simp [MulAction.toPerm_apply, inv_smul_smul]
  have right : novikovAct c (mat K x) q = ∑ g ∈ G0, ∑ p ∈ P0, c g * x (g⁻¹ • p) * K p q := by
    show (∑ᶠ g, c g * mat K x (g⁻¹ • q)) = _
    rw [finsum_eq_sum_of_support_subset]
    · refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : c g = 0
      · simp [hg]
      · rw [inner, finsum_eq_sum_of_support_subset _ (s := P0), Finset.mul_sum]
        · exact Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
        · intro p hp
          exact (key g p hg (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)).2
    · intro g hg
      have h1 : c g ≠ 0 := left_ne_zero_of_mul hg
      have h2 : mat K x (g⁻¹ • q) ≠ 0 := right_ne_zero_of_mul hg
      rw [inner] at h2
      have h3 : ∃ p, x (g⁻¹ • p) ≠ 0 ∧ K p q ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        apply h2
        refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
        by_cases hp : x (g⁻¹ • p) = 0
        · simp [hp]
        · rw [hcon p hp, mul_zero]
      obtain ⟨p, hxp, hKp⟩ := h3
      exact (key g p h1 hxp hKp).1
  rw [left, right, Finset.sum_comm]

end Good

end ImplicitAtlas.Full.FA.TwistedRelations
end
