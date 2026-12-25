import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# `ChartedSpace (EuclideanHalfSpace 1) M` does not imply `T2Space M`

Witness file attached to the `INVALID_STATEMENT` report on card `PR_HA_DUALITY`
(Pardon A.6; locked target `ImplicitAtlas.Full.XP.verify_pr_ha_duality`).

The locked target quantifies over all `(M : Type) [TopologicalSpace M]
[ChartedSpace (EuclideanHalfSpace n) M]` **without** `[T2Space M]`, whereas Pardon's
Convention A.0.1 (arXiv:1309.2370v6, Appendix A) reads "by space we mean locally compact
Hausdorff space" (Convention A.6.1 only drops second countability and paracompactness), and
the docstring of `Specs/Full/HA/RelativeDuality.lean` (lines 320-326) describes a manifold
with boundary as a Hausdorff space.

This file machine-checks the hypothesis side of the standard counterexample: the line with
two origins `TwoOrigin` carries a `ChartedSpace (EuclideanHalfSpace 1)` structure (charts
`chartA`, `chartB`, both with target inside the open half space `{y | 0 < y 1 0}`), it is
*not* Hausdorff, every point is interior (`interiorPoints 1 TwoOrigin = Set.univ`,
`boundaryPoints 1 TwoOrigin = ∅`), and `X = Set.univ`, `N = ∅` satisfy `IsClosed X` and
`IsTameBoundarySubmanifold 1 TwoOrigin ∅`.  Hence **all** hypotheses of the `ReliefDuality`
conjunct of the target are met by a non-Hausdorff space (see the main theorem
`exists_nonHausdorff_with_hypotheses`).

The conjuncts `ReliefHomotopyKSheaf` (A.6.7) and `ReliefSheafComparison` (A.6.8) of
`ReliefDuality` are provably false on this space; those refutations are recorded in the card
feedback history and in `docs/shared/notes/PR_HA_DUALITY-counterexample.md`.
-/

open Set

noncomputable section

attribute [local instance] Classical.propDecidable

namespace TwoOriginRefute

/-- The equivalence relation gluing two copies of `ℝ` along `ℝ ∖ {0}`. -/
def glueRel (p q : ℝ × Bool) : Prop := p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ≠ 0)

theorem glueRel_equivalence : Equivalence glueRel := by
  constructor
  · rintro ⟨x, b⟩; exact ⟨rfl, Or.inl rfl⟩
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases h2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [← h1]; exact h)
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨z, d⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨h1.trans h3, ?_⟩
    rcases h2 with h | h
    · rcases h4 with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (by rw [h1]; exact h')
    · exact Or.inr h

/-- The setoid gluing the two copies of `ℝ`. -/
def glueSetoid : Setoid (ℝ × Bool) := ⟨glueRel, glueRel_equivalence⟩

/-- The line with two origins. -/
abbrev TwoOrigin : Type := Quotient glueSetoid

instance : TopologicalSpace TwoOrigin :=
  inferInstanceAs (TopologicalSpace (Quotient glueSetoid))

/-- The quotient map. -/
def q : ℝ × Bool → TwoOrigin := Quotient.mk glueSetoid

theorem continuous_q : Continuous q := continuous_quotient_mk'

/-- The `std` copy `std x` of `x ∈ ℝ`. -/
def std (x : ℝ) : TwoOrigin := q (x, false)

/-- The `alt` copy `alt x` of `x ∈ ℝ` (`alt x = std x` for `x ≠ 0`). -/
def alt (x : ℝ) : TwoOrigin := q (x, true)

theorem std_injective : Function.Injective std := fun _ _ h => (Quotient.exact h).1

theorem alt_injective : Function.Injective alt := fun _ _ h => (Quotient.exact h).1

theorem std_eq_alt {x : ℝ} (hx : x ≠ 0) : std x = alt x := Quotient.sound ⟨rfl, Or.inr hx⟩

theorem std_zero_ne_alt_zero : std 0 ≠ alt 0 := by
  intro h
  rcases (Quotient.exact h).2 with h' | h'
  · exact Bool.false_ne_true h'
  · exact h' rfl

theorem std_image_mem_iff (V : Set ℝ) (x : ℝ) : std x ∈ std '' V ↔ x ∈ V :=
  ⟨fun ⟨_, hy, h⟩ => std_injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem alt_mem_std_image_iff (V : Set ℝ) (x : ℝ) : alt x ∈ std '' V ↔ x ≠ 0 ∧ x ∈ V := by
  constructor
  · rintro ⟨y, hyV, hyx⟩
    have h := Quotient.exact hyx
    have h1 : y = x := h.1
    rcases h.2 with h' | h'
    · exact absurd h' (Bool.false_ne_true)
    · exact ⟨h1 ▸ h', h1 ▸ hyV⟩
  · rintro ⟨hx0, hxV⟩
    exact ⟨x, hxV, std_eq_alt hx0⟩

theorem preimage_std_image (V : Set ℝ) :
    q ⁻¹' (std '' V) = (V ×ˢ {false}) ∪ ((V ∩ {0}ᶜ) ×ˢ {true}) := by
  ext ⟨x, b⟩
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_inter_iff, Set.mem_compl_iff]
  cases b with
  | false =>
    change std x ∈ std '' V ↔ (x ∈ V ∧ false = false) ∨ (x ∈ V ∧ ¬x = 0) ∧ false = true
    rw [std_image_mem_iff]
    simp
  | true =>
    change alt x ∈ std '' V ↔ (x ∈ V ∧ true = false) ∨ (x ∈ V ∧ ¬x = 0) ∧ true = true
    rw [alt_mem_std_image_iff]
    constructor
    · rintro ⟨hx0, hxV⟩; exact Or.inr ⟨⟨hxV, hx0⟩, rfl⟩
    · rintro (⟨_, h⟩ | ⟨⟨hxV, hx0⟩, _⟩)
      · exact absurd h (by decide)
      · exact ⟨hx0, hxV⟩

theorem isOpen_std_image {V : Set ℝ} (hV : IsOpen V) : IsOpen (std '' V) := by
  rw [isOpen_coinduced]
  change IsOpen (q ⁻¹' (std '' V))
  rw [preimage_std_image]
  exact (hV.prod (isOpen_discrete _)).union
    ((hV.inter isOpen_compl_singleton).prod (isOpen_discrete _))

theorem isOpen_range_std : IsOpen (Set.range std) := by
  have h : Set.range std = std '' Set.univ := by ext p; simp
  rw [h]
  exact isOpen_std_image isOpen_univ

theorem continuous_std : Continuous std :=
  continuous_q.comp (continuous_id.prod_mk continuous_const)

/-- The inverse of `std` on its range. -/
def stdInv (p : TwoOrigin) : ℝ := if h : ∃ x, std x = p then Classical.choose h else 0

theorem stdInv_std (x : ℝ) : stdInv (std x) = x := by
  have h : ∃ y, std y = std x := ⟨x, rfl⟩
  simp only [stdInv, dif_pos h]
  exact std_injective (Classical.choose_spec h)

theorem std_stdInv {p : TwoOrigin} (hp : p ∈ Set.range std) : std (stdInv p) = p := by
  have h : ∃ x, std x = p := hp
  simp only [stdInv, dif_pos h]
  exact Classical.choose_spec h

theorem continuous_stdInv_subtype :
    Continuous fun p : ↥(Set.range std) => stdInv p.1 := by
  rw [continuous_def]
  intro V hV
  have hpre : (fun p : ↥(Set.range std) => stdInv p.1) ⁻¹' V = Subtype.val ⁻¹' (std '' V) := by
    ext ⟨p, hp⟩
    simp only [Set.mem_preimage]
    constructor
    · intro h
      exact ⟨stdInv p, h, std_stdInv hp⟩
    · rintro ⟨x, hxV, rfl⟩
      show stdInv (std x) ∈ V
      rw [stdInv_std]
      exact hxV
  rw [hpre]
  exact (isOpen_std_image hV).preimage continuous_subtype_val



/-! ## The second copy `alt` -/

theorem alt_image_mem_iff (V : Set ℝ) (x : ℝ) : alt x ∈ alt '' V ↔ x ∈ V :=
  ⟨fun ⟨_, hy, h⟩ => alt_injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem std_mem_alt_image_iff (V : Set ℝ) (x : ℝ) : std x ∈ alt '' V ↔ x ≠ 0 ∧ x ∈ V := by
  constructor
  · rintro ⟨y, hyV, hyx⟩
    have h := Quotient.exact hyx
    have h1 : y = x := h.1
    rcases h.2 with h' | h'
    · cases h'
    · exact ⟨h1 ▸ h', h1 ▸ hyV⟩
  · rintro ⟨hx0, hxV⟩
    exact ⟨x, hxV, (std_eq_alt hx0).symm⟩

theorem preimage_alt_image (V : Set ℝ) :
    q ⁻¹' (alt '' V) = ((V ∩ {0}ᶜ) ×ˢ {false}) ∪ (V ×ˢ {true}) := by
  ext ⟨x, b⟩
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_inter_iff, Set.mem_compl_iff]
  cases b with
  | false =>
    change std x ∈ alt '' V ↔ (x ∈ V ∧ ¬x = 0) ∧ false = false ∨ (x ∈ V ∧ false = true)
    rw [std_mem_alt_image_iff]
    constructor
    · rintro ⟨hx0, hxV⟩; exact Or.inl ⟨⟨hxV, hx0⟩, rfl⟩
    · rintro (⟨⟨hxV, hx0⟩, _⟩ | ⟨_, h⟩)
      · exact ⟨hx0, hxV⟩
      · exact absurd h (by decide)
  | true =>
    change alt x ∈ alt '' V ↔ (x ∈ V ∧ ¬x = 0) ∧ true = false ∨ (x ∈ V ∧ true = true)
    rw [alt_image_mem_iff]
    simp

theorem isOpen_alt_image {V : Set ℝ} (hV : IsOpen V) : IsOpen (alt '' V) := by
  rw [isOpen_coinduced]
  change IsOpen (q ⁻¹' (alt '' V))
  rw [preimage_alt_image]
  exact ((hV.inter isOpen_compl_singleton).prod (isOpen_discrete _)).union
    (hV.prod (isOpen_discrete _))

theorem isOpen_range_alt : IsOpen (Set.range alt) := by
  have h : Set.range alt = alt '' Set.univ := by ext p; simp
  rw [h]
  exact isOpen_alt_image isOpen_univ

theorem continuous_alt : Continuous alt :=
  continuous_q.comp (continuous_id.prod_mk continuous_const)

/-- The inverse of `alt` on its range. -/
def altInv (p : TwoOrigin) : ℝ := if h : ∃ x, alt x = p then Classical.choose h else 0

theorem altInv_alt (x : ℝ) : altInv (alt x) = x := by
  have h : ∃ y, alt y = alt x := ⟨x, rfl⟩
  simp only [altInv, dif_pos h]
  exact alt_injective (Classical.choose_spec h)

theorem alt_altInv {p : TwoOrigin} (hp : p ∈ Set.range alt) : alt (altInv p) = p := by
  have h : ∃ x, alt x = p := hp
  simp only [altInv, dif_pos h]
  exact Classical.choose_spec h

theorem continuous_altInv_subtype :
    Continuous fun p : ↥(Set.range alt) => altInv p.1 := by
  rw [continuous_def]
  intro V hV
  have hpre : (fun p : ↥(Set.range alt) => altInv p.1) ⁻¹' V =
      Subtype.val ⁻¹' (alt '' V) := by
    ext ⟨p, hp⟩
    simp only [Set.mem_preimage]
    constructor
    · intro h
      exact ⟨altInv p, h, alt_altInv hp⟩
    · rintro ⟨x, hxV, rfl⟩
      show altInv (alt x) ∈ V
      rw [altInv_alt]
      exact hxV
  rw [hpre]
  exact (isOpen_alt_image hV).preimage continuous_subtype_val

theorem range_std_union_range_alt : Set.range std ∪ Set.range alt = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨⟨x, b⟩, hp⟩ := Quotient.exists_rep p
  rw [← hp]
  cases b with
  | false => exact Or.inl ⟨x, rfl⟩
  | true =>
    by_cases hx : x = 0
    · subst hx
      exact Or.inr ⟨0, by unfold alt; rfl⟩
    · refine Or.inl ⟨x, ?_⟩
      rw [std_eq_alt hx]
      unfold alt
      rfl

/-! ## Charts into the half space `EuclideanHalfSpace 1` -/

/-- The Euclidean coordinate of a real number in `EuclideanSpace ℝ (Fin 1)`. -/
def euc1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => t)

theorem euc1_coord (t : ℝ) : euc1 t 0 = t := rfl

theorem euc1_apply_eq (y : EuclideanSpace ℝ (Fin 1)) : euc1 (y 0) = y := by
  ext i
  fin_cases i
  rfl

theorem continuous_euc1 : Continuous euc1 := by
  have h : euc1 = fun t => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm
      (fun _ : Fin 1 => t) := by
    funext t; ext i; rfl
  rw [h]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.continuous.comp
    (continuous_pi fun _ => continuous_id)

/-- A point of the closed half space with nonnegative coordinate `t`. -/
def hsPoint (t : ℝ) (ht : 0 ≤ t) : EuclideanHalfSpace 1 :=
  ⟨euc1 t, by rw [euc1_coord]; exact ht⟩

theorem hsPoint_coord (t : ℝ) (ht : 0 ≤ t) : (hsPoint t ht).1 0 = t := euc1_coord t

theorem isOpen_openHalfSpace : IsOpen {y : EuclideanHalfSpace 1 | 0 < y.1 0} := by
  have hcont : Continuous fun y : EuclideanHalfSpace 1 => y.1 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val
  exact isOpen_lt continuous_const hcont

/-- First chart: the `std` copy of `ℝ`, sent to `(0, ∞)` in the half space by `exp`. -/
def chartA : PartialHomeomorph TwoOrigin (EuclideanHalfSpace 1) where
  toFun p := hsPoint (Real.exp (stdInv p)) (Real.exp_pos _).le
  invFun y := std (Real.log (y.1 0))
  source := Set.range std
  target := {y : EuclideanHalfSpace 1 | 0 < y.1 0}
  map_source' := by
    intro p _
    show 0 < (hsPoint (Real.exp (stdInv p)) _).1 0
    rw [hsPoint_coord]
    exact Real.exp_pos _
  map_target' := by
    intro y _
    exact ⟨Real.log (y.1 0), rfl⟩
  left_inv' := by
    intro p hp
    show std (Real.log ((hsPoint (Real.exp (stdInv p)) _).1 0)) = p
    rw [hsPoint_coord, Real.log_exp, std_stdInv hp]
  right_inv' := by
    intro y hy
    show hsPoint (Real.exp (stdInv (std (Real.log (y.1 0))))) _ = y
    rw [stdInv_std]
    apply Subtype.ext
    show euc1 (Real.exp (Real.log (y.1 0))) = y.1
    rw [Real.exp_log hy]
    exact euc1_apply_eq y.1
  open_source := isOpen_range_std
  open_target := isOpen_openHalfSpace
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.subtype_mk ?_ _
    exact continuous_euc1.comp (Real.continuous_exp.comp continuous_stdInv_subtype)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have hproj : Continuous fun y : ↥{y : EuclideanHalfSpace 1 | 0 < y.1 0} => y.1.1 0 :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hlog : Continuous fun y : ↥{y : EuclideanHalfSpace 1 | 0 < y.1 0} =>
        Real.log (y.1.1 0) :=
      Real.continuousOn_log.comp_continuous hproj (fun y => by
        have hy : 0 < y.1.1 0 := y.2
        simpa using ne_of_gt hy)
    exact continuous_std.comp hlog

/-- Second chart: the `alt` copy of `ℝ`. -/
def chartB : PartialHomeomorph TwoOrigin (EuclideanHalfSpace 1) where
  toFun p := hsPoint (Real.exp (altInv p)) (Real.exp_pos _).le
  invFun y := alt (Real.log (y.1 0))
  source := Set.range alt
  target := {y : EuclideanHalfSpace 1 | 0 < y.1 0}
  map_source' := by
    intro p _
    show 0 < (hsPoint (Real.exp (altInv p)) _).1 0
    rw [hsPoint_coord]
    exact Real.exp_pos _
  map_target' := by
    intro y _
    exact ⟨Real.log (y.1 0), rfl⟩
  left_inv' := by
    intro p hp
    show alt (Real.log ((hsPoint (Real.exp (altInv p)) _).1 0)) = p
    rw [hsPoint_coord, Real.log_exp, alt_altInv hp]
  right_inv' := by
    intro y hy
    show hsPoint (Real.exp (altInv (alt (Real.log (y.1 0))))) _ = y
    rw [altInv_alt]
    apply Subtype.ext
    show euc1 (Real.exp (Real.log (y.1 0))) = y.1
    rw [Real.exp_log hy]
    exact euc1_apply_eq y.1
  open_source := isOpen_range_alt
  open_target := isOpen_openHalfSpace
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.subtype_mk ?_ _
    exact continuous_euc1.comp (Real.continuous_exp.comp continuous_altInv_subtype)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have hproj : Continuous fun y : ↥{y : EuclideanHalfSpace 1 | 0 < y.1 0} => y.1.1 0 :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hlog : Continuous fun y : ↥{y : EuclideanHalfSpace 1 | 0 < y.1 0} =>
        Real.log (y.1.1 0) :=
      Real.continuousOn_log.comp_continuous hproj (fun y => by
        have hy : 0 < y.1.1 0 := y.2
        simpa using ne_of_gt hy)
    exact continuous_alt.comp hlog

/-- **The line with two origins is a `ChartedSpace` over `EuclideanHalfSpace 1`.** -/
instance chartedSpace : ChartedSpace (EuclideanHalfSpace 1) TwoOrigin where
  atlas := {chartA, chartB}
  chartAt := fun p => if p ∈ Set.range std then chartA else chartB
  mem_chart_source := fun p => by
    by_cases hp : p ∈ Set.range std
    · simp only [if_pos hp]
      exact hp
    · have hp' : p ∈ Set.range alt := by
        have h := range_std_union_range_alt
        have : p ∈ Set.range std ∪ Set.range alt := by rw [h]; trivial
        exact this.resolve_left hp
      simp only [if_neg hp]
      exact hp'
  chart_mem_atlas := fun p => by
    by_cases hp : p ∈ Set.range std <;> simp [hp]

/-! ## Non-Hausdorffness -/

/-- Every neighbourhood of `std 0` contains `std t` for all small nonzero `t`. -/
theorem exists_small_of_mem_open_std {U : Set TwoOrigin} (hU : IsOpen U) (h0 : std 0 ∈ U) :
    ∃ ε > 0, ∀ t : ℝ, t ≠ 0 → |t| < ε → std t ∈ U := by
  have hpre : IsOpen (q ⁻¹' U) := isOpen_coinduced.mp hU
  have hmem : (0, false) ∈ q ⁻¹' U := h0
  obtain ⟨u, v, hu, hv, hu0, hv0, hsub⟩ := (isOpen_prod_iff.mp hpre) 0 false hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu 0 hu0
  refine ⟨ε, hε, fun t ht0 ht => ?_⟩
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hmem' : (t, false) ∈ u ×ˢ v := ⟨hball htball, hv0⟩
  exact hsub hmem'

/-- Every neighbourhood of `alt 0` contains `alt t` for all small nonzero `t`. -/
theorem exists_small_of_mem_open_alt {V : Set TwoOrigin} (hV : IsOpen V) (h0 : alt 0 ∈ V) :
    ∃ ε > 0, ∀ t : ℝ, t ≠ 0 → |t| < ε → alt t ∈ V := by
  have hpre : IsOpen (q ⁻¹' V) := isOpen_coinduced.mp hV
  have hmem : (0, true) ∈ q ⁻¹' V := h0
  obtain ⟨u, v, hu, hv, hu0, hv0, hsub⟩ := (isOpen_prod_iff.mp hpre) 0 true hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu 0 hu0
  refine ⟨ε, hε, fun t ht0 ht => ?_⟩
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hmem' : (t, true) ∈ u ×ˢ v := ⟨hball htball, hv0⟩
  exact hsub hmem'

/-- **The line with two origins is not Hausdorff.** -/
theorem not_t2Space : ¬ T2Space TwoOrigin := by
  intro h
  obtain ⟨U, V, hUo, hVo, hU0, hV0, hdisj⟩ := t2_separation std_zero_ne_alt_zero
  obtain ⟨ε, hε, hεU⟩ := exists_small_of_mem_open_std hUo hU0
  obtain ⟨δ, hδ, hδV⟩ := exists_small_of_mem_open_alt hVo hV0
  set t : ℝ := min ε δ / 2 with htdef
  have htpos : 0 < t := by
    have : 0 < min ε δ := lt_min hε hδ
    positivity
  have htne : t ≠ 0 := ne_of_gt htpos
  have htε : |t| < ε := by
    rw [abs_of_pos htpos]
    have : min ε δ ≤ ε := min_le_left _ _
    linarith
  have htδ : |t| < δ := by
    rw [abs_of_pos htpos]
    have : min ε δ ≤ δ := min_le_right _ _
    linarith
  have hstd : std t ∈ U := hεU t htne htε
  have halt : alt t ∈ V := hδV t htne htδ
  rw [std_eq_alt htne] at hstd
  exact Set.disjoint_left.mp hdisj hstd halt


/-! ## Concrete `ChartedSpace` data and the hypotheses of the `ReliefDuality` conjunct -/

theorem chartAt_eq (x : TwoOrigin) :
    chartedSpace.chartAt x = if x ∈ Set.range std then chartA else chartB := rfl

theorem chartA_coord_pos (p : TwoOrigin) : 0 < (chartA p).1 0 := by
  change 0 < euc1 (Real.exp (stdInv p)) 0
  rw [euc1_coord]
  exact Real.exp_pos _

theorem chartB_coord_pos (p : TwoOrigin) : 0 < (chartB p).1 0 := by
  change 0 < euc1 (Real.exp (altInv p)) 0
  rw [euc1_coord]
  exact Real.exp_pos _

theorem chartAt_coord_pos (p : TwoOrigin) : 0 < ((chartedSpace.chartAt p) p).1 0 := by
  rw [chartAt_eq]
  by_cases hp : p ∈ Set.range std
  · rw [if_pos hp]; exact chartA_coord_pos p
  · rw [if_neg hp]; exact chartB_coord_pos p

/-- Every point of the line with two origins is an interior point. -/
theorem interiorPoints_eq_univ :
    ImplicitAtlas.Full.HA.interiorPoints 1 TwoOrigin = Set.univ := by
  ext x
  simp only [ImplicitAtlas.Full.HA.interiorPoints, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact ⟨chartedSpace.chartAt x, chartedSpace.chart_mem_atlas x,
    chartedSpace.mem_chart_source x, chartAt_coord_pos x⟩

theorem boundaryPoints_eq_empty :
    ImplicitAtlas.Full.HA.boundaryPoints 1 TwoOrigin = ∅ := by
  rw [ImplicitAtlas.Full.HA.boundaryPoints, interiorPoints_eq_univ]
  simp

theorem isTameBoundarySubmanifold_empty :
    ImplicitAtlas.Full.HA.IsTameBoundarySubmanifold 1 TwoOrigin ∅ := by
  refine ⟨by simp [boundaryPoints_eq_empty], isClosed_empty, fun x => ?_⟩
  refine ⟨chartedSpace.chartAt x, chartedSpace.chart_mem_atlas x,
    chartedSpace.mem_chart_source x, (chartedSpace.chartAt x).source,
    (chartedSpace.chartAt x).open_source, chartedSpace.mem_chart_source x, subset_rfl, ?_⟩
  have hmem : (∅ : Set (EuclideanHalfSpace 1)) ∈ ImplicitAtlas.Full.HA.tameModels 1 := by
    unfold ImplicitAtlas.Full.HA.tameModels
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    trivial
  exact ⟨∅, hmem, by intro z _; simp⟩

/-- The hypotheses of the `ReliefDuality` conjunct of `verify_pr_ha_duality`
(`ChartedSpace (EuclideanHalfSpace 1) M`, `IsClosed X`, `IsTameBoundarySubmanifold n M N`)
are all satisfied by a non-Hausdorff space: the missing `[T2Space M]` is a genuine gap. -/
theorem exists_nonHausdorff_with_hypotheses :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 1) M),
      ¬ T2Space M ∧ ImplicitAtlas.Full.HA.interiorPoints 1 M = Set.univ ∧
      IsClosed (Set.univ : Set M) ∧ ImplicitAtlas.Full.HA.IsTameBoundarySubmanifold 1 M ∅ :=
  ⟨TwoOrigin, inferInstance, chartedSpace, not_t2Space, interiorPoints_eq_univ,
    isClosed_univ, isTameBoundarySubmanifold_empty⟩

end TwoOriginRefute
