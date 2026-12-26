import ImplicitAtlas.Specs.Full.FA.DegenerateDescent

/-!
# Diagonal twisted coefficients over degenerate edges (Pardon §7.7, Prop. 7.7.4)

Ingredients of the implication `DegenerateDiagonalRegular → DegenerateDiagonalUnit`:

* a flow space with no points has vanishing twisted coefficient;
* on the diagonal of (7.6.1) over a degenerate 2-simplex the off-diagonal terms and the differential
  terms vanish, by condition (ii) of Def. 7.7.6 and the strict increase of the action along flows
  over a vertex (Def. 7.1.3), so that the diagonal coefficient is idempotent, hence `1` once it is a
  unit.

The local count at the diagonal point (that the coefficient is `±1`) is not proved here.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

open CategoryTheory CategoryTheory.Limits
open scoped Classical

/-- A triple in the support of a space-valued F-module has a nonempty space (Def. 7.1.6). -/
theorem FModule.nonempty_of_supp {Z : SemiBase} {P : Generators Z} (W : FModule TopCat P)
    (t : FlowTriple P) (ht : W.Supp t) : Nonempty (W.obj t) := by
  induction ht with
  | nonzero t h =>
    by_contra hne
    haveI : IsEmpty (W.obj t) := not_nonempty_iff.mp hne
    refine h ⟨IsInitial.ofUniqueHom
      (fun Y => (⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩ : C(W.obj t, Y)))
      (fun Y m => ?_)⟩
    ext x
    exact isEmptyElim (α := W.obj t) x
  | prod t k q hl hr _ _ iha ihb =>
    obtain ⟨x⟩ := iha
    obtain ⟨y⟩ := ihb
    exact ⟨W.prod t k q hl hr ((TopCat.tensorHomeo (W.obj (t.left k q hl))
      (W.obj (t.right k q hr))).symm (x, y))⟩
  | face t k h0 hn _ ih =>
    obtain ⟨x⟩ := ih
    exact ⟨W.face t k h0 hn x⟩

/-- A flow triple with empty flow space has twisted coefficient `0` (Def. 7.7.3): the chain `λ̃`
lives in the zero complex. -/
theorem twistedCoefficient_eq_zero_of_isEmpty {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
    (ρ : ResolutionData E A ω R n) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (hempty : IsEmpty (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj t)) :
    twistedCoefficient ρ t = 0 := by
  have hQ : ¬ ρ.replacement.Q.Supp t := fun hQ => by
    obtain ⟨x⟩ := FModule.nonempty_of_supp _ t
      (ρ.obstruction_supp t ((ρ.replacement.supp t).mp hQ))
    exact isEmptyElim x
  have hzero : IsInitialObj (ρ.replacement.Q.obj t) := by
    by_contra h
    exact hQ (FModule.Supp.nonzero t h)
  obtain ⟨hI⟩ := hzero
  have hid : 𝟙 (ρ.replacement.Q.obj t) = 0 := hI.hom_ext _ _
  have hlam : ρ.lamTilde t = 0 := by
    have h := congrArg (fun f => (f.f (FreeResolution.cochainDegree t)).hom (ρ.lamTilde t)) hid
    simpa using h
  unfold twistedCoefficient
  split
  · rw [hlam]
    simp
  · rfl

/-- The diagonal of (7.6.1) over a degenerate 2-simplex whose three faces are one loop (Def. 7.7.6,
Prop. 7.7.4).  `c`, `h`, `d` are the coefficient matrices of the loop, of the 2-simplex and of the
vertex; `V`, `E₁`, `E₂` say which flow spaces over the vertex and its degeneracies are nonempty.
If `c p p` is a unit then `c p p = 1`. -/
theorem diagonal_coefficient_eq_one {T R : Type*} [CommRing R] (a : T → ℝ) (V E₁ E₂ : T → T → Prop)
    (c h d : T → T → R)
    (hV : ∀ p q, V p q → a p < a q)
    (h₁ : ∀ p q, p ≠ q → E₁ p q → V p q) (h₂ : ∀ p q, p ≠ q → E₂ p q → V p q)
    (hc : ∀ p q, c p q ≠ 0 → E₁ p q) (hh : ∀ p q, h p q ≠ 0 → E₂ p q)
    (hd : ∀ p q, d p q ≠ 0 → V p q)
    (p : T) (s t : R)
    (hrel : c p p = (∑ᶠ q, c p q * c q p) + s * (∑ᶠ q, d p q * h q p) +
      t * (∑ᶠ q, h p q * d q p))
    (hunit : IsUnit (c p p)) : c p p = 1 := by
  have hVlt : ∀ q, V p q → V q p → False := fun q hpq hqp =>
    lt_asymm (hV p q hpq) (hV q p hqp)
  have hVirr : ¬ V p p := fun hpp => lt_irrefl _ (hV p p hpp)
  have hdp : d p p = 0 := by
    by_contra hne
    exact hVirr (hd p p hne)
  have hcross : (∑ᶠ q, c p q * c q p) = c p p * c p p := by
    refine finsum_eq_single _ p fun q hq => ?_
    by_contra hne
    exact hVlt q (h₁ p q (Ne.symm hq) (hc p q (left_ne_zero_of_mul hne)))
      (h₁ q p hq (hc q p (right_ne_zero_of_mul hne)))
  have hdh : (∑ᶠ q, d p q * h q p) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_cases hq : q = p
    · subst hq
      rw [hdp, zero_mul]
    by_contra hne
    exact hVlt q (hd p q (left_ne_zero_of_mul hne))
      (h₂ q p hq (hh q p (right_ne_zero_of_mul hne)))
  have hhd : (∑ᶠ q, h p q * d q p) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_cases hq : q = p
    · subst hq
      rw [hdp, mul_zero]
    by_contra hne
    exact hVlt q (h₂ p q (Ne.symm hq) (hh p q (left_ne_zero_of_mul hne)))
      (hd q p (right_ne_zero_of_mul hne))
  rw [hcross, hdh, hhd, mul_zero, mul_zero, add_zero, add_zero] at hrel
  exact hunit.mul_left_cancel (by rw [mul_one]; exact hrel.symm)

end ImplicitAtlas.Full.FA
end
