import ImplicitAtlas.Specs.Full.FA.DegenerateDescent
import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Convolution
import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Graded

/-!
# Regression for `IsNovikovPresentation` with one action for all vertices

`IsNovikovPresentation E Γ act z M e` asks every scalar `s : S` to act on `M ≃ R[[P_z]]` through the
series `act s ∈ R[[H]]`, and `TwistedResolutionMapStatement` / `CountingDiagramStatement` ask for one
`act` for all vertices.

* `not_uniform_zero_one`: a scalar acting by `0` at one vertex and by the identity at another admits
  no common `act` (with a coefficient chosen vertex by vertex such presentations were allowed, and
  the `S`-linear dg-nerve diagrams asked for by the two statements do not exist in general).
* `natural_uniform`: the modules `R[[P_z]]` over `S = R[[H]]`, with `carrierEquiv = id`, satisfy the
  condition with `act` the inclusion `R[[H]] → (H → R)`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.NovikovUniformRegression

open scoped Classical

/-! ## Regression: the counterexample is excluded -/

section Excluded

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

lemma single_mem {T : Type} (gr : T → ℤ) (a : T → ℝ) (R : Type*) [CommRing R] (p : T) :
    (Pi.single p 1 : T → R) ∈ novikovSeries gr a := by
  have hsup : ∀ t, (Pi.single p 1 : T → R) t ≠ 0 → t = p := by
    intro t ht
    by_contra h
    exact ht (Pi.single_eq_of_ne h 1)
  refine ⟨(Set.finite_singleton (gr p)).subset ?_, fun M => (Set.finite_singleton p).subset ?_⟩
  · rintro n ⟨t, ht, rfl⟩
    exact congrArg gr (hsup t ht)
  · rintro t ⟨ht, _⟩
    exact hsup t ht

/-- A scalar acting by `0` at one vertex and by the identity at another admits no uniform `act`. -/
theorem not_uniform_zero_one (E : EquivariantFlowCategoryDiagram Z P H) {R : Type*} [CommRing R]
    [Nontrivial R] (Γ : GradedActionGroup H) {S : Type*} [Ring S] {G : GradedRingStr S} (s : S)
    (z z' : Z.cell 0) (p : P.gen z) (p' : P.gen z') (M M' : GradedModule S G)
    (e : M.carrier ≃ novikovSubmodule R (P.grade z) (P.action z))
    (e' : M'.carrier ≃ novikovSubmodule R (P.grade z') (P.action z'))
    (h0 : ∀ x, (e (s • x)).1 = 0) (h1 : ∀ x, (e' (s • x)).1 = (e' x).1) :
    ¬ ∃ act : S → (H → R),
      IsNovikovPresentation E Γ act z M e ∧ IsNovikovPresentation E Γ act z' M' e' := by
  rintro ⟨act, h, h'⟩
  letI : MulAction H (P.gen z) :=
    { smul := fun g q => E.gen.act z g q
      one_smul := E.gen.act_one z
      mul_smul := E.gen.act_mul z }
  letI : MulAction H (P.gen z') :=
    { smul := fun g q => E.gen.act z' g q
      one_smul := E.gen.act_one z'
      mul_smul := E.gen.act_mul z' }
  have hc : act s = 0 := by
    funext g
    set x := e.symm ⟨Pi.single p 1, single_mem _ _ R p⟩ with hxdef
    have hx : (e x).1 = Pi.single p 1 := by rw [hxdef, Equiv.apply_symm_apply]
    have hk := (h.2.2 s).2 x
    rw [h0, hx] at hk
    have hg := congrFun hk (g • p)
    unfold novikovAct at hg
    rw [finsum_eq_single _ g] at hg
    · rw [inv_smul_smul, Pi.single_eq_same, mul_one] at hg
      exact hg.symm
    · intro g' hg'
      rw [Pi.single_eq_of_ne, mul_zero]
      intro hcontra
      apply hg'
      have h2 : (g'⁻¹ * g) • p = p := by rw [mul_smul]; exact hcontra
      have h3 : g'⁻¹ * g = 1 := E.gen.free z _ p h2
      exact inv_mul_eq_one.mp h3
  set x' := e'.symm ⟨Pi.single p' 1, single_mem _ _ R p'⟩ with hxdef
  have hx' : (e' x').1 = Pi.single p' 1 := by rw [hxdef, Equiv.apply_symm_apply]
  have hk := (h'.2.2 s).2 x'
  rw [h1, hx', hc, novikovAct_zero_left] at hk
  have := congrFun hk p'
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

end Excluded

/-! ## Regression: the natural presentation over `R[[H]]` satisfies the new premise -/

section Natural

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {R : Type} [CommRing R] (Γ : GradedActionGroup H)

def novikovGrading : GradedRingStr (NovikovRing R Γ) where
  piece i := ((novikovPiece R Γ.gr Γ.a i).comap
    (novikovSubmodule R Γ.gr Γ.a).subtype).toAddSubgroup
  isInternal := novikovGraded (R := R) Γ.gr Γ.a
  one_mem := by
    refine ⟨novikovOne_mem Γ, ?_⟩
    intro t ht
    have h : Γ.gr 1 = 0 := by
      have h := Γ.gr_mul 1 1
      rw [one_mul] at h
      omega
    change (novikovOne t : R) = 0
    have hn : t ≠ 1 := fun e => ht ((congrArg Γ.gr e).trans h)
    simp [novikovOne, hn]
  mul_mem := by
    intro i j u v hu hv
    exact ⟨(u * v).property, novikovConvGraded Γ i j u.val v.val u.property hu.2 v.property hv.2⟩

theorem natural_uniform (E : EquivariantFlowCategoryDiagram Z P H)
    (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) :
    ∃ obj : Z.cell 0 → GradedModule.{0, 0} (NovikovRing R Γ) (novikovGrading Γ),
    ∃ e : ∀ z, (obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z),
    ∃ act : NovikovRing R Γ → (H → R), ∀ z, IsNovikovPresentation E Γ act z (obj z) (e z) := by
  letI mz : ∀ z, MulAction H (P.gen z) := fun z =>
    { smul := fun g p => E.gen.act z g p
      one_smul := E.gen.act_one z
      mul_smul := E.gen.act_mul z }
  let Q : ∀ z, GradedActionSet Γ (P.gen z) := fun z =>
    { gr := P.grade z
      a := P.action z
      gr_smul := fun h p => by
        show P.grade z (E.gen.act z h p) = Γ.gr h + P.grade z p
        rw [hΓ.1]; exact E.gen.grade_act z h p
      a_smul := fun h p => by
        show P.action z (E.gen.act z h p) = Γ.a h + P.action z p
        rw [hΓ.2]; exact E.gen.action_act z h p
      free := E.gen.free z }
  letI mm : ∀ z, Module (NovikovRing R Γ) ↥(novikovSubmodule R (P.grade z) (P.action z)) :=
    fun z => NovikovRing.moduleOfSet (Q z)
  have hsmul : ∀ (z : Z.cell 0) (i j : ℤ) (s : NovikovRing R Γ)
      (x : ↥(novikovSubmodule R (P.grade z) (P.action z))),
      s ∈ (novikovGrading Γ).piece i →
      x.1 ∈ novikovPiece R (P.grade z) (P.action z) j →
      (s • x).1 ∈ novikovPiece R (P.grade z) (P.action z) (i + j) := by
    intro z i j s x hs hx
    refine ⟨(s • x).2, fun p hp => ?_⟩
    show novikovAct s.1 x.1 p = 0
    unfold novikovAct
    apply finsum_eq_zero_of_forall_eq_zero
    intro g
    by_cases hg : Γ.gr g = i
    · have h2 : P.grade z (g⁻¹ • p) ≠ j := by
        intro h3
        apply hp
        have h4 := (Q z).gr_smul g (g⁻¹ • p)
        rw [smul_inv_smul] at h4
        change P.grade z p = Γ.gr g + P.grade z (g⁻¹ • p) at h4
        omega
      rw [hx.2 _ h2, mul_zero]
    · have h5 : s.1 g = 0 := hs.2 g hg
      rw [h5, zero_mul]
  let obj : Z.cell 0 → GradedModule.{0, 0} (NovikovRing R Γ) (novikovGrading Γ) := fun z =>
    { carrier := ↥(novikovSubmodule R (P.grade z) (P.action z))
      module := mm z
      piece := fun k => ((novikovPiece R (P.grade z) (P.action z) k).comap
        (novikovSubmodule R (P.grade z) (P.action z)).subtype).toAddSubgroup
      isInternal := novikovGraded (R := R) (P.grade z) (P.action z)
      smul_mem := fun {i j s x} hs hx => hsmul z i j s x hs hx }
  refine ⟨obj, fun z => Equiv.refl _, fun s => s.1, fun z => ?_⟩
  exact ⟨fun _ _ => rfl, fun _ _ => Iff.rfl, fun s => ⟨s.2, fun _ => rfl⟩⟩

end Natural

end ImplicitAtlas.Full.FA.NovikovUniformRegression
end
