import ImplicitAtlas.Impl.Full.SA.DerivedLimit.Maps

/-!
# Derived limits, their functoriality and cofinal restriction
Pardon v6, Appendix A.9.2, (A.9.3)–(A.9.7). The construction of the
two maps is independent of the comparison statements at the end.
-/
noncomputable section
namespace ImplicitAtlas.Full.SA
open CategoryTheory Opposite

variable {R I J K : Type} [CommRing R] [Preorder I] [Preorder J] [Preorder K]
variable {F G H : InverseComplex R I}

/-- Coefficient change on the product complex in Definition A.9.5. -/
def derivedLimitMap (a : InverseComplex.Hom F G) : derivedLimit F ⟶ derivedLimit G :=
  F.alongMap (⟨id, monotone_id⟩ : I →o I) (G := G) a

theorem derivedLimitMap_apply (a : InverseComplex.Hom F G) (n : ℤ)
    (x : (derivedLimit F).X n) (q : ℕ) (σ : Fin (q+1) →o I) :
    (derivedLimitMap a).f n x q σ = (a.app (σ 0)).f (n-q) (x q σ) := rfl

theorem derivedLimitMap_id (F : InverseComplex R I) :
    derivedLimitMap (InverseComplex.Hom.id F) = 𝟙 (derivedLimit F) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

theorem derivedLimitMap_comp (a : InverseComplex.Hom F G) (b : InverseComplex.Hom G H) :
    derivedLimitMap (a.comp b) = derivedLimitMap a ≫ derivedLimitMap b := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

/-- No boundedness condition is placed on the complexes. -/
def derivedLimitFunctor (R I : Type) [CommRing R] [Preorder I] :
    InverseComplex R I ⥤ CochainComplex (ModuleCat.{0} R) ℤ where
  obj := derivedLimit
  map := derivedLimitMap
  map_id := derivedLimitMap_id
  map_comp := derivedLimitMap_comp

/-- The arrow of (A.9.6) exists along every monotone map. -/
def limitRestriction (F : InverseComplex R I) (u : J →o I) :
    derivedLimit F ⟶ derivedLimit (F.reindex u) :=
  F.alongMap u (InverseComplex.Hom.id _)

theorem limitRestriction_apply (F : InverseComplex R I) (u : J →o I) (n : ℤ)
    (x : (derivedLimit F).X n) (q : ℕ) (σ : Fin (q+1) →o J) :
    (limitRestriction F u).f n x q σ = x q (u.comp σ) := rfl

theorem limitRestriction_id (F : InverseComplex R I) :
    limitRestriction F (⟨id, monotone_id⟩ : I →o I) = 𝟙 (derivedLimit F) := derivedLimitMap_id F

theorem limitRestriction_comp (F : InverseComplex R I) (u : J →o I) (v : K →o J) :
    limitRestriction F (u.comp v) =
      limitRestriction F u ≫ limitRestriction (F.reindex u) v := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

def InverseComplex.Hom.reindex (a : InverseComplex.Hom F G) (u : J →o I) :
    InverseComplex.Hom (F.reindex u) (G.reindex u) where
  app j := a.app (u j)
  comm h := a.comm (u.mono h)

theorem limitRestriction_naturality (a : InverseComplex.Hom F G) (u : J →o I) :
    derivedLimitMap a ≫ limitRestriction G u =
    limitRestriction F u ≫ derivedLimitMap (a.reindex u) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

/-- The complex of an inverse system of modules placed in degree zero. -/
def degreeZeroSystem (A : Iᵒᵖ ⥤ ModuleCat.{0} R) : InverseComplex R I :=
  InverseComplex.ofFunctor
    (A ⋙ HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0)

/-- Definition A.9.6. Use R = ℤ for abelian groups. -/
def higherLimit (A : Iᵒᵖ ⥤ ModuleCat.{0} R) (i : ℕ) : ModuleCat.{0} R :=
  (derivedLimit (degreeZeroSystem A)).homology (i : ℤ)

/-- The arrow of (A.9.5), defined on cohomology of the actual restriction. -/
def higherRestriction (A : Iᵒᵖ ⥤ ModuleCat.{0} R) (u : J →o I) (i : ℕ) :
    higherLimit A i ⟶ higherLimit (u.monotone.functor.op ⋙ A) i :=
  HomologicalComplex.homologyMap (limitRestriction (degreeZeroSystem A) u) (i : ℤ)

/-- Nonempty directed index set, permitting a preorder. -/
def DirectedIndices (I : Type) [Preorder I] : Prop :=
  Nonempty I ∧ ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k

/-- Weak monotonicity is part of the type of u. -/
def CofinalIndices (u : J →o I) : Prop := ∀ i : I, ∃ j : J, i ≤ u j

/-- Pardon A.9.7, equation (A.9.5), as a separate proposition. -/
def HigherLimitCofinality (R I J : Type) [CommRing R] [Preorder I] [Preorder J] : Prop :=
  DirectedIndices I → DirectedIndices J → ∀ (u : J →o I), CofinalIndices u →
    ∀ (A : Iᵒᵖ ⥤ ModuleCat.{0} R) (i : ℕ), IsIso (higherRestriction A u i)

/-- Pardon A.9.7, equation (A.9.6). -/
def DerivedLimitCofinality (R I J : Type) [CommRing R] [Preorder I] [Preorder J] : Prop :=
  DirectedIndices I → DirectedIndices J → ∀ (u : J →o I), CofinalIndices u →
    ∀ F : InverseComplex R I, QuasiIso (limitRestriction F u)

/-- Pardon A.9.8, equation (A.9.7). -/
def DerivedLimitPreservesQuasiIso (R I : Type) [CommRing R] [Preorder I] : Prop :=
  DirectedIndices I → ∀ {F G : InverseComplex R I} (a : InverseComplex.Hom F G),
    (∀ i : I, QuasiIso (a.app i)) → QuasiIso (derivedLimitMap a)

/-- The comparison (A.9.5) follows by applying (A.9.6) to degree zero. -/
theorem higherLimitCofinality_of_derived (h : DerivedLimitCofinality R I J) :
    HigherLimitCofinality R I J := by
  intro hI hJ u hu A i
  haveI := h hI hJ u hu (degreeZeroSystem A)
  unfold higherRestriction
  infer_instance

/-- Embed coefficient changes into degree zero before deriving. -/
def degreeZeroMap {A B : Iᵒᵖ ⥤ ModuleCat.{0} R} (a : A ⟶ B) :
    InverseComplex.Hom (degreeZeroSystem A) (degreeZeroSystem B) :=
  InverseComplex.Hom.ofNatTrans (whiskerRight a
    (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0))

/-- Functoriality of the groups (A.9.4). -/
def higherLimitFunctor (R I : Type) [CommRing R] [Preorder I] (i : ℕ) :
    (Iᵒᵖ ⥤ ModuleCat.{0} R) ⥤ ModuleCat.{0} R where
  obj A := higherLimit A i
  map a := HomologicalComplex.homologyMap (derivedLimitMap (degreeZeroMap a)) (i : ℤ)
  map_id A := by
    have h : degreeZeroMap (𝟙 A) = InverseComplex.Hom.id (degreeZeroSystem A) := by
      apply InverseComplex.Hom.ext
      funext j
      exact (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map_id (A.obj (op j))
    dsimp only
    rw [h, derivedLimitMap_id, HomologicalComplex.homologyMap_id]
    rfl
  map_comp {A B C} a b := by
    have h : degreeZeroMap (a ≫ b) = (degreeZeroMap a).comp (degreeZeroMap b) := by
      apply InverseComplex.Hom.ext
      funext j
      exact (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map_comp
        (a.app (op j)) (b.app (op j))
    dsimp only
    rw [h, derivedLimitMap_comp, HomologicalComplex.homologyMap_comp]

theorem higherRestriction_naturality {A B : Iᵒᵖ ⥤ ModuleCat.{0} R}
    (a : A ⟶ B) (u : J →o I) (i : ℕ) :
    (higherLimitFunctor R I i).map a ≫ higherRestriction B u i =
      higherRestriction A u i ≫ (higherLimitFunctor R J i).map
        (whiskerLeft u.monotone.functor.op a) := by
  have h := congrArg (fun m => HomologicalComplex.homologyMap m (i : ℤ))
    (limitRestriction_naturality (degreeZeroMap a) u)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h

end ImplicitAtlas.Full.SA
end
