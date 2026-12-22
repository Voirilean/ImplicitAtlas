import VirtualFundamentalClass.Specs.VirtualFundamentalClass

/-! Rational relative singular chains of pairs, after Pardon, Remark 4.2.2
and the pushforwards of §2.3.4, equations (2.3.12)–(2.3.16). -/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chain map of the inclusion of a subspace. -/
def relativeInclusion (A : Set X) : VFC.CQ ↥A ⟶ VFC.CQ X :=
  VFC.chainsQ.map (X := TopCat.of ↥A) (Y := TopCat.of X)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))

/-- Relative chains of (X,A). For chains supported on Z, take A = Zᶜ. -/
def relativeChains (A : Set X) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  cokernel (relativeInclusion A)

/-- The projection of absolute chains to relative chains. -/
def relativeπ (A : Set X) : VFC.CQ X ⟶ relativeChains A :=
  cokernel.π (relativeInclusion A)

instance relativeπ_epi (A : Set X) : Epi (relativeπ A) := by
  unfold relativeπ
  infer_instance

/-- A continuous map of pairs induces a chain map on the quotients. -/
def relativeMap (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    relativeChains A ⟶ relativeChains B := by
  refine cokernel.desc (relativeInclusion A)
    (VFC.chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f ≫ relativeπ B) ?_
  let g : C(↥A, ↥B) :=
    ⟨fun a => ⟨f a, hf a.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have square : relativeInclusion A ≫
      VFC.chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f =
      VFC.chainsQ.map (X := TopCat.of ↥A) (Y := TopCat.of ↥B) g ≫ relativeInclusion B := by
    unfold relativeInclusion
    rw [← VFC.chainsQ.map_comp, ← VFC.chainsQ.map_comp]
    rfl
  rw [← Category.assoc, square, Category.assoc]
  unfold relativeπ
  rw [cokernel.condition, comp_zero]

/-- Naturality of the quotient projection for maps of pairs. -/
theorem relativeMap_comm (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    relativeπ A ≫ relativeMap A B f hf =
      VFC.chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f ≫ relativeπ B := by
  unfold relativeπ relativeMap
  exact cokernel.π_desc _ _ _

end ImplicitAtlas
end
