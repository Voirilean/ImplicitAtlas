import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# HA06 · elementary consequences of the definitions

Zero padding of the support complexes in degrees above the top chain degree, and the
unfolding lemmas for the orientation K-sheaf (definitional, not the duality statements).
-/

noncomputable section
namespace ImplicitAtlas.Full.HA

open CategoryTheory CategoryTheory.Limits

/-- `C_{m-•}(X, X ∖ S)` vanishes in cochain degrees above `m` (negative chain degree). -/
theorem supportSet_obj_isZero_of_lt (R : Type) [CommRing R] (m q : ℤ) {X : Type}
    [TopologicalSpace X] (S : Set X) (h : m < q) :
    IsZero (((supportSet R m X).obj S).X q) :=
  regrade_isZero_of_lt R m q _ h

/-- The K-presheaf `supportKComplex` has the pair complex of `Kᶜ` as its value on `K`. -/
theorem supportKComplex_obj (R : Type) [CommRing R] (m : ℤ) {X : Type} [TopologicalSpace X]
    (K : KSet X) :
    (supportKComplex R m X).obj K = (regradeFunctor R m).obj (singularPair R K.1ᶜ) :=
  rfl

/-- The value of the orientation K-sheaf is the local orientation module `H_n(X, X ∖ K)`. -/
theorem orientationK_obj (R : Type) [CommRing R] (n : ℕ) (X : Type) [TopologicalSpace X]
    (K : KSet X) : (orientationK R n X).obj K = localOrientation R n K :=
  rfl

/-- The restriction maps of the orientation K-sheaf are those induced on `H_n` by the
identity map of pairs. -/
theorem orientationK_res (R : Type) [CommRing R] (n : ℕ) (X : Type) [TopologicalSpace X]
    (K L : KSet X) (h : L ≤ K) :
    (orientationK R n X).res K L h = localOrientationRes R n K L h :=
  rfl

/-- Restriction on the orientation K-sheaf is the identity on a repeated compact set. -/
theorem localOrientationRes_self (R : Type) [CommRing R] (n : ℕ) {X : Type}
    [TopologicalSpace X] (K : KSet X) :
    localOrientationRes R n K K (Set.Subset.refl K.1) = 𝟙 (localOrientation R n K) :=
  (orientationK R n X).res_id K

/-- Transitivity of the restriction maps of the orientation K-sheaf. -/
theorem localOrientationRes_comp (R : Type) [CommRing R] (n : ℕ) {X : Type}
    [TopologicalSpace X] (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) :
    localOrientationRes R n K L h ≫ localOrientationRes R n L M g =
      localOrientationRes R n K M (g.trans h) :=
  (orientationK R n X).res_comp K L M h g

end ImplicitAtlas.Full.HA
end
