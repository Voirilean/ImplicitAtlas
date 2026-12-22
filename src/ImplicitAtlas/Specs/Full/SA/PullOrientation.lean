import ImplicitAtlas.Specs.Full.SA.FaceCech

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J : Type} [LinearOrder I] [LinearOrder J]
/-! Pardon A.4, footnote 42 (p. 119), and Definitions A.9.2–4 (pp. 130–131).
Choose increasing orientations. The sign is integral to act on all coefficient modules. -/
def inversions (g : I → J) (S : Finset I) : ℕ :=
  ((S ×ˢ S).filter (fun ab => ab.1 < ab.2 ∧ g ab.2 < g ab.1)).card

def pullSign (g : I → J) (S : Finset I) : ℤ := (-1) ^ inversions g S

/-- Coefficient maps over the image of each simplex, natural under face inclusions. -/
structure PullDatum {R : Type} [CommRing R] (g : I → J)
    (A : FaceSystem R I) (B : FaceSystem R J) where
  app : ∀ S : Finset I, B.obj (S.image g) ⟶ A.obj S
  naturality : ∀ S T (h : S ⊆ T),
    B.map _ _ (Finset.image_subset_image h) ≫ app T = app S ≫ A.map S T h

end ImplicitAtlas.Full.SA
end
