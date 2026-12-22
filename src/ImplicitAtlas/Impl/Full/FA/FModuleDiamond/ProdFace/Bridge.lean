import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Natural

/-! # Reindexing of tensor words in the product-face square (support for FA02DM)
Pardon §7.1, (7.1.6): the transports `tensorFam_cast` along the equalities of the numbers of
factors can be moved to the front, and then the square is the abstract local-confluence square of
`diamond_pair`. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.ProdFaceDiamond
open CategoryTheory MonoidalCategory ImplicitAtlas.Full.FA
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem eqToHom_tensorFam_cast_self {n : ℕ} (e : n = n) (X : Fin n → C) :
    eqToHom (tensorFam_cast e X) = 𝟙 _ := rfl

/-- The square of Pardon (7.1.6) for a product followed by a face map versus a face map followed
by a product, with all reindexings of the tensor words made explicit. -/
theorem bridge {n mu m2 : ℕ} (e1 : n + 1 = mu) (e2 : m2 = mu) (e3 : n + 1 = m2)
    (U : Fin mu → C) (Z V : Fin n → C) (Y : Fin m2 → C) (s s₂ : Fin n) (hs : s₂ = s)
    (pc : ∀ i, pairFam (fun j : Fin (n + 1) => U (j.cast e1)) s i ⟶ Z i)
    (fc : ∀ i, Z i ⟶ V i)
    (F : ∀ j : Fin m2, U (j.cast e2) ⟶ Y j)
    (pc₂ : ∀ i, pairFam (fun j : Fin (n + 1) => Y (j.cast e3)) s₂ i ⟶ V i)
    (hcomp : ∀ i, pc i ≫ fc i =
      pairMap (X := fun j : Fin (n + 1) => U (j.cast e1))
        (Y := fun j : Fin (n + 1) => Y (j.cast e3)) (fun j => F (j.cast e3)) s i ≫
        eqToHom (congrArg (fun k => pairFam (fun j : Fin (n + 1) => Y (j.cast e3)) k i) hs.symm) ≫
          pc₂ i) :
    eqToHom (tensorFam_cast e1 U) ≫ tensorPair n (fun j => U (j.cast e1)) s ≫
        tensorFamMap n pc ≫ tensorFamMap n fc =
      eqToHom (tensorFam_cast e2 U) ≫ tensorFamMap m2 F ≫ eqToHom (tensorFam_cast e3 Y) ≫
        tensorPair n (fun j => Y (j.cast e3)) s₂ ≫ tensorFamMap n pc₂ := by
  subst hs
  subst e3
  subst e2
  simp only [eqToHom_tensorFam_cast_self, Category.id_comp]
  have h' : ∀ i, pc i ≫ fc i = pairMap (X := fun j : Fin (n + 1) => U (j.cast e1))
      (Y := fun j : Fin (n + 1) => Y (j.cast rfl)) (fun j => F (j.cast rfl)) s₂ i ≫ pc₂ i := by
    intro i
    simpa using hcomp i
  have := diamond_pair (X := fun j : Fin (n + 1) => U (j.cast e1))
    (Y := fun j : Fin (n + 1) => Y (j.cast rfl)) s₂ pc fc (fun j => F (j.cast rfl)) pc₂ h'
  simp only [Category.assoc] at this ⊢
  exact this

end ImplicitAtlas.Full.FA.ProdFaceDiamond
end
