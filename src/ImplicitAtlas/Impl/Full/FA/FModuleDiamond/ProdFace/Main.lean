import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Cases

/-! # Local confluence of a product and a face map (FA02DM)
Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.1,
(7.1.1), (7.1.2), (7.1.6), Definition 7.1.4 (iii), Definition 7.1.7: if a decomposition `u` is
coarsened to `v₁` by one product and to `v₂` by one face map, then the two elementary operations
become equal after one further face map on `v₁` and one further product on `v₂`, both ending at
the common decomposition `prodFaceW`.  The square commutes factor by factor (`hcomp_all`): at the
merged pair by `prod_face_left`/`prod_face_right`, elsewhere by transport. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors ProdFaceDiamond
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P}

namespace FModule

/-- The square of Pardon (7.1.6) for the chosen positions of the four elementary operations. -/
theorem prodFace_square (W : FModule C P) {u v₁ v₂ : FlowFactors t}
    (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace)
    (p₁ : c₁.ProductPosition h₁)
    (q₁ : (prodFaceD₁ c₁ h₁ c₂ h₂).FacePosition (prodFaceD₁_isFace c₁ h₁ c₂ h₂))
    (p₂ : c₂.FacePosition h₂)
    (q₂ : (prodFaceD₂ c₁ c₂ h₂).ProductPosition (prodFaceD₂_isProd c₁ h₁ c₂ h₂)) :
    W.productStep p₁ ≫ W.faceStep q₁ = W.faceStep p₂ ≫ W.productStep q₂ := by
  unfold FModule.productStep FModule.faceStep
  simp only [Category.assoc]
  have hA : ∀ (X : Fin v₁.m → C) {Y : C}
      (f : tensorFam (prodFaceW c₁ c₂ h₂).m
        (fun i => X (i.cast (prodFaceD₁_isFace c₁ h₁ c₂ h₂).1)) ⟶ Y),
      eqToHom (tensorFam_cast (prodFaceD₁_isFace c₁ h₁ c₂ h₂).1 X) ≫ f = f :=
    fun X Y f => Category.id_comp f
  rw [hA]
  exact bridge h₁.1 h₂.1 (prodFaceD₂_isProd c₁ h₁ c₂ h₂).1
    (fun j => W.obj (u.factor j)) (fun i => W.obj (v₁.factor i))
    (fun i => W.obj ((prodFaceW c₁ c₂ h₂).factor i)) (fun j => W.obj (v₂.factor j))
    p₁.slot q₂.slot (Fin.ext (slot₂_val c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂))
    (W.productComponent p₁) (fun i => W.faceComponent q₁ i) (W.faceComponent p₂)
    (W.productComponent q₂) (fun i => hcomp_all W c₁ h₁ c₂ h₂ p₁ p₂ q₁ q₂ i)

/-- **Pardon (7.1.6): local confluence of a product and a face map.** -/
theorem elemStep_diamond_prod_face (W : FModule C P) {u v₁ v₂ : FlowFactors t}
    (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    W.Diamond c₁ (Or.inl h₁) c₂ (Or.inr h₂) := by
  right
  refine ⟨prodFaceW c₁ c₂ h₂, prodFaceD₁ c₁ h₁ c₂ h₂, Or.inr (prodFaceD₁_isFace c₁ h₁ c₂ h₂),
    prodFaceD₂ c₁ c₂ h₂, Or.inl (prodFaceD₂_isProd c₁ h₁ c₂ h₂), ?_⟩
  rw [W.elemStep_prod (Or.inl h₁) (c₁.productPosition h₁),
    W.elemStep_face (Or.inr (prodFaceD₁_isFace c₁ h₁ c₂ h₂))
      ((prodFaceD₁ c₁ h₁ c₂ h₂).facePosition (prodFaceD₁_isFace c₁ h₁ c₂ h₂)),
    W.elemStep_face (Or.inr h₂) (c₂.facePosition h₂),
    W.elemStep_prod (Or.inl (prodFaceD₂_isProd c₁ h₁ c₂ h₂))
      ((prodFaceD₂ c₁ c₂ h₂).productPosition (prodFaceD₂_isProd c₁ h₁ c₂ h₂))]
  exact W.prodFace_square c₁ h₁ c₂ h₂ (c₁.productPosition h₁) _ (c₂.facePosition h₂) _

end FModule

end ImplicitAtlas.Full.FA
end
