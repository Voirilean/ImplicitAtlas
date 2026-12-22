import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceJoin.Main
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.FaceComponents.Main

/-! # The face-face local diamond of Pardon (7.1.6)
For an F-module `W` and two elementary face coarsenings `c₁ : u ⟶ v₁`, `c₂ : u ⟶ v₂` (one new
vertex inserted into the chain of `u` in each), the two maps `elemStep c₁`, `elemStep c₂` on the
tensor word either agree up to transport (the decompositions coincide) or can be completed to a
square of elementary face steps `elemStep c₁ ≫ elemStep d₁ = elemStep c₂ ≫ elemStep d₂`.

The common refinement `w` and the two completing faces `d₁`, `d₂` with distinct gaps come from
`Coarsens.face_join` (FA02DFJ).  Two successive `faceStep`s are one componentwise map after one
transport of the tensor word (`faceStep_comp`, using the naturality `tensorFamMap_cast` of the
reindexing of a tensor word), so the square reduces, factor by factor, to
`faceComponent_square` (FA02DFC), which is `FModule.face_face` on the factor containing both inserted
vertices, and functoriality of the transports on the other factors. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Naturality of the reindexing `tensorFam_cast` of a tensor word along `n = m`. -/
theorem tensorFamMap_cast {n m : ℕ} (e : n = m) {X Y : Fin m → C} (f : ∀ i, X i ⟶ Y i) :
    tensorFamMap m f ≫ eqToHom (tensorFam_cast e Y) =
      eqToHom (tensorFam_cast e X) ≫
        tensorFamMap n (X := fun i => X (i.cast e)) (Y := fun i => Y (i.cast e))
          (fun i => f (i.cast e)) := by
  subst e
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

namespace FModule
variable (W : FModule C P)

/-- Two consecutive face steps are one transport of the tensor word followed by a componentwise
map, the composite of the two face components of each factor. -/
theorem faceStep_comp {x y w : FlowFactors t} {c : Coarsens x y} {d : Coarsens y w}
    {h : c.IsFace} {e : d.IsFace} (p : c.FacePosition h) (q : d.FacePosition e) :
    W.faceStep p ≫ W.faceStep q =
      eqToHom (tensorFam_cast (e.1.trans h.1) (fun j => W.obj (x.factor j))) ≫
        tensorFamMap w.m (X := fun j => W.obj (x.factor (j.cast (e.1.trans h.1))))
          (Y := fun i => W.obj (w.factor i))
          (fun i => W.faceComponent p (i.cast e.1) ≫ W.faceComponent q i) := by
  unfold faceStep
  rw [Category.assoc, ← Category.assoc (tensorFamMap y.m _) (eqToHom _),
    tensorFamMap_cast e.1 (W.faceComponent p)]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, tensorFamMap_comp]


/-- Pardon (7.1.2), (7.1.6): two single face insertions into the same decomposition give
the same map after one further face insertion each, or already agree. -/
theorem elemStep_diamond_face_face {u v₁ v₂ : FlowFactors t}
    (c₁ : Coarsens u v₁) (h₁ : c₁.IsFace) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    W.Diamond c₁ (Or.inr h₁) c₂ (Or.inr h₂) := by
  rcases Coarsens.face_join c₁ h₁ c₂ h₂ with h | ⟨w, d₁, e₁, d₂, e₂, hne⟩
  · exact Or.inl ⟨h, W.elemStep_congr c₁ (Or.inr h₁) c₂ (Or.inr h₂) h⟩
  · right
    refine ⟨w, d₁, Or.inr e₁, d₂, Or.inr e₂, ?_⟩
    rw [W.elemStep_face (Or.inr h₁) (c₁.facePosition h₁),
      W.elemStep_face (Or.inr e₁) (d₁.facePosition e₁),
      W.elemStep_face (Or.inr h₂) (c₂.facePosition h₂),
      W.elemStep_face (Or.inr e₂) (d₂.facePosition e₂),
      W.faceStep_comp, W.faceStep_comp]
    exact congrArg₂ (fun f g => f ≫ g) rfl
      (congrArg (tensorFamMap w.m)
        (funext fun i => W.faceComponent_square c₁ h₁ c₂ h₂ d₁ e₁ d₂ e₂ hne i))

end FModule
end ImplicitAtlas.Full.FA
end
