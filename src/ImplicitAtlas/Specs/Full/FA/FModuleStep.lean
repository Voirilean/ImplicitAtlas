import ImplicitAtlas.Impl.Full.FA.FModuleStep.Slots

/-! # A single operation on the tensor word of Pardon (7.1.6)
The chosen datum is unique over a fixed embedding. The maps below are made
from the given F-module operations, transport, and monoidal reassociation. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FModule
open CategoryTheory MonoidalCategory FlowFactors
open scoped Classical
universe v u
variable {Z : SemiBase} {P : Generators Z} {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {t : FlowTriple P} (W : FModule C P)

/-- The source of (7.1.6) with left-associated tensor products. -/
def tensorFactors (a : FlowFactors t) : C :=
  tensorFam a.m (fun i => W.obj (a.factor i))

variable {a b : FlowFactors t} {c : Coarsens a b}

/-- (7.1.1) at the merged slot, equality transport elsewhere. -/
def productComponent {h : c.IsProd} (p : c.ProductPosition h) (i : Fin b.m) :
    pairFam (fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1))) p.slot i ⟶
      W.obj (b.factor i) := by
  unfold pairFam
  split
  · next hi => exact eqToHom (congrArg W.obj (p.before i hi).symm)
  · next hn =>
      split
      · next hi =>
        subst i
        exact W.toFModuleData.prodMap p.datum
      · next hi =>
        exact eqToHom (congrArg W.obj (p.after i (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hi))).symm)

/-- Reindex the source, expose the adjacent pair, and apply the component maps. -/
def productStep {h : c.IsProd} (p : c.ProductPosition h) :
    W.tensorFactors a ⟶ W.tensorFactors b :=
  let X := fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1))
  eqToHom (tensorFam_cast h.1 (fun j => W.obj (a.factor j))) ≫
    tensorPair b.m X p.slot ≫
      tensorFamMap b.m (X := pairFam X p.slot) (Y := fun i => W.obj (b.factor i))
        (W.productComponent p)

/-- (7.1.2) on the unique interval containing the inserted vertex. -/
def faceComponent {h : c.IsFace} (p : c.FacePosition h) (i : Fin b.m) :
    W.obj (a.factor (i.cast h.1)) ⟶ W.obj (b.factor i) := by
  by_cases hi : i = p.slot
  · subst i
    exact W.toFModuleData.faceMap p.datum
  · exact eqToHom (congrArg W.obj (p.other i hi).symm)

def faceStep {h : c.IsFace} (p : c.FacePosition h) :
    W.tensorFactors a ⟶ W.tensorFactors b :=
  eqToHom (tensorFam_cast h.1 (fun j => W.obj (a.factor j))) ≫
    tensorFamMap b.m (X := fun j => W.obj (a.factor (j.cast h.1)))
      (Y := fun i => W.obj (b.factor i)) (W.faceComponent p)

/-- One elementary arrow in the poset of Definition 7.1.7. -/
def elemStep (c : Coarsens a b) (hc : c.IsProd ∨ c.IsFace) :
    W.tensorFactors a ⟶ W.tensorFactors b :=
  if h : c.IsProd then W.productStep (c.productPosition h)
  else W.faceStep (c.facePosition (hc.resolve_left h))

/-- Any presentation identifying the correct slot computes the same operation. -/
theorem elemStep_prod (hc : c.IsProd ∨ c.IsFace) {h : c.IsProd} (p : c.ProductPosition h) :
    W.elemStep c hc = W.productStep p := by
  rw [elemStep, dif_pos h, Subsingleton.elim (c.productPosition h) p]

theorem elemStep_face (hc : c.IsProd ∨ c.IsFace) {h : c.IsFace} (p : c.FacePosition h) :
    W.elemStep c hc = W.faceStep p := by
  have hn : ¬c.IsProd := by
    intro g
    have := g.1
    have := h.1
    omega
  rw [elemStep, dif_neg hn, Subsingleton.elim (c.facePosition h) p]

theorem elemStep_congr {v₁ v₂ : FlowFactors t}
    (c₁ : Coarsens a v₁) (h₁ : c₁.IsProd ∨ c₁.IsFace)
    (c₂ : Coarsens a v₂) (h₂ : c₂.IsProd ∨ c₂.IsFace) (h : v₁ = v₂) :
    W.elemStep c₁ h₁ ≫ eqToHom (congrArg W.tensorFactors h) = W.elemStep c₂ h₂ := by
  subst v₂
  cases c₁.witness_unique c₂
  exact Category.comp_id _

/-- Local confluence with equality of the two resulting tensor morphisms. -/
def Diamond {v₁ v₂ : FlowFactors t}
    (c₁ : Coarsens a v₁) (h₁ : c₁.IsProd ∨ c₁.IsFace)
    (c₂ : Coarsens a v₂) (h₂ : c₂.IsProd ∨ c₂.IsFace) : Prop :=
  (∃ h : v₁ = v₂,
      W.elemStep c₁ h₁ ≫ eqToHom (congrArg W.tensorFactors h) = W.elemStep c₂ h₂) ∨
    ∃ (w : FlowFactors t) (d₁ : Coarsens v₁ w) (e₁ : d₁.IsProd ∨ d₁.IsFace)
      (d₂ : Coarsens v₂ w) (e₂ : d₂.IsProd ∨ d₂.IsFace),
      W.elemStep c₁ h₁ ≫ W.elemStep d₁ e₁ = W.elemStep c₂ h₂ ≫ W.elemStep d₂ e₂

end ImplicitAtlas.Full.FA.FModule
end
