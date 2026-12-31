import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Tot

/-! Pardon, arXiv:1309.2370v6, §7.3: homotopy colimit bookkeeping for the compatibility of a face
map with a product map. The square of total complexes follows from the square of diagrams on every
pair of terms. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator (reindexTotal_id)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- A scalar multiple of a map of diagrams. -/
def smulHom {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S} (r : R)
    (u : HA.DiagramHom F G) : HA.DiagramHom F G where
  app a b h := r • u.app a b h
  naturality h i l r' := by
    rw [Linear.comp_smul, Linear.smul_comp, u.naturality]

/-- The total map of a scalar multiple is the scalar multiple of the total map. -/
theorem totalMap_smulHom {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S} (r : R)
    (u : HA.DiagramHom F G) : HA.totalMap (smulHom r u) = r • HA.totalMap u := by
  refine HomologicalComplex.Hom.ext (funext fun q => ModuleCat.hom_ext
    (DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_))
  show HA.flagSumMap (smulHom r u) q (HA.flagSumIn F p q y) =
    r • HA.flagSumMap u q (HA.flagSumIn F p q y)
  rw [HA.flagSumMap_in, HA.flagSumMap_in, ← map_smul]
  congr 1
  have key : HA.flagColumnMap (smulHom r u) p (q + (p : ℤ)) =
      r • HA.flagColumnMap u p (q + (p : ℤ)) := by
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
    show HA.flagColumnMap (smulHom r u) p _ (HA.flagIn F p _ σ x) =
      r • HA.flagColumnMap u p _ (HA.flagIn F p _ σ x)
    rw [HA.flagColumnMap_in, HA.flagColumnMap_in, ← map_smul]
    rfl
  rw [key]
  rfl

/-- The identity of a diagram, viewed over the identity reindexing. -/
def idHomComap {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) :
    HA.DiagramHom G (comapDiagram (fun s => s) (fun _ _ h => h) G) where
  app _ _ _ := 𝟙 _
  naturality _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

theorem totalMap_idHomComap {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) :
    HA.totalMap (idHomComap G) ≫ reindexTotal (fun s => s) (fun _ _ h => h) G = 𝟙 _ := by
  rw [reindexTotal_id]
  exact (Category.comp_id _).trans (HA.totalMap_id G)

/-- A face map in the first factor commutes with the product maps up to the sign `r`. -/
theorem prodL_abstract {S₁ S₂ T₀ S₁' : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂]
    [Fintype S₂] [PartialOrder T₀] [Fintype T₀] [PartialOrder S₁'] [Fintype S₁']
    {κ : Type} {X : κ → Type} [∀ i, PartialOrder (X i)] [∀ i, Fintype (X i)]
    (G : ∀ i, HA.Diagram R (X i))
    {F₁ : HA.Diagram R S₁} {G₁ : HA.Diagram R S₂} {K₁ : HA.Diagram R T₀} {F₂ : HA.Diagram R S₁'}
    (i i' : κ) (hi : i = i') (σ₁ : S₁ → S₁') (h₁ : StrictMono σ₁) (τ : T₀ → X i)
    (hτ : StrictMono τ) (Q : S₁ × S₂ → T₀) (hQ : StrictMono Q) (Q' : S₁' × S₂ → X i')
    (hQ' : StrictMono Q')
    (α₁ : HA.DiagramHom F₁ (comapDiagram σ₁ h₁ F₂))
    (β : HA.DiagramHom K₁ (comapDiagram τ hτ (G i)))
    (m : HA.DiagramHom (F₁.tensor G₁) (comapDiagram Q hQ K₁))
    (m' : HA.DiagramHom (F₂.tensor G₁) (comapDiagram Q' hQ' (G i')))
    (z : HA.EZCommutes F₁ G₁) (z' : HA.EZCommutes F₂ G₁) (r : R)
    (hσ : ∀ x, HEq (τ (Q x)) (Q' (σ₁ x.1, x.2)))
    (hm : ∀ a b h, HEq (r • (m.app a b h ≫ β.app (Q a) (Q b) (hQ.monotone h)))
      (HA.tensorMap (α₁.app a.1 b.1 h.1) (𝟙 (G₁.obj a.2 b.2 h.2)) ≫
        m'.app (σ₁ a.1, a.2) (σ₁ b.1, b.2) ⟨h₁.monotone h.1, h.2⟩)) :
    HEq (HA.tensorMap (HA.totalMap α₁ ≫ reindexTotal σ₁ h₁ F₂) (𝟙 (HA.totalDiagram G₁)) ≫
        HA.ezArrow z' ≫ HA.totalMap m' ≫ reindexTotal Q' hQ' (G i'))
      (r • ((HA.ezArrow z ≫ HA.totalMap m ≫ reindexTotal Q hQ K₁) ≫
        (HA.totalMap β ≫ reindexTotal τ hτ (G i)))) := by
  subst hi
  have key := ActObs.prod_square σ₁ h₁ (fun s => s) (fun _ _ h => h) τ hτ Q hQ Q' hQ' α₁
    (idHomComap G₁) (smulHom r β) m m' z z' (fun x => eq_of_heq (hσ x))
    (fun a b h => (heq_of_eq (Linear.comp_smul _ _ _ _ _ _)).trans (hm a b h))
  rw [totalMap_smulHom, totalMap_idHomComap, Linear.smul_comp, Linear.comp_smul] at key
  exact heq_of_eq key.symm

/-- A face map in the second factor commutes with the product maps up to the sign `r`. -/
theorem prodR_abstract {S₁ S₂ T₀ S₂' : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂]
    [Fintype S₂] [PartialOrder T₀] [Fintype T₀] [PartialOrder S₂'] [Fintype S₂']
    {κ : Type} {X : κ → Type} [∀ i, PartialOrder (X i)] [∀ i, Fintype (X i)]
    (G : ∀ i, HA.Diagram R (X i))
    {F₁ : HA.Diagram R S₁} {G₁ : HA.Diagram R S₂} {K₁ : HA.Diagram R T₀} {G₂ : HA.Diagram R S₂'}
    (i i' : κ) (hi : i = i') (σ₂ : S₂ → S₂') (h₂ : StrictMono σ₂) (τ : T₀ → X i)
    (hτ : StrictMono τ) (Q : S₁ × S₂ → T₀) (hQ : StrictMono Q) (Q' : S₁ × S₂' → X i')
    (hQ' : StrictMono Q')
    (α₂ : HA.DiagramHom G₁ (comapDiagram σ₂ h₂ G₂))
    (β : HA.DiagramHom K₁ (comapDiagram τ hτ (G i)))
    (m : HA.DiagramHom (F₁.tensor G₁) (comapDiagram Q hQ K₁))
    (m' : HA.DiagramHom (F₁.tensor G₂) (comapDiagram Q' hQ' (G i')))
    (z : HA.EZCommutes F₁ G₁) (z' : HA.EZCommutes F₁ G₂) (r : R)
    (hσ : ∀ x, HEq (τ (Q x)) (Q' (x.1, σ₂ x.2)))
    (hm : ∀ a b h, HEq (r • (m.app a b h ≫ β.app (Q a) (Q b) (hQ.monotone h)))
      (HA.tensorMap (𝟙 (F₁.obj a.1 b.1 h.1)) (α₂.app a.2 b.2 h.2) ≫
        m'.app (a.1, σ₂ a.2) (b.1, σ₂ b.2) ⟨h.1, h₂.monotone h.2⟩)) :
    HEq (HA.tensorMap (𝟙 (HA.totalDiagram F₁)) (HA.totalMap α₂ ≫ reindexTotal σ₂ h₂ G₂) ≫
        HA.ezArrow z' ≫ HA.totalMap m' ≫ reindexTotal Q' hQ' (G i'))
      (r • ((HA.ezArrow z ≫ HA.totalMap m ≫ reindexTotal Q hQ K₁) ≫
        (HA.totalMap β ≫ reindexTotal τ hτ (G i)))) := by
  subst hi
  have key := ActObs.prod_square (fun s => s) (fun _ _ h => h) σ₂ h₂ τ hτ Q hQ Q' hQ'
    (idHomComap F₁) α₂ (smulHom r β) m m' z z' (fun x => eq_of_heq (hσ x))
    (fun a b h => (heq_of_eq (Linear.comp_smul _ _ _ _ _ _)).trans (hm a b h))
  rw [totalMap_smulHom, totalMap_idHomComap, Linear.smul_comp, Linear.comp_smul] at key
  exact heq_of_eq key.symm

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
