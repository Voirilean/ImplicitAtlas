import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Manifold
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Atlas

/-!
# Products of manifolds with boundary and of cell-like stratifications

The product of two topological manifolds with boundary is a topological manifold with boundary: at
points over the boundary of both factors the corner `[0,∞)²` is straightened to the half plane
`[0,∞) × ℝ`.  Hence the product of two cell-like stratifications is cell-like (Pardon,
Definition 6.3.1).
-/

noncomputable section

open Set Topology TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform
  (quadrant quadrant_fst_eq_zero rnAdd rnAddOne)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata (manifold_comp)

/-! ### Manifolds with boundary -/

/-- The product of two manifolds with boundary. -/
theorem manifold_prod {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {B : Set M}
    {C : Set N} {k l : ℤ} (h₁ : IsTopologicalManifoldWithBoundary B k)
    (h₂ : IsTopologicalManifoldWithBoundary C l) :
    IsTopologicalManifoldWithBoundary {p : M × N | p.1 ∈ B ∨ p.2 ∈ C} (k + l) := by
  refine ⟨(h₁.1.preimage continuous_fst).union (h₂.1.preimage continuous_snd), fun p => ?_⟩
  rcases h₁.2 p.1 with ⟨hp₁, m₁, hm₁, e₁, he₁, hb₁⟩ | ⟨hp₁, m₁, hm₁, e₁, he₁, hb₁⟩ <;>
    rcases h₂.2 p.2 with ⟨hp₂, m₂, hm₂, e₂, he₂, hb₂⟩ | ⟨hp₂, m₂, hm₂, e₂, he₂, hb₂⟩
  · refine Or.inl ⟨fun h => h.elim hp₁ hp₂, m₁ + m₂, by push_cast; omega,
      (e₁.prod e₂).transHomeomorph (rnAdd m₁ m₂ _ rfl), ⟨he₁, he₂⟩, fun z hz h => ?_⟩
    exact h.elim (hb₁ z.1 hz.1) (hb₂ z.2 hz.2)
  · let H : VFC.Rn m₁ × (Set.Ici (0 : ℝ) × VFC.Rn m₂) ≃ₜ Set.Ici (0 : ℝ) × VFC.Rn (m₁ + m₂) :=
      (Homeomorph.prodAssoc _ _ _).symm.trans
        ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans
          ((Homeomorph.prodAssoc _ _ _).trans
            (Homeomorph.prodCongr (Homeomorph.refl _) (rnAdd m₁ m₂ _ rfl))))
    refine Or.inr ⟨Or.inr hp₂, m₁ + m₂, by push_cast; omega,
      (e₁.prod e₂).transHomeomorph H, ⟨he₁, he₂⟩, fun z hz => ?_⟩
    show z.1 ∈ B ∨ z.2 ∈ C ↔ (e₂ z.2).1.1 = 0
    rw [← hb₂ z.2 hz.2]
    exact or_iff_right (hb₁ z.1 hz.1)
  · let H : (Set.Ici (0 : ℝ) × VFC.Rn m₁) × VFC.Rn m₂ ≃ₜ Set.Ici (0 : ℝ) × VFC.Rn (m₁ + m₂) :=
      (Homeomorph.prodAssoc _ _ _).trans
        (Homeomorph.prodCongr (Homeomorph.refl _) (rnAdd m₁ m₂ _ rfl))
    refine Or.inr ⟨Or.inl hp₁, m₁ + m₂, by push_cast; omega,
      (e₁.prod e₂).transHomeomorph H, ⟨he₁, he₂⟩, fun z hz => ?_⟩
    show z.1 ∈ B ∨ z.2 ∈ C ↔ (e₁ z.1).1.1 = 0
    rw [← hb₁ z.1 hz.1]
    exact or_iff_left (hb₂ z.2 hz.2)
  · let H : (Set.Ici (0 : ℝ) × VFC.Rn m₁) × (Set.Ici (0 : ℝ) × VFC.Rn m₂) ≃ₜ
        Set.Ici (0 : ℝ) × VFC.Rn (m₁ + 1 + m₂) :=
      (Homeomorph.prodProdProdComm _ _ _ _).trans
        ((Homeomorph.prodCongr quadrant (Homeomorph.refl _)).trans
          ((Homeomorph.prodAssoc _ _ _).trans
            (Homeomorph.prodCongr (Homeomorph.refl _)
              (((Homeomorph.prodAssoc ℝ (VFC.Rn m₁) (VFC.Rn m₂)).symm.trans
                ((Homeomorph.prodCongr (Homeomorph.prodComm _ _) (Homeomorph.refl _)).trans
                  (Homeomorph.prodAssoc _ _ _))).trans (rnAddOne m₁ m₂ _ rfl)))))
    refine Or.inr ⟨Or.inl hp₁, m₁ + 1 + m₂, by push_cast; omega,
      (e₁.prod e₂).transHomeomorph H, ⟨he₁, he₂⟩, fun z hz => ?_⟩
    show z.1 ∈ B ∨ z.2 ∈ C ↔ (quadrant ((e₁ z.1).1, (e₂ z.2).1)).1.1 = 0
    rw [quadrant_fst_eq_zero, hb₁ z.1 hz.1, hb₂ z.2 hz.2]

/-! ### The product stratification -/

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S T : Type} [PartialOrder S] [PartialOrder T]

/-- Pardon Def. 6.3.1: the product stratification of `X × Y` by `S × T`. -/
def prodStrat (σ : Stratification X S) (τ : Stratification Y T) :
    Stratification (X × Y) (S × T) where
  level p := (σ.level p.1, τ.level p.2)
  upper_open s := ((σ.upper_open s.1).preimage continuous_fst).inter
    ((τ.upper_open s.2).preimage continuous_snd)
  boundary := productBoundary σ.boundary τ.boundary
  boundary_downward _ _ h ht := ht.imp (σ.boundary_downward h.1) (τ.boundary_downward h.2)
  dim s := σ.dim s.1 + τ.dim s.2

theorem prodStrat_data (σ : Stratification X S) (τ : Stratification Y T) :
    ProductStratificationData σ τ (prodStrat σ τ) :=
  ⟨fun _ => rfl, rfl, fun _ => rfl⟩

/-- A closed stratum of the product is the product of the closed strata. -/
def closedStratumProd (σ : Stratification X S) (τ : Stratification Y T) (s : S × T) :
    ↥(closedStratum (prodStrat σ τ) s) ≃ₜ ↥(closedStratum σ s.1) × ↥(closedStratum τ s.2) where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun y := ⟨(y.1.val, y.2.val), ⟨y.1.property, y.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.prod_mk ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.prod_mk (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)) _

/-- **The product of cell-like stratifications is cell-like.** -/
theorem cellLike_prod {σ : Stratification X S} {τ : Stratification Y T} {m n : ℤ}
    (h₁ : IsCellLike σ m) (h₂ : IsCellLike τ n) : IsCellLike (prodStrat σ τ) (m + n) := by
  refine ⟨manifold_prod h₁.1 h₂.1, fun s => ?_⟩
  have h := manifold_comp (closedStratumProd σ τ s) (closedStratumProd σ τ s).isOpenEmbedding
    (manifold_prod (h₁.2 s.1) (h₂.2 s.2))
  have e : (Subtype.val : ↥(closedStratum (prodStrat σ τ) s) → X × Y) ⁻¹'
      lowerStrata (prodStrat σ τ) s =
      closedStratumProd σ τ s ⁻¹'
        {p | p.1 ∈ Subtype.val ⁻¹' lowerStrata σ s.1 ∨ p.2 ∈ Subtype.val ⁻¹' lowerStrata τ s.2} := by
    ext x
    show (σ.level x.val.1, τ.level x.val.2) < s ↔
      σ.level x.val.1 < s.1 ∨ τ.level x.val.2 < s.2
    have hx₁ : σ.level x.val.1 ≤ s.1 := x.property.1
    have hx₂ : τ.level x.val.2 ≤ s.2 := x.property.2
    rw [Prod.lt_iff]
    exact ⟨fun h => h.imp And.left And.right, fun h => h.imp (fun a => ⟨a, hx₂⟩)
      (fun b => ⟨hx₁, b⟩)⟩
  rw [e]
  exact h

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat
end
