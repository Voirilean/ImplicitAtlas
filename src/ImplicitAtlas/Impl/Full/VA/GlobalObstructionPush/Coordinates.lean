import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves

/-! # Weighted and unweighted coordinates for the interval diagram (Pardon 4.2.6–7)

On the interval `[I, J]` multiplication by `1 / #Γ_J` is an isomorphism from the
normalized diagram `relDiagram` (structure maps `(#Γ_{J∖J'})⁻¹ ·` transfer) to the
unweighted diagram `rawRelDiagram`; its inverse multiplies by `#Γ_J`.  At the empty
set both factors are `1`.
-/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (K : KSet X)

/-- `w(J, ∅) · #Γ_J = 1`. -/
theorem weight_empty_mul_card (J : Finset ι) :
    transitionWeight A.lab R h J ∅ * (Nat.card (GA.Gamma A.lab J) : R) = 1 := by
  simpa only [Finset.sdiff_empty] using transitionWeight_spec A.lab R h J ∅

/-- `w(J, J') · #Γ_J = #Γ_{J'}` for `J' ⊆ J`. -/
theorem weight_mul_card {J J' : Finset ι} (b : J' ⊆ J) :
    transitionWeight A.lab R h J J' * (Nat.card (GA.Gamma A.lab J) : R) =
      (Nat.card (GA.Gamma A.lab J') : R) := by
  rw [← gamma_card_sdiff A.lab b, Nat.cast_mul, ← mul_assoc,
    transitionWeight_spec, one_mul]

/-- The interval-wise multiplication by `1 / #Γ_J`, from weighted to raw coordinates. -/
def toRawHom : HA.DiagramHom (relDiagram A R h K) (rawRelDiagram A R K) where
  app I J e := transitionWeight A.lab R h J ∅ • 𝟙 ((rawRelDiagram A R K).obj I J e)
  naturality {I J I' J'} e e' a b := by
    change (transitionWeight A.lab R h J J' • (rawRelDiagram A R K).map e e' a b) ≫
        (transitionWeight A.lab R h J' ∅ • 𝟙 ((rawRelDiagram A R K).obj I' J' e')) =
      (transitionWeight A.lab R h J ∅ • 𝟙 ((rawRelDiagram A R K).obj I J e)) ≫
        (rawRelDiagram A R K).map e e' a b
    rw [Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp, smul_smul,
      transitionWeight_comp A.lab R h ∅ J' J (Finset.empty_subset _) b]

/-- The inverse coordinate change: multiplication by `#Γ_J`. -/
def ofRawHom : HA.DiagramHom (rawRelDiagram A R K) (relDiagram A R h K) where
  app I J e := (Nat.card (GA.Gamma A.lab J) : R) • 𝟙 ((rawRelDiagram A R K).obj I J e)
  naturality {I J I' J'} e e' a b := by
    change (rawRelDiagram A R K).map e e' a b ≫
        ((Nat.card (GA.Gamma A.lab J') : R) • 𝟙 ((rawRelDiagram A R K).obj I' J' e')) =
      ((Nat.card (GA.Gamma A.lab J) : R) • 𝟙 ((rawRelDiagram A R K).obj I J e)) ≫
        (transitionWeight A.lab R h J J' • (rawRelDiagram A R K).map e e' a b)
    rw [Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
      Category.id_comp, smul_smul, mul_comm (Nat.card (GA.Gamma A.lab J) : R),
      weight_mul_card A R h b]

theorem toRawHom_comp_ofRawHom :
    HA.DiagramHom.comp (toRawHom A R h K) (ofRawHom A R h K) =
      HA.DiagramHom.id (relDiagram A R h K) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  change (transitionWeight A.lab R h J ∅ • 𝟙 ((rawRelDiagram A R K).obj I J e)) ≫
      ((Nat.card (GA.Gamma A.lab J) : R) • 𝟙 ((rawRelDiagram A R K).obj I J e)) =
    𝟙 ((rawRelDiagram A R K).obj I J e)
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    weight_empty_mul_card, one_smul]

theorem ofRawHom_comp_toRawHom :
    HA.DiagramHom.comp (ofRawHom A R h K) (toRawHom A R h K) =
      HA.DiagramHom.id (rawRelDiagram A R K) := by
  refine HA.DiagramHom.ext _ _ fun I J e => ?_
  change ((Nat.card (GA.Gamma A.lab J) : R) • 𝟙 ((rawRelDiagram A R K).obj I J e)) ≫
      (transitionWeight A.lab R h J ∅ • 𝟙 ((rawRelDiagram A R K).obj I J e)) =
    𝟙 ((rawRelDiagram A R K).obj I J e)
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    mul_comm, weight_empty_mul_card, one_smul]

/-- The induced isomorphism of homotopy colimits (weighted ≅ unweighted). -/
def weightedRawIso :
    HA.totalDiagram (relDiagram A R h K) ≅ HA.totalDiagram (rawRelDiagram A R K) where
  hom := HA.totalMap (toRawHom A R h K)
  inv := HA.totalMap (ofRawHom A R h K)
  hom_inv_id := by
    rw [← HA.totalMap_comp, toRawHom_comp_ofRawHom, HA.totalMap_id]
  inv_hom_id := by
    rw [← HA.totalMap_comp, ofRawHom_comp_toRawHom, HA.totalMap_id]

/-- At the empty interval the coordinate change is the identity. -/
theorem toRawHom_app_empty (I : Finset ι) (e : I ≤ ∅) :
    (toRawHom A R h K).app I ∅ e = 𝟙 ((rawRelDiagram A R K).obj I ∅ e) := by
  change transitionWeight A.lab R h ∅ ∅ • 𝟙 _ = 𝟙 _
  rw [transitionWeight_self, one_smul]

end ImplicitAtlas.Full.VA
end
