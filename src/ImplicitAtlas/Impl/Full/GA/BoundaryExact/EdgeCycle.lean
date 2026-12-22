import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeClass
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit

/-!
# Transport of relative cycles along an edge (Pardon (A.6.3), (A.6.7))

`edgeKSet` pulls a compact set `K ⊆ X_I^reg` back to the compact set `K ∩ ∂X_I^reg` of the regular
locus of the boundary atlas (the inclusion `j : (boundaryAtlas A h).Regular I → A.Regular I` is a
closed embedding, because `∂X_I` is closed).  `edgeReliefCycle` transports a relative cycle
`(a, b)` of `A` to the relative cycle `(0, a)` of the boundary atlas, which has no boundary: the
boundary part `a` of the cycle of `A` at a boundary point becomes the interior part `b'` of the
cycle of `boundaryAtlas A h`, through the order swap of the two boundary hypersurfaces
(`edgeSwapMap`), one degree lower; `Represents` is preserved through `edgeLine`.
-/

open CategoryTheory TopologicalSpace

noncomputable section
namespace ImplicitAtlas.Full.GA

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace Impl.BoundaryExact

/-! ### Elementwise transport of chains along an equality of degrees -/

section Cast

variable {R : Type} [CommRing R]

/-- A chain map commutes with the transport of chains along an equality of degrees. -/
theorem hom_f_mpr {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (ψ : P ⟶ Q) {k k' : ℕ} (hk : k' = k)
    (x : ↥(P.X k)) :
    ψ.f k' (Eq.mpr (congrArg (fun n => ↥(P.X n)) hk) x) =
      Eq.mpr (congrArg (fun n => ↥(Q.X n)) hk) (ψ.f k x) := by
  subst hk
  rfl

/-- A cycle stays a cycle after the transport along an equality of degrees. -/
theorem d_mpr_eq_zero {P : ChainComplex (ModuleCat.{0} R) ℕ} {a b : ℕ} (hab : a = b)
    (x : ↥(P.X b)) (hx : P.d b ((ComplexShape.down ℕ).next b) x = 0) :
    P.d a (a - 1) (Eq.mpr (congrArg (fun n => ↥(P.X n)) hab) x) = 0 := by
  subst hab
  rw [down_next_eq] at hx
  exact hx

/-- The image of a cycle under a chain map is a cycle. -/
theorem d_map_eq_zero {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (k : ℕ)
    (b : ↥(P.X k)) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0) :
    Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0 := by
  rw [← ModuleCat.comp_apply, φ.comm, ModuleCat.comp_apply, hb, map_zero]

/-- Composition of the chain maps induced by maps of pairs, on elements. -/
theorem pairMap_comp_f_apply {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] (A : Set Y) (B : Set Z) (C : Set W) (f : C(Y, Z)) (g : C(Z, W))
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C) (m : ℕ)
    (x : ↥((HA.singularPair R A).X m)) :
    (HA.pairMap R B C g hg).f m ((HA.pairMap R A B f hf).f m x) =
      (HA.pairMap R A C (g.comp f) (hg.comp hf)).f m x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, HA.pairMap_comp]

end Cast

section Edge

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  {d : ℤ}

/-! ### The compact set `edgeKSet` -/

/-- The inclusion `(boundaryAtlas A h).Regular I → A.Regular I` of the regular locus of the
boundary atlas into the regular locus of the chart. -/
def edgeIncl (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι) :
    C((boundaryAtlas A h).Regular I, A.Regular I) :=
  ⟨fun y => ⟨y.val.val, y.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion is a closed embedding: its image is `∂X_I^reg`, closed since `∂X_I` is
closed, and it is the closed subtype inclusion composed with the edge homeomorphism. -/
theorem edgeIncl_isClosedEmbedding (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (I : Finset ι) : Topology.IsClosedEmbedding (edgeIncl A h I) := by
  have hc : IsClosed {y : A.Regular I | y.val ∈ A.charts.bd I} :=
    (A.charts.bd_closed I).preimage continuous_subtype_val
  exact (hc.isClosedEmbedding_subtypeVal).comp (edgeSwap A h I).symm.isClosedEmbedding

/-- The compact set `K ∩ ∂X_I^reg` of the regular locus of the boundary atlas. -/
def edgeKSet (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (K : KSet (A.Regular I)) : KSet ((boundaryAtlas A h).Regular I) :=
  ⟨{y | (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1},
    (edgeIncl_isClosedEmbedding A h I).isCompact_preimage K.2⟩

theorem mem_edgeKSet (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (K : KSet (A.Regular I)) (y : (boundaryAtlas A h).Regular I) :
    y ∈ (edgeKSet A h I K).1 ↔ (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1 :=
  Iff.rfl

theorem edgeKSet_interior (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (K : KSet (A.Regular I)) (y : (boundaryAtlas A h).Regular I)
    (hy : (⟨y.val.val, y.property⟩ : A.Regular I) ∈ interior K.1) :
    y ∈ interior (edgeKSet A h I K).1 :=
  preimage_interior_subset_interior_preimage (edgeIncl A h I).continuous hy

/-! ### The transported relative cycle -/

/-- The map `∂X_I^reg ⊆ X_I^reg → (boundaryAtlas A h).Regular I` (`edgeSwapMap ∘ bdSetIdent`). -/
def edgeSwapBd (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι) :
    C(↥(bdSet A I), (boundaryAtlas A h).Regular I) :=
  (edgeSwapMap A h I).comp (bdSetIdent A I)

theorem edgeSwapBd_mapsTo (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I : Finset ι)
    (K : KSet (A.Regular I)) :
    Set.MapsTo (edgeSwapBd A h I) (reliefBdSet A I K)ᶜ (edgeKSet A h I K).1ᶜ :=
  fun _ hy hy' => hy hy'

/-- The chain map `C(∂X^reg, ∂X^reg ∖ K) → C(Y^reg, Y^reg ∖ (K ∩ ∂X^reg))` for `Y` the
boundary atlas. -/
def edgePair (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet (A.Regular I)) :
    HA.singularPair R (reliefBdSet A I K)ᶜ ⟶ HA.singularPair R (edgeKSet A h I K).1ᶜ :=
  HA.pairMap R _ _ (edgeSwapBd A h I) (edgeSwapBd_mapsTo A h I K)

/-- The relative cycle `(0, a)` of the boundary atlas obtained from a relative cycle `(a, b)` of
`A`: its interior part is the image of the boundary part of `(a, b)`, in the degree
`regDim A I - 1 = regDim (boundaryAtlas A h) I`. -/
def edgeCycle (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet (A.Regular I)) (c : ReliefCycle A I R K) :
    ReliefCycle (boundaryAtlas A h) I R (edgeKSet A h I K) where
  bdChain := 0
  chain := Eq.mpr (congrArg (fun n => ↥((HA.singularPair R (edgeKSet A h I K).1ᶜ).X n))
    (regDim_boundaryAtlas A h I)) ((edgePair A h R I K).f (regDim A I - 1) c.bdChain)
  bd_closed := map_zero _
  boundary_eq := by
    rw [map_zero, neg_zero]
    exact d_mpr_eq_zero (regDim_boundaryAtlas A h I) _
      (d_map_eq_zero (edgePair A h R I K) _ _ c.bd_closed)

/-- The chain map induced by the edge swap at the point `y`. -/
def edgePt (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type) [CommRing R]
    (I : Finset ι) (y : (boundaryAtlas A h).Regular I) :
    HA.singularPair R
      ({(⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I)}ᶜ :
        Set (BoundaryRegular A I)) ⟶
      HA.singularPair R ({y}ᶜ : Set ((boundaryAtlas A h).Regular I)) :=
  HA.pairMap R _ _ (edgeSwapMap A h I)
    (edgeSwap_mapsTo A h I (⟨⟨y.val.val, y.property⟩, y.val.property⟩ : BoundaryRegular A I))

theorem edgeCycle_chain (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (K : KSet (A.Regular I)) (c : ReliefCycle A I R K) :
    (edgeCycle A h R I K c).chain =
      Eq.mpr (congrArg (fun n => ↥((HA.singularPair R (edgeKSet A h I K).1ᶜ).X n))
        (regDim_boundaryAtlas A h I)) ((edgePair A h R I K).f (regDim A I - 1) c.bdChain) :=
  rfl

/-- The point chain of the transported cycle is the image of the boundary point chain. -/
theorem edgeCycle_pointChain (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (K : KSet (A.Regular I)) (c : ReliefCycle A I R K)
    (y : (boundaryAtlas A h).Regular I) (hy : y ∈ (edgeKSet A h I K).1)
    (hy' : (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1) :
    (edgeCycle A h R I K c).pointChain y hy =
      Eq.mpr (congrArg (fun n => ↥((HA.singularPair R ({y}ᶜ : Set _)).X n))
        (regDim_boundaryAtlas A h I))
        ((edgePt A h R I y).f (regDim A I - 1)
          (c.pointBdChain ⟨y.val.val, y.property⟩ y.val.property hy')) := by
  unfold ReliefCycle.pointChain
  rw [edgeCycle_chain, hom_f_mpr _ (regDim_boundaryAtlas A h I)]
  congr 1
  unfold ReliefCycle.pointBdChain edgePair edgePt
  rw [pairMap_comp_f_apply, pairMap_comp_f_apply]
  rfl

/-- The values transport: the interior chart line of the boundary atlas receives the boundary
chart line of `A` through `edgeLine`, i.e. through the homology map of the edge swap. -/
theorem edgeLine_eqToHom (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (y : (boundaryAtlas A h).Regular I)
    (v : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)) :
    (eqToHom (chartLine_of_not_bd (boundaryAtlas A h) I y (fun h0 => h0) R)).hom
        (edgeLine A h R I y v) =
      Eq.mpr (congrArg (fun n => ↥((HA.singularPair R ({y}ᶜ : Set _)).homology n))
        (regDim_boundaryAtlas A h I))
        ((HomologicalComplex.homologyMap (edgePt A h R I y) (regDim A I - 1)).hom
          ((eqToHom (chartLine_of_bd A I ⟨y.val.val, y.property⟩ y.val.property R)).hom v)) := by
  rw [edgeLine_apply A h R I y v, eqToHom_mpr, eqToHom_eq_cast]
  rfl

/-- The transported cycle represents the transported value. -/
theorem edgeCycle_represents (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (K : KSet (A.Regular I)) (c : ReliefCycle A I R K)
    (y : (boundaryAtlas A h).Regular I) (hy : y ∈ (edgeKSet A h I K).1)
    (hy' : (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1)
    (v : ↥(chartLine A I ⟨y.val.val, y.property⟩ R))
    (hv : c.Represents ⟨y.val.val, y.property⟩ hy' v) :
    (edgeCycle A h R I K c).Represents y hy (edgeLine A h R I y v) := by
  have hbd : (⟨y.val.val, y.property⟩ : A.Regular I).val ∈ A.charts.bd I := y.val.property
  have hn : y.val ∉ (boundaryAtlas A h).charts.bd I := fun h0 => h0
  unfold ReliefCycle.Represents at hv ⊢
  rw [dif_pos hbd] at hv
  rw [dif_neg hn]
  have h2 := isClassOf_cast_degree (regDim_boundaryAtlas A h I).symm
    (isClassOf_map (edgePt A h R I y) hv)
  rw [edgeCycle_pointChain A h R I K c y hy hy', edgeLine_eqToHom A h R I y v]
  exact h2

/-- **(A.6.3), (A.6.7)**: a relative cycle of `A` is transported to a relative cycle of the
boundary atlas, preserving `Represents` through `edgeLine`. -/
theorem edgeReliefCycle (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (R : Type)
    [CommRing R] (I : Finset ι) (K : KSet (A.Regular I)) (c : ReliefCycle A I R K) :
    ∃ c' : ReliefCycle (boundaryAtlas A h) I R (edgeKSet A h I K),
      ∀ (y : (boundaryAtlas A h).Regular I) (hy : y ∈ (edgeKSet A h I K).1)
        (hy' : (⟨y.val.val, y.property⟩ : A.Regular I) ∈ K.1)
        (v : ↥(chartLine A I ⟨y.val.val, y.property⟩ R)),
        c.Represents ⟨y.val.val, y.property⟩ hy' v →
          c'.Represents y hy (edgeLine A h R I y v) :=
  ⟨edgeCycle A h R I K c, fun y hy hy' v hv => edgeCycle_represents A h R I K c y hy hy' v hv⟩

end Edge

end Impl.BoundaryExact

end ImplicitAtlas.Full.GA

end
