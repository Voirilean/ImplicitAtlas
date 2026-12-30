import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Triangle
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Read
import ImplicitAtlas.Impl.Full.DR.CompactDual.KProjective

/-! The connecting cochain is the negative of the boundary inclusion in the virtual cone. -/
open CategoryTheory
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R] {U V P : DR.Cochains R}

def intoCone (u : U ⟶ V) : V ⟶ DR.relativeFiber (HA.coneProj u) :=
  toFiber _ (HA.coneIncl u) (HA.coneIncl_comp_coneProj u)

/-- Read the degree d component of the homotopy after retracting the cone fibre. -/
theorem cone_equation (u : U ⟶ V) (m : HA.shiftComplex P (-1) ⟶ V)
    (z : P ⟶ HA.shiftComplex U 1) (d : ℤ)
    (h : DR.Homotopic (m ≫ intoCone u) (HA.shiftMap z (-1) ≫ DR.fiberConnecting (HA.coneProj u))) :
    ∃ L : P.X (d-1+1) →ₗ[R] V.X d,
      ∀ v : P.X (d-1), ∃ w : V.X (d-1), m.f d v +
        (V.XIsoOfEq (sub_add_cancel d 1)).hom (u.f (d-1+1) (z.f (d-1) v)) =
        V.d (d-1) d w + L (P.d (d-1) (d-1+1) v) := by
  obtain ⟨s, hs⟩ := post h (projectCone u)
  let t := DR.HomProduct.move P (by omega : d-1+1 = d+1-1)
  refine ⟨(s (d+1) d).comp (-t), fun v => ⟨s d (d-1) v, ?_⟩⟩
  have D : (HA.shiftComplex P (-1)).d d (d+1) v = -t (P.d (d-1) (d-1+1) v) := by
    rw [HA.shiftComplex_d]
    change HA.shiftSign R (-1) • P.d (d-1) (d+1-1) v = -t _
    unfold t
    rw [HA.shiftSign_neg_one, neg_one_smul, DR.HomProduct.move_d]
  have H := hs d v
  rw [D] at H
  change (m.f d v + -u.f d (DR.HomProduct.move U (sub_add_cancel d 1) 0)) -
      (0 + -u.f d (DR.HomProduct.move U (sub_add_cancel d 1) (z.f (d-1) v))) = _ at H
  rw [map_zero, map_zero, neg_zero, add_zero, zero_add, sub_neg_eq_add] at H
  have e : ∀ i j : ℤ, ∀ a : i = j, ∀ x : U.X i,
      u.f j (DR.HomProduct.move U a x) = (V.XIsoOfEq a).hom (u.f i x) := by
    intro i j a x
    subst a
    rfl
  rw [e] at H
  exact H

section Geometric
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R}
  {hb : GA.BoundaryRestrictionValid A} {Obd : GA.OrientationSystem ↥A.boundary R}
  [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary]
  {I : VirtualInput A R h O} {J : VirtualInput (GA.boundaryAtlas A hb) R h Obd}
  (W : VirtualResolution I) (Z : VirtualResolution J)

abbrev vincl (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) :=
  (VA.virtualBoundaryArrow A R h).app (VA.fullSupport X)

/-- A common target for the absolute and boundary comparison arrows.  Only the two
ordinary squares are required, before applying a connecting map. -/
def PairDiagram
    (θ : I.pair.source.Hom (VA.orientationSections Obd ∅)) : Prop :=
  let u := vincl A R h
  let v := HA.coneProj u
  let r := DR.closedRestriction I.pair
  ∃ (M N : DR.Cochains R) (p : M ⟶ N)
    (a : HA.cone u ⟶ M) (y : HA.shiftComplex ((VA.virtualBd A R h).obj (VA.fullSupport X)) 1 ⟶ N)
    (l : DR.compactCech (VA.orientationSections O ∅) ⟶ M)
    (k : DR.compactCech (VA.orientationSections Obd ∅) ⟶ N)
    (hv : v ≫ y = a ≫ p) (hr : r ≫ kMap (singleMap θ) ≫ k = l ≫ p),
    HA.isQuasiIso a ∧ HA.isQuasiIso y ∧
    DR.Homotopic ((W.μ ≫ intoCone u) ≫ DR.fiberMap v p a y hv)
      (W.φ ≫ DR.fiberMap r p l (kMap (singleMap θ) ≫ k) hr) ∧
    DR.Homotopic (Z.μ ≫ (bdIso A R h (VA.fullSupport X)).inv ≫ y)
      (Z.φ ≫ DR.fiberProj (DR.closedRestriction J.pair) ≫ k)

theorem square_from_pair
    (θ : I.pair.source.Hom (VA.orientationSections Obd ∅)) (hp : PairDiagram W Z θ)
    (b : Source W ⟶ DR.relativeFiber Z.res)
    (hc : DR.Homotopic (b ≫ Z.φ ≫ DR.fiberProj (DR.closedRestriction J.pair))
      ((W.lamY ≫ alpha (RigidCech.singleK I.pair.source)) ≫ kMap (singleMap θ))) :
    Square W Z b := by
  obtain ⟨M, N, p, a, y, l, k, hv, hr, ha, hy, hm, hz⟩ := hp
  let z := b ≫ Z.μ ≫ (bdIso A R h (VA.fullSupport X)).inv
  have hzy : DR.Homotopic (z ≫ y)
      ((W.lamY ≫ alpha (RigidCech.singleK I.pair.source)) ≫ kMap (singleMap θ) ≫ k) := by
    have h1 := precomp b hz
    have h2 := post hc k
    simp only [Category.assoc] at h2
    unfold z
    rw [Category.assoc, Category.assoc]
    exact htrans h1 h2
  have hf := transport W.res (DR.closedRestriction I.pair) (HA.coneProj (vincl A R h))
    p a y hv ha hy l (kMap (singleMap θ) ≫ k) hr (W.μ ≫ intoCone (vincl A R h)) W.φ
    hm _ W.φ_conn z hzy (DR.CompactDual.KProjective.dualSetup_isKProjective W.T.sub)
  rw [← Category.assoc] at hf
  exact cone_equation (vincl A R h) (DR.fiberConnecting W.res ≫ W.μ) z d hf

end Geometric
end ImplicitAtlas.Full.SA.LiftedBoundary

namespace ImplicitAtlas.Full.SA.LiftedBoundary
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
  [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary]

def DiagramStatement : Prop :=
  GA.LocallyOrientable A →
  ∀ (I : VirtualInput A R h O) (J : VirtualInput (GA.boundaryAtlas A hb) R h Obd),
    I.e = e → J.e = eb →
    ∀ (W : VirtualResolution I) (Z : VirtualResolution J),
      PairDiagram W Z (theta A R O hb Obd e he eb heb)

theorem of_diagram (hd : DiagramStatement A R h O hb Obd e he eb heb) :
    LiftedBoundaryStatement A R h O hb Obd e he eb heb := by
  apply of_comparison
  intro hlo I J hi hj W Z b hcomm
  exact square_from_pair W Z _ (hd hlo I J hi hj W Z) b hcomm

end ImplicitAtlas.Full.SA.LiftedBoundary
