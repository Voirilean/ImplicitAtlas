import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Push
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Orientation
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Arrow
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Dual.Result

/-! From the connecting square of (4.4.3) to the derived dual in §5.4. -/
open CategoryTheory
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- Construct the signed representative and the homotopy at once. -/
theorem of_defect {P : DR.Cochains R} {q : ℤ} (f : P ⟶ DR.placed (ModuleCat.of R R) q)
    (u : P.X q →ₗ[R] R) (H : P.X (q+1) →ₗ[R] R)
    (e : ∀ z : P.X q, DR.readForm f z - u z = H (P.d q (q+1) z)) :
    ∃ w : P ⟶ DR.placed (ModuleCat.of R R) q, (∀ v, DR.readForm w v = u v) ∧ DR.Homotopic f w := by
  have hc : DR.dualCycle P (ModuleCat.of R R) q u := by
    intro a
    have h := e (P.d (q-1) q a)
    have h0 : DR.readForm f (P.d (q-1) q a) = 0 := DR.read_closed f a
    rw [h0, d_d_apply, map_zero, zero_sub, neg_eq_zero] at h
    exact h
  refine ⟨DR.Dual.chainMap u hc, ?_, DR.Dual.homotopic_of_boundary _ _ ?_⟩
  · rw [DR.Dual.read_chainMap]
    exact fun _ => rfl
  · rw [DR.Dual.read_chainMap]
    exact ⟨H, e⟩

/-- The connecting inclusion on cochains reverses the differential. -/
theorem d_inr {C D : DR.Cochains R} (u : C ⟶ D) (d : ℤ) :
    ∃ i : D.X (d-1+1) →ₗ[R] (DR.relativeFiber u).X (d+1), ∀ v : D.X (d-1),
      (DR.relativeFiber u).d d (d+1) ((0 : C.X d), v) = i (D.d (d-1) (d-1+1) v) := by
  let i : D.X (d-1+1) →ₗ[R] (DR.relativeFiber u).X (d+1) :=
    (LinearMap.inr R ↥(C.X (d+1)) ↥(D.X (d+1-1))).comp
      (-DR.HomProduct.move D (by omega : d-1+1 = d+1-1))
  refine ⟨i, fun v => ?_⟩
  rw [DR.relativeFiber_d]
  change (C.d d (d+1) 0, DR.HomProduct.move D (by omega : d = d+1-1)
    (u.f d 0 - D.d (d-1) d v)) =
    (0, -DR.HomProduct.move D (by omega : d-1+1 = d+1-1) (D.d (d-1) (d-1+1) v))
  rw [map_zero, map_zero, zero_sub, map_neg, DR.HomProduct.move_d, DR.HomProduct.move_d]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R}
  {hb : GA.BoundaryRestrictionValid A} {Obd : GA.OrientationSystem ↥A.boundary R}
  [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary]
  {I : VirtualInput A R h O} {J : VirtualInput (GA.boundaryAtlas A hb) R h Obd}
  (W : VirtualResolution I) (Z : VirtualResolution J)
  (b : complex917 W.T.sub.B W.T.sub.frames ⟶ DR.relativeFiber Z.res)

abbrev Source := complex917 W.T.sub.B W.T.sub.frames

/-- Degree d of the chain homotopy, before any application of the virtual pushforward.
The correction is linear on the entire next degree of the resolution. -/
def Square : Prop :=
  ∃ L : (Source W).X (d-1+1) →ₗ[R] (Rel A R h).X d,
    ∀ v : (Source W).X (d-1), ∃ z : (Rel A R h).X (d-1),
      W.μ.f d ((0 : (complex917 W.S.B W.S.frames).X d), v) +
        deltaAt A R h ((b ≫ Z.μ).f (d-1) v) =
      (Rel A R h).d (d-1) d z + L ((Source W).d (d-1) (d-1+1) v)

theorem read_square (hτ : ∀ x, J.τ x = I.τ x) (hs : Square W Z b) :
    ∃ w : Source W ⟶ DR.placed (ModuleCat.of R R) (d - 1),
      (∀ v : (Source W).X (d - 1), DR.readForm w v = HA.shiftSign R d •
        DR.readForm W.y ((0 : (complex917 W.S.B W.S.frames).X d), v)) ∧
      DR.Homotopic (b ≫ Z.y) w := by
  obtain ⟨t, ht, hz⟩ := trace_extension _ (vector_projective A h)
    (vectorMinus_vanish R A.lab h Finset.univ) I.τ
  obtain ⟨H, hH⟩ := read_correction A h I.τ t ht hz W.μ W.y W.reads
  obtain ⟨G, hG⟩ := read_correction (GA.boundaryAtlas A hb) h J.τ t
    (fun c => (ht c).trans (hτ _).symm) hz Z.μ Z.y Z.reads
  obtain ⟨i, hi⟩ := d_inr W.res d
  obtain ⟨L, hL⟩ := hs
  let s := HA.shiftSign R d
  let u : (Source W).X (d-1) →ₗ[R] R := s • (DR.readForm W.y).comp
    (LinearMap.inr R ↥((complex917 W.S.B W.S.frames).X d) ↥((Source W).X (d-1)))
  let K : (Source W).X (d-1+1) →ₗ[R] R :=
    G.comp (b.f (d-1+1)).hom - s • (H.comp i + t.comp ((pushAt A R h).comp L))
  refine of_defect (b ≫ Z.y) u K ?_
  intro v
  let x : (DR.relativeFiber W.res).X d := ((0 : (complex917 W.S.B W.S.frames).X d), v)
  let y := b.f (d-1) v
  let v' := (Source W).d (d-1) (d-1+1) v
  have hx : DR.readForm W.y x - t (pushAt A R h (W.μ.f d x)) = H (i v') :=
    (hH x).trans (congrArg H (hi v))
  have hy : DR.readForm Z.y y - t (pushAt (dA A) R h (Z.μ.f (d-1) y)) =
      G (b.f (d-1+1) v') :=
    (hG y).trans (congrArg G (ConcreteCategory.congr_hom (b.comm (d-1) (d-1+1)) v))
  obtain ⟨z, hz'⟩ := hL v
  have hp := congrArg t (congrArg (pushAt A R h) hz')
  rw [map_add, map_add, pushAt_delta, map_add, map_add, map_smul, pushAt_boundary A R h t hz,
    zero_add] at hp
  change t (pushAt A R h (W.μ.f d x)) + (-s) * t (pushAt (dA A) R h (Z.μ.f (d-1) y)) =
    t (pushAt A R h (L v')) at hp
  change DR.readForm Z.y y - s * DR.readForm W.y x =
    G (b.f (d-1+1) v') - s * (H (i v') + t (pushAt A R h (L v')))
  rw [← hx, ← hy, ← hp]
  have sq : s * s = 1 := shiftSign_sq_one R d
  linear_combination -t (pushAt (dA A) R h (Z.μ.f (d-1) y)) * sq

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

/-- The component needed from the last square of Proposition 4.4.2 in the derived category.
The obstruction trace, its normalization and the dual representatives do not enter this square. -/
def Comparison : Prop :=
  GA.LocallyOrientable A →
  ∀ (I : VirtualInput A R h O) (J : VirtualInput (GA.boundaryAtlas A hb) R h Obd),
    I.e = e → J.e = eb →
    ∀ (W : VirtualResolution I) (Z : VirtualResolution J)
      (b : complex917 W.T.sub.B W.T.sub.frames ⟶ DR.relativeFiber Z.res),
      DR.Homotopic (b ≫ Z.φ ≫ DR.fiberProj (DR.closedRestriction J.pair))
        ((W.lamY ≫ alpha (RigidCech.singleK I.pair.source)) ≫
          kMap (singleMap (theta A R O hb Obd e he eb heb))) →
      Square W Z b

theorem of_comparison (hc : Comparison A R h O hb Obd e he eb heb) :
    LiftedBoundaryStatement A R h O hb Obd e he eb heb := by
  refine ⟨empty_boundary A hb, theta A R O hb Obd e he eb heb,
    theta_spec A R O hb Obd e he eb heb, ?_⟩
  intro I J hi hj hτ W Z b hcomm
  rcases subsingleton_or_nontrivial R with hs | hn
  · refine ⟨b ≫ Z.y, fun v => ?_, (DR.homotopySetoid _ _).iseqv.refl _⟩
    exact hs.elim _ _
  · exact read_square W Z b hτ
      (hc (integral_orientable A R h O e he) I J hi hj W Z b hcomm)

end ImplicitAtlas.Full.SA.LiftedBoundary
