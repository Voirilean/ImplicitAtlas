import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/-! Scratch: the two corrected statements of Lemma 5.2.4 elaborate. -/

open CategoryTheory TopologicalSpace Opposite
noncomputable section

namespace ImplicitAtlas.Full.VA.BoundarySignCheck

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.ChartIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.ChartIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

/-- **Lemma 5.2.4** with the sign of the library conventions. -/
def BoundaryClassStatement' : Prop :=
  GA.LocallyOrientable A →
    ∀ (v : HA.compactCechH (orientationComplex O A.boundary) d →ₗ[R] R)
      (w : HA.compactCechH
        (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1) →ₗ[R] R),
      IsVFCWith A R h O e v → IsVFCWith (GA.boundaryAtlas A hb) R h Obd eb w →
      ∀ (a : HA.compactCechH
          (orientationComplex Obd (GA.boundaryAtlas A hb).boundary) (d - 1))
        (a' : HA.compactCechH
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) (d - 1))
        (b : HA.compactCechH (orientationComplex O A.boundary) (d - 1 + 1))
        (b' : HA.compactCechH (orientationComplex O A.boundary) d),
        PushCorresponds (GA.boundaryInclusion A) Obd.openModule (d - 1) a'
          (fromVanishing A R Obd _ (d - 1) a) →
        CechConnects R (orientationShortComplex A R O hb Obd e he eb heb) (d - 1) a' b →
        HEq b b' → v b' = HA.shiftSign R (d - 1) * w a

variable [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary]

/-- **Lemma 5.2.4, lifted**, with the sign of the library conventions. -/
def LiftedBoundaryStatement' : Prop :=
  (GA.boundaryAtlas A hb).boundary = ∅ ∧
  ∃ θ, SA.IsBoundaryArrow A R O hb Obd e he eb heb θ ∧
    ∀ (I : SA.VirtualInput A R h O) (J : SA.VirtualInput (GA.boundaryAtlas A hb) R h Obd),
      I.e = e → J.e = eb → (∀ x, J.τ x = I.τ x) →
      ∀ (W : SA.VirtualResolution I) (Z : SA.VirtualResolution J)
        (b : SA.complex917 W.T.sub.B W.T.sub.frames ⟶ DR.relativeFiber Z.res),
        DR.Homotopic (b ≫ Z.φ ≫ DR.fiberProj (DR.closedRestriction J.pair))
          ((W.lamY ≫ SA.alpha (SA.RigidCech.singleK I.pair.source)) ≫
            SA.kMap (SA.singleMap θ)) →
        ∃ w : SA.complex917 W.T.sub.B W.T.sub.frames ⟶ DR.placed (ModuleCat.of R R) (d - 1),
          (∀ v : (SA.complex917 W.T.sub.B W.T.sub.frames).X (d - 1),
            DR.readForm w v =
              HA.shiftSign R d •
                DR.readForm W.y ((0 : (SA.complex917 W.S.B W.S.frames).X d), v)) ∧
          DR.Homotopic (b ≫ Z.y) w

end ImplicitAtlas.Full.VA.BoundarySignCheck
end
