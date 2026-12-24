import ImplicitAtlas.Specs.Full.GA.OrientationExistence

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.GA

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {d : ℤ}

/-- Actual local orientation lines and relative (co)homological computations
from Def. 4.1.1--2 and A.6.2--5. No virtual orientation on the base is assumed. -/
def LocalOrientationLineFacts (A : Atlas X ι d) (R : Type) [CommRing R] : Prop :=
  (∀ I : Finset ι, Nonempty (R ≃ₗ[R] ObsLine A.lab I R)) ∧
  (∀ (I : Finset ι) (y : A.Regular I), Nonempty (R ≃ₗ[R] chartLine A I y R)) ∧
  LocallyOrientableOver A R ∧ NormalProductLaws A R ∧
  (∀ I : Finset ι, StalkIdentificationByRelief A I R)

/-- The comparison laws required in the original NormalCompatible predicate,
without a candidate orientation system or identification. -/
def OrientationNormalFacts (A : Atlas X ι d) (R : Type) [CommRing R] : Prop :=
  NormalComparisonIndependent A R ∧ NormalComparisonEquivariant A R ∧
  NormalComparisonComp A R ∧ NormalComparisonId A R

/-- Algebraic data on the actual base fibres, before the topology of the sheaf
is constructed. The fibre type may be chosen from any regular covering chart
at x, but all chart identifications must agree with actual group transports
and normal comparisons. In particular this structure is not an orientation
system or a sheaf. -/
structure OrientationFibreData (A : Atlas X ι d) (R : Type) [CommRing R]
    (u : NormalComparisonLaws A R) where
  fibre : X → ModuleCat.{0} R
  identify : ∀ (I : Finset ι) (x : X) (y : A.Regular I),
    Foot A.transitions ∅ I y.val (A.base x) →
    (fibre x ≃ₗ[R] (ObsLine A.lab I R →ₗ[R] chartLine A I y R))
  transport : ∀ (I : Finset ι) (x : X) (y : A.Regular I)
    (p : Foot A.transitions ∅ I y.val (A.base x))
    (g : Gamma A.lab I) (p' : Foot A.transitions ∅ I (A.regularAct I g y).val (A.base x))
    (v : fibre x) (w : ObsLine A.lab I R),
    identify I x (A.regularAct I g y) p' v ((obsLineAction A.lab I g).hom w) =
      chartTransport A R I y g (identify I x y p v w)
  stabilizer : ∀ (I : Finset ι) (x : X) (y : A.Regular I)
    (p : Foot A.transitions ∅ I y.val (A.base x))
    (g : Gamma A.lab I) (h : A.charts.act I g y.val = y.val)
    (v : fibre x) (w : ObsLine A.lab I R),
    identify I x y p v ((obsLineAction A.lab I g).hom w) =
      (chartLineAction (R := R) A I y g h).hom (identify I x y p v w)
  square : ∀ (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J) (x : X)
    (pI : Foot A.transitions ∅ I y.val (A.base x))
    (pJI : Foot A.transitions I J z.val y.val)
    (c : NormalModel A I J y z) (v : fibre x),
    identify I x y pI v =
      NormalComparison A R u I J h y z pJI c
        (identify J x z ((A.compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val (A.base x)).mpr
          ⟨y.val, pJI, pI⟩) v)

/-- A sheaf realizing algebraic fibres, with the actual local section
identifications in both directions. Equivariance and the normal square remain
the separate algebraic properties of OrientationFibreData. -/
def OrientationFibreData.Glued {A : Atlas X ι d} {R : Type} [CommRing R]
    {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u) : Prop :=
  ∃ (O : OrientationSystem X R) (j : ∀ x : X, O.fiber x ≃ₗ[R] F.fibre x),
    SheafIdentification A R O (fun I x y p => (j x).trans (F.identify I x y p))

/-- Exact closed auxiliary claims used by the ORI proof. -/
def AllNormalModels : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d), NormalModelExistence A

def AllOrientationLineFacts : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
    UnitsAt A.lab R → LocallyOrientable A → LocalOrientationLineFacts A R

def AllOrientationNormalFacts : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
    UnitsAt A.lab R → LocallyOrientable A →
    NormalModelExistence A → LocalOrientationLineFacts A R →
    ∃ _ : NormalComparisonLaws A R, OrientationNormalFacts A R

def AllOrientationFibres : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
    UnitsAt A.lab R → LocallyOrientable A →
    NormalModelExistence A → LocalOrientationLineFacts A R →
    ∀ (u : NormalComparisonLaws A R), OrientationNormalFacts A R →
      Nonempty (OrientationFibreData A R u)

def AllOrientationGlue : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
    UnitsAt A.lab R → LocallyOrientable A →
    NormalModelExistence A → LocalOrientationLineFacts A R →
    ∀ (u : NormalComparisonLaws A R), OrientationNormalFacts A R →
      ∀ F : OrientationFibreData A R u, F.Glued

end ImplicitAtlas.Full.GA

end
