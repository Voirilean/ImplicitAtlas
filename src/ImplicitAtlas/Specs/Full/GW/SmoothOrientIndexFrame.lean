import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ComplexLinear
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic

noncomputable section
open scoped Topology
open Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
set_option maxHeartbeats 1200000

/-- The original chart directions first, then three free complex marks and one
additional copy of the real coefficient space in a fixed frame. -/
abbrev Q (m d : ℕ) := Par m × ((Fin 3 → ℂ) × Par d)

abbrev Marks := Fin 3 → ℂ

def euclideanFrame (m : ℕ) : DetFrame.Frame (Par m) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex
    (finCongr (by simp [Par]))

def freeFrame : DetFrame.Frame Marks :=
  (realBasisOfComplex (Pi.basisFun ℂ (Fin 3))).reindex
    (finProdFinEquiv.trans (finCongr (by
      simpa only [Fintype.card_prod, Fintype.card_fin] using
        (Module.finrank_eq_card_basis (realBasisOfComplex (Pi.basisFun ℂ (Fin 3)))).symm)))

/-- Ordered concatenation. No exchange of the coefficient block with the
first factor, even in odd real dimension. -/
def orderedFrame (m d : ℕ) : DetFrame.Frame (Q m d) :=
  DetFrame.append (euclideanFrame m)
    (DetFrame.append freeFrame (euclideanFrame d) (LinearEquiv.refl ℝ _))
    (LinearEquiv.refl ℝ _)

/-- An onto linearization with a compactly related complex operator.
Only the original linearization is required to be onto. -/
structure Fibre (m d : ℕ) (W Y : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : ContinuousComplexStruct W) (K : ContinuousComplexStruct Y) where
  D : W →L[ℝ] Y
  C : W →L[ℝ] Y
  hD : fredholmCondition D
  onto : Function.Surjective D
  hC : fredholmCondition C
  linear : ∀ w, C (J.J w) = K.J (C w)
  compact : IsCompactOperator (C - D)
  frame : Q m d ≃ₗ[ℝ] operatorKernel D

structure ModelAt (m d : ℕ) where
  W : Type
  Y : Type
  [nw : NormedAddCommGroup W]
  [sw : NormedSpace ℝ W]
  [cw : CompleteSpace W]
  [ny : NormedAddCommGroup Y]
  [sy : NormedSpace ℝ Y]
  [cy : CompleteSpace Y]
  J : ContinuousComplexStruct W
  K : ContinuousComplexStruct Y
  M : Fibre m d W Y J K

attribute [instance] ModelAt.nw ModelAt.sw ModelAt.cw ModelAt.ny ModelAt.sy ModelAt.cy

variable {m d : ℕ}

def first (L : Par m ≃ₗ[ℝ] Par m) (d : ℕ) : Q m d ≃ₗ[ℝ] Q m d :=
  L.prod (LinearEquiv.refl ℝ _)

def ModelAt.change (a : ModelAt m d) (L : Par m ≃ₗ[ℝ] Par m) : ModelAt m d :=
  { a with M := { a.M with frame := (first L d).trans a.M.frame } }

def ModelAt.complexAxis (a : ModelAt m d) : determinantModel a.M.C ≃ₗ[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (operatorKernel a.M.C) := a.M.hC.2.1
  letI : FiniteDimensional ℝ (operatorCokernel a.M.C) := a.M.hC.2.2
  exact DetFrame.coord (a.J.kernel a.K a.M.C a.M.linear).canonicalFrame
    (a.J.cokernel a.K a.M.C a.M.linear).canonicalFrame

def ModelAt.axis (a : ModelAt m d) : determinantModel a.M.D ≃ₗ[ℝ] ℝ := by
  letI : FiniteDimensional ℝ (operatorCokernel a.M.D) := a.M.hD.2.2
  exact DetFrame.coord (DetFrame.push (orderedFrame m d) a.M.frame)
    (Module.finBasis ℝ (operatorCokernel a.M.D))

/-- Integral orientation pulled back from the complex endpoint through the
determinant bundle. This uses the whole Fredholm locus. -/
def ModelAt.generator (a : ModelAt m d) : ℤ ≃ₗ[ℤ] fredholmOrientation a.M.D :=
  let h := determinantFamilyAnalysis.2.2.2
  let t := compactComparison h.1 h.2.1
    (⟨a.M.D,a.M.hD⟩ : Locus a.W a.Y) ⟨a.M.C,a.M.hC⟩ a.M.compact
  ((orientationEvalEquiv (Module.finrank_self ℝ) 1 one_ne_zero).symm.trans
    (orientationTransport a.complexAxis).symm).trans t.symm

def ModelAt.value (a : ModelAt m d) : ℤ := (a.generator 1).val (a.axis.symm 1)

def ModelAt.sign (a : ModelAt m d) : ℤˣ := if 0 < a.value then 1 else -1

/-- Strict conjugation preserves both operators, complex structures, and
the entire real kernel frame, vector by vector. -/
def Identified (a b : ModelAt m d) : Prop :=
  ∃ (P : a.W ≃L[ℝ] b.W) (R : a.Y ≃L[ℝ] b.Y),
    (∀ w, P (a.J.J w) = b.J.J (P w)) ∧
    (∀ y, R (a.K.J y) = b.K.J (R y)) ∧
    (∀ w, R (a.M.D w) = b.M.D (P w)) ∧
    (∀ w, R (a.M.C w) = b.M.C (P w)) ∧
    ∀ q, P (a.M.frame q).val = (b.M.frame q).val

/-- The only non-complex basis changes needed after the curve has been
relabelled are changes of a linear splitting. -/
def shear (S : Q m d →ₗ[ℝ] Q m d) (h : ∀ v, S (S v) = 0)
    (t : ℝ) : Q m d ≃ₗ[ℝ] Q m d where
  toLinearMap := LinearMap.id + t • S
  invFun q := q - t • S q
  left_inv q := by simp [map_add, map_smul, h]
  right_inv q := by simp [map_sub, map_smul, h]


def adjust (m d : ℕ) (A : Marks ≃ₗ[ℂ] Marks) : Q m d ≃ₗ[ℝ] Q m d :=
  (LinearEquiv.refl ℝ _).prod ((A.restrictScalars ℝ).prod (LinearEquiv.refl ℝ _))

def markLift (d : ℕ) (B : Par m →ₗ[ℝ] Marks) : Q m d →ₗ[ℝ] Q m d :=
  (0 : Q m d →ₗ[ℝ] Par m).prod
    ((B.comp (LinearMap.fst ℝ _ _)).prod (0 : Q m d →ₗ[ℝ] Par d))

theorem markLift_sq (d : ℕ) (B : Par m →ₗ[ℝ] Marks) (q : Q m d) :
    markLift d B (markLift d B q) = 0 := by
  change ((0, B 0, 0) : Q m d) = 0
  rw [map_zero]
  rfl

def ModelAt.rebase (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d) : ModelAt m d :=
  { a with M := { a.M with frame := F.trans a.M.frame } }

/-- Compare two realisations of the same point, not two different points.
The extra E is fixed, the free labels change complex linearly with a real
correction from the chart, and there is one square-zero splitting correction. -/
def Aligned (a b : ModelAt m d) : Prop :=
  ∃ (A : Marks ≃ₗ[ℂ] Marks) (B : Par m →ₗ[ℝ] Marks)
    (S : Q m d →ₗ[ℝ] Q m d) (hS : ∀ v, S (S v) = 0),
    (∀ t, S (0,0,t) = 0) ∧ (∀ v, (S v).2.2 = 0) ∧
      Identified a (((b.rebase (shear S hS 1)).rebase
        (shear (markLift d B) (markLift_sq d B) 1)).rebase (adjust m d A))

def Naturality : Prop :=
  ∀ {m d : ℕ} (a b : ModelAt m d), Identified a b → a.value = b.value

def Constancy : Prop :=
  ∀ {m d : ℕ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (J : ContinuousComplexStruct W) (K : ContinuousComplexStruct Y)
    (f : Interval → Fibre m d W Y J K),
    (Continuous fun t => (f t).D) → (Continuous fun t => (f t).C) →
    (∀ q, Continuous fun t => ((f t).frame q).val) →
    (ModelAt.mk W Y J K (f 0)).value = (ModelAt.mk W Y J K (f 1)).value

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
set_option maxHeartbeats 1800000

section Geometric
variable {g n m d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- The base has complex dimension 3g - 3 + (n + 3). -/
abbrev Base (g n : ℕ) := Fin (3 * g + n) → ℂ

/-- At an anchor, split off the free base by a right inverse of the vertical
derivative. Use paired real coefficient variables, in their displayed order.
There is no determinant condition on the frame or on the splittings. -/
def Anchored (z : ↥(locus J β α)) (a : ModelAt m d) : Prop :=
  ∃ (r : StableThickened J β α), r.classOf = z.val ∧ r.val.domain.curve.nodes = ∅ ∧
  ∃ (k : ℕ) (p : ℝ) (N : Vertical.Model r.val k p) (b : Vertical.Chart N),
    b.regular ∧
    ∃ (P : (Base g n × N.U × N.E × N.E) ≃L[ℝ] a.W) (R : N.Y ≃L[ℝ] a.Y)
      (coeffFrame : Par d ≃ₗ[ℝ] N.E),
      (∀ u v e t, a.M.D (P (u,v,e,t)) =
        R (fderiv ℝ b.F b.center (v,e))) ∧
      (∀ u v e t, ∃ v' : N.U, a.J.J (P (u,v,e,t)) =
        P (Complex.I • u, v', -t, e) ∧
        ∀ c, N.ξ v' c = J.ac.endo (r.val.u c) (N.ξ v c)) ∧
      (∀ y x w, N.η (R.symm (a.K.J (R y))) x w =
        J.ac.endo (r.val.u (r.val.domain.curve.ν x)) (N.η y x w)) ∧
      ∀ t, (a.M.frame (0,0,t)).val = P (0,0,0,coeffFrame t)

abbrev ChartOf (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J)
    [TopologicalSpace ↥(locus J β α)] (m : ℕ) :=
  PartialHomeomorph ↥(locus J β α) (Par m)

def Seen (z : ↥(locus J β α)) (m : ℕ) := ∃ e : ChartOf J β α m, SmoothAt e z

def Between (e f : ChartOf J β α m) (z : ↥(locus J β α)) (L : Par m ≃ₗ[ℝ] Par m) :=
  HasFDerivAt (fun t => f (e.symm t)) L.toContinuousLinearMap (e z)

/-- The common trivialization is local to e. It is continuous over a
neighbourhood in the moduli space and anchored at every point there.
Strict comparisons with the references are only made over the same point. -/
def LocalModels (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J)
    [TopologicalSpace ↥(locus J β α)] (m : ℕ) : Prop :=
  let d := Module.finrank ℝ (Coeff α)
  ∃ (r : ∀ z : ↥(locus J β α), Seen z m → ChartOf J β α m)
    (a : ∀ z : ↥(locus J β α), Seen z m → ModelAt m d),
    (∀ z h, SmoothAt (r z h) z ∧ Anchored z (a z h)) ∧
    ∀ e : ChartOf J β α m, ∀ x, SmoothAt e x →
      ∃ (U : Set ↥(locus J β α)), U ∈ 𝓝 x ∧ IsPathConnected U ∧
      ∃ (E H : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
        (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H) (_ : CompleteSpace H)
        (I : ContinuousComplexStruct E) (K : ContinuousComplexStruct H)
        (f : ↥(locus J β α) → Fibre m d E H I K),
        ContinuousOn (fun z => (f z).D) U ∧ ContinuousOn (fun z => (f z).C) U ∧
        (∀ q, ContinuousOn (fun z => ((f z).frame q).val) U) ∧
        ∀ z ∈ U, Anchored z (ModelAt.mk E H I K (f z)) ∧
          ∀ hz : SmoothAt e z, ∀ L, Between e (r z ⟨e,hz⟩) z L →
            Aligned ((a z ⟨e,hz⟩).change L) (ModelAt.mk E H I K (f z))

end Geometric

def Geometry : Prop := Statement (fun data β D =>
  AtRegular data β D (fun A m τR => letI := τR
    (∀ (e f : ChartOf _ β (FinFam data A) m) z, SmoothAt e z → SmoothAt f z →
      TransitionPoint e f z) → LocalModels _ β (FinFam data A) m))

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
