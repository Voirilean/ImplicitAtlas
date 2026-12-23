import ImplicitAtlas.Specs.Full.HF.MorseRevisedThickening
import ImplicitAtlas.Specs.Full.HF.FloerAtlas
import ImplicitAtlas.Specs.Full.AN.NeckDecay
import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-! Pardon Proposition 10.6.2, Appendix C. The projection coordinates,
formal linearization and actual geometric construction obligations are
kept distinct. -/
noncomputable section
open scoped Manifold ContDiff Topology Classical TensorProduct
namespace ImplicitAtlas.Full.HF

/-- The fibre has precisely the shifted virtual dimension. The target
is the complement, not the entire coefficient space; the coordinate
chart maps to an open subset, including at the corner. -/
structure MorseRevisedProjectionChart {T W : Type} [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (s : T → W) (x : T) (d : ℤ) (eI eDiff corners : ℕ) where
  euclidean : ℕ
  chart : ProjectionChart (V := (Fin corners → NNReal) × EuclideanSpace ℝ (Fin euclidean)) s x
  fiberDim : ((corners + euclidean : ℕ) : ℤ) = d + (eI : ℤ)
  targetDim : Module.finrank ℝ W = eDiff
  openChart : chart.IsOpenChart

theorem MorseRevisedProjectionChart.shifted_nonneg {T W : Type} [TopologicalSpace T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {s : T → W} {x : T} {d : ℤ} {eI eDiff corners : ℕ}
    (C : MorseRevisedProjectionChart s x d eI eDiff corners) : 0 ≤ d + (eI : ℤ) := by
  rw [← C.fiberDim]
  positivity

section Revised
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}

/-- Actual obstruction space coordinates from the specified finite
product. Normed realization is chosen rather than assigning arbitrary
dimensions. -/
abbrev RevisedObstructions (J : Finset (FloerThickeningIndex U σ γm γp)) :=
  ∀ α : J, α.1.datum.obstruction.carrier

/-- Fixed-curve based section of the actual B equation. The variation
is raw, not already a solution. Coefficient directions are recovered
from the pointwise coefficient increments, and the projection is the
actual quotient by the selected linear subspace of allowed old directions. -/
structure RevisedLinearization (a : RevisedThickenedTrajectory J k)
    (W Y Z Q : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  coeffEquiv : Z ≃ₗ[ℝ] RevisedObstructions J
  old : Submodule ℝ Z
  quotient : Q ≃ₗ[ℝ] (Z ⧸ old)
  coeff : W →L[ℝ] Z
  pr : W →L[ℝ] Q
  projection_eq : ∀ v, quotient (pr v) = old.mkQ (coeff v)
  vary : W → RevisedThickenedData J k
  vary_zero : vary 0 = a.toRevisedThickenedData
  curveFixed : ∀ v, (vary v).traj.tree = a.traj.tree
  coeff_eq : ∀ v α, (vary v).coeff α = a.coeff α + coeffEquiv (coeff v) α
  basedSection : W → Y
  eval : Y → (a.traj.tree.Preimage × ℂ) → E × (ℝ × ℝ)
  eval_linear : ∀ (c : ℝ) (y y' : Y), eval (c • y + y') =
    fun x => c • eval y x + eval y' x
  eval_injective : Function.Injective eval
  section_zero : basedSection 0 = 0
  residual_eval : ∀ (v : W) (x : a.traj.tree.Preimage × ℂ),
    eval (basedSection v) x =
      (vary v).residual
        (cast (congrArg (fun T : AN.FloerCylinderTree k => T.Preimage × ℂ)
          (curveFixed v).symm) x)
  linearized : W →L[ℝ] Y
  linearized_deriv : HasFDerivAt basedSection linearized 0

namespace RevisedLinearization
variable {a : RevisedThickenedTrajectory J k}
  {W Y Z Q : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  (L : RevisedLinearization a W Y Z Q)

theorem eval_zero (x : a.traj.tree.Preimage × ℂ) : L.eval 0 x = 0 := by
  have h := congrFun (L.eval_linear 1 0 0) x
  have h' : L.eval 0 x + 0 = L.eval 0 x + L.eval 0 x := by simpa using h
  exact (add_left_cancel h').symm

theorem vary_equation (v : W) :
    (∀ x : a.traj.tree.Preimage × ℂ, L.eval (L.basedSection v) x = 0) ↔
      (L.vary v).Equation := by
  change (∀ x : a.traj.tree.Preimage × ℂ, L.eval (L.basedSection v) x = 0) ↔
    (∀ y : (L.vary v).traj.tree.Preimage × ℂ, (L.vary v).residual y = 0)
  let e : ((L.vary v).traj.tree.Preimage × ℂ) = (a.traj.tree.Preimage × ℂ) :=
    congrArg (fun T : AN.FloerCylinderTree k => T.Preimage × ℂ) (L.curveFixed v)
  constructor
  · intro h y
    have hy := h (cast e y)
    rw [L.residual_eval] at hy
    change (L.vary v).residual (cast e.symm (cast e y)) = 0 at hy
    simpa using hy
  · intro h x
    rw [L.residual_eval]
    exact h _

theorem basedSection_zero_iff (v : W) :
    L.basedSection v = 0 ↔ (L.vary v).Equation := by
  constructor
  · intro h
    apply (L.vary_equation v).mp
    intro x
    rw [h, L.eval_zero]
  · intro h
    apply L.eval_injective
    funext x
    exact ((L.vary_equation v).mpr h x).trans (L.eval_zero x).symm

/-- Formal regularity is actual surjectivity with no condition that
all marked components be stable. Finite automorphisms alone are not enough. -/
def IsRegular : Prop :=
  Subsingleton (RevisedThickenedTrajectory.Iso a a) ∧
    Function.Surjective (fun v : W => (L.linearized v, L.pr v))

end RevisedLinearization

/-- The fixed-stratum subset uses the actual fit of the raw trajectory
to the face and breaking data; this is not an arbitrary named subset. -/
def revisedStratumSet (J : Finset (FloerThickeningIndex U σ γm γp))
    (st : AN.FloerStratum n σ.Orbit) : Set (RevisedThickenedModuli J) :=
  {x | ∃ b : StableRevisedThickened J, Quot.mk _ b = x ∧
    Nonempty (AN.FloerStratumFit st b.1.2.traj.line b.1.2.traj.building.orbit)}

/-- The space over a chosen lower stratum carries its relative topology,
not the topology of the full unstratified ambient space. -/
abbrev RevisedStratumSpace (J : Finset (FloerThickeningIndex U σ γm γp))
    (st : AN.FloerStratum n σ.Orbit) := ↥(revisedStratumSet J st)

/-- Codimension in the flow stratification: omitted simplex vertices
and intermediate breaking orbits. -/
def revisedStratumCodim (st : AN.FloerStratum n σ.Orbit) : ℕ :=
  n - st.dim + (st.blocks - 1)

/-- The analytic slice package is the actual C.1.2 bubble and
constant-cylinder slice data at the building, not a boolean that
pretends a slice was constructed. The marked intersections of B
are already specified in its datum. -/
structure RevisedSlices (a : RevisedThickenedTrajectory J k) where
  bubble : AN.FloerBubbleSlice a.traj.building
  main : AN.FloerMainSlice a.traj.building
  disjoint : Disjoint bubble.D.carrier main.H.carrier

/-- A linearization bundle for a representative, with the real
coefficient space and quotient explicit. -/
structure RevisedLinearizationBundle (a : RevisedThickenedTrajectory J k)
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] where
  carrier : Type
  target : Type
  quotient : Type
  [instCarrier : NormedAddCommGroup carrier]
  [modCarrier : NormedSpace ℝ carrier]
  [instTarget : NormedAddCommGroup target]
  [modTarget : NormedSpace ℝ target]
  [instQuotient : NormedAddCommGroup quotient]
  [modQuotient : NormedSpace ℝ quotient]
  data : RevisedLinearization a carrier target Z quotient
  slices : RevisedSlices a

attribute [instance] RevisedLinearizationBundle.instCarrier RevisedLinearizationBundle.modCarrier
  RevisedLinearizationBundle.instTarget RevisedLinearizationBundle.modTarget
  RevisedLinearizationBundle.instQuotient RevisedLinearizationBundle.modQuotient

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def RevisedLinearizationBundle.IsRegular {a : RevisedThickenedTrajectory J k}
    (b : RevisedLinearizationBundle a Z) : Prop := by
  letI := b.instCarrier
  letI := b.modCarrier
  letI := b.instTarget
  letI := b.modTarget
  letI := b.instQuotient
  letI := b.modQuotient
  exact b.data.IsRegular

/-- Actual family of formal linearizations; for I=J use all
coefficient directions, and for I⊆J select the old subspace explicitly. -/
structure RevisedRegularPackage (J : Finset (FloerThickeningIndex U σ γm γp))
    (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] where
  md : RevisedMetricData J
  coeffEquiv : Z ≃ₗ[ℝ] RevisedObstructions J
  lin : (st : AN.FloerStratum n σ.Orbit) → (a : AnyRevisedThickened J) → RevisedLinearizationBundle a.2 Z
  same_coeff : ∀ st a, (lin st a).data.coeffEquiv = coeffEquiv
  all_directions : ∀ st a, (lin st a).data.old = ⊤
  vary_fit : ∀ st a, Nonempty (AN.FloerStratumFit st a.2.traj.line a.2.traj.building.orbit) →
    ∀ v, Nonempty (AN.FloerStratumFit st ((lin st a).data.vary v).traj.line
      ((lin st a).data.vary v).traj.building.orbit)

def RevisedRegularPackage.sectionCoeff (P : RevisedRegularPackage J Z)
    (x : RevisedThickenedModuli J) : Z :=
  P.coeffEquiv.symm (RevisedThickenedModuli.coeffSection J x)

def revisedRegularSet (P : RevisedRegularPackage J Z) (st : AN.FloerStratum n σ.Orbit) :
    Set (RevisedStratumSpace J st) :=
  {x | ∃ a : StableRevisedThickened J, Quot.mk _ a = x.val ∧
    Nonempty (AN.FloerStratumFit st a.1.2.traj.line a.1.2.traj.building.orbit) ∧
    (P.lin st a.1).IsRegular}

def RevisedRegularOpen (P : RevisedRegularPackage J Z) (st : AN.FloerStratum n σ.Orbit)
    (gp gq : ℤ) : Prop := by
  letI := revisedThickenedModuliTopology P.md
  exact IsOpen (revisedRegularSet P st) ∧
    ∀ x ∈ revisedRegularSet P st,
      0 ≤ flowDimension gp gq n (revisedStratumCodim st) + (Module.finrank ℝ Z : ℤ)


variable {J' : Finset (FloerThickeningIndex U σ γm γp)}
  {Z' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Actual decomposition of E_J as E_I × E_(J\I). All maps recover
the corresponding coordinates of the very same coefficient section. -/
structure RevisedComplement (P : RevisedRegularPackage J Z)
    (P' : RevisedRegularPackage J' Z') (h : J ⊆ J') (W : Type)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] where
  split : Z' ≃ₗ[ℝ] (Z × W)
  new : W ≃ₗ[ℝ] (∀ α : {α : J' // α.1 ∉ J}, α.1.1.datum.obstruction.carrier)
  restrictCoord : ∀ z (α : J), P.coeffEquiv (split z).1 α =
    P'.coeffEquiv z ⟨α.1,h α.2⟩
  newCoord : ∀ z (α : {α : J' // α.1 ∉ J}), new (split z).2 α =
    P'.coeffEquiv z α.1

namespace RevisedComplement
variable {P : RevisedRegularPackage J Z} {P' : RevisedRegularPackage J' Z'}
  {h : J ⊆ J'} (C : RevisedComplement P P' h W)

def sectionNew (x : RevisedThickenedModuli J') : W := (C.split (P'.sectionCoeff x)).2

include C in
theorem ranks : Module.finrank ℝ Z' = Module.finrank ℝ Z + Module.finrank ℝ W := by
  simpa [Module.finrank_prod] using C.split.finrank_eq

theorem zero_iff (x : RevisedThickenedModuli J') :
    C.sectionNew x = 0 ↔ x ∈ revisedThickenedFootprint h := by
  constructor
  · intro hz α ha
    have he := C.newCoord (P'.sectionCoeff x) ⟨α,ha⟩
    change C.new (C.sectionNew x) ⟨α,ha⟩ = _ at he
    rw [hz,map_zero] at he
    simpa [RevisedRegularPackage.sectionCoeff] using he.symm
  · intro hz
    apply C.new.injective
    rw [map_zero]
    funext α
    change C.new (C.split (P'.sectionCoeff x)).2 α = 0
    rw [C.newCoord]
    simpa [RevisedRegularPackage.sectionCoeff] using hz α.1 α.2

/-- Actual subspace E_I of E_J is the kernel of the complementary
projection. This is exactly the selected subspace E' in Appendix C. -/
def oldSubspace : Submodule ℝ Z' :=
  LinearMap.ker ((LinearMap.snd ℝ Z W).comp C.split.toLinearMap)

theorem mem_oldSubspace (z : Z') : z ∈ C.oldSubspace ↔ (C.split z).2 = 0 := Iff.rfl

end RevisedComplement

/-- Top stratum means no deeper breaking/deletion data fit the same
trajectory; codimension increases strictly for proper boundary levels.
The actual fit is used for membership, not an arbitrary corner flag. -/
def revisedTopStratum (J : Finset (FloerThickeningIndex U σ γm γp))
    (st : AN.FloerStratum n σ.Orbit) : Set (RevisedStratumSpace J st) :=
  {x | ∀ t : AN.FloerStratum n σ.Orbit,
    revisedStratumCodim st < revisedStratumCodim t → x.val ∉ revisedStratumSet J t}

/-- Universe-polymorphic geometric realization of the locked chart:
the actual revised moduli lives in Type 1, whereas HF05 ProjectionChart
and the locked acceptance record live in Type 0.  Both charts describe
the same projection, with the same two fibre dimensions and actual
target. The chart additionally respects each closed-stratum incidence. -/
def RevisedStratifiedProjectionAt (P' : RevisedRegularPackage J' Z')
    (st : AN.FloerStratum n σ.Orbit) (s : RevisedStratumSpace J' st → W)
    (x : RevisedStratumSpace J' st) (d : ℤ) (eI : ℕ) : Prop := by
  letI := revisedThickenedModuliTopology P'.md
  exact ∃ c e : ℕ, ((c + e : ℕ) : ℤ) = d + (eI : ℤ) ∧
    (x ∈ revisedTopStratum J' st → c = 0) ∧
    ∃ V : Set (RevisedStratumSpace J' st), IsOpen V ∧ x ∈ V ∧
      V ⊆ revisedRegularSet P' st ∧
      ∃ O : Set (((Fin c → NNReal) × EuclideanSpace ℝ (Fin e)) × W), IsOpen O ∧
      ∃ chart : ↥V ≃ₜ ↥O,
        (∀ y : ↥V, (chart y).val.2 = s y.val) ∧
        (∀ (hx : x ∈ V) i, (chart ⟨x, hx⟩).val.1.1 i = 0) ∧
        ∀ t : AN.FloerStratum n σ.Orbit,
          ∃ F : Set (Set (Fin c)), ∀ y : ↥V,
            y.val.val ∈ revisedStratumSet J' t ↔
              {i | (chart y).val.1.1 i = 0} ∈ F

/-- Prop 10.6.2(ii): for every point of the actual complementary zero
fibre over a regular smaller point, a compatible chart of the ambient
larger space exists. The larger formal derivative must be surjective
with the actual projection to E_J/E_I, not merely with an arbitrary
quotient. Neither openness nor chart existence is an input hypothesis
of the statement. -/
def RevisedProjectionStatement (P : RevisedRegularPackage J Z)
    (P' : RevisedRegularPackage J' Z') (h : J ⊆ J') (st : AN.FloerStratum n σ.Orbit)
    (gp gq : ℤ) : Prop := by
  letI := revisedThickenedModuliTopology P.md
  letI := revisedThickenedModuliTopology P'.md
  exact ∃ C : RevisedComplement P P' h W,
    ∃ ψ : ↥(revisedThickenedFootprint h) → RevisedThickenedModuli J,
      IsRevisedThickenedForgetMap h ψ ∧ Continuous ψ ∧ IsOpen (Set.range ψ) ∧
      (∀ x : ↥(revisedThickenedFootprint h),
        x.val ∈ revisedStratumSet J' st → ψ x ∈ revisedStratumSet J st) ∧
      (∀ x : ↥(revisedThickenedFootprint h),
        P.sectionCoeff (ψ x) = (C.split (P'.sectionCoeff x.val)).1) ∧
      ∀ (x : RevisedStratumSpace J' st) (hx : x.val ∈ revisedThickenedFootprint h)
        (hy : ψ ⟨x.val,hx⟩ ∈ revisedStratumSet J st),
        (⟨ψ ⟨x.val,hx⟩,hy⟩ : RevisedStratumSpace J st) ∈ revisedRegularSet P st →
        x ∈ revisedRegularSet P' st ∧
        (∃ b : StableRevisedThickened J', Quot.mk _ b = x.val ∧
          ∃ L : RevisedLinearizationBundle b.1.2 Z',
            L.data.coeffEquiv = P'.coeffEquiv ∧ L.data.old = C.oldSubspace ∧ L.IsRegular) ∧
        RevisedStratifiedProjectionAt P' st (fun y => C.sectionNew y.val) x
          (flowDimension gp gq n (revisedStratumCodim st)) (Module.finrank ℝ Z)

structure RevisedPackageBundle (J : Finset (FloerThickeningIndex U σ γm γp)) where
  coeffSpace : Type
  [instGroup : NormedAddCommGroup coeffSpace]
  [instModule : NormedSpace ℝ coeffSpace]
  [instFinite : FiniteDimensional ℝ coeffSpace]
  data : RevisedRegularPackage J coeffSpace

attribute [instance] RevisedPackageBundle.instGroup RevisedPackageBundle.instModule RevisedPackageBundle.instFinite

 /-- The index-set restriction B(σ,p,q)^{≥s}, expressed through
the actual fit relation: a datum indexed at an ancestor stratum
can be evaluated on paths in the chosen closed stratum. -/
def RevisedAdmissibleFor (J : Finset (FloerThickeningIndex U σ γm γp))
    (st : AN.FloerStratum n σ.Orbit) : Prop :=
  ∀ α : J, ∀ (k : ℕ) (p : AN.FloerMorsePath n k)
    (γ : ∀ i : Fin (k+1), σ.Orbit (p.vertex i)),
    Nonempty (AN.FloerStratumFit st p γ) →
      Nonempty (AN.FloerStratumFit α.1.stratum p γ)

/-- Both regularity statements must hold simultaneously for every index
set and every admissible stratum, and for every inclusion. -/
def RevisedRegularityStatement
    (P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J)
    (gp gq : ℤ) : Prop :=
  (∀ J st, RevisedAdmissibleFor J st → RevisedRegularOpen (P J).data st gp gq) ∧
  ∀ J J' (h : J ⊆ J') st, RevisedAdmissibleFor J' st →
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (_ : FiniteDimensional ℝ W), RevisedProjectionStatement (W := W) (P J).data (P J').data h st gp gq


/-- C.1.1: each labelled marked configuration in B is compared with
the AN incidence/slice data for its actual factor. The same curve,
line, building, fit, marks and thickening core are used. -/
def RevisedMarkedSliceStatement (a : RevisedThickenedTrajectory J k) : Prop :=
  ∀ α : J,
    ∃ (D : AN.FloerMorseDeformation σ.Orbit a.traj.line a.traj.building.orbit α.1.stratum)
      (S : AN.FloerSlices a.traj.building D Unit),
      D.fit = a.fit α ∧ S.block () = α.1.block ∧ HEq (S.thickening ()) α.1.datum.core ∧
        HEq (S.intersection.point ()) (a.pts α)

/-- The analytic realization needs both weighted and unweighted
Fredholm operators, on their actual based section models, with
the commutative square and elliptic comparison of C.5. -/
def RevisedWeightedFredholmStatement {a : RevisedThickenedTrajectory J k}
    {V Y Q : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : RevisedLinearization a V Y Z Q) : Prop :=
  ∃ (V' Y' : Type) (_ : NormedAddCommGroup V') (_ : NormedSpace ℝ V')
    (_ : NormedAddCommGroup Y') (_ : NormedSpace ℝ Y')
    (F : V' → Y') (D' : V' →L[ℝ] Y')
    (i : V →L[ℝ] V') (j : Y →L[ℝ] Y')
    (h : ∀ v, D' (i v) = j (L.linearized v)),
    (∀ v, F (i v) = j (L.basedSection v)) ∧
    HasFDerivAt F D' 0 ∧ Function.Injective i ∧ Function.Injective j ∧ DenseRange j ∧
    AN.EllipticLifting L.linearized D' i j ∧ AN.LinearizationFredholm L.linearized D' i j h

/-- AN's joint regularity condition is exactly the regularity
condition used here, together with trivial automorphisms. -/
theorem RevisedLinearization.regular_iff_AN {a : RevisedThickenedTrajectory J k}
    {V Y Q : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : RevisedLinearization a V Y Z Q) :
    L.IsRegular ↔ Subsingleton (RevisedThickenedTrajectory.Iso a a) ∧
      AN.LinearizationRegular L.linearized L.pr := by
  unfold RevisedLinearization.IsRegular AN.LinearizationRegular
  rw [AN.surjective_pair_iff]

/-- Actual chart germ (C.2.1). The parameter space is the AN model of
the base building, with one complex coordinate per bubble node, forced
breaks and actual Morse transverse slices. The local Type 0 AN
readout is compared to an open set in the actual B quotient, not a
surrogate moduli with unrelated topology or coefficient section. -/
def RevisedANGluingStatement (P : RevisedRegularPackage J Z)
    (st : AN.FloerStratum n σ.Orbit) (b : StableRevisedThickened J)
    (hx : Quot.mk _ b ∈ revisedStratumSet J st)
    (L : RevisedLinearizationBundle b.1.2 Z) (paramRank : ℕ) : Prop := by
  letI := revisedThickenedModuliTopology P.md
  let x : RevisedStratumSpace J st := ⟨Quot.mk _ b,hx⟩
  exact ∃ (D : AN.FloerMorseDeformation σ.Orbit b.1.2.traj.line b.1.2.traj.building.orbit st)
      (m : ℕ),
    let Param := AN.FloerChartParameters b.1.2.traj.tree.nBubble m D
    ∃ (p₀ : Param) (V T : Type) (_ : TopologicalSpace T)
      (f : Param → AN.GluingFiber)
      (pre : ∀ p, AN.BasedDirections L.data.basedSection → (f p).X)
      (transport : ∀ p, (f p).H →L[ℝ] (f p).X)
      (r : AN.GluingReadout f V Z)
      (realize : Param × V × Z → T) (view : T → Param × V × Z)
      (x₀ : T) (atPoint : T → AN.GluingFiber)
      (component : ∀ y, (atPoint y).X →L[ℝ] Z)
      (O : Set T) (N : Set (RevisedStratumSpace J st)),
      IsOpen O ∧ IsOpen N ∧ x₀ ∈ O ∧ x ∈ N ∧
      ∃ (e : ↥O ≃ₜ ↥N) (h₀ : x₀ ∈ O),
        (e ⟨x₀,h₀⟩).val = x ∧
        r.e₀ = P.sectionCoeff (Quot.mk _ b) ∧
        p₀.1.1 = 0 ∧ p₀.1.2.val = 0 ∧
        (∃ c e : ℕ, c + e = paramRank ∧
          ∃ A : Set Param, IsOpen A ∧ p₀ ∈ A ∧
            ∃ O : Set ((Fin c → NNReal) × EuclideanSpace ℝ (Fin e)), IsOpen O ∧ Nonempty (↥A ≃ₜ ↥O)) ∧
        (∀ y : ↥O, (view y.val).2.2 = P.sectionCoeff (e y).val.val) ∧
        (∀ y : ↥O, y.val ∈ AN.gluingRegularSet L.data.old atPoint component ↔
          (e y).val ∈ revisedRegularSet P st) ∧
        AN.GluingGermStatement f L.data.basedSection pre transport r L.data.old L.data.coeff
          realize view p₀ x₀ atPoint component ∧
        AN.GraphToWeightedCorrection f r view x₀

/-- The analytic estimates used for both kinds of necks are explicit
obligations, retaining the genuine hypotheses (in particular the
positive spectral gap for the centered connecting-cylinder equation).
No decay theorem for arbitrary B maps is asserted. -/
def RevisedNeckAnalysis : Prop :=
  AN.AsymptoticGapPositive ∧ AN.NeckDecayBridgesConvergence ∧
  (∀ n : ℕ, AN.NeckDecayStatement n ∧ AN.BubbleNeckEstimate n) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V],
    AN.ConnectingCylinderDecay V

/-- Every formally regular B point admits the marked slices, the
weighted comparison, and a genuine AN chart germ. The geometric
construction is the conclusion, not a hypothesis called regularity. -/
def RevisedAnalyticRealization (P : RevisedRegularPackage J Z) : Prop :=
  RevisedNeckAnalysis ∧ ∀ st (b : StableRevisedThickened J)
    (hx : Quot.mk _ b ∈ revisedStratumSet J st),
    (P.lin st b.1).IsRegular →
    RevisedMarkedSliceStatement b.1.2 ∧
    RevisedWeightedFredholmStatement (P.lin st b.1).data ∧
    (∃ m, RevisedANGluingStatement P st b hx (P.lin st b.1) m)


/-- The actual Fredholm orientation of the sliced derivative.
This is not an independently selected rank-one module. -/
abbrev RevisedLinearizationBundle.detLine {a : RevisedThickenedTrajectory J k}
    (L : RevisedLinearizationBundle a Z) : Type :=
  EL.fredholmOrientation L.data.linearized

/-- Orientation of the gluing parameter directions together with the
Fredholm determinant, then the right dual of the actual E_I, in this
order. The dimension of the parameter model is specified separately by
the chart index identity, since D holds the curve fixed. -/
abbrev RevisedVirtualLine {a : RevisedThickenedTrajectory J k}
    (L : RevisedLinearizationBundle a Z) (m : ℕ) : Type :=
  ((AN.vectorOrientation (EuclideanSpace ℝ (Fin m))).carrier ⊗[ℤ] L.detLine) ⊗[ℤ]
    EL.orientationRightDual (AN.vectorOrientation Z).carrier

/-- The determinant transport uses a path of actual Fredholm operators
in a common complete model. Endpoint operations are actual conjugations,
not arbitrary isomorphisms of rank-one modules. -/
structure RevisedDeterminantTransport {a b : RevisedThickenedTrajectory J k}
    (L : RevisedLinearizationBundle a Z) (L' : RevisedLinearizationBundle b Z) where
  W : Type
  Y : Type
  [gW : NormedAddCommGroup W]
  [sW : NormedSpace ℝ W]
  [gY : NormedAddCommGroup Y]
  [sY : NormedSpace ℝ Y]
  [cW : CompleteSpace W]
  [cY : CompleteSpace Y]
  entry : L.carrier ≃L[ℝ] W
  exit : L.target ≃L[ℝ] Y
  entry' : L'.carrier ≃L[ℝ] W
  exit' : L'.target ≃L[ℝ] Y
  conj : EL.Conjugation L.data.linearized entry exit
  conj' : EL.Conjugation L'.data.linearized entry' exit'
  path : Path (⟨EL.conjugated L.data.linearized entry exit, conj.fredholm⟩ : EL.FamilyDet.Locus W Y)
    ⟨EL.conjugated L'.data.linearized entry' exit', conj'.fredholm⟩

attribute [instance] RevisedDeterminantTransport.gW RevisedDeterminantTransport.sW
  RevisedDeterminantTransport.gY RevisedDeterminantTransport.sY
  RevisedDeterminantTransport.cW RevisedDeterminantTransport.cY

def RevisedDeterminantTransport.orientation {a b : RevisedThickenedTrajectory J k}
    {L : RevisedLinearizationBundle a Z} {L' : RevisedLinearizationBundle b Z}
    (T : RevisedDeterminantTransport L L') (h : EL.FamilyDet.PathLifting)
    (hL : EL.fredholmCondition L.data.linearized) (hL' : EL.fredholmCondition L'.data.linearized) :
    L.detLine ≃ₗ[ℤ] L'.detLine :=
  (T.conj.orientation L.data.linearized T.entry T.exit hL).trans
    ((EL.FamilyDet.pathTransport h T.path).trans
      (T.conj'.orientation L'.data.linearized T.entry' T.exit' hL').symm)

/-- The local orientation identification at every formally regular
trajectory. The parameter rank plus the actual sliced index equals the
geometric dimension; E_I is subtracted in the virtual line. -/
structure RevisedOrientationTrivialization (P : RevisedRegularPackage J Z)
    (st : AN.FloerStratum n σ.Orbit) (gp gq : ℤ) where
  paramRank : AnyRevisedThickened J → ℕ
  fredholm : ∀ a, (P.lin st a).IsRegular → EL.fredholmCondition (P.lin st a).data.linearized
  index_eq : ∀ a, (P.lin st a).IsRegular →
    (paramRank a : ℤ) + EL.operatorIndex (P.lin st a).data.linearized =
      flowDimension gp gq n (revisedStratumCodim st) + (Module.finrank ℝ Z : ℤ)
  generator : ∀ a, (P.lin st a).IsRegular → ℤ ≃ₗ[ℤ] RevisedVirtualLine (P.lin st a) (paramRank a)

/-- A comparison on the actual virtual lines must agree, on pure
tensors, with the geometric maps on the parameter orientation,
the Fredholm orientation, and the right dual of the obstruction
orientation. In particular it cannot independently flip the
orientation of the virtual line. -/
def VirtualTransportMatches {γm' : σ.Orbit 0} {γp' : σ.Orbit (Fin.last n)}
    {K : Finset (FloerThickeningIndex U σ γm' γp')}
    {a : RevisedThickenedTrajectory J k} {b : RevisedThickenedTrajectory K k}
    {L : RevisedLinearizationBundle a Z} {L' : RevisedLinearizationBundle b Z'}
    {m m' : ℕ}
    (τ : RevisedVirtualLine L m ≃ₗ[ℤ] RevisedVirtualLine L' m')
    (p : (AN.vectorOrientation (EuclideanSpace ℝ (Fin m))).carrier ≃ₗ[ℤ]
      (AN.vectorOrientation (EuclideanSpace ℝ (Fin m'))).carrier)
    (D : L.detLine ≃ₗ[ℤ] L'.detLine)
    (e : (AN.vectorOrientation Z).carrier ≃ₗ[ℤ] (AN.vectorOrientation Z').carrier) : Prop :=
  ∀ (u : (AN.vectorOrientation (EuclideanSpace ℝ (Fin m))).carrier) (v : L.detLine)
    (w : EL.orientationRightDual (AN.vectorOrientation Z).carrier), τ ((u ⊗ₜ[ℤ] v) ⊗ₜ[ℤ] w) =
    ((p u ⊗ₜ[ℤ] D v) ⊗ₜ[ℤ] (w.comp e.symm.toLinearMap))

/-- A determinant path used for continuity must arise from a path in
the actual regular B moduli, with its operator at every point a
conjugate of the actual linearization at a representative. An arbitrary
loop in the space of Fredholm operators does NOT supply a geometric
transport, and could have nontrivial orientation monodromy. -/
def RevisedPathRealization (P : RevisedRegularPackage J Z)
    (st : AN.FloerStratum n σ.Orbit) {a b : RevisedThickenedTrajectory J k}
    (T : RevisedDeterminantTransport (P.lin st ⟨k,a⟩) (P.lin st ⟨k,b⟩)) : Prop := by
  letI := revisedThickenedModuliTopology P.md
  exact ∃ (ha : a.IsStable) (hb : b.IsStable)
    (q : @Path (RevisedThickenedModuli J) (revisedThickenedModuliTopology P.md)
      (Quot.mk _ (⟨⟨k,a⟩,ha⟩ : StableRevisedThickened J))
      (Quot.mk _ (⟨⟨k,b⟩,hb⟩ : StableRevisedThickened J)))
    (rep : ↥(Set.Icc (0 : ℝ) 1) → StableRevisedThickened J)
    (entry : ∀ t, (P.lin st (rep t).1).carrier ≃L[ℝ] T.W)
    (exit : ∀ t, (P.lin st (rep t).1).target ≃L[ℝ] T.Y),
    (∀ t, Quot.mk _ (rep t) = q t ∧
      Nonempty (AN.FloerStratumFit st (rep t).1.2.traj.line (rep t).1.2.traj.building.orbit) ∧
      (P.lin st (rep t).1).IsRegular ∧
      (T.path t).val = EL.conjugated (P.lin st (rep t).1).data.linearized (entry t) (exit t)) ∧
    (rep 0).1 = ⟨k,a⟩ ∧ (rep 1).1 = ⟨k,b⟩ ∧
      HEq (entry 0) T.entry ∧ HEq (exit 0) T.exit ∧
      HEq (entry 1) T.entry' ∧ HEq (exit 1) T.exit'

/-- In local parameter and obstruction coordinates the section is
carried by actual geometric determinant transport. -/
def RevisedLocalOrientationCompatibility (P : RevisedRegularPackage J Z)
    (st : AN.FloerStratum n σ.Orbit) (gp gq : ℤ)
    (O : RevisedOrientationTrivialization P st gp gq) : Prop :=
  ∃ h : EL.FamilyDet.PathLifting,
    ∀ {k : ℕ} (a b : RevisedThickenedTrajectory J k)
      (ha : (P.lin st ⟨k,a⟩).IsRegular) (hb : (P.lin st ⟨k,b⟩).IsRegular)
      (T : RevisedDeterminantTransport (P.lin st ⟨k,a⟩) (P.lin st ⟨k,b⟩))
      (he : O.paramRank ⟨k,a⟩ = O.paramRank ⟨k,b⟩),
      RevisedPathRealization P st T →
      ∀ τ : RevisedVirtualLine (P.lin st ⟨k,a⟩) (O.paramRank ⟨k,a⟩) ≃ₗ[ℤ]
        RevisedVirtualLine (P.lin st ⟨k,b⟩) (O.paramRank ⟨k,b⟩),
        VirtualTransportMatches τ
          (by rw [he])
          (T.orientation h (O.fredholm _ ha) (O.fredholm _ hb))
          (LinearEquiv.refl ℤ _) →
        τ (O.generator _ ha 1) = O.generator _ hb 1

/-- The determinant isomorphism associated to a genuine conjugated
linearization; the type equality identifies its actual target operator. -/
def revisedConjugationTransport {γm' : σ.Orbit 0} {γp' : σ.Orbit (Fin.last n)}
    {K : Finset (FloerThickeningIndex U σ γm' γp')}
    {a : RevisedThickenedTrajectory J k}
    {b : RevisedThickenedTrajectory K k}
    (L : RevisedLinearizationBundle a Z) (L' : RevisedLinearizationBundle b Z')
    (e : L.carrier ≃L[ℝ] L'.carrier) (f : L.target ≃L[ℝ] L'.target)
    (c : EL.Conjugation L.data.linearized e f)
    (h : EL.fredholmCondition L.data.linearized)
    (he : EL.conjugated L.data.linearized e f = L'.data.linearized) :
    L.detLine ≃ₗ[ℤ] L'.detLine :=
  (c.orientation L.data.linearized e f h).trans
    (by change EL.fredholmOrientation (EL.conjugated L.data.linearized e f) ≃ₗ[ℤ]
          EL.fredholmOrientation L'.data.linearized; rw [he])

def revisedTopFormsCongr (ρ : Z ≃ₗ[ℝ] Z) : EL.topRealForms Z ≃ₗ[ℝ] EL.topRealForms Z where
  toFun a := a.compLinearMap ρ.symm.toLinearMap
  invFun a := a.compLinearMap ρ.toLinearMap
  left_inv a := by ext v; simp
  right_inv a := by ext v; simp
  map_add' a b := by ext v; rfl
  map_smul' c a := by ext v; rfl

/-- Invariance under the actual relabeling of marked points. The
obstruction orientation map is induced by the specified representation,
and the linearization comparison is actual conjugation. At each
regular twisted pair the virtual generators agree under the resulting
transport; existence of those transports is part of the conclusion. -/
def RevisedRelabelOrientationStatement (P : RevisedRegularPackage J Z)
    (st : AN.FloerStratum n σ.Orbit) (gp gq : ℤ)
    (O : RevisedOrientationTrivialization P st gp gq) : Prop :=
  ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ}
    (a b : RevisedThickenedTrajectory J k),
    Nonempty (RevisedThickenedTrajectory.Twisted g a b) →
    ∀ (ha : (P.lin st ⟨k,a⟩).IsRegular),
      ∃ (hb : (P.lin st ⟨k,b⟩).IsRegular)
        (e : (P.lin st ⟨k,a⟩).carrier ≃L[ℝ] (P.lin st ⟨k,b⟩).carrier)
        (f : (P.lin st ⟨k,a⟩).target ≃L[ℝ] (P.lin st ⟨k,b⟩).target)
        (c : EL.Conjugation (P.lin st ⟨k,a⟩).data.linearized e f)
        (he : EL.conjugated (P.lin st ⟨k,a⟩).data.linearized e f = (P.lin st ⟨k,b⟩).data.linearized)
        (ρ : Z ≃ₗ[ℝ] Z)
        (hp : O.paramRank ⟨k,a⟩ = O.paramRank ⟨k,b⟩)
        (τ : RevisedVirtualLine (P.lin st ⟨k,a⟩) (O.paramRank ⟨k,a⟩) ≃ₗ[ℤ]
          RevisedVirtualLine (P.lin st ⟨k,b⟩) (O.paramRank ⟨k,b⟩)),
        (∀ z α, P.coeffEquiv (ρ z) α = α.1.datum.obstruction.action (g α) (P.coeffEquiv z α)) ∧
        (∀ v, (P.lin st ⟨k,b⟩).data.coeff (e v) = ρ ((P.lin st ⟨k,a⟩).data.coeff v)) ∧
        VirtualTransportMatches τ (by rw [hp])
          (revisedConjugationTransport _ _ e f c (O.fredholm _ ha) he)
          (EL.orientationTransport (revisedTopFormsCongr ρ)) ∧
        τ (O.generator _ ha 1) = O.generator _ hb 1

/-- Existence of the analytic orientation system and its local/relabel
compatibility, as a conclusion rather than a free orientation flag. -/
def RevisedOrientationStatement (P : RevisedRegularPackage J Z) (gp gq : ℤ) : Prop :=
  ∃ O : ∀ st, RevisedOrientationTrivialization P st gp gq,
    ∀ st, RevisedAdmissibleFor J st → RevisedLocalOrientationCompatibility P st gp gq (O st) ∧
      RevisedRelabelOrientationStatement P st gp gq (O st) ∧
      ∀ (b : StableRevisedThickened J) (hx : Quot.mk _ b ∈ revisedStratumSet J st),
        (P.lin st b.1).IsRegular → RevisedANGluingStatement P st b hx (P.lin st b.1) ((O st).paramRank b.1)


/-- The open loci, complementary projections, and analytic orientation
systems are required simultaneously for the actual B family.
Existence of the linearization realizations and of their gluing
charts is part of the mathematical conclusion. The small autonomous
hypothesis is imposed by the caller in Section 10.5--10.6. -/
def MorseRevisedRegularitySpecification (gp gq : ℤ) : Prop :=
  ∃ P : ∀ J : Finset (FloerThickeningIndex U σ γm γp), RevisedPackageBundle J,
    (∀ J, RevisedMetricFaithful J (P J).data.md) ∧
    RevisedRegularityStatement P gp gq ∧
    ∀ J, RevisedAnalyticRealization (P J).data ∧ RevisedOrientationStatement (P J).data gp gq

end Revised
end ImplicitAtlas.Full.HF
end
