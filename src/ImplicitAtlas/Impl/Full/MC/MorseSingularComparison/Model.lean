import ImplicitAtlas.Specs.Full.MC.SignedMorseDifferential
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Specs.Full.HF.FreeRankBound
import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Convolution
import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Graded
import VirtualFundamentalClass.Specs.SingularHomology

noncomputable section
open CategoryTheory TopCat AlgebraicTopology
open scoped Classical TensorProduct
namespace ImplicitAtlas.Full.MC

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

/-- Ordinary integral singular homology, including unreduced degree zero. -/
def integralSingularH (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  HA.singularFunctor ℤ ⋙ HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) k

def cappedIndex {P H : Type} (ind : P → ℤ) (period : H → ℤ) (pg : P × H) : ℤ :=
  ind pg.1 + period pg.2

namespace Comparison

variable {P : Type} [Fintype P] {ind : P → ℤ} (D : RigidTrajectoryData P ind)

/-- The integral boundary is the transposed matrix in MC03.
The intermediate sum runs over one critical index only. -/
theorem down_square (hc : CancellationStatement D) (i : ℤ) :
    (descendingDifferential D (reverseCount D) i).comp
      (descendingDifferential D (reverseCount D) (i+1)) = 0 := by
  apply Finsupp.lhom_ext'
  intro q
  apply LinearMap.ext_ring
  change descendingDifferential D (reverseCount D) i
    (descendingDifferential D (reverseCount D) (i+1) (Finsupp.single q 1)) = 0
  ext r
  let a := descendingEntry ind (reverseCount D)
  have step : descendingDifferential D (reverseCount D) (i+1) (Finsupp.single q 1) =
      ∑ p : {p : P // ind p = i+1}, a q p • Finsupp.single p (1 : ℤ) := by
    rw [descendingDifferential, Finsupp.linearCombination_single, one_smul]
  change (Finsupp.lapply (R := ℤ) r) (descendingDifferential D (reverseCount D) i
    (descendingDifferential D (reverseCount D) (i+1) (Finsupp.single q 1))) = 0
  rw [step, map_sum, map_sum]
  simp only [map_smul, Finsupp.lapply_apply, descendingDifferential_single, smul_eq_mul]
  let b := fun p : P => a q p * a p r
  change ∑ p : {p : P // ind p = i+1}, b p = 0
  have hz : ∑ p : {p : P // ¬ind p = i+1}, b p = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have h : ind p.val - ind r.val ≠ 1 := by
      have hp := p.property
      have hr := r.property
      omega
    simp [b, a, descendingEntry, h]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun p => ind p = i+1) b
  rw [hz, add_zero] at hs
  exact hs.trans (reverseCount_square D hc q r)

def down (hc : CancellationStatement D) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun n : ℕ => ModuleCat.of ℤ (morseGroup D n))
    (fun n => ModuleCat.ofHom (descendingDifferential D (reverseCount D) n))
    (fun n => ModuleCat.hom_ext (down_square D hc n))

/-- Extend the degree +1 signed matrix to any coefficient ring. A coefficient
is an integer multiple of the input, so no commutativity of the ring is used. -/
def up (R : Type) [Ring R] : (P → R) →ₗ[R] (P → R) where
  toFun x q := ∑ p, morseEntry ind (morseCoefficient D) p q • x p
  map_add' x y := by funext q; simp [smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext q
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

theorem up_square (R : Type) [Ring R] (hc : CancellationStatement D) (x : P → R) :
    up D R (up D R x) = 0 := by
  funext r
  let a := morseEntry ind (morseCoefficient D)
  change ∑ q, a q r • (∑ p, a p q • x p) = 0
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  simp_rw [mul_comm (a _ r)]
  rw [← Finset.sum_smul]
  exact (congrArg (fun z : ℤ => z • x p) (morseSquare_eq_zero D hc p r)).trans (zero_smul ℤ _)

variable {H : Type} [Group H] (Γ : FA.GradedActionGroup H)
abbrev Coeff := FA.NovikovRing ℚ Γ

def Homogeneous (ind : P → ℤ) (n : ℤ) (x : P → Coeff Γ) : Prop :=
  ∀ p g, cappedIndex ind Γ.gr (p,g) ≠ n → (x p).val g = 0

theorem up_degree (n : ℤ) (x : P → Coeff Γ) (hx : Homogeneous Γ ind n x) :
    Homogeneous Γ ind (n+1) (up D (Coeff Γ) x) := by
  intro q g h
  let ev : Coeff Γ →ₗ[ℚ] ℚ :=
    (LinearMap.proj g).comp (FA.novikovSubmodule ℚ Γ.gr Γ.a).subtype
  change ev (∑ p, morseEntry ind (morseCoefficient D) p q • x p) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [map_zsmul]
  by_cases hp : ind q - ind p = 1
  · have hpg : cappedIndex ind Γ.gr (p,g) ≠ n := by
      simp only [cappedIndex] at *
      omega
    rw [show ev (x p) = 0 from hx p g hpg, smul_zero]
  · simp [morseEntry, hp]


/-- On generators the extension is exactly the old MC03 differential. -/
theorem up_single (R : Type) [Ring R] (p q : P) (r : R) :
    up D R (Pi.single p r) q = morseEntry ind (morseCoefficient D) p q • r := by
  change ∑ t, morseEntry ind (morseCoefficient D) t q • (Pi.single p r : P → R) t = _
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · rw [Pi.single_eq_same]
  · intro b _ h
    rw [Pi.single_eq_of_ne h, smul_zero]

/- The integral chain comparison is a quasi-isomorphism, with an actual
map on integer chains in the direction of the singular complex. -/
variable (X : Type) [TopologicalSpace X]
abbrev chains (R : Type) [CommRing R] := (HA.singularFunctor R).obj (TopCat.of X)
abbrev HZ (k : ℕ) := (integralSingularH k).obj (TopCat.of X)

theorem hq_model (k : ℕ) : VFC.HQ k X = (chains X ℚ).homology k := rfl

abbrev ComparisonMap (hc : CancellationStatement D) := down D hc ⟶ chains X ℤ

def induced {hc : CancellationStatement D} (φ : ComparisonMap D X hc) (k : ℕ) :
    ↥((down D hc).homology k) →ₗ[ℤ] ↥(HZ X k) :=
  let f : ↥((down D hc).homology k) →+ ↥(HZ X k) :=
    { toFun := fun z => (HomologicalComplex.homologyMap φ k).hom z
      map_zero' := map_zero _
      map_add' := fun _ _ => map_add _ _ _ }
  f.toIntLinearMap

def Integral (hc : CancellationStatement D) : Prop :=
  ∃ φ : ComparisonMap D X hc, ∀ k, Function.Bijective (induced D X φ k)

/-- Rational cocycles, supported only at the specified index. -/
def qCycles (k : ℕ) : Submodule ℚ (P → ℚ) where
  carrier := {v | up D ℚ v = 0 ∧ ∀ p, ind p ≠ k → v p = 0}
  zero_mem' := ⟨map_zero _, fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero],
      fun p hp => by rw [Pi.add_apply, hx.2 p hp, hy.2 p hp, add_zero]⟩
  smul_mem' := by
    intro a x hx
    exact ⟨by rw [map_smul, hx.1, smul_zero],
      fun p hp => by rw [Pi.smul_apply, hx.2 p hp, smul_zero]⟩

def qBoundaries (k : ℕ) := (LinearMap.range (up D ℚ)).comap (qCycles D k).subtype
abbrev QH (k : ℕ) := (qCycles D k) ⧸ qBoundaries D k

/-- Evaluation in the critical basis before descent to homology. -/
def evalAt (k : ℕ) (v : P → ℚ) : morseGroup D k →ₗ[ℤ] ℚ :=
  Finsupp.linearCombination ℤ (fun p : {p : P // ind p = k} => v p)

omit [Fintype P] in
theorem evalAt_generator (k : ℕ) (v : P → ℚ) (p : {p : P // ind p = k}) :
    evalAt D k v (Finsupp.single p 1) = v p := by
  rw [evalAt, Finsupp.linearCombination_single, one_smul]

/-- Transposition with the evaluation formula on *every* integral cycle.
The identification here lands in the rational dual. -/
def Duality (hc : CancellationStatement D) : Prop :=
  ∀ k : ℕ, ∃ e : QH D k ≃ₗ[ℚ] Module.Dual ℚ (ℚ ⊗[ℤ] ↥((down D hc).homology k)),
    ∀ (v : qCycles D k) (z : (down D hc).cycles k),
      e ((qBoundaries D k).mkQ v)
        ((1 : ℚ) ⊗ₜ[ℤ] ((down D hc).homologyπ k).hom z) =
          evalAt D k v.val (((down D hc).iCycles k).hom z)

/-- Rationalizing *ordinary* singular chains. Naturality is only for this
coefficient change, not for a choice of Morse or Floer isomorphism. -/
def Rationalization : Prop :=
  ∀ k : ℕ, ∃ e : ∀ Y : Type, ∀ [ _t : TopologicalSpace Y],
    (ℚ ⊗[ℤ] ↥(HZ Y k)) ≃ₗ[ℚ] ↥(VFC.HQ k Y),
    ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y,Z)) (z : HZ Y k),
      e Z ((1 : ℚ) ⊗ₜ[ℤ] ((integralSingularH k).map (X := TopCat.of Y) (Y := TopCat.of Z) f).hom z)
        = VFC.push k f (e Y ((1 : ℚ) ⊗ₜ[ℤ] z))

def BettiConditions (N : ℕ) : Prop :=
  (∀ k, FiniteDimensional ℚ ↥(VFC.HQ k X)) ∧
    ∀ k, N < k → Subsingleton ↥(VFC.HQ k X)

def bettiSum (N : ℕ) : ℕ := ∑ k : Fin (N + 1), Module.finrank ℚ ↥(VFC.HQ k.val X)

def RationalComparison : Prop :=
  ∀ k, Nonempty (QH D k ≃ₗ[ℚ] Module.Dual ℚ ↥(VFC.HQ k X))

/-- Discard the dual noncanonically, after working over a field. -/
def chooseHomology (k : ℕ) [FiniteDimensional ℚ ↥(VFC.HQ k X)]
    (e : QH D k ≃ₗ[ℚ] Module.Dual ℚ ↥(VFC.HQ k X)) :
    QH D k ≃ₗ[ℚ] ↥(VFC.HQ k X) :=
  e.trans (Module.finBasis ℚ ↥(VFC.HQ k X)).toDualEquiv.symm

theorem betti_of_comparison (N : ℕ) (hb : BettiConditions X N)
    (hc : RationalComparison D X) :
    (∑ k : Fin (N+1), Module.finrank ℚ (QH D k.val)) = bettiSum X N := by
  apply Finset.sum_congr rfl
  intro k _
  letI := hb.1 k.val
  exact (chooseHomology D X k.val (hc k.val).some).finrank_eq

/-- Subquotient for the total graded module, not a sequence of Λ-linear
complexes in fixed total degree. -/
def boundaries := (LinearMap.range (up D (Coeff Γ))).comap (LinearMap.ker (up D (Coeff Γ))).subtype
abbrev HNov := (LinearMap.ker (up D (Coeff Γ))) ⧸ boundaries D Γ

def ClassDegree (n : ℤ) (z : HNov D Γ) : Prop :=
  ∃ v : LinearMap.ker (up D (Coeff Γ)), Homogeneous Γ ind n v.val ∧ (boundaries D Γ).mkQ v = z

/-- In degree n the k-th summand uses the (n-k)-th piece of the actual
FA completion; span over ℤ keeps the specified degree intact. -/
def TensorDegree (A : Type) [AddCommGroup A] (m : ℤ) :
    Submodule ℤ (Coeff Γ ⊗[ℤ] A) :=
  Submodule.span ℤ {z | ∃ (c : Coeff Γ) (a : A), c ∈ FA.novikovPieceSub ℚ Γ.gr Γ.a m ∧
    z = c ⊗ₜ[ℤ] a}

abbrev Extended (N : ℕ) := (k : Fin (N+1)) → Coeff Γ ⊗[ℤ] ↥(HZ X k.val)
abbrev ExtendedQ (N : ℕ) := (k : Fin (N+1)) → Coeff Γ ⊗[ℤ] (QH D k.val)

/-- The base change for finite critical sets, then the (noncanonical)
graded module comparison of Theorem 10.7.1. -/
def BaseChange (N : ℕ) : Prop :=
  (∃ e : HNov D Γ ≃ₗ[Coeff Γ] ExtendedQ D Γ N,
    ∀ n z, ClassDegree D Γ n z ↔
      ∀ k, e z k ∈ TensorDegree Γ (QH D k.val) (n - (k.val : ℤ))) ∧
  (∃ e : HNov D Γ ≃ₗ[Coeff Γ] Extended Γ X N,
    ∀ n z, ClassDegree D Γ n z ↔
      ∀ k, e z k ∈ TensorDegree Γ ↥(HZ X k.val) (n - (k.val : ℤ)))

/-- (10.7.5) as actual freeness of the indicated rank. -/
def RankFormula (N : ℕ) : Prop :=
  Nonempty (HNov D Γ ≃ₗ[Coeff Γ] (Fin (bettiSum X N) → Coeff Γ))

/-- Compose the homology comparison, flat rationalization and evaluation.
Dualization reverses the direction of the change of basis. -/
theorem rational_of_integral (hc : CancellationStatement D)
    (hm : Integral D X hc) (hr : Rationalization) (hd : Duality D hc) :
    RationalComparison D X := by
  intro k
  obtain ⟨φ,hφ⟩ := hm
  obtain ⟨e,_⟩ := hr k
  obtain ⟨a,_⟩ := hd k
  let b := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
    (LinearEquiv.ofBijective (induced D X φ k) (hφ k))
  exact ⟨a.trans (b.trans (e X)).dualMap.symm⟩

/-- Capping labels are in the spherical homology group, before evaluation
of the two periods. The grade is twice the Chern number. -/
def sphereGrading {A : Type} [AddCommGroup A] (c : A →+ ℤ) (a : A →+ ℝ) :
    FA.GradedActionGroup (Multiplicative A) where
  gr g := 2 * c g.toAdd
  a g := a g.toAdd
  gr_mul g h := by
    change 2 * c (g.toAdd + h.toAdd) = _
    rw [map_add, mul_add]
  a_mul g h := map_add a _ _

theorem sphereGrading_spec {A : Type} [AddCommGroup A] (c : A →+ ℤ) (a : A →+ ℝ)
    (g : Multiplicative A) :
    ((sphereGrading c a).gr g, (sphereGrading c a).a g) =
      HF.spherePeriod c a g.toAdd := rfl

end Comparison
end ImplicitAtlas.Full.MC
end
