import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict

/-!
Naturality of the change of coefficients under maps of pairs and changes of degree, and the
transport of global sections of an orientation sheaf along fibre isomorphisms over a
homeomorphism.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.GA.UniversalIdent

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

section Coeff

variable {R : Type} [CommRing R]

theorem isCoeffClass_map {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] (S : Set B)
    (T : Set B') (f : C(B, B')) (hf : Set.MapsTo f S T) (n : ℕ)
    (c : (HA.singularPair ℤ S).homology n) (c' : (HA.singularPair R S).homology n)
    (H : GA.IsCoeffClass R S n c c') :
    GA.IsCoeffClass R T n ((HomologicalComplex.homologyMap (HA.pairMap ℤ S T f hf) n).hom c)
      ((HomologicalComplex.homologyMap (HA.pairMap R S T f hf) n).hom c') := by
  obtain ⟨z, z', hz, hz', e⟩ := H
  refine ⟨(HomologicalComplex.cyclesMap (HA.pairMap ℤ S T f hf) n).hom z,
    (HomologicalComplex.cyclesMap (HA.pairMap R S T f hf) n).hom z', ?_, ?_, ?_⟩
  · rw [← hz]
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (HA.pairMap ℤ S T f hf) n) z).symm
  · rw [← hz']
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (HA.pairMap R S T f hf) n) z').symm
  · have e1 : ((HA.singularPair R T).iCycles n).hom
          ((HomologicalComplex.cyclesMap (HA.pairMap R S T f hf) n).hom z') =
        (HA.pairMap R S T f hf).f n (((HA.singularPair R S).iCycles n).hom z') :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (HA.pairMap R S T f hf) n) z'
    have e2 : ((HA.singularPair ℤ T).iCycles n).hom
          ((HomologicalComplex.cyclesMap (HA.pairMap ℤ S T f hf) n).hom z) =
        (HA.pairMap ℤ S T f hf).f n (((HA.singularPair ℤ S).iCycles n).hom z) :=
      ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (HA.pairMap ℤ S T f hf) n) z
    rw [e1, e2, e, GA.Impl.ScalarOrient.rel_push]

theorem isCoeffClass_pointMap {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (u : U)
    (v : V) (n : ℕ) (f : C(U, V)) (hf : Set.MapsTo f {u}ᶜ {v}ᶜ) (c : HA.pointH ℤ u n)
    (c' : HA.pointH R u n) (H : GA.IsCoeffClass R {u}ᶜ n c c') :
    GA.IsCoeffClass R {v}ᶜ n (HA.pointMap ℤ u v n f hf c) (HA.pointMap R u v n f hf c') :=
  isCoeffClass_map _ _ f hf n c c' H

theorem isCoeffClass_castL {U : Type} [TopologicalSpace U] (u : U) {n m : ℕ} (h : n = m)
    (c : HA.pointH ℤ u n) (c' : HA.pointH R u n) (H : GA.IsCoeffClass R {u}ᶜ n c c') :
    GA.IsCoeffClass R {u}ᶜ m (castL u h c) (castL u h c') := by
  subst h
  exact H

end Coeff

/-! ### Fibres of an orientation system -/

section Fibre

variable {X : Type} [TopologicalSpace X] (O : GA.OrientationSystem X ℤ)

def fiberCongr {a b : X} (h : a = b) : O.fiber a ≃ₗ[ℤ] O.fiber b := by
  subst h
  exact LinearEquiv.refl _ _

theorem fiberCongr_heq {a b : X} (h : a = b) (v : O.fiber a) : HEq (fiberCongr O h v) v := by
  subst h
  rfl

theorem fiberCongr_section (ω : ∀ x, O.fiber x) {a b : X} (h : a = b) :
    fiberCongr O h (ω a) = ω b := by
  subst h
  rfl

end Fibre

/-! ### Transport of global sections -/

section Sections

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (O : GA.OrientationSystem X ℤ)
  (O' : GA.OrientationSystem Y ℤ) (R : Type) [CommRing R] (σ : X ≃ₜ Y)
  (θ : ∀ x, O.fiber x ≃ₗ[ℤ] O'.fiber (σ x))

/-- The fibre isomorphism over a point of the target. -/
def fibreAt (y : Y) : O.fiber (σ.symm y) ≃ₗ[ℤ] O'.fiber y :=
  (θ (σ.symm y)).trans (fiberCongr O' (σ.apply_symm_apply y))

def tensorAt (y : Y) :
    TensorProduct ℤ R (O.fiber (σ.symm y)) ≃ₗ[R] TensorProduct ℤ R (O'.fiber y) :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (fibreAt O O' σ θ y)

theorem fibreAt_apply (x : X) (s : ∀ x, TensorProduct ℤ R (O.fiber x)) :
    tensorAt O O' R σ θ (σ x) (s (σ.symm (σ x))) =
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (θ x) (s x) := by
  have key : ∀ (z : X) (hz : z = x) (hy : σ z = σ x),
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
          ((θ z).trans (fiberCongr O' hy)) (s z) =
        TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (θ x) (s x) := by
    intro z hz hy
    subst hz
    rfl
  exact key (σ.symm (σ x)) (σ.symm_apply_apply x) (σ.apply_symm_apply (σ x))

/-- `θ` preserves local sections. -/
def PreservesSections : Prop :=
  ∀ (K : Set X) (ν : ∀ x : ↥K, O.fiber x.val), GA.IsSection O K ν →
    ∀ (K' : Set Y) (μ : ∀ y : ↥K', O'.fiber y.val),
      (∀ y : ↥K', ∃ (x : ↥K) (h : σ x.val = y.val),
        μ y = fiberCongr O' h (θ x.val (ν x))) → GA.IsSection O' K' μ

theorem transport_mem (hθ : PreservesSections O O' σ θ) (s : GA.coeffSections O R) :
    (fun y => tensorAt O O' R σ θ y (s.val (σ.symm y))) ∈ GA.coeffSections O' R := by
  intro y
  obtain ⟨V, hx, k, r, a, ha⟩ := s.property (σ.symm y)
  let V' : Opens Y := ⟨σ.symm ⁻¹' V.1, V.2.preimage σ.symm.continuous⟩
  have hsec : ∀ i : Fin k, ∃ μ : ∀ z : ↥V'.1, O'.fiber z.val,
      GA.IsSection O' V'.1 μ ∧ ∀ (z : ↥V'.1),
        μ z = fibreAt O O' σ θ z.val (HA.openGerm O.openModule V (σ.symm z.val) z.property (a i)) := by
    intro i
    refine ⟨fun z => fibreAt O O' σ θ z.val
      (HA.openGerm O.openModule V (σ.symm z.val) z.property (a i)), ?_, fun _ => rfl⟩
    refine hθ V.1 (fun x => HA.openGerm O.openModule V x.val x.property (a i)) ?_ V'.1 _ ?_
    · intro x
      exact ⟨V, x.property, a i, fun _ _ => rfl⟩
    · intro z
      exact ⟨⟨σ.symm z.val, z.property⟩, σ.apply_symm_apply z.val, rfl⟩
  choose μ hμ hμe using hsec
  have hloc : ∀ i : Fin k, ∃ (W : Opens Y) (_ : y ∈ W) (b : O'.openModule.obj W),
      ∀ (z : ↥V'.1) (hz : z.val ∈ W), μ i z = HA.openGerm O'.openModule W z.val hz b := by
    intro i
    exact hμ i ⟨y, hx⟩
  choose W hyW b hb using hloc
  let T : Opens Y := ⟨V'.1 ∩ ⋂ i, (W i).1,
    V'.2.inter (isOpen_iInter_of_finite fun i => (W i).2)⟩
  have hTW : ∀ i, T ≤ W i := fun i z hz => Set.mem_iInter.1 hz.2 i
  refine ⟨T, ⟨hx, Set.mem_iInter.2 hyW⟩, k, r, fun i => O'.openModule.res (W i) T (hTW i) (b i),
    fun z hz => ?_⟩
  change tensorAt O O' R σ θ z (s.val (σ.symm z)) = _
  rw [ha (σ.symm z) hz.1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : fibreAt O O' σ θ z (HA.openGerm O.openModule V (σ.symm z) hz.1 (a i)) =
      HA.openGerm O'.openModule T z hz (O'.openModule.res (W i) T (hTW i) (b i)) := by
    rw [HA.openGerm_res]
    exact (hμe i ⟨z, hz.1⟩).symm.trans (hb i ⟨z, hz.1⟩ (hTW i hz))
  rw [← e]
  rfl

/-- The transport of global sections with coefficients. -/
def sectionsMap (hθ : PreservesSections O O' σ θ) :
    GA.coeffSections O R →ₗ[R] GA.coeffSections O' R where
  toFun s := ⟨fun y => tensorAt O O' R σ θ y (s.val (σ.symm y)), transport_mem O O' R σ θ hθ s⟩
  map_add' s t := by
    refine Subtype.ext (funext fun y => ?_)
    exact map_add (tensorAt O O' R σ θ y) _ _
  map_smul' c s := by
    refine Subtype.ext (funext fun y => ?_)
    exact map_smul (tensorAt O O' R σ θ y) c _

theorem sectionValue_sectionsMap (hθ : PreservesSections O O' σ θ) (s : GA.coeffSections O R)
    (x : X) :
    GA.sectionValue O' R (σ x) (sectionsMap O O' R σ θ hθ s) =
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (θ x)
        (GA.sectionValue O R x s) :=
  fibreAt_apply O O' R σ θ x s.val

theorem sectionsMap_oneSection (hθ : PreservesSections O O' σ θ) (ω : ∀ x, O.fiber x)
    (hω : GA.IsSection O Set.univ (fun x => ω x.val)) (ω' : ∀ y, O'.fiber y)
    (hω' : GA.IsSection O' Set.univ (fun y => ω' y.val))
    (inv : ∀ x, θ x (ω x) = ω' (σ x)) :
    sectionsMap O O' R σ θ hθ (GA.oneSection O R ω hω) = GA.oneSection O' R ω' hω' := by
  refine Subtype.ext (funext fun y => ?_)
  show tensorAt O O' R σ θ y ((1 : R) ⊗ₜ[ℤ] ω (σ.symm y)) = (1 : R) ⊗ₜ[ℤ] ω' y
  have e : fibreAt O O' σ θ y (ω (σ.symm y)) = ω' y := by
    show fiberCongr O' _ (θ (σ.symm y) (ω (σ.symm y))) = ω' y
    rw [inv]
    exact fiberCongr_section O' ω' _
  unfold tensorAt
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, e]
  rfl

end Sections

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

end
