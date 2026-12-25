import ImplicitAtlas.Specs.Full.XP.PerturbationBridge
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.SA.SectionComparisonCore
import VirtualFundamentalClass.Impl.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Homology
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic


open Bundle CategoryTheory
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
noncomputable section

namespace RefutePert

/-! ## Point model -/

abbrev Pt := VFC.Rn 0
abbrev TrivE : Pt → Type := Bundle.Trivial Pt (VFC.Rn 0)

/-- A fixed orientation of the zero-dimensional model space. -/
def o0 : Orientation ℝ (VFC.Rn 0) (Fin 0) :=
  (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation

/-- Orientations of the tangent spaces and the rank-zero trivial bundle over the point. -/
def oB : ∀ x : Pt, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn 0) x) (Fin 0) := fun _ => o0
def oE : ∀ x : Pt, Orientation ℝ (TrivE x) (Fin 0) := fun _ => o0

/-- Any function from a subsingleton space is locally constant. -/
theorem isLocallyConstant_of_subsingleton {X Y : Type} [TopologicalSpace X] [Subsingleton X]
    (f : X → Y) : IsLocallyConstant f := by
  intro s
  by_cases h : Nonempty X
  · obtain ⟨x0⟩ := h
    have hf : f = Function.const X (f x0) := by
      funext x; exact congrArg f (Subsingleton.elim x x0)
    rw [hf]; exact IsLocallyConstant.const _ s
  · haveI : IsEmpty X := not_nonempty_iff.mp h
    have : f ⁻¹' s = ∅ := by ext x; exact isEmptyElim x
    rw [this]; exact isOpen_empty

theorem coherent_tangent_zero :
    VFC.coherent (B := Pt) 0 oB := by
  intro b
  exact isLocallyConstant_of_subsingleton _

theorem orientedPair_pt : VFC.orientedPair oB oE := by
  refine ⟨coherent_tangent_zero, ?_⟩
  exact VFC.coherent_trivial (B := Pt) 0 o0

/-- The zero section of the rank-zero bundle over the point. -/
def s0 : VFC.Sec 0 0 TrivE := VFC.linSec 0 0 0

theorem zeros_s0 : VFC.zeros s0 = Set.univ := by
  unfold s0
  rw [VFC.zeros_linSec]
  ext x
  simp

theorem regular_s0 : VFC.regular s0 := by
  unfold s0
  rw [VFC.regular_linSec_iff]
  intro y
  exact ⟨0, Subsingleton.elim _ _⟩

/-- The point model as a subsingleton family. -/
theorem subsingleton_pt : Subsingleton Pt := inferInstance

end RefutePert


open Bundle CategoryTheory
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
noncomputable section

namespace RefutePert

open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.XP

/-! ### Scaling a model comparison by 2 -/

def twoMap (M : ModuleCat.{0} ℚ) : M ⟶ M :=
  ModuleCat.ofHom ((2 : ℚ) • LinearMap.id)

def halfMap (M : ModuleCat.{0} ℚ) : M ⟶ M :=
  ModuleCat.ofHom (((1/2 : ℚ)) • LinearMap.id)

theorem twoMap_halfMap (M : ModuleCat.{0} ℚ) : twoMap M ≫ halfMap M = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [twoMap, halfMap, ModuleCat.comp_apply, smul_smul]

theorem halfMap_twoMap (M : ModuleCat.{0} ℚ) : halfMap M ≫ twoMap M = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [twoMap, halfMap, ModuleCat.comp_apply, smul_smul]

theorem twoMap_isIso (M : ModuleCat.{0} ℚ) : IsIso (twoMap M) :=
  IsIso.mk ⟨halfMap M, twoMap_halfMap M, halfMap_twoMap M⟩

theorem twoMap_natural {M N : ModuleCat.{0} ℚ} (f : M ⟶ N) :
    twoMap M ≫ f = f ≫ twoMap N := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp [twoMap, ModuleCat.comp_apply]

theorem twoMap_apply {M : ModuleCat.{0} ℚ} (x : M) :
    twoMap M x = (2 : ℚ) • x := by
  simp [twoMap]

theorem castSteenrodH_smul {S : Type} [TopologicalSpace S] {k l : ℤ}
    (h : k = l) (c : ℚ) (z : SteenrodH ℚ S k) :
    castSteenrodH (S := S) h (c • z) = c • castSteenrodH (S := S) h z := by
  subst h
  rfl

section LiftScale

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] [Fintype ι] (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
  (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n)
  (A : SectionDataAtlas s ι) [CompactSpace ↥(VFC.zeros s)] [CompactSpace ↥A.toGA.boundary]
  (h : GA.UnitsAt A.toGA.lab ℚ) (O : GA.OrientationSystem ↥(VFC.zeros s) ℚ)
  (I : VirtualInput A.toGA ℚ h O) (W : VirtualResolution I)

/-- Multiplication of a `SectionModelComparison` by 2 in the comparison maps. -/
def scaleComparison (C : SectionModelComparison s A h O I W) :
    SectionModelComparison s A h O I W where
  κ k := C.κ k ≫ twoMap (SteenrodH ℚ ↥(VFC.zeros s) k)
  κrel k := C.κrel k ≫ twoMap (relativeSteenrodChainsH ℚ A.toGA.boundary k)
  iso k := by
    haveI : IsIso (C.κ k) := C.iso k
    haveI : IsIso (twoMap (SteenrodH ℚ ↥(VFC.zeros s) k)) := twoMap_isIso _
    infer_instance
  toRelative k := by
    simp only [Category.assoc]
    rw [twoMap_natural]
    rw [← Category.assoc]
    rw [C.toRelative k]
    rw [Category.assoc]

theorem scaleComparison_kappa (C : SectionModelComparison s A h O I W) (k : ℤ)
    (x : ↥((localSteenrod ℚ W.S.B).homology (-k))) :
    (scaleComparison s A h O I W C).κ k x =
      (2 : ℚ) • (C.κ k x) := by
  simp [scaleComparison, twoMap_apply, ModuleCat.comp_apply]

/-- If a class is a section lift, then so is twice it: scale both comparison maps by 2. -/
theorem isSectionLift_two_smul
    (z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ))
    (hz : isSectionLift oB oE s d hd z) :
    isSectionLift oB oE s d hd ((2 : ℚ) • z) := by
  rcases hz with ⟨m, A, hreg, hlift⟩
  refine ⟨m, A, hreg, ?_⟩
  rcases hlift with ⟨l, O, θ, e, hstalk, hframe, hcompat, hker,
    h, I, hI, W, C, zrel, zloc, hvirt, hrel, hcast⟩
  letI : CompactSpace ↥(VFC.zeros s) := compactSpace_zeros s
  letI : CompactSpace ↥A.toGA.boundary := compactSpace_sectionBoundary m s A
  refine ⟨l, O, θ, e, hstalk, hframe, hcompat, hker,
    h, I, hI, W, scaleComparison s A h O I W C, zrel, zloc, hvirt, hrel, ?_⟩
  rw [scaleComparison_kappa]
  rw [hcast]
  exact (castSteenrodH_smul (S := ↥(VFC.zeros s)) _ (2 : ℚ) z).symm

end LiftScale

end RefutePert


open Bundle CategoryTheory
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
noncomputable section

namespace RefutePert

open ImplicitAtlas.Full.SA

theorem finitePolyhedron_of_subsingleton (X : Type) [TopologicalSpace X]
    [Subsingleton X] [Nonempty X] : FinitePolyhedron X := by
  classical
  refine ⟨1, Set.univ, ?_, ?_⟩
  · intro A _ D _
    trivial
  · let Y := {w : Fin 1 → ℝ // (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      {i | w i ≠ 0} ∈ (Set.univ : Set (Set (Fin 1)))}
    have hYne : Nonempty Y := by
      refine ⟨⟨fun _ => 1, ?_, ?_, trivial⟩⟩
      · intro i
        norm_num
      · simp
    haveI : Subsingleton Y := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      funext i
      rw [show i = (0 : Fin 1) from Subsingleton.elim _ _]
      have ha : a.1 0 = 1 := by simpa using a.2.2.1
      have hb : b.1 0 = 1 := by simpa using b.2.2.1
      rw [ha, hb]
    refine ⟨{
      toFun := fun _ => hYne.some
      invFun := fun _ => Classical.choice ‹Nonempty X›
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun y => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }⟩

end RefutePert

/-! Non-vanishing of the fundamental class of the point -/

open Bundle CategoryTheory
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
noncomputable section

namespace RefutePert

open ImplicitAtlas.Full

lemma d10_eq_zero_of_subsingleton (M : Type) [TopologicalSpace M]
    [Subsingleton M] [Nonempty M] (w : (VFC.CQ M).X 1) :
    (VFC.CQ M).d 1 0 w = 0 := by
  classical
  let σ : C(VFC.DeltaQ 1, M) := ContinuousMap.const _ (Classical.arbitrary M)
  have hσ : ∀ τ : C(VFC.DeltaQ 1, M), τ = σ := fun τ =>
    ContinuousMap.ext fun x => Subsingleton.elim _ _
  let w' : C(VFC.DeltaQ 1, M) →₀ ℚ := w
  have hw' : w' = Finsupp.single σ (w' σ) := by
    ext τ
    rw [hσ τ]
    simp
  have hzero : (VFC.CQ M).d 1 0
      (ImplicitAtlas.Full.DM.Impl.RiemannPeriods.one σ) = 0 := by
    rw [ImplicitAtlas.Full.DM.Impl.RiemannPeriods.d_one]
    have hpt : σ (ImplicitAtlas.Full.DM.Impl.RiemannPeriods.fromI 1) =
        σ (ImplicitAtlas.Full.DM.Impl.RiemannPeriods.fromI 0) := Subsingleton.elim _ _
    rw [hpt, sub_self]
  have hwsm : w' = (w' σ) • (ImplicitAtlas.Full.DM.Impl.RiemannPeriods.one σ :
      C(VFC.DeltaQ 1, M) →₀ ℚ) := by
    rw [hw']
    rw [show (ImplicitAtlas.Full.DM.Impl.RiemannPeriods.one σ :
        C(VFC.DeltaQ 1, M) →₀ ℚ) = Finsupp.single σ (1 : ℚ) from rfl]
    rw [Finsupp.smul_single]
    congr 1
    simp [smul_eq_mul]
  change (ConcreteCategory.hom ((VFC.CQ M).d 1 0)) w' = 0
  rw [hwsm]
  have hmap : (ConcreteCategory.hom ((VFC.CQ M).d 1 0))
        ((w' σ) • (show C(VFC.DeltaQ 1, M) →₀ ℚ from
          ImplicitAtlas.Full.DM.Impl.RiemannPeriods.one σ)) =
      (w' σ) • (ConcreteCategory.hom ((VFC.CQ M).d 1 0))
        (show C(VFC.DeltaQ 1, M) →₀ ℚ from
          ImplicitAtlas.Full.DM.Impl.RiemannPeriods.one σ) := by
    simpa using map_smul (ModuleCat.Hom.hom ((VFC.CQ M).d 1 0)) (w' σ)
      (show C(VFC.DeltaQ 1, M) →₀ ℚ from
        ImplicitAtlas.Full.DM.Impl.RiemannPeriods.one σ)
  rw [hmap, hzero, smul_zero]

theorem point_fundamental_ne_zero (c : VFC.HQ 0 ↥(VFC.zeros s0))
    (hc : VFC.fundamental oB oE s0 c) : c ≠ 0 := by
  intro hc0
  let X := ↥(VFC.zeros s0)
  haveI : Subsingleton X := inferInstance
  haveI : Nonempty X :=
    ⟨⟨0, by change (0 : Pt) ∈ VFC.zeros s0; rw [zeros_s0]; trivial⟩⟩
  unfold VFC.fundamental at hc
  rcases hc with ⟨hgeom, z, hzrep, hzat⟩
  rcases hzrep with ⟨b, hbz, hbpi⟩
  have hpi : (ConcreteCategory.hom ((VFC.CQ X).homologyπ 0)) b = 0 := by
    rw [hbpi, hc0]
  obtain ⟨w, hw⟩ :=
    (ImplicitAtlas.Full.HA.Impl.LocalExcision.homologyπ_eq_zero (VFC.CQ X) 0 b).mp hpi
  have hd0 : (VFC.CQ X).d 1 0 w = 0 := d10_eq_zero_of_subsingleton X w
  have hz0 : z = 0 := by
    rw [← hbz, ← hw]
    exact hd0
  -- a zero chart at a point of the zero set
  obtain ⟨φ, a, hφ⟩ := hgeom.2 (Classical.choice ‹Nonempty X›)
  have hzat' := hzat (Classical.choice ‹Nonempty X›) φ a hφ
  unfold VFC.atPoint at hzat'
  obtain ⟨ε, hε, σ, hσ, b1, u, hzeq⟩ := hzat'
  have hdb1 : (VFC.CQ X).d 1 0 b1 = 0 := d10_eq_zero_of_subsingleton X b1
  haveI : IsEmpty ↥(({(Classical.choice ‹Nonempty X›)} : Set X)ᶜ) := by
    refine ⟨fun y => ?_⟩
    have hy : y.1 = Classical.choice ‹Nonempty X› := Subsingleton.elim _ _
    exact (by simpa [hy] using y.2)
  have hΔ : Nonempty (VFC.DeltaQ 0) := ⟨VFC.BarySubdiv.vertexPt (n := 0) 0⟩
  have hu0 : u = 0 := by
    change (show C(VFC.DeltaQ 0, ↥(({(Classical.choice ‹Nonempty X›)} : Set X)ᶜ)) →₀ ℚ from u) = 0
    ext σ0
    exact isEmptyElim (σ0 hΔ.some)
  have honch : VFC.onChains 0
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(({(Classical.choice ‹Nonempty X›)} : Set X)ᶜ), X)) u = 0 := by
    rw [hu0]
    exact map_zero _
  change z = VFC.simplexChain σ a + (VFC.CQ X).d (0 + 1) 0 b1 + _ at hzeq
  rw [hdb1, honch, add_zero, add_zero] at hzeq
  have hsingle : (VFC.simplexChain σ a : (VFC.CQ X).X 0) = 0 := by
    rw [← hzeq]; exact hz0
  have ha0 : a = 0 := by
    have hf : (show C(VFC.DeltaQ 0, X) →₀ ℚ from (VFC.simplexChain σ a : (VFC.CQ X).X 0)) =
        Finsupp.single σ a := rfl
    have hf0 : Finsupp.single σ a = (0 : C(VFC.DeltaQ 0, X) →₀ ℚ) := by
      rw [← hf]; exact hsingle
    exact Finsupp.single_eq_zero.mp hf0
  -- the chart sign is ±1
  unfold VFC.zeroChart at hφ
  obtain ⟨-, -, -, hker⟩ := hφ
  unfold VFC.kernelSign at hker
  obtain ⟨-, -, -, bB, v, wB, -, -, haeq⟩ := hker
  have hane : a ≠ 0 := by
    rw [haeq]
    unfold VFC.frameSign
    split_ifs <;> norm_num
  exact hane ha0

end RefutePert

/-! Main counterexample -/

open Bundle CategoryTheory
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
noncomputable section

namespace RefutePert

open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.XP

theorem not_comparePerturbations_of
    (hP : PolyhedralComparisonStatement)
    (hfund : ∀ c : VFC.HQ 0 ↥(VFC.zeros s0),
      VFC.fundamental oB oE s0 c → c ≠ 0) :
    ¬ ImplicitAtlas.Full.XP.comparePerturbations := by
  intro hcomp
  have hmain : (∃ z : SteenrodH ℚ ↥(VFC.zeros s0) (0 : ℤ),
      isSectionLift oB oE s0 0 (show 0 + 0 = 0 from rfl) z) ∧
      ∀ z, isSectionLift oB oE s0 0 (show 0 + 0 = 0 from rfl) z →
        SectionAgreement oB oE s0 0 z := by
    unfold comparePerturbations at hcomp
    exact hcomp (B := Pt) (E := TrivE) (n := 0) (r := 0) oB oE orientedPair_pt s0 0
      (show 0 + 0 = 0 from rfl)
  obtain ⟨z, hz⟩ := hmain.1
  have hz2 : isSectionLift oB oE s0 0 (show 0 + 0 = 0 from rfl) ((2 : ℚ) • z) :=
    isSectionLift_two_smul oB oE s0 0 _ z hz
  obtain ⟨v, hv, hreal, huniq⟩ := hmain.2 z hz
  obtain ⟨v', hv', hreal', huniq'⟩ := hmain.2 ((2 : ℚ) • z) hz2
  have hv'v : v' = v := ((huniq v' hreal').1).symm
  rw [hv'v] at hv'
  -- the window and the finite polyhedron are the zero set itself
  let S := VFC.zeros s0
  have hSopen : IsOpen S := by
    change IsOpen (VFC.zeros s0)
    rw [zeros_s0]
    exact isOpen_univ
  have hSS : S ⊆ S := fun _ hx => hx
  let W : VFC.Windows S := ⟨S, hSopen, hSS⟩
  have hSW : S ⊆ W.val := fun _ hx => hx
  haveI : Nonempty ↥S :=
    ⟨⟨0, by change (0 : Pt) ∈ VFC.zeros s0; rw [zeros_s0]; trivial⟩⟩
  have hK : FinitePolyhedron ↥S := finitePolyhedron_of_subsingleton ↥S
  have h1 : VFC.incl hSS = ContinuousMap.id ↥S := by ext x; rfl
  have h2 : VFC.incl hSW = ContinuousMap.id ↑W := by
    ext x; rfl
  have hthrough : ∀ (zz : SteenrodH ℚ ↥S 0),
      throughPolyhedron 0 S zz W S hK hSS hSW = polyhedralImage ↥S hK 0 zz := by
    intro zz
    unfold throughPolyhedron
    have happly : (steenrodPushH ℚ (VFC.incl hSS) ((0 : ℕ) : ℤ)) zz = zz := by
      calc (steenrodPushH ℚ (VFC.incl hSS) ((0 : ℕ) : ℤ)) zz
          = (steenrodPushH ℚ (ContinuousMap.id ↥S) ((0 : ℕ) : ℤ)) zz := by rw [h1]
        _ = zz := by rw [steenrodPushH_id]; rfl
    rw [happly]
    change VFC.push 0 (VFC.incl hSW) (polyhedralImage ↥S hK 0 zz) =
      polyhedralImage ↥S hK 0 zz
    rw [h2]
    rw [VFC.push_id]
  have hvz : v.val W = polyhedralImage ↥S hK 0 z := by
    have h := hv W S hK hSS hSW
    rw [hthrough] at h
    exact h
  have hvz2 : v.val W = polyhedralImage ↥S hK 0 ((2 : ℚ) • z) := by
    have h := hv' W S hK hSS hSW
    rw [hthrough] at h
    exact h
  -- unique normalized comparison on the finite polyhedron
  unfold PolyhedralComparisonStatement at hP
  obtain ⟨-, -, hrest⟩ := hP.1 ↥S hK
  obtain ⟨-, -, ⟨e, he⟩⟩ := hrest 0
  have hez : e z = v.val W := by rw [he z, hvz]
  have hez2 : e ((2 : ℚ) • z) = v.val W := by rw [he ((2 : ℚ) • z), hvz2]
  have hlin : e ((2 : ℚ) • z) = (2 : ℚ) • e z := e.map_smul (2 : ℚ) z
  have hzero : e z = 0 := by
    have h2 : (2 : ℚ) • e z = e z := by rw [← hlin, hez2, ← hez]
    have hsub : ((2 : ℚ) - 1) • (e z) = 0 := by
      rw [sub_smul, h2, one_smul, sub_self]
    have h21 : ((2 : ℚ) - 1) ≠ 0 := by norm_num
    rcases smul_eq_zero.mp hsub with h | h
    · exact absurd h h21
    · exact h
  have hW0 : v.val W = 0 := by
    rw [← hez, hzero]
  -- the realising class of the point is the nonzero fundamental class
  have hrf := VFC.regular_fundamental (B := Pt) (n := 0) (r := 0) (E := TrivE)
    oB oE orientedPair_pt s0 0 (show 0 + 0 = 0 from rfl)
  obtain ⟨-, c, hc, -⟩ := hrf regular_s0
  have hred := VFC.regular_reduction (B := Pt) (n := 0) (r := 0) (E := TrivE)
    oB oE orientedPair_pt s0 0 (show 0 + 0 = 0 from rfl) v hreal regular_s0 c hc
  have hvc : v.val W = c := by
    have hfun := congrArg (fun x : VFC.LocalClass 0 S => x.val W) hred
    change v.val W = (VFC.fromZero 0 S c).val W at hfun
    unfold VFC.fromZero at hfun
    change v.val W = VFC.push 0 (VFC.incl W.property.2) c at hfun
    have hp : W.property.2 = hSS := Subsingleton.elim _ _
    rw [hp] at hfun
    rw [h1] at hfun
    rw [VFC.push_id] at hfun
    exact hfun
  rw [hvc] at hW0
  exact hfund c hc hW0

end RefutePert

/-! Final unconditional-in-the-point-fundamental-part refutation -/

open Bundle CategoryTheory
open scoped Manifold ContDiff
set_option linter.unusedSectionVars false
noncomputable section

namespace RefutePert

open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.XP

/-- Pardon (5.0.1)–(5.0.2) (the project's own `PolyhedralComparisonStatement`) makes
`comparePerturbations` false: every nontrivial scalar multiple of a section lift is again
a section lift, while the normalized polyhedral comparison converts it to the corresponding
multiple of the window shadow. -/
theorem not_comparePerturbations_of_polyhedral
    (hP : PolyhedralComparisonStatement) :
    ¬ ImplicitAtlas.Full.XP.comparePerturbations :=
  not_comparePerturbations_of hP (fun c hc => point_fundamental_ne_zero c hc)

#print axioms RefutePert.not_comparePerturbations_of_polyhedral

end RefutePert