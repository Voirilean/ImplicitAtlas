import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.PerturbationBridge.LiftNormRegression
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.VA.TwistedPartial.Projection
import VirtualFundamentalClass.Impl.Homology.CongLinear
import VirtualFundamentalClass.Impl.Homology.SimplexNbhd

/-!
# The canonical global frame of the orientation sheaf `o_S`

The orientation pair `(oB, oE)` is coherent, so `x ↦ (ε_E x ↦ ε_B x)` is a locally constant
family of maps of fibre orientations; `IsStalkComparison` realises it locally by sections of
`o_S`, and these glue.  The input on linear algebra is that a linear automorphism of `ℝ^m` acts
on the local orientation class by the sign of its determinant.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option linter.unusedSectionVars false
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame

open ImplicitAtlas.Full.XP.LiftNormRegression

/-! ## Linear automorphisms act on the local orientation by the sign of the determinant -/

/-- Sign with which a linear automorphism of the model fibre acts. -/
def detSign {m : ℕ} (L : VFC.Rn m ≃L[ℝ] VFC.Rn m) : ℚ :=
  if 0 < LinearMap.det (L.toLinearEquiv : VFC.Rn m →ₗ[ℝ] VFC.Rn m) then 1 else -1

/-- The simplex around the origin used by the upstream sign theorem. -/
def barySimp (m : ℕ) : C(VFC.DeltaQ m, VFC.Rn m) :=
  ⟨fun u => VFC.barySimplex 1 u, VFC.continuous_barySimplex 1⟩

theorem homologyClass_eq {K : ChainComplex (ModuleCat.{0} ℚ) ℕ} (m : ℕ) (z z' : K.cycles m)
    (b : K.X (m + 1)) (h : (K.iCycles m) z = (K.iCycles m) z' + (K.d (m + 1) m) b) :
    (K.homologyπ m) z = (K.homologyπ m) z' := by
  have e : z = z' + (K.toCycles (m + 1) m) b := by
    apply (ModuleCat.mono_iff_injective (K.iCycles m)).mp inferInstance
    rw [map_add, h]
    congr 1
    exact (ConcreteCategory.congr_hom (K.toCycles_i (m + 1) m) b).symm
  have h0 : (K.homologyπ m) ((K.toCycles (m + 1) m) b) = 0 :=
    ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (m + 1) m) b
  rw [e, map_add, h0, add_zero]

theorem homologyMap_eq_smul {K : ChainComplex (ModuleCat.{0} ℚ) ℕ} (φ : K ⟶ K) (m : ℕ)
    (z : K.cycles m) (c : ℚ) (b : K.X (m + 1))
    (h : (φ.f m) ((K.iCycles m) z) = c • (K.iCycles m) z + (K.d (m + 1) m) b) :
    (HomologicalComplex.homologyMap φ m) ((K.homologyπ m) z) = c • (K.homologyπ m) z := by
  have h1 : (HomologicalComplex.homologyMap φ m) ((K.homologyπ m) z) =
      (K.homologyπ m) ((HomologicalComplex.cyclesMap φ m) z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ m) z
  have a : (K.iCycles m) ((HomologicalComplex.cyclesMap φ m) z) = (φ.f m) ((K.iCycles m) z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ m) z
  have h3 : (K.homologyπ m) ((HomologicalComplex.cyclesMap φ m) z) = (K.homologyπ m) (c • z) :=
    homologyClass_eq m _ _ b (by rw [a, h, map_smul])
  rw [h1, h3, map_smul]

theorem map_generator (m : ℕ) (L : VFC.Rn m ≃L[ℝ] VFC.Rn m)
    (hf : Set.MapsTo (⟨L, L.continuous⟩ : C(VFC.Rn m, VFC.Rn m)) ({0} : Set (VFC.Rn m))ᶜ
      ({0} : Set (VFC.Rn m))ᶜ) :
    ∃ h : (HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).homology m, h ≠ 0 ∧
      (HomologicalComplex.homologyMap (HA.pairMap ℚ ({0} : Set (VFC.Rn m))ᶜ ({0} : Set (VFC.Rn m))ᶜ
        ⟨L, L.continuous⟩ hf) m) h = detSign L • h := by
  set f : C(VFC.Rn m, VFC.Rn m) := ⟨L, L.continuous⟩ with hfdef
  let v : Fin (m + 1) → VFC.Rn m := fun j =>
    (WithLp.equiv 2 (Fin m → ℝ)).symm fun i => (if j = i.succ then (1 : ℝ) else 0) - 1 / ((m : ℝ) + 1)
  have hvap : ∀ j i, v j i = (if j = i.succ then (1 : ℝ) else 0) - 1 / ((m : ℝ) + 1) :=
    fun _ _ => rfl
  have hsum : ∀ (a : Fin (m + 1) → ℝ) (i : Fin m),
      (∑ j, a j • v j) i = a i.succ - (∑ j, a j) * (1 / ((m : ℝ) + 1)) := by
    intro a i
    have h1 : (∑ j, a j • v j) i = ∑ j, a j * v j i :=
      Finset.sum_apply i Finset.univ (fun j => (a j • v j : Fin m → ℝ))
    rw [h1]
    simp only [hvap, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  have hv : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw h
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
    have hj : ∀ i : Fin m, w i.succ = 0 := by
      intro i
      have h' := congrArg (fun y : VFC.Rn m => y i) h
      simp only [hsum, hw, zero_mul, sub_zero] at h'
      exact h'
    have h0 : w 0 = 0 := by
      rw [Fin.sum_univ_succ] at hw
      simpa [hj] using hw
    intro i
    exact Fin.cases h0 hj i
  let cf : VFC.DeltaQ m → Fin (m + 1) → ℝ := fun u i => ((u.val i : NNReal) : ℝ)
  have hbary : ∀ u : VFC.DeltaQ m, barySimp m u = ∑ i : Fin (m + 1), cf u i • v i := by
    intro u
    have hu : ∑ j : Fin (m + 1), cf u j = 1 := by
      have : ∑ j : Fin (m + 1), (u.val j : NNReal) = 1 := u.property
      change ∑ j : Fin (m + 1), ((u.val j : NNReal) : ℝ) = 1
      exact_mod_cast this
    ext i
    rw [hsum, hu, one_mul]
    change (1 : ℝ) * (((u.val i.succ : NNReal) : ℝ) - 1 / ((m : ℝ) + 1)) = _
    rw [one_mul]
  have hzero : barySimp m (HA.GenericShuffle.barycentre m) = 0 := by
    rw [hbary]
    ext i
    rw [hsum]
    change (((((m + 1 : ℕ) : NNReal)⁻¹ : NNReal)) : ℝ) -
      (∑ _j : Fin (m + 1), (((((m + 1 : ℕ) : NNReal)⁻¹ : NNReal)) : ℝ)) * (1 / ((m : ℝ) + 1)) = 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  obtain ⟨z, hz, hbij⟩ := HA.affineSimplex_generates ℚ (VFC.Rn m) m finrank_euclideanSpace_fin
    v hv (barySimp m) hbary (HA.GenericShuffle.barycentre m)
    (HA.GenericShuffle.barycentre_ne_zero m) hzero
  refine ⟨((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).homologyπ m) z, ?_, ?_⟩
  · intro h
    have : (fun a : ℚ => a • ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).homologyπ m) z) 0 =
        (fun a : ℚ => a • ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).homologyπ m) z) 1 := by
      change (0 : ℚ) • ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).homologyπ m) z =
        (1 : ℚ) • ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).homologyπ m) z
      rw [h, smul_zero, smul_zero]
    exact zero_ne_one (hbij.1 this)
  · have hdet : LinearMap.det ((L : VFC.Rn m →L[ℝ] VFC.Rn m)).toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
    obtain ⟨b, w, e⟩ := VFC.congLin_sign (L : VFC.Rn m →L[ℝ] VFC.Rn m) hdet 0 1 one_pos
      (barySimp m) (f.comp (barySimp m)) (fun u => (zero_add _).symm)
      (fun u => (zero_add _).symm)
    have e' := congrArg (fun c => ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f m) c) e
    simp only [map_add] at e'
    have hw : ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f m)
        (VFC.onChains m (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥({(0 : VFC.Rn m)}ᶜ : Set (VFC.Rn m)), VFC.Rn m)) w) = 0 := by
      have c : HA.subspaceChain ℚ ({0}ᶜ : Set (VFC.Rn m)) ≫
          HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m)) = 0 := cokernel.condition _
      have := ConcreteCategory.congr_hom (congrArg (fun q => q.f m) c) w
      exact this
    have hd : ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f m)
        ((VFC.CQ (VFC.Rn m)).d (m + 1) m b) =
        ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).d (m + 1) m)
          (((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f (m + 1)) b) :=
      (ConcreteCategory.congr_hom
        ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).comm (m + 1) m) b).symm
    have hs : ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f m)
        (VFC.simplexChain (barySimp m) (detSign L)) =
        detSign L • ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).iCycles m) z := by
      have : (VFC.simplexChain (barySimp m) (detSign L) : (VFC.CQ (VFC.Rn m)).X m) =
          detSign L • VFC.simplexChain (barySimp m) 1 := by
        change (Finsupp.single (barySimp m) (detSign L) : C(VFC.DeltaQ m, VFC.Rn m) →₀ ℚ) =
          detSign L • Finsupp.single (barySimp m) 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul, hz]
      rfl
    have hsign : (if 0 < LinearMap.det ((L : VFC.Rn m →L[ℝ] VFC.Rn m)).toLinearMap then (1 : ℚ)
        else -1) = detSign L := rfl
    rw [hsign] at e'
    rw [hs, hd, hw, add_zero] at e'
    have h2 : ((HA.pairMap ℚ ({0} : Set (VFC.Rn m))ᶜ ({0} : Set (VFC.Rn m))ᶜ f hf).f m)
        (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn m))).iCycles m) z) =
        ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f m)
          (VFC.simplexChain (f.comp (barySimp m)) 1) := by
      have c := ConcreteCategory.congr_hom (congrArg (fun q => q.f m)
        (HA.pairMap_proj ℚ ({0} : Set (VFC.Rn m))ᶜ ({0} : Set (VFC.Rn m))ᶜ f hf))
        (VFC.simplexChain (barySimp m) 1)
      have o : VFC.onChains m f (VFC.simplexChain (barySimp m) 1) =
          VFC.simplexChain (f.comp (barySimp m)) 1 :=
        VFC.CongLinProof.onChains_single' m f (barySimp m) 1
      rw [← o]
      refine Eq.trans ?_ c
      rw [hz]
      rfl
    exact homologyMap_eq_smul _ m z (detSign L)
      (((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn m))).f (m + 1)) b) (h2.trans e')

theorem orientationMap_standardGenerator (m : ℕ) (L : VFC.Rn m ≃L[ℝ] VFC.Rn m) :
    orientationMap ℚ m L (standardGenerator ℚ m) = detSign L • standardGenerator ℚ m := by
  have key : ∃ h : vectorOrientation ℚ m (VFC.Rn m), h ≠ 0 ∧
      orientationMap ℚ m L h = detSign L • h := by
    unfold vectorOrientation orientationMap HA.localOrientation originCompact
    exact map_generator m L _
  obtain ⟨h, h0, hL⟩ := key
  obtain ⟨a, ha⟩ := (standardGenerator_bijective ℚ m).2 h
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← ha]; exact zero_smul ℚ _)
  have ha' : a • standardGenerator ℚ m = h := ha
  apply smul_right_injective (vectorOrientation ℚ m (VFC.Rn m)) ha0
  change a • orientationMap ℚ m L (standardGenerator ℚ m) =
    a • (detSign L • standardGenerator ℚ m)
  have e : orientationMap ℚ m L (a • standardGenerator ℚ m) =
      a • orientationMap ℚ m L (standardGenerator ℚ m) :=
    (orientationMap ℚ m L).hom.map_smul a _
  rw [← e, ha', hL, ← ha', smul_comm]

theorem orientationClass_frameSign (m : ℕ) (o : Orientation ℝ (VFC.Rn m) (Fin m)) :
    orientationClass ℚ m o =
      VFC.frameSign (EuclideanSpace.basisFun (Fin m) ℝ).toBasis o • standardGenerator ℚ m := by
  unfold orientationClass
  congr 1
  unfold VFC.frameSign
  split_ifs <;> first | rfl | norm_num at *

theorem frameSign_mapL (m : ℕ) (L : VFC.Rn m ≃L[ℝ] VFC.Rn m)
    (o : Orientation ℝ (VFC.Rn m) (Fin m)) :
    VFC.frameSign (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (Orientation.map (Fin m) L.toLinearEquiv o) =
      VFC.frameSign (EuclideanSpace.basisFun (Fin m) ℝ).toBasis o * detSign L := by
  classical
  have card : Fintype.card (Fin m) = FiniteDimensional.finrank ℝ (VFC.Rn m) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  set b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis with hb
  by_cases hd : 0 < LinearMap.det (L.toLinearEquiv : VFC.Rn m →ₗ[ℝ] VFC.Rn m)
  · rw [(Orientation.map_eq_iff_det_pos o L.toLinearEquiv card).mpr hd]
    unfold detSign
    rw [if_pos hd, mul_one]
  · have hn : LinearMap.det (L.toLinearEquiv : VFC.Rn m →ₗ[ℝ] VFC.Rn m) < 0 :=
      lt_of_le_of_ne (not_lt.mp hd) (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
    rw [(Orientation.map_eq_neg_iff_det_neg o L.toLinearEquiv card).mpr hn]
    unfold detSign
    rw [if_neg hd, mul_neg_one]
    have hne : b.orientation ≠ -b.orientation := Module.Ray.ne_neg_self _
    unfold VFC.frameSign
    rcases b.orientation_eq_or_eq_neg o with h | h
    · subst h
      simp [hne]
    · subst h
      rw [if_neg hne]
      refine (if_pos ?_).trans (neg_neg (1 : ℚ)).symm
      exact (InvolutiveNeg.neg_neg b.orientation).symm

theorem orientationMap_orientationClass (m : ℕ) (L : VFC.Rn m ≃L[ℝ] VFC.Rn m)
    (o : Orientation ℝ (VFC.Rn m) (Fin m)) :
    orientationMap ℚ m L (orientationClass ℚ m o) =
      orientationClass ℚ m (Orientation.map (Fin m) L.toLinearEquiv o) := by
  rw [orientationClass_frameSign, orientationClass_frameSign, frameSign_mapL, mul_smul,
    ← orientationMap_standardGenerator]
  exact (orientationMap ℚ m L).hom.map_smul _ _

theorem orientationMap_trans (k : ℕ) {U V W : Type} [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] (L : U ≃L[ℝ] V) (M : V ≃L[ℝ] W)
    (y : vectorOrientation ℚ k U) :
    orientationMap ℚ k M (orientationMap ℚ k L y) = orientationMap ℚ k (L.trans M) y := by
  have h : orientationMap ℚ k L ≫ orientationMap ℚ k M = orientationMap ℚ k (L.trans M) := by
    unfold vectorOrientation orientationMap
    refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans ?_
    rw [HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom h y

/-! ## Coherent orientations in the trivializations of the atlas -/

theorem orientation_map_trans {m : ℕ} {U V W : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [Module ℝ U] [Module ℝ V] [Module ℝ W] (f : U ≃ₗ[ℝ] V) (g : V ≃ₗ[ℝ] W)
    (o : Orientation ℝ U (Fin m)) :
    Orientation.map (Fin m) g (Orientation.map (Fin m) f o) =
      Orientation.map (Fin m) (f.trans g) o := by
  induction o using Quotient.inductionOn with
  | _ z => rfl

section Bundle

variable {B : Type} [TopologicalSpace B] {k : ℕ} {F : B → Type} [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [TopologicalSpace (TotalSpace (VFC.Rn k) F)] [∀ x, TopologicalSpace (F x)]
  [FiberBundle (VFC.Rn k) F] [VectorBundle ℝ (VFC.Rn k) F]

theorem locally_const (o : ∀ x, Orientation ℝ (F x) (Fin k)) (ho : VFC.coherent k o)
    (e : Trivialization (VFC.Rn k) (TotalSpace.proj : TotalSpace (VFC.Rn k) F → B))
    [MemTrivializationAtlas e] (x₀ : B) (h₀ : x₀ ∈ e.baseSet) :
    ∃ κ : Orientation ℝ (VFC.Rn k) (Fin k), ∀ᶠ x in 𝓝 x₀, ∀ h : x ∈ e.baseSet,
      Orientation.map (Fin k) (e.continuousLinearEquivAt ℝ x h).toLinearEquiv (o x) = κ := by
  classical
  set t := trivializationAt (VFC.Rn k) F x₀ with ht
  have t₀ : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn k) F x₀
  set κ₀ := Orientation.map (Fin k) (t.continuousLinearEquivAt ℝ x₀ t₀).toLinearEquiv (o x₀) with hκ₀
  have hconst : ∀ᶠ x in 𝓝 x₀, ∀ h : x ∈ t.baseSet,
      Orientation.map (Fin k) (t.continuousLinearEquivAt ℝ x h).toLinearEquiv (o x) = κ₀ := by
    have := (mem_nhds_subtype t.baseSet ⟨x₀, t₀⟩ _).mp ((ho x₀).eventually_eq ⟨x₀, t₀⟩)
    obtain ⟨u, hu, hsub⟩ := this
    filter_upwards [hu] with x hx h
    exact hsub (show (⟨x, h⟩ : t.baseSet) ∈ Subtype.val ⁻¹' u from hx)
  set C : B → (VFC.Rn k →L[ℝ] VFC.Rn k) := fun x => (t.coordChangeL ℝ e x : VFC.Rn k →L[ℝ] VFC.Rn k)
    with hC
  have hopen : IsOpen (t.baseSet ∩ e.baseSet) := t.open_baseSet.inter e.open_baseSet
  have hcont : ContinuousAt (fun x => (C x).det) x₀ := by
    have h1 : ContinuousOn C (t.baseSet ∩ e.baseSet) := continuousOn_coordChange ℝ t e
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      (h1.continuousAt (hopen.mem_nhds ⟨t₀, h₀⟩))
  have hdet : ∀ x, (C x).det ≠ 0 := by
    intro x
    exact (LinearEquiv.isUnit_det' (t.coordChangeL ℝ e x).toLinearEquiv).ne_zero
  have card : Fintype.card (Fin k) = FiniteDimensional.finrank ℝ (VFC.Rn k) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  have hsame : ∀ᶠ x in 𝓝 x₀,
      Orientation.map (Fin k) (t.coordChangeL ℝ e x).toLinearEquiv κ₀ =
        Orientation.map (Fin k) (t.coordChangeL ℝ e x₀).toLinearEquiv κ₀ := by
    rcases lt_or_gt_of_ne (hdet x₀) with hneg | hpos
    · filter_upwards [hcont.eventually_lt_const hneg] with x hx
      rw [(Orientation.map_eq_neg_iff_det_neg κ₀ (t.coordChangeL ℝ e x).toLinearEquiv card).mpr hx,
        (Orientation.map_eq_neg_iff_det_neg κ₀ (t.coordChangeL ℝ e x₀).toLinearEquiv card).mpr hneg]
    · filter_upwards [hcont.eventually_const_lt hpos] with x hx
      rw [(Orientation.map_eq_iff_det_pos κ₀ (t.coordChangeL ℝ e x).toLinearEquiv card).mpr hx,
        (Orientation.map_eq_iff_det_pos κ₀ (t.coordChangeL ℝ e x₀).toLinearEquiv card).mpr hpos]
  refine ⟨Orientation.map (Fin k) (t.coordChangeL ℝ e x₀).toLinearEquiv κ₀, ?_⟩
  filter_upwards [hconst, hsame, hopen.mem_nhds ⟨t₀, h₀⟩] with x h1 h2 h3 h
  rw [← h2, ← h1 h3.1, orientation_map_trans]
  refine congrArg (fun q : F x ≃ₗ[ℝ] VFC.Rn k => Orientation.map (Fin k) q (o x)) ?_
  apply LinearEquiv.ext
  intro v
  change e.continuousLinearEquivAt ℝ x h v =
    t.coordChangeL ℝ e x (t.continuousLinearEquivAt ℝ x h3.1 v)
  rw [t.coordChangeL_apply e h3]
  have : t.symm x (t.continuousLinearEquivAt ℝ x h3.1 v) = v :=
    (t.continuousLinearEquivAt ℝ x h3.1).symm_apply_apply v
  rw [this]
  rfl

/-- The fibre class representing the orientation. -/
def fibreClass (o : ∀ x, Orientation ℝ (F x) (Fin k)) (x : B) : vectorOrientation ℚ k (F x) :=
  orientationMap ℚ k ((trivializationAt (VFC.Rn k) F x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn k) F x)).symm
    (orientationClass ℚ k (Orientation.map (Fin k)
      ((trivializationAt (VFC.Rn k) F x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn k) F x)).toLinearEquiv (o x)))

theorem transport_fibreClass (o : ∀ x, Orientation ℝ (F x) (Fin k)) (x : B)
    (e : Trivialization (VFC.Rn k) (TotalSpace.proj : TotalSpace (VFC.Rn k) F → B))
    [MemTrivializationAtlas e] (h : x ∈ e.baseSet) :
    orientationMap ℚ k (e.continuousLinearEquivAt ℝ x h) (fibreClass o x) =
      orientationClass ℚ k (Orientation.map (Fin k)
        (e.continuousLinearEquivAt ℝ x h).toLinearEquiv (o x)) := by
  unfold fibreClass
  rw [orientationMap_trans, orientationMap_orientationClass, orientation_map_trans]
  refine congrArg (fun q : F x ≃ₗ[ℝ] VFC.Rn k =>
    orientationClass ℚ k (Orientation.map (Fin k) q (o x))) ?_
  apply LinearEquiv.ext
  intro v
  change e.continuousLinearEquivAt ℝ x h
      (((trivializationAt (VFC.Rn k) F x).continuousLinearEquivAt ℝ x _).symm
        (((trivializationAt (VFC.Rn k) F x).continuousLinearEquivAt ℝ x _) v)) =
    e.continuousLinearEquivAt ℝ x h v
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem fibreClass_bijective (o : ∀ x, Orientation ℝ (F x) (Fin k)) (x : B) :
    Function.Bijective (fun a : ℚ => a • fibreClass o x) := by
  have h := transport_fibreClass o x (trivializationAt (VFC.Rn k) F x)
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn k) F x)
  refine ⟨smul_left_injective ℚ (ne_zero_of_orientationMap _ _ _ h), fun y => ?_⟩
  obtain ⟨a, ha⟩ := spans_of_orientationMap _ _ _ h y
  exact ⟨a, ha.symm⟩

end Bundle

theorem orientationClass_bijective (m : ℕ) (o : Orientation ℝ (VFC.Rn m) (Fin m)) :
    Function.Bijective (fun a : ℚ => a • orientationClass ℚ m o) := by
  refine ⟨smul_left_injective ℚ (orientationClass_ne_zero m o), fun y => ?_⟩
  obtain ⟨a, ha⟩ := orientationClass_spans m o y
  exact ⟨a, ha.symm⟩

/-! ## Maps between rank-one modules -/

section Line
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The linear map sending a generator `u` to `w`. -/
def lineMap (u : V) (hu : Function.Bijective fun a : ℚ => a • u) (w : W) : V →ₗ[ℚ] W :=
  LinearMap.toSpanSingleton ℚ W w ∘ₗ
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ V u) hu).symm.toLinearMap

theorem lineMap_smul (u : V) (hu : Function.Bijective fun a : ℚ => a • u) (w : W) (a : ℚ) :
    lineMap u hu w (a • u) = a • w := by
  have h : (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ V u) hu).symm (a • u) = a :=
    (LinearEquiv.symm_apply_eq _).mpr rfl
  change (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ V u) hu).symm (a • u) • w = a • w
  rw [h]

end Line

/-! ## Gluing -/

theorem sections_ext {X : Type} [TopologicalSpace X] (F : HA.OpenModule ℚ X)
    (hF : HA.OpenSheafCondition F) (U : Opens X) (a b : F.obj U)
    (h : ∀ z (hz : z ∈ U), HA.openGerm F U z hz a = HA.openGerm F U z hz b) : a = b := by
  have key : ∀ z : U, ∃ (V : Opens X) (_ : z.1 ∈ V) (hV : V ≤ U), F.res U V hV (a - b) = 0 := by
    intro z
    refine (HA.Impl.StalkKernel.openGerm_eq_zero_iff F U z.1 z.2 (a - b)).mp ?_
    rw [map_sub, h z.1 z.2, sub_self]
  choose V hzV hVU hres using key
  obtain ⟨t, -, uniq⟩ := hF U V (fun _ => 0) (fun i j => by rw [map_zero, map_zero])
  have hsup : (⨆ z, V z) ≤ U := iSup_le hVU
  have hsup' : U ≤ ⨆ z, V z := fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  have h1 : F.res U (⨆ z, V z) hsup (a - b) = 0 := by
    have e1 := uniq (F.res U (⨆ z, V z) hsup (a - b)) (fun i => by
      rw [← hres i]
      exact ConcreteCategory.congr_hom (F.res_comp _ _ _ hsup (le_iSup V i)) (a - b))
    have e2 := uniq 0 (fun i => map_zero _)
    rw [e1, e2]
  have h2 : F.res (⨆ z, V z) U hsup' (F.res U (⨆ z, V z) hsup (a - b)) = a - b := by
    have c := ConcreteCategory.congr_hom (F.res_comp U (⨆ z, V z) U hsup hsup') (a - b)
    have i := ConcreteCategory.congr_hom (F.res_id U) (a - b)
    exact c.trans i
  rw [h1, map_zero] at h2
  exact sub_eq_zero.mp h2.symm

/-! ## The frame -/

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)],
    VFC.orientedPair oB oE →
    ∀ (O' : GA.OrientationSystem ↥(VFC.zeros s) ℚ) (θ : FibreComparison ℚ s O'),
      IsStalkComparison ℚ s O' θ →
      ∃ a : ↥((VA.orientationSections O' (∅ : Set ↥(VFC.zeros s))).obj
          (VA.fullSupport ↥(VFC.zeros s))),
        ∀ x : ↥(VFC.zeros s),
          Function.Bijective (fun c : ℚ => c •
              (VA.valueAt O' ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom a) ∧
          ∃ ε : vectorOrientation ℚ r (E x.val),
            orientationMap ℚ r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ
                x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)) ε =
              orientationClass ℚ r (VFC.fibreOrientation oE x.val) ∧
            orientationMap ℚ n
                ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
                x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
                (θ x ((VA.valueAt O' ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom a) ε) =
              orientationClass ℚ n (oB x.val) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE s _ hor O' θ hθ
  let oT : ∀ x : B, Orientation ℝ (TangentFibre n B x) (Fin n) := oB
  have hoB : VFC.coherent n oT := hor.1
  have hoE : VFC.coherent r oE := hor.2
  let φ : ∀ x : B, vectorOrientation ℚ r (E x) →ₗ[ℚ] vectorOrientation ℚ n (TangentFibre n B x) :=
    fun x => lineMap (fibreClass oE x) (fibreClass_bijective oE x) (fibreClass oT x)
  have hφ : IsHomFamily ℚ n r (E := E) (ContinuousMap.id B) ⊤ (fun z => φ z.1) := by
    intro e _ e' _ z₀ h₀ h₀'
    obtain ⟨κE, hE⟩ := locally_const oE hoE e z₀.1 h₀
    obtain ⟨κB, hB⟩ := locally_const oT hoB e' z₀.1 h₀'
    refine ⟨lineMap (orientationClass ℚ r κE) (orientationClass_bijective r κE)
      (orientationClass ℚ n κB), ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hE,
      continuous_subtype_val.continuousAt.eventually hB] with z h1 h2 h h' w
    obtain ⟨a, ha⟩ := (fibreClass_bijective oE z.1).2 w
    have ha' : a • fibreClass oE z.1 = w := ha
    subst ha'
    have a1 : (fibreTransport ℚ r e z.1 h).hom (a • fibreClass oE z.1) =
        a • orientationClass ℚ r κE := by
      refine ((fibreTransport ℚ r e z.1 h).hom.map_smul a _).trans ?_
      congr 1
      exact (transport_fibreClass oE z.1 e h).trans (congrArg _ (h1 h))
    have a2 : (fibreTransport ℚ n e' z.1 h').hom (a • fibreClass oT z.1) =
        a • orientationClass ℚ n κB := by
      refine ((fibreTransport ℚ n e' z.1 h').hom.map_smul a _).trans ?_
      congr 1
      exact (transport_fibreClass oT z.1 e' h').trans (congrArg _ (h2 h'))
    have a3 : φ z.1 (a • fibreClass oE z.1) = a • fibreClass oT z.1 := lineMap_smul _ _ _ a
    change (fibreTransport ℚ n e' z.1 h').hom (φ z.1 (a • fibreClass oE z.1)) =
      lineMap _ _ _ ((fibreTransport ℚ r e z.1 h).hom (a • fibreClass oE z.1))
    rw [a3, a1, a2, lineMap_smul]
  let σ : homFamilies ℚ n r (E := E) (ContinuousMap.id B) ⊤ := ⟨fun z => φ z.1, hφ⟩
  have loc : ∀ x : ↥(VFC.zeros s), ∃ (W : Opens B) (_ : x.val ∈ W)
      (a : O'.openModule.obj (preOpen (zerosIncl s) W)),
      ∀ z (hz : z.val ∈ W),
        θ z (HA.openGerm O'.openModule (preOpen (zerosIncl s) W) z hz a) = φ z.val := by
    intro x
    obtain ⟨W, hWV, hx, a, ha⟩ := hθ ⊤ σ x trivial
    exact ⟨W, hx, a, fun z hz => ha z hz⟩
  choose W hW a ha using loc
  let P : ↥(VFC.zeros s) → Opens ↥(VFC.zeros s) := fun x => preOpen (zerosIncl s) (W x)
  have compat : ∀ x y, O'.openModule.res (P x) (P x ⊓ P y) inf_le_left (a x) =
      O'.openModule.res (P y) (P x ⊓ P y) inf_le_right (a y) := by
    intro x y
    refine sections_ext O'.openModule O'.sheaf _ _ _ fun z hz => ?_
    rw [HA.openGerm_res, HA.openGerm_res]
    exact (θ z).injective ((ha x z hz.1).trans (ha y z hz.2).symm)
  obtain ⟨t, ht, -⟩ := O'.sheaf _ P a compat
  have hcover : (Set.univ : Set ↥(VFC.zeros s)) ⊆ (⨆ x, P x : Opens ↥(VFC.zeros s)) := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hW x⟩
  let t' := (fromTop O').app (op (⨆ x, P x)) t
  let A : ↥((VA.orientationSections O' (∅ : Set ↥(VFC.zeros s))).obj
      (VA.fullSupport ↥(VFC.zeros s))) :=
    (colimit.ι (HA.openAroundDiagram (VA.vanishingOpen O' (∅ : Set ↥(VFC.zeros s))) Set.univ)
      (op ⟨⨆ x, P x, hcover⟩)) t'
  refine ⟨A, fun x => ?_⟩
  have hx : x ∈ (⨆ x, P x : Opens ↥(VFC.zeros s)) := hcover (Set.mem_univ x)
  have val : (VA.valueAt O' ∅ (VA.fullSupport ↥(VFC.zeros s)) x (Set.mem_univ x)).hom A =
      HA.openGerm O'.openModule (⨆ x, P x) x hx t := by
    have h1 : (VA.orientationSections O' (∅ : Set ↥(VFC.zeros s))).res
        (VA.fullSupport ↥(VFC.zeros s)) ⟨{x}, isCompact_singleton⟩
        (Set.singleton_subset_iff.mpr (Set.mem_univ x)) A =
        HA.openGerm (VA.vanishingOpen O' (∅ : Set ↥(VFC.zeros s))) (⨆ x, P x) x hx t' :=
      ConcreteCategory.congr_hom (HA.aroundRes_ι (VA.vanishingOpen O' (∅ : Set ↥(VFC.zeros s)))
        (Set.singleton_subset_iff.mpr (Set.mem_univ x)) (op ⟨⨆ x, P x, hcover⟩)) t'
    change HA.aroundStalkMap (VA.vanishingIncl O' ∅) {x}
      ((VA.orientationSections O' (∅ : Set ↥(VFC.zeros s))).res
        (VA.fullSupport ↥(VFC.zeros s)) ⟨{x}, isCompact_singleton⟩
        (Set.singleton_subset_iff.mpr (Set.mem_univ x)) A) = _
    rw [h1]
    exact HA.openGerm_map (VA.vanishingIncl O' ∅) (⨆ x, P x) x hx t'
  have germ : θ x (HA.openGerm O'.openModule (⨆ x, P x) x hx t) = φ x.val := by
    have h1 : HA.openGerm O'.openModule (⨆ x, P x) x hx t =
        HA.openGerm O'.openModule (P x) x (hW x) (a x) := by
      rw [← ht x]
      exact (HA.openGerm_res O'.openModule (le_iSup P x) x (hW x) t).symm
    rw [h1]
    exact ha x x (hW x)
  rw [val]
  have hE := transport_fibreClass oE x.val (trivializationAt (VFC.Rn r) E x.val)
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)
  have happ : θ x (HA.openGerm O'.openModule (⨆ x, P x) x hx t) (fibreClass oE x.val) =
      fibreClass oT x.val := by
    rw [germ]
    have := lineMap_smul (fibreClass oE x.val) (fibreClass_bijective oE x.val)
      (fibreClass oT x.val) 1
    rwa [one_smul, one_smul] at this
  have hB := transport_fibreClass oT x.val (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
  have hself : ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
      x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
        x.val)).toLinearEquiv = LinearEquiv.refl ℝ (VFC.Rn n) := by
    apply LinearEquiv.ext
    intro v
    exact tangentCoordChange_self (I := 𝓘(ℝ, VFC.Rn n)) (v := v) (mem_extChartAt_source x.val)
  have hB' : orientationMap ℚ n
      ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
        x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
      (fibreClass oT x.val) = orientationClass ℚ n (oB x.val) := by
    refine hB.trans ?_
    rw [hself]
    exact congrArg (orientationClass ℚ n)
      (congrArg (fun q : Orientation ℝ (VFC.Rn n) (Fin n) ≃ Orientation ℝ (VFC.Rn n) (Fin n) =>
        q (oB x.val)) (Orientation.map_refl (Fin n)))
  refine ⟨?_, fibreClass oE x.val, hE, ?_⟩
  · refine ⟨smul_left_injective ℚ fun h0 => ?_, fun y => ?_⟩
    · have : fibreClass oT x.val = 0 := by
        rw [← happ, h0, map_zero, LinearMap.zero_apply]
      exact ne_zero_of_orientationMap _ _ _ hB' this
    · obtain ⟨c, hc⟩ : ∃ c : ℚ, θ x y (fibreClass oE x.val) = c • fibreClass oT x.val := by
        obtain ⟨c, hc⟩ := (fibreClass_bijective oT x.val).2 (θ x y (fibreClass oE x.val))
        exact ⟨c, hc.symm⟩
      refine ⟨c, (θ x).injective ?_⟩
      apply LinearMap.ext
      intro w
      obtain ⟨d, hd⟩ := (fibreClass_bijective oE x.val).2 w
      have hd' : d • fibreClass oE x.val = w := hd
      subst hd'
      change θ x (c • HA.openGerm O'.openModule (⨆ x, P x) x hx t) (d • fibreClass oE x.val) =
        θ x y (d • fibreClass oE x.val)
      rw [LinearMap.map_smul (θ x y), LinearMap.map_smul (θ x (c • _))]
      congr 1
      rw [map_smul (θ x), LinearMap.smul_apply, happ, hc]
  · rw [happ]
    exact hB'

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame
end
