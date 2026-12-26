import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.Stokes.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# Chain level facts for the absolute identification

The slice chain map is injective in each degree, and the change from the boundary slices of the
atlas to the slices of the boundary atlas commutes with localisation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk (pr pr_surj pr_eq_zero)
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.GA.Impl.BoundaryExact (edgeSwap edgeSwapMap)

theorem pairMap_f_injective (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (A : Set X) (B : Set Y) (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (hfi : Function.Injective f) (hA : ∀ x, f x ∈ B → x ∈ A) (n : ℕ) :
    Function.Injective ((HA.pairMap R A B f hf).f n).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨c, rfl⟩ := pr_surj (R := R) A n t
  have e : (HA.pairMap R A B f hf).f n (pr R A n c) = pr R B n (push R n f c) :=
    congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f n c)
      (pairMap_proj R A B f hf)
  have h0 : push R n f c ∈ supp R B n := (pr_eq_zero ..).1 (e.symm.trans ht)
  rw [pr_eq_zero]
  let c' : C(Pt n, X) →₀ R := c
  refine (Finsupp.mem_supported R c').mpr fun σ hσ => ?_
  have hi : Function.Injective (fun σ : C(Pt n, X) => f.comp σ) := by
    intro σ τ e
    exact ContinuousMap.ext fun t => hfi (DFunLike.congr_fun e t)
  have e1 : (show C(Pt n, Y) →₀ R from push R n f c) =
      Finsupp.mapDomain (fun σ : C(Pt n, X) => f.comp σ) c' := push_eq_mapDomain (R := R) n f c
  have h0' : (Finsupp.mapDomain (fun σ : C(Pt n, X) => f.comp σ) c' : C(Pt n, Y) →₀ R) ∈
      Finsupp.supported R R {τ : C(Pt n, Y) | Set.range τ ⊆ B} := by
    rw [← e1]
    exact h0
  have h1 := (Finsupp.mem_supported R
    (Finsupp.mapDomain (fun σ : C(Pt n, X) => f.comp σ) c')).mp h0'
  have h2 : f.comp σ ∈ (Finsupp.mapDomain (fun σ : C(Pt n, X) => f.comp σ) c').support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hi]
    exact Finsupp.mem_support_iff.1 hσ
  have h3 : Set.range (f.comp σ) ⊆ B := h1 h2
  rintro _ ⟨u, rfl⟩
  exact hA _ (h3 ⟨u, rfl⟩)

theorem fixedMap_f_injective {R : Type} [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)
    (J : Finset ι) (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L J → (C ⟶ C)) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (hf : ∀ a, ρ a ≫ f = f ≫ σ a) (n : ℕ) (t : GA.ObsLine L J R ≃ₗ[R] R)
    (hfi : Function.Injective (f.f n).hom) :
    Function.Injective ((fixedMap R L J C ρ D σ f hf).f n).hom := by
  intro a b h
  apply fixedVal_injective R L J C ρ n
  let s : Module.Dual R (GA.ObsLine L J R) ≃ₗ[R] R :=
    t.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  let E : ∀ (M : Type) [AddCommGroup M] [Module R M],
      M ⊗[R] Module.Dual R (GA.ObsLine L J R) ≃ₗ[R] M := fun M _ _ =>
    (TensorProduct.congr (LinearEquiv.refl R M) s).trans (TensorProduct.rid R M)
  have key : ∀ y : C.X n ⊗[R] Module.Dual R (GA.ObsLine L J R),
      E (D.X n) (TensorProduct.map (f.f n).hom LinearMap.id y) = (f.f n).hom (E (C.X n) y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul c φ =>
      change s φ • (f.f n).hom c = (f.f n).hom (s φ • c)
      rw [map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  apply (E (C.X n)).injective
  apply hfi
  rw [← key, ← key, ← fixedMap_val R L J C ρ D σ f hf n a, ← fixedMap_val R L J C ρ D σ f hf n b]
  exact congrArg (fun z => E (D.X n) (fixedVal R L J D σ n z)) h

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

theorem sliceMap_injective : Function.Injective (sliceMap A I) := fun a b h => by
  have e : PartialOrientationStalk.Slice.toS A I a = PartialOrientationStalk.Slice.toS A I b :=
    Subtype.ext h
  rw [← PartialOrientationStalk.Slice.ofS_toS A I a,
    ← PartialOrientationStalk.Slice.ofS_toS A I b, e]

theorem sliceChainMap_f_injective (K : KSet X) (n : ℕ)
    (t : GA.ObsLine A.lab Finset.univ R ≃ₗ[R] R) :
    Function.Injective ((sliceChainMap A R I K).f n).hom :=
  fixedMap_f_injective A.lab Finset.univ _ _ (sliceChainAct A R I K)
    (deformChainAct A R I I K) (sliceRawMap A R I K) (sliceRawMap_equivariant A R I K) n t
    (pairMap_f_injective R (sliceSupport A I K)ᶜ (VA.supp A I I K)ᶜ (sliceMap A I)
      (fun _ hm h => hm h) (sliceMap_injective A I) (fun _ h hm => h hm) n)

/-- If the image of a slice chain under the slice map is a cycle, so is the chain. -/
theorem slice_cycle_of (K : KSet X) (n : ℕ) (t : GA.ObsLine A.lab Finset.univ R ≃ₗ[R] R)
    (b : (sliceChains A R I K).X n)
    (h : (twistedChains A R I I K).d n (n - 1) ((sliceChainMap A R I K).f n b) = 0) :
    (sliceChains A R I K).d n (n - 1) b = 0 := by
  apply sliceChainMap_f_injective A R I K (n - 1) t
  have e := ConcreteCategory.congr_hom ((sliceChainMap A R I K).comm n (n - 1)) b
  change (twistedChains A R I I K).d n (n - 1) ((sliceChainMap A R I K).f n b) =
    (sliceChainMap A R I K).f (n - 1) ((sliceChains A R I K).d n (n - 1) b) at e
  change (sliceChainMap A R I K).f (n - 1) ((sliceChains A R I K).d n (n - 1) b) =
    (sliceChainMap A R I K).f (n - 1) 0
  rw [← e, h, map_zero]

/-- Localisation on the boundary slice is localisation on the slice of the boundary atlas. -/
theorem swap_point (K : KSet X) (K' : KSet ↥A.boundary) (h : ∀ z ∈ K'.1, z.val ∈ K.1)
    (ω : GA.ObsLine A.lab Finset.univ R) (q : BoundarySliceSpace A I)
    (hq : q ∈ boundarySliceSupport A I K)
    (hq' : Stokes.swapMap A I q ∈ sliceSupport (BdStalk.dA A) I K')
    (hmaps : Set.MapsTo (Stokes.swapMap A I) ({q}ᶜ) ({Stokes.swapMap A I q}ᶜ)) :
    Stokes.swapFix A R I K K' h ≫
        (evalChains A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I K') ω ≫
          toPoint (sliceSupport (BdStalk.dA A) I K') (Stokes.swapMap A I q) hq') =
      (evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) ω ≫
          toPoint (boundarySliceSupport A I K) q hq) ≫
        HA.pairMap R _ _ (Stokes.swapMap A I) hmaps := by
  unfold Stokes.swapFix
  rw [← Category.assoc]
  erw [DiagCont.fixedMap_evalChains]
  rw [Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  unfold Stokes.swapRaw toPoint
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem swap_mapsTo_point (q : BoundarySliceSpace A I) :
    Set.MapsTo (Stokes.swapMap A I) ({q}ᶜ) ({Stokes.swapMap A I q}ᶜ) := by
  intro m hm h
  apply hm
  have h1 : edgeSwap A (GA.boundaryRestrictionValid A) I m.1 =
      edgeSwap A (GA.boundaryRestrictionValid A) I q.1 := congrArg Prod.fst h
  have h' : Stokes.swapMap A I m = Stokes.swapMap A I q := h
  have h2 := congrArg Prod.snd h'
  exact Prod.ext ((edgeSwap A (GA.boundaryRestrictionValid A) I).injective h1) h2

/-- Localisation homology is unchanged by the swap. -/
theorem swap_homology_injective (q : BoundarySliceSpace A I) (n : ℕ)
    (hmaps : Set.MapsTo (Stokes.swapMap A I) ({q}ᶜ) ({Stokes.swapMap A I q}ᶜ)) :
    Function.Injective (HomologicalComplex.homologyMap
      (HA.pairMap R _ _ (Stokes.swapMap A I) hmaps) n).hom := by
  let g : C(SliceSpace (BdStalk.dA A) I, BoundarySliceSpace A I) :=
    ContinuousMap.prodMap
      ⟨(edgeSwap A (GA.boundaryRestrictionValid A) I).symm,
        (edgeSwap A (GA.boundaryRestrictionValid A) I).symm.continuous⟩ (ContinuousMap.id _)
  have hgs : ∀ m, g (Stokes.swapMap A I m) = m := fun m =>
    Prod.ext ((edgeSwap A (GA.boundaryRestrictionValid A) I).symm_apply_apply m.1) rfl
  have hg : Set.MapsTo g ({Stokes.swapMap A I q}ᶜ) ({q}ᶜ) := by
    intro m hm h
    apply hm
    have hsg : Stokes.swapMap A I (g m) = m :=
      Prod.ext ((edgeSwap A (GA.boundaryRestrictionValid A) I).apply_symm_apply m.1) rfl
    rw [← hsg]
    exact congrArg (Stokes.swapMap A I) h
  have e : HA.pairMap R _ _ (Stokes.swapMap A I) hmaps ≫ HA.pairMap R _ _ g hg = 𝟙 _ := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R ({q}ᶜ : Set (BoundarySliceSpace A I))
      (fun _ h => h)]
    exact RelativePartial.pairCongr fun m => hgs m
  have e' := congrArg (fun f => HomologicalComplex.homologyMap f n) e
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at e'
  intro a b h
  have ha := ConcreteCategory.congr_hom e' a
  have hb := ConcreteCategory.congr_hom e' b
  exact ha.symm.trans ((congrArg _ h).trans hb)

/-! ## Generic facts on regraded chains -/

theorem down_next (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n <;> simp

theorem chain_d_of_extend (C : ChainComplex (ModuleCat.{0} R) ℕ) (m q q' : ℤ) (n : ℕ)
    (hn : (chainIndex m).f n = q) (hq : q + 1 = q') (a : C.X n)
    (ha : (C.extend (chainIndex m)).d q q' ((C.extendXIso (chainIndex m) hn).inv a) = 0) :
    C.d n (n - 1) a = 0 := by
  have hn' : m - (n : ℤ) = q := hn
  by_cases h : 1 ≤ n
  · have hj : (chainIndex m).f (n - 1) = q' := by
      show m - ((n - 1 : ℕ) : ℤ) = q'
      omega
    rw [C.extend_d_eq (chainIndex m) hn hj] at ha
    simp only [ModuleCat.comp_apply] at ha
    rw [show (C.extendXIso (chainIndex m) hn).hom ((C.extendXIso (chainIndex m) hn).inv a) = a from
      (C.extendXIso (chainIndex m) hn).inv_hom_id_apply a] at ha
    have h2 := congrArg (C.extendXIso (chainIndex m) hj).hom ha
    rw [map_zero] at h2
    exact ((C.extendXIso (chainIndex m) hj).inv_hom_id_apply _).symm.trans h2
  · have : n = 0 := by omega
    subst this
    rw [C.shape 0 (0 - 1) (by simp)]
    rfl

theorem extendMap_apply {C D : ChainComplex (ModuleCat.{0} R) ℕ} (φ : C ⟶ D) (m q : ℤ) (n : ℕ)
    (h : (chainIndex m).f n = q) (w : C.X n) :
    ((HA.regradeFunctor R m).map φ).f q ((C.extendXIso (chainIndex m) h).inv w) =
      (D.extendXIso (chainIndex m) h).inv (φ.f n w) := by
  change (HomologicalComplex.extendMap φ (chainIndex m)).f q
    ((C.extendXIso (chainIndex m) h).inv w) = _
  rw [HomologicalComplex.extendMap_f φ (chainIndex m) h]
  simp only [ModuleCat.comp_apply]
  rw [show (C.extendXIso (chainIndex m) h).hom ((C.extendXIso (chainIndex m) h).inv w) = w from
    (C.extendXIso (chainIndex m) h).inv_hom_id_apply w]

theorem homologyπ_eq_cls (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (z : C.cycles n)
    (c : C.X n) (hc : C.d n ((ComplexShape.down ℕ).next n) c = 0) (h : C.iCycles n z = c) :
    C.homologyπ n z = DiagPoint.cls C n c hc := by
  unfold DiagPoint.cls
  exact congrArg _ (DiagPoint.iCycles_inj C n (h.trans (DiagPoint.iCycles_lift C n c hc).symm))

theorem map_homologyπ_eq_cls {C D : ChainComplex (ModuleCat.{0} R) ℕ} (g : C ⟶ D) (n : ℕ)
    (z : C.cycles n) (c : D.X n) (hc : D.d n ((ComplexShape.down ℕ).next n) c = 0)
    (h : g.f n (C.iCycles n z) = c) :
    HomologicalComplex.homologyMap g n (C.homologyπ n z) = DiagPoint.cls D n c hc := by
  have nat : HomologicalComplex.homologyMap g n (C.homologyπ n z) =
      D.homologyπ n (HomologicalComplex.cyclesMap g n z) :=
    congrArg (fun k : C.cycles n ⟶ D.homology n => k z)
      (HomologicalComplex.homologyπ_naturality g n)
  rw [nat]
  refine homologyπ_eq_cls R D n _ c hc ?_
  exact (congrArg (fun k : C.cycles n ⟶ D.X n => k z)
    (HomologicalComplex.cyclesMap_i g n)).trans h

/-! ## Restrictions and the swap to the boundary atlas -/

theorem restrict_point (K L : KSet X) (h : L.1 ⊆ K.1) (ω : GA.ObsLine A.lab Finset.univ R)
    (q : SliceSpace A I) (hqK : q ∈ sliceSupport A I K) (hqL : q ∈ sliceSupport A I L) :
    DiagCont.sliceRestrict A R I K L h ≫
        (evalChains A.lab Finset.univ _ (sliceChainAct A R I L) ω ≫
          toPoint (sliceSupport A I L) q hqL) =
      evalChains A.lab Finset.univ _ (sliceChainAct A R I K) ω ≫
        toPoint (sliceSupport A I K) q hqK := by
  unfold DiagCont.sliceRestrict
  rw [← Category.assoc]
  erw [DiagCont.fixedMap_evalChains]
  rw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  unfold DiagCont.sliceRawRestrict toPoint
  erw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem swap_square (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    Stokes.swapFix A R I K K' h ≫ sliceChainMap (BdStalk.dA A) R I K' =
      boundarySliceChainMap A R I K ≫ BdStalk.chainFwd A R I I K K' hK := by
  unfold Stokes.swapFix sliceChainMap boundarySliceChainMap BdStalk.chainFwd
  rw [fixedMap_comp]
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold Stokes.swapRaw sliceRawMap boundarySliceRawMap BdStalk.fwdRaw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => Stokes.sliceMap_swap A I m

def swapInv : C(SliceSpace (BdStalk.dA A) I, BoundarySliceSpace A I) :=
  ContinuousMap.prodMap
    ⟨(edgeSwap A (GA.boundaryRestrictionValid A) I).symm,
      (edgeSwap A (GA.boundaryRestrictionValid A) I).symm.continuous⟩ (ContinuousMap.id _)

theorem swapInv_swapMap (m : BoundarySliceSpace A I) :
    swapInv A I (Stokes.swapMap A I m) = m :=
  Prod.ext ((edgeSwap A (GA.boundaryRestrictionValid A) I).symm_apply_apply m.1) rfl

theorem swapMap_swapInv (m : SliceSpace (BdStalk.dA A) I) :
    Stokes.swapMap A I (swapInv A I m) = m :=
  Prod.ext ((edgeSwap A (GA.boundaryRestrictionValid A) I).apply_symm_apply m.1) rfl

theorem swapInv_mapsTo (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) :
    Set.MapsTo (swapInv A I) (sliceSupport (BdStalk.dA A) I K')ᶜ
      (boundarySliceSupport A I K)ᶜ := by
  intro m hm hm'
  apply hm
  have h1 : Stokes.swapMap A I (swapInv A I m) ∈ sliceSupport (BdStalk.dA A) I K' := by
    show sliceMap (BdStalk.dA A) I (Stokes.swapMap A I (swapInv A I m)) ∈
      VA.supp (BdStalk.dA A) I I K'
    rw [Stokes.sliceMap_swap]
    exact (BdStalk.bdMap_mem_supp_iff A I I K K' hK _).mpr hm'
  rwa [swapMap_swapInv] at h1

def swapBackRaw (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) :
    HA.singularPair R (sliceSupport (BdStalk.dA A) I K')ᶜ ⟶
      HA.singularPair R (boundarySliceSupport A I K)ᶜ :=
  HA.pairMap R _ _ (swapInv A I) (swapInv_mapsTo A I K K' hK)

theorem swapBackRaw_swapRaw (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    swapBackRaw A R I K K' hK ≫ Stokes.swapRaw A R I K K' h = 𝟙 _ := by
  unfold swapBackRaw Stokes.swapRaw
  rw [HA.pairMap_comp, ← HA.pairMap_id R ((sliceSupport (BdStalk.dA A) I K')ᶜ) (fun _ hm => hm)]
  exact RelativePartial.pairCongr fun m => swapMap_swapInv A I m

theorem swapRaw_swapBackRaw (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (h : ∀ z ∈ K'.1, z.val ∈ K.1) :
    Stokes.swapRaw A R I K K' h ≫ swapBackRaw A R I K K' hK = 𝟙 _ := by
  unfold swapBackRaw Stokes.swapRaw
  rw [HA.pairMap_comp, ← HA.pairMap_id R ((boundarySliceSupport A I K)ᶜ) (fun _ hm => hm)]
  exact RelativePartial.pairCongr fun m => swapInv_swapMap A I m

theorem swapBackRaw_equivariant (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (g : GA.Gamma A.lab Finset.univ) :
    sliceChainAct (BdStalk.dA A) R I K' g ≫ swapBackRaw A R I K K' hK =
      swapBackRaw A R I K K' hK ≫ boundarySliceChainAct A R I K g := by
  have h : ∀ z ∈ K'.1, z.val ∈ K.1 := fun z hz => (hK z).1 hz
  have e := Stokes.swapRaw_equivariant A R I K K' h g
  calc sliceChainAct (BdStalk.dA A) R I K' g ≫ swapBackRaw A R I K K' hK
      = (swapBackRaw A R I K K' hK ≫ Stokes.swapRaw A R I K K' h) ≫
          sliceChainAct (BdStalk.dA A) R I K' g ≫ swapBackRaw A R I K K' hK := by
        rw [swapBackRaw_swapRaw]
        exact (Category.id_comp _).symm
    _ = swapBackRaw A R I K K' hK ≫ (Stokes.swapRaw A R I K K' h ≫
          sliceChainAct (BdStalk.dA A) R I K' g) ≫ swapBackRaw A R I K K' hK := by
        simp only [Category.assoc]
    _ = swapBackRaw A R I K K' hK ≫ (boundarySliceChainAct A R I K g ≫
          Stokes.swapRaw A R I K K' h) ≫ swapBackRaw A R I K K' hK := by rw [← e]
    _ = swapBackRaw A R I K K' hK ≫ boundarySliceChainAct A R I K g := by
        rw [Category.assoc, swapRaw_swapBackRaw]
        exact congrArg (swapBackRaw A R I K K' hK ≫ ·) (Category.comp_id _)

def swapBack (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) :
    sliceChains (BdStalk.dA A) R I K' ⟶ boundarySliceChains A R I K :=
  fixedMap R A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I K') _
    (boundarySliceChainAct A R I K) (swapBackRaw A R I K K' hK)
    (swapBackRaw_equivariant A R I K K' hK)

theorem swapFix_swapBack (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) (h : ∀ z ∈ K'.1, z.val ∈ K.1) (n : ℕ)
    (c : (sliceChains (BdStalk.dA A) R I K').X n) :
    (Stokes.swapFix A R I K K' h).f n ((swapBack A R I K K' hK).f n c) = c := by
  have e : swapBack A R I K K' hK ≫ Stokes.swapFix A R I K K' h = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun k => ?_
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    apply fixedVal_injective R A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I K') k
    change fixedVal R A.lab Finset.univ _ _ k
        ((Stokes.swapFix A R I K K' h).f k ((swapBack A R I K K' hK).f k z)) =
      fixedVal R A.lab Finset.univ _ _ k z
    unfold Stokes.swapFix swapBack
    have e0 : ((Stokes.swapRaw A R I K K' h).f k).hom.comp ((swapBackRaw A R I K K' hK).f k).hom =
        LinearMap.id :=
      congrArg (fun g => (g.f k).hom) (swapBackRaw_swapRaw A R I K K' hK h)
    refine (fixedMap_val R _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (congrArg (TensorProduct.map ((Stokes.swapRaw A R I K K' h).f k).hom LinearMap.id)
      (fixedMap_val R _ _ _ _ _ _ _ _ _ _)).trans ?_
    refine (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _).symm _).trans ?_
    rw [LinearMap.id_comp, e0, TensorProduct.map_id, LinearMap.id_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun g => g.f n) e) c

/-- Localisation homology classes move to the boundary atlas through the swap. -/
theorem swap_push (K : KSet X) (K' : KSet ↥A.boundary) (h : ∀ z ∈ K'.1, z.val ∈ K.1)
    (ω : GA.ObsLine A.lab Finset.univ R) (q : BoundarySliceSpace A I)
    (hq : q ∈ boundarySliceSupport A I K)
    (hq' : Stokes.swapMap A I q ∈ sliceSupport (BdStalk.dA A) I K')
    (hmaps : Set.MapsTo (Stokes.swapMap A I) ({q}ᶜ) ({Stokes.swapMap A I q}ᶜ)) (n : ℕ)
    (a : (boundarySliceChains A R I K).X n) (c : (sliceChains (BdStalk.dA A) R I K').X n)
    (hac : (Stokes.swapFix A R I K K' h).f n a = c)
    (hc : (sliceChains (BdStalk.dA A) R I K').d n ((ComplexShape.down ℕ).next n) c = 0)
    (ζ : (HA.singularPair R ({q}ᶜ : Set (BoundarySliceSpace A I))).cycles n)
    (hζ : (HA.singularPair R ({q}ᶜ : Set (BoundarySliceSpace A I))).iCycles n ζ =
      (evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) ω ≫
        toPoint (boundarySliceSupport A I K) q hq).f n a) :
    HomologicalComplex.homologyMap (HA.pairMap R _ _ (Stokes.swapMap A I) hmaps) n
        ((HA.singularPair R ({q}ᶜ : Set (BoundarySliceSpace A I))).homologyπ n ζ) =
      HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I K') ω ≫
          toPoint (sliceSupport (BdStalk.dA A) I K') (Stokes.swapMap A I q) hq') n
        (DiagPoint.cls (sliceChains (BdStalk.dA A) R I K') n c hc) := by
  have hc' := DiagPoint.map_cycle (sliceChains (BdStalk.dA A) R I K') n
    (evalChains A.lab Finset.univ _ (sliceChainAct (BdStalk.dA A) R I K') ω ≫
      toPoint (sliceSupport (BdStalk.dA A) I K') (Stokes.swapMap A I q) hq') c hc
  refine Eq.trans ?_ (DiagPoint.map_cls _ n _ c hc hc').symm
  refine map_homologyπ_eq_cls R _ n ζ _ hc' ?_
  rw [hζ]
  have e := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
    (swap_point A R I K K' h ω q hq hq' hmaps)) a
  refine e.symm.trans ?_
  rw [← hac]
  rfl

/-- The point cross product is natural for the swap. -/
theorem swap_cross (l : HA.RelativeShuffleLeibniz R) (y : GA.BoundaryRegular A I)
    (y2 : (BdStalk.dA A).Regular I)
    (hy : edgeSwapMap A (GA.boundaryRestrictionValid A) I y = y2) (m k : ℕ)
    (hf : Set.MapsTo (edgeSwapMap A (GA.boundaryRestrictionValid A) I) ({y}ᶜ) ({y2}ᶜ))
    (hmaps : Set.MapsTo (Stokes.swapMap A I)
      ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ) ({(y2, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ))
    (a : HA.pointH R y m) (b : HA.pointH R (0 : GA.E A.lab (Finset.univ \ I)) k) :
    HomologicalComplex.homologyMap (HA.pairMap R _ _ (Stokes.swapMap A I) hmaps) (m + k)
        (HA.pointCross R l y (0 : GA.E A.lab (Finset.univ \ I)) m k (a ⊗ₜ[R] b)) =
      HA.pointCross R l y2 (0 : GA.E A.lab (Finset.univ \ I)) m k
        (HA.pointMap R y y2 m (edgeSwapMap A (GA.boundaryRestrictionValid A) I) hf a ⊗ₜ[R] b) := by
  have nat := HA.Impl.LocalCross.pointCross_natural (R := R) l y
    (0 : GA.E A.lab (Finset.univ \ I)) y2 (0 : GA.E A.lab (Finset.univ \ I))
    (edgeSwapMap A (GA.boundaryRestrictionValid A) I) (ContinuousMap.id _) hf (fun _ h => h)
    hmaps m k a b
  rw [Stokes.pointMap_self] at nat
  exact nat

end ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification
end
