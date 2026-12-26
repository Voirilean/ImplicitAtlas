import Mathlib
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.SliceIso
import ImplicitAtlas.Impl.Full.VA.OrientedComparison.Coefficients
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-!
Naturality of the slice chains in the compactum, and the chain level local constancy of
homology classes of a pair.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Restriction of the slice chains -/

section Restrict

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

theorem sliceSupport_mono (K L : KSet X) (h : L.1 ⊆ K.1) :
    sliceSupport A I L ⊆ sliceSupport A I K :=
  fun _ hm => VA.supp_mono A I I K L h hm

def sliceRawRestrict (K L : KSet X) (h : L.1 ⊆ K.1) :
    HA.singularPair R (sliceSupport A I K)ᶜ ⟶ HA.singularPair R (sliceSupport A I L)ᶜ :=
  HA.pairMap R _ _ (ContinuousMap.id _)
    (fun _ hm hx => hm (sliceSupport_mono A I K L h hx))

theorem sliceRawRestrict_equivariant (K L : KSet X) (h : L.1 ⊆ K.1)
    (g : GA.Gamma A.lab Finset.univ) :
    sliceChainAct A R I K g ≫ sliceRawRestrict A R I K L h =
      sliceRawRestrict A R I K L h ≫ sliceChainAct A R I L g := by
  unfold sliceChainAct sliceRawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

def sliceRestrict (K L : KSet X) (h : L.1 ⊆ K.1) :
    sliceChains A R I K ⟶ sliceChains A R I L :=
  fixedMap R A.lab Finset.univ _ (sliceChainAct A R I K) _ (sliceChainAct A R I L)
    (sliceRawRestrict A R I K L h) (sliceRawRestrict_equivariant A R I K L h)

theorem fixedMap_congr {R : Type} [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)
    (J : Finset ι) (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L J → (C ⟶ C)) (σ : GA.Gamma L J → (D ⟶ D)) {f g : C ⟶ D}
    (hf : ∀ a, ρ a ≫ f = f ≫ σ a) (hg : ∀ a, ρ a ≫ g = g ≫ σ a) (e : f = g) :
    fixedMap R L J C ρ D σ f hf = fixedMap R L J C ρ D σ g hg := by
  subst e
  rfl

theorem slice_square (K L : KSet X) (h : L.1 ⊆ K.1) :
    sliceRestrict A R I K L h ≫ sliceChainMap A R I L =
      sliceChainMap A R I K ≫ twistedRestrict A R I I K L h := by
  unfold sliceRestrict sliceChainMap twistedRestrict
  rw [fixedMap_comp, fixedMap_comp]
  refine fixedMap_congr _ _ _ _ _ _ _ _ ?_
  unfold sliceRawMap rawRestrict sliceRawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem fixedMap_evalChains {R : Type} [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)
    (J : Finset ι) (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L J → (C ⟶ C)) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (hf : ∀ a, ρ a ≫ f = f ≫ σ a) (ω : GA.ObsLine L J R) :
    fixedMap R L J C ρ D σ f hf ≫ evalChains L J D σ ω = evalChains L J C ρ ω ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (TensorProduct.rid R (D.X n)) (TensorProduct.map LinearMap.id
      (Module.Dual.eval R (GA.ObsLine L J R) ω)
      (fixedVal R L J D σ n (((fixedMap R L J C ρ D σ f hf).f n).hom z))) =
    (f.f n).hom ((TensorProduct.rid R (C.X n)) (TensorProduct.map LinearMap.id
      (Module.Dual.eval R (GA.ObsLine L J R) ω) (fixedVal R L J C ρ n z)))
  rw [fixedMap_val]
  generalize fixedVal R L J C ρ n z = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c φ => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem resH_resH {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
    (F : HA.KComplex R X) (i : ℤ) (K L M : KSet X) (h : L.1 ⊆ K.1) (k : M.1 ⊆ L.1)
    (a : (F.obj K).homology i) :
    (HA.resH F i L M k).hom ((HA.resH F i K L h).hom a) =
      (HA.resH F i K M (k.trans h)).hom a := by
  have e : HA.resH F i K L h ≫ HA.resH F i L M k = HA.resH F i K M (k.trans h) := by
    unfold HA.resH
    rw [← HomologicalComplex.homologyMap_comp, F.res_comp]
  exact ConcreteCategory.congr_hom e a

theorem ext_inv_naturality {R : Type} [CommRing R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (φ : K ⟶ L) (m : ℤ) (n : ℕ) (hN : (chainIndex m).f n = 0) :
    (K.extendHomologyIso (chainIndex m) hN).inv ≫
        HomologicalComplex.homologyMap ((HA.regradeFunctor R m).map φ) 0 =
      HomologicalComplex.homologyMap φ n ≫ (L.extendHomologyIso (chainIndex m) hN).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact HomologicalComplex.extendHomologyIso_hom_naturality φ (chainIndex m) hN

/-- Restricting a slice representative gives a representative of the restricted class. -/
theorem rep_restrict (K L : KSet X) (h : L.1 ⊆ K.1) (n : ℕ)
    (hN : (chainIndex (chainShift A)).f n = 0) (c : (sliceChains A R I K).homology n)
    (s : ((partialRel A R I I).obj K).homology 0)
    (hs : ((twistedChains A R I I K).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom
      ((HomologicalComplex.homologyMap (sliceChainMap A R I K) n).hom c) = s) :
    ((twistedChains A R I I L).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom
        ((HomologicalComplex.homologyMap (sliceChainMap A R I L) n).hom
          ((HomologicalComplex.homologyMap (sliceRestrict A R I K L h) n).hom c)) =
      (HA.resH (partialRel A R I I) 0 K L h).hom s := by
  have e1 : HomologicalComplex.homologyMap (sliceRestrict A R I K L h) n ≫
      HomologicalComplex.homologyMap (sliceChainMap A R I L) n =
      HomologicalComplex.homologyMap (sliceChainMap A R I K) n ≫
        HomologicalComplex.homologyMap (twistedRestrict A R I I K L h) n := by
    rw [← HomologicalComplex.homologyMap_comp, slice_square,
      HomologicalComplex.homologyMap_comp]
  have e2 := ext_inv_naturality (twistedRestrict A R I I K L h)
    (chainShift A) n hN
  subst hs
  have e3 := ConcreteCategory.congr_hom e1 c
  have e4 := ConcreteCategory.congr_hom e2
    ((HomologicalComplex.homologyMap (sliceChainMap A R I K) n).hom c)
  exact (congrArg
    ((twistedChains A R I I L).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom
    e3).trans e4.symm

/-- Evaluation at `ω` followed by localisation at a slice point commutes with restriction. -/
theorem point_restrict (K L : KSet X) (h : L.1 ⊆ K.1) (n : ℕ)
    (ω : GA.ObsLine A.lab Finset.univ R) (q : SliceSpace A I)
    (hqK : q ∈ sliceSupport A I K) (hqL : q ∈ sliceSupport A I L)
    (c : (sliceChains A R I K).homology n) :
    (HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct A R I L) ω ≫
          toPoint (sliceSupport A I L) q hqL) n).hom
        ((HomologicalComplex.homologyMap (sliceRestrict A R I K L h) n).hom c) =
      (HomologicalComplex.homologyMap
        (toPoint (sliceSupport A I K) q hqK) n).hom
        ((HomologicalComplex.homologyMap
          (evalChains A.lab Finset.univ _ (sliceChainAct A R I K) ω) n).hom c) := by
  have e : sliceRestrict A R I K L h ≫
      (evalChains A.lab Finset.univ _ (sliceChainAct A R I L) ω ≫
        toPoint (sliceSupport A I L) q hqL) =
      evalChains A.lab Finset.univ _ (sliceChainAct A R I K) ω ≫
        toPoint (sliceSupport A I K) q hqK := by
    rw [← Category.assoc]
    unfold sliceRestrict
    rw [fixedMap_evalChains, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    unfold sliceRawRestrict toPoint
    rw [HA.pairMap_comp]
    exact RelativePartial.pairCongr fun _ => rfl
  have e' := congrArg (fun f => HomologicalComplex.homologyMap f n) e
  simp only [HomologicalComplex.homologyMap_comp] at e'
  have e'' := ConcreteCategory.congr_hom e' c
  rw [HomologicalComplex.homologyMap_comp]
  exact e''

end Restrict

/-! ## Local constancy of classes of a pair -/

section LocalConst

variable {R : Type} [CommRing R] {M : Type} [TopologicalSpace M]

theorem exists_rep (B : Set M) (k : ℕ) (v : (singularPair R B).homology k) :
    ∃ c : singularChain R M k, Rel R B k c ∧ v = cl R B k c := by
  have hsurj : Function.Surjective ((singularPair R B).homologyπ k).hom := by
    rw [← ModuleCat.epi_iff_surjective]
    infer_instance
  obtain ⟨z, hz⟩ := hsurj v
  obtain ⟨c, hc⟩ := pr_surj B k (((singularPair R B).iCycles k).hom z)
  have hb : (singularPair R B).d k ((ComplexShape.down ℕ).next k) (pr R B k c) = 0 := by
    rw [hc]
    exact ConcreteCategory.congr_hom ((singularPair R B).iCycles_d k _) z
  refine ⟨c, hb, ?_⟩
  rw [cl_of hb]
  rw [chainClass_eq (singularPair R B) k (pr R B k c) hb z hc.symm]
  exact hz.symm

variable [T2Space M]

/-- A class of the pair `(M, F)` which vanishes at a point of `M ∖ F` vanishes at all nearby
points of `M ∖ F`. -/
theorem local_vanishing (F : Set M) (k : ℕ) (v : (singularPair R Fᶜ).homology k) (p0 : M)
    (hp0 : p0 ∈ F)
    (h0 : ∀ h : MapsTo (ContinuousMap.id M) Fᶜ ({p0}ᶜ : Set M),
      pm Fᶜ ({p0}ᶜ : Set M) (ContinuousMap.id M) h k v = 0) :
    ∃ W : Set M, IsOpen W ∧ p0 ∈ W ∧ ∀ p ∈ W, p ∈ F →
      ∀ h : MapsTo (ContinuousMap.id M) Fᶜ ({p}ᶜ : Set M),
        pm Fᶜ ({p}ᶜ : Set M) (ContinuousMap.id M) h k v = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_rep (Fᶜ) k v
  have hsub : ∀ p ∈ F, MapsTo (ContinuousMap.id M) Fᶜ ({p}ᶜ : Set M) := fun p hp x hx e => by
    have e' : x = p := e
    exact hx (e' ▸ hp)
  have h1 := pm_cl (R := R) (A := Fᶜ) (B := ({p0}ᶜ : Set M)) (ContinuousMap.id M)
    (hsub p0 hp0) (k := k) hc
  rw [push_id] at h1
  have h2 := h0 (hsub p0 hp0)
  rw [h1.2, cl_eq_zero_iff h1.1] at h2
  obtain ⟨q, hq⟩ := h2
  obtain ⟨C, hC, hCF⟩ : ∃ C : Set M, IsCompact C ∧ p0 ∉ C ∧
      (∀ p : M, p ∉ C → c - bd R k q ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R ({p}ᶜ : Set M) k) := by
    obtain ⟨s, hs⟩ : ∃ s : C(Pt k, M) →₀ R, s = (c - bd R k q : singularChain R M k) :=
      ⟨_, rfl⟩
    have hq' : (s.support : Set C(Pt k, M)) ⊆
        {σ : C(Pt k, M) | range σ ⊆ ({p0}ᶜ : Set M)} := by
      have e : s ∈ Finsupp.supported R R {σ : C(Pt k, M) | range σ ⊆ ({p0}ᶜ : Set M)} := by
        rw [hs]
        exact hq
      exact (Finsupp.mem_supported R s).mp e
    refine ⟨⋃ σ ∈ (s.support : Set C(Pt k, M)), range σ, ?_, ?_, ?_⟩
    · exact s.support.finite_toSet.isCompact_biUnion (fun σ _ => isCompact_range σ.continuous)
    · intro hmem
      obtain ⟨σ, hσ, hx⟩ := mem_iUnion₂.1 hmem
      exact (hq' hσ) hx rfl
    · intro p hp
      have e : s ∈ Finsupp.supported R R {σ : C(Pt k, M) | range σ ⊆ ({p}ᶜ : Set M)} := by
        refine (Finsupp.mem_supported R s).mpr (fun σ hσ x hx h => ?_)
        have e' : x = p := h
        exact hp (mem_iUnion₂.2 ⟨σ, hσ, e' ▸ hx⟩)
      rw [hs] at e
      exact e
  refine ⟨Cᶜ, hC.isClosed.isOpen_compl, hCF.1, fun p hp hpF h => ?_⟩
  have h3 := pm_cl (R := R) (A := Fᶜ) (B := ({p}ᶜ : Set M)) (ContinuousMap.id M) h (k := k) hc
  rw [push_id] at h3
  rw [h3.2, cl_eq_zero_iff h3.1]
  exact ⟨q, hCF.2 p hp⟩

end LocalConst

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont
