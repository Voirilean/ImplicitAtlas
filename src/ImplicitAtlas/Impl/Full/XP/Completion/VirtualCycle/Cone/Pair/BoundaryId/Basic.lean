import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Total
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Sections
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgePointCross
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Excision

/-!
Pardon arXiv:1309.2370v6, Theorem 4.3.4 for `∂X`: the identification
`H⁰_vir(∂X) ≅ i_* o_{∂X}` with its local description (the boundary entry of (4.4.3)).
It is obtained from Theorem 4.3.4 for the boundary atlas, read on `X`.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Injectivity of maps of pairs and of fixed chains -/

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
  ImplicitAtlas.Full.HA.Impl.LocalExcision in
theorem pairMap_injective (R : Type) [CommRing R] {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (S : Set M) (T : Set N) (f : C(M, N)) (hf : Set.MapsTo f S T)
    (hfi : Function.Injective f) (hr : ∀ x, f x ∈ T → x ∈ S) (m : ℕ) :
    Function.Injective ((pairMap R S T f hf).f m) := by
  refine (injective_iff_map_eq_zero ((pairMap R S T f hf).f m).hom).mpr fun z hz => ?_
  obtain ⟨e, rfl⟩ := proj_surjective R S m z
  replace hz := (ImplicitAtlas.Full.VA.PartialPurity.pairMap_proj_apply R S T f hf m e).symm.trans hz
  rw [proj_eq_zero] at hz
  rw [proj_eq_zero]
  let g : C(Pt m, M) → C(Pt m, N) := fun σ => f.comp σ
  have hg : Function.Injective g := fun σ τ h =>
    ContinuousMap.ext fun t => hfi (DFunLike.congr_fun h t)
  have e' : ∀ b : singularChain R M m, push R m f b =
      (Finsupp.mapDomain g (b : C(Pt m, M) →₀ R) : C(Pt m, N) →₀ R) := by
    intro b
    refine chain_induction R m (P := fun b => push R m f b =
      (Finsupp.mapDomain g (b : C(Pt m, M) →₀ R) : C(Pt m, N) →₀ R)) ?_ ?_ ?_ b
    · simp only [map_zero]
      exact (Finsupp.mapDomain_zero (f := g)).symm
    · intro x y hx hy
      simp only [map_add, hx, hy]
      exact (Finsupp.mapDomain_add (f := g) (v₁ := (x : C(Pt m, M) →₀ R))
        (v₂ := (y : C(Pt m, M) →₀ R))).symm
    · intro σ r
      rw [push_single]
      exact (Finsupp.mapDomain_single (f := g) (a := σ) (b := r)).symm
  rw [e'] at hz
  have h' := (Finsupp.mem_supported R _).mp hz
  refine (Finsupp.mem_supported R (e : C(Pt m, M) →₀ R)).mpr fun σ hσ => ?_
  have hmem : g σ ∈ (Finsupp.mapDomain g (e : C(Pt m, M) →₀ R)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
    exact Finsupp.mem_support_iff.mp hσ
  have h'' : Set.range (g σ) ⊆ T := h' hmem
  rintro x ⟨t, rfl⟩
  exact hr _ (h'' ⟨t, rfl⟩)

theorem fixedMap_injective (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)
    (J : Finset ι) (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))
    (D : ChainComplex (ModuleCat.{0} R) ℕ) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (h : ∀ g, ρ g ≫ f = f ≫ σ g) (n : ℕ) (hfree : Nonempty (R ≃ₗ[R] GA.ObsLine L J R))
    (hf : Function.Injective (f.f n)) :
    Function.Injective ((fixedMap R L J C ρ D σ f h).f n) := by
  intro x y hxy
  apply fixedVal_injective R L J C ρ n
  obtain ⟨ℓ⟩ := hfree
  haveI : Module.Free R (Module.Dual R (GA.ObsLine L J R)) :=
    Module.Free.of_equiv ((LinearMap.ringLmapEquivSelf R R R).symm.trans ℓ.dualMap.symm)
  refine Module.Flat.rTensor_preserves_injective_linearMap
    (M := Module.Dual R (GA.ObsLine L J R)) (f.f n).hom hf ?_
  have e1 := fixedMap_val R L J C ρ D σ f h n x
  have e2 := fixedMap_val R L J C ρ D σ f h n y
  exact e1.symm.trans ((congrArg (fixedVal R L J D σ n) hxy).trans e2)

theorem evalChains_natural {R : Type} [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)
    (J : Finset ι) (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L J → (C ⟶ C))
    (D : ChainComplex (ModuleCat.{0} R) ℕ) (σ : GA.Gamma L J → (D ⟶ D)) (f : C ⟶ D)
    (h : ∀ g, ρ g ≫ f = f ≫ σ g) (ω : GA.ObsLine L J R) :
    fixedMap R L J C ρ D σ f h ≫ evalChains L J D σ ω = evalChains L J C ρ ω ≫ f := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (TensorProduct.rid R (D.X n))
      (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
        (fixedVal R L J D σ n (((fixedMap R L J C ρ D σ f h).f n).hom z))) =
    (f.f n).hom ((TensorProduct.rid R (C.X n))
      (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L J R) ω)
        (fixedVal R L J C ρ n z)))
  rw [fixedMap_val]
  generalize fixedVal R L J C ρ n z = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c φ => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-! ### Injectivity of the vertex inclusion -/

section Vertex

open scoped Classical

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S)

theorem vertexInclAux_injective (s : S) (q : ℤ) :
    Function.Injective (HA.vertexInclAux F s q) := by
  have h1 : ∀ (p : ℕ) (a : ℤ) (σ : HA.BarFlag S p),
      Function.Injective (HA.flagIn F p a σ) := fun p a σ x y e => by
    have := congrArg (DirectSum.component R (HA.BarFlag S p)
      (fun τ => ↥((HA.flagValue F τ).X a)) σ) e
    simpa only [HA.flagIn, DirectSum.component.lof_self] using this
  have h2 : ∀ (p : ℕ), Function.Injective (HA.flagSumIn F p q) := fun p x y e => by
    have := congrArg (DirectSum.component R ℕ (fun r => HA.flagColumn F r (q + (r : ℤ))) p) e
    simpa only [HA.flagSumIn, DirectSum.component.lof_self] using this
  have h3 : ∀ {C : ChainComplex (ModuleCat.{0} R) ℕ} {a b : ℕ} (e : a = b),
      Function.Injective (fun x : C.X a => e ▸ x) := by
    intro C a b e
    subst e
    exact fun _ _ h => h
  unfold HA.vertexInclAux
  refine (h2 0).comp ((h1 0 _ _).comp ?_)
  intro x y e
  have key : ∀ {K : CochainComplex (ModuleCat.{0} R) ℤ} {a b : ℤ} (hab : a = b),
      Function.Injective (HA.castX K hab) := by
    intro K a b hab
    subst hab
    exact fun _ _ h => h
  exact key _ e

end Vertex

theorem next_cycle {R : Type} [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : C.X n) (H : ∀ k, n = k + 1 → C.d n k x = 0) :
    C.d n ((ComplexShape.down ℕ).next n) x = 0 := by
  cases n with
  | zero =>
    rw [C.shape 0 _ (by simp)]
    rfl
  | succ k =>
    rw [ChainComplex.next_nat_succ]
    exact H k rfl

theorem eqToHom_mpr {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) (x : N) :
    (eqToHom h).hom (Eq.mpr (congrArg (fun t : ModuleCat.{0} R => ↥t) h) x) = x := by
  subst h
  rfl

theorem mpr_eqToHom {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) (a : M) :
    Eq.mpr (congrArg (fun t : ModuleCat.{0} R => ↥t) h.symm) a = (eqToHom h).hom a := by
  subst h
  rfl

theorem castPt_cancel {Y : Type} [TopologicalSpace Y] (R : Type) [CommRing R] (x : Y) {a b : ℕ}
    (e : a = b) (v : ↥(HA.pointH R x b)) :
    GA.Impl.BoundaryExact.castPt R x e (GA.Impl.BoundaryExact.castPt R x e.symm v) = v := by
  subst e
  rfl

theorem zerothMap_natural {R Y : Type} [CommRing R] [TopologicalSpace Y] {F : HA.KComplex R Y}
    {G : HA.CompactModule R Y}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (K L : KSet Y)
    (h : L.1 ⊆ K.1) :
    HomologicalComplex.homologyMap (F.res K L h) 0 ≫ zerothMap j L =
      zerothMap j K ≫ G.res K L h := by
  have n := congrArg (fun φ => HomologicalComplex.Hom.f φ 0) (j.naturality K L h)
  change ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap (F.res K L h) 0)).f 0 ≫ (j.app L).f 0 =
      (j.app K).f 0 ≫ ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (G.res K L h)).f 0 at n
  rw [HomologicalComplex.single_map_f_self, HomologicalComplex.single_map_f_self] at n
  unfold zerothMap
  have n' := congrArg (fun φ => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((F.obj K).homology 0)).inv ≫ φ ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj L)).hom) n
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at n'
  simp only [Category.assoc]
  exact n'

/-! ### The slice of `∂X` is the slice of the boundary atlas -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

def swapSlice (I : Finset ι) : C(BoundarySliceSpace A I, SliceSpace (dA A) I) :=
  (GA.Impl.BoundaryExact.edgeSwapMap A (GA.boundaryRestrictionValid A) I).prodMap
    (ContinuousMap.id _)

theorem swapSlice_sliceMap (I : Finset ι) (m : BoundarySliceSpace A I) :
    sliceMap (dA A) I (swapSlice A I m) = bdMap A I I (boundarySliceMap A I m) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl rfl))
  funext a
  rfl

theorem swapSlice_mem (I : Finset ι) (K : KSet X) (m : BoundarySliceSpace A I) :
    swapSlice A I m ∈ sliceSupport (dA A) I (bdK A K) ↔ m ∈ boundarySliceSupport A I K := by
  change sliceMap (dA A) I (swapSlice A I m) ∈ VA.supp (dA A) I I (bdK A K) ↔
    boundarySliceMap A I m ∈ boundarySupport A I I K
  rw [swapSlice_sliceMap]
  exact bdMap_mem_supp_iff A I I K (bdK A K) (mem_bdK A K) _

def swapRaw (I : Finset ι) (K : KSet X) :
    HA.singularPair R (boundarySliceSupport A I K)ᶜ ⟶
      HA.singularPair R (sliceSupport (dA A) I (bdK A K))ᶜ :=
  HA.pairMap R _ _ (swapSlice A I) (fun m hm hc => hm ((swapSlice_mem A I K m).mp hc))

theorem swapRaw_equivariant (I : Finset ι) (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    boundarySliceChainAct A R I K g ≫ swapRaw A R I K =
      swapRaw A R I K ≫ sliceChainAct (dA A) R I (bdK A K) g := by
  unfold boundarySliceChainAct swapRaw sliceChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr fun m => Prod.ext
    (DFunLike.congr_fun (GA.Impl.BoundaryExact.edgeSwap_comp A (GA.boundaryRestrictionValid A) I
      (GA.gammaRes A.lab (Finset.subset_univ I) g)) m.1).symm rfl

def swapChains (I : Finset ι) (K : KSet X) :
    boundarySliceChains A R I K ⟶ sliceChains (dA A) R I (bdK A K) :=
  fixedMap R A.lab Finset.univ _ (boundarySliceChainAct A R I K) _
    (sliceChainAct (dA A) R I (bdK A K)) (swapRaw A R I K) (swapRaw_equivariant A R I K)

theorem slice_square (I : Finset ι) (K : KSet X) :
    boundarySliceChainMap A R I K ≫ chainFwd A R I I K (bdK A K) (mem_bdK A K) =
      swapChains A R I K ≫ sliceChainMap (dA A) R I (bdK A K) := by
  unfold boundarySliceChainMap chainFwd swapChains sliceChainMap
  refine (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).symm)
  apply VA.RelativePartial.fixedCongr
  unfold boundarySliceRawMap fwdRaw swapRaw sliceRawMap
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr fun m => (swapSlice_sliceMap A I m).symm

theorem sliceMap_injective (I : Finset ι) : Function.Injective (sliceMap A I) := by
  intro a b hab
  have h1 : a.1.val = b.1.val := congrArg (fun p : ↥(deform A I I) => p.val.2.2) hab
  have h2 : sliceVec A I a.1 a.2 = sliceVec A I b.1 b.2 :=
    congrArg (fun p : ↥(deform A I I) => p.val.1) hab
  refine Prod.ext (Subtype.ext h1) (funext fun i => ?_)
  have hi : i.val ∉ I := (Finset.mem_sdiff.mp i.property).2
  have h3 := congrFun h2 ⟨i.val, Finset.mem_univ _⟩
  simp only [sliceVec, dif_neg hi] at h3
  exact h3

theorem sliceMap_reflect (I : Finset ι) (K : KSet X) (m : SliceSpace A I)
    (hm : sliceMap A I m ∈ (VA.supp A I I K)ᶜ) : m ∈ (sliceSupport A I K)ᶜ := hm

theorem sliceChainMap_injective (I : Finset ι) (K : KSet X) (n : ℕ) :
    Function.Injective ((sliceChainMap A R I K).f n) :=
  fixedMap_injective R _ _ _ _ _ _ _ _ n
    ((GA.Impl.LineRank.lineRanks ι X d A R).1 Finset.univ)
    (pairMap_injective R _ _ (sliceMap A I) _ (sliceMap_injective A I)
      (sliceMap_reflect A I K) n)

/-! ### The identification -/

theorem proved : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
    GA.LocallyOrientable A →
    ∀ (u : GA.NormalProductLaws A R),
    ∃ (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd))),
      IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb hlo u
  have ucross : GA.NormalProductLaws (dA A) R :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      ι ↥A.boundary (d - 1) (dA A) R
  obtain ⟨j, hj⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.atlas_identification
    (dA A) R h Obd (dA_locallyOrientable A hlo) ucross eb heb).1.exists
  let ψ : ∀ K : KSet X, ((virtualBoundary A R h).obj K).homology 0 ⟶
      (boundarySections A R Obd).obj K := fun K =>
    HomologicalComplex.homologyMap (bdIso A R h K).hom 0 ≫ zerothMap j (bdK A K) ≫
      HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1 ≫
      (pre A Obd.openModule K.1).symm.toModuleIso.hom
  have hψ : ∀ (K L : KSet X) (hKL : L.1 ⊆ K.1),
      HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0 ≫ ψ L =
        ψ K ≫ (boundarySections A R Obd).res K L hKL := by
    intro K L hKL
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have s1 : (HomologicalComplex.homologyMap (bdIso A R h L).hom 0).hom
          ((HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0).hom a) =
        (HomologicalComplex.homologyMap
          ((virtualRel (dA A) R h).res (bdK A K) (bdK A L) (bdK_mono A hKL)) 0).hom
          ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom a) := by
      have e0 := congrArg (fun φ => HomologicalComplex.homologyMap φ 0) (bdIso_res A R h K L hKL)
      simp only [HomologicalComplex.homologyMap_comp] at e0
      exact hom_eq_apply e0 a
    have s2 : ∀ b, (zerothMap j (bdK A L)).hom ((HomologicalComplex.homologyMap
          ((virtualRel (dA A) R h).res (bdK A K) (bdK A L) (bdK_mono A hKL)) 0).hom b) =
        (HA.aroundRes (vanishingOpen Obd (dA A).boundary) (bdK_mono A hKL)).hom
          ((zerothMap j (bdK A K)).hom b) := fun b =>
      hom_eq_apply (zerothMap_natural j (bdK A K) (bdK A L) (bdK_mono A hKL)) b
    have s3 : ∀ t, (HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A L).1).hom
          ((HA.aroundRes (vanishingOpen Obd ∅) (bdK_mono A hKL)).hom t) =
        (HA.aroundRes Obd.openModule (bdK_mono A hKL)).hom
          ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom t) := fun t =>
      hom_eq_apply (HA.aroundRes_stalkMap (vanishingIncl Obd ∅) (bdK_mono A hKL)) t
    have s4 := fun t => pre_symm_res A Obd.openModule (S := K.1) (T := L.1) hKL t
    change (pre A Obd.openModule L.1).symm
          ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A L).1).hom
            ((zerothMap j (bdK A L)).hom
              ((HomologicalComplex.homologyMap (bdIso A R h L).hom 0).hom
                ((HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0).hom
                  a)))) =
        (HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule) hKL).hom
          ((pre A Obd.openModule K.1).symm
            ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom
              ((zerothMap j (bdK A K)).hom
                ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom a))))
    rw [s1, s2]
    exact (congrArg (pre A Obd.openModule L.1).symm (s3 _)).trans (s4 _).symm
  let jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) :=
    { app := fun K => (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ K)
      naturality := fun K L hKL => by
        change (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
              (HomologicalComplex.homologyMap ((virtualBoundary A R h).res K L hKL) 0) ≫
            (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ L) =
          (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ K) ≫
            (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
              ((boundarySections A R Obd).res K L hKL)
        rw [← Functor.map_comp, ← Functor.map_comp, hψ] }
  have hjb : ∀ K : KSet X, zerothMap jb K = ψ K := by
    intro K
    unfold zerothMap
    change _ ≫ ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map (ψ K)).f 0
      ≫ _ = ψ K
    rw [HomologicalComplex.single_map_f_self]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨jb, fun K => ?_, ?_⟩
  · rw [hjb]
    have b1 : Function.Bijective (HomologicalComplex.homologyMap (bdIso A R h K).hom 0) :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).mapIso
        (bdIso A R h K)).toLinearEquiv.bijective
    have b2 : Function.Bijective (zerothMap j (bdK A K)) := hj.1 (bdK A K)
    have b3 : Function.Bijective (HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1) :=
      vanishingIncl_empty_bijective Obd (bdK A K).1
    have b4 : Function.Bijective (pre A Obd.openModule K.1).symm :=
      (pre A Obd.openModule K.1).symm.bijective
    exact b4.comp (b3.comp (b2.comp b1))
  intro I K M hM z a hz x hx y p hM' w v ζ a' haa hζ
  subst hM'
  have haa' : a = a' := eq_of_heq haa
  rw [← haa'] at hζ
  have hN : (chainIndex (chainShift (dA A))).f
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 0 := by
    have h1 : d + (GA.dimE A.lab Finset.univ : ℤ) -
        ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 1 := hM
    change d - 1 + (GA.dimE A.lab Finset.univ : ℤ) -
      ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0
    omega
  let N : ℕ := GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)
  -- the chain over `∂X` as a chain of the boundary atlas
  let σa := ((swapChains A R I K).f N).hom a
  let W := ((sliceChainMap (dA A) R I (bdK A K)).f N).hom σa
  have hW : ((chainFwd A R I I K (bdK A K) (mem_bdK A K)).f N).hom
      (((boundarySliceChainMap A R I K).f N).hom a) = W :=
    hom_eq_apply (congrArg (fun φ => HomologicalComplex.Hom.f φ N) (slice_square A R I K)) a
  let X0 : ((boundaryK A R I I).obj K).X 1 :=
    ((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
      (((boundarySliceChainMap A R I K).f N).hom a)
  let Y : ((partialRel (dA A) R I I).obj (bdK A K)).X 0 :=
    ((twistedChains (dA A) R I I (bdK A K)).extendXIso (chainIndex (chainShift (dA A))) hN).inv.hom
      W
  have hsh : shF A R I I K (bdK A K) (mem_bdK A K) 0 1 rfl X0 = Y := by
    refine (regradeShift_eq _ _ _ 1 0 _ N hM X0).trans ?_
    have h0 : ((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).hom.hom X0 =
        ((boundarySliceChainMap A R I K).f N).hom a :=
      hom_eq_apply (Iso.inv_hom_id _) _
    exact congrArg ((twistedChains (dA A) R I I (bdK A K)).extendXIso
      (chainIndex (chainShift (dA A))) hN).inv.hom ((congrArg _ h0).trans hW)
  let z' := (HomologicalComplex.cyclesMap (bdIso A R h K).hom 0).hom z
  have hz' : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom z' =
      HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Y := by
    have h0 : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom z' =
        fwd A R h K 0 ((((virtualBoundary A R h).obj K).iCycles 0).hom z) :=
      hom_eq_apply (HomologicalComplex.cyclesMap_i (bdIso A R h K).hom 0) z
    have h2 := eq_of_heq hz
    have h1 : (((virtualBoundary A R h).obj K).iCycles 0).hom z =
        HA.vertexInclAux (bdDiagram A R h K) I (0 + 1) X0 := h2
    rw [h0, h1, fwd_vertex]
    exact congrArg (HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0) hsh
  have hdY : (((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom Y = 0 := by
    have h0 : (((virtualRel (dA A) R h).obj (bdK A K)).d 0 1).hom
        ((((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom z') = 0 :=
      hom_eq_apply (HomologicalComplex.iCycles_d ((virtualRel (dA A) R h).obj (bdK A K)) 0 1) z'
    have h1 := hom_eq_apply
      ((HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I).comm 0 1) Y
    have h2 : (((virtualRel (dA A) R h).obj (bdK A K)).d 0 1).hom
          (HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0 Y) =
        HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 1
          ((((partialRel (dA A) R I I).obj (bdK A K)).d 0 1).hom Y) := h1
    rw [hz', h2] at h0
    exact vertexInclAux_injective (relDiagram (dA A) R h (bdK A K)) I 1
      (h0.trans (map_zero _).symm)
  have hd : (sliceChains (dA A) R I (bdK A K)).d N ((ComplexShape.down ℕ).next N) σa = 0 := by
    refine next_cycle _ N σa fun k hk => ?_
    have hk1 : (chainIndex (chainShift (dA A))).f k = 1 := by
      have h1 : (d - 1 + (GA.dimE A.lab Finset.univ : ℤ)) - (N : ℤ) = 0 := hN
      change d - 1 + (GA.dimE A.lab Finset.univ : ℤ) - (k : ℤ) = 1
      omega
    have h2 : (((twistedChains (dA A) R I I (bdK A K)).d N k).hom W) = 0 := by
      have e1 := HomologicalComplex.extend_d_eq (twistedChains (dA A) R I I (bdK A K))
        (chainIndex (chainShift (dA A))) hN hk1
      have e2 := (hom_eq_apply e1 Y).symm.trans hdY
      have e3 : ((twistedChains (dA A) R I I (bdK A K)).extendXIso
            (chainIndex (chainShift (dA A))) hN).hom.hom Y = W :=
        hom_eq_apply (Iso.inv_hom_id _) W
      have e4 : ((twistedChains (dA A) R I I (bdK A K)).extendXIso
            (chainIndex (chainShift (dA A))) hk1).inv.hom
          (((twistedChains (dA A) R I I (bdK A K)).d N k).hom W) = 0 := by
        rw [← e3]
        exact e2
      have e5 := congrArg ((twistedChains (dA A) R I I (bdK A K)).extendXIso
        (chainIndex (chainShift (dA A))) hk1).hom.hom e4
      rw [map_zero] at e5
      exact (hom_eq_apply (Iso.inv_hom_id _) _).symm.trans e5
    have h3 : ((sliceChainMap (dA A) R I (bdK A K)).f k).hom
        (((sliceChains (dA A) R I (bdK A K)).d N k).hom σa) = 0 :=
      (hom_eq_apply ((sliceChainMap (dA A) R I (bdK A K)).comm N k) σa).symm.trans h2
    exact sliceChainMap_injective (dA A) R I (bdK A K) k (h3.trans (map_zero _).symm)
  obtain ⟨zc, hzc0⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
    (sliceChains (dA A) R I (bdK A K)) N σa hd
  have hzc : ((sliceChains (dA A) R I (bdK A K)).iCycles N).hom zc = σa := hzc0
  let c := ((sliceChains (dA A) R I (bdK A K)).homologyπ N).hom zc
  -- the vertex class of `c` is the class of `z`
  have hclass : (relVertexClass (dA A) R h I (bdK A K) N hN).hom
        ((HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N).hom c) =
      (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom z' := by
    let w0 := (HomologicalComplex.cyclesMap (sliceChainMap (dA A) R I (bdK A K)) N).hom zc
    have c1 : (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N).hom c =
        ((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w0 :=
      hom_eq_apply (HomologicalComplex.homologyπ_naturality
        (sliceChainMap (dA A) R I (bdK A K)) N) zc
    have hw0 : ((twistedChains (dA A) R I I (bdK A K)).iCycles N).hom w0 = W :=
      (hom_eq_apply (HomologicalComplex.cyclesMap_i
        (sliceChainMap (dA A) R I (bdK A K)) N) zc).trans
          (congrArg ((sliceChainMap (dA A) R I (bdK A K)).f N).hom hzc)
    let c1' := ((twistedChains (dA A) R I I (bdK A K)).extendCyclesIso
      (chainIndex (chainShift (dA A))) hN).inv.hom w0
    have c2 : ((twistedChains (dA A) R I I (bdK A K)).extendHomologyIso
          (chainIndex (chainShift (dA A))) hN).inv.hom
          (((twistedChains (dA A) R I I (bdK A K)).homologyπ N).hom w0) =
        ((((partialRel (dA A) R I I).obj (bdK A K))).homologyπ 0).hom c1' :=
      hom_eq_apply (HomologicalComplex.homologyπ_extendHomologyIso_inv
        (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w0
    have c3 : (HomologicalComplex.cyclesMap
        (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c1' = z' := by
      apply (ModuleCat.mono_iff_injective
        (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0)).mp inferInstance
      have d1 : (((virtualRel (dA A) R h).obj (bdK A K)).iCycles 0).hom
            ((HomologicalComplex.cyclesMap
              (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c1') =
          HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0
            ((((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom c1') :=
        hom_eq_apply (HomologicalComplex.cyclesMap_i
          (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0) c1'
      have d2 : (((partialRel (dA A) R I I).obj (bdK A K)).iCycles 0).hom c1' = Y :=
        (hom_eq_apply (HomologicalComplex.extendCyclesIso_inv_iCycles
          (twistedChains (dA A) R I I (bdK A K)) (chainIndex (chainShift (dA A))) hN) w0).trans
          (congrArg _ hw0)
      rw [d1, d2, hz']
    have c4 : (HomologicalComplex.homologyMap
          (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom
          ((((partialRel (dA A) R I I).obj (bdK A K)).homologyπ 0).hom c1') =
        (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom
          ((HomologicalComplex.cyclesMap
            (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c1') :=
      hom_eq_apply (HomologicalComplex.homologyπ_naturality
        (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0) c1'
    rw [c1]
    exact (congrArg (HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram (dA A) R h (bdK A K)) I) 0).hom c2).trans
      (c4.trans (congrArg _ c3))
  -- the value of `jb` is the value of `j`
  have hval : boundaryValueAt A R Obd K x hx (zerothMap jb K
        ((((virtualBoundary A R h).obj K).homologyπ 0).hom z)) =
      valueAt Obd (dA A).boundary (bdK A K) x hx (zerothMap j (bdK A K)
        (relVertexClass (dA A) R h I (bdK A K) N hN
          (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N c))) := by
    have v1 : (HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom
          ((((virtualBoundary A R h).obj K).homologyπ 0).hom z) =
        (((virtualRel (dA A) R h).obj (bdK A K)).homologyπ 0).hom z' :=
      hom_eq_apply (HomologicalComplex.homologyπ_naturality (bdIso A R h K).hom 0) z
    rw [hjb]
    change GA.boundaryDirectIso A Obd x
        ((HA.aroundRes (HA.directOpen (GA.boundaryInclusion A) Obd.openModule)
          (Set.singleton_subset_iff.mpr hx)).hom
          ((pre A Obd.openModule K.1).symm
            ((HA.aroundStalkMap (vanishingIncl Obd ∅) (bdK A K).1).hom
              ((zerothMap j (bdK A K)).hom
                ((HomologicalComplex.homologyMap (bdIso A R h K).hom 0).hom
                  ((((virtualBoundary A R h).obj K).homologyπ 0).hom z)))))) =
      (HA.aroundStalkMap (vanishingIncl Obd ∅) {x}).hom
        ((HA.aroundRes (vanishingOpen Obd ∅) (Set.singleton_subset_iff.mpr hx)).hom
          ((zerothMap j (bdK A K)).hom
            ((relVertexClass (dA A) R h I (bdK A K) N hN).hom
              ((HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K)) N).hom c))))
    rw [v1, hclass, boundaryDirectIso_pre A Obd K.1 x hx, LinearEquiv.apply_symm_apply]
    exact (hom_eq_apply (HA.aroundRes_stalkMap (vanishingIncl Obd ∅)
      (show ({x} : Set ↥A.boundary) ⊆ (bdK A K).1 from Set.singleton_subset_iff.mpr hx)) _).symm
  -- the local formula for the boundary atlas
  let y' : (dA A).Regular I :=
    GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I y
  have p' : GA.Foot (dA A).transitions ∅ I y'.val ((dA A).base x) :=
    (GA.foot_boundary_iff A (I := ∅) (J := I) y'.val ((dA A).base x)).mpr p
  have hy' : y'.val ∉ (dA A).charts.bd I := fun h0 => h0
  have H : ∀ (n : ℕ) (en : GA.regDim (dA A) I = n)
      (hn : (chainIndex (chainShift (dA A))).f (n + GA.dimE A.lab (Finset.univ \ I)) = 0)
      (c' : (sliceChains (dA A) R I (bdK A K)).homology (n + GA.dimE A.lab (Finset.univ \ I))),
      HomologicalComplex.homologyMap
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p'))
          (n + GA.dimE A.lab (Finset.univ \ I)) c' =
        HA.pointCross R u.leibniz y' (0 : GA.E A.lab (Finset.univ \ I)) n
          (GA.dimE A.lab (Finset.univ \ I))
          (GA.Impl.BoundaryExact.castPt R y' en
            ((eqToHom (GA.chartLine_of_not_bd (dA A) I y' hy' R)).hom
              (eb I x y' p' (valueAt Obd (dA A).boundary (bdK A K) x hx
                (zerothMap j (bdK A K) (relVertexClass (dA A) R h I (bdK A K)
                  (n + GA.dimE A.lab (Finset.univ \ I)) hn
                  (HomologicalComplex.homologyMap (sliceChainMap (dA A) R I (bdK A K))
                    (n + GA.dimE A.lab (Finset.univ \ I)) c')))) w)) ⊗ₜ[R] v) := by
    intro n en
    subst en
    intro hn c'
    exact hj.2 I (bdK A K) x hx y' p' hy' hn c' w v
  have H' := H (GA.regDim A I - 1)
    (GA.Impl.BoundaryExact.regDim_boundaryAtlas A (GA.boundaryRestrictionValid A) I) hN c
  rw [← hval] at H'
  let s := boundaryValueAt A R Obd K x hx (zerothMap jb K
    ((((virtualBoundary A R h).obj K).homologyπ 0).hom z))
  let t := (GA.boundaryFiber A hb O Obd e he eb heb x).symm s
  have hfib : eb I x y' p' s w =
      GA.Impl.BoundaryExact.edgeLine A (GA.boundaryRestrictionValid A) R I y'
        (e I x.val y.val p t w) := by
    have h0 : GA.boundaryFiber A hb O Obd e he eb heb x t = s := LinearEquiv.apply_symm_apply _ _
    rw [GA.boundaryFiber_chart A hb O Obd e he eb heb x I y' p'] at h0
    rw [← h0]
    change (eb I x y' p') ((eb I x y' p').symm _) w = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let g := (eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom (e I x.val y.val p t w)
  have hcast : GA.Impl.BoundaryExact.castPt R y'
        (GA.Impl.BoundaryExact.regDim_boundaryAtlas A (GA.boundaryRestrictionValid A) I)
        ((eqToHom (GA.chartLine_of_not_bd (dA A) I y' hy' R)).hom (eb I x y' p' s w)) =
      HA.pointHomeomorph R
        (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I) y
        (GA.regDim A I - 1) g := by
    rw [hfib, GA.Impl.BoundaryExact.edgeLine_apply]
    refine (congrArg (GA.Impl.BoundaryExact.castPt R y' _) (eqToHom_mpr _ _)).trans ?_
    refine (castPt_cancel R y' _ _).trans ?_
    exact congrArg (HA.pointHomeomorph R
      (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I) y
      (GA.regDim A I - 1)) (mpr_eqToHom (GA.chartLine_of_bd A I y.val y.property R) _)
  rw [hcast] at H'
  -- compare the two local classes
  have hcross := ImplicitAtlas.Full.GA.Impl.BoundaryExact.crossLeftHomeomorph R u.leibniz
    (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I) y
    (0 : GA.E A.lab (Finset.univ \ I)) (GA.regDim A I - 1)
    (GA.dimE A.lab (Finset.univ \ I)) g v
  let Φ := (GA.Impl.BoundaryExact.edgeSwap A (GA.boundaryRestrictionValid A) I).prodCongr
    (Homeomorph.refl (GA.E A.lab (Finset.univ \ I)))
  have hLHS : HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x hx y' p')) N c =
      HA.pointHomeomorph R Φ (y, (0 : GA.E A.lab (Finset.univ \ I))) N
        (((boundarySlicePair A R I y).homologyπ N).hom ζ) := by
    let swapPair : boundarySlicePair A R I y ⟶
        slicePair (dA A) R I y' :=
      HA.pairMap R _ _ ⟨Φ, Φ.continuous⟩ (fun m hm hc => hm (Φ.injective hc))
    have hsq : swapChains A R I K ≫
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p')) =
        (evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
          toPoint (boundarySliceSupport A I K) (y, 0)
            (boundarySlice_point_mem A I K x.val hx y p)) ≫ swapPair := by
      have e1 : swapChains A R I K ≫
            evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) =
          evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) (obsCross A R u I w v) ≫
            swapRaw A R I K :=
        evalChains_natural _ _ _ _ _ _ _ _ _
      have e2 : swapRaw A R I K ≫ toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p') =
          toPoint (boundarySliceSupport A I K) (y, 0)
            (boundarySlice_point_mem A I K x.val hx y p) ≫ swapPair := by
        dsimp only [swapPair]
        unfold swapRaw toPoint
        rw [HA.pairMap_comp, HA.pairMap_comp]
        exact VA.RelativePartial.pairCongr fun m => rfl
      rw [← Category.assoc, e1, Category.assoc, e2, ← Category.assoc]
    have l1 : (HomologicalComplex.cyclesMap
          (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
              (obsCross A R u I w v) ≫
            toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
              (slice_point_mem (dA A) I (bdK A K) x hx y' p')) N).hom zc =
        (HomologicalComplex.cyclesMap swapPair N).hom ζ := by
      apply (ModuleCat.mono_iff_injective ((slicePair (dA A) R I y').iCycles N)).mp inferInstance
      refine (hom_eq_apply (HomologicalComplex.cyclesMap_i _ N) zc).trans ?_
      refine Eq.trans ?_ (hom_eq_apply (HomologicalComplex.cyclesMap_i swapPair N) ζ).symm
      refine (congrArg ((evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
            (slice_point_mem (dA A) I (bdK A K) x hx y' p')).f N).hom hzc).trans ?_
      refine (hom_eq_apply (congrArg (fun φ => HomologicalComplex.Hom.f φ N) hsq) a).trans ?_
      exact congrArg (swapPair.f N).hom hζ.symm
    have l2 := hom_eq_apply (HomologicalComplex.homologyπ_naturality
      (evalChains A.lab Finset.univ _ (sliceChainAct (dA A) R I (bdK A K))
          (obsCross A R u I w v) ≫
        toPoint (sliceSupport (dA A) I (bdK A K)) (y', 0)
          (slice_point_mem (dA A) I (bdK A K) x hx y' p')) N) zc
    have l3 := hom_eq_apply (HomologicalComplex.homologyπ_naturality swapPair N) ζ
    exact l2.trans ((congrArg ((slicePair (dA A) R I y').homologyπ N).hom l1).trans l3.symm)
  apply (HA.pointHomeomorph R Φ (y, (0 : GA.E A.lab (Finset.univ \ I))) N).injective
  exact hLHS.symm.trans (H'.trans hcross.symm)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
end
