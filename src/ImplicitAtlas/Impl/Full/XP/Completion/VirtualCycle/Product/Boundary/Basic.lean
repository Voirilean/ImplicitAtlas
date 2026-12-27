import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.Cone

/-!
# The absolute and boundary versions of the exterior product (Pardon (6.3.3))

The twisted shuffle formula (6.3.2) shows that a product of a boundary chain with a chain is a
boundary chain of the product atlas.  Hence (6.3.2) lifts along the boundary arrows, the lifts give
the product on the boundary diagrams and on the mapping cones, and the Eilenberg–Zilber arrow gives
the products on the virtual complexes.
-/

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced
  (tensorHom ezArrow_natural weight_product tensorMap_smul relHom)

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Twisted chains -/

section Twisted

variable {R : Type} [CommRing R] {ν : Type} [DecidableEq ν]

theorem zero_of_isZero {M : ModuleCat.{0} R} (h : Limits.IsZero M) (x : M) : x = 0 :=
  congrArg (fun f : M ⟶ M => f x) (h.eq_of_src (𝟙 M) 0)

theorem iso_inv_hom {M N : ModuleCat.{0} R} (α : M ≅ N) (x : M) : α.inv (α.hom x) = x :=
  congrArg (fun f : M ⟶ M => f x) α.hom_inv_id

theorem iso_hom_inv {M N : ModuleCat.{0} R} (α : M ≅ N) (y : N) : α.hom (α.inv y) = y :=
  congrArg (fun f : N ⟶ N => f y) α.inv_hom_id

theorem map_dual_injective (L : GA.Labels.{0,0} ν) (J : Finset ν) {M N : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f
      (LinearMap.id (M := Module.Dual R (GA.ObsLine L J R)))) := by
  obtain ⟨ℓ⟩ := ImplicitAtlas.Full.VA.PartialPurity.obsLine_free L J R
  have : Module.Free R (Module.Dual R (GA.ObsLine L J R)) :=
    Module.Free.of_equiv ((LinearMap.ringLmapEquivSelf R R R).symm.trans ℓ.dualMap)
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (M := Module.Dual R (GA.ObsLine L J R)) f hf

/-- The product of `pairMap`ped chains is the `pairMap` of the product of the chains. -/
theorem shuffle_factor {XA XB XP SA SB SP : Type} [TopologicalSpace XA] [TopologicalSpace XB]
    [TopologicalSpace XP] [TopologicalSpace SA] [TopologicalSpace SB] [TopologicalSpace SP]
    (U : Set XA) (V : Set XB) (W : Set XP) (U' : Set SA) (V' : Set SB) (W' : Set SP)
    (i : C(SA, XA)) (hi : Set.MapsTo i U' U) (j : C(SB, XB)) (hj : Set.MapsTo j V' V)
    (k : C(SP, XP)) (hk : Set.MapsTo k W' W)
    (ψ : C(XA × XB, XP)) (hψ : Set.MapsTo ψ (HA.relativeShuffleSet U V) W)
    (ψ' : C(SA × SB, SP)) (hψ' : Set.MapsTo ψ' (HA.relativeShuffleSet U' V') W')
    (h : ∀ z, k (ψ' z) = ψ (i z.1, j z.2))
    {D₁ D₂ D : Type} [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
    [AddCommGroup D] [Module R D] (g : D₁ →ₗ[R] D₂ →ₗ[R] D) (p q : ℕ)
    (a : (HA.singularPair R U').X p ⊗[R] D₁) (b : (HA.singularPair R V').X q ⊗[R] D₂) :
    TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f (p + q)).hom' LinearMap.id
        (TwistedShuffle.tensorPair (HA.relativeShuffle R U V p q) g
          (TensorProduct.map ((HA.pairMap R U' U i hi).f p).hom' LinearMap.id a)
          (TensorProduct.map ((HA.pairMap R V' V j hj).f q).hom' LinearMap.id b)) =
      TensorProduct.map ((HA.pairMap R W' W k hk).f (p + q)).hom' LinearMap.id
        (TensorProduct.map ((HA.pairMap R _ _ ψ' hψ').f (p + q)).hom' LinearMap.id
          (TwistedShuffle.tensorPair (HA.relativeShuffle R U' V' p q) g a b)) := by
  have h₁ : ∀ (x : (HA.singularPair R U').X p) (y : (HA.singularPair R V').X q),
      ((HA.pairMap R _ _ (i.prodMap j) (HA.relativeShuffleSet_mapsTo i j hi hj)).f (p + q)).hom'
          (HA.relativeShuffle R U' V' p q x y) =
        HA.relativeShuffle R U V p q (((HA.pairMap R U' U i hi).f p).hom' x)
          (((HA.pairMap R V' V j hj).f q).hom' y) := fun x y =>
    adjoin_pairMap_shuffle R U' V' U V i j hi hj p q x y
  have h₂ := TwistedShuffle.tensorPair_map (HA.relativeShuffle R U' V' p q) g
    (HA.relativeShuffle R U V p q) g
    ((HA.pairMap R U' U i hi).f p).hom' LinearMap.id
    ((HA.pairMap R V' V j hj).f q).hom' LinearMap.id
    ((HA.pairMap R _ _ (i.prodMap j) (HA.relativeShuffleSet_mapsTo i j hi hj)).f (p + q)).hom'
    LinearMap.id h₁ (fun _ _ => rfl) a b
  rw [← h₂]
  have h₃ : HA.pairMap R _ _ (i.prodMap j) (HA.relativeShuffleSet_mapsTo i j hi hj) ≫
        HA.pairMap R _ _ ψ hψ =
      HA.pairMap R _ _ ψ' hψ' ≫ HA.pairMap R W' W k hk := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun z => (h z).symm
  have h₄ : ((HA.pairMap R _ _ ψ hψ).f (p + q)).hom' ∘ₗ
        ((HA.pairMap R _ _ (i.prodMap j)
          (HA.relativeShuffleSet_mapsTo i j hi hj)).f (p + q)).hom' =
      ((HA.pairMap R W' W k hk).f (p + q)).hom' ∘ₗ ((HA.pairMap R _ _ ψ' hψ').f (p + q)).hom' :=
    congrArg (fun m => (m.f (p + q)).hom') h₃
  have h₅ : TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f (p + q)).hom'
          (LinearMap.id (M := D)) ∘ₗ
        TensorProduct.map ((HA.pairMap R _ _ (i.prodMap j)
          (HA.relativeShuffleSet_mapsTo i j hi hj)).f (p + q)).hom' LinearMap.id =
      TensorProduct.map ((HA.pairMap R W' W k hk).f (p + q)).hom' LinearMap.id ∘ₗ
        TensorProduct.map ((HA.pairMap R _ _ ψ' hψ').f (p + q)).hom' LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, h₄]
  exact LinearMap.congr_fun h₅ _

theorem map_pairMap_id {XA D : Type} [TopologicalSpace XA] [AddCommGroup D] [Module R D]
    (S : Set XA) (h : Set.MapsTo (ContinuousMap.id XA) S S) (q : ℕ)
    (b : (HA.singularPair R S).X q ⊗[R] D) :
    TensorProduct.map ((HA.pairMap R S S (ContinuousMap.id XA) h).f q).hom' LinearMap.id b = b := by
  rw [HA.pairMap_id R S h]
  exact LinearMap.congr_fun TensorProduct.map_id b

theorem regrade_map_inv (m : ℤ) {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) (p : ℕ)
    (x : K.X p) :
    ((HA.regradeFunctor R m).map φ).f (m - (p : ℤ)) ((HA.regradeIso R m K p).inv x) =
      (HA.regradeIso R m L p).inv (φ.f p x) := by
  change (HomologicalComplex.extendMap φ (ImplicitAtlas.chainIndex m)).f (m - (p : ℤ))
    ((HA.regradeIso R m K p).inv x) = _
  rw [HomologicalComplex.extendMap_f φ (ImplicitAtlas.chainIndex m) (i := p)
    (i' := m - (p : ℤ)) rfl]
  change (HA.regradeIso R m L p).inv
      (φ.f p ((HA.regradeIso R m K p).hom ((HA.regradeIso R m K p).inv x))) = _
  rw [iso_hom_inv]

end Twisted

/-! ### The boundary chains of a product -/

section Geometric

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (R : Type) [CommRing R]
  (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))

theorem boundaryArrow_inv (I J : Finset ι) (K : KSet X) (p : ℕ)
    (x : (boundaryChains A R I J K).X p) :
    ((boundaryArrow A R I J).app K).f (d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ))
        ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
          (boundaryChains A R I J K) p).inv x) =
      (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I J K) p).inv
        ((boundaryChainIncl A R I J K).f p x) :=
  regrade_map_inv _ (boundaryChainIncl A R I J K) p x

theorem rawBoundaryIncl_injective (I J : Finset ι) (K : KSet X) (p : ℕ) :
    Function.Injective ((rawBoundaryIncl A R I J K).f p) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.pairMap_injective R
    (boundarySupport A I J K)ᶜ (supp A I J K)ᶜ ⟨Subtype.val, continuous_subtype_val⟩
    (fun _ hx => hx) Subtype.val_injective (fun _ h => h) p

theorem boundaryArrow_injective (I J : Finset ι) (K : KSet X) (n : ℤ) :
    Function.Injective (((boundaryArrow A R I J).app K).f n) := by
  intro x y h
  by_cases hn : d + (GA.dimE A.lab Finset.univ : ℤ) < n
  · rw [zero_of_isZero (boundaryK_zero A R I J K n hn) x,
      zero_of_isZero (boundaryK_zero A R I J K n hn) y]
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, n = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ) :=
      ⟨(d + (GA.dimE A.lab Finset.univ : ℤ) - n).toNat, by omega⟩
    obtain ⟨x, rfl⟩ : ∃ x₀, x = (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
        (boundaryChains A R I J K) p).inv x₀ := ⟨_, (iso_inv_hom _ x).symm⟩
    obtain ⟨y, rfl⟩ : ∃ y₀, y = (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
        (boundaryChains A R I J K) p).inv y₀ := ⟨_, (iso_inv_hom _ y).symm⟩
    rw [boundaryArrow_inv, boundaryArrow_inv] at h
    refine congrArg _ ?_
    have h' := congrArg (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (twistedChains A R I J K) p).hom h
    rw [iso_hom_inv, iso_hom_inv] at h'
    exact ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.fixedMap_injective
      R A.lab Finset.univ _ (boundaryChainAct A R I J K) _ (deformChainAct A R I J K)
      (rawBoundaryIncl A R I J K) (rawBoundaryIncl_equivariant A R I J K) p
      ((ImplicitAtlas.Full.VA.PartialPurity.obsLine_free A.lab Finset.univ R).map fun ℓ => ℓ.symm)
      (rawBoundaryIncl_injective A R I J K p) h'

/-- A fixed chain whose underlying tensor is a boundary chain is a fixed boundary chain. -/
theorem lift_fixed (I J : Finset ι) (K : KSet X) (n : ℕ) (z : (twistedChains A R I J K).X n)
    (w : (HA.singularPair R (boundarySupport A I J K)ᶜ).X n ⊗[R]
      Module.Dual R (GA.ObsLine A.lab Finset.univ R))
    (h : fixedVal R A.lab Finset.univ _ (deformChainAct A R I J K) n z =
      TensorProduct.map ((rawBoundaryIncl A R I J K).f n).hom LinearMap.id w) :
    ∃ u : (boundaryChains A R I J K).X n, (boundaryChainIncl A R I J K).f n u = z := by
  have hinj := map_dual_injective (R := R) A.lab Finset.univ _
    (rawBoundaryIncl_injective A R I J K n)
  have hw : ∀ g : GA.Gamma A.lab Finset.univ,
      diagonal R A.lab Finset.univ _ (boundaryChainAct A R I J K) n g w = w := by
    intro g
    apply hinj
    have eq : ((rawBoundaryIncl A R I J K).f n).hom ∘ₗ ((boundaryChainAct A R I J K g).f n).hom =
        ((deformChainAct A R I J K g).f n).hom ∘ₗ ((rawBoundaryIncl A R I J K).f n).hom := by
      have := congrArg (fun m => (m.f n).hom) (rawBoundaryIncl_equivariant A R I J K g)
      simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp] using this
    have eq' : TensorProduct.map ((rawBoundaryIncl A R I J K).f n).hom LinearMap.id ∘ₗ
          diagonal R A.lab Finset.univ _ (boundaryChainAct A R I J K) n g =
        diagonal R A.lab Finset.univ _ (deformChainAct A R I J K) n g ∘ₗ
          TensorProduct.map ((rawBoundaryIncl A R I J K).f n).hom LinearMap.id := by
      unfold diagonal
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, eq, LinearMap.id_comp,
        LinearMap.comp_id]
    refine (LinearMap.congr_fun eq' w).trans ?_
    change diagonal R A.lab Finset.univ _ (deformChainAct A R I J K) n g
        (TensorProduct.map ((rawBoundaryIncl A R I J K).f n).hom LinearMap.id w) = _
    rw [← h]
    exact fixedVal_invariant R A.lab Finset.univ _ (deformChainAct A R I J K) n z g
  refine ⟨⟨w, hw⟩, ?_⟩
  apply fixedVal_injective R A.lab Finset.univ _ (deformChainAct A R I J K) n
  exact h.symm

variable (chart : ∀ I J, P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
  (hc : IsProductCharts A B P chart)
  (pp : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
  (hpp : PartialProductFormula A B P chart pp)

include hc hpp in
theorem left_mem (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y)
    (i j n : ℤ) (hij : i + j = n) (x : ((boundaryK A R I₁ J₁).obj K₁).X i)
    (y : ((partialRel B R I₂ J₂).obj K₂).X j) :
    ∃ w : ((boundaryK P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj
        (productSupport K₁ K₂)).X n,
      ((boundaryArrow P R (productIndex I₁ I₂) (productIndex J₁ J₂)).app
          (productSupport K₁ K₂)).f n w =
        (pp I₁ J₁ I₂ J₂ K₁ K₂).f n (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁)
          ((partialRel B R I₂ J₂).obj K₂) n i j hij
          (((boundaryArrow A R I₁ J₁).app K₁).f i x ⊗ₜ[R] y)) := by
  by_cases hi : d + (GA.dimE A.lab Finset.univ : ℤ) < i
  · refine ⟨0, ?_⟩
    rw [zero_of_isZero (boundaryK_zero A R I₁ J₁ K₁ i hi) x]
    simp only [map_zero, TensorProduct.zero_tmul]
  by_cases hj : e + (GA.dimE B.lab Finset.univ : ℤ) < j
  · refine ⟨0, ?_⟩
    rw [zero_of_isZero (partialRel_zero B R I₂ J₂ K₂ j hj) y]
    simp only [map_zero, TensorProduct.tmul_zero]
  obtain ⟨Φ, ψ, hψ, hdim, -, hdef, hf⟩ := hpp I₁ J₁ I₂ J₂ K₁ K₂
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ) :=
    ⟨(d + (GA.dimE A.lab Finset.univ : ℤ) - i).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ) :=
    ⟨(e + (GA.dimE B.lab Finset.univ : ℤ) - j).toNat, by omega⟩
  obtain rfl : n = d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) := by
    push_cast
    omega
  obtain ⟨x₀, rfl⟩ : ∃ x₀, x = (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (boundaryChains A R I₁ J₁ K₁) p).inv x₀ :=
    ⟨_, (iso_inv_hom _ x).symm⟩
  obtain ⟨y₀, rfl⟩ : ∃ y₀, y = (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
      (twistedChains B R I₂ J₂ K₂) q).inv y₀ :=
    ⟨_, (iso_inv_hom _ y).symm⟩
  rw [boundaryArrow_inv]
  have hz := hf p q ((boundaryChainIncl A R I₁ J₁ K₁).f p x₀) y₀
  have hbd : ∀ z : ↥(boundaryPart A I₁ J₁) × ↥(deform B I₂ J₂),
      ψ (z.1.val, z.2) ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) := by
    intro z
    refine (hc.bd J₁ J₂ _).2 (Or.inl ?_)
    rw [(hdef (z.1.val, z.2)).2.2.2]
    exact z.1.property
  let ψ' : C(↥(boundaryPart A I₁ J₁) × ↥(deform B I₂ J₂),
      ↥(boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂))) :=
    ⟨fun z => ⟨ψ (z.1.val, z.2), hbd z⟩,
      (ψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prod_mk
        continuous_snd)).subtype_mk _⟩
  have hψ' : Set.MapsTo ψ'
      (HA.relativeShuffleSet (boundarySupport A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)
      (boundarySupport P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ :=
    fun z hz => hψ (x := (z.1.val, z.2)) hz
  have hfac := shuffle_factor (R := R) (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ
    (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ
    (boundarySupport A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ
    (boundarySupport P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) (ContinuousMap.id _) (fun _ h => h)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) ψ hψ ψ' hψ' (fun _ => rfl)
    (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
      (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _)) p q
    (fixedVal R A.lab Finset.univ _ (boundaryChainAct A R I₁ J₁ K₁) p x₀)
    (fixedVal R B.lab Finset.univ _ (deformChainAct B R I₂ J₂ K₂) q y₀)
  rw [map_pairMap_id] at hfac
  have hva : fixedVal R A.lab Finset.univ _ (deformChainAct A R I₁ J₁ K₁) p
        ((boundaryChainIncl A R I₁ J₁ K₁).f p x₀) =
      TensorProduct.map ((rawBoundaryIncl A R I₁ J₁ K₁).f p).hom LinearMap.id
        (fixedVal R A.lab Finset.univ _ (boundaryChainAct A R I₁ J₁ K₁) p x₀) := rfl
  rw [hva] at hz
  obtain ⟨u, hu⟩ := lift_fixed P R _ _ _ (p + q) _
    (HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
        (GA.dimE A.lab Finset.univ : ℤ) * e) •
      TensorProduct.map ((HA.pairMap R _ _ ψ' hψ').f (p + q)).hom' LinearMap.id
        (TwistedShuffle.tensorPair
          (HA.relativeShuffle R (boundarySupport A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q)
          (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
            (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
          (fixedVal R A.lab Finset.univ _ (boundaryChainAct A R I₁ J₁ K₁) p x₀)
          (fixedVal R B.lab Finset.univ _ (deformChainAct B R I₂ J₂ K₂) q y₀)))
    ((hz.trans (congrArg _ hfac)).trans (map_smul _ _ _).symm)
  refine ⟨(HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
    (boundaryChains P R _ _ _) (p + q)).inv u, ?_⟩
  rw [boundaryArrow_inv, hu]
  exact iso_inv_hom _ _

include hc hpp in
theorem right_mem (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y)
    (i j n : ℤ) (hij : i + j = n) (x : ((partialRel A R I₁ J₁).obj K₁).X i)
    (y : ((boundaryK B R I₂ J₂).obj K₂).X j) :
    ∃ w : ((boundaryK P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj
        (productSupport K₁ K₂)).X n,
      ((boundaryArrow P R (productIndex I₁ I₂) (productIndex J₁ J₂)).app
          (productSupport K₁ K₂)).f n w =
        (pp I₁ J₁ I₂ J₂ K₁ K₂).f n (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁)
          ((partialRel B R I₂ J₂).obj K₂) n i j hij
          (x ⊗ₜ[R] ((boundaryArrow B R I₂ J₂).app K₂).f j y)) := by
  by_cases hi : d + (GA.dimE A.lab Finset.univ : ℤ) < i
  · refine ⟨0, ?_⟩
    rw [zero_of_isZero (partialRel_zero A R I₁ J₁ K₁ i hi) x]
    simp only [map_zero, TensorProduct.zero_tmul]
  by_cases hj : e + (GA.dimE B.lab Finset.univ : ℤ) < j
  · refine ⟨0, ?_⟩
    rw [zero_of_isZero (boundaryK_zero B R I₂ J₂ K₂ j hj) y]
    simp only [map_zero, TensorProduct.tmul_zero]
  obtain ⟨Φ, ψ, hψ, hdim, -, hdef, hf⟩ := hpp I₁ J₁ I₂ J₂ K₁ K₂
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ) :=
    ⟨(d + (GA.dimE A.lab Finset.univ : ℤ) - i).toNat, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ) :=
    ⟨(e + (GA.dimE B.lab Finset.univ : ℤ) - j).toNat, by omega⟩
  obtain rfl : n = d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) := by
    push_cast
    omega
  obtain ⟨x₀, rfl⟩ : ∃ x₀, x = (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (twistedChains A R I₁ J₁ K₁) p).inv x₀ :=
    ⟨_, (iso_inv_hom _ x).symm⟩
  obtain ⟨y₀, rfl⟩ : ∃ y₀, y = (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
      (boundaryChains B R I₂ J₂ K₂) q).inv y₀ :=
    ⟨_, (iso_inv_hom _ y).symm⟩
  rw [boundaryArrow_inv]
  have hz := hf p q x₀ ((boundaryChainIncl B R I₂ J₂ K₂).f q y₀)
  have hbd : ∀ z : ↥(deform A I₁ J₁) × ↥(boundaryPart B I₂ J₂),
      ψ (z.1, z.2.val) ∈ boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂) := by
    intro z
    refine (hc.bd J₁ J₂ _).2 (Or.inr ?_)
    rw [(hdef (z.1, z.2.val)).2.2.2]
    exact z.2.property
  let ψ' : C(↥(deform A I₁ J₁) × ↥(boundaryPart B I₂ J₂),
      ↥(boundaryPart P (productIndex I₁ I₂) (productIndex J₁ J₂))) :=
    ⟨fun z => ⟨ψ (z.1, z.2.val), hbd z⟩,
      (ψ.continuous.comp (continuous_fst.prod_mk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hψ' : Set.MapsTo ψ'
      (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (boundarySupport B I₂ J₂ K₂)ᶜ)
      (boundarySupport P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ :=
    fun z hz => hψ (x := (z.1, z.2.val)) hz
  have hfac := shuffle_factor (R := R) (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ
    (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ
    (supp A I₁ J₁ K₁)ᶜ (boundarySupport B I₂ J₂ K₂)ᶜ
    (boundarySupport P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ
    (ContinuousMap.id _) (fun _ h => h) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) ψ hψ ψ' hψ' (fun _ => rfl)
    (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
      (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _)) p q
    (fixedVal R A.lab Finset.univ _ (deformChainAct A R I₁ J₁ K₁) p x₀)
    (fixedVal R B.lab Finset.univ _ (boundaryChainAct B R I₂ J₂ K₂) q y₀)
  rw [map_pairMap_id] at hfac
  have hva : fixedVal R B.lab Finset.univ _ (deformChainAct B R I₂ J₂ K₂) q
        ((boundaryChainIncl B R I₂ J₂ K₂).f q y₀) =
      TensorProduct.map ((rawBoundaryIncl B R I₂ J₂ K₂).f q).hom LinearMap.id
        (fixedVal R B.lab Finset.univ _ (boundaryChainAct B R I₂ J₂ K₂) q y₀) := rfl
  rw [hva] at hz
  obtain ⟨u, hu⟩ := lift_fixed P R _ _ _ (p + q) _
    (HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
        (GA.dimE A.lab Finset.univ : ℤ) * e) •
      TensorProduct.map ((HA.pairMap R _ _ ψ' hψ').f (p + q)).hom' LinearMap.id
        (TwistedShuffle.tensorPair
          (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (boundarySupport B I₂ J₂ K₂)ᶜ p q)
          (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
            (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _))
          (fixedVal R A.lab Finset.univ _ (deformChainAct A R I₁ J₁ K₁) p x₀)
          (fixedVal R B.lab Finset.univ _ (boundaryChainAct B R I₂ J₂ K₂) q y₀)))
    ((hz.trans (congrArg _ hfac)).trans (map_smul _ _ _).symm)
  refine ⟨(HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
    (boundaryChains P R _ _ _) (p + q)).inv u, ?_⟩
  rw [boundaryArrow_inv, hu]
  exact iso_inv_hom _ _

/-! ### The products on the diagrams -/

variable (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
  (htr : ∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
      (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
      (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
    HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
          ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
        pp I₁' J₁' I₂' J₂' K₁ K₂ =
      pp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
          (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂))
  (hres : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
      ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
    HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
        pp I₁ J₁ I₂ J₂ L₁ L₂ =
      pp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
          (productSupport L₁ L₂) (productSupport_mono h₁ h₂))

/-- The product of two boundary-to-relative arrows, (6.3.2) restricted to boundary chains. -/
def bbMap (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.tensorCx ((boundaryK A R I₁ J₁).obj K₁) ((boundaryK B R I₂ J₂).obj K₂) ⟶
      (boundaryK P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂) :=
  HA.tensorMap (𝟙 _) ((boundaryArrow B R I₂ J₂).app K₂) ≫
    m₁ ((boundaryArrow A R I₁ J₁).app K₁)
      ((boundaryArrow P R (productIndex I₁ I₂) (productIndex J₁ J₂)).app (productSupport K₁ K₂))
      (pp I₁ J₁ I₂ J₂ K₁ K₂)
      (boundaryArrow_injective P R _ _ _)
      (left_mem A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂)

theorem bbMap_fac (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    bbMap A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (boundaryArrow P R (productIndex I₁ I₂) (productIndex J₁ J₂)).app (productSupport K₁ K₂) =
      HA.tensorMap ((boundaryArrow A R I₁ J₁).app K₁) ((boundaryArrow B R I₂ J₂).app K₂) ≫
        pp I₁ J₁ I₂ J₂ K₁ K₂ := by
  unfold bbMap
  rw [Category.assoc, m₁_fac, ← Category.assoc, ← HA.tensorMap_comp, Category.id_comp,
    Category.comp_id]

/-- The product on the cones, (6.3.3) on partial complexes. -/
def absMap (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.tensorCx ((partialAbs A R I₁ J₁).obj K₁) ((partialAbs B R I₂ J₂).obj K₂) ⟶
      (partialAbs P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂) :=
  coneProd ((boundaryArrow A R I₁ J₁).app K₁) ((boundaryArrow B R I₂ J₂).app K₂)
    ((boundaryArrow P R (productIndex I₁ I₂) (productIndex J₁ J₂)).app (productSupport K₁ K₂))
    (pp I₁ J₁ I₂ J₂ K₁ K₂) (boundaryArrow_injective P R _ _ _)
    (left_mem A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂)
    (right_mem A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂)

theorem absMap_incl (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.tensorMap ((partialIncl A R I₁ J₁).app K₁) ((partialIncl B R I₂ J₂).app K₂) ≫
        absMap A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂ =
      pp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (partialIncl P R (productIndex I₁ I₂) (productIndex J₁ J₂)).app (productSupport K₁ K₂) :=
  coneProd_incl _ _ _ _ _ _ _

include htr in
theorem absMap_transfer (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
    (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
    (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.tensorMap ((absTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
          ((absTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
        absMap A B R P chart hc pp hpp I₁' J₁' I₂' J₂' K₁ K₂ =
      absMap A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (absTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
          (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂) := by
  unfold absMap
  refine coneProd_natural
    (a' := (boundaryTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
    (a := (relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
    (b' := (boundaryTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂)
    (b := (relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂)
    (c' := (boundaryTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app
        (productSupport K₁ K₂))
    (c := (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂)
      (productIndex_mono h₁ h₂) (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app
        (productSupport K₁ K₂))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (boundary_square _ _ _ _ _ _ _ _) (boundary_square _ _ _ _ _ _ _ _)
    (boundary_square _ _ _ _ _ _ _ _) (htr _ _ _ _ _ _ _ _ _ _ _ _ _ _ K₁ K₂)

include hres in
theorem absMap_res (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄
    (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val) :
    HA.tensorMap ((partialAbs A R I₁ J₁).res K₁ L₁ h₁) ((partialAbs B R I₂ J₂).res K₂ L₂ h₂) ≫
        absMap A B R P chart hc pp hpp I₁ J₁ I₂ J₂ L₁ L₂ =
      absMap A B R P chart hc pp hpp I₁ J₁ I₂ J₂ K₁ K₂ ≫
        (partialAbs P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
          (productSupport L₁ L₂) (productSupport_mono h₁ h₂) := by
  unfold absMap
  refine coneProd_natural
    (a' := (boundaryK A R I₁ J₁).res K₁ L₁ h₁)
    (a := (partialRel A R I₁ J₁).res K₁ L₁ h₁)
    (b' := (boundaryK B R I₂ J₂).res K₂ L₂ h₂)
    (b := (partialRel B R I₂ J₂).res K₂ L₂ h₂)
    (c' := (boundaryK P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
      (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    (c := (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
      (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) ((boundaryArrow A R I₁ J₁).naturality K₁ L₁ h₁)
    ((boundaryArrow B R I₂ J₂).naturality K₂ L₂ h₂)
    ((boundaryArrow P R (productIndex I₁ I₂) (productIndex J₁ J₂)).naturality
      (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    (hres I₁ J₁ I₂ J₂ h₁ h₂)

/-- The lifted morphism of boundary diagrams. -/
def bdHom (hlab : P.lab = productLabels A.lab B.lab) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.DiagramHom ((bdDiagram A R hA K₁).tensor (bdDiagram B R hB K₂))
      (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
        (bdDiagram P R hP (productSupport K₁ K₂))) where
  app a b _ := bbMap A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂
  naturality {a b c f} h i l r := by
    apply cancel_inj
      ((boundaryArrow P R (productIndex c.1 c.2) (productIndex f.1 f.2)).app
        (productSupport K₁ K₂)) (boundaryArrow_injective P R _ _ _)
    have hu := (HA.DiagramHom.comp
      (tensorHom (bdDiagramArrow A R hA K₁) (bdDiagramArrow B R hB K₂))
      (relHom A B R hA hB P hP hlab pp htr K₁ K₂)).naturality h i l r
    have hv := (comapHom (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
      productIndex_strictMono (bdDiagramArrow P R hP (productSupport K₁ K₂))).naturality h i l r
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (congrArg _ (bbMap_fac A B R P chart hc pp hpp c.1 f.1 c.2 f.2 K₁ K₂)).trans ?_
    refine Eq.trans hu ?_
    refine Eq.trans ?_ (congrArg _ hv).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (fun t => t ≫ _)
      (bbMap_fac A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂).symm

include htr in
/-- The morphism of absolute diagrams given by the products of the cones. -/
def absHom (hlab : P.lab = productLabels A.lab B.lab) (K₁ : KSet X) (K₂ : KSet Y) :
    HA.DiagramHom ((absDiagram A R hA K₁).tensor (absDiagram B R hB K₂))
      (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
        (absDiagram P R hP (productSupport K₁ K₂))) where
  app a b _ := absMap A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂
  naturality {a b c f} h i l r := by
    change HA.tensorMap
          (transitionWeight A.lab R hA b.1 f.1 • (absTransfer A R a.1 b.1 l.1 i.1 r.1).app K₁)
          (transitionWeight B.lab R hB b.2 f.2 • (absTransfer B R a.2 b.2 l.2 i.2 r.2).app K₂) ≫
        absMap A B R P chart hc pp hpp c.1 f.1 c.2 f.2 K₁ K₂ =
      absMap A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂ ≫
        (transitionWeight P.lab R hP (productIndex b.1 b.2) (productIndex f.1 f.2) •
          (absTransfer P R (productIndex a.1 a.2) (productIndex b.1 b.2)
            (productIndex_mono l.1 l.2) (productIndex_mono i.1 i.2)
            (productIndex_mono r.1 r.2)).app (productSupport K₁ K₂))
    rw [tensorMap_smul, weight_product A B R hA hB P hP hlab, Linear.smul_comp, Linear.comp_smul,
      absMap_transfer A B R P chart hc pp hpp htr]

theorem ezH {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (F : HA.Diagram R S) (G : HA.Diagram R T) : HA.EZCommutes F G :=
  ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R S T F G

include hc hpp htr hres in
theorem result (hlab : P.lab = productLabels A.lab B.lab)
    (rel : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
        (virtualRel P R hP).obj (productSupport K₁ K₂))
    (hrel : RelInducedByPartial A B P hA hB hP rel pp) :
    ∃ (abs : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualAbs A R hA).obj K₁) ((virtualAbs B R hB).obj K₂) ⟶
          (virtualAbs P R hP).obj (productSupport K₁ K₂))
      (bd : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualBd A R hA).obj K₁) ((virtualBd B R hB).obj K₂) ⟶
          (virtualBd P R hP).obj (productSupport K₁ K₂)),
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualAbs A R hA).res K₁ L₁ h₁) ((virtualAbs B R hB).res K₂ L₂ h₂) ≫
            abs L₁ L₂ =
          abs K₁ K₂ ≫ (virtualAbs P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)) ∧
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualBd A R hA).res K₁ L₁ h₁) ((virtualBd B R hB).res K₂ L₂ h₂) ≫
            bd L₁ L₂ =
          bd K₁ K₂ ≫ (virtualBd P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)) ∧
      (∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((virtualIncl A R hA).app K₁) ((virtualIncl B R hB).app K₂) ≫ abs K₁ K₂ =
          rel K₁ K₂ ≫ (virtualIncl P R hP).app (productSupport K₁ K₂)) ∧
      ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((virtualBoundaryArrow A R hA).app K₁)
              ((virtualBoundaryArrow B R hB).app K₂) ≫ rel K₁ K₂ =
          bd K₁ K₂ ≫ (virtualBoundaryArrow P R hP).app (productSupport K₁ K₂) := by
  let ix : Finset ι × Finset κ → Finset (ι ⊕ κ) := fun s => productIndex s.1 s.2
  let absP : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((virtualAbs A R hA).obj K₁) ((virtualAbs B R hB).obj K₂) ⟶
        (virtualAbs P R hP).obj (productSupport K₁ K₂) := fun K₁ K₂ =>
    HA.ezArrow (ezH R (absDiagram A R hA K₁) (absDiagram B R hB K₂)) ≫
      HA.totalMap (absHom A B R P chart hc pp hpp hA hB hP htr hlab K₁ K₂) ≫
      reindexTotal ix productIndex_strictMono (absDiagram P R hP (productSupport K₁ K₂))
  let bdP : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((virtualBd A R hA).obj K₁) ((virtualBd B R hB).obj K₂) ⟶
        (virtualBd P R hP).obj (productSupport K₁ K₂) := fun K₁ K₂ =>
    HA.ezArrow (ezH R (bdDiagram A R hA K₁) (bdDiagram B R hB K₂)) ≫
      HA.totalMap (bdHom A B R P chart hc pp hpp hA hB hP htr hlab K₁ K₂) ≫
      reindexTotal ix productIndex_strictMono (bdDiagram P R hP (productSupport K₁ K₂))
  have hrel' : ∀ (K₁ : KSet X) (K₂ : KSet Y), rel K₁ K₂ =
      HA.ezArrow (ezH R (relDiagram A R hA K₁) (relDiagram B R hB K₂)) ≫
        HA.totalMap (relHom A B R hA hB P hP hlab pp htr K₁ K₂) ≫
        reindexTotal ix productIndex_strictMono (relDiagram P R hP (productSupport K₁ K₂)) := by
    intro K₁ K₂
    obtain ⟨h, u, hu, he⟩ := hrel K₁ K₂
    have eu : u = relHom A B R hA hB P hP hlab pp htr K₁ K₂ :=
      HA.DiagramHom.ext _ _ fun a b hab => hu a b hab
    subst eu
    change HA.tensorMap (𝟙 (HA.totalDiagram (relDiagram A R hA K₁)))
        (𝟙 (HA.totalDiagram (relDiagram B R hB K₂))) ≫ rel K₁ K₂ = _ at he
    rw [HA.tensorMap_id, Category.id_comp] at he
    refine he.trans ?_
    refine congrArg _ (congrArg _ ?_)
    exact Category.comp_id _
  refine ⟨absP, bdP, ?_, ?_, ?_, ?_⟩
  · intro K₁ L₁ h₁ K₂ L₂ h₂
    have hu : HA.DiagramHom.comp (tensorHom (absDiagramRes A R hA K₁ L₁ h₁)
          (absDiagramRes B R hB K₂ L₂ h₂))
          (absHom A B R P chart hc pp hpp hA hB hP htr hlab L₁ L₂) =
        HA.DiagramHom.comp (absHom A B R P chart hc pp hpp hA hB hP htr hlab K₁ K₂)
          (comapHom ix productIndex_strictMono (absDiagramRes P R hP
            (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂))) :=
      HA.DiagramHom.ext _ _ fun a b _ =>
        absMap_res A B R P chart hc pp hpp hres a.1 b.1 a.2 b.2 h₁ h₂
    change HA.tensorMap (HA.totalMap (absDiagramRes A R hA K₁ L₁ h₁))
          (HA.totalMap (absDiagramRes B R hB K₂ L₂ h₂)) ≫ absP L₁ L₂ =
        absP K₁ K₂ ≫ HA.totalMap (absDiagramRes P R hP (productSupport K₁ K₂)
          (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    dsimp only [absP]
    rw [← Category.assoc, ezArrow_natural _ _
        (ezH R (absDiagram A R hA K₁) (absDiagram B R hB K₂))
        (ezH R (absDiagram A R hA L₁) (absDiagram B R hB L₂)),
      Category.assoc, ← Category.assoc (HA.totalMap _), ← HA.totalMap_comp, hu, HA.totalMap_comp,
      Category.assoc, reindexTotal_natural, Category.assoc, Category.assoc]
  · intro K₁ L₁ h₁ K₂ L₂ h₂
    have hu : HA.DiagramHom.comp (tensorHom (bdDiagramRes A R hA K₁ L₁ h₁)
          (bdDiagramRes B R hB K₂ L₂ h₂))
          (bdHom A B R P chart hc pp hpp hA hB hP htr hlab L₁ L₂) =
        HA.DiagramHom.comp (bdHom A B R P chart hc pp hpp hA hB hP htr hlab K₁ K₂)
          (comapHom ix productIndex_strictMono (bdDiagramRes P R hP
            (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂))) := by
      refine HA.DiagramHom.ext _ _ fun a b _ => ?_
      change HA.tensorMap ((boundaryK A R a.1 b.1).res K₁ L₁ h₁)
            ((boundaryK B R a.2 b.2).res K₂ L₂ h₂) ≫
          bbMap A B R P chart hc pp hpp a.1 b.1 a.2 b.2 L₁ L₂ =
        bbMap A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂ ≫
          (boundaryK P R (productIndex a.1 a.2) (productIndex b.1 b.2)).res (productSupport K₁ K₂)
            (productSupport L₁ L₂) (productSupport_mono h₁ h₂)
      apply cancel_inj ((boundaryArrow P R (productIndex a.1 a.2) (productIndex b.1 b.2)).app
        (productSupport L₁ L₂)) (boundaryArrow_injective P R _ _ _)
      rw [Category.assoc, bbMap_fac, ← Category.assoc, ← HA.tensorMap_comp,
        (boundaryArrow A R a.1 b.1).naturality K₁ L₁ h₁,
        (boundaryArrow B R a.2 b.2).naturality K₂ L₂ h₂, HA.tensorMap_comp, Category.assoc,
        hres a.1 b.1 a.2 b.2 h₁ h₂, Category.assoc,
        (boundaryArrow P R (productIndex a.1 a.2) (productIndex b.1 b.2)).naturality
          (productSupport K₁ K₂) (productSupport L₁ L₂) (productSupport_mono h₁ h₂),
        ← Category.assoc, ← Category.assoc, bbMap_fac]
    change HA.tensorMap (HA.totalMap (bdDiagramRes A R hA K₁ L₁ h₁))
          (HA.totalMap (bdDiagramRes B R hB K₂ L₂ h₂)) ≫ bdP L₁ L₂ =
        bdP K₁ K₂ ≫ HA.totalMap (bdDiagramRes P R hP (productSupport K₁ K₂)
          (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    dsimp only [bdP]
    rw [← Category.assoc, ezArrow_natural _ _
        (ezH R (bdDiagram A R hA K₁) (bdDiagram B R hB K₂))
        (ezH R (bdDiagram A R hA L₁) (bdDiagram B R hB L₂)),
      Category.assoc, ← Category.assoc (HA.totalMap _), ← HA.totalMap_comp, hu, HA.totalMap_comp,
      Category.assoc, reindexTotal_natural, Category.assoc, Category.assoc]
  · intro K₁ K₂
    have hu : HA.DiagramHom.comp (tensorHom (inclDiagramHom A R hA K₁) (inclDiagramHom B R hB K₂))
          (absHom A B R P chart hc pp hpp hA hB hP htr hlab K₁ K₂) =
        HA.DiagramHom.comp (relHom A B R hA hB P hP hlab pp htr K₁ K₂)
          (comapHom ix productIndex_strictMono
            (inclDiagramHom P R hP (productSupport K₁ K₂))) :=
      HA.DiagramHom.ext _ _ fun a b _ =>
        absMap_incl A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂
    rw [hrel']
    change HA.tensorMap (HA.totalMap (inclDiagramHom A R hA K₁))
          (HA.totalMap (inclDiagramHom B R hB K₂)) ≫ absP K₁ K₂ =
        (HA.ezArrow (ezH R (relDiagram A R hA K₁) (relDiagram B R hB K₂)) ≫
          HA.totalMap (relHom A B R hA hB P hP hlab pp htr K₁ K₂) ≫
          reindexTotal ix productIndex_strictMono (relDiagram P R hP (productSupport K₁ K₂))) ≫
          HA.totalMap (inclDiagramHom P R hP (productSupport K₁ K₂))
    dsimp only [absP]
    rw [← Category.assoc, ezArrow_natural _ _
        (ezH R (relDiagram A R hA K₁) (relDiagram B R hB K₂))
        (ezH R (absDiagram A R hA K₁) (absDiagram B R hB K₂)),
      Category.assoc, ← Category.assoc (HA.totalMap _), ← HA.totalMap_comp, hu, HA.totalMap_comp,
      Category.assoc, reindexTotal_natural, Category.assoc, Category.assoc]
  · intro K₁ K₂
    have hu : HA.DiagramHom.comp (tensorHom (bdDiagramArrow A R hA K₁)
          (bdDiagramArrow B R hB K₂)) (relHom A B R hA hB P hP hlab pp htr K₁ K₂) =
        HA.DiagramHom.comp (bdHom A B R P chart hc pp hpp hA hB hP htr hlab K₁ K₂)
          (comapHom ix productIndex_strictMono
            (bdDiagramArrow P R hP (productSupport K₁ K₂))) :=
      HA.DiagramHom.ext _ _ fun a b _ =>
        (bbMap_fac A B R P chart hc pp hpp a.1 b.1 a.2 b.2 K₁ K₂).symm
    rw [hrel']
    change HA.tensorMap (HA.totalMap (bdDiagramArrow A R hA K₁))
          (HA.totalMap (bdDiagramArrow B R hB K₂)) ≫
          (HA.ezArrow (ezH R (relDiagram A R hA K₁) (relDiagram B R hB K₂)) ≫
            HA.totalMap (relHom A B R hA hB P hP hlab pp htr K₁ K₂) ≫
            reindexTotal ix productIndex_strictMono (relDiagram P R hP (productSupport K₁ K₂))) =
        bdP K₁ K₂ ≫ HA.totalMap (bdDiagramArrow P R hP (productSupport K₁ K₂))
    dsimp only [bdP]
    rw [← Category.assoc, ezArrow_natural _ _
        (ezH R (bdDiagram A R hA K₁) (bdDiagram B R hB K₂))
        (ezH R (relDiagram A R hA K₁) (relDiagram B R hB K₂)),
      Category.assoc, ← Category.assoc (HA.totalMap _), ← HA.totalMap_comp, hu, HA.totalMap_comp,
      Category.assoc, reindexTotal_natural, Category.assoc, Category.assoc]

end Geometric

/-- Pardon (6.3.3): the absolute and boundary versions of the exterior product, compatible with
restriction, with the inclusion of the relative complexes and with the boundary arrows. -/
theorem proved
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
    [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (chart : ∀ I J, P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (_ : P.boundary = productBoundary A.boundary B.boundary)
    (hc : IsProductCharts A B P chart) (hP : GA.UnitsAt P.lab R)
    (partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (htr : ∀ (I₁ I₁' J₁ J₁' : Finset ι) (I₂ I₂' J₂ J₂' : Finset κ)
        (h₁ : I₁ ⊆ I₁') (h₁' : I₁' ⊆ J₁') (hj₁ : J₁' ⊆ J₁)
        (h₂ : I₂ ⊆ I₂') (h₂' : I₂' ⊆ J₂') (hj₂ : J₂' ⊆ J₂) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorMap ((relTransfer A R I₁ J₁ h₁ h₁' hj₁).app K₁)
            ((relTransfer B R I₂ J₂ h₂ h₂' hj₂).app K₂) ≫
          partialProduct I₁' J₁' I₂' J₂' K₁ K₂ =
        partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
          (relTransfer P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productIndex_mono h₁ h₂)
            (productIndex_mono h₁' h₂') (productIndex_mono hj₁ hj₂)).app (productSupport K₁ K₂))
    (hres : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val)
        ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
      HA.tensorMap ((partialRel A R I₁ J₁).res K₁ L₁ h₁) ((partialRel B R I₂ J₂).res K₂ L₂ h₂) ≫
          partialProduct I₁ J₁ I₂ J₂ L₁ L₂ =
        partialProduct I₁ J₁ I₂ J₂ K₁ K₂ ≫
          (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).res (productSupport K₁ K₂)
            (productSupport L₁ L₂) (productSupport_mono h₁ h₂))
    (hpp : PartialProductFormula A B P chart partialProduct)
    (rel : ∀ (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((virtualRel A R hA).obj K₁) ((virtualRel B R hB).obj K₂) ⟶
        (virtualRel P R hP).obj (productSupport K₁ K₂))
    (hrel : RelInducedByPartial A B P hA hB hP rel partialProduct)
    (_ : ∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
      HA.tensorMap ((virtualRel A R hA).res K₁ L₁ h₁) ((virtualRel B R hB).res K₂ L₂ h₂) ≫
          rel L₁ L₂ =
        rel K₁ K₂ ≫ (virtualRel P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
          (productSupport_mono h₁ h₂)) :
    ∃ (abs : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualAbs A R hA).obj K₁) ((virtualAbs B R hB).obj K₂) ⟶
          (virtualAbs P R hP).obj (productSupport K₁ K₂))
      (bd : ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorCx ((virtualBd A R hA).obj K₁) ((virtualBd B R hB).obj K₂) ⟶
          (virtualBd P R hP).obj (productSupport K₁ K₂)),
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualAbs A R hA).res K₁ L₁ h₁) ((virtualAbs B R hB).res K₂ L₂ h₂) ≫
            abs L₁ L₂ =
          abs K₁ K₂ ≫ (virtualAbs P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)) ∧
      (∀ ⦃K₁ L₁ : KSet X⦄ (h₁ : L₁.val ⊆ K₁.val) ⦃K₂ L₂ : KSet Y⦄ (h₂ : L₂.val ⊆ K₂.val),
        HA.tensorMap ((virtualBd A R hA).res K₁ L₁ h₁) ((virtualBd B R hB).res K₂ L₂ h₂) ≫
            bd L₁ L₂ =
          bd K₁ K₂ ≫ (virtualBd P R hP).res (productSupport K₁ K₂) (productSupport L₁ L₂)
            (productSupport_mono h₁ h₂)) ∧
      (∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((virtualIncl A R hA).app K₁) ((virtualIncl B R hB).app K₂) ≫ abs K₁ K₂ =
          rel K₁ K₂ ≫ (virtualIncl P R hP).app (productSupport K₁ K₂)) ∧
      ∀ (K₁ : KSet X) (K₂ : KSet Y),
        HA.tensorMap ((virtualBoundaryArrow A R hA).app K₁)
              ((virtualBoundaryArrow B R hB).app K₂) ≫ rel K₁ K₂ =
          bd K₁ K₂ ≫ (virtualBoundaryArrow P R hP).app (productSupport K₁ K₂) :=
  result A B R P chart hc partialProduct hpp hA hB hP htr hres hc.lab rel hrel

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary
end
