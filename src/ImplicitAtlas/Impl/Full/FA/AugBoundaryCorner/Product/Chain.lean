import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Defs
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality
import ImplicitAtlas.Impl.Full.VA.ExteriorTwistedShuffle.Basic
import ImplicitAtlas.Impl.Full.VA.RelativePartial.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Chains
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Obs

/-!
# Products of slice representatives (Pardon (6.3.2) on the diagonal slices)
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {dA dB : ℤ}
  {A : GA.Atlas X ι dA} {B : GA.Atlas Y κ dB} {P : GA.Atlas (X × Y) (ι ⊕ κ) (dA + dB)}

/-! ## The product of slices -/

section Slice

variable (A) in
theorem sliceVec_pos (I : Finset ι) (y : A.Regular I) (v : GA.E A.lab (Finset.univ \ I))
    (a : ↥(Finset.univ : Finset ι)) (h : a.val ∈ I) :
    sliceVec A I y v a = A.charts.coord I ⟨a.val, h⟩ y.val := dif_pos h

variable (A) in
theorem sliceVec_neg (I : Finset ι) (y : A.Regular I) (v : GA.E A.lab (Finset.univ \ I))
    (a : ↥(Finset.univ : Finset ι)) (h : a.val ∉ I) :
    sliceVec A I y v a = v ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, h⟩⟩ := dif_neg h

variable (A) in
theorem continuous_sliceVec (I : Finset ι) :
    Continuous fun m : SliceSpace A I => sliceVec A I m.1 m.2 :=
  continuous_fst.comp (continuous_subtype_val.comp (sliceMap A I).continuous)

variable {chart : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}

/-- The map of diagonal slices underlying the exterior product. -/
def sliceProd (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ) :
    C(SliceSpace A I × SliceSpace B J, SliceSpace P (productIndex I J)) where
  toFun m :=
    (⟨(chart I J).symm (m.1.1.val, m.2.1.val), (hc.reg I J _).2 (by
        rw [Homeomorph.apply_symm_apply]
        exact ⟨m.1.1.property, m.2.1.property⟩)⟩,
      fun a => Φ (sliceVec A I m.1.1 m.1.2, sliceVec B J m.2.1 m.2.2)
        ⟨a.val, Finset.mem_univ _⟩)
  continuous_toFun := by
    refine Continuous.prod_mk (Continuous.subtype_mk ((chart I J).symm.continuous.comp
      (Continuous.prod_mk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))) _)
      (continuous_pi fun a => (continuous_apply _).comp (Φ.continuous.comp
        (Continuous.prod_mk ((continuous_sliceVec A I).comp continuous_fst)
          ((continuous_sliceVec B J).comp continuous_snd))))

theorem sliceMap_sliceProd (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (ψ : C(↥(deform A I I) × ↥(deform B J J),
      ↥(deform P (productIndex I J) (productIndex I J))))
    (hψ : IsProductDeformMap A B P chart Φ I I J J ψ)
    (m : SliceSpace A I × SliceSpace B J) :
    sliceMap P (productIndex I J) (sliceProd hc I J Φ m) =
      ψ (sliceMap A I m.1, sliceMap B J m.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ (sliceMap A I m.1, sliceMap B J m.2)
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · refine Eq.trans ?_ h1.symm
    funext a
    change sliceVec P (productIndex I J) (sliceProd hc I J Φ m).1
        (sliceProd hc I J Φ m).2 a =
      Φ (sliceVec A I m.1.1 m.1.2, sliceVec B J m.2.1 m.2.2) a
    by_cases h : a.val ∈ productIndex I J
    · rw [sliceVec_pos P _ _ _ a h]
      obtain ⟨a, ha⟩ := a
      cases a with
      | inl α =>
        have hα : α ∈ I := by simpa [productIndex] using h
        have c1 := hc.coord_left I J ((chart I J).symm (m.1.1.val, m.2.1.val)) α hα h
        have c2 := hΦ.1 (sliceVec A I m.1.1 m.1.2, sliceVec B J m.2.1 m.2.2) α
        rw [Homeomorph.apply_symm_apply] at c1
        apply eq_of_heq
        refine c1.trans (HEq.trans (heq_of_eq ?_) c2.symm)
        exact (sliceVec_pos A I m.1.1 m.1.2 ⟨α, Finset.mem_univ _⟩ hα).symm
      | inr β =>
        have hβ : β ∈ J := by simpa [productIndex] using h
        have c1 := hc.coord_right I J ((chart I J).symm (m.1.1.val, m.2.1.val)) β hβ h
        have c2 := hΦ.2 (sliceVec A I m.1.1 m.1.2, sliceVec B J m.2.1 m.2.2) β
        rw [Homeomorph.apply_symm_apply] at c1
        apply eq_of_heq
        refine c1.trans (HEq.trans (heq_of_eq ?_) c2.symm)
        exact (sliceVec_pos B J m.2.1 m.2.2 ⟨β, Finset.mem_univ _⟩ hβ).symm
    · rw [sliceVec_neg P _ _ _ a h]
      rfl
  · refine Eq.trans ?_ (show _ = (ψ (sliceMap A I m.1, sliceMap B J m.2)).val.2.1 from rfl)
    funext a
    cases a with
    | inl α =>
      rw [h2 α]
      change sliceTime (productIndex I J) (Sum.inl α) = sliceTime I α
      unfold sliceTime
      exact if_congr (by simp [productIndex]) rfl rfl
    | inr β =>
      rw [h3 β]
      change sliceTime (productIndex I J) (Sum.inr β) = sliceTime J β
      unfold sliceTime
      exact if_congr (by simp [productIndex]) rfl rfl
  · apply (chart I J).injective
    refine Eq.trans ?_ h4.symm
    change chart I J ((chart I J).symm (m.1.1.val, m.2.1.val)) = (m.1.1.val, m.2.1.val)
    exact (chart I J).apply_symm_apply _

theorem sliceProd_mapsTo (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (K : KSet X) (L : KSet Y)
    (ψ : C(↥(deform A I I) × ↥(deform B J J),
      ↥(deform P (productIndex I J) (productIndex I J))))
    (hψm : Set.MapsTo ψ (HA.relativeShuffleSet (supp A I I K)ᶜ (supp B J J L)ᶜ)
      (supp P (productIndex I J) (productIndex I J) (productSupport K L))ᶜ)
    (hcompat : ∀ m : SliceSpace A I × SliceSpace B J,
      sliceMap P (productIndex I J) (sliceProd hc I J Φ m) =
        ψ (sliceMap A I m.1, sliceMap B J m.2)) :
    Set.MapsTo (sliceProd hc I J Φ)
      (HA.relativeShuffleSet (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ)
      (sliceSupport P (productIndex I J) (productSupport K L))ᶜ := by
  intro m hm h
  have h' : sliceMap P (productIndex I J) (sliceProd hc I J Φ m) ∈
      supp P (productIndex I J) (productIndex I J) (productSupport K L) := h
  rw [hcompat] at h'
  refine hψm ?_ h'
  rcases hm with hm | hm
  · exact Or.inl ⟨hm.1, trivial⟩
  · exact Or.inr ⟨trivial, hm.2⟩

end Slice

/-! ## The product of slice chains -/

section Algebra

variable {R : Type} [CommRing R]

/-- Chain level form of `s ∘ τ = ψ ∘ (a × b)`. -/
theorem pairMap_square {U V W Z : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace Z] (S : Set U) (T : Set V) (SW : Set W) (SZ : Set Z)
    (a : C(U, V)) (ha : Set.MapsTo a S T) (ψ : C(V, W)) (hψ : Set.MapsTo ψ T SW)
    (τ : C(U, Z)) (hτ : Set.MapsTo τ S SZ) (s : C(Z, W)) (hs : Set.MapsTo s SZ SW)
    (h : ∀ m, s (τ m) = ψ (a m)) (n : ℕ) (z : (HA.singularPair R S).X n) :
    ((HA.pairMap R T SW ψ hψ).f n).hom' (((HA.pairMap R S T a ha).f n).hom' z) =
      ((HA.pairMap R SZ SW s hs).f n).hom' (((HA.pairMap R S SZ τ hτ).f n).hom' z) := by
  have hmaps : HA.pairMap R S T a ha ≫ HA.pairMap R T SW ψ hψ =
      HA.pairMap R S SZ τ hτ ≫ HA.pairMap R SZ SW s hs := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun m => (h m).symm
  have h2 := congrArg (fun f => f.f n) hmaps
  simp only [HomologicalComplex.comp_f] at h2
  exact ConcreteCategory.congr_hom h2 z

/-- Naturality of the twisted shuffle pairing: pushing the factors along `a`, `b` and then
along `ψ` is the push of the pairing along `τ` and then along `s`. -/
theorem prod_push {U₁ U₂ V₁ V₂ W Z : Type} [TopologicalSpace U₁] [TopologicalSpace U₂]
    [TopologicalSpace V₁] [TopologicalSpace V₂] [TopologicalSpace W] [TopologicalSpace Z]
    (S₁ : Set U₁) (S₂ : Set U₂) (T₁ : Set V₁) (T₂ : Set V₂) (SW : Set W) (SZ : Set Z)
    (a : C(U₁, V₁)) (ha : Set.MapsTo a S₁ T₁) (b : C(U₂, V₂)) (hb : Set.MapsTo b S₂ T₂)
    (ψ : C(V₁ × V₂, W)) (hψ : Set.MapsTo ψ (HA.relativeShuffleSet T₁ T₂) SW)
    (τ : C(U₁ × U₂, Z)) (hτ : Set.MapsTo τ (HA.relativeShuffleSet S₁ S₂) SZ)
    (s : C(Z, W)) (hs : Set.MapsTo s SZ SW) (h : ∀ m, s (τ m) = ψ (a m.1, b m.2))
    (p q : ℕ) {D₁ D₂ D : Type} [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module R D₂]
    [AddCommGroup D] [Module R D] (g : D₁ →ₗ[R] D₂ →ₗ[R] D)
    (x : (HA.singularPair R S₁).X p ⊗[R] D₁) (y : (HA.singularPair R S₂).X q ⊗[R] D₂) :
    TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f (p + q)).hom' LinearMap.id
        (TwistedShuffle.tensorPair (HA.relativeShuffle R T₁ T₂ p q) g
          (TensorProduct.map ((HA.pairMap R S₁ T₁ a ha).f p).hom' LinearMap.id x)
          (TensorProduct.map ((HA.pairMap R S₂ T₂ b hb).f q).hom' LinearMap.id y)) =
      TensorProduct.map ((HA.pairMap R SZ SW s hs).f (p + q)).hom' LinearMap.id
        (TensorProduct.map ((HA.pairMap R _ _ τ hτ).f (p + q)).hom' LinearMap.id
          (TwistedShuffle.tensorPair (HA.relativeShuffle R S₁ S₂ p q) g x y)) := by
  have hab : Set.MapsTo (a.prodMap b) (HA.relativeShuffleSet S₁ S₂)
      (HA.relativeShuffleSet T₁ T₂) := HA.relativeShuffleSet_mapsTo a b ha hb
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul m c₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul n c₂ =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TwistedShuffle.tensorPair_tmul,
        TwistedShuffle.tensorPair_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      have h1 := adjoin_pairMap_shuffle R S₁ S₂ T₁ T₂ a b ha hb p q m n
      have h2 := pairMap_square (R := R) (HA.relativeShuffleSet S₁ S₂)
        (HA.relativeShuffleSet T₁ T₂) SW SZ (a.prodMap b) hab ψ hψ τ hτ s hs (fun m => h m)
        (p + q) (HA.relativeShuffle R S₁ S₂ p q m n)
      exact congrArg (fun t => t ⊗ₜ[R] g c₁ c₂) ((congrArg _ h1.symm).trans h2)

end Algebra

section Chains

variable {R : Type} [CommRing R]
  {chart : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}

/-- The product of the dual orientation lines. -/
def dualProd (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ) :
    Module.Dual R (GA.ObsLine A.lab Finset.univ R) →ₗ[R]
      Module.Dual R (GA.ObsLine B.lab Finset.univ R) →ₗ[R]
        Module.Dual R (GA.ObsLine P.lab Finset.univ R) :=
  ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
    (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _) (finrank_obstruction _ _)

variable (A R) in
/-- The push of coefficient chains of a slice into the deformation space. -/
def pushSlice (I : Finset ι) (K : KSet X) (n : ℕ) :
    (HA.singularPair R (sliceSupport A I K)ᶜ).X n ⊗[R]
        Module.Dual R (GA.ObsLine A.lab Finset.univ R) →ₗ[R]
      (HA.singularPair R (supp A I I K)ᶜ).X n ⊗[R]
        Module.Dual R (GA.ObsLine A.lab Finset.univ R) :=
  TensorProduct.map ((sliceRawMap A R I K).f n).hom LinearMap.id

theorem fixedVal_sliceChainMap (I : Finset ι) (K : KSet X) (n : ℕ)
    (x : (sliceChains A R I K).X n) :
    fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I I K)ᶜ)
        (deformChainAct A R I I K) n (((sliceChainMap A R I K).f n).hom x) =
      pushSlice A R I K n (fixedVal R A.lab Finset.univ
        (HA.singularPair R (sliceSupport A I K)ᶜ) (sliceChainAct A R I K) n x) := rfl

/-- The product chain of two slice chains, before invariance. -/
def rawProd (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (K : KSet X) (L : KSet Y)
    (hm : Set.MapsTo (sliceProd hc I J Φ)
      (HA.relativeShuffleSet (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ)
      (sliceSupport P (productIndex I J) (productSupport K L))ᶜ)
    (p q : ℕ) (x : (sliceChains A R I K).X p) (y : (sliceChains B R J L).X q) :
    (HA.singularPair R (sliceSupport P (productIndex I J) (productSupport K L))ᶜ).X (p + q) ⊗[R]
      Module.Dual R (GA.ObsLine P.lab Finset.univ R) :=
  TensorProduct.map ((HA.pairMap R _ _ (sliceProd hc I J Φ) hm).f (p + q)).hom' LinearMap.id
    (TwistedShuffle.tensorPair
      (HA.relativeShuffle R (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ p q)
      (dualProd Φ hdim)
      (fixedVal R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
        (sliceChainAct A R I K) p x)
      (fixedVal R B.lab Finset.univ (HA.singularPair R (sliceSupport B J L)ᶜ)
        (sliceChainAct B R J L) q y))

/-- Naturality: the formula on the deformation spaces, evaluated on slice chains, is the push of
`rawProd` along the slice map of the product. -/
theorem rawProd_push (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (K : KSet X) (L : KSet Y)
    (ψ : C(↥(deform A I I) × ↥(deform B J J),
      ↥(deform P (productIndex I J) (productIndex I J))))
    (hψm : Set.MapsTo ψ (HA.relativeShuffleSet (supp A I I K)ᶜ (supp B J J L)ᶜ)
      (supp P (productIndex I J) (productIndex I J) (productSupport K L))ᶜ)
    (hcompat : ∀ m : SliceSpace A I × SliceSpace B J,
      sliceMap P (productIndex I J) (sliceProd hc I J Φ m) =
        ψ (sliceMap A I m.1, sliceMap B J m.2))
    (hm : Set.MapsTo (sliceProd hc I J Φ)
      (HA.relativeShuffleSet (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ)
      (sliceSupport P (productIndex I J) (productSupport K L))ᶜ)
    (p q : ℕ) (x : (sliceChains A R I K).X p) (y : (sliceChains B R J L).X q) :
    (TensorProduct.map ((HA.pairMap R _ _ ψ hψm).f (p + q)).hom' LinearMap.id
      (TwistedShuffle.tensorPair
        (HA.relativeShuffle R (supp A I I K)ᶜ (supp B J J L)ᶜ p q)
        (dualProd Φ hdim)
        (fixedVal R A.lab Finset.univ (HA.singularPair R (supp A I I K)ᶜ)
          (deformChainAct A R I I K) p (((sliceChainMap A R I K).f p).hom x))
        (fixedVal R B.lab Finset.univ (HA.singularPair R (supp B J J L)ᶜ)
          (deformChainAct B R J J L) q (((sliceChainMap B R J L).f q).hom y))) :
      (HA.singularPair R
          (supp P (productIndex I J) (productIndex I J) (productSupport K L))ᶜ).X (p + q) ⊗[R]
        Module.Dual R (GA.ObsLine P.lab Finset.univ R)) =
    pushSlice P R (productIndex I J) (productSupport K L) (p + q)
      (rawProd hc I J Φ hdim K L hm p q x y) := by
  rw [fixedVal_sliceChainMap, fixedVal_sliceChainMap]
  unfold pushSlice rawProd sliceRawMap
  exact prod_push (R := R) (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ (supp A I I K)ᶜ
    (supp B J J L)ᶜ (supp P (productIndex I J) (productIndex I J) (productSupport K L))ᶜ
    (sliceSupport P (productIndex I J) (productSupport K L))ᶜ (sliceMap A I)
    (fun _ hm' h => hm' h) (sliceMap B J) (fun _ hm' h => hm' h) ψ hψm (sliceProd hc I J Φ) hm
    (sliceMap P (productIndex I J)) (fun _ hm' h => hm' h) hcompat p q (dualProd Φ hdim)
    (fixedVal R A.lab Finset.univ (HA.singularPair R (sliceSupport A I K)ᶜ)
      (sliceChainAct A R I K) p x)
    (fixedVal R B.lab Finset.univ (HA.singularPair R (sliceSupport B J L)ᶜ)
      (sliceChainAct B R J L) q y)

end Chains

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
