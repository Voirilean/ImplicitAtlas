/-
XT3_FLOER_AUG_ACT_PROD, part 2: the partial exterior product (6.3.2) commutes with the transports
of the atlas maps (Pardon, arXiv:1309.2370v6, Definition 6.3.2).
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Square
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Chain
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Dual
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Degree
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Formula
import ImplicitAtlas.Specs.Full.VA.VirtualExtension

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA (singularPair pairMap relativeShuffleSet relativeShuffle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc
  (rv rin rv_rin rv_injective exists_rin pm_pm pm_congr formula_free)

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

variable (R : Type) [CommRing R]

/-! ### The partial exterior product -/

section Product

variable {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y₁] [CompactSpace Y₁]
  [T2Space Y₁] [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
  {ι κ ι' κ' : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {d e d' e' : ℤ}
  {A : GA.Atlas X₁ ι d} {B : GA.Atlas X₂ κ e} {P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)}
  {A' : GA.Atlas Y₁ ι' d'} {B' : GA.Atlas Y₂ κ' e'}
  {P' : GA.Atlas (Y₁ × Y₂) (ι' ⊕ κ') (d' + e')}
  {c : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}
  {c' : ∀ (I : Finset ι') (J : Finset κ'),
    P'.charts.space (productIndex I J) ≃ₜ A'.charts.space I × B'.charts.space J}

theorem pairMap_hexagon_hom {Z₁ Z₂ Z₃ Z₄ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace Z₃] [TopologicalSpace Z₄]
    {S₁ : Set Z₁} {S₂ : Set Z₂} {S₃ S₃' : Set Z₃} {T₁ T₂ : Set Z₄}
    (α : C(Z₁, Z₂)) (hα : Set.MapsTo α S₁ S₂) (β : C(Z₂, Z₃)) (hβ : Set.MapsTo β S₂ S₃)
    (hm' : Set.MapsTo (ContinuousMap.id Z₃) S₃ S₃')
    (γ : C(Z₁, Z₄)) (hγ : Set.MapsTo γ S₁ T₁) (hm : Set.MapsTo (ContinuousMap.id Z₄) T₁ T₂)
    (ρ : C(Z₄, Z₃)) (hρ : Set.MapsTo ρ T₂ S₃')
    (h : ∀ z, β (α z) = ρ (γ z)) (N : ℕ) (w : (HA.singularPair R S₁).X N) :
    (ModuleCat.Hom.hom ((HA.pairMap R S₃ S₃' (ContinuousMap.id Z₃) hm').f N))
        (((HA.pairMap R S₂ S₃ β hβ).f N).hom'
          (((HA.pairMap R S₁ S₂ α hα).f N).hom' w)) =
      (ModuleCat.Hom.hom ((HA.pairMap R T₂ S₃' ρ hρ).f N))
        ((ModuleCat.Hom.hom ((HA.pairMap R T₁ T₂ (ContinuousMap.id Z₄) hm).f N))
          (((HA.pairMap R S₁ T₁ γ hγ).f N).hom' w)) := by
  simpa only [] using pairMap_hexagon_elem R α hα β hβ hm' γ hγ hm ρ hρ h N w

theorem pp_nat (χ : AtlasMap P P') (φ : AtlasMap A A') (ψ : AtlasMap B B')
    (hidx : ∀ c₀, χ.idx c₀ = Sum.map φ.idx ψ.idx c₀)
    (hl : ∀ a (v : P.lab.E (Sum.inl a)) (v' : A.lab.E a), HEq v v' →
      HEq (χ.obs (Sum.inl a) v) (φ.obs a v'))
    (hr : ∀ b (v : P.lab.E (Sum.inr b)) (v' : B.lab.E b), HEq v v' →
      HEq (χ.obs (Sum.inr b) v) (ψ.obs b v'))
    (hχc : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (K₁ : Finset ι') (K₂ : Finset κ')
      (hK : ∀ a, a ∈ productIndex I₁ I₂ ↔ χ.idx a ∈ productIndex K₁ K₂)
      (h₁ : ∀ a, a ∈ I₁ ↔ φ.idx a ∈ K₁) (h₂ : ∀ b, b ∈ I₂ ↔ ψ.idx b ∈ K₂)
      (z : P.charts.space (productIndex I₁ I₂)),
      c' K₁ K₂ (χ.chart (productIndex I₁ I₂) (productIndex K₁ K₂) hK z) =
        (φ.chart I₁ K₁ h₁ (c I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (c I₁ I₂ z).2))
    (pp : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X₁) (K₂ : KSet X₂),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (hf : PartialProductFormula A B P c pp)
    (pp' : ∀ (I₁ J₁ : Finset ι') (I₂ J₂ : Finset κ') (K₁ : KSet Y₁) (K₂ : KSet Y₂),
      HA.tensorCx ((partialRel A' R I₁ J₁).obj K₁) ((partialRel B' R I₂ J₂).obj K₂) ⟶
        (partialRel P' R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (hf' : PartialProductFormula A' B' P' c' pp')
    (I1 J1 : Finset ι) (I2 J2 : Finset κ) (K1 L1 : Finset ι') (K2 L2 : Finset κ')
    (hI : ∀ a, a ∈ productIndex I1 I2 ↔ χ.idx a ∈ productIndex K1 K2)
    (hJ : ∀ a, a ∈ productIndex J1 J2 ↔ χ.idx a ∈ productIndex L1 L2)
    (hI1 : ∀ a, a ∈ I1 ↔ φ.idx a ∈ K1) (hJ1 : ∀ a, a ∈ J1 ↔ φ.idx a ∈ L1)
    (hI2 : ∀ b, b ∈ I2 ↔ ψ.idx b ∈ K2) (hJ2 : ∀ b, b ∈ J2 ↔ ψ.idx b ∈ L2) :
    HA.tensorMap (partialTransport φ I1 J1 K1 L1 hI1 hJ1 R) (partialTransport ψ I2 J2 K2 L2 hI2 hJ2 R) ≫
        pp' K1 L1 K2 L2 (fullSupport Y₁) (fullSupport Y₂) ≫
          eqToHom (congrArg (partialRel P' R (productIndex K1 K2) (productIndex L1 L2)).obj
            productSupport_fullSupport) =
      pp I1 J1 I2 J2 (fullSupport X₁) (fullSupport X₂) ≫
        eqToHom (congrArg (partialRel P R (productIndex I1 I2) (productIndex J1 J2)).obj
          productSupport_fullSupport) ≫
        partialTransport χ (productIndex I1 I2) (productIndex J1 J2) (productIndex K1 K2)
          (productIndex L1 L2) hI hJ R := by
  apply tensorCx_hom_ext_hom'
  intro n i j hij a b
  rcases Classical.em (∃ p : ℕ, i = d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ)) with hi | hi
  swap
  · have hz : CategoryTheory.Limits.IsZero (((partialRel A R I1 J1).obj (fullSupport X₁)).X i) := by
      refine HA.regrade_isZero_of_lt R _ i _ ?_
      by_contra h
      exact hi ⟨(d + (GA.dimE A.lab Finset.univ : ℤ) - i).toNat, by omega⟩
    have ha : a = 0 := by
      have := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a
      exact this
    have e0 : HA.tensorIn ((partialRel A R I1 J1).obj (fullSupport X₁))
        ((partialRel B R I2 J2).obj (fullSupport X₂)) n i j hij (a ⊗ₜ[R] b) = 0 := by
      rw [ha, TensorProduct.zero_tmul, map_zero]
    rw [e0, map_zero, map_zero]
  rcases Classical.em (∃ q : ℕ, j = e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) with hj | hj
  swap
  · have hz : CategoryTheory.Limits.IsZero (((partialRel B R I2 J2).obj (fullSupport X₂)).X j) := by
      refine HA.regrade_isZero_of_lt R _ j _ ?_
      by_contra h
      exact hj ⟨(e + (GA.dimE B.lab Finset.univ : ℤ) - j).toNat, by omega⟩
    have hb : b = 0 := by
      have := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) b
      exact this
    have e0 : HA.tensorIn ((partialRel A R I1 J1).obj (fullSupport X₁))
        ((partialRel B R I2 J2).obj (fullSupport X₂)) n i j hij (a ⊗ₜ[R] b) = 0 := by
      rw [hb, TensorProduct.tmul_zero, map_zero]
    rw [e0, map_zero, map_zero]
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  obtain ⟨x, rfl⟩ := exists_rin R (d + (GA.dimE A.lab Finset.univ : ℤ))
    (twistedChains A R I1 J1 (fullSupport X₁)) i p hp a
  obtain ⟨y, rfl⟩ := exists_rin R (e + (GA.dimE B.lab Finset.univ : ℤ))
    (twistedChains B R I2 J2 (fullSupport X₂)) j q hq b
  obtain ⟨Φ, θ, hθ, hdim, hΦ, hθm, F⟩ :=
    formula_pq R A B P c pp hf I1 J1 I2 J2 (fullSupport X₁) (fullSupport X₂)
  obtain ⟨Φ', θ', hθ', hdim', hΦ', hθm', F'⟩ :=
    formula_pq R A' B' P' c' pp' hf' K1 L1 K2 L2 (fullSupport Y₁) (fullSupport Y₂)
  have eA : d + (GA.dimE A.lab Finset.univ : ℤ) = d' + (GA.dimE A'.lab Finset.univ : ℤ) := φ.total_eq
  have eB : e + (GA.dimE B.lab Finset.univ : ℤ) = e' + (GA.dimE B'.lab Finset.univ : ℤ) := ψ.total_eq
  have eP : d + e + (GA.dimE P.lab Finset.univ : ℤ) = d' + e' + (GA.dimE P'.lab Finset.univ : ℤ) :=
    χ.total_eq
  have hp' : i = d' + (GA.dimE A'.lab Finset.univ : ℤ) - (p : ℤ) := by rw [← eA]; exact hp
  have hq' : j = e' + (GA.dimE B'.lab Finset.univ : ℤ) - (q : ℤ) := by rw [← eB]; exact hq
  have hD : n = d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) := by
    rw [← hdim]
    push_cast
    omega
  have hD' : n = d' + e' + (GA.dimE P'.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) := by
    rw [← eP]
    exact hD
  have hL : ((HA.tensorMap (partialTransport φ I1 J1 K1 L1 hI1 hJ1 R)
        (partialTransport ψ I2 J2 K2 L2 hI2 hJ2 R)).f n).hom'
        (HA.tensorIn _ _ n i j hij
          (rin R (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I1 J1 (fullSupport X₁))
              i p hp x ⊗ₜ[R]
            rin R (e + (GA.dimE B.lab Finset.univ : ℤ)) (twistedChains B R I2 J2 (fullSupport X₂))
              j q hq y)) =
      HA.tensorIn ((partialRel A' R K1 L1).obj (fullSupport Y₁))
        ((partialRel B' R K2 L2).obj (fullSupport Y₂)) n i j hij
        (rin R (d' + (GA.dimE A'.lab Finset.univ : ℤ)) (twistedChains A' R K1 L1 (fullSupport Y₁))
            i p hp' ((twistedTransport φ I1 J1 K1 L1 hI1 hJ1 R).f p x) ⊗ₜ[R]
          rin R (e' + (GA.dimE B'.lab Finset.univ : ℤ)) (twistedChains B' R K2 L2 (fullSupport Y₂))
            j q hq' ((twistedTransport ψ I2 J2 K2 L2 hI2 hJ2 R).f q y)) := by
    refine (HA.tensorMapAux_in _ _ n i j hij _ _).trans ?_
    rw [partialTransport_rin R φ I1 J1 K1 L1 hI1 hJ1 i p hp hp',
      partialTransport_rin R ψ I2 J2 K2 L2 hI2 hJ2 j q hq hq']
  rw [HomologicalComplex.comp_f]
  rw [HomologicalComplex.comp_f]
  rw [HomologicalComplex.comp_f]
  rw [HomologicalComplex.comp_f]
  rw [hom'_comp_apply, hom'_comp_apply, hom'_comp_apply, hom'_comp_apply]
  rw [hL]
  repeat rw [hom'_eq_concrete]
  apply rv_injective R (d' + e' + (GA.dimE P'.lab Finset.univ : ℤ))
    (twistedChains P' R (productIndex K1 K2) (productIndex L1 L2) (fullSupport (Y₁ × Y₂))) n
    (p + q) hD'
  apply fixedVal_injective R P'.lab Finset.univ _
    (deformChainAct P' R (productIndex K1 K2) (productIndex L1 L2) (fullSupport (Y₁ × Y₂))) (p + q)
  have hm : Set.MapsTo (ContinuousMap.id ↥(deform P (productIndex I1 I2) (productIndex J1 J2)))
      (supp P (productIndex I1 I2) (productIndex J1 J2)
        (productSupport (fullSupport X₁) (fullSupport X₂)))ᶜ
      (supp P (productIndex I1 I2) (productIndex J1 J2) (fullSupport (X₁ × X₂)))ᶜ := by
    rw [productSupport_fullSupport]
    exact fun _ h => h
  have hm' : Set.MapsTo (ContinuousMap.id ↥(deform P' (productIndex K1 K2) (productIndex L1 L2)))
      (supp P' (productIndex K1 K2) (productIndex L1 L2)
        (productSupport (fullSupport Y₁) (fullSupport Y₂)))ᶜ
      (supp P' (productIndex K1 K2) (productIndex L1 L2) (fullSupport (Y₁ × Y₂)))ᶜ := by
    rw [productSupport_fullSupport]
    exact fun _ h => h
  rw [fixedVal_rv_eqToHom R P' _ _ productSupport_fullSupport hm' n (p + q) hD',
    F' p q _ _ n i j hp' hq' hij hD',
    rv_partialTransport R χ _ _ _ _ hI hJ n (p + q) hD hD', twisted_val R χ,
    fixedVal_rv_eqToHom R P _ _ productSupport_fullSupport hm n (p + q) hD,
    F p q x y n i j hp hq hij hD]
  have es : (d' + (GA.dimE A'.lab Finset.univ : ℤ)) *
          (e' + (GA.dimE B'.lab Finset.univ : ℤ) - (q : ℤ)) +
        (GA.dimE A'.lab Finset.univ : ℤ) * e' =
      (d + (GA.dimE A.lab Finset.univ : ℤ)) *
          (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ)) +
        (GA.dimE A.lab Finset.univ : ℤ) * e := by
    rw [eA, eB, dimE_eq (φ.fin _ _ φ.mem_univ), ψ.dim_eq]
  have hsA : Set.MapsTo (deformTo φ I1 J1 K1 L1 hI1 hJ1) (supp A I1 J1 (fullSupport X₁))ᶜ
      (supp A' K1 L1 (fullSupport Y₁))ᶜ :=
    fun z hz hz' => hz ((deformTo_mem_supp_iff φ I1 J1 K1 L1 hI1 hJ1 z).1 hz')
  have hsB : Set.MapsTo (deformTo ψ I2 J2 K2 L2 hI2 hJ2) (supp B I2 J2 (fullSupport X₂))ᶜ
      (supp B' K2 L2 (fullSupport Y₂))ᶜ :=
    fun z hz hz' => hz ((deformTo_mem_supp_iff ψ I2 J2 K2 L2 hI2 hJ2 z).1 hz')
  apply tensorPair_square_smul
  case ha => exact twisted_val R φ I1 J1 K1 L1 hI1 hJ1 p x
  case hb => exact twisted_val R ψ I2 J2 K2 L2 hI2 hJ2 q y
  case hc => exact congrArg (HA.shiftSign R) es
  case h₁ => exact fun u v => adjoin_pairMap_shuffle R _ _ _ _ _ _ hsA hsB p q u v
  case h₂ => exact prodDual_obs R χ φ ψ hidx hl hr Φ hΦ Φ' hΦ' hdim hdim'
  intro w
  exact pairMap_hexagon_hom R
    ((deformTo φ I1 J1 K1 L1 hI1 hJ1).prodMap (deformTo ψ I2 J2 K2 L2 hI2 hJ2))
    (HA.relativeShuffleSet_mapsTo _ _ hsA hsB)
    θ' hθ' hm' θ hθ hm
    (deformTo χ (productIndex I1 I2) (productIndex J1 J2) (productIndex K1 K2)
      (productIndex L1 L2) hI hJ)
    (fun p hp hq => hp ((deformTo_mem_supp_iff χ (productIndex I1 I2) (productIndex J1 J2)
      (productIndex K1 K2) (productIndex L1 L2) hI hJ p).1 hq))
    (fun z => (deformTo_sum χ φ ψ hidx hl hr hχc Φ hΦ Φ' hΦ' I1 J1 I2 J2 K1 L1 K2 L2 hI hJ
      hI1 hJ1 hI2 hJ2 θ hθm θ' hθm' z).symm) (p + q) w

end Product

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
