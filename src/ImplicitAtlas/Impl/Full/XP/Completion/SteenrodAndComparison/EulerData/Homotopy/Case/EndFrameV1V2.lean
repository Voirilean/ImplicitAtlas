import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Frame
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndAtlasMap
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndFrameV2

/-!
# Core local frame equality `v₁ = v₂` (`EndFrameV1V2`)

Splits the product-chart comparison into three compact lemmas:
* `endFrames_ha2_bd`: pushes the local class `a₂` along `Φ_M` to `a₂_bd` on `M_bd`.
* `endFrames_hchi_a2`: transports the `IsCylEndFrame` conclusion along `idObsRn` and cancels
  `(σ⁻¹ : ℤ) • _ ⊗ₜ (σ : ℤ) • _`.
* `endFrames_v1_eq_v2`: combines `exists_product`, `hcanon`, `endFrames_ha2_bd`, `hend`, and
  `endFrames_hchi_a2` to conclude `v₁ = v₂`.
-/

open CategoryTheory TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Full.HA.Impl.LocalCross

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

private def t2SpaceRn (k : ℕ) : T2Space (VFC.Rn k) :=
  ⟨fun x y hxy => by
    have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra h
      push_neg at h
      exact hxy (by ext i; exact h i)
    obtain ⟨i, hi⟩ := hex
    have hf : Continuous (fun z : VFC.Rn k => z i) := (EuclideanSpace.proj i).continuous
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨(fun z : VFC.Rn k => z i) ⁻¹' Set.Iio ((x i + y i) / 2),
        (fun z : VFC.Rn k => z i) ⁻¹' Set.Ioi ((x i + y i) / 2),
        isOpen_Iio.preimage hf, isOpen_Ioi.preimage hf, ?_, ?_, ?_⟩
      · show x i < (x i + y i) / 2; linarith
      · show (x i + y i) / 2 < y i; linarith
      · exact Set.disjoint_left.mpr fun z (h1 : z i < _) (h2 : _ < z i) => by linarith
    · refine ⟨(fun z : VFC.Rn k => z i) ⁻¹' Set.Ioi ((x i + y i) / 2),
        (fun z : VFC.Rn k => z i) ⁻¹' Set.Iio ((x i + y i) / 2),
        isOpen_Ioi.preimage hf, isOpen_Iio.preimage hf, ?_, ?_, ?_⟩
      · show (x i + y i) / 2 < x i; linarith
      · show y i < (x i + y i) / 2; linarith
      · exact Set.disjoint_left.mpr fun z (h1 : _ < z i) (h2 : z i < _) => by linarith⟩

private def prodT2 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : T2Space X) (hY : T2Space Y) : T2Space (X × Y) :=
  ⟨fun a b hab => by
    by_cases h1 : a.1 ≠ b.1
    · obtain ⟨u, v, hu, hv, ha, hb, hd⟩ := @t2_separation X _ hX a.1 b.1 h1
      exact ⟨Prod.fst ⁻¹' u, Prod.fst ⁻¹' v, hu.preimage continuous_fst, hv.preimage continuous_fst,
        ha, hb, hd.preimage Prod.fst⟩
    · push_neg at h1
      have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
      obtain ⟨u, v, hu, hv, ha, hb, hd⟩ := @t2_separation Y _ hY a.2 b.2 h2
      exact ⟨Prod.snd ⁻¹' u, Prod.snd ⁻¹' v, hu.preimage continuous_snd, hv.preimage continuous_snd,
        ha, hb, hd.preimage Prod.snd⟩⟩

private theorem t2Space_of_inj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hi : Function.Injective f) (hc : Continuous f) : T2Space X :=
  ⟨fun a b hab => by
    obtain ⟨u, v, hu, hv, ha, hb', hd⟩ := t2_separation (hi.ne hab)
    exact ⟨f ⁻¹' u, f ⁻¹' v, hu.preimage hc, hv.preimage hc, ha, hb', hd.preimage f⟩⟩

section AbstractCrossHelpers

variable {R : Type} [CommRing R]

/-- Abstract transport of the `a₂` cross-product relation along `Φ_M` and `id × g_bd`. -/
theorem endFrames_ha2_bd
    {X₀ Y₀ Ybd M₀ M_bd : Type}
    [TopologicalSpace X₀] [TopologicalSpace Y₀] [TopologicalSpace Ybd]
    [TopologicalSpace M₀] [TopologicalSpace M_bd]
    (l : HA.RelativeShuffleLeibniz R)
    (r d₀ d_bd : ℕ) (hd : d_bd = d₀)
    (x₀ : X₀) (y₀ : Y₀) (ybd : Ybd) (z₀ : M₀) (z_bd : M_bd)
    (ι₀ : C(M₀, X₀ × Y₀)) (ι_bd : C(M_bd, X₀ × Ybd))
    (g_bd : C(Y₀, Ybd)) (Φ : C(M₀, M_bd))
    (hsq : ι_bd.comp Φ = ((ContinuousMap.id X₀).prodMap g_bd).comp ι₀)
    (mι : Set.MapsTo ι₀ {z₀}ᶜ {(x₀, y₀)}ᶜ)
    (mΦ : Set.MapsTo Φ {z₀}ᶜ {z_bd}ᶜ)
    (mι_bd : Set.MapsTo ι_bd {z_bd}ᶜ {(x₀, ybd)}ᶜ)
    (hm_gbd : Set.MapsTo g_bd {y₀}ᶜ {ybd}ᶜ)
    (midGbd : Set.MapsTo ((ContinuousMap.id X₀).prodMap g_bd) {(x₀, y₀)}ᶜ {(x₀, ybd)}ᶜ)
    (g1 : HA.pointH R x₀ r) (v₂ : HA.pointH R y₀ d₀) (u_bd : HA.pointH R ybd d_bd)
    (hv2_bd : HA.pointMap R y₀ ybd d₀ g_bd hm_gbd v₂ =
      HA.relCast R (congrArg (HA.pointH R ybd) hd) u_bd)
    (a₂ : HA.pointH R z₀ (r + d₀))
    (ha₂ : HA.pointMap R z₀ (x₀, y₀) (r + d₀) ι₀ mι a₂ =
      HA.pointCross R l x₀ y₀ r d₀ (g1 ⊗ₜ[R] v₂)) :
    HA.pointMap R z_bd (x₀, ybd) (r + d₀) ι_bd mι_bd
        (HA.pointMap R z₀ z_bd (r + d₀) Φ mΦ a₂) =
      HA.relCast R (congrArg (HA.pointH R (x₀, ybd)) (congrArg (r + ·) hd))
        (HA.pointCross R l x₀ ybd r d_bd (g1 ⊗ₜ[R] u_bd)) := by
  have hpm1 : HA.pointMap R z_bd (x₀, ybd) (r + d₀) ι_bd mι_bd
      (HA.pointMap R z₀ z_bd (r + d₀) Φ mΦ a₂) =
      HA.pointMap R (x₀, y₀) (x₀, ybd) (r + d₀) ((ContinuousMap.id X₀).prodMap g_bd) midGbd
        (HA.pointMap R z₀ (x₀, y₀) (r + d₀) ι₀ mι a₂) :=
    pointMap_comp_relCast (R := R) Φ ι_bd ι₀ ((ContinuousMap.id X₀).prodMap g_bd) hsq
      z₀ z_bd (x₀, y₀) (x₀, ybd) mΦ mι_bd mι midGbd rfl a₂
  rw [hpm1, ha₂]
  have hcr := HA.Impl.LocalCross.pointCross_natural (R := R) l
    x₀ y₀ x₀ ybd (ContinuousMap.id X₀) g_bd (fun _ h => h) hm_gbd midGbd r d₀ g1 v₂
  have hid_r : HA.pointMap R x₀ x₀ r (ContinuousMap.id X₀) (fun _ h => h) g1 = g1 :=
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id R x₀ r
      (ContinuousMap.id X₀) (fun _ => rfl) (fun _ h => h) g1
  rw [hcr, hid_r, hv2_bd]
  have hcr_cast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : HA.pointH R x₀ r) (b : HA.pointH R ybd k₁),
      HA.pointCross R l x₀ ybd r k₂ (a ⊗ₜ[R] HA.relCast R (congrArg (HA.pointH R ybd) hk) b) =
        HA.relCast R (congrArg (HA.pointH R (x₀, ybd)) (congrArg (r + ·) hk))
          (HA.pointCross R l x₀ ybd r k₁ (a ⊗ₜ[R] b)) := by
    intro k₁ k₂ hk a b; subst hk; rfl
  exact hcr_cast hd g1 u_bd

/-- Abstract transport of `hχa₂_bd` along `id × obsUp` cancelling `(σ⁻¹) • _ ⊗ₜ σ • _`. -/
theorem endFrames_hchi_a2
    {Xn E₁ E₂ M₀ M_bd : Type}
    [TopologicalSpace Xn] [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace M₀] [TopologicalSpace M_bd]
    (l : HA.RelativeShuffleLeibniz R) (σ : ℤˣ)
    (n d₁ d₂ k : ℕ) (hd : d₁ = d₂) (hk : n + d₂ = k)
    (x₀ : Xn) (e₁ : E₁) (e₂ : E₂) (z₀ : M₀) (z_bd : M_bd)
    (χ₀ : C(M₀, Xn × E₂)) (χ_bd : C(M_bd, Xn × E₁))
    (obsMap : C(E₁, E₂)) (Φ : C(M₀, M_bd))
    (hsq : ((ContinuousMap.id Xn).prodMap obsMap).comp (χ_bd.comp Φ) = χ₀)
    (mχ : Set.MapsTo χ₀ {z₀}ᶜ {(x₀, e₂)}ᶜ)
    (mΦ : Set.MapsTo Φ {z₀}ᶜ {z_bd}ᶜ)
    (mχ_bd : Set.MapsTo χ_bd {z_bd}ᶜ {(x₀, e₁)}ᶜ)
    (hmObs : Set.MapsTo obsMap {e₁}ᶜ {e₂}ᶜ)
    (midObs : Set.MapsTo ((ContinuousMap.id Xn).prodMap obsMap) {(x₀, e₁)}ᶜ {(x₀, e₂)}ᶜ)
    (u_left u_left₀ : HA.pointH R x₀ n) (hu_left : u_left = ((σ⁻¹ : ℤˣ) : ℤ) • u_left₀)
    (w₁ : HA.pointH R e₁ d₁) (w₂ : HA.pointH R e₂ d₂)
    (hw : HA.pointMap R e₁ e₂ d₁ obsMap hmObs w₁ =
      HA.relCast R (congrArg (HA.pointH R e₂) hd.symm) w₂)
    (a₂ : HA.pointH R z₀ k)
    (hχa₂_bd : HA.pointMap R z_bd (x₀, e₁) k χ_bd mχ_bd (HA.pointMap R z₀ z_bd k Φ mΦ a₂) =
      HA.relCast R (congrArg (HA.pointH R (x₀, e₁)) ((congrArg (n + ·) hd).trans hk))
        (HA.pointCross R l x₀ e₁ n d₁ (u_left ⊗ₜ[R] ((σ : ℤ) • w₁)))) :
    HA.pointMap R z₀ (x₀, e₂) k χ₀ mχ a₂ =
      HA.relCast R (congrArg (HA.pointH R (x₀, e₂)) hk)
        (HA.pointCross R l x₀ e₂ n d₂ (u_left₀ ⊗ₜ[R] w₂)) := by
  subst hd
  let idObs := (ContinuousMap.id Xn).prodMap obsMap
  have hpm2 : HA.pointMap R z₀ (x₀, e₂) k χ₀ mχ a₂ =
      HA.pointMap R (x₀, e₁) (x₀, e₂) k idObs midObs
        (HA.pointMap R z_bd (x₀, e₁) k χ_bd mχ_bd (HA.pointMap R z₀ z_bd k Φ mΦ a₂)) := by
    have h1 : HA.pairMap R {z₀}ᶜ {(x₀, e₂)}ᶜ χ₀ mχ =
        (HA.pairMap R {z₀}ᶜ {z_bd}ᶜ Φ mΦ ≫ HA.pairMap R {z_bd}ᶜ {(x₀, e₁)}ᶜ χ_bd mχ_bd) ≫
        HA.pairMap R {(x₀, e₁)}ᶜ {(x₀, e₂)}ᶜ idObs midObs := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      exact VA.RelativePartial.pairCongr (fun z => (congrArg (fun g => g z) hsq).symm)
    have h2 := ConcreteCategory.congr_hom
      (congrArg (fun f => HomologicalComplex.homologyMap f k) h1) a₂
    simpa only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] using h2
  rw [hpm2, hχa₂_bd]
  have hdeg_pt : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (u : HA.pointH R (x₀, e₁) k₁),
      HA.pointMap R (x₀, e₁) (x₀, e₂) k₂ idObs midObs (HA.relCast R (congrArg (HA.pointH R _) h) u) =
        HA.relCast R (congrArg (HA.pointH R _) h) (HA.pointMap R (x₀, e₁) (x₀, e₂) k₁ idObs midObs u) := by
    intro k₁ k₂ h u; subst h; rfl
  rw [hdeg_pt hk]
  have hcr := HA.Impl.LocalCross.pointCross_natural (R := R) l
    x₀ e₁ x₀ e₂ (ContinuousMap.id Xn) obsMap (fun _ h => h) hmObs midObs n d₁ u_left ((σ : ℤ) • w₁)
  have hid_n : HA.pointMap R x₀ x₀ n (ContinuousMap.id Xn) (fun _ h => h) u_left = u_left :=
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id R x₀ n
      (ContinuousMap.id Xn) (fun _ => rfl) (fun _ h => h) u_left
  have hright_smul : HA.pointMap R e₁ e₂ d₁ obsMap hmObs ((σ : ℤ) • w₁) = (σ : ℤ) • w₂ := by
    rw [map_zsmul_lm (HA.pointMap R e₁ e₂ d₁ obsMap hmObs) σ w₁, hw]; rfl
  dsimp only [idObs]
  rw [hcr, hid_n, hu_left, hright_smul]
  have hsmul_cancel : ∀ {A' B' : Type} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
      (a : A') (b : B'),
      (((σ⁻¹ : ℤˣ) : ℤ) • a) ⊗ₜ[R] ((σ : ℤ) • b) = a ⊗ₜ[R] b := fun a b => by
    rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
      TensorProduct.smul_tmul, smul_smul]
    have h1 : (((σ⁻¹ : ℤˣ) : ℤ) : R) * (((σ : ℤˣ) : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Int.cast_one]
    rw [h1, one_smul]
  rw [hsmul_cancel]

end AbstractCrossHelpers

section ConcreteV1V2

variable {R : Type} [CommRing R]
  {B : Type} [TopologicalSpace B] [hT2B : T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

local instance (priority := high) : T2Space ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨fun x y hxy => by
    have hne : (x.val : ℝ) ≠ y.val := Subtype.coe_ne_coe.mpr hxy
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        isOpen_Iio.preimage continuous_subtype_val,
        isOpen_Ioi.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show x.val < (x.val + y.val) / 2; linarith
      · show (x.val + y.val) / 2 < y.val; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : z.val < _) (hz2 : _ < z.val) => by linarith
    · refine ⟨Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        isOpen_Ioi.preimage continuous_subtype_val,
        isOpen_Iio.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show (x.val + y.val) / 2 < x.val; linarith
      · show y.val < (x.val + y.val) / 2; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : _ < z.val) (hz2 : z.val < _) => by linarith⟩

local instance (priority := high) : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space

variable {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
  {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
  (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀)
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
  (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
  (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
  (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (emb : ↥(↑S₀ : Set ι₀) ↪ κ)
  (hemb : ∀ a : ↥(↑S₀ : Set ι₀), φ (emb a) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum a.val))
  (l : HA.RelativeShuffleLeibniz R) (σ : ℤˣ)
  (Otilde : GA.OrientationSystem ↥(famZeros S) R)
  (θtilde : CylFibreComparison R S Otilde)
  (etilde : GA.OrientationIdentification (boundaryAtlas S φ hv) R Otilde)
  (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
  (θ : FibreComparison R s₀ O)

set_option maxHeartbeats 1200000 in
/-- Core equality `v₁ = v₂` in `HA.pointH R y₀ (GA.regDim A₀.toGA Kι)` using `exists_product`,
`hcanon`, `hend`, `endFrames_ha2_bd`, and `endFrames_hchi_a2`. -/
theorem endFrames_v1_eq_v2
    (e : GA.OrientationIdentification A₀.toGA R O)
    (hend : IsCylEndFrame R S φ hv l t₀ σ Otilde θtilde etilde)
    (hcanon : IsCanonicalSectionFrame R s₀ A₀ l O θ e)
    (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ))
    (K : Finset ↥(↑S₀ : Set ι₀))
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (hg_bd_open : IsOpenEmbedding (endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK))
    (x : ↥(VFC.zeros s₀))
    (y₀ : A₀.toGA.Regular (GA.upSet (↑S₀ : Set ι₀) K))
    (ybd : GA.BoundaryRegular (boundaryAtlas S φ hv) (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I))
    (hg_bd_y₀ : endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK y₀ = ybd)
    (hm_gbd : Set.MapsTo (endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK) {y₀}ᶜ {ybd}ᶜ)
    (hp₀ : GA.Foot A₀.toGA.transitions ∅ (GA.upSet (↑S₀ : Set ι₀) K) y₀.val (A₀.toGA.base x))
    (hy₀_notbd : y₀.val ∉ A₀.toGA.charts.bd (GA.upSet (↑S₀ : Set ι₀) K))
    (hp_tilde : GA.Foot (boundaryAtlas S φ hv).transitions ∅
      (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ybd.val.val
      ((boundaryAtlas S φ hv).base (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val))
    (hdimE_eq : GA.dimE (boundaryAtlas S φ hv).lab (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) =
      GA.dimE A₀.toGA.lab (GA.upSet (↑S₀ : Set ι₀) K))
    (hregDim_bd : GA.regDim (boundaryAtlas S φ hv)
      (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) - 1 =
      GA.regDim A₀.toGA (GA.upSet (↑S₀ : Set ι₀) K))
    (s : O.fiber x)
    (wIκ : GA.ObsLine (boundaryAtlas S φ hv).lab (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) R)
    (wKι : GA.ObsLine A₀.toGA.lab (GA.upSet (↑S₀ : Set ι₀) K) R)
    (hmObs : Set.MapsTo (⟨obsUpEquiv A₀ S₀ φ emb hemb hIK,
          (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩ :
          C(GA.E (boundaryAtlas S φ hv).lab (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I),
            GA.E A₀.toGA.lab (GA.upSet (↑S₀ : Set ι₀) K)))
        {(0 : GA.E (boundaryAtlas S φ hv).lab (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I))}ᶜ
        {(0 : GA.E A₀.toGA.lab (GA.upSet (↑S₀ : Set ι₀) K))}ᶜ)
    (hw_eq : HA.pointMap R
        (0 : GA.E (boundaryAtlas S φ hv).lab (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I))
        (0 : GA.E A₀.toGA.lab (GA.upSet (↑S₀ : Set ι₀) K))
        (GA.dimE (boundaryAtlas S φ hv).lab (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I))
        ⟨obsUpEquiv A₀ S₀ φ emb hemb hIK, (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩ hmObs wIκ =
      HA.relCast R (congrArg (HA.pointH R (0 : GA.E A₀.toGA.lab (GA.upSet (↑S₀ : Set ι₀) K)))
        hdimE_eq.symm) wKι)
    (v₂ : HA.pointH R y₀ (GA.regDim A₀.toGA (GA.upSet (↑S₀ : Set ι₀) K)))
    (t_tilde : Otilde.fiber (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val)
    (ht_tilde_θ : θtilde (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val t_tilde = ((σ⁻¹ : ℤˣ) : ℤ) • θ x s)
    (hv2_bd : HA.pointMap R y₀ ybd (GA.regDim A₀.toGA (GA.upSet (↑S₀ : Set ι₀) K))
        (endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK) hm_gbd v₂ =
      HA.relCast R (congrArg (HA.pointH R ybd) hregDim_bd)
        ((eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv)
          (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ybd.val ybd.property R)).hom
          (etilde (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)
            (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val ybd.val hp_tilde t_tilde wIκ))) :
    (eqToHom (GA.chartLine_of_not_bd A₀.toGA (GA.upSet (↑S₀ : Set ι₀) K) y₀ hy₀_notbd R)).hom
      (e (GA.upSet (↑S₀ : Set ι₀) K) x y₀ hp₀ s wKι) = v₂ := by
  let Iκ := GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I
  let Kι := GA.upSet (↑S₀ : Set ι₀) K
  let hch := endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK
  let g_bd := endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK
  let v₁ : HA.pointH R y₀ (GA.regDim A₀.toGA Kι) :=
    (eqToHom (GA.chartLine_of_not_bd A₀.toGA Kι y₀ hy₀_notbd R)).hom (e Kι x y₀ hp₀ s wKι)
  change v₁ = v₂
  have hfoot0 := (sectionFoot_iff s₀ (toThickening A₀.datum) ∅ Kι (Finset.empty_subset Kι)
    y₀.val (A₀.toGA.base x)).mp hp₀
  have hy₀x : x.val = y₀.val.val.1 := hfoot0.2.1
  have hy₀2 : y₀.val.val.2 = 0 := funext fun a => hfoot0.1 a (Finset.not_mem_empty _)
  obtain ⟨m, hm, κ_ch, hκ_ch, M₀, hyM₀, ψ₀, hψ₀, h00, hbase₀, heq₀⟩ :=
    exists_product s₀ (toThickening A₀.datum) Kι (A₀.toGA.reg_open Kι) y₀ x.val hy₀x
  have hdK : GA.dimE A₀.toGA.lab Kι = ∑ a ∈ Kι, (A₀.datum a).dim := by
    have h := GA.Trivial.dim_eq (sectionCharts s₀ (toThickening A₀.datum)) Kι
    exact_mod_cast h
  have hqK : m = GA.regDim A₀.toGA Kι := by
    show m = ((n : ℤ) - r + (GA.dimE A₀.toGA.lab Kι : ℤ)).toNat
    rw [hdK]; omega
  subst hqK
  have hk_eq : n + GA.dimE A₀.toGA.lab Kι = r + GA.regDim A₀.toGA Kι := by omega
  let e₀ := trivializationAt (VFC.Rn r) E x.val
  have hx₀ : x.val ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val
  let c := chartAt (VFC.Rn n) x.val
  let z₀ : M₀ := ⟨(0, y₀), hyM₀⟩
  let ι₀ : C(M₀, VFC.Rn r × A₀.toGA.Regular Kι) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι₀ : Topology.IsOpenEmbedding ι₀ := M₀.2.isOpenEmbedding_subtypeVal
  have hχc : Continuous fun z : M₀ => (c (ψ₀ z).1 - c x.val, (ψ₀ z).2) :=
    (Continuous.sub (c.continuousOn.comp_continuous (continuous_fst.comp ψ₀.continuous)
      fun z => (hbase₀ z).2) continuous_const).prod_mk (continuous_snd.comp ψ₀.continuous)
  let χ₀ : C(M₀, VFC.Rn n × GA.E A₀.toGA.lab Kι) := ⟨_, hχc⟩
  have hχ₀ : Topology.IsOpenEmbedding χ₀ := by
    let T : PartialHomeomorph (B × Obs (fun a => (A₀.datum a).dim) Kι)
        (VFC.Rn n × Obs (fun a => (A₀.datum a).dim) Kι) :=
      (c.prod (PartialHomeomorph.refl _)).trans (Homeomorph.addRight (-(c x.val), 0)).toPartialHomeomorph
    have hT : ∀ z, ψ₀ z ∈ T.source := fun z => ⟨⟨(hbase₀ z).2, trivial⟩, trivial⟩
    let ψ' : M₀ → T.source := fun z => ⟨ψ₀ z, hT z⟩
    have hψ' : Topology.IsOpenEmbedding ψ' :=
      (T.open_source.isOpenEmbedding_subtypeVal.of_comp_iff ψ').1 hψ₀
    have e_eq : ⇑χ₀ = T.source.restrict T ∘ ψ' := by
      funext z; refine Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm
    rw [e_eq]
    exact T.isOpenEmbedding_restrict.comp hψ'
  have mι : Set.MapsTo ι₀ {z₀}ᶜ {((0 : VFC.Rn r), y₀)}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr (hι₀.injective (Set.mem_singleton_iff.mp h)))
  have hχz : χ₀ z₀ = (0, 0) := by
    show (c (ψ₀ z₀).1 - c x.val, (ψ₀ z₀).2) = (0, 0)
    rw [h00 z₀ rfl, ← hy₀x, sub_self, hy₀2]
  have mχ : Set.MapsTo χ₀ {z₀}ᶜ {((0 : VFC.Rn n), (0 : GA.E A₀.toGA.lab Kι))}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr (hχ₀.injective ((Set.mem_singleton_iff.mp h).trans hχz.symm)))
  have hT2_obs : T2Space (Obs (fun a => (A₀.datum a).dim) Kι) :=
    @Pi.t2Space ↥Kι (fun a => VFC.Rn (A₀.datum a.val).dim) _ (fun a => t2SpaceRn (A₀.datum a.val).dim)
  have hT2_E : T2Space (GA.E A₀.toGA.lab Kι) := hT2_obs
  have hT2_prodB : T2Space (B × Obs (fun a => (A₀.datum a).dim) Kι) :=
    prodT2 hT2B hT2_obs
  have hT2_sp : T2Space (A₀.toGA.charts.space Kι) :=
    @t2Space_of_inj _ _ _ _ hT2_prodB Subtype.val Subtype.val_injective continuous_subtype_val
  have hT2_reg : T2Space (A₀.toGA.Regular Kι) :=
    @t2Space_of_inj _ _ _ _ hT2_sp Subtype.val Subtype.val_injective continuous_subtype_val
  have hT2_dom1 : T2Space (VFC.Rn r × A₀.toGA.Regular Kι) :=
    prodT2 (t2SpaceRn r) hT2_reg
  have hT2_dom2 : T2Space (VFC.Rn n × GA.E A₀.toGA.lab Kι) :=
    prodT2 (t2SpaceRn n) hT2_E
  have bι := @pointMap_bijective R _ M₀ (VFC.Rn r × A₀.toGA.Regular Kι) _ _ hT2_dom1
    ι₀ hι₀ z₀ ((0 : VFC.Rn r), y₀) rfl (r + GA.regDim A₀.toGA Kι) mι
  have bχ := @pointMap_bijective R _ M₀ (VFC.Rn n × GA.E A₀.toGA.lab Kι) _ _ hT2_dom2
    χ₀ hχ₀ z₀ ((0 : VFC.Rn n), 0) hχz (r + GA.regDim A₀.toGA Kι) mχ
  have crossR : Function.Bijective (HA.pointCross R l (0 : VFC.Rn r) y₀ r (GA.regDim A₀.toGA Kι)) := by
    letI : T2Space (VFC.Rn r) := t2SpaceRn r
    letI : T2Space (A₀.toGA.Regular Kι) := hT2_reg
    exact pointCrossLocalIso R l _ _ _ _ (PartialHomeomorph.refl (VFC.Rn r)) κ_ch trivial hκ_ch
  obtain ⟨gR⟩ := rankOne_model R r
  let oR : vectorOrientation R r (E x.val) ≃ₗ[R] HA.pointH R (0 : VFC.Rn r) r :=
    orientPoint R r (e₀.continuousLinearEquivAt ℝ x.val hx₀)
  let ε : vectorOrientation R r (E x.val) := oR.symm (gR 1)
  have hε : HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
      (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx₀) ε) = gR 1 := by
    rw [← orientPoint_apply]
    exact oR.apply_symm_apply (gR 1)
  obtain ⟨a₁, ha₁⟩ := bι.2 (HA.pointCross R l (0 : VFC.Rn r) y₀ r (GA.regDim A₀.toGA Kι) (gR 1 ⊗ₜ[R] v₁))
  obtain ⟨a₂, ha₂⟩ := bι.2 (HA.pointCross R l (0 : VFC.Rn r) y₀ r (GA.regDim A₀.toGA Kι) (gR 1 ⊗ₜ[R] v₂))
  have hχa₁ := hcanon Kι x y₀ hp₀ hy₀_notbd e₀ hx₀ M₀ hyM₀ ψ₀ hψ₀ h00 hbase₀ heq₀
    ι₀ (fun _ => rfl) χ₀ (fun _ => rfl) mι mχ (r + GA.regDim A₀.toGA Kι) rfl hk_eq s wKι ε a₁
    (by rw [hε]; exact ha₁)
  -- Transport product chart `M₀` to `M_bd` via `openImageHomeo`
  let idGbd : C(VFC.Rn r × A₀.toGA.Regular Kι, VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ) :=
    (ContinuousMap.id (VFC.Rn r)).prodMap g_bd
  have hidGbd_open : IsOpenEmbedding idGbd := IsOpenEmbedding.id.prodMap hg_bd_open
  let M_bd : Opens (VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ) :=
    ⟨idGbd '' M₀.1, hidGbd_open.isOpenMap M₀.1 M₀.2⟩
  have hyM_bd : ((0 : VFC.Rn r), ybd) ∈ M_bd := ⟨(0, y₀), hyM₀, Prod.ext rfl hg_bd_y₀⟩
  let Φ_M : M₀ ≃ₜ M_bd := openImageHomeo idGbd hidGbd_open M₀
  let Φ_M_c : C(M₀, M_bd) := ⟨Φ_M, Φ_M.continuous⟩
  let z_bd : M_bd := ⟨(0, ybd), hyM_bd⟩
  have hΦMz : Φ_M z₀ = z_bd := Subtype.ext (Prod.ext rfl hg_bd_y₀)
  let obsMap : C(GA.E (boundaryAtlas S φ hv).lab Iκ, GA.E A₀.toGA.lab Kι) :=
    ⟨obsUpEquiv A₀ S₀ φ emb hemb hIK, (obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous⟩
  let obsMapInv : C(GA.E A₀.toGA.lab Kι, GA.E (boundaryAtlas S φ hv).lab Iκ) :=
    ⟨(obsUpEquiv A₀ S₀ φ emb hemb hIK).symm, (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm.continuous⟩
  let ψ_bd : C(M_bd, B × Obs (famDim φ) Iκ) :=
    (((ContinuousMap.id B).prodMap obsMapInv).comp ψ₀).comp ⟨Φ_M.symm, Φ_M.symm.continuous⟩
  have hψ_bd : Topology.IsOpenEmbedding ψ_bd :=
    ((IsOpenEmbedding.id.prodMap (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm.toHomeomorph.isOpenEmbedding).comp
      hψ₀).comp Φ_M.symm.isOpenEmbedding
  have hM_bd_t : ∀ m : M_bd, (cylPoint S φ hv Iκ m.val.2.val).1.2 = t₀ := by
    intro m
    obtain ⟨u, _, hu⟩ := m.property
    have h2 : m.val.2 = g_bd u.2 := congrArg Prod.snd hu.symm
    exact (congrArg (fun q : GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ =>
      (cylPoint S φ hv Iκ q.val).1.2) h2).trans (hch.symm u.2.val).property
  have h0_bd : ∀ m : M_bd, m.val.1 = 0 →
      ψ_bd m = ((cylPoint S φ hv Iκ m.val.2.val).1.1, (cylPoint S φ hv Iκ m.val.2.val).2) := by
    intro m hm0
    have h1 : (Φ_M.symm m).val.1 = 0 :=
      (congrArg (fun p : M_bd => p.val.1) (Φ_M.apply_symm_apply m)).trans hm0
    have h2 : g_bd (Φ_M.symm m).val.2 = m.val.2 :=
      congrArg (fun p : M_bd => p.val.2) (Φ_M.apply_symm_apply m)
    have hstep1 : ψ_bd m = ((Φ_M.symm m).val.2.val.val.1,
        (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm (Φ_M.symm m).val.2.val.val.2) := by
      change ((ψ₀ (Φ_M.symm m)).1, (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm (ψ₀ (Φ_M.symm m)).2) = _
      exact congrArg (fun p => (p.1, (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm p.2)) (h00 (Φ_M.symm m) h1)
    have hstep2 : ((Φ_M.symm m).val.2.val.val.1,
        (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm (Φ_M.symm m).val.2.val.val.2) =
        ((cylPoint S φ hv Iκ (g_bd (Φ_M.symm m).val.2).val).1.1,
          (cylPoint S φ hv Iκ (g_bd (Φ_M.symm m).val.2).val).2) :=
      (cylPoint_endBoundaryEmbed A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK (Φ_M.symm m).val.2).symm
    have hstep3 : ((cylPoint S φ hv Iκ (g_bd (Φ_M.symm m).val.2).val).1.1,
          (cylPoint S φ hv Iκ (g_bd (Φ_M.symm m).val.2).val).2) =
        ((cylPoint S φ hv Iκ m.val.2.val).1.1, (cylPoint S φ hv Iκ m.val.2.val).2) :=
      congrArg (fun q : GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ =>
        ((cylPoint S φ hv Iκ q.val).1.1, (cylPoint S φ hv Iκ q.val).2)) h2
    exact hstep1.trans (hstep2.trans hstep3)
  have hbase_bd : ∀ m : M_bd, (ψ_bd m).1 ∈ e₀.baseSet ∧ (ψ_bd m).1 ∈ (chartAt (VFC.Rn n) x.val).source :=
    fun m => hbase₀ (Φ_M.symm m)
  have heq_bd : ∀ m : M_bd, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ_bd m).1
      (famEq S φ Iκ ((ψ_bd m).1, t₀) (ψ_bd m).2))).2 = m.val.1 := by
    intro m
    have h1 : (Φ_M.symm m).val.1 = m.val.1 :=
      congrArg (fun p : M_bd => p.val.1) (Φ_M.apply_symm_apply m)
    have hval : famEq S φ Iκ ((ψ₀ (Φ_M.symm m)).1, t₀)
          ((obsUpEquiv A₀ S₀ φ emb hemb hIK).symm (ψ₀ (Φ_M.symm m)).2) =
        thickEq s₀ (toThickening A₀.datum) Kι (ψ₀ (Φ_M.symm m)).1 (ψ₀ (Φ_M.symm m)).2 :=
      (famEq_eq_thickEq A₀ S₀ S φ t₀ hs₀ emb hemb hIK _ _).trans
        (congrArg (thickEq s₀ (toThickening A₀.datum) Kι (ψ₀ (Φ_M.symm m)).1)
          ((obsUpEquiv A₀ S₀ φ emb hemb hIK).apply_symm_apply _))
    exact (congrArg (fun v => (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ₀ (Φ_M.symm m)).1 v)).2) hval).trans
      ((heq₀ (Φ_M.symm m)).trans h1)
  let ι_bd : C(M_bd, VFC.Rn r × GA.BoundaryRegular (boundaryAtlas S φ hv) Iκ) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let χ_bd : C(M_bd, VFC.Rn n × GA.E (boundaryAtlas S φ hv).lab Iκ) :=
    (((ContinuousMap.id (VFC.Rn n)).prodMap obsMapInv).comp χ₀).comp ⟨Φ_M.symm, Φ_M.symm.continuous⟩
  have hχ_bd_def : ∀ m : M_bd, χ_bd m =
      (chartAt (VFC.Rn n) x.val (ψ_bd m).1 - chartAt (VFC.Rn n) x.val x.val, (ψ_bd m).2) :=
    fun _ => rfl
  have mΦM : Set.MapsTo Φ_M_c {z₀}ᶜ {z_bd}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr (Φ_M.injective ((Set.mem_singleton_iff.mp h).trans hΦMz.symm)))
  have mι_bd : Set.MapsTo ι_bd {z_bd}ᶜ {((0 : VFC.Rn r), ybd)}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h)))
  have mχ_bd : Set.MapsTo χ_bd {z_bd}ᶜ {((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab Iκ))}ᶜ := by
    intro z hz h
    apply hz
    have h1 : χ₀ (Φ_M.symm z) = (0, 0) := by
      have h2 := congrArg ((ContinuousMap.id (VFC.Rn n)).prodMap obsMap) (Set.mem_singleton_iff.mp h)
      have h3 : ((ContinuousMap.id (VFC.Rn n)).prodMap obsMap) (χ_bd z) = χ₀ (Φ_M.symm z) :=
        Prod.ext rfl ((obsUpEquiv A₀ S₀ φ emb hemb hIK).apply_symm_apply _)
      exact (h3.symm.trans h2).trans (Prod.ext rfl (obsUpEquiv A₀ S₀ φ emb hemb hIK).map_zero)
    have h4 : Φ_M.symm z = z₀ := hχ₀.injective (h1.trans hχz.symm)
    exact Set.mem_singleton_iff.mpr ((Φ_M.apply_symm_apply z).symm.trans ((congrArg Φ_M h4).trans hΦMz))
  have midGbd : Set.MapsTo idGbd {((0 : VFC.Rn r), y₀)}ᶜ {((0 : VFC.Rn r), ybd)}ᶜ := fun z hz h =>
    hz (Set.mem_singleton_iff.mpr (hidGbd_open.injective
      ((Set.mem_singleton_iff.mp h).trans (Prod.ext rfl hg_bd_y₀ : idGbd ((0 : VFC.Rn r), y₀) = (0, ybd)).symm)))
  have midObsRn : Set.MapsTo ((ContinuousMap.id (VFC.Rn n)).prodMap obsMap)
      {((0 : VFC.Rn n), (0 : GA.E (boundaryAtlas S φ hv).lab Iκ))}ᶜ
      {((0 : VFC.Rn n), (0 : GA.E A₀.toGA.lab Kι))}ᶜ := fun z hz h => by
    have h' := Prod.mk.inj (Set.mem_singleton_iff.mp h)
    exact hz (Set.mem_singleton_iff.mpr (Prod.ext h'.1
      ((obsUpEquiv A₀ S₀ φ emb hemb hIK).map_eq_zero_iff.mp h'.2)))
  have ha₂_bd := endFrames_ha2_bd (R := R) l r (GA.regDim A₀.toGA Kι)
    (GA.regDim (boundaryAtlas S φ hv) Iκ - 1) hregDim_bd
    (0 : VFC.Rn r) y₀ ybd z₀ z_bd ι₀ ι_bd g_bd Φ_M_c (ContinuousMap.ext fun _ => rfl)
    mι mΦM mι_bd hm_gbd midGbd
    (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
      (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx₀) ε))
    v₂
    ((eqToHom (GA.chartLine_of_bd (boundaryAtlas S φ hv) Iκ ybd.val ybd.property R)).hom
      (etilde Iκ (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val ybd.val hp_tilde t_tilde wIκ))
    hv2_bd a₂ (by rw [hε]; exact ha₂)
  have hχa₂_bd := hend Iκ (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val rfl ybd hp_tilde e₀ hx₀
    M_bd hyM_bd hM_bd_t ψ_bd hψ_bd h0_bd hbase_bd heq_bd ι_bd (fun _ => rfl) χ_bd hχ_bd_def
    mι_bd mχ_bd (r + GA.regDim A₀.toGA Kι) (congrArg (r + ·) hregDim_bd)
    ((congrArg (n + ·) hdimE_eq).trans hk_eq)
    t_tilde wIκ ε (HA.pointMap R z₀ z_bd (r + GA.regDim A₀.toGA Kι) Φ_M_c mΦM a₂) ha₂_bd
  have hsq_chi : ((ContinuousMap.id (VFC.Rn n)).prodMap obsMap).comp (χ_bd.comp Φ_M_c) = χ₀ :=
    ContinuousMap.ext fun z => Prod.ext
      (congrArg (fun u => (χ₀ u).1) (Φ_M.symm_apply_apply z))
      (by
        change obsUpEquiv A₀ S₀ φ emb hemb hIK ((obsUpEquiv A₀ S₀ φ emb hemb hIK).symm
          (χ₀ (Φ_M.symm (Φ_M z))).2) = (χ₀ z).2
        rw [(obsUpEquiv A₀ S₀ φ emb hemb hIK).apply_symm_apply, Φ_M.symm_apply_apply])
  have hleft_smul :
      HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
            x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
          (θtilde (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val t_tilde ε)) =
      ((σ⁻¹ : ℤˣ) : ℤ) • HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
            x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
          (θ x s ε)) := by
    have hsm : (((σ⁻¹ : ℤˣ) : ℤ) • θ x s) ε = ((σ⁻¹ : ℤˣ) : ℤ) • (θ x s ε) := by
      rcases Int.units_eq_one_or σ⁻¹ with hσ | hσ
      · rw [hσ, Units.val_one, one_smul, one_smul]
      · rw [hσ, Units.val_neg, Units.val_one, neg_one_smul, neg_one_smul, LinearMap.neg_apply]
    exact (congrArg (fun v => HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
        (orientationMap R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
            x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val))
          v)) ((congrArg (fun f => f ε) ht_tilde_θ).trans hsm)).trans
      (by rw [map_zsmul_lm (orientationMap R n _).hom σ⁻¹,
              map_zsmul_lm (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))) σ⁻¹])
  have hχa₂ := endFrames_hchi_a2 (R := R) l σ n (GA.dimE (boundaryAtlas S φ hv).lab Iκ)
    (GA.dimE A₀.toGA.lab Kι) (r + GA.regDim A₀.toGA Kι) hdimE_eq hk_eq
    (0 : VFC.Rn n) (0 : GA.E (boundaryAtlas S φ hv).lab Iκ) (0 : GA.E A₀.toGA.lab Kι)
    z₀ z_bd χ₀ χ_bd obsMap Φ_M_c hsq_chi mχ mΦM mχ_bd hmObs midObsRn
    _ _ hleft_smul wIκ wKι hw_eq a₂ hχa₂_bd
  have ha12 : a₁ = a₂ := bχ.1 (hχa₁.trans hχa₂.symm)
  have htmul : gR 1 ⊗ₜ[R] v₁ = gR 1 ⊗ₜ[R] v₂ :=
    crossR.1 (ha₁.symm.trans ((congrArg _ ha12).trans ha₂))
  exact tmul_cancel_left_of_equiv gR htmul

end ConcreteV1V2

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
