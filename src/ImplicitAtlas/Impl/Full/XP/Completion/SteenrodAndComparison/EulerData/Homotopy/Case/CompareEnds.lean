import Mathlib
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechNatural
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CechHom
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackCompat
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndAtlasMap
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndFrameMatch

/-!
# Identifying the end VFC functional with `σ • v₀`

Combines `EndOrient`, `EndAtlasMap`, `ReindexVFC.finiteFormula_of_atlasMap`,
`Functional.formula_unique`, `Functional.identificationChange`, and
`CechNatural.openCompact_natural_hom` + `relPull_zsmul` to prove `end_vfc_eq`:
for either end `t₀ ∈ {0, 1}` with sign `σ : ℤˣ`,
`w_end a_end = (σ : ℤ) • v₀ b₀`.
-/

open CategoryTheory TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section Compare

variable {R : Type} [CommRing R]
  {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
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

/-- Linear equivalence induced by an equality of indices in a family of `R`-modules. -/
def linearEquivOfTypeEq (R : Type) [CommRing R]
    {α : Type*} (F : α → Type) [∀ a, AddCommGroup (F a)] [∀ a, Module R (F a)]
    {a b : α} (h : a = b) : F a ≃ₗ[R] F b :=
  h ▸ LinearEquiv.refl R (F a)

theorem linearEquivOfTypeEq_heq (R : Type) [CommRing R]
    {α : Type*} (F : α → Type) [∀ a, AddCommGroup (F a)] [∀ a, Module R (F a)]
    {a b : α} (h : a = b) (x : F a) :
    HEq x (linearEquivOfTypeEq R F h x) := by
  subst h; exact HEq.rfl

/-- Cast `HA.compactCechH (VA.orientationComplex O B₁) d₁` along equalities `B₁ = B₂` and `d₁ = d₂`. -/
def castCompactCechH {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) {B₁ B₂ : Set X} (hB : B₁ = B₂) {d₁ d₂ : ℤ} (hd : d₁ = d₂) :
    HA.compactCechH (VA.orientationComplex O B₁) d₁ ≃ₗ[R]
      HA.compactCechH (VA.orientationComplex O B₂) d₂ :=
  (linearEquivOfTypeEq R (fun B => HA.compactCechH (VA.orientationComplex O B) d₁) hB).trans
    (linearEquivOfTypeEq R (fun d => HA.compactCechH (VA.orientationComplex O B₂) d) hd)

private theorem castCompactCechH_heq {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) {B₁ B₂ : Set X} (hB : B₁ = B₂) {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    (x : HA.compactCechH (VA.orientationComplex O B₁) d₁) :
    HEq x (castCompactCechH O hB hd x) := by
  subst hB; subst hd; exact HEq.rfl

private theorem linearMap_comp_cast_heq {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) {B₁ B₂ : Set X} (hB : B₁ = B₂) {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    (f : HA.compactCechH (VA.orientationComplex O B₁) d₁ →ₗ[R] R) :
    HEq f (f.comp (castCompactCechH O hB hd).symm.toLinearMap) := by
  subst hB; subst hd; exact HEq.rfl

private theorem linearMap_comp_bd_heq {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O : GA.OrientationSystem X R) {B₁ B₂ : Set X} (hB : B₁ = B₂) (d : ℤ)
    (f : HA.compactCechH (VA.orientationComplex O B₂) d →ₗ[R] R) :
    HEq (f.comp (linearEquivOfTypeEq R
      (fun B => HA.compactCechH (VA.orientationComplex O B) d) hB).toLinearMap) f := by
  subst hB; exact HEq.rfl

private theorem map_zsmul_lm_u.{u, v} {R : Type} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    {N : Type v} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (σ : ℤˣ) (m : M) :
    f ((σ : ℤ) • m) = (σ : ℤ) • f m :=
  map_zsmul f (σ : ℤ) m

private theorem sheafIso_eq_of_pushFrames {R X ι : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
    (A : GA.Atlas X ι d) (O₁ O₂ : GA.OrientationSystem X R)
    (e₁ : GA.OrientationIdentification A R O₁)
    (τ : ∀ x : X, O₁.fiber x ≃ₗ[R] O₂.fiber x)
    (φ_end φ_u : O₁.openModule.Hom O₂.openModule)
    (hφ_end : ∀ (U : Opens X) (a : O₁.openModule.obj U) (x : X) (hx : x ∈ U),
      HA.openGerm O₂.openModule U x hx ((φ_end.app (op U)).hom a) =
        τ x (HA.openGerm O₁.openModule U x hx a))
    (hresp : ∀ (I : Finset ι) (x : X) (y : A.Regular I)
      (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (s : O₁.fiber x),
      pushFrames A e₁ τ I x y p ((HA.aroundStalkMap φ_u {x}).hom s) = e₁ I x y p s) :
    φ_u = φ_end := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply (HA.Impl.GermFamily.germFamilyMap_bijective O₂.sheaf V.unop).injective
  apply Subtype.ext
  funext x
  have hgerm_u : HA.openGerm O₂.openModule V.unop x.val x.property ((φ_u.app V).hom a) =
      (HA.aroundStalkMap φ_u {x.val}).hom (HA.openGerm O₁.openModule V.unop x.val x.property a) :=
    (ConcreteCategory.congr_hom (HA.aroundStalkMap_ι φ_u {x.val}
      (op ⟨V.unop, Set.singleton_subset_iff.mpr x.property⟩)) a).symm
  have hstalk_eq : ∀ s : O₁.fiber x.val, (HA.aroundStalkMap φ_u {x.val}).hom s = τ x.val s := by
    intro s
    obtain ⟨I, y, hyreg, hp⟩ := A.covering x.val
    apply (pushFrames A e₁ τ I x.val ⟨y, hyreg⟩ hp).injective
    rw [hresp I x.val ⟨y, hyreg⟩ hp s]
    change e₁ I x.val ⟨y, hyreg⟩ hp s = e₁ I x.val ⟨y, hyreg⟩ hp ((τ x.val).symm (τ x.val s))
    rw [(τ x.val).symm_apply_apply]
  change HA.openGerm O₂.openModule V.unop x.val x.property ((φ_u.app V).hom a) =
    HA.openGerm O₂.openModule V.unop x.val x.property ((φ_end.app V).hom a)
  rw [hgerm_u, hstalk_eq, hφ_end V.unop a x.val x.property]

private theorem compactCech_vanishing_mapVanishing {R X : Type} [CommRing R]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (O₁ O₂ : GA.OrientationSystem X R) (B : Set X) (φ : O₁.openModule.Hom O₂.openModule) (q : ℤ)
    (a : HA.compactCechH (VA.orientationComplex O₁ B) q) :
    HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.vanishingIncl O₂ B))) q
        (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.mapVanishing φ B))) q a) =
      HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap φ)) q
        (HA.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.vanishingIncl O₁ B))) q a) := by
  have hcomm : VA.mapVanishing φ B ≫ VA.vanishingIncl O₂ B = VA.vanishingIncl O₁ B ≫ φ := rfl
  have h1 := LinearMap.congr_fun (coefficient_comp
    (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.mapVanishing φ B)))
    (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.vanishingIncl O₂ B))) q) a
  have h2 := LinearMap.congr_fun (coefficient_comp
    (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (VA.vanishingIncl O₁ B)))
    (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap φ)) q) a
  dsimp only [LinearMap.comp_apply] at h1 h2
  rw [← h1, ← h2]
  congr 1
  rw [moduleKArrow_comp, moduleKArrow_comp, ← HA.alphaToCompactMap_comp,
    ← HA.alphaToCompactMap_comp, hcomm]

/-- Abstract Čech class comparison: if `ψ₁ ≫ directOpenMap g φ = σ • ψ₂` and the classes `a₁_p`,
`a₂_p` restrict to `Φ₁(ψ₁^* α)` and `Φ₂(ψ₂^* α)` over empty boundaries `B₁ = B₁' = B₂ = ∅`, then
`(mapVanishing φ)_* a₁_d = σ • castBd.symm b₂`. -/
private theorem end_vfc_class_abstract {R U X : Type} [CommRing R]
    [TopologicalSpace U] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (g : C(X, U)) (H : HA.OpenModule R U)
    (O₁ O₂ : GA.OrientationSystem X R) (φ : O₁.openModule.Hom O₂.openModule)
    (B₁ B₁' B₂ : Set X) (hB₁ : B₁ = B₁') (hB₁'_empty : B₁' = ∅) (hB₂ : B₁' = B₂)
    (σ : ℤˣ) (p : ℕ) (d : ℤ) (hp : (p : ℤ) = d)
    (ψ₁ : H.Hom (HA.directOpen g O₁.openModule))
    (ψ₂ : H.Hom (HA.directOpen g O₂.openModule))
    (hψ : ψ₁ ≫ VA.directOpenMap g φ = (σ : ℤ) • ψ₂)
    (Φ₁ : HA.openCechH O₁.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact O₁.openModule)) (p : ℤ))
    (hΦ₁ : HA.CompactCech.IsOpenCompactComparison O₁.openModule p Φ₁)
    (Φ₂ : HA.openCechH O₂.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact O₂.openModule)) (p : ℤ))
    (hΦ₂ : HA.CompactCech.IsOpenCompactComparison O₂.openModule p Φ₂)
    (α : RelCechH H ⊥ p)
    (a₁_p : HA.compactCechH (VA.orientationComplex O₁ B₁) (p : ℤ))
    (a₁_d : HA.compactCechH (VA.orientationComplex O₁ B₁') d)
    (ha₁ : HEq a₁_p a₁_d)
    (ha₁_restr : HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl O₁ B₁))) (p : ℤ) a₁_p =
      Φ₁ (toOpenCechH O₁.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψ₁ p α)))
    (a₂_p : HA.compactCechH (VA.orientationComplex O₂ B₂) (p : ℤ))
    (b₂ : HA.compactCechH (VA.orientationComplex O₂ B₂) d)
    (ha₂ : HEq a₂_p b₂)
    (ha₂_restr : HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl O₂ B₂))) (p : ℤ) a₂_p =
      Φ₂ (toOpenCechH O₂.openModule ⊥ p (relPull g (A := ⊥) (A' := ⊥) (fun _ h => h) ψ₂ p α))) :
    HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.mapVanishing φ B₁'))) d a₁_d =
      (σ : ℤ) • (linearEquivOfTypeEq R
        (fun B => HA.compactCechH (VA.orientationComplex O₂ B) d) hB₂).symm b₂ := by
  subst hB₁; subst hB₂; subst hp
  obtain rfl := eq_of_heq ha₁
  obtain rfl := eq_of_heq ha₂
  change HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (VA.mapVanishing φ B₁))) (p : ℤ) a₁_p = (σ : ℤ) • a₂_p
  apply (vanishingIncl_bijective O₂ B₁ hB₁'_empty (p : ℤ)).1
  rw [compactCech_vanishing_mapVanishing O₁ O₂ B₁ φ (p : ℤ) a₁_p, ha₁_restr,
    openCompact_natural_hom g ψ₁ φ ((σ : ℤ) • ψ₂) hψ.symm p Φ₁ hΦ₁ Φ₂ hΦ₂ α,
    relPull_zsmul, map_zsmul_lm_u (toOpenCechH O₂.openModule ⊥ p) σ,
    map_zsmul_lm_u Φ₂ σ, ← ha₂_restr,
    map_zsmul_lm_u (HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (VA.vanishingIncl O₂ B₁))) (p : ℤ)) σ]

/-- Abstract dimension cast for `VA.IsVFCWith` on a `PreAtlas`. -/
private theorem vfc_dim_cast_abstract {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} (hP₁ : P.Valid d₁) (hP₂ : P.Valid d₂)
    (hbd : (GA.Atlas.ofPre P hP₁).boundary = (GA.Atlas.ofPre P hP₂).boundary)
    (R : Type) [CommRing R] (h : GA.UnitsAt lab R) (O : GA.OrientationSystem X R)
    (e₁ : GA.OrientationIdentification (GA.Atlas.ofPre P hP₁) R O)
    (w₁ : HA.compactCechH (VA.orientationComplex O (GA.Atlas.ofPre P hP₁).boundary) d₁ →ₗ[R] R)
    (hw₁ : VA.IsVFCWith (GA.Atlas.ofPre P hP₁) R h O e₁ w₁) :
    VA.IsVFCWith (GA.Atlas.ofPre P hP₂) R h O (castFrames hd hP₁ hP₂ O e₁)
      (w₁.comp (castCompactCechH O hbd hd).symm.toLinearMap) :=
  isVFCWith_congr_dim hd hP₁ hP₂ R h O e₁ (castFrames hd hP₁ hP₂ O e₁)
    (castFrames_heq hd hP₁ hP₂ O e₁) w₁
    (w₁.comp (castCompactCechH O hbd hd).symm.toLinearMap)
    (linearMap_comp_cast_heq O hbd hd w₁) hw₁

/-- Abstract identification of VFC functionals across an isomorphism `AtlasMap` of finite
covering subatlases. -/
private theorem vfc_atlasMap_eq_abstract {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι₁ ι₂ : Type} [DecidableEq ι₁] [Fintype ι₁] [DecidableEq ι₂] {d : ℤ}
    (A₁ : GA.Atlas X ι₁ d) (A₂ : GA.Atlas X ι₂ d)
    (T₁ : Finset ι₁) (hT₁ : GA.CoversBy A₁ (↑T₁ : Set ι₁))
    (T₂ : Finset ι₂) (hT₂ : GA.CoversBy A₂ (↑T₂ : Set ι₂))
    (R : Type) [CommRing R] (h₁ : GA.UnitsAt A₁.lab R) (h₂ : GA.UnitsAt A₂.lab R)
    (O : GA.OrientationSystem X R)
    (e₁ : GA.OrientationIdentification A₁ R O) (e₂ : GA.OrientationIdentification A₂ R O)
    (hlo₁ : GA.LocallyOrientable A₁) (he₁ : GA.CompatibleIdentification A₁ R O e₁)
    (hbd : A₁.boundary = A₂.boundary)
    (v₂ : HA.compactCechH (VA.orientationComplex O A₂.boundary) d →ₗ[R] R)
    (hv₂ : VA.IsVFCWith A₂ R h₂ O e₂ v₂)
    (φ : ∀ (hv₁ : GA.RestrictionValid A₁ (↑T₁ : Set ι₁))
      (hv₂' : GA.RestrictionValid A₂ (↑T₂ : Set ι₂)),
      AtlasMap (A₁.restrict (↑T₁ : Set ι₁) hv₁) (A₂.restrict (↑T₂ : Set ι₂) hv₂'))
    (hs : ∀ hv₁ hv₂', SuppIff (φ hv₁ hv₂'))
    (hinv : ∀ hv₁ hv₂', DeformInverse (φ hv₁ hv₂'))
    (hreg : ∀ hv₁ hv₂' I, IsOpenEmbedding (regMap (φ hv₁ hv₂') I))
    (hfoot : ∀ hv₁ hv₂' (I : Finset ↥(↑T₁ : Set ι₁)) (x : X)
      (y : (A₁.restrict (↑T₁ : Set ι₁) hv₁).Regular I),
      GA.Foot (A₁.restrict (↑T₁ : Set ι₁) hv₁).transitions ∅ I y.val
        ((A₁.restrict (↑T₁ : Set ι₁) hv₁).base x) →
        GA.Foot (A₂.restrict (↑T₂ : Set ι₂) hv₂').transitions ∅ ((φ hv₁ hv₂').intervalEmb I)
          (regMap (φ hv₁ hv₂') I y).val ((A₂.restrict (↑T₂ : Set ι₂) hv₂').base x))
    (hnotbd : ∀ hv₁ hv₂' (I : Finset ↥(↑T₁ : Set ι₁))
      (y : (A₁.restrict (↑T₁ : Set ι₁) hv₁).Regular I),
      y.val ∉ (A₁.restrict (↑T₁ : Set ι₁) hv₁).charts.bd I →
        (regMap (φ hv₁ hv₂') I y).val ∉
          (A₂.restrict (↑T₂ : Set ι₂) hv₂').charts.bd ((φ hv₁ hv₂').intervalEmb I))
    (hframes : ∀ hv₁ hv₂' (I : Finset ↥(↑T₁ : Set ι₁)) (x : X)
      (y : (A₁.restrict (↑T₁ : Set ι₁) hv₁).Regular I)
      (p : GA.Foot (A₁.restrict (↑T₁ : Set ι₁) hv₁).transitions ∅ I y.val
        ((A₁.restrict (↑T₁ : Set ι₁) hv₁).base x))
      (p' : GA.Foot (A₂.restrict (↑T₂ : Set ι₂) hv₂').transitions ∅ ((φ hv₁ hv₂').intervalEmb I)
        (regMap (φ hv₁ hv₂') I y).val ((A₂.restrict (↑T₂ : Set ι₂) hv₂').base x))
      (hy : y.val ∉ (A₁.restrict (↑T₁ : Set ι₁) hv₁).charts.bd I)
      (hy' : (regMap (φ hv₁ hv₂') I y).val ∉
        (A₂.restrict (↑T₂ : Set ι₂) hv₂').charts.bd ((φ hv₁ hv₂').intervalEmb I))
      (s : O.fiber x) (w : GA.ObsLine (A₁.restrict (↑T₁ : Set ι₁) hv₁).lab I R)
      (hmY : Set.MapsTo (regMap (φ hv₁ hv₂') I) {y}ᶜ {regMap (φ hv₁ hv₂') I y}ᶜ),
      HEq ((eqToHom (GA.chartLine_of_not_bd (A₂.restrict (↑T₂ : Set ι₂) hv₂')
            ((φ hv₁ hv₂').intervalEmb I) (regMap (φ hv₁ hv₂') I y) hy' R)).hom
            (VA.restrictFrames A₂ (↑T₂ : Set ι₂) hv₂' R O e₂ ((φ hv₁ hv₂').intervalEmb I) x
              (regMap (φ hv₁ hv₂') I y) p' s ((obsLineIso (finI (φ hv₁ hv₂') I) R).hom w)))
          (HA.pointMap R y (regMap (φ hv₁ hv₂') I y)
            (GA.regDim (A₁.restrict (↑T₁ : Set ι₁) hv₁) I) (regMap (φ hv₁ hv₂') I) hmY
            ((eqToHom (GA.chartLine_of_not_bd (A₁.restrict (↑T₁ : Set ι₁) hv₁) I y hy R)).hom
              (VA.restrictFrames A₁ (↑T₁ : Set ι₁) hv₁ R O e₁ I x y p s w)))) :
    VA.IsVFCWith A₁ R h₁ O e₁
      (v₂.comp (linearEquivOfTypeEq R
        (fun B => HA.compactCechH (VA.orientationComplex O B) d) hbd).toLinearMap) := by
  obtain ⟨w₁, hw₁, -⟩ := (Functional.proved A₁ R h₁ O).1 hlo₁ e₁ he₁
  have hfin₂ := hv₂.2.2 T₂ hT₂
  have hv₂' := hfin₂.1
  have hv₁ := (hw₁.2.2 T₁ hT₁).1
  let v₂_cast := v₂.comp (linearEquivOfTypeEq R
    (fun B => HA.compactCechH (VA.orientationComplex O B) d) hbd).toLinearMap
  have hfin₁ : VA.finiteFormula A₁ R h₁ O e₁ T₁ hT₁ v₂_cast :=
    finiteFormula_of_atlasMap A₁ A₂ T₁ hT₁ hv₁ T₂ hT₂ hv₂'
      (φ hv₁ hv₂') (hs hv₁ hv₂') (hinv hv₁ hv₂') hbd
      (hreg hv₁ hv₂') (hfoot hv₁ hv₂') (hnotbd hv₁ hv₂')
      R h₁ h₂ O e₁ e₂ (hframes hv₁ hv₂') v₂_cast v₂ (linearMap_comp_bd_heq O hbd d v₂) hfin₂
  have heq : w₁ = v₂_cast :=
    Functional.formula_unique A₁ R h₁ O hlo₁ e₁ he₁ T₁ hT₁ w₁ v₂_cast (hw₁.2.2 T₁ hT₁) hfin₁
  show VA.IsVFCWith A₁ R h₁ O e₁ v₂_cast
  rw [← heq]
  exact hw₁

/-- Abstract orientation-change comparison along a stalkwise isomorphism `τ` realized by `φ`. -/
private theorem vfc_pushFrames_change_abstract {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O₁ O₂ : GA.OrientationSystem X R)
    (e₁ : GA.OrientationIdentification A R O₁)
    (τ : ∀ x : X, O₁.fiber x ≃ₗ[R] O₂.fiber x)
    (φ : O₁.openModule.Hom O₂.openModule) (φ_inv : O₂.openModule.Hom O₁.openModule)
    (hφ : ∀ (V : Opens X) (a : O₁.openModule.obj V) (x : X) (hx : x ∈ V),
      HA.openGerm O₂.openModule V x hx ((φ.app (op V)).hom a) =
        τ x (HA.openGerm O₁.openModule V x hx a))
    (hφ_inv : ∀ (V : Opens X) (a : O₂.openModule.obj V) (x : X) (hx : x ∈ V),
      HA.openGerm O₁.openModule V x hx ((φ_inv.app (op V)).hom a) =
        (τ x).symm (HA.openGerm O₂.openModule V x hx a))
    (hlo : GA.LocallyOrientable A)
    (he₁ : GA.CompatibleIdentification A R O₁ e₁)
    (w₁ : HA.compactCechH (VA.orientationComplex O₁ A.boundary) d →ₗ[R] R)
    (hw₁ : VA.IsVFCWith A R h O₁ e₁ w₁)
    (w₂ : HA.compactCechH (VA.orientationComplex O₂ A.boundary) d →ₗ[R] R)
    (hw₂ : VA.IsVFCWith A R h O₂ (pushFrames A e₁ τ) w₂)
    (a : HA.compactCechH (VA.orientationComplex O₁ A.boundary) d) :
    w₁ a = w₂ (HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (VA.mapVanishing φ A.boundary))) d a) := by
  have he₂ : GA.CompatibleIdentification A R O₂ (pushFrames A e₁ τ) :=
    pushFrames_compatible A e₁ he₁ τ φ φ_inv hφ hφ_inv
  obtain ⟨φ_u, _, hresp, hchange⟩ :=
    (Functional.proved A R h O₁).2.2.2.1 hlo O₂ e₁ (pushFrames A e₁ τ) he₁ he₂
  have hφu_eq : φ_u = φ := sheafIso_eq_of_pushFrames A O₁ O₂ e₁ τ φ φ_u hφ hresp
  rw [← hφu_eq]
  exact (hchange w₁ w₂ hw₁ hw₂ a).symm

/-- The boundary of `GA.Atlas.ofPre (endPre ...)` is empty. -/
theorem endPre_boundary_eq_empty {κ : Type} [DecidableEq κ] [Fintype κ]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
    (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x) :
    (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary = ∅ := by
  ext x
  simp only [GA.Atlas.boundary, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact Set.not_mem_empty _

/-- The boundary of `endAtlas'` is empty. -/
theorem endAtlas'_boundary_eq_empty {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
    (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x) :
    (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary = ∅ := by
  ext x
  simp only [GA.Atlas.boundary, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact Set.not_mem_empty _

/-- The boundary of `A₀.toGA` is empty. -/
theorem sectionAtlas_boundary_eq_empty {ι₀ : Type} [DecidableEq ι₀]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)] (A₀ : SectionDataAtlas s₀ ι₀) :
    A₀.toGA.boundary = ∅ := by
  ext x
  simp only [GA.Atlas.boundary, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact Set.not_mem_empty _

/-- Comparison morphism on `∂Ã` induced by `ψtilde` and `GA.boundaryRestriction`. -/
def bdComparisonHom {κ : Type} [DecidableEq κ] [Fintype κ]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (etilde : GA.OrientationIdentification (boundaryAtlas S φ hv) R Otilde)
    (hetilde : GA.CompatibleIdentification (boundaryAtlas S φ hv) R Otilde etilde)
    (Obd : GA.OrientationSystem ↥(boundaryAtlas S φ hv).boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd eb)
    (U : Opens B) (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U)
    (ψtilde : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (cylInto S U hSU) Otilde.openModule)) :
    (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen ((cylInto S U hSU).comp (GA.boundaryInclusion (boundaryAtlas S φ hv)))
        Obd.openModule) :=
  ψtilde ≫ VA.directOpenMap (cylInto S U hSU)
    (GA.boundaryRestriction (boundaryAtlas S φ hv) hb Otilde Obd etilde hetilde eb heb)

/-- Comparison morphism on the `t = t₀` end induced by `bdComparisonHom` and `pullbackOpenHom`. -/
def endComparisonHom {κ : Type} [DecidableEq κ] [Fintype κ]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
    (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (etilde : GA.OrientationIdentification (boundaryAtlas S φ hv) R Otilde)
    (hetilde : GA.CompatibleIdentification (boundaryAtlas S φ hv) R Otilde etilde)
    (Obd : GA.OrientationSystem ↥(boundaryAtlas S φ hv).boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd eb)
    (U : Opens B) (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U)
    (hU₀ : ∀ x : ↥(VFC.zeros s₀), x.val ∈ U)
    (ψtilde : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (cylInto S U hSU) Otilde.openModule)) :
    (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s₀ U hU₀)
        (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
          (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule) :=
  bdComparisonHom S φ hv hb Otilde etilde hetilde Obd eb heb U hSU ψtilde ≫
    VA.directOpenMap ((cylInto S U hSU).comp (GA.boundaryInclusion (boundaryAtlas S φ hv)))
      (pullbackOpenHom (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd.openModule)

private theorem endComparisonHom_germs {κ : Type} [DecidableEq κ] [Fintype κ]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
    (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (Otilde : GA.OrientationSystem ↥(famZeros S) R)
    (etilde : GA.OrientationIdentification (boundaryAtlas S φ hv) R Otilde)
    (hetilde : GA.CompatibleIdentification (boundaryAtlas S φ hv) R Otilde etilde)
    (Obd : GA.OrientationSystem ↥(boundaryAtlas S φ hv).boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd eb)
    (U : Opens B) (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U)
    (hU₀ : ∀ x : ↥(VFC.zeros s₀), x.val ∈ U)
    (ψtilde : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (cylInto S U hSU) Otilde.openModule))
    (V : Opens U) (α : homFamilies R n r (E := E) (openIncl U) V)
    (x : ↥(VFC.zeros s₀)) (hx : zerosInto s₀ U hU₀ x ∈ V) :
    ∃ hx' : cylInto S U hSU (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val ∈ V,
      HA.openGerm (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
          (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule
        (preOpen (zerosInto s₀ U hU₀) V) x hx
        (((endComparisonHom S φ hv hb t₀ ht₀ hs₀ Otilde etilde hetilde Obd eb heb
          U hSU hU₀ ψtilde).app (op V)).hom α) =
      pullbackStalkEquiv (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd.openModule x
        (GA.boundaryFiber (boundaryAtlas S φ hv) hb Otilde Obd etilde hetilde eb heb
          (endIncl S φ hv t₀ ht₀ s₀ hs₀ x)
          (HA.openGerm Otilde.openModule (preOpen (cylInto S U hSU) V)
            (endIncl S φ hv t₀ ht₀ s₀ hs₀ x).val hx' ((ψtilde.app (op V)).hom α))) := by
  refine ⟨hx, ?_⟩
  have h2 := (pullbackStalkEquiv_openGerm (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd x
    (Opens.comap ((cylInto S U hSU).comp (GA.boundaryInclusion (boundaryAtlas S φ hv))) V) hx
    (((bdComparisonHom S φ hv hb Otilde etilde hetilde Obd eb heb U hSU ψtilde).app (op V)).hom α)).symm
  have h3 := GA.boundaryRestriction_germs (boundaryAtlas S φ hv) hb Otilde Obd etilde hetilde eb heb
    (preOpen (cylInto S U hSU) V) ((ψtilde.app (op V)).hom α) (endIncl S φ hv t₀ ht₀ s₀ hs₀ x) hx
  exact h2.trans (congrArg _ h3)

/-- Concrete functional-level comparison on `endAtlas'` using the three abstract lemmas above. -/
private theorem end_vfc_wO
    {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀) (hS₀ : GA.CoversBy A₀.toGA (↑S₀ : Set ι₀))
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
    (hetilde : GA.CompatibleIdentification (boundaryAtlas S φ hv) R Otilde etilde)
    (hend : IsCylEndFrame R S φ hv l t₀ σ Otilde θtilde etilde)
    (Obd : GA.OrientationSystem ↥(boundaryAtlas S φ hv).boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd eb)
    (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
    (θ : FibreComparison R s₀ O)
    (e : GA.OrientationIdentification A₀.toGA R O)
    (hcanon : IsCanonicalSectionFrame R s₀ A₀ l O θ e)
    (h_end : GA.UnitsAt (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab R)
    (h₀ : GA.UnitsAt A₀.toGA.lab R)
    (w_end : HA.compactCechH (VA.orientationComplex
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary)
      (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1) →ₗ[R] R)
    (hw_end : VA.IsVFCWith (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)) R h_end
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (pullbackFrames (endPiece S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
        (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb)) (fun _ => rfl) Obd eb) w_end)
    (v₀ : HA.compactCechH (VA.orientationComplex O A₀.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R)
    (hv₀ : VA.IsVFCWith A₀.toGA R h₀ O e v₀)
    (φ_end : (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule.Hom O.openModule)
    (φ_inv : O.openModule.Hom (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule)
    (hφ_end : ∀ (V : Opens ↥(VFC.zeros s₀))
      (a : (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule.obj V)
      (x : ↥(VFC.zeros s₀)) (hx : x ∈ V),
      HA.openGerm O.openModule V x hx ((φ_end.app (op V)).hom a) =
        endStalkEquiv S (boundaryAtlas S φ hv) hb t₀ s₀ hs₀
          (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
          (fun _ => rfl) σ Otilde θtilde etilde hetilde Obd eb heb O θ x
          (HA.openGerm (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
            (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule V x hx a))
    (hφ_inv : ∀ (V : Opens ↥(VFC.zeros s₀)) (a : O.openModule.obj V)
      (x : ↥(VFC.zeros s₀)) (hx : x ∈ V),
      HA.openGerm (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule V x hx
        ((φ_inv.app (op V)).hom a) =
        (endStalkEquiv S (boundaryAtlas S φ hv) hb t₀ s₀ hs₀
          (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
          (fun _ => rfl) σ Otilde θtilde etilde hetilde Obd eb heb O θ x).symm
          (HA.openGerm O.openModule V x hx a))
    (hbd_end : (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
        (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary =
      (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary)
    (hbd_eq : (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary = A₀.toGA.boundary)
    (a_end : HA.compactCechH (VA.orientationComplex
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary)
      (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1)) :
    w_end a_end =
      v₀ (linearEquivOfTypeEq R
        (fun B => HA.compactCechH (VA.orientationComplex O B) ((n : ℤ) - r)) hbd_eq
        (HA.coefficient (HA.CompactCech.moduleKArrow
          (HA.alphaToCompactMap (VA.mapVanishing φ_end (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary)))
          ((n : ℤ) - r)
          (castCompactCechH (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
            (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd) hbd_end (cylDim_sub_one n r)
            a_end))) := by
  let O_end := pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd
  let e_end := pullbackFrames (endPiece S φ hv hb t₀ ht₀ s₀ hs₀)
    (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀) (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb))
    (fun _ => rfl) Obd eb
  let e_end' := castFrames (cylDim_sub_one n r) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
    (endPre_valid' S φ hv hb t₀ ht₀ hs₀) O_end e_end
  let τ := endStalkEquiv S (boundaryAtlas S φ hv) hb t₀ s₀ hs₀
    (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
    (fun _ => rfl) σ Otilde θtilde etilde hetilde Obd eb heb O θ
  let e_end_on_O := pushFrames (endAtlas' S φ hv hb t₀ ht₀ hs₀) e_end' τ
  have hlo_end' : GA.LocallyOrientable (endAtlas' S φ hv hb t₀ ht₀ hs₀) :=
    GA.locallyOrientableOver_of_subsingleton (endAtlas' S φ hv hb t₀ ht₀ hs₀) ℤ
      (fun _ => (inferInstance : Subsingleton (∀ _, Unit)))
  have he_end'_compat : GA.CompatibleIdentification (endAtlas' S φ hv hb t₀ ht₀ hs₀) R O_end e_end' :=
    castFrames_compatible (cylDim_sub_one n r) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid' S φ hv hb t₀ ht₀ hs₀) O_end e_end
      (pullback_compatible (endPiece S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
        (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb))
        (fun _ => (inferInstance : Subsingleton Unit))
        (fun _ => rfl) (fun _ => rfl) Obd eb heb)
  have hw_end' := vfc_dim_cast_abstract (cylDim_sub_one n r)
    (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid' S φ hv hb t₀ ht₀ hs₀)
    hbd_end R h_end O_end e_end w_end hw_end
  have hw_v0 := vfc_atlasMap_eq_abstract (endAtlas' S φ hv hb t₀ ht₀ hs₀) A₀.toGA
    (endSubFinset S₀ emb) (endCoversBy A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hS₀)
    S₀ hS₀ R h_end h₀ O e_end_on_O e hlo_end'
    (pushFrames_compatible (endAtlas' S φ hv hb t₀ ht₀ hs₀) e_end' he_end'_compat τ φ_end φ_inv
      hφ_end hφ_inv)
    hbd_eq v₀ hv₀
    (fun hv₁ hv₂' => endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv₁ hv₂')
    (fun hv₁ hv₂' => endAtlasMap_suppIff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv₁ hv₂')
    (fun hv₁ hv₂' => endAtlasMap_deformInverse A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv₁ hv₂')
    (fun hv₁ hv₂' => endAtlasMap_regOpen A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv₁ hv₂')
    (fun hv₁ hv₂' => endAtlasMap_foot A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv₁ hv₂')
    (fun _ _ _ _ _ => Set.not_mem_empty _)
    (fun hv₁ hv₂' I x y p p' hy hy' s w hmY =>
      endFrames_match A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb l σ Otilde θtilde etilde hetilde
        Obd eb heb O θ e hend hcanon hv₁ hv₂' I x y p p' hy hy' s w hmY)
  have hchg := vfc_pushFrames_change_abstract (endAtlas' S φ hv hb t₀ ht₀ hs₀) R h_end O_end O
    e_end' τ φ_end φ_inv hφ_end hφ_inv hlo_end' he_end'_compat
    (w_end.comp (castCompactCechH O_end hbd_end (cylDim_sub_one n r)).symm.toLinearMap) hw_end'
    (v₀.comp (linearEquivOfTypeEq R
      (fun B => HA.compactCechH (VA.orientationComplex O B) ((n : ℤ) - r)) hbd_eq).toLinearMap) hw_v0
    (castCompactCechH O_end hbd_end (cylDim_sub_one n r) a_end)
  exact (congrArg w_end ((castCompactCechH O_end hbd_end (cylDim_sub_one n r)).symm_apply_apply a_end)).symm.trans
    hchg

/-- The `t = t₀` end virtual fundamental class evaluates to `(σ : ℤ) • v₀ b₀`. -/
theorem end_vfc_eq
    {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
    {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
    (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀) (hS₀ : GA.CoversBy A₀.toGA (↑S₀ : Set ι₀))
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
    (θtilde : CylFibreComparison R S Otilde) (hθtilde : IsCylStalkComparison R S Otilde θtilde)
    (etilde : GA.OrientationIdentification (boundaryAtlas S φ hv) R Otilde)
    (hetilde : GA.CompatibleIdentification (boundaryAtlas S φ hv) R Otilde etilde)
    (hend : IsCylEndFrame R S φ hv l t₀ σ Otilde θtilde etilde)
    (Obd : GA.OrientationSystem ↥(boundaryAtlas S φ hv).boundary R)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas (boundaryAtlas S φ hv) hb) R Obd eb)
    (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
    (θ : FibreComparison R s₀ O) (hθ : IsStalkComparison R s₀ O θ)
    (e : GA.OrientationIdentification A₀.toGA R O)
    (hcanon : IsCanonicalSectionFrame R s₀ A₀ l O θ e)
    (h_end : GA.UnitsAt (endAtlas' S φ hv hb t₀ ht₀ hs₀).lab R)
    (h₀ : GA.UnitsAt A₀.toGA.lab R)
    (w_end : HA.compactCechH (VA.orientationComplex
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary)
      (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1) →ₗ[R] R)
    (hw_end : VA.IsVFCWith (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)) R h_end
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (pullbackFrames (endPiece S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)
        (atlas_toPre_valid (GA.boundaryAtlas (boundaryAtlas S φ hv) hb)) (fun _ => rfl) Obd eb) w_end)
    (v₀ : HA.compactCechH (VA.orientationComplex O A₀.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R)
    (hv₀ : VA.IsVFCWith A₀.toGA R h₀ O e v₀)
    (p : ℕ) (hp : p + r = n) (U : Opens B)
    (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U) (hU₀ : ∀ x : ↥(VFC.zeros s₀), x.val ∈ U)
    (ψtilde : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (cylInto S U hSU) Otilde.openModule))
    (hψtilde : ∀ (V : Opens U) (σf : homFamilies R n r (E := E) (openIncl U) V)
      (z : ↥(famZeros S)) (hz : cylInto S U hSU z ∈ V),
      θtilde z (HA.openGerm Otilde.openModule (preOpen (cylInto S U hSU) V) z hz
        ((ψtilde.app (op V)).hom σf)) = σf.1 ⟨cylInto S U hSU z, hz⟩)
    (ψ₀ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s₀ U hU₀) O.openModule))
    (hψ₀ : IsComparisonHom R s₀ O θ U hU₀ ψ₀)
    (Φ_end : HA.openCechH (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule p →ₗ[R]
      HA.CompactCech.compactCechH
        (HA.CompactCech.moduleKComplex (HA.alphaToCompact (pullbackOrientationSystem
          (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule))
        (p : ℤ))
    (hΦ_end : HA.CompactCech.IsOpenCompactComparison
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule p Φ_end)
    (Φ₀ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ₀ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ₀)
    (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
    (a_end_p : HA.CompactCech.compactCechH (VA.orientationComplex
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary) (p : ℤ))
    (a_end : HA.compactCechH (VA.orientationComplex
      (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
        (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
      (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary)
      (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r) - 1))
    (ha_end_heq : HEq a_end_p a_end)
    (ha_end_restr :
      HA.coefficient (HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl
          (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
            (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd)
          (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary)))
        (p : ℤ) a_end_p =
      Φ_end (toOpenCechH (pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
          (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd).openModule ⊥ p
        (relPull (zerosInto s₀ U hU₀) (A := ⊥) (A' := ⊥) (fun _ h => h)
          (endComparisonHom S φ hv hb t₀ ht₀ hs₀ Otilde etilde hetilde Obd eb heb U hSU hU₀ ψtilde)
          p α)))
    (a₀_p : HA.CompactCech.compactCechH (VA.orientationComplex O A₀.toGA.boundary) (p : ℤ))
    (b₀ : HA.compactCechH (VA.orientationComplex O A₀.toGA.boundary) ((n : ℤ) - r))
    (ha₀_heq : HEq a₀_p b₀)
    (ha₀_restr : IsRestriction R s₀ A₀ O U hU₀ p ψ₀ Φ₀ α a₀_p) :
    w_end a_end = (σ : ℤ) • v₀ b₀ := by
  obtain ⟨φ_end, φ_inv, hφ_end, hφ_inv, -, -⟩ :=
    exists_endSheafIso S (boundaryAtlas S φ hv) hb t₀ s₀ hs₀
      (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
      (fun _ => rfl) σ Otilde θtilde etilde hetilde Obd eb heb O θ hθtilde hθ
  have hbd_end_empty := endPre_boundary_eq_empty S φ hv hb t₀ ht₀ hs₀
  have hbd_end'_empty := endAtlas'_boundary_eq_empty (ι₀ := ι₀) S φ hv hb t₀ ht₀ hs₀
  have hbd_end : (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀)
      (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary =
      (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary :=
    hbd_end_empty.trans hbd_end'_empty.symm
  have hbd_eq : (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary = A₀.toGA.boundary :=
    hbd_end'_empty.trans (sectionAtlas_boundary_eq_empty A₀).symm
  have hwO := end_vfc_wO A₀ S₀ hS₀ S φ hv hb t₀ ht₀ hs₀ emb hemb l σ Otilde θtilde etilde hetilde
    hend Obd eb heb O θ e hcanon h_end h₀ w_end hw_end v₀ hv₀ φ_end φ_inv hφ_end hφ_inv
    hbd_end hbd_eq a_end
  have hψ_eq := endComparison_eq S (boundaryAtlas S φ hv) hb t₀ s₀ hs₀
    (endIncl S φ hv t₀ ht₀ s₀ hs₀) (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀)
    (fun _ => rfl) σ Otilde θtilde etilde hetilde Obd eb heb O θ
    U hSU hU₀ ψtilde hψtilde ψ₀ hψ₀ φ_end hφ_end
    (endComparisonHom S φ hv hb t₀ ht₀ hs₀ Otilde etilde hetilde Obd eb heb U hSU hU₀ ψtilde)
    (endComparisonHom_germs S φ hv hb t₀ ht₀ hs₀ Otilde etilde hetilde Obd eb heb U hSU hU₀ ψtilde)
  have hp_eq : (p : ℤ) = (n : ℤ) - r := by omega
  let O_end := pullbackOrientationSystem (endIncl S φ hv t₀ ht₀ s₀ hs₀)
    (endIncl_isOpenEmbedding S φ hv hb t₀ ht₀ s₀ hs₀) Obd
  have hclass := end_vfc_class_abstract (zerosInto s₀ U hU₀)
    (homOrientation R n r (E := E) (openIncl U)) O_end O φ_end
    (GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀)).boundary
    (endAtlas' S φ hv hb t₀ ht₀ hs₀).boundary A₀.toGA.boundary
    hbd_end hbd_end'_empty hbd_eq σ p ((n : ℤ) - r) hp_eq
    (endComparisonHom S φ hv hb t₀ ht₀ hs₀ Otilde etilde hetilde Obd eb heb U hSU hU₀ ψtilde)
    ψ₀ hψ_eq Φ_end hΦ_end Φ₀ hΦ₀ α a_end_p
    (castCompactCechH O_end hbd_end (cylDim_sub_one n r) a_end)
    (ha_end_heq.trans (castCompactCechH_heq O_end hbd_end (cylDim_sub_one n r) a_end))
    ha_end_restr a₀_p b₀ ha₀_heq ha₀_restr
  have h1 : linearEquivOfTypeEq R
      (fun B => HA.compactCechH (VA.orientationComplex O B) ((n : ℤ) - r)) hbd_eq
      ((σ : ℤ) • (linearEquivOfTypeEq R
        (fun B => HA.compactCechH (VA.orientationComplex O B) ((n : ℤ) - r)) hbd_eq).symm b₀) =
      (σ : ℤ) • b₀ := by
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
  exact hwO.trans ((congrArg (fun z => v₀ (linearEquivOfTypeEq R
      (fun B => HA.compactCechH (VA.orientationComplex O B) ((n : ℤ) - r)) hbd_eq z)) hclass).trans
    ((congrArg v₀ h1).trans (map_zsmul v₀ (σ : ℤ) b₀)))

end Compare

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
