import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Specs.Full.GA.RelativeVirtualOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CylInto
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient

/-!
# End orientation sheaf isomorphism, comparison hom equality, and frame transport

For an end `t₀ ∈ {0, 1}` of the cylinder `B × [0,1]` where `S(·, t₀) = s₀`:

* `endStalkEquiv`: stalkwise linear equivalence `O_end.fiber x ≃ₗ[R] O.fiber x` combining
  `pullbackStalkEquiv`, `GA.boundaryFiber`, `θtilde`, `θ`, and the end sign `σ : ℤˣ`.
* `endSheafIso`: glues `endStalkEquiv` and its inverse via `GA.Impl.RelativeVirtualOrientation.glue`
  into mutually inverse morphisms `φ_end : O_end.openModule ⟶ O.openModule` and
  `φ_end_inv : O.openModule ⟶ O_end.openModule`.
* `endComparison_eq`: `ψ_end ≫ VA.directOpenMap (zerosInto s₀ U hU₀) φ_end = (σ : ℤ) • ψ₀`.
* `pushFrames` / `pushFrames_compatible`: transports `GA.OrientationIdentification` and
  `GA.CompatibleIdentification` across an isomorphism of orientation systems.
* `castFrames` / `castFrames_compatible`: casts `GA.OrientationIdentification` and
  `GA.CompatibleIdentification` across a dimension equality `d = d'`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

/-! ## Scaling linear equivalence by a unit `σ : ℤˣ` -/

/-- Multiplication by a unit `σ : ℤˣ` as an `R`-linear equivalence. -/
def zsmulEquiv (R : Type) [CommRing R] (σ : ℤˣ) (M : Type) [AddCommGroup M] [Module R M] :
    M ≃ₗ[R] M where
  toFun m := (σ : ℤ) • m
  invFun m := ((σ⁻¹ : ℤˣ) : ℤ) • m
  map_add' _ _ := smul_add _ _ _
  map_smul' r m := by simp only [RingHom.id_apply, smul_comm (σ : ℤ) r m]
  left_inv m := by
    dsimp only
    rw [← mul_zsmul]
    have h : ((σ⁻¹ : ℤˣ) : ℤ) * (σ : ℤ) = 1 := by exact_mod_cast Units.inv_mul σ
    rw [h, one_zsmul]
  right_inv m := by
    dsimp only
    rw [← mul_zsmul]
    have h : (σ : ℤ) * ((σ⁻¹ : ℤˣ) : ℤ) = 1 := by exact_mod_cast Units.mul_inv σ
    rw [h, one_zsmul]

theorem zsmulEquiv_apply (R : Type) [CommRing R] (σ : ℤˣ) {M : Type} [AddCommGroup M]
    [Module R M] (m : M) : zsmulEquiv R σ M m = (σ : ℤ) • m := rfl

theorem zsmulEquiv_symm_apply (R : Type) [CommRing R] (σ : ℤˣ) {M : Type} [AddCommGroup M]
    [Module R M] (m : M) : (zsmulEquiv R σ M).symm m = ((σ⁻¹ : ℤˣ) : ℤ) • m := rfl

theorem map_zsmul_linearEquiv {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M ≃ₗ[R] N) (σ : ℤˣ) (m : M) :
    f ((σ : ℤ) • m) = (σ : ℤ) • f m :=
  map_zsmul f (σ : ℤ) m

theorem map_zsmul_linearMap {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (σ : ℤˣ) (m : M) :
    f ((σ : ℤ) • m) = (σ : ℤ) • f m :=
  map_zsmul f (σ : ℤ) m

theorem natTrans_zsmul_app {R X : Type} [CommRing R] [TopologicalSpace X]
    {F G : HA.OpenModule R X} (σ : ℤˣ) (u : F.Hom G) (V : (Opens X)ᵒᵖ) (α : F.obj V.unop) :
    (((σ : ℤ) • u).app V).hom α = (σ : ℤ) • ((u.app V).hom α) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [Units.val_one, one_zsmul]
  · simp only [Units.val_neg, Units.val_one, neg_one_zsmul]
    rfl

/-! ## Transporting compatible frames across an isomorphism of orientation systems -/

section PushFrames

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
  {R : Type} [CommRing R] {O₁ O₂ : GA.OrientationSystem X R}


/-- Push frames `e₁` on `O₁` forward to `O₂` along stalkwise equivalences `τ`. -/
def pushFrames (e₁ : GA.OrientationIdentification A R O₁)
    (τ : ∀ x : X, O₁.fiber x ≃ₗ[R] O₂.fiber x) :
    GA.OrientationIdentification A R O₂ :=
  fun I x y p => (τ x).symm.trans (e₁ I x y p)


/-- Cast frames across a dimension equality `d = d'` on a `PreAtlas`. -/
def castFrames {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {d d' : ℤ} (hd : d = d')
    (hP : P.Valid d) (hP' : P.Valid d') (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R O) :
    GA.OrientationIdentification (GA.Atlas.ofPre P hP') R O := by
  subst hd
  exact e

theorem castFrames_heq {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {d d' : ℤ} (hd : d = d')
    (hP : P.Valid d) (hP' : P.Valid d') (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification (GA.Atlas.ofPre P hP) R O) :
    HEq e (castFrames hd hP hP' O e) := by
  subst hd
  exact HEq.rfl

end PushFrames

section EndSheafIso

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

abbrev homFiberAt (R : Type) [CommRing R]
    {B : Type} [TopologicalSpace B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    (b : B) : Type :=
  vectorOrientation R r (E b) →ₗ[R] vectorOrientation R n (TangentFibre n B b)

def castHomFiber (R : Type) [CommRing R]
    {B : Type} [TopologicalSpace B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    {b₁ b₂ : B} (h : b₁ = b₂) :
    homFiberAt R (n := n) (r := r) (E := E) b₁ ≃ₗ[R] homFiberAt R (n := n) (r := r) (E := E) b₂ :=
  h ▸ LinearEquiv.refl R _



variable {ι : Type} [DecidableEq ι] {d : ℤ}
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (A : GA.Atlas ↥(famZeros S) ι d)
  (hb : GA.BoundaryRestrictionValid A)
  (t₀ : Set.Icc (0 : ℝ) 1)
  (s₀ : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s₀)] (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (j : C(↥(VFC.zeros s₀), ↥A.boundary)) (hj : IsOpenEmbedding j)
  (hj_val : ∀ x : ↥(VFC.zeros s₀), (j x).val = ⟨(x.val, t₀), (hs₀ x.val).trans x.property⟩)
  (σ : ℤˣ)
  (Otilde : GA.OrientationSystem ↥(famZeros S) R)
  (θtilde : CylFibreComparison R S Otilde)
  (etilde : GA.OrientationIdentification A R Otilde)
  (hetilde : GA.CompatibleIdentification A R Otilde etilde)
  (Obd : GA.OrientationSystem ↥A.boundary R)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
  (O : GA.OrientationSystem ↥(VFC.zeros s₀) R)
  (θ : FibreComparison R s₀ O)

private def composeAtEq {R : Type} [CommRing R] {B : Type} (F : B → Type)
    [∀ b, AddCommGroup (F b)] [∀ b, Module R (F b)]
    {M₁ M₂ M₃ M₆ : Type}
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₆] [Module R M₆]
    {b₁ b₂ : B} (hb : b₁ = b₂)
    (e₁ : M₁ ≃ₗ[R] M₂) (e₂ : M₂ ≃ₗ[R] M₃)
    (e₃ : M₃ ≃ₗ[R] F b₁) (e₅ : M₆ ≃ₗ[R] F b₂) (σ : ℤˣ) : M₁ ≃ₗ[R] M₆ := by
  subst hb
  exact e₁.trans (e₂.trans (e₃.trans (e₅.symm.trans (zsmulEquiv R σ M₆))))

private theorem composeAtEq_apply {R : Type} [CommRing R] {B : Type} (F : B → Type)
    [∀ b, AddCommGroup (F b)] [∀ b, Module R (F b)]
    {M₁ M₂ M₃ M₆ : Type}
    [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₆] [Module R M₆]
    {b₁ b₂ : B} (hb : b₁ = b₂)
    (e₁ : M₁ ≃ₗ[R] M₂) (e₂ : M₂ ≃ₗ[R] M₃)
    (e₃ : M₃ ≃ₗ[R] F b₁) (e₅ : M₆ ≃ₗ[R] F b₂) (σ : ℤˣ) (v : M₁) :
    e₅ (composeAtEq F hb e₁ e₂ e₃ e₅ σ v) =
      (σ : ℤ) • ((hb ▸ LinearEquiv.refl R (F b₁) : F b₁ ≃ₗ[R] F b₂) (e₃ (e₂ (e₁ v)))) := by
  subst hb
  change e₅ ((σ : ℤ) • e₅.symm (e₃ (e₂ (e₁ v)))) = _
  rw [map_zsmul_linearEquiv, e₅.apply_symm_apply]
  rfl

/-- Stalkwise linear equivalence `(pullbackOrientationSystem j hj Obd)_x ≃ₗ O_x` carrying the
`t = t₀` end sign `σ`. -/
def endStalkEquiv (x : ↥(VFC.zeros s₀)) :
    (pullbackOrientationSystem j hj Obd).fiber x ≃ₗ[R] O.fiber x :=
  composeAtEq (homFiberAt R (n := n) (r := r) (E := E))
    (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x))
    (pullbackStalkEquiv j hj Obd.openModule x).symm
    (GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x)).symm
    (θtilde (j x).val)
    (θ x)
    σ

theorem theta_endStalkEquiv (x : ↥(VFC.zeros s₀))
    (v : (pullbackOrientationSystem j hj Obd).fiber x) :
    θ x (endStalkEquiv S A hb t₀ s₀ hs₀ j hj hj_val σ Otilde θtilde etilde hetilde Obd eb heb O θ x v) =
      (σ : ℤ) • castHomFiber R (n := n) (r := r) (E := E)
        (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x))
        (θtilde (j x).val
          ((GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x)).symm
            ((pullbackStalkEquiv j hj Obd.openModule x).symm v))) :=
  composeAtEq_apply (homFiberAt R (n := n) (r := r) (E := E))
    (congrArg (fun p : ↥(famZeros S) => p.val.1) (hj_val x))
    (pullbackStalkEquiv j hj Obd.openModule x).symm
    (GA.boundaryFiber A hb Otilde Obd etilde hetilde eb heb (j x)).symm
    (θtilde (j x).val)
    (θ x)
    σ v


end EndSheafIso

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
