import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism

/-!
# The coefficient system `Hom(o_E, o_B)` is locally constant

Homotopy invariance of relative homology shows that changes of trivialization act locally
constantly on the fibre orientations.  Consequently the zero set of a section of
`Hom(o_E, o_B)` is open, and every value at a point extends to a local section.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] (r : ℕ)

unseal ImplicitAtlas.Full.SA.vectorOrientation in
theorem orientationMap_comp' {V W Z : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [AddCommGroup Z] [Module ℝ Z]
    [TopologicalSpace Z] (L : V ≃L[ℝ] W) (M : W ≃L[ℝ] Z) :
    orientationMap R r (L.trans M) = orientationMap R r L ≫ orientationMap R r M := by
  have hL : Set.MapsTo L ({0} : Set V)ᶜ ({0} : Set W)ᶜ :=
    fun x hx h => hx (L.injective (h.trans (map_zero L).symm))
  have hM : Set.MapsTo M ({0} : Set W)ᶜ ({0} : Set Z)ᶜ :=
    fun x hx h => hx (M.injective (h.trans (map_zero M).symm))
  have key := congrArg (fun m => HomologicalComplex.homologyMap m r)
    (HA.pairMap_comp R ({0} : Set V)ᶜ ({0} : Set W)ᶜ ({0} : Set Z)ᶜ ⟨L, L.continuous⟩
      ⟨M, M.continuous⟩ hL hM)
  dsimp only at key
  rw [HomologicalComplex.homologyMap_comp] at key
  exact key.symm

theorem homologyMap_pairMap_eq_id {X : Type} [TopologicalSpace X] (A : Set X) (f : C(X, X))
    (e : f = ContinuousMap.id X) (h : Set.MapsTo f A A) :
    HomologicalComplex.homologyMap (HA.pairMap R A A f h) r = 𝟙 _ := by
  subst e
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]

unseal ImplicitAtlas.Full.SA.vectorOrientation in
theorem orientationMap_refl' (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] :
    orientationMap R r (ContinuousLinearEquiv.refl ℝ V) = 𝟙 _ := by
  exact homologyMap_pairMap_eq_id R r ({0} : Set V)ᶜ
    ⟨_, (ContinuousLinearEquiv.refl ℝ V).continuous⟩ (ContinuousMap.ext fun _ => rfl)
    (fun x hx h => hx h)

/-- The isomorphism of orientation modules induced by a linear homeomorphism. -/
def orientationEquiv {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W) :
    vectorOrientation R r V ≃ₗ[R] vectorOrientation R r W :=
  LinearEquiv.ofLinear (orientationMap R r L).hom (orientationMap R r L.symm).hom
    (by
      have h : orientationMap R r L.symm ≫ orientationMap R r L = 𝟙 _ := by
        have e : L.symm.trans L = ContinuousLinearEquiv.refl ℝ W :=
          ContinuousLinearEquiv.ext (funext fun x => L.apply_symm_apply x)
        rw [← orientationMap_comp', e, orientationMap_refl']
      have h' := congrArg ModuleCat.Hom.hom h
      rwa [ModuleCat.hom_comp, ModuleCat.hom_id] at h')
    (by
      have h : orientationMap R r L ≫ orientationMap R r L.symm = 𝟙 _ := by
        have e : L.trans L.symm = ContinuousLinearEquiv.refl ℝ V :=
          ContinuousLinearEquiv.ext (funext fun x => L.symm_apply_apply x)
        rw [← orientationMap_comp', e, orientationMap_refl']
      have h' := congrArg ModuleCat.Hom.hom h
      rwa [ModuleCat.hom_comp, ModuleCat.hom_id] at h')

unseal ImplicitAtlas.Full.SA.vectorOrientation in
/-- Nearby linear homeomorphisms induce the same map of orientation modules. -/
theorem orientationMap_near {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L M : V ≃L[ℝ] V)
    (h : ‖(M.symm : V →L[ℝ] V)‖ * ‖(L : V →L[ℝ] V) - (M : V →L[ℝ] V)‖ < 1) :
    orientationMap R r M = orientationMap R r L := by
  let H : C(V × unitInterval, V) :=
    ⟨fun x => M x.1 + (x.2 : ℝ) • (L x.1 - M x.1), by fun_prop⟩
  have hM : Set.MapsTo M ({0} : Set V)ᶜ ({0} : Set V)ᶜ :=
    fun x hx h => hx (M.injective (h.trans (map_zero M).symm))
  have hL : Set.MapsTo L ({0} : Set V)ᶜ ({0} : Set V)ᶜ :=
    fun x hx h => hx (L.injective (h.trans (map_zero L).symm))
  have h0 : ∀ z, M z = H (z, 0) := fun z => by
    show M z = M z + ((0 : unitInterval) : ℝ) • (L z - M z)
    rw [Set.Icc.coe_zero, zero_smul, add_zero]
  have h1 : ∀ z, L z = H (z, 1) := fun z => by
    show L z = M z + ((1 : unitInterval) : ℝ) • (L z - M z)
    rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
  have hH : ∀ z ∈ ({0} : Set V)ᶜ, ∀ t, H (z, t) ∈ ({0} : Set V)ᶜ := fun z hz t hh => by
    apply hz
    replace hh : M z + (t : ℝ) • (L z - M z) = 0 := hh
    show z = 0
    by_contra hz0
    have a1 : M z = -((t : ℝ) • (L z - M z)) := eq_neg_of_add_eq_zero_left hh
    have a3 : ‖z‖ ≤ ‖(M.symm : V →L[ℝ] V)‖ * ‖M z‖ := by
      have := (M.symm : V →L[ℝ] V).le_opNorm (M z)
      simpa using this
    have a4 : ‖M z‖ ≤ ‖(L : V →L[ℝ] V) - (M : V →L[ℝ] V)‖ * ‖z‖ := by
      rw [a1, norm_neg, norm_smul]
      have ht : ‖(t : ℝ)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg t.2.1]; exact t.2.2
      refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
      exact ((L : V →L[ℝ] V) - (M : V →L[ℝ] V)).le_opNorm z
    have a5 : ‖z‖ ≤
        (‖(M.symm : V →L[ℝ] V)‖ * ‖(L : V →L[ℝ] V) - (M : V →L[ℝ] V)‖) * ‖z‖ := by
      rw [mul_assoc]
      exact a3.trans (mul_le_mul_of_nonneg_left a4 (norm_nonneg _))
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    nlinarith
  have key := ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy R
    ({0} : Set V)ᶜ ({0} : Set V)ᶜ r H ⟨M, M.continuous⟩ ⟨L, L.continuous⟩ h0 h1 hH hM hL
  exact key

section Bundle
variable {B : Type} [TopologicalSpace B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- Fibre transports in two trivializations differ locally by a constant map. -/
theorem transport_local
    (e₁ e₂ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₁] [MemTrivializationAtlas e₂] {b₀ : B}
    (h₁ : b₀ ∈ e₁.baseSet) (h₂ : b₀ ∈ e₂.baseSet) :
    ∃ c : modelOrientation R r →ₗ[R] modelOrientation R r, ∀ᶠ b in 𝓝 b₀,
      ∀ (h1 : b ∈ e₁.baseSet) (h2 : b ∈ e₂.baseSet) (w : vectorOrientation R r (E b)),
        (fibreTransport R r e₂ b h2).hom w = c ((fibreTransport R r e₁ b h1).hom w) := by
  have hopen : IsOpen (e₁.baseSet ∩ e₂.baseSet) := e₁.open_baseSet.inter e₂.open_baseSet
  have hL : ContinuousAt (fun b => (e₁.coordChangeL ℝ e₂ b : VFC.Rn r →L[ℝ] VFC.Rn r)) b₀ :=
    (continuousOn_coordChange ℝ e₁ e₂).continuousAt (hopen.mem_nhds ⟨h₁, h₂⟩)
  refine ⟨(orientationMap R r (e₁.coordChangeL ℝ e₂ b₀)).hom, ?_⟩
  have hsmall : ∀ᶠ b in 𝓝 b₀,
      ‖((e₁.coordChangeL ℝ e₂ b₀).symm : VFC.Rn r →L[ℝ] VFC.Rn r)‖ *
        ‖(e₁.coordChangeL ℝ e₂ b : VFC.Rn r →L[ℝ] VFC.Rn r) -
          (e₁.coordChangeL ℝ e₂ b₀ : VFC.Rn r →L[ℝ] VFC.Rn r)‖ < 1 := by
    have hc : ContinuousAt (fun b =>
        ‖((e₁.coordChangeL ℝ e₂ b₀).symm : VFC.Rn r →L[ℝ] VFC.Rn r)‖ *
          ‖(e₁.coordChangeL ℝ e₂ b : VFC.Rn r →L[ℝ] VFC.Rn r) -
            (e₁.coordChangeL ℝ e₂ b₀ : VFC.Rn r →L[ℝ] VFC.Rn r)‖) b₀ :=
      continuousAt_const.mul (hL.sub continuousAt_const).norm
    refine hc.eventually_lt_const ?_
    simp
  filter_upwards [hsmall, hopen.mem_nhds ⟨h₁, h₂⟩] with b hb _ h1 h2 w
  have hmap : orientationMap R r (e₁.coordChangeL ℝ e₂ b₀) =
      orientationMap R r (e₁.coordChangeL ℝ e₂ b) :=
    orientationMap_near R r _ _ hb
  have htrans : e₂.continuousLinearEquivAt ℝ b h2 =
      (e₁.continuousLinearEquivAt ℝ b h1).trans (e₁.coordChangeL ℝ e₂ b) := by
    refine ContinuousLinearEquiv.ext (funext fun y => ?_)
    show (e₂ ⟨b, y⟩).2 = e₁.coordChangeL ℝ e₂ b ((e₁ ⟨b, y⟩).2)
    rw [Trivialization.coordChangeL_apply e₁ e₂ ⟨h1, h2⟩,
      Trivialization.symm_apply_apply_mk e₁ h1]
  show (orientationMap R r (e₂.continuousLinearEquivAt ℝ b h2)).hom w =
    (orientationMap R r (e₁.coordChangeL ℝ e₂ b₀)).hom
      ((orientationMap R r (e₁.continuousLinearEquivAt ℝ b h1)).hom w)
  rw [htrans, orientationMap_comp', hmap]
  rfl

end Bundle

section Base
variable (n : ℕ) {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

theorem isOpen_zeros (W : Opens B)
    (ξ : homFamilies R n r (E := E) (ContinuousMap.id B) W) :
    IsOpen {b : B | ∃ h : b ∈ W, ξ.1 ⟨b, h⟩ = 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro b₀ ⟨h₀, hz⟩
  let e := trivializationAt (VFC.Rn r) E b₀
  let e' := trivializationAt (VFC.Rn n) (TangentFibre n B) b₀
  have he : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b₀
  have he' : b₀ ∈ e'.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) b₀
  obtain ⟨f, hf⟩ := ξ.2 e e' ⟨b₀, h₀⟩ he he'
  have hf0 : f = 0 := by
    refine LinearMap.ext fun v => ?_
    have h := hf.self_of_nhds he he'
      ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀ he)).symm v)
    rw [hz, LinearMap.zero_apply, map_zero] at h
    have h' : (fibreTransport R r e b₀ he).hom
        ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀ he)).symm v) = v :=
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀ he)).apply_symm_apply v
    exact (h.trans (congrArg f h')).symm
  have hv : Continuous (Subtype.val : W → B) := continuous_subtype_val
  have m1 : ∀ᶠ z : W in 𝓝 ⟨b₀, h₀⟩, z.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage hv).mem_nhds he
  have m2 : ∀ᶠ z : W in 𝓝 ⟨b₀, h₀⟩, z.1 ∈ e'.baseSet :=
    (e'.open_baseSet.preimage hv).mem_nhds he'
  rw [← W.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨b₀, h₀⟩, Filter.mem_map]
  filter_upwards [hf, m1, m2] with z hz1 hz2 hz3
  refine ⟨z.2, ?_⟩
  refine LinearMap.ext fun w => ?_
  have h := hz1 hz2 hz3 w
  rw [hf0, LinearMap.zero_apply] at h
  exact (orientationEquiv R n (e'.continuousLinearEquivAt ℝ z.1 hz3)).injective
    (h.trans (map_zero _).symm)

theorem exists_homFamily (b₀ : B)
    (φ : vectorOrientation R r (E b₀) →ₗ[R] vectorOrientation R n (TangentFibre n B b₀)) :
    ∃ (W : Opens B) (h₀ : b₀ ∈ W) (β : homFamilies R n r (E := E) (ContinuousMap.id B) W),
      β.1 ⟨b₀, h₀⟩ = φ := by
  let e := trivializationAt (VFC.Rn r) E b₀
  let e' := trivializationAt (VFC.Rn n) (TangentFibre n B) b₀
  have he : b₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b₀
  have he' : b₀ ∈ e'.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) b₀
  let W : Opens B := ⟨e.baseSet ∩ e'.baseSet, e.open_baseSet.inter e'.open_baseSet⟩
  let f : modelOrientation R r →ₗ[R] modelOrientation R n :=
    (orientationEquiv R n (e'.continuousLinearEquivAt ℝ b₀ he')).toLinearMap ∘ₗ φ ∘ₗ
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀ he)).symm.toLinearMap
  let β : ∀ z : W, vectorOrientation R r (E z.1) →ₗ[R]
      vectorOrientation R n (TangentFibre n B z.1) := fun z =>
    (orientationEquiv R n (e'.continuousLinearEquivAt ℝ z.1 z.2.2)).symm.toLinearMap ∘ₗ f ∘ₗ
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ z.1 z.2.1)).toLinearMap
  have hβ : IsHomFamily R n r (ContinuousMap.id B) W β := by
    intro e₂ _ e₂' _ z₀ hz hz'
    obtain ⟨c, hc⟩ := transport_local R r e₂ e hz z₀.2.1
    obtain ⟨c', hc'⟩ := transport_local R n e' e₂' z₀.2.2 hz'
    refine ⟨c' ∘ₗ f ∘ₗ c, ?_⟩
    have hv : Continuous (Subtype.val : W → B) := continuous_subtype_val
    filter_upwards [hv.continuousAt.eventually hc, hv.continuousAt.eventually hc']
      with z h1 h2 h h' w
    have a1 := h1 h z.2.1 w
    have a2 := h2 z.2.2 h' (β z w)
    refine a2.trans ?_
    have a3 : (fibreTransport R n e' z.1 z.2.2).hom (β z w) =
        f ((fibreTransport R r e z.1 z.2.1).hom w) :=
      (orientationEquiv R n (e'.continuousLinearEquivAt ℝ z.1 z.2.2)).apply_symm_apply _
    refine (congrArg c' a3).trans ?_
    exact congrArg (fun y => c' (f y)) a1
  refine ⟨W, ⟨he, he'⟩, ⟨β, hβ⟩, ?_⟩
  refine LinearMap.ext fun w => ?_
  show (orientationEquiv R n (e'.continuousLinearEquivAt ℝ b₀ he')).symm
    (orientationEquiv R n (e'.continuousLinearEquivAt ℝ b₀ he')
      (φ ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀ he)).symm
        (orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀ he) w)))) = φ w
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Base

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

end
