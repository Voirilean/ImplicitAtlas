import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.ElementaryContraction.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.InvDiffeo
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.TranslateDiffeo

/-! A stable marked nodal curve has no unstable rational component
(Deligne–Mumford 1969 §1; Arbarello–Cornalba–Griffiths II, Ch. X). A genus-zero component with at
most two special points is a sphere, and the scalings fixing those points give infinitely many
marked automorphisms. -/

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.StableComponents

/-! ### Scalings of the sphere -/

/-- The scaling `z ↦ c z` of the sphere, fixing `∞`. -/
def scaleMap (c : ℂ) : RiemannSphere → RiemannSphere :=
  fun x => OnePoint.rec (C := fun _ => RiemannSphere) OnePoint.infty
    (fun z => OnePoint.some (c * z)) x

theorem scaleMap_infty (c : ℂ) : scaleMap c OnePoint.infty = OnePoint.infty := rfl

theorem scaleMap_coe (c z : ℂ) : scaleMap c (OnePoint.some z) = OnePoint.some (c * z) := rfl

theorem continuous_scaleMap {c : ℂ} (hc : c ≠ 0) : Continuous (scaleMap c) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    have h : Tendsto (fun w : ℂ => c * w) (coclosedCompact ℂ) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact]
      exact (Homeomorph.mulLeft₀ c hc).map_cocompact.le
    exact OnePoint.tendsto_coe_infty.comp h
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    exact (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)).continuousAt

theorem toC_inv_scaleMap_inv {c : ℂ} (w : ℂ) :
    toC (inv (scaleMap c (inv (OnePoint.some w)))) = c⁻¹ * w := by
  rw [Chartwise.toC_inv]
  by_cases hw : w = 0
  · subst hw
    rw [inv_coe, if_pos rfl, scaleMap_infty, mul_zero]
    show (0 : ℂ)⁻¹ = 0
    exact _root_.inv_zero
  · rw [inv_coe, if_neg hw, scaleMap_coe]
    show (c * w⁻¹)⁻¹ = c⁻¹ * w
    rw [mul_inv, _root_.inv_inv]

theorem contMDiff_scaleMap {c : ℂ} (hc : c ≠ 0) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n (scaleMap c) := by
  refine Chartwise.contMDiff_sphere_iff.2 ⟨continuous_scaleMap hc, ?_, ?_, ?_, ?_⟩
  · intro w _
    show ContDiffAt ℂ n (fun w : ℂ => c * w) w
    exact contDiffAt_const.mul contDiffAt_id
  · intro w hw
    have h : c * w ≠ 0 := fun h => hw (by rw [scaleMap_coe, h])
    simp only [Chartwise.toC_inv]
    show ContDiffAt ℂ n (fun w : ℂ => (c * w)⁻¹) w
    exact (contDiffAt_const.mul contDiffAt_id).inv h
  · intro w hw
    have h0 : w ≠ 0 := by
      intro h
      apply hw
      rw [inv_coe, if_pos h, scaleMap_infty]
    have e : (fun v : ℂ => toC (scaleMap c (inv (OnePoint.some v))))
        =ᶠ[𝓝 w] fun v => c * v⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with v hv
      rw [inv_coe, if_neg (show v ≠ 0 from hv), scaleMap_coe]
      rfl
    exact (contDiffAt_const.mul (contDiffAt_inv ℂ h0)).congr_of_eventuallyEq e
  · intro w _
    simp only [toC_inv_scaleMap_inv]
    exact contDiffAt_const.mul contDiffAt_id

/-- Scaling by a nonzero number as an analytic diffeomorphism of the sphere. -/
def scaleDiffeo (c : ℂ) (hc : c ≠ 0) :
    RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere where
  toFun := scaleMap c
  invFun := scaleMap c⁻¹
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (c⁻¹ * (c * z)) = OnePoint.some z
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (c * (c⁻¹ * z)) = OnePoint.some z
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  contMDiff_toFun := contMDiff_scaleMap hc ω
  contMDiff_invFun := contMDiff_scaleMap (_root_.inv_ne_zero hc) ω

/-- Two distinct points of the sphere can be moved to `∞` and `0`. -/
theorem exists_normalize (p q : RiemannSphere) (hpq : p ≠ q) :
    ∃ ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere,
      ψ p = OnePoint.infty ∧ ψ q = OnePoint.some 0 := by
  have step : ∃ χ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere,
      χ p = OnePoint.infty := by
    clear hpq
    induction p using OnePoint.rec with
    | infty => exact ⟨Diffeomorph.refl _ _ _, rfl⟩
    | coe a =>
      refine ⟨(translateDiffeo a).trans invDiffeo, ?_⟩
      show invDiffeo (translateDiffeo a (OnePoint.some a)) = OnePoint.infty
      rw [translateDiffeo_self, invDiffeo_zero]
  obtain ⟨χ, h1⟩ := step
  have h2 : χ q ≠ OnePoint.infty := fun h => hpq (χ.toEquiv.injective (h1.trans h.symm))
  obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 h2
  refine ⟨χ.trans (translateDiffeo b), ?_, ?_⟩
  · show translateDiffeo b (χ p) = OnePoint.infty
    rw [h1, translateDiffeo_infty]
  · show translateDiffeo b (χ q) = OnePoint.some 0
    rw [← hb, translateDiffeo_self]

/-- A set of at most two points of the sphere lies in a pair of distinct points. -/
theorem exists_pair (T : Set RiemannSphere) (hT : T.Finite) (hT2 : T.ncard ≤ 2) :
    ∃ p q : RiemannSphere, p ≠ q ∧ T ⊆ {p, q} := by
  by_cases h : ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2
  · obtain ⟨t1, h1, t2, h2, h12⟩ := h
    refine ⟨t1, t2, h12, fun x hx => ?_⟩
    by_contra hx'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx'
    have : 2 < T.ncard := (Set.two_lt_ncard hT).2
      ⟨t1, h1, t2, h2, x, hx, h12, Ne.symm hx'.1, Ne.symm hx'.2⟩
    omega
  · push_neg at h
    rcases T.eq_empty_or_nonempty with he | ⟨t1, h1⟩
    · exact ⟨OnePoint.infty, OnePoint.some 0, OnePoint.infty_ne_coe 0,
        by rw [he]; exact Set.empty_subset _⟩
    · have other : ∃ q : RiemannSphere, t1 ≠ q := by
        by_cases e : t1 = OnePoint.infty
        · exact ⟨OnePoint.some 0, by rw [e]; exact OnePoint.infty_ne_coe 0⟩
        · exact ⟨OnePoint.infty, e⟩
      obtain ⟨q, hq⟩ := other
      exact ⟨t1, q, hq, fun x hx => Or.inl (h x hx t1 h1)⟩

/-! ### Extension by the identity from a clopen set -/

section Extend

variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]

open Classical in
/-- Extend a self-map of an open set by the identity. -/
def extendMap (U : TopologicalSpace.Opens N) (f : U → U) : N → N :=
  fun x => if h : x ∈ U then (f ⟨x, h⟩ : N) else x

theorem extendMap_of_mem (U : TopologicalSpace.Opens N) (f : U → U) {x : N} (h : x ∈ U) :
    extendMap U f x = (f ⟨x, h⟩ : N) := dif_pos h

theorem extendMap_of_not_mem (U : TopologicalSpace.Opens N) (f : U → U) {x : N} (h : x ∉ U) :
    extendMap U f x = x := dif_neg h

theorem extendMap_leftInverse (U : TopologicalSpace.Opens N) (f g : U → U)
    (h : ∀ u, g (f u) = u) (x : N) : extendMap U g (extendMap U f x) = x := by
  by_cases hx : x ∈ U
  · rw [extendMap_of_mem U f hx, extendMap_of_mem U g (f ⟨x, hx⟩).2, Subtype.coe_eta, h]
  · rw [extendMap_of_not_mem U f hx, extendMap_of_not_mem U g hx]

variable [IsManifold 𝓘(ℂ, ℂ) ω N]

theorem contMDiff_extendMap (U : TopologicalSpace.Opens N) (hU : IsClosed (U : Set N))
    (f : U → U) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (extendMap U f) := by
  intro x
  by_cases hx : x ∈ U
  · have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : U => extendMap U f y) ⟨x, hx⟩ := by
      have e : (fun y : U => extendMap U f y) = fun y => (f y : N) := by
        funext y
        rw [extendMap_of_mem U f y.2, Subtype.coe_eta]
      rw [e]
      exact (contMDiff_subtype_val.comp hf) _
    exact contMDiffAt_subtype_iff.1 h
  · have e : extendMap U f =ᶠ[𝓝 x] id := by
      filter_upwards [hU.isOpen_compl.mem_nhds hx] with y hy
      exact extendMap_of_not_mem U f hy
    exact contMDiffAt_id.congr_of_eventuallyEq e

/-- A diffeomorphism of a clopen set, extended by the identity. -/
def extendDiffeo (U : TopologicalSpace.Opens N) (hU : IsClosed (U : Set N))
    (f : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U) : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N where
  toFun := extendMap U f
  invFun := extendMap U f.symm
  left_inv := extendMap_leftInverse U f f.symm f.symm_apply_apply
  right_inv := extendMap_leftInverse U f.symm f f.apply_symm_apply
  contMDiff_toFun := contMDiff_extendMap U hU f f.contMDiff
  contMDiff_invFun := contMDiff_extendMap U hU f.symm f.symm.contMDiff

end Extend

/-! ### Descent of automorphisms of the normalization -/

variable {g n : ℕ}

theorem ν_eq_of_fix (Γ : NodalCurve) (f : Γ.N → Γ.N) (hf : ∀ x ∈ Γ.branchPoints, f x = x)
    {a b : Γ.N} (h : Γ.ν a = Γ.ν b) : Γ.ν (f a) = Γ.ν (f b) := by
  by_cases hab : a = b
  · rw [hab]
  · rw [hf a ⟨b, hab, h⟩, hf b ⟨a, Ne.symm hab, h.symm⟩]
    exact h

/-- A diffeomorphism of the normalization fixing all special points descends to a marked
automorphism of the curve. -/
def isoOfFix (A : MarkedCurve g n) (F : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N)
    (hF : ∀ x, x ∈ A.curve.branchPoints ∨ A.curve.ν x ∈ Set.range A.mark → F x = x) :
    MarkedCurve.Iso A A :=
  have hb : ∀ x ∈ A.curve.branchPoints, F x = x := fun x hx => hF x (Or.inl hx)
  have hb' : ∀ x ∈ A.curve.branchPoints, F.symm x = x := fun x hx => by
    conv_lhs => rw [← hb x hx]
    exact F.symm_apply_apply x
  let s : A.curve.C → A.curve.N := Function.surjInv A.curve.ν_surjective
  have hs : ∀ c, A.curve.ν (s c) = c := Function.surjInv_eq A.curve.ν_surjective
  have hν : ∀ a, A.curve.ν (F (s (A.curve.ν a))) = A.curve.ν (F a) := fun a =>
    ν_eq_of_fix A.curve F hb (hs _)
  { lift := F
    hom :=
      { toFun := fun c => A.curve.ν (F (s c))
        invFun := fun c => A.curve.ν (F.symm (s c))
        left_inv := fun c => by
          show A.curve.ν (F.symm (s (A.curve.ν (F (s c))))) = c
          rw [ν_eq_of_fix A.curve F.symm hb' (hs (A.curve.ν (F (s c)))),
            F.symm_apply_apply, hs]
        right_inv := fun c => by
          show A.curve.ν (F (s (A.curve.ν (F.symm (s c))))) = c
          rw [hν, F.apply_symm_apply, hs] }
    hom_ν := hν
    hom_mark := fun i => by
      obtain ⟨m, hm⟩ := A.curve.ν_surjective (A.mark i)
      show A.curve.ν (F (s (A.mark i))) = A.mark i
      rw [← hm, hν, hF m (Or.inr ⟨i, hm.symm⟩)] }

theorem isoOfFix_hom_ν (A : MarkedCurve g n)
    (F : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N)
    (hF : ∀ x, x ∈ A.curve.branchPoints ∨ A.curve.ν x ∈ Set.range A.mark → F x = x)
    (a : A.curve.N) : (isoOfFix A F hF).hom (A.curve.ν a) = A.curve.ν (F a) :=
  (isoOfFix A F hF).hom_ν a

/-! ### Stability -/

theorem noUnstableRational_of_isStable (g n : ℕ) (A : MarkedCurve g n)
    (hs : IsStable (markedRelation g n) A) (K : ConnectedComponents A.curve.N) :
    ¬ unstableRational A K := by
  intro hK
  classical
  have := locallyConnected A
  let U : TopologicalSpace.Opens A.curve.N := ⟨E A K, (isClopen_E A K).2⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (isClopen_E A K).1.isCompact
  have : ConnectedSpace U := by
    obtain ⟨x, hx⟩ := E_nonempty A K
    have h : IsConnected (E A K) := by
      rw [E_eq_component A K hx]
      exact isConnected_connectedComponent
    exact isConnected_iff_connectedSpace.1 h
  have hg : Module.finrank ℚ (VFC.HQ 1 U) / 2 = 0 := hK.1
  obtain ⟨φ⟩ := Uniformization.genusZeroUniformization U hg
  let S : Set U := Subtype.val ⁻¹' specialOn A K
  have hSf : S.Finite := hK.2.1.preimage Subtype.val_injective.injOn
  have hS2 : S.ncard ≤ 2 :=
    le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun u hu => hu)
      Subtype.val_injective.injOn hK.2.1) hK.2.2
  obtain ⟨p, q, hpq, hsub⟩ := exists_pair (φ '' S) (hSf.image _) ((Set.ncard_image_le hSf).trans hS2)
  obtain ⟨ψ, hp, hq⟩ := exists_normalize p q hpq
  have hc : ∀ k : ℕ, (k : ℂ) + 1 ≠ 0 := fun k => Nat.cast_add_one_ne_zero k
  let τ : ℕ → (U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U) := fun k =>
    φ.trans (ψ.trans ((scaleDiffeo _ (hc k)).trans (ψ.symm.trans φ.symm)))
  have hτ : ∀ k (u : U), τ k u = φ.symm (ψ.symm (scaleDiffeo _ (hc k) (ψ (φ u)))) :=
    fun k u => rfl
  have hfixS : ∀ k (u : U), u ∈ S → τ k u = u := by
    intro k u hu
    have h : scaleDiffeo _ (hc k) (ψ (φ u)) = ψ (φ u) := by
      rcases hsub ⟨u, hu, rfl⟩ with h | h
      · rw [h, hp]
        rfl
      · rw [Set.mem_singleton_iff.1 h, hq]
        show OnePoint.some (((k : ℂ) + 1) * 0) = OnePoint.some 0
        rw [mul_zero]
    rw [hτ, h, ψ.symm_apply_apply, φ.symm_apply_apply]
  have hU : IsClosed (U : Set A.curve.N) := (isClopen_E A K).1
  let F : ℕ → (A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N) := fun k =>
    extendDiffeo U hU (τ k)
  have hF : ∀ k x, x ∈ A.curve.branchPoints ∨ A.curve.ν x ∈ Set.range A.mark → F k x = x := by
    intro k x hx
    show extendMap U (τ k) x = x
    by_cases hxU : x ∈ U
    · rw [extendMap_of_mem U _ hxU, hfixS k ⟨x, hxU⟩ ⟨hxU, hx⟩]
    · exact extendMap_of_not_mem U _ hxU
  let Φ : ℕ → automorphismGroup (markedRelation g n) A := fun k =>
    ⟨(isoOfFix A (F k) (hF k)).hom, Set.mem_range.2 ⟨isoOfFix A (F k) (hF k), rfl⟩,
      (isoOfFix A (F k) (hF k)).hom_mark⟩
  -- a point of the component which is neither a branch point nor over `p`, `q`
  have : Infinite U := φ.toEquiv.infinite_iff.2 (inferInstanceAs (Infinite (Option ℂ)))
  have hbad : ((Subtype.val ⁻¹' A.curve.branchPoints : Set U) ∪
      (fun u => ψ (φ u)) ⁻¹' {OnePoint.infty, OnePoint.some 0}).Finite := by
    refine (A.curve.branchPoints_finite.preimage Subtype.val_injective.injOn).union ?_
    exact (Set.toFinite _).preimage
      (fun a _ b _ h => φ.toEquiv.injective (ψ.toEquiv.injective h))
  obtain ⟨u, hu⟩ := hbad.infinite_compl.nonempty
  simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
  obtain ⟨hub, hui, hu0⟩ := hu
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hui
  have hz0 : z ≠ 0 := fun h => hu0 (by rw [← hz, h])
  have hnb : ∀ k, F k u.val ∉ A.curve.branchPoints := by
    intro k h
    have h1 : F k (F k u.val) = F k u.val := hF k _ (Or.inl h)
    have h2 : F k u.val = u.val := (F k).toEquiv.injective h1
    exact hub (h2 ▸ h)
  have hinj : Function.Injective Φ := by
    intro k l hkl
    have h : (isoOfFix A (F k) (hF k)).hom (A.curve.ν u.val)
        = (isoOfFix A (F l) (hF l)).hom (A.curve.ν u.val) :=
      congrArg (fun σ : automorphismGroup (markedRelation g n) A => σ.1 (A.curve.ν u.val)) hkl
    rw [isoOfFix_hom_ν, isoOfFix_hom_ν] at h
    have h1 : F k u.val = F l u.val := by
      by_contra hne
      exact hnb k ⟨_, hne, h⟩
    have e : ∀ m, F m u.val = (τ m u : A.curve.N) := fun m => extendMap_of_mem U _ u.2
    rw [e, e] at h1
    have h2 : τ k u = τ l u := Subtype.ext h1
    rw [hτ, hτ] at h2
    have h3 := ψ.symm.toEquiv.injective (φ.symm.toEquiv.injective h2)
    rw [← hz] at h3
    have h4 : ((k : ℂ) + 1) * z = ((l : ℂ) + 1) * z := OnePoint.coe_injective h3
    exact Nat.cast_injective (R := ℂ) (add_right_cancel (mul_right_cancel₀ hz0 h4))
  have : Finite (automorphismGroup (markedRelation g n) A) := hs
  have : Finite ℕ := Finite.of_injective Φ hinj
  exact not_finite ℕ

end ImplicitAtlas.Full.DM.Impl.StableComponents
