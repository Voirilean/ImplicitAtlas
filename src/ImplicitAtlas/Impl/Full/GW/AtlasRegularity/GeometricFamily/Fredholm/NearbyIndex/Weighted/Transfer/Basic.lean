import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedParts
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
# Fredholm Transfer from a Weighted Cylindrical Model

Implements `WeightedModelTransfer` (Pardon arXiv:1309.2370v6, Lemma B.5.2):
given any `WeightedFredholmModel w p`, we obtain the Banach realization `R` of its
admissible `CylindricalEllipticData` via `FredholmAnalysis.Rows.cylindrical`, descend
the finite-codimension constraint `codimConstraint` to a bounded linear functional
`Ψ : R.Xs →L[ℝ] M.codimSpace`, restrict `R.op` to the closed finite-codimension kernel
`W₀ = ker Ψ` using `ClosedFiniteCodimRestrictionStable`, construct explicit continuous
linear equivalences `↥(FrozenSubspace w p) ≃L[ℝ] ↥W₀` and `R.Xt ≃L[ℝ] (w.f p).H` from
the two-sided norm equivalences, identify `(w.f p).D.comp (FrozenSubspace w p).subtypeL`
with the conjugated operator via `weakImage_null`, and conclude `IsFredholmOperator`
via `fredholmCondition_comp_continuousLinearEquiv`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Transfer.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open Filter Topology

section RealizationHelpers

variable {T X : Type} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {rel : X → T → Prop} {carrier : Set T} {nrm : T → ℝ}

private lemma rel_zero (hR : IsClassRealization X rel carrier nrm) : rel 0 0 := by
  obtain ⟨t, ht⟩ := hR.exists_rep 0
  simpa using hR.rel_smul 0 0 t ht

private lemma rel_neg (hR : IsClassRealization X rel carrier nrm)
    {x : X} {t : T} (h : rel x t) : rel (-x) (-t) := by
  simpa using hR.rel_smul (-1) x t h

private lemma rel_sub (hR : IsClassRealization X rel carrier nrm)
    {x y : X} {s t : T} (hs : rel x s) (ht : rel y t) : rel (x - y) (s - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hR.rel_add x (-y) s (-t) hs (rel_neg hR ht)

private lemma nrm_zero (hR : IsClassRealization X rel carrier nrm) : nrm 0 = 0 := by
  have h := hR.norm_rep 0 0 (rel_zero hR)
  simpa using h.symm

private lemma eq_of_nrm_sub_eq_zero (hR : IsClassRealization X rel carrier nrm)
    {x y : X} {s t : T} (hs : rel x s) (ht : rel y t) (h0 : nrm (s - t) = 0) :
    x = y := by
  have hsub := rel_sub hR hs ht
  have hnorm : ‖x - y‖ = 0 := by
    rw [hR.norm_rep (x - y) (s - t) hsub, h0]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private lemma nrm_sub_eq_zero_of_rel (hR : IsClassRealization X rel carrier nrm)
    {x : X} {s t : T} (hs : rel x s) (ht : rel x t) :
    nrm (s - t) = 0 := by
  have hsub := rel_sub hR hs ht
  have hnorm := hR.norm_rep (x - x) (s - t) hsub
  simpa using hnorm.symm

end RealizationHelpers

section EquivHelper

private def continuousLinearEquivOfNormEquiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗ[ℝ] F) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (_hC₂ : 0 < C₂)
    (hnorm : ∀ x : E, C₁ * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ C₂ * ‖x‖) :
    E ≃L[ℝ] F where
  toLinearEquiv := e
  continuous_toFun :=
    (e.toLinearMap.mkContinuous C₂ fun x => (hnorm x).2).continuous
  continuous_invFun :=
    (e.symm.toLinearMap.mkContinuous C₁⁻¹ fun y => by
      have h := (hnorm (e.symm y)).1
      rw [e.apply_symm_apply] at h
      have h1 : ‖e.symm y‖ ≤ C₁⁻¹ * ‖y‖ := by
        rw [inv_mul_eq_div, le_div_iff₀' hC₁]
        exact h
      exact h1).continuous

end EquivHelper

section Transfer

private theorem transfer_at {I : Context} {g : G I} {w : W g} {p : g.D.P}
    (M : WeightedFredholmModel w p) :
    IsFredholmOperator ((w.f p).D.comp (FrozenSubspace w p).subtypeL) := by
  obtain ⟨R⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.cylindrical
      (G.UnitFrame (I := I)) M.D g.D.k g.D.δ M.δm M.admissible
  letI : NormedAddCommGroup R.Xs := R.normedS
  letI : NormedSpace ℝ R.Xs := R.spaceS
  letI : CompleteSpace R.Xs := R.completeS
  letI : NormedAddCommGroup R.Xt := R.normedT
  letI : NormedSpace ℝ R.Xt := R.spaceT
  letI : CompleteSpace R.Xt := R.completeT
  -- 1. Descend `M.codimConstraint` to a continuous linear map `Ψ : R.Xs →L[ℝ] M.codimSpace`.
  obtain ⟨CΨ, hCΨ_nonneg, hCΨ⟩ := M.codim_bound
  have hΨ_indep : ∀ (x : R.Xs) (s t : SrcTuple M.D),
      R.relS x s → R.relS x t → M.codimConstraint s = M.codimConstraint t := by
    intro x s t hs ht
    have hsub : R.relS (x - x) (s - t) := rel_sub R.isRealizationS hs ht
    have hmem : s - t ∈ srcSections M.D g.D.k g.D.δ M.δm := R.isRealizationS.rep_mem _ _ hsub
    have h0 : srcNorm M.D g.D.k (s - t) = 0 := nrm_sub_eq_zero_of_rel R.isRealizationS hs ht
    have hle : ‖M.codimConstraint (s - t)‖ ≤ 0 := by
      calc ‖M.codimConstraint (s - t)‖
          ≤ CΨ * srcNorm M.D g.D.k (s - t) := hCΨ (s - t) hmem
        _ = 0 := by rw [h0, mul_zero]
    have hzero : M.codimConstraint (s - t) = 0 :=
      norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  let Ψfun : R.Xs → M.codimSpace := fun x =>
    M.codimConstraint (R.isRealizationS.exists_rep x).choose
  have hΨ_apply : ∀ (x : R.Xs) (s : SrcTuple M.D), R.relS x s → Ψfun x = M.codimConstraint s := by
    intro x s hs
    exact hΨ_indep x _ s (R.isRealizationS.exists_rep x).choose_spec hs
  let Ψlin : R.Xs →ₗ[ℝ] M.codimSpace :=
    { toFun := Ψfun
      map_add' := fun x y => by
        obtain ⟨sx, hsx⟩ := R.isRealizationS.exists_rep x
        obtain ⟨sy, hsy⟩ := R.isRealizationS.exists_rep y
        rw [hΨ_apply (x + y) (sx + sy) (R.isRealizationS.rel_add x y sx sy hsx hsy),
            hΨ_apply x sx hsx, hΨ_apply y sy hsy, map_add]
      map_smul' := fun c x => by
        obtain ⟨sx, hsx⟩ := R.isRealizationS.exists_rep x
        change Ψfun (c • x) = c • Ψfun x
        rw [hΨ_apply (c • x) (c • sx) (R.isRealizationS.rel_smul c x sx hsx),
            hΨ_apply x sx hsx, map_smul] }
  let Ψ : R.Xs →L[ℝ] M.codimSpace :=
    Ψlin.mkContinuous CΨ fun x => by
      obtain ⟨s, hs⟩ := R.isRealizationS.exists_rep x
      change ‖Ψfun x‖ ≤ CΨ * ‖x‖
      rw [hΨ_apply x s hs, R.isRealizationS.norm_rep x s hs]
      exact hCΨ s (R.isRealizationS.rep_mem x s hs)
  -- 2. Restrict `R.op` to the closed finite-codimension kernel `W₀ = ker Ψ`.
  let W₀ : Submodule ℝ R.Xs := LinearMap.ker Ψ.toLinearMap
  have hW₀_closed : IsClosed (W₀ : Set R.Xs) := by
    have hEq : (W₀ : Set R.Xs) = Ψ ⁻¹' ({0} : Set M.codimSpace) := rfl
    rw [hEq]
    exact isClosed_singleton.preimage Ψ.continuous
  have hW₀_fin : FiniteDimensional ℝ (R.Xs ⧸ W₀) := by
    haveI : FiniteDimensional ℝ (LinearMap.range Ψ.toLinearMap) := inferInstance
    exact (LinearMap.quotKerEquivRange Ψ.toLinearMap).symm.finiteDimensional
  have hRes : fredholmCondition (R.op.comp W₀.subtypeL) :=
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Stability.restriction_stable
      R.Xs R.Xt R.op W₀ hW₀_closed hW₀_fin R.fredholm).1
  -- 3. Construct the source equivalence `S : ↥(FrozenSubspace w p) ≃L[ℝ] ↥W₀`.
  let srcToXs : ↥(FrozenSubspace w p) → R.Xs := fun ξ =>
    (R.isRealizationS.surj (M.srcMap ξ) (M.src_mem ξ)).choose
  have hsrcToXs_rel : ∀ ξ, R.relS (srcToXs ξ) (M.srcMap ξ) := fun ξ =>
    (R.isRealizationS.surj (M.srcMap ξ) (M.src_mem ξ)).choose_spec
  have hsrcToXs_mem : ∀ ξ, srcToXs ξ ∈ W₀ := by
    intro ξ
    change Ψ (srcToXs ξ) = 0
    change Ψfun (srcToXs ξ) = 0
    rw [hΨ_apply (srcToXs ξ) (M.srcMap ξ) (hsrcToXs_rel ξ)]
    rw [M.codim_ker (M.srcMap ξ) (M.src_mem ξ)]
    refine ⟨ξ, ?_⟩
    rw [sub_self]
    exact nrm_zero R.isRealizationS
  let SlinMap : ↥(FrozenSubspace w p) →ₗ[ℝ] ↥W₀ :=
    { toFun := fun ξ => ⟨srcToXs ξ, hsrcToXs_mem ξ⟩
      map_add' := fun ξ₁ ξ₂ => by
        apply Subtype.ext
        have h1 := hsrcToXs_rel (ξ₁ + ξ₂)
        rw [map_add] at h1
        have h2 := R.isRealizationS.rel_add _ _ _ _ (hsrcToXs_rel ξ₁) (hsrcToXs_rel ξ₂)
        exact R.isRealizationS.unique _ _ _ h1 h2
      map_smul' := fun c ξ => by
        apply Subtype.ext
        have h1 := hsrcToXs_rel (c • ξ)
        rw [map_smul] at h1
        have h2 := R.isRealizationS.rel_smul c _ _ (hsrcToXs_rel ξ)
        exact R.isRealizationS.unique _ _ _ h1 h2 }
  obtain ⟨C₁, C₂, hC₁, hC₂, hsrc_norm⟩ := M.src_norm_equiv
  have hS_norm : ∀ ξ : ↥(FrozenSubspace w p),
      C₁ * ‖ξ‖ ≤ ‖SlinMap ξ‖ ∧ ‖SlinMap ξ‖ ≤ C₂ * ‖ξ‖ := by
    intro ξ
    have hEq : ‖SlinMap ξ‖ = srcNorm M.D g.D.k (M.srcMap ξ) :=
      R.isRealizationS.norm_rep (srcToXs ξ) (M.srcMap ξ) (hsrcToXs_rel ξ)
    rw [hEq]
    exact hsrc_norm ξ
  have hS_inj : Function.Injective SlinMap := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hle : C₁ * ‖ξ‖ ≤ 0 := by
      simpa [hξ] using (hS_norm ξ).1
    have hnorm0 : ‖ξ‖ = 0 := by
      have hge : 0 ≤ C₁ * ‖ξ‖ := mul_nonneg (le_of_lt hC₁) (norm_nonneg ξ)
      have hmul0 : C₁ * ‖ξ‖ = 0 := le_antisymm hle hge
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hC₁)
    exact norm_eq_zero.mp hnorm0
  have hS_surj : Function.Surjective SlinMap := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs⟩ := R.isRealizationS.exists_rep x
    have hs_mem : s ∈ srcSections M.D g.D.k g.D.δ M.δm := R.isRealizationS.rep_mem x s hs
    have hcs : M.codimConstraint s = 0 := by
      rw [← hΨ_apply x s hs]
      exact hx
    obtain ⟨ξ, hξ⟩ := (M.codim_ker s hs_mem).mp hcs
    refine ⟨ξ, Subtype.ext ?_⟩
    exact (eq_of_nrm_sub_eq_zero R.isRealizationS hs (hsrcToXs_rel ξ) hξ).symm
  let S : ↥(FrozenSubspace w p) ≃L[ℝ] ↥W₀ :=
    continuousLinearEquivOfNormEquiv (LinearEquiv.ofBijective SlinMap ⟨hS_inj, hS_surj⟩)
      hC₁ hC₂ hS_norm
  -- 4. Construct the target equivalence `T : R.Xt ≃L[ℝ] (w.f p).H`.
  let tgtToXt : (w.f p).H → R.Xt := fun η =>
    (R.isRealizationT.surj (M.tgtMap η) (M.tgt_mem η)).choose
  have htgtToXt_rel : ∀ η, R.relT (tgtToXt η) (M.tgtMap η) := fun η =>
    (R.isRealizationT.surj (M.tgtMap η) (M.tgt_mem η)).choose_spec
  let TinvLinMap : (w.f p).H →ₗ[ℝ] R.Xt :=
    { toFun := tgtToXt
      map_add' := fun η₁ η₂ => by
        have h1 := htgtToXt_rel (η₁ + η₂)
        rw [map_add] at h1
        have h2 := R.isRealizationT.rel_add _ _ _ _ (htgtToXt_rel η₁) (htgtToXt_rel η₂)
        exact R.isRealizationT.unique _ _ _ h1 h2
      map_smul' := fun c η => by
        have h1 := htgtToXt_rel (c • η)
        rw [map_smul] at h1
        have h2 := R.isRealizationT.rel_smul c _ _ (htgtToXt_rel η)
        exact R.isRealizationT.unique _ _ _ h1 h2 }
  obtain ⟨C₃, C₄, hC₃, hC₄, htgt_norm⟩ := M.tgt_norm_equiv
  have hTinv_norm : ∀ η : (w.f p).H,
      C₃ * ‖η‖ ≤ ‖TinvLinMap η‖ ∧ ‖TinvLinMap η‖ ≤ C₄ * ‖η‖ := by
    intro η
    have hEq : ‖TinvLinMap η‖ = tgtNorm M.D g.D.k g.D.δ M.δm (M.tgtMap η) :=
      R.isRealizationT.norm_rep (tgtToXt η) (M.tgtMap η) (htgtToXt_rel η)
    rw [hEq]
    exact htgt_norm η
  have hTinv_inj : Function.Injective TinvLinMap := by
    rw [injective_iff_map_eq_zero]
    intro η hη
    have hle : C₃ * ‖η‖ ≤ 0 := by
      simpa [hη] using (hTinv_norm η).1
    have hnorm0 : ‖η‖ = 0 := by
      have hge : 0 ≤ C₃ * ‖η‖ := mul_nonneg (le_of_lt hC₃) (norm_nonneg η)
      have hmul0 : C₃ * ‖η‖ = 0 := le_antisymm hle hge
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hC₃)
    exact norm_eq_zero.mp hnorm0
  have hTinv_surj : Function.Surjective TinvLinMap := by
    intro y
    obtain ⟨t, ht⟩ := R.isRealizationT.exists_rep y
    have ht_mem : t ∈ tgtSections M.D g.D.k g.D.δ M.δm := R.isRealizationT.rep_mem y t ht
    obtain ⟨η, hη⟩ := M.tgt_surj t ht_mem
    exact ⟨η, (eq_of_nrm_sub_eq_zero R.isRealizationT ht (htgtToXt_rel η) hη).symm⟩
  let Tinv : (w.f p).H ≃L[ℝ] R.Xt :=
    continuousLinearEquivOfNormEquiv (LinearEquiv.ofBijective TinvLinMap ⟨hTinv_inj, hTinv_surj⟩)
      hC₃ hC₄ hTinv_norm
  let T : R.Xt ≃L[ℝ] (w.f p).H := Tinv.symm
  -- 5. Conjugate `(w.f p).D|_{FrozenSubspace}` with `R.op|_{W₀}` via `weakImage_null`.
  have hConj :
      (T : R.Xt →L[ℝ] (w.f p).H).comp
        ((R.op.comp W₀.subtypeL).comp (S : ↥(FrozenSubspace w p) →L[ℝ] ↥W₀)) =
      (w.f p).D.comp (FrozenSubspace w p).subtypeL := by
    apply ContinuousLinearMap.ext
    intro ξ
    change T (R.op (srcToXs ξ)) = (w.f p).D ξ.1
    apply Tinv.injective
    rw [show Tinv (T (R.op (srcToXs ξ))) = R.op (srcToXs ξ) from Tinv.apply_symm_apply _]
    obtain ⟨t, ht⟩ := R.isRealizationT.exists_rep (R.op (srcToXs ξ))
    have hweakR : IsWeakImage M.D g.D.δ M.δm (M.srcMap ξ) t :=
      R.realizes (srcToXs ξ) (M.srcMap ξ) t (hsrcToXs_rel ξ) ht
    have hweakM : IsWeakImage M.D g.D.δ M.δm (M.srcMap ξ) (M.tgtMap ((w.f p).D ξ.1)) :=
      M.weak_image ξ
    have hnull : tgtNorm M.D g.D.k g.D.δ M.δm (t - M.tgtMap ((w.f p).D ξ.1)) = 0 :=
      ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakImage_null
        (hD := M.admissible) hweakR hweakM
    exact eq_of_nrm_sub_eq_zero R.isRealizationT ht (htgtToXt_rel ((w.f p).D ξ.1)) hnull
  -- 6. Conclude `IsFredholmOperator`.
  have hFred :
      fredholmCondition
        ((T : R.Xt →L[ℝ] (w.f p).H).comp
          ((R.op.comp W₀.subtypeL).comp (S : ↥(FrozenSubspace w p) →L[ℝ] ↥W₀))) :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.fredholmCondition_comp_continuousLinearEquiv
      (R.op.comp W₀.subtypeL) hRes S T
  rw [hConj] at hFred
  exact (fredholmCondition_iff_isFredholmOperator _).mp hFred

theorem proved : WeightedModelTransfer := by
  intro I g w _ _
  exact Filter.Eventually.of_forall fun p ⟨M⟩ => transfer_at M

end Transfer

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Transfer.Basic
