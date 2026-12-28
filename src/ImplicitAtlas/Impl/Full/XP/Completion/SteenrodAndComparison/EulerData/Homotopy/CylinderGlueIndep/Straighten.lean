import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Chart

/-! A local diffeomorphism straightening the thickened equation (5.3.1) at an interior regular
point of the cylinder. -/

noncomputable section
open Bundle TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO glueO_old glueO_new resO_glueO nrmO_glueO glueO_res_nrm)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends
  (triv_famEq)

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
variable {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-! ### Straightening and product structures -/

attribute [local irreducible] cylEq cylChart

/-- A local diffeomorphism straightening an equation `G` whose restriction `F` to the old
parameters has surjective derivative, keeping the added parameters. -/
theorem straightening_abstract {Q A1 A2 A V : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup A1] [NormedSpace ℝ A1] [FiniteDimensional ℝ A1]
    [NormedAddCommGroup A2] [NormedSpace ℝ A2] [FiniteDimensional ℝ A2]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (F : Q × A1 → V) (G : Q × A → V) (glue : A1 × A2 →L[ℝ] A)
    (hFG : ∀ (q : Q) (a : A1), G (q, glue (a, 0)) = F (q, a))
    (D : Set (Q × A)) (hD : IsOpen D) (h0 : ((0 : Q), (0 : A)) ∈ D)
    (hG : ContDiffAt ℝ ∞ G (0, 0)) (hF : ContDiffAt ℝ ∞ F (0, 0))
    (hsurj : Function.Surjective (fderiv ℝ F (0, 0))) (hG0 : G (0, 0) = 0) :
    ∃ (m : ℕ) (R : Q × A1 →L[ℝ] VFC.Rn m)
      (T : PartialHomeomorph (Q × (A1 × A2)) (V × (VFC.Rn m × A2))),
      (∀ p ∈ T.source, (p.1, glue p.2) ∈ D) ∧
      (∀ p, T p = (G (p.1, glue p.2), (R (p.1, p.2.1), p.2.2))) ∧
      ((0 : Q), (0 : A1 × A2)) ∈ T.source ∧ T (0, 0) = 0 := by
  classical
  let gl : Q × (A1 × A2) →L[ℝ] Q × A := (ContinuousLinearMap.id ℝ Q).prodMap glue
  obtain ⟨DF, hDFe⟩ : ∃ D' : Q × (A1 × A2) →L[ℝ] V, D' = (fderiv ℝ G (0, 0)).comp gl :=
    ⟨_, rfl⟩
  have hgl0 : gl (0, 0) = (0, 0) := by
    show ((0 : Q), glue (0 : A1 × A2)) = (0, 0)
    rw [map_zero]
  have hGs : HasStrictFDerivAt G (fderiv ℝ G (0, 0)) (0, 0) :=
    hG.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hFs : HasStrictFDerivAt F (fderiv ℝ F (0, 0)) (0, 0) :=
    hF.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hGF : HasStrictFDerivAt (fun p : Q × (A1 × A2) => G (p.1, glue p.2)) DF (0, 0) := by
    have h3 := hGs
    rw [← hgl0] at h3
    have h4 := h3.comp (0, (0 : A1 × A2)) gl.hasStrictFDerivAt
    rw [hgl0] at h4
    rw [hDFe]
    exact h4
  let inl : Q × A1 →L[ℝ] Q × (A1 × A2) :=
    (ContinuousLinearMap.id ℝ Q).prodMap (ContinuousLinearMap.inl ℝ A1 A2)
  obtain ⟨DI, hDIe⟩ : ∃ D' : Q × A1 →L[ℝ] V, D' = fderiv ℝ F (0, 0) := ⟨_, rfl⟩
  have hDI : DI = DF.comp inl := by
    have h3 : HasStrictFDerivAt F (DF.comp inl) (0, 0) := by
      have h4 : inl (0, 0) = (0, 0) := Prod.ext rfl rfl
      have h5 := hGF
      rw [← h4] at h5
      have h6 := h5.comp (0, (0 : A1)) inl.hasStrictFDerivAt
      refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      exact hFG q.1 q.2
    rw [hDIe]
    exact hFs.hasFDerivAt.unique h3.hasFDerivAt
  have hsur : LinearMap.range DI = ⊤ := by
    rw [hDIe]
    exact LinearMap.range_eq_top.2 hsurj
  obtain ⟨pj, hpj⟩ := DI.ker_closedComplemented_of_finiteDimensional_range
  let m := Module.finrank ℝ (LinearMap.ker DI)
  let Lm : LinearMap.ker DI ≃L[ℝ] VFC.Rn m := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let Qm : Q × A1 →L[ℝ] VFC.Rn m := (Lm : LinearMap.ker DI →L[ℝ] VFC.Rn m).comp pj
  let pr : Q × (A1 × A2) →L[ℝ] Q × A1 :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let nr : Q × (A1 × A2) →L[ℝ] A2 :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let f : Q × (A1 × A2) → V × (VFC.Rn m × A2) := fun p =>
    (G (p.1, glue p.2), (Qm (p.1, p.2.1), p.2.2))
  let f' : Q × (A1 × A2) →L[ℝ] V × (VFC.Rn m × A2) := DF.prod ((Qm.comp pr).prod nr)
  have hf : HasStrictFDerivAt f f' (0, 0) := by
    have hQ : HasStrictFDerivAt (fun p : Q × (A1 × A2) => Qm (p.1, p.2.1)) (Qm.comp pr) (0, 0) :=
      (Qm.comp pr).hasStrictFDerivAt
    exact hGF.prod (hQ.prod nr.hasStrictFDerivAt)
  have hinj : Function.Injective (f' : Q × (A1 × A2) →ₗ[ℝ] V × (VFC.Rn m × A2)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h2 : DF v = 0 := congrArg Prod.fst hv
    have h3 : Qm (v.1, v.2.1) = 0 := congrArg (fun q => q.2.1) hv
    have h4 : v.2.2 = 0 := congrArg (fun q => q.2.2) hv
    have h5 : inl (v.1, v.2.1) = v := Prod.ext rfl (Prod.ext rfl h4.symm)
    have h6 : DI (v.1, v.2.1) = 0 := by
      rw [hDI]
      show DF (inl (v.1, v.2.1)) = 0
      rw [h5]
      exact h2
    have h7 : (v.1, v.2.1) ∈ LinearMap.ker DI := h6
    have h8 : pj (v.1, v.2.1) = ⟨(v.1, v.2.1), h7⟩ := hpj ⟨_, h7⟩
    have h9 : (⟨(v.1, v.2.1), h7⟩ : LinearMap.ker DI) = 0 := by
      apply Lm.injective
      rw [map_zero, ← h8]
      exact h3
    have h10 : (v.1, v.2.1) = 0 := congrArg Subtype.val h9
    have h11 : v.1 = 0 := congrArg Prod.fst h10
    have h12 : v.2.1 = 0 := congrArg Prod.snd h10
    exact Prod.ext h11 (Prod.ext h12 h4)
  have hdim : Module.finrank ℝ (Q × (A1 × A2)) = Module.finrank ℝ (V × (VFC.Rn m × A2)) := by
    have h2 := LinearMap.finrank_range_add_finrank_ker DI.toLinearMap
    have h3 : Module.finrank ℝ (LinearMap.range DI.toLinearMap) = Module.finrank ℝ V := by
      have hr : LinearMap.range DI.toLinearMap = ⊤ := hsur
      rw [hr, finrank_top]
    have h4 : Module.finrank ℝ (LinearMap.ker DI.toLinearMap) = m := rfl
    rw [h3, h4, Module.finrank_prod] at h2
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin] at h2 ⊢
    omega
  let fe : (Q × (A1 × A2)) ≃L[ℝ] V × (VFC.Rn m × A2) :=
    (LinearMap.linearEquivOfInjective (f' : Q × (A1 × A2) →ₗ[ℝ] V × (VFC.Rn m × A2)) hinj
      hdim).toContinuousLinearEquiv
  have hfe : (fe : Q × (A1 × A2) →L[ℝ] V × (VFC.Rn m × A2)) = f' :=
    ContinuousLinearMap.ext fun v => LinearMap.linearEquivOfInjective_apply hinj hdim v
  rw [← hfe] at hf
  have hS : IsOpen {p : Q × (A1 × A2) | (p.1, glue p.2) ∈ D} := hD.preimage gl.continuous
  let T₀ := hf.toPartialHomeomorph f
  have hT₀ : ⇑T₀ = f := hf.toPartialHomeomorph_coe
  have h0s : ((0 : Q), (0 : A1 × A2)) ∈ T₀.source := hf.mem_toPartialHomeomorph_source
  have h0d : ((0 : Q), glue (0 : A1 × A2)) ∈ D := by
    rw [map_zero]
    exact h0
  refine ⟨m, Qm, T₀.restrOpen _ hS, fun p hp => hp.2, fun p => ?_, ⟨h0s, h0d⟩, ?_⟩
  · show T₀ p = f p
    rw [hT₀]
  · show T₀ (0, 0) = 0
    rw [hT₀]
    have h2 : G ((0 : Q), glue (0 : A1 × A2)) = 0 := by
      rw [map_zero]
      exact hG0
    have h3 : Qm (0, (0 : A1 × A2).1) = 0 := map_zero Qm
    exact Prod.ext h2 (Prod.ext h3 rfl)

set_option maxHeartbeats 1600000 in
/-- A local diffeomorphism straightening the equation for `J`, keeping the added parameters. -/
theorem exists_straightening {I J : Finset ι} (h : I ⊆ J) (x : B × Set.Icc (0 : ℝ) 1)
    (h0 : 0 < (x.2 : ℝ)) (h1 : (x.2 : ℝ) < 1) (yI : ↥(famRegular S φ I))
    (yJ : ↥(famRegular S φ J)) (hI : yI.val.val = (x, 0)) (hJ : yJ.val.val = (x, 0)) :
    ∃ (m : ℕ) (Q : ((VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) →L[ℝ] VFC.Rn m)
      (T : PartialHomeomorph
        ((VFC.Rn n × VFC.Rn 1) × (Obs (famDim φ) I × Obs (famDim φ) (J \ I)))
        (VFC.Rn r × (VFC.Rn m × Obs (famDim φ) (J \ I)))),
      (∀ p ∈ T.source, (p.1, glueO I J p.2) ∈ cylDom (E := E) φ J x) ∧
      (∀ p, T p = (cylEq S φ J x (p.1, glueO I J p.2), (Q (p.1, p.2.1), p.2.2))) ∧
      ((0 : VFC.Rn n × VFC.Rn 1), (0 : Obs (famDim φ) I × Obs (famDim φ) (J \ I))) ∈
        T.source ∧ T (0, 0) = 0 := by
  classical
  have hxe : x.1 ∈ (trivializationAt (VFC.Rn r) E x.1).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.1
  have hxV : ∀ a ∈ J, x ∈ (φ a).V := by
    intro a ha
    have h2 := yJ.val.property.1 a ha
    rwa [hJ] at h2
  have hsx : S x = 0 := by
    have h2 := yI.val.property.2
    rw [hI] at h2
    have h3 : famEq S φ I x 0 = 0 := h2
    have h4 : famEq S φ I x 0 = S x := by
      unfold famEq
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero]
    rw [h4] at h3
    exact h3
  have hDm : ∀ (H : Finset ι), (∀ a ∈ H, x ∈ (φ a).V) →
      ((0 : VFC.Rn n × VFC.Rn 1), (0 : Obs (famDim φ) H)) ∈ cylDom (E := E) φ H x := by
    intro H hV
    refine ⟨zero_mem_cylChart_target x h0 h1, ?_, fun a ha => ?_⟩
    · show ((cylChart (n := n) x).symm 0).1 ∈ _
      rw [cylChart_symm_zero x h0 h1]
      exact hxe
    · show (cylChart (n := n) x).symm 0 ∈ _
      rw [cylChart_symm_zero x h0 h1]
      exact hV a ha
  have hcd : ∀ (H : Finset ι), (∀ a ∈ H, x ∈ (φ a).V) →
      ContDiffAt ℝ ∞ (cylEq S φ H x) (0, 0) := fun H hV =>
    (contDiffOn_cylEq S φ H x).contDiffAt ((isOpen_cylDom φ H x).mem_nhds (hDm H hV))
  have hG0 : cylEq S φ J x (0, 0) = 0 := by
    have h3 := (cylEq_eq_zero_iff S φ J x x 0 (mem_cylChart_source x h0 h1) hxe).2 (by
      show famEq S φ J x 0 = 0
      unfold famEq
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero, hsx])
    rwa [cylChart_self] at h3
  have hFG : ∀ (q : VFC.Rn n × VFC.Rn 1) (a : Obs (famDim φ) I),
      cylEq S φ J x (q, glueO I J (a, 0)) = cylEq S φ I x (q, a) := by
    intro q a
    unfold cylEq
    dsimp only
    rw [famEq_glueO S φ h]
  exact straightening_abstract (cylEq S φ I x) (cylEq S φ J x) (glueO I J) hFG
    (cylDom (E := E) φ J x) (isOpen_cylDom φ J x) (hDm J hxV) (hcd J hxV)
    (hcd I fun a ha => hxV a (h ha)) (surjective_fderiv_cylEq S φ I x h0 h1 yI hI) hG0

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep
end
