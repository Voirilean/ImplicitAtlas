import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Incidence
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Stability
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# Extending a Component Automorphism Flow to the Full Curve (`ExtendFlow`)

Converts a jointly `C^ω` complex 1-parameter automorphism flow on a single component
`compOpen A' K` fixing `specialOn A' K` with nonzero velocity at `z₀` into a real 1-parameter
family of curve automorphisms `Φ : ℝ → MarkedCurve.Iso a.domain a.domain` fixing all other
stabilizer marks and attaining any prescribed real tangent vector `v₀` at `z₀`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

private lemma fderiv_one_of_hasDerivAt {f : ℝ → ℂ} {d : ℂ} (h : HasDerivAt f d 0) :
    fderiv ℝ f 0 (1 : ℝ) = d := by
  rw [h.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]

private lemma hasDerivAt_comp_ofReal_mul {g : ℂ → ℂ} {a₀ c : ℂ}
    (hg : HasDerivAt g a₀ 0) :
    HasDerivAt (fun t : ℝ => g ((t : ℂ) * c)) (c * a₀) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
  have h1 : HasFDerivAt g
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a₀).restrictScalars ℝ)
      ((0 : ℝ) * c) := by
    simpa using hg.hasFDerivAt.restrictScalars ℝ
  exact h1.comp_hasDerivAt 0 hlin

/-- Convert a jointly `C^ω` 1-parameter complex flow on `compOpen A' K` fixing `specialOn A' K`
with nonzero velocity at `z₀` into a real 1-parameter family of `MarkedCurve.Iso a.domain a.domain`
with prescribed initial velocity `v₀` at `z₀`. -/
theorem extend_flow_to_curve {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} (stab : Stabilizer a)
    (j₀ : Fin stab.ℓ) (z₀ : a.domain.curve.N)
    {m : ℕ} {y' : Fin m → a.domain.curve.C}
    (hy' : legalMarks a.domain.curve.ν (Sum.elim a.domain.mark y' ∘ finSumFinEquiv.symm))
    (hother : ∀ j : Fin stab.ℓ, j ≠ j₀ → ∃ r : Fin m, y' r = stab.y j)
    (Ψ : ℂ → (compOpen (addMarks a.domain m y' hy') (ConnectedComponents.mk z₀))
      ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (compOpen (addMarks a.domain m y' hy') (ConnectedComponents.mk z₀)))
    (hΨ0 : ∀ x, Ψ 0 x = x)
    (hΨfix : ∀ (w : ℂ) (s : compOpen (addMarks a.domain m y' hy') (ConnectedComponents.mk z₀)),
      s.1 ∈ specialOn (addMarks a.domain m y' hy')
        (ConnectedComponents.mk z₀) → Ψ w s = s)
    (hΨsm : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun q : ℂ × compOpen (addMarks a.domain m y' hy') (ConnectedComponents.mk z₀) => Ψ q.1 q.2))
    (hΨdne : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun w : ℂ => Ψ w ⟨z₀, rfl⟩) 0 (1 : ℂ) ≠ 0)
    (v₀ : TangentSpace 𝓘(ℝ, ℂ) z₀) :
    ∃ Φ : ℝ → MarkedCurve.Iso a.domain a.domain,
      Φ 0 = MarkedCurve.Iso.refl a.domain ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × a.domain.curve.N => (Φ q.1).lift q.2) ∧
      (∀ t : ℝ, ∀ j : Fin stab.ℓ, j ≠ j₀ → (Φ t).hom (stab.y j) = stab.y j) ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z₀) 0 (1 : ℝ) = v₀ := by
  let A' := addMarks a.domain m y' hy'
  let K : ConnectedComponents A'.curve.N := ConnectedComponents.mk z₀
  let U : TopologicalSpace.Opens A'.curve.N := compOpen A' K
  let F : ℂ → A'.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A'.curve.N :=
    fun w => extendDiffeo U (isClopen_E A' K).1 (Ψ w)
  have hF0 : ∀ x, F 0 x = x := fun x => by
    by_cases hx : x ∈ U
    · change extendMap U (Ψ 0) x = x; rw [extendMap_of_mem U (Ψ 0) hx, hΨ0]
    · exact extendMap_of_not_mem U (Ψ 0) hx
  have hFfix : ∀ w x, x ∈ A'.curve.branchPoints ∨ A'.curve.ν x ∈ Set.range A'.mark → F w x = x := by
    intro w x hx
    by_cases hmem : x ∈ U
    · change extendMap U (Ψ w) x = x; rw [extendMap_of_mem U (Ψ w) hmem]
      exact congrArg Subtype.val (hΨfix w ⟨x, hmem⟩ ⟨hmem, hx⟩)
    · exact extendMap_of_not_mem U (Ψ w) hmem
  have hF_joint : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
      (fun q : ℂ × A'.curve.N => F q.1 q.2) := by
    intro ⟨w₀, x₀⟩
    by_cases hx : x₀ ∈ U
    · have hsub_sm : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ω
          (fun q : ℂ × U => (Ψ q.1 q.2 : A'.curve.N)) (w₀, ⟨x₀, hx⟩) :=
        (contMDiff_subtype_val.comp hΨsm) (w₀, ⟨x₀, hx⟩)
      rw [contMDiffAt_iff] at hsub_sm ⊢
      have hcont : ContinuousAt (fun q : ℂ × A'.curve.N => F q.1 q.2) (w₀, x₀) := by
        have hopen : Topology.IsOpenEmbedding (fun q : ℂ × U => (q.1, (q.2 : A'.curve.N))) :=
          Topology.IsOpenEmbedding.id.prodMap U.isOpen.isOpenEmbedding_subtypeVal
        have heq : (fun q : ℂ × A'.curve.N => F q.1 q.2) ∘
            (fun q : ℂ × U => (q.1, (q.2 : A'.curve.N))) =
            fun q : ℂ × U => (Ψ q.1 q.2 : A'.curve.N) := by
          funext ⟨w, y⟩; exact extendMap_of_mem U (Ψ w) y.2
        exact hopen.continuousAt_iff.mp (by rw [heq]; exact hsub_sm.1)
      refine ⟨hcont, ?_⟩
      have hpt : (extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, (⟨x₀, hx⟩ : U))) (w₀, ⟨x₀, hx⟩) =
          (extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, x₀)) (w₀, x₀) := rfl
      have hcd : ContDiffWithinAt ℂ ω
          (writtenInExtChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) (w₀, (⟨x₀, hx⟩ : U))
            (fun q : ℂ × U => (Ψ q.1 q.2 : A'.curve.N)))
          (Set.range (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)))
          ((extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, x₀)) (w₀, x₀)) := by
        rw [← hpt]; exact hsub_sm.2
      have hrange : Set.range (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) = Set.univ := by
        ext ⟨a, b⟩; simp [modelWithCornersSelf]
      rw [hrange, contDiffWithinAt_univ] at hcd ⊢
      refine hcd.congr_of_eventuallyEq ?_
      have hnhds : ((extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, (⟨x₀, hx⟩ : U))).target) ∈
          𝓝 ((extChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, x₀)) (w₀, x₀)) := by
        rw [← hpt]
        exact (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, (⟨x₀, hx⟩ : U))).mem_nhds
          (mem_extChartAt_target (I := 𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) (w₀, (⟨x₀, hx⟩ : U)))
      filter_upwards [hnhds] with ⟨w, z⟩ hmem
      rw [extChartAt_prod] at hmem
      have hz_mem : z ∈ (chartAt ℂ (⟨x₀, hx⟩ : U)).target := by
        simpa [extChartAt] using hmem.2
      have hsymm_src : (chartAt ℂ (⟨x₀, hx⟩ : U)).symm z ∈ (chartAt ℂ (⟨x₀, hx⟩ : U)).source :=
        (chartAt ℂ (⟨x₀, hx⟩ : U)).map_target hz_mem
      have hsymm_eq : ((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z : A'.curve.N) = (chartAt ℂ x₀).symm z := by
        have hsrc0 : (((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z : A'.curve.N)) ∈ (chartAt ℂ x₀).source := by
          change (chartAt ℂ (⟨x₀, hx⟩ : U)).symm z ∈
            ((chartAt ℂ x₀).subtypeRestr (⟨⟨x₀, hx⟩⟩ : Nonempty U)).source at hsymm_src
          rwa [PartialHomeomorph.subtypeRestr_source] at hsymm_src
        have happ : (chartAt ℂ x₀) (((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z : A'.curve.N)) = z := by
          exact (chartAt ℂ (⟨x₀, hx⟩ : U)).right_inv hz_mem
        calc ((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z : A'.curve.N)
            = (chartAt ℂ x₀).symm ((chartAt ℂ x₀) (((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z : A'.curve.N))) :=
              ((chartAt ℂ x₀).left_inv hsrc0).symm
          _ = (chartAt ℂ x₀).symm z := congrArg (chartAt ℂ x₀).symm happ
      have hF_eq : F w ((chartAt ℂ x₀).symm z) =
          (Ψ w ((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z) : A'.curve.N) := by
        rw [← hsymm_eq]
        exact extendMap_of_mem U (Ψ w) ((chartAt ℂ (⟨x₀, hx⟩ : U)).symm z).2
      have hF_eq0 : F w₀ x₀ = (Ψ w₀ ⟨x₀, hx⟩ : A'.curve.N) := extendMap_of_mem U (Ψ w₀) hx
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_symm,
        PartialEquiv.prod_coe, hF_eq0, extChartAt_coe, modelWithCornersSelf_coe, id_eq]
      have hw : (extChartAt 𝓘(ℂ, ℂ) w₀).symm w = w := rfl
      have hz1 : (extChartAt 𝓘(ℂ, ℂ) x₀).symm z = (chartAt ℂ x₀).symm z := rfl
      have hz2 : (extChartAt 𝓘(ℂ, ℂ) (⟨x₀, hx⟩ : U)).symm z = (chartAt ℂ (⟨x₀, hx⟩ : U)).symm z := rfl
      rw [hw, hz1, hz2, hF_eq]
    · have hV : (Set.univ ×ˢ (U : Set A'.curve.N)ᶜ) ∈ 𝓝 (w₀, x₀) :=
        prod_mem_nhds univ_mem ((isClopen_E A' K).1.isOpen_compl.mem_nhds hx)
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [hV] with ⟨w, x⟩ ⟨_, hxm⟩
      exact extendMap_of_not_mem U (Ψ w) hxm
  let g_ℂ : ℂ → ℂ := fun w => chartAt ℂ z₀ (F w z₀)
  have hg_ℂ_eq : g_ℂ = fun w => chartAt ℂ (⟨z₀, rfl⟩ : U) (Ψ w ⟨z₀, rfl⟩) := by
    funext w; change chartAt ℂ z₀ (extendMap U (Ψ w) z₀) = _
    rw [extendMap_of_mem U (Ψ w) (rfl : z₀ ∈ U)]; rfl
  let a₀ : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w ⟨z₀, rfl⟩) 0 (1 : ℂ)
  have ha₀ : a₀ ≠ 0 := hΨdne
  have hg_hasDeriv : HasDerivAt g_ℂ a₀ 0 := by
    have hmd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w ⟨z₀, rfl⟩) 0 :=
      (hΨsm.comp (contMDiff_id.prod_mk contMDiff_const) 0).mdifferentiableAt (by simp)
    have hda : DifferentiableAt ℂ g_ℂ 0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z₀) (F 0 z₀) := by
        rw [hF0]
        exact (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := z₀)).contMDiffAt
          ((chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀))
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => F w z₀) 0 :=
        hF_joint.comp (contMDiff_id.prod_mk contMDiff_const) 0
      exact (contMDiffAt_iff_contDiffAt.mp (h1.comp 0 h2)).differentiableAt (by simp)
    have hval : deriv g_ℂ 0 = a₀ := by
      rw [hg_ℂ_eq, show a₀ = mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w : ℂ => Ψ w ⟨z₀, rfl⟩) 0 (1 : ℂ) from rfl,
        mfderiv, if_pos hmd]
      simp only [writtenInExtChartAt, extChartAt_self_eq, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_id, Function.id_comp, id_eq,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_coe, hΨ0]
      change deriv (fun w => chartAt ℂ (⟨z₀, rfl⟩ : U) (Ψ w ⟨z₀, rfl⟩)) 0 =
        fderiv ℂ (fun w => chartAt ℂ (⟨z₀, rfl⟩ : U) (Ψ w ⟨z₀, rfl⟩)) 0 1
      exact fderiv_deriv.symm
    exact hval ▸ hda.hasDerivAt
  let v₀C : ℂ := v₀
  let c : ℂ := v₀C / a₀
  let isoA' : ℝ → MarkedCurve.Iso A' A' := fun t =>
    isoOfFix A' (F ((t : ℂ) * c)) (hFfix ((t : ℂ) * c))
  let Φ : ℝ → MarkedCurve.Iso a.domain a.domain := fun t =>
    { lift := (isoA' t).lift
      hom := (isoA' t).hom
      hom_ν := (isoA' t).hom_ν
      hom_mark := fun l => by
        have hm := (isoA' t).hom_mark (Fin.castAdd m l)
        have h1 : A'.mark (Fin.castAdd m l) = a.domain.mark l := by
          rw [← finSumFinEquiv_apply_left]; simp [A', addMarks]
        rwa [h1] at hm }
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · apply MarkedCurve.Iso.ext; intro x
    change F ((0 : ℝ) * c) x = x; simp [hF0]
  · intro ⟨t₀, x₀⟩
    have hF_at := hF_joint ((t₀ : ℂ) * c, x₀)
    rw [contMDiffAt_iff] at hF_at ⊢
    have hmap_cont : Continuous (fun q : ℝ × a.domain.curve.N => (((q.1 : ℂ) * c), q.2)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).prod_mk continuous_snd
    refine ⟨ContinuousAt.comp (g := fun q : ℂ × A'.curve.N => F q.1 q.2)
      (f := fun q : ℝ × a.domain.curve.N => (((q.1 : ℂ) * c), q.2)) hF_at.1 hmap_cont.continuousAt, ?_⟩
    have hrange_R : Set.range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) = Set.univ := by
      ext ⟨a, b⟩; simp [modelWithCornersSelf]
    have hrange_C : Set.range (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) = Set.univ := by
      ext ⟨a, b⟩; simp [modelWithCornersSelf]
    rw [hrange_R, contDiffWithinAt_univ]
    have hcd_C : ContDiffAt ℂ ω
        (writtenInExtChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ((t₀ : ℂ) * c, x₀)
          (fun q : ℂ × A'.curve.N => F q.1 q.2))
        ((t₀ : ℂ) * c, chartAt ℂ x₀ x₀) := by
      have h2 := hF_at.2; rw [hrange_C, contDiffWithinAt_univ] at h2; exact h2
    have hcd_R : ContDiffAt ℝ ∞
        (writtenInExtChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ((t₀ : ℂ) * c, x₀)
          (fun q : ℂ × A'.curve.N => F q.1 q.2))
        ((t₀ : ℂ) * c, chartAt ℂ x₀ x₀) :=
      (hcd_C.of_le le_top).restrict_scalars ℝ
    have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ((p.1 : ℂ) * c, p.2)) :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).prod contDiff_snd
    have hcomp := hcd_R.comp (t₀, chartAt ℂ x₀ x₀) hlin.contDiffAt
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ⟨t, z⟩ => rfl)
  · intro t j hj
    obtain ⟨r, hr⟩ := hother j hj
    have hm := (isoA' t).hom_mark (Fin.natAdd n r)
    have h1 : A'.mark (Fin.natAdd n r) = stab.y j := by
      rw [← finSumFinEquiv_apply_right]; simp [A', addMarks, hr]
    rwa [h1] at hm
  · have hcurve_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => (Φ t).lift z₀) 0 := by
      have hF_at := hF_joint ((0 : ℂ) * c, z₀)
      rw [contMDiffAt_iff] at hF_at ⊢
      have hmap_c : Continuous (fun t : ℝ => (((t : ℂ) * c), z₀)) :=
        (Complex.continuous_ofReal.mul continuous_const).prod_mk continuous_const
      refine ⟨ContinuousAt.comp (g := fun q : ℂ × A'.curve.N => F q.1 q.2)
        (f := fun t : ℝ => (((t : ℂ) * c), z₀)) hF_at.1 hmap_c.continuousAt, ?_⟩
      rw [show Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ) = Set.univ by ext x; simp [modelWithCornersSelf],
        contDiffWithinAt_univ]
      have hcd_C : ContDiffAt ℂ ω
          (writtenInExtChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ((0 : ℂ) * c, z₀)
            (fun q : ℂ × A'.curve.N => F q.1 q.2))
          ((0 : ℂ) * c, chartAt ℂ z₀ z₀) := by
        have h2 := hF_at.2
        rw [show Set.range (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) = Set.univ by
          ext ⟨a, b⟩; simp [modelWithCornersSelf], contDiffWithinAt_univ] at h2
        exact h2
      have hcd_R : ContDiffAt ℝ ∞
          (writtenInExtChartAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ) ((0 : ℂ) * c, z₀)
            (fun q : ℂ × A'.curve.N => F q.1 q.2))
          ((0 : ℂ) * c, chartAt ℂ z₀ z₀) :=
        (hcd_C.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).restrict_scalars ℝ
      have hlin : ContDiff ℝ ∞ (fun t : ℝ => ((t : ℂ) * c, chartAt ℂ z₀ z₀)) :=
        (Complex.ofRealCLM.contDiff.mul contDiff_const).prod contDiff_const
      exact (hcd_R.comp 0 hlin.contDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        have hΦ0 : (Φ 0).lift z₀ = F ((0 : ℂ) * c) z₀ := by
          change F ((0 : ℝ) * c) z₀ = F ((0 : ℂ) * c) z₀; simp
        have hmem_src : z₀ ∈ (chartAt ℂ z₀).source := mem_chart_source ℂ z₀
        simp only [Function.comp_apply, writtenInExtChartAt, extChartAt_self_eq,
          PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe,
          extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
          extChartAt_coe, extChartAt_coe_symm, chartAt_self_eq, PartialHomeomorph.refl_symm,
          PartialHomeomorph.refl_apply, modelWithCornersSelf_coe_symm,
          (chartAt ℂ z₀).left_inv hmem_src, hΦ0]
        rfl)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z₀) 0 :=
      hcurve_sm.mdifferentiableAt (by simp)
    rw [mfderiv, if_pos hmd]
    have hΦ0_z0 : (Φ 0).lift z₀ = z₀ := by change F ((0 : ℝ) * c) z₀ = z₀; simp [hF0]
    have hfun_eq : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 0 (fun t : ℝ => (Φ t).lift z₀) =
        fun t : ℝ => g_ℂ ((t : ℂ) * c) := by
      funext t
      simp only [writtenInExtChartAt, extChartAt_self_eq, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_apply, id_eq, modelWithCornersSelf_coe,
        extChartAt_coe, hΦ0_z0]
      rfl
    rw [hfun_eq, show Set.range (𝓘(ℝ, ℝ) : ℝ → ℝ) = Set.univ by
      ext x; simp [modelWithCornersSelf], fderivWithin_univ]
    have hcomp_fd : HasDerivAt (fun t : ℝ => g_ℂ ((t : ℂ) * c)) (c * a₀) 0 :=
      hasDerivAt_comp_ofReal_mul hg_hasDeriv
    have hfd_eq : fderiv ℝ (fun t : ℝ => g_ℂ ((t : ℂ) * c)) 0 (1 : ℝ) = c * a₀ :=
      fderiv_one_of_hasDerivAt hcomp_fd
    exact hfd_eq.trans (div_mul_cancel₀ v₀C ha₀)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
