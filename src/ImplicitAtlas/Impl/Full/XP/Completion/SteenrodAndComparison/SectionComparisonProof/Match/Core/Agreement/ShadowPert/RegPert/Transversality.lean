import VirtualFundamentalClass.Impl.Perturbation.CylChartChange
import VirtualFundamentalClass.Impl.Transversality.ParametricSard

open Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert

private theorem surj_of_affine_slice {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : X × Y → Z) (x : X) (a : Y)
    (hf : DifferentiableAt ℝ f (x, a)) (L : Y →L[ℝ] Z) (v : Z)
    (he : ∀ y, f (x, y) = v + L y) (hL : Function.Surjective L) :
    Function.Surjective (fderiv ℝ f (x, a)) := by
  have hι : HasFDerivAt (fun y : Y => (x, y))
      ((0 : Y →L[ℝ] X).prod (ContinuousLinearMap.id ℝ Y)) a :=
    (hasFDerivAt_const x a).prod (hasFDerivAt_id _)
  have h := hf.hasFDerivAt.comp a hι
  have h' : HasFDerivAt (f ∘ fun y => (x, y)) L a := by
    rw [show (f ∘ fun y => (x, y)) = (fun y => v + L y) from funext he]
    exact L.hasFDerivAt.const_add v
  intro z
  obtain ⟨y, hy⟩ := hL z
  refine ⟨(0, y), ?_⟩
  rw [← hy, ← h.unique h']
  rfl

set_option maxHeartbeats 2200000 in
theorem cylinder_local_equation_gen
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (Q : ℝ → VFC.Sec n r E) (β : ℝ × B → ℝ)
    (hβ : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) 𝓘(ℝ, ℝ) ∞ β)
    (N : ℕ) (G : VFC.Rn N →ₗ[ℝ] VFC.Sec n r E)
    (hG : ∀ x : B, (∃ t : ℝ, 0 < β (t, x)) → Function.Surjective (fun a : VFC.Rn N => G a x))
    (F : VFC.Rn N → ℝ → VFC.Sec n r E)
    (hF : (∀ (a : VFC.Rn N) (t : ℝ) (x : B), F a t x = Q t x + β (t, x) • G a x) ∧
      ContMDiff ((𝓘(ℝ, VFC.Rn N)).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)))
        ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun z : VFC.Rn N × (ℝ × B) => TotalSpace.mk' (VFC.Rn r) z.2.2 (F z.1 z.2.1 z.2.2)))
    (b : B) :
    ∃ W : Set B, IsOpen W ∧ b ∈ W ∧
      ∃ (U : Set ((ℝ × VFC.Rn n) × VFC.Rn N)) (Φ : (ℝ × VFC.Rn n) × VFC.Rn N → VFC.Rn r),
        IsOpen U ∧ ContDiffOn ℝ ∞ Φ U ∧
        (∀ z ∈ U, Φ z = 0 → Function.Surjective (fderiv ℝ Φ z)) ∧
        ∀ (a : VFC.Rn N) (t : ℝ) (x : B), x ∈ W → x ∈ VFC.zeros (s + F a t) → 0 < β (t, x) →
          ¬ Function.Surjective (VFC.familyD s (F a) t x) →
          (((t, chartAt (VFC.Rn n) b x), a) ∈ U ∧ Φ ((t, chartAt (VFC.Rn n) b x), a) = 0 ∧
            ¬ Function.Surjective
              (fderiv ℝ (fun w : ℝ × VFC.Rn n => Φ (w, a)) (t, chartAt (VFC.Rn n) b x))) := by
  let c := chartAt (VFC.Rn n) b
  let e := trivializationAt (VFC.Rn r) E b
  let g := fun z : (ℝ × VFC.Rn n) × VFC.Rn N => (z.1.1, c.symm z.1.2)
  let U := {z : (ℝ × VFC.Rn n) × VFC.Rn N |
    z.1.2 ∈ c.target ∧ (g z).2 ∈ e.baseSet ∧ 0 < β (g z)}
  let Φ := fun z : (ℝ × VFC.Rn n) × VFC.Rn N => VFC.fibB s (F z.2) b z.1
  let A := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)
  let I := (𝓘(ℝ, VFC.Rn N)).prod A
  let J := (𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)
  let D := 𝓘(ℝ, (ℝ × VFC.Rn n) × VFC.Rn N)
  have hg (z : (ℝ × VFC.Rn n) × VFC.Rn N) (hz : z.1.2 ∈ c.target) :
      ContMDiffAt D A ∞ g z := by
    have hc : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ c.symm z.1.2 :=
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hz)
    have ht : ContDiffAt ℝ ∞ (fun y : (ℝ × VFC.Rn n) × VFC.Rn N => y.1.1) z :=
      contDiffAt_fst.fst
    have hu : ContDiffAt ℝ ∞ (fun y : (ℝ × VFC.Rn n) × VFC.Rn N => y.1.2) z :=
      contDiffAt_fst.snd
    exact ht.contMDiffAt.prod_mk (hc.comp z hu.contMDiffAt)
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz, he, hp⟩
    have hg' := (hg z hz).continuousAt
    filter_upwards [(continuous_snd.comp continuous_fst).continuousAt.eventually
      (c.open_target.eventually_mem hz), hg'.snd.eventually (e.open_baseSet.eventually_mem he),
      (hβ.continuous.continuousAt.comp hg').eventually (isOpen_lt continuous_const continuous_id |>.eventually_mem hp)]
      with w hw hw' hw''
    exact ⟨hw, hw', hw''⟩
  have hΦ (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ Φ z := by
    let σ := fun y : (ℝ × VFC.Rn n) × VFC.Rn N =>
      TotalSpace.mk' (VFC.Rn r) (g y).2 (s (g y).2)
    let τ := fun y : (ℝ × VFC.Rn n) × VFC.Rn N =>
      TotalSpace.mk' (VFC.Rn r) (g y).2 (F y.2 (g y).1 (g y).2)
    have hσ : ContMDiffAt D J ∞ σ z :=
      (s.contMDiff_toFun _).comp z (hg z hz.1).snd
    have hπ : ContMDiffAt D I ∞ (fun y : (ℝ × VFC.Rn n) × VFC.Rn N => (y.2, g y)) z :=
      contDiffAt_snd.contMDiffAt.prod_mk (hg z hz.1)
    have hτ : ContMDiffAt D J ∞ τ z := (hF.2 _).comp z hπ
    have hs := ((e.contMDiffAt_iff (f := σ) (e.mem_source.mpr hz.2.1)).1 hσ).2
    have ht := ((e.contMDiffAt_iff (f := τ) (e.mem_source.mpr hz.2.1)).1 hτ).2
    apply (hs.contDiffAt.add ht.contDiffAt).congr_of_eventuallyEq
    filter_upwards [hU.eventually_mem hz] with w hw
    exact (e.linear ℝ hw.2.1).map_add (s (g w).2) (F w.2 (g w).1 (g w).2)
  refine ⟨c.source ∩ e.baseSet, c.open_source.inter e.open_baseSet,
    ⟨mem_chart_source _ _, FiberBundle.mem_baseSet_trivializationAt _ _ _⟩, U, Φ,
    hU, fun z hz => (hΦ z hz).contDiffWithinAt, ?_, ?_⟩
  · rintro ⟨⟨t, u⟩, a⟩ hz _
    let x := c.symm u
    have he : x ∈ e.baseSet := hz.2.1
    have hp : 0 < β (t, x) := hz.2.2
    let ev : VFC.Sec n r E →ₗ[ℝ] E x :=
      { toFun := fun f => f x, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    let T := e.linearEquivAt ℝ x he
    let L := (β (t, x)) • (T.toLinearMap.comp (ev.comp G)).toContinuousLinearMap
    apply surj_of_affine_slice Φ (t, u) a ((hΦ _ hz).differentiableAt (by simp))
      L (T (s x + Q t x))
    · intro y
      change T (s x + F y t x) = _ + β (t, x) • T (G y x)
      rw [hF.1, ← add_assoc, map_add, map_smul]
    · intro z
      obtain ⟨y, hy⟩ := hG x ⟨t, hp⟩ (T.symm ((β (t, x))⁻¹ • z))
      refine ⟨y, ?_⟩
      change β (t, x) • T (G y x) = z
      change G y x = _ at hy
      rw [hy, T.apply_symm_apply, smul_inv_smul₀ hp.ne']
  · intro a t x hx hz hp hbad
    have hc : x ∈ c.source := hx.1
    have he : x ∈ e.baseSet := hx.2
    refine ⟨⟨c.map_source hc, ?_, ?_⟩, ?_, ?_⟩
    · change c.symm (c x) ∈ e.baseSet
      rwa [c.left_inv hc]
    · change 0 < β (t, c.symm (c x))
      rwa [c.left_inv hc]
    · change (e (TotalSpace.mk' (VFC.Rn r) (c.symm (c x)) ((s + F a t) (c.symm (c x))))).2 = 0
      rw [c.left_inv hc, show (s + F a t) x = 0 from hz]
      exact (e.linear ℝ he).map_zero
    · have h : ContMDiff A I ∞ (fun z : ℝ × B => (a, z)) :=
        (contMDiff_prod_iff _).2 ⟨contMDiff_const, contMDiff_id⟩
      exact fun hsurj => hbad
        (VFC.familyD_surjective_of_chart s (F a) (hF.2.comp h) b x t hc he hz hsurj)

theorem cylinder_regular_parameter_gen
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (Q : ℝ → VFC.Sec n r E)
    (L : Set (ℝ × B)) (β : ℝ × B → ℝ)
    (hL : IsCompact L)
    (hβsm : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) 𝓘(ℝ, ℝ) ∞ β)
    (hβzero : ∀ z ∉ L, β z = 0)
    (N : ℕ) (G : VFC.Rn N →ₗ[ℝ] VFC.Sec n r E)
    (hG : ∀ x ∈ Prod.snd '' L, Function.Surjective (fun a : VFC.Rn N => G a x))
    (F : VFC.Rn N → ℝ → VFC.Sec n r E)
    (hF : (∀ (a : VFC.Rn N) (t : ℝ) (x : B), F a t x = Q t x + β (t, x) • G a x) ∧
      ContMDiff ((𝓘(ℝ, VFC.Rn N)).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)))
        ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun z : VFC.Rn N × (ℝ × B) => TotalSpace.mk' (VFC.Rn r) z.2.2 (F z.1 z.2.1 z.2.2))) :
    ∃ a : VFC.Rn N, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ VFC.zeros (s + F a t),
      0 < β (t, x) → Function.Surjective (VFC.familyD s (F a) t x) := by
  have hG' : ∀ x : B, (∃ t : ℝ, 0 < β (t, x)) → Function.Surjective (fun a : VFC.Rn N => G a x) := by
    rintro x ⟨t, ht⟩
    have hmem : (t, x) ∈ L := by
      by_contra hn
      linarith [hβzero (t, x) hn]
    exact hG x ⟨(t, x), hmem, rfl⟩
  choose Wn hWo hbW Un Φn hUo hΦ hsurj hbad using
    fun b : B => cylinder_local_equation_gen s Q β hβsm N G hG' F hF b
  let Z : B → Set (VFC.Rn N) := fun b => {a : VFC.Rn N | ∃ w : ℝ × VFC.Rn n, (w, a) ∈ Un b ∧
    Φn b (w, a) = 0 ∧
    ¬ Function.Surjective (fderiv ℝ (fun u : ℝ × VFC.Rn n => Φn b (u, a)) w)}
  have hZ : ∀ b, MeasureTheory.volume (Z b) = 0 := fun b =>
    VFC.volume_bad_section_parameters_eq_zero (X := ℝ × VFC.Rn n)
      (Un b) (Φn b) (hUo b) (hΦ b) (hsurj b)
  have hM : IsCompact (Prod.snd '' L) := hL.image continuous_snd
  obtain ⟨T, hT⟩ := hM.elim_finite_subcover Wn hWo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hbW x⟩)
  have hnull : MeasureTheory.volume (⋃ b ∈ (T : Set B), Z b) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff T.countable_toSet).2 fun b _ => hZ b
  have hne : ∃ a : VFC.Rn N, a ∉ ⋃ b ∈ (T : Set B), Z b := by
    by_contra hcon
    have hcon' : ∀ a : VFC.Rn N, a ∈ ⋃ b ∈ (T : Set B), Z b := fun a => by
      by_contra h
      exact hcon ⟨a, h⟩
    have huniv : (⋃ b ∈ (T : Set B), Z b) = Set.univ := Set.eq_univ_of_forall hcon'
    rw [huniv] at hnull
    exact (IsOpen.measure_pos MeasureTheory.volume isOpen_univ Set.univ_nonempty).ne' hnull
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ?_⟩
  intro t _ x hx hβx
  by_contra hns
  have htxL : (t, x) ∈ L := by
    by_contra hn
    linarith [hβzero (t, x) hn]
  have hxW : x ∈ ⋃ b ∈ T, Wn b := hT ⟨(t, x), htxL, rfl⟩
  obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.1 hxW
  obtain ⟨hU1, hΦ0, hns'⟩ := hbad i a t x hxi hx hβx hns
  exact ha (Set.mem_iUnion₂.2 ⟨i, hiT, ⟨_, hU1, hΦ0, hns'⟩⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert
end
