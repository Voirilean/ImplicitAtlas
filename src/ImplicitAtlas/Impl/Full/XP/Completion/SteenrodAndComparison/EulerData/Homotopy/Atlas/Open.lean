/-
Pardon, *The implicit atlas theorem*, Definition 3.1.1 (vi) / 5.3.1: the regular locus of the
cylinder thickening is open.  Here the base `B × [0,1]` has boundary; at boundary points only
surjectivity on tangential directions is assumed.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.SA.SectionAtlas

open Set Function Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Open

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- Surjective continuous linear maps onto a finite dimensional space form an open set. -/
theorem isOpen_setOf_surjective {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    IsOpen {f : V →L[ℝ] W | Function.Surjective f} := by
  have := FiniteDimensional.complete ℝ W
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨g₀, hg₀⟩ := (f : V →ₗ[ℝ] W).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hf)
  let g : W →L[ℝ] V := LinearMap.toContinuousLinearMap g₀
  have hg : f.comp g = 1 := by
    ext w
    exact LinearMap.congr_fun hg₀ w
  have hc : Continuous fun f' : V →L[ℝ] W => f'.comp g := continuous_id.clm_comp continuous_const
  have hU : IsOpen {f' : V →L[ℝ] W | IsUnit (f'.comp g)} := Units.isOpen.preimage hc
  have hfU : f ∈ {f' : V →L[ℝ] W | IsUnit (f'.comp g)} := by
    change IsUnit (f.comp g)
    rw [hg]
    exact isUnit_one
  refine Filter.mem_of_superset (hU.mem_nhds hfU) fun f' hf' w => ?_
  obtain ⟨u, hu⟩ := hf'
  refine ⟨g ((↑u⁻¹ : W →L[ℝ] W) w), ?_⟩
  change (f'.comp g) ((↑u⁻¹ : W →L[ℝ] W) w) = w
  rw [← hu]
  change ((↑u : W →L[ℝ] W) * (↑u⁻¹ : W →L[ℝ] W)) w = w
  rw [Units.mul_inv]
  rfl

/-! ### The two charts of `[0,1]` -/

theorem icc_symm_val (t : Icc (0 : ℝ) 1) (u : EuclideanSpace ℝ (Fin 1)) (hu : 0 ≤ u 0) :
    (((extChartAt (𝓡∂ 1) t).symm u : Icc (0 : ℝ) 1) : ℝ) =
      if (t : ℝ) < 1 then min (u 0) 1 else max (1 - u 0) 0 := by
  have hsymm : ((𝓡∂ 1).symm u).val 0 = u 0 := by
    change (Function.update u 0 (max (u 0) 0)) 0 = u 0
    rw [Function.update_self, max_eq_left hu]
  split_ifs with ht
  · have hchart : chartAt (EuclideanHalfSpace 1) t = IccLeftChart 0 1 := if_pos ht
    rw [extChartAt_coe_symm, Function.comp_apply, hchart]
    change min (((𝓡∂ 1).symm u).val 0 + 0) 1 = min (u 0) 1
    rw [hsymm, add_zero]
  · have hchart : chartAt (EuclideanHalfSpace 1) t = IccRightChart 0 1 := if_neg ht
    rw [extChartAt_coe_symm, Function.comp_apply, hchart]
    change max (1 - ((𝓡∂ 1).symm u).val 0) 0 = max (1 - u 0) 0
    rw [hsymm]

theorem icc_coord (t s : Icc (0 : ℝ) 1) :
    (extChartAt (𝓡∂ 1) t s) 0 = if (t : ℝ) < 1 then (s : ℝ) else 1 - (s : ℝ) := by
  split_ifs with ht
  · have hchart : chartAt (EuclideanHalfSpace 1) t = IccLeftChart 0 1 := if_pos ht
    rw [extChartAt_coe, Function.comp_apply, hchart]
    change (s : ℝ) - 0 = (s : ℝ)
    ring
  · have hchart : chartAt (EuclideanHalfSpace 1) t = IccRightChart 0 1 := if_neg ht
    rw [extChartAt_coe, Function.comp_apply, hchart]
    rfl

theorem fin_one_ext {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  apply PiLp.ext
  intro i
  rw [Subsingleton.elim i 0]
  exact h

/-! ### Changing the time chart and the chart of the base -/

theorem time_transition (t0 t : Icc (0 : ℝ) 1) (h01 : (t0 : ℝ) < 1 → (t : ℝ) < 1) :
    ∃ (σ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (σs : ℝ)
      (σ' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt σ σ' (extChartAt (𝓡∂ 1) t t) ∧
      σ (extChartAt (𝓡∂ 1) t t) = extChartAt (𝓡∂ 1) t0 t ∧
      (∀ᶠ u in 𝓝 (extChartAt (𝓡∂ 1) t t), 0 ≤ u 0 → 0 ≤ σ u 0 ∧
        (extChartAt (𝓡∂ 1) t0).symm (σ u) = (extChartAt (𝓡∂ 1) t).symm u) ∧
      (∀ v, σ' (σs • v) = v) := by
  have hsame : ((t : ℝ) < 1 ↔ (t0 : ℝ) < 1) ∨ (¬ (t0 : ℝ) < 1 ∧ (t : ℝ) < 1) := by
    by_cases h0 : (t0 : ℝ) < 1
    · exact Or.inl (iff_of_true (h01 h0) h0)
    · by_cases h1 : (t : ℝ) < 1
      · exact Or.inr ⟨h0, h1⟩
      · exact Or.inl (iff_of_false h1 h0)
  rcases hsame with h | ⟨h0, h1⟩
  · refine ⟨id, 1, ContinuousLinearMap.id ℝ _, hasFDerivAt_id _, ?_, ?_,
      fun v => by rw [one_smul]; rfl⟩
    · apply fin_one_ext
      change (extChartAt (𝓡∂ 1) t t) 0 = (extChartAt (𝓡∂ 1) t0 t) 0
      rw [icc_coord, icc_coord]
      exact if_congr h rfl rfl
    · refine Filter.Eventually.of_forall fun u hu => ⟨hu, ?_⟩
      apply Subtype.ext
      change (((extChartAt (𝓡∂ 1) t0).symm u : Icc (0 : ℝ) 1) : ℝ) =
        (((extChartAt (𝓡∂ 1) t).symm u : Icc (0 : ℝ) 1) : ℝ)
      rw [icc_symm_val t0 u hu, icc_symm_val t u hu]
      exact if_congr h.symm rfl rfl
  · obtain ⟨c, hc0⟩ : ∃ c : EuclideanSpace ℝ (Fin 1), c 0 = 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hsub0 : ∀ u : EuclideanSpace ℝ (Fin 1), (c - u) 0 = 1 - u 0 := by
      intro u
      change c 0 - u 0 = 1 - u 0
      rw [hc0]
    refine ⟨fun u => c - u, -1, -ContinuousLinearMap.id ℝ _, (hasFDerivAt_id _).const_sub c,
      ?_, ?_, fun v => ?_⟩
    · apply fin_one_ext
      change (c - extChartAt (𝓡∂ 1) t t) 0 = (extChartAt (𝓡∂ 1) t0 t) 0
      rw [hsub0, icc_coord, icc_coord, if_pos h1, if_neg h0]
    · have hlt : ∀ᶠ u in 𝓝 (extChartAt (𝓡∂ 1) t t), u 0 < 1 := by
        have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 1) => u 0 := continuous_apply 0
        refine hcont.continuousAt.eventually_lt continuousAt_const ?_
        rw [icc_coord, if_pos h1]
        exact h1
      filter_upwards [hlt] with u hu1 hu
      have hn : 0 ≤ (c - u) 0 := by
        rw [hsub0]
        linarith
      refine ⟨hn, ?_⟩
      apply Subtype.ext
      change (((extChartAt (𝓡∂ 1) t0).symm (c - u) : Icc (0 : ℝ) 1) : ℝ) =
        (((extChartAt (𝓡∂ 1) t).symm u : Icc (0 : ℝ) 1) : ℝ)
      rw [icc_symm_val t0 _ hn, icc_symm_val t u hu, if_neg h0, if_pos h1, hsub0,
        sub_sub_cancel, max_eq_left hu, min_eq_left hu1.le]
    · change -((-1 : ℝ) • v) = v
      rw [neg_smul, one_smul, neg_neg]

section Base

variable {B : Type} [TopologicalSpace B] {n : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

theorem contDiffAt_transition (c d : B) (y : VFC.Rn n) (hy : y ∈ (chartAt (VFC.Rn n) c).target)
    (hyd : (chartAt (VFC.Rn n) c).symm y ∈ (chartAt (VFC.Rn n) d).source) :
    ContDiffAt ℝ ∞ (fun y => chartAt (VFC.Rn n) d ((chartAt (VFC.Rn n) c).symm y)) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (chartAt (VFC.Rn n) c).symm y :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt (VFC.Rn n) c).open_target.mem_nhds hy)
  have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (chartAt (VFC.Rn n) d)
      ((chartAt (VFC.Rn n) c).symm y) :=
    contMDiffOn_chart.contMDiffAt ((chartAt (VFC.Rn n) d).open_source.mem_nhds hyd)
  exact (h2.comp y h1).contDiffAt

theorem base_transition (b0 b : B) (hbs : b ∈ (chartAt (VFC.Rn n) b0).source) :
    ∃ β' : VFC.Rn n →L[ℝ] VFC.Rn n,
      HasFDerivAt (fun y => chartAt (VFC.Rn n) b0 ((chartAt (VFC.Rn n) b).symm y)) β'
        (chartAt (VFC.Rn n) b b) ∧ Function.Surjective β' := by
  have hbb : b ∈ (chartAt (VFC.Rn n) b).source := mem_chart_source _ _
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = chartAt (VFC.Rn n) b b := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z0, z0 = chartAt (VFC.Rn n) b0 b := ⟨_, rfl⟩
  have hsymm0 : (chartAt (VFC.Rn n) b).symm y0 = b := by
    rw [hy0]
    exact (chartAt (VFC.Rn n) b).left_inv hbb
  have hsymm1 : (chartAt (VFC.Rn n) b0).symm z0 = b := by
    rw [hz0]
    exact (chartAt (VFC.Rn n) b0).left_inv hbs
  have hy0t : y0 ∈ (chartAt (VFC.Rn n) b).target := by
    rw [hy0]
    exact (chartAt (VFC.Rn n) b).map_source hbb
  have hz0t : z0 ∈ (chartAt (VFC.Rn n) b0).target := by
    rw [hz0]
    exact (chartAt (VFC.Rn n) b0).map_source hbs
  have hβd := ((contDiffAt_transition b b0 y0 hy0t (by rw [hsymm0]; exact hbs)).differentiableAt
    (by simp)).hasFDerivAt
  have hβ'd := ((contDiffAt_transition b0 b z0 hz0t (by rw [hsymm1]; exact hbb)).differentiableAt
    (by simp)).hasFDerivAt
  rw [← hy0]
  refine ⟨_, hβd, fun v => ?_⟩
  have hβ'0 : chartAt (VFC.Rn n) b ((chartAt (VFC.Rn n) b0).symm z0) = y0 := by
    rw [hsymm1, hy0]
  rw [← hβ'0] at hβd
  have h1 := hβd.comp z0 hβ'd
  rw [hβ'0] at h1
  have h4 : HasFDerivAt ((fun y => chartAt (VFC.Rn n) b0 ((chartAt (VFC.Rn n) b).symm y)) ∘
      (fun y => chartAt (VFC.Rn n) b ((chartAt (VFC.Rn n) b0).symm y)))
      (ContinuousLinearMap.id ℝ (VFC.Rn n)) z0 := by
    refine (hasFDerivAt_id z0).congr_of_eventuallyEq ?_
    have hA : ∀ᶠ y in 𝓝 z0, y ∈ (chartAt (VFC.Rn n) b0).target :=
      (chartAt (VFC.Rn n) b0).open_target.mem_nhds hz0t
    have hB : ∀ᶠ y in 𝓝 z0, (chartAt (VFC.Rn n) b0).symm y ∈ (chartAt (VFC.Rn n) b).source := by
      refine ((chartAt (VFC.Rn n) b0).continuousAt_symm hz0t).preimage_mem_nhds
        ((chartAt (VFC.Rn n) b).open_source.mem_nhds ?_)
      rw [hsymm1]
      exact hbb
    filter_upwards [hA, hB] with y hyA hyB
    change chartAt (VFC.Rn n) b0 ((chartAt (VFC.Rn n) b).symm
      (chartAt (VFC.Rn n) b ((chartAt (VFC.Rn n) b0).symm y))) = y
    rw [(chartAt (VFC.Rn n) b).left_inv hyB, (chartAt (VFC.Rn n) b0).right_inv hyA]
  exact ⟨_, DFunLike.congr_fun (h1.unique h4) v⟩

end Base

/-! ### Smoothness of the local equation and change of charts -/

section Local

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  {ι : Type} (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))) (I : Finset ι)

theorem contMDiffOn_fiber_equation (b0 : B)
    [VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))] (x0 : B × Icc (0 : ℝ) 1) (hb0 : x0.1 = b0) :
    ContMDiffOn ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I)) 𝓘(ℝ, VFC.Rn r) ∞
      (fun q : (B × Icc (0 : ℝ) 1) × Obs (famDim φ) I =>
        (trivializationAt (VFC.Rn r) E b0 ⟨q.1.1, famEq S φ I q.1 q.2⟩).2)
      ({x | x.1 ∈ (trivializationAt (VFC.Rn r) E b0).baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V} ×ˢ
        univ) := by
  subst hb0
  intro q hq
  have hq1 : q.1.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet := hq.1.1
  have hS : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) 𝓘(ℝ, VFC.Rn r) ∞
      (fun x : B × Icc (0 : ℝ) 1 => (trivializationAt (VFC.Rn r) E x0.1 ⟨x.1, S x⟩).2) q.1 := by
    have h1 : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun x => TotalSpace.mk' (VFC.Rn r)
          (E := CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) x (S x)) q.1 :=
      S.contMDiff.contMDiffAt
    have hmem : TotalSpace.mk' (VFC.Rn r)
        (E := CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) q.1 (S q.1) ∈
        (trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) x0).source :=
      (Trivialization.mem_source _).2 hq1
    exact (((trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      x0).contMDiffAt_iff (f := fun x => TotalSpace.mk' (VFC.Rn r)
        (E := CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) x (S x)) (x₀ := q.1) hmem).1 h1).2
  have hS' : ContMDiffAt ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I))
      𝓘(ℝ, VFC.Rn r) ∞ (fun q : (B × Icc (0 : ℝ) 1) × Obs (famDim φ) I =>
        (trivializationAt (VFC.Rn r) E x0.1 ⟨q.1.1, S q.1⟩).2) q :=
    hS.comp q contMDiffAt_fst
  have hL : ∀ a : ↥I, ContMDiffAt
      ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I)) 𝓘(ℝ, VFC.Rn r) ∞
      (fun q : (B × Icc (0 : ℝ) 1) × Obs (famDim φ) I =>
        (trivializationAt (VFC.Rn r) E x0.1 ⟨q.1.1, (φ a.val).L q.1 (q.2 a)⟩).2) q := by
    intro a
    have hV : q.1 ∈ (φ a.val).V := hq.1.2 a.val a.property
    have hopen : IsOpen {p : (B × Icc (0 : ℝ) 1) × VFC.Rn (φ a.val).dim |
        p.1 ∈ (φ a.val).V} := (φ a.val).isOpen_V.preimage continuous_fst
    have h1 := (φ a.val).smooth.contMDiffAt (x := (q.1, q.2 a)) (hopen.mem_nhds hV)
    have hmem : TotalSpace.mk' (VFC.Rn r)
        (E := CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) q.1 ((φ a.val).L q.1 (q.2 a)) ∈
        (trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) x0).source :=
      (Trivialization.mem_source _).2 hq1
    have h2 := (((trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      x0).contMDiffAt_iff (f := fun p : (B × Icc (0 : ℝ) 1) × VFC.Rn (φ a.val).dim =>
        TotalSpace.mk' (VFC.Rn r) (E := CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) p.1
          ((φ a.val).L p.1 p.2)) (x₀ := (q.1, q.2 a)) hmem).1 h1).2
    have hpr : ContDiff ℝ ∞ fun v : Obs (famDim φ) I => v a :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun c : ↥I => VFC.Rn (famDim φ c.val)) a).contDiff
    have hev : ContMDiffAt ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I))
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, VFC.Rn (φ a.val).dim)) ∞
        (fun q : (B × Icc (0 : ℝ) 1) × Obs (famDim φ) I => (q.1, q.2 a)) q :=
      contMDiffAt_fst.prod_mk (hpr.contMDiff.contMDiffAt.comp q contMDiffAt_snd)
    have h3 := h2.comp q hev
    exact h3
  have hsum : ContMDiffAt ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I))
      𝓘(ℝ, VFC.Rn r) ∞ (fun q : (B × Icc (0 : ℝ) 1) × Obs (famDim φ) I =>
        (trivializationAt (VFC.Rn r) E x0.1 ⟨q.1.1, S q.1⟩).2 +
        ∑ a : ↥I, (trivializationAt (VFC.Rn r) E x0.1
          ⟨q.1.1, (φ a.val).L q.1 (q.2 a)⟩).2) q := by
    refine hS'.add ?_
    have : ∀ s : Finset ↥I, ContMDiffAt
        ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I))
        𝓘(ℝ, VFC.Rn r) ∞ (fun q : (B × Icc (0 : ℝ) 1) × Obs (famDim φ) I =>
          ∑ a ∈ s, (trivializationAt (VFC.Rn r) E x0.1
            ⟨q.1.1, (φ a.val).L q.1 (q.2 a)⟩).2) q := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using contMDiffAt_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hL a).add ih
    exact this _
  refine (hsum.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hO : (Prod.fst ⁻¹' (Prod.fst ⁻¹' (trivializationAt (VFC.Rn r) E x0.1).baseSet) :
      Set ((B × Icc (0 : ℝ) 1) × Obs (famDim φ) I)) ∈ 𝓝 q :=
    (((trivializationAt (VFC.Rn r) E x0.1).open_baseSet.preimage continuous_fst).preimage
      continuous_fst).mem_nhds hq1
  filter_upwards [hO] with w hw
  have hl : ∀ v : E w.1.1, (trivializationAt (VFC.Rn r) E x0.1 ⟨w.1.1, v⟩).2 =
      (trivializationAt (VFC.Rn r) E x0.1).continuousLinearMapAt ℝ w.1.1 v := by
    intro v
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      if_pos (show w.1.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet from hw)]
  change (trivializationAt (VFC.Rn r) E x0.1
    ⟨w.1.1, S w.1 + ∑ a : ↥I, (φ a.val).L w.1 (w.2 a)⟩).2 = _
  refine (hl _).trans ?_
  rw [map_add, map_sum]
  congr 1
  · exact (hl _).symm
  · exact Finset.sum_congr rfl fun a _ => (hl _).symm

theorem contDiffOn_localEquation
    [VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))] (x0 : B × Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (localEquation S φ I x0)
      (((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).target ∩
        (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm ⁻¹'
          {x | x.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V}) ×ˢ
        univ) := by
  have hh := contMDiffOn_fiber_equation S φ I x0.1 x0 rfl
  have hm : ContMDiffOn (𝓘(ℝ, VFC.Rn n × EuclideanSpace ℝ (Fin 1)).prod
        𝓘(ℝ, Obs (famDim φ) I))
      ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).prod 𝓘(ℝ, Obs (famDim φ) I)) ∞
      (Prod.map (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm
        (id : Obs (famDim φ) I → Obs (famDim φ) I))
      ((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).target ×ˢ univ) :=
    (contMDiffOn_extChartAt_symm x0).prod_map contMDiffOn_id
  have hsubm : ((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).target ∩
        (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm ⁻¹'
          {x | x.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V}) ×ˢ
      (univ : Set (Obs (famDim φ) I)) ⊆
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).target ×ˢ univ :=
    prod_mono inter_subset_left Subset.rfl
  have hcomp := hh.comp (hm.mono hsubm)
    (show _ ⊆ Prod.map (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm id ⁻¹'
        ({x | x.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V} ×ˢ
          univ) from fun u hu => ⟨hu.1.2, mem_univ _⟩)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
  exact contMDiffOn_iff_contDiffOn.1 hcomp

theorem range_model (u : VFC.Rn n × EuclideanSpace ℝ (Fin 1)) :
    u ∈ range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ↔ 0 ≤ u.2 0 := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun h => h.2, fun h => ⟨⟨u.1, rfl⟩, h⟩⟩

theorem extChartAt_cyl (x x' : B × Icc (0 : ℝ) 1) :
    extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x x' =
      (chartAt (VFC.Rn n) x.1 x'.1, extChartAt (𝓡∂ 1) x.2 x'.2) := by
  rw [extChartAt_prod]
  refine Prod.ext ?_ rfl
  change (extChartAt 𝓘(ℝ, VFC.Rn n) x.1) x'.1 = _
  rw [extChartAt_coe]
  rfl

theorem extChartAt_cyl_symm (x : B × Icc (0 : ℝ) 1)
    (u : VFC.Rn n × EuclideanSpace ℝ (Fin 1)) :
    (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x).symm u =
      ((chartAt (VFC.Rn n) x.1).symm u.1, (extChartAt (𝓡∂ 1) x.2).symm u.2) := by
  rw [extChartAt_prod, PartialEquiv.prod_symm]
  refine Prod.ext ?_ rfl
  change (extChartAt 𝓘(ℝ, VFC.Rn n) x.1).symm u.1 = _
  rw [extChartAt_coe_symm]
  rfl

/-- The joint linearization at a point near `x0`, expressed through the derivative `D` of the
equation read in the chart and trivialization at `x0`. -/
theorem linearization_change (x0 : B × Icc (0 : ℝ) 1) (p : ↥(famSpace S φ I))
    (hbs : p.val.1.1 ∈ (chartAt (VFC.Rn n) x0.1).source)
    (hbe : p.val.1.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet)
    (ht : (x0.2 : ℝ) < 1 → (p.val.1.2 : ℝ) < 1)
    (hsrc : p.val.1 ∈ (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).source)
    (O1 : Set (VFC.Rn n × EuclideanSpace ℝ (Fin 1))) (hO1 : IsOpen O1)
    (hxO1 : extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 p.val.1 ∈ O1)
    (D : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I →L[ℝ] VFC.Rn r)
    (hD : HasFDerivWithinAt (localEquation S φ I x0) D
      (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ ∩ O1 ×ˢ univ)
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 p.val.1, p.val.2)) :
    ∃ (Φ : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (VFC.Rn n × EuclideanSpace ℝ (Fin 1))) (G : VFC.Rn r →L[ℝ] VFC.Rn r),
      jointLinearization S φ I p.val =
        G.comp (D.comp (Φ.prodMap (ContinuousLinearMap.id ℝ (Obs (famDim φ) I)))) ∧
      Function.Surjective G ∧ ∀ v, ∃ v', Φ v' = v ∧ (v.2 = 0 → v'.2 = 0) := by
  obtain ⟨⟨⟨b, t⟩, ε⟩, hmem⟩ := p
  obtain ⟨b0, t0⟩ := x0
  change b ∈ (chartAt (VFC.Rn n) b0).source at hbs
  change b ∈ (trivializationAt (VFC.Rn r) E b0).baseSet at hbe
  change (t0 : ℝ) < 1 → (t : ℝ) < 1 at ht
  change HasFDerivWithinAt (localEquation S φ I (b0, t0)) D
    (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ ∩ O1 ×ˢ univ)
    (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t), ε) at hD
  change extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t) ∈ O1 at hxO1
  change (b, t) ∈ (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).source at hsrc
  change ∃ Φ G, jointLinearization S φ I ((b, t), ε) = _ ∧ _
  obtain ⟨σ, σs, σ', hσd, hσ0, hσR, hσinv⟩ := time_transition t0 t ht
  obtain ⟨β', hβd, hβs⟩ := base_transition (n := n) b0 b hbs
  have hbb : b ∈ (chartAt (VFC.Rn n) b).source := mem_chart_source _ _
  have hbeb : b ∈ (trivializationAt (VFC.Rn r) E b).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b
  have h0 : localEquation S φ I (b0, t0)
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t), ε) = 0 := by
    have h1 : (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).symm
        (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t)) = (b, t) :=
      (extChartAt _ _).left_inv hsrc
    change (trivializationAt (VFC.Rn r) E b0
      ⟨((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).symm
          (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t))).1,
        famEq S φ I ((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).symm
          (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t))) ε⟩).2 = 0
    rw [h1]
    have h2 : famEq S φ I (b, t) ε = 0 := hmem.2
    rw [h2]
    change (trivializationAt (VFC.Rn r) E b0 ⟨b, (0 : E b)⟩).2 = 0
    have h3 : (trivializationAt (VFC.Rn r) E b0 ⟨b, (0 : E b)⟩).2 =
        (trivializationAt (VFC.Rn r) E b0).continuousLinearMapAt ℝ b 0 := by
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
        if_pos hbe]
    rw [h3, map_zero]
  obtain ⟨ux, hux⟩ : ∃ ux, ux = extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b, t) (b, t) :=
    ⟨_, rfl⟩
  have hux1 : ux = (chartAt (VFC.Rn n) b b, extChartAt (𝓡∂ 1) t t) := by
    rw [hux, extChartAt_cyl]
  obtain ⟨τ, hτ⟩ : ∃ τ : VFC.Rn n × EuclideanSpace ℝ (Fin 1) →
      VFC.Rn n × EuclideanSpace ℝ (Fin 1), τ = Prod.map
        (fun y => chartAt (VFC.Rn n) b0 ((chartAt (VFC.Rn n) b).symm y)) σ := ⟨_, rfl⟩
  have hτd : HasFDerivAt τ (β'.prodMap σ') ux := by
    rw [hux1, hτ]
    exact HasFDerivAt.prodMap (p := (chartAt (VFC.Rn n) b b, extChartAt (𝓡∂ 1) t t)) hβd hσd
  have hτ0 : τ ux = extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t) := by
    rw [extChartAt_cyl, hux1, hτ]
    refine Prod.ext ?_ hσ0
    change chartAt (VFC.Rn n) b0 ((chartAt (VFC.Rn n) b).symm (chartAt (VFC.Rn n) b b)) = _
    rw [(chartAt (VFC.Rn n) b).left_inv hbb]
  have huxR : ux ∈ range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) := by
    rw [hux]
    exact extChartAt_target_subset_range _ (mem_extChartAt_target _)
  have hy0t : chartAt (VFC.Rn n) b b ∈ (chartAt (VFC.Rn n) b).target :=
    (chartAt (VFC.Rn n) b).map_source hbb
  have hyc : ContinuousAt (fun u : VFC.Rn n × EuclideanSpace ℝ (Fin 1) =>
      (chartAt (VFC.Rn n) b).symm u.1) ux := by
    have h := (chartAt (VFC.Rn n) b).continuousAt_symm hy0t
    have hf : ux.1 = chartAt (VFC.Rn n) b b := by rw [hux1]
    exact ContinuousAt.comp (g := (chartAt (VFC.Rn n) b).symm) (f := Prod.fst)
      (hf.symm ▸ h) continuousAt_fst
  have hyv : (chartAt (VFC.Rn n) b).symm ux.1 = b := by
    rw [hux1]
    exact (chartAt (VFC.Rn n) b).left_inv hbb
  -- facts valid near `ux`
  have hev : ∀ᶠ u in 𝓝[range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))] ux,
      τ u ∈ range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ∧ τ u ∈ O1 ∧
      (chartAt (VFC.Rn n) b).symm u.1 ∈ (trivializationAt (VFC.Rn r) E b0).baseSet ∩
        (trivializationAt (VFC.Rn r) E b).baseSet ∧
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).symm (τ u) =
        (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b, t)).symm u := by
    have h1 : ∀ᶠ u in 𝓝 ux, τ u ∈ O1 := by
      refine hτd.continuousAt.preimage_mem_nhds (hO1.mem_nhds ?_)
      rw [hτ0]
      exact hxO1
    have h2 : ∀ᶠ u in 𝓝 ux, (chartAt (VFC.Rn n) b).symm u.1 ∈
        (trivializationAt (VFC.Rn r) E b0).baseSet ∩
        (trivializationAt (VFC.Rn r) E b).baseSet ∩ (chartAt (VFC.Rn n) b0).source := by
      refine hyc.preimage_mem_nhds ((((trivializationAt (VFC.Rn r) E b0).open_baseSet.inter
        (trivializationAt (VFC.Rn r) E b).open_baseSet).inter
        (chartAt (VFC.Rn n) b0).open_source).mem_nhds ?_)
      rw [hyv]
      exact ⟨⟨hbe, hbeb⟩, hbs⟩
    have h3 : ∀ᶠ u in 𝓝 ux, 0 ≤ u.2 0 → 0 ≤ σ u.2 0 ∧
        (extChartAt (𝓡∂ 1) t0).symm (σ u.2) = (extChartAt (𝓡∂ 1) t).symm u.2 := by
      have hf : ux.2 = extChartAt (𝓡∂ 1) t t := by rw [hux1]
      have hc : ContinuousAt (Prod.snd : VFC.Rn n × EuclideanSpace ℝ (Fin 1) → _) ux :=
        continuousAt_snd
      rw [← hf] at hσR
      exact hc.eventually hσR
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
      self_mem_nhdsWithin] with u hu1 hu2 hu3 huR
    obtain ⟨hn, heq⟩ := hu3 ((range_model u).1 huR)
    have hτu : τ u = (chartAt (VFC.Rn n) b0 ((chartAt (VFC.Rn n) b).symm u.1), σ u.2) := by
      rw [hτ]
      rfl
    refine ⟨(range_model _).2 (by rw [hτu]; exact hn), hu1, hu2.1, ?_⟩
    rw [extChartAt_cyl_symm, extChartAt_cyl_symm, hτu]
    exact Prod.ext ((chartAt (VFC.Rn n) b0).left_inv hu2.2) heq
  -- the coordinate change of the bundle
  obtain ⟨g, hg⟩ : ∃ g : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I →
      (VFC.Rn r →L[ℝ] VFC.Rn r), g = fun z =>
        ((trivializationAt (VFC.Rn r) E b0).coordChangeL ℝ (trivializationAt (VFC.Rn r) E b)
          ((chartAt (VFC.Rn n) b).symm z.1.1) : VFC.Rn r →L[ℝ] VFC.Rn r) := ⟨_, rfl⟩
  have hgd : DifferentiableAt ℝ g (ux, ε) := by
    have hm : (chartAt (VFC.Rn n) b).symm (chartAt (VFC.Rn n) b b) ∈
        (trivializationAt (VFC.Rn r) E b0).baseSet ∩
          (trivializationAt (VFC.Rn r) E b).baseSet := by
      rw [(chartAt (VFC.Rn n) b).left_inv hbb]
      exact ⟨hbe, hbeb⟩
    have h1 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r →L[ℝ] VFC.Rn r) ∞
        (fun y : B => ((trivializationAt (VFC.Rn r) E b0).coordChangeL ℝ
          (trivializationAt (VFC.Rn r) E b) y : VFC.Rn r →L[ℝ] VFC.Rn r))
        ((chartAt (VFC.Rn n) b).symm (chartAt (VFC.Rn n) b b)) :=
      (contMDiffOn_coordChangeL (IB := 𝓘(ℝ, VFC.Rn n)) (n := ∞)
        (trivializationAt (VFC.Rn r) E b0) (trivializationAt (VFC.Rn r) E b)).contMDiffAt
        (((trivializationAt (VFC.Rn r) E b0).open_baseSet.inter
          (trivializationAt (VFC.Rn r) E b).open_baseSet).mem_nhds hm)
    have h2 : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (chartAt (VFC.Rn n) b).symm
        (chartAt (VFC.Rn n) b b) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt (VFC.Rn n) b).open_target.mem_nhds hy0t)
    have h3 := (h1.comp _ h2).contDiffAt.differentiableAt (by simp)
    have hf : (ux, ε).1.1 = chartAt (VFC.Rn n) b b := by rw [hux1]
    rw [← hf] at h3
    rw [hg]
    exact DifferentiableAt.comp
      (f := fun z : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I => z.1.1)
      (ux, ε) h3 (differentiableAt_fst.fst)
  -- the chain rule
  obtain ⟨τ2, hτ2⟩ : ∃ τ2 : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I →
      (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I, τ2 = Prod.map τ id :=
    ⟨_, rfl⟩
  have hτ2d : HasFDerivAt τ2 ((β'.prodMap σ').prodMap
      (ContinuousLinearMap.id ℝ (Obs (famDim φ) I))) (ux, ε) := by
    rw [hτ2]
    exact HasFDerivAt.prodMap (p := (ux, ε)) hτd (hasFDerivAt_id ε)
  have hτ20 : τ2 (ux, ε) =
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0) (b, t), ε) := by
    rw [hτ2]
    exact Prod.ext hτ0 rfl
  have hmaps : ∀ᶠ z in 𝓝[range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ] (ux, ε),
      τ2 z ∈ range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ ∩ O1 ×ˢ univ ∧
      localEquation S φ I (b, t) z = g z (localEquation S φ I (b0, t0) (τ2 z)) := by
    have hf : Filter.Tendsto Prod.fst
        (𝓝[range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ (univ : Set (Obs (famDim φ) I))] (ux, ε))
        (𝓝[range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))] ux) :=
      continuousWithinAt_fst.tendsto_nhdsWithin fun z hz => hz.1
    filter_upwards [hf.eventually hev] with z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    have hz1 : (τ2 z).1 = τ z.1 := by rw [hτ2]; rfl
    have hz2 : (τ2 z).2 = z.2 := by rw [hτ2]; rfl
    refine ⟨⟨⟨by rw [hz1]; exact h1, mem_univ _⟩, by rw [hz1]; exact h2, mem_univ _⟩, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b, t)).symm z.1 :=
      ⟨_, rfl⟩
    have hq1 : q.1 = (chartAt (VFC.Rn n) b).symm z.1.1 := by rw [hq, extChartAt_cyl_symm]
    have hH1 : localEquation S φ I (b0, t0) (τ2 z) =
        (trivializationAt (VFC.Rn r) E b0 ⟨q.1, famEq S φ I q z.2⟩).2 := by
      change (trivializationAt (VFC.Rn r) E b0
        ⟨((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).symm (τ2 z).1).1,
          famEq S φ I ((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b0, t0)).symm (τ2 z).1)
            (τ2 z).2⟩).2 = _
      rw [hz1, hz2, h4, ← hq]
    have hH2 : localEquation S φ I (b, t) z =
        (trivializationAt (VFC.Rn r) E b ⟨q.1, famEq S φ I q z.2⟩).2 := by
      rw [hq]
      rfl
    have hcc : ∀ (y : B), y ∈ (trivializationAt (VFC.Rn r) E b0).baseSet ∩
        (trivializationAt (VFC.Rn r) E b).baseSet → ∀ v : E y,
        (trivializationAt (VFC.Rn r) E b ⟨y, v⟩).2 =
          ((trivializationAt (VFC.Rn r) E b0).coordChangeL ℝ (trivializationAt (VFC.Rn r) E b) y :
            VFC.Rn r →L[ℝ] VFC.Rn r) (trivializationAt (VFC.Rn r) E b0 ⟨y, v⟩).2 := by
      intro y hy v
      change _ = (trivializationAt (VFC.Rn r) E b0).coordChangeL ℝ
        (trivializationAt (VFC.Rn r) E b) y (trivializationAt (VFC.Rn r) E b0 ⟨y, v⟩).2
      rw [(trivializationAt (VFC.Rn r) E b0).coordChangeL_apply
        (trivializationAt (VFC.Rn r) E b) hy,
        (trivializationAt (VFC.Rn r) E b0).symm_apply_apply_mk hy.1]
    have hgz : g z = ((trivializationAt (VFC.Rn r) E b0).coordChangeL ℝ
        (trivializationAt (VFC.Rn r) E b) q.1 : VFC.Rn r →L[ℝ] VFC.Rn r) := by
      rw [hg, hq1]
    rw [hH2, hH1, hgz]
    exact hcc _ (hq1.symm ▸ h3) _
  have hzR : (ux, ε) ∈ range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ
      (univ : Set (Obs (famDim φ) I)) := ⟨huxR, mem_univ _⟩
  have hHc : HasFDerivWithinAt (fun z => localEquation S φ I (b0, t0) (τ2 z))
      (D.comp ((β'.prodMap σ').prodMap (ContinuousLinearMap.id ℝ (Obs (famDim φ) I))))
      (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ) (ux, ε) := by
    have h := hD
    rw [← hτ20] at h
    have h' := h.comp (ux, ε) (hτ2d.hasFDerivWithinAt
      (s := range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ ∩
        τ2 ⁻¹' (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ ∩ O1 ×ˢ univ)))
      fun z hz => hz.2
    refine h'.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin ?_)
    exact hmaps.mono fun z hz => hz.1
  have h00 : localEquation S φ I (b0, t0) (τ2 (ux, ε)) = 0 := by
    rw [hτ20]
    exact h0
  have hgd' : HasFDerivWithinAt g (fderiv ℝ g (ux, ε))
      (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ) (ux, ε) := hgd.hasFDerivAt.hasFDerivWithinAt
  have hprod := hgd'.clm_apply hHc
  rw [h00, map_zero, add_zero] at hprod
  have hL : HasFDerivWithinAt (localEquation S φ I (b, t)) ((g (ux, ε)).comp
      (D.comp ((β'.prodMap σ').prodMap (ContinuousLinearMap.id ℝ (Obs (famDim φ) I)))))
      (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ) (ux, ε) :=
    hprod.congr_of_eventuallyEq (hmaps.mono fun z hz => hz.2)
      (hmaps.self_of_nhdsWithin hzR).2
  refine ⟨β'.prodMap σ', g (ux, ε), ?_, ?_, ?_⟩
  · have hU : UniqueDiffWithinAt ℝ (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ
        (univ : Set (Obs (famDim φ) I))) (ux, ε) :=
      ((𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)).uniqueDiffOn.prod uniqueDiffOn_univ) _ hzR
    have h := hL.fderivWithin hU
    change fderivWithin ℝ (localEquation S φ I (b, t))
      (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ)
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (b, t) (b, t), ε) = _
    rw [← hux]
    exact h
  · intro w
    rw [hg]
    exact ⟨((trivializationAt (VFC.Rn r) E b0).coordChangeL ℝ (trivializationAt (VFC.Rn r) E b)
      ((chartAt (VFC.Rn n) b).symm ux.1)).symm w,
      ContinuousLinearEquiv.apply_symm_apply _ w⟩
  · intro v
    obtain ⟨v1, hv1⟩ := hβs v.1
    refine ⟨(v1, σs • v.2), Prod.ext hv1 (hσinv v.2), fun h => ?_⟩
    change σs • v.2 = 0
    rw [h, smul_zero]

end Local

/-! ### Openness -/

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
        VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
      haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
          (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
        ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
          (cylProj 𝓘(ℝ, VFC.Rn n))
      ∀ (ι : Type) (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
            (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
        (I : Finset ι), IsOpen (famRegular S φ I) := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ S
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  intro ι φ I
  rw [isOpen_iff_mem_nhds]
  intro p0 hp0
  set x0 : B × Icc (0 : ℝ) 1 := p0.val.1 with hx0
  set Ob : Set (B × Icc (0 : ℝ) 1) := {x | x.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet ∧
    ∀ a ∈ I, x ∈ (φ a).V} with hObdef
  have hOb : IsOpen Ob := by
    have h : IsOpen (⋂ a ∈ I, (φ a).V) := isOpen_biInter_finset fun a _ => (φ a).isOpen_V
    have h' : Ob = Prod.fst ⁻¹' (trivializationAt (VFC.Rn r) E x0.1).baseSet ∩
        ⋂ a ∈ I, (φ a).V := by
      ext x
      simp only [hObdef, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
    rw [h']
    exact ((trivializationAt (VFC.Rn r) E x0.1).open_baseSet.preimage continuous_fst).inter h
  have hx0Ob : x0 ∈ Ob :=
    ⟨FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x0.1, p0.property.1⟩
  have hH := contDiffOn_localEquation S φ I x0
  set H := localEquation S φ I x0 with hHdef
  set IB := 𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1) with hIB
  -- a neighbourhood of the base point in the model
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = extChartAt IB x0 x0 := ⟨_, rfl⟩
  have hnhds : (extChartAt IB x0).target ∩ (extChartAt IB x0).symm ⁻¹' Ob ∈
      𝓝[range IB] u0 := by
    rw [hu0]
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x0) (nhdsWithin_le_nhds ?_)
    refine (continuousAt_extChartAt_symm x0).preimage_mem_nhds (hOb.mem_nhds ?_)
    rw [extChartAt_to_inv]
    exact hx0Ob
  obtain ⟨O1, hO1, hu0O1, hO1sub⟩ := mem_nhdsWithin.1 hnhds
  have hx0O1 : extChartAt IB x0 x0 ∈ O1 := by
    rw [← hu0]
    exact hu0O1
  set R : Set ((VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I) :=
    range IB ×ˢ univ with hRdef
  have hR : UniqueDiffOn ℝ R := IB.uniqueDiffOn.prod uniqueDiffOn_univ
  have hOR : IsOpen (O1 ×ˢ (univ : Set (Obs (famDim φ) I))) := hO1.prod isOpen_univ
  have hsub : R ∩ O1 ×ˢ univ ⊆
      ((extChartAt IB x0).target ∩ (extChartAt IB x0).symm ⁻¹' Ob) ×ˢ univ :=
    fun z hz => ⟨hO1sub ⟨hz.2.1, hz.1.1⟩, mem_univ _⟩
  have hH' : ContDiffOn ℝ ∞ H (R ∩ O1 ×ˢ univ) := hH.mono hsub
  have hD : ContinuousOn (fderivWithin ℝ H R) (R ∩ O1 ×ˢ univ) := by
    refine (hH'.continuousOn_fderivWithin (hR.inter hOR) (by simp)).congr fun z hz => ?_
    exact (fderivWithin_inter (hOR.mem_nhds hz.2)).symm
  have hHd : ∀ z ∈ R ∩ O1 ×ˢ (univ : Set (Obs (famDim φ) I)),
      HasFDerivWithinAt H (fderivWithin ℝ H R z) (R ∩ O1 ×ˢ univ) z := by
    intro z hz
    have h := (hH'.differentiableOn (by simp) z hz).hasFDerivWithinAt
    rwa [fderivWithin_inter (hOR.mem_nhds hz.2)] at h
  -- the neighbourhood of `p0` in the thickening
  set T : Set (B × Icc (0 : ℝ) 1) := {x | ((x0.2 : ℝ) < 1 → (x.2 : ℝ) < 1) ∧
    (0 < (x0.2 : ℝ) → 0 < (x.2 : ℝ))} with hTdef
  have hT : IsOpen T := by
    have hc : Continuous fun x : B × Icc (0 : ℝ) 1 => (x.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h1 : IsOpen {x : B × Icc (0 : ℝ) 1 | (x0.2 : ℝ) < 1 → (x.2 : ℝ) < 1} := by
      by_cases h : (x0.2 : ℝ) < 1
      · simp only [h, true_implies]
        exact isOpen_Iio.preimage hc
      · simp only [h, false_implies, setOf_true, isOpen_univ]
    have h2 : IsOpen {x : B × Icc (0 : ℝ) 1 | 0 < (x0.2 : ℝ) → 0 < (x.2 : ℝ)} := by
      by_cases h : 0 < (x0.2 : ℝ)
      · simp only [h, true_implies]
        exact isOpen_Ioi.preimage hc
      · simp only [h, false_implies, setOf_true, isOpen_univ]
    exact h1.inter h2
  set W : Set (B × Icc (0 : ℝ) 1) :=
    ((extChartAt IB x0).source ∩ (extChartAt IB x0) ⁻¹' O1) ∩ Ob ∩ T with hWdef
  have hW : IsOpen W :=
    (((continuousOn_extChartAt x0).isOpen_inter_preimage (isOpen_extChartAt_source x0)
      hO1).inter hOb).inter hT
  have hx0W : x0 ∈ W :=
    ⟨⟨⟨mem_extChartAt_source x0, hx0O1⟩, hx0Ob⟩, fun h => h, fun h => h⟩
  set N : Set ↥(famSpace S φ I) := {p | p.val.1 ∈ W} with hNdef
  have hN : IsOpen N := hW.preimage (continuous_fst.comp continuous_subtype_val)
  let κ : ↥(famSpace S φ I) → (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I :=
    fun p => (extChartAt IB x0 p.val.1, p.val.2)
  have hκR : ∀ p ∈ N, κ p ∈ R ∩ O1 ×ˢ (univ : Set (Obs (famDim φ) I)) := by
    intro p hp
    refine ⟨⟨?_, mem_univ _⟩, hp.1.1.2, mem_univ _⟩
    exact extChartAt_target_subset_range x0 ((extChartAt IB x0).map_source hp.1.1.1)
  have hκc : ContinuousOn κ N := by
    refine ContinuousOn.prod ?_ (continuous_snd.comp continuous_subtype_val).continuousOn
    exact (continuousOn_extChartAt x0).comp
      (continuous_fst.comp continuous_subtype_val).continuousOn fun p hp => hp.1.1.1
  have hDN : ContinuousOn (fun p => fderivWithin ℝ H R (κ p)) N := hD.comp hκc hκR
  have key : ∀ p ∈ N, ∃ (Φ : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (VFC.Rn n × EuclideanSpace ℝ (Fin 1))) (G : VFC.Rn r →L[ℝ] VFC.Rn r),
      jointLinearization S φ I p.val = G.comp ((fderivWithin ℝ H R (κ p)).comp
        (Φ.prodMap (ContinuousLinearMap.id ℝ (Obs (famDim φ) I)))) ∧
      Function.Surjective G ∧ ∀ v, ∃ v', Φ v' = v ∧ (v.2 = 0 → v'.2 = 0) := by
    intro p hp
    have hbs : p.val.1.1 ∈ (chartAt (VFC.Rn n) x0.1).source := by
      have h := hp.1.1.1
      rw [hIB, extChartAt_prod, PartialEquiv.prod_source] at h
      have h1 := h.1
      rwa [extChartAt_source] at h1
    exact linearization_change S φ I x0 p hbs hp.1.2.1 hp.2.1 hp.1.1.1 O1 hO1 hp.1.1.2
      _ (hHd (κ p) (hκR p hp))
  -- regularity at `p0`
  have hp0N : p0 ∈ N := hx0W
  obtain ⟨D, hDN', hL0, key'⟩ : ∃ D : ↥(famSpace S φ I) →
      ((VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I →L[ℝ] VFC.Rn r),
      ContinuousOn D N ∧ jointLinearization S φ I p0.val = D p0 ∧
      ∀ p ∈ N, ∃ (Φ : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (VFC.Rn n × EuclideanSpace ℝ (Fin 1))) (G : VFC.Rn r →L[ℝ] VFC.Rn r),
        jointLinearization S φ I p.val = G.comp ((D p).comp
          (Φ.prodMap (ContinuousLinearMap.id ℝ (Obs (famDim φ) I)))) ∧
        Function.Surjective G ∧ ∀ v, ∃ v', Φ v' = v ∧ (v.2 = 0 → v'.2 = 0) :=
    ⟨fun p => fderivWithin ℝ H R (κ p), hDN, rfl, key⟩
  clear key hDN
  have hu02 : u0.2 = extChartAt (𝓡∂ 1) x0.2 x0.2 := by
    rw [hu0, hIB, extChartAt_cyl]
  by_cases hint : 0 < (x0.2 : ℝ) ∧ (x0.2 : ℝ) < 1
  · have hopen : IsOpen (N ∩ D ⁻¹' {f | Function.Surjective f}) :=
      hDN'.isOpen_inter_preimage hN isOpen_setOf_surjective
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hp0N, ?_⟩) ?_
    · change Function.Surjective (D p0)
      rw [← hL0]
      exact famRegular_subset_full S φ I hp0
    rintro p ⟨hpN, hps⟩ w
    obtain ⟨Φ, G, hLp, hG, hΦ⟩ := key' p hpN
    obtain ⟨w', hw'⟩ := hG w
    have hps' : Function.Surjective (D p) := hps
    obtain ⟨z, hz⟩ := hps' w'
    obtain ⟨v', hv', _⟩ := hΦ z.1
    refine ⟨v', ?_, z.2, ?_⟩
    · have hxint : extChartAt IB p.val.1 p.val.1 ∈ interior (range IB) := by
        have h1 : 0 < (p.val.1.2 : ℝ) := hpN.2.2 hint.1
        have h2 : (p.val.1.2 : ℝ) < 1 := hpN.2.1 hint.2
        have h3 : (extChartAt IB p.val.1 p.val.1).2 0 = (p.val.1.2 : ℝ) := by
          have h4 : (extChartAt IB p.val.1 p.val.1).2 =
              extChartAt (𝓡∂ 1) p.val.1.2 p.val.1.2 := by
            rw [hIB, extChartAt_cyl]
          rw [h4, icc_coord, if_pos h2]
        have hcont : Continuous fun u : VFC.Rn n × EuclideanSpace ℝ (Fin 1) => u.2 0 :=
          (continuous_apply 0).comp continuous_snd
        refine mem_interior.2 ⟨{u | 0 < u.2 0}, ?_, isOpen_Ioi.preimage hcont, ?_⟩
        · intro u hu
          rw [hIB, ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
          exact ⟨⟨u.1, rfl⟩, (show 0 < u.2 0 from hu).le⟩
        · change 0 < (extChartAt IB p.val.1 p.val.1).2 0
          rw [h3]
          exact h1
      rw [tangentDirections_eq_univ IB hxint]
      exact mem_univ _
    · rw [hLp]
      change G (D p (Φ v', z.2)) = w
      rw [hv']
      change G (D p z) = w
      rw [hz, hw']
  · let j : VFC.Rn n × Obs (famDim φ) I →L[ℝ]
        (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I :=
      (ContinuousLinearMap.inl ℝ (VFC.Rn n) (EuclideanSpace ℝ (Fin 1))).prodMap
        (ContinuousLinearMap.id ℝ (Obs (famDim φ) I))
    have hDj : ContinuousOn (fun p => (D p).comp j) N :=
      hDN'.clm_comp continuousOn_const
    have hopen : IsOpen (N ∩ (fun p => (D p).comp j) ⁻¹' {f | Function.Surjective f}) :=
      hDj.isOpen_inter_preimage hN isOpen_setOf_surjective
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨hp0N, ?_⟩) ?_
    · intro w
      obtain ⟨v, hv, e₀, hve⟩ := hp0 w
      have hu00 : u0.2 0 = 0 := by
        rw [hu02, icc_coord]
        split_ifs with h
        · exact le_antisymm (not_lt.1 fun h' => hint ⟨h', h⟩) x0.2.2.1
        · have : (x0.2 : ℝ) = 1 := le_antisymm x0.2.2.2 (not_lt.1 h)
          rw [this, sub_self]
      have hv2 : v.2 = 0 := by
        apply fin_one_ext
        change v.2 0 = 0
        have hvu : v ∈ tangentDirections IB u0 := by
          rw [hu0]
          exact hv
        have hv' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ s * v.2 0 := by
          refine (show ∀ᶠ s in 𝓝 (0 : ℝ), u0 + s • v ∈ range IB from hvu).mono fun s hs => ?_
          have h := (range_model _).1 hs
          change 0 ≤ u0.2 0 + s * v.2 0 at h
          rwa [hu00, zero_add] at h
        obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.1 hv'
        have h1 := h (y := d / 2) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith)
        have h2 := h (y := -(d / 2)) (by
          rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith)
        have h3 : 0 ≤ v.2 0 := nonneg_of_mul_nonneg_right h1 (by linarith)
        have h4 : v.2 0 ≤ 0 := by
          rw [neg_mul] at h2
          exact nonpos_of_mul_nonpos_right (by linarith : d / 2 * v.2 0 ≤ 0) (by linarith)
        exact le_antisymm h4 h3
      refine ⟨(v.1, e₀), ?_⟩
      change D p0 ((v.1, (0 : EuclideanSpace ℝ (Fin 1))), e₀) = w
      rw [← hv2, ← hL0]
      exact hve
    rintro p ⟨hpN, hps⟩ w
    obtain ⟨Φ, G, hLp, hG, hΦ⟩ := key' p hpN
    obtain ⟨w', hw'⟩ := hG w
    have hps' : Function.Surjective ((D p).comp j) := hps
    obtain ⟨z, hz⟩ := hps' w'
    obtain ⟨v', hv', h2⟩ := hΦ ((z.1 : VFC.Rn n), (0 : EuclideanSpace ℝ (Fin 1)))
    refine ⟨v', ?_, z.2, ?_⟩
    · have hv2 : v'.2 = 0 := h2 rfl
      have hmem : extChartAt IB p.val.1 p.val.1 ∈ range IB :=
        extChartAt_target_subset_range _ (mem_extChartAt_target _)
      refine Filter.Eventually.of_forall fun s => ?_
      refine (range_model _).2 ?_
      have h := (range_model _).1 hmem
      change 0 ≤ (extChartAt IB p.val.1 p.val.1).2 0 + s * v'.2 0
      rw [hv2]
      change 0 ≤ (extChartAt IB p.val.1 p.val.1).2 0 + s * 0
      rw [mul_zero, add_zero]
      exact h
    · rw [hLp]
      change G (D p (Φ v', z.2)) = w
      rw [hv']
      change G (D p (j z)) = w
      change (D p) (j z) = w' at hz
      rw [hz, hw']

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Open
end
