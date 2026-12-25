import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic

/-!
# Holomorphic coordinates `X * Y = τ` at a node of a family of curves

Deligne–Mumford (1969) §1; Gupta, arXiv:1311.4933 §2 (plumbing `x y = t`).  At a non-smooth point
of the total space of a holomorphic family of nodal curves there are holomorphic functions `X`, `Y`
on the total space and `τ` on the base with `X Y = τ ∘ proj`, such that `(X, Y)` parametrises the
nearby fibres by `{x y = τ a}` and the nodes are the points `X = Y = 0`.

The coordinates come from `nodeNormalForm` (holomorphic normal form `(x, y, s) ↦ (x y, s)`).
That theorem assumes the stable range.  Outside it the base is zero-dimensional, hence discrete,
and no real plumbing chart exists.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart

/-- Outside the stable range a family has no non-smooth point. -/
private lemma stableRange_of_node (g n : ℕ) (F : CurveFamilyData g n) (p : F.T)
    (hp : p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    stableRange g n := by
  by_contra h
  unfold stableRange at h
  have h0 : 3 * g + n - 3 = 0 := by omega
  haveI : IsEmpty (Fin (3 * g + n - 3)) := by
    rw [h0]
    exact Fin.isEmpty
  haveI : Subsingleton (BaseModel g n) := Pi.uniqueOfIsEmpty _ |>.instSubsingleton
  obtain ⟨k, a, b, hpa, _, hmaps, -⟩ := F.geom.nodes p hp
  have hpb : F.F.proj p ∈ b.source := hmaps hpa
  have hsingle : IsOpen ({F.F.proj p} : Set F.B) := by
    set e := chartAt (BaseModel g n) (F.F.proj p) with he
    have hs : e.source = {F.F.proj p} := by
      ext y
      constructor
      · intro hy
        exact e.injOn hy (mem_chart_source _ _) (Subsingleton.elim _ _)
      · rintro rfl
        exact mem_chart_source _ _
    rw [← hs]
    exact e.open_source
  have himg := b.isOpen_image_of_subset_source hsingle (singleton_subset_iff.2 hpb)
  rw [image_singleton] at himg
  exact not_isOpen_singleton (b (F.F.proj p)) himg

/-- For a complex differentiable map the real derivative is surjective exactly when the complex
one is. -/
private lemma surjective_real_iff {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) (x : M)
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) ↔
      Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x) := by
  have hc := h.hasMFDerivAt
  set L : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x with hL
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x (L.restrictScalars ℝ) := by
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      Set.range_id] at h2 ⊢
    exact h2.restrictScalars ℝ
  rw [hr.mfderiv]
  rfl

/-- **Holomorphic coordinates at a node.** -/
theorem exists_node_coordinates : ∀ (g n : ℕ) (F : CurveFamilyData g n) (p : F.T),
    p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
    ∃ (O : Set F.T) (V : Set F.B) (X Y : F.T → ℂ) (τ : F.B → ℂ) (δ : ℝ),
      IsOpen O ∧ IsOpen V ∧ p ∈ O ∧ 0 < δ ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω τ V ∧
      X p = 0 ∧ Y p = 0 ∧
      (∀ z ∈ O, F.F.proj z ∈ V ∧ ‖X z‖ < δ ∧ ‖Y z‖ < δ ∧ X z * Y z = τ (F.F.proj z)) ∧
      (∀ z ∈ O, ∀ z' ∈ O, F.F.proj z = F.F.proj z' → X z = X z' → Y z = Y z' → z = z') ∧
      (∀ z ∈ O, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔ X z = 0 ∧ Y z = 0)) ∧
      (∀ a ∈ V, ∀ x y : ℂ, ‖x‖ < δ → ‖y‖ < δ → x * y = τ a →
        ∃ z ∈ O, F.F.proj z = a ∧ X z = x ∧ Y z = y) := by
  intro g n F p hp
  obtain ⟨m, a, b, hpa, hap, hmaps, ha, has, hb, hbs, hid⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g n (stableRange_of_node g n F p hp)
      F p hp
  have h0t : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ a.target := by
    have := a.map_source hpa
    rwa [hap] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 a.open_target 0 h0t
  set O : Set F.T := a.source ∩ a ⁻¹' ball 0 δ with hO
  set V : Set F.B := b.source ∩ b ⁻¹' {w : ℂ × (Fin m → ℂ) | ‖w.2‖ < δ} with hV
  have hOo : IsOpen O := a.isOpen_inter_preimage isOpen_ball
  have hVo : IsOpen V := b.isOpen_inter_preimage (isOpen_lt continuous_snd.norm continuous_const)
  have hnorm : ∀ w : ℂ × ℂ × (Fin m → ℂ),
      w ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ↔ ‖w.1‖ < δ ∧ ‖w.2.1‖ < δ ∧ ‖w.2.2‖ < δ := by
    intro w
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  refine ⟨O, V, fun z => (a z).1, fun z => (a z).2.1, fun s => (b s).1, δ, hOo, hVo, ?_, hδ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hpa, ?_⟩
    rw [mem_preimage, hap]
    exact mem_ball_self hδ
  · exact (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_left)
  · exact ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_left)
  · exact (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).contMDiff.comp_contMDiffOn
      (hb.mono inter_subset_left)
  · simp only [hap, Prod.fst_zero]
  · simp only [hap, Prod.snd_zero, Prod.fst_zero]
  · intro z hz
    have hz' := (hnorm (a z)).1 hz.2
    have hi := hid z hz.1
    refine ⟨⟨hmaps hz.1, ?_⟩, hz'.1, hz'.2.1, ?_⟩
    · change ‖(b (F.F.proj z)).2‖ < δ
      rw [hi]
      exact hz'.2.2
    · change (a z).1 * (a z).2.1 = (b (F.F.proj z)).1
      rw [hi]
  · intro z hz z' hz' hpr hX hY
    have h2 : (a z).2.2 = (a z').2.2 := by
      have h1 := congrArg b hpr
      rw [hid z hz.1, hid z' hz'.1] at h1
      exact (Prod.ext_iff.1 h1).2
    exact a.injOn hz.1 hz'.1 (Prod.ext hX (Prod.ext hY h2))
  · intro z hz
    have hza : z ∈ a.source := hz.1
    have hzb : F.F.proj z ∈ b.source := hmaps hza
    letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
    letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
    have hω : (1 : WithTop ℕ∞) ≤ ω := le_top
    have hae : a.MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) :=
      ⟨ha.mdifferentiableOn hω, has.mdifferentiableOn hω⟩
    have hbe : b.MDifferentiable 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin m → ℂ)) :=
      ⟨hb.mdifferentiableOn hω, hbs.mdifferentiableOn hω⟩
    set M : ℂ × ℂ × (Fin m → ℂ) → ℂ × (Fin m → ℂ) := fun w => (w.1 * w.2.1, w.2.2) with hM
    set DM : (ℂ × ℂ × (Fin m → ℂ)) →L[ℂ] (ℂ × (Fin m → ℂ)) :=
      (((a z).1 • ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) +
        (a z).2.1 • ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).prod
        ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ))))) with hDM
    have hMd : HasFDerivAt M DM (a z) := by
      have h1 : HasFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))) (a z) :=
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.2.1)
          ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) (a z) :=
        ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).hasFDerivAt
      have h3 : HasFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.2.2)
          ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
            (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) (a z) :=
        ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).hasFDerivAt
      exact (h1.mul h2).prod h3
    have hMm : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin m → ℂ)) M (a z) :=
      hMd.differentiableAt.mdifferentiableAt
    have haz : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) a z :=
      hae.mdifferentiableAt hza
    have hMt : M (a z) ∈ b.target := by
      have h1 := b.map_source hzb
      rwa [hid z hza] at h1
    have hbs' : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) b.symm (M (a z)) :=
      hbe.mdifferentiableAt_symm hMt
    have heq : F.F.proj =ᶠ[𝓝 z] (b.symm ∘ M) ∘ a := by
      filter_upwards [a.open_source.mem_nhds hza] with y hy
      have h1 : b (F.F.proj y) = M (a y) := hid y hy
      change F.F.proj y = b.symm (M (a y))
      rw [← h1, b.left_inv (hmaps hy)]
    have hder : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z =
        (mfderiv 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) b.symm (M (a z))).comp
          ((mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin m → ℂ)) M (a z)).comp
            (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) a z)) := by
      rw [heq.mfderiv_eq, mfderiv_comp z (hbs'.comp _ hMm) haz, mfderiv_comp (a z) hbs' hMm]
      rfl
    have hMfd : mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin m → ℂ)) M (a z) = DM := by
      rw [mfderiv_eq_fderiv]
      exact hMd.fderiv
    have hsurj : Function.Surjective
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z) ↔
        Function.Surjective DM := by
      rw [hder, ← hMfd]
      have h1 := hbe.symm.mfderiv_bijective (x := M (a z)) hMt
      have h2 := hae.mfderiv_bijective hza
      constructor
      · intro h w
        obtain ⟨v, hv⟩ := h (mfderiv 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) b.symm
          (M (a z)) w)
        exact ⟨_, h1.1 hv⟩
      · intro h
        exact h1.2.comp (h.comp h2.2)
    have hreal := surjective_real_iff (E := TotalModel g n) (F := BaseModel g n) F.F.proj z
      (F.hol.mdifferentiableAt hω)
    have hmodel : Function.Surjective DM ↔ ¬ ((a z).1 = 0 ∧ (a z).2.1 = 0) := by
      have hDMa : ∀ w : ℂ × ℂ × (Fin m → ℂ),
          DM w = ((a z).1 * w.2.1 + (a z).2.1 * w.1, w.2.2) := fun w => rfl
      constructor
      · rintro h ⟨hx, hy⟩
        obtain ⟨w, hw⟩ := h (1, 0)
        rw [hDMa, hx, hy] at hw
        have h1 := congrArg Prod.fst hw
        simp at h1
      · intro h w
        by_cases hx : (a z).1 = 0
        · have hy : (a z).2.1 ≠ 0 := fun hy => h ⟨hx, hy⟩
          refine ⟨(w.1 / (a z).2.1, 0, w.2), ?_⟩
          rw [hDMa]
          refine Prod.ext ?_ rfl
          dsimp only
          rw [mul_zero, zero_add, mul_div_cancel₀ _ hy]
        · refine ⟨(0, w.1 / (a z).1, w.2), ?_⟩
          rw [hDMa]
          refine Prod.ext ?_ rfl
          dsimp only
          rw [mul_zero, add_zero, mul_div_cancel₀ _ hx]
    change ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj z) ↔ _
    rw [hreal, hsurj, hmodel, not_not]
  · intro s hs x y hx hy hxy
    set v : ℂ × ℂ × (Fin m → ℂ) := (x, y, (b s).2) with hv
    have hvb : v ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ := (hnorm v).2 ⟨hx, hy, hs.2⟩
    have hvt : v ∈ a.target := hball hvb
    have hza : a.symm v ∈ a.source := a.map_target hvt
    have haz : a (a.symm v) = v := a.right_inv hvt
    have hpr : F.F.proj (a.symm v) = s := by
      refine b.injOn (hmaps hza) hs.1 ?_
      rw [hid _ hza, haz]
      exact Prod.ext hxy rfl
    refine ⟨a.symm v, ⟨hza, ?_⟩, hpr, ?_, ?_⟩
    · rw [mem_preimage, haz]
      exact hvb
    · change (a (a.symm v)).1 = x
      rw [haz]
    · change (a (a.symm v)).2.1 = y
      rw [haz]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NodeChart

end
