import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

structure LocalNodeChart {g n : ℕ} (F : CurveFamilyData g n) (b : F.B) (p : F.T) where
  O : Set F.T
  V : Set F.B
  radius : ℝ
  X : F.T → ℂ
  Y : F.T → ℂ
  τ : F.B → ℂ
  Z : F.B → ℂ → ℂ → F.T
  radius_pos : 0 < radius
  openO : IsOpen O
  openV : IsOpen V
  memO : p ∈ O
  memV : b ∈ V
  holX : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X O
  holY : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y O
  holτ : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω τ V
  zeroX : X p = 0
  zeroY : Y p = 0
  zeroτ : τ b = 0
  over : ∀ z ∈ O, F.F.proj z ∈ V
  radii : ∀ z ∈ O, ‖X z‖ < radius ∧ ‖Y z‖ < radius
  mult : ∀ z ∈ O, X z * Y z = τ (F.F.proj z)
  inj : ∀ z ∈ O, ∀ z' ∈ O, F.F.proj z = F.F.proj z' →
    X z = X z' → Y z = Y z' → z = z'
  node : ∀ z ∈ O, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔ X z = 0 ∧ Y z = 0)
  inverse : ∀ a ∈ V, ∀ x y : ℂ, ‖x‖ < radius → ‖y‖ < radius → x * y = τ a →
    Z a x y ∈ O ∧ F.F.proj (Z a x y) = a ∧ X (Z a x y) = x ∧ Y (Z a x y) = y
  holZ : ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g n) ω
    (fun p : (F.B × ℂ) × ℂ => Z p.1.1 p.1.2 p.2)
    {p | p.1.1 ∈ V ∧ ‖p.1.2‖ < radius ∧ ‖p.2‖ < radius ∧ p.1.2 * p.2 = τ p.1.1}

/-- For a complex differentiable map the real derivative is surjective exactly when the complex
one is. -/
private lemma raw_surjective_real_iff {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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


/-- The actual holomorphic node normal form shrunk inside any chosen neighborhood.
The inverse is the same total chart inverse evaluated on the plumbing locus. -/
theorem exists_local_node_chart :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b0 : F.B) (p : F.T),
    F.F.proj p = b0 →
    p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
    ∀ W : Set F.T, IsOpen W → p ∈ W →
      ∃ D : LocalNodeChart F b0 p, D.O ⊆ W := by
  intro g n hg F b0 p hpr0 hp W hW hpW
  obtain ⟨m, a, b, hpa, hap, hmaps, ha, has, hb, hbs, hid⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g n hg F p hp
  have h0t : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ a.target := by
    have := a.map_source hpa
    rwa [hap] at this
  have h0W : a.symm (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ W := by
    rw [← hap, a.left_inv hpa]
    exact hpW
  have hAW : IsOpen (a.target ∩ a.symm ⁻¹' W) := a.symm.isOpen_inter_preimage hW
  obtain ⟨δ, hδ, hballA⟩ := Metric.isOpen_iff.1 hAW 0 ⟨h0t,h0W⟩
  have hball : ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ⊆ a.target := fun _ hw => (hballA hw).1
  set O : Set F.T := a.source ∩ a ⁻¹' ball 0 δ with hO
  set V : Set F.B := b.source ∩ b ⁻¹' {w : ℂ × (Fin m → ℂ) | ‖w.2‖ < δ} with hV
  have hOo : IsOpen O := a.isOpen_inter_preimage isOpen_ball
  have hVo : IsOpen V := b.isOpen_inter_preimage (isOpen_lt continuous_snd.norm continuous_const)
  have hnorm : ∀ w : ℂ × ℂ × (Fin m → ℂ),
      w ∈ ball (0 : ℂ × ℂ × (Fin m → ℂ)) δ ↔ ‖w.1‖ < δ ∧ ‖w.2.1‖ < δ ∧ ‖w.2.2‖ < δ := by
    intro w
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  have hbp : b0 ∈ b.source := hpr0 ▸ hmaps hpa
  have hb0 : b b0 = 0 := by rw [← hpr0, hid p hpa, hap]; simp
  have hcoord (z : F.T) (hz : z ∈ O) : F.F.proj z ∈ V ∧
      (‖(a z).1‖ < δ ∧ ‖(a z).2.1‖ < δ) ∧ (a z).1 * (a z).2.1 = (b (F.F.proj z)).1 := by
    have hz' := (hnorm (a z)).1 hz.2
    have hi := hid z hz.1
    refine ⟨⟨hmaps hz.1, ?_⟩, ⟨hz'.1, hz'.2.1⟩, ?_⟩
    · change ‖(b (F.F.proj z)).2‖ < δ
      rw [hi]
      exact hz'.2.2
    · rw [hi]
  refine ⟨⟨O,V,δ,(fun z => (a z).1),(fun z => (a z).2.1), (fun s => (b s).1),
    (fun s x y => a.symm (x,y,(b s).2)),hδ,hOo,hVo,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · refine ⟨hpa, ?_⟩
    rw [mem_preimage, hap]
    exact mem_ball_self hδ
  · refine ⟨hbp,?_⟩
    change ‖(b b0).2‖ < δ
    rw [hb0]
    simpa using hδ
  · exact (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_left)
  · exact ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).contMDiff.comp_contMDiffOn
      (ha.mono inter_subset_left)
  · exact (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).contMDiff.comp_contMDiffOn
      (hb.mono inter_subset_left)
  · simp only [hap, Prod.fst_zero]
  · simp only [hap, Prod.snd_zero, Prod.fst_zero]
  · simp [hb0]
  · exact fun z hz => (hcoord z hz).1
  · exact fun z hz => (hcoord z hz).2.1
  · exact fun z hz => (hcoord z hz).2.2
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
    have hreal := raw_surjective_real_iff (E := TotalModel g n) (F := BaseModel g n) F.F.proj z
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
    refine ⟨⟨hza, ?_⟩, hpr, ?_, ?_⟩
    · rw [mem_preimage, haz]
      exact hvb
    · change (a (a.symm v)).1 = x
      rw [haz]
    · change (a (a.symm v)).2.1 = y
      rw [haz]
  · let J := (𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)
    let D : Set ((F.B × ℂ) × ℂ) := {q | q.1.1 ∈ V ∧ ‖q.1.2‖ < δ ∧ ‖q.2‖ < δ ∧ q.1.2*q.2 = (b q.1.1).1}
    let L : (F.B × ℂ) × ℂ → ℂ × ℂ × (Fin m → ℂ) := fun q => (q.1.2,q.2,(b q.1.1).2)
    change ContMDiffOn J 𝓘(ℂ, TotalModel g n) ω (a.symm ∘ L) D
    have hfst : ContMDiff J 𝓘(ℂ, BaseModel g n) ω (fun q : (F.B × ℂ) × ℂ => q.1.1) := contMDiff_fst.comp contMDiff_fst
    have hx : ContMDiff J 𝓘(ℂ, ℂ) ω (fun q : (F.B × ℂ) × ℂ => q.1.2) := contMDiff_snd.comp contMDiff_fst
    have hy : ContMDiff J 𝓘(ℂ, ℂ) ω (fun q : (F.B × ℂ) × ℂ => q.2) := contMDiff_snd
    have hbproj : ContMDiffOn J 𝓘(ℂ, ℂ × (Fin m → ℂ)) ω (fun q : (F.B × ℂ) × ℂ => b q.1.1) D :=
      hb.comp hfst.contMDiffOn (fun q hq => hq.1.1)
    have hs : ContMDiffOn J 𝓘(ℂ, (Fin m → ℂ)) ω (fun q : (F.B × ℂ) × ℂ => (b q.1.1).2) D :=
      (ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).contMDiff.comp_contMDiffOn hbproj
    have hL : ContMDiffOn J 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) ω L D := by
      intro q hq
      have hx' := contMDiffWithinAt_iff.mp (hx.contMDiffOn q hq)
      have hy' := contMDiffWithinAt_iff.mp (hy.contMDiffOn q hq)
      have hs' := contMDiffWithinAt_iff.mp (hs q hq)
      apply contMDiffWithinAt_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa [ContinuousWithinAt, nhds_prod_eq, L] using hx'.1.prod_mk (hy'.1.prod_mk hs'.1)
      · simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, modelWithCornersSelf_coe, Set.range_id] at hx' hy' hs' ⊢
        exact hx'.2.prod (hy'.2.prod hs'.2)
    apply has.comp hL
    intro q hq
    apply hball
    exact (hnorm _).2 ⟨hq.2.1,hq.2.2.1,hq.1.2⟩
  · intro z hz
    have hzW := (hballA hz.2).2
    change a.symm (a z) ∈ W at hzW
    rwa [a.left_inv hz.1] at hzW

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
