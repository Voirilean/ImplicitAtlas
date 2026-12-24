import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.ProductCharts.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniqueness.Taylor
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniqueness.Field

/-!
# Germ uniqueness of local classifying maps over a Kodaira–Spencer injective smooth fibre

Two local classifying maps of a family into a family which is Kodaira–Spencer injective at a
node-free fibre agree near the central point (Arbarello–Cornalba–Griffiths, *Geometry of Algebraic
Curves* II, Ch. XI, universality of Kuranishi families; Deligne–Mumford 1969, §1).

The proof is an induction on the Taylor order in the base.  The leading coefficients of the
difference of the two lifts glue to a holomorphic lift of the leading coefficient of the difference
of the two base maps, so the latter vanishes; then the former is a vertical vector field vanishing
at the marks, hence zero by stability.
-/

noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

namespace Uniq

section Analytic

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

theorem analyticAt_of_contMDiffAt {f : E → G} {x : E}
    (h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, G) ω f x) : AnalyticAt ℂ f x :=
  (contMDiffAt_iff_contDiffAt.mp h).analyticAt

theorem analyticAt_of_contMDiffAt_prod {f : E × E' → G} {x : E × E'}
    (h : ContMDiffAt (𝓘(ℂ, E).prod 𝓘(ℂ, E')) 𝓘(ℂ, G) ω f x) : AnalyticAt ℂ f x := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact analyticAt_of_contMDiffAt h

theorem contMDiffAt_of_analyticAt {f : E → G} {x : E} (h : AnalyticAt ℂ f x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, G) ω f x :=
  contMDiffAt_iff_contDiffAt.mpr h.contDiffAt

omit [CompleteSpace G] in
theorem mfderiv_eq_chart {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace G N] {f : M → N} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, G) f x) :
    (show E →L[ℂ] G from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, G) f x)
      = fderiv ℂ (fun w => chartAt G (f x) (f ((chartAt E x).symm w))) (chartAt E x x) := by
  have e := h.mfderiv
  simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, fderivWithin_univ] at e
  exact e

end Analytic

section Diffeo

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace N]
  [ChartedSpace ℂ N] (f : M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N)

theorem mfderiv_symm_diffeo (x : M) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f.symm (f x)
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x v)) = v := by
  have h := mfderiv_comp x (f.symm.contMDiff.mdifferentiableAt le_top (x := f x))
    (f.contMDiff.mdifferentiableAt le_top (x := x))
  have e : (f.symm ∘ f) = id := funext fun y => f.symm_apply_apply y
  rw [e, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

theorem mfderiv_diffeo_symm (x : M) (w : ℂ) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x
      (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f.symm (f x) w)) = w := by
  have hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (f.symm (f x)) :=
    f.contMDiff.mdifferentiableAt le_top
  have h := mfderiv_comp (f x) hf (f.symm.contMDiff.mdifferentiableAt le_top (x := f x))
  have e : (f ∘ f.symm) = id := funext fun y => f.apply_symm_apply y
  rw [e, mfderiv_id] at h
  have h2 := DFunLike.congr_fun h w
  rw [f.symm_apply_apply] at h2
  exact h2.symm

end Diffeo

variable {g n : ℕ} {F Q : CurveFamilyData g n} {b : F.B} {c : Q.B}
  {e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val}

theorem classification_mark (L : LocalClassification F Q b c e) {a : Q.B} (ha : a ∈ L.U)
    (i : Fin n) : L.u (Q.F.mark i a) = F.F.mark i (L.f a) := by
  obtain ⟨ι, hι⟩ := L.fibre a ha
  have h := hι ((Q.obj a).val.mark i)
  rw [Q.mark a i, ι.hom_mark i, F.mark (L.f a) i] at h
  exact h

theorem classification_central (L₁ L₂ : LocalClassification F Q b c e) (q : Q.T)
    (hq : Q.F.proj q = c) : L₂.u q = L₁.u q ∧ F.F.proj (L₁.u q) = b := by
  obtain ⟨y, hy⟩ := (Q.realise c).surjective ⟨q, hq⟩
  have h1 : (Q.realise c (e.hom (e.hom.symm y))).val = q := by
    rw [Equiv.apply_symm_apply, hy]
  have h2 := L₁.central (e.hom.symm y)
  have h3 := L₂.central (e.hom.symm y)
  rw [h1] at h2 h3
  refine ⟨h3.trans h2.symm, ?_⟩
  rw [h2]
  exact (F.realise b (e.hom.symm y)).property

theorem classification_nodes (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)
    (h : (F.obj b).val.curve.nodes = ∅) : (Q.obj c).val.curve.nodes = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  intro hy
  have h1 := (e.mem_nodes_iff (e.hom.symm y)).mp (by rwa [Equiv.apply_symm_apply])
  rw [h] at h1
  exact h1

end Uniq

open Uniq

set_option maxHeartbeats 1600000 in
/-- Germ uniqueness of local classifying maps. -/
theorem classification_germ_unique :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B,
        IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V) := by
  intro g n hg F b hnodes hKS Q c e L₁ L₂
  classical
  letI := Q.geom.base_hausdorff
  letI := Q.geom.total_hausdorff
  letI := F.geom.total_hausdorff
  have hQn := classification_nodes e hnodes
  let cQ := chartAt (BaseModel g n) c
  let κb := chartAt (BaseModel g n) b
  obtain ⟨s₀, hs₀⟩ : ∃ s, s = cQ c := ⟨_, rfl⟩
  have hs₀t : s₀ ∈ cQ.target := hs₀ ▸ cQ.map_source (mem_chart_source _ c)
  have hcs₀ : cQ.symm s₀ = c := hs₀ ▸ cQ.left_inv (mem_chart_source _ c)
  have hbs : b ∈ κb.source := mem_chart_source _ b
  obtain ⟨H₁, hH₁⟩ : ∃ H : BaseModel g n → BaseModel g n, ∀ σ, H σ = κb (L₁.f (cQ.symm σ)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H : BaseModel g n → BaseModel g n, ∀ σ, H σ = κb (L₂.f (cQ.symm σ)) :=
    ⟨_, fun _ => rfl⟩
  -- the base disc
  have hbase : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ σ ∈ ball s₀ r₀, σ ∈ cQ.target ∧
      (cQ.symm σ ∈ L₁.U ∧ L₁.f (cQ.symm σ) ∈ κb.source) ∧
      (cQ.symm σ ∈ L₂.U ∧ L₂.f (cQ.symm σ) ∈ κb.source) := by
    have h1 : IsOpen (L₁.U ∩ L₁.f ⁻¹' κb.source) :=
      L₁.holBase.continuousOn.isOpen_inter_preimage L₁.isOpen κb.open_source
    have h2 : IsOpen (L₂.U ∩ L₂.f ⁻¹' κb.source) :=
      L₂.holBase.continuousOn.isOpen_inter_preimage L₂.isOpen κb.open_source
    have ho := cQ.isOpen_inter_preimage_symm (h1.inter h2)
    have hmem : s₀ ∈ cQ.target ∩ cQ.symm ⁻¹'
        ((L₁.U ∩ L₁.f ⁻¹' κb.source) ∩ (L₂.U ∩ L₂.f ⁻¹' κb.source)) := by
      refine ⟨hs₀t, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show cQ.symm s₀ ∈ L₁.U
        rw [hcs₀]; exact L₁.mem
      · show L₁.f (cQ.symm s₀) ∈ κb.source
        rw [hcs₀, L₁.base_eq]; exact hbs
      · show cQ.symm s₀ ∈ L₂.U
        rw [hcs₀]; exact L₂.mem
      · show L₂.f (cQ.symm s₀) ∈ κb.source
        rw [hcs₀, L₂.base_eq]; exact hbs
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp ho s₀ hmem
    exact ⟨r₀, hr₀, fun σ hσ => ⟨(hsub hσ).1, (hsub hσ).2.1, (hsub hσ).2.2⟩⟩
  obtain ⟨r₀, hr₀, hr₀U⟩ := hbase
  have hHan₁ : ∀ σ ∈ ball s₀ r₀, AnalyticAt ℂ H₁ σ := by
    intro σ hσ
    have h := hr₀U σ hσ
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
        (fun s => κb (L₁.f (cQ.symm s))) σ :=
      ((contMDiffOn_chart (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := b)).contMDiffAt
        (κb.open_source.mem_nhds h.2.1.2)).comp σ
        ((L₁.holBase.contMDiffAt (L₁.isOpen.mem_nhds h.2.1.1)).comp σ
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := c)).contMDiffAt
            (cQ.open_target.mem_nhds h.1)))
    rw [show H₁ = fun s => κb (L₁.f (cQ.symm s)) from funext hH₁]
    exact analyticAt_of_contMDiffAt h1
  have hHan₂ : ∀ σ ∈ ball s₀ r₀, AnalyticAt ℂ H₂ σ := by
    intro σ hσ
    have h := hr₀U σ hσ
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω
        (fun s => κb (L₂.f (cQ.symm s))) σ :=
      ((contMDiffOn_chart (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := b)).contMDiffAt
        (κb.open_source.mem_nhds h.2.2.2)).comp σ
        ((L₂.holBase.contMDiffAt (L₂.isOpen.mem_nhds h.2.2.1)).comp σ
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := c)).contMDiffAt
            (cQ.open_target.mem_nhds h.1)))
    rw [show H₂ = fun s => κb (L₂.f (cQ.symm s)) from funext hH₂]
    exact analyticAt_of_contMDiffAt h1
  -- product charts along the central fibre
  let Y := {y : Q.T // Q.F.proj y = c}
  let κ : Y → PartialHomeomorph F.T (TotalModel g n) := fun y =>
    chartAt (TotalModel g n) (L₁.u y.1)
  have hloc : ∀ y : Y, ∃ (r : ℝ) (W : Set Q.T) (φ : Q.T → ℂ) (ψ : ℂ → Q.B → Q.T),
      0 < r ∧ r ≤ r₀ ∧ IsOpen W ∧ y.1 ∈ W ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      (∀ q ∈ W, ψ (φ q) (Q.F.proj q) = q) ∧ φ y.1 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ σ ∈ ball s₀ r, Q.F.proj (ψ z (cQ.symm σ)) = cQ.symm σ) ∧
      (∀ i, Q.F.mark i c = y.1 → ∀ σ ∈ ball s₀ r,
        ψ 0 (cQ.symm σ) = Q.F.mark i (cQ.symm σ)) ∧
      ContinuousOn (fun p : ℂ × BaseModel g n => ψ p.1 (cQ.symm p.2)) (ball 0 r ×ˢ ball s₀ r) ∧
      (∀ z ∈ ball (0 : ℂ) r, ∀ σ ∈ ball s₀ r,
        L₁.u (ψ z (cQ.symm σ)) ∈ (κ y).source ∧ L₂.u (ψ z (cQ.symm σ)) ∈ (κ y).source) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × BaseModel g n => κ y (L₁.u (ψ p.1 (cQ.symm p.2))))
        (ball 0 r ×ˢ ball s₀ r) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × BaseModel g n => κ y (L₂.u (ψ p.1 (cQ.symm p.2))))
        (ball 0 r ×ˢ ball s₀ r) := by
    intro y
    obtain ⟨r₁, V, W, φ, ψ, hr₁, hVo, hcV, hWo, hyW, _, hφ, hψ, hsec, hback0, hφy, hmk, _⟩ :=
      exists_product_chart g n hg Q c hQn y.1 y.2
    have hback : ∀ q ∈ W, ψ (φ q) (Q.F.proj q) = q := fun q hq => (hback0 q hq).2
    obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℂ × BaseModel g n → Q.T, ∀ p, Θ p = ψ p.1 (cQ.symm p.2) :=
      ⟨_, fun _ => rfl⟩
    let Ω₁ : Set (ℂ × BaseModel g n) := ball 0 r₁ ×ˢ (ball s₀ r₀ ∩ (cQ.target ∩ cQ.symm ⁻¹' V))
    have hΩ₁ : IsOpen Ω₁ :=
      isOpen_ball.prod (isOpen_ball.inter (cQ.isOpen_inter_preimage_symm hVo))
    have hΘ : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω Θ Ω₁ := by
      have h1 : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
          (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
          (fun p : ℂ × BaseModel g n => (p.1, cQ.symm p.2)) Ω₁ :=
        contMDiff_fst.contMDiffOn.prod_mk
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := c)).comp
            contMDiff_snd.contMDiffOn (fun p hp => hp.2.2.1))
      rw [show Θ = fun p => ψ p.1 (cQ.symm p.2) from funext hΘdef]
      exact hψ.comp h1 (fun p hp => ⟨hp.1, hp.2.2.2⟩)
    let O : Set Q.T := (Q.F.proj ⁻¹' L₁.U ∩ L₁.u ⁻¹' (κ y).source) ∩
      (Q.F.proj ⁻¹' L₂.U ∩ L₂.u ⁻¹' (κ y).source)
    have hO : IsOpen O :=
      (L₁.holTotal.continuousOn.isOpen_inter_preimage (L₁.isOpen.preimage Q.hol.continuous)
        (κ y).open_source).inter
      (L₂.holTotal.continuousOn.isOpen_inter_preimage (L₂.isOpen.preimage Q.hol.continuous)
        (κ y).open_source)
    have hΩ : IsOpen (Ω₁ ∩ Θ ⁻¹' O) := hΘ.continuousOn.isOpen_inter_preimage hΩ₁ hO
    have hψ0 : ψ 0 c = y.1 := by
      have h := hback y.1 hyW
      rwa [hφy, y.2] at h
    have h0 : ((0 : ℂ), s₀) ∈ Ω₁ ∩ Θ ⁻¹' O := by
      have hΘ0 : Θ (0, s₀) = y.1 := by rw [hΘdef]; show ψ 0 (cQ.symm s₀) = y.1; rw [hcs₀, hψ0]
      have hcen := classification_central L₁ L₂ y.1 y.2
      refine ⟨⟨mem_ball_self hr₁, mem_ball_self hr₀, hs₀t, ?_⟩, ?_⟩
      · show cQ.symm s₀ ∈ V
        rw [hcs₀]; exact hcV
      · show Θ (0, s₀) ∈ O
        rw [hΘ0]
        refine ⟨⟨?_, mem_chart_source _ _⟩, ⟨?_, ?_⟩⟩
        · show Q.F.proj y.1 ∈ L₁.U
          rw [y.2]; exact L₁.mem
        · show Q.F.proj y.1 ∈ L₂.U
          rw [y.2]; exact L₂.mem
        · show L₂.u y.1 ∈ (κ y).source
          rw [hcen.1]; exact mem_chart_source _ _
    obtain ⟨r₂, hr₂, hsub⟩ := Metric.isOpen_iff.mp hΩ _ h0
    have hbox : ∀ z ∈ ball (0 : ℂ) (min r₂ r₀), ∀ σ ∈ ball s₀ (min r₂ r₀),
        (z, σ) ∈ Ω₁ ∩ Θ ⁻¹' O := by
      intro z hz σ hσ
      apply hsub
      rw [← ball_prod_same]
      exact ⟨ball_subset_ball (min_le_left _ _) hz, ball_subset_ball (min_le_left _ _) hσ⟩
    have hr : 0 < min r₂ r₀ := lt_min hr₂ hr₀
    have han : ∀ (L : LocalClassification F Q b c e),
        (∀ q ∈ O, Q.F.proj q ∈ L.U ∧ L.u q ∈ (κ y).source) →
        AnalyticOnNhd ℂ (fun p : ℂ × BaseModel g n => κ y (L.u (ψ p.1 (cQ.symm p.2))))
          (ball 0 (min r₂ r₀) ×ˢ ball s₀ (min r₂ r₀)) := by
      intro L hL p hp
      have hp' := hbox p.1 hp.1 p.2 hp.2
      have hq := hL _ hp'.2
      have h1 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p => κ y (L.u (Θ p))) p :=
        ((contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (n := ω) (x := L₁.u y.1)).contMDiffAt
          ((κ y).open_source.mem_nhds hq.2)).comp p
          ((L.holTotal.contMDiffAt ((L.isOpen.preimage Q.hol.continuous).mem_nhds hq.1)).comp p
            (hΘ.contMDiffAt (hΩ₁.mem_nhds hp'.1)))
      rw [show (fun p : ℂ × BaseModel g n => κ y (L.u (ψ p.1 (cQ.symm p.2))))
        = fun p => κ y (L.u (Θ p)) from funext fun p => by rw [hΘdef]]
      exact analyticAt_of_contMDiffAt_prod h1
    refine ⟨min r₂ r₀, W, φ, ψ, hr, min_le_right _ _, hWo, hyW, hφ, hback, hφy, ?_, ?_, ?_, ?_,
      han L₁ (fun q hq => hq.1), han L₂ (fun q hq => hq.2)⟩
    · intro z hz σ hσ
      have h := hbox z hz σ hσ
      exact (hsec z h.1.1 (cQ.symm σ) h.1.2.2.2).2.1
    · intro i hi σ hσ
      have h := hbox 0 (mem_ball_self hr) σ hσ
      exact hmk i hi (cQ.symm σ) h.1.2.2.2
    · have h := hΘ.continuousOn.mono
        (show ball (0 : ℂ) (min r₂ r₀) ×ˢ ball s₀ (min r₂ r₀) ⊆ Ω₁ from
          fun p hp => (hbox p.1 hp.1 p.2 hp.2).1)
      exact h.congr fun p _ => (hΘdef p).symm
    · intro z hz σ hσ
      have h := (hbox z hz σ hσ).2
      have h' : Θ (z, σ) ∈ O := h
      rw [hΘdef] at h'
      exact ⟨h'.1.2, h'.2.2⟩
  choose r W φ ψ hr hrle hWo hyW hφ hback hφ0 hproj hmk hΘc hsrc hGan₁ hGan₂ using hloc
  obtain ⟨G₁, hG₁⟩ : ∃ G : Y → ℂ × BaseModel g n → TotalModel g n,
      ∀ y p, G y p = κ y (L₁.u (ψ y p.1 (cQ.symm p.2))) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G : Y → ℂ × BaseModel g n → TotalModel g n,
      ∀ y p, G y p = κ y (L₂.u (ψ y p.1 (cQ.symm p.2))) := ⟨_, fun _ _ => rfl⟩
  have hGa₁ : ∀ y, AnalyticOnNhd ℂ (G₁ y) (ball 0 (r y) ×ˢ ball s₀ (r y)) := fun y => by
    rw [show G₁ y = _ from funext (hG₁ y)]; exact hGan₁ y
  have hGa₂ : ∀ y, AnalyticOnNhd ℂ (G₂ y) (ball 0 (r y) ×ˢ ball s₀ (r y)) := fun y => by
    rw [show G₂ y = _ from funext (hG₂ y)]; exact hGan₂ y
  have hψ0 : ∀ y : Y, ψ y 0 c = y.1 := fun y => by
    have h := hback y y.1 (hyW y)
    rwa [hφ0, y.2] at h
  have hmemr₀ : ∀ y, ∀ σ ∈ ball s₀ (r y), σ ∈ ball s₀ r₀ := fun y σ hσ =>
    ball_subset_ball (hrle y) hσ
  -- the induction on the Taylor order
  have key : ∀ (a : BaseModel g n) (m : ℕ),
      iteratedDeriv m (fun τ : ℂ => H₁ (s₀ + τ • a) - H₂ (s₀ + τ • a)) 0 = 0 ∧
      ∀ y : Y, ∀ z ∈ ball (0 : ℂ) (r y),
        iteratedDeriv m (fun τ : ℂ => G₁ y (z, s₀ + τ • a) - G₂ y (z, s₀ + τ • a)) 0 = 0 := by
    intro a m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
    obtain ⟨στ, hστ⟩ : ∃ f : ℂ → BaseModel g n, ∀ τ, f τ = s₀ + τ • a := ⟨_, fun _ => rfl⟩
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : Y → ℂ × ℂ → TotalModel g n,
        ∀ y q, Δ y q = G₁ y (q.1, στ q.2) - G₂ y (q.1, στ q.2) := ⟨_, fun _ _ => rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : ℂ → BaseModel g n, ∀ τ, h τ = H₁ (στ τ) - H₂ (στ τ) :=
      ⟨_, fun _ => rfl⟩
    let ρ : Y → ℝ := fun y => r y / (‖a‖ + 1)
    have ha1 : (0 : ℝ) < ‖a‖ + 1 := by positivity
    have hρ : ∀ y, 0 < ρ y := fun y => div_pos (hr y) ha1
    have hστ0 : στ 0 = s₀ := by rw [hστ, zero_smul, add_zero]
    have hστan : ∀ τ, AnalyticAt ℂ στ τ := fun τ => by
      rw [show στ = fun τ => s₀ + τ • a from funext hστ]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hστt : Tendsto στ (𝓝[≠] 0) (𝓝 s₀) :=
      hστ0 ▸ (hστan 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hστmem : ∀ y, ∀ τ ∈ ball (0 : ℂ) (ρ y), στ τ ∈ ball s₀ (r y) := by
      intro y τ hτ
      rw [mem_ball_zero_iff] at hτ
      rw [mem_ball, dist_eq_norm, hστ, add_sub_cancel_left, norm_smul]
      calc ‖τ‖ * ‖a‖ ≤ ‖τ‖ * (‖a‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < r y / (‖a‖ + 1) * (‖a‖ + 1) := mul_lt_mul_of_pos_right hτ ha1
        _ = r y := div_mul_cancel₀ _ ha1.ne'
    have hΔan : ∀ y, AnalyticOnNhd ℂ (Δ y) (ball 0 (r y) ×ˢ ball 0 (ρ y)) := by
      intro y q hq
      rw [show Δ y = fun q => G₁ y (q.1, στ q.2) - G₂ y (q.1, στ q.2) from funext (hΔ y)]
      have hσ : AnalyticAt ℂ (fun q : ℂ × ℂ => στ q.2) q :=
        (hστan q.2).comp_of_eq analyticAt_snd rfl
      have c1 : AnalyticAt ℂ (fun q : ℂ × ℂ => G₁ y (q.1, στ q.2)) q :=
        (hGa₁ y (q.1, στ q.2) ⟨hq.1, hστmem y _ hq.2⟩).comp₂ analyticAt_fst hσ
      have c2 : AnalyticAt ℂ (fun q : ℂ × ℂ => G₂ y (q.1, στ q.2)) q :=
        (hGa₂ y (q.1, στ q.2) ⟨hq.1, hστmem y _ hq.2⟩).comp₂ analyticAt_fst hσ
      exact c1.sub c2
    have hΔ0 : ∀ y, ∀ z ∈ ball (0 : ℂ) (r y), ∀ k < m,
        iteratedDeriv k (fun τ => Δ y (z, τ)) 0 = 0 := by
      intro y z hz k hk
      rw [show (fun τ => Δ y (z, τ)) = fun τ => G₁ y (z, s₀ + τ • a) - G₂ y (z, s₀ + τ • a) from
        funext fun τ => by rw [hΔ, hστ]]
      exact (IH k hk).2 y z hz
    have hhan : AnalyticAt ℂ h 0 := by
      have hs : στ 0 ∈ ball s₀ r₀ := by rw [hστ0]; exact mem_ball_self hr₀
      rw [show h = fun τ => H₁ (στ τ) - H₂ (στ τ) from funext hh]
      exact ((hHan₁ _ hs).comp (hστan 0)).sub ((hHan₂ _ hs).comp (hστan 0))
    have hh0 : ∀ k < m, iteratedDeriv k h 0 = 0 := by
      intro k hk
      rw [show h = fun τ => H₁ (s₀ + τ • a) - H₂ (s₀ + τ • a) from
        funext fun τ => by rw [hh, hστ]]
      exact (IH k hk).1
    obtain ⟨w, hw⟩ : ∃ w : BaseModel g n, w = lead m h := ⟨_, rfl⟩
    have hwt : Tendsto (fun τ : ℂ => (τ ^ m)⁻¹ • h τ) (𝓝[≠] 0) (𝓝 w) :=
      hw ▸ tendsto_lead m h hhan hh0
    obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Y → TotalModel g n, ∀ y, Ξ y = lead m (fun τ => Δ y (0, τ)) :=
      ⟨_, fun _ => rfl⟩
    have hΞt : ∀ y, Tendsto (fun τ : ℂ => (τ ^ m)⁻¹ • Δ y (0, τ)) (𝓝[≠] 0) (𝓝 (Ξ y)) := by
      intro y
      rw [hΞ]
      exact tendsto_lead m _ (analyticAt_section (hΔan y) (mem_ball_self (hr y))
        (mem_ball_self (hρ y))) (hΔ0 y 0 (mem_ball_self (hr y)))
    -- continuity of `G` at the central point
    have hGt : ∀ (y : Y) (G : ℂ × BaseModel g n → TotalModel g n),
        AnalyticOnNhd ℂ G (ball 0 (r y) ×ˢ ball s₀ (r y)) → ∀ (z' : ℂ → ℂ),
        Tendsto z' (𝓝[≠] 0) (𝓝 0) →
        Tendsto (fun τ => G (z' τ, στ τ)) (𝓝[≠] 0) (𝓝 (G (0, s₀))) := by
      intro y G hG z' hz'
      exact (hG (0, s₀) ⟨mem_ball_self (hr y), mem_ball_self (hr y)⟩).continuousAt.tendsto.comp
        (hz'.prod_mk_nhds hστt)
    have hG0 : ∀ y : Y, G₁ y (0, s₀) = κ y (L₁.u y.1) ∧ G₂ y (0, s₀) = κ y (L₁.u y.1) := by
      intro y
      have h1 : ψ y 0 (cQ.symm s₀) = y.1 := by rw [hcs₀]; exact hψ0 y
      refine ⟨by rw [hG₁]; show κ y (L₁.u (ψ y 0 (cQ.symm s₀))) = _; rw [h1], ?_⟩
      rw [hG₂]
      show κ y (L₂.u (ψ y 0 (cQ.symm s₀))) = _
      rw [h1, (classification_central L₁ L₂ y.1 y.2).1]
    -- change of product chart
    have htr : ∀ (x y : Y), ∀ z ∈ ball (0 : ℂ) (r x), ψ x z c = y.1 →
        lead m (fun τ => Δ x (z, τ))
          = fderiv ℂ (fun v => κ x ((κ y).symm v)) (κ y (L₁.u y.1)) (Ξ y) := by
      intro x y z hz hxy
      obtain ⟨γ, hγ⟩ : ∃ γ : ℂ → Q.T, ∀ τ, γ τ = ψ x z (cQ.symm (στ τ)) := ⟨_, fun _ => rfl⟩
      have hγt : Tendsto γ (𝓝[≠] 0) (𝓝 y.1) := by
        have hmem : (z, s₀) ∈ ball (0 : ℂ) (r x) ×ˢ ball s₀ (r x) := ⟨hz, mem_ball_self (hr x)⟩
        have h1 := (hΘc x).continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)
        have h2 : Tendsto (fun τ => ψ x z (cQ.symm (στ τ))) (𝓝[≠] 0)
            (𝓝 (ψ x z (cQ.symm s₀))) :=
          h1.tendsto.comp (tendsto_const_nhds.prod_mk_nhds hστt)
        rw [hcs₀, hxy] at h2
        exact h2.congr fun τ => (hγ τ).symm
      obtain ⟨z', hz'⟩ : ∃ z' : ℂ → ℂ, ∀ τ, z' τ = φ y (γ τ) := ⟨_, fun _ => rfl⟩
      have hz't : Tendsto z' (𝓝[≠] 0) (𝓝 0) := by
        have h1 := ((hφ y).continuousOn.continuousAt ((hWo y).mem_nhds (hyW y))).tendsto.comp hγt
        rw [hφ0] at h1
        exact h1.congr fun τ => (hz' τ).symm
      have hX : ∀ G : ℂ × BaseModel g n → TotalModel g n,
          AnalyticOnNhd ℂ G (ball 0 (r y) ×ˢ ball s₀ (r y)) →
          G (0, s₀) = κ y (L₁.u y.1) →
          Tendsto (fun τ => G (z' τ, στ τ)) (𝓝[≠] 0) (𝓝 (κ y (L₁.u y.1))) :=
        fun G hG h0 => h0 ▸ hGt y G hG z' hz't
      have hdiff : Tendsto (fun τ : ℂ => (τ ^ m)⁻¹ • (G₁ y (z' τ, στ τ) - G₂ y (z' τ, στ τ)))
          (𝓝[≠] 0) (𝓝 (Ξ y)) := by
        have h1 := tendsto_lead_moving (hρ y) (hΔan y) m (hΔ0 y) (mem_ball_self (hr y)) z' hz't
        rw [← hΞ] at h1
        exact h1.congr fun τ => by rw [hΔ]
      have hxsrc : L₁.u y.1 ∈ (κ x).source := by
        have h1 := (hsrc x z hz s₀ (mem_ball_self (hr x))).1
        rwa [hcs₀, hxy] at h1
      have hytgt : κ y (L₁.u y.1) ∈ (κ y).target := (κ y).map_source (mem_chart_source _ _)
      have hyinv : (κ y).symm (κ y (L₁.u y.1)) = L₁.u y.1 := (κ y).left_inv (mem_chart_source _ _)
      have hT : AnalyticAt ℂ (fun v => κ x ((κ y).symm v)) (κ y (L₁.u y.1)) := by
        refine analyticAt_of_contMDiffAt ?_
        refine ContMDiffAt.comp (I' := 𝓘(ℂ, TotalModel g n)) _ ?_
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, TotalModel g n)) (n := ω)
            (x := L₁.u y.1)).contMDiffAt ((κ y).open_target.mem_nhds hytgt))
        refine (contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (n := ω)
          (x := L₁.u x.1)).contMDiffAt ((κ x).open_source.mem_nhds ?_)
        show (κ y).symm (κ y (L₁.u y.1)) ∈ (κ x).source
        rw [hyinv]; exact hxsrc
      have hlim := tendsto_smul_sub_of_strict hT.hasStrictFDerivAt (fun τ : ℂ => (τ ^ m)⁻¹)
        (fun τ => G₁ y (z' τ, στ τ)) (fun τ => G₂ y (z' τ, στ τ))
        (hX _ (hGa₁ y) (hG0 y).1) (hX _ (hGa₂ y) (hG0 y).2) hdiff
      have hlead := tendsto_lead m (fun τ => Δ x (z, τ))
        (analyticAt_section (hΔan x) hz (mem_ball_self (hρ x))) (hΔ0 x z hz)
      refine tendsto_nhds_unique hlead (hlim.congr' ?_)
      have e1 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), γ τ ∈ W y :=
        hγt.eventually ((hWo y).mem_nhds (hyW y))
      have e2 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), στ τ ∈ ball s₀ (r x) :=
        hστt.eventually (ball_mem_nhds _ (hr x))
      have e3 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), στ τ ∈ ball s₀ (r y) :=
        hστt.eventually (ball_mem_nhds _ (hr y))
      have e4 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), z' τ ∈ ball (0 : ℂ) (r y) :=
        hz't.eventually (ball_mem_nhds _ (hr y))
      filter_upwards [e1, e2, e3, e4] with τ h1 h2 h3 h4
      have hpr : Q.F.proj (γ τ) = cQ.symm (στ τ) := by
        rw [hγ]; exact hproj x z hz _ h2
      have hsame : ψ y (z' τ) (cQ.symm (στ τ)) = γ τ := by
        have h5 := hback y (γ τ) h1
        rwa [hpr, ← hz'] at h5
      have hs := hsrc y (z' τ) h4 (στ τ) h3
      rw [hsame] at hs
      have e₁ : κ x ((κ y).symm (G₁ y (z' τ, στ τ))) = G₁ x (z, στ τ) := by
        rw [hG₁, hG₁]
        show κ x ((κ y).symm (κ y (L₁.u (ψ y (z' τ) (cQ.symm (στ τ))))))
          = κ x (L₁.u (ψ x z (cQ.symm (στ τ))))
        rw [hsame, (κ y).left_inv hs.1, ← hγ]
      have e₂ : κ x ((κ y).symm (G₂ y (z' τ, στ τ))) = G₂ x (z, στ τ) := by
        rw [hG₂, hG₂]
        show κ x ((κ y).symm (κ y (L₂.u (ψ y (z' τ) (cQ.symm (στ τ))))))
          = κ x (L₂.u (ψ x z (cQ.symm (στ τ))))
        rw [hsame, (κ y).left_inv hs.2, ← hγ]
      rw [e₁, e₂, hΔ]
    -- the leading coefficient lifts `w`
    have hbU : ∀ σ ∈ ball s₀ r₀, cQ.symm σ ∈ L₁.U ∧ cQ.symm σ ∈ L₂.U := fun σ hσ =>
      ⟨(hr₀U σ hσ).2.1.1, (hr₀U σ hσ).2.2.1⟩
    have hprw : ∀ y : Y,
        fderiv ℂ (fun v => κb (F.F.proj ((κ y).symm v))) (κ y (L₁.u y.1)) (Ξ y) = w := by
      intro y
      have hyb : F.F.proj (L₁.u y.1) = b := (classification_central L₁ L₂ y.1 y.2).2
      have hyinv : (κ y).symm (κ y (L₁.u y.1)) = L₁.u y.1 := (κ y).left_inv (mem_chart_source _ _)
      have hπ : AnalyticAt ℂ (fun v => κb (F.F.proj ((κ y).symm v))) (κ y (L₁.u y.1)) := by
        refine analyticAt_of_contMDiffAt ?_
        have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (κ y).symm
            (κ y (L₁.u y.1)) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℂ, TotalModel g n)) (n := ω)
            (x := L₁.u y.1)).contMDiffAt
            ((κ y).open_target.mem_nhds ((κ y).map_source (mem_chart_source _ _)))
        have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω κb
            (F.F.proj ((κ y).symm (κ y (L₁.u y.1)))) :=
          (contMDiffOn_chart (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := b)).contMDiffAt
            (κb.open_source.mem_nhds (by rw [hyinv, hyb]; exact hbs))
        exact ContMDiffAt.comp _ h2 (ContMDiffAt.comp _ (F.hol ((κ y).symm (κ y (L₁.u y.1)))) h1)
      have hH : ∀ (L : LocalClassification F Q b c e) (G : ℂ × BaseModel g n → TotalModel g n)
          (H : BaseModel g n → BaseModel g n),
          (∀ p, G p = κ y (L.u (ψ y p.1 (cQ.symm p.2)))) → (∀ σ, H σ = κb (L.f (cQ.symm σ))) →
          ∀ σ ∈ ball s₀ (r y), L.u (ψ y 0 (cQ.symm σ)) ∈ (κ y).source → cQ.symm σ ∈ L.U →
          κb (F.F.proj ((κ y).symm (G (0, σ)))) = H σ := by
        intro L G H hG hH σ hσ hs hU
        have hp := hproj y 0 (mem_ball_self (hr y)) σ hσ
        have h1 : (κ y).symm (G (0, σ)) = L.u (ψ y 0 (cQ.symm σ)) := by
          rw [hG]; exact (κ y).left_inv hs
        have h2 : F.F.proj (L.u (ψ y 0 (cQ.symm σ))) = L.f (cQ.symm σ) := by
          have h3 := L.over (ψ y 0 (cQ.symm σ)) (by
            show Q.F.proj (ψ y 0 (cQ.symm σ)) ∈ L.U
            rw [hp]; exact hU)
          rwa [hp] at h3
        rw [h1, h2, hH]
      have hlim := tendsto_smul_sub_of_strict hπ.hasStrictFDerivAt (fun τ : ℂ => (τ ^ m)⁻¹)
        (fun τ => G₁ y (0, στ τ)) (fun τ => G₂ y (0, στ τ))
        ((hG0 y).1 ▸ hGt y _ (hGa₁ y) (fun _ => 0) tendsto_const_nhds)
        ((hG0 y).2 ▸ hGt y _ (hGa₂ y) (fun _ => 0) tendsto_const_nhds)
        ((hΞt y).congr fun τ => by rw [hΔ])
      refine tendsto_nhds_unique (hlim.congr' ?_) hwt
      have e1 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), στ τ ∈ ball s₀ (r y) :=
        hστt.eventually (ball_mem_nhds _ (hr y))
      filter_upwards [e1] with τ h1
      have hs := hsrc y 0 (mem_ball_self (hr y)) _ h1
      have hU := hbU _ (hmemr₀ y _ h1)
      rw [hH L₁ (G₁ y) H₁ (hG₁ y) hH₁ _ h1 hs.1 hU.1,
        hH L₂ (G₂ y) H₂ (hG₂ y) hH₂ _ h1 hs.2 hU.2, hh]
    have hmkw : ∀ (y : Y) (i : Fin n), Q.F.mark i c = y.1 →
        Ξ y = fderiv ℂ (fun s => κ y (F.F.mark i (κb.symm s))) (κb b) w := by
      intro y i hi
      have hmy : F.F.mark i b = L₁.u y.1 := by
        have h1 := classification_mark L₁ L₁.mem i
        rw [hi, L₁.base_eq] at h1
        exact h1.symm
      have hbinv : κb.symm (κb b) = b := κb.left_inv hbs
      have hM : AnalyticAt ℂ (fun s => κ y (F.F.mark i (κb.symm s))) (κb b) := by
        refine analyticAt_of_contMDiffAt ?_
        have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω κb.symm (κb b) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℂ, BaseModel g n)) (n := ω) (x := b)).contMDiffAt
            (κb.open_target.mem_nhds (κb.map_source hbs))
        have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (κ y)
            (F.F.mark i (κb.symm (κb b))) :=
          (contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (n := ω) (x := L₁.u y.1)).contMDiffAt
            ((κ y).open_source.mem_nhds (by rw [hbinv, hmy]; exact mem_chart_source _ _))
        have h3 := ContMDiffAt.comp (κb b) (F.sections i (κb.symm (κb b))) h1
        exact ContMDiffAt.comp (κb b) h2 h3
      have hH : ∀ (L : LocalClassification F Q b c e) (G : ℂ × BaseModel g n → TotalModel g n)
          (H : BaseModel g n → BaseModel g n),
          (∀ p, G p = κ y (L.u (ψ y p.1 (cQ.symm p.2)))) → (∀ σ, H σ = κb (L.f (cQ.symm σ))) →
          ∀ σ ∈ ball s₀ (r y), L.f (cQ.symm σ) ∈ κb.source → cQ.symm σ ∈ L.U →
          κ y (F.F.mark i (κb.symm (H σ))) = G (0, σ) := by
        intro L G H hG hH σ hσ hs hU
        rw [hG, hH, κb.left_inv hs]
        show _ = κ y (L.u (ψ y 0 (cQ.symm σ)))
        rw [hmk y i hi σ hσ, classification_mark L hU i]
      have hHt : ∀ (L : LocalClassification F Q b c e) (H : BaseModel g n → BaseModel g n),
          (∀ σ, H σ = κb (L.f (cQ.symm σ))) → AnalyticAt ℂ H s₀ →
          Tendsto (fun τ => H (στ τ)) (𝓝[≠] 0) (𝓝 (κb b)) := by
        intro L H hH han
        have h1 : H s₀ = κb b := by rw [hH, hcs₀, L.base_eq]
        exact h1 ▸ han.continuousAt.tendsto.comp hστt
      have hlim := tendsto_smul_sub_of_strict hM.hasStrictFDerivAt (fun τ : ℂ => (τ ^ m)⁻¹)
        (fun τ => H₁ (στ τ)) (fun τ => H₂ (στ τ))
        (hHt L₁ H₁ hH₁ (hHan₁ _ (mem_ball_self hr₀)))
        (hHt L₂ H₂ hH₂ (hHan₂ _ (mem_ball_self hr₀)))
        (hwt.congr fun τ => by rw [hh])
      refine tendsto_nhds_unique (hΞt y) (hlim.congr' ?_)
      have e1 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), στ τ ∈ ball s₀ (r y) :=
        hστt.eventually (ball_mem_nhds _ (hr y))
      filter_upwards [e1] with τ h1
      have h2 := hr₀U _ (hmemr₀ y _ h1)
      rw [hH L₁ (G₁ y) H₁ (hG₁ y) hH₁ _ h1 h2.2.1.2 h2.2.1.1,
        hH L₂ (G₂ y) H₂ (hG₂ y) hH₂ _ h1 h2.2.2.2 h2.2.2.1, hΔ]
    -- the lift along the fibre
    obtain ⟨P, hP⟩ : ∃ P : (F.obj b).val.curve.N → F.T,
        ∀ p, P p = ((F.geom.norm b).ν (F.norm b p)).val := ⟨_, fun _ => rfl⟩
    have hyq : ∀ p : (F.obj b).val.curve.N,
        Q.F.proj ((Q.geom.norm c).ν (Q.norm c (e.lift p))).val = c := fun p =>
      ((Q.geom.norm c).ν (Q.norm c (e.lift p))).property
    let yq : (F.obj b).val.curve.N → Y := fun p =>
      ⟨((Q.geom.norm c).ν (Q.norm c (e.lift p))).val, hyq p⟩
    have hPh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω P := by
      rw [show P = fun p => ((F.geom.norm b).ν (F.norm b p)).val from funext hP]
      exact (F.holNorm b).comp (F.norm b).contMDiff
    have hyh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun p => (yq p).1) :=
      (Q.holNorm c).comp ((Q.norm c).contMDiff.comp e.lift.contMDiff)
    have huP : ∀ p, L₁.u (yq p).1 = P p := by
      intro p
      have h1 := L₁.central ((F.obj b).val.curve.ν p)
      rw [e.hom_ν p, Q.descent c (e.lift p), F.descent b p] at h1
      rw [hP]
      exact h1
    have hsurj : ∀ y : Y, ∃ p, yq p = y := by
      intro y
      obtain ⟨y1, hy1⟩ := (Q.realise c).surjective ⟨y.1, y.2⟩
      obtain ⟨a1, ha1⟩ := (Q.obj c).val.curve.ν_surjective y1
      refine ⟨e.lift.symm a1, Subtype.ext ?_⟩
      show ((Q.geom.norm c).ν (Q.norm c (e.lift (e.lift.symm a1)))).val = y.1
      rw [e.lift.apply_symm_apply, ← Q.descent c a1, ha1, hy1]
    have hmarkq : ∀ (p : (F.obj b).val.curve.N) (i : Fin n), P p = F.F.mark i b →
        (F.obj b).val.curve.ν p = (F.obj b).val.mark i ∧ Q.F.mark i c = (yq p).1 := by
      intro p i hpi
      have h1 : (F.obj b).val.curve.ν p = (F.obj b).val.mark i := by
        apply (F.realise b).injective
        apply Subtype.ext
        rw [F.descent b p, F.mark b i, ← hP]
        exact hpi
      refine ⟨h1, ?_⟩
      show Q.F.mark i c = ((Q.geom.norm c).ν (Q.norm c (e.lift p))).val
      rw [← Q.descent c (e.lift p), ← e.hom_ν p, h1, e.hom_mark i, Q.mark c i]
    have hlift : IsLift F b w (fun s => Ξ (yq ((F.norm b).symm s))) := by
      have hPs : ∀ s, P ((F.norm b).symm s) = ((F.geom.norm b).ν s).val := fun s => by
        rw [hP, (F.norm b).apply_symm_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hN : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
            (fun p => (⟨P p, Ξ (yq p)⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) := by
          intro p₀
          rw [Bundle.contMDiffAt_totalSpace]
          refine ⟨hPh p₀, ?_⟩
          have hη : AnalyticAt ℂ (fun z => lead m (fun τ => Δ (yq p₀) (z, τ)))
              (φ (yq p₀) (yq p₀).1) := by
            rw [hφ0]
            exact analyticOnNhd_lead (hρ _) (hΔan _) m 0 (mem_ball_self (hr _))
          have hφy : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ (yq p₀)) (yq p₀).1 :=
            (hφ _).contMDiffAt ((hWo _).mem_nhds (hyW _))
          have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
              (fun p => lead m (fun τ => Δ (yq p₀) (φ (yq p₀) (yq p).1, τ))) p₀ :=
            ContMDiffAt.comp (I' := 𝓘(ℂ, ℂ))
              (g := fun z => lead m (fun τ => Δ (yq p₀) (z, τ)))
              (f := fun p => φ (yq p₀) (yq p).1) p₀ (contMDiffAt_of_analyticAt hη)
              (ContMDiffAt.comp (g := φ (yq p₀)) (f := fun p => (yq p).1) p₀ hφy (hyh p₀))
          refine hcomp.congr_of_eventuallyEq ?_
          have e1 : ∀ᶠ p in 𝓝 p₀, (yq p).1 ∈ W (yq p₀) :=
            (hyh p₀).continuousAt.preimage_mem_nhds ((hWo _).mem_nhds (hyW _))
          have e2 : ∀ᶠ p in 𝓝 p₀, φ (yq p₀) (yq p).1 ∈ ball (0 : ℂ) (r (yq p₀)) := by
            have h1 : ContinuousAt (fun p => φ (yq p₀) (yq p).1) p₀ :=
              ContinuousAt.comp (g := φ (yq p₀)) (f := fun p => (yq p).1) (x := p₀)
                hφy.continuousAt (hyh p₀).continuousAt
            refine h1.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
            rw [hφ0]; exact mem_ball_self (hr _)
          filter_upwards [e1, e2] with p h1 h2
          have h3 : ψ (yq p₀) (φ (yq p₀) (yq p).1) c = (yq p).1 := by
            have h4 := hback (yq p₀) _ h1
            rwa [(yq p).2] at h4
          have h5 := htr (yq p₀) (yq p) _ h2 h3
          rw [h5]
          have hκ₀ : κ (yq p₀) = chartAt (TotalModel g n) (P p₀) := by
            show chartAt (TotalModel g n) (L₁.u (yq p₀).1) = _
            rw [huP]
          have hκp : κ (yq p) = chartAt (TotalModel g n) (P p) := by
            show chartAt (TotalModel g n) (L₁.u (yq p).1) = _
            rw [huP]
          rw [hκ₀, hκp, huP, TangentBundle.trivializationAt_apply]
          simp only [mfld_simps, fderivWithin_univ]
          rfl
        have h1 := hN.comp (F.norm b).symm.contMDiff
        have e1 : (fun s => (⟨((F.geom.norm b).ν s).val, Ξ (yq ((F.norm b).symm s))⟩ :
              TangentBundle 𝓘(ℂ, TotalModel g n) F.T))
            = (fun p => (⟨P p, Ξ (yq p)⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T))
              ∘ (F.norm b).symm := by
          funext s
          show _ = (⟨P ((F.norm b).symm s), Ξ (yq ((F.norm b).symm s))⟩ :
            TangentBundle 𝓘(ℂ, TotalModel g n) F.T)
          rw [hPs]
        rw [e1]
        exact h1
      · intro s s' hss
        rw [normalization_injective F b hnodes hss]
      · intro s
        have hsP : ((F.geom.norm b).ν s).val = L₁.u (yq ((F.norm b).symm s)).1 := by
          rw [huP, hPs]
        have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
            (L₁.u (yq ((F.norm b).symm s)).1) := (F.hol _).mdifferentiableAt le_top
        have h1 := mfderiv_eq_chart hd
        rw [(classification_central L₁ L₂ _ (yq ((F.norm b).symm s)).2).2] at h1
        rw [hsP]
        exact (DFunLike.congr_fun h1 _).trans (hprw _)
      · intro i s hs
        have hsb : P ((F.norm b).symm s) = F.F.mark i b := by rw [hPs]; exact hs
        obtain ⟨_, h2⟩ := hmarkq _ i hsb
        have hd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b :=
          (F.sections i b).mdifferentiableAt le_top
        have h1 := mfderiv_eq_chart hd
        have h3 : F.F.mark i b = L₁.u (yq ((F.norm b).symm s)).1 := by rw [huP, hsb]
        rw [h3] at h1
        exact (hmkw _ i h2).trans (DFunLike.congr_fun h1 w).symm
    have hw0 : w = 0 := (ksInjective_iff F b).mp hKS w _ hlift
    -- the lift is vertical, hence tangent to the fibre
    have hX : ∀ p : (F.obj b).val.curve.N, ∃ v : ℂ,
        (show TotalModel g n from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P p v) = Ξ (yq p) := by
      intro p
      have hNd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
          (fun s => ((F.geom.norm b).ν s).val) (F.norm b p) :=
        (F.holNorm b _).mdifferentiableAt le_top
      have hpd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
          ((F.geom.norm b).ν (F.norm b p)).val := (F.hol _).mdifferentiableAt le_top
      have hreal : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n)
          (fun s => ((F.geom.norm b).ν s).val) (F.norm b p)
          ((show ℂ →L[ℂ] TotalModel g n from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
            (fun s => ((F.geom.norm b).ν s).val) (F.norm b p)).restrictScalars ℝ) := by
        have h1 := hNd.hasMFDerivAt
        refine ⟨h1.1, ?_⟩
        have h2 := h1.2
        simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
        exact h2.restrictScalars ℝ
      have hpreal : HasMFDerivAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj
          ((F.geom.norm b).ν (F.norm b p)).val
          ((show TotalModel g n →L[ℂ] BaseModel g n from
            mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
              ((F.geom.norm b).ν (F.norm b p)).val).restrictScalars ℝ) := by
        have h1 := hpd.hasMFDerivAt
        refine ⟨h1.1, ?_⟩
        have h2 := h1.2
        simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
        exact h2.restrictScalars ℝ
      have hsm : ((F.geom.norm b).ν (F.norm b p)).val ∈
          F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
        show Function.Surjective (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj _)
        rw [hpreal.mfderiv]
        exact surjective_mfderiv_proj F b hnodes _ ((F.geom.norm b).ν (F.norm b p)).property
      have hsP : ((F.geom.norm b).ν (F.norm b p)).val = L₁.u (yq p).1 := by rw [huP, hP]
      have hvert : (show BaseModel g n from
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
            ((F.geom.norm b).ν (F.norm b p)).val (Ξ (yq p))) = 0 := by
        have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
            (L₁.u (yq p).1) := (F.hol _).mdifferentiableAt le_top
        have h1 := mfderiv_eq_chart hd
        rw [(classification_central L₁ L₂ _ (yq p).2).2] at h1
        rw [hsP, ← hw0]
        exact (DFunLike.congr_fun h1 _).trans (hprw _)
      have hv : (show TangentSpace 𝓘(ℝ, TotalModel g n) ((F.geom.norm b).ν (F.norm b p)).val
            from Ξ (yq p)) ∈ F.F.vertical 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
            ((F.geom.norm b).ν (F.norm b p)).val := by
        show (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj
          ((F.geom.norm b).ν (F.norm b p)).val) (Ξ (yq p)) = 0
        rw [hpreal.mfderiv]
        exact hvert
      obtain ⟨w', hw'⟩ := (F.geom.norm b).spans (F.norm b p) hsm _ hv
      rw [hreal.mfderiv] at hw'
      refine ⟨mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b p) w', ?_⟩
      have hc := mfderiv_comp p hNd ((F.norm b).contMDiff.mdifferentiableAt le_top (x := p))
      have hPc : P = (fun s => ((F.geom.norm b).ν s).val) ∘ (F.norm b) := funext hP
      rw [hPc, hc]
      show (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (fun s => ((F.geom.norm b).ν s).val)
        (F.norm b p)) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) p
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b p) w')) = Ξ (yq p)
      rw [show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b) p
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b p) w') = w' from
        mfderiv_diffeo_symm (F.norm b) p w']
      exact hw'
    choose X hXP using hX
    have hPinj : ∀ p, Function.Injective
        (show ℂ →L[ℂ] TotalModel g n from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P p) := by
      intro p
      have hNd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
          (fun s => ((F.geom.norm b).ν s).val) (F.norm b p) :=
        (F.holNorm b _).mdifferentiableAt le_top
      have hreal : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n)
          (fun s => ((F.geom.norm b).ν s).val) (F.norm b p)
          ((show ℂ →L[ℂ] TotalModel g n from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n)
            (fun s => ((F.geom.norm b).ν s).val) (F.norm b p)).restrictScalars ℝ) := by
        have h1 := hNd.hasMFDerivAt
        refine ⟨h1.1, ?_⟩
        have h2 := h1.2
        simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
        exact h2.restrictScalars ℝ
      have himm := (F.geom.norm b).immersion (F.norm b p)
      rw [hreal.mfderiv] at himm
      have hc := mfderiv_comp p hNd ((F.norm b).contMDiff.mdifferentiableAt le_top (x := p))
      have hPc : P = (fun s => ((F.geom.norm b).ν s).val) ∘ (F.norm b) := funext hP
      rw [hPc, hc]
      intro v v' hvv
      have h1 := congrArg (fun z : ℂ => (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (F.norm b).symm (F.norm b p) z)) (himm hvv)
      exact (mfderiv_symm_diffeo (F.norm b) p v).symm.trans
        (h1.trans (mfderiv_symm_diffeo (F.norm b) p v'))
    have hXmarks : ∀ (a : (F.obj b).val.curve.N) (i : Fin n),
        (F.obj b).val.curve.ν a = (F.obj b).val.mark i → X a = 0 := by
      intro a i hai
      have hPa : P a = F.F.mark i b := by
        rw [hP, ← F.descent b a, hai, F.mark b i]
      have h1 := hmkw (yq a) i (hmarkq a i hPa).2
      rw [hw0, map_zero] at h1
      apply hPinj a
      exact ((hXP a).trans h1).trans (ContinuousLinearMap.map_zero _).symm
    have hXhol : ∀ (ψ' : ℂ → (F.obj b).val.curve.N) (κ' : (F.obj b).val.curve.N → ℂ)
        (U : Set ℂ), IsOpen U → IsOpen (ψ' '' U) →
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ' U → ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω κ' (ψ' '' U) →
        (∀ w ∈ U, κ' (ψ' w) = w) →
        DifferentiableOn ℂ
          (fun w => (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ' (ψ' w) (X (ψ' w)))) U := by
      intro ψ' κ' U hU hU' hψ' hκ' hκψ w0 hw0U
      obtain ⟨V, hV⟩ : ∃ V : ℂ → ℂ,
          ∀ w, V w = (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ' (ψ' w) (X (ψ' w))) :=
        ⟨_, fun _ => rfl⟩
      rw [show (fun w => (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ' (ψ' w) (X (ψ' w)))) = V from
        (funext hV).symm]
      refine DifferentiableAt.differentiableWithinAt ?_
      obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = yq (ψ' w0) := ⟨_, rfl⟩
      have hψd : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w := fun w hw =>
        (hψ'.contMDiffAt (hU.mem_nhds hw)).mdifferentiableAt le_top
      have hκd : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ' (ψ' w) := fun w hw =>
        (hκ'.contMDiffAt (hU'.mem_nhds (mem_image_of_mem _ hw))).mdifferentiableAt le_top
      have hκ₀ : κ y₀ = chartAt (TotalModel g n) (P (ψ' w0)) := by
        show chartAt (TotalModel g n) (L₁.u y₀.1) = _
        rw [hy₀, huP]
      obtain ⟨Gh, hGh⟩ : ∃ Gh : ℂ → TotalModel g n, ∀ w, Gh w = κ y₀ (P (ψ' w)) :=
        ⟨_, fun _ => rfl⟩
      have hPψ : ∀ w ∈ U, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => P (ψ' w)) w :=
        fun w hw => ContMDiffAt.comp (g := P) (f := ψ') w (hPh _) (hψ'.contMDiffAt (hU.mem_nhds hw))
      have hyψ : ∀ w ∈ U, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
          (fun w => (yq (ψ' w)).1) w :=
        fun w hw => ContMDiffAt.comp (g := fun p => (yq p).1) (f := ψ') w (hyh _)
          (hψ'.contMDiffAt (hU.mem_nhds hw))
      have hsrc0 : P (ψ' w0) ∈ (κ y₀).source := by rw [hκ₀]; exact mem_chart_source _ _
      have hy0W : (yq (ψ' w0)).1 ∈ W y₀ := hy₀ ▸ hyW y₀
      have hφ00 : φ y₀ (yq (ψ' w0)).1 = 0 := hy₀ ▸ hφ0 y₀
      have hGhan : ∀ w ∈ U, P (ψ' w) ∈ (κ y₀).source → AnalyticAt ℂ Gh w := by
        intro w hw hs
        refine analyticAt_of_contMDiffAt ?_
        rw [show Gh = fun w => κ y₀ (P (ψ' w)) from funext hGh]
        exact ContMDiffAt.comp (I' := 𝓘(ℂ, TotalModel g n)) w
          ((contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (n := ω)
            (x := L₁.u y₀.1)).contMDiffAt ((κ y₀).open_source.mem_nhds hs)) (hPψ w hw)
      have hφψ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => φ y₀ (yq (ψ' w)).1) w0 :=
        ContMDiffAt.comp (I' := 𝓘(ℂ, TotalModel g n)) w0
          ((hφ y₀).contMDiffAt ((hWo y₀).mem_nhds hy0W)) (hyψ w0 hw0U)
      obtain ⟨ηh, hηh⟩ : ∃ ηh : ℂ → TotalModel g n,
          ∀ w, ηh w = lead m (fun τ => Δ y₀ (φ y₀ (yq (ψ' w)).1, τ)) := ⟨_, fun _ => rfl⟩
      have hηan : AnalyticAt ℂ ηh w0 := by
        rw [show ηh = (fun z => lead m (fun τ => Δ y₀ (z, τ))) ∘
          (fun w => φ y₀ (yq (ψ' w)).1) from funext hηh]
        refine AnalyticAt.comp ?_ (analyticAt_of_contMDiffAt hφψ)
        rw [hφ00]
        exact analyticOnNhd_lead (hρ _) (hΔan _) m 0 (mem_ball_self (hr _))
      have hnear : ∀ᶠ w in 𝓝 w0, w ∈ U ∧ (yq (ψ' w)).1 ∈ W y₀ ∧
          φ y₀ (yq (ψ' w)).1 ∈ ball (0 : ℂ) (r y₀) ∧ P (ψ' w) ∈ (κ y₀).source := by
        have e1 : ∀ᶠ w in 𝓝 w0, w ∈ U := hU.mem_nhds hw0U
        have e2 : ∀ᶠ w in 𝓝 w0, (yq (ψ' w)).1 ∈ W y₀ :=
          (hyψ w0 hw0U).continuousAt.preimage_mem_nhds ((hWo _).mem_nhds hy0W)
        have e3 : ∀ᶠ w in 𝓝 w0, φ y₀ (yq (ψ' w)).1 ∈ ball (0 : ℂ) (r y₀) := by
          refine hφψ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
          rw [hφ00]; exact mem_ball_self (hr _)
        have e4 : ∀ᶠ w in 𝓝 w0, P (ψ' w) ∈ (κ y₀).source :=
          (hPψ w0 hw0U).continuousAt.preimage_mem_nhds ((κ y₀).open_source.mem_nhds hsrc0)
        filter_upwards [e1, e2, e3, e4] with w h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
      have hsolve : ∀ᶠ w in 𝓝 w0, V w • deriv Gh w = ηh w := by
        filter_upwards [hnear] with w hw
        obtain ⟨hwU, hwW, hwφ, hwsrc⟩ := hw
        have hinv : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w (V w)) = (show ℂ from X (ψ' w)) := by
          have hψ1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' (κ' (ψ' w)) := by
            rw [hκψ w hwU]; exact hψd w hwU
          have h1 := mfderiv_comp (ψ' w) hψ1 (hκd w hwU)
          have he : (ψ' ∘ κ') =ᶠ[𝓝 (ψ' w)] id := by
            filter_upwards [hU'.mem_nhds (mem_image_of_mem _ hwU)] with q hq
            obtain ⟨z, hz, ez⟩ := hq
            simp [← ez, hκψ z hz]
          rw [he.mfderiv_eq, mfderiv_id] at h1
          have h2 := DFunLike.congr_fun h1 (X (ψ' w))
          rw [hκψ w hwU] at h2
          rw [hV]
          exact h2.symm
        have hκP : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (κ y₀)
            (P (ψ' w)) :=
          ((contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (n := ω) (x := L₁.u y₀.1)).contMDiffAt
            ((κ y₀).open_source.mem_nhds hwsrc)).mdifferentiableAt le_top
        have hPd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P (ψ' w) :=
          (hPh _).mdifferentiableAt le_top
        have h1 := mfderiv_comp w hPd (hψd w hwU)
        have h2 := mfderiv_comp w (I'' := 𝓘(ℂ, TotalModel g n)) (g := κ y₀) (f := P ∘ ψ') hκP
          ((hPψ w hwU).mdifferentiableAt le_top)
        have h3 : (show TotalModel g n from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) Gh w (V w))
            = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (κ y₀) (P (ψ' w))
              (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P (ψ' w)
                (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w (V w))) := by
          rw [show Gh = κ y₀ ∘ (P ∘ ψ') from funext hGh, h2, h1]
          rfl
        have h4 : (show TotalModel g n from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) Gh w (V w))
            = V w • deriv Gh w := by
          rw [mfderiv_eq_fderiv]
          show fderiv ℂ Gh w (V w) = V w • deriv Gh w
          have h5 : V w = V w • (1 : ℂ) := by simp
          conv_lhs => rw [h5]
          rw [map_smul, fderiv_deriv]
        have hP1 : (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P (ψ' w)
            (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w (V w)) : TotalModel g n) = Ξ (yq (ψ' w)) := by
          rw [← hXP (ψ' w)]
          exact congrArg _ hinv
        have hpsi : ψ y₀ (φ y₀ (yq (ψ' w)).1) c = (yq (ψ' w)).1 := by
          have h5 := hback y₀ _ hwW
          rwa [(yq (ψ' w)).2] at h5
        have h6 := htr y₀ (yq (ψ' w)) _ hwφ hpsi
        have h7 := mfderiv_eq_chart hκP
        have hκp : κ (yq (ψ' w)) = chartAt (TotalModel g n) (P (ψ' w)) := by
          show chartAt (TotalModel g n) (L₁.u (yq (ψ' w)).1) = _
          rw [huP]
        have hself : chartAt (TotalModel g n) (κ y₀ (P (ψ' w)))
            = PartialHomeomorph.refl (TotalModel g n) := chartAt_self_eq
        rw [← h4, h3, hP1, hηh, h6, hκp, huP]
        refine (DFunLike.congr_fun h7 _).trans ?_
        rw [hself]
        rfl
      have hne : deriv Gh w0 ≠ 0 := by
        intro h0
        have hmf : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) Gh w0 = 0 := by
          rw [mfderiv_eq_fderiv]
          show fderiv ℂ Gh w0 = 0
          refine ContinuousLinearMap.ext_ring ?_
          rw [fderiv_deriv, h0]
          rfl
        have hκP : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (κ y₀)
            (P (ψ' w0)) :=
          ((contMDiffOn_chart (I := 𝓘(ℂ, TotalModel g n)) (n := ω) (x := L₁.u y₀.1)).contMDiffAt
            ((κ y₀).open_source.mem_nhds hsrc0)).mdifferentiableAt le_top
        have hκs : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (κ y₀).symm
            (κ y₀ (P (ψ' w0))) :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, TotalModel g n)) (n := ω)
            (x := L₁.u y₀.1)).contMDiffAt
            ((κ y₀).open_target.mem_nhds ((κ y₀).map_source hsrc0))).mdifferentiableAt le_top
        have hGhd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) Gh w0 :=
          (contMDiffAt_of_analyticAt (hGhan w0 hw0U hsrc0)).mdifferentiableAt le_top
        have hPψd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (P ∘ ψ') w0 :=
          (hPψ w0 hw0U).mdifferentiableAt le_top
        have he : (P ∘ ψ') =ᶠ[𝓝 w0] (κ y₀).symm ∘ Gh := by
          have e4 : ∀ᶠ w in 𝓝 w0, P (ψ' w) ∈ (κ y₀).source :=
            (hPψ w0 hw0U).continuousAt.preimage_mem_nhds ((κ y₀).open_source.mem_nhds hsrc0)
          filter_upwards [e4] with w h4
          show P (ψ' w) = (κ y₀).symm (Gh w)
          rw [hGh]
          exact ((κ y₀).left_inv h4).symm
        have hzero : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (P ∘ ψ') w0 = 0 := by
          have hκs' : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) (κ y₀).symm
              (Gh w0) := by rw [hGh]; exact hκs
          rw [he.mfderiv_eq, mfderiv_comp w0 hκs' hGhd, hmf]
          exact ContinuousLinearMap.comp_zero _
        have hPd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) P (ψ' w0) :=
          (hPh _).mdifferentiableAt le_top
        have h1 := mfderiv_comp w0 hPd (hψd w0 hw0U)
        rw [hzero] at h1
        have h2 := DFunLike.congr_fun h1 (1 : ℂ)
        have h3 : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w0 (1 : ℂ)) = 0 := by
          apply hPinj (ψ' w0)
          exact h2.symm.trans (ContinuousLinearMap.map_zero _).symm
        have he' : (κ' ∘ ψ') =ᶠ[𝓝 w0] id := by
          filter_upwards [hU.mem_nhds hw0U] with w hw
          exact hκψ w hw
        have h4 := mfderiv_comp w0 (hκd w0 hw0U) (hψd w0 hw0U)
        rw [he'.mfderiv_eq, mfderiv_id] at h4
        have h5 := DFunLike.congr_fun h4 (1 : ℂ)
        have h6 : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) κ' (ψ' w0)
            (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w0 (1 : ℂ))) = 0 := by
          have h7 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ' w0 (1 : ℂ) = 0 := h3
          rw [h7]
          exact map_zero _
        exact one_ne_zero (α := ℂ) (h5.trans h6)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
      have hGh0 := hGhan w0 hw0U hsrc0
      have hdA : AnalyticAt ℂ (fun w => deriv Gh w k) w0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin _ => ℂ) k).analyticAt _).comp
          (analyticAt_deriv hGh0)
      have hηk : AnalyticAt ℂ (fun w => ηh w k) w0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin _ => ℂ) k).analyticAt _).comp hηan
      have hq : DifferentiableAt ℂ (fun w => ηh w k / deriv Gh w k) w0 :=
        hηk.differentiableAt.div hdA.differentiableAt hk
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [hsolve, hdA.continuousAt.eventually_ne hk] with w h1 h2
      have h3 := congrFun h1 k
      rw [Pi.smul_apply, smul_eq_mul] at h3
      rw [← h3, mul_div_cancel_right₀ _ h2]
    have hXzero := field_eq_zero (F.obj b).val hnodes (F.obj b).property X hXhol hXmarks
    have hΞ0 : ∀ y : Y, Ξ y = 0 := by
      intro y
      obtain ⟨p, rfl⟩ := hsurj y
      rw [← hXP p, hXzero p]
      exact map_zero _
    refine ⟨?_, ?_⟩
    · have h1 : lead m h = 0 := hw ▸ hw0
      rw [show (fun τ : ℂ => H₁ (s₀ + τ • a) - H₂ (s₀ + τ • a)) = h from
        funext fun τ => by rw [hh, hστ]]
      exact iteratedDeriv_eq_zero_of_lead h1
    · intro x z hz
      rw [show (fun τ : ℂ => G₁ x (z, s₀ + τ • a) - G₂ x (z, s₀ + τ • a)) = fun τ => Δ x (z, τ)
        from funext fun τ => by rw [hΔ, hστ]]
      refine iteratedDeriv_eq_zero_of_lead ?_
      have hy : Q.F.proj (ψ x z c) = c := by
        have h1 := hproj x z hz s₀ (mem_ball_self (hr x))
        rwa [hcs₀] at h1
      rw [htr x ⟨ψ x z c, hy⟩ z hz rfl, hΞ0, map_zero]
  -- all Taylor coefficients vanish
  have hline : ∀ (ρ : ℝ) (σ : BaseModel g n), σ ∈ ball s₀ (ρ / 3) →
      ∀ τ ∈ ball (0 : ℂ) 2, s₀ + τ • (σ - s₀) ∈ ball s₀ ρ := by
    intro ρ σ hσ τ hτ
    rw [mem_ball, dist_eq_norm] at hσ ⊢
    rw [mem_ball_zero_iff] at hτ
    rw [add_sub_cancel_left, norm_smul]
    have h1 : ‖τ‖ * ‖σ - s₀‖ ≤ 2 * ‖σ - s₀‖ :=
      mul_le_mul_of_nonneg_right hτ.le (norm_nonneg _)
    have h2 := norm_nonneg (σ - s₀)
    linarith
  have hzero : ∀ (ρ : ℝ) (Φ : BaseModel g n → TotalModel g n),
      (∀ σ ∈ ball s₀ ρ, AnalyticAt ℂ Φ σ) →
      (∀ a : BaseModel g n, ∀ m, iteratedDeriv m (fun τ : ℂ => Φ (s₀ + τ • a)) 0 = 0) →
      ∀ σ ∈ ball s₀ (ρ / 3), Φ σ = 0 := by
    intro ρ Φ hΦ hd σ hσ
    have h := eq_zero_of_iteratedDeriv (g := fun τ : ℂ => Φ (s₀ + τ • (σ - s₀))) (R := 2)
      (fun τ hτ => by
        refine DifferentiableAt.differentiableWithinAt ?_
        have h1 := (hΦ _ (hline ρ σ hσ τ hτ)).differentiableAt
        exact h1.comp τ ((differentiableAt_const _).add
          (differentiableAt_id.smul (differentiableAt_const _))))
      (hd (σ - s₀)) (z := 1) (by rw [mem_ball_zero_iff, norm_one]; norm_num)
    simpa using h
  have hzeroH : ∀ (ρ : ℝ) (Φ : BaseModel g n → BaseModel g n),
      (∀ σ ∈ ball s₀ ρ, AnalyticAt ℂ Φ σ) →
      (∀ a : BaseModel g n, ∀ m, iteratedDeriv m (fun τ : ℂ => Φ (s₀ + τ • a)) 0 = 0) →
      ∀ σ ∈ ball s₀ (ρ / 3), Φ σ = 0 := by
    intro ρ Φ hΦ hd σ hσ
    have h := eq_zero_of_iteratedDeriv (g := fun τ : ℂ => Φ (s₀ + τ • (σ - s₀))) (R := 2)
      (fun τ hτ => by
        refine DifferentiableAt.differentiableWithinAt ?_
        have h1 := (hΦ _ (hline ρ σ hσ τ hτ)).differentiableAt
        exact h1.comp τ ((differentiableAt_const _).add
          (differentiableAt_id.smul (differentiableAt_const _))))
      (hd (σ - s₀)) (z := 1) (by rw [mem_ball_zero_iff, norm_one]; norm_num)
    simpa using h
  have hGeq : ∀ x : Y, ∀ z ∈ ball (0 : ℂ) (r x), ∀ σ ∈ ball s₀ (r x / 3),
      G₁ x (z, σ) = G₂ x (z, σ) := by
    intro x z hz σ hσ
    refine sub_eq_zero.mp (hzero (r x) (fun σ => G₁ x (z, σ) - G₂ x (z, σ)) (fun σ hσ => ?_)
      (fun a m => (key a m).2 x z hz) σ hσ)
    have c1 : AnalyticAt ℂ (fun σ : BaseModel g n => G₁ x (z, σ)) σ :=
      (hGa₁ x (z, σ) ⟨hz, hσ⟩).comp₂ analyticAt_const analyticAt_id
    have c2 : AnalyticAt ℂ (fun σ : BaseModel g n => G₂ x (z, σ)) σ :=
      (hGa₂ x (z, σ) ⟨hz, hσ⟩).comp₂ analyticAt_const analyticAt_id
    exact c1.sub c2
  have hHeq : ∀ σ ∈ ball s₀ (r₀ / 3), H₁ σ = H₂ σ := by
    intro σ hσ
    exact sub_eq_zero.mp (hzeroH r₀ (fun σ => H₁ σ - H₂ σ)
      (fun σ hσ => (hHan₁ σ hσ).sub (hHan₂ σ hσ)) (fun a m => (key a m).1) σ hσ)
  -- properness
  let Ov : Y → Set Q.T := fun x => W x ∩ φ x ⁻¹' ball (0 : ℂ) (r x)
  have hOv : ∀ x, IsOpen (Ov x) := fun x =>
    (hφ x).continuousOn.isOpen_inter_preimage (hWo x) isOpen_ball
  have hcomp : IsCompact (Q.F.proj ⁻¹' {c}) := Q.proper {c} isCompact_singleton
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : Y => Ov x) hOv (fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, hyW _, by
      show φ ⟨y, hy⟩ y ∈ ball (0 : ℂ) (r ⟨y, hy⟩)
      rw [show φ ⟨y, hy⟩ y = 0 from hφ0 ⟨y, hy⟩]
      exact mem_ball_self (hr _)⟩)
  have hBo : ∀ ρ : ℝ, IsOpen (cQ.source ∩ cQ ⁻¹' ball s₀ ρ) := fun ρ =>
    cQ.continuousOn.isOpen_inter_preimage cQ.open_source isOpen_ball
  have hBc : ∀ ρ : ℝ, 0 < ρ → c ∈ cQ.source ∩ cQ ⁻¹' ball s₀ ρ := fun ρ hρ =>
    ⟨mem_chart_source _ c, by
      show cQ c ∈ ball s₀ ρ
      rw [← hs₀]; exact mem_ball_self hρ⟩
  let V₀ : Set Q.B := (⋂ x ∈ t, cQ.source ∩ cQ ⁻¹' ball s₀ (r x / 3)) ∩
    (cQ.source ∩ cQ ⁻¹' ball s₀ (r₀ / 3)) ∩ (L₁.U ∩ L₂.U)
  have hV₀o : IsOpen V₀ :=
    ((isOpen_biInter_finset fun x _ => hBo _).inter (hBo _)).inter (L₁.isOpen.inter L₂.isOpen)
  have hcV₀ : c ∈ V₀ :=
    ⟨⟨mem_iInter₂.mpr fun x _ => hBc _ (div_pos (hr x) (by norm_num)),
      hBc _ (div_pos hr₀ (by norm_num))⟩, L₁.mem, L₂.mem⟩
  haveI : LocallyCompactSpace Q.B := ChartedSpace.locallyCompactSpace (BaseModel g n) Q.B
  obtain ⟨K, hK, hcK, hKV⟩ := exists_compact_subset hV₀o hcV₀
  let C : Set Q.T := Q.F.proj ⁻¹' K \ ⋃ x ∈ t, Ov x
  have hC : IsCompact C := (Q.proper K hK).diff (isOpen_biUnion fun x _ => hOv x)
  have hCc : IsClosed (Q.F.proj '' C) := (hC.image Q.hol.continuous).isClosed
  have hcC : c ∉ Q.F.proj '' C := by
    rintro ⟨q, hq, hqc⟩
    exact hq.2 (ht hqc)
  refine ⟨interior K \ Q.F.proj '' C, isOpen_interior.sdiff hCc, ⟨hcK, hcC⟩, ?_, ?_, ?_⟩
  · intro a ha
    exact (hKV (interior_subset ha.1)).2
  · intro a ha
    have hav := hKV (interior_subset ha.1)
    have has : a ∈ cQ.source := hav.1.2.1
    have haσ : cQ a ∈ ball s₀ (r₀ / 3) := hav.1.2.2
    have hainv : cQ.symm (cQ a) = a := cQ.left_inv has
    have h1 := hHeq _ haσ
    rw [hH₁, hH₂, hainv] at h1
    have h2 := hr₀U _ (ball_subset_ball (by linarith) haσ)
    rw [hainv] at h2
    exact κb.injOn h2.2.1.2 h2.2.2.2 h1
  · intro q hq
    have hav := hKV (interior_subset hq.1)
    have hqO : q ∈ ⋃ x ∈ t, Ov x := by
      by_contra hn
      have hqK : q ∈ Q.F.proj ⁻¹' K := by
        show Q.F.proj q ∈ K
        exact interior_subset hq.1
      exact hq.2 ⟨q, ⟨hqK, hn⟩, rfl⟩
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp hqO
    have hax := mem_iInter₂.mp hav.1.1 x hx
    have has : Q.F.proj q ∈ cQ.source := hax.1
    have haσ : cQ (Q.F.proj q) ∈ ball s₀ (r x / 3) := hax.2
    have hainv : cQ.symm (cQ (Q.F.proj q)) = Q.F.proj q := cQ.left_inv has
    have haσ' : cQ (Q.F.proj q) ∈ ball s₀ (r x) :=
      ball_subset_ball (by linarith [hr x]) haσ
    have hqψ : ψ x (φ x q) (Q.F.proj q) = q := hback x q hqx.1
    have h1 := hGeq x (φ x q) hqx.2 _ haσ
    rw [hG₁, hG₂] at h1
    have h2 := hsrc x (φ x q) hqx.2 _ haσ'
    have h3 : ψ x (φ x q) (cQ.symm (cQ (Q.F.proj q))) = q := by rw [hainv]; exact hqψ
    change κ x (L₁.u (ψ x (φ x q) (cQ.symm (cQ (Q.F.proj q)))))
      = κ x (L₂.u (ψ x (φ x q) (cQ.symm (cQ (Q.F.proj q))))) at h1
    rw [h3] at h1 h2
    exact (κ x).injOn h2.1 h2.2 h1

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
