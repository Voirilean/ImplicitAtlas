import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.PathInterp

/-!
# `interpPath2`, endpoint identities, and `C^∞` compact-open continuity for 2D path contraction
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology Real
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open scoped Manifold ContDiff unitInterval

variable {T : FloerTarget}

theorem almostComplexStructure_ext' {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h : J₀.endo = J₁.endo) : J₀ = J₁ := by
  cases J₀; cases J₁; simp only [AlmostComplexStructure.mk.injEq]; exact h

theorem contDiffOn_acChartCLM2_of_path {p q : FloerEnd T} (P : FloerCylinderPath T p q)
    (x₀ : T.M) :
    ContDiffOn ℝ ∞ (acChartCLM2 (T := T) P.J x₀) (univ ×ˢ (extChartAt T.I x₀).target) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set φ := extChartAt T.I x₀
  set U := φ.target
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  refine contDiffOn_clm_apply.2 fun v => ?_
  intro z₀ hz₀
  have hy₀ : z₀.2 ∈ U := hz₀.2
  have hq₀ : φ.symm z₀.2 ∈ φ.source := φ.map_target hy₀
  have hψ : ContMDiffAt 𝓘(ℝ, T.E) T.I ∞ φ.symm z₀.2 :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt (hUo.mem_nhds hy₀)
  have hsec : ContMDiffAt 𝓘(ℝ, T.E) T.I.tangent ∞
      (fun y : T.E => (⟨φ.symm y, mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v⟩ : TangentBundle T.I T.M))
      z₀.2 := by
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hψ, ?_⟩
    have hsrc : ∀ᶠ y in 𝓝 z₀.2, φ.symm y ∈ φ.source :=
      hψ.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hq₀)
    have htriv : ∀ᶠ y in 𝓝 z₀.2,
        (trivializationAt T.E (TangentSpace T.I) (φ.symm z₀.2)
          ⟨φ.symm y, mfderiv 𝓘(ℝ, T.E) T.I φ.symm y v⟩).2 =
        fderiv ℝ (extChartAt T.I (φ.symm z₀.2) ∘ φ.symm) y v := by
      have hsrc2 : ∀ᶠ y in 𝓝 z₀.2, φ.symm y ∈ (extChartAt T.I (φ.symm z₀.2)).source :=
        hψ.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source (φ.symm z₀.2)).mem_nhds (mem_extChartAt_source _))
      filter_upwards [hsrc, hsrc2, hUo.mem_nhds hy₀] with y _ hy2 hyU
      rw [triv_snd T.I (φ.symm z₀.2) hy2]
      have hd1 : MDifferentiableAt 𝓘(ℝ, T.E) T.I φ.symm y :=
        ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt (hUo.mem_nhds hyU)).mdifferentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      have hd2 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I (φ.symm z₀.2)) (φ.symm y) := by
        have hmem2 : (chartAt T.B (φ.symm z₀.2)).source ∈ 𝓝 (φ.symm y) := by
          rw [← extChartAt_source T.I]
          exact (isOpen_extChartAt_source _).mem_nhds hy2
        exact ((contMDiffOn_extChartAt (n := ∞)).contMDiffAt hmem2).mdifferentiableAt
          (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
      have hcomp := mfderiv_comp y hd2 hd1
      rw [mfderiv_eq_fderiv] at hcomp
      exact (DFunLike.congr_fun hcomp v).symm
    have hcomp_sm : ContDiffAt ℝ ∞ (extChartAt T.I (φ.symm z₀.2) ∘ φ.symm) z₀.2 := by
      have h1 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I (φ.symm z₀.2)) (φ.symm z₀.2) :=
        contMDiffAt_extChartAt
      exact (h1.comp z₀.2 hψ).contDiffAt
    have hfd : ContDiffAt ℝ ∞
        (fun y => fderiv ℝ (extChartAt T.I (φ.symm z₀.2) ∘ φ.symm) y v) z₀.2 :=
      (hcomp_sm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hfd.contMDiffAt.congr_of_eventuallyEq htriv
  have hcompJ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) T.I.tangent ∞
      (fun z : ℝ × T.E =>
        (⟨φ.symm z.2, (P.J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩ :
          TangentBundle T.I T.M)) z₀ :=
    (P.smoothJ _).comp z₀ (contMDiffAt_fst.prod_mk (hsec.comp z₀ contMDiffAt_snd))
  have hres0 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E) ∞
      (fun z : ℝ × T.E =>
        (trivializationAt T.E (TangentSpace T.I) x₀
          ⟨φ.symm z.2, (P.J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩).2) z₀ := by
    have hmem : (⟨φ.symm z₀.2, (P.J z₀.1).endo (φ.symm z₀.2)
        (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z₀.2 v)⟩ : TangentBundle T.I T.M) ∈
        (trivializationAt T.E (TangentSpace T.I) x₀).source := by
      change φ.symm z₀.2 ∈ (chartAt T.B x₀).source
      rwa [← extChartAt_source T.I]
    have htriv_sm : ContMDiffAt T.I.tangent (T.I.prod 𝓘(ℝ, T.E)) ∞
        (trivializationAt T.E (TangentSpace T.I) x₀)
        ⟨φ.symm z₀.2, (P.J z₀.1).endo (φ.symm z₀.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z₀.2 v)⟩ :=
      (trivializationAt T.E (TangentSpace T.I) x₀).contMDiffOn.contMDiffAt
        ((trivializationAt T.E (TangentSpace T.I) x₀).open_source.mem_nhds hmem)
    exact (htriv_sm.comp z₀ hcompJ).snd
  have hres : ContDiffAt ℝ ∞
      (fun z : ℝ × T.E =>
        (trivializationAt T.E (TangentSpace T.I) x₀
          ⟨φ.symm z.2, (P.J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩).2) z₀ := by
    rw [contMDiffAt_iff] at hres0
    have h2 := hres0.2
    have hrange : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) = univ := by
      ext ⟨a, b⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(a, b), rfl⟩⟩
    simp only [extChartAt_prod, extChartAt_model_space_eq_id, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      ModelWithCorners.prod_apply, modelWithCornersSelf_coe, hrange,
      Function.comp_def, Prod.map_apply, id_eq, contDiffWithinAt_univ] at h2
    exact h2
  have hev : (fun z : ℝ × T.E => acChartCLM2 (T := T) P.J x₀ z v) =ᶠ[𝓝 z₀]
      (fun z : ℝ × T.E =>
        (trivializationAt T.E (TangentSpace T.I) x₀
          ⟨φ.symm z.2, (P.J z.1).endo (φ.symm z.2) (mfderiv 𝓘(ℝ, T.E) T.I φ.symm z.2 v)⟩).2) := by
    filter_upwards [(isOpen_univ.prod hUo).mem_nhds hz₀] with z hz
    rw [triv_snd T.I x₀ (φ.map_target hz.2)]
    rfl
  exact (hres.congr_of_eventuallyEq hev).contDiffWithinAt

theorem contDiffOn_jCoord' {p q : FloerEnd T} (P : FloerCylinderPath T p q)
    (x₀ : T.M) (v : T.E) :
    ContDiffOn ℝ ∞ (P.jCoord x₀ v) (univ ×ˢ (extChartAt T.I x₀).target) :=
  (contDiffOn_acChartCLM2_of_path P x₀).clm_apply contDiffOn_const

theorem contDiffOn_acChartCLM2_const_slice {p q : FloerEnd T} (P : FloerCylinderPath T p q)
    {J₀ : AlmostComplexStructure T.I T.M} {s₀ : ℝ} (hs₀ : P.J s₀ = J₀) (x₀ : T.M) :
    ContDiffOn ℝ ∞ (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J₀) x₀ (0, y))
      (extChartAt T.I x₀).target := by
  have h1 := (contDiffOn_acChartCLM2_of_path P x₀).comp
    ((contDiff_const (c := s₀)).prod contDiff_id).contDiffOn
    (fun y hy => ⟨mem_univ _, hy⟩)
  refine h1.congr fun y _ => ?_
  simp only [acChartCLM2, Function.comp_apply, id_eq, hs₀]

theorem floerCylinderPath_atMinus_compat' {p q : FloerEnd T} (P : FloerCylinderPath T p q) :
    ∃ s₀ : ℝ, P.J s₀ = P.minus ∧ T.σ.IsCompatibleWith P.minus := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 P.atMinus
  exact ⟨a, (ha a le_rfl).2, (ha a le_rfl).2 ▸ P.compatible a⟩

theorem floerCylinderPath_atPlus_compat' {p q : FloerEnd T} (P : FloerCylinderPath T p q) :
    ∃ s₀ : ℝ, P.J s₀ = P.plus ∧ T.σ.IsCompatibleWith P.plus := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 P.atPlus
  exact ⟨a, (ha a le_rfl).2, (ha a le_rfl).2 ▸ P.compatible a⟩

private theorem contMDiff_of_acChartCLM2
    (J : ℝ → AlmostComplexStructure T.I T.M)
    (hchart : ∀ x₀ : T.M,
      ContDiffOn ℝ ∞ (acChartCLM2 (T := T) J x₀) (univ ×ˢ (extChartAt T.I x₀).target)) :
    letI := T.σ.manifold
    ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
      (fun z : ℝ × TangentBundle T.I T.M =>
        (⟨z.2.1, (J z.1).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  intro z₀
  set x₀ := z₀.2.1
  set φ := extChartAt T.I x₀
  set U := φ.target
  have hUo : IsOpen U := isOpen_extChartAt_target x₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiffAt_proj (TangentSpace T.I)).comp (f := Prod.snd) z₀ contMDiffAt_snd, ?_⟩
  have htriv_id : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I.tangent) 𝓘(ℝ, T.E) ∞
      (fun z : ℝ × TangentBundle T.I T.M =>
        (trivializationAt T.E (TangentSpace T.I) x₀ z.2).2) z₀ := by
    have h1 : ContMDiffAt T.I.tangent T.I.tangent ∞
        (id : TangentBundle T.I T.M → TangentBundle T.I T.M) z₀.2 := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace] at h1
    exact h1.2.comp z₀ contMDiffAt_snd
  have hbase : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) ∞
      (fun z : ℝ × TangentBundle T.I T.M => (z.1, φ z.2.1)) z₀ := by
    refine contMDiffAt_fst.prod_mk ?_
    have hφ : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ φ x₀ := contMDiffAt_extChartAt
    exact hφ.comp z₀
      ((Bundle.contMDiffAt_proj (TangentSpace T.I)).comp (f := Prod.snd) z₀ contMDiffAt_snd)
  have hmat : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E →L[ℝ] T.E) ∞
      (acChartCLM2 (T := T) J x₀) (z₀.1, φ x₀) := by
    have hf : ContDiffAt ℝ ∞ (acChartCLM2 (T := T) J x₀) (z₀.1, φ x₀) :=
      (hchart x₀).contDiffAt ((isOpen_univ.prod hUo).mem_nhds (x := (z₀.1, φ x₀))
        ⟨mem_univ _, mem_extChartAt_target x₀⟩)
    rw [contMDiffAt_iff]
    exact ⟨hf.continuousAt, by simpa [extChartAt_prod] using hf.contDiffWithinAt⟩
  have hsrc : ∀ᶠ z : ℝ × TangentBundle T.I T.M in 𝓝 z₀, z.2.1 ∈ φ.source := by
    have hc : ContinuousAt (fun z : ℝ × TangentBundle T.I T.M => z.2.1) z₀ :=
      (FiberBundle.continuous_proj T.E (TangentSpace T.I)).continuousAt.comp continuousAt_snd
    exact hc.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  refine ((hmat.comp z₀ hbase).clm_apply htriv_id).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with z hz
  rw [triv_snd T.I x₀ hz, triv_snd T.I x₀ hz]
  change mfderiv T.I 𝓘(ℝ, T.E) φ z.2.1 ((J z.1).endo z.2.1 z.2.2) =
    mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ z.2.1))
      ((J z.1).endo (φ.symm (φ z.2.1))
        (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ z.2.1) (mfderiv T.I 𝓘(ℝ, T.E) φ z.2.1 z.2.2)))
  have hback : φ.symm (φ z.2.1) = z.2.1 := φ.left_inv hz
  have hid : mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ z.2.1) (mfderiv T.I 𝓘(ℝ, T.E) φ z.2.1 z.2.2) =
      z.2.2 := (chartEquiv T.I x₀ hz).symm_apply_apply z.2.2
  rw [hid, hback]

def interpAC2 (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁)
    (hsm₀ : ∀ x₀ : T.M, ContDiffOn ℝ ∞
      (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J₀) x₀ (0, y)) (extChartAt T.I x₀).target)
    (hsm₁ : ∀ x₀ : T.M, ContDiffOn ℝ ∞
      (fun y : T.E => acChartCLM2 (T := T) (fun _ : ℝ => J₁) x₀ (0, y)) (extChartAt T.I x₀).target) :
    AlmostComplexStructure T.I T.M where
  manifold := T.σ.manifold
  finite := T.σ.finite
  endo x := interpJEndo2 (T := T) t J₀ J₁ x
  sq x v := by
    haveI := T.σ.finite
    haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
    exact (interpMetric2_good t h₀ h₁ x).jOp_sq v
  smooth Y hY := by
    haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
    haveI := T.σ.manifold
    haveI := T.σ.finite
    intro x₀
    set φ := extChartAt T.I x₀
    set U := φ.target
    have hUo : IsOpen U := isOpen_extChartAt_target x₀
    let g : T.E → ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) := fun y =>
      (t, y, acChartCLM2 (T := T) (fun _ : ℝ => J₀) x₀ (0, y),
        acChartCLM2 (T := T) (fun _ : ℝ => J₁) x₀ (0, y))
    have hg_sm : ContDiffOn ℝ ∞ g U :=
      contDiffOn_const.prod (contDiffOn_id.prod ((hsm₀ x₀).prod (hsm₁ x₀)))
    have hg_mem : ∀ y ∈ U, g y ∈ symJOpDom (T := T) x₀ := fun y hy =>
      (symJOpChart_eq_interp x₀ t h₀ h₁ hy).1
    have hch : ContDiffOn ℝ ∞ (fun y : T.E => symJOpChart (T := T) x₀ (g y)) U :=
      (contDiffOn_symJOpChart x₀).comp hg_sm hg_mem
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hYv : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞
        (fun x : T.M => (trivializationAt T.E (TangentSpace T.I) x₀ ⟨x, Y x⟩).2) x₀ :=
      ((Bundle.contMDiffAt_totalSpace _ _).1 (hY x₀)).2
    have hmat : ContMDiffAt T.I 𝓘(ℝ, T.E →L[ℝ] T.E) ∞
        (fun x : T.M => symJOpChart (T := T) x₀ (g (φ x))) x₀ :=
      (hch.contDiffAt (hUo.mem_nhds (mem_extChartAt_target x₀))).contMDiffAt.comp
        x₀ contMDiffAt_extChartAt
    have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source :=
      (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
    refine (hmat.clm_apply hYv).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with x hx
    rw [triv_snd T.I x₀ hx, triv_snd T.I x₀ hx]
    have hφx : φ x ∈ U := φ.map_source hx
    dsimp only [g, acChartCLM2]
    rw [(symJOpChart_eq_interp x₀ t h₀ h₁ hφx).2]
    have hback : φ.symm (φ x) = x := φ.left_inv hx
    have hid : mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x) (mfderiv T.I 𝓘(ℝ, T.E) φ x (Y x)) = Y x :=
      (chartEquiv T.I x₀ hx).symm_apply_apply (Y x)
    change mfderiv T.I 𝓘(ℝ, T.E) φ x (interpJEndo2 (T := T) t J₀ J₁ x (Y x)) =
      mfderiv T.I 𝓘(ℝ, T.E) φ (φ.symm (φ x))
        (interpJEndo2 (T := T) t J₀ J₁ (φ.symm (φ x))
          (mfderiv 𝓘(ℝ, T.E) T.I φ.symm (φ x) (mfderiv T.I 𝓘(ℝ, T.E) φ x (Y x))))
    rw [hid, hback]

theorem interpAC2_compatible (t : ℝ) {J₀ J₁ : AlmostComplexStructure T.I T.M}
    (h₀ : T.σ.IsCompatibleWith J₀) (h₁ : T.σ.IsCompatibleWith J₁)
    (hsm₀ hsm₁) : T.σ.IsCompatibleWith (interpAC2 t h₀ h₁ hsm₀ hsm₁) := by
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  exact ⟨fun x v hv => (interpMetric2_good t h₀ h₁ x).jOp_tame hv,
    fun x u v => (interpMetric2_good t h₀ h₁ x).jOp_compat u v⟩

def interpPath2 {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) (t : ℝ) :
    FloerCylinderPath T p q :=
  let hmin₀ := floerCylinderPath_atMinus_compat' P₀
  let hmin₁ := floerCylinderPath_atMinus_compat' P₁
  let hpls₀ := floerCylinderPath_atPlus_compat' P₀
  let hpls₁ := floerCylinderPath_atPlus_compat' P₁
  let Jfam : ℝ → AlmostComplexStructure T.I T.M := fun s =>
    interpAC2 t (P₀.compatible s) (P₁.compatible s)
      (fun x₀ => contDiffOn_acChartCLM2_const_slice P₀ (s₀ := s) rfl x₀)
      (fun x₀ => contDiffOn_acChartCLM2_const_slice P₁ (s₀ := s) rfl x₀)
  { H := fun s x θ =>
      (1 - Real.smoothTransition t) * P₀.H s x θ + Real.smoothTransition t * P₁.H s x θ
    smoothH := by
      haveI := T.σ.manifold
      exact (contMDiff_const.mul P₀.smoothH).add (contMDiff_const.mul P₁.smoothH)
    J := Jfam
    smoothJ := by
      refine contMDiff_of_acChartCLM2 (T := T) Jfam fun x₀ => ?_
      let g : ℝ × T.E → ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) := fun z =>
        (t, z.2, acChartCLM2 (T := T) P₀.J x₀ z, acChartCLM2 (T := T) P₁.J x₀ z)
      have hg_sm : ContDiffOn ℝ ∞ g (univ ×ˢ (extChartAt T.I x₀).target) :=
        contDiffOn_const.prod (contDiff_snd.contDiffOn.prod
          ((contDiffOn_acChartCLM2_of_path P₀ x₀).prod (contDiffOn_acChartCLM2_of_path P₁ x₀)))
      have hcomp := (contDiffOn_symJOpChart (T := T) x₀).comp hg_sm
        fun z hz => (symJOpChart_eq_interp x₀ t (P₀.compatible z.1) (P₁.compatible z.1) hz.2).1
      refine hcomp.congr fun z hz => ?_
      exact ((symJOpChart_eq_interp x₀ t (P₀.compatible z.1) (P₁.compatible z.1) hz.2).2).symm
    compatible := fun s => interpAC2_compatible t (P₀.compatible s) (P₁.compatible s) _ _
    minus := interpAC2 t hmin₀.choose_spec.2 hmin₁.choose_spec.2
      (fun x₀ => contDiffOn_acChartCLM2_const_slice P₀ hmin₀.choose_spec.1 x₀)
      (fun x₀ => contDiffOn_acChartCLM2_const_slice P₁ hmin₁.choose_spec.1 x₀)
    plus := interpAC2 t hpls₀.choose_spec.2 hpls₁.choose_spec.2
      (fun x₀ => contDiffOn_acChartCLM2_const_slice P₀ hpls₀.choose_spec.1 x₀)
      (fun x₀ => contDiffOn_acChartCLM2_const_slice P₁ hpls₁.choose_spec.1 x₀)
    atMinus := by
      filter_upwards [P₀.atMinus, P₁.atMinus] with s hs₀ hs₁
      refine ⟨funext fun x => funext fun θ => by rw [hs₀.1, hs₁.1]; ring,
        almostComplexStructure_ext' (funext fun x => by
          change interpJEndo2 (T := T) t (P₀.J s) (P₁.J s) x =
            interpJEndo2 (T := T) t P₀.minus P₁.minus x
          rw [hs₀.2, hs₁.2])⟩
    atPlus := by
      filter_upwards [P₀.atPlus, P₁.atPlus] with s hs₀ hs₁
      refine ⟨funext fun x => funext fun θ => by rw [hs₀.1, hs₁.1]; ring,
        almostComplexStructure_ext' (funext fun x => by
          change interpJEndo2 (T := T) t (P₀.J s) (P₁.J s) x =
            interpJEndo2 (T := T) t P₀.plus P₁.plus x
          rw [hs₀.2, hs₁.2])⟩ }

theorem interpPath2_zero {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) :
    interpPath2 P₀ P₁ 0 = P₀ := by
  have h0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  cases P₀ with | mk H₀ smH₀ J₀ smJ₀ comp₀ min₀ pls₀ atM₀ atP₀ =>
  dsimp only [interpPath2]
  congr 1
  · funext s x θ; simp [h0]
  · funext s
    refine almostComplexStructure_ext' (funext fun x => ?_)
    exact interpJEndo2_zero (comp₀ s) x
  · refine almostComplexStructure_ext' (funext fun x => ?_)
    have hm := floerCylinderPath_atMinus_compat'
      (FloerCylinderPath.mk H₀ smH₀ J₀ smJ₀ comp₀ min₀ pls₀ atM₀ atP₀)
    exact interpJEndo2_zero hm.choose_spec.2 x
  · refine almostComplexStructure_ext' (funext fun x => ?_)
    have hp := floerCylinderPath_atPlus_compat'
      (FloerCylinderPath.mk H₀ smH₀ J₀ smJ₀ comp₀ min₀ pls₀ atM₀ atP₀)
    exact interpJEndo2_zero hp.choose_spec.2 x

theorem interpPath2_one {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) :
    interpPath2 P₀ P₁ 1 = P₁ := by
  have h1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  cases P₁ with | mk H₁ smH₁ J₁ smJ₁ comp₁ min₁ pls₁ atM₁ atP₁ =>
  dsimp only [interpPath2]
  congr 1
  · funext s x θ; simp [h1]
  · funext s
    refine almostComplexStructure_ext' (funext fun x => ?_)
    exact interpJEndo2_one (comp₁ s) x
  · refine almostComplexStructure_ext' (funext fun x => ?_)
    have hm := floerCylinderPath_atMinus_compat'
      (FloerCylinderPath.mk H₁ smH₁ J₁ smJ₁ comp₁ min₁ pls₁ atM₁ atP₁)
    exact interpJEndo2_one hm.choose_spec.2 x
  · refine almostComplexStructure_ext' (funext fun x => ?_)
    have hp := floerCylinderPath_atPlus_compat'
      (FloerCylinderPath.mk H₁ smH₁ J₁ smJ₁ comp₁ min₁ pls₁ atM₁ atP₁)
    exact interpJEndo2_one hp.choose_spec.2 x

theorem interpPath2_self {p q : FloerEnd T} (P : FloerCylinderPath T p q) (t : ℝ) :
    interpPath2 P P t = P := by
  cases P with | mk H smH J smJ comp min pls atM atP =>
  dsimp only [interpPath2]
  congr 1
  · funext s x θ; ring
  · funext s
    refine almostComplexStructure_ext' (funext fun x => ?_)
    exact interpJEndo2_self t (comp s) x
  · refine almostComplexStructure_ext' (funext fun x => ?_)
    have hm := floerCylinderPath_atMinus_compat'
      (FloerCylinderPath.mk H smH J smJ comp min pls atM atP)
    exact interpJEndo2_self t hm.choose_spec.2 x
  · refine almostComplexStructure_ext' (funext fun x => ?_)
    have hp := floerCylinderPath_atPlus_compat'
      (FloerCylinderPath.mk H smH J smJ comp min pls atM atP)
    exact interpJEndo2_self t hp.choose_spec.2 x

theorem interpPath2_left {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) {R : ℕ}
    (h₀ : ∀ s : ℝ, s ≤ -(R : ℝ) → P₀.H s = q.H ∧ P₀.J s = P₀.minus)
    (h₁ : ∀ s : ℝ, s ≤ -(R : ℝ) → P₁.H s = q.H ∧ P₁.J s = P₁.minus)
    (t : ℝ) :
    ∀ s : ℝ, s ≤ -(R : ℝ) →
      (interpPath2 P₀ P₁ t).H s = q.H ∧ (interpPath2 P₀ P₁ t).J s = (interpPath2 P₀ P₁ t).minus := by
  intro s hs
  refine ⟨funext fun x => funext fun θ => by
    change (1 - Real.smoothTransition t) * P₀.H s x θ +
        Real.smoothTransition t * P₁.H s x θ = q.H x θ
    rw [(h₀ s hs).1, (h₁ s hs).1]; ring,
    almostComplexStructure_ext' (funext fun x => by
      change interpJEndo2 (T := T) t (P₀.J s) (P₁.J s) x =
        interpJEndo2 (T := T) t P₀.minus P₁.minus x
      rw [(h₀ s hs).2, (h₁ s hs).2])⟩

theorem interpPath2_right {p q : FloerEnd T} (P₀ P₁ : FloerCylinderPath T p q) {R : ℕ}
    (h₀ : ∀ s : ℝ, (R : ℝ) ≤ s → P₀.H s = p.H ∧ P₀.J s = P₀.plus)
    (h₁ : ∀ s : ℝ, (R : ℝ) ≤ s → P₁.H s = p.H ∧ P₁.J s = P₁.plus)
    (t : ℝ) :
    ∀ s : ℝ, (R : ℝ) ≤ s →
      (interpPath2 P₀ P₁ t).H s = p.H ∧ (interpPath2 P₀ P₁ t).J s = (interpPath2 P₀ P₁ t).plus := by
  intro s hs
  refine ⟨funext fun x => funext fun θ => by
    change (1 - Real.smoothTransition t) * P₀.H s x θ +
        Real.smoothTransition t * P₁.H s x θ = p.H x θ
    rw [(h₀ s hs).1, (h₁ s hs).1]; ring,
    almostComplexStructure_ext' (funext fun x => by
      change interpJEndo2 (T := T) t (P₀.J s) (P₁.J s) x =
        interpJEndo2 (T := T) t P₀.plus P₁.plus x
      rw [(h₀ s hs).2, (h₁ s hs).2])⟩

/-- Joint continuity of `iteratedFDeriv ℝ m` of `acChartCLM2 ((γ s).path.J) x₀` for a continuous
`FloerStage` loop `γ`. -/
theorem continuousOn_iteratedFDeriv_acChartCLM2_loop {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (x₀ : T.M) (m : ℕ) :
    ContinuousOn
      (fun z : unitInterval × (ℝ × T.E) =>
        iteratedFDeriv ℝ m (acChartCLM2 (T := T) (γ z.1).path.J x₀) z.2)
      (univ ×ˢ (univ ×ˢ (extChartAt T.I x₀).target)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  set U : Set (ℝ × T.E) := univ ×ˢ (extChartAt T.I x₀).target
  have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x₀)
  let b : Basis (Fin (Module.finrank ℝ T.E)) ℝ T.E := Module.finBasis ℝ T.E
  let evalB : (T.E →L[ℝ] T.E) ≃L[ℝ] (Fin (Module.finrank ℝ T.E) → T.E) :=
    (LinearEquiv.ofBijective
      ({ toFun := fun A i => A (b i)
         map_add' := fun A B => by ext i; simp
         map_smul' := fun c A => by ext i; simp } :
        (T.E →L[ℝ] T.E) →ₗ[ℝ] (Fin (Module.finrank ℝ T.E) → T.E))
      ⟨fun A B h => by
        have hlin : A.toLinearMap = B.toLinearMap := b.ext fun i => congrFun h i
        ext v; exact congrArg (fun f : T.E →ₗ[ℝ] T.E => f v) hlin,
       fun f => ⟨(b.constr ℝ f).toContinuousLinearMap, by ext i; simp⟩⟩).toContinuousLinearEquiv
  have hcomp_cont : ∀ i : Fin (Module.finrank ℝ T.E),
      ContinuousOn (fun z : unitInterval × (ℝ × T.E) =>
        iteratedFDeriv ℝ m ((γ z.1).path.jCoord x₀ (b i)) z.2) (univ ×ˢ U) := by
    intro i
    refine continuousOn_of_compact_unif hUo
      (fun s y => iteratedFDeriv ℝ m ((γ s).path.jCoord x₀ (b i)) y)
      (fun s y hy => ((contDiffOn_jCoord' (γ s).path x₀ (b i)).contDiffAt
        (hUo.mem_nhds hy)).iteratedFDeriv_right (m := 0) (i := m)
        (by exact_mod_cast (le_top : (0 : ℕ∞) + m ≤ ⊤)) |>.continuousAt.continuousWithinAt)
      (fun s₀ K hKc hKU ε hε => ?_)
    have hbas : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
        {z | ∀ y ∈ K,
          ‖iteratedFDeriv ℝ m (z.1.jCoord x₀ (b i)) y -
            iteratedFDeriv ℝ m ((γ s₀).path.jCoord x₀ (b i)) y‖ < ε} :=
      FloerBasic.j (γ s₀).path x₀ (b i) m K hKc (fun z hz => (hKU hz).2) ε hε
    have hopen : IsOpen (γ ⁻¹' (FloerStage.view ⁻¹'
        {z | ∀ y ∈ K,
          ‖iteratedFDeriv ℝ m (z.1.jCoord x₀ (b i)) y -
            iteratedFDeriv ℝ m ((γ s₀).path.jCoord x₀ (b i)) y‖ < ε})) :=
      (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 hγ)
    exact hopen.mem_nhds fun y _ => by simpa [FloerStage.view] using hε
  let singleCLM : ∀ i : Fin (Module.finrank ℝ T.E), T.E →L[ℝ] (Fin (Module.finrank ℝ T.E) → T.E) :=
    fun i => (LinearMap.single (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ T.E) => T.E) i).toContinuousLinearMap
  have hpi : ContinuousOn (fun z : unitInterval × (ℝ × T.E) =>
      iteratedFDeriv ℝ m (fun y => evalB (acChartCLM2 (T := T) (γ z.1).path.J x₀ y)) z.2)
      (univ ×ˢ U) := by
    have h1 : ContinuousOn (fun z : unitInterval × (ℝ × T.E) =>
        ∑ i : Fin (Module.finrank ℝ T.E),
          (singleCLM i).compContinuousMultilinearMap
            (iteratedFDeriv ℝ m ((γ z.1).path.jCoord x₀ (b i)) z.2)) (univ ×ˢ U) := by
      refine continuousOn_finset_sum Finset.univ fun i _ => ?_
      exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => ℝ × T.E) T.E
        (Fin (Module.finrank ℝ T.E) → T.E) (singleCLM i)).continuous.comp_continuousOn
        (hcomp_cont i)
    refine h1.congr fun z hz => ?_
    ext v i
    have hsm : ContDiffAt ℝ m (fun y => evalB (acChartCLM2 (T := T) (γ z.1).path.J x₀ y)) z.2 :=
      ((evalB.contDiff.comp_contDiffOn (contDiffOn_acChartCLM2_of_path (γ z.1).path x₀)).contDiffAt
        (hUo.mem_nhds hz.2)).of_le (by exact_mod_cast le_top)
    have heq := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (Module.finrank ℝ T.E) => T.E) i).iteratedFDeriv_comp_left hsm (i := m) le_rfl
    have hfun : (fun y => evalB (acChartCLM2 (T := T) (γ z.1).path.J x₀ y) i) =
        (γ z.1).path.jCoord x₀ (b i) := by
      funext y; rfl
    have hev := congrArg (fun M => M v) heq
    simp only [ContinuousMultilinearMap.sum_apply, Finset.sum_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, singleCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.single_apply,
      Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, hfun] using hev.symm
  have hres := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => ℝ × T.E)
    (Fin (Module.finrank ℝ T.E) → T.E) (T.E →L[ℝ] T.E) evalB.symm.toContinuousLinearMap).continuous.comp_continuousOn hpi
  refine hres.congr fun z hz => ?_
  have hsm : ContDiffAt ℝ m (fun y => evalB (acChartCLM2 (T := T) (γ z.1).path.J x₀ y)) z.2 :=
    ((evalB.contDiff.comp_contDiffOn (contDiffOn_acChartCLM2_of_path (γ z.1).path x₀)).contDiffAt
      (hUo.mem_nhds hz.2)).of_le (by exact_mod_cast le_top)
  have heq := (evalB.symm : (Fin (Module.finrank ℝ T.E) → T.E) →L[ℝ] (T.E →L[ℝ] T.E)).iteratedFDeriv_comp_left hsm (i := m) le_rfl
  have hfun : ((evalB.symm : (Fin (Module.finrank ℝ T.E) → T.E) →L[ℝ] (T.E →L[ℝ] T.E)) ∘
      fun y => evalB (acChartCLM2 (T := T) (γ z.1).path.J x₀ y)) =
      acChartCLM2 (T := T) (γ z.1).path.J x₀ := by
    funext y; exact evalB.symm_apply_apply _
  rw [hfun] at heq
  exact heq

private theorem continuousOn_iteratedFDeriv_prod {Λ F A B : Type}
    [TopologicalSpace Λ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set F} (hUo : IsOpen U) (m : ℕ)
    (f : Λ → F → A) (h : Λ → F → B)
    (hf_sm : ∀ a, ContDiffOn ℝ ∞ (f a) U)
    (hh_sm : ∀ a, ContDiffOn ℝ ∞ (h a) U)
    (hf_c : ContinuousOn (fun z : Λ × F => iteratedFDeriv ℝ m (f z.1) z.2) (univ ×ˢ U))
    (hh_c : ContinuousOn (fun z : Λ × F => iteratedFDeriv ℝ m (h z.1) z.2) (univ ×ˢ U)) :
    ContinuousOn (fun z : Λ × F => iteratedFDeriv ℝ m (fun y => (f z.1 y, h z.1 y)) z.2)
      (univ ×ˢ U) := by
  have hprod : ContinuousOn (fun z : Λ × F =>
      (iteratedFDeriv ℝ m (f z.1) z.2).prod (iteratedFDeriv ℝ m (h z.1) z.2)) (univ ×ˢ U) :=
    (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => F) A B).continuous.comp_continuousOn
      (hf_c.prod hh_c)
  refine hprod.congr fun z hz => ?_
  have hf_at : ContDiffAt ℝ m (f z.1) z.2 :=
    ((hf_sm z.1).contDiffAt (hUo.mem_nhds hz.2)).of_le (by exact_mod_cast le_top)
  have hh_at : ContDiffAt ℝ m (h z.1) z.2 :=
    ((hh_sm z.1).contDiffAt (hUo.mem_nhds hz.2)).of_le (by exact_mod_cast le_top)
  ext v
  · have h1 := (ContinuousLinearMap.fst ℝ A B).iteratedFDeriv_comp_left (hf_at.prod hh_at) (i := m) le_rfl
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.prod_apply, ContinuousLinearMap.coe_fst'] using
      congrArg (fun M => M v) h1.symm
  · have h2 := (ContinuousLinearMap.snd ℝ A B).iteratedFDeriv_comp_left (hf_at.prod hh_at) (i := m) le_rfl
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.prod_apply, ContinuousLinearMap.coe_snd'] using
      congrArg (fun M => M v) h2.symm

/-- Joint continuity of `iteratedFDeriv ℝ j` of `acChartCLM2 ((interpPath2 (γ s).path P₁ r).J) x₀`. -/
theorem continuousOn_iteratedFDeriv_interpPath2 {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (P₁ : FloerCylinderPath T p q) (x₀ : T.M) (j : ℕ) :
    ContinuousOn
      (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
        iteratedFDeriv ℝ j (acChartCLM2 (T := T) (interpPath2 (γ z.1.2).path P₁ z.1.1.1).J x₀) z.2)
      (univ ×ˢ (univ ×ˢ (extChartAt T.I x₀).target)) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  set U : Set (ℝ × T.E) := univ ×ˢ (extChartAt T.I x₀).target
  have hUo : IsOpen U := isOpen_univ.prod (isOpen_extChartAt_target x₀)
  let g : (unitInterval × unitInterval) → (ℝ × T.E) →
      ℝ × T.E × (T.E →L[ℝ] T.E) × (T.E →L[ℝ] T.E) :=
    fun rs z => (rs.1.1, z.2, acChartCLM2 (T := T) (γ rs.2).path.J x₀ z,
      acChartCLM2 (T := T) P₁.J x₀ z)
  have hg_sm : ∀ rs ∈ (univ : Set (unitInterval × unitInterval)), ContDiffOn ℝ ∞ (g rs) U :=
    fun rs _ => contDiffOn_const.prod (contDiff_snd.contDiffOn.prod
      ((contDiffOn_acChartCLM2_of_path (γ rs.2).path x₀).prod (contDiffOn_acChartCLM2_of_path P₁ x₀)))
  have hg_mem : ∀ rs ∈ (univ : Set (unitInterval × unitInterval)), ∀ z ∈ U,
      g rs z ∈ symJOpDom (T := T) x₀ :=
    fun rs _ z hz =>
      (symJOpChart_eq_interp x₀ rs.1.1 ((γ rs.2).path.compatible z.1) (P₁.compatible z.1) hz.2).1
  have hg_cont : ∀ m ≤ j,
      ContinuousOn (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
        iteratedFDeriv ℝ m (g z.1) z.2) (univ ×ˢ U) := by
    intro m _
    have hc1 : ContinuousOn (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
        iteratedFDeriv ℝ m (fun _ : ℝ × T.E => z.1.1.1) z.2) (univ ×ˢ U) := by
      cases m with
      | zero =>
        have heq : (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
            iteratedFDeriv ℝ 0 (fun _ : ℝ × T.E => z.1.1.1) z.2) =
            (continuousMultilinearCurryFin0 ℝ (ℝ × T.E) ℝ).symm ∘
              (fun z : (unitInterval × unitInterval) × (ℝ × T.E) => z.1.1.1) := by
          funext z; ext v
          simp [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.uncurry0_apply]
        rw [heq]
        exact (continuousMultilinearCurryFin0 ℝ (ℝ × T.E) ℝ).symm.continuous.comp_continuousOn
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).continuousOn
      | succ m =>
        have hzero : (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
            iteratedFDeriv ℝ (m + 1) (fun _ : ℝ × T.E => z.1.1.1) z.2) = fun _ => 0 := by
          funext z; exact congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) _) z.2
        rw [hzero]; exact continuousOn_const
    have hc2 : ContinuousOn (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
        iteratedFDeriv ℝ m (fun y : ℝ × T.E => y.2) z.2) (univ ×ˢ U) :=
      (((contDiff_snd : ContDiff ℝ ∞ (fun y : ℝ × T.E => y.2)).continuous_iteratedFDeriv
        (m := m) (by exact_mod_cast le_top)).comp continuous_snd).continuousOn
    have hc3 : ContinuousOn (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
        iteratedFDeriv ℝ m (acChartCLM2 (T := T) (γ z.1.2).path.J x₀) z.2) (univ ×ˢ U) := by
      have hloop := continuousOn_iteratedFDeriv_acChartCLM2_loop γ hγ x₀ m
      exact hloop.comp (f := fun z : (unitInterval × unitInterval) × (ℝ × T.E) => (z.1.2, z.2))
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd).continuousOn
        fun z hz => ⟨mem_univ _, hz.2⟩
    have hc4 : ContinuousOn (fun z : (unitInterval × unitInterval) × (ℝ × T.E) =>
        iteratedFDeriv ℝ m (acChartCLM2 (T := T) P₁.J x₀) z.2) (univ ×ˢ U) := by
      have hsm := contDiffOn_acChartCLM2_of_path P₁ x₀
      have hcont : ContinuousOn (iteratedFDeriv ℝ m (acChartCLM2 (T := T) P₁.J x₀)) U :=
        fun y hy => ((hsm.contDiffAt (hUo.mem_nhds hy)).iteratedFDeriv_right (m := 0) (i := m)
          (by exact_mod_cast (le_top : (0 : ℕ∞) + m ≤ ⊤))).continuousAt.continuousWithinAt
      exact hcont.comp continuous_snd.continuousOn fun _ hz => hz.2
    have h34 := continuousOn_iteratedFDeriv_prod hUo m
      (fun rs : unitInterval × unitInterval => acChartCLM2 (T := T) (γ rs.2).path.J x₀)
      (fun _ => acChartCLM2 (T := T) P₁.J x₀)
      (fun rs => contDiffOn_acChartCLM2_of_path (γ rs.2).path x₀)
      (fun _ => contDiffOn_acChartCLM2_of_path P₁ x₀) hc3 hc4
    have h234 := continuousOn_iteratedFDeriv_prod hUo m
      (fun _ : unitInterval × unitInterval => fun y : ℝ × T.E => y.2)
      (fun rs y => (acChartCLM2 (T := T) (γ rs.2).path.J x₀ y, acChartCLM2 (T := T) P₁.J x₀ y))
      (fun _ => contDiff_snd.contDiffOn)
      (fun rs => (contDiffOn_acChartCLM2_of_path (γ rs.2).path x₀).prod
        (contDiffOn_acChartCLM2_of_path P₁ x₀)) hc2 h34
    exact continuousOn_iteratedFDeriv_prod hUo m
      (fun rs : unitInterval × unitInterval => fun _ : ℝ × T.E => rs.1.1)
      (fun rs y => (y.2, acChartCLM2 (T := T) (γ rs.2).path.J x₀ y, acChartCLM2 (T := T) P₁.J x₀ y))
      (fun _ => contDiffOn_const)
      (fun rs => contDiff_snd.contDiffOn.prod
        ((contDiffOn_acChartCLM2_of_path (γ rs.2).path x₀).prod
          (contDiffOn_acChartCLM2_of_path P₁ x₀))) hc1 h234
  have hcomp := continuousOn_iteratedFDeriv_comp hUo (isOpen_symJOpDom (T := T) x₀)
    (symJOpChart (T := T) x₀) (contDiffOn_symJOpChart (T := T) x₀) g hg_sm hg_mem j hg_cont
  refine hcomp.congr fun z hz => ?_
  have hev : (fun y => symJOpChart (T := T) x₀ (g z.1 y)) =ᶠ[𝓝 z.2]
      acChartCLM2 (T := T) (interpPath2 (γ z.1.2).path P₁ z.1.1.1).J x₀ := by
    filter_upwards [hUo.mem_nhds hz.2] with y hy
    exact (symJOpChart_eq_interp x₀ z.1.1.1 ((γ z.1.2).path.compatible y.1) (P₁.compatible y.1) hy.2).2
  exact (iteratedFDeriv_congr_of_eventuallyEq hev j).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
