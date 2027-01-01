import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.LiftRealize

/-!
# Perturbation evaluation smoothness on ordinary cover charts

Exposes `pertEval` and `pertEval_contDiffAt` publicly for use in both the model-chart
and gluing-ray perturbation derivative decompositions in `PertId.lean`.
-/

noncomputable section

set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

section PertEval

private lemma nat_le_infty' (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by
  simpa using (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

private theorem movingIdentification_smooth_vertical' (d : ThickeningDatum g n atlas J)
    {u : a.domain.curve.C → X} {φ : a.domain.curve.C → d.C}
    (hφ : movingIdentification d a.domain u φ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r)) ∞
      (fun z : a.domain.curve.N => φ (a.domain.curve.ν z)) ∧
    ∀ z (v : TangentSpace 𝓘(ℝ, ℂ) z),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r))
        (fun z : a.domain.curve.N => φ (a.domain.curve.ν z)) z v ∈
        d.family.vertical (φ (a.domain.curve.ν z)) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, DM.TotalModel g (n + d.r)) ∞ d.C := d.family.geom.total
  obtain ⟨_, _, m, iso, hval, -⟩ := hφ
  let ψ : a.domain.curve.N → (d.family.geom.norm m).surface.carrier :=
    fun z => d.family.norm m (iso.lift z)
  have hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ :=
    contMDiff_real_of_complex ((d.family.norm m).contMDiff.comp iso.lift.contMDiff)
  have hfeq : (fun z : a.domain.curve.N => φ (a.domain.curve.ν z)) =
      fun z => ((d.family.geom.norm m).ν (ψ z)).val := by
    funext z
    rw [hval, iso.hom_ν z]
    exact congrArg Subtype.val (d.family.descent m _)
  refine ⟨by rw [hfeq]; exact (d.family.geom.norm m).smooth.comp hψ, fun z v => ?_⟩
  have key : ∀ Ψ : a.domain.curve.N → d.C,
      Ψ = (fun q => ((d.family.geom.norm m).ν (ψ q)).val) →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r)) Ψ z v ∈ d.family.vertical (Ψ z) := by
    intro Ψ hΨ; subst hΨ
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
      (I'' := 𝓘(ℝ, DM.TotalModel g (n + d.r))) z
      (g := fun q => ((d.family.geom.norm m).ν q).val) (f := ψ)
      ((d.family.geom.norm m).smooth.mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel g (n + d.r))
      ((fun q => ((d.family.geom.norm m).ν q).val) ∘ ψ) z v ∈ _
    rw [h1]
    exact (d.family.geom.norm m).vertical (ψ z) _
  exact key _ hfeq

private theorem extChartAt_tangent_apply' {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {x : M} (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ⟨x, v⟩ =
      (chartAt E x₀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v) := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (mod_cast le_top)
  ext
  · rfl
  · change (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x) (achart E x₀) x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x :=
      ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
        (mod_cast le_top)).mdifferentiableAt ((chartAt E x₀).open_source.mem_nhds hx)
    rw [mfderiv, if_pos hd]
    rfl

private theorem extChartAt_tangent_symm_apply' {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {q : E} (hq : q ∈ (chartAt E x₀).target) (w : E) :
    (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).symm (q, w) =
      ⟨(chartAt E x₀).symm q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm q w⟩ := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c := chartAt E x₀
  set x := c.symm q
  have hx : x ∈ c.source := c.map_target hq
  have hmem : (⟨x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q w⟩ : TangentBundle 𝓘(ℝ, E) M) ∈
      (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).source := by
    rw [extChartAt_source]
    simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
      PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    refine ⟨hx, ?_⟩
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, _⟩).1 ∈ c.source
    rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).coe_fst
      (by rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).source_eq]; exact hx)]
    exact hx
  have hmap : extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)
      ⟨x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q w⟩ = (q, w) := by
    rw [extChartAt_tangent_apply' x₀ hx]
    ext
    · exact c.right_inv hq
    · have hev : c ∘ c.symm =ᶠ[𝓝 q] id :=
        Filter.eventually_of_mem (c.open_target.mem_nhds hq) fun y hy => c.right_inv hy
      have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
        ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
          (mod_cast le_top)).mdifferentiableAt (c.open_source.mem_nhds hx)
      have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q :=
        ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
          (mod_cast le_top)).mdifferentiableAt (c.open_target.mem_nhds hq)
      have hcid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q) =
          ContinuousLinearMap.id ℝ E := by
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) q hd1 hd2
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ c.symm) q = _ at hcomp
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp
        exact hcomp.symm
      exact congrArg (fun L => L w) hcid
  rw [← hmap]
  exact (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).left_inv hmem

/-- Single-index perturbation evaluation in chart `(H.coord i, chartAt V (H.center i), H.frame)`. -/
def pertEval {k₁ : ℕ} {M₁ : Model a k₁ 2} (b₁ : Chart M₁)
    (H : Cover a) (i : Fin H.count) (j : ι) (e₀ : (α j).E)
    (p : PlaneCoord × M₁.U × V) : Fin H.dim → ℝ :=
  H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) ((chartAt V (H.center i)).symm p.2.2)
    ((α j).pulledForm a.domain (fun _ => (chartAt V (H.center i)).symm p.2.2)
      (b₁.φ p.2.1 j) e₀ ((H.coord i).symm p.1)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm p.1 (planeDir 0))))

/-- Joint `C^{l - 1}` smoothness of `pertEval` near `(y₀, 0, q₀)` and `C^∞` smoothness at `u₁ = 0`. -/
theorem pertEval_contDiffAt {k₁ : ℕ} {M₁ : Model a k₁ 2} (b₁ : Chart M₁)
    (H : Cover a) (i : Fin H.count) (j : ι) (e₀ : (α j).E) (l : ℕ) (hl : 1 ≤ l)
    (hb₁_φ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel g (n + (α j).r)) l
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 j (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius))
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ chartDomain H i)
    {q₀ : V} (hq₀ : q₀ ∈ (chartAt V (H.center i)).target) :
    ContDiffAt ℝ (l - 1 : ℕ) (pertEval b₁ H i j e₀) (y₀, 0, q₀) ∧
    ContDiffAt ℝ ∞ (fun p : PlaneCoord × V => pertEval b₁ H i j e₀ (p.1, 0, p.2)) (y₀, q₀) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N := IsManifold.of_le (n := ∞) (mod_cast le_top)
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let d := α j
  let IC := 𝓘(ℝ, DM.TotalModel g (n + d.r))
  let IB := 𝓘(ℝ, DM.BaseModel g (n + d.r))
  haveI : IsManifold IC ∞ d.C := d.family.geom.total
  haveI : IsManifold IC 1 d.C := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c₀ := chartAt V (H.center i)
  set z₀ := (H.coord i).symm y₀
  set p₀ := a.φ j (a.domain.curve.ν z₀)
  let Φ_C : PlaneCoord × M₁.U → d.C :=
    fun r => b₁.φ r.2 j (a.domain.curve.ν ((H.coord i).symm r.1))
  have hΦ_md : ContMDiffOn (𝓘(ℝ, PlaneCoord).prod 𝓘(ℝ, M₁.U)) IC l Φ_C
      (chartDomain H i ×ˢ b₁.radius) := by
    have hinv : ContMDiffOn (𝓘(ℝ, PlaneCoord).prod 𝓘(ℝ, M₁.U)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U)) ∞
        (fun r : PlaneCoord × M₁.U => ((H.coord i).symm r.1, r.2))
        (chartDomain H i ×ˢ b₁.radius) :=
      (((H.inv i).mono Set.inter_subset_left).comp contMDiffOn_fst fun _ h => h.1).prod_mk
        contMDiffOn_snd
    exact hb₁_φ.comp (hinv.of_le (mod_cast le_top)) fun r hr => ⟨trivial, hr.2⟩
  have hΦ_val0 : Φ_C (y₀, 0) = p₀ := by simp [Φ_C, b₁.extendsMap.1, p₀, z₀]
  obtain ⟨U_away, hU_open, hU_sub, hU_zero⟩ := d.perturbation.away
  by_cases hp₀ : p₀ ∈ U_away
  · let O : Set (PlaneCoord × M₁.U) :=
      (chartDomain H i ×ˢ b₁.radius) ∩ Φ_C ⁻¹' U_away
    have hO_open : IsOpen O :=
      hΦ_md.continuousOn.isOpen_inter_preimage
        ((isOpen_chartDomain H i).prod b₁.isOpen) hU_open
    have hy₀O : (y₀, (0 : M₁.U)) ∈ O := by
      refine ⟨⟨hy₀, b₁.zero_mem⟩, ?_⟩
      change Φ_C (y₀, 0) ∈ U_away; rw [hΦ_val0]; exact hp₀
    have hzero : ∀ r ∈ O, ∀ q : V, pertEval b₁ H i j e₀ (r.1, r.2, q) = 0 := by
      intro r hr q
      unfold pertEval ThickeningDatum.pulledForm
      dsimp only
      split_ifs with hc
      · rw [hU_zero e₀ _ hc.1 hr.2]; simp
      · simp
    refine ⟨(contDiffAt_const (c := (0 : Fin H.dim → ℝ))).congr_of_eventuallyEq ?_,
      (contDiffAt_const (c := (0 : Fin H.dim → ℝ))).congr_of_eventuallyEq ?_⟩
    · have hO3 : IsOpen {p : PlaneCoord × M₁.U × V | (p.1, p.2.1) ∈ O} :=
        hO_open.preimage (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))
      filter_upwards [hO3.mem_nhds hy₀O] with p hp
      exact hzero (p.1, p.2.1) hp p.2.2
    · have hO₀ : IsOpen {y : PlaneCoord | (y, (0 : M₁.U)) ∈ O} :=
        hO_open.preimage (continuous_id.prod_mk continuous_const)
      filter_upwards [(hO₀.prod isOpen_univ).mem_nhds ⟨hy₀O, trivial⟩] with p hp
      exact hzero (p.1, 0) hp.1 p.2
  · have hp₀_reg : p₀ ∈ d.family.regular := by
      by_contra hnr; exact hp₀ (hU_sub (Or.inl hnr))
    let c_C := chartAt (DM.TotalModel g (n + d.r)) p₀
    let O : Set (PlaneCoord × M₁.U) :=
      (chartDomain H i ×ˢ b₁.radius) ∩ Φ_C ⁻¹' (d.family.regular ∩ c_C.source)
    have hO_open : IsOpen O :=
      hΦ_md.continuousOn.isOpen_inter_preimage
        ((isOpen_chartDomain H i).prod b₁.isOpen) (d.family.geom.open_smooth.inter c_C.open_source)
    have hy₀O : (y₀, (0 : M₁.U)) ∈ O := by
      refine ⟨⟨hy₀, b₁.zero_mem⟩, ?_⟩
      change Φ_C (y₀, 0) ∈ d.family.regular ∩ c_C.source
      rw [hΦ_val0]; exact ⟨hp₀_reg, mem_chart_source _ p₀⟩
    let ψ : PlaneCoord × M₁.U → DM.TotalModel g (n + d.r) := fun r => c_C (Φ_C r)
    have hψ_md : ContMDiffOn (𝓘(ℝ, PlaneCoord).prod 𝓘(ℝ, M₁.U)) IC l ψ O :=
      ((contMDiffOn_chart (n := ∞) (I := IC) (H := DM.TotalModel g (n + d.r)) (x := p₀)).of_le
        (mod_cast le_top)).comp (hΦ_md.mono Set.inter_subset_left) (fun _ hr => hr.2.2)
    have hid_prod : ContMDiff 𝓘(ℝ, PlaneCoord × M₁.U) (𝓘(ℝ, PlaneCoord).prod 𝓘(ℝ, M₁.U)) ∞
        (id : PlaneCoord × M₁.U → PlaneCoord × M₁.U) :=
      contDiff_fst.contMDiff.prod_mk contDiff_snd.contMDiff
    have hψ_cd : ContDiffOn ℝ l ψ O := contMDiffOn_iff_contDiffOn.mp <|
      hψ_md.comp (hid_prod.contMDiffOn.of_le (mod_cast le_top)) (fun _ hr => hr)
    let dψ : PlaneCoord × M₁.U → DM.TotalModel g (n + d.r) :=
      fun r => fderiv ℝ ψ r (planeDir 0, 0)
    have hdψ_cd : ContDiffOn ℝ (l - 1 : ℕ) dψ O := by
      have hl' : ((l - 1 : ℕ) : WithTop ℕ∞) + 1 ≤ (l : WithTop ℕ∞) := by
        exact_mod_cast (by omega : l - 1 + 1 ≤ l)
      exact ((hψ_cd.of_le hl').fderiv_of_isOpen hO_open (by simp)).clm_apply contDiffOn_const
    let O₀ : Set PlaneCoord := {y | (y, (0 : M₁.U)) ∈ O}
    have hO₀_open : IsOpen O₀ := hO_open.preimage (continuous_id.prod_mk continuous_const)
    have hy₀O₀ : y₀ ∈ O₀ := hy₀O
    have hψ₀_cd : ContDiffOn ℝ ∞ (fun y => ψ (y, 0)) O₀ := by
      have ha_sm := (movingIdentification_smooth_vertical' d
        ((b₁.extendsMap.2 j).2 0 b₁.zero_mem)).1
      have h0 : ContMDiffOn 𝓘(ℝ, PlaneCoord) IC ∞ (fun y => Φ_C (y, 0)) O₀ :=
        ha_sm.comp_contMDiffOn ((H.inv i).mono fun y hy => hy.1.1.1)
      exact contMDiffOn_iff_contDiffOn.mp <|
        (contMDiffOn_chart (n := ∞) (I := IC) (H := DM.TotalModel g (n + d.r)) (x := p₀)).comp
          h0 (fun _ hy => hy.2.2)
    have hdψ₀_eq : EqOn (fun y => dψ (y, 0))
        (fun y => fderiv ℝ (fun y' => ψ (y', 0)) y (planeDir 0)) O₀ := by
      intro y hy
      have hdiff : DifferentiableAt ℝ ψ (y, (0 : M₁.U)) :=
        ((hψ_cd.contDiffAt (hO_open.mem_nhds hy)).of_le
          (show (1 : WithTop ℕ∞) ≤ (l : WithTop ℕ∞) by exact_mod_cast hl)).differentiableAt le_rfl
      have hcomp := hdiff.hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) y).prod (hasFDerivAt_const (𝕜 := ℝ) (0 : M₁.U) y))
      simpa [dψ] using congrArg (fun L => L (planeDir 0)) hcomp.fderiv.symm
    have hdψ₀_cd : ContDiffOn ℝ ∞ (fun y => dψ (y, 0)) O₀ :=
      ((hψ₀_cd.fderiv_of_isOpen hO₀_open (by simp)).clm_apply contDiffOn_const).congr hdψ₀_eq
    obtain ⟨g_form, hg_cd, hg_eq⟩ := d.perturbation.form.smooth e₀
    let S_dom : Set ((Fin 0 → d.C) × TangentBundle IC d.C × X) :=
      {p | d.family.F.InFibreProduct IB IC p.1 p.2.1.proj ∧
        p.2.1.snd ∈ d.family.vertical p.2.1.proj}
    let Θ : PlaneCoord × M₁.U × V → (Fin 0 → d.C) × TangentBundle IC d.C × X := fun p =>
      (Fin.elim0,
       (extChartAt IC.tangent (⟨p₀, 0⟩ : TangentBundle IC d.C)).symm (ψ (p.1, p.2.1), dψ (p.1, p.2.1)),
       c₀.symm p.2.2)
    have hΘ_val : ∀ p ∈ O ×ˢ c₀.target,
        Θ (p.1.1, p.1.2, p.2) =
          (Fin.elim0,
           ⟨Φ_C p.1, mfderiv 𝓘(ℝ, ℂ) IC (fun z => b₁.φ p.1.2 j (a.domain.curve.ν z))
             ((H.coord i).symm p.1.1)
             (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm p.1.1 (planeDir 0))⟩,
           c₀.symm p.2) := by
      rintro ⟨⟨y, u₁⟩, q⟩ ⟨hr, _⟩
      dsimp only [Θ]
      have hψ_tgt : ψ (y, u₁) ∈ c_C.target := c_C.map_source hr.2.2
      rw [extChartAt_tangent_symm_apply' p₀ hψ_tgt (dψ (y, u₁))]
      have hleft : c_C.symm (ψ (y, u₁)) = Φ_C (y, u₁) := c_C.left_inv hr.2.2
      have hhd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
        ((H.inv i).mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
          ((H.coord i).open_target.mem_nhds hr.1.1.1)
      have hsm_u₁ := (movingIdentification_smooth_vertical' d
        ((b₁.extendsMap.2 j).2 u₁ hr.1.2)).1
      have hhd_φ : MDifferentiableAt 𝓘(ℝ, ℂ) IC
          (fun z => b₁.φ u₁ j (a.domain.curve.ν z)) ((H.coord i).symm y) :=
        hsm_u₁.mdifferentiableAt (by simp)
      have hhd_cC : MDifferentiableAt IC IC c_C (Φ_C (y, u₁)) :=
        ((contMDiffOn_chart (n := ∞) (I := IC) (H := DM.TotalModel g (n + d.r)) (x := p₀)).mdifferentiableOn
          (mod_cast le_top)).mdifferentiableAt (c_C.open_source.mem_nhds hr.2.2)
      have hhd_cCs : MDifferentiableAt IC IC c_C.symm (ψ (y, u₁)) :=
        ((contMDiffOn_chart_symm (n := ∞) (I := IC) (H := DM.TotalModel g (n + d.r)) (x := p₀)).mdifferentiableOn
          (mod_cast le_top)).mdifferentiableAt (c_C.open_target.mem_nhds hψ_tgt)
      have hdψ_val : dψ (y, u₁) = mfderiv IC IC c_C (Φ_C (y, u₁))
          (mfderiv 𝓘(ℝ, ℂ) IC (fun z => b₁.φ u₁ j (a.domain.curve.ν z)) ((H.coord i).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0))) := by
        have hdiff : DifferentiableAt ℝ ψ (y, u₁) :=
          ((hψ_cd.contDiffAt (hO_open.mem_nhds hr)).of_le
            (show (1 : WithTop ℕ∞) ≤ (l : WithTop ℕ∞) by exact_mod_cast hl)).differentiableAt le_rfl
        have hslice := hdiff.hasFDerivAt.comp y
          ((hasFDerivAt_id (𝕜 := ℝ) y).prod (hasFDerivAt_const (𝕜 := ℝ) u₁ y))
        have hdψ1 : dψ (y, u₁) = fderiv ℝ (fun y' => ψ (y', u₁)) y (planeDir 0) := by
          simpa [dψ] using congrArg (fun L => L (planeDir 0)) hslice.fderiv.symm
        rw [hdψ1, ← mfderiv_eq_fderiv]
        have h1 := mfderiv_comp y (hhd_cC.comp ((H.coord i).symm y) hhd_φ) hhd_inv
        have h2 := mfderiv_comp ((H.coord i).symm y) hhd_cC hhd_φ
        change mfderiv 𝓘(ℝ, PlaneCoord) IC ((c_C ∘ (fun z => b₁.φ u₁ j (a.domain.curve.ν z))) ∘
          (H.coord i).symm) y (planeDir 0) = _
        rw [h1, h2]; rfl
      have hback : mfderiv IC IC c_C.symm (ψ (y, u₁)) (dψ (y, u₁)) =
          hleft.symm ▸ mfderiv 𝓘(ℝ, ℂ) IC (fun z => b₁.φ u₁ j (a.domain.curve.ν z))
            ((H.coord i).symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)) := by
        rw [hdψ_val]
        have hev : c_C.symm ∘ c_C =ᶠ[𝓝 (Φ_C (y, u₁))] id :=
          Filter.eventually_of_mem (c_C.open_source.mem_nhds hr.2.2) fun r' hr' => c_C.left_inv hr'
        have hcid := mfderiv_comp (Φ_C (y, u₁)) hhd_cCs hhd_cC
        change mfderiv IC IC (c_C.symm ∘ c_C) (Φ_C (y, u₁)) = _ at hcid
        rw [hev.mfderiv_eq, mfderiv_id] at hcid
        have hpt := congrArg (fun L => L (mfderiv 𝓘(ℝ, ℂ) IC
          (fun z => b₁.φ u₁ j (a.domain.curve.ν z)) ((H.coord i).symm y)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))) hcid.symm
        simpa [hleft] using hpt
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      refine Bundle.TotalSpace.ext hleft ?_
      rw [hback]
      exact eqRec_heq _ _
    let F_expr : PlaneCoord × M₁.U × V → Fin H.dim → ℝ := fun p =>
      H.frame (extChartAt 𝓘(ℝ, V).tangent (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
        (g_form (Θ p))).2
    have hF_eq : ∀ r ∈ O, ∀ q ∈ c₀.target, pertEval b₁ H i j e₀ (r.1, r.2, q) = F_expr (r.1, r.2, q) := by
      intro r hr q hq
      have hmid := (b₁.extendsMap.2 j).2 r.2 hr.1.2
      have hvert := (movingIdentification_smooth_vertical' d hmid).2 ((H.coord i).symm r.1)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm r.1 (planeDir 0))
      have hΘ := hΘ_val (r, q) ⟨hr, hq⟩
      have hinf : d.family.F.InFibreProduct IB IC Fin.elim0 (Φ_C r) :=
        ⟨hr.2.1, fun s => Fin.elim0 s⟩
      have hg := hg_eq Fin.elim0 (Φ_C r) hinf (c₀.symm q) ⟨_, hvert⟩
      unfold pertEval F_expr ThickeningDatum.pulledForm
      dsimp only
      rw [dif_pos ⟨hr.2.1, hvert⟩, hΘ, hg,
        extChartAt_tangent_apply' (H.center i) (c₀.map_target hq)]
      rfl
    have hΘ_maps : ∀ r ∈ O, ∀ q ∈ c₀.target, Θ (r.1, r.2, q) ∈ S_dom := by
      intro r hr q hq
      rw [hΘ_val (r, q) ⟨hr, hq⟩]
      exact ⟨⟨hr.2.1, fun s => Fin.elim0 s⟩,
        (movingIdentification_smooth_vertical' d ((b₁.extendsMap.2 j).2 r.2 hr.1.2)).2 _ _⟩
    have hg_maps : ∀ r ∈ O, ∀ q ∈ c₀.target,
        g_form (Θ (r.1, r.2, q)) ∈
          (extChartAt 𝓘(ℝ, V).tangent (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).source := by
      intro r hr q hq
      have hmid := (b₁.extendsMap.2 j).2 r.2 hr.1.2
      have hvert := (movingIdentification_smooth_vertical' d hmid).2 ((H.coord i).symm r.1)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm r.1 (planeDir 0))
      rw [hΘ_val (r, q) ⟨hr, hq⟩,
        hg_eq Fin.elim0 (Φ_C r) ⟨hr.2.1, fun s => Fin.elim0 s⟩ (c₀.symm q) ⟨_, hvert⟩,
        extChartAt_source]
      simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
        PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      have hx : c₀.symm q ∈ c₀.source := c₀.map_target hq
      refine ⟨hx, ?_⟩
      change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (H.center i) ⟨c₀.symm q, _⟩).1 ∈ c₀.source
      rw [(trivializationAt V (TangentSpace 𝓘(ℝ, V)) (H.center i)).coe_fst
        (by rw [(trivializationAt V (TangentSpace 𝓘(ℝ, V)) (H.center i)).source_eq]; exact hx)]
      exact hx
    have hcomp_ext : ContMDiffOn
        ((ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod 𝓘(ℝ, V)))
        𝓘(ℝ, Fin H.dim → ℝ) ∞
        (fun s => H.frame (extChartAt 𝓘(ℝ, V).tangent
          (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X) (g_form s)).2)
        (S_dom ∩ g_form ⁻¹' (extChartAt 𝓘(ℝ, V).tangent
          (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).source) := by
      have h1 : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V × V) ∞
          (extChartAt 𝓘(ℝ, V).tangent (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X))
          (extChartAt 𝓘(ℝ, V).tangent (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).source := by
        rw [extChartAt_source]
        exact contMDiffOn_extChartAt
      have h2 : ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, Fin H.dim → ℝ) ∞ (fun w : V × V => H.frame w.2) :=
        (H.frame.toContinuousLinearMap.contDiff.comp contDiff_snd).contMDiff
      exact h2.comp_contMDiffOn (h1.comp (hg_cd.mono Set.inter_subset_left) (fun _ h => h.2))
    let I_dom := (ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod 𝓘(ℝ, V))
    have hsymm_C : ContMDiffOn 𝓘(ℝ, DM.TotalModel g (n + d.r) × DM.TotalModel g (n + d.r))
        IC.tangent ∞ (extChartAt IC.tangent (⟨p₀, 0⟩ : TangentBundle IC d.C)).symm
        (extChartAt IC.tangent (⟨p₀, 0⟩ : TangentBundle IC d.C)).target :=
      contMDiffOn_extChartAt_symm (⟨p₀, 0⟩ : TangentBundle IC d.C)
    have hsymm_X : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c₀.symm c₀.target :=
      contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)
    let O' : Set (PlaneCoord × M₁.U × V) := {p | (p.1, p.2.1) ∈ O ∧ p.2.2 ∈ c₀.target}
    have hO'_open : IsOpen O' :=
      (hO_open.preimage (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).inter
        (c₀.open_target.preimage (continuous_snd.comp continuous_snd))
    have hΘ_md1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × M₁.U × V) I_dom (l - 1 : ℕ) Θ O' := by
      have hfin : ContMDiffOn 𝓘(ℝ, PlaneCoord × M₁.U × V)
          (ModelWithCorners.pi (fun _ : Fin 0 => IC)) (l - 1 : ℕ)
          (fun _ => (Fin.elim0 : Fin 0 → d.C)) O' :=
        contMDiffOn_const
      have hpair : ContDiffOn ℝ (l - 1 : ℕ)
          (fun p : PlaneCoord × M₁.U × V => (ψ (p.1, p.2.1), dψ (p.1, p.2.1))) O' := by
        have hproj : ContDiffOn ℝ (l - 1 : ℕ)
            (fun p : PlaneCoord × M₁.U × V => (p.1, p.2.1)) O' :=
          (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
        exact ((hψ_cd.of_le (by exact_mod_cast Nat.sub_le l 1)).comp hproj fun _ hp => hp.1).prod
          (hdψ_cd.comp hproj fun _ hp => hp.1)
      have htb : ContMDiffOn 𝓘(ℝ, PlaneCoord × M₁.U × V) IC.tangent (l - 1 : ℕ)
          (fun p => (extChartAt IC.tangent (⟨p₀, 0⟩ : TangentBundle IC d.C)).symm
            (ψ (p.1, p.2.1), dψ (p.1, p.2.1))) O' :=
        (hsymm_C.of_le (nat_le_infty' (l - 1))).comp
          (contMDiffOn_iff_contDiffOn.mpr hpair) fun p hp => by
          simp [extChartAt_target, IC, FiberBundle.chartedSpace_chartAt, Trivialization.mem_target,
            PartialEquiv.refl_symm]
          exact ⟨⟨c_C.map_source hp.1.2.2, trivial⟩, c_C.map_target (c_C.map_source hp.1.2.2)⟩
      have hx_md : ContMDiffOn 𝓘(ℝ, PlaneCoord × M₁.U × V) 𝓘(ℝ, V) (l - 1 : ℕ)
          (fun p : PlaneCoord × M₁.U × V => c₀.symm p.2.2) O' :=
        (hsymm_X.of_le (nat_le_infty' (l - 1))).comp
          (contMDiffOn_iff_contDiffOn.mpr (contDiff_snd.comp contDiff_snd).contDiffOn) (fun _ hp => hp.2)
      exact hfin.prod_mk (htb.prod_mk hx_md)
    have hF_cd1 : ContDiffOn ℝ (l - 1 : ℕ) F_expr O' := contMDiffOn_iff_contDiffOn.mp <|
      (hcomp_ext.of_le (nat_le_infty' (l - 1))).comp hΘ_md1 fun p hp =>
        ⟨hΘ_maps _ hp.1 _ hp.2, hg_maps _ hp.1 _ hp.2⟩
    have hΘ_md0 : ContMDiffOn 𝓘(ℝ, PlaneCoord × V) I_dom ∞
        (fun p : PlaneCoord × V => Θ (p.1, 0, p.2)) (O₀ ×ˢ c₀.target) := by
      have hfin : ContMDiffOn 𝓘(ℝ, PlaneCoord × V)
          (ModelWithCorners.pi (fun _ : Fin 0 => IC)) ∞
          (fun _ => (Fin.elim0 : Fin 0 → d.C)) (O₀ ×ˢ c₀.target) :=
        contMDiffOn_const
      have hpair : ContDiffOn ℝ ∞
          (fun p : PlaneCoord × V => (ψ (p.1, 0), dψ (p.1, 0))) (O₀ ×ˢ c₀.target) :=
        (hψ₀_cd.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).prod
          (hdψ₀_cd.comp contDiff_fst.contDiffOn (fun _ hp => hp.1))
      have htb : ContMDiffOn 𝓘(ℝ, PlaneCoord × V) IC.tangent ∞
          (fun p : PlaneCoord × V => (extChartAt IC.tangent (⟨p₀, 0⟩ : TangentBundle IC d.C)).symm
            (ψ (p.1, 0), dψ (p.1, 0))) (O₀ ×ˢ c₀.target) :=
        hsymm_C.comp (contMDiffOn_iff_contDiffOn.mpr hpair) fun p hp => by
          simp [extChartAt_target, IC, FiberBundle.chartedSpace_chartAt, Trivialization.mem_target,
            PartialEquiv.refl_symm]
          exact ⟨⟨c_C.map_source hp.1.2.2, trivial⟩, c_C.map_target (c_C.map_source hp.1.2.2)⟩
      have hx_md : ContMDiffOn 𝓘(ℝ, PlaneCoord × V) 𝓘(ℝ, V) ∞
          (fun p : PlaneCoord × V => c₀.symm p.2) (O₀ ×ˢ c₀.target) :=
        hsymm_X.comp (contMDiffOn_iff_contDiffOn.mpr contDiff_snd.contDiffOn) (fun _ hp => hp.2)
      exact hfin.prod_mk (htb.prod_mk hx_md)
    have hF_cd0 : ContDiffOn ℝ ∞ (fun p : PlaneCoord × V => F_expr (p.1, 0, p.2))
        (O₀ ×ˢ c₀.target) := contMDiffOn_iff_contDiffOn.mp <|
      hcomp_ext.comp hΘ_md0 fun p hp => ⟨hΘ_maps _ hp.1 _ hp.2, hg_maps _ hp.1 _ hp.2⟩
    refine ⟨(hF_cd1.contDiffAt (hO'_open.mem_nhds ⟨hy₀O, hq₀⟩)).congr_of_eventuallyEq ?_,
      (hF_cd0.contDiffAt ((hO₀_open.prod c₀.open_target).mem_nhds ⟨hy₀O₀, hq₀⟩)).congr_of_eventuallyEq ?_⟩
    · filter_upwards [hO'_open.mem_nhds ⟨hy₀O, hq₀⟩] with p hp
      exact hF_eq (p.1, p.2.1) hp.1 p.2.2 hp.2
    · filter_upwards [(hO₀_open.prod c₀.open_target).mem_nhds ⟨hy₀O₀, hq₀⟩] with p hp
      exact hF_eq (p.1, 0) hp.1 p.2 hp.2

end PertEval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
