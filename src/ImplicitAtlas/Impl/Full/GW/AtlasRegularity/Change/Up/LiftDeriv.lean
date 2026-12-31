import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.LiftRealize

/-!
# Perturbation derivative decomposition

Using a high-regularity lift chart `(M₁, b₁)` and `exists_lift_realizer`, decompose the
`t = 0` derivative of the perturbation sum `∑ j, (α j).pulledForm ...` along any chart `f`
into a smooth zero-order matrix `B_pert` (acting on `H.source (M.ξ v) i`) plus a `C^{l - 2}`
right-hand side `η_pert (M.ξ v) (M.coeff e)` depending only on `(M.ξ v, M.coeff e)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

section LiftDeriv

private lemma nat_le_infty (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by
  simpa using (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

private theorem movingIdentification_smooth_vertical (d : ThickeningDatum g n atlas J)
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

/-- In any smooth manifold modelled on `E`, `extChartAt` on the tangent bundle at `⟨x₀, 0⟩`
maps `⟨x, v⟩` to `(chartAt E x₀ x, mfderiv (chartAt E x₀) x v)`. -/
private theorem extChartAt_tangent_apply {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

private theorem extChartAt_tangent_symm_apply {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
    rw [extChartAt_tangent_apply x₀ hx]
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
private def pertEval {k₁ : ℕ} {M₁ : Model a k₁ 2} (b₁ : Chart M₁)
    (H : Cover a) (i : Fin H.count) (j : ι) (e₀ : (α j).E)
    (p : PlaneCoord × M₁.U × V) : Fin H.dim → ℝ :=
  H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i)) ((chartAt V (H.center i)).symm p.2.2)
    ((α j).pulledForm a.domain (fun _ => (chartAt V (H.center i)).symm p.2.2)
      (b₁.φ p.2.1 j) e₀ ((H.coord i).symm p.1)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm p.1 (planeDir 0))))

set_option maxHeartbeats 800000 in
/-- Joint `C^{l - 1}` smoothness of `pertEval` near `(y₀, 0, q₀)` and `C^∞` smoothness at `u₁ = 0`. -/
private theorem pertEval_contDiffAt {k₁ : ℕ} {M₁ : Model a k₁ 2} (b₁ : Chart M₁)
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
  · -- Near `p₀ ∈ U_away`, `pertEval` vanishes identically.
    let O : Set (PlaneCoord × M₁.U) :=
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
  · -- Outside `U_away`, `p₀ ∈ d.family.regular`; use `d.perturbation.form.smooth e₀`.
    have hp₀_reg : p₀ ∈ d.family.regular := by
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
      have ha_sm := (movingIdentification_smooth_vertical d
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
    -- Extract the smooth evaluation map `g` from `d.perturbation.form.smooth e₀`.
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
      rw [extChartAt_tangent_symm_apply p₀ hψ_tgt (dψ (y, u₁))]
      have hleft : c_C.symm (ψ (y, u₁)) = Φ_C (y, u₁) := c_C.left_inv hr.2.2
      have hhd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y :=
        ((H.inv i).mdifferentiableOn (mod_cast le_top)).mdifferentiableAt
          ((H.coord i).open_target.mem_nhds hr.1.1.1)
      have hsm_u₁ := (movingIdentification_smooth_vertical d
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
    -- Rewrite `pertEval` on `O ×ˢ c₀.target` via `g_form ∘ Θ`.
    let F_expr : PlaneCoord × M₁.U × V → Fin H.dim → ℝ := fun p =>
      H.frame (extChartAt 𝓘(ℝ, V).tangent (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)
        (g_form (Θ p))).2
    have hF_eq : ∀ r ∈ O, ∀ q ∈ c₀.target, pertEval b₁ H i j e₀ (r.1, r.2, q) = F_expr (r.1, r.2, q) := by
      intro r hr q hq
      have hmid := (b₁.extendsMap.2 j).2 r.2 hr.1.2
      have hvert := (movingIdentification_smooth_vertical d hmid).2 ((H.coord i).symm r.1)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm r.1 (planeDir 0))
      have hΘ := hΘ_val (r, q) ⟨hr, hq⟩
      have hinf : d.family.F.InFibreProduct IB IC Fin.elim0 (Φ_C r) :=
        ⟨hr.2.1, fun s => Fin.elim0 s⟩
      have hg := hg_eq Fin.elim0 (Φ_C r) hinf (c₀.symm q) ⟨_, hvert⟩
      unfold pertEval F_expr ThickeningDatum.pulledForm
      dsimp only
      rw [dif_pos ⟨hr.2.1, hvert⟩, hΘ, hg,
        extChartAt_tangent_apply (H.center i) (c₀.map_target hq)]
      rfl
    have hΘ_maps : ∀ r ∈ O, ∀ q ∈ c₀.target, Θ (r.1, r.2, q) ∈ S_dom := by
      intro r hr q hq
      rw [hΘ_val (r, q) ⟨hr, hq⟩]
      exact ⟨⟨hr.2.1, fun s => Fin.elim0 s⟩,
        (movingIdentification_smooth_vertical d ((b₁.extendsMap.2 j).2 r.2 hr.1.2)).2 _ _⟩
    have hg_maps : ∀ r ∈ O, ∀ q ∈ c₀.target,
        g_form (Θ (r.1, r.2, q)) ∈
          (extChartAt 𝓘(ℝ, V).tangent (⟨H.center i, 0⟩ : TangentBundle 𝓘(ℝ, V) X)).source := by
      intro r hr q hq
      have hmid := (b₁.extendsMap.2 j).2 r.2 hr.1.2
      have hvert := (movingIdentification_smooth_vertical d hmid).2 ((H.coord i).symm r.1)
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
    -- Helper: smoothness of `F_expr ∘ σ` given smoothness of `(ψ, dψ)` along `σ`.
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
    -- (1) Joint `C^{l - 1}` on `O' = {p | (p.1, p.2.1) ∈ O ∧ p.2.2 ∈ c₀.target}`.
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
        (hsymm_C.of_le (nat_le_infty (l - 1))).comp
          (contMDiffOn_iff_contDiffOn.mpr hpair) fun p hp => by
          simp [extChartAt_target, IC, FiberBundle.chartedSpace_chartAt, Trivialization.mem_target,
            PartialEquiv.refl_symm]
          exact ⟨⟨c_C.map_source hp.1.2.2, trivial⟩, c_C.map_target (c_C.map_source hp.1.2.2)⟩
      have hx_md : ContMDiffOn 𝓘(ℝ, PlaneCoord × M₁.U × V) 𝓘(ℝ, V) (l - 1 : ℕ)
          (fun p : PlaneCoord × M₁.U × V => c₀.symm p.2.2) O' :=
        (hsymm_X.of_le (nat_le_infty (l - 1))).comp
          (contMDiffOn_iff_contDiffOn.mpr (contDiff_snd.comp contDiff_snd).contDiffOn) (fun _ hp => hp.2)
      exact hfin.prod_mk (htb.prod_mk hx_md)
    have hF_cd1 : ContDiffOn ℝ (l - 1 : ℕ) F_expr O' := contMDiffOn_iff_contDiffOn.mp <|
      (hcomp_ext.of_le (nat_le_infty (l - 1))).comp hΘ_md1 fun p hp =>
        ⟨hΘ_maps _ hp.1 _ hp.2, hg_maps _ hp.1 _ hp.2⟩
    -- (2) `C^∞` at `u₁ = 0` on `O₀ ×ˢ c₀.target`.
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

set_option maxHeartbeats 800000 in
/-- Single-index perturbation derivative decomposition on `chartDomain H i`. -/
private theorem exists_pert_decomp_single {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
    (H : Cover a) (i : Fin H.count) (j : ι) (l : ℕ) (hl : 2 ≤ l)
    (hb₁_φ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel g (n + (α j).r)) l
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 j (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius)) :
    ∃ (B_j : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_j : (∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)) →
        (α j).E → PlaneCoord → Fin H.dim → ℝ),
      (∀ r s, ContDiffOn ℝ ∞ (fun y => B_j y r s) (chartDomain H i)) ∧
      (∀ ξ_sec e_j, ContDiffOn ℝ (l - 2 : ℕ) (η_j ξ_sec e_j) (chartDomain H i)) ∧
      (∀ {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U) (e_j : (α j).E)
        {y : PlaneCoord} (hy : y ∈ chartDomain H i),
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
              (vary f.toCoordinates (t • v) (a.domain.curve.ν ((H.coord i).symm y)))
              ((α j).pulledForm a.domain (vary f.toCoordinates (t • v))
                (f.φ (t • v) j) (a.param j + t • e_j)
                ((H.coord i).symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))))
          ((B_j y).mulVec (fun r => H.source (M.ξ v) i r y) + η_j (M.ξ v) e_j y) 0) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  obtain ⟨L_j, hL_j⟩ := exists_lift_realizer M₁ b₁ j
  let c₀ := chartAt V (H.center i)
  let U₀ := baseChartMap H i
  let P_main := pertEval b₁ H i j (a.param j)
  let B_j : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ := fun y r s =>
    fderiv ℝ (fun p : PlaneCoord × V => P_main (p.1, 0, p.2)) (y, U₀ y)
      (0, H.frame.symm (Pi.single s (1 : ℝ))) r
  let η_j : (∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)) →
      (α j).E → PlaneCoord → Fin H.dim → ℝ := fun ξ_sec e_j y =>
    fderiv ℝ P_main (y, 0, U₀ y) (0, L_j ξ_sec, 0) + pertEval b₁ H i j e_j (y, 0, U₀ y)
  refine ⟨B_j, η_j, ?_, ?_, ?_⟩
  · intro r s y hy
    have hP0 := (pertEval_contDiffAt b₁ H i j (a.param j) l (by omega) hb₁_φ hy
      (baseChartMap_mapsTo H i hy)).2
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun p : PlaneCoord × V => P_main (p.1, 0, p.2))) (y, U₀ y) :=
      hP0.fderiv_right (by simp)
    have hU : ContDiffAt ℝ ∞ U₀ y :=
      (baseChartMap_contDiffOn H i).contDiffAt ((isOpen_chartDomain H i).mem_nhds hy)
    have hcomp := (hfd.comp y (contDiffAt_id.prod hU)).clm_apply
      (contDiffAt_const (c := ((0 : PlaneCoord), H.frame.symm (Pi.single s (1 : ℝ)))))
    exact ((ContinuousLinearMap.proj (R := ℝ) r).contDiff.contDiffAt.comp y hcomp).contDiffWithinAt
  · intro ξ_sec e_j y hy
    have hU : ContDiffAt ℝ ∞ U₀ y :=
      (baseChartMap_contDiffOn H i).contDiffAt ((isOpen_chartDomain H i).mem_nhds hy)
    have hP1 := (pertEval_contDiffAt b₁ H i j (a.param j) l (by omega) hb₁_φ hy
      (baseChartMap_mapsTo H i hy)).1
    have hl' : ((l - 2 : ℕ) : WithTop ℕ∞) + 1 ≤ ((l - 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : l - 2 + 1 ≤ l - 1)
    have hfd : ContDiffAt ℝ (l - 2 : ℕ) (fderiv ℝ P_main) (y, 0, U₀ y) :=
      (hP1.of_le hl').fderiv_right (by simp)
    have h1 : ContDiffAt ℝ (l - 2 : ℕ) (fun y' => fderiv ℝ P_main (y', 0, U₀ y') (0, L_j ξ_sec, 0)) y :=
      (hfd.comp y (contDiffAt_id.prod (contDiffAt_const.prod
        (hU.of_le (nat_le_infty (l - 2)))))).clm_apply contDiffAt_const
    have hP2 := (pertEval_contDiffAt b₁ H i j e_j l (by omega) hb₁_φ hy
      (baseChartMap_mapsTo H i hy)).2
    have h2 : ContDiffAt ℝ (l - 2 : ℕ) (fun y' => pertEval b₁ H i j e_j (y', 0, U₀ y')) y :=
      ContDiffAt.comp (g := fun p : PlaneCoord × V => pertEval b₁ H i j e_j (p.1, 0, p.2))
        (f := fun y' => (y', U₀ y')) y
        (hP2.of_le (nat_le_infty (l - 2)))
        (contDiffAt_id.prod (hU.of_le (nat_le_infty (l - 2))))
    exact (h1.add h2).contDiffWithinAt
  · intro k p M f v e_j y hy
    obtain ⟨w, hw0, hw_deriv, hw_eq⟩ := hL_j M f v
    set z := (H.coord i).symm y
    set u_src : Fin H.dim → ℝ := fun r => H.source (M.ξ v) i r y
    set ξ_V : V := H.frame.symm u_src
    have hq₀ : U₀ y ∈ c₀.target := baseChartMap_mapsTo H i hy
    -- Derivative of `t ↦ c₀ (vary f.toCoordinates (t • v) (ν z))` at `0` is `ξ_V`.
    let q_t : ℝ → V := fun t => c₀ (vary f.toCoordinates (t • v) (a.domain.curve.ν z))
    have hq_eq : ∀ t : ℝ, q_t t = expChart f (H.center i) (U₀ y, t • ξ_V) := by
      intro t
      have hc_inv : c₀.symm (U₀ y) = a.u (a.domain.curve.ν z) := c₀.left_inv hy.2
      have hmf_inv : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U₀ y) ξ_V = M.ξ v (a.domain.curve.ν z) := by
        have hξx : ξ_V = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z))
            (M.ξ v (a.domain.curve.ν z)) := H.frame.symm_apply_apply _
        rw [hξx]
        haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
        haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
        have hev : c₀.symm ∘ c₀ =ᶠ[𝓝 (a.u (a.domain.curve.ν z))] id :=
          Filter.eventually_of_mem (c₀.open_source.mem_nhds hy.2) fun q hq => c₀.left_inv hq
        have hd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (a.u (a.domain.curve.ν z))) :=
          ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
            (mod_cast le_top)).mdifferentiableAt (c₀.open_target.mem_nhds hq₀)
        have hd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z)) :=
          ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, V)) (H := V) (x := H.center i)).mdifferentiableOn
            (mod_cast le_top)).mdifferentiableAt (c₀.open_source.mem_nhds hy.2)
        have hcid : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (c₀ (a.u (a.domain.curve.ν z)))).comp
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (a.u (a.domain.curve.ν z))) =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z))) := by
          rw [← mfderiv_comp (a.u (a.domain.curve.ν z)) hd1 hd2, hev.mfderiv_eq, mfderiv_id]
        exact congrArg (fun L => L (M.ξ v (a.domain.curve.ν z))) hcid
      have hsmul : M.ξ (t • v) (a.domain.curve.ν z) = t • M.ξ v (a.domain.curve.ν z) := by
        rw [map_smul]; rfl
      change c₀ (f.exp (a.u (a.domain.curve.ν z)) (M.ξ (t • v) (a.domain.curve.ν z))) =
        c₀ (f.exp (c₀.symm (U₀ y)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U₀ y) (t • ξ_V)))
      rw [hsmul, map_smul]
      have harg : (t • M.ξ v (a.domain.curve.ν z) : V) =
          t • mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀.symm (U₀ y) ξ_V :=
        congrArg (t • ·) hmf_inv.symm
      exact congrArg c₀ (by rw [hc_inv]; exact congrArg (f.exp (a.u (a.domain.curve.ν z))) harg)
    have hq_deriv : HasDerivAt q_t ξ_V 0 := by
      have hd_E : HasFDerivAt (expChart f (H.center i))
          (fderiv ℝ (expChart f (H.center i)) (U₀ y, 0)) (U₀ y, (0 : ℝ) • ξ_V) := by
        simpa using ((expChart_contDiffAt f (H.center i) hq₀).differentiableAt (by simp)).hasFDerivAt
      have hd_in : HasDerivAt (fun t : ℝ => (U₀ y, t • ξ_V)) (0, ξ_V) 0 :=
        (hasDerivAt_const (0 : ℝ) (U₀ y)).prod
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ_V)
      have h1 := hd_E.comp_hasDerivAt (0 : ℝ) hd_in
      rw [show fderiv ℝ (expChart f (H.center i)) (U₀ y, 0) (0, ξ_V) = ξ_V by
        simpa using fderiv_expChart_zero f (H.center i) hq₀ 0 ξ_V] at h1
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hq_eq)
    have hq0 : q_t 0 = U₀ y := by simp [q_t, vary, f.based, U₀, baseChartMap, z, c₀]
    -- Part 1: derivative of `t ↦ P_main (y, w t, q_t t)` at `0`.
    have hP1_diff : DifferentiableAt ℝ P_main (y, 0, U₀ y) :=
      ((pertEval_contDiffAt b₁ H i j (a.param j) l (by omega) hb₁_φ hy hq₀).1.of_le
        (show (1 : WithTop ℕ∞) ≤ ((l - 1 : ℕ) : WithTop ℕ∞) by
          exact_mod_cast (by omega : 1 ≤ l - 1))).differentiableAt le_rfl
    have hpath_deriv : HasDerivAt (fun t : ℝ => (y, w t, q_t t)) (0, L_j (M.ξ v), ξ_V) 0 :=
      (hasDerivAt_const (0 : ℝ) y).prod (hw_deriv.prod hq_deriv)
    have hd1 : HasDerivAt (fun t : ℝ => P_main (y, w t, q_t t))
        (fderiv ℝ P_main (y, 0, U₀ y) (0, L_j (M.ξ v), ξ_V)) 0 := by
      have h1 := (by simpa [hw0, hq0] using hP1_diff.hasFDerivAt :
        HasFDerivAt P_main (fderiv ℝ P_main (y, 0, U₀ y)) (y, w 0, q_t 0))
      exact h1.comp_hasDerivAt (0 : ℝ) hpath_deriv
    -- Split `fderiv P_main (0, L_j (M.ξ v), ξ_V)` into `B_j * u_src + fderiv P_main (0, L_j (M.ξ v), 0)`.
    have hd1_val : fderiv ℝ P_main (y, 0, U₀ y) (0, L_j (M.ξ v), ξ_V) =
        (B_j y).mulVec u_src + fderiv ℝ P_main (y, 0, U₀ y) (0, L_j (M.ξ v), 0) := by
      have hsplit : ((0 : PlaneCoord), L_j (M.ξ v), ξ_V) =
          (0, (0 : M₁.U), ξ_V) + (0, L_j (M.ξ v), 0) := by ext <;> simp
      rw [hsplit, map_add]
      congr 1
      have hslice : fderiv ℝ (fun p : PlaneCoord × V => P_main (p.1, 0, p.2)) (y, U₀ y) (0, ξ_V) =
          fderiv ℝ P_main (y, 0, U₀ y) (0, 0, ξ_V) := by
        have hcomp := hP1_diff.hasFDerivAt.comp (y, U₀ y)
          (((ContinuousLinearMap.fst ℝ PlaneCoord V).hasFDerivAt).prod
            ((hasFDerivAt_const (𝕜 := ℝ) (0 : M₁.U) (y, U₀ y)).prod
              ((ContinuousLinearMap.snd ℝ PlaneCoord V).hasFDerivAt)))
        simpa using congrArg (fun L => L (0, ξ_V)) hcomp.fderiv
      rw [← hslice]
      have hξ_exp : ξ_V = ∑ s : Fin H.dim, u_src s • H.frame.symm (Pi.single s (1 : ℝ)) := by
        have hfv : u_src = ∑ s : Fin H.dim, u_src s • (Pi.single s (1 : ℝ) : Fin H.dim → ℝ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        calc ξ_V = H.frame.symm u_src := rfl
          _ = H.frame.symm (∑ s : Fin H.dim, u_src s • (Pi.single s (1 : ℝ) : Fin H.dim → ℝ)) := by
              conv_lhs => rw [hfv]
          _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
      have hpair_exp : ((0 : PlaneCoord), ξ_V) =
          ∑ s : Fin H.dim, u_src s • ((0 : PlaneCoord), H.frame.symm (Pi.single s (1 : ℝ))) := by
        ext
        · simp [Prod.fst_sum]
        · simp [hξ_exp, Prod.snd_sum]
      rw [hpair_exp, map_sum]
      ext r
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, B_j, mul_comm]
    -- Part 2: derivative of `t ↦ t • pertEval b₁ H i j e_j (y, w t, q_t t)` at `0`.
    have hP2_cont : ContinuousAt (fun t : ℝ => pertEval b₁ H i j e_j (y, w t, q_t t)) 0 := by
      have hc := ((pertEval_contDiffAt b₁ H i j e_j l (by omega) hb₁_φ hy hq₀).1.continuousAt)
      have hc' : ContinuousAt (pertEval b₁ H i j e_j) (y, w 0, q_t 0) := by
        simpa [hw0, hq0] using hc
      have harg : ContinuousAt (fun t : ℝ => (y, w t, q_t t)) 0 :=
        Filter.Tendsto.prod_mk_nhds continuousAt_const
          (Filter.Tendsto.prod_mk_nhds hw_deriv.continuousAt hq_deriv.continuousAt)
      exact ContinuousAt.comp (g := pertEval b₁ H i j e_j) (f := fun t : ℝ => (y, w t, q_t t)) hc' harg
    have hd2 : HasDerivAt (fun t : ℝ => t • pertEval b₁ H i j e_j (y, w t, q_t t))
        (pertEval b₁ H i j e_j (y, 0, U₀ y)) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h1 : Tendsto (fun t : ℝ => pertEval b₁ H i j e_j (y, w t, q_t t)) (𝓝[≠] 0)
          (𝓝 (pertEval b₁ H i j e_j (y, 0, U₀ y))) := by
        simpa [hw0, hq0] using hP2_cont.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      simp [slope_def_field, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht]
    have hsum := (hd1_val ▸ hd1).add hd2
    have hval_sum : (B_j y).mulVec u_src + fderiv ℝ P_main (y, 0, U₀ y) (0, L_j (M.ξ v), 0) +
        pertEval b₁ H i j e_j (y, 0, U₀ y) =
        (B_j y).mulVec u_src + η_j (M.ξ v) e_j y := by
      dsimp only [η_j]; abel
    rw [hval_sum] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    have ht_src : ∀ᶠ t : ℝ in 𝓝 0, vary f.toCoordinates (t • v) (a.domain.curve.ν z) ∈ c₀.source := by
      let triv := trivializationAt V (TangentSpace 𝓘(ℝ, V)) (a.u (a.domain.curve.ν z))
      have hx_base : a.u (a.domain.curve.ν z) ∈ triv.baseSet :=
        mem_chart_source V (a.u (a.domain.curve.ν z))
      let g_triv : ℝ → X × V := fun t =>
        (a.u (a.domain.curve.ν z), t • triv.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν z))
          (M.ξ v (a.domain.curve.ν z)))
      have htriv : Continuous (fun t : ℝ => triv.toPartialHomeomorph.symm (g_triv t)) :=
        triv.toPartialHomeomorph.continuousOn_symm.comp_continuous
          (continuous_const.prod_mk (continuous_id.smul continuous_const)) fun _ => by
            rw [triv.target_eq]; exact ⟨hx_base, trivial⟩
      let path : ℝ → TangentBundle 𝓘(ℝ, V) X :=
        fun t => ⟨a.u (a.domain.curve.ν z), M.ξ (t • v) (a.domain.curve.ν z)⟩
      have hpath : ContinuousAt path 0 := by
        refine htriv.continuousAt.congr (Filter.Eventually.of_forall fun t => ?_)
        have hsm : M.ξ (t • v) (a.domain.curve.ν z) = t • M.ξ v (a.domain.curve.ν z) := by
          rw [map_smul]; rfl
        have hmap : triv (path t) = g_triv t := by
          ext
          · exact triv.coe_fst (by rw [triv.source_eq]; exact hx_base)
          · dsimp only [g_triv, path]
            rw [hsm, ← map_smul,
              congrFun (triv.continuousLinearMapAt_apply ℝ (a.u (a.domain.curve.ν z))),
              triv.linearMapAt_def_of_mem hx_base]
            rfl
        change triv.toPartialHomeomorph.symm (g_triv t) = path t
        rw [← hmap]
        exact triv.toPartialHomeomorph.left_inv (by rw [triv.source_eq]; exact hx_base)
      have hexp : ContinuousAt (fun r : TangentBundle 𝓘(ℝ, V) X => f.exp r.1 r.2) (path 0) := by
        simpa [path, zero_smul, map_zero] using (f.smooth (a.u (a.domain.curve.ν z))).continuousAt
      exact (hexp.comp hpath).preimage_mem_nhds
        (by simpa [path, vary, f.based, zero_smul, map_zero] using c₀.open_source.mem_nhds hy.2)
    filter_upwards [ht_src, hw_eq] with t ht_s ht_φ
    have hinv_qt : c₀.symm (q_t t) = vary f.toCoordinates (t • v) (a.domain.curve.ν z) :=
      c₀.left_inv ht_s
    have hlin : (α j).pulledForm a.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j)
        (a.param j + t • e_j) z
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)) =
        (α j).pulledForm a.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j) (a.param j) z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)) +
        t • (α j).pulledForm a.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j) e_j z
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)) := by
      have h1 := ((α j).pulled a.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j)).map_add
        (a.param j) (t • e_j)
      have h2 := ((α j).pulled a.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j)).map_smul
        t e_j
      have h1' := congrFun (congrFun h1 z)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0))
      have h2' := congrFun (congrFun h2 z)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0))
      refine h1'.trans ?_
      rw [Pi.add_apply, Pi.add_apply, h2', Pi.smul_apply, Pi.smul_apply]
      rfl
    rw [hlin, map_add, map_smul, map_add, map_smul]
    have hp_congr : ∀ e' : (α j).E,
        H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c₀ (vary f.toCoordinates (t • v) (a.domain.curve.ν z))
          ((α j).pulledForm a.domain (vary f.toCoordinates (t • v)) (f.φ (t • v) j) e' z
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))) =
        pertEval b₁ H i j e' (y, w t, q_t t) := by
      intro e'
      dsimp only [pertEval, ThickeningDatum.pulledForm, z]
      rw [hinv_qt, ht_φ]
    rw [hp_congr (a.param j), hp_congr e_j]

/-- Full perturbation derivative decomposition summed over all thickening indices `j : ι`. -/
theorem exists_pert_decomp {k₁ : ℕ} (M₁ : Model a k₁ 2) (b₁ : Chart M₁)
    (H : Cover a) (i : Fin H.count) (l : ℕ) (hl : 2 ≤ l)
    (hb₁_φ : ∀ j : ι, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M₁.U))
      𝓘(ℝ, DM.TotalModel g (n + (α j).r)) l
      (fun q : a.domain.curve.N × M₁.U => b₁.φ q.2 j (a.domain.curve.ν q.1))
      (Set.univ ×ˢ b₁.radius)) :
    ∃ (B_pert : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_pert : (∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)) →
        (∀ j : ι, (α j).E) → PlaneCoord → Fin H.dim → ℝ),
      (∀ r s, ContDiffOn ℝ ∞ (fun y => B_pert y r s) (chartDomain H i)) ∧
      (∀ ξ_sec e_sec, ContDiffOn ℝ (l - 2 : ℕ) (η_pert ξ_sec e_sec) (chartDomain H i)) ∧
      (∀ {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U) (e : M.E)
        {y : PlaneCoord} (_hy : y ∈ chartDomain H i),
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
              (vary f.toCoordinates (t • v) (a.domain.curve.ν ((H.coord i).symm y)))
              (∑ j : ι, (α j).pulledForm a.domain (vary f.toCoordinates (t • v))
                (f.φ (t • v) j) (a.param j + t • M.coeff e j)
                ((H.coord i).symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))))
          ((B_pert y).mulVec (fun r => H.source (M.ξ v) i r y) +
            η_pert (M.ξ v) (M.coeff e) y) 0) := by
  have hall : ∀ j : ι, ∃ (B_j : PlaneCoord → Matrix (Fin H.dim) (Fin H.dim) ℝ)
      (η_j : (∀ c : a.domain.curve.C, TangentSpace 𝓘(ℝ, V) (a.u c)) →
        (α j).E → PlaneCoord → Fin H.dim → ℝ),
      (∀ r s, ContDiffOn ℝ ∞ (fun y => B_j y r s) (chartDomain H i)) ∧
      (∀ ξ_sec e_j, ContDiffOn ℝ (l - 2 : ℕ) (η_j ξ_sec e_j) (chartDomain H i)) ∧
      (∀ {k : ℕ} {p : ℝ} (M : Model a k p) (f : Chart M) (v : M.U) (e_j : (α j).E)
        {y : PlaneCoord} (hy : y ∈ chartDomain H i),
        HasDerivAt
          (fun t : ℝ => H.frame
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
              (vary f.toCoordinates (t • v) (a.domain.curve.ν ((H.coord i).symm y)))
              ((α j).pulledForm a.domain (vary f.toCoordinates (t • v))
                (f.φ (t • v) j) (a.param j + t • e_j)
                ((H.coord i).symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y (planeDir 0)))))
          ((B_j y).mulVec (fun r => H.source (M.ξ v) i r y) + η_j (M.ξ v) e_j y) 0) :=
    fun j => exists_pert_decomp_single M₁ b₁ H i j l hl (hb₁_φ j)
  choose B_j η_j hB_cd hη_cd hderiv using hall
  refine ⟨fun y => ∑ j : ι, B_j j y, fun ξ_sec e_sec y => ∑ j : ι, η_j j ξ_sec (e_sec j) y,
    ?_, ?_, ?_⟩
  · intro r s
    have : (fun y => (∑ j : ι, B_j j y) r s) = fun y => ∑ j : ι, B_j j y r s := by
      funext y; simp [Matrix.sum_apply]
    rw [this]
    exact ContDiffOn.sum fun j _ => hB_cd j r s
  · intro ξ_sec e_sec
    exact ContDiffOn.sum fun j _ => hη_cd j ξ_sec (e_sec j)
  · intro k p M f v e y hy
    have hsum := HasDerivAt.sum (u := Finset.univ) fun j _ =>
      hderiv j M f v (M.coeff e j) hy
    have hrhs : (∑ j : ι, ((B_j j y).mulVec (fun r => H.source (M.ξ v) i r y) +
        η_j j (M.ξ v) (M.coeff e j) y)) =
        (∑ j : ι, B_j j y).mulVec (fun r => H.source (M.ξ v) i r y) +
          ∑ j : ι, η_j j (M.ξ v) (M.coeff e j) y := by
      rw [Finset.sum_add_distrib]
      congr 1
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_comm
    rw [hrhs] at hsum
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_sum, map_sum]

end LiftDeriv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
