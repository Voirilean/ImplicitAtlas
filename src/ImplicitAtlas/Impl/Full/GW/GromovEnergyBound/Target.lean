import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Mesh

/-! The target side: primitives of the symplectic form in a finite atlas, the induced value on
small singular triangles, and the cocycle property. -/

set_option maxSynthPendingDepth 3

noncomputable section
open scoped Manifold ContDiff Topology
open Set Metric Filter VFC

namespace ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]

/-! ### Charts -/

theorem symm_mdiff (p : X) {a : E} (ha : a ∈ (chartAt E p).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm a :=
  mdifferentiableAt_atlas_symm (chart_mem_atlas E p) ha

theorem ext_target (p : X) : (extChartAt 𝓘(ℝ, E) p).target = (chartAt E p).target := by
  simp [extChartAt_target]

theorem trans_smooth (p p' : X) {a : E} (ha : a ∈ (chartAt E p).target)
    (ha' : (chartAt E p).symm a ∈ (chartAt E p').source) :
    ContDiffAt ℝ ∞ (fun b => chartAt E p' ((chartAt E p).symm b)) a := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm a :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (by rw [ext_target]; exact ha))
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p')
      ((extChartAt 𝓘(ℝ, E) p).symm a) := contMDiffAt_extChartAt' ha'
  have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun b => chartAt E p' ((chartAt E p).symm b)) a :=
    h2.comp a h1
  exact h.contDiffAt

/-! ### The symplectic form in a chart -/

variable (M : ClosedSymplectic E X)

theorem chart_form (p : X) {a : E} (ha : a ∈ (chartAt E p).target) (u v : E) :
    AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p a u v =
      M.symp.omega ((chartAt E p).symm a)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm a u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm a v) := by
  have hm : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (extChartAt 𝓘(ℝ, E) p).target a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm a :=
    mfderivWithin_of_isOpen (isOpen_extChartAt_target p) (by rw [ext_target]; exact ha)
  unfold AN.chartTwoForm
  simp only [hm]
  rfl

def coordL (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)

/-- The symplectic form in the chart at `p`, as a continuous bilinear form. -/
def form (p : X) (a : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p a (Module.finBasis ℝ E i)
    (Module.finBasis ℝ E j) • (coordL (E := E) i).smulRight (coordL j)

theorem form_apply (p : X) (a u v : E) :
    form M p a u v = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p a u v := by
  have hexp : ∀ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, B u v = ∑ i, ∑ j,
      B (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) *
        ((Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v j) := by
    intro B
    have hu : B u v = ∑ i, (Module.finBasis ℝ E).repr u i * B (Module.finBasis ℝ E i) v := by
      conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr u]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hv : ∀ x : E, B x v = ∑ j, (Module.finBasis ℝ E).repr v j * B x (Module.finBasis ℝ E j) := by
      intro x
      conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hu]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  set L : E →ₗ[ℝ] E := (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (extChartAt 𝓘(ℝ, E) p).target a).toLinearMap with hL
  set B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.BilinForm.comp (M.symp.omega ((extChartAt 𝓘(ℝ, E) p).symm a)) L L with hB
  have h : ∀ s t : E, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p a s t = B s t := fun _ _ => rfl
  rw [h, hexp B]
  unfold form
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  rfl

theorem form_smooth (p : X) : ContDiffOn ℝ ∞ (form M p) (chartAt E p).target := by
  unfold form
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have h := M.symp.smooth p (Module.finBasis ℝ E i) (Module.finBasis ℝ E j)
  rw [ext_target] at h
  exact h.smul contDiffOn_const

theorem form_contDiffAt (p : X) {a : E} (ha : a ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (form M p) a :=
  (form_smooth M p).contDiffAt ((chartAt E p).open_target.mem_nhds ha)

theorem form_skew (p : X) {a : E} (ha : a ∈ (chartAt E p).target) (u v : E) :
    form M p a u v = -form M p a v u := by
  rw [form_apply, form_apply, chart_form M p ha, chart_form M p ha]
  exact M.symp.skew _ _ _

theorem form_cyclic (p : X) {a : E} (ha : a ∈ (chartAt E p).target) (u v w : E) :
    fderiv ℝ (form M p) a u v w + fderiv ℝ (form M p) a v w u +
      fderiv ℝ (form M p) a w u v = 0 := by
  have hf : HasFDerivAt (form M p) (fderiv ℝ (form M p) a) a :=
    ((form_contDiffAt M p ha).differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ r s t : E, fderiv ℝ (form M p) a r s t =
      fderivWithin ℝ (fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z s t)
        (chartAt E p).target a r := by
    intro r s t
    have h1 := (hf.clm_apply (hasFDerivAt_const s a)).clm_apply (hasFDerivAt_const t a)
    have h2 : (fun z => form M p z s t) =
        fun z => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p z s t :=
      funext fun z => form_apply M p z s t
    rw [h2] at h1
    rw [fderivWithin_of_isOpen (chartAt E p).open_target ha, h1.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.zero_apply, add_zero, map_zero]
  have h := M.symp.closed p a (by rw [ext_target]; exact ha) u v w
  unfold AN.extDeriv at h
  rw [ext_target] at h
  rw [hd, hd, hd]
  exact h

theorem form_closed (p : X) {U : Set E} (hU : U ⊆ (chartAt E p).target) :
    Closed2 (form M p) U :=
  ⟨fun _ hx => (form_contDiffAt M p (hU hx)).of_le (by exact_mod_cast le_top),
    fun _ hx => form_skew M p (hU hx), fun _ hx => form_cyclic M p (hU hx)⟩

theorem form_compat (p p' : X) {a : E} (ha : a ∈ (chartAt E p).target)
    (ha' : (chartAt E p).symm a ∈ (chartAt E p').source) (u v : E) :
    form M p a u v = form M p' (chartAt E p' ((chartAt E p).symm a))
      (fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) a u)
      (fderiv ℝ (fun b => chartAt E p' ((chartAt E p).symm b)) a v) := by
  set T : E → E := fun b => chartAt E p' ((chartAt E p).symm b) with hT
  have hpt : (chartAt E p').symm (T a) = (chartAt E p).symm a := (chartAt E p').left_inv ha'
  have hTa : T a ∈ (chartAt E p').target := (chartAt E p').map_source ha'
  have hTd : DifferentiableAt ℝ T a := (trans_smooth p p' ha ha').differentiableAt (by simp)
  have hev : (chartAt E p).symm =ᶠ[𝓝 a] (chartAt E p').symm ∘ T := by
    have h1 : ∀ᶠ b in 𝓝 a, (chartAt E p).symm b ∈ (chartAt E p').source :=
      ((chartAt E p).continuousAt_symm ha).preimage_mem_nhds
        ((chartAt E p').open_source.mem_nhds ha')
    filter_upwards [h1] with b hb
    exact ((chartAt E p').left_inv hb).symm
  have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E p').symm ∘ T) a =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p').symm (T a)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T a) :=
    mfderiv_comp a (symm_mdiff p' hTa) hTd.mdifferentiableAt
  have hD : ∀ s : E, (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm a s) =
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p').symm (T a) (fderiv ℝ T a s)) := by
    intro s
    have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    rw [hcomp, mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 s
  have key : ∀ (x x' : X), x = x' → ∀ s t : E, M.symp.omega x s t = M.symp.omega x' s t := by
    intro x x' h s t
    subst h
    rfl
  rw [form_apply, form_apply, chart_form M p ha, chart_form M p' hTa]
  refine Eq.trans ?_ (key _ _ hpt.symm _ _)
  exact congrArg₂ (fun s t : E => M.symp.omega ((chartAt E p).symm a) s t) (hD u) (hD v)

/-- The primitive of the symplectic form in the chart at `p`. -/
def one (p : X) : E → E →L[ℝ] ℝ := prim (form M p) (chartAt E p p)

/-! ### The finite atlas -/

variable (g : Mesh.Good E X)

def Bx (y : X) : Set E := ball (chartAt E (g.idx y) (g.idx y)) (g.r (g.idx y))

def Wx (y : X) : Set E := ball (chartAt E (g.idx y) y) g.ρ ∩ Bx g y

theorem Bx_target (y : X) : Bx g y ⊆ (chartAt E (g.idx y)).target :=
  ball_subset_closedBall.trans (g.sub y)

theorem center_mem (y : X) :
    chartAt E (g.idx y) (g.idx y) ∈ Bx g y := mem_ball_self (g.rpos _)

theorem one_smooth (y : X) {a : E} (ha : a ∈ Bx g y) : ContDiffAt ℝ 1 (one M (g.idx y)) a :=
  prim_smooth (form_closed M _ (Bx_target g y)) (convex_ball _ _) isOpen_ball (center_mem g y) ha

theorem one_d (y : X) {a : E} (ha : a ∈ Bx g y) (u v : E) :
    fderiv ℝ (one M (g.idx y)) a u v - fderiv ℝ (one M (g.idx y)) a v u =
      form M (g.idx y) a u v :=
  prim_d (form_closed M _ (Bx_target g y)) (convex_ball _ _) isOpen_ball (center_mem g y) ha u v

theorem half_Bx (y : X) {a : E}
    (ha : a ∈ ball (chartAt E (g.idx y) (g.idx y)) (g.r (g.idx y) / 2)) : a ∈ Bx g y :=
  ball_subset_ball (half_le_self (g.rpos _).le) ha

theorem near_source (y z : X) (h : dist z y < g.ℓ) :
    z ∈ (chartAt E (g.idx y)).source ∧ chartAt E (g.idx y) z ∈ Bx g y :=
  ⟨(g.near y z h).1, half_Bx g y (g.near y z h).2⟩

/-- Changing the base point of a path integral costs an exact term. -/
theorem transfer (y y' : X) (hyy : dist y y' < g.δ) : ∃ H : E → ℝ, ∀ γ : ℝ → X,
    (∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt γ t) → (∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) y < g.δ₁) →
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun s => chartAt E (g.idx y) (γ s)) t) →
    pathInt (one M (g.idx y)) (fun s => chartAt E (g.idx y) (γ s)) =
      H (chartAt E (g.idx y) (γ 1)) - H (chartAt E (g.idx y) (γ 0)) +
        pathInt (one M (g.idx y')) (fun s => chartAt E (g.idx y') (γ s)) := by
  set p := g.idx y with hp
  set p' := g.idx y' with hp'
  set T : E → E := fun b => chartAt E p' ((chartAt E p).symm b) with hT
  set θ : E → E →L[ℝ] ℝ := fun a => one M p a - pull T (one M p') a with hθ
  have hW : ∀ a ∈ Wx g y, a ∈ (chartAt E p).target ∧
      (chartAt E p).symm a ∈ (chartAt E p').source ∧ T a ∈ Bx g y' := by
    intro a ha
    have h1 := g.back y a ha.1 ha.2
    have h2 : dist ((chartAt E p).symm a) y' < g.ℓ := by
      have := dist_triangle ((chartAt E p).symm a) y y'
      have := g.ηle
      have := g.δle
      have := g.ℓpos
      linarith
    exact ⟨Bx_target g y ha.2, (near_source g y' _ h2).1, (near_source g y' _ h2).2⟩
  have hsm : ∀ a ∈ Wx g y, ContDiffAt ℝ 1 (pull T (one M p')) a := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hW a ha
    exact pull_smooth ((trans_smooth p p' h1 h2).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
      (one_smooth M g y' h3)
  have hcl : Closed θ (Wx g y) := by
    refine ⟨fun a ha => (one_smooth M g y ha.2).sub (hsm a ha), fun a ha u v => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hW a ha
    have hd1 : DifferentiableAt ℝ (one M p) a := (one_smooth M g y ha.2).differentiableAt le_rfl
    have hd2 := (hsm a ha).differentiableAt le_rfl
    have hsub : fderiv ℝ θ a = fderiv ℝ (one M p) a - fderiv ℝ (pull T (one M p')) a :=
      fderiv_sub hd1 hd2
    rw [hsub]
    have e1 := one_d M g y ha.2 u v
    have e2 := pull_d (F := T) (a := one M p')
      ((trans_smooth p p' h1 h2).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) (one_smooth M g y' h3) u v
    have e3 := one_d M g y' h3 (fderiv ℝ T a u) (fderiv ℝ T a v)
    have e4 := form_compat M p p' h1 h2 u v
    simp only [ContinuousLinearMap.sub_apply]
    rw [← hp] at e1
    rw [← hp'] at e3
    linear_combination e1 - e2 - e3 + e4
  obtain ⟨H, hH⟩ := hcl.exists_potential ((convex_ball _ _).inter (convex_ball _ _))
    (isOpen_ball.inter isOpen_ball)
  refine ⟨H, fun γ hγc hγd hγs => ?_⟩
  set z : ℝ → E := fun s => chartAt E p (γ s) with hz
  have hsrc : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (chartAt E p).source := fun t ht =>
    (near_source g y _ ((hγd t ht).trans_le g.δ₁le)).1
  have hgood : GoodPath (Wx g y) z :=
    ⟨fun t ht => ⟨g.fwd y _ (hγd t ht), (near_source g y _ ((hγd t ht).trans_le g.δ₁le)).2⟩,
      hγs⟩
  have h1 := hH z hgood
  have h2 : pathInt θ z = pathInt (one M p) z - pathInt (pull T (one M p')) z :=
    pathInt_sub hgood (fun a ha => (one_smooth M g y ha.2).continuousAt.continuousWithinAt)
      (fun a ha => (hsm a ha).continuousAt.continuousWithinAt)
  have h3 : pathInt (one M p') (T ∘ z) = pathInt (pull T (one M p')) z := by
    refine pathInt_pull (fun t ht => ?_) (fun t ht => (hγs t ht).differentiableAt le_rfl)
    obtain ⟨a1, a2, _⟩ := hW _ (hgood.mem t ht)
    exact (trans_smooth p p' a1 a2).differentiableAt (by simp)
  have h4 : pathInt (one M p') (T ∘ z) = pathInt (one M p') (fun s => chartAt E p' (γ s)) := by
    refine pathInt_congr _ fun t ht => ?_
    have : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt E p).source :=
      (hγc t ht).preimage_mem_nhds ((chartAt E p).open_source.mem_nhds (hsrc t ht))
    filter_upwards [this] with s hs
    show chartAt E p' ((chartAt E p).symm (chartAt E p (γ s))) = chartAt E p' (γ s)
    rw [(chartAt E p).left_inv hs]
  show pathInt (one M p) z = H (z 1) - H (z 0) + pathInt (one M p') (fun s => chartAt E p' (γ s))
  rw [← h4, h3]
  linarith

/-! ### Edges and triangles -/

/-- The straight edge from `u` to `v` in the chart chosen for `u`. -/
def edge (u v : X) (t : ℝ) : X :=
  (chartAt E (g.idx u)).symm (seg (chartAt E (g.idx u) u) (chartAt E (g.idx u) v) t)

def Fx (y u v : X) : ℝ :=
  pathInt (one M (g.idx y)) (fun s => chartAt E (g.idx y) (edge (E := E) g u v s))

theorem edge_facts (y u v : X) (hu : dist u y < g.δ) (hv : dist v y < g.δ) :
    edge (E := E) g u v 0 = u ∧ edge (E := E) g u v 1 = v ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt (edge (E := E) g u v) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, dist (edge (E := E) g u v t) y < g.δ₁) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun s => chartAt E (g.idx y) (edge (E := E) g u v s)) t) := by
  obtain ⟨h1, h2, h3⟩ := g.edge y u v hu hv
  have htar : ∀ t ∈ Icc (0 : ℝ) 1, seg (chartAt E (g.idx u) u) (chartAt E (g.idx u) v) t ∈
      (chartAt E (g.idx u)).target := fun t ht =>
    Bx_target g u (half_Bx g u (h3 t ht).1)
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => (h3 t ht).2, fun t ht => ?_⟩
  · unfold edge
    rw [seg_zero]
    exact (chartAt E (g.idx u)).left_inv h1
  · unfold edge
    rw [seg_one]
    exact (chartAt E (g.idx u)).left_inv h2
  · exact ContinuousAt.comp (g := (chartAt E (g.idx u)).symm)
      ((chartAt E (g.idx u)).continuousAt_symm (htar t ht)) (seg_contDiff _ _).continuous.continuousAt
  · have hs : (chartAt E (g.idx u)).symm (seg (chartAt E (g.idx u) u) (chartAt E (g.idx u) v) t) ∈
        (chartAt E (g.idx y)).source :=
      (near_source g y _ ((h3 t ht).2.trans_le g.δ₁le)).1
    exact ((trans_smooth _ _ (htar t ht) hs).of_le (by exact_mod_cast le_top)).comp t
      ((seg_contDiff _ _).contDiffAt.of_le (by exact_mod_cast le_top))

def V3 (y0 y1 y2 : X) : ℝ :=
  Fx M g y0 y0 y1 + Fx M g y0 y1 y2 - Fx M g y0 y0 y2

theorem V3_cocycle (q0 q1 q2 q3 : X) (h10 : dist q1 q0 < g.δ) (h20 : dist q2 q0 < g.δ)
    (h30 : dist q3 q0 < g.δ) (h11 : dist q1 q1 < g.δ) (h21 : dist q2 q1 < g.δ)
    (h31 : dist q3 q1 < g.δ) :
    V3 M g q1 q2 q3 - V3 M g q0 q2 q3 + V3 M g q0 q1 q3 - V3 M g q0 q1 q2 = 0 := by
  obtain ⟨H, hH⟩ := transfer M g q1 q0 h10
  have hF : ∀ u v : X, dist u q1 < g.δ → dist v q1 < g.δ → Fx M g q1 u v =
      H (chartAt E (g.idx q1) v) - H (chartAt E (g.idx q1) u) + Fx M g q0 u v := by
    intro u v hu hv
    obtain ⟨e0, e1, ec, ed, es⟩ := edge_facts (E := E) g q1 u v hu hv
    have h := hH (edge (E := E) g u v) ec ed es
    rw [e0, e1] at h
    exact h
  unfold V3
  rw [hF q1 q2 h11 h21, hF q2 q3 h21 h31, hF q1 q3 h11 h31]
  ring

def valX (σ : C(DeltaQ 2, X)) : ℝ := V3 M g (σ (vtx 2 0)) (σ (vtx 2 1)) (σ (vtx 2 2))

theorem valX_cocycle (t : C(DeltaQ 3, X))
    (ht : ∀ i j : Fin 4, dist (t (vtx 3 i)) (t (vtx 3 j)) < g.δ) :
    ev (valX M g) (dL 2 (simplexChain t 1)) = 0 := by
  have hs : ∀ (i : Fin 4) (l : Fin 3),
      (t.comp (BarySubdiv.cofaceTop 2 i)) (vtx 2 l) = t (vtx 3 (i.succAbove l)) := by
    intro i l
    rw [ContinuousMap.comp_apply, cofaceTop_vtx]
  have h4 : ∀ f : Fin (2 + 2) → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [dL_simplex, map_sum]
  simp only [map_smul, ev_simplex, valX, hs]
  rw [h4]
  have h := V3_cocycle M g (t (vtx 3 0)) (t (vtx 3 1)) (t (vtx 3 2)) (t (vtx 3 3))
    (ht 1 0) (ht 2 0) (ht 3 0) (ht 1 1) (ht 2 1) (ht 3 1)
  have a00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have a01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have a02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have a10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have a11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have a12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have a20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have a21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have a22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have a30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have a31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have a32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := rfl
  rw [a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32]
  have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e0, e1, e2, e3]
  simp only [Rat.smul_def]
  push_cast
  linear_combination h

/-- The value on a finely subdivided cycle depends only on its homology class. -/
theorem exists_class_value (w : ImplicitAtlas.Full.AN.SingHom.Chain 2 X)
    (hw : boundary 2 w = 0) :
    ∃ C : ℝ, ∀ (w' : ImplicitAtlas.Full.AN.SingHom.Chain 2 X)
      (τ : ImplicitAtlas.Full.AN.SingHom.Chain 3 X), w' = w + boundary 3 τ →
      ∀ᶠ m in atTop, ev (valX M g) (Sp X 2 m (toQ 2 w')) = C := by
  have hU : ∀ i : X, IsOpen (ball i (g.δ / 2)) := fun _ => isOpen_ball
  have hcov : ∀ y : X, ∃ i : X, y ∈ ball i (g.δ / 2) := fun y =>
    ⟨y, mem_ball_self (half_pos g.δpos)⟩
  have hco : ∀ t : C(DeltaQ 3, X), (∃ i : X, range t ⊆ ball i (g.δ / 2)) →
      ev (valX M g) (dL 2 (simplexChain t 1)) = 0 := by
    rintro t ⟨i, hi⟩
    refine valX_cocycle M g t fun a b => ?_
    have h1 : dist (t (vtx 3 a)) i < g.δ / 2 := hi (mem_range_self _)
    have h2 : dist (t (vtx 3 b)) i < g.δ / 2 := hi (mem_range_self _)
    have := dist_triangle_right (t (vtx 3 a)) (t (vtx 3 b)) i
    linarith
  have hwQ : dL 1 (toQ 2 w) = 0 := by rw [toQ_boundary, hw, map_zero]
  obtain ⟨C, hC⟩ := eventually_const _ (valX M g) hU hcov hco (toQ 2 w) hwQ
  refine ⟨C, fun w' τ h => ?_⟩
  filter_upwards [hC, eventually_boundary _ (valX M g) hU hcov hco (toQ 3 τ)] with m h1 h2
  rw [h, map_add, map_add, map_add, h1, ← toQ_boundary, h2, add_zero]

end ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
