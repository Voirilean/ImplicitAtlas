import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Lift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Enumeration.Basic

/-!
# The Čech decomposition of the linearised nodal Cousin data

A compatible datum `(θ, θx, θy)` on the product discs and the two branches of each node is
transported to a vector field valued cocycle on an open cover of the normalisation of the central
fibre by the traces of the discs and one open set on each branch.  The given description of `H¹`
of the pointed normalisation then writes it as a combination of fixed classes plus a coboundary,
and reading the coboundary in the coordinates of the pieces gives the unknowns `(w, u, uy)`.

The branch fields of the unknowns need not vanish at the preimages of the marks, while the cocycle
must: the difference is absorbed by a Lagrange polynomial in the branch coordinate vanishing at
the node.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

namespace NodalLinear

namespace Decomposition

/-! ## Vector fields in coordinates on a Riemann surface -/

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- `θ` is the coefficient of a holomorphic vector field at `p`. -/
def Hol (θ : M → ℂ) (p : M) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ ((chartAt ℂ p).symm z) = h z * chartFactor M p z

/-- The derivative of `f` in the preferred chart at its base point. -/
def dco (f : M → ℂ) (a : M) : ℂ := deriv (f ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)

private theorem analyticAt_derivative {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (deriv f) x := by
  obtain ⟨s, hs, ho, hx⟩ := _root_.mem_nhds_iff.1 h.eventually_analyticAt
  exact AnalyticOnNhd.deriv (s := s) (fun y hy => hs hy) x hx

theorem differentiableAt_chart_comp (p : M) {u : ℂ} (hu : u ∈ (chartAt ℂ p).target) {f : M → ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ((chartAt ℂ p).symm u)) :
    DifferentiableAt ℂ (f ∘ (chartAt ℂ p).symm) u :=
  (hf.comp u (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hu)).differentiableAt

theorem hasDerivAt_dco {f : M → ℂ} {a : M} (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f a) :
    HasDerivAt (f ∘ (chartAt ℂ a).symm) (dco f a) (chartAt ℂ a a) := by
  have h : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ((chartAt ℂ a).symm (chartAt ℂ a a)) := by
    rwa [(chartAt ℂ a).left_inv (mem_chart_source ℂ a)]
  exact (differentiableAt_chart_comp a ((chartAt ℂ a).map_source (mem_chart_source ℂ a))
    h).hasDerivAt

theorem hasDerivAt_chart_comp (p : M) {u : ℂ} (hu : u ∈ (chartAt ℂ p).target) {f : M → ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ((chartAt ℂ p).symm u)) :
    HasDerivAt (f ∘ (chartAt ℂ p).symm)
      (dco f ((chartAt ℂ p).symm u) * chartFactor M p u) u := by
  set q := (chartAt ℂ p).symm u with hq
  have hsrc : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have h1 : HasDerivAt ((chartAt ℂ q) ∘ (chartAt ℂ p).symm) (chartFactor M p u) u :=
    (differentiableAt_chart_comp p hu
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hsrc)).hasDerivAt
  have h2 : HasDerivAt (f ∘ (chartAt ℂ q).symm) (dco f q)
      (((chartAt ℂ q) ∘ (chartAt ℂ p).symm) u) := hasDerivAt_dco hf
  refine (h2.comp u h1).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ w in 𝓝 u, (chartAt ℂ p).symm w ∈ (chartAt ℂ q).source :=
    ((chartAt ℂ p).continuousAt_symm hu).preimage_mem_nhds
      ((chartAt ℂ q).open_source.mem_nhds hsrc)
  filter_upwards [hev] with w hw
  simp only [Function.comp_apply, (chartAt ℂ q).left_inv hw]

theorem chartFactor_ne (p : M) {u : ℂ} (hu : u ∈ (chartAt ℂ p).target) :
    chartFactor M p u ≠ 0 := by
  set q := (chartAt ℂ p).symm u with hq
  set V := (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (chartAt ℂ q).source with hV
  have hVo : IsOpen V := (chartAt ℂ p).isOpen_inter_preimage_symm (chartAt ℂ q).open_source
  have huV : u ∈ V := ⟨hu, mem_chart_source ℂ q⟩
  have hd : DifferentiableOn ℂ ((chartAt ℂ q) ∘ (chartAt ℂ p).symm) V := fun w hw =>
    (differentiableAt_chart_comp p hw.1
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ q) hw.2)).differentiableWithinAt
  have hi : InjOn ((chartAt ℂ q) ∘ (chartAt ℂ p).symm) V := fun w hw w' hw' h =>
    (chartAt ℂ p).symm.injOn hw.1 hw'.1 ((chartAt ℂ q).injOn hw.2 hw'.2 h)
  exact deriv_ne_zero_of_injOn hVo hd hi huV

theorem dco_ne {U : Set M} (hU : IsOpen U) {f : M → ℂ}
    (hf : ∀ a ∈ U, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f a) (hi : InjOn f U) {a : M}
    (ha : a ∈ U) : dco f a ≠ 0 := by
  set V := (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' U with hV
  have hVo : IsOpen V := (chartAt ℂ a).isOpen_inter_preimage_symm hU
  have hmem : chartAt ℂ a a ∈ V := ⟨(chartAt ℂ a).map_source (mem_chart_source ℂ a), by
    rw [mem_preimage, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]; exact ha⟩
  have hd : DifferentiableOn ℂ (f ∘ (chartAt ℂ a).symm) V := fun w hw =>
    (differentiableAt_chart_comp a hw.1 (hf _ hw.2)).differentiableWithinAt
  have hij : InjOn (f ∘ (chartAt ℂ a).symm) V := fun w hw w' hw' h =>
    (chartAt ℂ a).symm.injOn hw.1 hw'.1 (hi hw.2 hw'.2 h)
  exact deriv_ne_zero_of_injOn hVo hd hij hmem

theorem hol_zero (p : M) : Hol (fun _ => (0 : ℂ)) p :=
  ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun _ => by simp⟩

theorem Hol.sub {θ θ' : M → ℂ} {p : M} (h : Hol θ p) (h' : Hol θ' p) :
    Hol (fun a => θ a - θ' a) p := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨fun z => k z - k' z, hk.sub hk', ?_⟩
  filter_upwards [e, e'] with z a a'
  rw [a, a', sub_mul]

theorem Hol.congr {θ θ' : M → ℂ} {p : M} (h : Hol θ p) (he : θ' =ᶠ[𝓝 p] θ) : Hol θ' p := by
  obtain ⟨k, hk, hev⟩ := h
  refine ⟨k, hk, ?_⟩
  have ht : Tendsto (chartAt ℂ p).symm (𝓝 (chartAt ℂ p p)) (𝓝 p) := by
    have hc := ((chartAt ℂ p).continuousAt_symm
      ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).tendsto
    rwa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at hc
  filter_upwards [hev, ht.eventually he] with z a a'
  rw [a', a]

/-- `q (f) ∂/∂f` is a holomorphic vector field. -/
theorem hol_of_coordinate {U : Set M} (hU : IsOpen U) {f : M → ℂ}
    (hf : ∀ a ∈ U, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f a) (hi : InjOn f U) {p : M}
    (hp : p ∈ U) {q : ℂ → ℂ} (hq : AnalyticAt ℂ q (f p)) :
    Hol (fun a => q (f a) / dco f a) p := by
  set V := (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' U with hV
  have hVo : IsOpen V := (chartAt ℂ p).isOpen_inter_preimage_symm hU
  have hpp : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hmem : chartAt ℂ p p ∈ V := ⟨(chartAt ℂ p).map_source (mem_chart_source ℂ p), by
    rw [mem_preimage, hpp]; exact hp⟩
  have hd : DifferentiableOn ℂ (f ∘ (chartAt ℂ p).symm) V := fun w hw =>
    (differentiableAt_chart_comp p hw.1 (hf _ hw.2)).differentiableWithinAt
  have han : AnalyticAt ℂ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    hd.analyticAt (hVo.mem_nhds hmem)
  have hder : ∀ w ∈ V, deriv (f ∘ (chartAt ℂ p).symm) w
      = dco f ((chartAt ℂ p).symm w) * chartFactor M p w := fun w hw =>
    (hasDerivAt_chart_comp p hw.1 (hf _ hw.2)).deriv
  have hne : deriv (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := by
    rw [hder _ hmem, hpp]
    exact mul_ne_zero (dco_ne hU hf hi hp) (chartFactor_ne p hmem.1)
  refine ⟨fun w => q ((f ∘ (chartAt ℂ p).symm) w) / deriv (f ∘ (chartAt ℂ p).symm) w, ?_, ?_⟩
  · have hq' : AnalyticAt ℂ q ((f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) := by
      rwa [Function.comp_apply, hpp]
    exact (hq'.comp han).div (analyticAt_derivative han) hne
  · filter_upwards [hVo.mem_nhds hmem] with w hw
    have hcf := chartFactor_ne p hw.1
    rw [hder w hw, Function.comp_apply, div_mul_eq_mul_div, mul_div_mul_right _ _ hcf]

/-- The component of the vector field `θ` in the coordinate `f` on `U`. -/
def comp (U : Set M) (f θ : M → ℂ) (ζ : ℂ) : ℂ :=
  by
    classical
    exact if h : ∃ a, a ∈ U ∧ f a = ζ then θ h.choose * dco f h.choose else 0

theorem comp_eq {U : Set M} {f θ : M → ℂ} (hi : InjOn f U) {a : M} (ha : a ∈ U) :
    comp U f θ (f a) = θ a * dco f a := by
  have h : ∃ a', a' ∈ U ∧ f a' = f a := ⟨a, ha, rfl⟩
  have : h.choose = a := hi h.choose_spec.1 ha h.choose_spec.2
  unfold comp
  rw [dif_pos h, this]

theorem differentiableAt_component {U : Set M} (hU : IsOpen U) {f : M → ℂ}
    (hf : ∀ a ∈ U, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f a) (hi : InjOn f U) {θ : M → ℂ}
    {U' : Set M} (hU' : IsOpen U') (hsub : U' ⊆ U) {p : M} (hp : p ∈ U') (hθ : Hol θ p) :
    DifferentiableAt ℂ (comp U f θ) (f p) := by
  obtain ⟨k, hk, hev⟩ := hθ
  set V := (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' U' with hV
  have hVo : IsOpen V := (chartAt ℂ p).isOpen_inter_preimage_symm hU'
  have hpp : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hmem : chartAt ℂ p p ∈ V := ⟨(chartAt ℂ p).map_source (mem_chart_source ℂ p), by
    rw [mem_preimage, hpp]; exact hp⟩
  set G := f ∘ (chartAt ℂ p).symm with hG
  have hd : DifferentiableOn ℂ G V := fun w hw =>
    (differentiableAt_chart_comp p hw.1 (hf _ (hsub hw.2))).differentiableWithinAt
  have han : AnalyticAt ℂ G (chartAt ℂ p p) := hd.analyticAt (hVo.mem_nhds hmem)
  have hder : ∀ w ∈ V, deriv G w = dco f ((chartAt ℂ p).symm w) * chartFactor M p w :=
    fun w hw => (hasDerivAt_chart_comp p hw.1 (hf _ (hsub hw.2))).deriv
  have hne : deriv G (chartAt ℂ p p) ≠ 0 := by
    rw [hder _ hmem, hpp]
    exact mul_ne_zero (dco_ne hU hf hi (hsub hp)) (chartFactor_ne p hmem.1)
  have hs : HasStrictDerivAt G (deriv G (chartAt ℂ p p)) (chartAt ℂ p p) :=
    han.hasStrictFDerivAt.hasStrictDerivAt
  have hsF := hs.hasStrictFDerivAt_equiv hne
  set I := hsF.localInverse G _ (chartAt ℂ p p) with hI
  have hG0 : G (chartAt ℂ p p) = f p := by rw [hG, Function.comp_apply, hpp]
  have hI0 : I (f p) = chartAt ℂ p p := by rw [← hG0]; exact hsF.localInverse_apply_image
  have hIc : ContinuousAt I (f p) := by rw [← hG0]; exact hsF.localInverse_continuousAt
  have hIr : ∀ᶠ ζ in 𝓝 (f p), G (I ζ) = ζ := by rw [← hG0]; exact hsF.eventually_right_inverse
  have hId : DifferentiableAt ℂ I (f p) := by
    rw [← hG0]; exact hsF.to_localInverse.hasFDerivAt.differentiableAt
  have hW : ∀ᶠ w in 𝓝 (chartAt ℂ p p),
      w ∈ V ∧ θ ((chartAt ℂ p).symm w) = k w * chartFactor M p w :=
    (hVo.eventually_mem hmem).and hev
  have hIt : Tendsto I (𝓝 (f p)) (𝓝 (chartAt ℂ p p)) := by
    have := hIc.tendsto
    rwa [hI0] at this
  have heq : comp U f θ =ᶠ[𝓝 (f p)] fun ζ => k (I ζ) * deriv G (I ζ) := by
    filter_upwards [hIr, hIt.eventually hW] with ζ h1 h2
    obtain ⟨h2, h3⟩ := h2
    have hq : (chartAt ℂ p).symm (I ζ) ∈ U := hsub h2.2
    have hfq : f ((chartAt ℂ p).symm (I ζ)) = ζ := h1
    have h4 := comp_eq (θ := θ) hi hq
    rw [hfq] at h4
    rw [h4, h3, hder _ h2]
    ring
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hk' : DifferentiableAt ℂ k (I (f p)) := by rw [hI0]; exact hk.differentiableAt
  have hg' : DifferentiableAt ℂ (deriv G) (I (f p)) := by
    rw [hI0]; exact (analyticAt_derivative han).differentiableAt
  exact (hk'.comp (f p) hId).mul (hg'.comp (f p) hId)

end Surface

/-! ## The normalisation of the central fibre -/

variable {g n : ℕ}

/-- The normalisation of the central fibre, mapped to the total space. -/
def pt (F : CurveFamilyData g n) (b : F.B) (a : (F.obj b).val.curve.N) : F.T :=
  ν0 F b (F.norm b a)

variable {F : CurveFamilyData g n} {b : F.B}

theorem pt_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (pt F b) :=
  (ν0_smooth F b).comp (F.norm b).contMDiff

theorem pt_proj (a : (F.obj b).val.curve.N) : F.F.proj (pt F b a) = b := ν0_proj _

theorem pt_eq (a : (F.obj b).val.curve.N) :
    pt F b a = (F.realise b ((F.obj b).val.curve.ν a)).val :=
  (congrArg Subtype.val (F.descent b a)).symm

theorem pt_surj {y : F.T} (hy : F.F.proj y = b) : ∃ a, pt F b a = y := by
  obtain ⟨a, ha⟩ := (F.obj b).val.curve.ν_surjective ((F.realise b).symm ⟨y, hy⟩)
  refine ⟨a, ?_⟩
  rw [pt_eq, ha, (F.realise b).apply_symm_apply]

theorem pt_unique {a a' : (F.obj b).val.curve.N}
    (hs : pt F b a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    (h : pt F b a = pt F b a') : a = a' :=
  (F.norm b).injective ((F.geom.norm b).unique_lift _ _ hs (Subtype.ext h))

variable (D : NodalCover F b)

/-! ## The two branch points of a node -/

theorem exists_branches (k : Fin D.δ) :
    ∃ z : Bool → Car F b, z false ≠ z true ∧ (∀ s, ν0 F b (z s) = D.node k) ∧
      (∀ w, ν0 F b w = D.node k → w = z false ∨ w = z true) ∧
      D.IsBranch (D.X k) (D.Y k) (z false) ∧ D.IsBranch (D.Y k) (D.X k) (z true) := by
  obtain ⟨z0, z1, hne, h0, h1, hall⟩ := D.node_lifts k
  have hP0 : D.X k (D.node k) = 0 := D.hX0 k
  have hQ0 : D.Y k (D.node k) = 0 := D.hY0 k
  have hYX : ∀ y ∈ D.O k, ∀ y' ∈ D.O k, F.F.proj y = F.F.proj y' → D.Y k y = D.Y k y' →
      D.X k y = D.X k y' → y = y' := fun y hy y' hy' hp h1 h2 => D.hinj k y hy y' hy' hp h2 h1
  rcases D.branch_or k z0 h0 with b0 | b0 <;> rcases D.branch_or k z1 h1 with b1 | b1
  · exact (D.not_same_branch k hP0 (D.hinj k) (fun y hy h => ((D.hns k y hy).1 h).1)
      hne h0 h1 b0 b1).elim
  · refine ⟨fun s => bif s then z1 else z0, hne, fun s => ?_, hall, b0, b1⟩
    cases s
    exacts [h0, h1]
  · refine ⟨fun s => bif s then z0 else z1, hne.symm, fun s => ?_,
      fun w hw => (hall w hw).symm, b1, b0⟩
    cases s
    exacts [h1, h0]
  · exact (D.not_same_branch k hQ0 hYX (fun y hy h => ((D.hns k y hy).1 h).2)
      hne h0 h1 b0 b1).elim

/-- The points of the normalisation over the node `β.1` on the branch `β.2`. -/
def pb (β : Fin D.δ × Bool) : (F.obj b).val.curve.N :=
  (F.norm b).symm ((exists_branches D β.1).choose β.2)

theorem pt_pb (β : Fin D.δ × Bool) : pt F b (pb D β) = D.node β.1 := by
  unfold pt pb
  rw [(F.norm b).apply_symm_apply]
  exact (exists_branches D β.1).choose_spec.2.1 β.2

theorem pb_injective : Function.Injective (pb D) := by
  rintro ⟨k, s⟩ ⟨k', s'⟩ h
  have hk : k = k' := by
    have h1 := pt_pb D (k, s)
    rw [h, pt_pb D (k', s')] at h1
    exact (D.node_inj h1).symm
  subst hk
  have hz : (exists_branches D k).choose s = (exists_branches D k).choose s' :=
    (F.norm b).symm.injective h
  have hne := (exists_branches D k).choose_spec.1
  cases s <;> cases s'
  · rfl
  · exact absurd hz hne
  · exact absurd hz.symm hne
  · rfl

theorem exists_pb_of_node {a : (F.obj b).val.curve.N} {k : Fin D.δ} (h : pt F b a = D.node k) :
    ∃ s, a = pb D (k, s) := by
  rcases (exists_branches D k).choose_spec.2.2.1 (F.norm b a) h with h' | h'
  · refine ⟨false, ?_⟩
    unfold pb
    rw [← h', (F.norm b).symm_apply_apply]
  · refine ⟨true, ?_⟩
    unfold pb
    rw [← h', (F.norm b).symm_apply_apply]

theorem not_smooth_pb (β : Fin D.δ × Bool) :
    pt F b (pb D β) ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  rw [pt_pb]
  exact D.node_not_smooth β.1

/-! ## The coordinate of a branch -/

/-- The coordinate along the branch. -/
def Pc (β : Fin D.δ × Bool) : F.T → ℂ := bif β.2 then D.Y β.1 else D.X β.1

/-- The coordinate vanishing on the branch. -/
def Qc (β : Fin D.δ × Bool) : F.T → ℂ := bif β.2 then D.X β.1 else D.Y β.1

theorem Pc_hol (β : Fin D.δ × Bool) :
    ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Pc D β) (D.O β.1) := by
  rcases β with ⟨k, _ | _⟩
  exacts [D.hX k, D.hY k]

theorem Pc_node (β : Fin D.δ × Bool) : Pc D β (D.node β.1) = 0 := by
  rcases β with ⟨k, _ | _⟩
  exacts [D.hX0 k, D.hY0 k]

theorem PQ_injective (β : Fin D.δ × Bool) : ∀ y ∈ D.O β.1, ∀ y' ∈ D.O β.1,
    F.F.proj y = F.F.proj y' → Pc D β y = Pc D β y' → Qc D β y = Qc D β y' → y = y' := by
  rcases β with ⟨k, _ | _⟩
  · exact D.hinj k
  · exact fun y hy y' hy' hp h1 h2 => D.hinj k y hy y' hy' hp h2 h1

theorem PQ_mul (β : Fin D.δ × Bool) {y : F.T} (hy : y ∈ D.O β.1) (hp : F.F.proj y = b) :
    Pc D β y * Qc D β y = 0 := by
  have h := D.hprod β.1 y hy
  rw [hp, D.hτb] at h
  rcases β with ⟨k, _ | _⟩
  exacts [h, (mul_comm _ _).trans h]

theorem PQ_smooth (β : Fin D.δ × Bool) {y : F.T} (hy : y ∈ D.O β.1) :
    y ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
      Pc D β y = 0 ∧ Qc D β y = 0 := by
  rcases β with ⟨k, _ | _⟩
  exacts [D.hns k y hy, (D.hns k y hy).trans and_comm]

theorem Pc_norm (β : Fin D.δ × Bool) {y : F.T} (hy : y ∈ D.O β.1) : ‖Pc D β y‖ < D.δr := by
  rcases β with ⟨k, _ | _⟩
  exacts [(D.hbound k y hy).1, (D.hbound k y hy).2]

theorem Pc_surj (β : Fin D.δ × Bool) {ζ : ℂ} (hζ : ‖ζ‖ < D.δr) :
    ∃ y ∈ D.O β.1, F.F.proj y = b ∧ Pc D β y = ζ ∧ Qc D β y = 0 := by
  rcases β with ⟨k, _ | _⟩
  · obtain ⟨y, hy, hp, h1, h2⟩ := D.hsurj k b D.hbVn ζ 0 hζ (by simpa using D.hδr)
      (by rw [mul_zero, D.hτb])
    exact ⟨y, hy, hp, h1, h2⟩
  · obtain ⟨y, hy, hp, h1, h2⟩ := D.hsurj k b D.hbVn 0 ζ (by simpa using D.hδr) hζ
      (by rw [zero_mul, D.hτb])
    exact ⟨y, hy, hp, h2, h1⟩

theorem Pc_branch (β : Fin D.δ × Bool) :
    D.IsBranch (Pc D β) (Qc D β) ((exists_branches D β.1).choose β.2) := by
  rcases β with ⟨k, _ | _⟩
  exacts [(exists_branches D k).choose_spec.2.2.2.1, (exists_branches D k).choose_spec.2.2.2.2]

/-! ## The open cover -/

/-- The trace of the central disc `i`. -/
def Ud (i : Fin D.m) : Set (F.obj b).val.curve.N :=
  {a | pt F b a ∈ D.W i ∧ D.φ i (pt F b a) ∈ ball (0 : ℂ) D.r}

/-- The coordinate of the disc `i`. -/
def fd (i : Fin D.m) (a : (F.obj b).val.curve.N) : ℂ := D.φ i (pt F b a)

/-- The neighbourhood of a branch point. -/
def Ux (β : Fin D.δ × Bool) : Set (F.obj b).val.curve.N :=
  {a | pt F b a ∈ D.O β.1 ∧ (Pc D β (pt F b a) ≠ 0 ∨ a = pb D β)}

/-- The coordinate of a branch. -/
def fx (β : Fin D.δ × Bool) (a : (F.obj b).val.curve.N) : ℂ := Pc D β (pt F b a)

theorem isOpen_Ud (i : Fin D.m) : IsOpen (Ud D i) :=
  ((D.hW i).2.2.1.continuousOn.isOpen_inter_preimage (D.hW i).1
    (isOpen_ball (x := (0 : ℂ)) (ε := D.r))).preimage pt_smooth.continuous

theorem mdiff_fd (i : Fin D.m) : ∀ a ∈ Ud D i,
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fd D i) a := fun a ha =>
  (((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds ha.1)).mdifferentiableAt le_top).comp a
    (pt_smooth.mdifferentiable le_top a)

theorem psi_fd {i : Fin D.m} {a : (F.obj b).val.curve.N} (ha : a ∈ Ud D i) :
    D.ψ i (fd D i a) b = pt F b a := by
  have h := (D.chart_mem i ha.1).2
  rwa [pt_proj] at h

theorem smooth_of_Ud {i : Fin D.m} {a : (F.obj b).val.curve.N} (ha : a ∈ Ud D i) :
    pt F b a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  rw [← psi_fd D ha]
  exact D.smooth_psi i (D.ball_sub ha.2)

theorem fd_injOn (i : Fin D.m) : InjOn (fd D i) (Ud D i) := fun a ha a' ha' h =>
  pt_unique (smooth_of_Ud D ha) (by rw [← psi_fd D ha, ← psi_fd D ha', h])

theorem mem_Ud_of {i : Fin D.m} {a : (F.obj b).val.curve.N} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) D.r) (h : pt F b a = D.ψ i z b) : a ∈ Ud D i ∧ fd D i a = z := by
  have hp := D.psi_mem i (D.ball_sub hz)
  have hf : fd D i a = z := by
    unfold fd
    rw [h]
    exact hp.2.2
  refine ⟨⟨h ▸ hp.1, ?_⟩, hf⟩
  show fd D i a ∈ _
  rwa [hf]

theorem lift_disc (i : Fin D.m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    ∃ a, a ∈ Ud D i ∧ fd D i a = z := by
  obtain ⟨a, ha⟩ := pt_surj (F := F) (b := b) (D.psi_mem i (D.ball_sub hz)).2.1
  exact ⟨a, mem_Ud_of D hz ha⟩

theorem exists_Ud {a : (F.obj b).val.curve.N}
    (ha : pt F b a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ i, a ∈ Ud D i := by
  obtain ⟨i, z, hz, h⟩ := D.exists_disc (pt_proj a) ha
  exact ⟨i, (mem_Ud_of D hz h.symm).1⟩

theorem pb_mem (β : Fin D.δ × Bool) : pb D β ∈ Ux D β :=
  ⟨by rw [pt_pb]; exact D.node_mem β.1, Or.inr rfl⟩

theorem fx_pb (β : Fin D.δ × Bool) : fx D β (pb D β) = 0 := by
  unfold fx
  rw [pt_pb]
  exact Pc_node D β

theorem smooth_of_Ux {β : Fin D.δ × Bool} {a : (F.obj b).val.curve.N} (ha : a ∈ Ux D β)
    (hne : a ≠ pb D β) :
    pt F b a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  by_contra hs
  exact (ha.2.resolve_right hne) ((PQ_smooth D β ha.1).1 hs).1

theorem ne_pb_eventually (β : Fin D.δ × Bool) :
    ∀ᶠ a in 𝓝 (pb D β), a ≠ pb D β → fx D β a ≠ 0 := by
  set z0 : Car F b := (exists_branches D β.1).choose β.2 with hz0
  obtain ⟨⟨α, hα, hder⟩, -⟩ := Pc_branch D β
  rw [← hz0] at hder
  set e := chartAt ℂ z0 with he
  have h1 : ∀ᶠ w in 𝓝 (e z0), w ≠ e z0 → Pc D β (ν0 F b (e.symm w)) ≠ 0 := by
    have h2 := hder.hasDerivAt.eventually_ne hα
    have h3 : Pc D β (ν0 F b (e.symm (e z0))) = 0 := by
      rw [e.left_inv (mem_chart_source _ z0), (exists_branches D β.1).choose_spec.2.1 β.2]
      exact Pc_node D β
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with w hw hne
    have h4 := hw hne
    rwa [h3] at h4
  have hn : F.norm b (pb D β) = z0 := by
    unfold pb
    rw [(F.norm b).apply_symm_apply]
  have hc : ContinuousAt (F.norm b) (pb D β) := (F.norm b).continuous.continuousAt
  have hsrc : ∀ᶠ a in 𝓝 (pb D β), F.norm b a ∈ e.source :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds (by rw [hn]; exact mem_chart_source _ z0))
  have hce : ContinuousAt (fun a => e (F.norm b a)) (pb D β) :=
    ContinuousAt.comp (g := e) (f := F.norm b)
      (by rw [hn]; exact e.continuousAt (mem_chart_source _ z0)) hc
  have h5 : ∀ᶠ a in 𝓝 (pb D β), e (F.norm b a) ≠ e z0 →
      Pc D β (ν0 F b (e.symm (e (F.norm b a)))) ≠ 0 := by
    have ht : Tendsto (fun a => e (F.norm b a)) (𝓝 (pb D β)) (𝓝 (e z0)) := by
      have := hce.tendsto
      rwa [hn] at this
    exact ht.eventually h1
  filter_upwards [hsrc, h5] with a ha h hne
  have hne' : e (F.norm b a) ≠ e z0 := by
    intro hc'
    have h6 := e.injOn ha (mem_chart_source _ z0) hc'
    exact hne ((F.norm b).injective (h6.trans hn.symm))
  have h7 := h hne'
  rwa [e.left_inv ha] at h7

theorem isOpen_Ux (β : Fin D.δ × Bool) : IsOpen (Ux D β) := by
  rw [isOpen_iff_eventually]
  rintro a ⟨ha, h⟩
  have hO : ∀ᶠ q in 𝓝 a, pt F b q ∈ D.O β.1 :=
    pt_smooth.continuous.continuousAt.preimage_mem_nhds ((D.hO β.1).mem_nhds ha)
  rcases h with h | h
  · have hc : ContinuousAt (fun q => Pc D β (pt F b q)) a :=
      ContinuousAt.comp (g := Pc D β) (f := pt F b)
        ((Pc_hol D β).continuousOn.continuousAt ((D.hO β.1).mem_nhds ha))
        pt_smooth.continuous.continuousAt
    filter_upwards [hO, hc.eventually_ne h] with q h1 h2
    exact ⟨h1, Or.inl h2⟩
  · rw [h] at hO ⊢
    filter_upwards [hO, ne_pb_eventually D β] with q h1 h2
    refine ⟨h1, ?_⟩
    by_cases hq : q = pb D β
    · exact Or.inr hq
    · exact Or.inl (h2 hq)

theorem mdiff_fx (β : Fin D.δ × Bool) : ∀ a ∈ Ux D β,
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fx D β) a := fun a ha =>
  (((Pc_hol D β).contMDiffAt ((D.hO β.1).mem_nhds ha.1)).mdifferentiableAt le_top).comp a
    (pt_smooth.mdifferentiable le_top a)

theorem fx_injOn (β : Fin D.δ × Bool) : InjOn (fx D β) (Ux D β) := by
  intro a ha a' ha' h
  unfold fx at h
  by_cases h0 : Pc D β (pt F b a) = 0
  · have h0' : Pc D β (pt F b a') = 0 := h ▸ h0
    rw [ha.2.resolve_left (fun c => c h0), ha'.2.resolve_left (fun c => c h0')]
  · have h0' : Pc D β (pt F b a') ≠ 0 := h ▸ h0
    have hQ := (mul_eq_zero.1 (PQ_mul D β ha.1 (pt_proj a))).resolve_left h0
    have hQ' := (mul_eq_zero.1 (PQ_mul D β ha'.1 (pt_proj a'))).resolve_left h0'
    have hpt := PQ_injective D β _ ha.1 _ ha'.1 (by rw [pt_proj, pt_proj]) h (by rw [hQ, hQ'])
    refine pt_unique ?_ hpt
    by_contra hs
    exact h0 ((PQ_smooth D β ha.1).1 hs).1

theorem fx_mem_ball {β : Fin D.δ × Bool} {a : (F.obj b).val.curve.N} (ha : a ∈ Ux D β) :
    fx D β a ∈ ball (0 : ℂ) D.δr :=
  mem_ball_zero_iff.2 (Pc_norm D β ha.1)

theorem lift_branch (β : Fin D.δ × Bool) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) D.δr) :
    ∃ a, a ∈ Ux D β ∧ fx D β a = ζ := by
  by_cases h0 : ζ = 0
  · exact ⟨pb D β, pb_mem D β, h0 ▸ fx_pb D β⟩
  · obtain ⟨y, hy, hp, hP, -⟩ := Pc_surj D β (mem_ball_zero_iff.1 hζ)
    obtain ⟨a, ha⟩ := pt_surj (F := F) (b := b) hp
    refine ⟨a, ⟨ha ▸ hy, Or.inl ?_⟩, ?_⟩
    · rw [ha, hP]; exact h0
    · unfold fx; rw [ha, hP]

/-- The index set of the cover. -/
abbrev Idx : Type := Fin D.m ⊕ (Fin D.δ × Bool)

/-- The open cover of the normalisation. -/
def Uc : Idx D → Set (F.obj b).val.curve.N := Sum.elim (Ud D) (Ux D)

theorem isOpen_Uc (α : Idx D) : IsOpen (Uc D α) := by
  rcases α with i | β
  exacts [isOpen_Ud D i, isOpen_Ux D β]

theorem cover_Uc (x : (F.obj b).val.curve.N) : ∃ α, x ∈ Uc D α := by
  by_cases hs : pt F b x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
  · obtain ⟨i, hi⟩ := exists_Ud D hs
    exact ⟨Sum.inl i, hi⟩
  · obtain ⟨k, hk⟩ := D.exists_node (pt_proj x) hs
    obtain ⟨s, hxs⟩ := exists_pb_of_node D hk
    refine ⟨Sum.inr (k, s), ?_⟩
    rw [hxs]
    exact pb_mem D (k, s)

theorem eq_of_not_smooth {a : (F.obj b).val.curve.N}
    (hs : pt F b a ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n))
    {α β : Idx D} (hα : a ∈ Uc D α) (hβ : a ∈ Uc D β) : α = β := by
  have key : ∀ γ : Idx D, a ∈ Uc D γ → ∃ e, γ = Sum.inr e ∧ a = pb D e := by
    rintro (i | e) h
    · exact absurd (smooth_of_Ud D h) hs
    · refine ⟨e, rfl, ?_⟩
      by_contra hne
      exact hs (smooth_of_Ux D h hne)
  obtain ⟨d, hd, h1⟩ := key α hα
  obtain ⟨e, he, h2⟩ := key β hβ
  rw [hd, he, pb_injective D (h1.symm.trans h2)]

/-! ## Coordinate changes -/

theorem disc_change {i j : Fin D.m} {a : (F.obj b).val.curve.N} (hi : a ∈ Ud D i)
    (hj : a ∈ Ud D j) : fd D i a ∈ D.Ov i j ∧ D.G i j (fd D i a) = fd D j a ∧
      dco (fd D j) a = deriv (D.G i j) (fd D i a) * dco (fd D i) a := by
  have hO : fd D i a ∈ D.Ov i j :=
    ⟨hi.2, fd D j a, hj.2, by rw [psi_fd D hj, psi_fd D hi]⟩
  have hG : ∀ q, q ∈ Ud D i → D.G i j (fd D i q) = fd D j q := fun q hq => by
    show D.φ j (D.ψ i (fd D i q) b) = fd D j q
    rw [psi_fd D hq]
    rfl
  refine ⟨hO, hG a hi, ?_⟩
  have haa : (chartAt ℂ a).symm (chartAt ℂ a a) = a :=
    (chartAt ℂ a).left_inv (mem_chart_source ℂ a)
  have h1 := hasDerivAt_dco (mdiff_fd D i a hi)
  have h2 : HasDerivAt (D.G i j) (deriv (D.G i j) (fd D i a))
      ((fd D i ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)) := by
    rw [Function.comp_apply, haa]
    exact ((D.G_differentiableOn i j).differentiableAt
      ((D.isOpen_Ov i j).mem_nhds hO)).hasDerivAt
  have h3 := h2.comp (chartAt ℂ a a) h1
  have hev : (fd D j ∘ (chartAt ℂ a).symm) =ᶠ[𝓝 (chartAt ℂ a a)]
      (D.G i j ∘ (fd D i ∘ (chartAt ℂ a).symm)) := by
    have hc : ContinuousAt (chartAt ℂ a).symm (chartAt ℂ a a) :=
      (chartAt ℂ a).continuousAt_symm ((chartAt ℂ a).map_source (mem_chart_source ℂ a))
    have hn : ∀ᶠ w in 𝓝 (chartAt ℂ a a), (chartAt ℂ a).symm w ∈ Ud D i :=
      hc.preimage_mem_nhds ((isOpen_Ud D i).mem_nhds (by rwa [haa]))
    filter_upwards [hn] with w hw
    exact (hG _ hw).symm
  exact (h3.congr_of_eventuallyEq hev).deriv

/-- The part of the disc `i` on a branch. -/
def Ac (i : Fin D.m) (β : Fin D.δ × Bool) : Set ℂ := bif β.2 then D.Ay i β.1 else D.Ax i β.1

/-- The branch coordinate read on the disc `i`. -/
def Pb (i : Fin D.m) (β : Fin D.δ × Bool) (z : ℂ) : ℂ := Pc D β (D.ψ i z b)

theorem mem_Ac_iff (i : Fin D.m) (β : Fin D.δ × Bool) (z : ℂ) :
    z ∈ Ac D i β ↔ z ∈ ball (0 : ℂ) D.r ∧ D.ψ i z b ∈ D.O β.1 ∧ Pc D β (D.ψ i z b) ≠ 0 := by
  rcases β with ⟨k, _ | _⟩ <;> exact Iff.rfl

theorem isOpen_Ac (i : Fin D.m) (β : Fin D.δ × Bool) : IsOpen (Ac D i β) := by
  rcases β with ⟨k, _ | _⟩
  exacts [D.isOpen_Ax i k, D.isOpen_Ay i k]

theorem lift_Ac {i : Fin D.m} {β : Fin D.δ × Bool} {z : ℂ} (hz : z ∈ Ac D i β) :
    ∃ a, a ∈ Ud D i ∧ a ∈ Ux D β ∧ fd D i a = z := by
  obtain ⟨h1, h2, h3⟩ := (mem_Ac_iff D i β z).1 hz
  obtain ⟨a, ha⟩ := pt_surj (F := F) (b := b) (D.psi_mem i (D.ball_sub h1)).2.1
  obtain ⟨hu, hf⟩ := mem_Ud_of D h1 ha
  exact ⟨a, hu, ⟨ha ▸ h2, Or.inl (ha ▸ h3)⟩, hf⟩

theorem branch_change {i : Fin D.m} {β : Fin D.δ × Bool} {a : (F.obj b).val.curve.N}
    (hi : a ∈ Ud D i) (hx : a ∈ Ux D β) : fd D i a ∈ Ac D i β ∧ Pb D i β (fd D i a) = fx D β a ∧
      dco (fx D β) a = deriv (Pb D i β) (fd D i a) * dco (fd D i) a := by
  have hne : a ≠ pb D β := fun h => not_smooth_pb D β (h ▸ smooth_of_Ud D hi)
  have hA : fd D i a ∈ Ac D i β := by
    rw [mem_Ac_iff, psi_fd D hi]
    exact ⟨hi.2, hx.1, hx.2.resolve_right hne⟩
  have hP : ∀ q, q ∈ Ud D i → Pb D i β (fd D i q) = fx D β q := fun q hq => by
    show Pc D β (D.ψ i (fd D i q) b) = Pc D β (pt F b q)
    rw [psi_fd D hq]
  refine ⟨hA, hP a hi, ?_⟩
  have haa : (chartAt ℂ a).symm (chartAt ℂ a a) = a :=
    (chartAt ℂ a).left_inv (mem_chart_source ℂ a)
  have hdiff : DifferentiableOn ℂ (Pb D i β) (D.Dom i β.1) := by
    rcases β with ⟨k, _ | _⟩
    exacts [D.Xb_differentiableOn i k, D.Yb_differentiableOn i k]
  have hdom : fd D i a ∈ D.Dom i β.1 :=
    ⟨hi.2, ((mem_Ac_iff D i β _).1 hA).2.1⟩
  have h1 := hasDerivAt_dco (mdiff_fd D i a hi)
  have h2 : HasDerivAt (Pb D i β) (deriv (Pb D i β) (fd D i a))
      ((fd D i ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)) := by
    rw [Function.comp_apply, haa]
    exact (hdiff.differentiableAt ((D.isOpen_Dom i β.1).mem_nhds hdom)).hasDerivAt
  have h3 := h2.comp (chartAt ℂ a a) h1
  have hev : (fx D β ∘ (chartAt ℂ a).symm) =ᶠ[𝓝 (chartAt ℂ a a)]
      (Pb D i β ∘ (fd D i ∘ (chartAt ℂ a).symm)) := by
    have hc : ContinuousAt (chartAt ℂ a).symm (chartAt ℂ a a) :=
      (chartAt ℂ a).continuousAt_symm ((chartAt ℂ a).map_source (mem_chart_source ℂ a))
    have hn : ∀ᶠ w in 𝓝 (chartAt ℂ a a), (chartAt ℂ a).symm w ∈ Ud D i :=
      hc.preimage_mem_nhds ((isOpen_Ud D i).mem_nhds (by rwa [haa]))
    filter_upwards [hn] with w hw
    exact (hP _ hw).symm
  exact (h3.congr_of_eventuallyEq hev).deriv

/-! ## The classes -/

/-- The branch components of a datum. -/
def θb (z : Dat D) (i : Fin D.m) (β : Fin D.δ × Bool) : ℂ → ℂ :=
  bif β.2 then z.θy i β.1 else z.θx i β.1

/-- The datum read off from a cocycle of vector fields on the normalisation. -/
def Kd (θ : Idx D → Idx D → (F.obj b).val.curve.N → ℂ) : Dat D where
  θ i j := comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inl j))
  θx i k := comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inr (k, false)))
  θy i k := comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inr (k, true)))
  s _ := 0

theorem θb_Kd (θ : Idx D → Idx D → (F.obj b).val.curve.N → ℂ) (i : Fin D.m)
    (β : Fin D.δ × Bool) :
    θb D (Kd D θ) i β = comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inr β)) := by
  rcases β with ⟨k, _ | _⟩ <;> rfl

theorem datOk_Kd (θ : Idx D → Idx D → (F.obj b).val.curve.N → ℂ)
    (hh : ∀ α β, ∀ p ∈ Uc D α ∩ Uc D β, Hol (θ α β) p)
    (ha : ∀ α β γ, ∀ x ∈ Uc D α ∩ Uc D β ∩ Uc D γ, θ α γ x = θ α β x + θ β γ x) :
    D.DatOk (Kd D θ) := by
  have lift_Ov : ∀ i j, ∀ z ∈ D.Ov i j, ∃ a, a ∈ Ud D i ∧ a ∈ Ud D j ∧ fd D i a = z := by
    rintro i j z ⟨hz, w, hw, he⟩
    obtain ⟨a, hai, hf⟩ := lift_disc D i hz
    have hpt : pt F b a = D.ψ j w b := by rw [← psi_fd D hai, hf, he]
    exact ⟨a, hai, (mem_Ud_of D hw hpt).1, hf⟩
  have compat : ∀ i j, ∀ β : Fin D.δ × Bool, ∀ z ∈ D.Ov i j, z ∈ Ac D i β →
      (Kd D θ).θ i j z = θb D (Kd D θ) i β z -
        θb D (Kd D θ) j β (D.G i j z) / deriv (D.G i j) z := by
    intro i j β z hz hA
    obtain ⟨a, hai, haj, hf⟩ := lift_Ov i j z hz
    obtain ⟨a', hai', hax, hf'⟩ := lift_Ac D hA
    have haa : a' = a := fd_injOn D i hai' hai (hf'.trans hf.symm)
    rw [haa] at hax
    obtain ⟨-, hG, hd⟩ := disc_change D hai haj
    have hne := D.G_deriv_ne hz
    rw [θb_Kd, θb_Kd]
    show comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inl j)) z = _
    rw [← hf] at hne ⊢
    rw [hG, comp_eq (fd_injOn D i) hai, comp_eq (fd_injOn D i) hai,
      comp_eq (fd_injOn D j) haj, hd,
      ha (Sum.inl i) (Sum.inl j) (Sum.inr β) a ⟨⟨hai, haj⟩, hax⟩]
    field_simp
    ring
  have diffA : ∀ i, ∀ β : Fin D.δ × Bool, DifferentiableOn ℂ (θb D (Kd D θ) i β) (Ac D i β) := by
    intro i β z hz
    obtain ⟨a, hai, hax, hf⟩ := lift_Ac D hz
    rw [θb_Kd, ← hf]
    exact (differentiableAt_component (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i)
      ((isOpen_Ud D i).inter (isOpen_Ux D β)) inter_subset_left ⟨hai, hax⟩
      (hh (Sum.inl i) (Sum.inr β) a ⟨hai, hax⟩)).differentiableWithinAt
  refine ⟨fun i j z hz => ?_, fun i j k z hij hik => ?_, fun i k => ⟨?_, ?_⟩,
    fun i j k z hij hx => ?_, fun i j k z hij hy => ?_⟩
  · obtain ⟨a, hai, haj, hf⟩ := lift_Ov i j z hz
    rw [← hf]
    exact (differentiableAt_component (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i)
      ((isOpen_Ud D i).inter (isOpen_Ud D j)) inter_subset_left ⟨hai, haj⟩
      (hh (Sum.inl i) (Sum.inl j) a ⟨hai, haj⟩)).differentiableWithinAt
  · obtain ⟨a, hai, haj, hf⟩ := lift_Ov i j z hij
    obtain ⟨a', hai', hak, hf'⟩ := lift_Ov i k z hik
    have haa : a' = a := fd_injOn D i hai' hai (hf'.trans hf.symm)
    rw [haa] at hak
    obtain ⟨-, hG, hd⟩ := disc_change D hai haj
    have hne := D.G_deriv_ne hij
    show comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inl k)) z =
      comp (Ud D i) (fd D i) (θ (Sum.inl i) (Sum.inl j)) z +
        comp (Ud D j) (fd D j) (θ (Sum.inl j) (Sum.inl k)) (D.G i j z) / deriv (D.G i j) z
    rw [← hf] at hne ⊢
    rw [hG, comp_eq (fd_injOn D i) hai, comp_eq (fd_injOn D i) hai,
      comp_eq (fd_injOn D j) haj, hd,
      ha (Sum.inl i) (Sum.inl j) (Sum.inl k) a ⟨⟨hai, haj⟩, hak⟩]
    field_simp
    ring
  · exact diffA i (k, false)
  · exact diffA i (k, true)
  · exact compat i j (k, false) z hij hx
  · exact compat i j (k, true) z hij hy

/-! ## The cocycle of a datum -/

/-- The chosen preimage of the mark `l`. -/
def mk (F : CurveFamilyData g n) (b : F.B) (l : Fin n) : (F.obj b).val.curve.N :=
  ((F.obj b).val.curve.ν_surjective ((F.obj b).val.mark l)).choose

theorem ν_mk (l : Fin n) : (F.obj b).val.curve.ν (mk F b l) = (F.obj b).val.mark l :=
  ((F.obj b).val.curve.ν_surjective ((F.obj b).val.mark l)).choose_spec

theorem pt_mk (l : Fin n) : pt F b (mk F b l) = F.F.mark l b := by
  rw [pt_eq, ν_mk]
  exact F.mark b l

/-- The branch points and the preimages of the marks on a branch. -/
def nodesOf (β : Fin D.δ × Bool) : Finset (F.obj b).val.curve.N := by
  classical
  exact insert (pb D β) ((Finset.univ.image (mk F b)).filter (fun a => a ∈ Ux D β))

theorem nodesOf_sub (β : Fin D.δ × Bool) : (nodesOf D β : Set (F.obj b).val.curve.N) ⊆ Ux D β := by
  classical
  intro a ha
  unfold nodesOf at ha
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at ha
  rcases ha with h | h
  · rw [h]; exact pb_mem D β
  · exact h.2

/-- The values which the correcting polynomial takes. -/
def val (z : Dat D) (β : Fin D.δ × Bool) (a : (F.obj b).val.curve.N) : ℂ := by
  classical
  exact if h : ∃ i, a ∈ Ud D i then
    θb D z h.choose β (fd D h.choose a) / dco (fd D h.choose) a * dco (fx D β) a else 0

/-- The polynomial in the branch coordinate correcting the values at the marks. -/
def poly (z : Dat D) (β : Fin D.δ × Bool) : Polynomial ℂ := by
  classical
  exact Lagrange.interpolate (nodesOf D β) (fx D β) (val D z β)

theorem poly_eval (z : Dat D) (β : Fin D.δ × Bool) {a : (F.obj b).val.curve.N}
    (ha : a ∈ nodesOf D β) : (poly D z β).eval (fx D β a) = val D z β a := by
  classical
  unfold poly
  exact Lagrange.eval_interpolate_at_node _ ((fx_injOn D β).mono (nodesOf_sub D β)) ha

theorem poly_zero (z : Dat D) (β : Fin D.δ × Bool) : (poly D z β).eval 0 = 0 := by
  classical
  have h : pb D β ∈ nodesOf D β := by
    unfold nodesOf
    exact Finset.mem_insert_self _ _
  have h1 := poly_eval D z β h
  rw [fx_pb] at h1
  rw [h1]
  unfold val
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact not_smooth_pb D β (smooth_of_Ud D hi)

/-- The correcting vector field on a branch. -/
def corr (z : Dat D) (β : Fin D.δ × Bool) (a : (F.obj b).val.curve.N) : ℂ :=
  (poly D z β).eval (fx D β a) / dco (fx D β) a

/-- The vector field between the disc `i` and the member `α` of the cover. -/
def τc (z : Dat D) (α : Idx D) (i : Fin D.m) (a : (F.obj b).val.curve.N) : ℂ :=
  Sum.elim (fun j => z.θ i j (fd D i a) / dco (fd D i) a)
    (fun β => θb D z i β (fd D i a) / dco (fd D i) a - corr D z β a) α

/-- The cocycle of a datum. -/
def Θ (z : Dat D) (α β : Idx D) (a : (F.obj b).val.curve.N) : ℂ := by
  classical
  exact if h : ∃ i, a ∈ Ud D i then τc D z β h.choose a - τc D z α h.choose a else 0

theorem θ_compat {z : Dat D} (hz : D.DatOk z) (i j : Fin D.m) (β : Fin D.δ × Bool) {ζ : ℂ}
    (h : ζ ∈ D.Ov i j) (hA : ζ ∈ Ac D i β) :
    z.θ i j ζ = θb D z i β ζ - θb D z j β (D.G i j ζ) / deriv (D.G i j) ζ := by
  rcases β with ⟨k, _ | _⟩
  exacts [hz.2.2.2.1 i j k ζ h hA, hz.2.2.2.2 i j k ζ h hA]

theorem θb_diff {z : Dat D} (hz : D.DatOk z) (i : Fin D.m) (β : Fin D.δ × Bool) :
    DifferentiableOn ℂ (θb D z i β) (Ac D i β) := by
  rcases β with ⟨k, _ | _⟩
  exacts [(hz.2.2.1 i k).1, (hz.2.2.1 i k).2]

theorem τ_sub {z : Dat D} (hz : D.DatOk z) (α : Idx D) {i j : Fin D.m}
    {a : (F.obj b).val.curve.N} (hi : a ∈ Ud D i) (hj : a ∈ Ud D j) (hα : a ∈ Uc D α) :
    τc D z α i a - τc D z α j a = z.θ i j (fd D i a) / dco (fd D i) a := by
  obtain ⟨hO, hG, hd⟩ := disc_change D hi hj
  have hne := D.G_deriv_ne hO
  have hc := dco_ne (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i) hi
  rcases α with l | β
  · have hil := (disc_change D hi (show a ∈ Ud D l from hα)).1
    have h := hz.2.1 i j l _ hO hil
    rw [hG] at h
    show z.θ i l (fd D i a) / dco (fd D i) a - z.θ j l (fd D j a) / dco (fd D j) a = _
    rw [h, hd]
    field_simp
    ring
  · have hA := (branch_change D hi (show a ∈ Ux D β from hα)).1
    have h := θ_compat D hz i j β hO hA
    rw [hG] at h
    show θb D z i β (fd D i a) / dco (fd D i) a - corr D z β a -
      (θb D z j β (fd D j a) / dco (fd D j) a - corr D z β a) = _
    rw [h, hd]
    field_simp
    ring

theorem Θ_eq {z : Dat D} (hz : D.DatOk z) {α β : Idx D} {i : Fin D.m}
    {a : (F.obj b).val.curve.N} (hi : a ∈ Ud D i) (hα : a ∈ Uc D α) (hβ : a ∈ Uc D β) :
    Θ D z α β a = τc D z β i a - τc D z α i a := by
  classical
  have h : ∃ i, a ∈ Ud D i := ⟨i, hi⟩
  unfold Θ
  rw [dif_pos h]
  have kα := τ_sub D hz α h.choose_spec hi hα
  have kβ := τ_sub D hz β h.choose_spec hi hβ
  linear_combination kβ - kα

theorem θ_self {z : Dat D} (hz : D.DatOk z) {i : Fin D.m} {a : (F.obj b).val.curve.N}
    (hi : a ∈ Ud D i) : z.θ i i (fd D i a) = 0 := by
  obtain ⟨hO, hG, hd⟩ := disc_change D hi hi
  have hc := dco_ne (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i) hi
  have h1 : deriv (D.G i i) (fd D i a) = 1 :=
    mul_right_cancel₀ hc (by rw [one_mul]; exact hd.symm)
  have h := hz.2.1 i i i _ hO hO
  rw [hG, h1, div_one] at h
  linear_combination (-1 : ℂ) * h

theorem hol_τ {z : Dat D} (hz : D.DatOk z) (α : Idx D) {i : Fin D.m}
    {p : (F.obj b).val.curve.N} (hi : p ∈ Ud D i) (hα : p ∈ Uc D α) : Hol (τc D z α i) p := by
  rcases α with l | β
  · have hO := (disc_change D hi (show p ∈ Ud D l from hα)).1
    exact hol_of_coordinate (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i) hi
      ((hz.1 i l).analyticAt ((D.isOpen_Ov i l).mem_nhds hO))
  · have hA := (branch_change D hi (show p ∈ Ux D β from hα)).1
    have h1 := hol_of_coordinate (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i) hi
      ((θb_diff D hz i β).analyticAt ((isOpen_Ac D i β).mem_nhds hA))
    have h2 := hol_of_coordinate (isOpen_Ux D β) (mdiff_fx D β) (fx_injOn D β)
      (show p ∈ Ux D β from hα) (q := fun ζ => (poly D z β).eval ζ)
      ((poly D z β).differentiable.analyticAt _)
    exact h1.sub h2

theorem Θ_mark {z : Dat D} (hz : D.DatOk z) {α β : Idx D} (l : Fin n)
    (hα : mk F b l ∈ Uc D α) (hβ : mk F b l ∈ Uc D β) : Θ D z α β (mk F b l) = 0 := by
  classical
  obtain ⟨i0, h1, h2⟩ := D.hmark l
  have hpt : pt F b (mk F b l) = D.ψ i0 0 b := by rw [pt_mk, h1 b D.hbV]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.r := mem_ball_self (by linarith [D.r_lo])
  obtain ⟨hi0, -⟩ := mem_Ud_of D h0 hpt
  have huniq : ∀ j, mk F b l ∈ Ud D j → j = i0 := by
    intro j hj
    by_contra hne
    exact h2 j hne b D.hbV (pt_mk (F := F) (b := b) l ▸ hj.1)
  have key : ∀ γ : Idx D, mk F b l ∈ Uc D γ → τc D z γ i0 (mk F b l) = 0 := by
    rintro (j | e) h
    · have hj := huniq j h
      show z.θ i0 j (fd D i0 (mk F b l)) / _ = 0
      rw [hj, θ_self D hz hi0, zero_div]
    · have hmem : mk F b l ∈ nodesOf D e := by
        unfold nodesOf
        exact Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ l), h⟩)
      have hex : ∃ i, mk F b l ∈ Ud D i := ⟨i0, hi0⟩
      have hc := huniq _ hex.choose_spec
      have hx := dco_ne (isOpen_Ux D e) (mdiff_fx D e) (fx_injOn D e) h
      show θb D z i0 e (fd D i0 (mk F b l)) / dco (fd D i0) (mk F b l) -
        corr D z e (mk F b l) = 0
      unfold corr
      rw [poly_eval D z e hmem]
      unfold val
      rw [dif_pos hex, hc, mul_div_cancel_right₀ _ hx, sub_self]
  rw [Θ_eq D hz hi0 hα hβ, key α hα, key β hβ, sub_zero]

theorem hol_Θ {z : Dat D} (hz : D.DatOk z) (α β : Idx D) :
    ∀ p ∈ Uc D α ∩ Uc D β, Hol (Θ D z α β) p := by
  rintro p ⟨hα, hβ⟩
  by_cases h : α = β
  · have h0 : Θ D z α β = fun _ => 0 := by
      funext a
      rw [h]
      unfold Θ
      split_ifs
      · exact sub_self _
      · rfl
    rw [h0]
    exact hol_zero p
  · have hs : pt F b p ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
      by_contra hs
      exact h (eq_of_not_smooth D hs hα hβ)
    obtain ⟨i, hi⟩ := exists_Ud D hs
    refine ((hol_τ D hz β hi hβ).sub (hol_τ D hz α hi hα)).congr ?_
    have ho := ((isOpen_Ud D i).inter (isOpen_Uc D α)).inter (isOpen_Uc D β)
    filter_upwards [ho.mem_nhds ⟨⟨hi, hα⟩, hβ⟩] with q hq
    exact Θ_eq D hz hq.1.1 hq.1.2 hq.2

theorem Θ_add (z : Dat D) (α β γ : Idx D) (x : (F.obj b).val.curve.N) :
    Θ D z α γ x = Θ D z α β x + Θ D z β γ x := by
  unfold Θ
  split_ifs <;> ring

end Decomposition

open Decomposition

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- A compatible datum is, modulo coboundaries, a combination of `3g - 3 + n - δ` fixed data. -/
theorem decompose (D : NodalCover F b) (hst : stableRange g n)
    (hdec : ∀ (g' n' : ℕ), stableRange g' n' → ∀ (A : StableMarked g' n'),
      A.val.curve.numNodes ≤ 3 * g' + n' - 3 →
      ∀ (s : Fin (n' + 2 * A.val.curve.numNodes) → A.val.curve.N), Function.Injective s →
        Set.range s = (A.val.curve.ν ⁻¹' Set.range A.val.mark) ∪ A.val.curve.branchPoints →
        ∀ (ι : Type) [Finite ι] (U : ι → Set A.val.curve.N), (∀ i, IsOpen (U i)) →
          (∀ x, ∃ i, x ∈ U i) →
          let Cocycle : (ι → ι → A.val.curve.N → ℂ) → Prop := fun θ =>
            (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                  θ i j ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
              (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
            (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
          ∃ κ : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ι → ι → A.val.curve.N → ℂ,
            (∀ a, Cocycle (κ a)) ∧
            ∀ θ, Cocycle θ →
              ∃ (t : Fin (3 * g' + n' - 3 - A.val.curve.numNodes) → ℂ)
                (w : ι → A.val.curve.N → ℂ),
                (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
                  ∀ᶠ z in 𝓝 (chartAt ℂ p p),
                    w i ((chartAt ℂ p).symm z) = h z * chartFactor A.val.curve.N p z) ∧
                  (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
                ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) :
    ∃ K : Fin (3 * g + n - 3 - D.δ) → Dat D, (∀ a, D.DatOk (K a)) ∧
      ∀ z : Dat D, D.DatOk z →
        ∃ (t : Fin (3 * g + n - 3 - D.δ) → ℂ) (x : Sol D),
          x.v = 0 ∧ D.Adm x ∧
          (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ax i j,
            z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ay i j,
            z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z') := by
  classical
  have hnodes : (F.obj b).val.curve.nodes = Set.range D.q := by
    ext x
    exact ⟨fun h => D.hq_all x h, fun ⟨j, hj⟩ => hj ▸ D.hq_nodes j⟩
  have hnum : (F.obj b).val.curve.numNodes = D.δ := by
    unfold NodalCurve.numNodes
    rw [hnodes, ← Set.image_univ, Set.ncard_image_of_injective _ D.hq_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  set S : Set (F.obj b).val.curve.N :=
    ((F.obj b).val.curve.ν ⁻¹' Set.range (F.obj b).val.mark) ∪ (F.obj b).val.curve.branchPoints
    with hS
  have hSfin : S.Finite ∧ S.ncard = n + 2 * (F.obj b).val.curve.numNodes := by
    obtain ⟨h1, h2⟩ := finite_ncard_markPreimage (F.obj b).val
    obtain ⟨h3, h4⟩ := finite_ncard_branchPoints (F.obj b).val.curve
    refine ⟨h1.union h3, ?_⟩
    have hdis : Disjoint ((F.obj b).val.curve.ν ⁻¹' Set.range (F.obj b).val.mark)
        (F.obj b).val.curve.branchPoints := by
      rw [Set.disjoint_left]
      rintro a ⟨i, hi⟩ hb
      rw [branchPoints_eq_preimage, mem_preimage, ← hi] at hb
      exact (F.obj b).val.mark_not_mem_nodes i hb
    rw [hS, Set.ncard_union_eq hdis h1 h3, h2, h4]
    rfl
  have : Fintype S := hSfin.1.fintype
  have hcard : Fintype.card S = n + 2 * (F.obj b).val.curve.numNodes := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hSfin.2]
  let e := Fintype.equivFinOfCardEq hcard
  set s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N :=
    fun i => (e.symm i).1 with hs
  have hs_inj : Function.Injective s := fun x y h => e.symm.injective (Subtype.ext h)
  have hs_range : Set.range s = S := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro ha
      exact ⟨e ⟨a, ha⟩, by simp [hs]⟩
  have hs_mem : ∀ a ∈ S, ∃ k, s k = a := fun a ha => by
    rw [← hs_range] at ha
    exact ha
  have hmkS : ∀ l, mk F b l ∈ S := fun l => Or.inl ⟨l, (ν_mk l).symm⟩
  have hpbS : ∀ β, pb D β ∈ S := by
    intro β
    refine Or.inr ?_
    rw [branchPoints_eq_preimage, mem_preimage]
    have h : (F.obj b).val.curve.ν (pb D β) = D.q β.1 := by
      apply (F.realise b).injective
      apply Subtype.ext
      rw [← pt_eq, pt_pb]
      rfl
    rw [h]
    exact D.hq_nodes β.1
  obtain ⟨κ, hκ, hsol⟩ := hdec g n hst (F.obj b) (hnum ▸ D.hδle) s hs_inj hs_range (Idx D)
    (Uc D) (isOpen_Uc D) (cover_Uc D)
  have hcast : 3 * g + n - 3 - D.δ = 3 * g + n - 3 - (F.obj b).val.curve.numNodes := by rw [hnum]
  refine ⟨fun c => Kd D (κ (Fin.cast hcast c)), fun c => ?_, fun z hz => ?_⟩
  · exact datOk_Kd D _ (fun α β => ((hκ _).1 α β).1) (hκ _).2
  have hvan : ∀ α β k, s k ∈ Uc D α ∩ Uc D β → Θ D z α β (s k) = 0 := by
    intro α β k hk
    by_cases hsm : pt F b (s k) ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
    · have hmem : s k ∈ S := hs_range ▸ Set.mem_range_self k
      rcases hmem with ⟨l, hl⟩ | hbr
      · have h1 : s k = mk F b l := by
          obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 ((F.obj b).val.mark_fibre_ncard l)
          have h2 : s k ∈ (F.obj b).val.curve.ν ⁻¹' {(F.obj b).val.mark l} := by
            rw [mem_preimage, mem_singleton_iff, hl]
          have h3 : mk F b l ∈ (F.obj b).val.curve.ν ⁻¹' {(F.obj b).val.mark l} := by
            rw [mem_preimage, mem_singleton_iff, ν_mk]
          rw [hc, mem_singleton_iff] at h2 h3
          rw [h2, h3]
        rw [h1] at hk ⊢
        exact Θ_mark D hz l hk.1 hk.2
      · rw [branchPoints_eq_preimage, mem_preimage] at hbr
        obtain ⟨j, hj⟩ := D.hq_all _ hbr
        have h1 : pt F b (s k) = D.node j := by
          rw [pt_eq, ← hj]
          rfl
        exact absurd (h1 ▸ hsm) (D.node_not_smooth j)
    · unfold Θ
      rw [dif_neg]
      rintro ⟨i, hi⟩
      exact hsm (smooth_of_Ud D hi)
  obtain ⟨t, w, hw, heq⟩ := hsol (Θ D z)
    ⟨fun α β => ⟨hol_Θ D hz α β, hvan α β⟩, fun α β γ x _ => Θ_add D z α β γ x⟩
  have hwvan : ∀ α (a : (F.obj b).val.curve.N), a ∈ S → a ∈ Uc D α → w α a = 0 := by
    intro α a haS ha
    obtain ⟨k, hk⟩ := hs_mem a haS
    rw [← hk] at ha ⊢
    exact (hw α).2 k ha
  set x : Sol D :=
    { v := 0
      w := fun i => comp (Ud D i) (fd D i) (w (Sum.inl i))
      u := fun k ζ => comp (Ux D (k, false)) (fx D (k, false)) (w (Sum.inr (k, false))) ζ +
        (poly D z (k, false)).eval ζ
      uy := fun k ζ => comp (Ux D (k, true)) (fx D (k, true)) (w (Sum.inr (k, true))) ζ +
        (poly D z (k, true)).eval ζ } with hx
  have hsum : ∀ (α β : Idx D) (i : Fin D.m) (a : (F.obj b).val.curve.N), a ∈ Ud D i →
      (∑ c : Fin (3 * g + n - 3 - D.δ), t (Fin.cast hcast c) *
        comp (Ud D i) (fd D i) (κ (Fin.cast hcast c) α β) (fd D i a))
      = (∑ c, t c * κ c α β a) * dco (fd D i) a := by
    intro α β i a ha
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (finCongr hcast) _ _ fun c => ?_
    rw [comp_eq (fd_injOn D i) ha, mul_assoc]
    rfl
  have hu : ∀ β : Fin D.δ × Bool,
      DifferentiableOn ℂ (fun ζ => comp (Ux D β) (fx D β) (w (Sum.inr β)) ζ +
          (poly D z β).eval ζ) (ball (0 : ℂ) D.δr) ∧
        comp (Ux D β) (fx D β) (w (Sum.inr β)) 0 + (poly D z β).eval 0 = 0 := by
    intro β
    refine ⟨fun ζ hζ => ?_, ?_⟩
    · obtain ⟨a, ha, hf⟩ := lift_branch D β hζ
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.add ?_ (poly D z β).differentiableAt
      rw [← hf]
      exact differentiableAt_component (isOpen_Ux D β) (mdiff_fx D β) (fx_injOn D β)
        (isOpen_Ux D β) subset_rfl ha ((hw (Sum.inr β)).1 a ha)
    · have h := comp_eq (θ := w (Sum.inr β)) (fx_injOn D β) (pb_mem D β)
      rw [fx_pb] at h
      rw [h, hwvan (Sum.inr β) _ (hpbS β) (pb_mem D β), zero_mul, zero_add, poly_zero]
  have hbr : ∀ (i : Fin D.m) (β : Fin D.δ × Bool), ∀ z' ∈ Ac D i β,
      θb D z i β z' = (∑ c : Fin (3 * g + n - 3 - D.δ), t (Fin.cast hcast c) *
          θb D (Kd D (κ (Fin.cast hcast c))) i β z') +
        ((comp (Ux D β) (fx D β) (w (Sum.inr β)) (Pb D i β z') +
            (poly D z β).eval (Pb D i β z')) / deriv (Pb D i β) z' -
          comp (Ud D i) (fd D i) (w (Sum.inl i)) z') := by
    intro i β z' hz'
    obtain ⟨a, hai, hax, hf⟩ := lift_Ac D hz'
    obtain ⟨-, hP, hd⟩ := branch_change D hai hax
    have hci := dco_ne (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i) hai
    have hcx := dco_ne (isOpen_Ux D β) (mdiff_fx D β) (fx_injOn D β) hax
    have hPne : deriv (Pb D i β) (fd D i a) ≠ 0 := by
      intro h0
      rw [hd, h0, zero_mul] at hcx
      exact hcx rfl
    have h := heq (Sum.inl i) (Sum.inr β) a ⟨hai, hax⟩
    rw [Θ_eq D hz hai (α := Sum.inl i) (β := Sum.inr β) hai hax] at h
    have h' : θb D z i β (fd D i a) / dco (fd D i) a - corr D z β a =
        (∑ c, t c * κ c (Sum.inl i) (Sum.inr β) a) + (w (Sum.inr β) a - w (Sum.inl i) a) := by
      rw [← h]
      show _ = θb D z i β (fd D i a) / dco (fd D i) a - corr D z β a -
        z.θ i i (fd D i a) / dco (fd D i) a
      rw [θ_self D hz hai, zero_div, sub_zero]
    simp only [θb_Kd]
    rw [← hf, hP, hsum _ _ i a hai, comp_eq (fx_injOn D β) hax, comp_eq (fd_injOn D i) hai]
    have h'' : θb D z i β (fd D i a) = ((∑ c, t c * κ c (Sum.inl i) (Sum.inr β) a) +
        (w (Sum.inr β) a - w (Sum.inl i) a) + corr D z β a) * dco (fd D i) a := by
      rw [← h', sub_add_cancel, div_mul_cancel₀ _ hci]
    rw [h'']
    unfold corr
    rw [hd]
    field_simp
    ring
  refine ⟨fun c => t (Fin.cast hcast c), x, rfl, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i ζ hζ
    obtain ⟨a, ha, hf⟩ := lift_disc D i hζ
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [← hf]
    exact differentiableAt_component (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i)
      (isOpen_Ud D i) subset_rfl ha ((hw (Sum.inl i)).1 a ha)
  · rintro i ⟨l, hl⟩
    have hpt : pt F b (mk F b l) = D.ψ i 0 b := by rw [pt_mk, hl b D.hbV]
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.r := mem_ball_self (by linarith [D.r_lo])
    obtain ⟨hi, hf⟩ := mem_Ud_of D h0 hpt
    show comp (Ud D i) (fd D i) (w (Sum.inl i)) 0 = 0
    have h := comp_eq (θ := w (Sum.inl i)) (fd_injOn D i) hi
    rw [hf] at h
    rw [h, hwvan (Sum.inl i) _ (hmkS l) hi, zero_mul]
  · exact fun k => hu (k, false)
  · exact fun k => hu (k, true)
  · intro i j z' hz'
    obtain ⟨h1, w0, hw0, he⟩ := id hz'
    obtain ⟨a, hai, hf⟩ := lift_disc D i h1
    have haj : a ∈ Ud D j := (mem_Ud_of D hw0 (by rw [← psi_fd D hai, hf, he])).1
    obtain ⟨-, hG, hd⟩ := disc_change D hai haj
    have hne := D.G_deriv_ne hz'
    have hci := dco_ne (isOpen_Ud D i) (mdiff_fd D i) (fd_injOn D i) hai
    have h := heq (Sum.inl i) (Sum.inl j) a ⟨hai, haj⟩
    rw [Θ_eq D hz hai (α := Sum.inl i) (β := Sum.inl j) hai haj] at h
    have h' : z.θ i j (fd D i a) / dco (fd D i) a =
        (∑ c, t c * κ c (Sum.inl i) (Sum.inl j) a) + (w (Sum.inl j) a - w (Sum.inl i) a) := by
      rw [← h]
      show _ = z.θ i j (fd D i a) / dco (fd D i) a - z.θ i i (fd D i a) / dco (fd D i) a
      rw [θ_self D hz hai, zero_div, sub_zero]
    show z.θ i j z' = (∑ c : Fin (3 * g + n - 3 - D.δ), t (Fin.cast hcast c) *
        comp (Ud D i) (fd D i) (κ (Fin.cast hcast c) (Sum.inl i) (Sum.inl j)) z') +
      (comp (Ud D j) (fd D j) (w (Sum.inl j)) (D.G i j z') / deriv (D.G i j) z' -
        comp (Ud D i) (fd D i) (w (Sum.inl i)) z')
    rw [← hf] at hne ⊢
    rw [hG, hsum _ _ i a hai, comp_eq (fd_injOn D j) haj, comp_eq (fd_injOn D i) hai, hd]
    have h'' : z.θ i j (fd D i a) = ((∑ c, t c * κ c (Sum.inl i) (Sum.inl j) a) +
        (w (Sum.inl j) a - w (Sum.inl i) a)) * dco (fd D i) a := by
      rw [← h', div_mul_cancel₀ _ hci]
    rw [h'']
    field_simp
    ring
  · exact fun i j z' hz' => hbr i (j, false) z' hz'
  · exact fun i j z' hz' => hbr i (j, true) z' hz'

end NodalLinear

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear

end
