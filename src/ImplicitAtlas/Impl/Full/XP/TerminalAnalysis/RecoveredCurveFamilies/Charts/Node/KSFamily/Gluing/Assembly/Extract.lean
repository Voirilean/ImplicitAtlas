import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Family

/-!
# Extraction of the meromorphic lift at the central fibre of the plumbed family

A holomorphic lift `ξ` of a base tangent vector `v` along the central fibre has vanishing node
components, because `X * Y` is the node parameter and both branch coordinates vanish at the node.
On the outer region, on the node discs and on the Schiffer discs we differentiate a local
holomorphic projection of the total space onto the normalization along `ξ`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

section Calculus

lemma mfderiv_eq_fderiv_chart' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] {f : T → ℂ} {q : T}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q) (u : E) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q u : ℂ) =
      fderiv ℂ (fun w => f ((chartAt E q).symm w)) (chartAt E q q) u := by
  rw [hf.mfderiv]
  simp [writtenInExtChartAt, extChartAt, Function.comp_def]
  rfl

lemma differentiableAt_comp_chart' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ω T]
    {f : T → ℂ} {q : T} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q) :
    DifferentiableAt ℂ (fun w => f ((chartAt E q).symm w)) (chartAt E q q) := by
  have hk : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E q).symm (chartAt E q q) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas E q) (mem_chart_target E q)
  have hq : (chartAt E q).symm (chartAt E q q) = q := (chartAt E q).left_inv (mem_chart_source E q)
  have hf' : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f ((chartAt E q).symm (chartAt E q q)) := by
    rw [hq]; exact hf
  exact mdifferentiableAt_iff_differentiableAt.mp (hf'.comp (chartAt E q q) hk)

end Calculus

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

lemma analyticAt_transition' (a a' : M) {y : M} (ha : y ∈ (chartAt ℂ a).source)
    (ha' : y ∈ (chartAt ℂ a').source) :
    AnalyticAt ℂ (fun w => chartAt ℂ a' ((chartAt ℂ a).symm w)) (chartAt ℂ a y) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a y) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a')
      ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
    rw [(chartAt ℂ a).left_inv ha]
    exact (contMDiffOn_chart (x := a')).contMDiffAt ((chartAt ℂ a').open_source.mem_nhds ha')
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

lemma analyticAt_comp_chart_symm' {f : M → ℂ} (a : M) {y : M}
    (ha : y ∈ (chartAt ℂ a).source) (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f y) :
    AnalyticAt ℂ (fun w => f ((chartAt ℂ a).symm w)) (chartAt ℂ a y) := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ a).symm (chartAt ℂ a y) :=
    (contMDiffOn_chart_symm (x := a)).contMDiffAt
      ((chartAt ℂ a).open_target.mem_nhds ((chartAt ℂ a).map_source ha))
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f ((chartAt ℂ a).symm (chartAt ℂ a y)) := by
    rw [(chartAt ℂ a).left_inv ha]; exact hf
  exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).analyticAt

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma eventually_symm_mem' (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) {U : Set M}
    (hU : IsOpen U) (hy : y ∈ U) :
    ∀ᶠ z in 𝓝 (chartAt ℂ a y), z ∈ (chartAt ℂ a).target ∧ (chartAt ℂ a).symm z ∈ U := by
  have ht : chartAt ℂ a y ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source ha
  refine Filter.Eventually.and ((chartAt ℂ a).open_target.mem_nhds ht) ?_
  apply ((chartAt ℂ a).continuousAt_symm ht).preimage_mem_nhds
  rw [(chartAt ℂ a).left_inv ha]
  exact hU.mem_nhds hy

lemma chartFactor_change' (a x : M) {y : M} (ha : y ∈ (chartAt ℂ a).source)
    (hx : y ∈ (chartAt ℂ x).source) :
    chartFactor M a (chartAt ℂ a y) =
      deriv (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y) *
        chartFactor M x (chartAt ℂ x y) := by
  have hy := mem_chart_source ℂ y
  have hla : (chartAt ℂ a).symm (chartAt ℂ a y) = y := (chartAt ℂ a).left_inv ha
  have hlx : (chartAt ℂ x).symm (chartAt ℂ x y) = y := (chartAt ℂ x).left_inv hx
  have h1 : HasDerivAt (fun w => chartAt ℂ x ((chartAt ℂ a).symm w))
      (deriv (fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) (chartAt ℂ a y) :=
    (analyticAt_transition' a x ha hx).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w => chartAt ℂ y ((chartAt ℂ x).symm w))
      (deriv (fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) (chartAt ℂ x y))
      ((fun w => chartAt ℂ x ((chartAt ℂ a).symm w)) (chartAt ℂ a y)) := by
    show HasDerivAt _ _ (chartAt ℂ x ((chartAt ℂ a).symm (chartAt ℂ a y)))
    rw [hla]
    exact (analyticAt_transition' x y hx hy).differentiableAt.hasDerivAt
  have hc := HasDerivAt.comp (chartAt ℂ a y) h2 h1
  have heq : (fun w => chartAt ℂ y ((chartAt ℂ a).symm w)) =ᶠ[𝓝 (chartAt ℂ a y)]
      ((fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) ∘
        (fun w => chartAt ℂ x ((chartAt ℂ a).symm w))) := by
    filter_upwards [eventually_symm_mem' a ha (chartAt ℂ x).open_source hx] with w hw
    show _ = chartAt ℂ y ((chartAt ℂ x).symm (chartAt ℂ x ((chartAt ℂ a).symm w)))
    rw [(chartAt ℂ x).left_inv hw.2]
  have h := (hc.congr_of_eventuallyEq heq).deriv
  unfold chartFactor
  rw [hla, hlx, h, mul_comm]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma chartFactor_self' (y : M) : chartFactor M y (chartAt ℂ y y) = 1 := by
  have h1 : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have h2 : (fun w => chartAt ℂ y ((chartAt ℂ y).symm w)) =ᶠ[𝓝 (chartAt ℂ y y)] id := by
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with w hw
    exact (chartAt ℂ y).right_inv hw
  unfold chartFactor
  rw [h1, h2.deriv_eq, deriv_id]

lemma deriv_mul_chartFactor' (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) :
    deriv (fun w => chartAt ℂ a ((chartAt ℂ y).symm w)) (chartAt ℂ y y) *
      chartFactor M a (chartAt ℂ a y) = 1 := by
  have h := chartFactor_change' y a (mem_chart_source ℂ y) ha
  rw [chartFactor_self'] at h
  exact h.symm

lemma chartFactor_ne_zero' (a : M) {y : M} (ha : y ∈ (chartAt ℂ a).source) :
    chartFactor M a (chartAt ℂ a y) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (deriv_mul_chartFactor' a ha)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
lemma contMDiffAt_mfderiv_apply' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] [IsManifold 𝓘(ℂ, E) ω T]
    {Ξ : M → TangentBundle 𝓘(ℂ, E) T}
    (hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, E)).tangent ω Ξ)
    {φ : T → ℂ} {U : Set T} (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω φ U)
    {y : M} (hy : (Ξ y).proj ∈ U) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y => (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ (Ξ y).proj (Ξ y).snd : ℂ)) y := by
  have h1 := hφ.contMDiffOn_tangentMapWithin (m := ω) (by simp) hU.uniqueMDiffOn
  have hπ : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℂ, E) T → T) :=
    FiberBundle.continuous_proj _ _
  have h2 := (h1.contMDiffAt ((hU.preimage hπ).mem_nhds hy)).comp y (hΞ y)
  have h3 := ((Bundle.contMDiffAt_totalSpace _ _).mp h2).2
  refine h3.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y' in 𝓝 y, (Ξ y').proj ∈ U :=
    (hπ.comp hΞ.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
  filter_upwards [hev] with y' hy'
  show (show ℂ from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) φ (Ξ y').proj (Ξ y').snd) = _
  rw [← mfderivWithin_of_isOpen hU hy']
  simp [TangentBundle.trivializationAt_apply, tangentMapWithin, mfld_simps]

end Surface

/-- At `t = 0` the warped fibre carries the original complex structure. -/
lemma fib_id_hol {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {m : ℕ} (S : Setup N m) (t : S.B) (ht : t.1 = 0) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : N => (show Fib S t from x)) ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : Fib S t => (show N from x)) := by
  have ht0 : ∀ i, t.1 i = 0 := fun i => by rw [ht]; rfl
  have hfun : ∀ (k : N ⊕ Fin m) (y0 : N), y0 ∈ (S.psi t k).source →
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y : N => S.psi t k y) y0 := by
    intro k y0 hy
    rcases k with x | i
    · exact (contMDiffOn_chart (x := x)).contMDiffAt ((chartAt ℂ x).open_source.mem_nhds hy.1)
    · have e : (fun y : N => S.psi t (.inr i) y) =
          fun y => chartAt ℂ (S.p i) y - chartAt ℂ (S.p i) (S.p i) := by
        funext y
        show W S.a (t.1 i) (S.uc i y) = _
        rw [ht0, W_zero, S.uc_apply]
      rw [e]
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ (S.p i)) y0 :=
        (contMDiffOn_chart (x := S.p i)).contMDiffAt
          ((chartAt ℂ (S.p i)).open_source.mem_nhds hy.1)
      exact ContMDiffAt.comp (g := fun z : ℂ => z - chartAt ℂ (S.p i) (S.p i))
        (f := chartAt ℂ (S.p i)) y0
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt h1
  have hsymm : ∀ (k : N ⊕ Fin m) (w : ℂ), w ∈ (S.psi t k).target →
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := N) (fun z => (S.psi t k).symm z) w := by
    intro k w hw
    rcases k with x | i
    · exact (contMDiffOn_chart_symm (x := x)).contMDiffAt
        ((chartAt ℂ x).open_target.mem_nhds hw.1)
    · have e : ∀ z : ℂ, (S.psi t (.inr i)).symm z =
          (chartAt ℂ (S.p i)).symm (z + chartAt ℂ (S.p i) (S.p i)) := by
        intro z
        show (S.uc i).symm (z + t.1 i * kap S.a z) = _
        rw [ht0, zero_mul, add_zero, S.uc_symm_apply]
      have hs : (S.psi t (.inr i)).symm w ∈ S.D i := (S.psi t (.inr i)).map_target hw
      have hm : w + chartAt ℂ (S.p i) (S.p i) ∈ (chartAt ℂ (S.p i)).target := by
        have h1 := (chartAt ℂ (S.p i)).map_source hs.1
        have h2 : S.psi t (.inr i) ((S.psi t (.inr i)).symm w) = w :=
          (S.psi t (.inr i)).right_inv hw
        have h3 : S.psi t (.inr i) ((S.psi t (.inr i)).symm w) =
            chartAt ℂ (S.p i) ((S.psi t (.inr i)).symm w) - chartAt ℂ (S.p i) (S.p i) := by
          show W S.a (t.1 i) (S.uc i _) = _
          rw [ht0, W_zero, S.uc_apply]
        have h4 : chartAt ℂ (S.p i) ((S.psi t (.inr i)).symm w) =
            w + chartAt ℂ (S.p i) (S.p i) := sub_eq_iff_eq_add.1 (h3.symm.trans h2)
        rwa [h4] at h1
      have e' : (fun z => (S.psi t (.inr i)).symm z) =
          fun z => (chartAt ℂ (S.p i)).symm (z + chartAt ℂ (S.p i) (S.p i)) := funext e
      rw [e']
      exact ContMDiffAt.comp (g := (chartAt ℂ (S.p i)).symm)
        (f := fun z : ℂ => z + chartAt ℂ (S.p i) (S.p i)) w
        ((contMDiffOn_chart_symm (x := S.p i)).contMDiffAt
          ((chartAt ℂ (S.p i)).open_target.mem_nhds hm))
        (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  have key : ∀ y0 : N, ∀ᶠ y in 𝓝 y0,
      (S.psi t (S.idx y0)).symm (S.psi t (S.idx y0) y) = y := by
    intro y0
    filter_upwards [(S.psi t (S.idx y0)).open_source.mem_nhds (S.mem_psi_idx t y0)] with y hy
    exact (S.psi t (S.idx y0)).left_inv hy
  constructor
  · intro y0
    have hy := S.mem_psi_idx t y0
    have h1 := hfun (S.idx y0) y0 hy
    have h2 := S.psi_symm_contMDiffAt (𝕜 := ℂ) (n := ω) t (S.idx y0)
      ((S.psi t (S.idx y0)).map_source hy)
    have h3 := ContMDiffAt.comp (M' := ℂ) (M'' := Fib S t) (g := (S.psi t (S.idx y0)).symm)
      (f := fun y : N => S.psi t (S.idx y0) y) y0 h2 h1
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [key y0] with y hy'
    exact hy'.symm
  · intro y0
    have hy := S.mem_psi_idx t y0
    have h1 := S.psi_contMDiffAt (𝕜 := ℂ) (n := ω) t (S.idx y0) (z := y0) hy
    have h2 := hsymm (S.idx y0) _ ((S.psi t (S.idx y0)).map_source hy)
    have h3 := ContMDiffAt.comp (M := Fib S t) (M' := ℂ) (M'' := N)
      (g := fun z => (S.psi t (S.idx y0)).symm z) (f := S.psi t (S.idx y0)) y0 h2 h1
    refine h3.congr_of_eventuallyEq ?_
    have hk : ∀ᶠ y : Fib S t in 𝓝 y0,
        (S.psi t (S.idx (show N from y0))).symm (S.psi t (S.idx (show N from y0)) y) = y :=
      key y0
    filter_upwards [hk] with y hy'
    exact hy'.symm

/-- A bijection between two quotients with the same kernel. -/
def equivOfKer {α β γ : Type} (p : α → β) (q : α → γ) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ a a', p a = p a' ↔ q a = q a') : β ≃ γ where
  toFun b := q (Function.surjInv hp b)
  invFun c := p (Function.surjInv hq c)
  left_inv b := by
    have e : q (Function.surjInv hq (q (Function.surjInv hp b))) = q (Function.surjInv hp b) :=
      Function.surjInv_eq hq _
    exact ((h _ _).2 e).trans (Function.surjInv_eq hp b)
  right_inv c := by
    have e : p (Function.surjInv hp (p (Function.surjInv hq c))) = p (Function.surjInv hq c) :=
      Function.surjInv_eq hp _
    exact ((h _ _).1 e).trans (Function.surjInv_eq hq c)

lemma equivOfKer_apply {α β γ : Type} (p : α → β) (q : α → γ) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ a a', p a = p a' ↔ q a = q a') (a : α) :
    equivOfKer p q hp hq h (p a) = q a :=
  (h _ _).1 (Function.surjInv_eq hp (p a))

namespace Cfg

variable {g n : ℕ} {A : StableMarked g n} (C : Cfg g n A)

/-! ### The central fibre -/

/-- The central point of the base. -/
def b0 : C.B := ⟨C.ΛB 0, by
  show (C.ΛB.symm (C.ΛB 0)).1 ∈ C.S.B ∧ ∀ e, ‖(C.ΛB.symm (C.ΛB 0)).2 e‖ < C.ρ ^ 2 / 4
  rw [C.ΛB.symm_apply_apply]
  refine ⟨C.S.zero_mem_B, fun e => ?_⟩
  have := C.H.pos
  show ‖(0 : ℂ)‖ < C.ρ ^ 2 / 4
  rw [norm_zero]
  positivity⟩

lemma t_b0 : (C.t C.b0).1 = 0 := by
  show (C.ΛB.symm (C.ΛB 0)).1 = 0
  rw [C.ΛB.symm_apply_apply]
  rfl

lemma σ_b0 : C.σ C.b0 = 0 := by
  show (C.ΛB.symm (C.ΛB 0)).2 = 0
  rw [C.ΛB.symm_apply_apply]
  rfl

lemma empty_b0 : IsEmpty {e : Fin C.δ // C.σ C.b0 e ≠ 0} :=
  ⟨fun e => e.2 (congrFun C.σ_b0 e.1)⟩

lemma f_source0 : (C.Q C.b0).f.source = univ := by
  haveI := C.empty_b0
  rw [(C.Q C.b0).f_source]
  simp only [iUnion_of_empty, compl_empty]

lemma f_target0 : (C.Q C.b0).f.target = univ := by
  haveI := C.empty_b0
  have h := (C.Q C.b0).cover
  rwa [iUnion_of_empty, union_empty] at h

lemma mem_f0 (y : A.val.curve.N) :
    (show Fib C.S (C.t C.b0) from y) ∈ (C.Q C.b0).f.source := by
  rw [C.f_source0]
  exact mem_univ _

/-- The point of the central normalization over a point of the normalization of `A`. -/
def L0 (y : A.val.curve.N) : (C.Q C.b0).Y := (C.Q C.b0).f (show Fib C.S (C.t C.b0) from y)

lemma hol_L0 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω C.L0 := by
  intro y
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.Q C.b0).f
      (show Fib C.S (C.t C.b0) from y) :=
    (C.Q C.b0).f_hol.contMDiffAt ((C.Q C.b0).f.open_source.mem_nhds (C.mem_f0 y))
  exact ContMDiffAt.comp (M' := Fib C.S (C.t C.b0)) (g := (C.Q C.b0).f)
    (f := fun x : A.val.curve.N => (show Fib C.S (C.t C.b0) from x)) y h1
    ((fib_id_hol C.S (C.t C.b0) C.t_b0).1 y)

/-- The normalization of the central fibre is the normalization of `A`. -/
def lift0 : (C.Q C.b0).Y ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.val.curve.N where
  toEquiv :=
    { toFun := fun z => (show A.val.curve.N from (C.Q C.b0).f.symm z)
      invFun := C.L0
      left_inv := fun z => (C.Q C.b0).f.right_inv (by rw [C.f_target0]; exact mem_univ z)
      right_inv := fun y => (C.Q C.b0).f.left_inv (C.mem_f0 y) }
  contMDiff_toFun := by
    intro z
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.Q C.b0).f.symm z :=
      (C.Q C.b0).f_symm_hol.contMDiffAt ((C.Q C.b0).f.open_target.mem_nhds
        (by rw [C.f_target0]; exact mem_univ z))
    exact ContMDiffAt.comp (M' := Fib C.S (C.t C.b0))
      (g := fun x : Fib C.S (C.t C.b0) => (show A.val.curve.N from x))
      (f := (C.Q C.b0).f.symm) z ((fib_id_hol C.S (C.t C.b0) C.t_b0).2 _) h1
  contMDiff_invFun := C.hol_L0

lemma ker_b0 (a a' : (C.Q C.b0).Y) :
    C.νfib C.b0 a = C.νfib C.b0 a' ↔ A.val.curve.ν (C.lift0 a) = A.val.curve.ν (C.lift0 a') := by
  have hσ0 : ∀ e, C.σ C.b0 e = 0 := fun e => by rw [C.σ_b0]; rfl
  constructor
  · intro h
    have h' : C.ν C.b0 a = C.ν C.b0 a' := congrArg Subtype.val h
    rcases C.ν_eq C.b0 h' with h1 | ⟨e, β, -, h2, h3⟩
    · rw [h1]
    · have e1 : C.lift0 a = C.br (e, β) := by
        show (C.Q C.b0).f.symm a = C.br (e, β)
        rw [h2]
        exact (C.Q C.b0).f.left_inv (C.mem_f0 _)
      have e2 : C.lift0 a' = C.br (e, !β) := by
        show (C.Q C.b0).f.symm a' = C.br (e, !β)
        rw [h3]
        exact (C.Q C.b0).f.left_inv (C.mem_f0 _)
      rw [e1, e2, C.br_ν, C.br_ν]
  · intro h
    have key : ∀ z : (C.Q C.b0).Y, C.L0 (C.lift0 z) = z :=
      fun z => C.lift0.toEquiv.left_inv z
    by_cases h1 : C.lift0 a = C.lift0 a'
    · have h2 := congrArg C.L0 h1
      rw [key, key] at h2
      rw [h2]
    · obtain ⟨e, β, h2, h3⟩ := C.paired_br (a := C.lift0 a) (b := C.lift0 a') ⟨h1, h⟩
      have e1 : a = C.L0 (C.br (e, β)) := by rw [← h2, key]
      have e2 : a' = C.L0 (C.br (e, !β)) := by rw [← h3, key]
      refine Subtype.ext ?_
      show C.ν C.b0 a = C.ν C.b0 a'
      rw [e1, e2]
      unfold L0
      rw [C.ν_br C.b0 (hσ0 e), C.ν_br C.b0 (hσ0 e)]

/-- The central fibre is isomorphic to `A`. -/
def iso0 : MarkedCurve.Iso (C.obj C.b0).val A.val where
  lift := C.lift0
  hom := equivOfKer (C.νfib C.b0) (fun z => A.val.curve.ν (C.lift0 z)) (C.νfib_surj C.b0)
    (A.val.curve.ν_surjective.comp C.lift0.toEquiv.surjective) C.ker_b0
  hom_ν a := equivOfKer_apply (C.νfib C.b0) (fun z => A.val.curve.ν (C.lift0 z))
    (C.νfib_surj C.b0) (A.val.curve.ν_surjective.comp C.lift0.toEquiv.surjective) C.ker_b0 a
  hom_mark i := by
    have h1 : C.fmark C.b0 i = C.νfib C.b0 (C.L0 (C.q i)) :=
      Subtype.ext (C.ν_mark C.b0 i).2.symm
    have h2 : C.lift0 (C.L0 (C.q i)) = C.q i := C.lift0.toEquiv.right_inv (C.q i)
    show equivOfKer (C.νfib C.b0) (fun z => A.val.curve.ν (C.lift0 z)) (C.νfib_surj C.b0)
      (A.val.curve.ν_surjective.comp C.lift0.toEquiv.surjective) C.ker_b0 (C.fmark C.b0 i) = _
    rw [h1, equivOfKer_apply]
    show A.val.curve.ν (C.lift0 (C.L0 (C.q i))) = A.val.mark i
    rw [h2, C.q_ν]

/-! ### The central point of the total space -/

/-- The point of the central fibre over `y`. -/
def P0 (y : A.val.curve.N) : C.T := C.ν C.b0 (C.L0 y)

lemma P0_disc {y : A.val.curve.N} {k : Fin C.δ × Bool} (hy : y ∈ disc C.S C.br C.ρ k) :
    C.P0 y = (show C.T from C.G.b k.1 (neckPt k.1 k.2 (C.t C.b0).1
      (nodeChart C.S (C.br k) y) (C.σ C.b0))) :=
  (C.Q C.b0).nu_disc C.G C.H (by rw [C.σ_b0]; rfl) hy

lemma P0_out {y : A.val.curve.N} (hy : ∀ k, y ∉ half C.S C.br C.ρ k) :
    C.P0 y = (show C.T from C.G.a ((show Tot C.S from (C.t C.b0, y)), C.σ C.b0)) :=
  (C.Q C.b0).nu_out C.H C.G (C.hσ C.b0) (C.mem_f0 y) fun k _ => hy k

lemma src_out {y : A.val.curve.N} (hy : ∀ k, y ∉ half C.S C.br C.ρ k) :
    ((show Tot C.S from (C.t C.b0, y)), C.σ C.b0) ∈ C.G.a.source :=
  C.sect_mem hy C.b0

lemma src_disc {y : A.val.curve.N} {k : Fin C.δ × Bool} (hy : y ∈ disc C.S C.br C.ρ k) :
    neckPt k.1 k.2 (C.t C.b0).1 (nodeChart C.S (C.br k) y) (C.σ C.b0) ∈ (C.G.b k.1).source :=
  Nrm.b_mem0 (t := C.t C.b0) C.H C.G (C.hσ C.b0) (by rw [C.σ_b0]; rfl) k.2 hy.2

/-! ### Local coordinates on the total space -/

/-- The point of the central total space under the outer chart. -/
def A1 (p : C.T) : Tot C.S := (C.G.a.symm (show C.G.T from p)).1

/-- Its point of the surface. -/
def A2 (p : C.T) : A.val.curve.N := (show C.S.B × A.val.curve.N from C.A1 p).2

/-- The neck coordinates. -/
def Bk (e : Fin C.δ) (p : C.T) : plumbTotalNeckModel C.m e :=
  (C.G.b e).symm (show C.G.T from p)

/-- The projection onto the surface near a node branch. -/
def Gn (k : Fin C.δ × Bool) (p : C.T) : A.val.curve.N :=
  (nodeChart C.S (C.br k)).symm (plumbTotalZ k.2 (C.Bk k.1 p))

lemma A1_P0 {y : A.val.curve.N} (hy : ∀ k, y ∉ half C.S C.br C.ρ k) :
    C.A1 (C.P0 y) = (show Tot C.S from (C.t C.b0, y)) := by
  unfold A1
  rw [C.P0_out hy]
  exact congrArg Prod.fst (C.G.a.left_inv (C.src_out hy))

lemma A2_P0 {y : A.val.curve.N} (hy : ∀ k, y ∉ half C.S C.br C.ρ k) : C.A2 (C.P0 y) = y := by
  unfold A2
  rw [C.A1_P0 hy]

lemma Bk_P0 {y : A.val.curve.N} {k : Fin C.δ × Bool} (hy : y ∈ disc C.S C.br C.ρ k) :
    C.Bk k.1 (C.P0 y) = neckPt k.1 k.2 (C.t C.b0).1 (nodeChart C.S (C.br k) y) (C.σ C.b0) := by
  unfold Bk
  rw [C.P0_disc hy]
  exact (C.G.b k.1).left_inv (C.src_disc hy)

lemma Gn_P0 {y : A.val.curve.N} {k : Fin C.δ × Bool} (hy : y ∈ disc C.S C.br C.ρ k) :
    C.Gn k (C.P0 y) = y := by
  unfold Gn
  rw [C.Bk_P0 hy, plumbTotalZ_fwd]
  exact (nodeChart C.S (C.br k)).left_inv hy.1

lemma P0_mem_a {y : A.val.curve.N} (hy : ∀ k, y ∉ half C.S C.br C.ρ k) :
    (show C.G.T from C.P0 y) ∈ C.G.a.target := by
  rw [C.P0_out hy]
  exact C.G.a.map_source (C.src_out hy)

lemma P0_mem_b {y : A.val.curve.N} {k : Fin C.δ × Bool} (hy : y ∈ disc C.S C.br C.ρ k) :
    (show C.G.T from C.P0 y) ∈ (C.G.b k.1).target := by
  rw [C.P0_disc hy]
  exact (C.G.b k.1).map_source (C.src_disc hy)

lemma open_a : IsOpen (show Set C.T from C.G.a.target) := C.G.a.open_target

lemma open_b (e : Fin C.δ) : IsOpen (show Set C.T from (C.G.b e).target) := (C.G.b e).open_target

lemma hol_A1 {p : C.T} (hp : (show C.G.T from p) ∈ C.G.a.target) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, Fin (C.m + 1) → ℂ) ω C.A1 p := by
  have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n)
      (𝓘(ℂ, Fin (C.m + 1) → ℂ).prod 𝓘(ℂ, Fin C.δ → ℂ)) ω
      (fun q : C.T => C.G.a.symm (show C.G.T from q)) p :=
    ContMDiffAt.comp (g := C.G.a.symm) (f := fun q : C.T => (show C.G.T from q)) p
      (C.G.a_symm_hol.contMDiffAt (C.G.a.open_target.mem_nhds hp)) (C.contMDiff_ofT p)
  exact h1.fst

lemma cont_A2 {p : C.T} (hp : (show C.G.T from p) ∈ C.G.a.target) : ContinuousAt C.A2 p := by
  have h := (C.hol_A1 hp).continuousAt
  exact (show Continuous (fun c : Tot C.S => (show C.S.B × A.val.curve.N from c).2) from
    continuous_snd).continuousAt.comp h

lemma hol_Bk (e : Fin C.δ) {p : C.T} (hp : (show C.G.T from p) ∈ (C.G.b e).target) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n)
      𝓘(ℂ, ℂ × ℂ × (Fin C.m → ℂ) × ({e' : Fin C.δ // e' ≠ e} → ℂ)) ω (C.Bk e) p :=
  ContMDiffAt.comp (g := (C.G.b e).symm) (f := fun q : C.T => (show C.G.T from q)) p
    ((C.G.b_symm_hol e).contMDiffAt ((C.G.b e).open_target.mem_nhds hp)) (C.contMDiff_ofT p)

lemma hol_Z (k : Fin C.δ × Bool) {p : C.T} (hp : (show C.G.T from p) ∈ (C.G.b k.1).target) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun q => plumbTotalZ k.2 (C.Bk k.1 q)) p := by
  have hZ : ContDiff ℂ ω (fun d : plumbTotalNeckModel C.m k.1 => plumbTotalZ k.2 d) := by
    unfold plumbTotalZ
    cases k.2
    · exact contDiff_snd.fst
    · exact contDiff_fst
  exact hZ.contMDiff.contMDiffAt.comp p (C.hol_Bk k.1 hp)

lemma cont_Gn (k : Fin C.δ × Bool) {p : C.T} (hp : (show C.G.T from p) ∈ (C.G.b k.1).target)
    (hz : plumbTotalZ k.2 (C.Bk k.1 p) ∈ (nodeChart C.S (C.br k)).target) :
    ContinuousAt (C.Gn k) p := by
  have h1 := (nodeChart C.S (C.br k)).continuousAt_symm hz
  have h2 := (C.hol_Z k hp).continuousAt
  exact ContinuousAt.comp (g := (nodeChart C.S (C.br k)).symm)
    (f := fun q => plumbTotalZ k.2 (C.Bk k.1 q)) h1 h2

/-- The chart of the surface composed with the outer projection is holomorphic. -/
lemma hol_outer (x : A.val.curve.N) {p : C.T} (hp : (show C.G.T from p) ∈ C.G.a.target)
    (hx : C.A2 p ∈ (chartAt ℂ x).source) (hO : C.A2 p ∈ C.S.O) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun q => chartAt ℂ x (C.A2 q)) p := by
  have hs : C.A1 p ∈ (C.S.Th (.inl x)).source :=
    (C.S.mem_Th_source (.inl x) (show C.S.B × A.val.curve.N from C.A1 p).1 (C.A2 p)).2 ⟨hx, hO⟩
  have h1 := ContMDiffAt.comp (M' := Tot C.S) (g := C.S.Th (.inl x)) (f := C.A1) p
    (C.S.Th_contMDiffAt (𝕜 := ℂ) (n := ω) (.inl x) hs) (C.hol_A1 hp)
  have h2 := (contDiff_apply ℂ ℂ (n := ω) (0 : Fin (C.m + 1))).contMDiff.contMDiffAt.comp p h1
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  show chartAt ℂ x (C.A2 q) = C.S.Th (.inl x) (C.A1 q) 0
  have h := C.S.Th_apply (.inl x) (show C.S.B × A.val.curve.N from C.A1 q).1 (C.A2 q)
  exact (congrFun h 0).symm

/-- The Schiffer coordinate along the total space is holomorphic. -/
lemma hol_schiffer (i : Fin C.m) {p : C.T} (hp : (show C.G.T from p) ∈ C.G.a.target)
    (hD : C.A2 p ∈ C.S.D i) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun q => C.S.Th (.inr i) (C.A1 q) 0) p := by
  have hs : C.A1 p ∈ (C.S.Th (.inr i)).source :=
    (C.S.mem_Th_source (.inr i) (show C.S.B × A.val.curve.N from C.A1 p).1 (C.A2 p)).2 hD
  have h1 := ContMDiffAt.comp (M' := Tot C.S) (g := C.S.Th (.inr i)) (f := C.A1) p
    (C.S.Th_contMDiffAt (𝕜 := ℂ) (n := ω) (.inr i) hs) (C.hol_A1 hp)
  exact (contDiff_apply ℂ ℂ (n := ω) (0 : Fin (C.m + 1))).contMDiff.contMDiffAt.comp p h1

/-- The chart of the surface composed with the node projection is holomorphic. -/
lemma hol_node (k : Fin C.δ × Bool) (x : A.val.curve.N) {p : C.T}
    (hp : (show C.G.T from p) ∈ (C.G.b k.1).target)
    (hz : plumbTotalZ k.2 (C.Bk k.1 p) ∈ (nodeChart C.S (C.br k)).target)
    (hx : C.Gn k p ∈ (chartAt ℂ x).source) :
    ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun q => chartAt ℂ x (C.Gn k q)) p := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M := ℂ) (M' := A.val.curve.N)
      (fun z => (nodeChart C.S (C.br k)).symm z) (plumbTotalZ k.2 (C.Bk k.1 p)) := by
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := Fib C.S (C.t C.b0))
        (nodeChart C.S (C.br k)).symm (plumbTotalZ k.2 (C.Bk k.1 p)) :=
      (nodeChart_symm_hol C.S (C.t C.b0) (C.br k)).contMDiffAt
        ((nodeChart C.S (C.br k)).open_target.mem_nhds hz)
    exact ContMDiffAt.comp (M' := Fib C.S (C.t C.b0))
      (g := fun y : Fib C.S (C.t C.b0) => (show A.val.curve.N from y))
      (f := (nodeChart C.S (C.br k)).symm) _ ((fib_id_hol C.S (C.t C.b0) C.t_b0).2 _) h2
  have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (C.Gn k) p :=
    ContMDiffAt.comp (g := fun z => (nodeChart C.S (C.br k)).symm z)
      (f := fun q => plumbTotalZ k.2 (C.Bk k.1 q)) p h1 (C.hol_Z k hp)
  exact ContMDiffAt.comp (g := chartAt ℂ x) (f := C.Gn k) p
    ((contMDiffOn_chart (x := x)).contMDiffAt ((chartAt ℂ x).open_source.mem_nhds hx)) h3

/-! ### Derivatives along a tangent vector -/

/-- The derivative of a function on the total space. -/
def Dv (p : C.T) (u : TotalModel g n) (φ : C.T → ℂ) : ℂ :=
  mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ p u

lemma Dv_congr {p : C.T} {u : TotalModel g n} {φ ψ : C.T → ℂ} (h : φ =ᶠ[𝓝 p] ψ) :
    C.Dv p u φ = C.Dv p u ψ := by
  unfold Dv
  rw [h.mfderiv_eq]
  rfl

lemma Dv_chart {p : C.T} {u : TotalModel g n} {φ : C.T → ℂ}
    (h : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ p) :
    C.Dv p u φ = fderiv ℂ (fun w => φ ((chartAt (TotalModel g n) p).symm w))
      (chartAt (TotalModel g n) p p) u :=
  mfderiv_eq_fderiv_chart' h u

lemma Dv_mul {p : C.T} {u : TotalModel g n} {φ ψ : C.T → ℂ}
    (hφ : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ p)
    (hψ : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω ψ p) :
    C.Dv p u (fun q => φ q * ψ q) = φ p * C.Dv p u ψ + ψ p * C.Dv p u φ := by
  have hf := hφ.mdifferentiableAt le_top
  have hg := hψ.mdifferentiableAt le_top
  have h : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (fun q => φ q * ψ q) p :=
    (hφ.mul hψ).mdifferentiableAt le_top
  have df := differentiableAt_comp_chart' hf
  have dg := differentiableAt_comp_chart' hg
  have hp : (chartAt (TotalModel g n) p).symm (chartAt (TotalModel g n) p p) = p :=
    (chartAt (TotalModel g n) p).left_inv (mem_chart_source _ p)
  rw [C.Dv_chart h, C.Dv_chart hf, C.Dv_chart hg, fderiv_mul df dg]
  show φ ((chartAt (TotalModel g n) p).symm (chartAt (TotalModel g n) p p)) * _ +
    ψ ((chartAt (TotalModel g n) p).symm (chartAt (TotalModel g n) p p)) * _ = _
  rw [hp]
  rfl

lemma Dv_schiffer {p : C.T} {u : TotalModel g n} {φ τ : C.T → ℂ} (c : ℂ)
    (hφ : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ p)
    (hτ : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω τ p) (h0 : τ p = 0) (hne : φ p ≠ 0) :
    C.Dv p u (fun q => c + (φ q + τ q * (φ q)⁻¹)) = C.Dv p u φ + C.Dv p u τ * (φ p)⁻¹ := by
  have hinv : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun q => (φ q)⁻¹) p :=
    ContMDiffAt.comp (g := fun z : ℂ => z⁻¹) (f := φ) p
      (contDiffAt_inv ℂ hne).contMDiffAt hφ
  have htot : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
      (fun q => c + (φ q + τ q * (φ q)⁻¹)) p :=
    ContMDiffAt.comp (g := fun z : ℂ => c + z) (f := fun q => φ q + τ q * (φ q)⁻¹) p
      (contDiff_const.add contDiff_id).contMDiff.contMDiffAt (hφ.add (hτ.mul hinv))
  have hf := hφ.mdifferentiableAt le_top
  have ht := hτ.mdifferentiableAt le_top
  have df := differentiableAt_comp_chart' hf
  have dt := differentiableAt_comp_chart' ht
  set k := (chartAt (TotalModel g n) p).symm with hk
  set z0 := chartAt (TotalModel g n) p p with hz0
  have hp : k z0 = p := (chartAt (TotalModel g n) p).left_inv (mem_chart_source _ p)
  have hne' : φ (k z0) ≠ 0 := by rw [hp]; exact hne
  have hi := (hasDerivAt_inv hne').comp_hasFDerivAt z0 df.hasFDerivAt
  have hsum := (df.hasFDerivAt.add (dt.hasFDerivAt.mul hi)).const_add c
  have e := hsum.fderiv
  rw [C.Dv_chart (htot.mdifferentiableAt le_top), C.Dv_chart hf, C.Dv_chart ht, ← hk, ← hz0]
  refine (DFunLike.congr_fun e u).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hp, h0, zero_smul,
    zero_add, smul_eq_mul, Function.comp_apply]
  exact congrArg _ (mul_comm _ _)

/-- Change of the surface chart in the derivative of a local projection. -/
lemma Dv_change {p : C.T} {u : TotalModel g n} (G : C.T → A.val.curve.N) {y x : A.val.curve.N}
    (hx : y ∈ (chartAt ℂ x).source) (hG : ContinuousAt G p) (hGy : G p = y)
    (hφ : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun q => chartAt ℂ y (G q)) p) :
    C.Dv p u (fun q => chartAt ℂ x (G q)) * chartFactor A.val.curve.N x (chartAt ℂ x y) =
      C.Dv p u (fun q => chartAt ℂ y (G q)) := by
  set φ : C.T → ℂ := fun q => chartAt ℂ y (G q) with hφdef
  set τ : ℂ → ℂ := fun w => chartAt ℂ x ((chartAt ℂ y).symm w) with hτdef
  have hv : φ p = chartAt ℂ y y := by rw [hφdef]; simp only [hGy]
  have hτ : DifferentiableAt ℂ τ (φ p) := by
    rw [hv]
    exact (analyticAt_transition' y x (mem_chart_source ℂ y) hx).differentiableAt
  have heq : (fun q => chartAt ℂ x (G q)) =ᶠ[𝓝 p] τ ∘ φ := by
    have h1 : ∀ᶠ q in 𝓝 p, G q ∈ (chartAt ℂ y).source :=
      hG.preimage_mem_nhds ((chartAt ℂ y).open_source.mem_nhds
        (by rw [hGy]; exact mem_chart_source ℂ y))
    filter_upwards [h1] with q hq
    show _ = chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y (G q)))
    rw [(chartAt ℂ y).left_inv hq]
  have h := mfderiv_comp p (show MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) τ (φ p) from
    hτ.mdifferentiableAt) (hφ.mdifferentiableAt le_top)
  have e2 : C.Dv p u (τ ∘ φ) = fderiv ℂ τ (φ p) (C.Dv p u φ) := by
    unfold Dv
    rw [h, mfderiv_eq_fderiv]
    rfl
  have e3 : fderiv ℂ τ (φ p) (C.Dv p u φ) = C.Dv p u φ * deriv τ (chartAt ℂ y y) := by
    rw [hv, ← fderiv_deriv]
    have h1 : C.Dv p u φ = C.Dv p u φ • (1 : ℂ) := by simp
    nth_rewrite 1 [h1]
    rw [map_smul, smul_eq_mul]
  rw [C.Dv_congr heq, e2, e3, mul_assoc, hτdef, deriv_mul_chartFactor' x hx, mul_one]

/-- The derivative of a linear function of the base at the central point. -/
lemma mfderiv_base (ℓ : BaseModel g n →L[ℂ] ℂ) (u : BaseModel g n) :
    (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun v : C.B => ℓ v.1) C.b0 u) = ℓ u := by
  have hd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun v : C.B => ℓ v.1) C.b0 :=
    ((ℓ.contDiff.contMDiff.comp contMDiff_subtype_val) C.b0 :
      ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (fun v : C.B => ℓ v.1) C.b0).mdifferentiableAt
        le_top
  rw [mfderiv_eq_fderiv_chart' hd]
  have h : (fun w => ℓ ((chartAt (BaseModel g n) C.b0).symm w).1)
      =ᶠ[𝓝 (chartAt (BaseModel g n) C.b0 C.b0)] ℓ := by
    filter_upwards [(chartAt (BaseModel g n) C.b0).open_target.mem_nhds
      (mem_chart_target (BaseModel g n) C.b0)] with w hw
    have h1 := (chartAt (BaseModel g n) C.b0).right_inv hw
    exact congrArg ℓ h1
  rw [h.fderiv_eq, ℓ.fderiv]

/-! ### The extraction -/

set_option maxHeartbeats 2000000 in
theorem extract (v : BaseModel g n) (ξ : (C.Q C.b0).Y → TotalModel g n)
    (hξ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
      (fun z => (⟨C.ν C.b0 z, ξ z⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) C.T)))
    (hwell : ∀ z z', C.νfib C.b0 z = C.νfib C.b0 z' → ξ z = ξ z')
    (hproj : ∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
      C.proj (C.ν C.b0 z) (ξ z)) = v)
    (hmark : ∀ i z, C.ν C.b0 z = C.F.mark i C.b0 →
      ξ z = (show TotalModel g n from
        mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (C.F.mark i) C.b0 v)) :
    ∃ w : Fin C.m → ℂ, (w = 0 → v = 0) ∧ ∃ η : A.val.curve.N → ℂ,
      (∀ x, (∀ i, C.S.p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
        (∀ᶠ z in 𝓝 (chartAt ℂ x x),
          η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
        ((x ∈ A.val.curve.branchPoints ∨ ∃ j : Fin n, A.val.curve.ν x = A.val.mark j) →
          h (chartAt ℂ x x) = 0)) ∧
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (C.S.p i) (C.S.p i)) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ (C.S.p i) (C.S.p i)),
          η ((chartAt ℂ (C.S.p i)).symm z) / chartFactor A.val.curve.N (C.S.p i) z =
          w i / (z - chartAt ℂ (C.S.p i) (C.S.p i)) + h z) := by
  classical
  set w : Fin C.m → ℂ := (C.ΛB.symm v).1 with hw
  let V : A.val.curve.N → TotalModel g n := fun y => ξ (C.L0 y)
  let Ξ : A.val.curve.N → TangentBundle 𝓘(ℂ, TotalModel g n) C.T := fun y => ⟨C.P0 y, V y⟩
  have hΞ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω Ξ := hξ.comp C.hol_L0
  -- analyticity of a derivative read in a chart
  have han : ∀ (φ : C.T → ℂ) (y x : A.val.curve.N), y ∈ (chartAt ℂ x).source →
      (∃ U : Set C.T, IsOpen U ∧ C.P0 y ∈ U ∧
        ∀ q ∈ U, ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ q) →
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => C.Dv (C.P0 y) (V y) φ) y ∧
        AnalyticAt ℂ (fun z => C.Dv (C.P0 ((chartAt ℂ x).symm z)) (V ((chartAt ℂ x).symm z)) φ)
          (chartAt ℂ x y) := by
    intro φ y x hy ⟨U, hU, hyU, hφ⟩
    have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => C.Dv (C.P0 y) (V y) φ) y :=
      contMDiffAt_mfderiv_apply' hΞ hU (fun q hq => (hφ q hq).contMDiffWithinAt) hyU
    exact ⟨h, analyticAt_comp_chart_symm' x hy h⟩
  -- the open sets on which the local projections are holomorphic
  have Uout : ∀ (x y : A.val.curve.N), (∀ k, y ∉ half C.S C.br C.ρ k) → y ∈ C.S.O →
      y ∈ (chartAt ℂ x).source → ∃ U : Set C.T, IsOpen U ∧ C.P0 y ∈ U ∧
        ∀ q ∈ U, ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (fun q => chartAt ℂ x (C.A2 q)) q := by
    intro x y hy hO hx
    have hc : ContinuousOn C.A2 (show Set C.T from C.G.a.target) := fun q hq =>
      (C.cont_A2 hq).continuousWithinAt
    refine ⟨(show Set C.T from C.G.a.target) ∩ C.A2 ⁻¹' ((chartAt ℂ x).source ∩ C.S.O),
      hc.isOpen_inter_preimage C.open_a ((chartAt ℂ x).open_source.inter C.S.O_open),
      ⟨C.P0_mem_a hy, ?_⟩, fun q hq => C.hol_outer x hq.1 hq.2.1 hq.2.2⟩
    show C.A2 (C.P0 y) ∈ (chartAt ℂ x).source ∩ C.S.O
    rw [C.A2_P0 hy]
    exact ⟨hx, hO⟩
  have Usch : ∀ (i : Fin C.m) (y : A.val.curve.N), (∀ k, y ∉ half C.S C.br C.ρ k) →
      y ∈ C.S.D i → ∃ U : Set C.T, IsOpen U ∧ C.P0 y ∈ U ∧
        ∀ q ∈ U, ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (fun q => C.S.Th (.inr i) (C.A1 q) 0) q := by
    intro i y hy hD
    have hc : ContinuousOn C.A2 (show Set C.T from C.G.a.target) := fun q hq =>
      (C.cont_A2 hq).continuousWithinAt
    have hDo : IsOpen (C.S.D i) := by
      rw [← C.S.psi_inr_source (C.t C.b0) i]
      exact (C.S.psi (C.t C.b0) (.inr i)).open_source
    refine ⟨(show Set C.T from C.G.a.target) ∩ C.A2 ⁻¹' (C.S.D i),
      hc.isOpen_inter_preimage C.open_a hDo, ⟨C.P0_mem_a hy, ?_⟩,
      fun q hq => C.hol_schiffer i hq.1 hq.2⟩
    show C.A2 (C.P0 y) ∈ C.S.D i
    rw [C.A2_P0 hy]
    exact hD
  have Unode : ∀ (k : Fin C.δ × Bool) (x y : A.val.curve.N), y ∈ disc C.S C.br C.ρ k →
      y ∈ (chartAt ℂ x).source → ∃ U : Set C.T, IsOpen U ∧ C.P0 y ∈ U ∧
        ∀ q ∈ U, ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (fun q => chartAt ℂ x (C.Gn k q)) q := by
    intro k x y hy hx
    set W1 : Set C.T := (show Set C.T from (C.G.b k.1).target) ∩
      (fun q => plumbTotalZ k.2 (C.Bk k.1 q)) ⁻¹' (nodeChart C.S (C.br k)).target with hW1
    have hW1o : IsOpen W1 := by
      have hc : ContinuousOn (fun q => plumbTotalZ k.2 (C.Bk k.1 q))
          (show Set C.T from (C.G.b k.1).target) := fun q hq =>
        (C.hol_Z k hq).continuousAt.continuousWithinAt
      exact hc.isOpen_inter_preimage (C.open_b k.1) (nodeChart C.S (C.br k)).open_target
    have hW2o : IsOpen (W1 ∩ C.Gn k ⁻¹' (chartAt ℂ x).source) := by
      have hc : ContinuousOn (C.Gn k) W1 := fun q hq =>
        (C.cont_Gn k hq.1 hq.2).continuousWithinAt
      exact hc.isOpen_inter_preimage hW1o (chartAt ℂ x).open_source
    refine ⟨_, hW2o, ⟨⟨C.P0_mem_b hy, ?_⟩, ?_⟩,
      fun q hq => C.hol_node k x hq.1.1 hq.1.2 hq.2⟩
    · show plumbTotalZ k.2 (C.Bk k.1 (C.P0 y)) ∈ (nodeChart C.S (C.br k)).target
      rw [C.Bk_P0 hy, plumbTotalZ_fwd]
      exact (nodeChart C.S (C.br k)).map_source hy.1
    · show C.Gn k (C.P0 y) ∈ (chartAt ℂ x).source
      rw [C.Gn_P0 hy]
      exact hx
  -- the three expressions of the vector field, in the chart at the point
  let En : Fin C.δ × Bool → A.val.curve.N → ℂ := fun k y =>
    C.Dv (C.P0 y) (V y) (fun q => chartAt ℂ y (C.Gn k q))
  let Eo : A.val.curve.N → ℂ := fun y =>
    C.Dv (C.P0 y) (V y) (fun q => chartAt ℂ y (C.A2 q))
  let Ds : Fin C.m → A.val.curve.N → ℂ := fun i y =>
    C.Dv (C.P0 y) (V y) (fun q => C.S.Th (.inr i) (C.A1 q) 0)
  let Es : Fin C.m → A.val.curve.N → ℂ := fun i y =>
    chartFactor A.val.curve.N (C.S.p i) (chartAt ℂ (C.S.p i) y) * (Ds i y + w i / C.S.uc i y)
  have LN : ∀ (k : Fin C.δ × Bool) (x y : A.val.curve.N), y ∈ disc C.S C.br C.ρ k →
      y ∈ (chartAt ℂ x).source →
      C.Dv (C.P0 y) (V y) (fun q => chartAt ℂ x (C.Gn k q)) *
        chartFactor A.val.curve.N x (chartAt ℂ x y) = En k y := by
    intro k x y hy hx
    obtain ⟨U, _, hyU, hφ⟩ := Unode k y y hy (mem_chart_source ℂ y)
    refine C.Dv_change (C.Gn k) hx ?_ (C.Gn_P0 hy) (hφ _ hyU)
    refine C.cont_Gn k (C.P0_mem_b hy) ?_
    rw [C.Bk_P0 hy, plumbTotalZ_fwd]
    exact (nodeChart C.S (C.br k)).map_source hy.1
  have LO : ∀ (x y : A.val.curve.N), (∀ k, y ∉ half C.S C.br C.ρ k) → y ∈ C.S.O →
      y ∈ (chartAt ℂ x).source →
      C.Dv (C.P0 y) (V y) (fun q => chartAt ℂ x (C.A2 q)) *
        chartFactor A.val.curve.N x (chartAt ℂ x y) = Eo y := by
    intro x y hy hO hx
    obtain ⟨U, _, hyU, hφ⟩ := Uout y y hy hO (mem_chart_source ℂ y)
    exact C.Dv_change C.A2 hx (C.cont_A2 (C.P0_mem_a hy)) (C.A2_P0 hy) (hφ _ hyU)
  -- the node projection agrees with the outer one on the annulus
  have hNO : ∀ (k : Fin C.δ × Bool) (y : A.val.curve.N), y ∈ disc C.S C.br C.ρ k →
      (∀ k, y ∉ half C.S C.br C.ρ k) → En k y = Eo y := by
    intro k y hy hh
    refine C.Dv_congr ?_
    have h1 : ∀ᶠ q in 𝓝 (C.P0 y), (show C.G.T from q) ∈ C.G.a.target :=
      C.open_a.mem_nhds (C.P0_mem_a hh)
    have h2 : ∀ᶠ q in 𝓝 (C.P0 y), (show C.G.T from q) ∈ (C.G.b k.1).target :=
      (C.open_b k.1).mem_nhds (C.P0_mem_b hy)
    have h3 : ∀ᶠ q in 𝓝 (C.P0 y), C.A2 q ∈ disc C.S C.br C.ρ k :=
      (C.cont_A2 (C.P0_mem_a hh)).preimage_mem_nhds
        ((disc_open C.S C.br C.ρ k).mem_nhds (by rw [C.A2_P0 hh]; exact hy))
    filter_upwards [h1, h2, h3] with q hqa hqb hqd
    have hs := C.G.a.map_target hqa
    have hd := (C.G.b k.1).map_target hqb
    have he : C.G.a (C.G.a.symm (show C.G.T from q)) = C.G.b k.1 (C.Bk k.1 q) := by
      rw [C.G.a.right_inv hqa]
      exact ((C.G.b k.1).right_inv hqb).symm
    obtain ⟨β, z, hz1, hz2, hc, hdz⟩ := (C.G.glue _ hs k.1 (C.Bk k.1 q) hd).1 he
    have hA : C.A2 q = (nodeChart C.S (C.br (k.1, β))).symm z := hc
    have hmem : C.A2 q ∈ disc C.S C.br C.ρ (k.1, β) := by
      rw [hA]
      exact (C.H.symm_disc (k.1, β) hz2).1
    have hβ : (k.1, β) = k := C.H.uniq hmem hqd
    have hβ' : β = k.2 := congrArg Prod.snd hβ
    have hG : C.Gn k q = C.A2 q := by
      unfold Gn
      rw [hdz, ← hβ', plumbTotalZ_fwd, hA]
      exact congrArg (fun k' => (nodeChart C.S (C.br k')).symm z) hβ.symm
    show chartAt ℂ y (C.Gn k q) = chartAt ℂ y (C.A2 q)
    rw [hG]
  have hDO : ∀ (i : Fin C.m), IsOpen (C.S.D i) := by
    intro i
    rw [← C.S.psi_inr_source (C.t C.b0) i]
    exact (C.S.psi (C.t C.b0) (.inr i)).open_source
  -- the value of the node parameters of `v`, and the Schiffer parameters
  have hτ : ∀ (i : Fin C.m) (y : A.val.curve.N),
      C.Dv (C.P0 y) (V y) (fun q => (C.G.proj (show C.G.T from q)).1 i) = w i ∧
      ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
        (fun q : C.T => (C.G.proj (show C.G.T from q)).1 i) (C.P0 y) := by
    intro i y
    set ℓ : BaseModel g n →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℂ (Fin C.m → ℂ)
        (Fin C.δ → ℂ)).comp C.ΛB.symm.toContinuousLinearMap) with hℓ
    have e : (fun q : C.T => (C.G.proj (show C.G.T from q)).1 i) =
        (fun v : C.B => ℓ v.1) ∘ C.proj := by
      funext q
      show _ = (C.ΛB.symm (C.ΛB (C.G.proj (show C.G.T from q)))).1 i
      rw [C.ΛB.symm_apply_apply]
    have hℓh : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (fun v : C.B => ℓ v.1) :=
      ℓ.contDiff.contMDiff.comp contMDiff_subtype_val
    refine ⟨?_, ?_⟩
    · have hP : C.proj (C.P0 y) = C.b0 := C.proj_ν C.b0 _
      have hm : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun v : C.B => ℓ v.1)
          (C.proj (C.P0 y)) := (hℓh _).mdifferentiableAt le_top
      have h := mfderiv_comp (C.P0 y) hm ((C.hol_proj (C.P0 y)).mdifferentiableAt le_top)
      have h' := DFunLike.congr_fun h (V y)
      have hv : (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
          C.proj (C.P0 y) (V y)) = v := hproj (C.L0 y)
      unfold Dv
      rw [e]
      refine h'.trans ?_
      show (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun v : C.B => ℓ v.1)
        (C.proj (C.P0 y)) (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) C.proj (C.P0 y)
          (V y))) = w i
      rw [hP] at hv ⊢
      exact (congrArg (fun z : BaseModel g n => (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
        (fun v : C.B => ℓ v.1) C.b0 z)) hv).trans (C.mfderiv_base ℓ v)
    · rw [e]
      exact (hℓh _).comp _ (C.hol_proj _)
  -- the outer expression agrees with the Schiffer one
  have hOS : ∀ (i : Fin C.m) (y : A.val.curve.N), (∀ k, y ∉ half C.S C.br C.ρ k) → y ∈ C.S.O →
      y ∈ C.S.D i → Eo y = Es i y := by
    intro i y hh hO hD
    have hx : y ∈ (chartAt ℂ (C.S.p i)).source := hD.1
    rw [← LO (C.S.p i) y hh hO hx, mul_comm]
    show _ = chartFactor A.val.curve.N (C.S.p i) (chartAt ℂ (C.S.p i) y) *
      (Ds i y + w i / C.S.uc i y)
    congr 1
    set τ : C.T → ℂ := fun q => (C.G.proj (show C.G.T from q)).1 i with hτdef
    set φ : C.T → ℂ := fun q => C.S.Th (.inr i) (C.A1 q) 0 with hφdef
    set c : ℂ := chartAt ℂ (C.S.p i) (C.S.p i) with hc
    have hφval : ∀ q : C.T, φ q = C.S.psi (show C.S.B × A.val.curve.N from C.A1 q).1 (.inr i)
        (C.A2 q) := by
      intro q
      have h := C.S.Th_apply (.inr i) (show C.S.B × A.val.curve.N from C.A1 q).1 (C.A2 q)
      exact congrFun h 0
    have hτval : ∀ q : C.T, (show C.G.T from q) ∈ C.G.a.target →
        τ q = (show C.S.B × A.val.curve.N from C.A1 q).1.1 i := by
      intro q hq
      have h := C.G.proj_a _ (C.G.a.map_target hq)
      rw [C.G.a.right_inv hq] at h
      exact congrFun (congrArg Prod.fst h) i
    have heq : (fun q => chartAt ℂ (C.S.p i) (C.A2 q)) =ᶠ[𝓝 (C.P0 y)]
        (fun q => c + (φ q + τ q * (φ q)⁻¹)) := by
      have h1 : ∀ᶠ q in 𝓝 (C.P0 y), (show C.G.T from q) ∈ C.G.a.target :=
        C.open_a.mem_nhds (C.P0_mem_a hh)
      have h2 : ∀ᶠ q in 𝓝 (C.P0 y), C.A2 q ∈ C.S.D i ∩ C.S.O :=
        (C.cont_A2 (C.P0_mem_a hh)).preimage_mem_nhds
          (((hDO i).inter C.S.O_open).mem_nhds (by rw [C.A2_P0 hh]; exact ⟨hD, hO⟩))
      filter_upwards [h1, h2] with q hq hq2
      set s : C.S.B := (show C.S.B × A.val.curve.N from C.A1 q).1 with hs
      set yq := C.A2 q with hyq
      have hsmall := C.S.small (s.2 i)
      have hW : φ q + s.1 i * kap C.S.a (φ q) = C.S.uc i yq := by
        have h : φ q = W C.S.a (s.1 i) (C.S.uc i yq) := hφval q
        rw [h]
        exact W_spec C.S.a_pos hsmall _
      have hbig : C.S.a < ‖φ q‖ :=
        C.S.large (s.2 i) (C.S.outer_norm hq2.2 hq2.1.1) hW
      rw [kap_eq_inv hbig.le] at hW
      rw [hτval q hq]
      show chartAt ℂ (C.S.p i) yq = c + (φ q + s.1 i * (φ q)⁻¹)
      rw [hW, C.S.uc_apply, hc]
      ring
    have hP : (show C.G.T from C.P0 y) ∈ C.G.a.target := C.P0_mem_a hh
    have hφP : φ (C.P0 y) = C.S.uc i y := by
      rw [hφval, C.A1_P0 hh]
      show W C.S.a ((C.t C.b0).1 i) (C.S.uc i (C.A2 (C.P0 y))) = _
      rw [C.t_b0, C.A2_P0 hh]
      exact W_zero _
    have hτP : τ (C.P0 y) = 0 := by
      rw [hτval _ hP, C.A1_P0 hh]
      show (C.t C.b0).1 i = 0
      rw [C.t_b0]
      rfl
    have hne : φ (C.P0 y) ≠ 0 := by
      rw [hφP]
      intro h0
      have h := C.S.outer_norm hO hD.1
      rw [h0, norm_zero] at h
      linarith [C.S.pos]
    have hφh : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ (C.P0 y) :=
      C.hol_schiffer i hP (by rw [C.A2_P0 hh]; exact hD)
    rw [C.Dv_congr heq, C.Dv_schiffer c hφh (hτ i y).2 hτP hne, (hτ i y).1, hφP,
      ← div_eq_mul_inv]
  -- the node parameters of `v` vanish, and so do both branch derivatives at the node
  have hnode : ∀ (e : Fin C.δ), (C.ΛB.symm v).2 e = 0 ∧ ∀ β : Bool,
      C.Dv (C.P0 (C.br (e, β))) (V (C.br (e, β))) (fun q => plumbTotalZ β (C.Bk e q)) = 0 := by
    intro e
    set X : C.T → ℂ := fun q => (C.Bk e q).1 with hX
    set Y : C.T → ℂ := fun q => (C.Bk e q).2.1 with hY
    set δ : ℂ := (C.ΛB.symm v).2 e with hδ
    set s : C.T → ℂ := fun q => (C.G.proj (show C.G.T from q)).2 e with hsdef
    have hXY : ∀ β : Bool, ∀ y ∈ disc C.S C.br C.ρ (e, β),
        X (C.P0 y) * C.Dv (C.P0 y) (V y) Y + Y (C.P0 y) * C.Dv (C.P0 y) (V y) X = δ := by
      intro β y hy
      have hb : (show C.G.T from C.P0 y) ∈ (C.G.b e).target := C.P0_mem_b (k := (e, β)) hy
      have hXh : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω X (C.P0 y) := by
        have := C.hol_Z (e, true) hb
        exact this
      have hYh : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Y (C.P0 y) := by
        have := C.hol_Z (e, false) hb
        exact this
      rw [← C.Dv_mul hXh hYh]
      have heq : (fun q => X q * Y q) =ᶠ[𝓝 (C.P0 y)] s := by
        have h1 : ∀ᶠ q in 𝓝 (C.P0 y), (show C.G.T from q) ∈ (C.G.b e).target :=
          (C.open_b e).mem_nhds hb
        filter_upwards [h1] with q hq
        have h := C.G.proj_b e _ ((C.G.b e).map_target hq)
        rw [(C.G.b e).right_inv hq] at h
        have h2 := congrFun (congrArg Prod.snd h) e
        exact ((h2.trans (C.update_norm _ _)).symm)
      rw [C.Dv_congr heq]
      set ℓ : BaseModel g n →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj e).comp ((ContinuousLinearMap.snd ℂ (Fin C.m → ℂ)
          (Fin C.δ → ℂ)).comp C.ΛB.symm.toContinuousLinearMap) with hℓ
      have es : s = (fun v : C.B => ℓ v.1) ∘ C.proj := by
        funext q
        show _ = (C.ΛB.symm (C.ΛB (C.G.proj (show C.G.T from q)))).2 e
        rw [C.ΛB.symm_apply_apply]
      have hℓh : ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (fun v : C.B => ℓ v.1) :=
        ℓ.contDiff.contMDiff.comp contMDiff_subtype_val
      have hP : C.proj (C.P0 y) = C.b0 := C.proj_ν C.b0 _
      have h := mfderiv_comp (C.P0 y) ((hℓh (C.proj (C.P0 y))).mdifferentiableAt le_top)
        ((C.hol_proj (C.P0 y)).mdifferentiableAt le_top)
      have h' := DFunLike.congr_fun h (V y)
      have hv : (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
          C.proj (C.P0 y) (V y)) = v := hproj (C.L0 y)
      unfold Dv
      rw [es]
      refine h'.trans ?_
      show (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun v : C.B => ℓ v.1)
        (C.proj (C.P0 y)) (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) C.proj (C.P0 y)
          (V y))) = δ
      rw [hP] at hv ⊢
      exact (congrArg (fun z : BaseModel g n => (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
        (fun v : C.B => ℓ v.1) C.b0 z)) hv).trans (C.mfderiv_base ℓ v)
    have hσ0 : C.σ C.b0 e = 0 := by rw [C.σ_b0]; rfl
    have hbr : ∀ β : Bool, C.br (e, β) ∈ disc C.S C.br C.ρ (e, β) := fun β =>
      (C.H.br_disc (e, β)).1
    have hu0 : ∀ β : Bool, nodeChart C.S (C.br (e, β)) (C.br (e, β)) = 0 := fun β =>
      (nodeChart_self C.S (C.H.mem _)).2
    have hcoord : ∀ β : Bool, ∀ y ∈ disc C.S C.br C.ρ (e, β),
        X (C.P0 y) = (if β then nodeChart C.S (C.br (e, β)) y else 0) ∧
        Y (C.P0 y) = (if β then 0 else nodeChart C.S (C.br (e, β)) y) := by
      intro β y hy
      have h := C.Bk_P0 (k := (e, β)) hy
      simp only [hX, hY]
      rw [h]
      cases β <;> simp [neckPt, plumbTotalFwd, hσ0]
    have hδ0 : δ = 0 := by
      have h := hXY true _ (hbr true)
      obtain ⟨h1, h2⟩ := hcoord true _ (hbr true)
      rw [h1, h2, hu0 true] at h
      simpa using h.symm
    -- the derivative of the transverse branch coordinate vanishes along the branch
    have htr : ∀ β : Bool, C.Dv (C.P0 (C.br (e, β))) (V (C.br (e, β)))
        (fun q => plumbTotalZ (!β) (C.Bk e q)) = 0 := by
      intro β
      set F : A.val.curve.N → ℂ := fun y => C.Dv (C.P0 y) (V y)
        (fun q => plumbTotalZ (!β) (C.Bk e q)) with hF
      have hcont : ContinuousAt F (C.br (e, β)) := by
        refine (han _ (C.br (e, β)) (C.br (e, β)) (mem_chart_source ℂ _)
          ⟨show Set C.T from (C.G.b e).target, C.open_b e, C.P0_mem_b (k := (e, β)) (hbr β),
            fun q hq => C.hol_Z (e, !β) hq⟩).1.continuousAt
      have hzero : ∀ y ∈ disc C.S C.br C.ρ (e, β), nodeChart C.S (C.br (e, β)) y ≠ 0 →
          F y = 0 := by
        intro y hy hne
        have h := hXY β y hy
        obtain ⟨h1, h2⟩ := hcoord β y hy
        rw [h1, h2, hδ0] at h
        cases β
        · exact (mul_eq_zero.1 (show nodeChart C.S (C.br (e, false)) y * F y = 0 by
            simpa [hF, hX, plumbTotalZ] using h)).resolve_left hne
        · exact (mul_eq_zero.1 (show nodeChart C.S (C.br (e, true)) y * F y = 0 by
            simpa [hF, hY, plumbTotalZ] using h)).resolve_left hne
      set k : Fin C.δ × Bool := (e, β) with hk
      have h0t : (0 : ℂ) ∈ (nodeChart C.S (C.br k)).target :=
        C.H.symm_mem k (by rw [norm_zero]; exact C.H.pos.le)
      have hc : ContinuousAt (fun z => F ((nodeChart C.S (C.br k)).symm z)) 0 := by
        have h1 := (nodeChart C.S (C.br k)).continuousAt_symm h0t
        refine ContinuousAt.comp (g := F) (f := fun z => (nodeChart C.S (C.br k)).symm z) ?_ h1
        beta_reduce
        rw [C.H.symm_zero k]
        exact hcont
      have h1 : Tendsto (fun z => F ((nodeChart C.S (C.br k)).symm z)) (𝓝[≠] 0)
          (𝓝 (F (C.br k))) := by
        have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
        rwa [C.H.symm_zero k] at h
      have h2 : Tendsto (fun z => F ((nodeChart C.S (C.br k)).symm z)) (𝓝[≠] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < C.ρ :=
          nhdsWithin_le_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖(0 : ℂ)‖ < C.ρ by rw [norm_zero]; exact C.H.pos))
        filter_upwards [hb, self_mem_nhdsWithin] with z hz hz0
        refine (hzero _ (C.H.symm_disc k hz).1 ?_).symm
        rw [(nodeChart C.S (C.br k)).right_inv (C.H.symm_mem k hz.le)]
        exact hz0
      exact tendsto_nhds_unique h1 h2
    refine ⟨hδ0, fun β => ?_⟩
    have hglue : C.νfib C.b0 (C.L0 (C.br (e, β))) = C.νfib C.b0 (C.L0 (C.br (e, !β))) := by
      refine Subtype.ext ?_
      show C.ν C.b0 (C.L0 (C.br (e, β))) = C.ν C.b0 (C.L0 (C.br (e, !β)))
      unfold L0
      rw [C.ν_br C.b0 hσ0, C.ν_br C.b0 hσ0]
    have hP : C.P0 (C.br (e, β)) = C.P0 (C.br (e, !β)) := congrArg Subtype.val hglue
    have hV : V (C.br (e, β)) = V (C.br (e, !β)) := hwell _ _ hglue
    have h := htr (!β)
    rw [Bool.not_not] at h
    rw [hP, hV]
    exact h
  -- the vector field
  let η : A.val.curve.N → ℂ := fun y =>
    if h : ∃ k, y ∈ disc C.S C.br C.ρ k then En h.choose y
    else if hs : ∃ i, y ∈ C.S.D i then Es hs.choose y else Eo y
  have ηn : ∀ k y, y ∈ disc C.S C.br C.ρ k → η y = En k y := by
    intro k y hy
    have h : ∃ k, y ∈ disc C.S C.br C.ρ k := ⟨k, hy⟩
    have hk : h.choose = k := C.H.uniq h.choose_spec hy
    show (if h : ∃ k, y ∈ disc C.S C.br C.ρ k then En h.choose y
      else if hs : ∃ i, y ∈ C.S.D i then Es hs.choose y else Eo y) = _
    rw [dif_pos h, hk]
  have hdiscO : ∀ k y, y ∈ disc C.S C.br C.ρ k → y ∈ C.S.O := fun k y hy => hy.1.2
  have ηs : ∀ i y, (∀ k, y ∉ half C.S C.br C.ρ k) → y ∈ C.S.D i → η y = Es i y := by
    intro i y hh hD
    by_cases h : ∃ k, y ∈ disc C.S C.br C.ρ k
    · obtain ⟨k, hk⟩ := h
      rw [ηn k y hk, hNO k y hk hh, hOS i y hh (hdiscO k y hk) hD]
    · have hs : ∃ i, y ∈ C.S.D i := ⟨i, hD⟩
      have hi : hs.choose = i := C.S.D_disjoint hs.choose_spec hD
      show (if h : ∃ k, y ∈ disc C.S C.br C.ρ k then En h.choose y
        else if hs : ∃ i, y ∈ C.S.D i then Es hs.choose y else Eo y) = _
      rw [dif_neg h, dif_pos hs, hi]
  have ηo : ∀ y, (∀ k, y ∉ half C.S C.br C.ρ k) → y ∈ C.S.O → η y = Eo y := by
    intro y hh hO
    by_cases h : ∃ k, y ∈ disc C.S C.br C.ρ k
    · obtain ⟨k, hk⟩ := h
      rw [ηn k y hk, hNO k y hk hh]
    · by_cases hs : ∃ i, y ∈ C.S.D i
      · obtain ⟨i, hi⟩ := hs
        rw [ηs i y hh hi, hOS i y hh hO hi]
      · show (if h : ∃ k, y ∈ disc C.S C.br C.ρ k then En h.choose y
          else if hs : ∃ i, y ∈ C.S.D i then Es hs.choose y else Eo y) = _
        rw [dif_neg h, dif_neg hs]
  -- the closed union of the half discs
  have hcl : IsClosed (⋃ k, half C.S C.br C.ρ k) := by
    refine isClosed_iUnion_of_finite fun k => ?_
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      ((nodeChart C.S (C.br k)).continuousOn_symm.mono fun z hz =>
        C.H.symm_mem k (le_trans (mem_closedBall_zero_iff.1 hz) (half_le_self C.H.pos.le)))).isClosed
  have hhalf : ∀ x, (∀ k, x ∉ disc C.S C.br C.ρ k) → x ∈ (⋃ k, half C.S C.br C.ρ k)ᶜ := by
    intro x hx h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hx k (C.H.half_disc k hk).1
  have hnothalf : ∀ y : A.val.curve.N, y ∈ (⋃ k, half C.S C.br C.ρ k)ᶜ →
      ∀ k, y ∉ half C.S C.br C.ρ k := fun y hy k h => hy (mem_iUnion.2 ⟨k, h⟩)
  refine ⟨w, fun h0 => ?_, η, fun x hx => ?_, fun i => ?_⟩
  · have h2 : (C.ΛB.symm v).2 = 0 := funext fun e => (hnode e).1
    have h3 : C.ΛB.symm v = 0 := Prod.ext h0 h2
    have h4 := congrArg C.ΛB h3
    rwa [C.ΛB.apply_symm_apply, map_zero] at h4
  · by_cases hxd : ∃ k, x ∈ disc C.S C.br C.ρ k
    · obtain ⟨k, hk⟩ := hxd
      refine ⟨fun z => C.Dv (C.P0 ((chartAt ℂ x).symm z)) (V ((chartAt ℂ x).symm z))
        (fun q => chartAt ℂ x (C.Gn k q)), ?_, ?_, ?_⟩
      · exact (han _ x x (mem_chart_source ℂ x) (Unode k x x hk (mem_chart_source ℂ x))).2
      · filter_upwards [eventually_symm_mem' x (mem_chart_source ℂ x) (disc_open C.S C.br C.ρ k) hk]
          with z hz
        have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz.1
        have h := LN k x _ hz.2 hy
        have hne := chartFactor_ne_zero' x hy
        rw [(chartAt ℂ x).right_inv hz.1] at h hne
        rw [ηn k _ hz.2, ← h, mul_div_cancel_right₀ _ hne]
      · intro hcase
        beta_reduce
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        rcases hcase with hb | ⟨j, hj⟩
        · obtain ⟨k', hk'⟩ := C.branch x hb
          have hkk : k' = k := C.H.uniq (by rw [← hk']; exact (C.H.br_disc k').1) hk
          have hxk : x = C.br (k.1, k.2) := by rw [← hk', hkk]
          have h0 := (hnode k.1).2 k.2
          rw [← hxk] at h0
          have hZ : C.Gn k (C.P0 x) = x := C.Gn_P0 hk
          have hZv : plumbTotalZ k.2 (C.Bk k.1 (C.P0 x)) = nodeChart C.S (C.br k) x := by
            rw [C.Bk_P0 hk, plumbTotalZ_fwd]
          set τ : ℂ → ℂ := fun z => chartAt ℂ x ((nodeChart C.S (C.br k)).symm z) with hτd
          have hτm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ
              (plumbTotalZ k.2 (C.Bk k.1 (C.P0 x))) := by
            have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := Fib C.S (C.t C.b0))
                (nodeChart C.S (C.br k)).symm (plumbTotalZ k.2 (C.Bk k.1 (C.P0 x))) :=
              (nodeChart_symm_hol C.S (C.t C.b0) (C.br k)).contMDiffAt
                ((nodeChart C.S (C.br k)).open_target.mem_nhds
                  (by rw [hZv]; exact (nodeChart C.S (C.br k)).map_source hk.1))
            have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (M' := A.val.curve.N)
                (fun z => (nodeChart C.S (C.br k)).symm z)
                (plumbTotalZ k.2 (C.Bk k.1 (C.P0 x))) :=
              ContMDiffAt.comp (M' := Fib C.S (C.t C.b0))
                (g := fun y : Fib C.S (C.t C.b0) => (show A.val.curve.N from y))
                (f := (nodeChart C.S (C.br k)).symm) _
                ((fib_id_hol C.S (C.t C.b0) C.t_b0).2 _) h1
            refine ContMDiffAt.comp (g := chartAt ℂ x)
              (f := fun z => (nodeChart C.S (C.br k)).symm z) _ ?_ h2
            refine (contMDiffOn_chart (x := x)).contMDiffAt ((chartAt ℂ x).open_source.mem_nhds ?_)
            beta_reduce
            rw [hZv, (nodeChart C.S (C.br k)).left_inv hk.1]
            exact mem_chart_source ℂ x
          have h := mfderiv_comp (C.P0 x) (hτm.mdifferentiableAt le_top)
            ((C.hol_Z k (C.P0_mem_b hk)).mdifferentiableAt le_top)
          have h' := DFunLike.congr_fun h (V x)
          refine h'.trans ?_
          have h0' : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ)
              (fun q => plumbTotalZ k.2 (C.Bk k.1 q)) (C.P0 x) (V x) = (0 : ℂ) := h0
          exact (congrArg (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) τ
            (plumbTotalZ k.2 (C.Bk k.1 (C.P0 x)))) h0').trans (map_zero _)
        · have h1 : x = C.q j := C.q_unique hj
          refine absurd ?_ (C.q_disc j k)
          rw [← h1]
          exact C.H.disc_sub k hk
    · have hxd' : ∀ k, x ∉ disc C.S C.br C.ρ k := fun k h => hxd ⟨k, h⟩
      have hxh := hhalf x hxd'
      by_cases hxO : x ∈ C.S.O
      · refine ⟨fun z => C.Dv (C.P0 ((chartAt ℂ x).symm z)) (V ((chartAt ℂ x).symm z))
          (fun q => chartAt ℂ x (C.A2 q)), ?_, ?_, ?_⟩
        · exact (han _ x x (mem_chart_source ℂ x)
            (Uout x x (hnothalf x hxh) hxO (mem_chart_source ℂ x))).2
        · filter_upwards [eventually_symm_mem' x (mem_chart_source ℂ x)
            (hcl.isOpen_compl.inter C.S.O_open) ⟨hxh, hxO⟩] with z hz
          have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz.1
          have h := LO x _ (hnothalf _ hz.2.1) hz.2.2 hy
          have hne := chartFactor_ne_zero' x hy
          rw [(chartAt ℂ x).right_inv hz.1] at h hne
          rw [ηo _ (hnothalf _ hz.2.1) hz.2.2, ← h, mul_div_cancel_right₀ _ hne]
        · intro hcase
          beta_reduce
          rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
          rcases hcase with hb | ⟨j, hj⟩
          · obtain ⟨k', hk'⟩ := C.branch x hb
            exact absurd (hk' ▸ (C.H.br_disc k').1) (hxd' k')
          · have h1 : x = C.q j := C.q_unique hj
            have hP : C.P0 x = C.F.mark j C.b0 := by
              rw [h1]
              exact (C.ν_mark C.b0 j).2
            have hV : V x = (show TotalModel g n from
                mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (C.F.mark j) C.b0 v) :=
              hmark j (C.L0 x) hP
            have hmd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (C.F.mark j)
                C.b0 := (C.hol_sect (C.q_O j) (C.q_half j) C.b0).mdifferentiableAt le_top
            obtain ⟨U, _, hyU, hφ⟩ := Uout x x (hnothalf x hxh) hxO (mem_chart_source ℂ x)
            have hφd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ)
                (fun q => chartAt ℂ x (C.A2 q)) (C.F.mark j C.b0) := by
              rw [← hP]
              exact (hφ _ hyU).mdifferentiableAt le_top
            have hc := mfderiv_comp C.b0 hφd hmd
            have hconst : (fun q => chartAt ℂ x (C.A2 q)) ∘ C.F.mark j =
                fun _ => chartAt ℂ x (C.q j) := by
              funext b
              have h := C.G.a.left_inv (C.sect_mem (C.q_half j) b)
              show chartAt ℂ x (C.A2 (C.sect (C.q j) b)) = _
              unfold A2 A1 sect
              rw [h]
            rw [hconst, mfderiv_const] at hc
            have h := DFunLike.congr_fun hc v
            unfold Dv
            rw [hV, hP]
            exact h.symm
      · have hxK : ∃ i, x ∈ C.S.K i := C.S.mem_K_of_not_mem_O hxO
        obtain ⟨i, hi⟩ := hxK
        have hxD : x ∈ C.S.D i := C.S.K_sub_D i hi
        have hxs : x ∈ (chartAt ℂ (C.S.p i)).source := hxD.1
        set c : ℂ := chartAt ℂ (C.S.p i) (C.S.p i) with hc
        have hne : chartAt ℂ (C.S.p i) x - c ≠ 0 := sub_ne_zero.mpr fun h =>
          hx i ((chartAt ℂ (C.S.p i)).injOn (mem_chart_source ℂ (C.S.p i)) hxs h.symm)
        set J : ℂ → ℂ := deriv (fun w => chartAt ℂ x ((chartAt ℂ (C.S.p i)).symm w)) with hJd
        set τ : ℂ → ℂ := fun z => chartAt ℂ (C.S.p i) ((chartAt ℂ x).symm z) with hτd
        refine ⟨fun z => J (τ z) * (Ds i ((chartAt ℂ x).symm z) + w i * (τ z - c)⁻¹), ?_, ?_, ?_⟩
        · have hτa : AnalyticAt ℂ τ (chartAt ℂ x x) :=
            analyticAt_transition' x (C.S.p i) (mem_chart_source ℂ x) hxs
          have hτx : τ (chartAt ℂ x x) = chartAt ℂ (C.S.p i) x := by
            show chartAt ℂ (C.S.p i) ((chartAt ℂ x).symm (chartAt ℂ x x)) = _
            rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
          have hJ : AnalyticAt ℂ J (τ (chartAt ℂ x x)) := by
            rw [hτx]
            exact ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp
              (analyticAt_transition' (C.S.p i) x hxs (mem_chart_source ℂ x)).fderiv
          have hDs : AnalyticAt ℂ (fun z => Ds i ((chartAt ℂ x).symm z)) (chartAt ℂ x x) :=
            (han _ x x (mem_chart_source ℂ x) (Usch i x (hnothalf x hxh) hxD)).2
          have hinv : AnalyticAt ℂ (fun z => (τ z - c)⁻¹) (chartAt ℂ x x) :=
            (hτa.sub analyticAt_const).inv (by
              show τ (chartAt ℂ x x) - c ≠ 0
              rw [hτx]; exact hne)
          exact (hJ.comp hτa).mul (hDs.add (analyticAt_const.mul hinv))
        · filter_upwards [eventually_symm_mem' x (mem_chart_source ℂ x)
            (hcl.isOpen_compl.inter (hDO i)) ⟨hxh, hxD⟩] with z hz
          have hy : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz.1
          have hys : (chartAt ℂ x).symm z ∈ (chartAt ℂ (C.S.p i)).source := hz.2.2.1
          have h := chartFactor_change' (C.S.p i) x hys hy
          have hnz := chartFactor_ne_zero' x hy
          rw [(chartAt ℂ x).right_inv hz.1] at h hnz
          rw [ηs i _ (hnothalf _ hz.2.1) hz.2.2, div_eq_iff hnz]
          show chartFactor A.val.curve.N (C.S.p i)
                (chartAt ℂ (C.S.p i) ((chartAt ℂ x).symm z)) *
              (Ds i ((chartAt ℂ x).symm z) + w i / C.S.uc i ((chartAt ℂ x).symm z)) =
            deriv (fun w => chartAt ℂ x ((chartAt ℂ (C.S.p i)).symm w))
                (chartAt ℂ (C.S.p i) ((chartAt ℂ x).symm z)) *
              (Ds i ((chartAt ℂ x).symm z) +
                w i * (chartAt ℂ (C.S.p i) ((chartAt ℂ x).symm z) - c)⁻¹) *
              chartFactor A.val.curve.N x z
          rw [h, C.S.uc_apply, div_eq_mul_inv]
          ring
        · rintro (hb | ⟨j, hj⟩)
          · obtain ⟨k', hk'⟩ := C.branch x hb
            exact absurd (hk' ▸ C.H.mem k') hxO
          · exact absurd (C.q_unique hj ▸ C.q_O j) hxO
  · have hpD : C.S.p i ∈ C.S.D i := by
      refine ⟨mem_chart_source ℂ _, ?_⟩
      rw [C.S.uc_apply, sub_self, norm_zero]
      exact C.S.pos
    have hpO : C.S.p i ∉ C.S.O := by
      intro h
      have h' := C.S.outer_norm h (mem_chart_source ℂ (C.S.p i))
      rw [C.S.uc_apply, sub_self, norm_zero] at h'
      linarith [C.S.pos]
    have hph : C.S.p i ∈ (⋃ k, half C.S C.br C.ρ k)ᶜ :=
      hhalf _ fun k h => hpO (hdiscO k _ h)
    refine ⟨fun z => Ds i ((chartAt ℂ (C.S.p i)).symm z), ?_, ?_⟩
    · exact (han _ (C.S.p i) (C.S.p i) (mem_chart_source ℂ _)
        (Usch i _ (hnothalf _ hph) hpD)).2
    · have hev := eventually_symm_mem' (C.S.p i) (mem_chart_source ℂ (C.S.p i))
        (hcl.isOpen_compl.inter (hDO i)) ⟨hph, hpD⟩
      filter_upwards [nhdsWithin_le_nhds hev] with z hz
      have hy : (chartAt ℂ (C.S.p i)).symm z ∈ (chartAt ℂ (C.S.p i)).source :=
        (chartAt ℂ (C.S.p i)).map_target hz.1
      have hnz := chartFactor_ne_zero' (C.S.p i) hy
      rw [(chartAt ℂ (C.S.p i)).right_inv hz.1] at hnz
      rw [ηs i _ (hnothalf _ hz.2.1) hz.2.2, div_eq_iff hnz]
      show chartFactor A.val.curve.N (C.S.p i)
            (chartAt ℂ (C.S.p i) ((chartAt ℂ (C.S.p i)).symm z)) *
          (Ds i ((chartAt ℂ (C.S.p i)).symm z) +
            w i / C.S.uc i ((chartAt ℂ (C.S.p i)).symm z)) =
        (w i / (z - chartAt ℂ (C.S.p i) (C.S.p i)) + Ds i ((chartAt ℂ (C.S.p i)).symm z)) *
          chartFactor A.val.curve.N (C.S.p i) z
      rw [C.S.uc_apply, (chartAt ℂ (C.S.p i)).right_inv hz.1]
      ring

end Cfg

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
