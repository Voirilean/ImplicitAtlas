import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.GraphLimit
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Energy

/-!
# The limit map is `J`-holomorphic

Away from the branches of the nodes the maps of the marked domains, read in a family of
holomorphic discs, have uniformly small energy by non-concentration, hence converge in the
holomorphic category.  At the branches the limit has finite energy, and the singularity is
removable.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

set_option maxHeartbeats 400000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

/-- The Cauchy–Riemann equation at a point of a surface. -/
def CRAt {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] (f : N → X) (z : N) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f z ∧ ∀ v : ℂ,
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (Complex.I * v) : E) =
      J.ac.endo (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z v)

theorem hol_apply {f : ℂ → X} {U : Set ℂ} (hf : HolomorphicOn J f U) {y : ℂ} (hy : y ∈ U)
    (v : ℂ) : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f y (Complex.I * v) : E) =
      J.ac.endo (f y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f y v) := by
  set L : ℂ →L[ℝ] E := show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f y with hL
  have h1 : (L Complex.I : TangentSpace 𝓘(ℝ, E) (f y)) =
      J.ac.endo (f y) (L 1 : TangentSpace 𝓘(ℝ, E) (f y)) := hf.2 y hy
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
  have hIv : Complex.I * v = v.re • Complex.I + (-v.im) • (1 : ℂ) := by
    apply Complex.ext <;> simp
  have e1 : L (Complex.I * v) = v.re • L Complex.I + (-v.im) • L 1 := by
    rw [hIv, L.map_add, L.map_smul, L.map_smul]
  have e2 : L v = v.re • L 1 + v.im • L Complex.I := by
    conv_lhs => rw [hv]
    rw [L.map_add, L.map_smul, L.map_smul]
  show (L (Complex.I * v) : TangentSpace 𝓘(ℝ, E) (f y)) = J.ac.endo (f y) (L v)
  rw [e1, e2, h1]
  set a : TangentSpace 𝓘(ℝ, E) (f y) := L 1 with ha
  change v.re • J.ac.endo (f y) a + (-v.im) • a =
    J.ac.endo (f y) (v.re • a + v.im • J.ac.endo (f y) a)
  rw [_root_.map_add, _root_.map_smul, _root_.map_smul, J.ac.sq, smul_neg, neg_smul]

section Surface

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]

theorem crAt_comp {f : ℂ → X} {U : Set ℂ} (hU : IsOpen U) (hf : HolomorphicOn J f U) {χ : N → ℂ}
    {p : N} (hχ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ p) (hp : χ p ∈ U) {g : N → X}
    (hg : g =ᶠ[𝓝 p] f ∘ χ) : CRAt J g p := by
  have hfat : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f (χ p) := hf.1.contMDiffAt (hU.mem_nhds hp)
  have hχR : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ p := contMDiffAt_real hχ
  have hc := mfderiv_comp p (hfat.mdifferentiableAt (by simp)) (hχR.mdifferentiableAt (by simp))
  have e1 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ χ) p v : E) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (χ p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ p v) := by
    intro v
    rw [hc]
    rfl
  refine ⟨(hfat.comp p hχR).congr_of_eventuallyEq hg, fun v => ?_⟩
  have e2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ p (Complex.I * v) =
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ p v) : ℂ) :=
    mfderiv_real_I (hχ.mdifferentiableAt le_top) v
  rw [hg.mfderiv_eq, hg.eq_of_nhds]
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ χ) p (Complex.I * v) : E) =
    J.ac.endo (f (χ p)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ χ) p v)
  rw [e1, e1, e2]
  exact hol_apply J hf hp _

theorem crAt_comp_surface {N' : Type*} [TopologicalSpace N'] [ChartedSpace ℂ N'] {g : N → X}
    {τ : N' → N} {y : N'} (hg : CRAt J g (τ y)) (hτ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ y) :
    CRAt J (g ∘ τ) y := by
  have hτR : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ τ y := contMDiffAt_real hτ
  have hc := mfderiv_comp y (hg.1.mdifferentiableAt (by simp)) (hτR.mdifferentiableAt (by simp))
  have e1 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ τ) y v : E) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g (τ y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ y v) := by
    intro v
    rw [hc]
    rfl
  refine ⟨hg.1.comp y hτR, fun v => ?_⟩
  have e2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ y (Complex.I * v) =
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ y v) : ℂ) :=
    mfderiv_real_I (hτ.mdifferentiableAt le_top) v
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ τ) y (Complex.I * v) : E) =
    J.ac.endo (g (τ y)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (g ∘ τ) y v)
  rw [e1, e1, e2]
  exact hg.2 _

theorem holomorphicOn_of_crAt {f : ℂ → X} {U : Set ℂ} (h : ∀ w ∈ U, CRAt J f w) :
    HolomorphicOn J f U := by
  refine ⟨fun w hw => (h w hw).1.contMDiffWithinAt, fun w hw => ?_⟩
  have h2 := (h w hw).2 1
  rw [mul_one] at h2
  exact h2

theorem holomorphicOn_comp_at {g : N → X} {lam : ℂ → N} {U : Set ℂ} (hU : IsOpen U)
    (hlam : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam U) (hg : ∀ w ∈ U, CRAt J g (lam w)) :
    HolomorphicOn J (g ∘ lam) U :=
  holomorphicOn_of_crAt J fun w hw =>
    crAt_comp_surface J (hg w hw) (hlam.contMDiffAt (hU.mem_nhds hw))

end Surface

theorem holomorphicOn_congr {f v : ℂ → X} {U : Set ℂ} (hv : HolomorphicOn J v U) (hU : IsOpen U)
    (h : EqOn f v U) : HolomorphicOn J f U := by
  refine ⟨hv.1.congr h, fun w hw => ?_⟩
  have he : f =ᶠ[𝓝 w] v := h.eventuallyEq_of_mem (hU.mem_nhds hw)
  rw [he.mfderiv_eq, he.eq_of_nhds]
  exact hv.2 w hw

theorem localEnergy_congr {f v : ℂ → X} {U Q : Set ℂ} (hU : IsOpen U) (h : EqOn f v U)
    (hQ : MeasurableSet Q) (hQU : Q ⊆ U) : localEnergy J f Q = localEnergy J v Q := by
  refine setLIntegral_congr_fun hQ (ae_of_all _ fun w hw => ?_)
  show ENNReal.ofReal (energyDensity J f w) = ENNReal.ofReal (energyDensity J v w)
  rw [energyDensity_congr J (h.eventuallyEq_of_mem (hU.mem_nhds (hQU hw)))]

/-- Change of variables for the energy, for a map which is holomorphic on an open set. -/
theorem localEnergy_chart_open {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω N] {g : N → X} {O : Set N} (hO : IsOpen O) (hg : ∀ y ∈ O, CRAt J g y)
    {lam : ℂ → N} {U : Set ℂ} (hU : IsOpen U)
    (hlam : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam U) (hinj : InjOn lam U) (hlamO : MapsTo lam U O)
    (z : N) {Q : Set ℂ} (hQ : MeasurableSet Q) (hQU : Q ⊆ U ∩ lam ⁻¹' (chartAt ℂ z).source) :
    localEnergy J (g ∘ (chartAt ℂ z).symm) ((fun w => chartAt ℂ z (lam w)) '' Q) =
      localEnergy J (g ∘ lam) Q := by
  set c := chartAt ℂ z with hcdef
  let τ : ℂ → ℂ := fun w => c (lam w)
  have hτd : ∀ w ∈ Q, HasDerivAt τ (deriv τ w) w := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam w :=
      hlam.contMDiffAt (hU.mem_nhds (hQU hw).1)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c (lam w) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (hQU hw).2)
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ w := h2.comp w h1
    exact ((contMDiffAt_iff_contDiffAt.mp h3).differentiableAt le_top).hasDerivAt
  let T : Set ℂ := c.target ∩ c.symm ⁻¹' O
  have hT : IsOpen T := c.continuousOn_symm.isOpen_inter_preimage c.open_target hO
  have hF : HolomorphicOn J (g ∘ c.symm) T :=
    holomorphicOn_comp_at J hT (contMDiffOn_chart_symm.mono inter_subset_left)
      (fun w hw => hg _ hw.2)
  let L : ℂ → ℂ →L[ℝ] ℂ := fun w =>
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv τ w)).restrictScalars ℝ
  have hfd : ∀ w ∈ Q, HasFDerivWithinAt τ (L w) Q w := fun w hw =>
    ((hτd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinjQ : InjOn τ Q := by
    intro a ha b hb hab
    have h := c.injOn (hQU ha).2 (hQU hb).2 hab
    exact hinj (hQU ha).1 (hQU hb).1 h
  have hdet : ∀ w, |(L w).det| = Complex.normSq (deriv τ w) := by
    intro w
    have h : (L w).det = Complex.normSq (deriv τ w) := by
      have e : ((L w : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (deriv τ w) := by
        refine LinearMap.ext fun x => ?_
        show x • deriv τ w = deriv τ w * x
        rw [smul_eq_mul, mul_comm]
      unfold ContinuousLinearMap.det
      rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    rw [h, abs_of_nonneg (Complex.normSq_nonneg _)]
  unfold localEnergy
  rw [show (fun w => c (lam w)) '' Q = τ '' Q from rfl,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ hfd hinjQ]
  refine setLIntegral_congr_fun hQ (ae_of_all _ fun w hw => ?_)
  have hwt : τ w ∈ T := by
    refine ⟨c.map_source (hQU hw).2, ?_⟩
    show c.symm (c (lam w)) ∈ O
    rw [c.left_inv (hQU hw).2]
    exact hlamO (hQU hw).1
  have h1 := energyDensity_comp J (F := g ∘ c.symm) (hτd w hw)
    ((hF.1.contMDiffAt (hT.mem_nhds hwt)).mdifferentiableAt (by simp)) (hF.2 _ hwt)
  have h2 : energyDensity J ((g ∘ c.symm) ∘ τ) w = energyDensity J (g ∘ lam) w := by
    refine energyDensity_congr J ?_
    have ho : U ∩ lam ⁻¹' c.source ∈ 𝓝 w :=
      (hlam.continuousOn.isOpen_inter_preimage hU c.open_source).mem_nhds (hQU hw)
    filter_upwards [ho] with y hy
    show g (c.symm (c (lam y))) = g (lam y)
    rw [c.left_inv hy.2]
  rw [hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← h1, h2]

theorem eq_of_tendsto_diagonal [CompactSpace X] [T2Space X] {x : ℕ → X} {a b : X}
    (hx : Tendsto x atTop (𝓝 a))
    (h : ∀ N : Set (X × X), IsOpen N → Set.diagonal X ⊆ N → ∀ᶠ k in atTop, (x k, b) ∈ N) :
    a = b := by
  by_contra hne
  obtain ⟨U, W, hU, hW, hdU, hwW, hUW⟩ : SeparatedNhds (Set.diagonal X) {(a, b)} :=
    SeparatedNhds.of_isCompact_isCompact isClosed_diagonal.isCompact isCompact_singleton
      (Set.disjoint_singleton_right.2 fun h => hne h)
  have h1 : Tendsto (fun k => (x k, b)) atTop (𝓝 (a, b)) := hx.prod_mk_nhds tendsto_const_nhds
  have h2 : ∀ᶠ k in atTop, (x k, b) ∈ W := h1.eventually (hW.mem_nhds (hwW rfl))
  obtain ⟨k, hkW, hkU⟩ := (h2.and (h U hU hdU)).exists
  exact Set.disjoint_left.1 hUW hkU hkW

section Discs

variable {g m : ℕ} {P : CurvePatch g m} {b0 : P.B} (Dc : DiscChart P b0)

theorem DiscChart.injOn_lam {b : P.B} (hb : b ∈ Dc.V) :
    InjOn (Dc.lam b) (Metric.ball (0 : ℂ) Dc.r) := by
  intro z1 h1 z2 h2 h
  have e : Dc.ψ z1 b = Dc.ψ z2 b := by
    rw [← Dc.pt_lam b hb z1 h1, ← Dc.pt_lam b hb z2 h2, h]
  rw [← Dc.φ_ψ b hb z1 h1, ← Dc.φ_ψ b hb z2 h2, e]

theorem DiscChart.not_branch {b : P.B} (hb : b ∈ Dc.V) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) : Dc.lam b z ∉ (P.obj b).val.curve.branchPoints := by
  rintro ⟨w, hne, hw⟩
  have hpt : pt P b w = pt P b (Dc.lam b z) := by
    unfold pt
    rw [hw]
  have hW : pt P b (Dc.lam b z) ∈ Dc.W := by
    rw [Dc.pt_lam b hb z hz]
    exact Dc.mem_W b hb z hz
  have h1 := (Dc.eq_lam b hb (Dc.lam b z) hW).2
  have h2 := (Dc.eq_lam b hb w (hpt ▸ hW)).2
  rw [hpt] at h2
  exact hne (h1.symm.trans h2)

/-- Compact parts of two discs which are disjoint on the central fibre stay disjoint. -/
theorem eventually_disjoint_discs (Dc' : DiscChart P b0) {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b0)) {Q Q' : Set ℂ} (hQ : IsCompact Q) (hQ' : IsCompact Q')
    (hQr : Q ⊆ Metric.ball (0 : ℂ) Dc.r) (hQr' : Q' ⊆ Metric.ball (0 : ℂ) Dc'.r)
    (hd : Disjoint (Dc.lam b0 '' Q) (Dc'.lam b0 '' Q')) :
    ∀ᶠ k in atTop, Disjoint (Dc.lam (b k) '' Q) (Dc'.lam (b k) '' Q') := by
  by_contra hcon
  have h1 : ∀ᶠ k in atTop, b k ∈ Dc.V ∧ b k ∈ Dc'.V :=
    (hb.eventually (Dc.isOpen_V.mem_nhds Dc.mem_V)).and
      (hb.eventually (Dc'.isOpen_V.mem_nhds Dc'.mem_V))
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hcon).and_eventually h1)
  have h3 : ∀ k, ∃ z ∈ Q, ∃ z' ∈ Q', Dc.lam (b (φ k)) z = Dc'.lam (b (φ k)) z' := by
    intro k
    obtain ⟨w, ⟨z, hz, rfl⟩, ⟨z', hz', h⟩⟩ := Set.not_disjoint_iff.1 (h2 k).1
    exact ⟨z, hz, z', hz', h.symm⟩
  choose z hz z' hz' heq using h3
  obtain ⟨z0, hz0, σ, hσ, hz0t⟩ := hQ.tendsto_subseq hz
  obtain ⟨z0', hz0', σ', hσ', hz0t'⟩ := hQ'.tendsto_subseq (x := fun k => z' (σ k))
    (fun k => hz' (σ k))
  have hzt : Tendsto (fun k => z (σ (σ' k))) atTop (𝓝 z0) := hz0t.comp hσ'.tendsto_atTop
  have hbt : Tendsto (fun k => b (φ (σ (σ' k)))) atTop (𝓝 b0) :=
    hb.comp (hφ.tendsto_atTop.comp (hσ.tendsto_atTop.comp hσ'.tendsto_atTop))
  have c1 : Tendsto (fun k => Dc.ψ (z (σ (σ' k))) (b (φ (σ (σ' k))))) atTop (𝓝 (Dc.ψ z0 b0)) :=
    (Dc.cont.continuousAt ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds
      ⟨hQr hz0, Dc.mem_V⟩)).tendsto.comp (hzt.prod_mk_nhds hbt)
  have c2 : Tendsto (fun k => Dc'.ψ (z' (σ (σ' k))) (b (φ (σ (σ' k))))) atTop
      (𝓝 (Dc'.ψ z0' b0)) :=
    (Dc'.cont.continuousAt ((Metric.isOpen_ball.prod Dc'.isOpen_V).mem_nhds
      ⟨hQr' hz0', Dc'.mem_V⟩)).tendsto.comp (hz0t'.prod_mk_nhds hbt)
  haveI := P.geom.total_hausdorff
  have c3 : Dc.ψ z0 b0 = Dc'.ψ z0' b0 := by
    refine tendsto_nhds_unique c1 (c2.congr fun k => ?_)
    have hb1 := (h2 (σ (σ' k))).2
    rw [← Dc.pt_lam _ hb1.1 _ (hQr (hz _)), ← Dc'.pt_lam _ hb1.2 _ (hQr' (hz' _)), heq]
  have hW : pt P b0 (Dc'.lam b0 z0') ∈ Dc.W := by
    rw [Dc'.pt_lam b0 Dc'.mem_V z0' (hQr' hz0'), ← c3]
    exact Dc.mem_W b0 Dc.mem_V z0 (hQr hz0)
  have h4 := (Dc.eq_lam b0 Dc.mem_V _ hW).2
  rw [Dc'.pt_lam b0 Dc'.mem_V z0' (hQr' hz0'), ← c3,
    Dc.φ_ψ b0 Dc.mem_V z0 (hQr hz0)] at h4
  exact Set.disjoint_left.1 hd ⟨z0, hz0, h4⟩ ⟨z0', hz0', rfl⟩

end Discs

section Limit

variable {J} {β : H₂ X} {g n : ℕ} {D : GraphMetrics X} {a : ℕ → StableMap J β g n}
  {S : Bubbling.Marked D a} (G : GraphLimit D S)

/-- The limit map on the normalization of the central fibre. -/
def limMap : (G.P.obj G.b0).val.curve.N → X :=
  G.u ∘ G.e0.hom ∘ (G.P.obj G.b0).val.curve.ν

/-- The maps of the marked domains on their normalizations. -/
def domMap (k : ℕ) : (a (S.idx (G.ψ k))).domain.curve.N → X :=
  (a (S.idx (G.ψ k))).u ∘ (a (S.idx (G.ψ k))).domain.curve.ν

/-- A disc in the normalization of a marked domain. -/
def lamK (Dc : DiscChart G.P G.b0) (k : ℕ) : ℂ → (a (S.idx (G.ψ k))).domain.curve.N :=
  (fun w => (G.e k).lift w) ∘ Dc.lam (G.b k)

def discSeq (Dc : DiscChart G.P G.b0) (k : ℕ) : ℂ → X := domMap G k ∘ lamK G Dc k

def discLim (Dc : DiscChart G.P G.b0) : ℂ → X := limMap G ∘ Dc.lam G.b0

theorem continuous_limMap : Continuous (limMap G) :=
  G.cont.comp (G.e0.continuous_hom.comp (G.P.obj G.b0).val.curve.isQuotientMap.continuous)

theorem cr_domMap (k : ℕ) : CR J (a (S.idx (G.ψ k))).domain.curve.surface (domMap G k) :=
  cr_of_hol J (a (S.idx (G.ψ k))).hol

theorem contMDiffOn_lamK (Dc : DiscChart G.P G.b0) {k : ℕ} (hk : G.b k ∈ Dc.V) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lamK G Dc k) (Metric.ball (0 : ℂ) Dc.r) :=
  (G.e k).lift.contMDiff.comp_contMDiffOn (Dc.hol_lam (G.b k) hk)

theorem injOn_lamK (Dc : DiscChart G.P G.b0) {k : ℕ} (hk : G.b k ∈ Dc.V) :
    InjOn (lamK G Dc k) (Metric.ball (0 : ℂ) Dc.r) :=
  (G.e k).lift.injective.comp_injOn (Dc.injOn_lam hk)

theorem intoUniversal_lamK (Dc : DiscChart G.P G.b0) {k : ℕ} (hk : G.b k ∈ Dc.V) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) :
    intoUniversal (S.L (G.ψ k)).curve ((a (S.idx (G.ψ k))).domain.curve.ν (lamK G Dc k z)) =
      G.P.total (Dc.ψ z (G.b k)) := by
  have h : (a (S.idx (G.ψ k))).domain.curve.ν (lamK G Dc k z) =
      (G.e k).hom ((G.P.obj (G.b k)).val.curve.ν (Dc.lam (G.b k) z)) :=
    ((G.e k).hom_ν _).symm
  rw [h]
  refine (intoUniversal_iso (G.e k) _).trans ?_
  rw [← total_pt, Dc.pt_lam _ hk z hz]

theorem tendsto_discSeq (Dc : DiscChart G.P G.b0) {z : ℕ → ℂ} {z0 : ℂ}
    (hz : Tendsto z atTop (𝓝 z0)) (hz0 : z0 ∈ Metric.ball (0 : ℂ) Dc.r) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun k => discSeq G Dc (φ k) (z k)) atTop (𝓝 (discLim G Dc z0)) := by
  letI := D.curves.points g (n+S.ℓ)
  have h := tendsto_disc G.P G.total_cont Dc (G.b_tendsto.comp hφ) hz hz0
  rw [← intoUniversal_iso G.e0] at h
  refine (G.value_tendsto φ hφ (fun k => (G.e (φ k)).hom
      ((G.P.obj (G.b (φ k))).val.curve.ν (Dc.lam (G.b (φ k)) (z k))))
    (G.e0.hom ((G.P.obj G.b0).val.curve.ν (Dc.lam G.b0 z0)))
    (h.congr fun k => (intoUniversal_iso (G.e (φ k)) _).symm)).congr fun k => ?_
  exact congrArg (a (S.idx (G.ψ (φ k)))).u ((G.e (φ k)).hom_ν _)

theorem localEnergy_discSeq_surface (Dc : DiscChart G.P G.b0) {k : ℕ} (hbV : G.b k ∈ Dc.V)
    {Q : Set ℂ} (hQ : MeasurableSet Q) (hQr : Q ⊆ Metric.ball (0 : ℂ) Dc.r)
    {A : Set (a (S.idx (G.ψ k))).domain.curve.N} (hA : lamK G Dc k '' Q ⊆ A) :
    localEnergy J (discSeq G Dc k) Q ≤
      surfaceEnergy J (a (S.idx (G.ψ k))).domain.curve.surface (domMap G k) A := by
  unfold discSeq
  exact localEnergy_le_surfaceEnergy (S := (a (S.idx (G.ψ k))).domain.curve.surface) J
    (domMap G k) (cr_domMap G k) Metric.isOpen_ball
    (contMDiffOn_lamK G Dc hbV) (injOn_lamK G Dc hbV) hQ hQr hA

theorem localEnergy_discSeq_le (Dc : DiscChart G.P G.b0) {k : ℕ} (hbV : G.b k ∈ Dc.V)
    {z0 : ℂ} {ρ δ' : ℝ} (hρ0 : Metric.ball z0 ρ ⊆ Metric.ball (0 : ℂ) Dc.r)
    (hz0 : z0 ∈ Metric.ball z0 ρ) {η : ℝ≥0∞} :
    letI := D.curves.points g (n+S.ℓ)
    (∀ z ∈ Metric.ball z0 ρ,
      dist (G.P.total (Dc.ψ z (G.b k))) (G.P.total (Dc.ψ z0 (G.b k))) < δ') →
    (∀ z : (a (S.idx (G.ψ k))).domain.curve.C,
      surfaceEnergy J (a (S.idx (G.ψ k))).domain.curve.surface (domMap G k)
        {w : (a (S.idx (G.ψ k))).domain.curve.N |
          dist (intoUniversal (S.L (G.ψ k)).curve ((a (S.idx (G.ψ k))).domain.curve.ν w))
            (intoUniversal (S.L (G.ψ k)).curve z) < δ'} ≤ η) →
    localEnergy J (discSeq G Dc k) (Metric.ball z0 ρ) ≤ η := by
  letI := D.curves.points g (n+S.ℓ)
  intro hdist hS
  have himage : lamK G Dc k '' Metric.ball z0 ρ ⊆
      {w : (a (S.idx (G.ψ k))).domain.curve.N |
        dist (intoUniversal (S.L (G.ψ k)).curve ((a (S.idx (G.ψ k))).domain.curve.ν w))
          (intoUniversal (S.L (G.ψ k)).curve
            ((a (S.idx (G.ψ k))).domain.curve.ν (lamK G Dc k z0))) < δ'} := by
    rintro _ ⟨y, hy, rfl⟩
    show dist _ _ < δ'
    rw [intoUniversal_lamK G Dc hbV (hρ0 hy), intoUniversal_lamK G Dc hbV (hρ0 hz0)]
    exact hdist y hy
  have h1 := localEnergy_discSeq_surface G Dc hbV measurableSet_ball hρ0 himage
  exact le_trans h1 (hS _)

/-- Away from the nodes the limit is holomorphic on discs, with convergence of energy. -/
theorem disc_holomorphic (hJ : LocalFacts J) (hNC : S.NoConcentration)
    (Dc : DiscChart G.P G.b0) {z0 : ℂ} (hz0 : z0 ∈ Metric.ball (0 : ℂ) Dc.r) :
    ∃ σ : ℝ, 0 < σ ∧ Metric.ball z0 σ ⊆ Metric.ball (0 : ℂ) Dc.r ∧
      HolomorphicOn J (discLim G Dc) (Metric.ball z0 σ) ∧
      ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball z0 σ →
        Tendsto (fun k => localEnergy J (discSeq G Dc k) Q) atTop
          (𝓝 (localEnergy J (discLim G Dc) Q)) := by
  haveI := M.compact
  haveI := M.hausdorff
  obtain ⟨δ, C, hδ, hC, hmv⟩ := hJ.meanValue
  obtain ⟨δ', hδ', hev⟩ := hNC (ENNReal.ofReal δ) (by simpa using hδ)
  letI := D.curves.points g (n+S.ℓ)
  have hcont : ContinuousAt (fun q : ℂ × G.P.B => G.P.total (Dc.ψ q.1 q.2)) (z0, G.b0) :=
    G.total_cont.continuousAt.comp (Dc.cont.continuousAt
      ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨hz0, Dc.mem_V⟩))
  have hnear : ∀ᶠ q in 𝓝 (z0, G.b0),
      dist (G.P.total (Dc.ψ q.1 q.2)) (G.P.total (Dc.ψ z0 G.b0)) < δ'/2 ∧
        q.1 ∈ Metric.ball (0 : ℂ) Dc.r ∧ q.2 ∈ Dc.V := by
    refine (Metric.tendsto_nhds.1 hcont (δ'/2) (by positivity)).and ?_
    exact (Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨hz0, Dc.mem_V⟩
  rw [nhds_prod_eq, eventually_prod_iff] at hnear
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hnear
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpa
  set σ := ρ/2 with hσdef
  have hσ : 0 < σ := by positivity
  have hρ0 : Metric.ball z0 ρ ⊆ Metric.ball (0 : ℂ) Dc.r := fun z hz =>
    (hpab (hball z hz) hpb.self_of_nhds).2.1
  have hσρ : Metric.ball z0 σ ⊆ Metric.ball z0 ρ := Metric.ball_subset_ball (by linarith)
  have hgood : ∀ᶠ k in atTop, G.b k ∈ Dc.V ∧ ∀ z ∈ Metric.ball z0 σ,
      energyDensity J (discSeq G Dc k) z ≤ C * δ / σ ^ 2 := by
    have h1 : ∀ᶠ k in atTop, pb (G.b k) := G.b_tendsto.eventually hpb
    have h2 := G.ψmono.tendsto_atTop.eventually hev
    filter_upwards [h1, h2] with k hk hk2
    have hbV : G.b k ∈ Dc.V := (hpab (hball z0 (Metric.mem_ball_self hρ)) hk).2.2
    refine ⟨hbV, fun z hz => ?_⟩
    have hlam := contMDiffOn_lamK G Dc hbV
    have hdist : ∀ z ∈ Metric.ball z0 ρ,
        dist (G.P.total (Dc.ψ z (G.b k))) (G.P.total (Dc.ψ z0 (G.b k))) < δ' := by
      intro z hz
      have e1 := (hpab (hball z hz) hk).1
      have e2 := (hpab (hball z0 (Metric.mem_ball_self hρ)) hk).1
      have := dist_triangle_right (G.P.total (Dc.ψ z (G.b k))) (G.P.total (Dc.ψ z0 (G.b k)))
        (G.P.total (Dc.ψ z0 G.b0))
      linarith
    have hE : localEnergy J (discSeq G Dc k) (Metric.ball z0 ρ) ≤ ENNReal.ofReal δ :=
      localEnergy_discSeq_le G Dc hbV hρ0 (Metric.mem_ball_self hρ) hdist
        (fun z => by unfold domMap; exact hk2 z)
    have hsub : Metric.ball z σ ⊆ Metric.ball z0 ρ := by
      intro y hy
      rw [Metric.mem_ball] at hy hz ⊢
      have := dist_triangle y z z0
      linarith
    have hE2 : localEnergy J (discSeq G Dc k) (Metric.ball z σ) ≤ ENNReal.ofReal δ :=
      le_trans (lintegral_mono_set hsub) hE
    have hholo : HolomorphicOn J (discSeq G Dc k) (Metric.ball z σ) :=
      holomorphicOn_comp J (cr_domMap G k) Metric.isOpen_ball (hlam.mono (hsub.trans hρ0))
    refine le_trans (hmv _ z σ hσ hholo hE2) ?_
    have h3 : (localEnergy J (discSeq G Dc k) (Metric.ball z σ)).toReal ≤ δ :=
      ENNReal.toReal_le_of_le_ofReal hδ.le hE2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC.le) (sq_nonneg _)
  have hsubseq : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : ℂ → X, HolomorphicOn J v (Metric.ball z0 σ) ∧
        EqOn (discLim G Dc) v (Metric.ball z0 σ) ∧
        ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball z0 σ →
          Tendsto (fun k => localEnergy J (discSeq G Dc (ns (φ k))) Q) atTop
            (𝓝 (localEnergy J v Q)) := by
    intro ns hns
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hns.eventually hgood)
    have hK' : ∀ k, G.b (ns (k+K)) ∈ Dc.V ∧ ∀ z ∈ Metric.ball z0 σ,
        energyDensity J (discSeq G Dc (ns (k+K))) z ≤ C * δ / σ ^ 2 :=
      fun k => hK _ (Nat.le_add_left _ _)
    obtain ⟨φ, v, hφ, hv, huni, hen⟩ := hJ.compactness (Metric.ball z0 σ) Metric.isOpen_ball
      (fun k => discSeq G Dc (ns (k+K))) (C * δ / σ ^ 2)
      (fun k => holomorphicOn_comp J (cr_domMap G _) Metric.isOpen_ball
        ((contMDiffOn_lamK G Dc (hK' k).1).mono (hσρ.trans hρ0)))
      (fun k => (hK' k).2)
    refine ⟨fun k => φ k + K, fun i j h => Nat.add_lt_add_right (hφ h) K, v, hv, fun z hz => ?_,
      hen⟩
    have h1 : Tendsto (fun k => discSeq G Dc (ns (φ k + K)) z) atTop (𝓝 (discLim G Dc z)) :=
      tendsto_discSeq G Dc (z := fun _ => z) tendsto_const_nhds ((hσρ.trans hρ0) hz)
        (hns.comp ((tendsto_add_atTop_nat K).comp hφ.tendsto_atTop))
    refine eq_of_tendsto_diagonal h1 fun N hN hdN => ?_
    filter_upwards [huni {z} isCompact_singleton (singleton_subset_iff.2 hz) N hN hdN] with k hk
    exact hk z rfl
  refine ⟨σ, hσ, hσρ.trans hρ0, ?_, fun Q hQ hQσ => ?_⟩
  · obtain ⟨-, -, v, hv, heq, -⟩ := hsubseq id tendsto_id
    exact holomorphicOn_congr J hv Metric.isOpen_ball heq
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ, -, v, -, heq, hen⟩ := hsubseq ns hns
    refine ⟨φ, ?_⟩
    rw [localEnergy_congr J Metric.isOpen_ball heq hQ.isClosed.measurableSet hQσ]
    exact hen Q hQ hQσ

theorem isOpen_nonBranch (A : NodalCurve) : IsOpen (A.branchPointsᶜ) :=
  A.branchPoints_finite.isClosed.isOpen_compl

theorem crAt_of_not_branch (hJ : LocalFacts J) (hNC : S.NoConcentration)
    {p : (G.P.obj G.b0).val.curve.N} (hp : p ∉ (G.P.obj G.b0).val.curve.branchPoints) :
    CRAt J (limMap G) p := by
  obtain ⟨Dc, -, hlam⟩ := exists_discChart G.P G.hol G.b0 p hp univ isOpen_univ (mem_univ _)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dc.r := Metric.mem_ball_self Dc.pos
  obtain ⟨σ, hσ, -, hholo, -⟩ := disc_holomorphic G hJ hNC Dc h0
  have hpt : pt G.P G.b0 p = Dc.ψ 0 G.b0 := by
    rw [← Dc.pt_lam G.b0 Dc.mem_V 0 h0, hlam]
  have hpW : pt G.P G.b0 p ∈ Dc.W := hpt ▸ Dc.mem_W G.b0 Dc.mem_V 0 h0
  have hWo : IsOpen (pt G.P G.b0 ⁻¹' Dc.W) := Dc.isOpen_W.preimage (continuous_pt G.P G.b0)
  have hχ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => Dc.φ (pt G.P G.b0 w)) p :=
    (Dc.hol_inv G.b0 Dc.mem_V).contMDiffAt (hWo.mem_nhds hpW)
  have hχ0 : Dc.φ (pt G.P G.b0 p) = 0 := by rw [hpt, Dc.φ_ψ G.b0 Dc.mem_V 0 h0]
  refine crAt_comp J Metric.isOpen_ball hholo hχ (hχ0 ▸ Metric.mem_ball_self hσ) ?_
  filter_upwards [hWo.mem_nhds hpW] with w hw
  show limMap G w = limMap G (Dc.lam G.b0 (Dc.φ (pt G.P G.b0 w)))
  rw [(Dc.eq_lam G.b0 Dc.mem_V w hw).2]

theorem nonempty_discChart : Nonempty (DiscChart G.P G.b0) := by
  haveI := (G.P.obj G.b0).val.curve.connected
  obtain ⟨_, p, hp, -⟩ := (dense_nonBranch (G.P.obj G.b0).val.curve).nonempty
  obtain ⟨Dc, -⟩ := exists_discChart G.P G.hol G.b0 p hp univ isOpen_univ (mem_univ _)
  exact ⟨Dc⟩

/-- The energy of the limit in a chart, away from the nodes, is bounded by the energy of the
maps. -/
theorem localEnergy_limMap_le (hJ : LocalFacts J) (hNC : S.NoConcentration) {Ctot : ℝ≥0∞}
    (hCtot : Ctot ≠ ⊤)
    (hbound : ∀ k, surfaceEnergy J (a (S.idx (G.ψ k))).domain.curve.surface (domMap G k) univ ≤
      Ctot)
    (p : (G.P.obj G.b0).val.curve.N) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ (chartAt ℂ p).target)
    (hKb : ∀ y ∈ K, (chartAt ℂ p).symm y ∉ (G.P.obj G.b0).val.curve.branchPoints) :
    localEnergy J (limMap G ∘ (chartAt ℂ p).symm) K ≤ Ctot := by
  classical
  set c := chartAt ℂ p with hc
  set h : ℂ → X := limMap G ∘ c.symm with hhdef
  have h0 : ∀ Dc : DiscChart G.P G.b0, (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dc.r :=
    fun Dc => Metric.mem_ball_self Dc.pos
  have hex : ∀ y ∈ K, ∃ (Dc : DiscChart G.P G.b0) (σ : ℝ), 0 < σ ∧
      Metric.ball (0 : ℂ) σ ⊆ Metric.ball (0 : ℂ) Dc.r ∧
      (∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) σ →
        Tendsto (fun k => localEnergy J (discSeq G Dc k) Q) atTop
          (𝓝 (localEnergy J (discLim G Dc) Q))) ∧
      Dc.lam G.b0 0 = c.symm y := by
    intro y hy
    obtain ⟨Dc, -, hlam⟩ := exists_discChart G.P G.hol G.b0 (c.symm y) (hKb y hy) univ
      isOpen_univ (mem_univ _)
    obtain ⟨σ, hσ, hsub, -, hen⟩ := disc_holomorphic G hJ hNC Dc (h0 Dc)
    exact ⟨Dc, σ, hσ, hsub, hen, hlam⟩
  haveI := nonempty_discChart G
  choose! Dc σ hσ hsub hen hlam using hex
  let χ : ℂ → (G.P.obj G.b0).val.curve.N → ℂ := fun y w => (Dc y).φ (pt G.P G.b0 w)
  let O : ℂ → Set (G.P.obj G.b0).val.curve.N := fun y =>
    pt G.P G.b0 ⁻¹' (Dc y).W ∩ χ y ⁻¹' Metric.ball (0 : ℂ) (σ y / 2)
  have hWo : ∀ y, IsOpen (pt G.P G.b0 ⁻¹' (Dc y).W) := fun y =>
    (Dc y).isOpen_W.preimage (continuous_pt G.P G.b0)
  have hχc : ∀ y, ContinuousOn (χ y) (pt G.P G.b0 ⁻¹' (Dc y).W) := fun y =>
    ((Dc y).hol_inv G.b0 (Dc y).mem_V).continuousOn
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    (hχc y).isOpen_inter_preimage (hWo y) Metric.isOpen_ball
  let Ω : ℂ → Set ℂ := fun y => c.target ∩ c.symm ⁻¹' O y
  have hΩo : ∀ y, IsOpen (Ω y) := fun y =>
    c.continuousOn_symm.isOpen_inter_preimage c.open_target (hOo y)
  have hhalf : ∀ y ∈ K, Metric.ball (0 : ℂ) (σ y / 2) ⊆ Metric.ball (0 : ℂ) (σ y) :=
    fun y hy => Metric.ball_subset_ball (by linarith [hσ y hy])
  have hclosed : ∀ y ∈ K, Metric.closedBall (0 : ℂ) (σ y / 2) ⊆ Metric.ball (0 : ℂ) (σ y) :=
    fun y hy => Metric.closedBall_subset_ball (by linarith [hσ y hy])
  have hself : ∀ y ∈ K, y ∈ Ω y := by
    intro y hy
    have hpt : pt G.P G.b0 (c.symm y) = (Dc y).ψ 0 G.b0 := by
      rw [← (Dc y).pt_lam G.b0 (Dc y).mem_V 0 (h0 _), hlam y hy]
    refine ⟨hKt hy, ?_, ?_⟩
    · rw [mem_preimage, hpt]
      exact (Dc y).mem_W G.b0 (Dc y).mem_V 0 (h0 _)
    show (Dc y).φ (pt G.P G.b0 (c.symm y)) ∈ Metric.ball (0 : ℂ) (σ y / 2)
    rw [hpt, (Dc y).φ_ψ G.b0 (Dc y).mem_V 0 (h0 _)]
    exact Metric.mem_ball_self (by linarith [hσ y hy])
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover Ω (fun y hy => (hΩo y).mem_nhds (hself y hy))
  -- the energy of a subset of one of the pieces
  have hchange : ∀ y ∈ t, ∀ F : Set ℂ, IsCompact F → F ⊆ Ω y →
      ∃ Q : Set ℂ, IsCompact Q ∧ Q ⊆ Metric.ball (0 : ℂ) (σ y / 2) ∧
        (Dc y).lam G.b0 '' Q = c.symm '' F ∧
        localEnergy J h F = localEnergy J (discLim G (Dc y)) Q := by
    intro y hy F hF hFΩ
    have hyK := htK y hy
    let τ : ℂ → ℂ := fun w => χ y (c.symm w)
    have hτc : ContinuousOn τ F := by
      refine (hχc y).comp (c.continuousOn_symm.mono fun w hw => (hFΩ hw).1) fun w hw => ?_
      exact (hFΩ hw).2.1
    have hlamτ : ∀ w ∈ F, (Dc y).lam G.b0 (τ w) = c.symm w := fun w hw =>
      ((Dc y).eq_lam G.b0 (Dc y).mem_V _ (hFΩ hw).2.1).2
    have hQsub : τ '' F ⊆ Metric.ball (0 : ℂ) (σ y / 2) := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hFΩ hw).2.2
    have himg : (Dc y).lam G.b0 '' (τ '' F) = c.symm '' F := by
      rw [image_image]
      exact image_congr hlamτ
    have hrsub : τ '' F ⊆ Metric.ball (0 : ℂ) (Dc y).r :=
      hQsub.trans ((hhalf y hyK).trans (hsub y hyK))
    have himg2 : (fun w => c ((Dc y).lam G.b0 w)) '' (τ '' F) = F := by
      rw [image_image]
      refine (image_congr fun w hw => ?_).trans (image_id F)
      show c ((Dc y).lam G.b0 (τ w)) = w
      rw [hlamτ w hw, c.right_inv (hFΩ hw).1]
    refine ⟨τ '' F, hF.image_of_continuousOn hτc, hQsub, himg, ?_⟩
    have hch := localEnergy_chart_open J (g := limMap G) (O := _)
      (isOpen_nonBranch (G.P.obj G.b0).val.curve)
      (fun w hw => crAt_of_not_branch G hJ hNC hw) Metric.isOpen_ball
      ((Dc y).hol_lam G.b0 (Dc y).mem_V) ((Dc y).injOn_lam (Dc y).mem_V)
      (fun w hw => (Dc y).not_branch (Dc y).mem_V hw) p
      (Q := τ '' F) (hF.image_of_continuousOn hτc).isClosed.measurableSet (fun w hw => by
        refine ⟨hrsub hw, ?_⟩
        obtain ⟨x, hx, rfl⟩ := hw
        show (Dc y).lam G.b0 (τ x) ∈ c.source
        rw [hlamτ x hx]
        exact c.map_target (hFΩ hx).1)
    rw [← hc, himg2] at hch
    exact hch
  have hfin : ∀ y ∈ t, ∀ A : Set ℂ, A ⊆ K ∩ Ω y → localEnergy J h A ≠ ⊤ := by
    intro y hy A hA
    have hyK := htK y hy
    have hQc : IsCompact (Metric.closedBall (0 : ℂ) (σ y / 2)) := isCompact_closedBall _ _
    have hQr : Metric.closedBall (0 : ℂ) (σ y / 2) ⊆ Metric.ball (0 : ℂ) (Dc y).r :=
      (hclosed y hyK).trans (hsub y hyK)
    have hAsub : A ⊆ (fun w => c ((Dc y).lam G.b0 w)) '' Metric.closedBall (0 : ℂ) (σ y / 2) := by
      intro w hw
      have hwΩ := (hA hw).2
      refine ⟨χ y (c.symm w), Metric.ball_subset_closedBall hwΩ.2.2, ?_⟩
      show c ((Dc y).lam G.b0 (χ y (c.symm w))) = w
      rw [((Dc y).eq_lam G.b0 (Dc y).mem_V _ hwΩ.2.1).2, c.right_inv hwΩ.1]
    -- restrict to the points of the disc which lie in the chart
    let Q : Set ℂ := Metric.closedBall (0 : ℂ) (σ y / 2) ∩
      (fun w => (Dc y).lam G.b0 w) ⁻¹' c.source
    have hAQ : A ⊆ (fun w => c ((Dc y).lam G.b0 w)) '' Q := by
      intro w hw
      have hwΩ := (hA hw).2
      refine ⟨χ y (c.symm w), ⟨Metric.ball_subset_closedBall hwΩ.2.2, ?_⟩, ?_⟩
      · show (Dc y).lam G.b0 (χ y (c.symm w)) ∈ c.source
        rw [((Dc y).eq_lam G.b0 (Dc y).mem_V _ hwΩ.2.1).2]
        exact c.map_target hwΩ.1
      · show c ((Dc y).lam G.b0 (χ y (c.symm w))) = w
        rw [((Dc y).eq_lam G.b0 (Dc y).mem_V _ hwΩ.2.1).2, c.right_inv hwΩ.1]
    have hQm : MeasurableSet Q := by
      have hlc : ContinuousOn (fun w => (Dc y).lam G.b0 w) (Metric.ball (0 : ℂ) (Dc y).r) :=
        ((Dc y).hol_lam G.b0 (Dc y).mem_V).continuousOn
      have hm := (measurableSet_inter_preimage (τ := fun w => c ((Dc y).lam G.b0 w))
        (U := Metric.ball (0 : ℂ) (Dc y).r ∩ (fun w => (Dc y).lam G.b0 w) ⁻¹' c.source)
        (V := univ) (hlc.isOpen_inter_preimage Metric.isOpen_ball c.open_source)
        (c.continuousOn.comp (hlc.mono inter_subset_left) fun w hw => hw.2) MeasurableSet.univ)
      rw [preimage_univ, inter_univ] at hm
      have e : Q = Metric.closedBall (0 : ℂ) (σ y / 2) ∩
          (Metric.ball (0 : ℂ) (Dc y).r ∩ (fun w => (Dc y).lam G.b0 w) ⁻¹' c.source) := by
        ext w
        exact ⟨fun hw => ⟨hw.1, hQr hw.1, hw.2⟩, fun hw => ⟨hw.1, hw.2.2⟩⟩
      rw [e]
      exact measurableSet_closedBall.inter hm
    have hch := localEnergy_chart_open J (g := limMap G) (O := _)
      (isOpen_nonBranch (G.P.obj G.b0).val.curve)
      (fun w hw => crAt_of_not_branch G hJ hNC hw) Metric.isOpen_ball
      ((Dc y).hol_lam G.b0 (Dc y).mem_V) ((Dc y).injOn_lam (Dc y).mem_V)
      (fun w hw => (Dc y).not_branch (Dc y).mem_V hw) p (Q := Q) hQm
      (fun w hw => ⟨hQr hw.1, hw.2⟩)
    rw [← hc] at hch
    have h1 : localEnergy J h A ≤ localEnergy J (discLim G (Dc y))
        (Metric.closedBall (0 : ℂ) (σ y / 2)) :=
      le_trans (lintegral_mono_set hAQ) (le_trans hch.le (lintegral_mono_set inter_subset_left))
    have h2 : localEnergy J (discLim G (Dc y)) (Metric.closedBall (0 : ℂ) (σ y / 2)) ≤ Ctot := by
      refine le_of_tendsto (hen y hyK _ hQc (hclosed y hyK)) ?_
      have hbV : ∀ᶠ k in atTop, G.b k ∈ (Dc y).V :=
        G.b_tendsto.eventually ((Dc y).isOpen_V.mem_nhds (Dc y).mem_V)
      filter_upwards [hbV] with k hk
      have h1 := localEnergy_discSeq_surface G (Dc y) hk measurableSet_closedBall hQr
        (subset_univ (lamK G (Dc y) k '' Metric.closedBall (0 : ℂ) (σ y / 2)))
      exact le_trans h1 (hbound k)
    exact ne_top_of_le_ne_top hCtot (h1.trans h2)
  -- disjoint measurable pieces
  let rk : ℂ → ℕ := fun y => t.toList.indexOf y
  let Ep : ℂ → Set ℂ := fun y => (K ∩ Ω y) \ ⋃ y' ∈ t.filter (fun y' => rk y' < rk y), Ω y'
  have hEm : ∀ y, MeasurableSet (Ep y) := fun y =>
    (hK.isClosed.measurableSet.inter (hΩo y).measurableSet).diff
      (Finset.measurableSet_biUnion _ fun y' _ => (hΩo y').measurableSet)
  have hEd : ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' → Disjoint (Ep y) (Ep y') := by
    intro y hy y' hy' hne
    have hr : rk y ≠ rk y' := by
      intro h
      exact hne ((List.indexOf_inj (Finset.mem_toList.2 hy) (Finset.mem_toList.2 hy')).1 h)
    have key : ∀ y y', y ∈ t → rk y < rk y' → Disjoint (Ep y) (Ep y') := by
      intro y y' hy h
      rw [Set.disjoint_left]
      intro w hwa hwb
      exact hwb.2 (mem_biUnion (Finset.mem_filter.2 ⟨hy, h⟩) hwa.1.2)
    rcases lt_or_gt_of_ne hr with h | h
    · exact key y y' hy h
    · exact (key y' y hy' h).symm
  have hcover : K ⊆ ⋃ y ∈ t, Ep y := by
    intro w hw
    have hex : ∃ y ∈ t.filter (fun y => w ∈ Ω y), ∀ y' ∈ t.filter (fun y => w ∈ Ω y),
        rk y ≤ rk y' := by
      refine Finset.exists_min_image _ rk ?_
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (ht hw)
      exact ⟨y, Finset.mem_filter.2 ⟨hy, hwy⟩⟩
    obtain ⟨y, hy, hmin⟩ := hex
    rw [Finset.mem_filter] at hy
    refine mem_iUnion₂.2 ⟨y, hy.1, ⟨hw, hy.2⟩, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro y' hy' hwy'
    rw [Finset.mem_filter] at hy'
    have := hmin y' (Finset.mem_filter.2 ⟨hy'.1, hwy'⟩)
    omega
  have hsum : ∑ y ∈ t, localEnergy J h (Ep y) ≤ Ctot := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : ((ε : ℝ≥0∞) / (t.card + 1)) ≠ 0 := by
      refine ENNReal.div_ne_zero.2 ⟨by simpa using hε.ne', ?_⟩
      exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
    have happrox : ∀ y ∈ t, ∃ F : Set ℂ, F ⊆ Ep y ∧ IsCompact F ∧
        localEnergy J h (Ep y) ≤ localEnergy J h F + (ε : ℝ≥0∞) / (t.card + 1) := by
      intro y hy
      have hEfin : localEnergy J h (Ep y) ≠ ⊤ := hfin y hy _ diff_subset
      obtain ⟨η, hη, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
        (μ := volume.restrict (Ep y))
        (f := fun w => ENNReal.ofReal (energyDensity J h w)) hEfin hε'
      have hvol : volume (Ep y) ≠ ⊤ :=
        ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono (diff_subset.trans inter_subset_left))
      obtain ⟨F, hF, hFc, hFv⟩ := (hEm y).exists_isCompact_diff_lt hvol hη.ne'
      refine ⟨F, hF, hFc, ?_⟩
      have h1 := hsmall (Ep y \ F) (lt_of_le_of_lt (Measure.restrict_apply_le _ _) hFv)
      rw [Measure.restrict_restrict ((hEm y).diff hFc.isClosed.measurableSet),
        inter_eq_left.2 diff_subset] at h1
      have h2 : localEnergy J h (Ep y) ≤ localEnergy J h F + localEnergy J h (Ep y \ F) := by
        refine le_trans (lintegral_mono_set (s := Ep y) (t := F ∪ (Ep y \ F)) ?_) ?_
        · rw [union_diff_cancel hF]
        · refine le_trans (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl) ?_
          rw [lintegral_add_measure]
          exact le_rfl
      exact h2.trans (add_le_add le_rfl h1.le)
    choose! F hF hFc hFle using happrox
    have hFΩ : ∀ y ∈ t, F y ⊆ Ω y := fun y hy => (hF y hy).trans (diff_subset.trans
      inter_subset_right)
    have hQex : ∀ y ∈ t, ∃ Q : Set ℂ, IsCompact Q ∧ Q ⊆ Metric.ball (0 : ℂ) (σ y / 2) ∧
        (Dc y).lam G.b0 '' Q = c.symm '' F y ∧
        localEnergy J h (F y) = localEnergy J (discLim G (Dc y)) Q :=
      fun y hy => hchange y hy _ (hFc y hy) (hFΩ y hy)
    choose! Q hQc hQs hQi hQe using hQex
    have hFsum : ∑ y ∈ t, localEnergy J h (F y) ≤ Ctot := by
      rw [Finset.sum_congr rfl hQe]
      have hlim : Tendsto (fun k => ∑ y ∈ t, localEnergy J (discSeq G (Dc y) k) (Q y)) atTop
          (𝓝 (∑ y ∈ t, localEnergy J (discLim G (Dc y)) (Q y))) :=
        tendsto_finset_sum _ fun y hy => hen y (htK y hy) _ (hQc y hy)
          ((hQs y hy).trans (hhalf y (htK y hy)))
      refine le_of_tendsto hlim ?_
      have hQr : ∀ y ∈ t, Q y ⊆ Metric.ball (0 : ℂ) (Dc y).r := fun y hy =>
        (hQs y hy).trans ((hhalf y (htK y hy)).trans (hsub y (htK y hy)))
      have hdisj : ∀ᶠ k in atTop, ∀ y ∈ t, ∀ y' ∈ t, y ≠ y' →
          Disjoint ((Dc y).lam (G.b k) '' Q y) ((Dc y').lam (G.b k) '' Q y') := by
        rw [eventually_all_finset]
        intro y hy
        rw [eventually_all_finset]
        intro y' hy'
        by_cases hne : y = y'
        · exact Eventually.of_forall fun k h => absurd hne h
        have hd0 : Disjoint ((Dc y).lam G.b0 '' Q y) ((Dc y').lam G.b0 '' Q y') := by
          rw [hQi y hy, hQi y' hy', Set.disjoint_left]
          rintro w ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
          have : x' = x := c.symm.injOn (hFΩ y' hy' hx').1 (hFΩ y hy hx).1 he
          exact Set.disjoint_left.1 (hEd y hy y' hy' hne) (hF y hy hx) (this ▸ hF y' hy' hx')
        filter_upwards [eventually_disjoint_discs (Dc y) (Dc y') G.b_tendsto (hQc y hy)
          (hQc y' hy') (hQr y hy) (hQr y' hy') hd0] with k hk _
        exact hk
      have hbV : ∀ᶠ k in atTop, ∀ y ∈ t, G.b k ∈ (Dc y).V := by
        rw [eventually_all_finset]
        intro y _
        exact G.b_tendsto.eventually ((Dc y).isOpen_V.mem_nhds (Dc y).mem_V)
      filter_upwards [hdisj, hbV] with k hk hkV
      let A : ℂ → Set (a (S.idx (G.ψ k))).domain.curve.N := fun y => lamK G (Dc y) k '' Q y
      have h1 : ∀ y ∈ t, localEnergy J (discSeq G (Dc y) k) (Q y) ≤
          surfaceEnergy J (a (S.idx (G.ψ k))).domain.curve.surface (domMap G k) (A y) := by
        intro y hy
        exact localEnergy_discSeq_surface G (Dc y) (hkV y hy) (hQc y hy).isClosed.measurableSet
          (hQr y hy) Subset.rfl
      have hAd : (t : Set ℂ).PairwiseDisjoint A := by
        intro y hy y' hy' hne
        have e : ∀ y, A y = (fun w => (G.e k).lift w) '' ((Dc y).lam (G.b k) '' Q y) := fun y => by
          rw [image_image]
          rfl
        show Disjoint (A y) (A y')
        rw [e, e]
        exact (Set.disjoint_image_iff (G.e k).lift.injective).2 (hk y hy y' hy' hne)
      have h2 := sum_surfaceEnergy_le (S := (a (S.idx (G.ψ k))).domain.curve.surface) J
        (domMap G k) t A hAd univ (fun _ _ => subset_univ _)
      exact le_trans (Finset.sum_le_sum h1) (le_trans h2 (hbound k))
    refine le_trans (Finset.sum_le_sum hFle) ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add hFsum ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_right' (show (t.card : ℝ≥0∞) ≤ t.card + 1 from
      le_self_add) _) ?_
    exact ENNReal.mul_div_le
  refine le_trans (lintegral_mono_set hcover) (le_trans ?_ hsum)
  exact lintegral_finset_cover_le t Ep _

/-- The limit satisfies the Cauchy–Riemann equation on the whole normalization. -/
theorem crAt_limMap (hE : EnergyFacts J) (hJ : LocalFacts J) (hNC : S.NoConcentration)
    (p : (G.P.obj G.b0).val.curve.N) : CRAt J (limMap G) p := by
  by_cases hp : p ∉ (G.P.obj G.b0).val.curve.branchPoints
  · exact crAt_of_not_branch G hJ hNC hp
  push_neg at hp
  haveI := M.compact
  haveI := M.hausdorff
  set c := chartAt ℂ p with hc
  set a0 := c p with ha0
  set B := (G.P.obj G.b0).val.curve.branchPoints with hB
  have hBfin : B.Finite := (G.P.obj G.b0).val.curve.branchPoints_finite
  have hpc : p ∈ c.source := mem_chart_source ℂ p
  have ha0t : a0 ∈ c.target := c.map_source hpc
  have hsymm : c.symm a0 = p := c.left_inv hpc
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (B \ {p})ᶜ) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target
      (hBfin.subset diff_subset).isClosed.isOpen_compl
  have hmem : a0 ∈ c.target ∩ c.symm ⁻¹' (B \ {p})ᶜ := by
    refine ⟨ha0t, ?_⟩
    show c.symm a0 ∉ B \ {p}
    rw [hsymm]
    exact fun h => h.2 rfl
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
  set h : ℂ → X := limMap G ∘ c.symm with hhdef
  have hΔ : ∀ w ∈ Metric.ball a0 r \ {a0}, w ∈ c.target ∧ c.symm w ∉ B := by
    intro w hw
    have h1 := hrs (Metric.ball_subset_closedBall hw.1)
    refine ⟨h1.1, fun h2 => h1.2 ⟨h2, fun h3 => hw.2 ?_⟩⟩
    have h4 : c (c.symm w) = c p := congrArg c h3
    rw [c.right_inv h1.1] at h4
    exact h4
  have hΔo : IsOpen (Metric.ball a0 r \ {a0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hholo : HolomorphicOn J h (Metric.ball a0 r \ {a0}) :=
    holomorphicOn_comp_at J hΔo (contMDiffOn_chart_symm.mono fun w hw => (hΔ w hw).1)
      (fun w hw => crAt_of_not_branch G hJ hNC (hΔ w hw).2)
  -- finite energy on the punctured disc
  obtain ⟨Ctot, hCtot⟩ := hE.bound β g n
  have hbound : ∀ k, surfaceEnergy J (a (S.idx (G.ψ k))).domain.curve.surface (domMap G k) univ ≤
      (Ctot : ℝ≥0∞) := fun k => hCtot _
  have hen : localEnergy J h (Metric.ball a0 r \ {a0}) ≤ (Ctot : ℝ≥0∞) := by
    let Kn : ℕ → Set ℂ := fun m =>
      Metric.closedBall a0 (r - r / (m+3)) ∩ {w | r / (m+3) ≤ dist w a0}
    have hpos : ∀ m : ℕ, (0 : ℝ) < r / (m+3) := fun m => by positivity
    have hanti : ∀ i j : ℕ, i ≤ j → r / ((j : ℝ)+3) ≤ r / ((i : ℝ)+3) := fun i j hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    have hmono : Monotone Kn := by
      intro i j hij w hw
      have := hanti i j hij
      exact ⟨Metric.closedBall_subset_closedBall (by linarith) hw.1, le_trans this hw.2⟩
    have hKsub : ∀ m, Kn m ⊆ Metric.ball a0 r \ {a0} := by
      intro m w hw
      refine ⟨Metric.closedBall_subset_ball (by linarith [hpos m]) hw.1, fun h0 => ?_⟩
      have h1 : r / (m+3) ≤ dist w a0 := hw.2
      rw [mem_singleton_iff.1 h0, dist_self] at h1
      linarith [hpos m]
    have hunion : ⋃ m, Kn m = Metric.ball a0 r \ {a0} := by
      refine Subset.antisymm (iUnion_subset hKsub) fun w hw => ?_
      have h1 : dist w a0 < r := hw.1
      have h2 : 0 < dist w a0 := dist_pos.2 hw.2
      have h3 : 0 < min (dist w a0) (r - dist w a0) := lt_min h2 (by linarith)
      obtain ⟨m, hm⟩ := exists_nat_gt (r / min (dist w a0) (r - dist w a0))
      have h4 : r / (m+3) ≤ min (dist w a0) (r - dist w a0) := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ h3] at hm
        nlinarith
      refine mem_iUnion.2 ⟨m, ?_, le_trans h4 (min_le_left _ _)⟩
      rw [Metric.mem_closedBall]
      have := le_trans h4 (min_le_right _ _)
      linarith
    have hKc : ∀ m, IsCompact (Kn m) := fun m =>
      (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (continuous_id.dist continuous_const))
    let ν : Measure ℂ := volume.withDensity fun w => ENNReal.ofReal (energyDensity J h w)
    have hν : ∀ s, MeasurableSet s → localEnergy J h s = ν s := fun s hs =>
      (withDensity_apply _ hs).symm
    rw [hν _ hΔo.measurableSet, ← hunion, hmono.measure_iUnion]
    refine iSup_le fun m => ?_
    rw [← hν _ (hKc m).isClosed.measurableSet]
    exact localEnergy_limMap_le G hJ hNC ENNReal.coe_ne_top hbound p (hKc m)
      (fun w hw => (hΔ w (hKsub m hw)).1) (fun w hw => (hΔ w (hKsub m hw)).2)
  -- remove the singularity
  let τ : ℂ → ℂ := fun w => a0 + (r : ℂ) * w
  have hτd : ∀ w, HasDerivAt τ (r : ℂ) w := fun w => by
    simpa using ((hasDerivAt_id w).const_mul (r : ℂ)).const_add a0
  have hτ : ContDiff ℂ ω τ := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hτdist : ∀ w, dist (τ w) a0 = r * ‖w‖ := fun w => by
    rw [dist_eq_norm]
    show ‖a0 + (r : ℂ) * w - a0‖ = r * ‖w‖
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hτmaps : MapsTo τ (Metric.ball (0 : ℂ) 1 \ {0}) (Metric.ball a0 r \ {a0}) := by
    intro w hw
    have h1 : ‖w‖ < 1 := by simpa using hw.1
    have h2 : 0 < ‖w‖ := norm_pos_iff.2 hw.2
    refine ⟨?_, fun h0 => ?_⟩
    · rw [Metric.mem_ball, hτdist]
      nlinarith
    · have h3 := hτdist w
      rw [mem_singleton_iff.1 h0, dist_self] at h3
      have := mul_pos hr h2
      linarith
  have hpo : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hholo' : HolomorphicOn J (h ∘ τ) (Metric.ball (0 : ℂ) 1 \ {0}) := by
    refine holomorphicOn_of_crAt J fun w hw => ?_
    exact crAt_comp J hΔo hholo (contMDiffAt_iff_contDiffAt.mpr hτ.contDiffAt) (hτmaps hw)
      EventuallyEq.rfl
  have hen' : localEnergy J (h ∘ τ) (Metric.ball (0 : ℂ) 1 \ {0}) < ⊤ := by
    let L : ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (r : ℂ)).restrictScalars ℝ
    have hfd : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {0},
        HasFDerivWithinAt τ L (Metric.ball (0 : ℂ) 1 \ {0}) w := fun w _ =>
      ((hτd w).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hinj : InjOn τ (Metric.ball (0 : ℂ) 1 \ {0}) := by
      intro x _ y _ hxy
      have : (r : ℂ) * x = r * y := add_left_cancel hxy
      exact mul_left_cancel₀ (by exact_mod_cast hr.ne') this
    have hdet : |L.det| = Complex.normSq (r : ℂ) := by
      have h : L.det = Complex.normSq (r : ℂ) := by
        have e : ((L : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (r : ℂ) := by
          refine LinearMap.ext fun x => ?_
          show x • (r : ℂ) = (r : ℂ) * x
          rw [smul_eq_mul, mul_comm]
        unfold ContinuousLinearMap.det
        rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]
      rw [h, abs_of_nonneg (Complex.normSq_nonneg _)]
    have he : localEnergy J (h ∘ τ) (Metric.ball (0 : ℂ) 1 \ {0}) =
        localEnergy J h (τ '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
      unfold localEnergy
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hpo.measurableSet hfd hinj]
      refine setLIntegral_congr_fun hpo.measurableSet (ae_of_all _ fun w hw => ?_)
      have hwt := hτmaps hw
      have h1 := energyDensity_comp J (F := h) (hτd w)
        ((hholo.1.contMDiffAt (hΔo.mem_nhds hwt)).mdifferentiableAt (by simp)) (hholo.2 _ hwt)
      rw [hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← h1]
    rw [he]
    exact lt_of_le_of_lt (le_trans (lintegral_mono_set hτmaps.image_subset) hen)
      ENNReal.coe_lt_top
  obtain ⟨v, hv, hveq⟩ := hJ.removable _ hholo' hen'
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hτ0 : τ 0 = a0 := by simp [τ]
  have hcont : ContinuousAt (h ∘ τ) 0 := by
    have h1 : ContinuousAt h (τ 0) := by
      rw [hτ0]
      exact (continuous_limMap G).continuousAt.comp (c.continuousAt_symm ha0t)
    exact h1.comp hτ.continuous.continuousAt
  have hv0 : v 0 = (h ∘ τ) 0 := by
    have h1 : Tendsto v (𝓝[≠] 0) (𝓝 (v 0)) :=
      (hv.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h00)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto v (𝓝[≠] 0) (𝓝 ((h ∘ τ) 0)) := by
      refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw1 hw2
      exact (hveq ⟨hw2, hw1⟩).symm
    exact tendsto_nhds_unique h1 h2
  have heq : EqOn (h ∘ τ) v (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0, hv0]
    · exact (hveq ⟨hw, h0⟩).symm
  have hfull := holomorphicOn_congr J hv Metric.isOpen_ball heq
  have hχ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => (c w - a0) / (r : ℂ)) p := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c p :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hpc)
    have h2 : ContDiff ℂ ω (fun z : ℂ => (z - a0) / (r : ℂ)) :=
      (contDiff_id.sub contDiff_const).div_const _
    exact h2.contMDiff.contMDiffAt.comp p h1
  refine crAt_comp J Metric.isOpen_ball hfull hχ ?_ ?_
  · show (c p - a0) / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1
    rw [← ha0, sub_self, zero_div]
    exact h00
  · filter_upwards [c.open_source.mem_nhds hpc] with w hw
    show limMap G w = limMap G (c.symm (a0 + (r : ℂ) * ((c w - a0) / (r : ℂ))))
    rw [mul_div_cancel₀ _ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'),
      add_sub_cancel, c.left_inv hw]

/-- The limit map is `J`-holomorphic on the normalization of the limit curve. -/
theorem holomorphic_limit (hE : EnergyFacts J) (hJ : LocalFacts J) (hNC : S.NoConcentration) :
    IsHolomorphicOnNormalization J S.C.val.curve.surface S.C.val.curve.ν G.u := by
  have key : ∀ y : S.C.val.curve.N, CRAt J (fun y => G.u (S.C.val.curve.ν y)) y := by
    intro y
    have h := crAt_comp_surface J (g := limMap G) (τ := G.e0.lift.symm) (y := y)
      (crAt_limMap G hE hJ hNC _) G.e0.lift.symm.contMDiff.contMDiffAt
    have e : (fun y => G.u (S.C.val.curve.ν y)) = limMap G ∘ G.e0.lift.symm := by
      funext y
      show G.u (S.C.val.curve.ν y) =
        G.u (G.e0.hom ((G.P.obj G.b0).val.curve.ν (G.e0.lift.symm y)))
      rw [G.e0.hom_ν, Diffeomorph.apply_symm_apply]
    rw [e]
    exact h
  refine ⟨fun y => (key y).1, fun z v => ?_⟩
  unfold normalizedDbar curveDbar AN.antilinearPart
  change (1 / 2 : ℝ) • ((show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun y => G.u (S.C.val.curve.ν y))
      z v) +
    (show E from J.ac.endo (G.u (S.C.val.curve.ν z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun y => G.u (S.C.val.curve.ν y)) z
        (Complex.I * (show ℂ from v) : ℂ)))) = 0
  have h := (key z).2 (show ℂ from v)
  have h2 := congrArg (J.ac.endo (G.u (S.C.val.curve.ν z))) h
  rw [J.ac.sq] at h2
  have h3 : (show E from J.ac.endo (G.u (S.C.val.curve.ν z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun y => G.u (S.C.val.curve.ν y)) z
        (Complex.I * (show ℂ from v) : ℂ))) =
      -(show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun y => G.u (S.C.val.curve.ν y)) z v) := h2
  rw [h3, add_neg_cancel, smul_zero]

end Limit

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
