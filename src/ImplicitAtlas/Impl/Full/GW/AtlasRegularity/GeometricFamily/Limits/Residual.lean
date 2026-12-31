import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Graph

/-! Passage to the limit in the pointwise Gromov-Witten residual: the calculus
and the three geometric coefficients `j`, `λ` and `J`. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

section Calculus

variable {S E F M G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Solving against convergent injective operators preserves convergence. -/
theorem tendsto_solve [FiniteDimensional ℝ E] {A : ℕ → E →L[ℝ] F} {B : E →L[ℝ] F}
    (hA : Tendsto A atTop (𝓝 B)) (hB : Function.Injective B) {v : ℕ → E} {v0 : E}
    (hv : Tendsto (fun n => A n (v n)) atTop (𝓝 (B v0))) : Tendsto v atTop (𝓝 v0) := by
  obtain ⟨K, hK0, hK⟩ := B.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hB)
  have hK' : ∀ x, ‖x‖ ≤ K * ‖B x‖ := fun x => by
    have := hK.le_mul_dist x 0
    simpa [dist_eq_norm] using this
  have h1 : Tendsto (fun n => ‖A n - B‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hA
  have h2 : Tendsto (fun n => ‖A n (v n) - B v0‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun n => 2 * K * (‖A n (v n) - B v0‖ + ‖A n - B‖ * ‖v0‖))
      atTop (𝓝 0) := by
    have := (h2.add (h1.mul_const ‖v0‖)).const_mul (2 * (K : ℝ))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound
  have hsmall : ∀ᶠ n in atTop, (K : ℝ) * ‖A n - B‖ ≤ 1/2 := by
    have := h1.const_mul (K : ℝ)
    rw [mul_zero] at this
    exact (this.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)).mono fun _ h => h.le
  filter_upwards [hsmall] with n hn
  have e : B (v n - v0) = (A n (v n) - B v0) - (A n - B) (v n - v0) - (A n - B) v0 := by
    rw [map_sub B, map_sub (A n - B), ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply]
    abel
  have h3 : ‖B (v n - v0)‖ ≤ ‖A n (v n) - B v0‖ + ‖A n - B‖ * ‖v n - v0‖
      + ‖A n - B‖ * ‖v0‖ := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add le_rfl ?_)) ?_)
    · exact (A n - B).le_opNorm _
    · exact (A n - B).le_opNorm _
  have h4 := (hK' (v n - v0)).trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg)
  have h5 : (K : ℝ) * ‖A n - B‖ * ‖v n - v0‖ ≤ 1/2 * ‖v n - v0‖ :=
    mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  nlinarith [h4, h5]

/-- Derivatives of a fixed smooth map composed with `C²`-bounded, pointwise
convergent families converge. -/
theorem tendsto_fderiv_param [FiniteDimensional ℝ E] [FiniteDimensional ℝ M]
    {K : S × E × M → G} {U : Set (S × E × M)} (hU : IsOpen U) (hK : ContDiffOn ℝ ∞ K U)
    {σ : ℕ → S} {σ0 : S} (hσ : Tendsto σ atTop (𝓝 σ0)) {f : ℕ → E → M} {f0 : E → M}
    {y0 : E} (h0 : (σ0, y0, f0 y0) ∈ U) {r B : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ n in atTop, Bounded2 (f n) (ball y0 r) B)
    (hp : ∀ y ∈ ball y0 r, Tendsto (fun n => f n y) atTop (𝓝 (f0 y))) :
    Tendsto (fun n => fderiv ℝ (fun y => K (σ n, y, f n y)) y0) atTop
      (𝓝 (fderiv ℝ (fun y => K (σ0, y, f0 y)) y0)) := by
  have hy0 : y0 ∈ ball y0 r := mem_ball_self hr
  have hd : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r, DifferentiableAt ℝ (f n) y :=
    hb.mono fun n hn y hy => (hn.1 y hy).differentiableAt (by norm_num)
  have hL : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r,
      ‖fderiv ℝ (f n) y - fderiv ℝ (f n) y0‖ ≤ max B 0 * ‖y - y0‖ :=
    hb.mono fun n hn y hy => (hn.mono subset_rfl (le_max_left _ _)).fderiv_lipschitz
      (convex_ball _ _) hy hy0
  obtain ⟨L, hLt, hLd⟩ := hasFDerivAt_of_tendsto_bounded hr (le_max_right B 0) hd hL hp
  have hDK : ∀ t ∈ U, HasFDerivAt K (fderiv ℝ K t) t := fun t ht =>
    (((hK.contDiffAt (hU.mem_nhds ht)).differentiableAt
      (WithTop.coe_le_coe.2 le_top))).hasFDerivAt
  have hpt : Tendsto (fun n => (σ n, y0, f n y0)) atTop (𝓝 (σ0, y0, f0 y0)) :=
    hσ.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds (hp y0 hy0))
  have hcont : ContinuousOn (fderiv ℝ K) U :=
    hK.continuousOn_fderiv_of_isOpen hU (WithTop.coe_le_coe.2 le_top)
  have hDKt : Tendsto (fun n => fderiv ℝ K (σ n, y0, f n y0)) atTop
      (𝓝 (fderiv ℝ K (σ0, y0, f0 y0))) :=
    (hcont.continuousAt (hU.mem_nhds h0)).tendsto.comp hpt
  have chain : ∀ (s : S) (h : E → M) (h' : E →L[ℝ] M), HasFDerivAt h h' y0 →
      (s, y0, h y0) ∈ U →
      fderiv ℝ (fun y => K (s, y, h y)) y0 = (fderiv ℝ K (s, y0, h y0)).comp
        ((0 : E →L[ℝ] S).prod ((ContinuousLinearMap.id ℝ E).prod h')) := by
    intro s h h' hh hm
    exact ((hDK _ hm).comp y0 (f := fun y => (s, y, h y))
      ((hasFDerivAt_const s y0).prod ((hasFDerivAt_id y0).prod hh))).fderiv
  have hmem : ∀ᶠ n in atTop, (σ n, y0, f n y0) ∈ U := hpt.eventually (hU.mem_nhds h0)
  have hcomp : Tendsto (fun n => (0 : E →L[ℝ] S).prod
      ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (f n) y0))) atTop
      (𝓝 ((0 : E →L[ℝ] S).prod ((ContinuousLinearMap.id ℝ E).prod L))) := by
    refine tendsto_clm_of_apply fun v => ?_
    exact tendsto_const_nhds.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds
      (((ContinuousLinearMap.apply ℝ M v).continuous.tendsto _).comp hLt))
  rw [chain σ0 f0 L hLd h0]
  have := ((ContinuousLinearMap.compL ℝ E (S × E × M) G).continuous₂.tendsto _).comp
    (hDKt.prod_mk_nhds hcomp)
  refine this.congr' ?_
  filter_upwards [hmem, hd] with n hn hdn
  exact (chain (σ n) (f n) _ (hdn y0 hy0).hasFDerivAt hn).symm

end Calculus

variable {I : Context} {g : G I} {w : W g}

local instance vfinResidual (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

/-! ### Reading tangent vectors in one trivialization -/

section Trivialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]

local instance smoothOneResidual : IsManifold 𝓘(ℝ,E) 1 Y :=
  IsManifold.of_le (I := 𝓘(ℝ,E)) (M := Y) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

theorem triv_apply {x0 y : Y} (hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0).baseSet)
    (v : TangentSpace 𝓘(ℝ,E) y) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0) (⟨y, v⟩ : TangentBundle 𝓘(ℝ,E) Y)).2 =
      (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0).continuousLinearMapAt ℝ y v := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0
  show _ = e.linearMapAt ℝ y v
  rw [e.coe_linearMapAt_of_mem hy]

theorem triv_tendsto {y : ℕ → Y} {y0 : Y} {v : ∀ n, TangentSpace 𝓘(ℝ,E) (y n)}
    {v0 : TangentSpace 𝓘(ℝ,E) y0}
    (h : Tendsto (fun n => (⟨y n, v n⟩ : TangentBundle 𝓘(ℝ,E) Y)) atTop (𝓝 ⟨y0, v0⟩)) :
    Tendsto (fun n => (trivializationAt E (TangentSpace 𝓘(ℝ,E)) y0).continuousLinearMapAt ℝ
      (y n) (v n)) atTop
      (𝓝 ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) y0).continuousLinearMapAt ℝ y0 v0)) := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ,E)) y0
  have hb : y0 ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ,E)) y0
  have hs : (⟨y0, v0⟩ : TangentBundle 𝓘(ℝ,E) Y) ∈ e.source := e.mem_source.2 hb
  have h1 := ((e.continuousOn.continuousAt (e.open_source.mem_nhds hs)).tendsto.comp h).snd_nhds
  have hy : Tendsto y atTop (𝓝 y0) :=
    ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ,E))).tendsto _).comp h
  have e0 : (e (⟨y0, v0⟩ : TangentBundle 𝓘(ℝ,E) Y)).2 = e.continuousLinearMapAt ℝ y0 v0 :=
    triv_apply (x0 := y0) hb v0
  rw [← e0]
  refine h1.congr' ((hy.eventually (e.open_baseSet.mem_nhds hb)).mono fun n hn => ?_)
  exact triv_apply (x0 := y0) hn (v n)

theorem triv_injective {x0 y : Y}
    (hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0).baseSet) :
    Function.Injective
      ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0).continuousLinearMapAt ℝ y) := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ,E)) x0
  rw [← e.coe_continuousLinearEquivAt_eq hy]
  exact (e.continuousLinearEquivAt ℝ y hy).injective

end Trivialization

/-! ### The almost complex structure of the target -/

/-- The almost complex structure is continuous, read in one trivialization. -/
theorem tendsto_endo (hg : g.Good) {x : ℕ → I.X} {x0 : I.X} (hx : Tendsto x atTop (𝓝 x0))
    {y : ℕ → I.V} {y0 : I.V} :
    letI := I.J.ac.manifold
    Tendsto (fun n => (trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0).continuousLinearMapAt ℝ
        (x n) (y n)) atTop
      (𝓝 ((trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0).continuousLinearMapAt ℝ x0 y0)) →
    Tendsto (fun n => (trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0).continuousLinearMapAt ℝ
        (x n) (I.J.ac.endo (x n) (y n))) atTop
      (𝓝 ((trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0).continuousLinearMapAt ℝ x0
        (I.J.ac.endo x0 y0))) := by
  letI := I.J.ac.manifold
  intro hy
  have hT := hg.2.2.2.1
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0 with he
  have hb : x0 ∈ e.baseSet := mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x0
  have h0 := hT.2.2.2.2.2.1 x0
  have htar : (x0, x0) ∈ g.tube.target := by
    have h := (hT.2.2.2.2.2.2.1 _ h0.1).1
    change (x0, g.tube.exp x0 0) ∈ g.tube.target at h
    rwa [h0.2.1] at h
  have hself : ∀ v : I.V, g.tube.pt x0 x0 v = v := h0.2.2.2
  set P : ℕ → I.V →L[ℝ] I.V := fun n => LinearMap.toContinuousLinearMap
    (((e.continuousLinearMapAt ℝ (x n)).toLinearMap).comp
      ((g.tube.pt x0 (x n)).toLinearMap : I.V →ₗ[ℝ] I.V)) with hP
  set P0 : I.V →L[ℝ] I.V := e.continuousLinearMapAt ℝ x0 with hP0
  have hPt : Tendsto P atTop (𝓝 P0) := by
    refine tendsto_clm_of_apply fun v => ?_
    have hc := hT.2.2.2.2.1.continuousOn.continuousAt
      (x := ((⟨x0, v⟩ : I.TX), x0)) (by
        refine IsOpen.mem_nhds ?_ htar
        exact hT.2.1.preimage (Continuous.prod_mk
          ((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V))).comp continuous_fst)
          continuous_snd))
    have h1 : Tendsto (fun n => (((⟨x0, v⟩ : I.TX), x n))) atTop (𝓝 ((⟨x0, v⟩ : I.TX), x0)) :=
      tendsto_const_nhds.prod_mk_nhds hx
    have h2 := hc.tendsto.comp h1
    have h3 : Tendsto (fun n => (⟨x n, g.tube.pt x0 (x n) v⟩ : I.TX)) atTop
        (𝓝 (⟨x0, v⟩ : I.TX)) := by
      have e2 : (⟨x0, g.tube.pt x0 x0 v⟩ : I.TX) = ⟨x0, v⟩ := by rw [hself]
      rw [← e2]
      exact h2
    exact triv_tendsto h3
  have hev : ∀ᶠ n in atTop, (x0, x n) ∈ g.tube.target :=
    (tendsto_const_nhds.prod_mk_nhds hx).eventually (hT.2.1.mem_nhds htar)
  have key : ∀ n, (x0, x n) ∈ g.tube.target → ∀ u : I.V,
      g.tube.pt x0 (x n) (g.tube.pt (x n) x0 u) = u := by
    intro n hn u
    exact ((hT.2.2.2.2.2.2.2 _ _ (hT.2.2.2.2.2.2.2 _ _ hn).1).2.2.2 u).1
  set c : ℕ → I.V := fun n => g.tube.pt (x n) x0 (y n) with hc
  have hct : Tendsto c atTop (𝓝 y0) := by
    refine tendsto_solve hPt (triv_injective hb) (hy.congr' (hev.mono fun n hn => ?_))
    show e.continuousLinearMapAt ℝ (x n) (y n) =
      e.continuousLinearMapAt ℝ (x n) (g.tube.pt x0 (x n) (g.tube.pt (x n) x0 (y n)))
    rw [key n hn]
  obtain ⟨J0, hJ0⟩ : ∃ J0 : I.V →L[ℝ] I.V, ∀ v : I.V, J0 v = I.J.ac.endo x0 v :=
    ⟨I.J.ac.endo x0, fun _ => rfl⟩
  have hJ : Tendsto (fun n => P n (J0 (c n))) atTop (𝓝 (P0 (J0 y0))) := by
    have h1 : Tendsto (fun n => J0 (c n)) atTop (𝓝 (J0 y0)) :=
      (J0.continuous.tendsto _).comp hct
    exact ((ContinuousLinearMap.apply ℝ I.V).continuous₂ |>.tendsto _).comp
      (h1.prod_mk_nhds hPt)
  have hlim : P0 (J0 y0) = e.continuousLinearMapAt ℝ x0 (I.J.ac.endo x0 y0) := by
    rw [hJ0]
    rfl
  rw [← hlim]
  refine hJ.congr' (hev.mono fun n hn => ?_)
  show e.continuousLinearMapAt ℝ (x n) (g.tube.pt x0 (x n) (J0 (c n))) =
    e.continuousLinearMapAt ℝ (x n) (I.J.ac.endo (x n) (y n))
  rw [hJ0]
  have h2 := ((hT.2.2.2.2.2.2.2 _ _ hn).2.2.2 (c n)).2
  rw [h2]
  show e.continuousLinearMapAt ℝ (x n) (I.J.ac.endo (x n) (g.tube.pt x0 (x n) (c n))) = _
  rw [hc]
  dsimp only
  rw [key n hn]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
