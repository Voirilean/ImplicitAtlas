import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

/-!
# No vertical holomorphic fields on a stable nodal fibre

A holomorphic vertical field along a fibre which agrees on the two branches of every node and
vanishes at the marks is zero.  At a node preimage the field is tangent to its branch by
continuity, and the two branches are transverse (this is read off from the smooth node chart and
the uniqueness of lifts of smooth points), so the common value vanishes.  The field therefore is a
holomorphic vector field on the normalization vanishing at the marks and at all node preimages;
its flow consists of automorphisms of the marked curve, contradicting stability.
-/

noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

/-- A smooth map into the node model whose image lies in the node fibre has its derivative in one
of the two branch directions. -/
theorem node_derivative_cases {k : ℕ} {f : ℂ → ℂ × ℂ × (Fin k → ℂ)} {x0 : ℂ}
    (hf : DifferentiableAt ℝ f x0) (h0 : f x0 = 0)
    (hfib : ∀ᶠ x in 𝓝 x0, (f x).1 * (f x).2.1 = 0 ∧ (f x).2.2 = 0) :
    (∀ w, (fderiv ℝ f x0 w).2.1 = 0 ∧ (fderiv ℝ f x0 w).2.2 = 0) ∨
      (∀ w, (fderiv ℝ f x0 w).1 = 0 ∧ (fderiv ℝ f x0 w).2.2 = 0) := by
  set L := fderiv ℝ f x0 with hL
  have hd : HasFDerivAt f L x0 := hf.hasFDerivAt
  have h3 : ∀ w, (L w).2.2 = 0 := by
    intro w
    have h1 : HasFDerivAt (fun x => (f x).2.2)
        ((ContinuousLinearMap.snd ℝ ℂ (Fin k → ℂ)).comp
          ((ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin k → ℂ))).comp L)) x0 := hd.snd.snd
    have h2 : HasFDerivAt (fun x => (f x).2.2) (0 : ℂ →L[ℝ] (Fin k → ℂ)) x0 :=
      (hasFDerivAt_const (0 : Fin k → ℂ) x0).congr_of_eventuallyEq
        (hfib.mono fun x hx => hx.2)
    exact DFunLike.congr_fun (h1.unique h2) w
  have hprod : ∀ w, (L w).1 * (L w).2.1 = 0 := by
    intro w
    have hline : HasDerivAt (fun t : ℝ => x0 + t • w) w 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x0
      rwa [one_smul] at h
    have hx : x0 + (0:ℝ) • w = x0 := by rw [zero_smul, add_zero]
    have hg : HasDerivAt (fun t : ℝ => f (x0 + t • w)) (L w) 0 := by
      have h := (hx.symm ▸ hd : HasFDerivAt f L (x0 + (0:ℝ) • w))
      exact h.comp_hasDerivAt (0:ℝ) hline
    have h1 : HasDerivAt (fun t : ℝ => (f (x0 + t • w)).1) (L w).1 0 :=
      (ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin k → ℂ))).hasFDerivAt.comp_hasDerivAt (0:ℝ) hg
    have h2 : HasDerivAt (fun t : ℝ => (f (x0 + t • w)).2.1) (L w).2.1 0 :=
      ((ContinuousLinearMap.fst ℝ ℂ (Fin k → ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin k → ℂ)))).hasFDerivAt.comp_hasDerivAt (0:ℝ) hg
    rw [hasDerivAt_iff_tendsto_slope] at h1 h2
    have htend : Tendsto (fun t : ℝ => x0 + t • w) (𝓝[≠] 0) (𝓝 x0) := by
      have h := hline.continuousAt.tendsto
      rw [hx] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hzero : ∀ᶠ t in 𝓝[≠] (0:ℝ),
        slope (fun t : ℝ => (f (x0 + t • w)).1) 0 t *
          slope (fun t : ℝ => (f (x0 + t • w)).2.1) 0 t = 0 := by
      filter_upwards [htend.eventually hfib] with t ht
      simp only [slope_def_module, hx, h0, Prod.fst_zero, Prod.snd_zero, sub_zero]
      rw [smul_mul_smul_comm, ht.1, smul_zero]
    exact tendsto_nhds_unique (h1.mul h2) (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
  by_cases ha : ∀ w, (L w).2.1 = 0
  · exact Or.inl fun w => ⟨ha w, h3 w⟩
  refine Or.inr fun w => ⟨?_, h3 w⟩
  push_neg at ha
  obtain ⟨w2, hw2⟩ := ha
  by_contra hw
  have hA : (L w).2.1 = 0 := (mul_eq_zero.mp (hprod w)).resolve_left hw
  have hB : (L w2).1 = 0 := (mul_eq_zero.mp (hprod w2)).resolve_right hw2
  have h := hprod (w + w2)
  rw [map_add, Prod.fst_add, Prod.snd_add, Prod.fst_add, hA, hB, add_zero, zero_add] at h
  exact mul_ne_zero hw hw2 h

/-- A real derivative `ℂ → ℂ` which is injective makes a map open and locally injective. -/
theorem local_inverse_data {f : ℂ → ℂ} {x0 : ℂ} (hf : ContDiffAt ℝ 1 f x0)
    (hinj : Function.Injective (fderiv ℝ f x0)) :
    map f (𝓝 x0) = 𝓝 (f x0) ∧ ∃ U ∈ 𝓝 x0, InjOn f U := by
  set L : ℂ →ₗ[ℝ] ℂ := (fderiv ℝ f x0).toLinearMap with hL
  set e : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv with he
  have hee : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ f x0 := by
    ext v
    rfl
  have hs : HasStrictFDerivAt f (e : ℂ →L[ℝ] ℂ) x0 := by
    rw [hee]
    exact hf.hasStrictFDerivAt le_rfl
  refine ⟨hs.map_nhds_eq_of_equiv, (hs.toPartialHomeomorph f).source,
    (hs.toPartialHomeomorph f).open_source.mem_nhds hs.mem_toPartialHomeomorph_source, ?_⟩
  have h := (hs.toPartialHomeomorph f).injOn
  rwa [hs.toPartialHomeomorph_coe] at h

set_option maxHeartbeats 4000000 in
theorem vertical_field_zero_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      ∀ ξ : (F.geom.norm b).surface.carrier → TotalModel g n,
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) →
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') →
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = 0) →
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b → ξ z = 0) →
      ∀ z, ξ z = 0 := by
  intro g n _ F b
  haveI := F.geom.total
  set S := (F.geom.norm b).surface.carrier with hSdef
  intro ξ hξ hagree hvert hmarks z0
  by_contra hz0
  set μ : S → F.T := fun z => ((F.geom.norm b).ν z).val with hμdef
  have hμ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω μ := F.holNorm b
  have hμd : ∀ z, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) μ z :=
    fun z => (hμ z).mdifferentiableAt le_top
  have hfib : ∀ z, F.F.proj (μ z) = b := fun z => ((F.geom.norm b).ν z).2
  have hpd : ∀ y : F.T, MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y :=
    fun y => (F.hol y).mdifferentiableAt le_top
  set Dμ : S → (ℂ →L[ℂ] TotalModel g n) := fun z =>
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) μ z with hDμ
  set Dp : F.T → (TotalModel g n →L[ℂ] BaseModel g n) := fun y =>
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y with hDp
  have hDμR : ∀ z (v : ℂ),
      (show TotalModel g n from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) μ z v) = Dμ z v :=
    fun z v => mfderiv_real_apply (hμd z) v
  have hDμinj : ∀ z, Function.Injective (Dμ z) := by
    intro z v w h
    apply (F.geom.norm b).immersion z
    exact (hDμR z v).trans (h.trans (hDμR z w).symm)
  set sm := F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) with hsm
  set Z : Set S := {z | μ z ∉ sm} with hZdef
  have huniq : ∀ z w, z ∉ Z → (F.geom.norm b).ν z = (F.geom.norm b).ν w → z = w :=
    fun z w hz h => (F.geom.norm b).unique_lift z w (not_not.mp hz) h
  -- node preimages are finitely many
  set Γ := (F.obj b).val with hΓ
  have hdesc : ∀ a : Γ.curve.N, F.realise b (Γ.curve.ν a) = (F.geom.norm b).ν (F.norm b a) :=
    fun a => F.descent b a
  have hfibfin : ∀ c : Γ.curve.C, (Γ.curve.ν ⁻¹' {c}).Finite := by
    intro c
    by_cases h : ∃ a a', a ≠ a' ∧ Γ.curve.ν a = c ∧ Γ.curve.ν a' = c
    · obtain ⟨a, a', hne, ha, ha'⟩ := h
      refine (Set.toFinite {a, a'}).subset fun x hx => ?_
      have hx' : Γ.curve.ν x = c := hx
      rcases Γ.curve.fibre_le_two a a' x (ha.trans ha'.symm) (ha.trans hx'.symm) with h | h | h
      · exact absurd h hne
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · refine Set.Subsingleton.finite fun x hx y hy => ?_
      by_contra hne
      exact h ⟨x, y, hne, hx, hy⟩
  have hbranch : Γ.curve.branchPoints.Finite := by
    have hn : Γ.curve.nodes.Finite := Γ.curve.nodes_finite
    refine (hn.biUnion (t := fun c => Γ.curve.ν ⁻¹' {c}) fun c _ => hfibfin c).subset ?_
    rintro a ⟨a', hne, h⟩
    exact Set.mem_biUnion (show Γ.curve.ν a ∈ Γ.curve.nodes from ⟨a, a', hne, rfl, h.symm⟩) rfl
  have hpartner : ∀ z ∈ Z, ∃ z', z' ≠ z ∧ (F.geom.norm b).ν z' = (F.geom.norm b).ν z := by
    intro z hz
    obtain ⟨p, q, hne, hpq⟩ := (F.geom.norm b).two_lifts ((F.geom.norm b).ν z) hz
    rcases (hpq z).1 rfl with rfl | rfl
    · exact ⟨q, hne.symm, (hpq q).2 (Or.inr rfl)⟩
    · exact ⟨p, hne, (hpq p).2 (Or.inl rfl)⟩
  have hZfin : Z.Finite := by
    refine (hbranch.image (F.norm b)).subset fun z hz => ?_
    obtain ⟨z', hne, h⟩ := hpartner z hz
    refine ⟨(F.norm b).symm z, ⟨(F.norm b).symm z', fun e => hne ?_, ?_⟩,
      (F.norm b).apply_symm_apply z⟩
    · have := congrArg (F.norm b) e
      rwa [(F.norm b).apply_symm_apply, (F.norm b).apply_symm_apply, eq_comm] at this
    · apply (F.realise b).injective
      rw [hdesc, hdesc, (F.norm b).apply_symm_apply, (F.norm b).apply_symm_apply, h]
  obtain ⟨A⟩ := exists_holoAtlas S
  have hopen : ∀ j, IsOpen (A.ψ j '' ball (0:ℂ) 4) := fun j =>
    A.openImage j _ isOpen_ball subset_rfl
  have hκd : ∀ j, ∀ w ∈ ball (0:ℂ) 4, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) :=
    fun j w hw => ((A.κ_smooth j).contMDiffAt
      ((hopen j).mem_nhds (mem_image_of_mem _ hw))).mdifferentiableAt le_top
  have hψd : ∀ j, ∀ w ∈ ball (0:ℂ) 4, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w :=
    fun j w hw => ((A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt le_top
  have hκψ' : ∀ j, ∀ w ∈ ball (0:ℂ) 4, ∀ v : ℂ,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w v) = v := by
    intro j w hw v
    have hid : A.κ j ∘ A.ψ j =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact A.κψ j u hu
    have h := mfderiv_comp w (hκd j w hw) (hψd j w hw)
    rw [hid.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hψlin : ∀ j w (v : ℂ), mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w v =
      v • (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ)) := by
    intro j w v
    have h := (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w).map_smul v (1:ℂ)
    rw [show v • (1:ℂ) = v by rw [smul_eq_mul, mul_one]] at h
    exact h
  -- local coordinates of the field and of the normalization
  have hloc : ∀ j, ∀ w0 ∈ ball (0:ℂ) 4, ∃ X G : ℂ → TotalModel g n,
      DifferentiableAt ℂ X w0 ∧ DifferentiableAt ℂ (deriv G) w0 ∧ deriv G w0 ≠ 0 ∧
      ∀ᶠ w in 𝓝 w0, w ∈ ball (0:ℂ) 4 ∧ ∃ P : TotalModel g n →L[ℂ] TotalModel g n,
        Function.Injective P ∧ X w = P (ξ (A.ψ j w)) ∧
        deriv G w = P (Dμ (A.ψ j w) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ))) ∧
        (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ)) ≠ 0 := by
    intro j w0 hw0
    set y0 := μ (A.ψ j w0) with hy0
    set e := trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y0 with he
    set φ := chartAt (TotalModel g n) y0 with hφ
    set X : ℂ → TotalModel g n := fun w =>
      (e ⟨μ (A.ψ j w), ξ (A.ψ j w)⟩).2 with hXdef
    set G : ℂ → TotalModel g n := fun w => φ (μ (A.ψ j w)) with hGdef
    have hψw0 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.ψ j) w0 :=
      (A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw0)
    have hX : DifferentiableAt ℂ X w0 := by
      have h1 := ((Bundle.contMDiffAt_totalSpace _ _).1 (hξ (A.ψ j w0))).2
      have h2 := h1.comp w0 hψw0
      exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt le_top
    have hG : ContDiffAt ℂ ω G w0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω φ y0 :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y0)
          (mem_chart_source _ y0)
      exact contMDiffAt_iff_contDiffAt.1 (h1.comp w0 ((hμ _).comp w0 hψw0))
    have hG' : DifferentiableAt ℂ (deriv G) w0 := by
      have h : DifferentiableAt ℂ (fderiv ℂ G) w0 :=
        (hG.fderiv_right (m := 1) le_top).differentiableAt le_rfl
      exact h.clm_apply (differentiableAt_const (1:ℂ))
    have hcont : ContinuousAt (fun w => μ (A.ψ j w)) w0 :=
      (hμ.continuous.continuousAt).comp hψw0.continuousAt
    have hev : ∀ᶠ w in 𝓝 w0, w ∈ ball (0:ℂ) 4 ∧ μ (A.ψ j w) ∈ φ.source :=
      (isOpen_ball.eventually_mem hw0).and
        (hcont.preimage_mem_nhds (φ.open_source.mem_nhds (mem_chart_source _ y0)))
    have hφinj : ∀ y ∈ φ.source, Function.Injective
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ y) := by
      intro y hy
      have hφd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ y :=
        (contMDiffAt_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ, TotalModel g n))
          (IsManifold.chart_mem_maximalAtlas y0) hy).mdifferentiableAt le_top
      have hφs : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω φ.symm φ.target :=
        contMDiffOn_chart_symm
      have hφsd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ.symm (φ y) :=
        (hφs.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hy))).mdifferentiableAt le_top
      have hid : φ.symm ∘ φ =ᶠ[𝓝 y] id := φ.eventually_left_inverse hy
      have h1 := mfderiv_comp y hφsd hφd
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      refine Function.LeftInverse.injective (g := mfderiv 𝓘(ℂ, TotalModel g n)
        𝓘(ℂ, TotalModel g n) φ.symm (φ y)) fun v => ?_
      exact (DFunLike.congr_fun h1 v).symm
    have hkey : ∀ w, w ∈ ball (0:ℂ) 4 → μ (A.ψ j w) ∈ φ.source →
        X w = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
            (ξ (A.ψ j w)) ∧
          deriv G w = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
            (Dμ (A.ψ j w) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ))) := by
      intro w hw hsrc
      have hφd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ
          (μ (A.ψ j w)) :=
        (contMDiffAt_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ, TotalModel g n))
          (IsManifold.chart_mem_maximalAtlas y0) hsrc).mdifferentiableAt le_top
      have hμψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (μ ∘ A.ψ j) w :=
        (hμd _).comp w (hψd j w hw)
      have hchain : ∀ v : ℂ, fderiv ℂ G w v =
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
            (Dμ (A.ψ j w) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w v)) := by
        intro v
        have h1 := mfderiv_comp w hφd hμψ
        have h2 := mfderiv_comp w (hμd (A.ψ j w)) (hψd j w hw)
        rw [h2] at h1
        rw [← mfderiv_eq_fderiv]
        exact DFunLike.congr_fun h1 v
      refine ⟨?_, ?_⟩
      · rw [hφd.mfderiv]
        rfl
      · rw [← hchain 1, fderiv_deriv]
    have hne : deriv G w0 ≠ 0 := by
      have hsrc : μ (A.ψ j w0) ∈ φ.source := mem_chart_source _ y0
      intro h
      rw [(hkey w0 hw0 hsrc).2] at h
      have h4 := hφinj _ hsrc (h.trans (map_zero _).symm)
      have h5 := hDμinj _ (h4.trans (map_zero (Dμ (A.ψ j w0))).symm)
      have h6 := hκψ' j w0 hw0 1
      rw [show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w0 (1:ℂ) = 0 from h5, map_zero] at h6
      exact zero_ne_one (α := ℂ) h6
    refine ⟨X, G, hX, hG', hne, ?_⟩
    filter_upwards [hev] with w hw
    refine ⟨hw.1, mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w)),
      hφinj _ hw.2, (hkey w hw.1 hw.2).1, (hkey w hw.1 hw.2).2, fun h => ?_⟩
    have h6 := hκψ' j w hw.1 1
    rw [show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ) = 0 from h, map_zero] at h6
    exact zero_ne_one (α := ℂ) h6
  -- the field is tangent to the normalization everywhere
  have hsmooth_tan : ∀ z, z ∉ Z → ∃ v : ℂ, Dμ z v = ξ z := by
    intro z hz
    have hs : μ z ∈ sm := not_not.mp hz
    have hsurj : Function.Surjective (Dp (μ z)) := by
      intro u
      obtain ⟨v, hv⟩ := hs u
      exact ⟨v, (mfderiv_real_apply (hpd (μ z)) v).symm.trans hv⟩
    have hDpDμ : ∀ v, Dp (μ z) (Dμ z v) = 0 := by
      intro v
      have hc : F.F.proj ∘ μ = fun _ => b := funext hfib
      have h := mfderiv_comp z (hpd (μ z)) (hμd z)
      rw [hc, mfderiv_const] at h
      exact (DFunLike.congr_fun h v).symm
    have hker : Module.finrank ℂ (LinearMap.ker (Dp (μ z)).toLinearMap) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (Dp (μ z)).toLinearMap
      have hrange : LinearMap.range (Dp (μ z)).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.2 (show Function.Surjective (Dp (μ z)).toLinearMap from hsurj)
      rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    have hk : Dμ z 1 ∈ LinearMap.ker (Dp (μ z)).toLinearMap := hDpDμ 1
    have hk0 : (⟨Dμ z 1, hk⟩ : LinearMap.ker (Dp (μ z)).toLinearMap) ≠ 0 := by
      intro h
      have h' : Dμ z 1 = Dμ z 0 := (congrArg Subtype.val h).trans (map_zero (Dμ z)).symm
      exact one_ne_zero (hDμinj z h')
    have hξk : ξ z ∈ LinearMap.ker (Dp (μ z)).toLinearMap := by
      rw [LinearMap.mem_ker]
      exact hvert z
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hk0).1 hker ⟨ξ z, hξk⟩
    refine ⟨c, ?_⟩
    have hc' : c • Dμ z 1 = ξ z := congrArg Subtype.val hc
    rw [← hc', ← map_smul, smul_eq_mul, mul_one]
  have htan : ∀ z, ∃ v : ℂ, Dμ z v = ξ z := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact hsmooth_tan z hz
    obtain ⟨j, w0, hw0, rfl⟩ := A.cover z
    have hw04 : w0 ∈ ball (0:ℂ) 4 :=
      closedBall_subset_ball (show (1:ℝ) < 4 by norm_num) (by
        first
          | exact hw0
          | exact ball_subset_closedBall hw0)
    obtain ⟨X, G, hX, hG', hne, hev⟩ := hloc j w0 hw04
    have hpunct : ∀ᶠ w in 𝓝[≠] w0, A.ψ j w ∉ Z := by
      have hcl : IsClosed (Z \ {A.ψ j w0}) := (hZfin.subset diff_subset).isClosed
      have h1 : ∀ᶠ w in 𝓝 w0, A.ψ j w ∈ (Z \ {A.ψ j w0})ᶜ :=
        ((hψd j w0 hw04).continuousAt).preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds (fun h => h.2 rfl))
      filter_upwards [nhdsWithin_le_nhds h1,
        nhdsWithin_le_nhds (isOpen_ball.eventually_mem hw04), self_mem_nhdsWithin] with w hw hwb hne'
      intro hmem
      apply hw
      refine ⟨hmem, fun h => hne' ?_⟩
      have h' := congrArg (A.κ j) (show A.ψ j w = A.ψ j w0 from h)
      rwa [A.κψ j w hwb, A.κψ j w0 hw04] at h'
    have hcross : ∀ i k, X w0 i * deriv G w0 k = X w0 k * deriv G w0 i := by
      intro i k
      have hc1 : ContinuousAt (fun w => X w i * deriv G w k) w0 :=
        (((continuous_apply i).continuousAt).comp hX.continuousAt).mul
          (((continuous_apply k).continuousAt).comp hG'.continuousAt)
      have hc2 : ContinuousAt (fun w => X w k * deriv G w i) w0 :=
        (((continuous_apply k).continuousAt).comp hX.continuousAt).mul
          (((continuous_apply i).continuousAt).comp hG'.continuousAt)
      have heq : ∀ᶠ w in 𝓝[≠] w0, X w i * deriv G w k = X w k * deriv G w i := by
        filter_upwards [hpunct, nhdsWithin_le_nhds hev] with w hwZ hw
        obtain ⟨_, P, _, hXw, hGw, hτ⟩ := hw
        obtain ⟨v, hv⟩ := hsmooth_tan _ hwZ
        set τ : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ) with hτdef
        set u : TotalModel g n := P (Dμ (A.ψ j w) (1:ℂ)) with hu
        have hlin : ∀ c : ℂ, P (Dμ (A.ψ j w) c) = c • u := by
          intro c
          rw [hu, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
        have h1 : X w = v • u := by rw [hXw, ← hv, hlin]
        have h2 : deriv G w = τ • u := by
          rw [hGw]
          exact hlin τ
        rw [h1, h2]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
        ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.symm))
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    obtain ⟨_, P, hP, hXw, hGw, _⟩ := hev.self_of_nhds
    set t : ℂ := X w0 k / deriv G w0 k with ht
    set τ : ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w0 (1:ℂ) with hτdef
    have hXG : X w0 = t • deriv G w0 := by
      funext i
      have hk' : deriv G w0 k ≠ 0 := hk
      rw [Pi.smul_apply, smul_eq_mul, ht, div_mul_eq_mul_div, eq_div_iff hk']
      exact hcross i k
    refine ⟨t * τ, hP ?_⟩
    rw [← hXw, hXG, hGw, ← map_smul, ← map_smul, smul_eq_mul]
  -- the two branches of a node are transverse
  have hnode : ∀ z ∈ Z, ξ z = 0 := by
    intro z hz
    obtain ⟨z', hne, hν⟩ := hpartner z hz
    set c := μ z with hcdef
    have hc' : μ z' = c := congrArg Subtype.val hν
    obtain ⟨m, α, β, hcs, hα0, hmaps, hα, hαs, _, _, hproj⟩ := F.geom.nodes c hz
    have hαd : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α c :=
      (hα.contMDiffAt (α.open_source.mem_nhds hcs)).mdifferentiableAt (by simp)
    have hαinj : Function.Injective
        (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α c) := by
      have hαsd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℝ, TotalModel g n) α.symm (α c) :=
        (hαs.contMDiffAt (α.open_target.mem_nhds (α.map_source hcs))).mdifferentiableAt (by simp)
      have hid : α.symm ∘ α =ᶠ[𝓝 c] id := α.eventually_left_inverse hcs
      have h1 := mfderiv_comp c hαsd hαd
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      refine Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ))
        𝓘(ℝ, TotalModel g n) α.symm (α c)) fun v => ?_
      exact (DFunLike.congr_fun h1 v).symm
    have hβ0 : β b = 0 := by
      have h := hproj c hcs
      rw [hfib z, hα0] at h
      rw [h]
      simp
    -- the branch through a preimage of the node
    have hbr : ∀ y : S, μ y = c → ∃ f : ℂ → ℂ × ℂ × (Fin m → ℂ),
        f = α ∘ μ ∘ (chartAt ℂ y).symm ∧
        (∀ᶠ x in 𝓝 (chartAt ℂ y y), x ∈ (chartAt ℂ y).target ∧
          μ ((chartAt ℂ y).symm x) ∈ α.source ∧ (f x).1 * (f x).2.1 = 0 ∧ (f x).2.2 = 0) ∧
        ContDiffAt ℝ 1 f (chartAt ℂ y y) ∧ f (chartAt ℂ y y) = 0 ∧
        Function.Injective (fderiv ℝ f (chartAt ℂ y y)) ∧
        (∀ v : ℂ, fderiv ℝ f (chartAt ℂ y y) v =
          mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α c (Dμ y v)) := by
      intro y hy
      set χ := chartAt ℂ y with hχ
      set f : ℂ → ℂ × ℂ × (Fin m → ℂ) := α ∘ μ ∘ χ.symm with hf
      have hχy : χ.symm (χ y) = y := χ.left_inv (mem_chart_source ℂ y)
      have hcont : ContinuousAt (fun x => μ (χ.symm x)) (χ y) :=
        (hμ.continuous.continuousAt).comp
          (χ.continuousAt_symm (mem_chart_target ℂ y))
      have hev : ∀ᶠ x in 𝓝 (χ y), x ∈ χ.target ∧ μ (χ.symm x) ∈ α.source := by
        refine (χ.open_target.eventually_mem (mem_chart_target ℂ y)).and ?_
        have h : α.source ∈ 𝓝 (μ (χ.symm (χ y))) := by
          rw [hχy, hy]
          exact α.open_source.mem_nhds hcs
        exact hcont.preimage_mem_nhds h
      have hfibx : ∀ᶠ x in 𝓝 (χ y), x ∈ χ.target ∧ μ (χ.symm x) ∈ α.source ∧
          (f x).1 * (f x).2.1 = 0 ∧ (f x).2.2 = 0 := by
        filter_upwards [hev] with x hx
        have h := hproj _ hx.2
        rw [hfib, hβ0] at h
        refine ⟨hx.1, hx.2, ?_, ?_⟩
        · exact (congrArg Prod.fst h).symm
        · exact (congrArg Prod.snd h).symm
      have hψy : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) (α ∘ μ) y := by
        have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) μ y :=
          ((F.geom.norm b).smooth y).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α (μ y) := by
          rw [hy]
          exact hαd
        exact h2.comp y h1
      have hfs : ContDiffAt ℝ ∞ f (χ y) := by
        have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ.symm (χ y) := by
          have h : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ.symm χ.target := contMDiffOn_chart_symm
          exact h.contMDiffAt (χ.open_target.mem_nhds (mem_chart_target ℂ y))
        have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) ∞ μ (χ.symm (χ y)) :=
          (F.geom.norm b).smooth _
        have h3 : ContMDiffAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) ∞ α
            (μ (χ.symm (χ y))) := by
          rw [hχy, hy]
          exact hα.contMDiffAt (α.open_source.mem_nhds hcs)
        have h4 := h3.comp (χ y) (h2.comp (χ y) h1)
        exact contMDiffAt_iff_contDiffAt.1 h4
      have hfderiv : ∀ v : ℂ, fderiv ℝ f (χ y) v =
          mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α c (Dμ y v) := by
        intro v
        have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) μ y :=
          ((F.geom.norm b).smooth y).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α (μ y) := by
          rw [hy]
          exact hαd
        have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) (α ∘ μ) y = fderiv ℝ f (χ y) := by
          rw [hψy.mfderiv]
          simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
            modelWithCornersSelf_coe, range_id, fderivWithin_univ, mfld_simps]
          rfl
        have h4 := DFunLike.congr_fun (mfderiv_comp y h2 h1) v
        rw [h3] at h4
        have h5 : mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α (μ y)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) μ y v) =
            mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, ℂ × ℂ × (Fin m → ℂ)) α c (Dμ y v) := by
          rw [← hDμR y v, hy]
        exact h4.trans h5
      refine ⟨f, rfl, hfibx, hfs.of_le (mod_cast le_top), ?_, ?_, hfderiv⟩
      · show α (μ (χ.symm (χ y))) = 0
        rw [hχy, hy, hα0]
      · intro v v' h
        rw [hfderiv, hfderiv] at h
        exact hDμinj y (hαinj h)
    obtain ⟨f, hf, hfib1, hfs, hf0, hfinj, hfd⟩ := hbr z rfl
    obtain ⟨f', hf', hfib2, hfs', hf0', hfinj', hfd'⟩ := hbr z' hc'
    -- two distinct preimages cannot lie on the same branch
    have hsame : ∀ (π ρ : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ),
        (∀ u u', π u = π u' → ρ u = ρ u' → u.2.2 = u'.2.2 → u = u') →
        (∀ u, π u = 0 ∨ ρ u = 0 ↔ u.1 = 0 ∨ u.2.1 = 0) →
        (∀ v, ρ (fderiv ℝ f (chartAt ℂ z z) v) = 0 ∧ (fderiv ℝ f (chartAt ℂ z z) v).2.2 = 0) →
        (∀ v, ρ (fderiv ℝ f' (chartAt ℂ z' z') v) = 0 ∧
          (fderiv ℝ f' (chartAt ℂ z' z') v).2.2 = 0) → False := by
      intro π ρ hext hprod h1 h2
      have hcomp : ∀ (y : S) (φ : ℂ → ℂ × ℂ × (Fin m → ℂ)), ContDiffAt ℝ 1 φ (chartAt ℂ y y) →
          φ (chartAt ℂ y y) = 0 → Function.Injective (fderiv ℝ φ (chartAt ℂ y y)) →
          (∀ v, ρ (fderiv ℝ φ (chartAt ℂ y y) v) = 0 ∧
            (fderiv ℝ φ (chartAt ℂ y y) v).2.2 = 0) →
          map (π ∘ φ) (𝓝 (chartAt ℂ y y)) = 𝓝 0 ∧
            ∃ U ∈ 𝓝 (chartAt ℂ y y), InjOn (π ∘ φ) U := by
        intro y φ hφ hφ0 hinj h
        have hd : fderiv ℝ (π ∘ φ) (chartAt ℂ y y) =
            π.comp (fderiv ℝ φ (chartAt ℂ y y)) :=
          (π.hasFDerivAt.comp _ (hφ.differentiableAt le_rfl).hasFDerivAt).fderiv
        have hinj' : Function.Injective (fderiv ℝ (π ∘ φ) (chartAt ℂ y y)) := by
          rw [hd]
          refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
          refine (injective_iff_map_eq_zero _).1 hinj v ?_
          refine hext _ 0 ?_ ?_ ?_
          · rw [map_zero]
            exact hv
          · rw [map_zero]
            exact (h v).1
          · exact (h v).2
        have h3 := local_inverse_data (π.contDiff.contDiffAt.comp _ hφ) hinj'
        have h4 : (π ∘ φ) (chartAt ℂ y y) = 0 := by rw [Function.comp_apply, hφ0, map_zero]
        rw [h4] at h3
        exact h3
      obtain ⟨hmap, U, hU, hinjU⟩ := hcomp z f hfs hf0 hfinj h1
      obtain ⟨hmap', _⟩ := hcomp z' f' hfs' hf0' hfinj' h2
      obtain ⟨V, V', hVo, hVo', hzV, hzV', hdisj⟩ := t2_separation hne.symm
      have hnb : ∀ (y : S) (O : Set S), IsOpen O → y ∈ O →
          ∀ᶠ x in 𝓝 (chartAt ℂ y y), (chartAt ℂ y).symm x ∈ O := by
        intro y O hO hyO
        have h : O ∈ 𝓝 ((chartAt ℂ y).symm (chartAt ℂ y y)) := by
          rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
          exact hO.mem_nhds hyO
        exact ((chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)).preimage_mem_nhds h
      set W : Set ℂ := {x | x ∈ U ∧ x ∈ (chartAt ℂ z).target ∧ (chartAt ℂ z).symm x ∈ V ∧
        μ ((chartAt ℂ z).symm x) ∈ α.source ∧ (f x).1 * (f x).2.1 = 0 ∧ (f x).2.2 = 0} with hWdef
      set W' : Set ℂ := {x | x ∈ (chartAt ℂ z').target ∧ (chartAt ℂ z').symm x ∈ V' ∧
        μ ((chartAt ℂ z').symm x) ∈ α.source ∧ (f' x).1 * (f' x).2.1 = 0 ∧ (f' x).2.2 = 0}
        with hW'def
      have hW : W ∈ 𝓝 (chartAt ℂ z z) := by
        filter_upwards [hU, hfib1, hnb z V hVo hzV] with x hx1 hx2 hx3
        exact ⟨hx1, hx2.1, hx3, hx2.2.1, hx2.2.2.1, hx2.2.2.2⟩
      have hW' : W' ∈ 𝓝 (chartAt ℂ z' z') := by
        filter_upwards [hfib2, hnb z' V' hVo' hzV'] with x hx2 hx3
        exact ⟨hx2.1, hx3, hx2.2.1, hx2.2.2.1, hx2.2.2.2⟩
      have hN : (π ∘ f) '' W ∩ (π ∘ f') '' W' ∈ 𝓝 (0:ℂ) := by
        refine inter_mem ?_ ?_
        · rw [← hmap]
          exact image_mem_map hW
        · rw [← hmap']
          exact image_mem_map hW'
      set bad : Set ℂ := insert 0 ((π ∘ f) '' ((chartAt ℂ z) '' Z)) with hbad
      have hbadfin : bad.Finite := ((hZfin.image _).image _).insert 0
      obtain ⟨u, ⟨⟨x, hx, hxu⟩, ⟨x', hx', hxu'⟩⟩, hu⟩ :=
        ((infinite_of_mem_nhds (0:ℂ) hN).diff hbadfin).nonempty
      have hu0 : u ≠ 0 := fun h => hu (Or.inl h)
      have hxu1 : π (f x) = u := hxu
      have hxu2 : π (f' x') = u := hxu'
      have hρ : ∀ q : ℂ × ℂ × (Fin m → ℂ), q.1 * q.2.1 = 0 → π q = u → ρ q = 0 := by
        intro q hq hπ
        rcases (hprod q).2 (mul_eq_zero.1 hq) with h | h
        · exact absurd (hπ.symm.trans h) hu0
        · exact h
      have hff : f x = f' x' := by
        refine hext _ _ (hxu1.trans hxu2.symm) ?_ ?_
        · rw [hρ _ hx.2.2.2.2.1 hxu1, hρ _ hx'.2.2.2.1 hxu2]
        · rw [hx.2.2.2.2.2, hx'.2.2.2.2]
      set y := (chartAt ℂ z).symm x with hy
      set y' := (chartAt ℂ z').symm x' with hy'
      have hμμ : μ y = μ y' := by
        refine α.injOn hx.2.2.2.1 hx'.2.2.1 ?_
        have h := hff
        rw [hf, hf'] at h
        exact h
      have hyZ : y ∉ Z := by
        intro h
        refine hu (Or.inr ⟨x, ⟨y, h, ?_⟩, hxu⟩)
        exact (chartAt ℂ z).right_inv hx.2.1
      have h := huniq y y' hyZ (Subtype.ext hμμ)
      exact Set.disjoint_left.1 hdisj (show y ∈ V from hx.2.2.1)
        (Eq.subst (motive := fun q => q ∈ V') h.symm (show y' ∈ V' from hx'.2.1))
    set π1 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ (ℂ × (Fin m → ℂ))
      with hπ1
    set π2 : ℂ × ℂ × (Fin m → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℝ ℂ (ℂ × (Fin m → ℂ))) with hπ2
    have hext12 : ∀ u u' : ℂ × ℂ × (Fin m → ℂ), π1 u = π1 u' → π2 u = π2 u' →
        u.2.2 = u'.2.2 → u = u' := fun u u' h1 h2 h3 =>
      Prod.ext h1 (Prod.ext h2 h3)
    have hext21 : ∀ u u' : ℂ × ℂ × (Fin m → ℂ), π2 u = π2 u' → π1 u = π1 u' →
        u.2.2 = u'.2.2 → u = u' := fun u u' h1 h2 h3 => hext12 u u' h2 h1 h3
    have hcase := node_derivative_cases (hfs.differentiableAt le_rfl) hf0
      (hfib1.mono fun x hx => hx.2.2)
    have hcase' := node_derivative_cases (hfs'.differentiableAt le_rfl) hf0'
      (hfib2.mono fun x hx => hx.2.2)
    obtain ⟨v, hv⟩ := htan z
    obtain ⟨v', hv'⟩ := htan z'
    have hL : fderiv ℝ f (chartAt ℂ z z) v = fderiv ℝ f' (chartAt ℂ z' z') v' := by
      rw [hfd, hfd', hv, hv', hagree z z' hν.symm]
    have hfin : v = 0 → ξ z = 0 := fun h => by rw [← hv, h, map_zero]
    rcases hcase with h | h <;> rcases hcase' with h' | h'
    · exact (hsame π1 π2 hext12 (fun u => Iff.rfl) h h').elim
    · apply hfin
      refine (injective_iff_map_eq_zero _).1 hfinj v (hext12 _ 0 ?_ ?_ ?_)
      · rw [map_zero, hL]
        exact (h' v').1
      · rw [map_zero]
        exact (h v).1
      · exact (h v).2
    · apply hfin
      refine (injective_iff_map_eq_zero _).1 hfinj v (hext12 _ 0 ?_ ?_ ?_)
      · rw [map_zero]
        exact (h v).1
      · rw [map_zero, hL]
        exact (h' v').1
      · exact (h v).2
    · exact (hsame π2 π1 hext21 (fun u => or_comm) h h').elim
  choose η hη using htan
  set V : A.J → ℂ → ℂ := fun j w =>
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) (η (A.ψ j w)) with hVdef
  have hψκ : ∀ j, ∀ w ∈ ball (0:ℂ) 4,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (V j w) = η (A.ψ j w) := by
    intro j w hw
    have hκw : A.κ j (A.ψ j w) = w := A.κψ j w hw
    have hψ' : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) (A.κ j (A.ψ j w)) := by
      rw [hκw]
      exact hψd j w hw
    have hid : A.ψ j ∘ A.κ j =ᶠ[𝓝 (A.ψ j w)] id := by
      filter_upwards [(hopen j).mem_nhds (mem_image_of_mem _ hw)] with y hy
      obtain ⟨u, hu, rfl⟩ := hy
      simp only [Function.comp_apply, id_eq]
      rw [A.κψ j u hu]
    have h := mfderiv_comp (A.ψ j w) hψ' (hκd j w hw)
    rw [hid.mfderiv_eq, mfderiv_id, hκw] at h
    exact (DFunLike.congr_fun h (η (A.ψ j w))).symm
  have hVdiff : ∀ j, ∀ w0 ∈ ball (0:ℂ) 4, DifferentiableAt ℂ (V j) w0 := by
    intro j w0 hw0
    obtain ⟨X, G, hX, hG', hne, hev⟩ := hloc j w0 hw0
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hk' : ∀ᶠ w in 𝓝 w0, deriv G w k ≠ 0 :=
      ((continuous_apply k).continuousAt.comp hG'.continuousAt).eventually_ne hk
    have hVeq : V j =ᶠ[𝓝 w0] fun w => X w k / deriv G w k := by
      filter_upwards [hev, hk'] with w hw hwk
      obtain ⟨hwb, P, _, hXw, hGw, _⟩ := hw
      have h1 : X w = V j w • deriv G w := by
        rw [hXw, ← hη, ← hψκ j w hwb, hψlin, hGw, ← map_smul, ← map_smul]
      rw [h1, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hwk, mul_one]
    exact (((differentiableAt_pi.1 hX) k).div ((differentiableAt_pi.1 hG') k) hk).congr_of_eventuallyEq
      hVeq
  have h74 : closedBall (0:ℂ) (7/4) ⊆ ball (0:ℂ) 4 := closedBall_subset_ball (by norm_num)
  have hbd : ∀ j, ∃ C, ∀ w ∈ closedBall (0:ℂ) (7/4), ‖V j w‖ ≤ C := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      fun w hw => (hVdiff j w (h74 hw)).continuousAt.continuousWithinAt
  choose C hC using hbd
  have hmarkfin : {z : S | ∃ i, μ z = F.F.mark i b}.Finite := by
    have : {z : S | ∃ i, μ z = F.F.mark i b} = ⋃ i, {z : S | μ z = F.F.mark i b} := by
      ext z
      simp
    rw [this]
    refine finite_iUnion fun i => Set.Subsingleton.finite ?_
    intro z hz w hw
    refine huniq z w (fun h => h ?_) (Subtype.ext (hz.trans hw.symm))
    rw [show μ z = F.F.mark i b from hz]
    exact F.geom.marked_smooth i b
  set Sm : Finset S := (hmarkfin.union hZfin).toFinset with hSm
  have hSmξ : ∀ z ∈ Sm, ξ z = 0 := by
    intro z hz
    rw [hSm, Set.Finite.mem_toFinset] at hz
    rcases hz with ⟨i, hi⟩ | hz
    · exact hmarks i _ hi
    · exact hnode z hz
  have hVzero : ∀ j, ∀ w ∈ ball (0:ℂ) 4, ξ (A.ψ j w) = 0 → V j w = 0 := by
    intro j w _ h
    have h' : η (A.ψ j w) = 0 :=
      hDμinj _ (((hη _).trans h).trans (map_zero (Dμ (A.ψ j w))).symm)
    show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) (η (A.ψ j w)) = 0
    rw [h']
    exact map_zero _
  have h744 : ball (0:ℂ) (7/4) ⊆ ball (0:ℂ) 4 := ball_subset_ball (by norm_num)
  have hfield : Nonempty (AtlasField A.toDiscAtlas Sm) := by
    refine ⟨{
      V := V
      C := ∑ j, |C j|
      diff := fun j w hw => (hVdiff j w (h744 hw)).differentiableWithinAt
      bound := fun j w hw => ?_
      ne := ?_
      fixed := fun j w hw hS => ?_
      compat := fun i j z w hz hw h => ?_ }⟩
    · calc ‖V j w‖ ≤ C j := hC j w (ball_subset_closedBall hw)
        _ ≤ |C j| := le_abs_self _
        _ ≤ ∑ j, |C j| :=
          Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    · obtain ⟨j, w, hw, hjw⟩ := A.cover z0
      refine ⟨j, w, ball_subset_closedBall hw, fun h => hz0 ?_⟩
      have hw4 : w ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hw
      have h1 := hψκ j w hw4
      rw [h, map_zero] at h1
      rw [← hjw, ← hη, ← h1]
      exact map_zero _
    · exact hVzero j w (h744 hw) (hSmξ _ hS)
    · have hz4 := h744 hz
      have hw4 := h744 hw
      have hκj : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ i z) := by
        rw [h]
        exact hκd j w hw4
      have hc := mfderiv_comp z hκj (hψd i z hz4)
      rw [mfderiv_eq_fderiv] at hc
      have h1 : fderiv ℂ (A.κ j ∘ A.ψ i) z (V i z) = V j w := by
        refine (DFunLike.congr_fun hc (V i z)).trans ?_
        show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ i z)
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ i) z (V i z)) = _
        rw [hψκ i z hz4, h]
      have h2 : fderiv ℂ (A.κ j ∘ A.ψ i) z (V i z) = V i z * deriv (A.κ j ∘ A.ψ i) z := by
        have h3 := (fderiv ℂ (A.κ j ∘ A.ψ i) z).map_smul (V i z) (1:ℂ)
        rw [smul_eq_mul, mul_one, smul_eq_mul, fderiv_deriv] at h3
        exact h3
      rw [← h1, h2, mul_comm]
      rfl
  obtain ⟨Fld⟩ := hfield
  obtain ⟨Ψ, hΨc, hΨh, _, hΨ0, hΨa, hΨS, t1, x1, hmove⟩ := flow_of_field A Fld
  let Ψd : ℂ → S ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ S := fun t =>
    { toFun := Ψ t
      invFun := Ψ (-t)
      left_inv := fun x => by rw [← hΨa, neg_add_cancel, hΨ0]
      right_inv := fun x => by rw [← hΨa, add_neg_cancel, hΨ0]
      contMDiff_toFun := hΨh t
      contMDiff_invFun := hΨh (-t) }
  let Φ : ℂ → Γ.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.curve.N := fun t =>
    ((F.norm b).trans (Ψd t)).trans (F.norm b).symm
  have hΦapp : ∀ t a, Φ t a = (F.norm b).symm (Ψ t (F.norm b a)) := fun _ _ => rfl
  have hΦinv : ∀ t a, Φ (-t) (Φ t a) = a := by
    intro t a
    rw [hΦapp, hΦapp, (F.norm b).apply_symm_apply, ← hΨa, neg_add_cancel, hΨ0,
      (F.norm b).symm_apply_apply]
  have hΦbr : ∀ t a a', a ≠ a' → Γ.curve.ν a = Γ.curve.ν a' → Φ t a = a := by
    intro t a a' hne h
    have hZ : F.norm b a ∈ Z := by
      by_contra hz
      have h' : (F.geom.norm b).ν (F.norm b a) = (F.geom.norm b).ν (F.norm b a') := by
        rw [← hdesc, ← hdesc, h]
      exact hne ((F.norm b).injective (huniq _ _ hz h'))
    have hmem : F.norm b a ∈ Sm := by
      rw [hSm, Set.Finite.mem_toFinset]
      exact Or.inr hZ
    rw [hΦapp, hΨS t _ hmem]
    exact (F.norm b).symm_apply_apply a
  have hΦresp : ∀ t a a', Γ.curve.ν a = Γ.curve.ν a' → Γ.curve.ν (Φ t a) = Γ.curve.ν (Φ t a') := by
    intro t a a' h
    by_cases hne : a = a'
    · rw [hne]
    · rw [hΦbr t a a' hne h, hΦbr t a' a (Ne.symm hne) h.symm, h]
  set s : Γ.curve.C → Γ.curve.N := Function.surjInv Γ.curve.ν_surjective with hs
  have hsν : ∀ c, Γ.curve.ν (s c) = c := Function.surjInv_eq Γ.curve.ν_surjective
  have hHfun : ∀ t a, Γ.curve.ν (Φ t (s (Γ.curve.ν a))) = Γ.curve.ν (Φ t a) := fun t a =>
    hΦresp t _ _ (hsν _)
  have hcancel : ∀ t c, Γ.curve.ν (Φ (-t) (s (Γ.curve.ν (Φ t (s c))))) = c := by
    intro t c
    rw [hHfun, hΦinv, hsν]
  let H : ℂ → Equiv.Perm Γ.curve.C := fun t =>
    { toFun := fun c => Γ.curve.ν (Φ t (s c))
      invFun := fun c => Γ.curve.ν (Φ (-t) (s c))
      left_inv := fun c => hcancel t c
      right_inv := fun c => by
        have h := hcancel (-t) c
        rwa [neg_neg] at h }
  have hHν : ∀ t a, H t (Γ.curve.ν a) = Γ.curve.ν (Φ t a) := fun t a => hHfun t a
  have hHmark : ∀ t i, H t (Γ.mark i) = Γ.mark i := by
    intro t i
    obtain ⟨a, ha⟩ := Γ.curve.ν_surjective (Γ.mark i)
    have hmem : F.norm b a ∈ Sm := by
      rw [hSm, Set.Finite.mem_toFinset]
      refine Or.inl ⟨i, ?_⟩
      have h1 := hdesc a
      rw [ha] at h1
      exact (congrArg Subtype.val h1).symm.trans (F.mark b i)
    have hfix : Φ t a = a := by
      rw [hΦapp, hΨS t _ hmem]
      exact (F.norm b).symm_apply_apply a
    rw [← ha, hHν, hfix]
  have hfinG : Finite (automorphismGroup (markedRelation g n) Γ) := (F.obj b).property
  have hHmem : ∀ t, ∃ σ : automorphismGroup (markedRelation g n) Γ,
      (σ.val : Equiv.Perm Γ.curve.C) = H t := by
    intro t
    exact ⟨⟨H t, ⟨{ lift := Φ t, hom := H t, hom_ν := hHν t, hom_mark := hHmark t }, rfl⟩,
      hHmark t⟩, rfl⟩
  have hconst : ∀ t a, Φ t a = a := by
    intro t a
    have hcont : Continuous fun s => Φ s a := by
      simp only [hΦapp]
      exact (F.norm b).symm.continuous.comp
        (hΨc.comp (continuous_id.prod_mk continuous_const))
    have hrange : (range fun s => Φ s a).Finite := by
      refine (finite_iUnion fun σ : automorphismGroup (markedRelation g n) Γ =>
        hfibfin ((σ.val : Equiv.Perm Γ.curve.C) (Γ.curve.ν a))).subset ?_
      rintro _ ⟨r, rfl⟩
      obtain ⟨σ, hσ⟩ := hHmem r
      refine mem_iUnion.2 ⟨σ, ?_⟩
      show Γ.curve.ν (Φ r a) = (σ.val : Equiv.Perm Γ.curve.C) (Γ.curve.ν a)
      exact ((DFunLike.congr_fun hσ _).trans (hHν r a)).symm
    have hsub : (range fun s => Φ s a).Subsingleton := by
      rw [← Set.not_nontrivial_iff]
      exact fun h => ((isPreconnected_range hcont).infinite_of_nontrivial h) hrange
    have h0 : Φ 0 a = a := by
      rw [hΦapp, hΨ0]
      exact (F.norm b).symm_apply_apply a
    exact (hsub (mem_range_self t) (mem_range_self 0)).trans h0
  apply hmove
  have h := hconst t1 ((F.norm b).symm x1)
  rw [hΦapp, (F.norm b).apply_symm_apply] at h
  exact (F.norm b).symm.injective h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic
