import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Normal
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy

/-! Invariance of the chains of a Floer piece under the reparametrizations which occur in an
isomorphism of trajectories: biholomorphisms of the bubble spheres and translations of the main
cylinder.  Both are modulo singular boundaries. -/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CutoffHomotopy

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full.AN

variable {X : Type} [TopologicalSpace X]

/-- Two sphere maps with the same pushforward of the fundamental class have homologous chains. -/
theorem sphereChain_sub_mem_of_homologyMap_eq (g₁ g₂ : C(RiemannSphere, X))
    (h : homologyMap g₁ 2 sphereFundClass = homologyMap g₂ 2 sphereFundClass) :
    AN.sphereChain g₁ - AN.sphereChain g₂ ∈ AN.FloerCap.boundaries X := by
  rw [← chainToFloer_push_sphereParamCycle g₁, ← chainToFloer_push_sphereParamCycle g₂,
    ← map_sub, ← mem_relBoundaries_iff_mem_floerBoundaries]
  exact (Submodule.Quotient.eq
    (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)).mp h

/-- A biholomorphism of the sphere does not change the class of a sphere. -/
theorem sphereChain_comp_biholo (f : C(RiemannSphere, X)) (m : SphereAut) :
    AN.sphereChain (fun x => f (m x)) - AN.sphereChain f ∈ AN.FloerCap.boundaries X := by
  let μ : C(RiemannSphere, RiemannSphere) := ⟨m, m.continuous⟩
  have h1 : AN.IsFundamentalClass AN.riemannSphereSurface
      (homologyMap μ 2 sphereFundClass) :=
    ClassBiholo.Basic.proved AN.riemannSphereSurface AN.riemannSphereSurface m
      isFundamentalClass_sphereFundClass
  have h2 : homologyMap μ 2 sphereFundClass = sphereFundClass :=
    fundamentalClass_unique AN.riemannSphereSurface h1 isFundamentalClass_sphereFundClass
  have h3 : homologyMap (f.comp μ) 2 sphereFundClass = homologyMap f 2 sphereFundClass := by
    rw [homologyMap_comp μ f, h2]
  exact sphereChain_sub_mem_of_homologyMap_eq (f.comp μ) f h3

/-! ### Translation of the cylinder coordinate -/

/-- The displacement of the radial coordinate `ρ` induced by the translation `s ↦ s + σ`, where
`s = ρ / (1 - ρ²)`. -/
def radialDelta (σ ρ : ℝ) : ℝ :=
  if |ρ| ≤ 1 then
    2 * (ρ + σ * (1 - ρ ^ 2)) /
      ((1 - ρ ^ 2) + Real.sqrt ((1 - ρ ^ 2) ^ 2 + 4 * (ρ + σ * (1 - ρ ^ 2)) ^ 2)) - ρ
  else 0

theorem radialDen_pos (σ ρ : ℝ) (h : |ρ| ≤ 1) :
    0 < (1 - ρ ^ 2) + Real.sqrt ((1 - ρ ^ 2) ^ 2 + 4 * (ρ + σ * (1 - ρ ^ 2)) ^ 2) := by
  have hq : 0 ≤ 1 - ρ ^ 2 := by
    have := abs_le.1 h
    nlinarith only [this.1, this.2]
  rcases hq.lt_or_eq with hq | hq
  · exact add_pos_of_pos_of_nonneg hq (Real.sqrt_nonneg _)
  · have hρ : ρ ^ 2 = 1 := by linarith only [hq]
    rw [← hq]
    rw [zero_add]
    apply Real.sqrt_pos.2
    nlinarith only [hρ]

theorem radialDelta_of_abs_eq_one (σ ρ : ℝ) (h : |ρ| = 1) : radialDelta σ ρ = 0 := by
  have hρ : ρ ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
  have hq : 1 - ρ ^ 2 = 0 := by rw [hρ, sub_self]
  have hs : Real.sqrt (4 * ρ ^ 2) = 2 := by
    rw [hρ, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold radialDelta
  rw [if_pos h.le, hq]
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, hs]
  ring

theorem radialDelta_of_one_le (σ ρ : ℝ) (h : 1 ≤ |ρ|) : radialDelta σ ρ = 0 := by
  rcases h.lt_or_eq with h | h
  · unfold radialDelta
    rw [if_neg (not_le.2 h)]
  · exact radialDelta_of_abs_eq_one σ ρ h.symm

theorem add_radialDelta (σ ρ : ℝ) (h : |ρ| < 1) :
    ρ + radialDelta σ ρ = rhoOfS (ρ / (1 - ρ ^ 2) + σ) := by
  have hq : 0 < 1 - ρ ^ 2 := by
    have := abs_lt.1 h
    nlinarith only [this.1, this.2]
  have hs : ρ / (1 - ρ ^ 2) + σ = (ρ + σ * (1 - ρ ^ 2)) / (1 - ρ ^ 2) := by
    rw [add_div, mul_div_cancel_right₀ _ hq.ne']
  have hsqrt : Real.sqrt (1 + 4 * ((ρ + σ * (1 - ρ ^ 2)) / (1 - ρ ^ 2)) ^ 2) =
      Real.sqrt ((1 - ρ ^ 2) ^ 2 + 4 * (ρ + σ * (1 - ρ ^ 2)) ^ 2) / (1 - ρ ^ 2) := by
    have e : 1 + 4 * ((ρ + σ * (1 - ρ ^ 2)) / (1 - ρ ^ 2)) ^ 2 =
        ((1 - ρ ^ 2) ^ 2 + 4 * (ρ + σ * (1 - ρ ^ 2)) ^ 2) / (1 - ρ ^ 2) ^ 2 := by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hq.ne'), add_mul, one_mul, mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hq.ne')]
    rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hq.le]
  have hden := radialDen_pos σ ρ h.le
  unfold radialDelta rhoOfS
  rw [if_pos h.le, add_sub_cancel, hs, hsqrt]
  generalize Real.sqrt ((1 - ρ ^ 2) ^ 2 + 4 * (ρ + σ * (1 - ρ ^ 2)) ^ 2) = r at hden ⊢
  generalize ρ + σ * (1 - ρ ^ 2) = p
  generalize 1 - ρ ^ 2 = q at hq hden ⊢
  have e : 1 + r / q = (q + r) / q := by rw [add_div, div_self hq.ne']
  rw [e, mul_div_assoc', div_div_div_cancel_right₀ hq.ne']

theorem continuous_radialDelta (σ : ℝ) : Continuous (radialDelta σ) := by
  have hf : Continuous (fun ρ : ℝ => |ρ|) := continuous_abs
  refine continuous_if_le hf continuous_const ?_ continuousOn_const ?_
  · have hnum : Continuous (fun ρ : ℝ => 2 * (ρ + σ * (1 - ρ ^ 2))) := by fun_prop
    have hden : Continuous (fun ρ : ℝ => (1 - ρ ^ 2) +
        Real.sqrt ((1 - ρ ^ 2) ^ 2 + 4 * (ρ + σ * (1 - ρ ^ 2)) ^ 2)) := by
      refine Continuous.add (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop))
    exact (hnum.continuousOn.div hden.continuousOn
      (fun ρ hρ => (radialDen_pos σ ρ hρ).ne')).sub continuousOn_id
  · intro ρ hρ
    have h := radialDelta_of_abs_eq_one σ ρ hρ
    unfold radialDelta at h
    rwa [if_pos hρ.le] at h

/-- The radial factor on the plane. -/
def radialPlane (σ τ : ℝ) (z : ℂ) : ℂ :=
  z * (Real.exp (τ * radialDelta σ (Real.log ‖z‖)) : ℂ)

theorem radialPlane_of_norm (σ τ : ℝ) (z : ℂ)
    (h : ‖z‖ ≤ Real.exp (-1) ∨ Real.exp 1 ≤ ‖z‖) : radialPlane σ τ z = z := by
  by_cases hz : z = 0
  · simp [radialPlane, hz]
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : 1 ≤ |Real.log ‖z‖| := by
    rcases h with h | h
    · have := (Real.log_le_iff_le_exp hpos).2 h
      exact le_abs.2 (Or.inr (by linarith only [this]))
    · have := (Real.le_log_iff_exp_le hpos).2 h
      exact le_abs.2 (Or.inl this)
  unfold radialPlane
  rw [radialDelta_of_one_le σ _ h1, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]

theorem continuous_radialPlane (σ : ℝ) :
    Continuous (fun p : ℝ × ℂ => radialPlane σ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, z⟩
  by_cases hz : z = 0
  · have hU : {p : ℝ × ℂ | ‖p.2‖ < Real.exp (-1)} ∈ 𝓝 (τ, z) := by
      apply (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      change ‖z‖ < Real.exp (-1)
      rw [hz, norm_zero]
      exact Real.exp_pos _
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [hU] with p hp
    exact (radialPlane_of_norm σ p.1 p.2 (Or.inl (le_of_lt hp))).symm
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hlog : ContinuousAt (fun p : ℝ × ℂ => Real.log ‖p.2‖) (τ, z) :=
      ContinuousAt.comp (g := Real.log) (f := fun p : ℝ × ℂ => ‖p.2‖)
        (Real.continuousAt_log hn) (continuous_norm.comp continuous_snd).continuousAt
    have hδ : ContinuousAt (fun p : ℝ × ℂ => radialDelta σ (Real.log ‖p.2‖)) (τ, z) :=
      (continuous_radialDelta σ).continuousAt.comp hlog
    unfold radialPlane
    exact continuous_snd.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_exp.continuousAt.comp (continuous_fst.continuousAt.mul hδ)))

/-- The radial reparametrization of the sphere. -/
def radialFun (σ τ : ℝ) : RiemannSphere → RiemannSphere
  | OnePoint.infty => OnePoint.infty
  | OnePoint.some z => OnePoint.some (radialPlane σ τ z)

theorem continuous_radialFun (σ : ℝ) :
    Continuous (fun p : ℝ × RiemannSphere => radialFun σ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, w⟩
  induction w using OnePoint.rec with
  | infty =>
    have hK : IsClosed ((OnePoint.some : ℂ → RiemannSphere) '' closedBall 0 (Real.exp 1)) :=
      ((isCompact_closedBall (0 : ℂ) (Real.exp 1)).image OnePoint.continuous_coe).isClosed
    have hU : {p : ℝ × RiemannSphere |
        p.2 ∉ (OnePoint.some : ℂ → RiemannSphere) '' closedBall 0 (Real.exp 1)} ∈
        𝓝 (τ, (OnePoint.infty : RiemannSphere)) := by
      apply (hK.isOpen_compl.preimage continuous_snd).mem_nhds
      rintro ⟨y, _, hy⟩
      exact OnePoint.coe_ne_infty y hy
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [hU] with p hp
    obtain ⟨t, x⟩ := p
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      have hz : Real.exp 1 ≤ ‖z‖ := by
        by_contra hlt
        exact hp ⟨z, mem_closedBall_zero_iff.2 (le_of_not_le hlt), rfl⟩
      exact congrArg OnePoint.some (radialPlane_of_norm σ t z (Or.inr hz)).symm
  | coe z =>
    have hemb : Topology.IsOpenEmbedding
        (Prod.map (id : ℝ → ℝ) (OnePoint.some : ℂ → RiemannSphere)) :=
      (Homeomorph.refl ℝ).isOpenEmbedding.prodMap OnePoint.isOpenEmbedding_coe
    change ContinuousAt _ (Prod.map (id : ℝ → ℝ) (OnePoint.some : ℂ → RiemannSphere) (τ, z))
    rw [← hemb.continuousAt_iff]
    exact (OnePoint.continuous_coe.comp (continuous_radialPlane σ)).continuousAt

/-- The radial reparametrization as a continuous map. -/
def radialMap (σ : ℝ) : C(RiemannSphere, RiemannSphere) :=
  ⟨radialFun σ 1,
    (continuous_radialFun σ).comp (continuous_const.prod_mk continuous_id)⟩

theorem radialMap_homotopic (σ : ℝ) :
    ContinuousMap.Homotopic (radialMap σ) (ContinuousMap.id RiemannSphere) := by
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => radialFun σ (p.1 : ℝ) p.2
    continuous_toFun := (continuous_radialFun σ).comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)
    map_zero_left := fun x => ?_
    map_one_left := fun x => rfl }⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change OnePoint.some (radialPlane σ 0 z) = OnePoint.some z
    unfold radialPlane
    rw [zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one]

/-- Translating the cylinder coordinate does not change the class of the annulus chain. -/
theorem annulusChain_shift {U V : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (D₀ : AN.FloerCap γ₀) (D₁ : AN.FloerCap γ₁) (σ : ℝ)
    (hV : ∀ θ s, V (θ, s) = U (θ, s + σ)) :
    AN.annulusChain (AN.compactifiedCylinderMap V
        (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t))) -
      AN.annulusChain (AN.compactifiedCylinderMap U
        (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t))) ∈
      AN.FloerCap.boundaries X := by
  let T := canonicalTriangleChart
  let E₀ := toCap T D₀
  let E₁ := toCap T D₁
  have hVc : Continuous V := by
    have : V = fun q => U (q.1, q.2 + σ) := funext fun q => hV q.1 q.2
    rw [this]
    exact hU.comp (continuous_fst.prod_mk (continuous_snd.add continuous_const))
  have hnegV : AN.TendstoLoopUniformly V (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot := by
    intro W hW hmem
    have ht : Tendsto (fun s : ℝ => s + σ) atBot atBot :=
      tendsto_atBot_add_const_right atBot σ tendsto_id
    refine (ht.eventually (hneg W hW hmem)).mono fun s hs t => ?_
    rw [hV]
    exact hs t
  have hposV : AN.TendstoLoopUniformly V (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop := by
    intro W hW hmem
    have ht : Tendsto (fun s : ℝ => s + σ) atTop atTop :=
      tendsto_atTop_add_const_right atTop σ tendsto_id
    refine (ht.eventually (hpos W hW hmem)).mono fun s hs t => ?_
    rw [hV]
    exact hs t
  let gU := stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁
  let gV := stdCappedSphere hVc hγ₀ hγ₁ hnegV hposV E₀ E₁
  have hg : gV = gU.comp (radialMap σ) := by
    refine ContinuousMap.ext fun x => ?_
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change stdCappedSphereFun V γ₀ γ₁ E₀ E₁ (OnePoint.some z) =
        stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (OnePoint.some (radialPlane σ 1 z))
      by_cases h1 : ‖z‖ ≤ Real.exp (-1)
      · rw [radialPlane_of_norm σ 1 z (Or.inl h1)]
        simp only [stdCappedSphereFun]
        rw [dif_pos h1, dif_pos h1]
      by_cases h2 : Real.exp 1 ≤ ‖z‖
      · rw [radialPlane_of_norm σ 1 z (Or.inr h2)]
        simp only [stdCappedSphereFun]
        rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      have hpos' : 0 < ‖z‖ := lt_trans (Real.exp_pos _) (not_le.1 h1)
      have hρ : |Real.log ‖z‖| < 1 :=
        abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hpos').2 (not_le.1 h1),
          (Real.log_lt_iff_lt_exp hpos').2 (not_le.1 h2)⟩
      have hnorm : ‖radialPlane σ 1 z‖ =
          Real.exp (Real.log ‖z‖ + radialDelta σ (Real.log ‖z‖)) := by
        unfold radialPlane
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
          Real.exp_add, Real.exp_log hpos']
      have harg : Complex.arg (radialPlane σ 1 z) = Complex.arg z := by
        unfold radialPlane
        exact Complex.arg_mul_real (Real.exp_pos _) z
      have hb := rhoOfS_bounds (Real.log ‖z‖ / (1 - (Real.log ‖z‖) ^ 2) + σ)
      rw [← add_radialDelta σ _ hρ] at hb
      have h1' : ¬ ‖radialPlane σ 1 z‖ ≤ Real.exp (-1) := by
        rw [hnorm, Real.exp_le_exp, not_le]
        exact hb.1
      have h2' : ¬ Real.exp 1 ≤ ‖radialPlane σ 1 z‖ := by
        rw [hnorm, Real.exp_le_exp, not_le]
        exact hb.2
      simp only [stdCappedSphereFun]
      rw [dif_neg h1, dif_neg h2, dif_neg h1', dif_neg h2', harg, hnorm, Real.log_exp]
      have hb' := abs_lt.1 hρ
      unfold AN.compactifiedCylinderMap
      dsimp only
      rw [if_neg (not_le.2 hb'.1), if_neg (not_le.2 hb'.2), if_neg (not_le.2 hb.1),
        if_neg (not_le.2 hb.2), add_radialDelta σ _ hρ, rhoOfS_div, hV]
  have hhom : ContinuousMap.Homotopic gV gU := by
    rw [hg]
    have := (radialMap_homotopic σ).hcomp (ContinuousMap.Homotopic.refl gU)
    rwa [ContinuousMap.comp_id] at this
  have h3 := sphereChain_sub_mem_of_homologyMap_eq gV gU
    (ClassHomotopy.Basic.proved hhom sphereFundClass)
  have h1 := sphereChain_stdCappedSphere T hVc hγ₀ hγ₁ hnegV hposV E₀ E₁
  have h2 := sphereChain_stdCappedSphere T hU hγ₀ hγ₁ hneg hpos E₀ E₁
  have key := add_mem (sub_mem h3 h1) h2
  convert key using 1
  abel

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
end
