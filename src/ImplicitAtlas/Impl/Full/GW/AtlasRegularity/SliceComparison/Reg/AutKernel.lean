import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.AutFlow
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.SmoothLift
import ImplicitAtlas.Impl.Full.GW.LiftUniqueness.Main

/-!
# Automorphism Kernel Surjectivity (`AutKernel`)

Uses `exists_aut_flow`, `smooth_lift_of_aut`, and `LiftUniqueness` to show that along any smooth
1-parameter family of curve automorphisms `Φ : ℝ → MarkedCurve.Iso a.domain a.domain`, the lifted
curve `γ : ℝ → M.U` satisfies `b.F (γ t, b.center.2) = 0` near `0`, hence `(u_aut, 0) ∈ ker (dF)`.
Combining with `stab.transverse` gives surjectivity onto the normal spaces of `stab.D` at each
stabilizing point `stab.y j₀` while vanishing at all `stab.y j` (`j ≠ j₀`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

section AutKernel

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

private lemma iso_lift_contMDiff_real (Φ : MarkedCurve.Iso a.domain a.domain) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.lift :=
  contMDiff_real_of_complex Φ.lift.contMDiff

private lemma iso_lift_symm_contMDiff_real (Φ : MarkedCurve.Iso a.domain a.domain) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ.lift.symm :=
  contMDiff_real_of_complex Φ.lift.symm.contMDiff

private lemma iso_lift_mdiff (Φ : MarkedCurve.Iso a.domain a.domain) (z : a.domain.curve.N) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z :=
  (iso_lift_contMDiff_real Φ).mdifferentiable (by simp) z

private lemma iso_lift_symm_mdiff (Φ : MarkedCurve.Iso a.domain a.domain) (z : a.domain.curve.N) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift.symm z :=
  (iso_lift_symm_contMDiff_real Φ).mdifferentiable (by simp) z

private lemma iso_mfderiv_lift_symm_comp (Φ : MarkedCurve.Iso a.domain a.domain)
    (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift (Φ.lift.symm z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift.symm z v) = v := by
  have hcomp := mfderiv_comp z (iso_lift_mdiff Φ (Φ.lift.symm z)) (iso_lift_symm_mdiff Φ z)
  have hid : (⇑Φ.lift ∘ ⇑Φ.lift.symm) = id := funext fun y => Φ.lift.apply_symm_apply y
  have h := congrArg (fun L => L v) hcomp
  rw [hid, mfderiv_id] at h
  exact h.symm

private lemma iso_mfderiv_lift_j (Φ : MarkedCurve.Iso a.domain a.domain)
    (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z (a.domain.curve.surface.j z v) =
      a.domain.curve.surface.j (Φ.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z v) := by
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.lift z (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.lift z) :=
    (Φ.lift.contMDiff.mdifferentiable (by simp) z).hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.lift z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z Φ.lift)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.lift z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf.restrictScalars ℝ)
  rw [hhasR.mfderiv]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.lift z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.lift z) vC
  exact map_smul _ Complex.I vC

private lemma iso_mfderiv_comp_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace F Z]
    (Φ : MarkedCurve.Iso a.domain a.domain) (f : a.domain.curve.N → Z)
    (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (f ∘ Φ.lift) z v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f (Φ.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z v) := by
  by_cases hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f (Φ.lift z)
  · exact congrArg (fun L => L v) (mfderiv_comp z hg (iso_lift_mdiff Φ z))
  · have hgl : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (f ∘ Φ.lift) z := by
      intro hcomp
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ((f ∘ Φ.lift) ∘ Φ.lift.symm) (Φ.lift z) :=
        MDifferentiableAt.comp (Φ.lift z) (by simpa [Φ.lift.symm_apply_apply] using hcomp)
          (iso_lift_symm_mdiff Φ (Φ.lift z))
      have h2 : (f ∘ Φ.lift) ∘ Φ.lift.symm = f :=
        funext fun y => by simp [Function.comp_apply, Φ.lift.apply_symm_apply]
      rw [h2] at h1; exact hg h1
    rw [mfderiv_zero_of_not_mdifferentiableAt hgl, mfderiv_zero_of_not_mdifferentiableAt hg]; rfl

private lemma iso_mem_specialPoints_iff (Φ : MarkedCurve.Iso a.domain a.domain)
    (z : a.domain.curve.C) :
    Φ.hom z ∈ specialPoints a.domain ↔ z ∈ specialPoints a.domain := by
  unfold specialPoints
  simp only [Set.mem_union, Set.mem_range, Φ.mem_nodes_iff]
  refine or_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ⟨i, Φ.hom.injective (by rw [Φ.hom_mark, hi])⟩,
    fun ⟨i, hi⟩ => ⟨i, hi ▸ (Φ.hom_mark i).symm⟩⟩

private lemma iso_movingIdentification_pull (Φ : MarkedCurve.Iso a.domain a.domain)
    (d : ThickeningDatum g n atlas J) (u : a.domain.curve.C → X) (φ : a.domain.curve.C → d.C)
    (h : movingIdentification d a.domain u φ) :
    movingIdentification d a.domain (u ∘ Φ.hom) (φ ∘ Φ.hom) := by
  obtain ⟨hbdry, htrans, m, f, hφ, hinc⟩ := h
  refine ⟨?_, ?_, m, Φ.trans f, fun z => hφ (Φ.hom z), fun z => hinc (Φ.hom z)⟩
  · ext z
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
    intro hz
    have : Φ.hom z ∈ u ⁻¹' d.D.bdry := hz
    rwa [hbdry] at this
  · intro z hz
    obtain ⟨hns, hsurj⟩ := htrans (Φ.hom z) hz
    have hns_a : z ∉ specialPoints a.domain := fun hza => hns ((iso_mem_specialPoints_iff Φ z).mpr hza)
    refine ⟨hns_a, ?_⟩
    rw [normalDerivative_surjective_iff] at hsurj ⊢
    have hbr : branchAt a.domain (Φ.hom z) = Φ.lift (branchAt a.domain z) :=
      branchAt_unique a.domain (Φ.hom z) hns (Φ.lift (branchAt a.domain z))
        (by rw [← Φ.hom_ν, branchAt_spec])
    have heq_f : (u ∘ Φ.hom) ∘ a.domain.curve.ν = (u ∘ a.domain.curve.ν) ∘ Φ.lift :=
      funext fun q => by simp only [Function.comp_apply, Φ.hom_ν]
    have hcd : ∀ (q' : a.domain.curve.N) (_ : q' = Φ.lift (branchAt a.domain z)) (v : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ((u ∘ Φ.hom) ∘ a.domain.curve.ν) (branchAt a.domain z) v =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ a.domain.curve.ν) q'
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift (branchAt a.domain z) v) := by
      rintro _ rfl v
      have hc := iso_mfderiv_comp_lift (F := V) Φ (u ∘ a.domain.curve.ν) (branchAt a.domain z) v
      rwa [← heq_f] at hc
    have hrange : LinearMap.range (curveDerivative (V := V) a.domain (u ∘ Φ.hom) z) =
        LinearMap.range (curveDerivative (V := V) a.domain u (Φ.hom z)) := by
      ext w; simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift (branchAt a.domain z) v, (hcd _ hbr v).symm⟩
      · rintro ⟨v', rfl⟩
        refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift.symm (Φ.lift (branchAt a.domain z)) v', ?_⟩
        change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ((u ∘ Φ.hom) ∘ a.domain.curve.ν) (branchAt a.domain z) _ =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ a.domain.curve.ν) (branchAt a.domain (Φ.hom z)) v'
        have hc := iso_mfderiv_lift_symm_comp Φ (Φ.lift (branchAt a.domain z)) v'
        rw [Φ.lift.symm_apply_apply] at hc
        rw [hcd _ hbr]; exact congrArg _ hc
    rwa [hrange]

private lemma iso_normalizedDbar_comp_lift (Φ : MarkedCurve.Iso a.domain a.domain)
    (u : a.domain.curve.C → X) (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    normalizedDbar J a.domain.curve.surface a.domain.curve.ν (u ∘ Φ.hom) z v =
      normalizedDbar J a.domain.curve.surface a.domain.curve.ν u (Φ.lift z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z v) := by
  unfold normalizedDbar curveDbar AN.antilinearPart
  have hfun : (u ∘ Φ.hom) ∘ a.domain.curve.ν = (u ∘ a.domain.curve.ν) ∘ Φ.lift :=
    funext fun q => by simp only [Function.comp_apply, Φ.hom_ν]
  rw [hfun, iso_mfderiv_comp_lift, iso_mfderiv_comp_lift, iso_mfderiv_lift_j]
  dsimp only [Function.comp_apply]; rw [Φ.hom_ν]

open Classical in
private lemma iso_pulled_comp_lift (Φ : MarkedCurve.Iso a.domain a.domain)
    (d : ThickeningDatum g n atlas J) (u : a.domain.curve.C → X) (φ : a.domain.curve.C → d.C)
    (x : d.E) (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    d.pulled a.domain (u ∘ Φ.hom) (φ ∘ Φ.hom) x z v =
      d.pulled a.domain u φ x (Φ.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z v) := by
  show d.pulledForm a.domain (u ∘ Φ.hom) (φ ∘ Φ.hom) x z v =
    d.pulledForm a.domain u φ x (Φ.lift z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.lift z v)
  unfold ThickeningDatum.pulledForm
  have hfun : (fun q : a.domain.curve.N => (φ ∘ Φ.hom) (a.domain.curve.ν q)) =
      (fun q' : a.domain.curve.N => φ (a.domain.curve.ν q')) ∘ Φ.lift :=
    funext fun q => by simp only [Function.comp_apply, Φ.hom_ν]
  have hw := iso_mfderiv_comp_lift (F := TotalModel g (n + d.r)) Φ
    (fun q' : a.domain.curve.N => φ (a.domain.curve.ν q')) z v
  rw [← hfun] at hw
  have haux : ∀ (c₁ c₂ : d.C) (u₁ u₂ : X) (w₁ w₂ : TotalModel g (n + d.r)),
      c₁ = c₂ → u₁ = u₂ → w₁ = w₂ →
      (if hc : c₁ ∈ d.family.regular ∧ w₁ ∈ d.family.vertical c₁ then
        d.lam x (d.family.atRegular c₁ hc.1) u₁ ⟨w₁, hc.2⟩ else 0) =
      (if hc : c₂ ∈ d.family.regular ∧ w₂ ∈ d.family.vertical c₂ then
        d.lam x (d.family.atRegular c₂ hc.1) u₂ ⟨w₂, hc.2⟩ else 0) := by
    rintro _ _ _ _ _ _ rfl rfl rfl; rfl
  exact haux _ _ _ _ _ _ (by simp only [Function.comp_apply, Φ.hom_ν])
    (by simp only [Function.comp_apply, Φ.hom_ν]) hw

private lemma aut_lift_eventuallyEq {k : ℕ} {p : ℝ} {M : Model a k p} (b : Chart M)
    (Φ : ℝ → MarkedCurve.Iso a.domain a.domain)
    (hΦ0 : Φ 0 = MarkedCurve.Iso.refl a.domain)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × a.domain.curve.N => (Φ q.1).lift q.2))
    {ε : ℝ} (hε : 0 < ε) {γ : ℝ → M.U} (hγ0 : γ 0 = 0) (hγc : ContinuousAt γ 0)
    (hγ_exp : ∀ t, |t| < ε → ∀ z : a.domain.curve.C,
      b.exp (a.u z) (M.ξ (γ t) z) = a.u ((Φ t).hom z)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, b.φ (γ t) i = a.φ i ∘ (Φ t).hom := by
  have hrad : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ b.radius :=
    hγc.eventually (by rw [hγ0]; exact b.isOpen.mem_nhds b.zero_mem)
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have each : ∀ i : ι, ∀ᶠ t in 𝓝 (0 : ℝ), b.φ (γ t) i = a.φ i ∘ (Φ t).hom := by
    intro i
    by_cases hC : Nonempty a.domain.curve.C
    swap
    · exact Eventually.of_forall fun t => funext fun z => absurd ⟨z⟩ hC
    haveI := hC
    haveI : T2Space (α i).C := (α i).family.geom.total_hausdorff
    have ha_id : movingIdentification (α i) a.domain a.u (a.φ i) := by
      have hm := (b.extendsMap.2 i).2 0 b.zero_mem
      rwa [vary_zero, b.extendsMap.1] at hm
    have hcont_aφ : Continuous (a.φ i) := by
      have hc : Continuous (fun z : a.domain.curve.C => b.φ 0 i z) :=
        (b.extendsMap.2 i).1.comp_continuous (continuous_id.prod_mk continuous_const)
          (fun z => ⟨Set.mem_univ z, b.zero_mem⟩)
      simpa [b.extendsMap.1] using hc
    have hcont_rhs : ∀ z : a.domain.curve.C, ContinuousAt (fun t : ℝ => a.φ i ((Φ t).hom z)) 0 := by
      intro z
      obtain ⟨z', rfl⟩ := a.domain.curve.isQuotientMap.surjective z
      have hfun : (fun t : ℝ => a.φ i ((Φ t).hom (a.domain.curve.ν z'))) =
          fun t => a.φ i (a.domain.curve.ν ((Φ t).lift z')) := funext fun t => by rw [(Φ t).hom_ν]
      rw [hfun]
      exact (hcont_aφ.comp (a.domain.curve.isQuotientMap.continuous.comp
        (hΦsm.continuous.comp (continuous_id.prod_mk continuous_const)))).continuousAt
    have hcont_lhs : ∀ z : a.domain.curve.C, ContinuousAt (fun t : ℝ => b.φ (γ t) i z) 0 := by
      intro z
      have h1 : ContinuousAt (fun w : a.domain.curve.C × M.U => b.φ w.2 i w.1) (z, 0) :=
        (b.extendsMap.2 i).1.continuousAt (prod_mem_nhds univ_mem (b.isOpen.mem_nhds b.zero_mem))
      have h2 : ContinuousAt (fun t : ℝ => (z, γ t)) 0 := continuousAt_const.prod hγc
      have h1' : ContinuousAt (fun w : a.domain.curve.C × M.U => b.φ w.2 i w.1) (z, γ 0) := by
        simpa [hγ0] using h1
      exact ContinuousAt.comp (g := fun w : a.domain.curve.C × M.U => b.φ w.2 i w.1)
        (f := fun t : ℝ => (z, γ t)) h1' h2
    have key : ∀ g : (α i).family.Γ, g ≠ 1 →
        ∀ᶠ t in 𝓝 (0 : ℝ), ¬ ∀ z, g • b.φ (γ t) i z = a.φ i ((Φ t).hom z) := by
      intro g hg
      by_contra hfreq
      rw [Filter.not_eventually] at hfreq
      have hfreq' := hfreq.mono fun _ h => not_not.mp h
      have h0 : ∀ z, g • a.φ i z = a.φ i z := fun z => by
        have hlim := tendsto_nhds_unique_of_frequently_eq
          (((α i).family.actC g).continuous.continuousAt.comp (hcont_lhs z)).tendsto
          (hcont_rhs z).tendsto (hfreq'.mono fun _ h => h z)
        simpa [hγ0, b.extendsMap.1, hΦ0, MarkedCurve.Iso.refl] using hlim
      exact hg (LiftUniqueness.eq_one_of_smul_lift (α i) a.domain a.u (a.φ i) ha_id g h0)
    have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g : (α i).family.Γ, g ≠ 1 →
        ¬ ∀ z, g • b.φ (γ t) i z = a.φ i ((Φ t).hom z) := by
      rw [Filter.eventually_all]; intro g
      by_cases hg : g = 1
      · exact Eventually.of_forall fun _ h => absurd hg h
      · exact (key g hg).mono fun _ h _ => h
    filter_upwards [hall, hrad, hball] with t ht htr htb
    have hvary : vary b.toCoordinates (γ t) = a.u ∘ (Φ t).hom := funext (hγ_exp t htb)
    have hmb : movingIdentification (α i) a.domain (a.u ∘ (Φ t).hom) (b.φ (γ t) i) := by
      rw [← hvary]; exact (b.extendsMap.2 i).2 (γ t) htr
    obtain ⟨g, hg⟩ := LiftUniqueness.exists_smul_eq (α i) a.domain (a.u ∘ (Φ t).hom)
      (b.φ (γ t) i) (a.φ i ∘ (Φ t).hom) hmb (iso_movingIdentification_pull (Φ t) (α i) a.u (a.φ i) ha_id)
    have h1 : g = 1 := by by_contra hne; exact ht g hne hg
    funext z; have h2 := hg z; rwa [h1, one_smul] at h2
  exact Filter.eventually_all.mpr each

/-- Any smooth 1-parameter family of curve automorphisms lifts to `u_aut : M.U` in `ker (dF)`. -/
theorem aut_kernel_of_flow {k : ℕ} {p : ℝ} {M : Model a k p} (b : Chart M)
    (Φ : ℝ → MarkedCurve.Iso a.domain a.domain)
    (hΦ0 : Φ 0 = MarkedCurve.Iso.refl a.domain)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × a.domain.curve.N => (Φ q.1).lift q.2)) :
    ∃ u_aut : M.U,
      fderiv ℝ b.F b.center (u_aut, 0) = 0 ∧
      ∀ z : a.domain.curve.N,
        M.ξ u_aut (a.domain.curve.ν z) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Φ t).lift z) 0 (1 : ℝ)) := by
  obtain ⟨ε, γ, u_aut, hε, hγ0, hγd, hγ_exp, hu_aut⟩ := smooth_lift_of_aut b.toCoordinates Φ hΦ0 hΦsm
  have hlift := aut_lift_eventuallyEq b Φ hΦ0 hΦsm hε hγ0 hγd.continuousAt hγ_exp
  have hrad : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ b.radius :=
    hγd.continuousAt.eventually (by rw [hγ0]; exact b.isOpen.mem_nhds b.zero_mem)
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with t ht
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hF0 : (fun t : ℝ => b.F (γ t, b.center.2)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : M.Y) := by
    filter_upwards [hlift, hrad, hball] with t ht htr htb
    have hη : M.η (b.F (γ t, b.center.2)) = 0 := by
      rw [b.equation _ htr]
      funext z v
      unfold raw
      have hvary : vary b.toCoordinates (γ t) = a.u ∘ (Φ t).hom := funext (hγ_exp t htb)
      have hres : GW.residual (normalizedDbar J a.domain.curve.surface a.domain.curve.ν (vary b.toCoordinates (γ t)))
          (fun i => (α i).pulled a.domain (vary b.toCoordinates (γ t)) (b.φ (γ t) i)) (M.coeff b.center.2) z v = 0 := by
        rw [hvary]
        have hcoeff : M.coeff b.center.2 = a.param := M.coeff.apply_symm_apply a.param
        rw [hcoeff]
        unfold GW.residual
        simp only [Pi.add_apply, Finset.sum_apply, ht]
        rw [iso_normalizedDbar_comp_lift]
        have hsum : (∑ i : ι, (α i).pulled a.domain (a.u ∘ (Φ t).hom) (a.φ i ∘ (Φ t).hom) (a.param i) z v) =
            ∑ i : ι, (α i).pulled a.domain a.u (a.φ i) (a.param i) ((Φ t).lift z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ t).lift z v) :=
          Finset.sum_congr rfl fun i _ => iso_pulled_comp_lift (Φ t) (α i) a.u (a.φ i) (a.param i) z v
        rw [hsum]
        have heq0 := congrFun (congrFun a.equation ((Φ t).lift z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Φ t).lift z v)
        simpa [GW.residual] using heq0
      rw [hres, map_zero]; rfl
    apply norm_eq_zero.mp
    rw [M.tnorm, hη]
    simpa only [map_zero, norm_zero] using (M.tnorm 0).symm
  have hdb : DifferentiableAt ℝ b.F b.center := (b.differentiable.differentiableOn (by simp)).differentiableAt
    ((b.isOpen.prod isOpen_univ).mem_nhds ⟨b.zero_mem, Set.mem_univ _⟩)
  have hdb' : HasFDerivAt b.F (fderiv ℝ b.F b.center) (γ 0, b.center.2) := by
    rw [(Prod.ext hγ0 rfl : (γ 0, b.center.2) = b.center)]; exact hdb.hasFDerivAt
  have hcomp := hdb'.comp_hasDerivAt (0 : ℝ) (hγd.prod (hasDerivAt_const (0 : ℝ) b.center.2))
  exact ⟨u_aut, hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : M.Y)).congr_of_eventuallyEq hF0), hu_aut⟩

/-- For any stabilizing point `j₀` and `w` at `a.u (stab.y j₀)`, find `u_aut ∈ ker (dF)` vanishing
at other stabilizing points and matching `w` modulo `stab.D.tangent`. -/
theorem aut_kernel_surjective (stab : Stabilizer a) {k : ℕ} {p : ℝ} {M : Model a k p} (b : Chart M)
    (j₀ : Fin stab.ℓ) (w : TangentSpace 𝓘(ℝ, V) (a.u (stab.y j₀))) :
    ∃ u_aut : M.U,
      fderiv ℝ b.F b.center (u_aut, 0) = 0 ∧
      (∀ j : Fin stab.ℓ, j ≠ j₀ → M.ξ u_aut (stab.y j) = 0) ∧
      w - M.ξ u_aut (stab.y j₀) ∈ stab.D.tangent (a.u (stab.y j₀)) := by
  obtain ⟨_, hsurj⟩ := stab.transverse.2.2 (stab.y j₀) (stab.hits j₀).1
  rw [normalDerivative_surjective_iff] at hsurj
  have hmem : w ∈ LinearMap.range (curveDerivative (V := V) a.domain a.u (stab.y j₀)) ⊔
      stab.D.tangent (a.u (stab.y j₀)) := by rw [hsurj]; trivial
  obtain ⟨_, ⟨v₀, rfl⟩, wT, hwT, hw_eq⟩ := Submodule.mem_sup.mp hmem
  let z₀ := branchAt a.domain (stab.y j₀)
  have hz₀ : a.domain.curve.ν z₀ = stab.y j₀ := branchAt_spec a.domain (stab.y j₀)
  obtain ⟨Φ, hΦ0, hΦsm, hΦfix, hΦv₀⟩ := exists_aut_flow stab j₀ z₀ hz₀ v₀
  obtain ⟨u_aut, hker, hξ⟩ := aut_kernel_of_flow b Φ hΦ0 hΦsm
  refine ⟨u_aut, hker, ?_, ?_⟩
  · intro j hj
    let zj := branchAt a.domain (stab.y j)
    have hzj : a.domain.curve.ν zj = stab.y j := branchAt_spec a.domain (stab.y j)
    have hnot_node : stab.y j ∉ a.domain.curve.nodes := by
      have hlegal := stab.legal.2 (Fin.natAdd n j)
      have hm : (Sum.elim a.domain.mark stab.y ∘ finSumFinEquiv.symm) (Fin.natAdd n j) = stab.y j := by
        rw [← finSumFinEquiv_apply_right]; simp
      rwa [hm] at hlegal
    have hconst : (fun t : ℝ => (Φ t).lift zj) = fun _ => zj := funext fun t => by
      by_contra hne
      exact hnot_node ⟨(Φ t).lift zj, zj, hne, by rw [← (Φ t).hom_ν, hzj, hΦfix t j hj], hzj⟩
    rw [← hzj, hξ zj, hconst, mfderiv_const]
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) zj) 0 = 0
    exact map_zero _
  · have haux : ∀ (x₁ x₂ : a.domain.curve.C) (hx : x₁ = x₂)
        (L : branchTangent a.domain (stab.y j₀) →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u x₁)),
        M.ξ u_aut x₁ = L v₀ →
        M.ξ u_aut x₂ = (congrArg (fun x => branchTangent a.domain (stab.y j₀) →ₗ[ℝ]
          TangentSpace 𝓘(ℝ, V) (a.u x)) hx ▸ L) v₀ := by rintro x _ rfl L hL; exact hL
    have hξ0 : M.ξ u_aut (stab.y j₀) = curveDerivative (V := V) a.domain a.u (stab.y j₀) v₀ :=
      haux _ _ hz₀ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) z₀).toLinearMap (by rw [hξ z₀, hΦv₀]; rfl)
    rw [← hw_eq, hξ0, add_sub_cancel_left]; exact hwT

end AutKernel

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg
