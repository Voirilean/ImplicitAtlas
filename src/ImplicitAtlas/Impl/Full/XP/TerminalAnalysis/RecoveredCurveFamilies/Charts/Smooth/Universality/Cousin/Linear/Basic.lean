import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Linear.Unique
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic

/-!
# The linearised Cousin problem: Kodaira–Spencer plus Čech coboundary is a bounded isomorphism

Surjectivity: a coordinate cocycle is a cocycle of vertical fields on the central fibre, so by the
given description of `H¹` it lies in the span of `3g - 3 + n` classes modulo coboundaries; the
Kodaira–Spencer classes are `3g - 3 + n` independent ones.  Uniform bounds: the solution operator
between the Banach spaces of bounded holomorphic cochains has a closed graph.

Pardon, arXiv:1309.2370, §9.2 and Appendix B.1.3; Arbarello–Cornalba–Griffiths, Ch. XI.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.CousinLinear

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

theorem genus_normalisation (hb : (F.obj b).val.curve.nodes = ∅) :
    Module.finrank ℂ (diffSpace (F.obj b).val.curve.N 1 0) = g := by
  have hNconn := connected_normalisation (F := F) (b := b) hb
  set A := (F.obj b).val with hAdef
  have hsub : Subsingleton (ConnectedComponents A.curve.N) := by
    refine ⟨fun K L => ?_⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨x0⟩ := (inferInstance : Nonempty A.curve.N)
  let K0 : ConnectedComponents A.curve.N := ConnectedComponents.mk x0
  letI : Unique (ConnectedComponents A.curve.N) :=
    { default := K0, uniq := fun K => Subsingleton.elim _ _ }
  have hfib : (ConnectedComponents.mk ⁻¹' {K0} : Set A.curve.N) = univ :=
    Set.eq_univ_of_forall fun x => Subsingleton.elim (α := ConnectedComponents A.curve.N) _ _
  let e1 : (ConnectedComponents.mk ⁻¹' {K0} : Set A.curve.N) ≃ₜ A.curve.N :=
    (Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ A.curve.N)
  have hr : Module.finrank ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {K0} : Set A.curve.N)) =
      Module.finrank ℚ (VFC.HQ 1 A.curve.N) :=
    ((VFC.rationalH 1).mapIso (TopCat.isoOfHomeo e1)).toLinearEquiv.finrank_eq
  have h2 := (holDiff_finrank A.curve.N).2
  have hc : A.curve.componentGenus K0 = Module.finrank ℂ (diffSpace A.curve.N 1 0) := by
    unfold NodalCurve.componentGenus
    rw [hr, h2]
    omega
  have hA := A.genus_eq
  have hnum : A.curve.numNodes = 0 := by
    unfold NodalCurve.numNodes
    rw [show A.curve.nodes = ∅ from hb, Set.ncard_empty]
  have hcomp : A.curve.numComponents = 1 := by
    unfold NodalCurve.numComponents
    exact Nat.card_unique
  unfold NodalCurve.arithmeticGenus at hA
  rw [hnum, hcomp, finsum_unique] at hA
  change (A.curve.componentGenus K0 : ℤ) + ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) + 1 = (g : ℤ) at hA
  omega

private lemma analyticAt_deriv' {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (deriv f) x := by
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.1 h.eventually_analyticAt
  exact AnalyticOnNhd.deriv (s := s) (fun y hy => hs hy) x hx

namespace Cover

variable (D : Cover F b)

/-! ## Vertical fields in coordinates -/

/-- The derivative of a chart of the normalisation at a chart point. -/
theorem mfderiv_chart_symm_one (p : (F.obj b).val.curve.N) {u : ℂ}
    (hu : u ∈ (chartAt ℂ p).target) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm u ∧
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm u (1 : ℂ))
        = chartFactor (F.obj b).val.curve.N p u ∧
      chartFactor (F.obj b).val.curve.N p u ≠ 0 := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm u :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p) hu
  set a := (chartAt ℂ p).symm u with ha
  have hval : (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm u (1 : ℂ))
      = chartFactor (F.obj b).val.curve.N p u := by
    rw [h1.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ]
    exact fderiv_deriv (𝕜 := ℂ) (x := u)
      (f := fun w => chartAt ℂ ((chartAt ℂ p).symm u) ((chartAt ℂ p).symm w))
  refine ⟨h1, hval, fun h0 => ?_⟩
  have hsrc : a ∈ (chartAt ℂ p).source := (chartAt ℂ p).map_target hu
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) a :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hsrc
  have h3 := mfderiv_comp u h2 h1
  have h4 : (chartAt ℂ p ∘ (chartAt ℂ p).symm) =ᶠ[𝓝 u] id := by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds hu] with x hx
    exact (chartAt ℂ p).right_inv hx
  have h3' := h4.mfderiv_eq.symm.trans h3
  rw [mfderiv_id] at h3'
  have h5 := DFunLike.congr_fun h3' (1 : ℂ)
  have h6 : (1 : ℂ) = (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) a)
      (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p).symm u (1 : ℂ)) := h5
  rw [hval, h0, map_zero] at h6
  exact one_ne_zero h6

/-- The chart coordinate `i` read in the chart at `p`. -/
theorem coordinate_change {i : Fin D.m} {p : (F.obj b).val.curve.N} (hp : iota F b p ∈ D.W i) :
    AnalyticAt ℂ (D.zc i ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ∧
      ∀ᶠ u in 𝓝 (chartAt ℂ p p),
        iota F b ((chartAt ℂ p).symm u) ∈ D.W i ∧
        deriv (D.zc i ∘ (chartAt ℂ p).symm) u =
          D.cz i ((chartAt ℂ p).symm u) * chartFactor (F.obj b).val.curve.N p u ∧
        deriv (D.zc i ∘ (chartAt ℂ p).symm) u ≠ 0 ∧
        chartFactor (F.obj b).val.curve.N p u ≠ 0 := by
  set e := chartAt ℂ p with he
  have hu0 : e p ∈ e.target := e.map_source (mem_chart_source ℂ p)
  have hsymm : e.symm (e p) = p := e.left_inv (mem_chart_source ℂ p)
  have hcont : ContinuousAt e.symm (e p) := e.continuousAt_symm hu0
  set U : Set ℂ := e.target ∩ e.symm ⁻¹' {a | iota F b a ∈ D.W i} with hU
  have hUo : IsOpen U := e.isOpen_inter_preimage_symm (D.isOpen_mem i)
  have hmem : e p ∈ U := ⟨hu0, by rw [mem_preimage, mem_setOf_eq, hsymm]; exact hp⟩
  have hdiff : DifferentiableOn ℂ (D.zc i ∘ e.symm) U := by
    intro u hu
    have h1 := (mfderiv_chart_symm_one (F := F) (b := b) p hu.1).1
    exact (((D.zc_mdiff hu.2).comp u h1).differentiableAt).differentiableWithinAt
  have han : AnalyticAt ℂ (D.zc i ∘ e.symm) (e p) := hdiff.analyticAt (hUo.mem_nhds hmem)
  refine ⟨han, ?_⟩
  filter_upwards [hUo.mem_nhds hmem] with u hu
  obtain ⟨h1, h2, h3⟩ := mfderiv_chart_symm_one (F := F) (b := b) p hu.1
  have hd : deriv (D.zc i ∘ e.symm) u =
      D.cz i (e.symm u) * chartFactor (F.obj b).val.curve.N p u := by
    have h4 := mfderiv_comp u (D.zc_mdiff hu.2) h1
    rw [mfderiv_eq_fderiv] at h4
    have h5 := DFunLike.congr_fun h4 (1 : ℂ)
    have h6 : fderiv ℂ (D.zc i ∘ e.symm) u 1 =
        (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (D.zc i) (e.symm u))
          (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm u (1 : ℂ)) := h5
    rw [h2, fderiv_deriv] at h6
    rw [h6]
    have ht : chartFactor (F.obj b).val.curve.N p u
        = chartFactor (F.obj b).val.curve.N p u • (1 : ℂ) := by simp
    conv_lhs => rw [ht]
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  refine ⟨hu.2, hd, ?_, h3⟩
  rw [hd]
  exact mul_ne_zero (D.cz_ne hu.2) h3

/-- A holomorphic coordinate field `q(z) ∂/∂z` is holomorphic in the sense of the normalisation. -/
theorem rep_of_coordinate {i : Fin D.m} {p : (F.obj b).val.curve.N} (hp : iota F b p ∈ D.W i)
    {q : ℂ → ℂ} (hq : AnalyticAt ℂ q (D.zc i p)) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ u in 𝓝 (chartAt ℂ p p),
        q (D.zc i ((chartAt ℂ p).symm u)) / D.cz i ((chartAt ℂ p).symm u)
          = h u * chartFactor (F.obj b).val.curve.N p u := by
  obtain ⟨han, hev⟩ := D.coordinate_change hp
  set f := D.zc i ∘ (chartAt ℂ p).symm with hf
  have hf0 : f (chartAt ℂ p p) = D.zc i p := by
    rw [hf, Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  refine ⟨fun u => q (f u) / deriv f u, ?_, ?_⟩
  · exact (AnalyticAt.comp (g := q) (by rwa [hf0]) han).div (analyticAt_deriv' han)
      hev.self_of_nhds.2.2.1
  · filter_upwards [hev] with u hu
    obtain ⟨_, hd, _, hcf⟩ := hu
    have hfu : D.zc i ((chartAt ℂ p).symm u) = f u := rfl
    rw [hfu, hd, div_mul_eq_mul_div, mul_div_mul_right _ _ hcf]

/-- The coordinate in the chart `i` of a vector field on the normalisation. -/
def coord (i : Fin D.m) (σ : (F.obj b).val.curve.N → ℂ) (z : ℂ) : ℂ :=
  by
    classical
    exact if h : ∃ a, iota F b a = D.ψ i z b then σ h.choose * D.cz i h.choose else 0

theorem coord_eq (hb : (F.obj b).val.curve.nodes = ∅) {i : Fin D.m}
    {σ : (F.obj b).val.curve.N → ℂ} {z : ℂ} {a : (F.obj b).val.curve.N}
    (ha : iota F b a = D.ψ i z b) : D.coord i σ z = σ a * D.cz i a := by
  have h : ∃ a, iota F b a = D.ψ i z b := ⟨a, ha⟩
  have : h.choose = a := iota_injective hb (h.choose_spec.trans ha.symm)
  unfold coord
  rw [dif_pos h, this]

theorem exists_point (i : Fin D.m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) D.r) :
    ∃ a : (F.obj b).val.curve.N, iota F b a = D.ψ i z b :=
  iota_surj (D.psi_mem i (D.ball_sub hz)).2.1

theorem coord_diff (hb : (F.obj b).val.curve.nodes = ∅) {i : Fin D.m}
    (σ : (F.obj b).val.curve.N → ℂ) {z0 : ℂ} (hz0 : z0 ∈ Metric.ball (0 : ℂ) D.r)
    (hσ : ∀ p, iota F b p = D.ψ i z0 b → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ u in 𝓝 (chartAt ℂ p p),
        σ ((chartAt ℂ p).symm u) = h u * chartFactor (F.obj b).val.curve.N p u) :
    DifferentiableAt ℂ (D.coord i σ) z0 := by
  obtain ⟨p, hp⟩ := D.exists_point i hz0
  obtain ⟨hn, hzc⟩ := D.near_psi hz0 hp
  obtain ⟨h, han, hrep⟩ := hσ p hp
  obtain ⟨hfan, hev⟩ := D.coordinate_change hn.1
  set e := chartAt ℂ p with he
  set f := D.zc i ∘ e.symm with hf
  set u0 := e p with hu0
  have hf0 : f u0 = z0 := by
    rw [hf, Function.comp_apply, hu0, e.left_inv (mem_chart_source ℂ p), hzc]
  have hs : HasStrictDerivAt f (deriv f u0) u0 := by
    have h := (hfan.hasStrictFDerivAt).hasStrictDerivAt
    rwa [fderiv_deriv] at h
  have hne : deriv f u0 ≠ 0 := hev.self_of_nhds.2.2.1
  set finv := hs.localInverse f (deriv f u0) u0 hne with hfinv
  have hinv : finv z0 = u0 := by
    rw [← hf0]
    exact (hs.hasStrictFDerivAt_equiv hne).localInverse_apply_image
  have hright : ∀ᶠ z in 𝓝 z0, f (finv z) = z := by
    rw [← hf0]
    exact (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have hfinvd : DifferentiableAt ℂ finv z0 := by
    rw [← hf0]
    exact (hs.to_localInverse hne).hasDerivAt.differentiableAt
  have hlim : Tendsto finv (𝓝 z0) (𝓝 u0) := by
    have := hfinvd.continuousAt.tendsto
    rwa [hinv] at this
  have hG : DifferentiableAt ℂ (fun z => h (finv z) * deriv f (finv z)) z0 := by
    refine DifferentiableAt.mul ?_ ?_
    · exact DifferentiableAt.comp (g := h) z0 (by rw [hinv]; exact han.differentiableAt) hfinvd
    · exact DifferentiableAt.comp (g := deriv f) z0
        (by rw [hinv]; exact (analyticAt_deriv' hfan).differentiableAt) hfinvd
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hlim.eventually (hev.and hrep), hright] with z hz hzr
  obtain ⟨⟨hW, hd, _, _⟩, hr⟩ := hz
  have ha : iota F b (e.symm (finv z)) = D.ψ i z b := by
    have h1 : D.zc i (e.symm (finv z)) = z := hzr
    rw [← D.psi_zc hW, h1]
  rw [D.coord_eq hb ha, hr, hd]
  ring

/-! ## Surjectivity -/

/-- A holomorphic coordinate cocycle on the overlaps. -/
def Cocycle (θ : Fin D.m → Fin D.m → ℂ → ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (θ i j) (D.O i j)) ∧
  (∀ i j k, ∀ z ∈ D.O i j, z ∈ D.O i k →
    θ i k z = θ i j z + θ j k (D.G i j z) / deriv (D.G i j) z)

theorem cocycle_self {θ : Fin D.m → Fin D.m → ℂ → ℂ} (hθ : D.Cocycle θ) {i : Fin D.m} {z : ℂ}
    (hz : z ∈ D.O i i) : θ i i z = 0 := by
  have h := hθ.2 i i i z hz hz
  have hz1 := D.ball_sub hz.1
  rw [D.G_self i hz1, D.G_deriv_self i hz1, div_one] at h
  linear_combination -h

theorem decompose (hst : stableRange g n) (hb : (F.obj b).val.curve.nodes = ∅)
    (h1 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (g n : ℕ), stableRange g n →
      Module.finrank ℂ (diffSpace M 1 0) = g →
      ∀ (s : Fin n → M), Function.Injective s →
      ∀ (ι : Type) [Finite ι] (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      let Cocycle : (ι → ι → M → ℂ) → Prop := fun θ =>
        (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
      ∃ κ : Fin (3*g+n-3) → ι → ι → M → ℂ, (∀ a, Cocycle (κ a)) ∧
        ∀ θ, Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : ι → M → ℂ),
          (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), w i ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
          ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) :
    ∃ K : Fin (3*g+n-3) → Fin D.m → Fin D.m → ℂ → ℂ, (∀ a, D.Cocycle (K a)) ∧
      ∀ θ, D.Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : Fin D.m → ℂ → ℂ), D.VF w ∧
        ∀ i j, ∀ z ∈ D.O i j, θ i j z = (∑ a, t a * K a i j z) + D.δ w i j z := by
  haveI := connected_normalisation (F := F) (b := b) hb
  have hsmark : ∀ k : Fin n, ∃ a : (F.obj b).val.curve.N,
      (F.obj b).val.curve.ν a = (F.obj b).val.mark k := fun k => exists_mark_preimage k
  choose s hs using hsmark
  have hsinj : Function.Injective s := by
    intro k l h
    apply (F.obj b).val.legal.1
    rw [← hs k, ← hs l, h]
  have hsiota : ∀ k, iota F b (s k) = F.F.mark k b := fun k => iota_mark _ k (hs k)
  obtain ⟨κ, hκ, hdec⟩ := h1 (F.obj b).val.curve.N g n hst (genus_normalisation hb) s hsinj
    (Fin D.m) (fun i => {a | D.Near i a}) (fun i => D.isOpen_near i)
    (fun x => D.near_exists x)
  -- the points over an overlap
  have hpt : ∀ i j, ∀ z ∈ D.O i j, ∃ p : (F.obj b).val.curve.N,
      iota F b p = D.ψ i z b ∧ D.Near i p ∧ D.Near j p ∧ D.zc i p = z ∧
      iota F b p = D.ψ j (D.G i j z) b ∧
      D.cz j p = deriv (D.G i j) z * D.cz i p := by
    intro i j z hz
    have hz' := D.mem_O_iff.1 hz
    obtain ⟨p, hp⟩ := D.exists_point i hz'.1
    obtain ⟨hn, hzc⟩ := D.near_psi hz'.1 hp
    have hp2 : iota F b p = D.ψ j (D.G i j z) b := by
      rw [hp, (D.dom_spec (D.O_dom hz)).2]
    have hn2 := (D.near_psi hz'.2.2 hp2).1
    exact ⟨p, hp, hn, hn2, hzc, hp2, hzc ▸ D.cz_overlap hn.1 hn2.1⟩
  refine ⟨fun a i j => D.coord i (κ a i j), ?_, ?_⟩
  · intro a
    refine ⟨fun i j z hz => ?_, fun i j k z hij hik => ?_⟩
    · refine DifferentiableAt.differentiableWithinAt ?_
      refine D.coord_diff hb _ hz.1 fun p hp => ?_
      obtain ⟨q, hq, hn, hn2, _⟩ := hpt i j z hz
      have : p = q := iota_injective hb (hp.trans hq.symm)
      subst this
      exact ((hκ a).1 i j).1 p ⟨hn, hn2⟩
    · obtain ⟨p, hp, hni, hnj, _, hp2, hc⟩ := hpt i j z hij
      obtain ⟨q, hq, _, hnk, _⟩ := hpt i k z hik
      have : p = q := iota_injective hb (hp.trans hq.symm)
      subst this
      simp only
      rw [D.coord_eq hb hp, D.coord_eq hb hp, D.coord_eq hb hp2,
        (hκ a).2 i j k p ⟨⟨hni, hnj⟩, hnk⟩, hc]
      have hne := D.G_deriv_ne (D.O_dom hij)
      field_simp
      ring
  · intro θ hθ
    set θ' : Fin D.m → Fin D.m → (F.obj b).val.curve.N → ℂ :=
      fun i j a => θ i j (D.zc i a) / D.cz i a with hθ'
    have hover : ∀ i j a, D.Near i a → D.Near j a → D.zc i a ∈ D.O i j :=
      fun i j a hi hj => (D.near_overlap hi hj).1
    have hrep : ∀ i j p, D.Near i p → D.Near j p → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
        ∀ᶠ u in 𝓝 (chartAt ℂ p p), θ' i j ((chartAt ℂ p).symm u)
          = h u * chartFactor (F.obj b).val.curve.N p u := by
      intro i j p hi hj
      exact D.rep_of_coordinate hi.1
        ((hθ.1 i j).analyticAt ((D.isOpen_O i j).mem_nhds (hover i j p hi hj)))
    have hmk : ∀ i j k, D.Near i (s k) → D.Near j (s k) → θ' i j (s k) = 0 := by
      intro i j k hi hj
      obtain ⟨i0, _, hi0⟩ := D.mks k
      have hii : ∀ l, iota F b (s k) ∈ D.W l → l = i0 := by
        intro l hl
        by_contra hne
        exact hi0 l hne b D.hb (hsiota k ▸ hl)
      have e1 := hii i hi.1
      have e2 := hii j hj.1
      subst e1
      subst e2
      show θ _ _ (D.zc _ (s k)) / _ = 0
      rw [D.cocycle_self hθ (hover _ _ _ hi hi), zero_div]
    have hcoc : ∀ i j k a, D.Near i a → D.Near j a → D.Near k a →
        θ' i k a = θ' i j a + θ' j k a := by
      intro i j k a hi hj hk
      obtain ⟨hO, hG⟩ := D.near_overlap hi hj
      have h := hθ.2 i j k _ hO (D.near_overlap hi hk).1
      rw [hG] at h
      show θ i k (D.zc i a) / D.cz i a
        = θ i j (D.zc i a) / D.cz i a + θ j k (D.zc j a) / D.cz j a
      rw [h, D.cz_overlap hi.1 hj.1, add_div, div_div]
    obtain ⟨t, w', hw', heq⟩ := hdec θ'
      ⟨fun i j => ⟨fun p hp => hrep i j p hp.1 hp.2, fun k hk => hmk i j k hk.1 hk.2⟩,
        fun i j k a ha => hcoc i j k a ha.1.1 ha.1.2 ha.2⟩
    refine ⟨t, fun i => D.coord i (w' i), ⟨fun i z hz => ?_, fun i hi => ?_⟩, ?_⟩
    · refine DifferentiableAt.differentiableWithinAt ?_
      refine D.coord_diff hb _ hz fun p hp => ?_
      exact (hw' i).1 p (D.near_psi hz hp).1
    · obtain ⟨k, hk⟩ := hi
      have h2 : iota F b (s k) = D.ψ i 0 b := by rw [hsiota, hk b D.hb]
      show D.coord i (w' i) 0 = 0
      rw [D.coord_eq hb h2, (hw' i).2 k (D.near_psi D.zero_mem h2).1, zero_mul]
    · intro i j z hz
      obtain ⟨p, hp, hni, hnj, hzc, hp2, hc⟩ := hpt i j z hz
      have hci := D.cz_ne hni.1
      have hne := D.G_deriv_ne (D.O_dom hz)
      have h := heq i j p ⟨hni, hnj⟩
      have h' : θ i j z = θ' i j p * D.cz i p := by
        show θ i j z = θ i j (D.zc i p) / D.cz i p * D.cz i p
        rw [hzc, div_mul_cancel₀ _ hci]
      have hK : ∀ a, D.coord i (κ a i j) z = κ a i j p * D.cz i p := fun a => D.coord_eq hb hp
      have hwj : D.coord j (w' j) (D.G i j z) / deriv (D.G i j) z = w' j p * D.cz i p := by
        rw [D.coord_eq hb hp2, hc]
        field_simp
        ring
      have hwi : D.coord i (w' i) z = w' i p * D.cz i p := D.coord_eq hb hp
      unfold δ
      simp only [hK, hwj, hwi]
      rw [h', h, add_mul, sub_mul, Finset.sum_mul]
      simp only [mul_assoc]

theorem KS_cocycle' (v : BaseModel g n) : D.Cocycle (fun i j z => D.KS i j v z) := by
  refine ⟨fun i j => ?_, fun i j k z hij hik => D.KS_cocycle (D.O_dom hij) (D.O_dom hik) v⟩
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  have hd := D.O_dom hz
  have hnum : DifferentiableAt ℂ (fun z => fderiv ℂ (D.Φ i j) (z, D.s0) (0, v)) z := by
    have h1 : AnalyticAt ℂ (fderiv ℂ (D.Φ i j)) (z, D.s0) := (D.Φ_analytic hd).fderiv
    have h2 : DifferentiableAt ℂ (fun z : ℂ => fderiv ℂ (D.Φ i j) (z, D.s0)) z :=
      h1.differentiableAt.comp z (differentiableAt_id.prod (differentiableAt_const _))
    exact h2.clm_apply (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (deriv (D.G i j)) z :=
    (analyticAt_deriv' (D.G_analytic hd)).differentiableAt
  refine (hnum.div hden (D.G_deriv_ne hd)).congr_of_eventuallyEq ?_
  filter_upwards [(D.isOpen_Dom i j).mem_nhds hd] with w hw
  exact D.KS_eq hw v

theorem solve (hst : stableRange g n) (hb : (F.obj b).val.curve.nodes = ∅)
    (hks : KSInjective F b)
    (hdec : ∃ K : Fin (3*g+n-3) → Fin D.m → Fin D.m → ℂ → ℂ, (∀ a, D.Cocycle (K a)) ∧
      ∀ θ, D.Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : Fin D.m → ℂ → ℂ), D.VF w ∧
        ∀ i j, ∀ z ∈ D.O i j, θ i j z = (∑ a, t a * K a i j z) + D.δ w i j z)
    (θ : Fin D.m → Fin D.m → ℂ → ℂ) (hθ : D.Cocycle θ) :
    ∃ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ), D.VF w ∧
      ∀ i j, ∀ z ∈ D.O i j, θ i j z = D.KS i j v z + D.δ w i j z := by
  obtain ⟨K, hK, hdec⟩ := hdec
  let Z : Submodule ℂ (Fin D.m → Fin D.m → ℂ → ℂ) :=
    { carrier := {θ | D.Cocycle θ}
      add_mem' := fun {x y} hx hy => by
        refine ⟨fun i j => (hx.1 i j).add (hy.1 i j), fun i j k z h1 h2 => ?_⟩
        show x i k z + y i k z = (x i j z + y i j z) +
          (x j k (D.G i j z) + y j k (D.G i j z)) / deriv (D.G i j) z
        rw [hx.2 i j k z h1 h2, hy.2 i j k z h1 h2]
        ring
      zero_mem' := ⟨fun _ _ => differentiableOn_const 0, fun i j k z _ _ => by simp⟩
      smul_mem' := fun c x hx => by
        refine ⟨fun i j => (hx.1 i j).const_smul c, fun i j k z h1 h2 => ?_⟩
        show c * x i k z = c * x i j z + c * x j k (D.G i j z) / deriv (D.G i j) z
        rw [hx.2 i j k z h1 h2]
        ring }
  let B : Submodule ℂ Z :=
    { carrier := {θ | ∃ w, D.VF w ∧ ∀ i j, ∀ z ∈ D.O i j, θ.1 i j z = D.δ w i j z}
      add_mem' := fun {x y} hx hy => by
        obtain ⟨w, hw, hxw⟩ := hx
        obtain ⟨w', hw', hyw⟩ := hy
        refine ⟨fun i z => w i z + w' i z, ⟨fun i => (hw.1 i).add (hw'.1 i), fun i hi => ?_⟩,
          fun i j z hz => ?_⟩
        · show w i 0 + w' i 0 = 0
          rw [hw.2 i hi, hw'.2 i hi, add_zero]
        · show x.1 i j z + y.1 i j z = _
          rw [hxw i j z hz, hyw i j z hz]
          unfold δ
          ring
      zero_mem' := by
        refine ⟨fun _ _ => 0, ⟨fun _ => differentiableOn_const 0, fun _ _ => rfl⟩,
          fun i j z _ => ?_⟩
        show (0 : ℂ) = _
        simp [δ]
      smul_mem' := fun c x hx => by
        obtain ⟨w, hw, hxw⟩ := hx
        refine ⟨fun i z => c * w i z, ⟨fun i => (hw.1 i).const_mul c, fun i hi => ?_⟩,
          fun i j z hz => ?_⟩
        · show c * w i 0 = 0
          rw [hw.2 i hi, mul_zero]
        · show c * x.1 i j z = _
          rw [hxw i j z hz]
          unfold δ
          ring }
  let K' : Fin (3*g+n-3) → Z := fun a => ⟨K a, hK a⟩
  let KSZ : BaseModel g n →ₗ[ℂ] Z :=
    { toFun := fun v => ⟨fun i j z => D.KS i j v z, D.KS_cocycle' v⟩
      map_add' := fun v v' => by
        apply Subtype.ext
        funext i j z
        exact D.KS_add i j v v' z
      map_smul' := fun c v => by
        apply Subtype.ext
        funext i j z
        exact D.KS_smul i j c v z }
  let L : BaseModel g n →ₗ[ℂ] (Z ⧸ B) := B.mkQ.comp KSZ
  have hsum : ∀ (t : Fin (3*g+n-3) → ℂ) (i j : Fin D.m) (z : ℂ),
      (∑ a, t a • K' a).1 i j z = ∑ a, t a * K a i j z := by
    intro t i j z
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    rfl
  have hspan : Submodule.span ℂ (Set.range fun a => B.mkQ (K' a)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨θ1, rfl⟩ := B.mkQ_surjective x
    obtain ⟨t, w, hw, h⟩ := hdec θ1.1 θ1.2
    have he : B.mkQ θ1 = B.mkQ (∑ a, t a • K' a) := by
      refine (Submodule.Quotient.eq B).2 ⟨w, hw, fun i j z hz => ?_⟩
      show θ1.1 i j z - (∑ a, t a • K' a).1 i j z = _
      rw [hsum, h i j z hz]
      ring
    rw [he, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  haveI : FiniteDimensional ℂ (Z ⧸ B) := by
    refine ⟨?_⟩
    rw [← hspan]
    exact Submodule.fg_span (Set.finite_range _)
  have hle : Module.finrank ℂ (Z ⧸ B) ≤ 3*g+n-3 := by
    rw [← finrank_top ℂ (Z ⧸ B), ← hspan]
    refine (finrank_range_le_card (R := ℂ) (fun a => B.mkQ (K' a))).trans ?_
    rw [Fintype.card_fin]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hmem : KSZ v ∈ B := (Submodule.Quotient.mk_eq_zero B).1 hv
    obtain ⟨w, hw, h⟩ := hmem
    have hw' : D.VF (fun i z => -w i z) :=
      ⟨fun i => (hw.1 i).neg, fun i hi => by
        show -w i 0 = 0
        rw [hw.2 i hi, neg_zero]⟩
    refine (D.injective hb hks (v := v) hw' fun i j z hz => ?_).1
    have h2 : D.KS i j v z = D.δ w i j z := h i j z hz
    rw [h2]
    unfold δ
    ring
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 : Module.finrank ℂ (BaseModel g n) = 3*g+n-3 := by
      simp [BaseModel]
    have h3 := Submodule.finrank_le (LinearMap.range L)
    omega
  obtain ⟨v, hv⟩ := hsurj (B.mkQ ⟨θ, hθ⟩)
  have hmem : (⟨θ, hθ⟩ : Z) - KSZ v ∈ B := (Submodule.Quotient.eq B).1 hv.symm
  obtain ⟨w, hw, h⟩ := hmem
  refine ⟨v, w, hw, fun i j z hz => ?_⟩
  have h' : θ i j z - D.KS i j v z = D.δ w i j z := h i j z hz
  linear_combination h'

/-! ## Uniform bounds -/

/-- Solutions with bounded data are bounded: the discs of radius one half already cover. -/
theorem bounded_solution {θ : Fin D.m → Fin D.m → ℂ → ℂ} {M : ℝ}
    (hM : ∀ i j, ∀ z ∈ D.O i j, ‖θ i j z‖ ≤ M) {v : BaseModel g n} {w : Fin D.m → ℂ → ℂ}
    (hw : D.VF w) (h : ∀ i j, ∀ z ∈ D.O i j, θ i j z = D.KS i j v z + D.δ w i j z)
    (i : Fin D.m) : ∃ C : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) D.r, ‖w i z‖ ≤ C := by
  letI := F.geom.total_hausdorff
  have hhalf : Metric.closedBall (0 : ℂ) (1/2) ⊆ Metric.ball (0 : ℂ) 1 :=
    D.half_sub.trans D.ball_sub
  have hcl : Metric.closedBall (0 : ℂ) D.r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball D.r_hi
  let K : Fin D.m → Set ℂ := fun j => Metric.closedBall (0 : ℂ) D.r ∩
    (fun z => D.ψ i z b) ⁻¹' ((fun z => D.ψ j z b) '' Metric.closedBall (0 : ℂ) (1/2))
  have hKc : ∀ j, IsCompact (K j) := by
    intro j
    have h1 : IsCompact ((fun z => D.ψ j z b) '' Metric.closedBall (0 : ℂ) (1/2)) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((D.psi_cont j).mono hhalf)
    refine (isCompact_closedBall (0 : ℂ) D.r).of_isClosed_subset ?_ inter_subset_left
    exact ((D.psi_cont i).mono hcl).preimage_isClosed_of_isClosed Metric.isClosed_ball
      h1.isClosed
  have hKd : ∀ j, ∀ z ∈ K j, z ∈ D.Dom i j ∧
      D.G i j z ∈ Metric.closedBall (0 : ℂ) (1/2) := by
    rintro j z ⟨hz, z', hz', he⟩
    have he' : D.ψ j z' b = D.ψ i z b := he
    have hp := D.psi_mem j (hhalf hz')
    refine ⟨⟨hcl hz, he' ▸ hp.1⟩, ?_⟩
    show D.φ j (D.ψ i z b) ∈ _
    rw [← he', hp.2.2]
    exact hz'
  have hB : ∀ j, ∃ C : ℝ, ∀ z ∈ K j,
      ‖D.KS i j v z + w j (D.G i j z) / deriv (D.G i j) z‖ ≤ C := by
    intro j
    refine (hKc j).exists_bound_of_continuousOn (fun z hz => ?_)
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨hd, hG⟩ := hKd j z hz
    have hKS : ContinuousAt (fun z => D.KS i j v z) z := by
      have h1 : ContinuousAt (fun z => fderiv ℂ (D.Φ i j) (z, D.s0) (0, v)) z := by
        have h2 : ContinuousAt (fderiv ℂ (D.Φ i j)) (z, D.s0) :=
          (D.Φ_analytic hd).fderiv.continuousAt
        have h3 : ContinuousAt (fun z : ℂ => fderiv ℂ (D.Φ i j) (z, D.s0)) z :=
          ContinuousAt.comp (g := fderiv ℂ (D.Φ i j)) h2
            (continuousAt_id.prod continuousAt_const)
        exact ContinuousAt.comp (g := ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v))
          (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).continuous.continuousAt h3
      refine (h1.div (analyticAt_deriv' (D.G_analytic hd)).continuousAt (D.G_deriv_ne hd)).congr ?_
      filter_upwards [(D.isOpen_Dom i j).mem_nhds hd] with y hy
      exact (D.KS_eq hy v).symm
    have hwj : ContinuousAt (fun z => w j (D.G i j z)) z :=
      ContinuousAt.comp (g := w j)
        ((hw.1 j).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (D.half_sub hG)))
        (D.G_analytic hd).continuousAt
    exact hKS.add (hwj.div (analyticAt_deriv' (D.G_analytic hd)).continuousAt (D.G_deriv_ne hd))
  choose C hC using hB
  refine ⟨(∑ j, |C j|) + M, fun z hz => ?_⟩
  obtain ⟨j, z', hz', he⟩ := D.cov _ (D.psi_mem i (D.ball_sub hz)).2.1
  have hzK : z ∈ K j :=
    ⟨Metric.ball_subset_closedBall hz, z', Metric.ball_subset_closedBall hz', he⟩
  have hzO : z ∈ D.O i j :=
    ⟨hz, z', D.half_sub (Metric.ball_subset_closedBall hz'), he⟩
  have h1 := h i j z hzO
  unfold δ at h1
  have h2 : w i z = (D.KS i j v z + w j (D.G i j z) / deriv (D.G i j) z) - θ i j z := by
    linear_combination h1
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hM i j z hzO))
  exact (hC j z hzK).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))

/-- Extension by zero of a function on a set. -/
def ext0 {s : Set ℂ} (f : BoundedContinuousFunction s ℂ) (z : ℂ) : ℂ :=
  by
    classical
    exact if h : z ∈ s then f ⟨z, h⟩ else 0

theorem ext0_of_mem {s : Set ℂ} (f : BoundedContinuousFunction s ℂ) {z : ℂ} (h : z ∈ s) :
    ext0 f z = f ⟨z, h⟩ := by
  unfold ext0
  rw [dif_pos h]

theorem ext0_add {s : Set ℂ} (f f' : BoundedContinuousFunction s ℂ) (z : ℂ) :
    ext0 (f + f') z = ext0 f z + ext0 f' z := by
  unfold ext0
  split_ifs <;> simp

theorem ext0_smul {s : Set ℂ} (c : ℂ) (f : BoundedContinuousFunction s ℂ) (z : ℂ) :
    ext0 (c • f) z = c * ext0 f z := by
  unfold ext0
  split_ifs <;> simp

theorem ext0_zero {s : Set ℂ} (z : ℂ) : ext0 (0 : BoundedContinuousFunction s ℂ) z = 0 := by
  unfold ext0
  split_ifs <;> simp

theorem ext0_tendsto {s : Set ℂ} {f : ℕ → BoundedContinuousFunction s ℂ}
    {f0 : BoundedContinuousFunction s ℂ} (h : Tendsto f atTop (𝓝 f0)) (z : ℂ) :
    Tendsto (fun k => ext0 (f k) z) atTop (𝓝 (ext0 f0 z)) := by
  unfold ext0
  split_ifs with hz
  · exact ((BoundedContinuousFunction.continuous_eval_const (x := (⟨z, hz⟩ : s))).tendsto f0).comp h
  · exact tendsto_const_nhds

theorem ext0_differentiable {s : Set ℂ} (hs : IsOpen s) {f : ℕ → BoundedContinuousFunction s ℂ}
    {f0 : BoundedContinuousFunction s ℂ} (h : Tendsto f atTop (𝓝 f0))
    (hf : ∀ k, DifferentiableOn ℂ (ext0 (f k)) s) : DifferentiableOn ℂ (ext0 f0) s := by
  have hu : TendstoUniformlyOn (fun k => ext0 (f k)) (ext0 f0) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 h ε hε] with k hk z hz
    rw [ext0_of_mem _ hz, ext0_of_mem _ hz, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hk
  exact hu.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hf) hs

/-- Bounded holomorphic vertical data. -/
abbrev E (D : Cover F b) : Type :=
  BaseModel g n × (Fin D.m → BoundedContinuousFunction (Metric.ball (0 : ℂ) D.r) ℂ)

/-- Bounded cochains. -/
abbrev E' (D : Cover F b) : Type :=
  (i j : Fin D.m) → BoundedContinuousFunction (D.O i j) ℂ

def XS : Submodule ℂ D.E where
  carrier := {x | D.VF (fun i => ext0 (x.2 i))}
  add_mem' := fun {x y} hx hy => by
    refine ⟨fun i => ((hx.1 i).add (hy.1 i)).congr fun z _ => ext0_add _ _ z, fun i hi => ?_⟩
    show ext0 (x.2 i + y.2 i) 0 = 0
    have h1 : ext0 (x.2 i) 0 = 0 := hx.2 i hi
    have h2 : ext0 (y.2 i) 0 = 0 := hy.2 i hi
    rw [ext0_add, h1, h2, add_zero]
  zero_mem' := by
    refine ⟨fun i => (differentiableOn_const (0 : ℂ)).congr fun z _ => ext0_zero z,
      fun i _ => ext0_zero 0⟩
  smul_mem' := fun c x hx => by
    refine ⟨fun i => ((hx.1 i).const_mul c).congr fun z _ => ext0_smul _ _ z, fun i hi => ?_⟩
    show ext0 (c • x.2 i) 0 = 0
    have h1 : ext0 (x.2 i) 0 = 0 := hx.2 i hi
    rw [ext0_smul, h1, mul_zero]

def YS : Submodule ℂ D.E' where
  carrier := {θ | D.Cocycle (fun i j => ext0 (θ i j))}
  add_mem' := fun {x y} hx hy => by
    refine ⟨fun i j => ((hx.1 i j).add (hy.1 i j)).congr fun z _ => ext0_add _ _ z,
      fun i j k z h1 h2 => ?_⟩
    show ext0 (x i k + y i k) z = ext0 (x i j + y i j) z +
      ext0 (x j k + y j k) (D.G i j z) / deriv (D.G i j) z
    have e1 : ext0 (x i k) z = ext0 (x i j) z + ext0 (x j k) (D.G i j z) / deriv (D.G i j) z :=
      hx.2 i j k z h1 h2
    have e2 : ext0 (y i k) z = ext0 (y i j) z + ext0 (y j k) (D.G i j z) / deriv (D.G i j) z :=
      hy.2 i j k z h1 h2
    rw [ext0_add, ext0_add, ext0_add, e1, e2]
    ring
  zero_mem' := by
    refine ⟨fun i j => (differentiableOn_const (0 : ℂ)).congr fun z _ => ext0_zero z,
      fun i j k z _ _ => ?_⟩
    show ext0 0 z = ext0 0 z + ext0 0 (D.G i j z) / deriv (D.G i j) z
    rw [ext0_zero, ext0_zero, ext0_zero, zero_div, add_zero]
  smul_mem' := fun c x hx => by
    refine ⟨fun i j => ((hx.1 i j).const_mul c).congr fun z _ => ext0_smul _ _ z,
      fun i j k z h1 h2 => ?_⟩
    show ext0 (c • x i k) z = ext0 (c • x i j) z +
      ext0 (c • x j k) (D.G i j z) / deriv (D.G i j) z
    have e1 : ext0 (x i k) z = ext0 (x i j) z + ext0 (x j k) (D.G i j z) / deriv (D.G i j) z :=
      hx.2 i j k z h1 h2
    rw [ext0_smul, ext0_smul, ext0_smul, e1]
    ring

set_option synthInstance.maxHeartbeats 400000 in
theorem XS_closed : IsClosed (D.XS : Set D.E) := by
  refine IsSeqClosed.isClosed fun x x0 hx h => ?_
  have h2 : ∀ i, Tendsto (fun k => (x k).2 i) atTop (𝓝 (x0.2 i)) := fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto.comp h
  refine ⟨fun i => ext0_differentiable Metric.isOpen_ball (h2 i) fun k => (hx k).1 i,
    fun i hi => ?_⟩
  refine tendsto_nhds_unique (ext0_tendsto (h2 i) 0) ?_
  have : (fun k => ext0 ((x k).2 i) 0) = fun _ => (0 : ℂ) := funext fun k => (hx k).2 i hi
  rw [this]
  exact tendsto_const_nhds

set_option synthInstance.maxHeartbeats 400000 in
theorem YS_closed : IsClosed (D.YS : Set D.E') := by
  refine IsSeqClosed.isClosed fun x x0 hx h => ?_
  have h2 : ∀ i j, Tendsto (fun k => x k i j) atTop (𝓝 (x0 i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j
  refine ⟨fun i j => ext0_differentiable (D.isOpen_O i j) (h2 i j) fun k => (hx k).1 i j,
    fun i j k z h1 h3 => ?_⟩
  refine tendsto_nhds_unique (ext0_tendsto (h2 i k) z) ?_
  have : (fun l => ext0 (x l i k) z) = fun l =>
      ext0 (x l i j) z + ext0 (x l j k) (D.G i j z) / deriv (D.G i j) z :=
    funext fun l => (hx l).2 i j k z h1 h3
  rw [this]
  exact (ext0_tendsto (h2 i j) z).add ((ext0_tendsto (h2 j k) _).div_const _)

/-- `x` solves the linearised problem with right side `θ`. -/
def Rel (θ : D.E') (x : D.E) : Prop :=
  ∀ i j, ∀ z ∈ D.O i j,
    ext0 (θ i j) z = D.KS i j x.1 z + D.δ (fun i => ext0 (x.2 i)) i j z

theorem solve_bounded
    (hinj : ∀ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ), D.VF w →
      (∀ i j, ∀ z ∈ D.O i j, D.KS i j v z + D.δ w i j z = 0) →
      v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) D.r, w i z = 0)
    (hsolve : ∀ θ, D.Cocycle θ → ∃ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ), D.VF w ∧
      ∀ i j, ∀ z ∈ D.O i j, θ i j z = D.KS i j v z + D.δ w i j z)
    (hm : ∃ _ : Fin D.m, True) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ) (θ : Fin D.m → Fin D.m → ℂ → ℂ),
      (∀ i j, DifferentiableOn ℂ (θ i j) (D.O i j)) →
      (∀ i j, ∀ z ∈ D.O i j, ‖θ i j z‖ ≤ M) →
      (∀ i j k, ∀ z ∈ D.O i j, z ∈ D.O i k →
        θ i k z = θ i j z + θ j k (D.G i j z) / deriv (D.G i j) z) →
      ∃ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ), D.VF w ∧ ‖v‖ ≤ C * M ∧
        (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) D.r, ‖w i z‖ ≤ C * M) ∧
        ∀ i j, ∀ z ∈ D.O i j, θ i j z = D.KS i j v z + D.δ w i j z := by
  haveI : CompleteSpace D.XS := D.XS_closed.completeSpace_coe
  haveI : CompleteSpace D.YS := D.YS_closed.completeSpace_coe
  have hGmem : ∀ i j, ∀ z ∈ D.O i j, D.G i j z ∈ Metric.ball (0 : ℂ) D.r :=
    fun i j z hz => (D.mem_O_iff.1 hz).2.2
  -- uniqueness of solutions
  have huniq : ∀ (θ : D.E') (x y : D.XS), D.Rel θ x.1 → D.Rel θ y.1 → x = y := by
    intro θ x y hx hy
    have hw : D.VF (fun i z => ext0 (x.1.2 i) z - ext0 (y.1.2 i) z) := by
      refine ⟨fun i => (x.2.1 i).sub (y.2.1 i), fun i hi => ?_⟩
      show ext0 (x.1.2 i) 0 - ext0 (y.1.2 i) 0 = 0
      have h1 : ext0 (x.1.2 i) 0 = 0 := x.2.2 i hi
      have h2 : ext0 (y.1.2 i) 0 = 0 := y.2.2 i hi
      rw [h1, h2, sub_zero]
    have h := hinj (x.1.1 - y.1.1) _ hw (fun i j z hz => ?_)
    · apply Subtype.ext
      refine Prod.ext (sub_eq_zero.1 h.1) ?_
      funext i
      ext ⟨z, hz⟩
      have h2 := h.2 i z hz
      rw [ext0_of_mem _ hz, ext0_of_mem _ hz, sub_eq_zero] at h2
      exact h2
    · have h1 := hx i j z hz
      have h2 := hy i j z hz
      have h3 : D.KS i j (x.1.1 - y.1.1) z = D.KS i j x.1.1 z - D.KS i j y.1.1 z := by
        have h4 := D.KS_add i j (x.1.1 - y.1.1) y.1.1 z
        rw [sub_add_cancel] at h4
        rw [h4, add_sub_cancel_right]
      rw [h3]
      unfold δ at h1 h2 ⊢
      linear_combination h2 - h1
  -- existence
  have hex : ∀ θ : D.YS, ∃ x : D.XS, D.Rel θ.1 x.1 := by
    intro θ
    obtain ⟨v, w, hw, h⟩ := hsolve _ θ.2
    have hM : ∀ i j, ∀ z ∈ D.O i j, ‖ext0 (θ.1 i j) z‖ ≤ ‖θ.1‖ := by
      intro i j z hz
      rw [ext0_of_mem _ hz]
      exact ((θ.1 i j).norm_coe_le_norm _).trans
        ((norm_le_pi_norm (θ.1 i) j).trans (norm_le_pi_norm θ.1 i))
    have hbd := fun i => D.bounded_solution hM hw h i
    choose C hC using hbd
    let f : Fin D.m → BoundedContinuousFunction (Metric.ball (0 : ℂ) D.r) ℂ := fun i =>
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z => w i z.1)
        ((hw.1 i).continuousOn.restrict) (C i) (fun z => hC i z.1 z.2)
    have hf : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) D.r, ext0 (f i) z = w i z := by
      intro i z hz
      rw [ext0_of_mem _ hz]
      rfl
    have hmem : D.VF (fun i => ext0 (f i)) := by
      refine ⟨fun i => (hw.1 i).congr (hf i), fun i hi => ?_⟩
      show ext0 (f i) 0 = 0
      rw [hf i 0 D.zero_mem]
      exact hw.2 i hi
    refine ⟨⟨(v, f), hmem⟩, fun i j z hz => ?_⟩
    show ext0 (θ.1 i j) z = D.KS i j v z +
      (ext0 (f j) (D.G i j z) / deriv (D.G i j) z - ext0 (f i) z)
    rw [h i j z hz, hf i z hz.1, hf j _ (hGmem i j z hz)]
    rfl
  choose S hS using hex
  let Sl : D.YS →ₗ[ℂ] D.XS :=
    { toFun := S
      map_add' := fun θ θ' => by
        refine huniq (θ + θ').1 _ _ (hS _) (fun i j z hz => ?_)
        have h1 := hS θ i j z hz
        have h2 := hS θ' i j z hz
        have e1 : ext0 ((θ + θ').1 i j) z = ext0 (θ.1 i j) z + ext0 (θ'.1 i j) z :=
          ext0_add _ _ z
        have e2 : ∀ (k : Fin D.m) (y : ℂ), ext0 ((S θ + S θ').1.2 k) y
            = ext0 ((S θ).1.2 k) y + ext0 ((S θ').1.2 k) y := fun k y => ext0_add _ _ y
        have e3 : D.KS i j (S θ + S θ').1.1 z
            = D.KS i j (S θ).1.1 z + D.KS i j (S θ').1.1 z := D.KS_add _ _ _ _ _
        rw [e1, e3, h1, h2]
        unfold δ
        simp only [e2]
        ring
      map_smul' := fun c θ => by
        refine huniq (c • θ).1 _ _ (hS _) (fun i j z hz => ?_)
        have h1 := hS θ i j z hz
        have e1 : ext0 ((c • θ).1 i j) z = c * ext0 (θ.1 i j) z := ext0_smul _ _ z
        have e2 : ∀ (k : Fin D.m) (y : ℂ), ext0 ((c • S θ).1.2 k) y
            = c * ext0 ((S θ).1.2 k) y := fun k y => ext0_smul _ _ y
        have e3 : D.KS i j (c • S θ).1.1 z = c * D.KS i j (S θ).1.1 z := D.KS_smul _ _ _ _ _
        simp only [RingHom.id_apply]
        rw [e1, e3, h1]
        unfold δ
        simp only [e2]
        ring }
  have hcont : Continuous Sl := by
    refine Sl.continuous_of_seq_closed_graph fun u θ x hu hx => ?_
    refine huniq θ.1 x (S θ) (fun i j z hz => ?_) (hS θ)
    have hθ : ∀ i j, Tendsto (fun k => (u k).1 i j) atTop (𝓝 (θ.1 i j)) := by
      intro i j
      have h1 : Tendsto (fun k => (u k).1) atTop (𝓝 θ.1) :=
        (continuous_subtype_val.tendsto θ).comp hu
      exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 i) j
    have hx0 : Tendsto (fun k => (S (u k)).1) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    have hx1 : Tendsto (fun k => (S (u k)).1.1) atTop (𝓝 x.1.1) :=
      (continuous_fst.tendsto x.1).comp hx0
    have hx2 : ∀ i, Tendsto (fun k => (S (u k)).1.2 i) atTop (𝓝 (x.1.2 i)) := fun i =>
      tendsto_pi_nhds.1 ((continuous_snd.tendsto x.1).comp hx0) i
    have hKS : Tendsto (fun k => D.KS i j (S (u k)).1.1 z) atTop (𝓝 (D.KS i j x.1.1 z)) := by
      have hc : Continuous fun v : BaseModel g n => D.KS i j v z := by
        have h1 : Continuous fun v : BaseModel g n =>
            (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
              (fun s => D.φ j (D.ψ i z s)) b v) :=
          (show BaseModel g n →L[ℂ] ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ)
            (fun s => D.φ j (D.ψ i z s)) b).continuous
        exact h1.div_const _
      exact hc.continuousAt.tendsto.comp hx1
    have hlim : Tendsto (fun k => D.KS i j (S (u k)).1.1 z +
        D.δ (fun i => ext0 ((S (u k)).1.2 i)) i j z) atTop
        (𝓝 (D.KS i j x.1.1 z + D.δ (fun i => ext0 (x.1.2 i)) i j z)) := by
      refine hKS.add ?_
      unfold δ
      exact ((ext0_tendsto (hx2 j) _).div_const _).sub (ext0_tendsto (hx2 i) _)
    refine tendsto_nhds_unique (ext0_tendsto (hθ i j) z) (hlim.congr fun k => ?_)
    exact (hS (u k) i j z hz).symm
  let T : D.YS →L[ℂ] D.XS := ⟨Sl, hcont⟩
  refine ⟨‖T‖ + 1, by positivity, fun M θ hθd hθb hθc => ?_⟩
  obtain ⟨i0, _⟩ := hm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hθb i0 i0 0 (D.mem_O_self i0 D.zero_mem))
  let f : D.E' := fun i j =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun z : D.O i j => θ i j z.1)
      ((hθd i j).continuousOn.restrict) M (fun z => hθb i j z.1 z.2)
  have hf : ∀ i j, ∀ z ∈ D.O i j, ext0 (f i j) z = θ i j z := by
    intro i j z hz
    rw [ext0_of_mem _ hz]
    rfl
  have hfY : f ∈ D.YS := by
    refine ⟨fun i j => (hθd i j).congr (hf i j), fun i j k z h1 h2 => ?_⟩
    have h3 : D.G i j z ∈ D.O j k := by
      have hd := D.O_dom h1
      have hd' := D.O_dom h2
      have h4 := D.dom_trans hd hd'
      refine D.mem_O_iff.2 ⟨hGmem i j z h1, h4.1.2, ?_⟩
      rw [h4.2]
      exact hGmem i k z h2
    show ext0 (f i k) z = ext0 (f i j) z + ext0 (f j k) (D.G i j z) / deriv (D.G i j) z
    rw [hf i k z h2, hf i j z h1, hf j k _ h3]
    exact hθc i j k z h1 h2
  set x := T ⟨f, hfY⟩ with hx
  have hfn : ‖f‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun i => (pi_norm_le_iff_of_nonneg hM0).2 fun j => ?_
    exact (BoundedContinuousFunction.norm_le hM0).2 fun z => hθb i j z.1 z.2
  have hxn : ‖x.1‖ ≤ (‖T‖ + 1) * M := by
    have h1 : ‖x‖ ≤ ‖T‖ * ‖(⟨f, hfY⟩ : D.YS)‖ := T.le_opNorm _
    have h2 : ‖(⟨f, hfY⟩ : D.YS)‖ ≤ M := hfn
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg T)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM0))
  have hrel : D.Rel f x.1 := hS ⟨f, hfY⟩
  refine ⟨x.1.1, fun i => ext0 (x.1.2 i), x.2, (norm_fst_le x.1).trans hxn, fun i z hz => ?_,
    fun i j z hz => ?_⟩
  · show ‖ext0 (x.1.2 i) z‖ ≤ (‖T‖ + 1) * M
    rw [ext0_of_mem _ hz]
    exact ((x.1.2 i).norm_coe_le_norm _).trans
      ((norm_le_pi_norm x.1.2 i).trans ((norm_snd_le x.1).trans hxn))
  · rw [← hf i j z hz]
    exact hrel i j z hz

end Cover

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.CousinLinear

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

/-- The linearised Cousin problem of the central fibre is solvable with uniform bounds and has a
unique solution. -/
theorem linear_cousin :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    (h1 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (g n : ℕ), stableRange g n →
      Module.finrank ℂ (diffSpace M 1 0) = g →
      ∀ (s : Fin n → M), Function.Injective s →
      ∀ (ι : Type) [Finite ι] (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      let Cocycle : (ι → ι → M → ℂ) → Prop := fun θ =>
        (∀ i j, ((∀ p ∈ (U i ∩ U j), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), θ i j ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i ∩ U j) → θ i j (s k) = 0))) ∧
        (∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, θ i k x = θ i j x + θ j k x)
      ∃ κ : Fin (3*g+n-3) → ι → ι → M → ℂ, (∀ a, Cocycle (κ a)) ∧
        ∀ θ, Cocycle θ → ∃ (t : Fin (3*g+n-3) → ℂ) (w : ι → M → ℂ),
          (∀ i, ((∀ p ∈ (U i), ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
            ∀ᶠ z in 𝓝 (chartAt ℂ p p), w i ((chartAt ℂ p).symm z) = h z * chartFactor M p z) ∧
          (∀ k, s k ∈ (U i) → w i (s k) = 0))) ∧
          ∀ i j, ∀ x ∈ U i ∩ U j, θ i j x = (∑ a, t a * κ a i j x) + (w j x - w i x)) →
    ∀ (m : ℕ) (V : Set F.B) (W : Fin m → Set F.T) (φ : Fin m → F.T → ℂ)
      (ψ : Fin m → ℂ → F.B → F.T),
    IsOpen V → b ∈ V →
    (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
        ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
      (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) →
    (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) →
    (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
      ∀ j, j ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j) →
    ∀ r : ℝ, 3/4 ≤ r → r < 1 →
        let O : Fin m → Fin m → Set ℂ := fun i j =>
          {z | z ∈ Metric.ball (0 : ℂ) r ∧ ∃ z' ∈ Metric.ball (0 : ℂ) r, ψ j z' b = ψ i z b}
        let G : Fin m → Fin m → ℂ → ℂ := fun i j z => φ j (ψ i z b)
        let KS : Fin m → Fin m → BaseModel g n → ℂ → ℂ := fun i j v z =>
          (show ℂ from mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) (fun s => φ j (ψ i z s)) b v) /
            deriv (G i j) z
        let δ : (Fin m → ℂ → ℂ) → Fin m → Fin m → ℂ → ℂ := fun w i j z =>
          w j (G i j z) / deriv (G i j) z - w i z
        let VF : (Fin m → ℂ → ℂ) → Prop := fun w =>
          (∀ i, DifferentiableOn ℂ (w i) (Metric.ball (0 : ℂ) r)) ∧
          (∀ i, (∃ k : Fin n, ∀ t ∈ V, ψ i 0 t = F.F.mark k t) → w i 0 = 0)
        ∃ C : ℝ, 0 < C ∧
          (∀ (M : ℝ) (θ : Fin m → Fin m → ℂ → ℂ),
            (∀ i j, DifferentiableOn ℂ (θ i j) (O i j)) →
            (∀ i j, ∀ z ∈ O i j, ‖θ i j z‖ ≤ M) →
            (∀ i j k, ∀ z ∈ O i j, z ∈ O i k →
              θ i k z = θ i j z + θ j k (G i j z) / deriv (G i j) z) →
            ∃ (v : BaseModel g n) (w : Fin m → ℂ → ℂ), VF w ∧ ‖v‖ ≤ C * M ∧
              (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖w i z‖ ≤ C * M) ∧
              ∀ i j, ∀ z ∈ O i j, θ i j z = KS i j v z + δ w i j z) ∧
          (∀ (v : BaseModel g n) (w : Fin m → ℂ → ℂ), VF w →
            (∀ i j, ∀ z ∈ O i j, KS i j v z + δ w i j z = 0) →
            v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) r, w i z = 0) := by
  intro g n hst F b hb hks h1 m V W φ ψ hV hbV hW hcov hmk r hr1 hr2
  let D : CousinLinear.Cover F b := ⟨m, V, W, φ, ψ, hV, hbV, hW, hcov, hmk, r, hr1, hr2⟩
  have hinj : ∀ (v : BaseModel g n) (w : Fin D.m → ℂ → ℂ), D.VF w →
      (∀ i j, ∀ z ∈ D.O i j, D.KS i j v z + D.δ w i j z = 0) →
      v = 0 ∧ ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) D.r, w i z = 0 :=
    fun v w hw h => D.injective hb hks hw h
  have hdec := D.decompose hst hb h1
  have hsolve := D.solve hst hb hks hdec
  have hm : ∃ _ : Fin D.m, True := by
    haveI := CousinLinear.connected_normalisation (F := F) (b := b) hb
    obtain ⟨a⟩ := (inferInstance : Nonempty (F.obj b).val.curve.N)
    obtain ⟨i, _⟩ := D.near_exists a
    exact ⟨i, trivial⟩
  obtain ⟨C, hC, hbound⟩ := D.solve_bounded hinj hsolve hm
  exact ⟨C, hC, hbound, hinj⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

end
