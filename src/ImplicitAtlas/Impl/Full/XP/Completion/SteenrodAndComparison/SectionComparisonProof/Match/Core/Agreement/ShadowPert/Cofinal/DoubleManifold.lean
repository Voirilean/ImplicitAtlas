import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal.RegularValue
import VirtualFundamentalClass.Impl.Geometry.SubmersionCoordinates
import VirtualFundamentalClass.Impl.Geometry.SubmersionInverseSlice

/-!
# Algebraic smooth double of a compact regular sublevel set

Given `CutoffData` `(f, C)` and a regular value `c ∈ (0, 1)` of `f`, we consider the smooth
hypersurface `DoubleSet f c = {(x, t) ∈ B × ℝ | f x - c = t ^ 2}`.
We show that `↥(DoubleSet f c)` is a compact, Hausdorff, second-countable smooth `n`-manifold
without boundary, using `VFC.submersion_coordinates` and `VFC.submersion_inverse_slice`.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open Set Filter

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal

section DoubleManifold

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

/-- The algebraic double of `{x | f x ≥ c}` inside `B × ℝ`. -/
def DoubleSet (f : B → ℝ) (c : ℝ) : Set (B × ℝ) :=
  { p | f p.1 - c = p.2 ^ 2 }

/-- Continuous linear equivalence `(VFC.Rn n × ℝ) ≃L[ℝ] VFC.Rn (n + 1)`. -/
def splitEquiv (n : ℕ) : (VFC.Rn n × ℝ) ≃L[ℝ] VFC.Rn (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.snoc p.1 p.2)
      invFun := fun u => ((EuclideanSpace.equiv (Fin n) ℝ).symm (Fin.init u), u (Fin.last n))
      map_add' := fun p q => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Fin.snoc_castSucc]
      map_smul' := fun r p => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Fin.snoc_castSucc]
      left_inv := fun ⟨v, t⟩ => by
        apply Prod.ext
        · ext j; simp [Fin.init, Fin.snoc_castSucc]
        · simp
      right_inv := fun u => by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp [Fin.init, Fin.snoc_castSucc] }

/-- `DoubleSet D.f c` is compact when `c > 0`. -/
theorem isCompact_doubleSet {S W : Set B} (D : CutoffData B n S W)
    {c : ℝ} (hc : 0 < c) : IsCompact (DoubleSet D.f c) := by
  have hclosed : IsClosed (DoubleSet D.f c) :=
    isClosed_eq ((D.f_smooth.continuous.comp continuous_fst).sub continuous_const)
      (continuous_snd.pow 2)
  obtain ⟨M, hM⟩ := D.C_compact.exists_bound_of_continuousOn D.f_smooth.continuous.continuousOn
  let R : ℝ := Real.sqrt (max M 0)
  have hsub : DoubleSet D.f c ⊆ D.C ×ˢ Set.Icc (-R) R := by
    rintro ⟨x, t⟩ hxt
    change D.f x - c = t ^ 2 at hxt
    have hxC : x ∈ D.C := by
      by_contra hnot
      have h0 : D.f x = 0 := D.f_zero_outside x hnot
      have hsq : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    refine ⟨hxC, ?_⟩
    have hfx_le : D.f x ≤ M := by
      have := hM x hxC
      rw [Real.norm_eq_abs, abs_of_nonneg (D.f_nonneg x)] at this
      exact this
    have ht2 : t ^ 2 ≤ max M 0 := by
      have : t ^ 2 ≤ M := by linarith
      exact this.trans (le_max_left M 0)
    have ht_abs : |t| ≤ R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt ht2
    exact abs_le.1 ht_abs
  exact (D.C_compact.prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- `↥(DoubleSet D.f c)` is second countable when `c > 0`. -/
theorem secondCountable_doubleSet {S W : Set B} (D : CutoffData B n S W)
    {c : ℝ} (hc : 0 < c) : SecondCountableTopology ↥(DoubleSet D.f c) := by
  let U : Set B := ⋃ i : Fin D.k, (chartAt (VFC.Rn n) (D.pts i)).source
  haveI : SecondCountableTopology ↥U := secondCountable_iUnion_chart_source D.pts
  have hsubU : ∀ p : ↥(DoubleSet D.f c), p.1.1 ∈ U := by
    intro p
    apply D.C_subset_charts
    by_contra hnot
    have h0 : D.f p.1.1 = 0 := D.f_zero_outside p.1.1 hnot
    have hsq : 0 ≤ p.1.2 ^ 2 := sq_nonneg p.1.2
    have hp : D.f p.1.1 - c = p.1.2 ^ 2 := p.2
    linarith
  let φ : ↥(DoubleSet D.f c) → ↥U × ℝ := fun p => (⟨p.1.1, hsubU p⟩, p.1.2)
  have hind : Topology.IsInducing φ := by
    have hmap : Topology.IsInducing (Prod.map (Subtype.val : ↥U → B) (id : ℝ → ℝ)) :=
      Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
    have hsub : Topology.IsInducing ((Prod.map (Subtype.val : ↥U → B) (id : ℝ → ℝ)) ∘ φ) :=
      Topology.IsInducing.subtypeVal
    exact hmap.of_comp_iff.1 hsub
  exact hind.secondCountableTopology

/-- Standard linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] VFC.Rn 1`. -/
private def realToRn1' : ℝ ≃ₗᵢ[ℝ] VFC.Rn 1 :=
  { toFun := fun x => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => x)
    invFun := fun v => v 0
    left_inv := fun _ => rfl
    right_inv := fun v => by ext i; fin_cases i; rfl
    map_add' := fun _ _ => by ext i; rfl
    map_smul' := fun _ _ => by ext i; rfl
    norm_map' := fun x => by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }

/-- Ambient product chart on `B × ℝ` around a point `x₀ : B`. -/
private def ambChart (x₀ : B) : PartialHomeomorph (B × ℝ) (VFC.Rn (n + 1)) :=
  ((chartAt (VFC.Rn n) x₀).prod (PartialHomeomorph.refl ℝ)).trans
    (splitEquiv n).toHomeomorph.toPartialHomeomorph

/-- Local defining equation of `DoubleSet f c` in `ambChart x₀`. -/
private def localEq (f : B → ℝ) (c : ℝ) (x₀ : B) (u : VFC.Rn (n + 1)) : VFC.Rn 1 :=
  let v := (splitEquiv n).symm u
  realToRn1' (f ((chartAt (VFC.Rn n) x₀).symm v.1) - c - v.2 ^ 2)

private lemma localEq_zero_iff {f : B → ℝ} {c : ℝ} {x₀ : B} {q : B × ℝ}
    (hq : q ∈ (ambChart (n := n) x₀).source) :
    localEq f c x₀ (ambChart (n := n) x₀ q) = 0 ↔ q ∈ DoubleSet f c := by
  have hq1 : q.1 ∈ (chartAt (VFC.Rn n) x₀).source := hq.1.1
  have hsplit : (splitEquiv n).symm (ambChart (n := n) x₀ q) =
      (chartAt (VFC.Rn n) x₀ q.1, q.2) := by
    simp [ambChart]
  simp only [localEq, hsplit, (chartAt (VFC.Rn n) x₀).left_inv hq1, DoubleSet, Set.mem_setOf_eq]
  constructor
  · intro h
    have h0 : f q.1 - c - q.2 ^ 2 = 0 := by
      exact realToRn1'.injective (by simpa using h)
    linarith
  · intro h
    have h0 : f q.1 - c - q.2 ^ 2 = 0 := by linarith
    simp [h0]

private lemma localEq_contDiffAt {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (x₀ : B)
    {u : VFC.Rn (n + 1)} (hu : u ∈ (ambChart (n := n) x₀).target) :
    ContDiffAt ℝ ∞ (localEq f c x₀) u := by
  let e := chartAt (VFC.Rn n) x₀
  have hv1 : ((splitEquiv n).symm u).1 ∈ e.target := hu.2.1
  have hcomp : ContDiffAt ℝ ∞ (f ∘ e.symm) ((splitEquiv n).symm u).1 :=
    contDiffAt_comp_chart_symm hf (chart_mem_atlas _ x₀) hv1
  have hs : ContDiffAt ℝ ∞ (fun u : VFC.Rn (n + 1) => ((splitEquiv n).symm u).1) u :=
    (ContinuousLinearMap.fst ℝ (VFC.Rn n) ℝ |>.comp (splitEquiv n).symm.toContinuousLinearMap).contDiff.contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun u : VFC.Rn (n + 1) => ((splitEquiv n).symm u).2) u :=
    (ContinuousLinearMap.snd ℝ (VFC.Rn n) ℝ |>.comp (splitEquiv n).symm.toContinuousLinearMap).contDiff.contDiffAt
  have hscalar : ContDiffAt ℝ ∞
      (fun u : VFC.Rn (n + 1) => f (e.symm ((splitEquiv n).symm u).1) - c - ((splitEquiv n).symm u).2 ^ 2) u :=
    ((hcomp.comp u hs).sub contDiffAt_const).sub (ht.pow 2)
  exact realToRn1'.toContinuousLinearEquiv.contDiff.contDiffAt.comp u hscalar

private lemma localEq_surjective {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x : B, f x = c →
      Function.Surjective (fderiv ℝ (f ∘ (chartAt (VFC.Rn n) x).symm) (chartAt (VFC.Rn n) x x)))
    (p₀ : ↥(DoubleSet f c)) :
    Function.Surjective (fderiv ℝ (localEq f c p₀.1.1) (ambChart (n := n) p₀.1.1 p₀.1)) := by
  let x₀ := p₀.1.1
  let t₀ := p₀.1.2
  let e := chartAt (VFC.Rn n) x₀
  let u₀ := ambChart (n := n) x₀ p₀.1
  have hu₀_tgt : u₀ ∈ (ambChart (n := n) x₀).target :=
    (ambChart (n := n) x₀).map_source ⟨⟨mem_chart_source _ _, trivial⟩, trivial⟩
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hF_diff : DifferentiableAt ℝ (localEq f c x₀) u₀ :=
    (localEq_contDiffAt hf c x₀ hu₀_tgt).differentiableAt h1
  let L := realToRn1'.toContinuousLinearEquiv
  by_cases ht0 : t₀ = 0
  · have hfx : f x₀ = c := by
      have hp : f x₀ - c = t₀ ^ 2 := p₀.2
      rw [ht0] at hp; linarith
    have hsurj_x := hreg x₀ hfx
    let ι : VFC.Rn n → VFC.Rn (n + 1) := fun v => splitEquiv n (v, 0)
    have hι_diff : DifferentiableAt ℝ ι (e x₀) :=
      ((splitEquiv n).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (VFC.Rn n) |>.prod 0)).differentiableAt
    have hι_val : ι (e x₀) = u₀ := by
      simp [ι, u₀, ambChart, ht0, e, t₀, x₀]
    have hcomp_eq : localEq f c x₀ ∘ ι = fun v => L (f (e.symm v) - c) := by
      funext v
      simp [localEq, ι, L, e]
    have hchain : fderiv ℝ (localEq f c x₀ ∘ ι) (e x₀) =
        (fderiv ℝ (localEq f c x₀) u₀).comp (fderiv ℝ ι (e x₀)) := by
      rw [← hι_val]
      exact fderiv_comp (e x₀) (hι_val.symm ▸ hF_diff) hι_diff
    have hfe_diff : DifferentiableAt ℝ (f ∘ e.symm) (e x₀) :=
      (contDiffAt_comp_chart_symm hf (chart_mem_atlas _ x₀)
        (e.map_source (mem_chart_source _ _))).differentiableAt h1
    have hcomp_d : fderiv ℝ (localEq f c x₀ ∘ ι) (e x₀) =
        L.toContinuousLinearMap.comp (fderiv ℝ (f ∘ e.symm) (e x₀)) := by
      rw [hcomp_eq]
      have hsub : HasFDerivAt (fun v => f (e.symm v) - c) (fderiv ℝ (f ∘ e.symm) (e x₀)) (e x₀) :=
        hfe_diff.hasFDerivAt.sub_const c
      exact (L.toContinuousLinearMap.hasFDerivAt.comp (e x₀) hsub).fderiv
    intro w
    obtain ⟨v, hv⟩ := hsurj_x (L.symm w)
    refine ⟨fderiv ℝ ι (e x₀) v, ?_⟩
    have hstep := congrArg (fun T => T v) hchain.symm
    dsimp only at hstep
    rw [hcomp_d] at hstep
    change (fderiv ℝ (localEq f c p₀.1.1) (ambChart (n := n) p₀.1.1 p₀.1)) (fderiv ℝ ι (e x₀) v) =
      L (fderiv ℝ (f ∘ (chartAt (VFC.Rn n) x₀).symm) (chartAt (VFC.Rn n) x₀ x₀) v) at hstep
    rw [hv, L.apply_symm_apply] at hstep
    exact hstep
  · let γ : ℝ → VFC.Rn (n + 1) := fun t => splitEquiv n (e x₀, t)
    have hγ_diff : DifferentiableAt ℝ γ t₀ := by
      have h : γ = fun t => splitEquiv n (e x₀, 0) + splitEquiv n (0, t) := by
        funext t; dsimp only [γ]; rw [← map_add]; simp
      rw [h]
      exact (differentiableAt_const _).add
        ((splitEquiv n).toContinuousLinearMap.comp
          ((0 : ℝ →L[ℝ] VFC.Rn n).prod (ContinuousLinearMap.id ℝ ℝ))).differentiableAt
    have hγ_val : γ t₀ = u₀ := by
      simp [γ, u₀, ambChart, e, t₀, x₀]
    have hcomp_eq : localEq f c x₀ ∘ γ = fun t => L (f x₀ - c - t ^ 2) := by
      funext t
      simp [localEq, γ, L, e, (chartAt (VFC.Rn n) x₀).left_inv (mem_chart_source _ _)]
    have hderiv_scalar : HasDerivAt (fun t : ℝ => f x₀ - c - t ^ 2) (-(2 * t₀)) t₀ := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t₀) t₀ := by
        simpa using (hasDerivAt_pow 2 t₀)
      simpa using (hasDerivAt_const t₀ (f x₀ - c)).sub hsq
    have hderiv_comp : HasDerivAt (localEq f c x₀ ∘ γ) (L (-(2 * t₀))) t₀ := by
      rw [hcomp_eq]
      exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hderiv_scalar
    have hchain : fderiv ℝ (localEq f c x₀ ∘ γ) t₀ =
        (fderiv ℝ (localEq f c x₀) u₀).comp (fderiv ℝ γ t₀) := by
      rw [← hγ_val]
      exact fderiv_comp t₀ (hγ_val.symm ▸ hF_diff) hγ_diff
    intro w
    let a : ℝ := (L.symm w) / (-(2 * t₀))
    refine ⟨fderiv ℝ γ t₀ a, ?_⟩
    have hstep := congrArg (fun T => T a) hchain.symm
    dsimp only at hstep
    have hval : fderiv ℝ (localEq f c x₀ ∘ γ) t₀ a = a • L (-(2 * t₀)) := by
      rw [hderiv_comp.hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.smulRight_apply]
    rw [hval] at hstep
    have hne : -(2 * t₀) ≠ 0 := by
      intro h0
      apply ht0
      linarith
    have hres : a • L (-(2 * t₀)) = w := by
      rw [← map_smul]
      have : a • (-(2 * t₀)) = L.symm w := by
        simp [a, smul_eq_mul, div_mul_cancel₀ _ hne]
      rw [this, L.apply_symm_apply]
    rw [hres] at hstep
    exact hstep

/-- Chart data constructed at a single point `p₀` of `DoubleSet f c`. -/
private structure LocalDoubleChart (f : B → ℝ) (c : ℝ) (p₀ : ↥(DoubleSet f c)) where
  chart : PartialHomeomorph ↥(DoubleSet f c) (VFC.Rn n)
  mem_source : p₀ ∈ chart.source
  ρ : VFC.Rn (n + 1) → VFC.Rn n
  ψ : VFC.Rn n → VFC.Rn (n + 1)
  ρ_smooth : ContDiff ℝ ∞ ρ
  ψ_smooth : ∀ y ∈ chart.target, ContDiffAt ℝ ∞ ψ y
  source_sub_amb : ∀ p ∈ chart.source, p.1 ∈ (ambChart (n := n) p₀.1.1).source
  target_sub_amb : ∀ y ∈ chart.target, ψ y ∈ (ambChart (n := n) p₀.1.1).target
  toFun_eq : ∀ p ∈ chart.source, chart p = ρ (ambChart (n := n) p₀.1.1 p.1)
  invFun_eq : ∀ y ∈ chart.target, (chart.symm y).1 = (ambChart (n := n) p₀.1.1).symm (ψ y)

private lemma exists_localDoubleChart {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x : B, f x = c →
      Function.Surjective (fderiv ℝ (f ∘ (chartAt (VFC.Rn n) x).symm) (chartAt (VFC.Rn n) x x)))
    (p₀ : ↥(DoubleSet f c)) : Nonempty (LocalDoubleChart (n := n) f c p₀) := by
  let E := ambChart (n := n) p₀.1.1
  let F := localEq (n := n) f c p₀.1.1
  have hp₀_src : p₀.1 ∈ E.source := ⟨⟨mem_chart_source _ _, trivial⟩, trivial⟩
  let u₀ := E p₀.1
  have hu₀_tgt : u₀ ∈ E.target := E.map_source hp₀_src
  have hF0 : F u₀ = 0 := (localEq_zero_iff hp₀_src).2 p₀.2
  have hF_sm : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ F u := by
    filter_upwards [E.open_target.mem_nhds hu₀_tgt] with u hu
    exact localEq_contDiffAt hf c p₀.1.1 hu
  have hF_surj : Function.Surjective (fderiv ℝ F u₀) := localEq_surjective hf hreg p₀
  obtain ⟨ρ, e_iso, hρ0, hρ_sm, hder⟩ :=
    VFC.submersion_coordinates (n := n + 1) (r := 1) (d := n) rfl F u₀ hF0 hF_sm hF_surj
  obtain ⟨ψ, hψ0, hψ_ev, hret_ev⟩ :=
    VFC.submersion_inverse_slice (n := n + 1) (r := 1) (d := n) rfl F u₀ hF0 hF_sm hF_surj
      ρ e_iso ⟨hρ0, hρ_sm, hder⟩
  obtain ⟨W₁, hW₁_sub, hW₁_open, hu₀_W₁⟩ :=
    mem_nhds_iff.1 (Filter.Eventually.and (E.open_target.mem_nhds hu₀_tgt) hret_ev)
  have hψ_cont0 : ContinuousAt ψ 0 := (hψ_ev.self_of_nhds.1).continuousAt
  have hψ_W₁ : ∀ᶠ y in 𝓝 (0 : VFC.Rn n), ψ y ∈ W₁ :=
    hψ_cont0.tendsto (by simpa [hψ0] using hW₁_open.mem_nhds hu₀_W₁)
  obtain ⟨V₁, hV₁_sub, hV₁_open, h0_V₁⟩ := mem_nhds_iff.1 (hψ_ev.and hψ_W₁)
  let U : Set (B × ℝ) := E.source ∩ E ⁻¹' (W₁ ∩ ρ ⁻¹' V₁)
  have hU_open : IsOpen U :=
    E.continuousOn_toFun.isOpen_inter_preimage E.open_source
      (hW₁_open.inter (hV₁_open.preimage hρ_sm.continuous))
  have hp₀_U : p₀.1 ∈ U := ⟨hp₀_src, hu₀_W₁, by simpa [u₀, hρ0] using h0_V₁⟩
  have hinv_mem : ∀ y ∈ V₁, E.symm (ψ y) ∈ DoubleSet f c := by
    intro y hy
    have hψ_tgt : ψ y ∈ E.target := (hW₁_sub (hV₁_sub hy).2).1
    have hsym_src : E.symm (ψ y) ∈ E.source := E.map_target hψ_tgt
    rw [← localEq_zero_iff hsym_src, E.right_inv hψ_tgt]
    exact (hV₁_sub hy).1.2.1
  let invF : VFC.Rn n → ↥(DoubleSet f c) := fun y =>
    if hy : y ∈ V₁ then ⟨E.symm (ψ y), hinv_mem y hy⟩ else p₀
  let φ : PartialHomeomorph ↥(DoubleSet f c) (VFC.Rn n) :=
    { toFun := fun p => ρ (E p.1)
      invFun := invF
      source := Subtype.val ⁻¹' U
      target := V₁
      map_source' := fun p hp => hp.2.2
      map_target' := fun y hy => by
        simp only [invF, hy, ↓reduceDIte, Set.mem_preimage]
        have hψW₁ : ψ y ∈ W₁ := (hV₁_sub hy).2
        have hψ_tgt : ψ y ∈ E.target := (hW₁_sub hψW₁).1
        refine ⟨E.map_target hψ_tgt, ?_, ?_⟩
        · simpa [Set.mem_preimage, E.right_inv hψ_tgt] using hψW₁
        · simpa [Set.mem_preimage, E.right_inv hψ_tgt, (hV₁_sub hy).1.2.2] using hy
      left_inv' := fun p hp => by
        have hpV₁ : ρ (E p.1) ∈ V₁ := hp.2.2
        simp only [invF, hpV₁, ↓reduceDIte]
        apply Subtype.ext
        have hF0p : F (E p.1) = 0 := (localEq_zero_iff hp.1).2 p.2
        have hret : ψ (ρ (E p.1)) = E p.1 := (hW₁_sub hp.2.1).2 hF0p
        change E.symm (ψ (ρ (E p.1))) = p.1
        rw [hret, E.left_inv hp.1]
      right_inv' := fun y hy => by
        simp only [invF, hy, ↓reduceDIte]
        have hψ_tgt : ψ y ∈ E.target := (hW₁_sub (hV₁_sub hy).2).1
        rw [E.right_inv hψ_tgt]
        exact (hV₁_sub hy).1.2.2
      open_source := hU_open.preimage continuous_subtype_val
      open_target := hV₁_open
      continuousOn_toFun := by
        refine hρ_sm.continuous.comp_continuousOn ?_
        exact E.continuousOn_toFun.comp continuous_subtype_val.continuousOn
          (fun p hp => hp.1)
      continuousOn_invFun := by
        intro y hy
        have hcont_val : ContinuousAt (fun z => E.symm (ψ z)) y := by
          have hψ_tgt : ψ y ∈ E.target := (hW₁_sub (hV₁_sub hy).2).1
          exact (E.continuousOn_invFun.continuousAt (E.open_target.mem_nhds hψ_tgt)).comp
            ((hV₁_sub hy).1.1.continuousAt)
        rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
        exact hcont_val.continuousWithinAt.congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with z hz; simp [invF, hz])
          (by simp [invF, hy]) }
  exact ⟨{ chart := φ
           mem_source := hp₀_U
           ρ := ρ
           ψ := ψ
           ρ_smooth := hρ_sm
           ψ_smooth := fun y hy => (hV₁_sub hy).1.1
           source_sub_amb := fun p hp => hp.1
           target_sub_amb := fun y hy => (hW₁_sub (hV₁_sub hy).2).1
           toFun_eq := fun _ _ => rfl
           invFun_eq := fun y hy => by simp [φ, invF, hy, E] }⟩

/-- Smooth manifold structure on `↥(DoubleSet f c)` at a regular value `c`. -/
def doubleChartedSpace {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x : B, f x = c →
      Function.Surjective (fderiv ℝ (f ∘ (chartAt (VFC.Rn n) x).symm) (chartAt (VFC.Rn n) x x))) :
    ChartedSpace (VFC.Rn n) ↥(DoubleSet f c) :=
  let fam : ∀ p : ↥(DoubleSet f c), LocalDoubleChart (n := n) f c p :=
    fun p => (exists_localDoubleChart hf hreg p).some
  { atlas := Set.range (fun p => (fam p).chart)
    chartAt := fun p => (fam p).chart
    mem_chart_source := fun p => (fam p).mem_source
    chart_mem_atlas := fun p => ⟨p, rfl⟩ }

theorem doubleIsManifold {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x : B, f x = c →
      Function.Surjective (fderiv ℝ (f ∘ (chartAt (VFC.Rn n) x).symm) (chartAt (VFC.Rn n) x x))) :
    letI := doubleChartedSpace (n := n) hf hreg
    IsManifold 𝓘(ℝ, VFC.Rn n) ∞ ↥(DoubleSet f c) := by
  letI := doubleChartedSpace (n := n) hf hreg
  let fam : ∀ p : ↥(DoubleSet f c), LocalDoubleChart (n := n) f c p :=
    fun p => (exists_localDoubleChart hf hreg p).some
  haveI : HasGroupoid ↥(DoubleSet f c) (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    have hcomp_smooth : ∀ (p q : ↥(DoubleSet f c)),
        ContDiffOn ℝ ∞ ((fam p).chart.symm.trans (fam q).chart)
          ((fam p).chart.symm.trans (fam q).chart).source := by
      intro p q y hy
      have hy_tgt : y ∈ (fam p).chart.target := hy.1
      have hinv_src : (fam p).chart.symm y ∈ (fam q).chart.source := hy.2
      let Ep := ambChart (n := n) p.1.1
      let Eq := ambChart (n := n) q.1.1
      have hψ_tgt : (fam p).ψ y ∈ Ep.target := (fam p).target_sub_amb y hy_tgt
      have hEp_sym : Ep.symm ((fam p).ψ y) ∈ Eq.source := by
        rw [← (fam p).invFun_eq y hy_tgt]
        exact (fam q).source_sub_amb _ hinv_src
      have htrans_smooth : ContDiffAt ℝ ∞ (Eq ∘ Ep.symm) ((fam p).ψ y) := by
        let ep := chartAt (VFC.Rn n) p.1.1
        let eq := chartAt (VFC.Rn n) q.1.1
        have hB_mem : ep.symm.trans eq ∈ contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n) :=
          StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n))
            (chart_mem_atlas _ _) (chart_mem_atlas _ _)
        have hv_src : ((splitEquiv n).symm ((fam p).ψ y)).1 ∈ (ep.symm.trans eq).source :=
          ⟨hψ_tgt.2.1, hEp_sym.1.1⟩
        have hB_sm : ContDiffAt ℝ ∞ (eq ∘ ep.symm) ((splitEquiv n).symm ((fam p).ψ y)).1 := by
          have hsm : ContDiffWithinAt ℝ ∞ (eq ∘ ep.symm) (ep.symm.trans eq).source
              ((splitEquiv n).symm ((fam p).ψ y)).1 := by
            have := hB_mem.1 _ (by simpa [modelWithCornersSelf_coe, Set.range_id] using hv_src)
            simpa [modelWithCornersSelf_coe, Set.range_id, PartialHomeomorph.trans_apply] using this
          exact hsm.contDiffAt ((ep.symm.trans eq).open_source.mem_nhds hv_src)
        have hs : ContDiffAt ℝ ∞ (fun u : VFC.Rn (n + 1) => ((splitEquiv n).symm u).1) ((fam p).ψ y) :=
          (ContinuousLinearMap.fst ℝ (VFC.Rn n) ℝ |>.comp (splitEquiv n).symm.toContinuousLinearMap).contDiff.contDiffAt
        have ht : ContDiffAt ℝ ∞ (fun u : VFC.Rn (n + 1) => ((splitEquiv n).symm u).2) ((fam p).ψ y) :=
          (ContinuousLinearMap.snd ℝ (VFC.Rn n) ℝ |>.comp (splitEquiv n).symm.toContinuousLinearMap).contDiff.contDiffAt
        have hcomp1 : ContDiffAt ℝ ∞ ((eq ∘ ep.symm) ∘ fun u : VFC.Rn (n + 1) =>
            ((splitEquiv n).symm u).1) ((fam p).ψ y) :=
          hB_sm.comp ((fam p).ψ y) hs
        have hprod : ContDiffAt ℝ ∞ (fun u : VFC.Rn (n + 1) =>
            (eq (ep.symm ((splitEquiv n).symm u).1), ((splitEquiv n).symm u).2)) ((fam p).ψ y) :=
          hcomp1.prod ht
        have hEq_eq : Eq ∘ Ep.symm = fun u =>
            splitEquiv n (eq (ep.symm ((splitEquiv n).symm u).1), ((splitEquiv n).symm u).2) := by
          funext u; rfl
        rw [hEq_eq]
        exact (splitEquiv n).contDiff.contDiffAt.comp ((fam p).ψ y) hprod
      have hfull : ContDiffAt ℝ ∞ (fun z => (fam q).ρ (Eq (Ep.symm ((fam p).ψ z)))) y :=
        (fam q).ρ_smooth.contDiffAt.comp y (htrans_smooth.comp y ((fam p).ψ_smooth y hy_tgt))
      have hev : ((fam p).chart.symm.trans (fam q).chart) =ᶠ[𝓝 y]
          (fun z => (fam q).ρ (Eq (Ep.symm ((fam p).ψ z)))) := by
        filter_upwards [((fam p).chart.symm.trans (fam q).chart).open_source.mem_nhds hy] with z hz
        simp only [PartialHomeomorph.trans_apply]
        have hz2 : (fam p).chart.symm z ∈ (fam q).chart.source := hz.2
        have hz1 : z ∈ (fam p).chart.target := hz.1
        rw [(fam q).toFun_eq ((fam p).chart.symm z) hz2, (fam p).invFun_eq z hz1]
      exact (hfull.congr_of_eventuallyEq hev).contDiffWithinAt
    exact ⟨by simpa [contDiffPregroupoid, modelWithCornersSelf_coe, Set.range_id] using hcomp_smooth p q,
           by simpa [contDiffPregroupoid, modelWithCornersSelf_coe, Set.range_id] using hcomp_smooth q p⟩
  exact ⟨⟩

end DoubleManifold

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal
