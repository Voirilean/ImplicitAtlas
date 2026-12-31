import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueContSplit
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz.HurwitzBall

/-!
# Hurwitz argument and unique median component (`HurwitzUniqueMedianStep`)

Proves `ImplicitAtlas.Full.HF.TrajDMUniqueContSplit.HurwitzUniqueMedianStep` for card
`XT3_HF_TRAJ_DM_UNIQUE_CONT_HURWITZ`.

Given a continuous fibre map `f : C₀ → ℂP¹` whose normalization pullback `g = f ∘ ν₀ : N₀ → ℂP¹`
is globally holomorphic, sending the 3 marked points to `(0, 1, ∞)`, and obtained as the
smooth-locus limit of `canonicalCrossRatioPt` along `b k → b₀`:
1. Away from `branchPoints`, if `x₁ ≠ x₂` lie in non-constant components of `N₀`, then
   `g x₁ ≠ g x₂` (using disjoint isothermal fibre charts, uniform convergence via compactness,
   the Maximum Modulus Hurwitz lemma `hurwitz_exists_zero`, and `canonicalThreeMarkMap_spec`).
2. By the open mapping theorem on non-constant components and finiteness of `branchPoints`,
   `g x₁ ≠ g x₂` holds for all distinct `x₁, x₂` in non-constant components of `N₀`.
3. Since `C₀` is connected, `N₀` is compact, and `f` takes distinct values `0, 1`, at least one
   component `K` of `N₀` is non-constant; by surjectivity of non-constant components onto `ℂP¹`,
   `K` is unique, `g` is injective on `K`, and `g` is constant on every `K' ≠ K`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz.Basic

private lemma total_realise_aux {n : ℕ} (P : DM.CurvePatch 0 n)
    {b : P.B} {z : P.T} (hz : P.F.proj z = b) (y : (P.obj b).val.curve.C)
    (hy : (P.realise b y).val = z) :
    P.total z = Quotient.mk _ ⟨P.obj b, y⟩ := by
  subst hz
  have hsub : P.realise (P.F.proj z) y = ⟨z, rfl⟩ := Subtype.ext hy
  have hsymm : (P.realise (P.F.proj z)).symm ⟨z, rfl⟩ = y := by
    rw [← hsub, Homeomorph.symm_apply_apply]
  simp only [DM.CurvePatch.total, hsymm]

private lemma canonicalCrossRatioPt_realise {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n) (b : P.B) (y : (P.obj b).val.curve.C) :
    canonicalCrossRatioPt hEU n hn t (P.total (P.realise b y).val) =
      canonicalThreeMarkMap hEU hn (P.obj b) t y := by
  rw [total_realise_aux P (P.realise b y).property y rfl]
  rfl

private lemma mem_smoothLocus_of_not_mem_branchPoints {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) {x : (P.obj b₀).val.curve.N}
    (hx : x ∉ (P.obj b₀).val.curve.branchPoints) :
    (P.realise b₀ ((P.obj b₀).val.curve.ν x)).val ∈
      P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
  by_contra hnot
  obtain ⟨z₁, z₂, hne, htwo⟩ :=
    (P.geom.norm b₀).two_lifts (P.realise b₀ ((P.obj b₀).val.curve.ν x)) hnot
  let a₁ := (P.norm b₀).symm z₁
  let a₂ := (P.norm b₀).symm z₂
  have ha_ne : a₁ ≠ a₂ := fun h => hne (by simpa [a₁, a₂] using congrArg (P.norm b₀) h)
  have hν₁ : (P.obj b₀).val.curve.ν a₁ = (P.obj b₀).val.curve.ν x := by
    apply (P.realise b₀).injective
    rw [P.descent b₀ a₁]
    have hz₁ : (P.geom.norm b₀).ν z₁ = P.realise b₀ ((P.obj b₀).val.curve.ν x) :=
      (htwo z₁).2 (Or.inl rfl)
    simpa [a₁] using hz₁
  have hν₂ : (P.obj b₀).val.curve.ν a₂ = (P.obj b₀).val.curve.ν x := by
    apply (P.realise b₀).injective
    rw [P.descent b₀ a₂]
    have hz₂ : (P.geom.norm b₀).ν z₂ = P.realise b₀ ((P.obj b₀).val.curve.ν x) :=
      (htwo z₂).2 (Or.inr rfl)
    simpa [a₂] using hz₂
  by_cases h1 : x = a₁
  · exact hx ⟨a₂, h1 ▸ ha_ne, hν₂.symm⟩
  · exact hx ⟨a₁, h1, hν₁.symm⟩

private lemma eq_of_realise_ν_eq_of_smooth {n : ℕ} (P : DM.CurvePatch 0 n) (b : P.B)
    {x y : (P.obj b).val.curve.N}
    (hsm : (P.realise b ((P.obj b).val.curve.ν x)).val ∈
      P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    (heq : (P.realise b ((P.obj b).val.curve.ν x)).val =
      (P.realise b ((P.obj b).val.curve.ν y)).val) : x = y := by
  have hsub : P.realise b ((P.obj b).val.curve.ν x) = P.realise b ((P.obj b).val.curve.ν y) :=
    Subtype.ext heq
  rw [P.descent b x, P.descent b y] at hsub
  have hsm' : ((P.geom.norm b).ν (P.norm b x)).val ∈
      P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
    rwa [← P.descent b x]
  exact (P.norm b).injective ((P.geom.norm b).unique_lift _ _ hsm' hsub)

/-- Uniform convergence on `closedBall 0 ρ` in the target chart `ψ = chartAt ℂ w₀` derived from
`SmoothLocusLimit` and compactness of `closedBall 0 ρ`. -/
private lemma chart_uniform_converge {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B) (hb : Tendsto b atTop (𝓝 b₀))
    (f : (P.obj b₀).val.curve.C → AN.RiemannSphere)
    (hg_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν))
    (hLim : SmoothLocusLimit hEU n hn P t b₀ b (fun y => f ((P.realise b₀).symm y)))
    {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < C.r)
    (w₀ : AN.RiemannSphere)
    (h_in : ∀ z ∈ closedBall (0 : ℂ) ρ,
      f ((P.obj b₀).val.curve.ν (C.lift b₀ z)) ∈ (chartAt ℂ w₀).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) ρ,
      canonicalThreeMarkMap hEU hn (P.obj (b k)) t ((P.obj (b k)).val.curve.ν (C.lift (b k) z)) ∈
        (chartAt ℂ w₀).source ∧
      ‖chartAt ℂ w₀ (canonicalThreeMarkMap hEU hn (P.obj (b k)) t
          ((P.obj (b k)).val.curve.ν (C.lift (b k) z))) -
        chartAt ℂ w₀ (f ((P.obj b₀).val.curve.ν (C.lift b₀ z)))‖ < ε := by
  classical
  let ψ := chartAt ℂ w₀
  let g := f ∘ (P.obj b₀).val.curve.ν
  let g_k : ∀ k, (P.obj (b k)).val.curve.N → AN.RiemannSphere :=
    fun k => canonicalThreeMarkMap hEU hn (P.obj (b k)) t ∘ (P.obj (b k)).val.curve.ν
  by_contra hnot
  have hfreq : ∃ᶠ k in atTop, ∃ z ∈ closedBall (0 : ℂ) ρ,
      ¬ (g_k k (C.lift (b k) z) ∈ ψ.source ∧
        ‖ψ (g_k k (C.lift (b k) z)) - ψ (g (C.lift b₀ z))‖ < ε) := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun k hk => by
      push_neg at hk
      obtain ⟨z, hz, hbad⟩ := hk
      refine ⟨z, hz, fun ⟨hs, hd⟩ => not_le.2 hd (hbad hs)⟩
  obtain ⟨φ, hφ_mono, hφ_ex⟩ := extraction_of_frequently_atTop hfreq
  choose z hz_mem hz_bad using hφ_ex
  obtain ⟨z₀, hz₀_mem, φ', hφ'_mono, hzw⟩ := closedBall_tendsto_subseq hz_mem
  let σ : ℕ → ℕ := φ ∘ φ'
  have hσ_mono : StrictMono σ := hφ_mono.comp hφ'_mono
  let w : ℕ → ℂ := z ∘ φ'
  have hw_mem : ∀ j, w j ∈ closedBall (0 : ℂ) ρ := fun j => hz_mem (φ' j)
  have hw_tend : Tendsto w atTop (𝓝 z₀) := hzw
  -- Extend `w` along `σ` to a full sequence `w_full : ℕ → ℂ` converging to `z₀`.
  let w_full : ℕ → ℂ := fun k =>
    @dite ℂ (∃ j, σ j = k) (Classical.propDecidable _)
      (fun h => w (Classical.choose h)) (fun _ => z₀)
  have hw_full_ball : ∀ k, w_full k ∈ ball (0 : ℂ) C.r := by
    intro k
    dsimp only [w_full]
    rcases Classical.em (∃ j, σ j = k) with h | h
    · rw [dif_pos h]
      exact closedBall_subset_ball hρr (hw_mem _)
    · rw [dif_neg h]
      exact closedBall_subset_ball hρr hz₀_mem
  have hw_full_tend : Tendsto w_full atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hw_tend) δ hδ
    refine ⟨σ J, fun k hk => ?_⟩
    dsimp only [w_full]
    rcases Classical.em (∃ j, σ j = k) with h | h
    · rw [dif_pos h]
      have hj : J ≤ Classical.choose h := by
        by_contra hlt
        push_neg at hlt
        have := hσ_mono hlt
        rw [Classical.choose_spec h] at this
        omega
      exact hJ _ hj
    · rw [dif_neg h]
      simpa using hδ
  -- Lift to `P.T` on the fibres `b k`.
  let Z : ℕ → P.T := fun k =>
    if b k ∈ C.U then C.Φ (b k) (w_full k) else P.F.mark t.1.1 (b k)
  have hZ_proj : ∀ k, P.F.proj (Z k) = b k := by
    intro k
    dsimp only [Z]
    split_ifs with hbU
    · exact C.proj_eq (b k) hbU (w_full k) (hw_full_ball k)
    · exact P.F.mark_section t.1.1 (b k)
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) C.r := closedBall_subset_ball hρr hz₀_mem
  have hZ_tend : Tendsto Z atTop (𝓝 (C.Φ b₀ z₀)) := by
    have hpair : Tendsto (fun k => (b k, w_full k)) atTop (𝓝 (b₀, z₀)) := by
      rw [nhds_prod_eq, Filter.tendsto_prod_iff']
      exact ⟨hb, hw_full_tend⟩
    have hΦ_at : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, z₀) :=
      C.continuousOn_Φ.continuousAt ((C.isOpen_U.prod isOpen_ball).mem_nhds ⟨C.mem_U, hz₀_ball⟩)
    have hΦ_tend : Tendsto (fun k => C.Φ (b k) (w_full k)) atTop (𝓝 (C.Φ b₀ z₀)) :=
      hΦ_at.tendsto.comp hpair
    refine hΦ_tend.congr' ?_
    filter_upwards [hb.eventually (C.isOpen_U.mem_nhds C.mem_U)] with k hk
    have hk' : b k ∈ C.U := hk
    simp only [Z, if_pos hk']
  have hz₀_proj : P.F.proj (C.Φ b₀ z₀) = b₀ := C.proj_eq b₀ C.mem_U z₀ hz₀_ball
  have hz₀_sm : C.Φ b₀ z₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
    C.smooth_mem b₀ C.mem_U z₀ hz₀_ball
  have hlim_Z := hLim.1 Z (C.Φ b₀ z₀) hz₀_proj hz₀_sm hZ_proj hZ_tend
  have hval_lim : f ((P.realise b₀).symm ⟨C.Φ b₀ z₀, hz₀_proj⟩) = g (C.lift b₀ z₀) := by
    have hsub : P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ z₀)) = ⟨C.Φ b₀ z₀, hz₀_proj⟩ :=
      Subtype.ext (C.lift_eq b₀ C.mem_U z₀ hz₀_ball)
    rw [← hsub, Homeomorph.symm_apply_apply]
    rfl
  dsimp only at hlim_Z
  rw [hval_lim] at hlim_Z
  have hlim_sub : Tendsto (fun j => g_k (σ j) (C.lift (b (σ j)) (w j))) atTop
      (𝓝 (g (C.lift b₀ z₀))) := by
    have h1 := hlim_Z.comp hσ_mono.tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [(hb.comp hσ_mono.tendsto_atTop).eventually (C.isOpen_U.mem_nhds C.mem_U)]
      with j hj
    have hj' : b (σ j) ∈ C.U := hj
    have hw_eq : w_full (σ j) = w j := by
      have hex : ∃ j', σ j' = σ j := ⟨j, rfl⟩
      dsimp only [w_full]
      rw [dif_pos hex]
      have hch : Classical.choose hex = j := hσ_mono.injective (Classical.choose_spec hex)
      rw [hch]
    have hZ_eq : Z (σ j) = C.Φ (b (σ j)) (w j) := by
      simp only [Z, if_pos hj', hw_eq]
    simp only [Function.comp_apply, hZ_eq]
    rw [← C.lift_eq (b (σ j)) hj' (w j) (closedBall_subset_ball hρr (hw_mem j))]
    exact canonicalCrossRatioPt_realise hn P t (b (σ j)) _
  have hgz₀_src : g (C.lift b₀ z₀) ∈ ψ.source := h_in z₀ hz₀_mem
  have hψ_at : ContinuousAt ψ (g (C.lift b₀ z₀)) := ψ.continuousAt hgz₀_src
  have hψ_sub : Tendsto (fun j => ψ (g_k (σ j) (C.lift (b (σ j)) (w j)))) atTop
      (𝓝 (ψ (g (C.lift b₀ z₀)))) := hψ_at.tendsto.comp hlim_sub
  have hψ_lim : ContinuousAt (fun z => ψ (g (C.lift b₀ z))) z₀ := by
    have hlift_at : ContinuousAt (C.lift b₀) z₀ :=
      (C.lift_hol b₀ C.mem_U).continuousOn.continuousAt (isOpen_ball.mem_nhds hz₀_ball)
    have hgl_at : ContinuousAt (fun z => g (C.lift b₀ z)) z₀ :=
      ContinuousAt.comp (g := g) (hg_hol.continuous.continuousAt (x := C.lift b₀ z₀)) hlift_at
    exact hψ_at.comp (f := fun z => g (C.lift b₀ z)) hgl_at
  have hψ_w : Tendsto (fun j => ψ (g (C.lift b₀ (w j)))) atTop (𝓝 (ψ (g (C.lift b₀ z₀)))) :=
    hψ_lim.tendsto.comp hw_tend
  have hev_src : ∀ᶠ j in atTop, g_k (σ j) (C.lift (b (σ j)) (w j)) ∈ ψ.source :=
    hlim_sub.eventually (ψ.open_source.mem_nhds hgz₀_src)
  have hev_d1 : ∀ᶠ j in atTop,
      ‖ψ (g_k (σ j) (C.lift (b (σ j)) (w j))) - ψ (g (C.lift b₀ z₀))‖ < ε / 2 :=
    (hψ_sub.eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono fun j hj => by
      simpa [Metric.mem_ball, Complex.dist_eq] using hj
  have hev_d2 : ∀ᶠ j in atTop,
      ‖ψ (g (C.lift b₀ (w j))) - ψ (g (C.lift b₀ z₀))‖ < ε / 2 :=
    (hψ_w.eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono fun j hj => by
      simpa [Metric.mem_ball, Complex.dist_eq] using hj
  obtain ⟨j, hj_src, hj1, hj2⟩ := (hev_src.and (hev_d1.and hev_d2)).exists
  have hdist : ‖ψ (g_k (σ j) (C.lift (b (σ j)) (w j))) - ψ (g (C.lift b₀ (w j)))‖ < ε := by
    calc
      ‖ψ (g_k (σ j) (C.lift (b (σ j)) (w j))) - ψ (g (C.lift b₀ (w j)))‖
          = ‖(ψ (g_k (σ j) (C.lift (b (σ j)) (w j))) - ψ (g (C.lift b₀ z₀))) -
              (ψ (g (C.lift b₀ (w j))) - ψ (g (C.lift b₀ z₀)))‖ := by ring_nf
      _ ≤ ‖ψ (g_k (σ j) (C.lift (b (σ j)) (w j))) - ψ (g (C.lift b₀ z₀))‖ +
            ‖ψ (g (C.lift b₀ (w j))) - ψ (g (C.lift b₀ z₀))‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hj1 hj2
      _ = ε := add_halves ε
  exact hz_bad (φ' j) ⟨hj_src, hdist⟩

/-- Helper: given an isothermal chart `C` at `p₀` with `C.lift b₀ 0 = x` in a non-constant
component, produce a radius `ρ ∈ (0, C.r)` and open `U' ∈ 𝓝 b₀` inside `C.U` such that:
- `C.Φ` maps `U' ×ˢ closedBall 0 ρ` into a prescribed open neighborhood `V` of `p₀`;
- `h z = ψ (g (C.lift b₀ z)) - ψ (g x)` vanishes at `0` and has no other zeros on `closedBall 0 ρ`;
- `h_seq k z = ψ (g_k (C.lift (b k) z)) - ψ (g x)` eventually has a zero `z_k ∈ ball 0 ρ`
  and a nonzero point `u ∈ ball 0 ρ` with both images in `ψ.source`. -/
private lemma chart_hurwitz_zero_and_nonconst
    {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B) (hb : Tendsto b atTop (𝓝 b₀))
    (f : (P.obj b₀).val.curve.C → AN.RiemannSphere)
    (hg_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν))
    (hLim : SmoothLocusLimit hEU n hn P t b₀ b (fun y => f ((P.realise b₀).symm y)))
    {x : (P.obj b₀).val.curve.N}
    (hx_nc : ¬ IsConstOn (f ∘ (P.obj b₀).val.curve.ν) (ConnectedComponents.mk x))
    {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀) (hlift0 : C.lift b₀ 0 = x)
    {V : Set P.T} (hV_open : IsOpen V) (hp₀V : p₀ ∈ V) :
    ∀ᶠ k in atTop,
      ∃ z ∈ ball (0 : ℂ) C.r, ∃ u ∈ ball (0 : ℂ) C.r,
        b k ∈ C.U ∧
        C.Φ (b k) z ∈ V ∧
        canonicalThreeMarkMap hEU hn (P.obj (b k)) t ((P.obj (b k)).val.curve.ν (C.lift (b k) z)) =
          f ((P.obj b₀).val.curve.ν x) ∧
        canonicalThreeMarkMap hEU hn (P.obj (b k)) t ((P.obj (b k)).val.curve.ν (C.lift (b k) u)) ≠
          f ((P.obj b₀).val.curve.ν x) := by
  let g := f ∘ (P.obj b₀).val.curve.ν
  let w₀ : AN.RiemannSphere := g x
  let ψ := chartAt ℂ w₀
  let g_k : ∀ k, (P.obj (b k)).val.curve.N → AN.RiemannSphere :=
    fun k => canonicalThreeMarkMap hEU hn (P.obj (b k)) t ∘ (P.obj (b k)).val.curve.ν
  let h : ℂ → ℂ := fun z => ψ (g (C.lift b₀ z)) - ψ w₀
  let h_seq : ℕ → ℂ → ℂ := fun k z => ψ (g_k k (C.lift (b k) z)) - ψ w₀
  -- Step 1: `h` is analytic at `0`, `h 0 = 0`, and `h` is not eventually zero at `0`.
  have hg_lift_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g ∘ C.lift b₀) (ball 0 C.r) :=
    hg_hol.comp_contMDiffOn (C.lift_hol b₀ C.mem_U)
  have hg_lift0 : (g ∘ C.lift b₀) 0 = w₀ := by simp [g, w₀, hlift0]
  have hψ_src0 : g (C.lift b₀ 0) ∈ ψ.source := by
    simp [g, hlift0, w₀, ψ]
  have h_in_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), g (C.lift b₀ z) ∈ ψ.source := by
    have hcont : ContinuousAt (g ∘ C.lift b₀) 0 :=
      hg_lift_hol.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self C.hr))
    exact hcont.preimage_mem_nhds (ψ.open_source.mem_nhds hψ_src0)
  have hh_ana : AnalyticAt ℂ h 0 := by
    have hmd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g ∘ C.lift b₀) 0 :=
      hg_lift_hol.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self C.hr))
    have h2 := (contMDiffAt_iff.1 hmd).2
    have h3 : ContDiffAt ℂ ω (fun z => ψ (g (C.lift b₀ z))) 0 := by
      simpa [ψ, w₀, hlift0, extChartAt, Function.comp_def, contDiffWithinAt_univ] using h2
    have h4 := ((h3.sub (contDiffAt_const (c := ψ w₀))).of_le
      (le_top : (1 : WithTop ℕ∞) ≤ ω)).eventually (by decide)
    exact Complex.analyticAt_iff_eventually_differentiableAt.2
      (h4.mono fun y hy => hy.differentiableAt le_rfl)
  have hh_not_ev0 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0 := by
    intro h0
    apply not_eventually_const_of_not_constOn hg_hol hx_nc (rfl : ConnectedComponents.mk x = _)
    have himg : C.lift b₀ '' ball 0 C.r ∈ 𝓝 x := by
      simpa [hlift0] using image_ball_mem_nhds_of_hol_inj C.hr
        (C.lift_hol b₀ C.mem_U) (C.lift_inj b₀ C.mem_U)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.1
      (h0.and (h_in_nhds.and (isOpen_ball.mem_nhds (mem_ball_self C.hr))))
    set r' := min δ C.r
    have hr' : 0 < r' := lt_min hδ C.hr
    have himg' : C.lift b₀ '' ball 0 r' ∈ 𝓝 x := by
      have hhol' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.lift b₀) (ball 0 r') :=
        (C.lift_hol b₀ C.mem_U).mono (ball_subset_ball (min_le_right _ _))
      have hinj' : Set.InjOn (C.lift b₀) (ball 0 r') :=
        (C.lift_inj b₀ C.mem_U).mono (ball_subset_ball (min_le_right _ _))
      simpa [hlift0] using image_ball_mem_nhds_of_hol_inj hr' hhol' hinj'
    refine Filter.mem_of_superset himg' ?_
    rintro y ⟨z, hz, rfl⟩
    have hzδ : z ∈ ball (0 : ℂ) δ := ball_subset_ball (min_le_left _ _) hz
    have hhz : h z = 0 := (hδ_sub z hzδ).1
    have hsrcz : g (C.lift b₀ z) ∈ ψ.source := (hδ_sub z hzδ).2.1
    have hψeq : ψ (g (C.lift b₀ z)) = ψ w₀ := sub_eq_zero.1 hhz
    exact ψ.injOn hsrcz (mem_chart_source ℂ w₀) hψeq
  have hh_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z ≠ 0 :=
    hh_ana.eventually_eq_zero_or_eventually_ne_zero.resolve_left hh_not_ev0
  -- Step 2: Shrink `U' ∋ b₀` and `ρ > 0` so `C.Φ` maps `U' × closedBall 0 ρ` into `V`,
  -- `g (C.lift b₀ z) ∈ ψ.source` on `closedBall 0 ρ`, and `h z ≠ 0` on `closedBall 0 ρ \ {0}`.
  have hΦ_at : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, 0) :=
    C.continuousOn_Φ.continuousAt ((C.isOpen_U.prod isOpen_ball).mem_nhds ⟨C.mem_U, mem_ball_self C.hr⟩)
  have hp₀V' : C.Φ b₀ 0 ∈ V := C.center.symm ▸ hp₀V
  have hΦ_pre : (fun q : P.B × ℂ => C.Φ q.1 q.2) ⁻¹' V ∈ 𝓝 (b₀, (0 : ℂ)) :=
    hΦ_at.preimage_mem_nhds (hV_open.mem_nhds hp₀V')
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hΦ_pre
  obtain ⟨U₁, hU₁, W₁, hW₁, hUW⟩ := hΦ_pre
  have hW₁_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ W₁ := hW₁
  have hball_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) C.r :=
    isOpen_ball.mem_nhds (mem_ball_self C.hr)
  obtain ⟨δ, hδ, hδ_all⟩ := Metric.eventually_nhds_iff_ball.1
    (h_in_nhds.and ((eventually_nhdsWithin_iff.1 hh_ne).and (hW₁_ev.and hball_ev)))
  set ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  have hρ_sub_δ : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) δ := closedBall_subset_ball hρδ
  have hρr : ρ < C.r := by
    have : (ρ : ℂ) ∈ ball (0 : ℂ) C.r :=
      (hδ_all (ρ : ℂ) (hρ_sub_δ (by simp [abs_of_pos hρ]))).2.2.2
    simpa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ.le, abs_of_pos hρ] using this
  have h_in_cl : ∀ z ∈ closedBall (0 : ℂ) ρ, g (C.lift b₀ z) ∈ ψ.source :=
    fun z hz => (hδ_all z (hρ_sub_δ hz)).1
  have hh_sph : ∀ z ∈ sphere (0 : ℂ) ρ, h z ≠ 0 := by
    intro z hz
    have hzne : z ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith
    exact (hδ_all z (hρ_sub_δ (sphere_subset_closedBall hz))).2.1 hzne
  have hh0 : h 0 = 0 := by simp [h, g, hlift0, w₀]
  have hh_cont : ContinuousOn h (closedBall (0 : ℂ) ρ) := by
    intro z hz
    have hz_ball : z ∈ ball (0 : ℂ) C.r := closedBall_subset_ball hρr hz
    have hlift_at : ContinuousAt (C.lift b₀) z :=
      (C.lift_hol b₀ C.mem_U).continuousOn.continuousAt (isOpen_ball.mem_nhds hz_ball)
    have hψ_at : ContinuousAt ψ (g (C.lift b₀ z)) := ψ.continuousAt (h_in_cl z hz)
    have hgl_at : ContinuousAt (fun w => g (C.lift b₀ w)) z :=
      ContinuousAt.comp (g := g) (hg_hol.continuous.continuousAt (x := C.lift b₀ z)) hlift_at
    exact ((hψ_at.comp (f := fun w => g (C.lift b₀ w)) hgl_at).sub
      continuousAt_const).continuousWithinAt
  -- Step 3: Uniform convergence & holomorphy of `h_seq k` on `closedBall 0 ρ`.
  have hunif_all : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) ρ,
      g_k k (C.lift (b k) z) ∈ ψ.source ∧ ‖h_seq k z - h z‖ < ε := by
    intro ε hε
    filter_upwards [chart_uniform_converge hn P t b₀ b hb f hg_hol hLim C hρ hρr w₀ h_in_cl hε]
      with k hk z hz
    refine ⟨(hk z hz).1, ?_⟩
    simpa [h_seq, h, g_k, g, ψ] using (hk z hz).2
  have hev_src : ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) ρ, g_k k (C.lift (b k) z) ∈ ψ.source := by
    filter_upwards [hunif_all 1 one_pos] with k hk z hz using (hk z hz).1
  have hev_hol : ∀ᶠ k in atTop, DiffContOnCl ℂ (h_seq k) (ball (0 : ℂ) ρ) := by
    filter_upwards [hb.eventually (C.isOpen_U.mem_nhds C.mem_U), hev_src] with k hkU hksrc
    have hdiff_cl : DifferentiableOn ℂ (h_seq k) (closedBall (0 : ℂ) ρ) := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℂ) C.r := closedBall_subset_ball hρr hz
      have hgk_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g_k k) :=
        (canonicalThreeMarkMap_spec hEU hn (P.obj (b k)) t).2.1
      have hlift_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.lift (b k)) z :=
        (C.lift_hol (b k) hkU).contMDiffAt (isOpen_ball.mem_nhds hz_ball)
      have hcomp_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (g_k k ∘ C.lift (b k)) z :=
        (hgk_hol _).comp z hlift_at
      have hψ_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ (g_k k (C.lift (b k) z)) := by
        have := contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (H := ℂ) (x := w₀)
        exact this.contMDiffAt (ψ.open_source.mem_nhds (hksrc z hz))
      have htot : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => ψ (g_k k (C.lift (b k) w))) z :=
        hψ_at.comp z hcomp_at
      have hcd : ContDiffAt ℂ ω (fun w => ψ (g_k k (C.lift (b k) w))) z := by
        have := (contMDiffAt_iff.1 htot).2
        simpa [extChartAt, Function.comp_def, contDiffWithinAt_univ] using this
      have hda : DifferentiableAt ℂ (h_seq k) z :=
        (hcd.differentiableAt (le_top : (1 : WithTop ℕ∞) ≤ ω)).sub (differentiableAt_const _)
      exact hda.differentiableWithinAt
    refine ⟨hdiff_cl.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) hρ.ne']
    exact hdiff_cl.continuousOn
  have hev_zero : ∀ᶠ k in atTop, ∃ z ∈ ball (0 : ℂ) ρ, h_seq k z = 0 :=
    hurwitz_exists_zero hρ hh_cont hh0 hh_sph hev_hol
      (fun ε hε => (hunif_all ε hε).mono fun k hk z hz => (hk z hz).2)
  -- Step 4: Also pick `u = ρ / 2 ∈ ball 0 ρ` where `h u ≠ 0`, so eventually `h_seq k u ≠ 0`.
  set u : ℂ := ((ρ / 2 : ℝ) : ℂ)
  have hu_ball : u ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
    exact half_lt_self hρ
  have hu_ne0 : u ≠ 0 := by
    intro h0
    have : (ρ / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.1 h0
    linarith
  have hhu_ne : h u ≠ 0 :=
    (hδ_all u (hρ_sub_δ (ball_subset_closedBall hu_ball))).2.1 hu_ne0
  have hev_u : ∀ᶠ k in atTop, h_seq k u ≠ 0 := by
    have hnorm_pos : 0 < ‖h u‖ := norm_pos_iff.2 hhu_ne
    filter_upwards [hunif_all ‖h u‖ hnorm_pos] with k hk
    have hlt := (hk u (ball_subset_closedBall hu_ball)).2
    intro h0
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  filter_upwards [hb.eventually (C.isOpen_U.mem_nhds C.mem_U), hb.eventually hU₁,
    hev_src, hev_zero, hev_u] with k hkU hkU₁ hksrc ⟨z, hz_ball, hz0⟩ hku
  refine ⟨z, ball_subset_ball hρr.le hz_ball, u, ball_subset_ball hρr.le hu_ball, hkU, ?_, ?_, ?_⟩
  · have hzW₁ : z ∈ W₁ := (hδ_all z (hρ_sub_δ (ball_subset_closedBall hz_ball))).2.2.1
    exact hUW (Set.mk_mem_prod hkU₁ hzW₁)
  · have hψeq : ψ (g_k k (C.lift (b k) z)) = ψ w₀ := sub_eq_zero.1 hz0
    exact ψ.injOn (hksrc z (ball_subset_closedBall hz_ball)) (mem_chart_source ℂ w₀) hψeq
  · intro heq
    apply hku
    simp only [h_seq, g_k, g, w₀, Function.comp_apply, heq, sub_self]

/-- Away from `branchPoints`, two distinct points in non-constant components of `N₀` cannot
have the same `f ∘ ν₀`-image. -/
private lemma ne_of_nonconst_smooth
    (hIso : IsothermalFibreChartsStep)
    {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B) (hb : Tendsto b atTop (𝓝 b₀))
    (f : (P.obj b₀).val.curve.C → AN.RiemannSphere)
    (hg_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν))
    (hLim : SmoothLocusLimit hEU n hn P t b₀ b (fun y => f ((P.realise b₀).symm y)))
    {x₁ x₂ : (P.obj b₀).val.curve.N}
    (hx₁_sm : x₁ ∉ (P.obj b₀).val.curve.branchPoints)
    (hx₂_sm : x₂ ∉ (P.obj b₀).val.curve.branchPoints)
    (hne : x₁ ≠ x₂)
    (hnc₁ : ¬ IsConstOn (f ∘ (P.obj b₀).val.curve.ν) (ConnectedComponents.mk x₁))
    (hnc₂ : ¬ IsConstOn (f ∘ (P.obj b₀).val.curve.ν) (ConnectedComponents.mk x₂)) :
    f ((P.obj b₀).val.curve.ν x₁) ≠ f ((P.obj b₀).val.curve.ν x₂) := by
  intro heq
  letI : T2Space P.T := P.geom.total_hausdorff
  let p₁ : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x₁)).val
  let p₂ : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x₂)).val
  have hp₁_sm : p₁ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
    mem_smoothLocus_of_not_mem_branchPoints P b₀ hx₁_sm
  have hp₂_sm : p₂ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
    mem_smoothLocus_of_not_mem_branchPoints P b₀ hx₂_sm
  have hp_ne : p₁ ≠ p₂ := fun hp => hne (eq_of_realise_ν_eq_of_smooth P b₀ hp₁_sm hp)
  obtain ⟨V₁, V₂, hV₁, hV₂, hp₁V, hp₂V, hdisj⟩ := t2_separation hp_ne
  obtain ⟨C₁⟩ := hIso n hn P b₀ p₁ (P.realise b₀ _).property hp₁_sm
  obtain ⟨C₂⟩ := hIso n hn P b₀ p₂ (P.realise b₀ _).property hp₂_sm
  have hlift₁ : C₁.lift b₀ 0 = x₁ := by
    apply eq_of_realise_ν_eq_of_smooth P b₀
    · rw [C₁.lift_eq b₀ C₁.mem_U 0 (mem_ball_self C₁.hr), C₁.center]
      exact hp₁_sm
    · rw [C₁.lift_eq b₀ C₁.mem_U 0 (mem_ball_self C₁.hr), C₁.center]
  have hlift₂ : C₂.lift b₀ 0 = x₂ := by
    apply eq_of_realise_ν_eq_of_smooth P b₀
    · rw [C₂.lift_eq b₀ C₂.mem_U 0 (mem_ball_self C₂.hr), C₂.center]
      exact hp₂_sm
    · rw [C₂.lift_eq b₀ C₂.mem_U 0 (mem_ball_self C₂.hr), C₂.center]
  have hev₁ := chart_hurwitz_zero_and_nonconst hn P t b₀ b hb f hg_hol hLim hnc₁ C₁ hlift₁ hV₁ hp₁V
  have hev₂ := chart_hurwitz_zero_and_nonconst hn P t b₀ b hb f hg_hol hLim hnc₂ C₂ hlift₂ hV₂ hp₂V
  obtain ⟨k, ⟨z₁, hz₁, u₁, hu₁, hkU₁, hΦ₁V, hgk_z₁, hgk_u₁⟩,
      ⟨z₂, hz₂, u₂, hu₂, hkU₂, hΦ₂V, hgk_z₂, hgk_u₂⟩⟩ := (hev₁.and hev₂).exists
  -- In fibre `b k`, both `C₁.lift (b k) z₁` and `C₂.lift (b k) z₂` lie in the unique
  -- non-constant component `K_k` of `canonicalThreeMarkMap`.
  obtain ⟨K_k, ⟨hK_inj, hK_const⟩, _⟩ :=
    (canonicalThreeMarkMap_spec hEU hn (P.obj (b k)) t).2.2.2.2.2
  have hcc₁ : ConnectedComponents.mk (C₁.lift (b k) u₁) =
      ConnectedComponents.mk (C₁.lift (b k) z₁) := by
    have hpre : IsPreconnected (C₁.lift (b k) '' ball (0 : ℂ) C₁.r) :=
      (convex_ball (0 : ℂ) C₁.r).isPreconnected.image (C₁.lift (b k))
        (C₁.lift_hol (b k) hkU₁).continuousOn
    have hsub := hpre.subset_connectedComponent (mem_image_of_mem _ hz₁)
    exact Quotient.sound (connectedComponent_eq (hsub (mem_image_of_mem _ hu₁))).symm
  have hcc₂ : ConnectedComponents.mk (C₂.lift (b k) u₂) =
      ConnectedComponents.mk (C₂.lift (b k) z₂) := by
    have hpre : IsPreconnected (C₂.lift (b k) '' ball (0 : ℂ) C₂.r) :=
      (convex_ball (0 : ℂ) C₂.r).isPreconnected.image (C₂.lift (b k))
        (C₂.lift_hol (b k) hkU₂).continuousOn
    have hsub := hpre.subset_connectedComponent (mem_image_of_mem _ hz₂)
    exact Quotient.sound (connectedComponent_eq (hsub (mem_image_of_mem _ hu₂))).symm
  have hmem₁ : ConnectedComponents.mk (C₁.lift (b k) z₁) = K_k := by
    by_contra hneK
    have hsame := hK_const _ hneK (C₁.lift (b k) u₁) (C₁.lift (b k) z₁) hcc₁ rfl
    exact hgk_u₁ (hsame.trans hgk_z₁)
  have hmem₂ : ConnectedComponents.mk (C₂.lift (b k) z₂) = K_k := by
    by_contra hneK
    have hsame := hK_const _ hneK (C₂.lift (b k) u₂) (C₂.lift (b k) z₂) hcc₂ rfl
    exact hgk_u₂ (hsame.trans hgk_z₂)
  have hval_eq : (canonicalThreeMarkMap hEU hn (P.obj (b k)) t ∘ (P.obj (b k)).val.curve.ν)
        (C₁.lift (b k) z₁) =
      (canonicalThreeMarkMap hEU hn (P.obj (b k)) t ∘ (P.obj (b k)).val.curve.ν)
        (C₂.lift (b k) z₂) := by
    simp only [Function.comp_apply, hgk_z₁, hgk_z₂, heq]
  have hlift_eq : C₁.lift (b k) z₁ = C₂.lift (b k) z₂ := hK_inj hmem₁ hmem₂ hval_eq
  have hΦ_eq : C₁.Φ (b k) z₁ = C₂.Φ (b k) z₂ := by
    rw [← C₁.lift_eq (b k) hkU₁ z₁ hz₁, ← C₂.lift_eq (b k) hkU₂ z₂ hz₂, hlift_eq]
  exact Set.disjoint_left.1 hdisj hΦ₁V (hΦ_eq ▸ hΦ₂V)

/-- Extension across `branchPoints`: any two distinct points in non-constant components of `N₀`
have distinct `f ∘ ν₀`-images. -/
private lemma ne_of_nonconst
    (hIso : IsothermalFibreChartsStep)
    {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n)
    (b₀ : P.B) (b : ℕ → P.B) (hb : Tendsto b atTop (𝓝 b₀))
    (f : (P.obj b₀).val.curve.C → AN.RiemannSphere)
    (hg_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ (P.obj b₀).val.curve.ν))
    (hLim : SmoothLocusLimit hEU n hn P t b₀ b (fun y => f ((P.realise b₀).symm y)))
    {x₁ x₂ : (P.obj b₀).val.curve.N} (hne : x₁ ≠ x₂)
    (hnc₁ : ¬ IsConstOn (f ∘ (P.obj b₀).val.curve.ν) (ConnectedComponents.mk x₁))
    (hnc₂ : ¬ IsConstOn (f ∘ (P.obj b₀).val.curve.ν) (ConnectedComponents.mk x₂)) :
    f ((P.obj b₀).val.curve.ν x₁) ≠ f ((P.obj b₀).val.curve.ν x₂) := by
  intro heq
  let g := f ∘ (P.obj b₀).val.curve.ν
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₁U, hx₂U, hdisj⟩ := t2_separation hne
  have hO₁ : IsOpen (g '' (U₁ ∩ compSet (ConnectedComponents.mk x₁))) :=
    isOpen_image_inter_compSet hg_hol hnc₁ hU₁
  have hO₂ : IsOpen (g '' (U₂ ∩ compSet (ConnectedComponents.mk x₂))) :=
    isOpen_image_inter_compSet hg_hol hnc₂ hU₂
  set O : Set AN.RiemannSphere :=
    g '' (U₁ ∩ compSet (ConnectedComponents.mk x₁)) ∩
    g '' (U₂ ∩ compSet (ConnectedComponents.mk x₂))
  have hO_open : IsOpen O := hO₁.inter hO₂
  have hO_ne : O.Nonempty := ⟨g x₁, ⟨x₁, ⟨hx₁U, rfl⟩, rfl⟩, ⟨x₂, ⟨hx₂U, rfl⟩, heq.symm⟩⟩
  have hO_inf : O.Infinite := sphere_open_infinite hO_open hO_ne
  have hB_fin : (g '' (P.obj b₀).val.curve.branchPoints).Finite :=
    (P.obj b₀).val.curve.branchPoints_finite.image g
  obtain ⟨w', ⟨⟨y₁, ⟨hy₁U, hy₁K⟩, hy₁g⟩, ⟨y₂, ⟨hy₂U, hy₂K⟩, hy₂g⟩⟩, hw'_notB⟩ :=
    (hO_inf.diff hB_fin).nonempty
  have hy_ne : y₁ ≠ y₂ := fun h => Set.disjoint_left.1 hdisj hy₁U (h ▸ hy₂U)
  have hy₁_sm : y₁ ∉ (P.obj b₀).val.curve.branchPoints := fun h => hw'_notB ⟨y₁, h, hy₁g⟩
  have hy₂_sm : y₂ ∉ (P.obj b₀).val.curve.branchPoints := fun h => hw'_notB ⟨y₂, h, hy₂g⟩
  have hnc₁' : ¬ IsConstOn g (ConnectedComponents.mk y₁) := by
    have : ConnectedComponents.mk y₁ = ConnectedComponents.mk x₁ := hy₁K
    rwa [this]
  have hnc₂' : ¬ IsConstOn g (ConnectedComponents.mk y₂) := by
    have : ConnectedComponents.mk y₂ = ConnectedComponents.mk x₂ := hy₂K
    rwa [this]
  exact ne_of_nonconst_smooth hIso hn P t b₀ b hb f hg_hol hLim hy₁_sm hy₂_sm hy_ne hnc₁' hnc₂'
    (hy₁g.trans hy₂g.symm)

/-- Main theorem proving `HurwitzUniqueMedianStep`. -/
theorem proved : HurwitzUniqueMedianStep := by
  intro hIso hEU n hn P t b₀ b hb f hf_cont hg_hol hf0 hf1 _hfinf hLim
  let Γ := (P.obj b₀).val.curve
  let g : Γ.N → AN.RiemannSphere := f ∘ Γ.ν
  -- Step 1: At least one connected component of `Γ.N` is non-constant for `g`.
  have hex_nc : ∃ K : ConnectedComponents Γ.N, ¬ IsConstOn g K := by
    by_contra hall
    push_neg at hall
    -- `Γ.N` is compact and covered by open components `compSet K`, so `range g` is finite.
    have hcov : (Set.univ : Set Γ.N) ⊆ ⋃ K : ConnectedComponents Γ.N, compSet K :=
      fun x _ => mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun K => compSet K)
      (fun K => isOpen_compSet K) hcov
    have hrange_fin : (Set.range f).Finite := by
      have hsub : Set.range f ⊆ ⋃ K ∈ s, g '' compSet K := by
        rintro w ⟨c, rfl⟩
        obtain ⟨x, rfl⟩ := Γ.ν_surjective c
        have hx := hs (mem_univ x)
        simp only [mem_iUnion] at hx
        obtain ⟨K, hKs, hxK⟩ := hx
        exact mem_iUnion₂.2 ⟨K, hKs, x, hxK, rfl⟩
      refine (s.finite_toSet.biUnion fun K _ => ?_).subset hsub
      obtain ⟨x₀, hx₀⟩ := nonempty_compSet K
      refine (finite_singleton (g x₀)).subset ?_
      rintro w ⟨x, hx, rfl⟩
      exact hall K x x₀ hx hx₀
    haveI : ConnectedSpace Γ.C := Γ.connected
    have hrange_conn : IsPreconnected (Set.range f) := by
      rw [← image_univ]
      exact isPreconnected_univ.image f hf_cont.continuousOn
    have hsubsing : (Set.range f).Subsingleton :=
      subsingleton_of_isPreconnected_finite hrange_conn hrange_fin
    have h01 : f ((P.obj b₀).val.mark t.1.1) = f ((P.obj b₀).val.mark t.1.2.1) :=
      hsubsing ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [hf0, hf1] at h01
    have h01' : (0 : ℂ) = 1 := OnePoint.coe_injective h01
    exact zero_ne_one h01'
  obtain ⟨K, hK_nc⟩ := hex_nc
  -- Step 2: `g` is injective on `K`, and every `K' ≠ K` is constant.
  have hK_inj : Set.InjOn g {x | ConnectedComponents.mk x = K} := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    have hnc₁ : ¬ IsConstOn g (ConnectedComponents.mk x₁) := by rwa [show ConnectedComponents.mk x₁ = K from hx₁]
    have hnc₂ : ¬ IsConstOn g (ConnectedComponents.mk x₂) := by rwa [show ConnectedComponents.mk x₂ = K from hx₂]
    exact ne_of_nonconst hIso hn P t b₀ b hb f hg_hol hLim hne hnc₁ hnc₂ heq
  have hK_other : ∀ K' : ConnectedComponents Γ.N, K' ≠ K → IsConstOn g K' := by
    intro K' hneK
    by_contra hK'_nc
    have hsurj₁ : g '' compSet K = Set.univ := image_compSet_eq_univ hg_hol hK_nc
    have hsurj₂ : g '' compSet K' = Set.univ := image_compSet_eq_univ hg_hol hK'_nc
    obtain ⟨x₁, hx₁, hg₁⟩ : (OnePoint.some (0 : ℂ)) ∈ g '' compSet K := hsurj₁ ▸ mem_univ _
    obtain ⟨x₂, hx₂, hg₂⟩ : (OnePoint.some (0 : ℂ)) ∈ g '' compSet K' := hsurj₂ ▸ mem_univ _
    have hx_ne : x₁ ≠ x₂ := fun h => hneK ((show ConnectedComponents.mk x₂ = K' from hx₂).symm.trans
      (h ▸ hx₁))
    have hnc₁ : ¬ IsConstOn g (ConnectedComponents.mk x₁) := by rwa [show ConnectedComponents.mk x₁ = K from hx₁]
    have hnc₂ : ¬ IsConstOn g (ConnectedComponents.mk x₂) := by rwa [show ConnectedComponents.mk x₂ = K' from hx₂]
    exact ne_of_nonconst hIso hn P t b₀ b hb f hg_hol hLim hx_ne hnc₁ hnc₂ (hg₁.trans hg₂.symm)
  -- Step 3: Uniqueness of `K`.
  refine ⟨K, ⟨hK_inj, hK_other⟩, ?_⟩
  intro K₁ ⟨hK₁_inj, _⟩
  by_contra hne
  have hK₁_const : IsConstOn g K₁ := hK_other K₁ hne
  obtain ⟨x₁, hx₁, x₂, hx₂, hx_ne⟩ := (infinite_compSet K₁).nontrivial
  exact hx_ne (hK₁_inj hx₁ hx₂ (hK₁_const x₁ x₂ hx₁ hx₂))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Hurwitz.Basic
