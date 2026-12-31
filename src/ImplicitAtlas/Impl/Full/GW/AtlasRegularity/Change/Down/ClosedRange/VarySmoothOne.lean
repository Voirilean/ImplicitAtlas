import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedPertAux
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.CurveRemarking

/-!
Joint `C^1` regularity of `vary c` and derivative bound for moving disc coordinates:
1. `exists_vary_contMDiffOn_one`: joint `C^1` regularity of `(z, t) ↦ vary c t (ν z)`.
2. `moving_disc_coords_deriv_bound`: `W^{k-1,p}` bound on `fderiv ℝ w 0 u` for moving disc coordinates.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology BigOperators
open scoped ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

section VarySmoothOne

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Joint `C^1` regularity of `(z, t) ↦ vary c t (ν z)` near `t = 0`. -/
theorem exists_vary_contMDiffOn_one (M : Model a k p) (c : Coordinates M) :
    letI := J.ac.manifold
    ∃ R₁ : Set M.U, IsOpen R₁ ∧ (0 : M.U) ∈ R₁ ∧ R₁ ⊆ c.radius ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁) := by
  classical
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  obtain ⟨O, hO, h0, hexp⟩ := exists_exp_open_one M c
  have hloc : ∀ z : a.domain.curve.N, ∃ i : Fin M.H.count, ∃ r : ℝ, 0 < r ∧
      z ∈ (M.H.coord i).source ∧ closedBall (M.H.coord i z) r ⊆ M.H.core i := fun z => by
    obtain ⟨i, hz, hc⟩ := M.H.covers z
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen i) _ hc
    exact ⟨i, ρ / 2, half_pos hρ, hz, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose idx r hr hsrc hball using hloc
  have hsmall : ∀ z : a.domain.curve.N, ∃ δ : ℝ, 0 < δ ∧ ∀ t : M.U, ‖t‖ < δ →
      ∀ y ∈ ball (M.H.coord (idx z) z) (r z),
        Coords.liftPoint M (idx z) (y, fun j => M.H.source (M.ξ t) (idx z) j y) ∈ O := by
    intro z
    have hK : IsCompact (closedBall (M.H.coord (idx z) z) (r z)) := isCompact_closedBall _ _
    have hclB : closure (ball (M.H.coord (idx z) z) (r z)) ⊆
        closedBall (M.H.coord (idx z) z) (r z) := closure_ball_subset_closedBall
    have hrc : EL.IsChartRelCompact (ball (M.H.coord (idx z) z) (r z)) (M.H.core (idx z)) :=
      ⟨hK.of_isClosed_subset isClosed_closure hclB, hclB.trans (hball z)⟩
    obtain ⟨C, hC, hC'⟩ :=
      EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
        (M.H.core (idx z)) (M.H.isOpen (idx z)) k 0 (ENNReal.ofReal p) (Coords.sobolevExponent M)
        (Coords.pointwise_zero M) (ball (M.H.coord (idx z) z) (r z)) isOpen_ball hrc
    obtain ⟨ε, hε, htube⟩ := Coords.exists_tube M (idx z) hO h0 hK (hball z)
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht y hy => ?_⟩
    refine htube y (ball_subset_closedBall hy) _ ((pi_norm_lt_iff hε).2 fun j => ?_)
    have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ (idx z) j
    have hc0 : ContDiffOn ℝ (0 : ℕ) (M.H.source (M.ξ t) (idx z) j) (M.H.core (idx z)) := by
      exact_mod_cast contDiffOn_zero.2 hs.2
    have hb := (hC' _ hs.1 hc0 y (subset_closure hy)).1
    calc ‖M.H.source (M.ξ t) (idx z) j y‖
        ≤ C * EL.chartSobolevNorm (M.H.core (idx z)) k (ENNReal.ofReal p)
            (M.H.source (M.ξ t) (idx z) j) := hb
      _ ≤ C * ‖t‖ := mul_le_mul_of_nonneg_left (Coords.norm_component_le M t (idx z) j) hC.le
      _ ≤ (C + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  choose δ hδ hin using hsmall
  have hopen : ∀ z : a.domain.curve.N, IsOpen ((M.H.coord (idx z)).source ∩
      M.H.coord (idx z) ⁻¹' ball (M.H.coord (idx z) z) (r z)) :=
    fun z => (M.H.coord (idx z)).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun z _ => mem_iUnion.2 ⟨z, hsrc z, mem_ball_self (hr z)⟩)
  set R : Set M.U := c.radius ∩ ⋂ z ∈ s, ball (0 : M.U) (δ z)
  have hR_open : IsOpen R := c.isOpen.inter (isOpen_biInter_finset fun _ _ => isOpen_ball)
  have h0R : (0 : M.U) ∈ R := ⟨c.zero_mem, mem_iInter₂.2 fun z _ => mem_ball_self (hδ z)⟩
  refine ⟨R, hR_open, h0R, inter_subset_left, fun q hq => ?_⟩
  obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hs (mem_univ q.1))
  set i := idx z
  set Wset : Set (a.domain.curve.N × M.U) :=
    ((M.H.coord i).source ∩ M.H.coord i ⁻¹' ball (M.H.coord i z) (r z)) ×ˢ R
  have hW_open : IsOpen Wset := (hopen z).prod hR_open
  have hqW : q ∈ Wset := ⟨hz', hq.2⟩
  set Φ : a.domain.curve.N × M.U → EL.PlaneCoord × (Fin M.H.dim → ℝ) :=
    fun p => (M.H.coord i p.1, fun j => M.H.source (M.ξ p.2) i j (M.H.coord i p.1))
  have hcoord : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, EL.PlaneCoord) (1 : ℕ)
      (fun p : a.domain.curve.N × M.U => M.H.coord i p.1) Wset :=
    ((M.H.smooth i).of_le (mod_cast le_top)).comp contMDiffOn_fst fun p hp => hp.1.1
  have hcomp_pi : ContDiffOn ℝ (1 : ℕ)
      (fun u : M.U × EL.PlaneCoord => fun j : Fin M.H.dim => M.H.source (M.ξ u.1) i j u.2)
      (Set.univ ×ˢ M.H.core i) :=
    contDiffOn_pi.2 fun j => contDiffOn_source_joint M.order M i j
  have hpair_u : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, M.U × EL.PlaneCoord) (1 : ℕ)
      (fun p : a.domain.curve.N × M.U => (p.2, M.H.coord i p.1)) Wset :=
    contMDiffOn_snd.prod_mk_space hcoord
  have hsnd : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, Fin M.H.dim → ℝ) (1 : ℕ)
      (fun p : a.domain.curve.N × M.U => fun j => M.H.source (M.ξ p.2) i j (M.H.coord i p.1)) Wset :=
    hcomp_pi.contMDiffOn.comp hpair_u fun p hp =>
      ⟨mem_univ _, hball z (ball_subset_closedBall hp.1.2)⟩
  have hΦ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U))
      𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) (1 : ℕ) Φ Wset :=
    hcoord.prod_mk_space hsnd
  have hlift : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V).tangent (1 : ℕ)
      (fun p => Coords.liftPoint M i (Φ p)) Wset :=
    ((Coords.contMDiffOn_liftPoint M i).of_le (mod_cast le_top)).comp hΦ fun p hp =>
      ⟨hball z (ball_subset_closedBall hp.1.2), mem_univ _⟩
  have hcomp : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V) (1 : ℕ)
      (fun p => c.exp (Coords.liftPoint M i (Φ p)).1 (Coords.liftPoint M i (Φ p)).2) Wset := by
    refine hexp.comp hlift fun p hp => ?_
    have htp : ‖p.2‖ < δ z := mem_ball_zero_iff.1 (mem_iInter₂.1 hp.2.2 z hz)
    exact hin z p.2 htp (M.H.coord i p.1) hp.1.2
  have heq : EqOn (fun p : a.domain.curve.N × M.U => vary c p.2 (a.domain.curve.ν p.1))
      (fun p => c.exp (Coords.liftPoint M i (Φ p)).1 (Coords.liftPoint M i (Φ p)).2) Wset := by
    intro p hp
    have hlp : Coords.liftPoint M i (Φ p) =
        ⟨a.u (a.domain.curve.ν p.1), M.ξ p.2 (a.domain.curve.ν p.1)⟩ :=
      Coords.liftPoint_eq M i (fun w => M.ξ p.2 (a.domain.curve.ν w))
        hp.1.1 (hball z (ball_subset_closedBall hp.1.2))
    show c.exp (a.u (a.domain.curve.ν p.1)) (M.ξ p.2 (a.domain.curve.ν p.1)) = _
    change _ = (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) (Coords.liftPoint M i (Φ p))
    rw [hlp]
  exact ((hcomp.congr heq).contMDiffAt (hW_open.mem_nhds hqW)).contMDiffWithinAt

/-- `W^{k-1,p}` bound on the derivative at `t = 0` of the moving disc coordinates `w`. -/
lemma moving_disc_coords_deriv_bound
    (M : Model a k p) (c : Coordinates M) (d : ThickeningDatum g n atlas J)
    (hinc : d.incident a.domain a.u)
    {z₀ : Fin d.r → a.domain.curve.N} (hz₀_mem : ∀ j, a.u (a.domain.curve.ν (z₀ j)) ∈ d.D.carrier)
    {R₁ : Set M.U} (hR₁_open : IsOpen R₁) (h0R₁ : (0 : M.U) ∈ R₁)
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : a.domain.curve.N × M.U => vary c q.2 (a.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁))
    {R₂ : Set M.U} (hR₂_open : IsOpen R₂) (h0R₂ : (0 : M.U) ∈ R₂) (hR₂_sub : R₂ ⊆ R₁)
    {x : M.U → Fin d.r → a.domain.curve.N} (hx0 : ∀ j, x 0 j = z₀ j)
    (hx_sm : ∀ j, ContMDiffOn 𝓘(ℝ, M.U) 𝓘(ℝ, ℂ) (1 : ℕ) (fun t => x t j) R₂)
    (hx_car : ∀ t ∈ R₂, ∀ j, vary c t (a.domain.curve.ν (x t j)) ∈ d.D.carrier)
    (P : CurvePatch g (n + d.r)) (hP : WT.HolomorphicPatch P) (b₀ : P.B)
    (ψ₀_hom : a.domain.curve.C → (P.obj b₀).val.curve.C)
    (hP_real_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
      (fun z : a.domain.curve.N => (P.realise b₀ (ψ₀_hom (a.domain.curve.ν z))).val))
    (φ_disc : Fin d.r → PartialHomeomorph P.T (BaseModel g (n + d.r) × ℂ))
    (hφ_disc : ∀ j, disc (P.toData hP) b₀ (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (z₀ j)))).val (φ_disc j))
    {R₃ : Set M.U} (hR₃_open : IsOpen R₃) (h0R₃ : (0 : M.U) ∈ R₃)
    (hw_sm : ContDiffOn ℝ (1 : ℕ)
      (fun (t : M.U) (j : Fin d.r) =>
        (φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (x t j)))).val).2) R₃) :
    ∃ C_w : ℝ, 0 ≤ C_w ∧ ∀ u : M.U,
      ‖fderiv ℝ (fun (t : M.U) (j : Fin d.r) =>
        (φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (x t j)))).val).2) 0 u‖ ≤
        C_w * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  let w : M.U → Coord d.r :=
    fun t j => (φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (x t j)))).val).2
  have hw_deriv_each : ∀ j : Fin d.r, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ u : M.U,
      ‖fderiv ℝ (fun t : M.U => w t j) 0 u‖ ≤ Cj * M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
    intro j
    obtain ⟨Cx, hCx, hbx⟩ := deriv_moving_intersection_bound M c d hinc (hz₀_mem j)
      hR₁_open h0R₁ hvary hR₂_open h0R₂ hR₂_sub (x := fun t => x t j) (hx0 j) (hx_sm j)
      (fun t ht => hx_car t ht j)
    let ψ_j := chartAt ℂ (z₀ j)
    let g_j : ℂ → ℂ := fun ζ =>
      (φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (ψ_j.symm ζ)))).val).2
    have hg_at : ContDiffAt ℝ (1 : ℕ) g_j (ψ_j (z₀ j)) := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ_j.symm (ψ_j (z₀ j)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
          (ψ_j.open_target.mem_nhds (mem_chart_target ℂ (z₀ j)))
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + d.r)) ∞
          (fun ζ : ℂ => (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (ψ_j.symm ζ)))).val) (ψ_j (z₀ j)) :=
        (hP_real_sm _).comp _ h1
      have hφ_at : ContMDiffAt 𝓘(ℝ, TotalModel g (n + d.r)) 𝓘(ℝ, BaseModel g (n + d.r) × ℂ) ∞
          (φ_disc j) (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (ψ_j.symm (ψ_j (z₀ j)))))).val := by
        rw [ψ_j.left_inv (mem_chart_source ℂ (z₀ j))]
        exact (contMDiffOn_real_of_complex (hφ_disc j).2.2.1).contMDiffAt
          ((φ_disc j).open_source.mem_nhds (hφ_disc j).1)
      have hφ2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g (n + d.r) × ℂ) ∞
          (fun ζ : ℂ => φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (ψ_j.symm ζ)))).val)
          (ψ_j (z₀ j)) :=
        ContMDiffAt.comp (g := fun q : P.T => φ_disc j q)
          (f := fun ζ : ℂ => (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (ψ_j.symm ζ)))).val)
          (ψ_j (z₀ j)) hφ_at h2
      have h3 := (contDiff_snd.contMDiff.contMDiffAt).comp _ hφ2
      exact (contMDiffAt_iff_contDiffAt.1 h3).of_le (mod_cast le_top)
    have hψx_diff : DifferentiableAt ℝ (fun t : M.U => ψ_j (x t j)) 0 := by
      have hx_at := (hx_sm j).contMDiffAt (hR₂_open.mem_nhds h0R₂)
      have hψ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (1 : ℕ) ψ_j (x 0 j) := by
        rw [hx0 j]
        exact ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).of_le (mod_cast le_top)).contMDiffAt
          (ψ_j.open_source.mem_nhds (mem_chart_source ℂ (z₀ j)))
      exact (contMDiffAt_iff_contDiffAt.1 (hψ_at.comp 0 hx_at)).differentiableAt le_rfl
    have hev : (fun t : M.U => w t j) =ᶠ[𝓝 (0 : M.U)] (fun t : M.U => g_j (ψ_j (x t j))) := by
      have hx_c : ContinuousAt (fun t : M.U => x t j) 0 :=
        ((hx_sm j).contMDiffAt (hR₂_open.mem_nhds h0R₂)).continuousAt
      filter_upwards [hx_c.preimage_mem_nhds
        (by rw [hx0 j]; exact ψ_j.open_source.mem_nhds (mem_chart_source ℂ (z₀ j)))] with t ht
      change (φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (x t j)))).val).2 =
        (φ_disc j (P.realise b₀ (ψ₀_hom (a.domain.curve.ν (ψ_j.symm (ψ_j (x t j)))))).val).2
      rw [ψ_j.left_inv ht]
    refine ⟨‖fderiv ℝ g_j (ψ_j (z₀ j))‖ * Cx, mul_nonneg (norm_nonneg _) hCx, fun u => ?_⟩
    have hg_at' : HasFDerivAt g_j (fderiv ℝ g_j (ψ_j (z₀ j))) (ψ_j (x 0 j)) := by
      rw [hx0 j]; exact (hg_at.differentiableAt le_rfl).hasFDerivAt
    have hcomp := (hg_at'.comp (0 : M.U) hψx_diff.hasFDerivAt).fderiv
    rw [hev.fderiv_eq]
    change ‖(fderiv ℝ (g_j ∘ fun t : M.U => ψ_j (x t j)) 0) u‖ ≤ _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact ((fderiv ℝ g_j (ψ_j (z₀ j))).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hbx u) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  choose Cj hCj hbj using hw_deriv_each
  let C_w : ℝ := ∑ j : Fin d.r, Cj j
  refine ⟨C_w, Finset.sum_nonneg fun j _ => hCj j, fun u => ?_⟩
  have hnn_norm : 0 ≤ M.H.norm (k - 1) p (M.H.source (M.ξ u)) := by
    unfold Cover.norm
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hCj j) hnn_norm)]
  intro j
  have hw_diff : DifferentiableAt ℝ w 0 :=
    (hw_sm.contDiffAt (hR₃_open.mem_nhds h0R₃)).differentiableAt le_rfl
  have hproj : (fderiv ℝ w 0 u) j = fderiv ℝ (fun t : M.U => w t j) 0 u := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d.r => ℂ) j).hasFDerivAt.comp
      (0 : M.U) hw_diff.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun this u).symm
  rw [hproj]
  exact (hbj j u).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hCj i) (Finset.mem_univ j)) hnn_norm)

end VarySmoothOne

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
