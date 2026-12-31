import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.TangentOps

/-!
# Local Perturbation Smoothness

Proves that for any basis element `e : E_param` of a nodal perturbation `lam`, its local
coordinate pullback `G : (BaseModel g m × (Fin r_tot → ℂ)) × (ℂ × BallModel hm_dim) → BallModel hm_dim`
in a `J`-chart `c : Chart J hm_dim` and smooth fibre charts `ψ₀, ψk` is `ContDiffOn ℝ ∞`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (Chart exists_chart)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPerturbation

set_option maxHeartbeats 800000

/-- In a boundaryless model space, the `mfderiv` of `chartAt E x₀` at `x ∈ (chartAt E x₀).source`
agrees with the second component of `trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀`. -/
lemma trivializationAt_tangent_snd_eq_mfderiv {E M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (x₀ : M) {x : M} (hx : x ∈ (chartAt E x₀).source)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, v⟩).2 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v := by
  rw [TangentBundle.trivializationAt_apply]
  have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x :=
    ((contMDiffOn_chart (n := ∞)).contMDiffAt ((chartAt E x₀).open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  rw [mfderiv, if_pos hmd]
  simp [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    fderivWithin_univ, Function.comp_def]
  rfl

/-- In a smooth product chart `ψ`, the vertical tangent vector `mfderiv (fun w' => ψ (r₁ • w') b) w 1`
lies in `F.F.vertical`. -/
lemma vertical_tangent_mem {g m : ℕ} (F : CurveFamilyData g m)
    {r r₁ : ℝ} {Vb : Set F.B} (hVb : IsOpen Vb) {ψ : ℂ → F.B → F.T}
    (hψ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g m)) 𝓘(ℝ, TotalModel g m) ∞
      (fun p : ℂ × F.B => ψ p.1 p.2) (ball (0 : ℂ) r ×ˢ Vb))
    (hproj : ∀ w ∈ ball (0 : ℂ) r, ∀ s ∈ Vb, F.F.proj (ψ w s) = s)
    (hr₁ : 0 < r₁) (h2r₁ : 2 * r₁ < r)
    {b : F.B} (hb : b ∈ Vb) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun w' => ψ (r₁ • w') b) w (1 : ℂ) ∈
      F.F.vertical 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) (ψ (r₁ • w) b) := by
  haveI := F.geom.base
  haveI := F.geom.total
  have hr₁w : r₁ • w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hr₁.le]
    nlinarith
  have hψ_at : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g m)) 𝓘(ℝ, TotalModel g m) ∞
      (fun p : ℂ × F.B => ψ p.1 p.2) (r₁ • w, b) :=
    hψ.contMDiffAt ((isOpen_ball.prod hVb).mem_nhds ⟨hr₁w, hb⟩)
  have hscale : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w' : ℂ => r₁ • w') w :=
    (contDiff_const_smul r₁).contDiffAt.contMDiffAt
  have hfib_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun w' => ψ (r₁ • w') b) w :=
    (hψ_at.comp w (hscale.prod_mk contMDiffAt_const)).mdifferentiableAt (by decide)
  change mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) F.F.proj (ψ (r₁ • w) b)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun w' => ψ (r₁ • w') b) w (1 : ℂ)) = 0
  have hp_md : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) F.F.proj
      (ψ (r₁ • w) b) := (F.geom.projection (ψ (r₁ • w) b)).mdifferentiableAt (by decide)
  have hcomp := mfderiv_comp w hp_md hfib_md
  have hev : (F.F.proj ∘ fun w' => ψ (r₁ • w') b) =ᶠ[𝓝 w] fun _ => b := by
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
    have h1 : r₁ • w' ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff] at hw' ⊢
      rw [norm_smul, Real.norm_of_nonneg hr₁.le]
      nlinarith
    exact hproj (r₁ • w') h1 b hb
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g m) (F.F.proj ∘ fun w' => ψ (r₁ • w') b) w =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g m) (fun _ : ℂ => b) w := hev.mfderiv_eq
  have hconst : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g m) (fun _ : ℂ => b) w = 0 :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, BaseModel g m)) b w).mfderiv
  rw [hconst] at h0
  simpa using DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℂ)

/-- For any single basis vector `e : E_param`, the pullback of `lam.value e` in chart `c` and
smooth fibre coordinates `ψ₀, ψk` is `ContDiffOn ℝ ∞` on the open Euclidean domain `U_P ×ˢ V_Q`. -/
lemma contDiffOn_basis_perturbation {g m r_tot : ℕ}
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X} {J : TameJ M}
    {E_param : Type} [AddCommGroup E_param] [Module ℝ E_param]
    (F : CurveFamilyData g m) (lam : AN.NodalPerturbation F.geom J.ac r_tot E_param)
    {hm_dim : ℕ} (c : Chart J hm_dim)
    {r₀ r₁ : ℝ} {Vb : Set F.B} (hVb : IsOpen Vb) {b₀ : F.B}
    {ψ₀ : ℂ → F.B → F.T}
    (hψ₀ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g m)) 𝓘(ℝ, TotalModel g m) ∞
      (fun p : ℂ × F.B => ψ₀ p.1 p.2) (ball (0 : ℂ) r₀ ×ˢ Vb))
    (hψ₀_mem : ∀ w ∈ ball (0 : ℂ) r₀, ∀ s ∈ Vb,
      ψ₀ w s ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) ∧ F.F.proj (ψ₀ w s) = s)
    (hr₁ : 0 < r₁) (h2r₁ : 2 * r₁ < r₀)
    {rk : Fin r_tot → ℝ} {ψk : Fin r_tot → ℂ → F.B → F.T}
    (hψk : ∀ k, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g m)) 𝓘(ℝ, TotalModel g m) ∞
      (fun p : ℂ × F.B => ψk k p.1 p.2) (ball (0 : ℂ) (rk k) ×ˢ Vb))
    (hψk_mem : ∀ k, ∀ w ∈ ball (0 : ℂ) (rk k), ∀ s ∈ Vb,
      ψk k w s ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) ∧ F.F.proj (ψk k w s) = s)
    (e : E_param) :
    let cb := chartAt (BaseModel g m) b₀
    let U_B : Set (BaseModel g m) := cb.target ∩ cb.symm ⁻¹' Vb
    let U_pts : Set (Fin r_tot → ℂ) := Set.pi Set.univ fun k => ball (0 : ℂ) (rk k)
    let U_P := U_B ×ˢ U_pts
    let V_Q := ball (0 : ℂ) 2 ×ˢ ball (0 : BallModel hm_dim) 2
    ∃ G : (BaseModel g m × (Fin r_tot → ℂ)) × (ℂ × BallModel hm_dim) → BallModel hm_dim,
      ContDiffOn ℝ ∞ G (U_P ×ˢ V_Q) ∧
      ∀ (b : F.B) (hb : b ∈ Vb ∩ cb.source) (z_pts : Fin r_tot → ℂ) (hz : z_pts ∈ U_pts)
        (w : ℂ) (hw : w ∈ ball (0 : ℂ) 2) (y : BallModel hm_dim) (hy : y ∈ ball 0 2),
        let q := ψ₀ (r₁ • w) b
        let pts := fun k => ψk k (z_pts k) b
        let hfp : F.F.InFibreProduct 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) pts q :=
          ⟨(hψ₀_mem (r₁ • w) (by
            rw [mem_ball_zero_iff] at hw ⊢; rw [norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith)
            b hb.1).1,
           fun k => ⟨(hψk_mem k (z_pts k) (hz k trivial) b hb.1).1,
             (hψk_mem k (z_pts k) (hz k trivial) b hb.1).2.trans
               (hψ₀_mem (r₁ • w) (by
                 rw [mem_ball_zero_iff] at hw ⊢; rw [norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith)
                 b hb.1).2.symm⟩⟩
        let v_tan : F.F.vertical 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) q :=
          ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun w' => ψ₀ (r₁ • w') b) w (1 : ℂ),
            vertical_tangent_mem F hVb hψ₀ (fun w' hw' s hs => (hψ₀_mem w' hw' s hs).2)
              hr₁ h2r₁ hb.1 hw⟩
        G ((cb b, z_pts), (w, y)) =
          (2 : ℝ) • c.j y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (c.ψ y)
            (lam.value e ⟨(pts, q), hfp⟩ (c.ψ y) v_tan)) := by
  intro cb U_B U_pts U_P V_Q
  haveI := F.geom.base
  haveI := F.geom.total
  haveI := J.ac.manifold
  haveI := J.ac.finite
  obtain ⟨gE, hgE_sm, hgE_eq⟩ := lam.smooth e
  let P_dom := (BaseModel g m × (Fin r_tot → ℂ)) × (ℂ × BallModel hm_dim)
  let Φ₁ : P_dom → (Fin r_tot → F.T) := fun pq k => ψk k (pq.1.2 k) (cb.symm pq.1.1)
  let base₂ : P_dom → F.T := fun pq => ψ₀ (r₁ • pq.2.1) (cb.symm pq.1.1)
  let Φ₂ : P_dom → TangentBundle 𝓘(ℝ, TotalModel g m) F.T := fun pq =>
    ⟨base₂ pq, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m)
      (fun w' => ψ₀ (r₁ • w') (cb.symm pq.1.1)) pq.2.1 (1 : ℂ)⟩
  let Φ₃ : P_dom → X := fun pq => c.ψ pq.2.2
  let Φ : P_dom → (Fin r_tot → F.T) × TangentBundle 𝓘(ℝ, TotalModel g m) F.T × X :=
    fun pq => (Φ₁ pq, Φ₂ pq, Φ₃ pq)
  let G : P_dom → BallModel hm_dim := fun pq =>
    (2 : ℝ) • c.j pq.2.2
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (gE (Φ pq)).proj (gE (Φ pq)).snd)
  have hUB_o : IsOpen U_B := cb.continuousOn_symm.isOpen_inter_preimage cb.open_target hVb
  have hUpts_o : IsOpen U_pts := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ball
  have hUP_o : IsOpen U_P := hUB_o.prod hUpts_o
  have hVQ_o : IsOpen V_Q := isOpen_ball.prod isOpen_ball
  have hdom_o : IsOpen (U_P ×ˢ V_Q) := hUP_o.prod hVQ_o
  have hr₁_mem : ∀ w ∈ ball (0 : ℂ) 2, r₁ • w ∈ ball (0 : ℂ) r₀ := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hr₁.le]
    nlinarith
  have hbase₂_sm : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, TotalModel g m) ∞ base₂ (U_P ×ˢ V_Q) := by
    have h1 : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, ℂ) ∞ (fun pq : P_dom => r₁ • pq.2.1) (U_P ×ˢ V_Q) :=
      ((contDiff_const_smul r₁).comp (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, BaseModel g m) ∞
        (fun pq : P_dom => cb.symm pq.1.1) (U_P ×ˢ V_Q) :=
      contMDiffOn_chart_symm.comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
        (fun pq hpq => hpq.1.1.1)
    exact hψ₀.comp (h1.prod_mk h2) fun pq hpq => ⟨hr₁_mem pq.2.1 hpq.2.1, hpq.1.1.2⟩
  have hΦ₁_sm : ContMDiffOn 𝓘(ℝ, P_dom) (ModelWithCorners.pi (fun _ : Fin r_tot => 𝓘(ℝ, TotalModel g m)))
      ∞ Φ₁ (U_P ×ˢ V_Q) := by
    have hcomp : ∀ k : Fin r_tot, ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, TotalModel g m) ∞
        (fun pq => Φ₁ pq k) (U_P ×ˢ V_Q) := fun k => by
      have h1 : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, ℂ) ∞ (fun pq : P_dom => pq.1.2 k) (U_P ×ˢ V_Q) :=
        ((contDiff_apply ℝ ℂ k).comp
          (contDiff_snd.comp contDiff_fst)).contMDiff.contMDiffOn
      have h2 : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, BaseModel g m) ∞
          (fun pq : P_dom => cb.symm pq.1.1) (U_P ×ˢ V_Q) :=
        contMDiffOn_chart_symm.comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
          (fun pq hpq => hpq.1.1.1)
      exact (hψk k).comp (h1.prod_mk h2) fun pq hpq => ⟨hpq.1.2 k trivial, hpq.1.1.2⟩
    intro pq hpq
    have hcat : ∀ k, ContMDiffAt 𝓘(ℝ, P_dom) 𝓘(ℝ, TotalModel g m) ∞ (fun x => Φ₁ x k) pq :=
      fun k => (hcomp k).contMDiffAt (hdom_o.mem_nhds hpq)
    refine (contMDiffAt_iff.mpr ⟨continuousAt_pi.mpr fun k => (hcat k).continuousAt, ?_⟩).contMDiffWithinAt
    rw [contDiffWithinAt_pi]
    intro k
    have hk := (contMDiffAt_iff.mp (hcat k)).2
    simpa [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, Function.comp_def] using hk
  have hΦ₂_sm : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, TotalModel g m).tangent ∞ Φ₂ (U_P ×ˢ V_Q) := by
    let ψ_par : F.B × ℂ → F.T := fun p => ψ₀ (r₁ • p.2) p.1
    have hψ_par_sm : ContMDiffOn (𝓘(ℝ, BaseModel g m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g m) ∞
        ψ_par (Vb ×ˢ ball (0 : ℂ) 2) := by
      have h1 : ContMDiffOn (𝓘(ℝ, BaseModel g m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun p : F.B × ℂ => r₁ • p.2) (Vb ×ˢ ball (0 : ℂ) 2) :=
        ((contDiff_const_smul r₁).contMDiff.comp contMDiff_snd).contMDiffOn
      have h2 : ContMDiffOn (𝓘(ℝ, BaseModel g m).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, BaseModel g m) ∞
          (fun p : F.B × ℂ => p.1) (Vb ×ˢ ball (0 : ℂ) 2) := contMDiff_fst.contMDiffOn
      exact hψ₀.comp (h1.prod_mk h2) fun p hp => ⟨hr₁_mem p.2 hp.2, hp.1⟩
    have hptm := Build.contMDiffOn_param_tangentMap
      (I₁ := 𝓘(ℝ, BaseModel g m)) (I₂ := 𝓘(ℝ, ℂ)) (IN := 𝓘(ℝ, TotalModel g m))
      (hVb.prod isOpen_ball) hψ_par_sm
    have harg_b : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, BaseModel g m) ∞
        (fun pq : P_dom => cb.symm pq.1.1) (U_P ×ˢ V_Q) :=
      contMDiffOn_chart_symm.comp (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn
        (fun pq hpq => hpq.1.1.1)
    have harg_t : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, ℂ).tangent ∞
        (fun pq : P_dom => (⟨pq.2.1, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) (U_P ×ˢ V_Q) := by
      let triv0 := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (0 : ℂ)
      have htriv_symm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
          triv0.toPartialHomeomorph.symm triv0.target :=
        Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, ℂ)) (n := ∞) triv0
      have hpair : ContMDiffOn 𝓘(ℝ, P_dom) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
          (fun pq : P_dom => (pq.2.1, (1 : ℂ))) (U_P ×ˢ V_Q) :=
        ((contDiff_fst.comp contDiff_snd).contMDiff.prod_mk contMDiff_const).contMDiffOn
      have hcomp := htriv_symm.comp hpair fun pq _ => by
        simp [triv0, triv0.target_eq, trivializationAt, tangentBundleCore]
      refine hcomp.congr fun pq _ => ?_
      have h1 : triv0 ⟨pq.2.1, (1 : ℂ)⟩ = (pq.2.1, (1 : ℂ)) := by
        rw [TangentBundle.trivializationAt_apply]
        simp [extChartAt, PartialHomeomorph.extend, fderivWithin_univ, Function.comp_def]
      have hmem : (⟨pq.2.1, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) ∈ triv0.source := by
        simp [triv0, trivializationAt, tangentBundleCore]
      simpa [h1] using (triv0.left_inv hmem).symm
    exact hptm.comp (harg_b.prod_mk harg_t) fun pq hpq => ⟨hpq.1.1.2, hpq.2.1⟩
  have hΦ₃_sm : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, V) ∞ Φ₃ (U_P ×ˢ V_Q) :=
    c.ψ_smooth.comp (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn (fun pq hpq => hpq.2.2)
  have hΦ_maps : ∀ pq ∈ U_P ×ˢ V_Q,
      F.F.InFibreProduct 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) (Φ₁ pq) (Φ₂ pq).proj ∧
      (Φ₂ pq).snd ∈ F.F.vertical 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) (Φ₂ pq).proj := by
    intro pq hpq
    exact ⟨⟨(hψ₀_mem _ (hr₁_mem pq.2.1 hpq.2.1) _ hpq.1.1.2).1, fun k =>
      ⟨(hψk_mem k _ (hpq.1.2 k trivial) _ hpq.1.1.2).1,
       (hψk_mem k _ (hpq.1.2 k trivial) _ hpq.1.1.2).2.trans
         (hψ₀_mem _ (hr₁_mem pq.2.1 hpq.2.1) _ hpq.1.1.2).2.symm⟩⟩,
      vertical_tangent_mem F hVb hψ₀ (fun w' hw' s hs => (hψ₀_mem w' hw' s hs).2)
        hr₁ h2r₁ hpq.1.1.2 hpq.2.1⟩
  have hgΦ_sm : ContMDiffOn 𝓘(ℝ, P_dom) 𝓘(ℝ, V).tangent ∞ (fun pq => gE (Φ pq)) (U_P ×ˢ V_Q) :=
    hgE_sm.comp (hΦ₁_sm.prod_mk (hΦ₂_sm.prod_mk hΦ₃_sm)) hΦ_maps
  have hgΦ_proj : ∀ pq ∈ U_P ×ˢ V_Q, (gE (Φ pq)).proj = c.ψ pq.2.2 := by
    intro pq hpq
    have hge := hgE_eq (Φ₁ pq) (Φ₂ pq).proj (hΦ_maps pq hpq).1 (Φ₃ pq)
      ⟨(Φ₂ pq).snd, (hΦ_maps pq hpq).2⟩
    simpa [Φ, Φ₃] using congrArg Bundle.TotalSpace.proj hge
  let F_snd : P_dom → BallModel hm_dim :=
    fun pq => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (gE (Φ pq)).proj (gE (Φ pq)).snd
  have hsnd_sm : ContDiffOn ℝ ∞ F_snd (U_P ×ˢ V_Q) := by
    intro pq₀ hpq₀
    let x₀ : X := (gE (Φ pq₀)).proj
    have hx₀W : x₀ ∈ c.W := by rw [show x₀ = c.ψ pq₀.2.2 from hgΦ_proj pq₀ hpq₀]; exact c.ψ_mem _ hpq₀.2.2
    let cV := chartAt V x₀
    have hg_at : ContMDiffAt 𝓘(ℝ, P_dom) 𝓘(ℝ, V).tangent ∞ (fun pq => gE (Φ pq)) pq₀ :=
      hgΦ_sm.contMDiffAt (hdom_o.mem_nhds hpq₀)
    have hg_proj : ContMDiffAt 𝓘(ℝ, P_dom) 𝓘(ℝ, V) ∞ (fun pq => (gE (Φ pq)).proj) pq₀ :=
      (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, V))).contMDiffAt.comp pq₀ hg_at
    let triv := trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀
    have htriv_sm : ContMDiffAt 𝓘(ℝ, V).tangent (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞ triv (gE (Φ pq₀)) :=
      (Trivialization.contMDiffOn (IB := 𝓘(ℝ, V)) (n := ∞) triv).contMDiffAt
        (triv.open_source.mem_nhds (mem_baseSet_trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀))
    have hg_vec : ContMDiffAt 𝓘(ℝ, P_dom) 𝓘(ℝ, V) ∞ (fun pq => (triv (gE (Φ pq))).2) pq₀ :=
      contMDiffAt_snd.comp pq₀ (htriv_sm.comp pq₀ hg_at)
    have hcV_comp : ContDiffAt ℝ ∞ (c.χ ∘ cV.symm) (cV x₀) := by
      have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ cV.symm (cV x₀) :=
        contMDiffOn_chart_symm.contMDiffAt (cV.open_target.mem_nhds (cV.map_source (mem_chart_source V x₀)))
      have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) ∞ c.χ (cV.symm (cV x₀)) := by
        rw [cV.left_inv (mem_chart_source V x₀)]
        exact c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hx₀W)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hcoord_cd : ContDiffAt ℝ ∞ (fun pq : P_dom => cV (gE (Φ pq)).proj) pq₀ :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt (cV.open_source.mem_nhds (mem_chart_source V x₀))).comp pq₀ hg_proj)
    have hvec_cd : ContDiffAt ℝ ∞ (fun pq : P_dom => (triv (gE (Φ pq))).2) pq₀ :=
      contMDiffAt_iff_contDiffAt.mp hg_vec
    have hprod_cd : ContDiffAt ℝ ∞
        (fun pq : P_dom => fderiv ℝ (c.χ ∘ cV.symm) (cV (gE (Φ pq)).proj) (triv (gE (Φ pq))).2) pq₀ :=
      ((hcV_comp.fderiv_right (m := ∞) (by simp)).comp pq₀ hcoord_cd).clm_apply hvec_cd
    refine (hprod_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hsrc_ev : ∀ᶠ pq in 𝓝 pq₀, (gE (Φ pq)).proj ∈ cV.source :=
      hg_proj.continuousAt.eventually (cV.open_source.mem_nhds (mem_chart_source V x₀))
    filter_upwards [hdom_o.mem_nhds hpq₀, hsrc_ev] with pq hpq hsrc
    have hxW : (gE (Φ pq)).proj ∈ c.W := by
      rw [hgΦ_proj pq hpq]; exact c.ψ_mem _ hpq.2.2
    show F_snd pq = fderiv ℝ (c.χ ∘ cV.symm) (cV (gE (Φ pq)).proj) (triv (gE (Φ pq))).2
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (gE (Φ pq)).proj (gE (Φ pq)).snd = _
    rw [trivializationAt_tangent_snd_eq_mfderiv x₀ hsrc]
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ cV.symm (cV (gE (Φ pq)).proj) :=
      contMDiffOn_chart_symm.contMDiffAt (cV.open_target.mem_nhds (cV.map_source hsrc))
    have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) ∞ c.χ (cV.symm (cV (gE (Φ pq)).proj)) := by
      rw [cV.left_inv hsrc]
      exact c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hxW)
    have hmd_comp : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) (c.χ ∘ cV.symm)
        (cV (gE (Φ pq)).proj) := (h2.comp _ h1).mdifferentiableAt (by decide)
    have hmd_cV : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) cV (gE (Φ pq)).proj :=
      ((contMDiffOn_chart (n := ∞)).contMDiffAt (cV.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp (gE (Φ pq)).proj hmd_comp hmd_cV
    have hev_eq : ((c.χ ∘ cV.symm) ∘ cV) =ᶠ[𝓝 (gE (Φ pq)).proj] c.χ := by
      filter_upwards [cV.open_source.mem_nhds hsrc] with y hy
      exact congrArg c.χ (cV.left_inv hy)
    rw [hev_eq.mfderiv_eq, mfderiv_eq_fderiv] at hchain
    exact DFunLike.congr_fun hchain (gE (Φ pq)).snd
  have hG_sm : ContDiffOn ℝ ∞ G (U_P ×ˢ V_Q) := by
    have h2 : ContDiffOn ℝ ∞ (fun pq : P_dom => c.j pq.2.2) (U_P ×ˢ V_Q) :=
      c.j_smooth.comp (contDiff_snd.comp contDiff_snd).contDiffOn (fun pq hpq => hpq.2.2)
    exact (h2.clm_apply hsnd_sm).const_smul (2 : ℝ)
  refine ⟨G, hG_sm, fun b hb z_pts hz w hw y hy => ?_⟩
  intro q pts hfp v_tan
  have hcb_symm : cb.symm (cb b) = b := cb.left_inv hb.2
  have hΦ₁_eq : Φ₁ ((cb b, z_pts), (w, y)) = pts := by
    funext k; show ψk k (z_pts k) (cb.symm (cb b)) = ψk k (z_pts k) b; rw [hcb_symm]
  have hΦ₂_eq : Φ₂ ((cb b, z_pts), (w, y)) = ⟨q, v_tan.val⟩ := by
    have hkey : ∀ b₁ b₂ : F.B, b₁ = b₂ →
        (⟨ψ₀ (r₁ • w) b₁,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun w' => ψ₀ (r₁ • w') b₁) w (1 : ℂ)⟩ :
          TangentBundle 𝓘(ℝ, TotalModel g m) F.T) =
        ⟨ψ₀ (r₁ • w) b₂,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun w' => ψ₀ (r₁ • w') b₂) w (1 : ℂ)⟩ := by
      intro b₁ b₂ h; subst h; rfl
    exact hkey _ _ hcb_symm
  have hge := hgE_eq pts q hfp (c.ψ y) v_tan
  dsimp only [G, Φ, Φ₃]
  rw [hΦ₁_eq, hΦ₂_eq, hge]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPerturbation
