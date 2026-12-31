import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPerturbation
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPDE
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic

/-! Elliptic `C¹` convergence estimate from basis-expanded perturbed CR equations. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (Chart)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPerturbation
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1Est

set_option maxHeartbeats 2400000

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Given uniform `C⁰` convergence and the pointwise perturbed CR equation in chart `c`,
finite-basis expansion and `Elliptic.Basic.proved` yield uniform `C¹` convergence on `ball 0 (1/2)`. -/
theorem local_c1_estimate (S : Slice a) (hol : atlas.Holomorphic)
    (h : S.center.IsModuliPoint S.input) {hm_dim : ℕ} (c : Chart J hm_dim)
    {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (h2r₁ : 2 * r₁ < r₀)
    {Vb : Set S.P.B} (hVb : IsOpen Vb) (hsVb : S.s ∈ Vb)
    {ψ₀ : ℂ → S.P.B → S.P.T}
    (hψ₀_Vb : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)))
      𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∞
      (fun p : ℂ × S.P.B => ψ₀ p.1 p.2) (ball (0 : ℂ) r₀ ×ˢ Vb))
    (hψ₀_mem : ∀ w ∈ ball (0 : ℂ) r₀, ∀ s ∈ Vb,
      ψ₀ w s ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧ S.P.F.proj (ψ₀ w s) = s)
    {rk : Fin (∑ i, (α i).r) → ℝ} {Wk : Fin (∑ i, (α i).r) → Set S.P.T}
    {φk : Fin (∑ i, (α i).r) → S.P.T → ℂ} {ψk : Fin (∑ i, (α i).r) → ℂ → S.P.B → S.P.T}
    (hrk : ∀ k, 0 < rk k) (hWk : ∀ k, IsOpen (Wk k)) (hxkWk : ∀ k, (S.center.pts k).1 ∈ Wk k)
    (hφk_cont : ∀ k, ContinuousOn (φk k) (Wk k)) (hφk_0 : ∀ k, φk k (S.center.pts k).1 = 0)
    (hWk_inv : ∀ k, ∀ y ∈ Wk k, ψk k (φk k y) (S.input.family.proj y) = y)
    (hψk_Vb : ∀ k, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)))
      𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∞
      (fun p : ℂ × S.P.B => ψk k p.1 p.2) (ball (0 : ℂ) (rk k) ×ˢ Vb))
    (hψk_mem : ∀ k, ∀ w ∈ ball (0 : ℂ) (rk k), ∀ s ∈ Vb,
      ψk k w s ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧ S.P.F.proj (ψk k w s) = s)
    {u : S.Solutions → ℂ → BallModel hm_dim}
    (hrad_c : ∀ w ∈ closedBall (0 : ℂ) 1, r₁ • w ∈ ball (0 : ℂ) r₀)
    (hu0_in : ∀ w ∈ closedBall (0 : ℂ) 1,
      ∃ hmem : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s, S.center.map ⟨_, hmem⟩ ∈ c.W ∧
        u ⟨S.center, h⟩ w = c.χ (S.center.map ⟨_, hmem⟩) ∧ ‖u ⟨S.center, h⟩ w‖ < 1 / 2)
    (hunif_c0 : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      t.val.base ∈ Vb ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
        ∃ hmem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base,
          t.val.map ⟨_, hmem⟩ ∈ c.W ∧ u t w = c.χ (t.val.map ⟨_, hmem⟩) ∧
          ‖u t w - u ⟨S.center, h⟩ w‖ < δ)
    (hvert : ∀ (bpt : S.P.B) (hb : bpt ∈ Vb) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 2),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (fun w' => ψ₀ (r₁ • w') bpt) w (1 : ℂ) ∈
        S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (ψ₀ (r₁ • w) bpt))
    (hpde_ev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      t.val.base ∈ Vb ∧ ContDiffOn ℝ ∞ (u t) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1,
        ∃ hmem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base,
          t.val.map ⟨_, hmem⟩ ∈ c.W ∧ u t w = c.χ (t.val.map ⟨_, hmem⟩)) ∧
      (∀ (htVb : t.val.base ∈ Vb) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
        have hw₀ := hrad_c w (ball_subset_closedBall hw)
        fderiv ℝ (u t) w Complex.I - c.j (u t w) (fderiv ℝ (u t) w 1) =
          (2 : ℝ) • c.j (u t w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (c.ψ (u t w))
            (S.input.perturbation.value t.val.param
              ⟨(fun k => (t.val.pts k).1, ψ₀ (r₁ • w) t.val.base),
               ⟨(hψ₀_mem _ hw₀ _ htVb).1, fun k =>
                 ⟨t.property.1 k, (t.val.pts k).2.trans (hψ₀_mem _ hw₀ _ htVb).2.symm⟩⟩⟩
              (c.ψ (u t w)) ⟨_, hvert t.val.base htVb w (ball_subset_ball (by norm_num) hw)⟩)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ w ∈ ball (0 : ℂ) (1 / 2),
        ‖fderiv ℝ (u t) w - fderiv ℝ (u ⟨S.center, h⟩) w‖ < ε := by
  classical
  haveI := J.ac.manifold; haveI := J.ac.finite
  haveI := S.P.geom.base; haveI := S.P.geom.total
  haveI := S.input.perturbation.finite
  let Fdat : CurveFamilyData g (n + S.stab.ℓ) := S.P.toData (Persist.holomorphicPatch S hol)
  have hu0_sm : ContDiffOn ℝ ∞ (u ⟨S.center, h⟩) (ball (0 : ℂ) 1) := (hpde_ev.self_of_nhds).2.1
  let b := Module.finBasis ℝ S.E
  choose G hG_sm hG_eq using fun m =>
    contDiffOn_basis_perturbation Fdat S.input.perturbation c hVb hψ₀_Vb hψ₀_mem
      hr₁ h2r₁ hψk_Vb hψk_mem (b m)
  let cb := chartAt (BaseModel g (n + S.stab.ℓ)) S.s
  let U_B : Set (BaseModel g (n + S.stab.ℓ)) := cb.target ∩ cb.symm ⁻¹' Vb
  let U_pts : Set (Fin (∑ i', (α i').r) → ℂ) := Set.pi Set.univ fun k => ball (0 : ℂ) (rk k)
  let U_P := U_B ×ˢ U_pts
  let V_Q := ball (0 : ℂ) 2 ×ˢ ball (0 : BallModel hm_dim) 2
  have hU_P : IsOpen U_P :=
    (cb.continuousOn_symm.isOpen_inter_preimage cb.open_target hVb).prod
      (isOpen_set_pi finite_univ fun k _ => isOpen_ball)
  have hV_Q : IsOpen V_Q := isOpen_ball.prod isOpen_ball
  let p_sol : S.Solutions → BaseModel g (n + S.stab.ℓ) × (Fin (∑ i', (α i').r) → ℂ) :=
    fun t => (cb t.val.base, fun k => φk k (t.val.pts k).1)
  have hp_sol_0 : p_sol ⟨S.center, h⟩ ∈ U_P :=
    ⟨⟨cb.map_source (mem_chart_source _ _), by
        show cb.symm (cb S.s) ∈ Vb; rw [cb.left_inv (mem_chart_source _ _)]; exact hsVb⟩,
     fun k _ => by show φk k (S.center.pts k).1 ∈ ball 0 (rk k); rw [hφk_0 k]; exact mem_ball_self (hrk k)⟩
  have hbase_c : ContinuousAt (fun t : S.Solutions => t.val.base) ⟨S.center, h⟩ :=
    ((AN.GWTuple.continuous_base S.input).comp continuous_subtype_val).continuousAt
  have hp_sol_cont : ContinuousAt p_sol ⟨S.center, h⟩ := by
    have hcb_c : ContinuousAt (fun t : S.Solutions => cb t.val.base) ⟨S.center, h⟩ :=
      ContinuousAt.comp (f := fun t : S.Solutions => t.val.base) (g := cb)
        (cb.continuousOn.continuousAt (cb.open_source.mem_nhds (mem_chart_source _ _))) hbase_c
    have hpts_c : ContinuousAt (fun t : S.Solutions => fun k => φk k (t.val.pts k).1) ⟨S.center, h⟩ :=
      continuousAt_pi.2 fun k =>
        ContinuousAt.comp (f := fun t : S.Solutions => (t.val.pts k).1) (g := φk k)
          ((hφk_cont k).continuousAt ((hWk k).mem_nhds (hxkWk k)))
          ((continuous_apply k).comp ((AN.GWTuple.continuous_pts S.input).comp continuous_subtype_val)).continuousAt
    exact hcb_c.prod hpts_c
  let coef : S.Solutions → _ → ℝ := fun t m => b.coord m t.val.param
  have hcoef_cont : ∀ m, ContinuousAt (fun t : S.Solutions => coef t m) ⟨S.center, h⟩ := fun m =>
    ((b.coord m).continuous_of_finiteDimensional.continuousAt).comp
      (f := fun t : S.Solutions => t.val.param)
      ((AN.GWTuple.continuous_param S.input).comp continuous_subtype_val).continuousAt
  let F_sol : S.Solutions → ℂ × BallModel hm_dim → BallModel hm_dim :=
    fun t q => ∑ m, coef t m • G m (p_sol t, q)
  have hF_sm : ∀ t, p_sol t ∈ U_P →
      ContDiffOn ℝ ∞ (F_sol t) (ball (0 : ℂ) 1 ×ˢ ball (0 : BallModel hm_dim) 2) := fun t htP =>
    ContDiffOn.sum fun m _ => ContDiffOn.const_smul (coef t m)
      ((hG_sm m).comp (contDiffOn_const.prod contDiffOn_id)
        (fun q hq => ⟨htP, ⟨ball_subset_ball (by norm_num) hq.1, hq.2⟩⟩))
  have hF_eq_pde : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), p_sol t ∈ U_P ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        fderiv ℝ (u t) w Complex.I - c.j (u t w) (fderiv ℝ (u t) w 1) = F_sol t (w, u t w) := by
    have hcb_ev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), t.val.base ∈ cb.source :=
      hbase_c.eventually (cb.open_source.mem_nhds (mem_chart_source _ _))
    have hWk_ev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), ∀ k, (t.val.pts k).1 ∈ Wk k :=
      eventually_all.2 fun k => by
        have hkc : ContinuousAt (fun t : S.Solutions => (t.val.pts k).1) ⟨S.center, h⟩ :=
          ((continuous_apply k).comp
            ((AN.GWTuple.continuous_pts S.input).comp continuous_subtype_val)).continuousAt
        exact hkc.eventually ((hWk k).mem_nhds (hxkWk k))
    filter_upwards [hpde_ev, hp_sol_cont.eventually (hU_P.mem_nhds hp_sol_0), hcb_ev, hWk_ev]
      with t ⟨htVb, _, htw, hpde⟩ htP htcb htWk
    refine ⟨htP, fun w hw => ?_⟩
    rw [hpde htVb w hw]
    have hy2 : u t w ∈ ball (0 : BallModel hm_dim) 2 := by
      obtain ⟨_, hW, hu⟩ := htw w (ball_subset_closedBall hw); rw [hu]; exact c.χ_mem _ hW
    have hpts_eq : (fun k => ψk k (φk k (t.val.pts k).1) t.val.base) = fun k => (t.val.pts k).1 := by
      funext k; have h1 := hWk_inv k _ (htWk k); rwa [(t.val.pts k).2] at h1
    have hdecomp : t.val.param = ∑ m, coef t m • b m := (b.sum_repr t.val.param).symm
    have hval_sum : ∀ x v_tan,
        S.input.perturbation.value t.val.param x (c.ψ (u t w)) v_tan =
          ∑ m, coef t m • S.input.perturbation.value (b m) x (c.ψ (u t w)) v_tan := by
      intro x v_tan; conv_lhs => rw [hdecomp]
      rw [map_sum]
      simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
    dsimp only [F_sol, p_sol]
    have hterm_eq : ∀ m, G m ((cb t.val.base, fun k => φk k (t.val.pts k).1), (w, u t w)) =
        (2 : ℝ) • c.j (u t w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (c.ψ (u t w))
          (S.input.perturbation.value (b m)
            ⟨(fun k => (t.val.pts k).1, ψ₀ (r₁ • w) t.val.base),
             ⟨(hψ₀_mem _ (hrad_c w (ball_subset_closedBall hw)) _ htVb).1, fun k =>
               ⟨t.property.1 k, (t.val.pts k).2.trans
                 (hψ₀_mem _ (hrad_c w (ball_subset_closedBall hw)) _ htVb).2.symm⟩⟩⟩
            (c.ψ (u t w)) ⟨_, hvert t.val.base htVb w (ball_subset_ball (by norm_num) hw)⟩)) := by
      intro m
      have h1 := hG_eq m t.val.base ⟨htVb, htcb⟩ (fun k => φk k (t.val.pts k).1) htP.2
        w (ball_subset_ball (by norm_num) hw) (u t w) hy2
      have harg_eq : ∀ (p₁ p₂ : { p : (Fin (∑ i, (α i).r) → S.P.T) × S.P.T //
          S.input.family.InFibreProduct 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
            𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) p.1 p.2 }) (hp : p₁ = p₂)
          (v₁ : S.input.family.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) p₁.val.2)
          (v₂ : S.input.family.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) p₂.val.2),
          v₁.val = v₂.val → S.input.perturbation.value (b m) p₁ (c.ψ (u t w)) v₁ =
            S.input.perturbation.value (b m) p₂ (c.ψ (u t w)) v₂ := by
        rintro p₁ _ rfl v₁ v₂ hv; congr 1; exact Subtype.ext hv
      dsimp only at h1; rw [h1]
      apply congrArg (fun z => (2 : ℝ) • c.j (u t w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (c.ψ (u t w)) z))
      refine harg_eq _ _ ?_ _ _ rfl
      exact Subtype.ext (Prod.ext hpts_eq rfl)
    simp_rw [hterm_eq]; rw [hval_sum, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, smul_comm]
  intro ε hε
  have hb12 : ball (0 : BallModel hm_dim) 1 ⊆ ball (0 : BallModel hm_dim) 2 :=
    ball_subset_ball (by norm_num)
  have hu0_maps : MapsTo (u ⟨S.center, h⟩) (ball (0 : ℂ) 1) (ball (0 : BallModel hm_dim) 1) :=
    fun w hw => by rw [mem_ball_zero_iff]; linarith [(hu0_in w (ball_subset_closedBall hw)).2.2.2]
  obtain ⟨δ₀, hδ₀, hell⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic.proved
      (BallModel hm_dim) c.j (ball (0 : BallModel hm_dim) 1) isOpen_ball
      (c.j_smooth.mono hb12) (fun x hx => c.j_sq x (hb12 hx))
      (u ⟨S.center, h⟩) (F_sol ⟨S.center, h⟩) hu0_maps hu0_sm
      ((hF_sm ⟨S.center, h⟩ hp_sol_0).mono (prod_mono Subset.rfl hb12))
      (hF_eq_pde.self_of_nhds).2 (1 / 2) (by norm_num) (by norm_num) ε hε
  let δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  let K_Q : Set (ℂ × BallModel hm_dim) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : BallModel hm_dim) 1
  have hK_Q : IsCompact K_Q :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : BallModel hm_dim) 1)
  have hK_sub : K_Q ⊆ V_Q :=
    prod_mono (closedBall_subset_ball (show (1 : ℝ) < 2 by norm_num))
      (closedBall_subset_ball (show (1 : ℝ) < 2 by norm_num))
  have hF_unif := uniform_c1_finset_sum (G := G) (U := U_P) (V := V_Q) (K := K_Q)
    (p := p_sol) (a := coef) hU_P hV_Q hK_Q hK_sub hG_sm hp_sol_cont hp_sol_0 hcoef_cont hδ
  filter_upwards [hpde_ev, hF_eq_pde, hunif_c0 δ hδ, hF_unif]
    with t ⟨_, hut_sm, _, _⟩ ⟨htP, ht_pde⟩ ⟨_, ht_c0⟩ ht_F
  have hut_maps : MapsTo (u t) (ball (0 : ℂ) 1) (ball (0 : BallModel hm_dim) 1) := fun w hw => by
    have h1 := (hu0_in w (ball_subset_closedBall hw)).2.2.2
    have h2 := (ht_c0 w (ball_subset_closedBall hw)).2.2.2
    have h3 := norm_le_norm_add_norm_sub' (u t w) (u ⟨S.center, h⟩ w)
    rw [mem_ball_zero_iff]; linarith [min_le_right δ₀ (1 / 2)]
  refine hell (u t) (F_sol t) hut_maps hut_sm
    ((hF_sm t htP).mono (prod_mono Subset.rfl hb12)) ht_pde
    (fun w hw => (ht_c0 w (ball_subset_closedBall hw)).2.2.2.trans_le (min_le_left _ _)) ?_
  intro w hw p hp1 _
  have hbd := ht_F (w, p) ⟨ball_subset_closedBall hw, ball_subset_closedBall hp1⟩
  change ‖F_sol t (w, p) - F_sol ⟨S.center, h⟩ (w, p)‖ < δ ∧
    ‖fderiv ℝ (F_sol t) (w, p) - fderiv ℝ (F_sol ⟨S.center, h⟩) (w, p)‖ < δ at hbd
  exact ⟨hbd.1.trans_le (min_le_left _ _), hbd.2.trans_le (min_le_left _ _)⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1Est
