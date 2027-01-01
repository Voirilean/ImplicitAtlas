import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.ContractCylinder
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Stability
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# Stability characterization of Floer trajectories

Proves:
1. `isStable_of_contracted`: a Floer trajectory with no unstable constant bubble spheres and no
   trivial constant-Morse pieces has finite automorphism group (`FloerTrajectory.IsStable`).
2. `not_isStable_of_const_unstable_bubble`: a trajectory with a constant bubble sphere having `≤ 2`
   incident bubble nodes is NOT stable (via `StableComponents.scaleDiffeo`).
3. `not_isStable_of_trivial_piece`: a trajectory with a trivial piece (constant Morse vertices,
   `s`-independent `mainCylinderMap`, no bubble branches) is NOT stable (via Möbius cylinder
   translations `s ↦ s + δ`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 600000

open scoped Classical Manifold Topology ContDiff
open Filter Set

open private nonconstant_component_aut_finite from
  ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Stability

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.DM.Impl.StableComponents

section Helpers

/-- Any complex-differentiable map `AN.RiemannSphere → AN.RiemannSphere` is `ContMDiff ω`. -/
theorem contMDiff_omega_of_mdifferentiable {f : AN.RiemannSphere → AN.RiemannSphere}
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuous.continuousAt, ?_⟩
  let c₁ := chartAt ℂ x
  let c₂ := chartAt ℂ (f x)
  let U : Set ℂ := c₁.target ∩ c₁.symm ⁻¹' (c₁.source ∩ f ⁻¹' c₂.source)
  have hU_open : IsOpen U :=
    c₁.continuousOn_symm.isOpen_inter_preimage c₁.open_target
      (c₁.open_source.inter (c₂.open_source.preimage hf.continuous))
  have hmem : c₁ x ∈ U := by
    refine ⟨c₁.map_source (mem_chart_source ℂ x), ?_, ?_⟩
    · rw [c₁.left_inv (mem_chart_source ℂ x)]; exact mem_chart_source ℂ x
    · show f (c₁.symm (c₁ x)) ∈ c₂.source
      rw [c₁.left_inv (mem_chart_source ℂ x)]; exact mem_chart_source ℂ (f x)
  let g : ℂ → ℂ := c₂ ∘ f ∘ c₁.symm
  have hg_diff : DifferentiableOn ℂ g U := by
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c₁.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
        (c₁.open_target.mem_nhds hw.1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (c₁.symm w) := hf (c₁.symm w)
    have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c₂ (f (c₁.symm w)) :=
      ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
        (c₂.open_source.mem_nhds hw.2.2)).mdifferentiableAt (by simp)
    have hcomp : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g w := h3.comp w (h2.comp w h1)
    exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have hg_cd : ContDiffAt ℂ ω g (c₁ x) := (hg_an (c₁ x) hmem).contDiffAt
  have heq : (extChartAt 𝓘(ℂ, ℂ) (f x) ∘ f ∘ (extChartAt 𝓘(ℂ, ℂ) x).symm) = g := rfl
  simpa only [heq, extChartAt_coe, modelWithCornersSelf_coe, Set.range_id] using
    hg_cd.contDiffWithinAt

/-- Upgrade an `MDifferentiable` bijection of `AN.RiemannSphere` to a `ω`-diffeomorphism. -/
def mdifferentiable_to_diffeomorph_omega (e : AN.RiemannSphere ≃ AN.RiemannSphere)
    (h1 : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e)
    (h2 : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm) :
    AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere where
  toEquiv := e
  contMDiff_toFun := contMDiff_omega_of_mdifferentiable h1
  contMDiff_invFun := contMDiff_omega_of_mdifferentiable h2

/-- Vertices of the Floer simplex are pairwise distinct. -/
theorem floerSimplex_vertex_injective {n : ℕ} :
    Function.Injective (AN.FloerSimplex.vertex (n := n)) := by
  intro v₁ v₂ h
  by_contra hne
  wlog hlt : v₁ < v₂ generalizing v₁ v₂
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hv2 : 0 < v₂.val := by change v₁.val < v₂.val at hlt; omega
  let j : Fin n := ⟨n - v₂.val, by omega⟩
  have hval := congrFun (congrArg Subtype.val h) j
  simp only [AN.FloerSimplex.vertex] at hval
  have h1 : ¬ (n ≤ j.val + v₁.val) := by change v₁.val < v₂.val at hlt; dsimp [j]; omega
  have h2 : n ≤ j.val + v₂.val := by dsimp [j]; omega
  rw [if_neg h1, if_pos h2] at hval
  norm_num at hval

/-- Evaluate `σ.almostComplex` at a fixed point `p : AN.FloerSimplex n` as a `GW.TameJ M`. -/
def tameJAt {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
    (σ : AN.FloerHamiltonianSimplex M.symp n) (p : AN.FloerSimplex n) : GW.TameJ M where
  ac := σ.almostComplex p
  smooth := by
    obtain ⟨F, hF_smooth, hF_eq⟩ := σ.complex_smooth
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    have hfun : (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, (σ.almostComplex p).endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) =
        fun v => F (p.val, v) := by
      funext ⟨x, v⟩
      exact (hF_eq p x v).symm
    unfold GW.SmoothOnTangent
    rw [hfun]
    have hmap : ContMDiff 𝓘(ℝ, E).tangent (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, E).tangent) ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X => (p.val, v)) :=
      contMDiff_const.prod_mk contMDiff_id
    exact hF_smooth.comp_contMDiff hmap (fun _ => ⟨p.property, trivial⟩)
  tame := σ.tame p

end Helpers

section ForwardStability

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

private lemma floerSimplex_eq_of_tendsto {n : ℕ} {f g : ℕ → AN.FloerSimplex n}
    {x y z : AN.FloerSimplex n}
    (hfz : ∀ m, f m = z) (hgz : ∀ m, g m = z)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) : x = y := by
  apply Subtype.ext; funext j
  by_contra hne
  let ε : ℝ := |x.val j - y.val j| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hcont : Continuous (fun p : AN.FloerSimplex n => p.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hU₁ : {p : AN.FloerSimplex n | p.val j ∈ Metric.ball (x.val j) ε} ∈ 𝓝 x :=
    (Metric.isOpen_ball.preimage hcont).mem_nhds (Metric.mem_ball_self hε)
  have hU₂ : {p : AN.FloerSimplex n | p.val j ∈ Metric.ball (y.val j) ε} ∈ 𝓝 y :=
    (Metric.isOpen_ball.preimage hcont).mem_nhds (Metric.mem_ball_self hε)
  obtain ⟨m₁, hm₁⟩ := (hf.eventually hU₁).exists
  obtain ⟨m₂, hm₂⟩ := (hg.eventually hU₂).exists
  rw [hfz m₁, Metric.mem_ball, Real.dist_eq] at hm₁
  rw [hgz m₂, Metric.mem_ball, Real.dist_eq] at hm₂
  have htri : |x.val j - y.val j| ≤ |z.val j - x.val j| + |z.val j - y.val j| := by
    have h1 := abs_sub_le (x.val j) (z.val j) (y.val j)
    rw [abs_sub_comm (x.val j) (z.val j)] at h1
    exact h1
  dsimp only [ε] at hm₁ hm₂
  linarith only [htri, hm₁, hm₂]

omit [FiniteDimensional ℝ E] in
/-- On any nontrivial piece `i` (nonconstant Morse vertices, `s`-varying `mainCylinderMap`, or
carrying at least one bubble branch), every automorphism `φ` has `φ.shift i = 0`. -/
theorem shift_eq_zero_of_nontrivial_piece {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (φ : FloerTrajectory.Aut a) (i : Fin k)
    (hnt : a.line.vertex i.castSucc < a.line.vertex i.succ ∨
      (∃ t s₁ s₂,
        a.tree.mainCylinderMap a.building.map i (t, s₁) ≠
          a.tree.mainCylinderMap a.building.map i (t, s₂)) ∨
      (∃ c : a.tree.Branch, a.tree.pieceOf c = i ∧ c ≠ a.tree.main i)) :
    φ.shift i = 0 := by
  classical
  let δ := φ.shift i
  rcases hnt with hv_lt | ⟨t, s₁, s₂, hU_ne⟩ | ⟨c_bub, hc_piece, hc_ne⟩
  · -- Case 1: nonconstant Morse vertices.
    by_contra hδ
    have hper : ∀ s : ℝ, a.line.line i (s + δ) = a.line.line i s := fun s => (φ.line_rel i s).symm
    have hper_sub : ∀ s : ℝ, a.line.line i (s - δ) = a.line.line i s := fun s => by
      have h := hper (s - δ); rw [sub_add_cancel] at h; exact h.symm
    have hnat_pos : ∀ m : ℕ, a.line.line i ((m : ℝ) * δ) = a.line.line i 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        push_cast; rw [add_mul, one_mul, hper, ih]
    have hnat_neg : ∀ m : ℕ, a.line.line i (-((m : ℝ) * δ)) = a.line.line i 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        push_cast
        have heq : -(((m : ℝ) + 1) * δ) = -((m : ℝ) * δ) - δ := by ring
        rw [heq, hper_sub, ih]
    have hlim_eq : AN.FloerSimplex.vertex (a.line.vertex i.castSucc) =
        AN.FloerSimplex.vertex (a.line.vertex i.succ) := by
      rcases lt_or_gt_of_ne hδ with hneg | hpos
      · have hbot : Tendsto (fun m : ℕ => (m : ℝ) * δ) atTop atBot :=
          tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg
        have htop : Tendsto (fun m : ℕ => -((m : ℝ) * δ)) atTop atTop :=
          tendsto_neg_atBot_atTop.comp hbot
        have h1 : Tendsto (fun m : ℕ => a.line.line i ((m : ℝ) * δ)) atTop
            (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.castSucc))) :=
          (a.line.leftLimit i).comp hbot
        have h2 : Tendsto (fun m : ℕ => a.line.line i (-((m : ℝ) * δ))) atTop
            (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.succ))) :=
          (a.line.rightLimit i).comp htop
        exact floerSimplex_eq_of_tendsto hnat_pos hnat_neg h1 h2
      · have htop : Tendsto (fun m : ℕ => (m : ℝ) * δ) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hpos
        have hbot : Tendsto (fun m : ℕ => -((m : ℝ) * δ)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp htop
        have h1 : Tendsto (fun m : ℕ => a.line.line i (-((m : ℝ) * δ))) atTop
            (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.castSucc))) :=
          (a.line.leftLimit i).comp hbot
        have h2 : Tendsto (fun m : ℕ => a.line.line i ((m : ℝ) * δ)) atTop
            (𝓝 (AN.FloerSimplex.vertex (a.line.vertex i.succ))) :=
          (a.line.rightLimit i).comp htop
        exact floerSimplex_eq_of_tendsto hnat_neg hnat_pos h1 h2
    exact lt_irrefl _ (floerSimplex_vertex_injective hlim_eq ▸ hv_lt)
  · -- Case 2: `s`-varying main cylinder map.
    by_contra hδ
    let U := a.tree.mainCylinderMap a.building.map i
    have hU_per : ∀ (t' : AN.AngleCircle) (s : ℝ), U (t', s + δ) = U (t', s) := by
      intro t' s
      let x := (a.tree.mainEquiv i).symm (t', s)
      have hx_dom : x.1 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i) := by
        unfold AN.cylinderDomain; rw [if_pos rfl]
        rintro (h | h)
        · exact x.2.1 h
        · exact x.2.2 h
      have hcyl : a.tree.cylinder i (a.tree.main i) (φ.mob (a.tree.main i) x.1) = (t', s + δ) := by
        have h1 := φ.cylinder_eq i (a.tree.main i) (a.tree.main_piece i) x.1 hx_dom
        rw [φ.main_eq i] at h1
        have h2 : a.tree.cylinder i (a.tree.main i) x.1 = (t', s) :=
          (a.tree.mainEquiv i).apply_symm_apply (t', s)
        rw [h2] at h1; exact h1
      have hmob_ends : φ.mob (a.tree.main i) x.1 ≠ a.tree.negEnd i ∧
          φ.mob (a.tree.main i) x.1 ≠ a.tree.posEnd i := by
        constructor <;> intro h
        · exact x.2.1 ((φ.mob (a.tree.main i)).injective (h.trans (φ.negEnd_eq i).symm))
        · exact x.2.2 ((φ.mob (a.tree.main i)).injective (h.trans (φ.posEnd_eq i).symm))
      have hsymm : (a.tree.mainEquiv i).symm (t', s + δ) = ⟨φ.mob (a.tree.main i) x.1, hmob_ends⟩ := by
        apply (a.tree.mainEquiv i).injective
        rw [(a.tree.mainEquiv i).apply_symm_apply]
        exact hcyl.symm
      have hmap := φ.map_eq i (a.tree.main i) (a.tree.main_piece i) x.1 hx_dom
      rw [φ.main_eq i] at hmap
      unfold U AN.FloerCylinderTree.mainCylinderMap
      rw [hsymm]
      exact hmap
    have hU_iter : ∀ (s : ℝ) (m : ℕ), U (t, s + (m : ℝ) * δ) = U (t, s) := by
      intro s m; induction m with
      | zero => simp
      | succ m ih =>
        push_cast; rw [add_mul, one_mul, ← add_assoc, hU_per, ih]
    letI : T2Space X := M.hausdorff
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · have h1 : Tendsto (fun m : ℕ => U (t, s₁ + (m : ℝ) * δ)) atTop
          (𝓝 ((a.building.orbit i.castSucc).angleLoop t)) :=
        (tendstoLoopUniformly_eval (a.building.asymptotic_neg i) t).comp
          (tendsto_const_nhds.add_atBot (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg))
      have h2 : Tendsto (fun m : ℕ => U (t, s₂ + (m : ℝ) * δ)) atTop
          (𝓝 ((a.building.orbit i.castSucc).angleLoop t)) :=
        (tendstoLoopUniformly_eval (a.building.asymptotic_neg i) t).comp
          (tendsto_const_nhds.add_atBot (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg))
      have h1' : Tendsto (fun _ : ℕ => U (t, s₁)) atTop
          (𝓝 ((a.building.orbit i.castSucc).angleLoop t)) := by
        simpa only [hU_iter] using h1
      have h2' : Tendsto (fun _ : ℕ => U (t, s₂)) atTop
          (𝓝 ((a.building.orbit i.castSucc).angleLoop t)) := by
        simpa only [hU_iter] using h2
      exact hU_ne ((tendsto_nhds_unique tendsto_const_nhds h1').trans
        (tendsto_nhds_unique h2' tendsto_const_nhds))
    · have h1 : Tendsto (fun m : ℕ => U (t, s₁ + (m : ℝ) * δ)) atTop
          (𝓝 ((a.building.orbit i.succ).angleLoop t)) :=
        (tendstoLoopUniformly_eval (a.building.asymptotic_pos i) t).comp
          (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
      have h2 : Tendsto (fun m : ℕ => U (t, s₂ + (m : ℝ) * δ)) atTop
          (𝓝 ((a.building.orbit i.succ).angleLoop t)) :=
        (tendstoLoopUniformly_eval (a.building.asymptotic_pos i) t).comp
          (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
      have h1' : Tendsto (fun _ : ℕ => U (t, s₁)) atTop
          (𝓝 ((a.building.orbit i.succ).angleLoop t)) := by
        simpa only [hU_iter] using h1
      have h2' : Tendsto (fun _ : ℕ => U (t, s₂)) atTop
          (𝓝 ((a.building.orbit i.succ).angleLoop t)) := by
        simpa only [hU_iter] using h2
      exact hU_ne ((tendsto_nhds_unique tendsto_const_nhds h1').trans
        (tendsto_nhds_unique h2' tendsto_const_nhds))
  · -- Case 3: bubble branch attached to piece `i`, so `incidentNodes a.tree (a.tree.main i)` is nonempty.
    let cₘ := a.tree.main i
    have hinc_ne : (incidentNodes a.tree cₘ).Nonempty := by
      let V := {b : a.tree.Branch | a.tree.pieceOf b = i}
      have hreach : ((AN.nodeAdjacency a.tree.bubbleNode).induce V).Reachable
          ⟨cₘ, a.tree.main_piece i⟩ ⟨c_bub, hc_piece⟩ := a.tree.piece_connected i _ _
      obtain ⟨w⟩ := hreach
      have hgen : ∀ (u v : V) (w : ((AN.nodeAdjacency a.tree.bubbleNode).induce V).Walk u v),
          u.1 = cₘ → v.1 = c_bub → (incidentNodes a.tree cₘ).Nonempty := by
        intro u v w hu hv
        cases w with
        | nil => exact absurd (hv.symm.trans hu) hc_ne
        | @cons u' v' _ huv _ =>
          have hadj : (AN.nodeAdjacency a.tree.bubbleNode).Adj cₘ v'.1 := hu ▸ huv
          have hrel := ((SimpleGraph.fromRel_adj _ _ _).mp hadj).2
          rcases hrel with ⟨nd, h0, _⟩ | ⟨nd, _, h1⟩
          · exact ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h0⟩⟩
          · exact ⟨nd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩⟩
      exact hgen ⟨cₘ, a.tree.main_piece i⟩ ⟨c_bub, hc_piece⟩ w rfl rfl
    let S : Finset ℝ := (incidentNodes a.tree cₘ).image fun nd =>
      (a.tree.cylinder i cₘ (thisSide a.tree cₘ nd).2).2
    have hS_ne : S.Nonempty := hinc_ne.image _
    have hS_shift : ∀ r ∈ S, r + δ ∈ S := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨nd, hnd, rfl⟩ := hr
      have hdom : (thisSide a.tree cₘ nd).2 ∈
          AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i cₘ := by
        unfold AN.cylinderDomain; rw [if_pos rfl]
        rintro (he | he)
        · have hpt : (a.tree.main i, a.tree.negEnd i) = thisSide a.tree cₘ nd :=
            Prod.ext (thisSide_branch a.tree hnd).symm he.symm
          unfold thisSide at hpt; split_ifs at hpt
          · exact (a.tree.ends_ne_bubbleNode i nd 0).1 hpt
          · exact (a.tree.ends_ne_bubbleNode i nd 1).1 hpt
        · have hpt : (a.tree.main i, a.tree.posEnd i) = thisSide a.tree cₘ nd :=
            Prod.ext (thisSide_branch a.tree hnd).symm he.symm
          unfold thisSide at hpt; split_ifs at hpt
          · exact (a.tree.ends_ne_bubbleNode i nd 0).2 hpt
          · exact (a.tree.ends_ne_bubbleNode i nd 1).2 hpt
      have hcyl := φ.cylinder_eq i cₘ (a.tree.main_piece i) (thisSide a.tree cₘ nd).2 hdom
      rw [φ.main_eq i] at hcyl
      -- `preimageMap φ.branch φ.mob (thisSide a.tree cₘ nd)` is a bubble node on `cₘ`!
      have hglue_side : ∃ nd' ∈ incidentNodes a.tree cₘ,
          (thisSide a.tree cₘ nd').2 = φ.mob cₘ (thisSide a.tree cₘ nd).2 := by
        have hrel : a.tree.GlueRel (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 0))
              (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 1))
            ∨ a.tree.GlueRel (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 1))
              (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 0)) := by
          first
            | exact Or.inl (φ.glue (a.tree.bubbleNode nd 0) (a.tree.bubbleNode nd 1)
                (Or.inl ⟨nd, rfl, rfl⟩))
            | exact φ.glue (a.tree.bubbleNode nd 0) (a.tree.bubbleNode nd 1)
                (Or.inl (Or.inl ⟨nd, rfl, rfl⟩))
        have hne_end : φ.mob cₘ (thisSide a.tree cₘ nd).2 ≠ a.tree.negEnd i ∧
            φ.mob cₘ (thisSide a.tree cₘ nd).2 ≠ a.tree.posEnd i := by
          have h0 : (thisSide a.tree cₘ nd).2 ≠ a.tree.negEnd i ∧
              (thisSide a.tree cₘ nd).2 ≠ a.tree.posEnd i := by
            unfold AN.cylinderDomain at hdom; rw [if_pos rfl] at hdom
            exact ⟨fun h => hdom (Or.inl h), fun h => hdom (Or.inr h)⟩
          exact ⟨fun h => h0.1 ((φ.mob cₘ).injective (h.trans (φ.negEnd_eq i).symm)),
                 fun h => h0.2 ((φ.mob cₘ).injective (h.trans (φ.posEnd_eq i).symm))⟩
        have h01 : (a.tree.bubbleNode nd 0).1 = cₘ ∨ (a.tree.bubbleNode nd 1).1 = cₘ :=
          (Finset.mem_filter.mp hnd).2
        obtain ⟨s, hs, hts⟩ : ∃ s : Fin 2, (a.tree.bubbleNode nd s).1 = cₘ ∧
            thisSide a.tree cₘ nd = a.tree.bubbleNode nd s := by
          rcases h01 with h0 | h1
          · exact ⟨0, h0, by unfold thisSide; rw [if_pos h0]⟩
          · have h0ne : (a.tree.bubbleNode nd 0).1 ≠ cₘ := h1 ▸ bubbleNode_sides_ne a.tree nd
            exact ⟨1, h1, by unfold thisSide; rw [if_neg h0ne]⟩
        have hnotcyl : ∀ j : Fin k,
            preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s) ≠ a.tree.posPoint j ∧
            preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s) ≠ a.tree.negPoint j := by
          intro j
          have himg : (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s)).1 = cₘ := by
            show φ.branch (a.tree.bubbleNode nd s).1 = cₘ
            rw [hs]; exact φ.main_eq i
          have hsnd : (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s)).2
              = φ.mob cₘ (thisSide a.tree cₘ nd).2 := by
            show φ.mob (a.tree.bubbleNode nd s).1 (a.tree.bubbleNode nd s).2 = _
            rw [hts, hs]
          constructor
          · intro h
            have hj : j = i := a.tree.main_injective ((congrArg Prod.fst h).symm.trans himg)
            rw [hj] at h
            exact hne_end.2 (hsnd.symm.trans (congrArg Prod.snd h))
          · intro h
            have hj : j = i := a.tree.main_injective ((congrArg Prod.fst h).symm.trans himg)
            rw [hj] at h
            exact hne_end.1 (hsnd.symm.trans (congrArg Prod.snd h))
        have hbub : ∃ (nd' : Fin a.tree.nBubble) (s' : Fin 2),
            preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s) = a.tree.bubbleNode nd' s' := by
          have hs01 : s = 0 ∨ s = 1 := by omega
          rcases hrel with (⟨nd', h0', h1'⟩ | ⟨j, hj, hp', hn'⟩) | (⟨nd', h0', h1'⟩ | ⟨j, hj, hp', hn'⟩)
          · rcases hs01 with rfl | rfl
            exacts [⟨nd', 0, h0'⟩, ⟨nd', 1, h1'⟩]
          · rcases hs01 with rfl | rfl
            exacts [absurd hp' (hnotcyl _).1, absurd hn' (hnotcyl _).2]
          · rcases hs01 with rfl | rfl
            exacts [⟨nd', 1, h1'⟩, ⟨nd', 0, h0'⟩]
          · rcases hs01 with rfl | rfl
            exacts [absurd hn' (hnotcyl _).2, absurd hp' (hnotcyl _).1]
        obtain ⟨nd', s', himg⟩ := hbub
        have hb' : (a.tree.bubbleNode nd' s').1 = cₘ := by
          rw [← himg]
          show φ.branch (a.tree.bubbleNode nd s).1 = cₘ
          rw [hs]; exact φ.main_eq i
        have hs'01 : s' = 0 ∨ s' = 1 := by omega
        have hmem : nd' ∈ incidentNodes a.tree cₘ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hs'01 with h | h
          · exact Or.inl (h ▸ hb')
          · exact Or.inr (h ▸ hb')
        have hts' : thisSide a.tree cₘ nd' = a.tree.bubbleNode nd' s' := by
          unfold thisSide
          rcases hs'01 with h | h
          · subst h; rw [if_pos hb']
          · subst h
            have h0ne : (a.tree.bubbleNode nd' 0).1 ≠ cₘ := hb' ▸ bubbleNode_sides_ne a.tree nd'
            rw [if_neg h0ne]
        refine ⟨nd', hmem, ?_⟩
        rw [hts', ← himg, hts]
        show φ.mob (a.tree.bubbleNode nd s).1 (a.tree.bubbleNode nd s).2 = _
        rw [hs]
      obtain ⟨nd', hnd', heq'⟩ := hglue_side
      rw [Finset.mem_image]
      refine ⟨nd', hnd', ?_⟩
      rw [heq', congrArg Prod.snd hcyl]
    by_contra hδ
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · have hmin := hS_shift (S.min' hS_ne) (Finset.min'_mem S hS_ne)
      have hle := Finset.min'_le S _ hmin
      linarith only [hle, hneg]
    · have hmax := hS_shift (S.max' hS_ne) (Finset.max'_mem S hS_ne)
      have hle := Finset.le_max' S _ hmax
      linarith only [hle, hpos]

omit [FiniteDimensional ℝ E] in
/-- When `φ.shift i = 0`, `φ.mob (a.tree.main i)` is the identity. -/
theorem mob_main_eq_refl_of_shift_zero {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (φ : FloerTrajectory.Aut a) (i : Fin k) (h0 : φ.shift i = 0) :
    φ.mob (a.tree.main i) = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  by_cases hneg : x = a.tree.negEnd i
  · rw [hneg, φ.negEnd_eq i]; rfl
  · by_cases hpos : x = a.tree.posEnd i
    · rw [hpos, φ.posEnd_eq i]; rfl
    · have hdom : x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i (a.tree.main i) := by
        unfold AN.cylinderDomain; rw [if_pos rfl]
        rintro (h | h)
        · exact hneg h
        · exact hpos h
      have hcyl := φ.cylinder_eq i (a.tree.main i) (a.tree.main_piece i) x hdom
      rw [φ.main_eq i, h0, add_zero] at hcyl
      have hmob_ne : φ.mob (a.tree.main i) x ≠ a.tree.negEnd i ∧
          φ.mob (a.tree.main i) x ≠ a.tree.posEnd i :=
        ⟨fun h => hneg ((φ.mob (a.tree.main i)).injective (h.trans (φ.negEnd_eq i).symm)),
         fun h => hpos ((φ.mob (a.tree.main i)).injective (h.trans (φ.posEnd_eq i).symm))⟩
      have hmeq : a.tree.mainEquiv i ⟨φ.mob (a.tree.main i) x, hmob_ne⟩ =
          a.tree.mainEquiv i ⟨x, hneg, hpos⟩ := hcyl
      exact congrArg Subtype.val ((a.tree.mainEquiv i).injective hmeq)

/-- On any bubble branch `c ≠ a.tree.main i`, the trajectory map `a.building.map i c` is smooth
and satisfies the `tameJAt σ p₀` Cauchy–Riemann equation (`Neck.CR`). -/
theorem bubble_isHolomorphic {k : ℕ} (a : FloerTrajectory σ γm γp k) (i : Fin k)
    (c : a.tree.Branch) (hci : a.tree.pieceOf c = i) (hcb : c ≠ a.tree.main i) :
    let p₀ := a.line.line i (a.tree.cylinder i c OnePoint.infty).2
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) ∧
    ∀ z : AN.RiemannSphere,
      ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.CR (tameJAt σ p₀) (a.building.map i c) z := by
  intro p₀
  have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c = Set.univ := by
    unfold AN.cylinderDomain; rw [if_neg hcb]
  have hsmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (a.building.map i c) := by
    rw [← contMDiffOn_univ, ← hdom]
    exact a.building.map_smooth i c hci
  refine ⟨hsmooth, fun z v => ?_⟩
  have hconst_cyl : ∀ y : AN.RiemannSphere, a.tree.cylinder i c y = a.tree.cylinder i c OnePoint.infty :=
    fun y => cylinder_const_on_bubble a.tree i c hci hcb y OnePoint.infty
  have hcdiff_zero : cylinderDifferential a.tree i c z v = (0, 0) := by
    unfold cylinderDifferential
    have hZ_const : (fun y : AN.RiemannSphere => (a.tree.cylinder i c y).coord) =
        fun _ => (a.tree.cylinder i c OnePoint.infty).coord := by
      funext y; rw [hconst_cyl y]
    rw [hZ_const]
    dsimp only
    rw [mfderiv_const]
    simp
  have heq := a.equation i c hci z (hdom.symm ▸ trivial) v
  have h1 := congrArg Prod.fst heq
  dsimp only [floerJ, cylinderJ, cylinderA] at h1
  rw [hcdiff_zero] at h1
  simp only [zero_smul, sub_self, smul_zero, add_zero] at h1
  have hp_eq : a.line.line i (a.tree.cylinder i c z).2 = p₀ := by
    dsimp only [p₀]; rw [hconst_cyl z]
  rw [hp_eq] at h1
  exact h1.symm

/-- A Floer trajectory with no unstable constant bubble spheres and no trivial constant-Morse pieces
is stable (`Finite (FloerTrajectory.Aut a)`). -/
theorem isStable_of_contracted {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (hno_uns_bub : ∀ (c : a.tree.Branch), c ≠ a.tree.main (a.tree.pieceOf c) →
      (incidentNodes a.tree c).card ≤ 2 →
      ∃ x y : AN.RiemannSphere,
        a.building.map (a.tree.pieceOf c) c x ≠ a.building.map (a.tree.pieceOf c) c y)
    (hno_triv : ∀ (i : Fin k),
      a.line.vertex i.castSucc < a.line.vertex i.succ ∨
      (∃ t s₁ s₂,
        a.tree.mainCylinderMap a.building.map i (t, s₁) ≠
          a.tree.mainCylinderMap a.building.map i (t, s₂)) ∨
      (∃ c : a.tree.Branch, a.tree.pieceOf c = i ∧ c ≠ a.tree.main i)) :
    a.IsStable := by
  classical
  -- Step 1: Every `φ : Aut a` has `φ.shift = 0` and `φ.mob (a.tree.main i) = Equiv.refl _`.
  have hshift_zero : ∀ (φ : FloerTrajectory.Aut a) (i : Fin k), φ.shift i = 0 :=
    fun φ i => shift_eq_zero_of_nontrivial_piece a φ i (hno_triv i)
  -- Step 2: `Aut a` injects into `Σ b : Equiv.Perm a.tree.Branch, {φ : Aut a // φ.branch = b}`.
  haveI : Finite (Equiv.Perm a.tree.Branch) := inferInstance
  suffices hfib : ∀ b_perm : Equiv.Perm a.tree.Branch,
      Finite {φ : FloerTrajectory.Aut a // φ.branch = b_perm} by
    let F : FloerTrajectory.Aut a → Σ b_perm : Equiv.Perm a.tree.Branch,
        {φ : FloerTrajectory.Aut a // φ.branch = b_perm} := fun φ => ⟨φ.branch, ⟨φ, rfl⟩⟩
    have hF_inj : Function.Injective F := fun φ₁ φ₂ h => by
      have := congrArg (fun x => x.2.1) h; exact this
    exact Finite.of_injective F hF_inj
  intro b_perm
  by_cases hne : Nonempty {φ : FloerTrajectory.Aut a // φ.branch = b_perm}
  · obtain ⟨⟨φ₀, hφ₀⟩⟩ := hne
    -- Inject the fiber into `∀ c : a.tree.Branch, {g : AN.RiemannSphere ≃ AN.RiemannSphere // ...}`
    -- via `φ ↦ fun c => (φ₀.mob c).symm.trans (φ.mob c)`.
    let P_c (c : a.tree.Branch) (g : AN.RiemannSphere ≃ AN.RiemannSphere) : Prop :=
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g.symm ∧
      (∀ i, c = a.tree.main i → g = Equiv.refl _) ∧
      (c ≠ a.tree.main (a.tree.pieceOf c) →
        (∀ z : AN.RiemannSphere,
          a.building.map (a.tree.pieceOf c) c (g z) = a.building.map (a.tree.pieceOf c) c z) ∧
        (∀ nd ∈ incidentNodes a.tree c, ∃ nd' ∈ incidentNodes a.tree c,
          g (thisSide a.tree c nd).2 = (thisSide a.tree c nd').2))
    -- Helper: any `φ : Aut a` maps incident bubble-node points on `c` to incident bubble-node points on `φ.branch c`.
    have hmob_inc : ∀ (φ : FloerTrajectory.Aut a) (c : a.tree.Branch)
        (hcb : c ≠ a.tree.main (a.tree.pieceOf c)) (nd : Fin a.tree.nBubble),
        nd ∈ incidentNodes a.tree c →
        ∃ nd' ∈ incidentNodes a.tree (φ.branch c),
          φ.mob c (thisSide a.tree c nd).2 = (thisSide a.tree (φ.branch c) nd').2 := by
      intro φ c hcb nd hnd
      have hcb' : φ.branch c ≠ a.tree.main (a.tree.pieceOf (φ.branch c)) := by
        intro h; apply hcb
        rw [φ.piece_eq c] at h
        exact φ.branch.injective (h.trans (φ.main_eq (a.tree.pieceOf c)).symm)
      have hnot_main : ∀ j : Fin k, φ.branch c ≠ a.tree.main j := fun j h =>
        hcb' (by rw [h, a.tree.main_piece])
      have hrel : a.tree.GlueRel (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 0))
            (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 1))
          ∨ a.tree.GlueRel (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 1))
            (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd 0)) := by
        first
          | exact Or.inl (φ.glue (a.tree.bubbleNode nd 0) (a.tree.bubbleNode nd 1)
              (Or.inl ⟨nd, rfl, rfl⟩))
          | exact φ.glue (a.tree.bubbleNode nd 0) (a.tree.bubbleNode nd 1)
              (Or.inl (Or.inl ⟨nd, rfl, rfl⟩))
      have h01 : (a.tree.bubbleNode nd 0).1 = c ∨ (a.tree.bubbleNode nd 1).1 = c :=
        (Finset.mem_filter.mp hnd).2
      obtain ⟨s, hs, hts⟩ : ∃ s : Fin 2, (a.tree.bubbleNode nd s).1 = c ∧
          thisSide a.tree c nd = a.tree.bubbleNode nd s := by
        rcases h01 with h0 | h1
        · exact ⟨0, h0, by unfold thisSide; rw [if_pos h0]⟩
        · have h0ne : (a.tree.bubbleNode nd 0).1 ≠ c := h1 ▸ bubbleNode_sides_ne a.tree nd
          exact ⟨1, h1, by unfold thisSide; rw [if_neg h0ne]⟩
      have himg1 : (preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s)).1 = φ.branch c := by
        show φ.branch (a.tree.bubbleNode nd s).1 = φ.branch c
        rw [hs]
      have hnotcyl : ∀ j : Fin k,
          preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s) ≠ a.tree.posPoint j ∧
          preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s) ≠ a.tree.negPoint j := fun j =>
        ⟨fun h => hnot_main j (himg1.symm.trans (congrArg Prod.fst h)),
         fun h => hnot_main j (himg1.symm.trans (congrArg Prod.fst h))⟩
      have hbub : ∃ (nd' : Fin a.tree.nBubble) (s' : Fin 2),
          preimageMap φ.branch φ.mob (a.tree.bubbleNode nd s) = a.tree.bubbleNode nd' s' := by
        have hs01 : s = 0 ∨ s = 1 := by omega
        rcases hrel with (⟨nd', h0', h1'⟩ | ⟨j, hj, hp', hn'⟩) | (⟨nd', h0', h1'⟩ | ⟨j, hj, hp', hn'⟩)
        · rcases hs01 with rfl | rfl
          exacts [⟨nd', 0, h0'⟩, ⟨nd', 1, h1'⟩]
        · rcases hs01 with rfl | rfl
          exacts [absurd hp' (hnotcyl _).1, absurd hn' (hnotcyl _).2]
        · rcases hs01 with rfl | rfl
          exacts [⟨nd', 1, h1'⟩, ⟨nd', 0, h0'⟩]
        · rcases hs01 with rfl | rfl
          exacts [absurd hn' (hnotcyl _).2, absurd hp' (hnotcyl _).1]
      obtain ⟨nd', s', himg⟩ := hbub
      have hb' : (a.tree.bubbleNode nd' s').1 = φ.branch c := by
        rw [← himg]; exact himg1
      have hs'01 : s' = 0 ∨ s' = 1 := by omega
      have hmem : nd' ∈ incidentNodes a.tree (φ.branch c) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hs'01 with h | h
        · exact Or.inl (h ▸ hb')
        · exact Or.inr (h ▸ hb')
      have hts' : thisSide a.tree (φ.branch c) nd' = a.tree.bubbleNode nd' s' := by
        unfold thisSide
        rcases hs'01 with h | h
        · subst h; rw [if_pos hb']
        · subst h
          have h0ne : (a.tree.bubbleNode nd' 0).1 ≠ φ.branch c :=
            hb' ▸ bubbleNode_sides_ne a.tree nd'
          rw [if_neg h0ne]
      refine ⟨nd', hmem, ?_⟩
      rw [hts', ← himg, hts]
      show _ = φ.mob (a.tree.bubbleNode nd s).1 (a.tree.bubbleNode nd s).2
      rw [hs]
    have hmob_inc_symm : ∀ (φ : FloerTrajectory.Aut a) (c : a.tree.Branch)
        (hcb : c ≠ a.tree.main (a.tree.pieceOf c)) (nd' : Fin a.tree.nBubble),
        nd' ∈ incidentNodes a.tree (φ.branch c) →
        ∃ nd ∈ incidentNodes a.tree c,
          (φ.mob c).symm (thisSide a.tree (φ.branch c) nd').2 = (thisSide a.tree c nd).2 := by
      intro φ c hcb nd' hnd'
      have hnot_main : ∀ j : Fin k, c ≠ a.tree.main j := fun j h =>
        hcb (by rw [h, a.tree.main_piece])
      let preInv : a.tree.Preimage → a.tree.Preimage :=
        fun q => (φ.branch.symm q.1, (φ.mob (φ.branch.symm q.1)).symm q.2)
      have hpre : ∀ q : a.tree.Preimage, preimageMap φ.branch φ.mob (preInv q) = q := by
        intro q; apply Prod.ext
        · dsimp [preimageMap, preInv]; exact φ.branch.apply_symm_apply q.1
        · dsimp [preimageMap, preInv]; exact (φ.mob _).apply_symm_apply q.2
      have hrel : a.tree.GlueRel (preInv (a.tree.bubbleNode nd' 0)) (preInv (a.tree.bubbleNode nd' 1))
          ∨ a.tree.GlueRel (preInv (a.tree.bubbleNode nd' 1)) (preInv (a.tree.bubbleNode nd' 0)) := by
        first
          | exact Or.inl (φ.glue_symm (preInv (a.tree.bubbleNode nd' 0))
              (preInv (a.tree.bubbleNode nd' 1)) (by rw [hpre, hpre]; exact Or.inl ⟨nd', rfl, rfl⟩))
          | exact φ.glue_symm (preInv (a.tree.bubbleNode nd' 0))
              (preInv (a.tree.bubbleNode nd' 1))
              (by rw [hpre, hpre]; exact Or.inl (Or.inl ⟨nd', rfl, rfl⟩))
      have h01 : (a.tree.bubbleNode nd' 0).1 = φ.branch c ∨ (a.tree.bubbleNode nd' 1).1 = φ.branch c :=
        (Finset.mem_filter.mp hnd').2
      obtain ⟨s, hs, hts'⟩ : ∃ s : Fin 2, (a.tree.bubbleNode nd' s).1 = φ.branch c ∧
          thisSide a.tree (φ.branch c) nd' = a.tree.bubbleNode nd' s := by
        rcases h01 with h0 | h1
        · exact ⟨0, h0, by unfold thisSide; rw [if_pos h0]⟩
        · have h0ne : (a.tree.bubbleNode nd' 0).1 ≠ φ.branch c :=
            h1 ▸ bubbleNode_sides_ne a.tree nd'
          exact ⟨1, h1, by unfold thisSide; rw [if_neg h0ne]⟩
      have himg1 : (preInv (a.tree.bubbleNode nd' s)).1 = c := by
        show φ.branch.symm (a.tree.bubbleNode nd' s).1 = c
        rw [hs]; exact φ.branch.symm_apply_apply c
      have hnotcyl : ∀ j : Fin k, preInv (a.tree.bubbleNode nd' s) ≠ a.tree.posPoint j ∧
          preInv (a.tree.bubbleNode nd' s) ≠ a.tree.negPoint j := fun j =>
        ⟨fun h => hnot_main j (himg1.symm.trans (congrArg Prod.fst h)),
         fun h => hnot_main j (himg1.symm.trans (congrArg Prod.fst h))⟩
      have hbub : ∃ (nd : Fin a.tree.nBubble) (t : Fin 2),
          preInv (a.tree.bubbleNode nd' s) = a.tree.bubbleNode nd t := by
        have hs01 : s = 0 ∨ s = 1 := by omega
        rcases hrel with (⟨nd, h0, h1⟩ | ⟨j, hj, hp, hn⟩) | (⟨nd, h0, h1⟩ | ⟨j, hj, hp, hn⟩)
        · rcases hs01 with rfl | rfl
          exacts [⟨nd, 0, h0⟩, ⟨nd, 1, h1⟩]
        · rcases hs01 with rfl | rfl
          exacts [absurd hp (hnotcyl _).1, absurd hn (hnotcyl _).2]
        · rcases hs01 with rfl | rfl
          exacts [⟨nd, 1, h1⟩, ⟨nd, 0, h0⟩]
        · rcases hs01 with rfl | rfl
          exacts [absurd hn (hnotcyl _).2, absurd hp (hnotcyl _).1]
      obtain ⟨nd, t, himg⟩ := hbub
      have hb : (a.tree.bubbleNode nd t).1 = c := by
        rw [← himg]; exact himg1
      have ht01 : t = 0 ∨ t = 1 := by omega
      have hmem : nd ∈ incidentNodes a.tree c := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases ht01 with h | h
        · exact Or.inl (h ▸ hb)
        · exact Or.inr (h ▸ hb)
      have hts : thisSide a.tree c nd = a.tree.bubbleNode nd t := by
        unfold thisSide
        rcases ht01 with h | h
        · subst h; rw [if_pos hb]
        · subst h
          have h0ne : (a.tree.bubbleNode nd 0).1 ≠ c := hb ▸ bubbleNode_sides_ne a.tree nd
          rw [if_neg h0ne]
      refine ⟨nd, hmem, ?_⟩
      rw [hts', hts, ← himg]
      show _ = (φ.mob (φ.branch.symm (a.tree.bubbleNode nd' s).1)).symm (a.tree.bubbleNode nd' s).2
      rw [hs, φ.branch.symm_apply_apply]
    -- Show each fiber factor `{g // P_c c g}` is finite!
    have hPc_fin : ∀ c : a.tree.Branch, Finite {g : AN.RiemannSphere ≃ AN.RiemannSphere // P_c c g} := by
      intro c
      by_cases hmain : c = a.tree.main (a.tree.pieceOf c)
      · haveI : Subsingleton {g : AN.RiemannSphere ≃ AN.RiemannSphere // P_c c g} :=
          ⟨fun g₁ g₂ => Subtype.ext ((g₁.2.2.2.1 _ hmain).trans (g₂.2.2.2.1 _ hmain).symm)⟩
        exact Finite.of_subsingleton
      · by_cases hcard : (incidentNodes a.tree c).card ≤ 2
        · -- Nonconstant holomorphic map on `AN.RiemannSphere`: use `nonconstant_component_aut_finite`!
          let i := a.tree.pieceOf c
          let p₀ := a.line.line i (a.tree.cylinder i c OnePoint.infty).2
          obtain ⟨hsmooth, hcr⟩ := bubble_isHolomorphic a i c rfl hmain
          obtain ⟨x₀, y₀, hxy⟩ := hno_uns_bub c hmain hcard
          have hconn_S : IsConnected (Set.univ : Set AN.RiemannSphere) := by
            refine ⟨⟨OnePoint.infty, trivial⟩, ?_⟩
            have hdense : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
              intro x
              induction x using OnePoint.rec with
              | coe z => exact subset_closure ⟨z, rfl⟩
              | infty =>
                haveI : NeBot (coclosedCompact ℂ) := by
                  rw [coclosedCompact_eq_cocompact, Filter.neBot_iff]
                  intro hbot
                  have hempty : (∅ : Set ℂ) ∈ Filter.cocompact ℂ := by rw [hbot]; trivial
                  rw [Filter.mem_cocompact] at hempty
                  obtain ⟨K, hKcomp, hKsub⟩ := hempty
                  have hKuniv : K = Set.univ := by
                    ext w; simp only [Set.mem_univ, iff_true]; by_contra hw; exact hKsub hw
                  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
                  have hmem : ((max R 0 + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R :=
                    hR (hKuniv.symm ▸ Set.mem_univ _)
                  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg (by positivity)] at hmem
                  linarith only [hmem, le_max_left R 0]
                exact mem_closure_of_tendsto OnePoint.tendsto_coe_infty
                  (Filter.Eventually.of_forall fun z => ⟨z, rfl⟩)
            have hpre : IsPreconnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
              rw [← Set.image_univ]
              exact isPreconnected_univ.image _ OnePoint.continuous_coe.continuousOn
            rw [← hdense.closure_eq]
            exact hpre.closure
          have hfin_set := nonconstant_component_aut_finite (tameJAt σ p₀) AN.riemannSphereSurface
            isClopen_univ hconn_S hsmooth hcr ⟨x₀, trivial, y₀, trivial, hxy⟩
          let O : TopologicalSpace.Opens AN.riemannSphereSurface.carrier := ⟨Set.univ, isOpen_univ⟩
          let toO : {g : AN.RiemannSphere ≃ AN.RiemannSphere // P_c c g} →
              ↥{ψ : O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O |
                ∀ z : O, a.building.map i c (ψ z).1 = a.building.map i c z.1} := fun g =>
            let d := mdifferentiable_to_diffeomorph_omega g.1 g.2.1 g.2.2.1
            let ψ : O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O :=
              { toFun := fun z => ⟨d z.1, trivial⟩
                invFun := fun z => ⟨d.symm z.1, trivial⟩
                left_inv := fun z => Subtype.ext (d.symm_apply_apply z.1)
                right_inv := fun z => Subtype.ext (d.apply_symm_apply z.1)
                contMDiff_toFun := fun z => by
                  rw [contMDiffAt_iff]
                  have hcomp := (d.contMDiff _).comp z (contMDiff_subtype_val z)
                  exact ⟨(d.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousAt,
                    (contMDiffAt_iff.mp hcomp).2⟩
                contMDiff_invFun := fun z => by
                  rw [contMDiffAt_iff]
                  have hcomp := (d.symm.contMDiff _).comp z (contMDiff_subtype_val z)
                  exact ⟨(d.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.continuousAt,
                    (contMDiffAt_iff.mp hcomp).2⟩ }
            ⟨ψ, fun z => (g.2.2.2.2 hmain).1 z.1⟩
          have htoO_inj : Function.Injective toO := by
            intro g₁ g₂ h
            apply Subtype.ext; apply Equiv.ext; intro z
            have hz := congrArg (fun x => (x.1 ⟨z, trivial⟩).1) h
            exact hz
          haveI : Finite ↥{ψ : O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O |
              ∀ z : O, a.building.map i c (ψ z).1 = a.building.map i c z.1} := hfin_set.to_subtype
          exact Finite.of_injective toO htoO_inj
        · -- `3 ≤ (incidentNodes a.tree c).card`: use `riemannSphere_aut_fix_three`!
          have h3 : 3 ≤ (incidentNodes a.tree c).card := by omega
          obtain ⟨nd₁, hnd₁, nd₂, hnd₂, nd₃, hnd₃, h12, h13, h23⟩ :
              ∃ nd₁ ∈ incidentNodes a.tree c, ∃ nd₂ ∈ incidentNodes a.tree c,
                ∃ nd₃ ∈ incidentNodes a.tree c, nd₁ ≠ nd₂ ∧ nd₁ ≠ nd₃ ∧ nd₂ ≠ nd₃ := by
            have hne1 : (incidentNodes a.tree c).Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨nd₁, h1⟩ := hne1
            have hne2 : ((incidentNodes a.tree c).erase nd₁).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              have hc := Finset.card_erase_of_mem h1
              rw [he, Finset.card_empty] at hc; omega
            obtain ⟨nd₂, h2'⟩ := hne2
            obtain ⟨h21, h2⟩ := Finset.mem_erase.mp h2'
            have hne3 : (((incidentNodes a.tree c).erase nd₁).erase nd₂).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              have hc2 := Finset.card_erase_of_mem h2'
              have hc1 := Finset.card_erase_of_mem h1
              rw [he, Finset.card_empty] at hc2; omega
            obtain ⟨nd₃, h3''⟩ := hne3
            obtain ⟨h32, h3'⟩ := Finset.mem_erase.mp h3''
            obtain ⟨h31, h3⟩ := Finset.mem_erase.mp h3'
            exact ⟨nd₁, h1, nd₂, h2, nd₃, h3, Ne.symm h21, Ne.symm h31, Ne.symm h32⟩
          let pts : Finset AN.RiemannSphere :=
            (incidentNodes a.tree c).image fun nd => (thisSide a.tree c nd).2
          have hthis_inj : ∀ {nd₁ nd₂ : Fin a.tree.nBubble},
              nd₁ ∈ incidentNodes a.tree c → nd₂ ∈ incidentNodes a.tree c →
              (thisSide a.tree c nd₁).2 = (thisSide a.tree c nd₂).2 → nd₁ = nd₂ := by
            intro nd₁ nd₂ ha hb heq
            have hpt : thisSide a.tree c nd₁ = thisSide a.tree c nd₂ :=
              Prod.ext ((thisSide_branch a.tree ha).trans (thisSide_branch a.tree hb).symm) heq
            unfold thisSide at hpt
            split_ifs at hpt with s1 s2 s2
            · exact congrArg Prod.fst (@a.tree.bubbleNode_injective (nd₁, 0) (nd₂, 0) hpt)
            · exact absurd (congrArg Prod.snd (@a.tree.bubbleNode_injective (nd₁, 0) (nd₂, 1) hpt)) (by dsimp; decide)
            · exact absurd (congrArg Prod.snd (@a.tree.bubbleNode_injective (nd₁, 1) (nd₂, 0) hpt)) (by dsimp; decide)
            · exact congrArg Prod.fst (@a.tree.bubbleNode_injective (nd₁, 1) (nd₂, 1) hpt)
          let p₁ := (thisSide a.tree c nd₁).2
          let p₂ := (thisSide a.tree c nd₂).2
          let p₃ := (thisSide a.tree c nd₃).2
          have hp12 : p₁ ≠ p₂ := fun h => h12 (hthis_inj hnd₁ hnd₂ h)
          have hp23 : p₂ ≠ p₃ := fun h => h23 (hthis_inj hnd₂ hnd₃ h)
          have hp13 : p₁ ≠ p₃ := fun h => h13 (hthis_inj hnd₁ hnd₃ h)
          let eval3 : {g : AN.RiemannSphere ≃ AN.RiemannSphere // P_c c g} →
              pts × pts × pts := fun g =>
            let h1 := (g.2.2.2.2 hmain).2 nd₁ hnd₁
            let h2 := (g.2.2.2.2 hmain).2 nd₂ hnd₂
            let h3 := (g.2.2.2.2 hmain).2 nd₃ hnd₃
            (⟨g.1 p₁, Finset.mem_image.mpr ⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.symm⟩⟩,
             ⟨g.1 p₂, Finset.mem_image.mpr ⟨h2.choose, h2.choose_spec.1, h2.choose_spec.2.symm⟩⟩,
             ⟨g.1 p₃, Finset.mem_image.mpr ⟨h3.choose, h3.choose_spec.1, h3.choose_spec.2.symm⟩⟩)
          have heval3_inj : Function.Injective eval3 := by
            intro g₁ g₂ h
            have he1 : g₁.1 p₁ = g₂.1 p₁ := congrArg (fun x => x.1.1) h
            have he2 : g₁.1 p₂ = g₂.1 p₂ := congrArg (fun x => x.2.1.1) h
            have he3 : g₁.1 p₃ = g₂.1 p₃ := congrArg (fun x => x.2.2.1) h
            let d₁ := mdifferentiable_to_diffeomorph_omega g₁.1 g₁.2.1 g₁.2.2.1
            let d₂ := mdifferentiable_to_diffeomorph_omega g₂.1 g₂.2.1 g₂.2.2.1
            let ψ := d₁.trans d₂.symm
            have hfix1 : ψ p₁ = p₁ := by show g₂.1.symm (g₁.1 p₁) = p₁; rw [he1, g₂.1.symm_apply_apply]
            have hfix2 : ψ p₂ = p₂ := by show g₂.1.symm (g₁.1 p₂) = p₂; rw [he2, g₂.1.symm_apply_apply]
            have hfix3 : ψ p₃ = p₃ := by show g₂.1.symm (g₁.1 p₃) = p₃; rw [he3, g₂.1.symm_apply_apply]
            apply Subtype.ext; apply Equiv.ext; intro z
            have hz := riemannSphere_aut_fix_three ψ p₁ p₂ p₃ hp12 hp23 hp13 hfix1 hfix2 hfix3 z
            exact (g₂.1.symm_apply_eq.mp hz)
          haveI : Finite pts := Finite.of_fintype pts
          exact @Finite.of_injective _ (pts × pts × pts) inferInstance eval3 heval3_inj
    -- Map `{φ : Aut a // φ.branch = b_perm}` injectively into `∀ c, {g // P_c c g}`.
    let toProd : {φ : FloerTrajectory.Aut a // φ.branch = b_perm} →
        (∀ c : a.tree.Branch, {g : AN.RiemannSphere ≃ AN.RiemannSphere // P_c c g}) := fun φ c =>
      ⟨(φ.1.mob c).trans (φ₀.mob c).symm, by
        refine ⟨(φ₀.mob_symm_holomorphic c).comp (φ.1.mob_holomorphic c),
                (φ.1.mob_symm_holomorphic c).comp (φ₀.mob_holomorphic c), ?_, ?_⟩
        · intro i hci
          subst hci
          rw [mob_main_eq_refl_of_shift_zero a φ.1 i (hshift_zero φ.1 i),
              mob_main_eq_refl_of_shift_zero a φ₀ i (hshift_zero φ₀ i)]
          rfl
        · intro hcb
          have hdom : AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c = Set.univ := by
            unfold AN.cylinderDomain; rw [if_neg hcb]
          refine ⟨fun z => ?_, fun nd hnd => ?_⟩
          · have h1 := φ.1.map_eq (a.tree.pieceOf c) c rfl z (hdom.symm ▸ trivial)
            have h2 := φ₀.map_eq (a.tree.pieceOf c) c rfl ((φ₀.mob c).symm (φ.1.mob c z)) (hdom.symm ▸ trivial)
            rw [φ.2] at h1; rw [hφ₀] at h2
            rw [(φ₀.mob c).apply_symm_apply] at h2
            exact h2.symm.trans h1
          · obtain ⟨nd₁, hnd₁, heq₁⟩ := hmob_inc φ.1 c hcb nd hnd
            have hbr_eq : φ.1.branch = φ₀.branch := φ.2.trans hφ₀.symm
            rw [hbr_eq] at hnd₁ heq₁
            obtain ⟨nd₂, hnd₂, heq₂⟩ := hmob_inc_symm φ₀ c hcb nd₁ hnd₁
            refine ⟨nd₂, hnd₂, ?_⟩
            show (φ₀.mob c).symm (φ.1.mob c (thisSide a.tree c nd).2) = (thisSide a.tree c nd₂).2
            rw [heq₁, heq₂]⟩
    have htoProd_inj : Function.Injective toProd := by
      intro φ₁ φ₂ h
      apply Subtype.ext
      have hbr : φ₁.1.branch = φ₂.1.branch := φ₁.2.trans φ₂.2.symm
      have hsh : φ₁.1.shift = φ₂.1.shift := funext fun i =>
        (hshift_zero φ₁.1 i).trans (hshift_zero φ₂.1 i).symm
      have hmob : φ₁.1.mob = φ₂.1.mob := funext fun c => by
        have hc := congrArg (fun f => (f c).1) h
        apply Equiv.ext; intro z
        have hz := congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e z) hc
        exact (φ₀.mob c).symm.injective hz
      cases φ₁ with | mk f₁ hf₁ =>
      cases φ₂ with | mk f₂ hf₂ =>
      cases f₁; cases f₂
      simp only at hbr hsh hmob
      subst hbr; subst hsh; subst hmob
      rfl
    exact Finite.of_injective toProd htoProd_inj
  · rw [not_nonempty_iff] at hne
    exact Finite.of_subsingleton

end ForwardStability

section ConverseInstability

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

omit [FiniteDimensional ℝ E] in
/-- A Floer trajectory containing a constant bubble sphere with `≤ 2` incident bubble nodes is NOT
stable. -/
theorem not_isStable_of_const_unstable_bubble {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (c₀ : a.tree.Branch) (hcb : c₀ ≠ a.tree.main (a.tree.pieceOf c₀))
    (hcard : (incidentNodes a.tree c₀).card ≤ 2)
    (hconst : ∀ x y : AN.RiemannSphere,
      a.building.map (a.tree.pieceOf c₀) c₀ x = a.building.map (a.tree.pieceOf c₀) c₀ y) :
    ¬ a.IsStable := by
  classical
  let P : Set AN.RiemannSphere :=
    ((incidentNodes a.tree c₀).image fun nd => (thisSide a.tree c₀ nd).2 : Set AN.RiemannSphere)
  have hP_fin : P.Finite := Finset.finite_toSet _
  have hP_card : P.ncard ≤ 2 := by
    rw [Set.ncard_coe_Finset]
    exact Finset.card_image_le.trans hcard
  obtain ⟨p, q, hpq, hP_sub⟩ := exists_pair P hP_fin hP_card
  obtain ⟨ψ, hψp, hψq⟩ := exists_normalize p q hpq
  let M : {r : ℝ // 0 < r} → AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
    fun r => (ψ.trans (scaleDiffeo (r.1 : ℂ) (Complex.ofReal_ne_zero.mpr r.2.ne'))).trans ψ.symm
  have hM_fix : ∀ (r : {r : ℝ // 0 < r}) (x : AN.RiemannSphere), x ∈ P → M r x = x := by
    intro r x hx
    rcases hP_sub hx with hx | hx
    · rw [hx]
      show ψ.symm (scaleDiffeo (r.1 : ℂ) (Complex.ofReal_ne_zero.mpr r.2.ne') (ψ p)) = p
      rw [hψp]
      show ψ.symm OnePoint.infty = p
      rw [← hψp, ψ.symm_apply_apply]
    · rw [hx]
      show ψ.symm (scaleDiffeo (r.1 : ℂ) (Complex.ofReal_ne_zero.mpr r.2.ne') (ψ q)) = q
      rw [hψq]
      show ψ.symm (OnePoint.some ((r.1 : ℂ) * 0)) = q
      rw [mul_zero, ← hψq, ψ.symm_apply_apply]
  have hM_inj : Function.Injective (fun r : {r : ℝ // 0 < r} => (M r).toEquiv) := by
    intro r₁ r₂ h
    have h1 := congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e (ψ.symm (OnePoint.some 1))) h
    dsimp only [M] at h1
    change ψ.symm (scaleDiffeo (r₁.1 : ℂ) (Complex.ofReal_ne_zero.mpr r₁.2.ne') (ψ (ψ.symm (OnePoint.some 1)))) =
      ψ.symm (scaleDiffeo (r₂.1 : ℂ) (Complex.ofReal_ne_zero.mpr r₂.2.ne') (ψ (ψ.symm (OnePoint.some 1)))) at h1
    rw [ψ.apply_symm_apply] at h1
    have h2 := ψ.symm.injective h1
    change OnePoint.some ((r₁.1 : ℂ) * 1) = OnePoint.some ((r₂.1 : ℂ) * 1) at h2
    rw [mul_one, mul_one] at h2
    exact Subtype.ext (Complex.ofReal_injective (OnePoint.coe_injective h2))
  have hnot_main : ∀ i : Fin k, c₀ ≠ a.tree.main i := fun i h =>
    hcb (by rw [h, a.tree.main_piece])
  let mkAut : {r : ℝ // 0 < r} → FloerTrajectory.Aut a := fun r =>
    let mob : a.tree.Branch → AN.RiemannSphere ≃ AN.RiemannSphere :=
      fun c => if c = c₀ then (M r).toEquiv else Equiv.refl _
    have hpre_glue : ∀ x y : a.tree.Preimage, a.tree.GlueRel x y →
        preimageMap (Equiv.refl _) mob x = x ∧ preimageMap (Equiv.refl _) mob y = y := by
      intro x y hrel
      rcases hrel with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · constructor
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob]
          split_ifs with h
          · have hnd : nd ∈ incidentNodes a.tree c₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
            have hmem : (a.tree.bubbleNode nd 0).2 ∈ P := by
              refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨nd, hnd, ?_⟩)
              unfold thisSide; rw [if_pos h]
            exact hM_fix r _ hmem
          · rfl
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob]
          split_ifs with h
          · have hnd : nd ∈ incidentNodes a.tree c₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩
            have h0ne : (a.tree.bubbleNode nd 0).1 ≠ c₀ := h ▸ bubbleNode_sides_ne a.tree nd
            have hmem : (a.tree.bubbleNode nd 1).2 ∈ P := by
              refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨nd, hnd, ?_⟩)
              unfold thisSide; rw [if_neg h0ne]
            exact hM_fix r _ hmem
          · rfl
      · constructor
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob, AN.FloerCylinderTree.posPoint]
          rw [if_neg (hnot_main i).symm]; rfl
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob, AN.FloerCylinderTree.negPoint]
          rw [if_neg (hnot_main ⟨i.val + 1, hi⟩).symm]; rfl
    { branch := Equiv.refl _
      mob := mob
      shift := fun _ => 0
      piece_eq := fun _ => rfl
      main_eq := fun _ => rfl
      mob_holomorphic := fun c => by
        dsimp only [mob]; split_ifs
        · exact (M r).contMDiff.mdifferentiable (by simp)
        · exact mdifferentiable_id
      mob_symm_holomorphic := fun c => by
        dsimp only [mob]; split_ifs
        · exact (M r).symm.contMDiff.mdifferentiable (by simp)
        · exact mdifferentiable_id
      negEnd_eq := fun i => by dsimp only [mob]; rw [if_neg (hnot_main i).symm]; rfl
      posEnd_eq := fun i => by dsimp only [mob]; rw [if_neg (hnot_main i).symm]; rfl
      glue := fun x y h => by
        have hfix : preimageMap (Equiv.refl _) mob x = x ∧ preimageMap (Equiv.refl _) mob y = y := by
          first
            | exact hpre_glue x y h
            | exact Or.elim h (hpre_glue x y) (fun h => (hpre_glue y x h).symm)
        rw [hfix.1, hfix.2]; exact h
      glue_symm := fun x y h => by
        have hinv : ∀ q : a.tree.Preimage,
            (∃ q', a.tree.GlueRel q q' ∨ a.tree.GlueRel q' q) → preimageMap (Equiv.refl _) mob q = q := by
          intro q ⟨q', hq⟩
          rcases hq with h1 | h1
          · exact (hpre_glue q q' h1).1
          · exact (hpre_glue q' q h1).2
        have hx : preimageMap (Equiv.refl _) mob x = x := by
          have h1 : preimageMap (Equiv.refl _) mob (preimageMap (Equiv.refl _) mob x)
              = preimageMap (Equiv.refl _) mob x := by
            first
              | exact hinv (preimageMap (Equiv.refl _) mob x) ⟨_, Or.inl h⟩
              | exact hinv (preimageMap (Equiv.refl _) mob x) ⟨_, h⟩
          have hbij : Function.Bijective (preimageMap (Equiv.refl _) mob) := by
            refine ⟨fun u v huv => ?_, fun u => ⟨(u.1, (mob u.1).symm u.2), Prod.ext rfl ((mob u.1).apply_symm_apply u.2)⟩⟩
            have h1' : u.1 = v.1 := by simpa [preimageMap] using congrArg Prod.fst huv
            have h2' := congrArg Prod.snd huv; dsimp only [preimageMap] at h2'
            refine Prod.ext h1' ?_
            rw [h1'] at h2'; exact (mob v.1).injective h2'
          exact hbij.1 h1
        have hy : preimageMap (Equiv.refl _) mob y = y := by
          have h1 : preimageMap (Equiv.refl _) mob (preimageMap (Equiv.refl _) mob y)
              = preimageMap (Equiv.refl _) mob y := by
            first
              | exact hinv (preimageMap (Equiv.refl _) mob y) ⟨_, Or.inr h⟩
              | exact hinv (preimageMap (Equiv.refl _) mob y) ⟨_, Or.symm h⟩
          have hbij : Function.Bijective (preimageMap (Equiv.refl _) mob) := by
            refine ⟨fun u v huv => ?_, fun u => ⟨(u.1, (mob u.1).symm u.2), Prod.ext rfl ((mob u.1).apply_symm_apply u.2)⟩⟩
            have h1' : u.1 = v.1 := by simpa [preimageMap] using congrArg Prod.fst huv
            have h2' := congrArg Prod.snd huv; dsimp only [preimageMap] at h2'
            refine Prod.ext h1' ?_
            rw [h1'] at h2'; exact (mob v.1).injective h2'
          exact hbij.1 h1
        rwa [hx, hy] at h
      cylinder_eq := fun i c hci x _ => by
        dsimp only [Equiv.refl_apply, mob]
        rw [add_zero]
        split_ifs with hc
        · subst c
          exact Prod.ext (congrArg Prod.fst (cylinder_const_on_bubble a.tree i c₀ hci (hnot_main i) _ _))
            (congrArg Prod.snd (cylinder_const_on_bubble a.tree i c₀ hci (hnot_main i) _ _))
        · rfl
      line_rel := fun _ _ => by simp
      vertex_rel := fun _ => rfl
      map_eq := fun i c hci x _ => by
        dsimp only [Equiv.refl_apply, mob]
        split_ifs with hc
        · subst c; subst hci; exact hconst _ _
        · rfl
      orbit_rel := fun _ => HEq.rfl }
  have hmk_inj : Function.Injective mkAut := by
    intro r₁ r₂ h
    apply hM_inj
    have hmob := congrFun (congrArg (fun φ : FloerTrajectory.Aut a => φ.mob) h) c₀
    simpa [mkAut] using hmob
  intro hstab
  haveI : Finite (FloerTrajectory.Aut a) := hstab
  haveI : Finite {r : ℝ // 0 < r} := Finite.of_injective mkAut hmk_inj
  haveI : Infinite {r : ℝ // 0 < r} :=
    Infinite.of_injective (fun m : ℕ => (⟨(m : ℝ) + 1, by positivity⟩ : {r : ℝ // 0 < r}))
      (fun a₁ a₂ h => by
        have h1 : (a₁ : ℝ) + 1 = (a₂ : ℝ) + 1 := congrArg Subtype.val h
        exact Nat.cast_injective (add_right_cancel h1))
  exact not_finite {r : ℝ // 0 < r}

/-- Auxiliary complex-analysis fact: an entire bijection `f : ℂ → ℂ` with `f 0 = 0` whose
inversion `h(w) = (f w⁻¹)⁻¹` (`h 0 = 0`) is differentiable at `0` is linear (`f w = c * w`). -/
private theorem entire_bijective_zero_linear (f : ℂ → ℂ)
    (hf_diff : Differentiable ℂ f) (hf0 : f 0 = 0) (hf_inj : Function.Injective f)
    (hh_diff : DifferentiableAt ℂ (fun w : ℂ => if w = 0 then (0 : ℂ) else (f w⁻¹)⁻¹) 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ w : ℂ, f w = c * w := by
  let h : ℂ → ℂ := fun w => if w = 0 then 0 else (f w⁻¹)⁻¹
  have hh0 : h 0 = 0 := if_pos rfl
  have hf_ne : ∀ w : ℂ, w ≠ 0 → f w ≠ 0 := fun w hw h0 => hw (hf_inj (h0.trans hf0.symm))
  -- `h` is differentiable on a ball around `0`, hence analytic at `0`, and `h w ≠ 0` for `w ≠ 0`.
  have h_an : AnalyticAt ℂ h 0 := by
    have hopen : ∀ᶠ w in 𝓝 (0 : ℂ), DifferentiableAt ℂ h w := by
      filter_upwards [Filter.univ_mem] with w _
      by_cases hw : w = 0
      · subst hw; exact hh_diff
      · have hev : h =ᶠ[𝓝 w] fun u => (f u⁻¹)⁻¹ := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu
          exact if_neg hu
        exact ((hf_diff (w⁻¹)).comp w (differentiableAt_inv hw) |>.inv
          (hf_ne w⁻¹ (inv_ne_zero hw))).congr_of_eventuallyEq hev
    obtain ⟨s, hs_nhds, hs_diff⟩ := Filter.eventually_iff_exists_mem.mp hopen
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
    have hdiff_on : DifferentiableOn ℂ h (Metric.ball 0 r) :=
      fun w hw => (hs_diff w (hr_sub hw)).differentiableWithinAt
    exact (hdiff_on.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr_pos)
  have h_not_zero : ¬ (h =ᶠ[𝓝 0] 0) := by
    intro h0
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp h0
    have hw_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hmem : dist ((r / 2 : ℝ) : ℂ) 0 < r := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith only [hr_pos]
    have hval := hr_sub hmem
    simp only [h, if_neg hw_ne, Pi.zero_apply] at hval
    exact inv_ne_zero (hf_ne _ (inv_ne_zero hw_ne)) hval
  obtain ⟨d, g, hg_an, hg0, hg_eq⟩ := h_an.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_not_zero
  -- Prove by induction on `d` that if `F : ℂ → ℂ` is entire and `F z / z^d → L` as `z → ∞`,
  -- then `F` is a polynomial of degree `≤ d`.
  have hpoly_of_tendsto : ∀ (m : ℕ) (F : ℂ → ℂ), Differentiable ℂ F →
      (∃ L : ℂ, Tendsto (fun z : ℂ => F z / z ^ m) (cocompact ℂ) (𝓝 L)) →
      ∃ p : Polynomial ℂ, ∀ z : ℂ, F z = p.eval z := by
    intro m
    induction m with
    | zero =>
      intro F hF ⟨L, hL⟩
      have hL' : Tendsto F (cocompact ℂ) (𝓝 L) := hL.congr fun z => by rw [pow_zero, div_one]
      obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp (hL' (Metric.ball_mem_nhds L zero_lt_one))
      obtain ⟨C, hC⟩ := (hKcomp.image hF.continuous).isBounded.subset_closedBall L
      have hbdd : Bornology.IsBounded (Set.range F) := by
        rw [Metric.isBounded_iff_subset_closedBall L]
        refine ⟨max C 1, ?_⟩
        rintro _ ⟨z, rfl⟩
        by_cases hz : z ∈ K
        · exact Metric.closedBall_subset_closedBall (le_max_left C 1) (hC ⟨z, hz, rfl⟩)
        · have h1 : dist (F z) L < 1 := hKsub hz
          exact Metric.mem_closedBall.mpr (le_trans h1.le (le_max_right C 1))
      have hF_const : ∀ z : ℂ, F z = F 0 := fun z => hF.apply_eq_apply_of_bounded hbdd z 0
      haveI : (cocompact ℂ).NeBot := by
        rw [← Metric.cobounded_eq_cocompact]; exact NormedSpace.cobounded_neBot ℂ ℂ
      have hcL : F 0 = L := by
        have hconst : Tendsto F (cocompact ℂ) (𝓝 (F 0)) := by
          have : F = fun _ => F 0 := funext hF_const
          rw [this]; exact tendsto_const_nhds
        exact tendsto_nhds_unique hconst hL'
      refine ⟨Polynomial.C L, fun z => ?_⟩
      simp [hF_const z, hcL]
    | succ m ih =>
      intro F hF ⟨L, hL⟩
      have hne0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
        rw [← Metric.cobounded_eq_cocompact]
        filter_upwards [Bornology.isBounded_singleton (x := (0 : ℂ))] with z hz; exact hz
      have hinv0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
        rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
      have hF0_zero : Tendsto (fun z : ℂ => F 0 / z ^ (m + 1)) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
        have h1 : Tendsto (fun z : ℂ => F 0 * (z⁻¹) ^ (m + 1)) (cocompact ℂ) (𝓝 (F 0 * 0 ^ (m + 1))) :=
          tendsto_const_nhds.mul (hinv0.pow (m + 1))
        rw [zero_pow (Nat.succ_ne_zero m), mul_zero] at h1
        exact h1.congr fun z => by rw [div_eq_mul_inv, inv_pow]
      have hdslope_lim : Tendsto (fun z : ℂ => dslope F 0 z / z ^ m) (cocompact ℂ) (𝓝 L) := by
        have hsub := hL.sub hF0_zero
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [hne0] with z hz
        rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_div, ← pow_succ', sub_div]
      have hdslope_diff : Differentiable ℂ (dslope F 0) :=
        differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
      obtain ⟨q, hq⟩ := ih (dslope F 0) hdslope_diff ⟨L, hdslope_lim⟩
      refine ⟨Polynomial.X * q + Polynomial.C (F 0), fun z => ?_⟩
      have hkey := sub_smul_dslope F 0 z
      rw [sub_zero, smul_eq_mul, hq z] at hkey
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination hkey.symm
  -- Show `f z / z^d → (g 0)⁻¹` as `z → ∞`.
  have hlim_f : Tendsto (fun z : ℂ => f z / z ^ d) (cocompact ℂ) (𝓝 (g 0)⁻¹) := by
    have hne0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
      rw [← Metric.cobounded_eq_cocompact]
      filter_upwards [Bornology.isBounded_singleton (x := (0 : ℂ))] with z hz; exact hz
    have hinv0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 (0 : ℂ)) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    have hg_tend : Tendsto (fun z : ℂ => (g z⁻¹)⁻¹) (cocompact ℂ) (𝓝 (g 0)⁻¹) :=
      (hg_an.continuousAt.tendsto.comp hinv0).inv₀ hg0
    refine hg_tend.congr' ?_
    filter_upwards [hne0, hinv0.eventually hg_eq] with z hz hgz
    have hinv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz
    have h1 : (f z)⁻¹ = (z⁻¹) ^ d * g z⁻¹ := by
      have := hgz
      simp only [h, if_neg hinv_ne, inv_inv, smul_eq_mul, sub_zero] at this
      exact this
    have hg_ne : g z⁻¹ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; exact inv_ne_zero (hf_ne z hz) h1
    have h2 : f z = z ^ d * (g z⁻¹)⁻¹ := by
      have := congrArg Inv.inv h1
      rw [inv_inv, mul_inv, inv_pow, inv_inv] at this
      exact this
    rw [h2, mul_div_cancel_left₀ _ (pow_ne_zero d hz)]
  obtain ⟨p, hp⟩ := hpoly_of_tendsto d f hf_diff ⟨(g 0)⁻¹, hlim_f⟩
  -- Since `p.eval 0 = 0` and `p.eval w ≠ 0` for `w ≠ 0`, `p = C c * X ^ m` for some `c ≠ 0, m ≥ 1`.
  have hp_ne : p ≠ 0 := by
    intro h0; have := hf_ne 1 one_ne_zero; rw [hp 1, h0, Polynomial.eval_zero] at this; exact this rfl
  have hpow : ∀ (k : ℕ) (q : Polynomial ℂ), q.natDegree = k →
      q ≠ 0 → (∀ w : ℂ, w ≠ 0 → q.eval w ≠ 0) →
      ∃ (c : ℂ) (m : ℕ), c ≠ 0 ∧ q = Polynomial.C c * Polynomial.X ^ m := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hd hq_ne hq_roots
      by_cases hk0 : k = 0
      · have hqC := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hk0)
        refine ⟨q.coeff 0, 0, ?_, by simpa using hqC⟩
        intro hc0; apply hq_ne; rw [hqC, hc0, map_zero]
      · have hdeg_pos : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (ne_of_gt hdeg_pos)
        have hr0 : r = 0 := by_contra fun hne => hq_roots r hne hr
        subst hr0
        have hdvd : Polynomial.X ∣ q := by simpa using Polynomial.dvd_iff_isRoot.mpr hr
        obtain ⟨q', hq'⟩ := hdvd
        have hq'_ne : q' ≠ 0 := fun h0 => hq_ne (by rw [hq', h0, mul_zero])
        have hq'_deg : q'.natDegree < k := by
          have := Polynomial.natDegree_X_mul hq'_ne
          rw [← hq', hd] at this; omega
        have hq'_roots : ∀ w : ℂ, w ≠ 0 → q'.eval w ≠ 0 := fun w hw h0 =>
          hq_roots w hw (by rw [hq', Polynomial.eval_mul, h0, mul_zero])
        obtain ⟨c, m, hc, hq'_eq⟩ := ih q'.natDegree hq'_deg q' rfl hq'_ne hq'_roots
        refine ⟨c, m + 1, hc, ?_⟩
        rw [hq', hq'_eq, pow_succ]; ring
  obtain ⟨c, m, hc_ne, hp_eq⟩ := hpow p.natDegree p rfl hp_ne (fun w hw => (hp w).symm ▸ hf_ne w hw)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 := hf0
    rw [hp 0, hp_eq, hm_eq, pow_zero, mul_one, Polynomial.eval_C] at h0
    exact hc_ne h0
  have hm_eq1 : m = 1 := by
    by_contra hm_ne
    have hm2 : 2 ≤ m := by omega
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    have hζ_pow : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hm_ne_c]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmk : (k : ℂ) * (m : ℂ) = 1 := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) / (m : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        have h3 := congrArg (· * (m : ℂ)) h2
        dsimp only at h3
        rw [div_mul_cancel₀ _ hm_ne_c] at h3
        have h4 : (2 * Real.pi * Complex.I : ℂ) * 1 = (2 * Real.pi * Complex.I) * ((k : ℂ) * (m : ℂ)) := by
          linear_combination h3
        exact (mul_left_cancel₀ hpi h4).symm
      have hmk_int : (k : ℤ) * (m : ℤ) = 1 := by exact_mod_cast hmk
      have habs : (k * (m : ℤ)).natAbs = 1 := congrArg Int.natAbs hmk_int
      rw [Int.natAbs_mul, Int.natAbs_ofNat] at habs
      have hdvd : m ∣ 1 := ⟨k.natAbs, by linarith only [habs]⟩
      have := Nat.le_of_dvd Nat.zero_lt_one hdvd
      omega
    have hf_eq : f ζ = f 1 := by
      rw [hp ζ, hp 1, hp_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, hζ_pow, one_pow]
    exact hζ_ne (hf_inj hf_eq)
  refine ⟨c, hc_ne, fun w => ?_⟩
  rw [hp w, hp_eq, hm_eq1, pow_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

omit [FiniteDimensional ℝ E] in
/-- A Floer trajectory containing a trivial piece (constant Morse vertices, `s`-independent
`mainCylinderMap`, and no bubble branches on that piece) is NOT stable. -/
theorem not_isStable_of_trivial_piece {k : ℕ} (a : FloerTrajectory σ γm γp k) (i₀ : Fin k)
    (hv : a.line.vertex i₀.castSucc = a.line.vertex i₀.succ)
    (hs : ∀ t s₁ s₂,
      a.tree.mainCylinderMap a.building.map i₀ (t, s₁) =
        a.tree.mainCylinderMap a.building.map i₀ (t, s₂))
    (hnobub : ∀ c : a.tree.Branch, a.tree.pieceOf c = i₀ → c = a.tree.main i₀) :
    ¬ a.IsStable := by
  classical
  let c₀ := a.tree.main i₀
  obtain ⟨ψ, hψ_pos, hψ_neg⟩ := exists_normalize (a.tree.posEnd i₀) (a.tree.negEnd i₀)
    (a.tree.negEnd_ne_posEnd i₀).symm
  -- Pull `cylinder.coord` back to `ℂ` via `ψ.symm`: `f 0 = 0`, `f w = (cylinder (ψ.symm w)).coord`.
  let f : ℂ → ℂ := fun w =>
    if w = 0 then 0 else (a.tree.cylinder i₀ c₀ (ψ.symm (OnePoint.some w))).coord
  have hψ_ends : ∀ w : ℂ, w ≠ 0 →
      ψ.symm (OnePoint.some w) ≠ a.tree.negEnd i₀ ∧
      ψ.symm (OnePoint.some w) ≠ a.tree.posEnd i₀ := by
    intro w hw
    constructor <;> intro h
    · have h1 := congrArg ψ h
      rw [ψ.apply_symm_apply, hψ_neg] at h1
      exact hw (OnePoint.coe_injective h1)
    · have h1 := congrArg ψ h
      rw [ψ.apply_symm_apply, hψ_pos] at h1
      exact OnePoint.coe_ne_infty w h1
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ h
    by_cases h1 : w₁ = 0 <;> by_cases h2 : w₂ = 0
    · exact h1.trans h2.symm
    · simp only [f, if_pos h1, if_neg h2] at h
      exact absurd h.symm (AN.Cylinder.coord_ne_zero _)
    · simp only [f, if_neg h1, if_pos h2] at h
      exact absurd h (AN.Cylinder.coord_ne_zero _)
    · simp only [f, if_neg h1, if_neg h2] at h
      have hcyl := AN.Cylinder.coord_injective h
      have hme := (a.tree.mainEquiv i₀).injective (a₁ := ⟨ψ.symm (OnePoint.some w₁), hψ_ends w₁ h1⟩)
        (a₂ := ⟨ψ.symm (OnePoint.some w₂), hψ_ends w₂ h2⟩) hcyl
      exact OnePoint.coe_injective (ψ.symm.injective (congrArg Subtype.val hme))
  have hf_diff_compl : DifferentiableOn ℂ f {(0 : ℂ)}ᶜ := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    have hdom_open : IsOpen (AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i₀ c₀) := by
      unfold AN.cylinderDomain; rw [if_pos rfl]
      exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hmem_dom : ψ.symm (OnePoint.some w) ∈
        AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i₀ c₀ := by
      unfold AN.cylinderDomain; rw [if_pos rfl]
      rintro (h | h)
      · exact (hψ_ends w hw0).1 h
      · exact (hψ_ends w hw0).2 h
    have hc1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun x : AN.RiemannSphere => (a.tree.cylinder i₀ c₀ x).coord) (ψ.symm (OnePoint.some w)) :=
      ((a.tree.cylinder_holomorphic i₀ c₀ (a.tree.main_piece i₀)) _ hmem_dom).mdifferentiableAt
        (hdom_open.mem_nhds hmem_dom)
    have hc2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun u : ℂ => ψ.symm (OnePoint.some u)) w := by
      have hcoe : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (OnePoint.some : ℂ → AN.RiemannSphere) w := by
        have hch := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := 1)
          (x := (OnePoint.some 0 : AN.RiemannSphere))).mdifferentiableOn le_rfl
        have hchart : chartAt ℂ (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
          show (if (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = OnePoint.infty then
            AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
          rw [if_neg (OnePoint.coe_ne_infty 0)]
        rw [hchart] at hch
        have hw_tgt : w ∈ AN.RiemannSphere.chart0.target := trivial
        exact (hch w hw_tgt).mdifferentiableAt (AN.RiemannSphere.chart0.open_target.mem_nhds hw_tgt)
      exact (ψ.symm.contMDiff.mdifferentiable (by simp) _).comp w hcoe
    have hcomp : DifferentiableAt ℂ
        (fun u : ℂ => (a.tree.cylinder i₀ c₀ (ψ.symm (OnePoint.some u))).coord) w :=
      mdifferentiableAt_iff_differentiableAt.mp (hc1.comp w hc2)
    have hev : f =ᶠ[𝓝 w] fun u => (a.tree.cylinder i₀ c₀ (ψ.symm (OnePoint.some u))).coord := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with u hu
      exact if_neg hu
    exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt
  have hf_cont0 : ContinuousAt f 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hneg_lim : Tendsto (fun x : AN.RiemannSphere => (a.tree.cylinder i₀ c₀ x).2)
        (𝓝[≠] (a.tree.negEnd i₀)) atBot := a.tree.cylinder_tendsto_neg i₀
    have hψ_lim : Tendsto (fun w : ℂ => ψ.symm (OnePoint.some w)) (𝓝[≠] (0 : ℂ))
        (𝓝[≠] (a.tree.negEnd i₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun w : ℂ => ψ.symm (OnePoint.some w)) (𝓝 (0 : ℂ))
            (𝓝 (ψ.symm (OnePoint.some 0))) :=
          (ψ.symm.continuous.comp OnePoint.continuous_coe).continuousAt.tendsto
        have h2 : ψ.symm (OnePoint.some 0) = a.tree.negEnd i₀ := by rw [← hψ_neg, ψ.symm_apply_apply]
        rw [h2] at h1; exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hψ_ends w hw).1
    have hexp_lim : Tendsto (fun w : ℂ => Real.exp (a.tree.cylinder i₀ c₀ (ψ.symm (OnePoint.some w))).2)
        (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hneg_lim.comp hψ_lim)
    have hball := hexp_lim (Metric.ball_mem_nhds 0 hε)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hball
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hball
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simpa using hε
    · have hmem := hδ_sub ⟨hw, hw0⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hmem
      simp only [f, if_neg hw0, if_pos rfl, dist_zero_right, AN.Cylinder.norm_coord]
      exact hmem
  have hf_diff : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ))
      univ_mem).mp ⟨hf_diff_compl.mono (fun w hw => hw.2), hf_cont0⟩
  -- Check differentiability of `h(w) = (f w⁻¹)⁻¹` at `0` using removable singularity!
  let h : ℂ → ℂ := fun w => if w = 0 then 0 else (f w⁻¹)⁻¹
  have hh_diff_compl : DifferentiableOn ℂ h {(0 : ℂ)}ᶜ := by
    intro w hw
    have hw0 : w ≠ 0 := hw
    have hev : h =ᶠ[𝓝 w] fun u => (f u⁻¹)⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with u hu
      exact if_neg hu
    have hf_ne : f w⁻¹ ≠ 0 := fun h0 => inv_ne_zero hw0 (hf_inj (h0.trans (if_pos rfl).symm))
    exact (((hf_diff w⁻¹).comp w (differentiableAt_inv hw0)).inv hf_ne
      |>.congr_of_eventuallyEq hev).differentiableWithinAt
  have hh_cont0 : ContinuousAt h 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hpos_lim : Tendsto (fun x : AN.RiemannSphere => (a.tree.cylinder i₀ c₀ x).2)
        (𝓝[≠] (a.tree.posEnd i₀)) atTop := a.tree.cylinder_tendsto_pos i₀
    have hψ_lim : Tendsto (fun w : ℂ => ψ.symm (OnePoint.some w⁻¹)) (𝓝[≠] (0 : ℂ))
        (𝓝[≠] (a.tree.posEnd i₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hinv_cob : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsWithin_ne_zero
        have h1 : Tendsto (fun w : ℂ => ψ.symm (OnePoint.some w⁻¹)) (𝓝[≠] (0 : ℂ))
            (𝓝 (ψ.symm OnePoint.infty)) :=
          (ψ.symm.continuous.tendsto OnePoint.infty).comp (OnePoint.tendsto_coe_infty.comp hinv_cob)
        have h2 : ψ.symm OnePoint.infty = a.tree.posEnd i₀ := by rw [← hψ_pos, ψ.symm_apply_apply]
        rwa [h2] at h1
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hψ_ends w⁻¹ (inv_ne_zero hw)).2
    have hexp_lim : Tendsto (fun w : ℂ => (Real.exp (a.tree.cylinder i₀ c₀ (ψ.symm (OnePoint.some w⁻¹))).2)⁻¹)
        (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).comp (hpos_lim.comp hψ_lim)
    have hball := hexp_lim (Metric.ball_mem_nhds 0 hε)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hball
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hball
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simpa using hε
    · have hmem := hδ_sub ⟨hw, hw0⟩
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hmem
      simp only [h, if_neg hw0, if_pos rfl, dist_zero_right, norm_inv, f, if_neg (inv_ne_zero hw0),
        AN.Cylinder.norm_coord]
      exact hmem
  have hh_diff : DifferentiableAt ℂ h 0 := by
    have h_on : DifferentiableOn ℂ h Set.univ :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ))
        univ_mem).mp ⟨hh_diff_compl.mono (fun w hw => hw.2), hh_cont0⟩
    exact h_on.differentiableAt univ_mem
  obtain ⟨α, hα_ne, hf_lin⟩ := entire_bijective_zero_linear f hf_diff (if_pos rfl) hf_inj hh_diff
  -- Now for EVERY `δ : ℝ`, `M δ := ψ.trans (scaleDiffeo (exp δ)).trans ψ.symm` shifts `s` by `+ δ`!
  let M : ℝ → AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
    fun δ => (ψ.trans (scaleDiffeo (Real.exp δ : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos δ).ne'))).trans ψ.symm
  have hM_cyl : ∀ (δ : ℝ) (x : AN.RiemannSphere),
      x ≠ a.tree.negEnd i₀ → x ≠ a.tree.posEnd i₀ →
      a.tree.cylinder i₀ c₀ (M δ x) = ((a.tree.cylinder i₀ c₀ x).1, (a.tree.cylinder i₀ c₀ x).2 + δ) := by
    intro δ x hx_neg hx_pos
    have hψx_ne_inf : ψ x ≠ OnePoint.infty := fun h => hx_pos (ψ.injective (h.trans hψ_pos.symm))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hψx_ne_inf
    have hw0 : w ≠ 0 := fun h => hx_neg (ψ.injective (hw.symm.trans ((congrArg OnePoint.some h).trans hψ_neg.symm)))
    have hx_eq : x = ψ.symm (OnePoint.some w) := by rw [hw, ψ.symm_apply_apply]
    have hMx_eq : M δ x = ψ.symm (OnePoint.some ((Real.exp δ : ℂ) * w)) := by
      dsimp only [M]
      change ψ.symm (scaleDiffeo (Real.exp δ : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos δ).ne') (ψ x)) = _
      rw [← hw]; rfl
    have hre_ne : (Real.exp δ : ℂ) * w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos δ).ne') hw0
    apply AN.Cylinder.coord_injective
    have h1 : (a.tree.cylinder i₀ c₀ (M δ x)).coord = f ((Real.exp δ : ℂ) * w) := by
      rw [hMx_eq]; simp only [f, if_neg hre_ne]
    have h2 : (a.tree.cylinder i₀ c₀ x).coord = f w := by
      rw [hx_eq]; simp only [f, if_neg hw0]
    rw [h1, hf_lin ((Real.exp δ : ℂ) * w), show α * ((Real.exp δ : ℂ) * w) = (Real.exp δ : ℂ) * (α * w) by ring,
      ← hf_lin w, ← h2]
    unfold AN.Cylinder.coord
    rw [Real.exp_add, Complex.ofReal_mul]
    ring
  have hno_nd : ∀ nd : Fin a.tree.nBubble, ∀ s : Fin 2, (a.tree.bubbleNode nd s).1 ≠ c₀ := by
    intro nd s h
    have hp0 : a.tree.pieceOf (a.tree.bubbleNode nd 0).1 = i₀ := by
      fin_cases s
      · exact (congrArg a.tree.pieceOf h).trans (a.tree.main_piece i₀)
      · exact (a.tree.bubbleNode_piece nd).trans ((congrArg a.tree.pieceOf h).trans (a.tree.main_piece i₀))
    have hp1 : a.tree.pieceOf (a.tree.bubbleNode nd 1).1 = i₀ := (a.tree.bubbleNode_piece nd).symm.trans hp0
    exact bubbleNode_sides_ne a.tree nd ((hnobub _ hp0).trans (hnobub _ hp1).symm)
  let mkAut : ℝ → FloerTrajectory.Aut a := fun δ =>
    let mob : a.tree.Branch → AN.RiemannSphere ≃ AN.RiemannSphere :=
      fun c => if c = c₀ then (M δ).toEquiv else Equiv.refl _
    have hM_neg : M δ (a.tree.negEnd i₀) = a.tree.negEnd i₀ := by
      dsimp only [M]
      change ψ.symm (scaleDiffeo (Real.exp δ : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos δ).ne')
        (ψ (a.tree.negEnd i₀))) = a.tree.negEnd i₀
      rw [hψ_neg]
      change ψ.symm (OnePoint.some ((Real.exp δ : ℂ) * 0)) = a.tree.negEnd i₀
      rw [mul_zero, ← hψ_neg, ψ.symm_apply_apply]
    have hM_pos : M δ (a.tree.posEnd i₀) = a.tree.posEnd i₀ := by
      dsimp only [M]
      change ψ.symm (scaleDiffeo (Real.exp δ : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_pos δ).ne')
        (ψ (a.tree.posEnd i₀))) = a.tree.posEnd i₀
      rw [hψ_pos]
      change ψ.symm OnePoint.infty = a.tree.posEnd i₀
      rw [← hψ_pos, ψ.symm_apply_apply]
    have hpre_glue : ∀ x y : a.tree.Preimage, a.tree.GlueRel x y →
        preimageMap (Equiv.refl _) mob x = x ∧ preimageMap (Equiv.refl _) mob y = y := by
      intro x y hrel
      rcases hrel with ⟨nd, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · constructor
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob]; rw [if_neg (hno_nd nd 0)]; rfl
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob]; rw [if_neg (hno_nd nd 1)]; rfl
      · constructor
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob, AN.FloerCylinderTree.posPoint]
          split_ifs with h
          · have hi0 : i = i₀ := a.tree.main_injective h; subst i; exact hM_pos
          · rfl
        · refine Prod.ext rfl ?_
          dsimp only [preimageMap, Equiv.refl_apply, mob, AN.FloerCylinderTree.negPoint]
          split_ifs with h
          · have hi0 : (⟨i.val + 1, hi⟩ : Fin k) = i₀ := a.tree.main_injective h
            rw [hi0]; exact hM_neg
          · rfl
    { branch := Equiv.refl _
      mob := mob
      shift := fun i => if i = i₀ then δ else 0
      piece_eq := fun _ => rfl
      main_eq := fun _ => rfl
      mob_holomorphic := fun c => by
        dsimp only [mob]; split_ifs
        · exact (M δ).contMDiff.mdifferentiable (by simp)
        · exact mdifferentiable_id
      mob_symm_holomorphic := fun c => by
        dsimp only [mob]; split_ifs
        · exact (M δ).symm.contMDiff.mdifferentiable (by simp)
        · exact mdifferentiable_id
      negEnd_eq := fun i => by
        dsimp only [mob]; split_ifs with h
        · have hi0 : i = i₀ := a.tree.main_injective h; subst i; exact hM_neg
        · rfl
      posEnd_eq := fun i => by
        dsimp only [mob]; split_ifs with h
        · have hi0 : i = i₀ := a.tree.main_injective h; subst i; exact hM_pos
        · rfl
      glue := fun x y h => by
        have hfix : preimageMap (Equiv.refl _) mob x = x ∧ preimageMap (Equiv.refl _) mob y = y := by
          first
            | exact hpre_glue x y h
            | exact Or.elim h (hpre_glue x y) (fun h => (hpre_glue y x h).symm)
        rw [hfix.1, hfix.2]; exact h
      glue_symm := fun x y h => by
        have hbij : Function.Bijective (preimageMap (Equiv.refl _) mob) := by
          refine ⟨fun u v huv => ?_,
            fun u => ⟨(u.1, (mob u.1).symm u.2), Prod.ext rfl ((mob u.1).apply_symm_apply u.2)⟩⟩
          have h1' : u.1 = v.1 := by simpa [preimageMap] using congrArg Prod.fst huv
          have h2' := congrArg Prod.snd huv; dsimp only [preimageMap] at h2'
          refine Prod.ext h1' ?_
          rw [h1'] at h2'; exact (mob v.1).injective h2'
        have hfix : preimageMap (Equiv.refl _) mob (preimageMap (Equiv.refl _) mob x)
              = preimageMap (Equiv.refl _) mob x ∧
            preimageMap (Equiv.refl _) mob (preimageMap (Equiv.refl _) mob y)
              = preimageMap (Equiv.refl _) mob y := by
          first
            | exact hpre_glue _ _ h
            | exact Or.elim h (hpre_glue _ _) (fun h => (hpre_glue _ _ h).symm)
        have hx : preimageMap (Equiv.refl _) mob x = x := hbij.1 hfix.1
        have hy : preimageMap (Equiv.refl _) mob y = y := hbij.1 hfix.2
        rwa [hx, hy] at h
      cylinder_eq := fun i c hci x hx => by
        dsimp only [Equiv.refl_apply, mob]
        by_cases hi : i = i₀
        · rcases hi.symm with rfl
          have hc : c = c₀ := hnobub c hci
          rcases hc.symm with rfl
          rw [if_pos rfl, if_pos rfl]
          unfold AN.cylinderDomain at hx; rw [if_pos rfl] at hx
          have hx_ne : x ≠ a.tree.negEnd i₀ ∧ x ≠ a.tree.posEnd i₀ := by
            simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx
          exact hM_cyl δ x hx_ne.1 hx_ne.2
        · have hc : c ≠ c₀ := fun h => hi (hci.symm.trans (h ▸ a.tree.main_piece i₀))
          rw [if_neg hc, if_neg hi, add_zero]; rfl
      line_rel := fun i s => by
        dsimp only
        by_cases hi : i = i₀
        · rcases hi.symm with rfl; rw [if_pos rfl]
          rw [morseLine_const_of_vertex_eq a.line i₀ hv s,
              morseLine_const_of_vertex_eq a.line i₀ hv (s + δ)]
        · rw [if_neg hi, add_zero]
      vertex_rel := fun _ => rfl
      map_eq := fun i c hci x hx => by
        dsimp only [Equiv.refl_apply, mob]
        by_cases hi : i = i₀
        · rcases hi.symm with rfl
          have hc : c = c₀ := hnobub c hci
          rcases hc.symm with rfl
          rw [if_pos rfl]
          unfold AN.cylinderDomain at hx; rw [if_pos rfl] at hx
          have hx_ne : x ≠ a.tree.negEnd i₀ ∧ x ≠ a.tree.posEnd i₀ := by
            simpa [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx
          have hMx_ne : M δ x ≠ a.tree.negEnd i₀ ∧ M δ x ≠ a.tree.posEnd i₀ :=
            ⟨fun h => hx_ne.1 ((M δ).injective (h.trans hM_neg.symm)),
             fun h => hx_ne.2 ((M δ).injective (h.trans hM_pos.symm))⟩
          let t := (a.tree.cylinder i₀ c₀ x).1
          let s := (a.tree.cylinder i₀ c₀ x).2
          have h1 := hs t (s + δ) s
          unfold AN.FloerCylinderTree.mainCylinderMap at h1
          have hme1 : (a.tree.mainEquiv i₀).symm (t, s + δ) = ⟨M δ x, hMx_ne⟩ := by
            apply (a.tree.mainEquiv i₀).injective
            rw [(a.tree.mainEquiv i₀).apply_symm_apply]
            exact (hM_cyl δ x hx_ne.1 hx_ne.2).symm
          have hme2 : (a.tree.mainEquiv i₀).symm (t, s) = ⟨x, hx_ne⟩ := by
            apply (a.tree.mainEquiv i₀).injective
            rw [(a.tree.mainEquiv i₀).apply_symm_apply]; rfl
          rw [hme1, hme2] at h1
          exact h1
        · have hc : c ≠ c₀ := fun h => hi (hci.symm.trans (h ▸ a.tree.main_piece i₀))
          rw [if_neg hc]; rfl
      orbit_rel := fun _ => HEq.rfl }
  have hmk_inj : Function.Injective mkAut := by
    intro δ₁ δ₂ h
    have hsh := congrFun (congrArg (fun φ : FloerTrajectory.Aut a => φ.shift) h) i₀
    simpa [mkAut] using hsh
  intro hstab
  haveI : Finite (FloerTrajectory.Aut a) := hstab
  haveI : Finite ℝ := Finite.of_injective mkAut hmk_inj
  exact not_finite ℝ

end ConverseInstability

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
end
