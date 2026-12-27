import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Holo

/-!
# Discs and punctured neighbourhoods on the central fibre

A nonconstant component carries a definite amount of energy, and by non-concentration only a
small part of it lies near the nodes.  The rest is carried by finitely many holomorphic discs,
on which energies converge.  So some component of the limit is nonconstant and is reached by
the given components through discs; connectedness propagates this to the whole component.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

set_option maxHeartbeats 400000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {D : GraphMetrics X} {a : ℕ → StableMap J β g n} {S : Bubbling.Marked D a} (G : GraphLimit D S)

theorem exists_discAt {p : (G.P.obj G.b0).val.curve.N}
    (hp : p ∉ (G.P.obj G.b0).val.curve.branchPoints) :
    ∃ Dc : DiscChart G.P G.b0, Dc.lam G.b0 0 = p := by
  obtain ⟨Dc, -, h⟩ := exists_discChart G.P G.hol G.b0 p hp univ isOpen_univ (mem_univ _)
  exact ⟨Dc, h⟩

/-- Discs through nearby points of the central fibre lie in the same component of the nearby
fibres. -/
theorem eventually_component_eq (Dc Dq : DiscChart G.P G.b0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) Dc.r) (hq : Dq.lam G.b0 0 = Dc.lam G.b0 z) :
    ∀ᶠ k in atTop, connectedComponent (Dq.lam (G.b k) 0) =
      connectedComponent (Dc.lam (G.b k) 0) := by
  have h0q : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dq.r := Metric.mem_ball_self Dq.pos
  have h0c : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dc.r := Metric.mem_ball_self Dc.pos
  have hW : Dc.ψ z G.b0 ∈ Dq.W := by
    rw [← Dc.pt_lam G.b0 Dc.mem_V z hz, ← hq, Dq.pt_lam G.b0 Dq.mem_V 0 h0q]
    exact Dq.mem_W G.b0 Dq.mem_V 0 h0q
  have ht : Tendsto (fun k => Dc.ψ z (G.b k)) atTop (𝓝 (Dc.ψ z G.b0)) := by
    have hc : ContinuousAt (fun q : ℂ × G.P.B => Dc.ψ q.1 q.2) (z, G.b0) :=
      Dc.cont.continuousAt ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨hz, Dc.mem_V⟩)
    exact hc.tendsto.comp (tendsto_const_nhds.prod_mk_nhds G.b_tendsto)
  filter_upwards [ht.eventually (Dq.isOpen_W.mem_nhds hW),
    G.b_tendsto.eventually (Dc.isOpen_V.mem_nhds Dc.mem_V),
    G.b_tendsto.eventually (Dq.isOpen_V.mem_nhds Dq.mem_V)] with k hk hkc hkq
  have hpt := Dc.pt_lam (G.b k) hkc z hz
  have h := Dq.eq_lam (G.b k) hkq (Dc.lam (G.b k) z) (by rw [hpt]; exact hk)
  have c1 : IsPreconnected (Dq.lam (G.b k) '' Metric.ball (0 : ℂ) Dq.r) :=
    (convex_ball _ _).isPreconnected.image _ (Dq.hol_lam _ hkq).continuousOn
  have c2 : IsPreconnected (Dc.lam (G.b k) '' Metric.ball (0 : ℂ) Dc.r) :=
    (convex_ball _ _).isPreconnected.image _ (Dc.hol_lam _ hkc).continuousOn
  have e1 := connectedComponent_eq (c1.subset_connectedComponent (mem_image_of_mem _ h0q)
    (show Dc.lam (G.b k) z ∈ Dq.lam (G.b k) '' Metric.ball (0 : ℂ) Dq.r from ⟨_, h.1, h.2⟩))
  have e2 := connectedComponent_eq (c2.subset_connectedComponent (mem_image_of_mem _ h0c)
    (mem_image_of_mem _ hz))
  exact e1.trans e2.symm

theorem isPreconnected_ball_diff_center (c : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  have h : Metric.ball c r \ {c} =
      (fun x : ℝ × ℂ => c + x.1 • x.2) '' (Ioo 0 r ×ˢ Metric.sphere (0 : ℂ) 1) := by
    ext w
    constructor
    · rintro ⟨hw, hne⟩
      have h0 : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      refine ⟨(‖w - c‖, ‖w - c‖⁻¹ • (w - c)), ⟨⟨h0, ?_⟩, ?_⟩, ?_⟩
      · rwa [Metric.mem_ball, dist_eq_norm] at hw
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · show c + ‖w - c‖ • (‖w - c‖⁻¹ • (w - c)) = w
        rw [smul_inv_smul₀ h0.ne', add_sub_cancel]
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
      have hn : ‖t • s‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.1.le, hs1, mul_one]
      refine ⟨?_, fun h => ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
        exact ht.2
      · have h1 : t • s = 0 := by
          have := mem_singleton_iff.1 h
          exact add_right_eq_self.1 this
        rw [h1, norm_zero] at hn
        exact ht.1.ne' hn.symm
  rw [h]
  refine (isPreconnected_Ioo.prod (isPreconnected_sphere ?_ _ _)).image _
    (continuous_const.add (continuous_fst.smul continuous_snd)).continuousOn
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

/-- Every point of a surface has a neighbourhood whose punctured version is connected and
avoids the branch points. -/
theorem exists_punctured_nhds (A : NodalCurve) (p : A.N) : ∃ V : Set A.N, IsOpen V ∧ p ∈ V ∧
    IsPreconnected (V \ {p}) ∧ ∀ w ∈ V \ {p}, w ∉ A.branchPoints := by
  set c := chartAt ℂ p with hc
  have hpc : p ∈ c.source := mem_chart_source ℂ p
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' (A.branchPoints \ {p})ᶜ) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target
      (A.branchPoints_finite.subset diff_subset).isClosed.isOpen_compl
  have hmem : c p ∈ c.target ∩ c.symm ⁻¹' (A.branchPoints \ {p})ᶜ := by
    refine ⟨c.map_source hpc, ?_⟩
    show c.symm (c p) ∉ A.branchPoints \ {p}
    rw [c.left_inv hpc]
    exact fun h => h.2 rfl
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hopen (c p) hmem
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c p) r,
    c.isOpen_inter_preimage Metric.isOpen_ball, ⟨hpc, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · have h : (c.source ∩ c ⁻¹' Metric.ball (c p) r) \ {p} =
        c.symm '' (Metric.ball (c p) r \ {c p}) := by
      ext w
      constructor
      · rintro ⟨⟨hw, hwb⟩, hne⟩
        refine ⟨c w, ⟨hwb, fun h => hne ?_⟩, c.left_inv hw⟩
        exact c.injOn hw hpc h
      · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
        have hzt := (hrs hz).1
        refine ⟨⟨c.map_target hzt, ?_⟩, fun h => hne ?_⟩
        · show c (c.symm z) ∈ Metric.ball (c p) r
          rw [c.right_inv hzt]
          exact hz
        · have h2 := congrArg c (mem_singleton_iff.1 h)
          rw [c.right_inv hzt] at h2
          exact h2
    rw [h]
    exact (isPreconnected_ball_diff_center _ _).image _
      (c.continuousOn_symm.mono fun z hz => (hrs hz.1).1)
  · rintro w ⟨⟨hw, hwb⟩, hne⟩ hbr
    have h1 := (hrs hwb).2
    rw [mem_preimage, c.left_inv hw] at h1
    exact h1 ⟨hbr, hne⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
