import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.VisibleLocal

/-!
# Clopen sets of the nearby fibres spread along components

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

/-- A sequence of clopen subsets of the nearby fibres which contains the disc at one point of
a component of the central fibre contains the discs at all its points. -/
theorem eventually_mem_of_component {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (A : ∀ k, Set (G.P.obj (G.b (φ k))).val.curve.N) (hA : ∀ k, IsClopen (A k))
    {B : Set (G.P.obj G.b0).val.curve.N} (hB : IsPreconnected B) (Dc0 : DiscChart G.P G.b0)
    (h0B : Dc0.lam G.b0 0 ∈ B) (h0 : ∀ᶠ k in atTop, Dc0.lam (G.b (φ k)) 0 ∈ A k)
    {p : (G.P.obj G.b0).val.curve.N} (hpB : p ∈ B)
    (Dp : DiscChart G.P G.b0) (hDp : Dp.lam G.b0 0 = p) :
    ∀ᶠ k in atTop, Dp.lam (G.b (φ k)) 0 ∈ A k := by
  classical
  set br := (G.P.obj G.b0).val.curve.branchPoints with hbr
  haveI : ∀ x : (G.P.obj G.b0).val.curve.N, (𝓝[≠] x).NeBot := neBot_nhdsNE_surface
  let Q : (G.P.obj G.b0).val.curve.N → Prop := fun w => ∃ Dw : DiscChart G.P G.b0,
    Dw.lam G.b0 0 = w ∧ ∀ᶠ k in atTop, Dw.lam (G.b (φ k)) 0 ∈ A k
  -- the property does not depend on the disc, and spreads along discs
  have hmove : ∀ (Dc Dq : DiscChart G.P G.b0) (z : ℂ), z ∈ Metric.ball (0 : ℂ) Dc.r →
      Dq.lam G.b0 0 = Dc.lam G.b0 z →
      ((∀ᶠ k in atTop, Dc.lam (G.b (φ k)) 0 ∈ A k) ↔
        ∀ᶠ k in atTop, Dq.lam (G.b (φ k)) 0 ∈ A k) := by
    intro Dc Dq z hz hq
    have h := hφ.eventually (eventually_component_eq G Dc Dq hz hq)
    have key : ∀ k, connectedComponent (Dq.lam (G.b (φ k)) 0) =
        connectedComponent (Dc.lam (G.b (φ k)) 0) →
        (Dc.lam (G.b (φ k)) 0 ∈ A k ↔ Dq.lam (G.b (φ k)) 0 ∈ A k) := by
      intro k he
      constructor
      · intro hm
        have h1 := (hA k).connectedComponent_subset hm
        rw [← he] at h1
        exact h1 mem_connectedComponent
      · intro hm
        have h1 := (hA k).connectedComponent_subset hm
        rw [he] at h1
        exact h1 mem_connectedComponent
    constructor
    · intro hc
      filter_upwards [h, hc] with k hk hk2
      exact (key k hk).1 hk2
    · intro hc
      filter_upwards [h, hc] with k hk hk2
      exact (key k hk).2 hk2
  -- local constancy away from the branches
  have hloc : ∀ w, w ∉ br → ∀ᶠ w' in 𝓝 w, w' ∉ br ∧ (Q w' ↔ Q w) := by
    intro w hw
    obtain ⟨Dw, hDw⟩ := exists_discAt G hw
    have h0w : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dw.r := Metric.mem_ball_self Dw.pos
    have hpW : pt G.P G.b0 w ∈ Dw.W := by
      rw [← hDw, Dw.pt_lam G.b0 Dw.mem_V 0 h0w]
      exact Dw.mem_W G.b0 Dw.mem_V 0 h0w
    have hQ : ∀ w' (Dc : DiscChart G.P G.b0) (z : ℂ), z ∈ Metric.ball (0 : ℂ) Dc.r →
        Dc.lam G.b0 z = w' → (Q w' ↔ ∀ᶠ k in atTop, Dc.lam (G.b (φ k)) 0 ∈ A k) := by
      intro w' Dc z hz hzw
      have hnb : w' ∉ br := hzw ▸ Dc.not_branch Dc.mem_V hz
      constructor
      · rintro ⟨Dq, hDq, he⟩
        exact (hmove Dc Dq z hz (hDq.trans hzw.symm)).2 he
      · intro he
        obtain ⟨Dq, hDq⟩ := exists_discAt G hnb
        exact ⟨Dq, hDq, (hmove Dc Dq z hz (hDq.trans hzw.symm)).1 he⟩
    filter_upwards [(Dw.isOpen_W.preimage (continuous_pt G.P G.b0)).mem_nhds hpW] with w' hw'
    have h := Dw.eq_lam G.b0 Dw.mem_V w' hw'
    refine ⟨h.2 ▸ Dw.not_branch Dw.mem_V h.1, ?_⟩
    rw [hQ w' Dw _ h.1 h.2, hQ w Dw 0 h0w hDw]
  -- the set of points around which the property holds is clopen
  let Gd : Set (G.P.obj G.b0).val.curve.N :=
    {w | ∃ U : Set (G.P.obj G.b0).val.curve.N, IsOpen U ∧ w ∈ U ∧ ∀ q ∈ U, q ∉ br → Q q}
  have hGo : IsOpen Gd := by
    refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
    obtain ⟨U, hU, hwU, h⟩ := hw
    exact ⟨U, fun q hq => ⟨U, hU, hq, h⟩, hU, hwU⟩
  have hGc : IsClosed Gd := by
    refine isClosed_of_closure_subset fun w hw => ?_
    obtain ⟨V, hVo, hwV, hVc, hVb⟩ := exists_punctured_nhds (G.P.obj G.b0).val.curve w
    obtain ⟨x, hxV, U, hUo, hxU, hUQ⟩ := mem_closure_iff.1 hw V hVo hwV
    have hdense : Dense ((br ∪ {w})ᶜ) := by
      rw [compl_eq_univ_diff]
      exact dense_univ.diff_finite
        ((G.P.obj G.b0).val.curve.branchPoints_finite.union (finite_singleton w))
    obtain ⟨y, ⟨hyU, hyV⟩, hy⟩ := hdense.inter_open_nonempty (U ∩ V) (hUo.inter hVo)
      ⟨x, hxU, hxV⟩
    have hyQ : Q y := hUQ y hyU fun h => hy (Or.inl h)
    have hyw : y ≠ w := fun h => hy (Or.inr h)
    -- the property holds on the whole punctured neighbourhood
    have hall : ∀ q ∈ V \ {w}, Q q := by
      let U1 : Set (G.P.obj G.b0).val.curve.N := interior {q | q ∉ br ∧ Q q}
      let U2 : Set (G.P.obj G.b0).val.curve.N := interior {q | q ∉ br ∧ ¬ Q q}
      have hmem1 : ∀ q, q ∉ br → Q q → q ∈ U1 := by
        intro q hq hQq
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [hloc q hq] with q' hq'
        exact ⟨hq'.1, hq'.2.2 hQq⟩
      have hmem2 : ∀ q, q ∉ br → ¬ Q q → q ∈ U2 := by
        intro q hq hQq
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [hloc q hq] with q' hq'
        exact ⟨hq'.1, fun h => hQq (hq'.2.1 h)⟩
      have hsub : V \ {w} ⊆ U1 := by
        refine hVc.subset_left_of_subset_union (isOpen_interior : IsOpen U1)
          (isOpen_interior : IsOpen U2) ?_ (fun q hq => ?_)
          ⟨y, ⟨hyV, hyw⟩, hmem1 y (fun h => hy (Or.inl h)) hyQ⟩
        · rw [Set.disjoint_left]
          intro q h1 h2
          exact (interior_subset h2).2 (interior_subset h1).2
        · by_cases hQq : Q q
          · exact Or.inl (hmem1 q (hVb q hq) hQq)
          · exact Or.inr (hmem2 q (hVb q hq) hQq)
      exact fun q hq => (interior_subset (hsub hq)).2
    refine ⟨V, hVo, hwV, fun q hqV hqb => ?_⟩
    by_cases hqw : q = w
    · subst hqw
      have h1 : ∀ᶠ q' in 𝓝[≠] q, q' ∈ V ∧ (Q q' ↔ Q q) := by
        refine mem_nhdsWithin_of_mem_nhds ?_
        filter_upwards [hVo.mem_nhds hwV, hloc q hqb] with q' h1 h2
        exact ⟨h1, h2.2⟩
      obtain ⟨q', ⟨hq'V, hq'Q⟩, hq'ne⟩ := (h1.and self_mem_nhdsWithin).exists
      exact hq'Q.1 (hall q' ⟨hq'V, hq'ne⟩)
    · exact hall q ⟨hqV, hqw⟩
  -- start from the given disc
  have hstart : (B ∩ Gd).Nonempty := by
    have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dc0.r := Metric.mem_ball_self Dc0.pos
    have hnb : Dc0.lam G.b0 0 ∉ br := Dc0.not_branch Dc0.mem_V h0r
    have hQ0 : Q (Dc0.lam G.b0 0) := ⟨Dc0, rfl, h0⟩
    refine ⟨_, h0B, ?_⟩
    have h := hloc _ hnb
    obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 h
    exact ⟨U, hUo, hU0, fun q hq _ => (hUsub hq).2.2 hQ0⟩
  have hsub : B ⊆ Gd := hB.subset_isClopen ⟨hGc, hGo⟩ hstart
  obtain ⟨U, hUo, hpU, hUQ⟩ := hsub hpB
  have hpbr : p ∉ br := by
    rw [← hDp]
    exact Dp.not_branch Dp.mem_V (Metric.mem_ball_self Dp.pos)
  obtain ⟨Dq, hDq, he⟩ := hUQ p hpU hpbr
  have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dp.r := Metric.mem_ball_self Dp.pos
  exact (hmove Dp Dq 0 h0r (hDq.trans hDp.symm)).2 he

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
