import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.VisibleSpread
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.VisibleCover
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.VisibleEnergy

/-!
# Every nonconstant component is seen on a nonconstant component of the limit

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

/-- Components of the marked domains carrying nonconstant maps are seen on nonconstant
components of the limit. -/
theorem visible_limit (hD : D.DMCompatible) (hE : EnergyFacts J) (hJ : LocalFacts J)
    (hNC : S.NoConcentration) :
    letI := D.curves.points g (n+S.ℓ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ A : Set (a (S.idx (G.ψ k))).domain.curve.N, IsClopen A → IsConnected A →
        (∃ x ∈ A, ∃ y ∈ A, (a (S.idx (G.ψ k))).u ((a (S.idx (G.ψ k))).domain.curve.ν x) ≠
          (a (S.idx (G.ψ k))).u ((a (S.idx (G.ψ k))).domain.curve.ν y)) →
        ∃ B : Set S.C.val.curve.N, IsClopen B ∧ IsConnected B ∧
          (∃ x ∈ B, ∃ y ∈ B, G.u (S.C.val.curve.ν x) ≠ G.u (S.C.val.curve.ν y)) ∧
          ∀ p ∈ B, ∃ z ∈ A,
            dist (intoUniversal (S.L (G.ψ k)).curve ((a (S.idx (G.ψ k))).domain.curve.ν z))
              (intoUniversal S.C (S.C.val.curve.ν p)) < ε := by
  classical
  letI := D.curves.points g (n+S.ℓ)
  intro ε hε
  haveI := M.compact
  haveI := M.hausdorff
  by_contra hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push_neg at hbad
  choose A hAc hAn hAx hbad using hbad
  let C0 := (G.P.obj G.b0).val.curve
  have hcf : ContinuousFibres D.curves := hD.2
  obtain ⟨δg, hδg, hgap⟩ := hE.gap
  let nd := C0.nodes_finite.toFinset
  let η : ℝ≥0∞ := ENNReal.ofReal (δg / (2 * (nd.card + 1)))
  have hη0 : 0 < η := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨δ', hδ', hev⟩ := hNC η hη0
  obtain ⟨t, Dc, σ, ht, hcover⟩ := exists_disc_cover G hD hJ hNC (δ := δ'/2) (by positivity)
  let A' : ∀ k, Set (G.P.obj (G.b (φ k))).val.curve.N := fun k => (G.e (φ k)).lift ⁻¹' (A k)
  let Yk : ℕ → Finset C0.N := fun k => t.filter fun y =>
    ((Dc y).lam (G.b (φ k)) '' Metric.closedBall (0 : ℂ) (σ y / 2) ∩ A' k).Nonempty
  have hfreq : ∃ Y ∈ t.powerset, ∃ᶠ k in atTop, Yk k = Y := by
    by_contra h
    simp only [not_exists, not_and, not_frequently] at h
    have h2 := (eventually_all_finset t.powerset).2 h
    obtain ⟨k, hk⟩ := h2.exists
    exact hk (Yk k) (Finset.mem_powerset.2 (Finset.filter_subset _ _)) rfl
  obtain ⟨Y, hYt, hY⟩ := hfreq
  rw [Finset.mem_powerset] at hYt
  obtain ⟨κ, hκ, hYκ⟩ := extraction_of_frequently_atTop hY
  have hψ' : Tendsto (fun j => φ (κ j)) atTop atTop := hφ.tendsto_atTop.comp hκ.tendsto_atTop
  have hbV : ∀ᶠ j in atTop, ∀ y ∈ t, G.b (φ (κ j)) ∈ (Dc y).V := by
    rw [eventually_all_finset]
    intro y _
    exact (G.b_tendsto.comp hψ').eventually ((Dc y).isOpen_V.mem_nhds (Dc y).mem_V)
  -- the energy of the bad components is carried by the discs
  have hlow : ∀ᶠ j in atTop, ENNReal.ofReal (δg / 2) ≤
      ∑ y ∈ Y, localEnergy J (discSeq G (Dc y) (φ (κ j))) (Metric.closedBall (0 : ℂ) (σ y / 2)) := by
    filter_upwards [hψ'.eventually hcover, (G.ψmono.tendsto_atTop.comp hψ').eventually hev, hbV]
      with j hcov hnc hV
    refine bad_energy G hD (δ' := δ') hδg hgap nd (fun x => Set.Finite.mem_toFinset _)
      (φ (κ j)) t Y Dc σ (fun y hy => ⟨(ht y hy).1, (ht y hy).2.1⟩) hV (A (κ j)) (hAc (κ j))
      (hAn (κ j)) (hAx (κ j)) hYt (fun y hy hne => ?_) hcov hnc
    rw [← hYκ j]
    exact Finset.mem_filter.2 ⟨hy, hne⟩
  have hsum : Tendsto (fun j => ∑ y ∈ Y,
      localEnergy J (discSeq G (Dc y) (φ (κ j))) (Metric.closedBall (0 : ℂ) (σ y / 2))) atTop
      (𝓝 (∑ y ∈ Y, localEnergy J (discLim G (Dc y)) (Metric.closedBall (0 : ℂ) (σ y / 2)))) :=
    tendsto_finset_sum _ fun y hy => ((ht y (hYt hy)).2.2 _ (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (by linarith [(ht y (hYt hy)).1]))).comp hψ'
  have hpos := ge_of_tendsto hsum hlow
  obtain ⟨y, hyY, hne⟩ : ∃ y ∈ Y,
      localEnergy J (discLim G (Dc y)) (Metric.closedBall (0 : ℂ) (σ y / 2)) ≠ 0 := by
    by_contra h
    push_neg at h
    rw [Finset.sum_eq_zero h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hpos
    linarith
  have hyt := hYt hyY
  have hσy := (ht y hyt).1
  -- the limit is not constant on this disc
  obtain ⟨z1, hz1, z2, hz2, h12⟩ := exists_ne_of_localEnergy hσy hne
  let p0 := (Dc y).lam G.b0 0
  let B0 := connectedComponent p0
  haveI : LocallyConnectedSpace C0.N := ChartedSpace.locallyConnectedSpace ℂ C0.N
  have hB0c : IsClopen B0 := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hA'c : ∀ j, IsClopen (A' (κ j)) := fun j =>
    (hAc (κ j)).preimage (G.e (φ (κ j))).lift.continuous
  have h0r : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (Dc y).r := Metric.mem_ball_self (Dc y).pos
  have hstart : ∀ᶠ j in atTop, (Dc y).lam (G.b (φ (κ j))) 0 ∈ A' (κ j) := by
    filter_upwards [hbV] with j hV
    have hyk : y ∈ Yk (κ j) := by rw [hYκ j]; exact hyY
    obtain ⟨-, w, ⟨v, hv, hvw⟩, hwA⟩ := Finset.mem_filter.1 hyk
    have c : IsPreconnected ((Dc y).lam (G.b (φ (κ j))) '' Metric.ball (0 : ℂ) (Dc y).r) :=
      (convex_ball _ _).isPreconnected.image _ ((Dc y).hol_lam _ (hV y hyt)).continuousOn
    have hv' : v ∈ Metric.ball (0 : ℂ) (Dc y).r :=
      (ht y hyt).2.1 (Metric.closedBall_subset_ball (by linarith) hv)
    exact c.subset_isClopen (hA'c j) ⟨w, ⟨v, hv', hvw⟩, hwA⟩ (mem_image_of_mem _ h0r)
  have hall : ∀ q ∈ B0, ∀ Dq : DiscChart G.P G.b0, Dq.lam G.b0 0 = q →
      ∀ᶠ j in atTop, Dq.lam (G.b (φ (κ j))) 0 ∈ A' (κ j) := fun q hq Dq hDq =>
    eventually_mem_of_component G hψ' (fun j => A' (κ j)) hA'c isPreconnected_connectedComponent
      (Dc y) mem_connectedComponent hstart hq Dq hDq
  -- the component of the limit
  let B := G.e0.lift '' B0
  have hBc : IsClopen B := by
    refine ⟨?_, ?_⟩
    · exact G.e0.lift.toHomeomorph.isClosedMap _ hB0c.1
    · exact G.e0.lift.toHomeomorph.isOpenMap _ hB0c.2
  have hBn : IsConnected B :=
    isConnected_connectedComponent.image _ G.e0.lift.continuous.continuousOn
  have hval : ∀ w, G.u (S.C.val.curve.ν (G.e0.lift w)) = limMap G w := fun w =>
    congrArg G.u (G.e0.hom_ν w).symm
  have hmem : ∀ v ∈ Metric.ball (0 : ℂ) (σ y), (Dc y).lam G.b0 v ∈ B0 := by
    intro v hv
    have c : IsPreconnected ((Dc y).lam G.b0 '' Metric.ball (0 : ℂ) (Dc y).r) :=
      (convex_ball _ _).isPreconnected.image _ ((Dc y).hol_lam _ (Dc y).mem_V).continuousOn
    exact c.subset_connectedComponent (mem_image_of_mem _ h0r)
      (mem_image_of_mem _ ((ht y hyt).2.1 hv))
  have hBx : ∃ x ∈ B, ∃ x' ∈ B, G.u (S.C.val.curve.ν x) ≠ G.u (S.C.val.curve.ν x') := by
    refine ⟨_, mem_image_of_mem _ (hmem z1 hz1), _, mem_image_of_mem _ (hmem z2 hz2), ?_⟩
    rw [hval, hval]
    exact h12
  -- a finite net of the component
  have hι : Continuous (fun w : C0.N => intoUniversal (G.P.obj G.b0) (C0.ν w)) :=
    (hcf _ _ (G.P.obj G.b0)).comp C0.isQuotientMap.continuous
  have hdense : Dense (C0.branchPointsᶜ) := by
    haveI : ∀ x : C0.N, (𝓝[≠] x).NeBot := neBot_nhdsNE_surface
    rw [compl_eq_univ_diff]
    exact dense_univ.diff_finite C0.branchPoints_finite
  let V : {q : C0.N // q ∈ B0 ∧ q ∉ C0.branchPoints} →
      Set (PointedClasses g (n+S.ℓ)) := fun q =>
    Metric.ball (intoUniversal (G.P.obj G.b0) (C0.ν q.1)) (ε/2)
  obtain ⟨F, hF⟩ := ((hB0c.1.isCompact).image hι).elim_finite_subcover V
    (fun _ => Metric.isOpen_ball) (by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨q, ⟨hqB, hqd⟩, hqb⟩ := hdense.inter_open_nonempty
        (B0 ∩ (fun v => intoUniversal (G.P.obj G.b0) (C0.ν v)) ⁻¹'
          Metric.ball (intoUniversal (G.P.obj G.b0) (C0.ν w)) (ε/2))
        (hB0c.2.inter (Metric.isOpen_ball.preimage hι))
        ⟨w, hw, Metric.mem_ball_self (by positivity)⟩
      refine mem_iUnion.2 ⟨⟨q, hqB, hqb⟩, ?_⟩
      show intoUniversal (G.P.obj G.b0) (C0.ν w) ∈
        Metric.ball (intoUniversal (G.P.obj G.b0) (C0.ν q)) (ε/2)
      rw [Metric.mem_ball, dist_comm]
      exact hqd)
  have hnet : ∀ᶠ j in atTop, ∀ q ∈ F, ∃ z ∈ A (κ j),
      dist (intoUniversal (S.L (G.ψ (φ (κ j)))).curve
        ((a (S.idx (G.ψ (φ (κ j))))).domain.curve.ν z))
        (intoUniversal (G.P.obj G.b0) (C0.ν q.1)) < ε/2 := by
    rw [eventually_all_finset]
    intro q _
    obtain ⟨Dq, hDq⟩ := exists_discAt G q.2.2
    have h0q : (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dq.r := Metric.mem_ball_self Dq.pos
    have ht2 := tendsto_disc G.P G.total_cont Dq (G.b_tendsto.comp hψ')
      (z := fun _ => 0) (z0 := 0) tendsto_const_nhds h0q
    rw [hDq] at ht2
    filter_upwards [hall q.1 q.2.1 Dq hDq, Metric.tendsto_nhds.1 ht2 (ε/2) (by positivity)]
      with j hj1 hj2
    refine ⟨(G.e (φ (κ j))).lift (Dq.lam (G.b (φ (κ j))) 0), hj1, ?_⟩
    have he : intoUniversal (S.L (G.ψ (φ (κ j)))).curve
        ((a (S.idx (G.ψ (φ (κ j))))).domain.curve.ν
          ((G.e (φ (κ j))).lift (Dq.lam (G.b (φ (κ j))) 0))) =
        intoUniversal (G.P.obj (G.b (φ (κ j))))
          ((G.P.obj (G.b (φ (κ j)))).val.curve.ν (Dq.lam (G.b (φ (κ j))) 0)) := by
      refine Eq.trans ?_ (intoUniversal_iso (G.e (φ (κ j))) _)
      exact congrArg _ ((G.e (φ (κ j))).hom_ν _).symm
    rw [he]
    exact hj2
  obtain ⟨j, hj⟩ := hnet.exists
  obtain ⟨p, ⟨w, hw, rfl⟩, hfar⟩ := hbad (κ j) B hBc hBn hBx
  obtain ⟨q, hq, hqw⟩ := mem_iUnion₂.1 (hF ⟨w, hw, rfl⟩)
  obtain ⟨z, hz, hzq⟩ := hj q hq
  have h1 := hfar z hz
  have e : intoUniversal S.C (S.C.val.curve.ν (G.e0.lift w)) =
      intoUniversal (G.P.obj G.b0) (C0.ν w) := by
    refine Eq.trans ?_ (intoUniversal_iso G.e0 _)
    exact congrArg _ (G.e0.hom_ν _).symm
  rw [e] at h1
  have h2 : dist (intoUniversal (G.P.obj G.b0) (C0.ν w))
      (intoUniversal (G.P.obj G.b0) (C0.ν q.1)) < ε/2 := hqw
  have h3 := dist_triangle_right (intoUniversal (S.L (G.ψ (φ (κ j)))).curve
      ((a (S.idx (G.ψ (φ (κ j))))).domain.curve.ν z))
    (intoUniversal (G.P.obj G.b0) (C0.ν w)) (intoUniversal (G.P.obj G.b0) (C0.ν q.1))
  linarith

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
