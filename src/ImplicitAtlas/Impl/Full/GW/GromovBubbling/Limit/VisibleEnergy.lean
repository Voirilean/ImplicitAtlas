import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.VisibleCover

/-!
# The energy of a nonconstant component is carried by the discs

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

/-- A function with positive energy on a disc is not constant on a larger disc. -/
theorem exists_ne_of_localEnergy {f : ℂ → X} {σ : ℝ} (hσ : 0 < σ)
    (hne : localEnergy J f (Metric.closedBall (0 : ℂ) (σ / 2)) ≠ 0) :
    ∃ z1 ∈ Metric.ball (0 : ℂ) σ, ∃ z2 ∈ Metric.ball (0 : ℂ) σ, f z1 ≠ f z2 := by
  by_contra h
  push_neg at h
  refine hne ?_
  unfold localEnergy
  have hz : ∫⁻ w in Metric.closedBall (0 : ℂ) (σ / 2), ENNReal.ofReal (energyDensity J f w) =
      ∫⁻ _ in Metric.closedBall (0 : ℂ) (σ / 2), (0 : ℝ≥0∞) := by
    refine setLIntegral_congr_fun measurableSet_closedBall (ae_of_all _ fun w hw => ?_)
    have hwb : w ∈ Metric.ball (0 : ℂ) σ :=
      Metric.closedBall_subset_ball (by linarith) hw
    have he : f =ᶠ[𝓝 w] fun _ => f w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hwb] with v hv
      exact h v hv w hwb
    show ENNReal.ofReal (energyDensity J f w) = 0
    have h0 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ) : E) = 0 := by
      rw [he.mfderiv_eq, mfderiv_const]
      rfl
    have h1 : energyDensity J f w = 0 := by
      have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f w (1 : ℂ) : TangentSpace 𝓘(ℝ, E) (f w)) = 0 := h0
      unfold energyDensity
      rw [h2, _root_.map_zero, LinearMap.zero_apply]
    rw [h1, ENNReal.ofReal_zero]
  exact hz.trans lintegral_zero

/-- A nonconstant component of a marked domain whose fibre is covered by discs away from the
nodes, and which carries little energy near the nodes, carries half of the energy gap on the
discs which meet it. -/
theorem bad_energy (hD : D.DMCompatible) {δg δ' : ℝ} (hδg : 0 < δg)
    (hgap : ∀ (S' : AN.NormalizingSurface) (f : S'.carrier → X), IsHolomorphicOnNormalization J S' id f →
      ∀ A : Set S'.carrier, IsClopen A → IsConnected A → (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) →
        ENNReal.ofReal δg ≤ surfaceEnergy J S' f A)
    (nd : Finset (G.P.obj G.b0).val.curve.C)
    (hnd : ∀ x, x ∈ nd ↔ x ∈ (G.P.obj G.b0).val.curve.nodes) (m : ℕ)
    (t Y : Finset (G.P.obj G.b0).val.curve.N)
    (Dc : (G.P.obj G.b0).val.curve.N → DiscChart G.P G.b0)
    (σ : (G.P.obj G.b0).val.curve.N → ℝ)
    (hσ : ∀ y ∈ t, 0 < σ y ∧ Metric.ball (0 : ℂ) (σ y) ⊆ Metric.ball (0 : ℂ) (Dc y).r)
    (hV : ∀ y ∈ t, G.b m ∈ (Dc y).V)
    (A : Set (a (S.idx (G.ψ m))).domain.curve.N) (hAc : IsClopen A) (hAn : IsConnected A)
    (hAx : ∃ x ∈ A, ∃ y ∈ A, domMap G m x ≠ domMap G m y)
    (hYt : Y ⊆ t)
    (hY : ∀ y ∈ t, ((Dc y).lam (G.b m) '' Metric.closedBall (0 : ℂ) (σ y / 2) ∩
      (G.e m).lift ⁻¹' A).Nonempty → y ∈ Y)
    (hcov : letI := D.curves.points g (n+S.ℓ)
      ∀ z : (G.P.obj (G.b m)).val.curve.N,
        (∀ x ∈ (G.P.obj G.b0).val.curve.nodes,
          δ' / 2 ≤ dist (intoUniversal (G.P.obj (G.b m)) ((G.P.obj (G.b m)).val.curve.ν z))
            (intoUniversal (G.P.obj G.b0) x)) →
        ∃ y ∈ t, z ∈ (Dc y).lam (G.b m) '' Metric.closedBall (0 : ℂ) (σ y / 2))
    (hnc : letI := D.curves.points g (n+S.ℓ)
      ∀ z : (a (S.idx (G.ψ m))).domain.curve.C,
        surfaceEnergy J (a (S.idx (G.ψ m))).domain.curve.surface (domMap G m)
          {w : (a (S.idx (G.ψ m))).domain.curve.N |
            dist (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w))
              (intoUniversal (S.L (G.ψ m)).curve z) < δ'} ≤
          ENNReal.ofReal (δg / (2 * (nd.card + 1)))) :
    ENNReal.ofReal (δg / 2) ≤
      ∑ y ∈ Y, localEnergy J (discSeq G (Dc y) m) (Metric.closedBall (0 : ℂ) (σ y / 2)) := by
  classical
  letI := D.curves.points g (n+S.ℓ)
  have hcf : ContinuousFibres D.curves := hD.2
  have hιk : Continuous (fun w : (a (S.idx (G.ψ m))).domain.curve.N =>
      intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w)) :=
    (hcf _ _ _).comp (a (S.idx (G.ψ m))).domain.curve.isQuotientMap.continuous
  set η : ℝ≥0∞ := ENNReal.ofReal (δg / (2 * (nd.card + 1))) with hη
  let W : (G.P.obj G.b0).val.curve.C → Set (a (S.idx (G.ψ m))).domain.curve.N := fun x =>
    {w | dist (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w))
      (intoUniversal (G.P.obj G.b0) x) < δ' / 2}
  have hWE : ∀ x, surfaceEnergy J (a (S.idx (G.ψ m))).domain.curve.surface (domMap G m)
      (W x) ≤ η := by
    intro x
    obtain ⟨w1, hw1⟩ : ∃ w1, W x ⊆ {w |
        dist (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w))
          (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w1)) < δ'} := by
      rcases (W x).eq_empty_or_nonempty with h | ⟨w1, hw1⟩
      · refine ⟨hAn.nonempty.some, ?_⟩
        rw [h]
        exact empty_subset _
      · refine ⟨w1, fun w hw => ?_⟩
        have h1 : dist (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w))
            (intoUniversal (G.P.obj G.b0) x) < δ' / 2 := hw
        have h2 : dist (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w1))
            (intoUniversal (G.P.obj G.b0) x) < δ' / 2 := hw1
        have h3 := dist_triangle_right
          (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w))
          (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w1))
          (intoUniversal (G.P.obj G.b0) x)
        show dist _ _ < δ'
        linarith
    have m1 := surfaceEnergy_mono (S := (a (S.idx (G.ψ m))).domain.curve.surface)
      J (domMap G m) hw1
    exact m1.trans (hnc ((a (S.idx (G.ψ m))).domain.curve.ν w1))
  have h1 : ENNReal.ofReal δg ≤ surfaceEnergy J
      (a (S.idx (G.ψ m))).domain.curve.surface (domMap G m) A := by
    have hol : IsHolomorphicOnNormalization J
        (a (S.idx (G.ψ m))).domain.curve.surface id (domMap G m) :=
      (a (S.idx (G.ψ m))).hol
    exact hgap _ _ hol A hAc hAn hAx
  have hAsub : A ⊆ (⋃ x ∈ nd, W x) ∪
      ⋃ y ∈ Y, lamK G (Dc y) m '' Metric.closedBall (0 : ℂ) (σ y / 2) := by
    intro w hw
    by_cases hnear : ∃ x ∈ (G.P.obj G.b0).val.curve.nodes,
        dist (intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w))
          (intoUniversal (G.P.obj G.b0) x) < δ' / 2
    · obtain ⟨x, hx, hxw⟩ := hnear
      exact Or.inl (mem_iUnion₂.2 ⟨x, (hnd x).2 hx, hxw⟩)
    push_neg at hnear
    obtain ⟨z, hz⟩ : ∃ z, (G.e m).lift z = w := (G.e m).lift.surjective w
    have hιz : intoUniversal (G.P.obj (G.b m)) ((G.P.obj (G.b m)).val.curve.ν z) =
        intoUniversal (S.L (G.ψ m)).curve ((a (S.idx (G.ψ m))).domain.curve.ν w) := by
      refine (intoUniversal_iso (G.e m) _).symm.trans ?_
      rw [← hz]
      exact congrArg _ ((G.e m).hom_ν z)
    obtain ⟨y, hy, hzy⟩ := hcov z fun x hx => by
      rw [hιz]
      exact hnear x hx
    have hyY : y ∈ Y := by
      refine hY y hy ⟨z, hzy, ?_⟩
      show (G.e m).lift z ∈ A
      rw [hz]
      exact hw
    refine Or.inr (mem_iUnion₂.2 ⟨y, hyY, ?_⟩)
    obtain ⟨v, hv, hvz⟩ := hzy
    refine ⟨v, hv, ?_⟩
    show (G.e m).lift ((Dc y).lam (G.b m) v) = w
    rw [hvz, hz]
  have h2 := surfaceEnergy_le_cover (S := (a (S.idx (G.ψ m))).domain.curve.surface) J
    (domMap G m) (cr_domMap G _) nd Y W
    (fun x _ => isOpen_lt (hιk.dist continuous_const) continuous_const)
    (fun y => lamK G (Dc y) m) (fun y => Metric.ball (0 : ℂ) (Dc y).r)
    (fun y => Metric.closedBall (0 : ℂ) (σ y / 2)) (fun _ _ => Metric.isOpen_ball)
    (fun y hy => contMDiffOn_lamK G (Dc y) (hV y (hYt hy)))
    (fun y hy => injOn_lamK G (Dc y) (hV y (hYt hy))) (fun _ _ => isCompact_closedBall _ _)
    (fun y hy => (Metric.closedBall_subset_ball (by linarith [(hσ y (hYt hy)).1])).trans
      (hσ y (hYt hy)).2)
    A hAsub
  have h3 : ∑ x ∈ nd, surfaceEnergy J (a (S.idx (G.ψ m))).domain.curve.surface
      (domMap G m) (W x) ≤ ENNReal.ofReal (δg / 2) := by
    have h4 : ∑ x ∈ nd, surfaceEnergy J (a (S.idx (G.ψ m))).domain.curve.surface
        (domMap G m) (W x) ≤ ∑ _x ∈ nd, η := Finset.sum_le_sum fun x _ => hWE x
    refine h4.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hη, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hδg, (Nat.cast_nonneg nd.card : (0 : ℝ) ≤ nd.card)]
  have h4 : ENNReal.ofReal (δg / 2) + ENNReal.ofReal (δg / 2) = ENNReal.ofReal δg := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have h23 := h2.trans (add_le_add h3 le_rfl)
  have h5 := le_trans h1 h23
  rw [← h4] at h5
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 h5

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
