import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Balls
/-! Reduction to the geometric comparisons, keeping the same metric and chart witnesses.
In particular no stabilization existence, comparison of Hausdorff bases or
continuity of the action on coarse classes is required as an additional input. -/
noncomputable section
open scoped Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g n : ℕ} {D : CurveMetrics} {A : CurveCharts}

theorem rigid (hg : stableRange g n)
    (ha : ∀ k (h : stableRange g k), atlasComparison D (A g k h))
    (hl : ∀ k, stableRange g k → lastSectionComparison D g k)
    (hr : ∀ r (k : stableRange g (n+r)) x y,
      localRemarking (n := n) (ℓ := r) (r := 0) (A g (n+r) k x) (A g n hg y)) :
    rigidCurveComparison D g n := by
  letI := D.curves g n
  have hi := rigid_iff hg ha hl hr
  let N := fun x : StableClasses g n =>
    {U | ∃ B : StableMarked g n, DMcoarsePoint _ B = x ∧
      ∃ ρ : Rigidification B.val, U ∈ rigidCurveBalls D B ρ}
  have hp : presentsBasis N := by
    intro x U
    constructor
    · obtain ⟨B, rfl⟩ := Quotient.exists_rep x
      obtain ⟨ρ⟩ := rigidify g n B.val
      intro h
      obtain ⟨V, hV, hsub⟩ := (hi B ρ U).mp h
      exact ⟨V, ⟨B, rfl, ρ, hV⟩, hsub⟩
    · rintro ⟨V, ⟨B, rfl, ρ, hV⟩, hsub⟩
      exact (hi B ρ U).mpr ⟨V, hV, hsub⟩
  exact ⟨fun B => rigidify _ _ B.val, hi, hp.laws, hp,
    hp.t2_iff.mp (ha n hg).2.1, hp.compact_iff.mp (ha n hg).1⟩

theorem reduction : ImplicitAtlas.Full.DM.CurveFamilies ↔
    ∃ (D : CurveMetrics) (A : CurveCharts),
      (∀ g n (h : stableRange g n),
        atlasComparison D (A g n h) ∧ lastSectionComparison D g n) ∧
      (∀ g n ℓ r (h : stableRange g (n+ℓ)) (k : stableRange g (n+r)) x y,
        localRemarking (n := n) (ℓ := ℓ) (r := r) (A g (n+ℓ) h x) (A g (n+r) k y)) := by
  constructor
  · rintro ⟨_, D, A, ha, _, hr⟩
    exact ⟨D, A, fun g n h => ⟨(ha g n h).1, (ha g n h).2.1⟩, hr⟩
  · rintro ⟨D, A, ha, hr⟩
    refine ⟨rigidify, D, A, ?_, ?_, hr⟩
    · intro g n h
      refine ⟨(ha g n h).1, (ha g n h).2, universal h (ha g n h).2, ?_⟩
      exact rigid (D := D) (A := A) h (fun k hk => (ha g k hk).1)
        (fun k hk => (ha g k hk).2) (fun r k => hr g n r 0 k h)
    · intro g n r h k
      exact forget (D := D) (A := A) (fun l hl => (ha g l hl).1)
        (fun l hl => (ha g l hl).2) h k
        (reorder_cont (D := D) (A := A) k (ha g _ k).1 (hr g n r r k k))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
