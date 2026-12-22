import ImplicitAtlas.Specs.Full.MC.WehrheimStatements

/-! Pardon §10.5, Def. 10.5.1 and Prop. 10.5.2. The stable quotient,
its topology and the statements about its corners are imported together.
A nontrivial period forces both components of one piece to be constant.
Thus every matching tuple of nonconstant product pieces gives a class. -/

noncomputable section
open Filter Topology
namespace ImplicitAtlas.Full.MC

private theorem periodic_eq_end {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {u : ℝ → Y} {y : Y} (hu : Tendsto u atTop (𝓝 y))
    {a : ℝ} (ha : a ≠ 0) (hp : Function.Periodic u a) (t : ℝ) : u t = y := by
  obtain ⟨b, hb, h⟩ : ∃ b : ℝ, 0 < b ∧ Function.Periodic u b := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-a, neg_pos.mpr h, hp.neg⟩
    · exact ⟨a, h, hp⟩
  have ht : Tendsto (fun m : ℕ => t + m * b) atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
  have hty : Tendsto (fun _ : ℕ => u t) atTop (𝓝 y) := by
    refine (hu.comp ht).congr' (Eventually.of_forall fun m => ?_)
    simpa only [Function.comp_apply, nsmul_eq_mul] using h.nsmul m t
  exact tendsto_nhds_unique tendsto_const_nhds hty

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {n : ℕ}
  {Λ : Type} {p q : X × Λ}

/-- At fixed endpoints a stable trajectory has no isotropy at all. -/
theorem MorseTrajectory.automorphisms_eq_zero (σ : MorseTrajectory J f n Λ)
    (hn : ∀ i, ¬ ConstantPiece σ i) : σ.automorphisms = {0} := by
  haveI := M.hausdorff
  ext a
  constructor
  · intro h
    change a = 0
    funext i
    change a i = 0
    by_contra ha
    apply hn i
    refine ⟨(σ.crit i.succ, AN.FloerSimplex.vertex (σ.line.vertex i.succ)), fun t => ?_⟩
    exact Prod.ext
      (periodic_eq_end (σ.ends i).2 ha (fun s => (h i s).2.symm) t)
      (periodic_eq_end (σ.line.rightLimit i) ha (fun s => (h i s).1.symm) t)
  · rintro (rfl : a = 0) i t
    simp

theorem stable_iff_no_constant (σ : MorseTrajectory J f n Λ) :
    Stable σ ↔ ∀ i, ¬ ConstantPiece σ i := by
  constructor
  · exact fun h _ hc => not_stable_of_constantPiece hc h
  · intro hn
    unfold Stable
    rw [σ.automorphisms_eq_zero hn]
    exact Set.finite_singleton _

theorem stabilityStatement (J : CompatibleJ M) (f : X → ℝ) (n : ℕ) (Λ : Type) :
    StabilityStatement J f n Λ := fun _ σ => stable_iff_no_constant σ

theorem ConcatData.stable {k : ℕ} (D : ConcatData J f n Λ p q k) : Stable D.trajectory := by
  apply (stable_iff_no_constant _).2
  rintro i ⟨x, hx⟩
  obtain ⟨s, t, h | h⟩ := D.nonconstant i
  · exact h (congrArg Prod.fst ((hx s).trans (hx t).symm))
  · exact h (congrArg Prod.snd ((hx s).trans (hx t).symm))

/-- The concatenation map needs no separate stability witness. -/
def ConcatData.glue {k : ℕ} (D : ConcatData J f n Λ p q k) : MorseSpace J f n Λ p q :=
  D.class D.stable

theorem stratum_eq_glue_range (k : ℕ) :
    MorseSpace.stratum (J := J) (f := f) (n := n) (Λ := Λ) (p := p) (q := q) (k := k) =
      Set.range (fun D : ConcatData J f n Λ p q k => D.glue) := by
  rw [stratum_eq_concatenations]
  ext x
  constructor
  · rintro ⟨D, _, rfl⟩
    exact ⟨D, rfl⟩
  · rintro ⟨D, rfl⟩
    exact ⟨D, D.stable, rfl⟩

/-- No middle vertex can be deleted for n = 0 or 1. Thus the entire
ordinary one-dimensional boundary consists of matching pairs. -/
theorem pair_boundary_of_wehrheim (hn : n ≤ 1) (F : GradientFlow J f)
    (hF : IsMorseSmale F) (hw : WehrheimStatement J f n Λ F p q)
    (hd : trajectoryDimension E f n p.1 q.1 = 1) :
    ∃ A : TopologicalManifoldWithCorners (MorseSpace J f n Λ p q) 1,
      IsMorseCornerAtlas A ∧ cornerStratum _ 1 1 A.charts = brokenPairLocus J f n Λ p q := by
  have he := (hw hF).2.2.2
  rw [hd, show (1 : ℤ).toNat = 1 from rfl] at he
  obtain ⟨A, ha⟩ := he
  exact ⟨A, ha, (ha.ordinary_eq hn 1).trans (stratum_eq_concatenations 2)⟩

end ImplicitAtlas.Full.MC
end
