import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Atlas

/-!
# Uniform separation of marked points in a disc atlas

A first step towards properness of the isomorphism family (Deligne-Mumford 1969, Theorem
(1.11)).  Near a point `b` of the base of a curve family, two marked points with different
labels cannot lie in one small coordinate disc of an atlas depending continuously on the base
point.

Only the continuity of the disc maps and the distinctness of the marked points are used: the
set of pairs of disc coordinates carrying two different marks is compact over a relatively
compact neighbourhood and avoids the diagonal.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Metric Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Separation

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

/-- Near `b`, a disc of radius `d` in any coordinate disc carries at most one marked point. -/
theorem uniform_mark_separation :
    ∀ (g n : ℕ) (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∃ (V₁ : Set F.B) (d : ℝ), IsOpen V₁ ∧ b ∈ V₁ ∧ IsCompact (closure V₁) ∧ closure V₁ ⊆ V₀ ∧
        0 < d ∧ d ≤ 1 ∧
        ∀ a ∈ V₁, ∀ j : Fin m, ∀ c : ℂ, ‖c‖ ≤ 2 → ∀ s t : Fin n,
          (∃ w ∈ closedBall c d, Ψ j w a = F.F.mark s a) →
          (∃ w' ∈ closedBall c d, Ψ j w' a = F.F.mark t a) → s = t := by
  intro g n F _ b V₀ m Ψ hV₀ hbV₀ hΨ _
  haveI := F.geom.base_hausdorff
  haveI := F.geom.total_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  obtain ⟨V₁, hV₁, hbV₁, hsub, hcpt⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := b)) hV₀ (singleton_subset_iff.2 hbV₀)
  set K : Set (ℂ × ℂ × F.B) :=
    closedBall (0 : ℂ) 3 ×ˢ (closedBall (0 : ℂ) 3 ×ˢ closure V₁) with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod hcpt)
  have h34 : closedBall (0 : ℂ) 3 ⊆ ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num)
  have hΨ1 : ∀ j, ContinuousOn (fun q : ℂ × ℂ × F.B => Ψ j q.1 q.2.2) K := fun j =>
    (hΨ j).comp (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => ⟨h34 hq.1, hsub hq.2.2⟩
  have hΨ2 : ∀ j, ContinuousOn (fun q : ℂ × ℂ × F.B => Ψ j q.2.1 q.2.2) K := fun j =>
    (hΨ j).comp ((continuous_fst.comp continuous_snd).prod_mk
      (continuous_snd.comp continuous_snd)).continuousOn
      fun q hq => ⟨h34 hq.2.1, hsub hq.2.2⟩
  have hmark : ∀ s : Fin n, ContinuousOn (fun q : ℂ × ℂ × F.B => F.F.mark s q.2.2) K := fun s =>
    ((F.F.mark_continuous s).comp (continuous_snd.comp continuous_snd)).continuousOn
  -- pairs of coordinates of the `j`-th disc carrying the marks `s` and `t`
  set P : Fin m → Fin n → Fin n → Set (ℂ × ℂ × F.B) := fun j s t =>
    (K ∩ (fun q => (Ψ j q.1 q.2.2, F.F.mark s q.2.2)) ⁻¹' diagonal F.T) ∩
      (K ∩ (fun q => (Ψ j q.2.1 q.2.2, F.F.mark t q.2.2)) ⁻¹' diagonal F.T) with hP
  have hPc : ∀ j s t, IsCompact (P j s t) := by
    intro j s t
    have h1 : IsClosed (K ∩ (fun q => (Ψ j q.1 q.2.2, F.F.mark s q.2.2)) ⁻¹' diagonal F.T) :=
      ((hΨ1 j).prod (hmark s)).preimage_isClosed_of_isClosed hKc.isClosed isClosed_diagonal
    have h2 : IsClosed (K ∩ (fun q => (Ψ j q.2.1 q.2.2, F.F.mark t q.2.2)) ⁻¹' diagonal F.T) :=
      ((hΨ2 j).prod (hmark t)).preimage_isClosed_of_isClosed hKc.isClosed isClosed_diagonal
    exact hKc.of_isClosed_subset (h1.inter h2) fun q hq => hq.1.1
  set S : Set (ℂ × ℂ × F.B) :=
    ⋃ x : {x : Fin m × Fin n × Fin n // x.2.1 ≠ x.2.2}, P x.1.1 x.1.2.1 x.1.2.2 with hS
  have hSc : IsCompact S := isCompact_iUnion fun x => hPc _ _ _
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S, δ ≤ ‖q.1 - q.2.1‖ := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => absurd hq (h ▸ Set.not_mem_empty q)⟩
    obtain ⟨q₀, hq₀, hmin⟩ := hSc.exists_isMinOn h
      ((continuous_fst.sub (continuous_fst.comp continuous_snd)).norm).continuousOn
    refine ⟨‖q₀.1 - q₀.2.1‖, norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_), fun q hq => hmin hq⟩
    obtain ⟨⟨⟨j, s, t⟩, hst⟩, h1, h2⟩ := mem_iUnion.1 hq₀
    apply hst
    apply F.F.distinct q₀.2.2
    have e1 : Ψ j q₀.1 q₀.2.2 = F.F.mark s q₀.2.2 := h1.2
    have e2 : Ψ j q₀.2.1 q₀.2.2 = F.F.mark t q₀.2.2 := h2.2
    show F.F.mark s q₀.2.2 = F.F.mark t q₀.2.2
    rw [← e1, ← e2, he]
  obtain ⟨δ, hδ0, hδS⟩ := hδ
  refine ⟨V₁, min 1 (δ / 3), hV₁, hbV₁ rfl, hcpt, hsub, lt_min one_pos (by positivity),
    min_le_left _ _, ?_⟩
  rintro a ha j c hc s t ⟨w, hw, hws⟩ ⟨w', hw', hwt⟩
  by_contra hst
  have h3 : ∀ z ∈ closedBall c (min 1 (δ / 3)), z ∈ closedBall (0 : ℂ) 3 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    rw [mem_closedBall, dist_eq_norm] at hz
    have h4 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa using norm_add_le (z - c) c
    have h5 : ‖z - c‖ ≤ 1 := hz.trans (min_le_left _ _)
    linarith
  have hqK : ((w, w', a) : ℂ × ℂ × F.B) ∈ K := ⟨h3 w hw, h3 w' hw', subset_closure ha⟩
  have hq : ((w, w', a) : ℂ × ℂ × F.B) ∈ S :=
    mem_iUnion.2 ⟨⟨(j, s, t), hst⟩, ⟨hqK, hws⟩, ⟨hqK, hwt⟩⟩
  have h6 := hδS _ hq
  have h7 : ‖w - w'‖ ≤ min 1 (δ / 3) + min 1 (δ / 3) := by
    rw [← dist_eq_norm]
    refine (dist_triangle_right w w' c).trans (add_le_add ?_ ?_)
    · exact mem_closedBall.1 hw
    · exact mem_closedBall.1 hw'
  have h8 : min 1 (δ / 3) ≤ δ / 3 := min_le_right _ _
  linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Separation
