import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stability
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Contractions

/-! The set-theoretic statements hold before any topology on coarse moduli
is chosen. Pardon Definition 9.1.1 including nodal and marked-point collisions. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n r : ℕ}

theorem stable_contraction (h : stableRange g n) (B : MarkedCurve g n) :
    ∃ (T : StableMarked g n) (p : B.curve.C → T.val.curve.C), Contraction B T.val p := by
  by_cases hs : ∀ K, ¬ unstableRational B K
  · exact ⟨⟨B, stableCriterion B h hs⟩, _, Contraction.iso (MarkedCurve.Iso.refl B)⟩
  push_neg at hs
  obtain ⟨K, hK⟩ := hs
  obtain ⟨C, p, hp, hcard⟩ := contractUnstableComponent g n h B K hK
  obtain ⟨T, q, hq⟩ := stable_contraction h C
  exact ⟨T, q ∘ p, Contraction.step hp hq⟩
termination_by Nat.card (ConnectedComponents B.curve.N)

theorem stabilization (h : stableRange g n) (r : ℕ) (B : MarkedCurve g (n+r)) :
    Nonempty (Stabilization (n := n) (r := r) B) := by
  obtain ⟨T, p, hp⟩ := stable_contraction h (dropAux (n := n) (r := r) B)
  exact ⟨⟨h, T, p, hp⟩⟩

theorem forgetSet (g n r : ℕ) : ForgetStabilizeStatement g n r := by
  intro hg
  constructor
  · intro x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep x
    obtain ⟨B, rfl⟩ := Quotient.exists_rep y
    obtain ⟨s⟩ := stabilization hg r B.val
    refine ⟨DMcoarsePoint _ s.target, ⟨B, s, rfl, rfl⟩, ?_⟩
    rintro _ ⟨C, t, h, rfl⟩
    exact target_eq_aux t s h
  · intro B
    obtain ⟨s⟩ := stabilization hg r B.val
    exact ⟨s, fun t => uniqueTarget (B := s.target) (C := t.target) s.contracts t.contracts⟩

theorem universalSet (g n : ℕ) : UniversalProjectionStatement g n := by
  intro h
  let s := fun B : StableMarked g (n+1) => Classical.choice (stabilization h 1 B.val)
  let f : StableClasses g (n+1) → PointedClasses g n :=
    Quotient.lift (fun B => Quotient.mk _ (lastImage B (s B)))
      (fun B C hBC => pointedImageCongr g n h B C (s B) (s C) (Quotient.sound hBC))
  have hf : ∀ B : StableMarked g (n+1), ∀ t : Stabilization (n := n) (r := 1) B.val,
      f (DMcoarsePoint _ B) = Quotient.mk _ (lastImage B t) :=
    fun B t => pointedImageCongr g n h B B (s B) t rfl
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨B, rfl⟩ := Quotient.exists_rep x
    obtain ⟨C, rfl⟩ := Quotient.exists_rep y
    exact pointedImageInjective g n h B C (s B) (s C) he
  have ho : Function.Surjective f := by
    intro z
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    obtain ⟨B, t, ht⟩ := pointedImageSurjective g n h w
    exact ⟨DMcoarsePoint _ B, (hf B t).trans ht⟩
  refine ⟨Equiv.ofBijective f ⟨hi, ho⟩, fun B => ⟨⟨s B⟩, fun t => ⟨hf B t, ?_⟩⟩⟩
  exact congrArg (UniversalCurve.coarseProjQuot _) (hf B t)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
