import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverIsland
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPairStable

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r n d : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ)
    {D : Decoration C d} {T : Type} [TopologicalSpace T]
    (g : LiftedSite C D → PartialHomeomorph ℂ T)
variable (hs : ∀ k, (g k).source = cap (exponent C D k) (limitRadius C k.1))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target))

def placed (φ : Fin n → MarkIndex C D) {m : ℕ} (q : Fin (n+m) → T) : Prop :=
  (∀ j, q (finSumFinEquiv (.inl j : Fin n ⊕ Fin m)) = g (markIndex C D (φ j)) 0) ∧
  (∀ j, q (finSumFinEquiv (.inr j : Fin n ⊕ Fin m)) ∈ reserve C g)

include hs hd in
theorem placed_avoids {m : ℕ} {q : Fin (n+m) → T} {φ : Fin n → MarkIndex C D}
    (hq : placed C g φ q) (j : Fin (n+m)) {k : LiftedSite C D}
    (h : ∀ l, k ≠ markIndex C D l) :
    q j ∉ island C g k := by
  intro hj
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  rcases i with i|i
  · rw [hq.1] at hj
    exact h _ (island_unique C g hs hd hj (origin_in C g _))
  exact not_reserved C g k hj (hq.2 i)

include hs hd in
theorem placed_free {m : ℕ} {q : Fin (n+m) → T} {φ : Fin n → MarkIndex C D}
    (hq : placed C g φ q) (j : Fin (n+m)) : q j ∉ range (points C D g) := by
  rintro ⟨⟨e,v⟩,he⟩
  apply placed_avoids C g hs hd hq j (k := nodeIndex C D e v)
  · intro l h
    exact Sum.inl_ne_inr (Sum.inr.inj (congrArg Sigma.fst h))
  rw [← he]
  exact origin_in C g _

include hs hd in
theorem place_marks [Nonempty T] [T2Space T] [CompactSpace T] [ChartedSpace ℂ T]
    (φ : Fin n → MarkIndex C D) (hφ : Function.Injective φ)
    (t : ℕ) :
    ∃ (m : ℕ) (q : Fin (n+m) → T), t+3 ≤ m ∧ Function.Injective q ∧
      placed C g φ q ∧ ∀ c : ConnectedComponents T,
        ∃ u : Fin 3 → Fin (n+m), Function.Injective u ∧
          ∀ j, ConnectedComponents.mk (q (u j)) = c := by
  have ho : IsOpen (reserve C g) :=
    spare_open _ _ _ (speed_ge C D) (radius_ge C D) hs
  have hm := spare_meets _ _ _ (speed_ge C D) (radius_ge C D) hs hd
  have hi := centres_injective (speed_ge C D) (radius_ge C D) hs hd
  obtain ⟨m,q,hm',hq,h₀,h₁,h₂⟩ :=
    Pairing.extend_marks ho hm _ (hi.comp ((mark_injective C D).comp hφ))
      (fun j => not_reserved C g _ (origin_in C g _)) t
  exact ⟨m,q,hm',hq,⟨h₀,h₁⟩,h₂⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
