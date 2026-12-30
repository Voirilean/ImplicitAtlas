import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPins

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

variable [ChartedSpace ℂ T] (hg : ∀ k, chartAt ℂ (g k 0) = (g k).symm)

variable {l : ℕ} (u : Fin l → T)
variable {m : ℕ} (q : Fin (n+m) → T)
    (hu : ∀ j, chartAt ℂ (u j) (u j) = 0)
    (ht : ∀ j, Metric.closedBall 0 C.ρ ⊆ (chartAt ℂ (u j)).target)
    (hv : ∀ j, (chartAt ℂ (u j)).symm '' Metric.closedBall 0 C.ρ ⊆ reserve C g \ range q)
    (hw : Pairwise (fun j k => Disjoint ((chartAt ℂ (u j)).symm '' Metric.closedBall 0 C.ρ)
        ((chartAt ℂ (u k)).symm '' Metric.closedBall 0 C.ρ)))


theorem half_patch {i : ℕ} (S : Setup T i) (he : S.ρ = C.ρ) (j : Fin i) :
    S.K j ⊆ patch C (S.p j) := by
  apply image_mono
  exact Metric.closedBall_subset_closedBall (by rw [he];linarith [C.H.pos])

include hs hd hg hu ht hv hw in
theorem pin_setup {i : ℕ} (b : Fin i ≃ Shift C d ⊕ Fin l)
    {φ : Fin n → MarkIndex C D} (hq : placed C g φ q) :
    ∃ S : Setup T i, S.ρ = C.ρ ∧ (∀ j, S.p j = pin C g u (b j)) ∧
      (∀ j, q j ∈ S.O) ∧ (∀ j, points C D g j ∈ S.O) := by
  let S : Setup T i :=
    { p := pin C g u ∘ b
      ρ := C.ρ
      pos := C.H.pos
      sub := fun j => pin_sub C g hs hg u hu ht (b j)
      disj := fun j k hjk => pin_disjoint C g hs hd hg u q hu hv hw (b.injective.ne hjk) }
  refine ⟨S,rfl,fun _ => rfl,?_,?_⟩
  · intro j hj
    obtain ⟨k,hk⟩ := mem_iUnion.mp hj
    have h : q j ∈ patch C (pin C g u (b k)) := half_patch C S rfl k hk
    rcases he : b k with a|a
    · rw [he,pin_region C g hs hg] at h
      exact placed_avoids C g hs hd hq j (fun _ h' => Sum.inl_ne_inr (congrArg Sigma.fst h')) h
    rw [he] at h
    change q j ∈ patch C (u a) at h
    rw [patch,hu] at h
    exact (hv _ h).2 (mem_range_self _)
  intro j hj
  obtain ⟨k,hk⟩ := mem_iUnion.mp hj
  have h : points C D g j ∈ patch C (pin C g u (b k)) := half_patch C S rfl k hk
  have hm := origin_in C g (nodeIndex C D j.1 j.2)
  rcases he : b k with a|a
  · rw [he,pin_region C g hs hg] at h
    exact Sum.inl_ne_inr (congrArg Sigma.fst (island_unique C g hs hd h hm))
  rw [he] at h
  change points C D g j ∈ patch C (u a) at h
  rw [patch,hu] at h
  exact not_reserved C g _ hm (hv _ h).1

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
