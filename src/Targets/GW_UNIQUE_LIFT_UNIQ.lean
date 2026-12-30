import ImplicitAtlas.Impl.Full.GW.LiftUniqueness.Main

open Filter Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

theorem verify_GW_UNIQUE_LIFT_UNIQ
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Vertical.Model a k p}
    (c : Vertical.Coordinates M)
    {U₁ U₂ : Set M.U} (h₁ : U₁ ∈ 𝓝 (0 : M.U)) (h₂ : U₂ ∈ 𝓝 (0 : M.U))
    {φ ψ : M.U → Vertical.Lifts a}
    (hφ : Vertical.ExtendsOn c U₁ φ) (hψ : Vertical.ExtendsOn c U₂ ψ) :
    φ =ᶠ[𝓝 (0 : M.U)] ψ :=
  ImplicitAtlas.Full.GW.LiftUniqueness.extendsOn_eventuallyEq c h₁ h₂ hφ hψ

theorem verify_GW_UNIQUE_LIFT_UNIQ_uniqueLift
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} {M : Vertical.Model a k p}
    (c : Vertical.Coordinates M)
    (h : ∃ φ, Vertical.Extends c φ) : Vertical.UniqueLift c :=
  ImplicitAtlas.Full.GW.LiftUniqueness.uniqueLift_of_extends c h
