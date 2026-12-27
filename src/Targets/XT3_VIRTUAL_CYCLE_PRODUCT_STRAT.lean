import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_PRODUCT_STRAT :
  ((∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S₁ S₂ : Type} [PartialOrder S₁]
    [PartialOrder S₂] (σ₁ : Stratification X S₁) (σ₂ : Stratification Y S₂),
    ProductStratificationStatement σ₁ σ₂) ∧
    (∀ {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ}
    (O₁ : StratumOrientationData S₁ dim₁) (O₂ : StratumOrientationData S₂ dim₂),
    ProductOrientationStatement O₁ O₂)) ∧
  (∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    [Fintype S₁] [Fintype S₂] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e),
    ProductStratifiedAtlasStatement SA SB) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.ProductStrat.proved
