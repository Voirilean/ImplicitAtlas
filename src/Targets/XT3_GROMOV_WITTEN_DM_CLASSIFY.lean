import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.DMClassify.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- Deligne–Mumford · 任意全纯曲线图连续映入与 D 相容的粗模空间和通用曲线 -/
theorem verify_XT3_GROMOV_WITTEN_DM_CLASSIFY :
    ∀ {X : Type} [TopologicalSpace X] (D : GraphMetrics X), D.DMCompatible →
    (∀ (g k : ℕ) (P : DM.CurvePatch g k), CurvePatchHolomorphic P →
      (letI := D.curves.curves g k
       Continuous P.base) ∧
      (letI := D.curves.points g k
       Continuous P.total)) ∧
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) :=
  @ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.proved
