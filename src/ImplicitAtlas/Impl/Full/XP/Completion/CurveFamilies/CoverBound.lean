import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCritical
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSphere
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSurface

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

variable {p : M} {f : M → ℂ} {d : ℕ}

theorem Pole.finite_fibres (hf : Pole f p d) (t : RiemannSphere) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ toSphere f p x = t) ∧ S.card ≤ d ∧ S.Nonempty := by
  classical
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨{p},fun x => ?_,by simpa using hf.1,by simp⟩
    by_cases hx : x = p
    · subst x
      simp [at_pole]
    simp [away hx,hx]
  | coe t =>
    obtain ⟨S,hS,hc,hn⟩ := hf.fibres t
    refine ⟨S,fun x => ?_,hc,hn⟩
    rw [hS]
    by_cases hx : x = p
    · subst x
      simp [at_pole]
    simp [away hx,hx]

theorem bounded_projection {g n : ℕ} (A : StableMarked g n)
    (hn : A.val.curve.nodes = ∅) (p : A.val.curve.N) :
    ∃ (F : A.val.curve.N → RiemannSphere) (S : Finset A.val.curve.N),
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F ∧ F p = OnePoint.infty ∧
      (∀ t, ∃ T : Finset A.val.curve.N, (∀ x, x ∈ T ↔ F x = t) ∧
        T.card ≤ g+1 ∧ T.Nonempty) ∧ S.card ≤ 3*g+1 ∧
      ∀ x ∉ S, ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
        deriv u (chartAt ℂ x x) ≠ 0 ∧ ∀ᶠ z in 𝓝 (chartAt ℂ x x),
          F ((chartAt ℂ x).symm z) = OnePoint.some (u z) := by
  classical
  let e := normalizeSmooth A.val.curve hn
  haveI := A.val.curve.connected
  haveI := e.symm.surjective.connectedSpace e.symm.continuous
  have hg : Module.finrank ℂ (diffSpace A.val.curve.N 1 0) = g := by
    have hh := geometricGenus A hn inferInstance
    rw [(holDiff_finrank A.val.curve.N).2] at hh
    omega
  obtain ⟨f,d,hd,hf⟩ := surface_pole A hn p
  obtain ⟨S,hS,hc⟩ := hf.critical g hg
  refine ⟨toSphere f p,insert p S,hf.holomorphic,at_pole f p,?_,?_,?_⟩
  · intro t
    obtain ⟨T,hT,hc',hne⟩ := hf.finite_fibres t
    exact ⟨T,hT,le_trans hc' hd,hne⟩
  · have := Finset.card_insert_le p S
    omega
  intro x hx
  have hxp : x ≠ p := fun h => hx (Finset.mem_insert.mpr (.inl h))
  have hdf : df f x ≠ 0 := fun h => hx (Finset.mem_insert.mpr (.inr ((hS x).mpr ⟨hxp,h⟩)))
  refine ⟨localFunc f x,hf.2.2 x hxp,hdf,?_⟩
  have hcont := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  filter_upwards [hcont.eventually_ne (show (chartAt ℂ x).symm (chartAt ℂ x x) ≠ p by
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact hxp)] with z hz
  exact away hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
