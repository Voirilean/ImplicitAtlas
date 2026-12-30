import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Incidence

/-! Use a cutoff for the topological realization. Near the centre it is identically one,
and away from the centre the complex structure is read solely from the old space. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {X : Type} [TopologicalSpace X]

structure Window (X : Type) [TopologicalSpace X] where
  D : Set X
  opened : IsOpen D
  z : X → ℂ
  w : X → ℂ
  hz : ContinuousOn z D
  hw : ContinuousOn w D
  c : X → ℂ
  hc : Continuous c
  outside : ∀ x ∉ D, ∀ᶠ y in 𝓝 x, c y = 0
  inside : ∀ x ∈ D, z x = 0 → ∀ᶠ y in 𝓝 x, c y = 1

namespace Window
variable (A : Window X)

def record (x : X) (s : RiemannSphere) : Prop :=
  (x ∈ A.D → inc (A.z x) (A.c x * A.w x) s) ∧ (x ∉ A.D → s = OnePoint.infty)

theorem in_D {x : X} (hx : x ∈ A.D) (s : RiemannSphere) :
    A.record x s ↔ inc (A.z x) (A.c x * A.w x) s :=
  ⟨fun h => h.1 hx, fun h => ⟨fun _ => h, fun e => False.elim (e hx)⟩⟩

theorem not_D {x : X} (hx : x ∉ A.D) (s : RiemannSphere) :
    A.record x s ↔ s = OnePoint.infty :=
  ⟨fun h => h.2 hx, fun h => ⟨fun e => False.elim (hx e), fun _ => h⟩⟩

theorem near_centre {x : X} (hx : x ∈ A.D) (hc : A.c x = 1) (s : RiemannSphere) :
    A.record x s ↔ inc (A.z x) (A.w x) s := by
  rw [A.in_D hx,hc,one_mul]

theorem at_centre {x : X} (hx : x ∈ A.D) (hz : A.z x = 0) (s : RiemannSphere) :
    A.record x s ↔ inc 0 (A.w x) s := by
  rw [A.near_centre hx (A.inside x hx hz).self_of_nhds,hz]

theorem cutoff_zero {x : X} (hc : A.c x = 0) (s : RiemannSphere) :
    A.record x s ↔ s = OnePoint.infty := by
  by_cases hx : x ∈ A.D
  · have hz : A.z x ≠ 0 := fun e =>
      zero_ne_one (hc.symm.trans (A.inside x hx e).self_of_nhds)
    rw [A.in_D hx,hc,zero_mul,inc_at_zero hz]
  exact A.not_D hx s

def graph : Set (X × RiemannSphere) := {p | A.record p.1 p.2}

theorem closed : IsClosed A.graph := by
  rw [isClosed_iff_frequently]
  intro p hp
  have hf : ContinuousAt Prod.fst p := continuousAt_fst
  have hs : ContinuousAt Prod.snd p := continuousAt_snd
  by_cases hx : p.1 ∈ A.D
  · apply (A.in_D hx p.2).mpr
    have h := A.opened.mem_nhds hx
    refine inc_limit ((A.hz.continuousAt h).comp hf)
      (((A.hc.continuousAt).mul (A.hw.continuousAt h)).comp hf) hs ?_
    exact (hp.and_eventually (show ∀ᶠ y in 𝓝 p, y.1 ∈ A.D from hf h)).mono fun y hy => (A.in_D hy.2 y.2).mp hy.1
  apply (A.not_D hx p.2).mpr
  by_contra h
  obtain ⟨q,hq,hc,he⟩ := (hp.and_eventually
    ((hf.eventually (A.outside _ hx)).and (hs.eventually_ne h))).exists
  exact he ((A.cutoff_zero hc q.2).mp hq)

abbrev T := ↥A.graph
def down (p : A.T) : X := p.val.1
def line (p : A.T) : RiemannSphere := p.val.2

theorem eqn (p : A.T) : A.record (A.down p) (A.line p) := p.property

theorem down_cont : Continuous A.down := continuous_fst.comp continuous_subtype_val
theorem line_cont : Continuous A.line := continuous_snd.comp continuous_subtype_val

theorem surj : Function.Surjective A.down := by
  intro x
  by_cases hx : x ∈ A.D
  · obtain ⟨s,hs⟩ := inc_exists (A.z x) (A.c x * A.w x)
    exact ⟨⟨(x,s),(A.in_D hx s).mpr hs⟩,rfl⟩
  exact ⟨⟨(x,OnePoint.infty),(A.not_D hx _).mpr rfl⟩,rfl⟩

end Window
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup
