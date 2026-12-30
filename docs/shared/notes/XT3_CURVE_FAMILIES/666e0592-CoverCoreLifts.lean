import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverStripLift

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {N J M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace M] [ChartedSpace ℂ M]
  {d : ℕ} {r : ℝ} {B : J → N} {R : J → ℝ}
  {P : J → Equiv.Perm (Fin d)} {L : J → Finset (Fin d)}
  {p : M → X} {f : N → X} {v : J → ℂ → X} {a : J → Fin d → ℂ → M}

def lower (B : J → N) (r : ℝ) (f : N → X) (p : M → X) := p ⁻¹' (f '' shade B r)

abbrev rimSet (P : J → Equiv.Perm (Fin d)) (L : J → Finset (Fin d))
    (r : ℝ) (R : J → ℝ) (k : Ports L) := collar (speeds P L k) (r/2) (R k.1)

abbrev endpoint (L : J → Finset (Fin d)) (a : J → Fin d → ℂ → M)
    (k : Ports L) := a k.1 k.2.val

omit [ChartedSpace ℂ M] in
theorem lower_open [Finite J] [T2Space N] [TopologicalSpace X] (hr : 0 < r) (hb : buffered B r)
    (ho : ∀ U ⊆ openRegion B r, IsOpen U → IsOpen (f '' U)) (hp : Continuous p) :
    IsOpen (lower B r f p) :=
  (ho _ (shade_sub hr) (outside_open hb (by linarith))).preimage hp

theorem decompose_exterior (hr : 0 < r)
    (hR : ∀ j, r ≤ R j)
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = f ((window (B j)).symm z))
    (ha : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (a j))
    {x : M} (hx : x ∈ exterior B r f p) :
    x ∈ lower B r f p ∨ ∃ k : Ports L, ∃ z ∈ rimSet P L r R k, endpoint L a k z = x := by
  by_cases h : x ∈ nucleus B r f p
  · exact Or.inl (preimage_mono (image_mono (shade_core hr)) h)
  obtain ⟨k,z,hz,_,he⟩ := rim_fill hr hR hv ha hx h
  exact Or.inr ⟨k,z,hz,he⟩

theorem lower_iff (hr : 0 < r) (hb : buffered B r) (hR' : ∀ j, R j ≤ 2*r)
    (hi : InjOn f (openRegion B r))
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = f ((window (B j)).symm z))
    (ha : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (a j))
    (k : Ports L) {z : ℂ} (hz : z ∈ rimSet P L r R k) :
    endpoint L a k z ∈ lower B r f p ↔ z ∈ collar (speeds P L k) (5*r/8) (R k.1) := by
  obtain ⟨h₁,h₂⟩ := rim_project hr hb hR' hv ha k hz
  rw [← arc_shade hr hb hR' k hz]
  constructor
  · rintro ⟨x,hx,he⟩
    have h := hi (shade_sub hr hx) h₁ (he.trans h₂)
    exact show arcBase B P L k z ∈ shade B r from congrArg (fun y => y ∈ shade B r) h |>.mp hx
  exact fun h => ⟨_,h,h₂.symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
