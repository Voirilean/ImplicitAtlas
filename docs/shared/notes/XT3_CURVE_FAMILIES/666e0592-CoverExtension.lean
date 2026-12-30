import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverExtend

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {N J M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace M] [ChartedSpace ℂ M]
  {d : ℕ} {r : ℝ} {B : J → N} {R : J → ℝ}
  {P : J → Equiv.Perm (Fin d)} {L : J → Finset (Fin d)}
  {p : M → X} {f : N → X} {v : J → ℂ → X} {a : J → Fin d → ℂ → M}
variable {M' X' : Type} [TopologicalSpace M'] [ChartedSpace ℂ M']
  {p' : M' → X'} {f' : N → X'} {v' : J → ℂ → X'} {a' : J → Fin d → ℂ → M'}
  {g : M → M'}

theorem extend_hol
    (hr : 0 < r) (hb : buffered B r) (hR : ∀ j, r ≤ R j) (hR' : ∀ j, R j ≤ 2*r)
    (hi : InjOn f (openRegion B r))
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = f ((window (B j)).symm z))
    (ha : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (a j))
    (hv' : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v' j z = f' ((window (B j)).symm z))
    (ha' : ∀ j, on_rim p' r (R j) (v' j) (P j) (L j) (a' j))
    (ho : IsOpen (lower B r f p))
    (hg : ∀ y ∈ shade B r, ∀ x, p x = f y →
      p' (g x) = f' y ∧ ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g x)
    (hm : ∀ k : Ports L, ∀ z ∈ collar (speeds P L k) (5*r/8) (R k.1),
      g (endpoint L a k z) = endpoint L a' k z) :
    ∃ G : M → M', (∀ x ∈ lower B r f p, G x = g x) ∧
      (∀ k : Ports L, ∀ z ∈ rimSet P L r R k, G (endpoint L a k z) = endpoint L a' k z) ∧
      MapsTo G (exterior B r f p) (exterior B r f' p') ∧
      ∀ x ∈ exterior B r f p, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω G x := by
  have hsi : ∀ k, InjOn (endpoint L a k) (rimSet P L r R k) :=
    fun k => (ha k.1).2.2.1 _ k.2.property
  have hme : ∀ k z, z ∈ rimSet P L r R k → endpoint L a k z ∈ lower B r f p →
      g (endpoint L a k z) = endpoint L a' k z :=
    fun k z hz hh => hm k z ((lower_iff hr hb hR' hi hv ha k hz).mp hh)
  obtain ⟨G,hG,hG'⟩ := extend_map hsi (rim_disjoint hr hb hR' hi hv ha) hme
  refine ⟨G,hG,hG',?_,?_⟩
  · intro x hx
    rcases decompose_exterior hr hR hv ha hx with h|⟨k,z,hz,rfl⟩
    · rw [hG x h]
      obtain ⟨y,hy,he⟩ := h
      exact ⟨y,shade_sub hr hy,(hg y hy x he.symm).1.symm⟩
    rw [hG' k z hz]
    obtain ⟨hy,he⟩ := rim_project hr hb hR' hv' ha' k hz
    exact ⟨_,hy,he.symm⟩
  intro x hx
  rcases decompose_exterior hr hR hv ha hx with h|⟨k,z,hz,rfl⟩
  · have hne := ho.mem_nhds h
    obtain ⟨y,hy,he⟩ := h
    apply (hg y hy x he.symm).2.congr_of_eventuallyEq
    filter_upwards [hne] with w hw
    exact hG w hw
  exact transfer_hol (collar_open _ _ _) (hsi k)
    ((ha k.1).2.1 _ k.2.property) ((ha' k.1).2.1 _ k.2.property) (hG' k) hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
