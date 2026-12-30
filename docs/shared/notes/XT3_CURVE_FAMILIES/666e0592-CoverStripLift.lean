import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverLabels

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {N J F M X : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace M] [ChartedSpace ℂ M]
  {d : ℕ} {r : ℝ} {B : J → N} {R : J → ℝ}
  {P : J → Equiv.Perm (Fin d)} {L : J → Finset (Fin d)}
  {p : M → X} {f : N → X} {v : J → ℂ → X} {a : J → Fin d → ℂ → M}
  {V W : F → Set N} {u : F → Fin d → N → M}
variable {M' X' : Type} [TopologicalSpace M'] [ChartedSpace ℂ M'] [TopologicalSpace X']
  {p' : M' → X'} {f' : N → X'} {v' : J → ℂ → X'} {a' : J → Fin d → ℂ → M'}
  {u' : F → Fin d → N → M'} {D' : Set X'} {g : M → M'}

theorem strip_match (hr : 0 < r) (hb : buffered B r) (hR : ∀ j, r ≤ R j)
    (hR' : ∀ j, R j ≤ 2*r)
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = f ((window (B j)).symm z))
    (ha : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (a j))
    (hv' : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v' j z = f' ((window (B j)).symm z))
    (ha' : ∀ j, on_rim p' r (R j) (v' j) (P j) (L j) (a' j))
    (hT' : ∀ x : D', ∃ T : Trivialization (Fin d) (restricted p' D'), x ∈ T.baseSet)
    (hreg : MapsTo f' (openRegion B r) D')
    (hcov : shade B r ⊆ ⋃ j, V j)
    {label : Ports L → F × Fin d}
    (hl : recorded B r P L V u a label) (hl' : recorded B r P L V u' a' label)
    (hg : ∀ j i y, y ∈ V j → g (u j i y) = u' j i y)
    (hg' : ∀ y ∈ ⋃ j, V j, ∀ x, p x = f y →
      p' (g x) = f' y ∧ ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g x)
    (k : Ports L) :
    ∀ z ∈ collar (speeds P L k) (5*r/8) (R k.1), g (a k.1 k.2.val z) = a' k.1 k.2.val z := by
  let U := collar (speeds P L k) (5*r/8) (R k.1)
  let y := arcBase B P L k
  let m := a k.1 k.2.val
  let m' := a' k.1 k.2.val
  have hm : ∀ z ∈ U, p' (g (m z)) = f' (y z) ∧
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (m z) := by
    intro z hz
    have h := strip_sub hr hz
    exact hg' _ (hcov ((arc_shade hr hb hR' k h).mpr hz)) _ (rim_project hr hb hR' hv ha k h).2
  have h₁ : ContinuousOn (g ∘ m) U := fun z hz =>
    ((hm z hz).2.continuousAt.comp
      ((ha k.1).2.1 _ k.2.property z (strip_sub hr hz)).continuousAt).continuousWithinAt
  have h₂ : ContinuousOn m' U := fun z hz =>
    ((ha' k.1).2.1 _ k.2.property z (strip_sub hr hz)).continuousAt.continuousWithinAt
  have h₃ : ∀ z ∈ U, p' ((g ∘ m) z) = p' (m' z) := fun z hz =>
    (hm z hz).1.trans (rim_project hr hb hR' hv' ha' k (strip_sub hr hz)).2.symm
  have h₄ : ∀ z ∈ U, p' ((g ∘ m) z) ∈ D' := by
    intro z hz
    rw [Function.comp_apply,(hm z hz).1]
    exact hreg (rim_project hr hb hR' hv' ha' k (strip_sub hr hz)).1
  have he : (g ∘ m) (sampleZ r (speeds P L k)) = m' (sampleZ r (speeds P L k)) :=
    (congrArg g (hl k).2).symm.trans ((hg _ _ _ (hl k).1).trans (hl' k).2)
  intro z hz
  exact regular_lift_equal hT' (collar_connected (speed_pos k) _ _) h₁ h₂ h₃ h₄
    (sample_inside hr (speed_pos k) (hR k.1)) hz he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
