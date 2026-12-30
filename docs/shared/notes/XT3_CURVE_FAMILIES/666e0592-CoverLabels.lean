import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPatchMatch
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverStrip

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

def recorded (B : J → N) (r : ℝ) (P : J → Equiv.Perm (Fin d)) (L : J → Finset (Fin d))
    (V : F → Set N) (u : F → Fin d → N → M) (a : J → Fin d → ℂ → M)
    (label : Ports L → F × Fin d) : Prop :=
  ∀ k : Ports L,
    let z := sampleZ r (speeds P L k)
    let y := arcBase B P L k z
    y ∈ V (label k).1 ∧ u (label k).1 (label k).2 y = a k.1 k.2.val z

theorem labels_exist (hr : 0 < r) (hb : buffered B r) (hR : ∀ j, r ≤ R j)
    (hR' : ∀ j, R j ≤ 2*r)
    (hv : ∀ j z, r/2 < ‖z‖ → ‖z‖ < R j → v j z = f ((window (B j)).symm z))
    (ha : ∀ j, on_rim p r (R j) (v j) (P j) (L j) (a j))
    (hcov : shade B r ⊆ ⋃ j, V j) (hV : ∀ j, V j ⊆ W j)
    (hu : patches p f W u) :
    ∃ label : Ports L → F × Fin d, recorded B r P L V u a label := by
  classical
  have hl : ∀ k : Ports L, ∃ e : F × Fin d,
      let z := sampleZ r (speeds P L k)
      let y := arcBase B P L k z
      y ∈ V e.1 ∧ u e.1 e.2 y = a k.1 k.2.val z := by
    intro k
    have hz := sample_inside hr (speed_pos (P := P) k) (hR k.1)
    have hm := strip_sub hr hz
    have h := (arc_shade hr hb hR' k hm).mpr hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcov h)
    have he := (rim_project hr hb hR' hv ha k hm).2
    obtain ⟨i,hi⟩ := hu.2.2 j _ (hV _ hj) _ he
    exact ⟨(j,i),hj,hi⟩
  choose l h using hl
  exact ⟨l,h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
