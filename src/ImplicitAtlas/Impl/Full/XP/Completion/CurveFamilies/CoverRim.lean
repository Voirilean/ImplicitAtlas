import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSeal

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {M X : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {d : ℕ} {p : M → X} {r R : ℝ} {v : ℂ → X} {P : Equiv.Perm (Fin d)}
    {L : Finset (Fin d)} {u : Fin d → ℂ → M}

/-- Restriction of one local covering to the outer collar. The data
retained on the inner boundary are used for closedness of the gluing graph. -/
def on_rim (p : M → X) (r R : ℝ) (v : ℂ → X) (P : Equiv.Perm (Fin d))
    (L : Finset (Fin d)) (u : Fin d → ℂ → M) : Prop :=
  (∀ l ∈ L, ∀ z, r/2 ≤ ‖z ^ degreeAt P l‖ → ‖z ^ degreeAt P l‖ < R →
    ContinuousAt (u l) z ∧ p (u l z) = v (z ^ degreeAt P l)) ∧
  (∀ l ∈ L, ∀ z ∈ collar (degreeAt P l) (r/2) R,
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u l) z) ∧
  (∀ l ∈ L, InjOn (u l) (collar (degreeAt P l) (r/2) R)) ∧
  (∀ l ∈ L, ∀ k ∈ L, l ≠ k → Disjoint
    (u l '' collar (degreeAt P l) (r/2) R) (u k '' collar (degreeAt P k) (r/2) R)) ∧
  (∀ w : ℂ, r/2 < ‖w‖ → ‖w‖ < R → ∀ x, p x = v w →
    ∃ l ∈ L, ∃ z : ℂ, z ^ degreeAt P l = w ∧ u l z = x)

theorem rim_chart
    (c : Fin d → PartialHomeomorph ℂ M)
    (hsub : ∀ l z, r/2 ≤ ‖z ^ degreeAt P l‖ → ‖z ^ degreeAt P l‖ < R → z ∈ (c l).source)
    (hhol : ∀ l z, z ∈ (c l).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c l) z)
    (hp : ∀ l z, z ∈ (c l).source → p (c l z) = v (z ^ degreeAt P l))
    (hd : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → Disjoint (c l).target (c k).target)
    (hcov : ∀ w : ℂ, r/2 < ‖w‖ → ‖w‖ < R → ∀ x, p x = v w →
      ∃ l ∈ L, x ∈ (c l).target)
    (he : ∀ l z, z ∈ (c l).source → ∀ w : ℂ, r/2 < ‖w‖ → ‖w‖ < R →
      v (z ^ degreeAt P l) = v w → z ^ degreeAt P l = w) :
    on_rim p r R v P L (fun l => c l) := by
  have hs : ∀ l, collar (degreeAt P l) (r/2) R ⊆ (c l).source := by
    intro l z hz
    exact hsub l z hz.2.1.le hz.2.2
  have ht : ∀ l, (c l) '' collar (degreeAt P l) (r/2) R ⊆ (c l).target :=
    fun l => image_subset_iff.mpr (fun _ h => (c l).map_source (hs l h))
  refine ⟨fun l _ z ha hb => ⟨(c l).continuousAt (hsub l z ha hb),hp l z (hsub l z ha hb)⟩,
    fun l _ z hz => hhol l z (hs l hz),fun l _ => (c l).injOn.mono (hs l),
    fun l hl k hk h => (hd l hl k hk h).mono (ht l) (ht k),?_⟩
  intro w hw hw' x hx
  obtain ⟨l,hl,ht'⟩ := hcov w hw hw' x hx
  have hz := (c l).map_target ht'
  have h := (c l).right_inv ht'
  refine ⟨l,hl,_,he l _ hz w hw hw' ?_,h⟩
  rw [← hp l _ hz,h,hx]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
