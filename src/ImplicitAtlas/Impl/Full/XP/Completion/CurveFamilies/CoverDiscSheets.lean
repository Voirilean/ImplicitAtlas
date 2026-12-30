import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRim
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRegularDisc
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRamification

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {M X : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    {d : ℕ} {p : M → X} {r R : ℝ} {v : ℂ → X} {P : Equiv.Perm (Fin d)}
    {L : Finset (Fin d)} {u : Fin d → ℂ → M}

/-- A full disc parametrization, including the possible branch centre. -/
def disc_sheets (p : M → X) (R : ℝ) (v : ℂ → X) (P : Equiv.Perm (Fin d))
    (L : Finset (Fin d)) (u : Fin d → ℂ → M) : Prop :=
  (∀ l ∈ L, ContinuousOn (u l) (cap (degreeAt P l) R)) ∧
  (∀ l ∈ L, ∀ z ∈ cap (degreeAt P l) R, p (u l z) = v (z ^ degreeAt P l)) ∧
  (∀ l ∈ L, InjOn (u l) (cap (degreeAt P l) R)) ∧
  (∀ l ∈ L, ∀ k ∈ L, l ≠ k → Disjoint
    (u l '' cap (degreeAt P l) R) (u k '' cap (degreeAt P k) R)) ∧
  (∀ w ∈ ball 0 R, ∀ x, p x = v w →
    ∃ l ∈ L, ∃ z : ℂ, z ^ degreeAt P l = w ∧ u l z = x)

theorem degree_one (i : Fin d) : degreeAt (1 : Equiv.Perm (Fin d)) i = 1 := by
  apply Nat.eq_one_of_dvd_one
  exact (power_return _ 1 i).mp (by simp)

variable [TopologicalSpace X] {B : Set X}

omit [ChartedSpace ℂ M] in
theorem regular_sheets
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hr : 0 < R) (hc : ContinuousOn v (ball 0 R))
    (hi : InjOn v (ball 0 R)) (hv : MapsTo v (ball 0 R) B) :
    ∃ u : Fin d → ℂ → M, disc_sheets p R v 1 Finset.univ u := by
  obtain ⟨u,hu,he,hj,hk⟩ :=
    branches hT (radial_convex (convex_ball _ _) ⟨_,mem_ball_self hr⟩) hc hv
  have hh : ∀ l k, ∀ z ∈ ball 0 R, ∀ w ∈ ball 0 R, u l z = u k w → z = w := by
    intro l k z hz w hw h
    exact hi hz hw ((he l z hz).symm.trans ((congrArg p h).trans (he k w hw)))
  refine ⟨u,?_⟩
  simp only [disc_sheets,degree_one,cap,pow_one,preimage_id_eq,Finset.mem_univ,
    forall_true_left,exists_true_left]
  refine ⟨hu,he,fun l => fun z hz w hw h => hh l l z hz w hw h,?_,?_⟩
  · intro l k hlk
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,h⟩
    have heq := hh k l w hw z hz h
    subst w
    exact hlk (hj z hz h.symm)
  intro w hw x hx
  obtain ⟨l,hl⟩ := hk w hw x hx
  exact ⟨l,trivial,w,rfl,hl⟩

variable [T2Space M] [T2Space X] [ChartedSpace ℂ X]

theorem ramified_sheets [CompactSpace M]
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hr : 0 < R) (hh : ∀ z ∈ ball 0 R, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω v z)
    (hi : InjOn v (ball 0 R)) (hv : MapsTo v (ringDomain 0 R) B) :
    ∃ (P : Equiv.Perm (Fin d)) (L : Finset (Fin d)) (u : Fin d → ℂ → M),
      disc_sheets p R v P L u ∧
      ∀ l ∈ L, ∀ z ∈ cap (degreeAt P l) R, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u l) z := by
  obtain ⟨P,L,c,hs,he,hc,_,hd,hcov⟩ := lifted_discs hp hf hT hr hh hi hv
  have ht : ∀ l, (c l).target = c l '' cap (degreeAt P l) R :=
    fun l => by rw [← (c l).image_source_eq_target,hs]
  rw [show (⋃ l ∈ L, (c l).target) = ⋃ l ∈ L, c l '' cap (degreeAt P l) R by
    simp only [ht]] at hcov
  simp only [hs] at he hc
  simp only [ht] at hd
  refine ⟨P,L,fun l => c l,⟨fun l _ => (hs l) ▸ (c l).continuousOn,fun l _ => he l,
    fun l _ => (hs l) ▸ (c l).injOn,hd,?_⟩,fun l _ => hc l⟩
  intro w hw x hx
  have hm : x ∈ p ⁻¹' (v '' ball 0 R) := ⟨w,hw,hx.symm⟩
  rw [hcov] at hm
  obtain ⟨l,hl,z,hz,rfl⟩ := mem_iUnion₂.mp hm
  exact ⟨l,hl,z,hi hz hw ((he l z hz).symm.trans hx),rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
