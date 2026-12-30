import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverDivisor

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

def Pole (f : M → ℂ) (p : M) (d : ℕ) : Prop :=
    0 < d ∧
      (∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ p p) ∧ u (chartAt ℂ p p) ≠ 0 ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
          f ((chartAt ℂ p).symm z) = (z - chartAt ℂ p p) ^ (-(d : ℤ)) * u z) ∧
      ∀ x : M, x ≠ p → AnalyticAt ℂ (fun z => f ((chartAt ℂ x).symm z)) (chartAt ℂ x x)

/-- There is a function with a unique pole at p of order at most g+1.
Imposing a zero at q forces a genuine pole at p. -/
theorem single_pole (g : ℕ) (hg : Module.finrank ℂ (diffSpace M 1 0) = g)
    (p q : M) (hpq : p ≠ q) :
    ∃ (f : M → ℂ) (d : ℕ), d ≤ g + 1 ∧ Pole f p d := by
  classical
  let D : M →₀ ℤ := Finsupp.single p ((g:ℤ) + 1) - Finsupp.single q 1
  have hd : deg D = g := by
    unfold D
    rw [map_sub,deg_single,deg_single]
    omega
  have hpos : 0 < Module.finrank ℂ (diffSpace M 0 ⇑D) := by
    have h := rr D
    rw [hd] at h
    omega
  haveI : Nontrivial (diffSpace M 0 ⇑D) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨f,hf⟩,h0⟩ := exists_ne (0 : diffSpace M 0 ⇑D)
  obtain ⟨N,hN⟩ := exists_div hf (fun he => h0 (Subtype.ext he))
  have hmer : Mer 0 D f := mer_of_mem hf
  have hdiv : HasDiv 0 f N := hN
  have hDp : D p = (g:ℤ) + 1 := by simp [D,Finsupp.single_apply,hpq,hpq.symm]
  have hD : ∀ x, x ≠ p → D x = -(Finsupp.single q (1 : ℤ)) x := by
    intro x hx
    simp [D,Finsupp.single_apply,hx,hx.symm]
  have hn : N p < 0 := by
    by_contra! hp
    have he : 0 ≤ deg (N - Finsupp.single q 1) := by
      refine Finset.sum_nonneg fun x _ => ?_
      change 0 ≤ (N - Finsupp.single q (1:ℤ)) x
      rw [Finsupp.sub_apply,sub_nonneg]
      by_cases hx : x = p
      · subst x
        simpa [Finsupp.single_apply,hpq,hpq.symm] using hp
      have ht := order_bound hdiv hmer x
      rwa [hD x hx,neg_neg] at ht
    rw [map_sub,degree_zero hdiv,deg_single] at he
    omega
  have hp := order_bound hdiv hmer p
  rw [hDp] at hp
  obtain ⟨u,hu,hu0,hue⟩ := hdiv p
  let d := (-N p).toNat
  have hdp : -(d:ℤ) = N p := by unfold d;omega
  refine ⟨f,d,by omega,by omega,⟨u,hu,hu0,?_⟩,?_⟩
  · simpa only [hdp,coeff,zpow_zero,mul_one] using hue
  intro x hx
  obtain ⟨w,hw,he⟩ := mem_iff.mp hf x
  by_cases hq : x = q
  · have hDx : -D x = 1 := by rw [hD x hx,neg_neg,hq,Finsupp.single_eq_same]
    have hh : AnalyticAt ℂ (fun z => (z-chartAt ℂ x x)*w z) (chartAt ℂ x x) :=
      (analyticAt_id.sub analyticAt_const).mul hw
    refine hh.congr ?_
    filter_upwards [he] with z hz
    simpa only [coeff,Nat.cast_zero,zpow_zero,mul_one,hDx,zpow_one] using hz.symm
  have hDx : D x = 0 := by rw [hD x hx];simp [Finsupp.single_apply,hq,Ne.symm hq]
  refine hw.congr ?_
  filter_upwards [he] with z hz
  simpa only [coeff,Nat.cast_zero,zpow_zero,mul_one,hDx,neg_zero,one_mul] using hz.symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
