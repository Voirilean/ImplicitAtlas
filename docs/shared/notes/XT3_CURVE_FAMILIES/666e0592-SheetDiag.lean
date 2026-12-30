import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Schiffer
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic
import ImplicitAtlas.Impl.Full.WT.StableInput.Small
import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointGenus
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Stability

-- file: CoverDivisor
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

/-- Degree of a principal divisor. The calculation follows
Deformation.SchifferPoints.eq_zero_of_deg_neg. -/
theorem degree_zero {N : M →₀ ℤ} {f : M → ℂ} (hN : HasDiv 0 f N) :
    deg N = 0 := by
  have h : HasDiv (↑(0 : ℕ) : ℤ) f N := hN
  have h1 : Module.finrank ℂ (diffSpace M 0 N) = 1 := by
    obtain ⟨e⟩ := mul_equiv h 0 N
    rw [sub_self] at e
    exact e.finrank_eq.trans finrank_const
  have h2 : Module.finrank ℂ (diffSpace M 1 ⇑(-N)) =
      Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
    obtain ⟨e⟩ := mul_equiv h 1 0
    rw [zero_sub] at e
    exact e.finrank_eq.symm
  have h3 := rr N
  rw [h1,h2] at h3
  push_cast at h3
  omega

/-- Canonical degree. Same computation as in Deformation.exists_schiffer_points. -/
theorem degree_one_form {K : M →₀ ℤ} {w : M → ℂ} (hK : HasDiv 1 w K) :
    deg K = 2 * (Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) : ℤ) - 2 := by
  have h : HasDiv (↑(1 : ℕ) : ℤ) w K := hK
  have mulK : ∀ (k : ℕ) (D : M →₀ ℤ), Module.finrank ℂ (diffSpace M k D) =
      Module.finrank ℂ (diffSpace M (k+1) ⇑(D-K)) :=
    fun k D => (mul_equiv h k D).some.finrank_eq
  have h1 : Module.finrank ℂ (diffSpace M 0 K) =
      Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) := by
    have he := mulK 0 K
    rw [sub_self] at he
    exact he
  have h2 : Module.finrank ℂ (diffSpace M 1 ⇑(-K)) = 1 := by
    have he := mulK 0 0
    rw [zero_sub] at he
    exact he.symm.trans finrank_const
  have h3 := rr K
  rw [h1,h2] at h3
  push_cast at h3
  omega

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem order_bound {k : ℤ} {N D : M →₀ ℤ} {f : M → ℂ}
    (hN : HasDiv k f N) (hf : Mer k D f) (p : M) : -D p ≤ N p := by
  obtain ⟨h,hh,e⟩ := hf p
  obtain ⟨u,hu,hu0,eu⟩ := hN p
  refine order_le hh hu hu0 ?_
  filter_upwards [e,eu] with z a b
  rw [← a]
  exact b

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem degree_bound {k : ℤ} {N D : M →₀ ℤ} {f : M → ℂ}
    (hN : HasDiv k f N) (hf : Mer k D f) : 0 ≤ deg N + deg D := by
  rw [← map_add]
  refine Finset.sum_nonneg fun p _ => ?_
  change 0 ≤ (N+D) p
  rw [Finsupp.add_apply]
  have := order_bound hN hf p
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverPole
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
end

-- file: CoverMer
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

/-- Construct a divisor from a meromorphic representative independent of the
values assigned at finitely many exceptional points. -/
theorem mer_div {k : ℕ} {f : M → ℂ} {D : M →₀ ℤ}
    (h : Mer (k:ℤ) D f) {p : M} (hn : ∀ᶠ x in 𝓝[≠] p, f x ≠ 0) :
    ∃ N : M →₀ ℤ, HasDiv (k:ℤ) f N := by
  obtain ⟨q,hq,he⟩ := normalize k D f h
  have hne : q ≠ 0 := by
    intro hz
    haveI := punct_neBot p
    obtain ⟨x,hx,hx'⟩ := ((he p).and hn).exists
    exact hx' (hx.symm.trans (congrFun hz x))
  obtain ⟨N,hN⟩ := exists_div hq hne
  refine ⟨N,fun x => ?_⟩
  obtain ⟨u,hu,hu0,ha⟩ := hN x
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [ha,(tendsto_symm_punct x).eventually (he x)] with z hz hz'
  rw [← hz]
  unfold coeff
  rw [hz']

open RiemannRoch
variable {p : M} {f : M → ℂ} {d : ℕ}

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.translate (hf : Pole f p d) (t : ℂ) : Pole (fun x => f x - t) p d := by
  obtain ⟨hd,⟨u,hu,hu0,hue⟩,ha⟩ := hf
  let c := chartAt ℂ p p
  refine ⟨hd,⟨fun z => u z - (z-c)^d*t,
    hu.sub (((analyticAt_id.sub analyticAt_const).pow d).mul analyticAt_const),
    by simpa [c,zero_pow hd.ne'] using hu0,?_⟩,fun x hx => (ha x hx).sub analyticAt_const⟩
  filter_upwards [hue,self_mem_nhdsWithin] with z hz hne
  have hn : z - c ≠ 0 := sub_ne_zero.mpr hne
  rw [hz,zpow_neg,zpow_natCast,mul_sub,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero d hn),one_mul]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.mer (hf : Pole f p d) : Mer 0 (Finsupp.single p (d:ℤ)) f := by
  classical
  intro x
  by_cases hx : x = p
  · subst x
    obtain ⟨u,hu,_,he⟩ := hf.2.1
    exact ⟨u,hu,by simpa only [coeff,zpow_zero,mul_one,Finsupp.single_eq_same] using he⟩
  refine ⟨_,hf.2.2 x hx,?_⟩
  simp [coeff,Finsupp.single_apply,hx,Ne.symm hx]

theorem Pole.divisor (hf : Pole f p d) :
    ∃ N : M →₀ ℤ, HasDiv 0 f N ∧ N p = -(d : ℤ) := by
  obtain ⟨u,hu,hu0,he⟩ := hf.2.1
  have hp : ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
      coeff 0 f p z = (z - chartAt ℂ p p) ^ (-(d : ℤ)) * u z := by
    simpa only [coeff,zpow_zero,mul_one] using he
  obtain ⟨N,hN⟩ := mer_div (k := 0) hf.mer (p := p) (coeff_ne_of_div hu hu0 hp)
  have hl := order_bound (k := 0) hN hf.mer p
  rw [Finsupp.single_eq_same] at hl
  refine ⟨N,hN,le_antisymm ?_ hl⟩
  obtain ⟨v,hv,_,hv'⟩ := hN p
  refine order_le hv hu hu0 ?_
  filter_upwards [hp,hv'] with z hz hz'
  exact hz'.symm.trans hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverFibre
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem order_regular {k : ℤ} {N : M →₀ ℤ} {f : M → ℂ}
    (h : HasDiv k f N) (x : M) (ha : AnalyticAt ℂ (coeff k f x) (chartAt ℂ x x)) :
    0 ≤ N x ∧ (N x ≠ 0 ↔ f x = 0) := by
  obtain ⟨u,hu,hu0,he⟩ := h x
  have hn : 0 ≤ N x := by
    refine order_le ha hu hu0 ?_
    simpa only [zpow_zero,one_mul] using he
  let c := chartAt ℂ x x
  have h1 : coeff k f x =ᶠ[𝓝[≠] c] fun z => (z-c)^(N x).toNat * u z := by
    filter_upwards [he] with z hz
    rw [hz,← zpow_natCast,Int.toNat_of_nonneg hn]
  have h2 := tendsto_nhds_unique_of_eventuallyEq
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((((continuousAt_id.sub continuousAt_const).pow (N x).toNat).mul
      hu.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) h1
  change coeff k f x c = (c-c)^(N x).toNat * u c at h2
  rw [show c = chartAt ℂ x x from rfl,coeff_cen,sub_self] at h2
  refine ⟨hn,?_⟩
  by_cases hx : N x = 0
  · simp [hx,h2,hu0]
  have hne : (N x).toNat ≠ 0 := by omega
  simp [hx,h2,zero_pow hne]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem count_divisor (N : M →₀ ℤ) (p : M) (hn : ∀ x, x ≠ p → 0 ≤ N x) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ x ≠ p ∧ N x ≠ 0) ∧
      (S.card : ℤ) ≤ deg N - N p ∧ (S = ∅ → deg N = N p) := by
  classical
  let S := N.support.erase p
  have he : ∀ x, x ∈ S ↔ x ≠ p ∧ N x ≠ 0 := by simp [S,Finset.mem_erase]
  have hs : deg N = (∑ x ∈ S, N x) + N p := by
    change (∑ x ∈ N.support, N x) = _
    by_cases h : p ∈ N.support
    · exact (Finset.sum_erase_add _ _ h).symm
    have hp : N p = 0 := by simpa using h
    rw [show S = N.support from Finset.erase_eq_of_not_mem h,hp,add_zero]
  refine ⟨S,he,?_,by intro h;simpa [h] using hs⟩
  rw [hs,add_sub_cancel_right]
  have h1 : (S.card : ℤ) = ∑ _ ∈ S, (1:ℤ) := by simp
  rw [h1]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hx,h0⟩ := (he x).mp hx
  have h := hn x hx
  omega

variable {p : M} {f : M → ℂ} {d : ℕ}

theorem Pole.fibres (hf : Pole f p d) (t : ℂ) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ x ≠ p ∧ f x = t) ∧ S.card ≤ d ∧ S.Nonempty := by
  obtain ⟨N,hN,hp⟩ := (hf.translate t).divisor
  have hr : ∀ x, x ≠ p → 0 ≤ N x ∧ (N x ≠ 0 ↔ f x = t) := by
    intro x hx
    have ha : AnalyticAt ℂ (coeff 0 (fun y => f y - t) x) (chartAt ℂ x x) := by
      unfold coeff
      simpa using (hf.translate t).2.2 x hx
    simpa only [sub_eq_zero] using order_regular hN x ha
  obtain ⟨S,he,hc,hn⟩ := count_divisor N p (fun x hx => (hr x hx).1)
  have hd := hf.1
  have hz := degree_zero hN
  refine ⟨S,fun x => ?_,by omega,Finset.nonempty_iff_ne_empty.mpr (fun h => ?_)⟩
  · rw [he]
    exact and_congr_right fun hx => (hr x hx).2
  have := hn h
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverDerivative
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open RiemannRoch

def localFunc (f : M → ℂ) (x : M) (z : ℂ) := f ((chartAt ℂ x).symm z)
def df (f : M → ℂ) (x : M) := deriv (localFunc f x) (chartAt ℂ x x)

variable {p : M} {f : M → ℂ} {d : ℕ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.coeff_df (hf : Pole f p d) {x : M} {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) (hne : (chartAt ℂ x).symm z ≠ p) :
    coeff 1 (df f) x z = deriv (localFunc f x) z := by
  obtain ⟨u,hu⟩ : ∃ u, (chartAt ℂ x).symm z = u := ⟨_,rfl⟩
  have hzu : z ∈ chartDom x u := ⟨hz,by rw [Set.mem_preimage,hu];exact mem_chart_source ℂ u⟩
  have hτ : chartTrans x u z = chartAt ℂ u u := by rw [chartTrans,hu]
  have hd : DifferentiableAt ℂ (localFunc f u) (chartTrans x u z) := by
    rw [hτ]
    exact (hf.2.2 u (hu ▸ hne)).differentiableAt
  have he : localFunc f u ∘ chartTrans x u =ᶠ[𝓝 z] localFunc f x := by
    filter_upwards [(isOpen_chartDom x u).mem_nhds hzu] with w hw
    exact congrArg f ((chartAt ℂ u).left_inv hw.2)
  rw [← he.deriv_eq,deriv_comp z hd (differentiableAt_chartTrans hzu),coeff,
    factor_trans hzu,hτ,chartFactor_center,one_mul,zpow_one,hu]
  rfl

theorem analytic_derivative {u : ℂ → ℂ} {c : ℂ} (hu : AnalyticAt ℂ u c) :
    AnalyticAt ℂ (deriv u) c := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp hu.eventually_analyticAt
  have h : AnalyticOnNhd ℂ u (Metric.ball c r) := hb
  exact h.deriv _ (Metric.mem_ball_self hr)

omit [CompactSpace M] [ConnectedSpace M] in
theorem Pole.df_regular (hf : Pole f p d) (x : M) (hx : x ≠ p) :
    AnalyticAt ℂ (coeff 1 (df f) x) (chartAt ℂ x x) := by
  have ha : AnalyticAt ℂ (localFunc f x) (chartAt ℂ x x) := hf.2.2 x hx
  have htx := mem_chart_target ℂ x
  have hn := ((chartAt ℂ x).continuousAt_symm htx).eventually_ne
    (show (chartAt ℂ x).symm (chartAt ℂ x x) ≠ p by
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact hx)
  refine (analytic_derivative ha).congr ?_
  filter_upwards [(chartAt ℂ x).open_target.mem_nhds htx,hn] with z hz h
  exact (hf.coeff_df hz h).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverLaurent
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

theorem differentiate {c : ℂ} {d : ℕ} {f u : ℂ → ℂ}
    (hd : 0 < d) (hu : AnalyticAt ℂ u c)
    (he : ∀ᶠ z in 𝓝[≠] c, f z = (z-c)^(-(d:ℤ)) * u z) :
    ∀ᶠ z in 𝓝[≠] c, deriv f z =
      (z-c)^(-((d+1:ℕ):ℤ)) * ((z-c)*deriv u z - d*u z) := by
  obtain ⟨V,ho,hc,hV⟩ := mem_nhdsWithin.mp he
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hc),
    nhdsWithin_le_nhds hu.eventually_analyticAt,self_mem_nhdsWithin] with z hz huz hne
  have hw : z - c ≠ 0 := sub_ne_zero.mpr hne
  have hv : f =ᶠ[𝓝 z] fun y => (y-c)^(-(d:ℤ)) * u y := by
    filter_upwards [(ho.sdiff isClosed_singleton).mem_nhds ⟨hz,hne⟩] with y hy
    exact hV hy
  have ht : HasDerivAt (fun y => y-c) 1 z := (hasDerivAt_id z).sub_const c
  have hf : DifferentiableAt ℂ f z := by
    apply DifferentiableAt.congr_of_eventuallyEq _ hv
    simp only [zpow_neg,zpow_natCast]
    exact ((ht.differentiableAt.pow d).inv (pow_ne_zero d hw)).mul huz.differentiableAt
  have hs : (fun y => (y-c)^d * f y) =ᶠ[𝓝 z] u := by
    filter_upwards [hv,isOpen_compl_singleton.mem_nhds hne] with y hy h
    rw [hy,zpow_neg,zpow_natCast,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero d (sub_ne_zero.mpr h)),
      one_mul]
  have hh := ((ht.pow d).mul hf.hasDerivAt).deriv
  rw [hs.deriv_eq,mul_one] at hh
  have hx : (z-c) * (z-c)^(d-1) = (z-c)^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
  rw [zpow_neg,zpow_natCast,hh,pow_succ]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d hw) hw)
  rw [mul_inv_cancel_left₀ (mul_ne_zero (pow_ne_zero d hw) hw)]
  linear_combination -((d:ℂ) * f z) * hx - (d:ℂ) * hs.eq_of_nhds


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverCritical
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open RiemannRoch
variable {p : M} {f : M → ℂ} {d : ℕ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.df_pole (hf : Pole f p d) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v (chartAt ℂ p p) ∧ v (chartAt ℂ p p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        coeff 1 (df f) p z = (z-chartAt ℂ p p)^(-((d+1:ℕ):ℤ)) * v z := by
  obtain ⟨u,hu,hu0,he⟩ := hf.2.1
  refine ⟨fun z => (z - chartAt ℂ p p) * deriv u z - d * u z,
    ((analyticAt_id.sub analyticAt_const).mul (analytic_derivative hu)).sub (analyticAt_const.mul hu),?_,?_⟩
  · have h0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.1.ne'
    simpa only [sub_self,zero_mul,zero_sub,ne_eq,neg_eq_zero] using mul_ne_zero h0 hu0
  filter_upwards [target_punct p,eventually_symm_ne p,
    differentiate (f := localFunc f p) hf.1 hu he] with z hz hz' h
  rw [hf.coeff_df hz hz'.1]
  exact h

theorem Pole.critical (hf : Pole f p d) (g : ℕ)
    (hg : Module.finrank ℂ (diffSpace M 1 0) = g) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ x ≠ p ∧ df f x = 0) ∧ S.card ≤ 2*g+d-1 := by
  classical
  obtain ⟨v,hv,hv0,he⟩ := hf.df_pole
  have hm : Mer 1 (Finsupp.single p ((d+1:ℕ):ℤ)) (df f) := by
    intro x
    by_cases hx : x = p
    · subst x
      exact ⟨v,hv,by simpa only [Finsupp.single_eq_same] using he⟩
    refine ⟨_,hf.df_regular x hx,?_⟩
    simp [Finsupp.single_apply,hx,Ne.symm hx]
  obtain ⟨K,hK⟩ := mer_div (k := 1) hm (p := p) (coeff_ne_of_div hv hv0 he)
  have hp := order_bound (k := 1) hK hm p
  rw [Finsupp.single_eq_same] at hp
  have hr := fun x (hx : x ≠ p) => order_regular (k := 1) hK x (hf.df_regular x hx)
  obtain ⟨S,hs,hc,_⟩ := count_divisor K p (fun x hx => (hr x hx).1)
  have hdeg := degree_one_form hK
  refine ⟨S,fun x => ?_,by omega⟩
  rw [hs]
  exact and_congr_right fun hx => (hr x hx).2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverSphere
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne
open ImplicitAtlas.Full.AN.RiemannSphere
open RiemannRoch
variable {p : M} {f : M → ℂ} {d : ℕ}

open Classical in
def toSphere (f : M → ℂ) (p x : M) : RiemannSphere :=
  if x = p then OnePoint.infty else OnePoint.some (f x)

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem at_pole (f : M → ℂ) (p : M) : toSphere f p p = OnePoint.infty := by
  simp [toSphere]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace M] [ChartedSpace ℂ M] in
theorem away {x : M} (h : x ≠ p) : toSphere f p x = OnePoint.some (f x) := by
  simp [toSphere,h]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem pull_analytic (p : M) {k : ℂ → ℂ} (hk : AnalyticAt ℂ k (chartAt ℂ p p)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun y => k (chartAt ℂ p y)) p := by
  refine contMDiffAt_of_rep ?_ ?_
  · exact ContinuousAt.comp (g := k) (f := chartAt ℂ p) hk.continuousAt
      ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p))
  refine hk.congr ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
  simp [localRep,(chartAt ℂ p).right_inv hz]

omit [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.holomorphic (hf : Pole f p d) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (toSphere f p) := by
  intro x
  by_cases hx : x = p
  · subst x
    obtain ⟨u,hu,hu0,he⟩ := hf.2.1
    let c := chartAt ℂ p p
    let k : ℂ → ℂ := fun z => (z-c)^d / u z
    have hk : AnalyticAt ℂ k c :=
      ((analyticAt_id.sub analyticAt_const).pow d).div hu hu0
    have hc : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω RiemannSphere.chartInf.symm (k c) := by
      have ht := contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (H := ℂ)
        (x := (OnePoint.infty : RiemannSphere))
      rw [chartAt_infty] at ht
      exact ht.contMDiffAt (by rw [chartInf_target];exact univ_mem)
    apply (hc.comp p (pull_analytic p hk)).congr_of_eventuallyEq
    have h0 := hf.1.ne'
    have hpt : toSphere f p p = RiemannSphere.chartInf.symm (k c) := by
      rw [at_pole,chartInf_symm_apply,inv_coe,if_pos (show k c = 0 by simp [k,zero_pow h0])]
    have hnear : ∀ᶠ y in 𝓝[≠] p, toSphere f p y =
        RiemannSphere.chartInf.symm (k (chartAt ℂ p y)) := by
      apply of_chart_punct
      filter_upwards [he,nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hu0),
        eventually_symm_ne p,target_punct p] with z hz hzt hn ht
      have hkn : k z ≠ 0 := div_ne_zero (pow_ne_zero d hn.2) hzt
      rw [(chartAt ℂ p).right_inv ht,chartInf_symm_apply,inv_coe,if_neg hkn,away hn.1,hz,
        zpow_neg,zpow_natCast]
      unfold k c
      rw [inv_div,div_eq_mul_inv,mul_comm]
    filter_upwards [eventually_nhdsWithin_iff.mp hnear] with y hy
    by_cases h : y = p
    · subst y
      exact hpt
    exact hy h
  have hφ := pull_analytic x (hf.2.2 x hx)
  have hfy : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f x := by
    refine hφ.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    rw [(chartAt ℂ x).left_inv hy]
  have hc : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω RiemannSphere.chart0.symm (f x) := by
    have ht := contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (H := ℂ)
      (x := (OnePoint.some 0 : RiemannSphere))
    rw [chartAt_coe] at ht
    exact ht.contMDiffAt univ_mem
  refine (hc.comp x hfy).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact away hy

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverSurface
/-! The normalization of a smooth fibre and the topological genus.
The same argument is used in Sphere for genus zero. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full.GW
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

def normalizeSmooth (Γ : NodalCurve) (hn : Γ.nodes = ∅) : Γ.N ≃ₜ Γ.C := by
  classical
  have hi : Function.Injective Γ.ν := by
    intro a b h
    by_contra hab
    have hh : Γ.ν a ∈ Γ.nodes := ⟨a,b,hab,rfl,h.symm⟩
    rw [hn] at hh
    exact hh
  let e := Equiv.ofBijective Γ.ν ⟨hi, Γ.ν_surjective⟩
  refine ⟨e, Γ.isQuotientMap.continuous, ?_⟩
  apply Γ.isQuotientMap.continuous_iff.mpr
  have he : e.symm ∘ Γ.ν = id := by
    funext x
    exact e.symm_apply_apply x
  change Continuous (e.symm ∘ Γ.ν)
  rw [he]
  exact continuous_id


theorem geometricGenus {g n : ℕ} (A : StableMarked g n)
    (hn : A.val.curve.nodes = ∅) (hc : ConnectedSpace A.val.curve.N) :
    Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 = g := by
  classical
  let Γ := A.val.curve
  letI : ConnectedSpace Γ.N := hc
  letI : ConnectedSpace A.val.curve.N := hc
  letI : Nonempty Γ.N := hc.toNonempty
  let K : ConnectedComponents Γ.N := ConnectedComponents.mk (Classical.choice (inferInstance : Nonempty Γ.N))
  letI : Subsingleton (ConnectedComponents Γ.N) := ⟨by
    intro x y
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨b,rfl⟩ := ConnectedComponents.surjective_coe y
    apply ConnectedComponents.coe_eq_coe.mpr
    rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩
  letI : Nonempty (ConnectedComponents Γ.N) := ⟨K⟩
  have hK : ∀ x : Γ.N, ConnectedComponents.mk x = K := fun _ => Subsingleton.elim _ _
  let homeo : ↥(ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) ≃ₜ Γ.N :=
    { toEquiv := ⟨Subtype.val, fun x => ⟨x, hK x⟩,
        fun x => Subtype.ext rfl, fun _ => rfl⟩
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hgen : Γ.componentGenus K =
      Module.finrank ℚ (VFC.HQ 1 Γ.N) / 2 := by
    unfold NodalCurve.componentGenus
    rw [WT.finrank_HQ_congr homeo]
  have hcomp : Γ.numComponents = 1 := by
    letI : Unique (ConnectedComponents Γ.N) := ⟨⟨K⟩, fun _ => Subsingleton.elim _ _⟩
    exact Nat.card_unique
  have hnodes : Γ.numNodes = 0 := by
    change A.val.curve.nodes.ncard = 0
    simp [hn]
  have hsum : (∑ᶠ L : ConnectedComponents Γ.N, (Γ.componentGenus L : ℤ)) =
      (Γ.componentGenus K : ℤ) := by
    apply finsum_eq_single _ K
    intro L hL
    exact (hL (Subsingleton.elim _ _)).elim
  have hg := A.val.genus_eq
  change Γ.arithmeticGenus = (g : ℤ) at hg
  rw [NodalCurve.arithmeticGenus, hsum, hcomp, hnodes, hgen] at hg
  change Module.finrank ℚ (VFC.HQ 1 Γ.N) / 2 = g
  omega

variable {g n : ℕ} (A : StableMarked g n)

theorem surface_pole (hn : A.val.curve.nodes = ∅) (p : A.val.curve.N) :
    ∃ (f : A.val.curve.N → ℂ) (d : ℕ), d ≤ g + 1 ∧ Pole f p d := by
  let e := normalizeSmooth A.val.curve hn
  haveI := A.val.curve.connected
  haveI := e.symm.surjective.connectedSpace e.symm.continuous
  have hg : Module.finrank ℂ (diffSpace A.val.curve.N 1 0) = g := by
    have hh := geometricGenus A hn inferInstance
    rw [(holDiff_finrank A.val.curve.N).2] at hh
    omega
  haveI := punct_neBot p
  have hh : ∀ᶠ q in 𝓝[≠] p, q ≠ p := self_mem_nhdsWithin
  obtain ⟨q,hq⟩ := hh.exists
  exact single_pole g hg p q (Ne.symm hq)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverBound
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
end

-- file: CoverLocal
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open ImplicitAtlas.Full.AN.RiemannSphere

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem local_homeo (F : M → RiemannSphere) (x : M) (u : ℂ → ℂ)
    (ha : AnalyticAt ℂ u (chartAt ℂ x x)) (hd : deriv u (chartAt ℂ x x) ≠ 0)
    (he : ∀ᶠ z in 𝓝 (chartAt ℂ x x), F ((chartAt ℂ x).symm z) = OnePoint.some (u z)) :
    ∃ e : PartialHomeomorph M RiemannSphere, x ∈ e.source ∧ F =ᶠ[𝓝 x] e := by
  have h := ha.contDiffAt (n := ω)
  have hs := ((ha.contDiffAt (n := 1)).hasStrictDerivAt le_rfl).hasStrictFDerivAt_equiv hd
  let H := h.toPartialHomeomorph u hs.hasFDerivAt le_top
  have ht : chartAt ℂ x x ∈ H.source := h.mem_toPartialHomeomorph_source hs.hasFDerivAt le_top
  refine ⟨((chartAt ℂ x).trans H).trans RiemannSphere.chart0.symm,
    ⟨⟨mem_chart_source ℂ x,ht⟩,Set.mem_univ _⟩,?_⟩
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x),
    ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually he] with y hy hh
  rw [(chartAt ℂ x).left_inv hy] at hh
  exact hh

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: LocalSheets
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers
variable {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]

/-- A local inverse remains an inverse on a neighbourhood of the section. -/
theorem single_sheet {p : E → Y} {x : E} {y : Y} (hxy : p x = y)
    (H : PartialHomeomorph E Y) (hx : x ∈ H.source) (he : p =ᶠ[𝓝 x] H) :
    ∃ s : Y → E, s y = x ∧ ContinuousAt s y ∧
      (∀ᶠ z in 𝓝 y, ContinuousAt s z ∧ p (s z) = z ∧ ∀ᶠ w in 𝓝 (s z), s (p w) = w) ∧
      (∀ᶠ w in 𝓝 x, s (p w) = w) := by
  have hv : H x = y := he.eq_of_nhds.symm.trans hxy
  have hy : y ∈ H.target := hv ▸ H.map_source hx
  have hi : ∀ᶠ w in 𝓝 x, H.symm (p w) = w := by
    filter_upwards [he,H.open_source.mem_nhds hx] with w hw hs
    rw [hw,H.left_inv hs]
  have hyx : H.symm y = x := by rw [← hv,H.left_inv hx]
  have ht : Tendsto H.symm (𝓝 y) (𝓝 x) := by
    have h := (H.continuousAt_symm hy).tendsto
    rwa [hyx] at h
  refine ⟨H.symm,hyx,H.continuousAt_symm hy,?_,hi⟩
  filter_upwards [H.open_target.mem_nhds hy,ht.eventually he,
    ht.eventually (eventually_eventually_nhds.mpr hi)] with z hz hz' hh
  exact ⟨H.continuousAt_symm hz,hz'.trans (H.right_inv hz),hh⟩

theorem all_sheets [CompactSpace E] [T2Space E] [T2Space Y] [Finite I]
    {p : E → Y} (hp : Continuous p) (y : Y) (q : I → E) (hq : Function.Injective q)
    (hy : ∀ i, p (q i) = y) (hy' : ∀ x, p x = y → ∃ i, q i = x)
    (hl : ∀ i, ∃ H : PartialHomeomorph E Y, q i ∈ H.source ∧ p =ᶠ[𝓝 (q i)] H) :
    ∃ (s : I → Y → E) (U : Set Y), IsOpen U ∧ y ∈ U ∧ (∀ i, s i y = q i) ∧
      ∀ z ∈ U, (∀ i, ContinuousAt (s i) z ∧ p (s i z) = z ∧
        ∀ᶠ w in 𝓝 (s i z), s i (p w) = w) ∧
        Function.Injective (fun i => s i z) ∧ ∀ x, p x = z → ∃ i, s i z = x := by
  classical
  choose H hH hH' using hl
  choose s hs hc hs' hi using fun i => single_sheet (hy i) (H i) (hH i) (hH' i)
  let V := interior {x | ∃ i, s i (p x) = x}
  have hclosed := (isOpen_interior.isClosed_compl.isCompact.image hp :
    IsCompact (p '' Vᶜ)).isClosed
  have hne : y ∉ p '' Vᶜ := by
    rintro ⟨x,hx,he⟩
    obtain ⟨i,rfl⟩ := hy' x he
    exact hx (mem_interior_iff_mem_nhds.mpr ((hi i).mono fun x h => ⟨i,h⟩))
  have hinj : ∀ᶠ z in 𝓝 y, Function.Injective (fun i => s i z) := by
    have ha : ∀ᶠ z in 𝓝 y, ∀ i j, i ≠ j → s i z ≠ s j z := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall (fun _ h' => False.elim (h' h))
      have hn : s i y ≠ s j y := by rw [hs,hs];exact hq.ne h
      have hh : ∀ᶠ z in 𝓝 y, s i z ≠ s j z :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hn |>
          ((hc i).prod (hc j))
      exact hh.mono (fun _ h' _ => h')
    exact ha.mono fun _ h i j he => Classical.byContradiction fun h' => h i j h' he
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    (inter_mem (hclosed.isOpen_compl.mem_nhds hne) ((eventually_all.mpr hs').and hinj))
  refine ⟨s,U,ho,hu,hs,fun z hz => ⟨(hU hz).2.1,(hU hz).2.2,?_⟩⟩
  intro x hx
  have hv : x ∈ V := Classical.byContradiction fun h => (hU hz).1 ⟨x,h,hx⟩
  rw [← hx]
  have h := interior_subset hv
  exact h
end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: SheetDegree
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers
variable {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]

omit [TopologicalSpace E] [TopologicalSpace Y] in
theorem sheet_card (p : E → Y) (z : Y) (s : I → E) (hq : Function.Injective s)
    (hy : ∀ i, p (s i) = z) (hy' : ∀ x, p x = z → ∃ i, s i = x) :
    Nat.card {x : E // p x = z} = Nat.card I := by
  let f : I → {x : E // p x = z} := fun i => ⟨s i,hy i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j he => hq (congrArg Subtype.val he),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := hy' x hx
    exact ⟨i,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

/-- The unramified sheet number is locally constant. -/
theorem sheet_number [CompactSpace E] [T2Space E] [T2Space Y]
    {p : E → Y} (hp : Continuous p) (y : Y) (hf : {x | p x = y}.Finite)
    (hl : ∀ x, p x = y → ∃ H : PartialHomeomorph E Y,
      x ∈ H.source ∧ p =ᶠ[𝓝 x] H) :
    ∀ᶠ z in 𝓝 y, Nat.card {x : E // p x = z} = Nat.card {x : E // p x = y} := by
  let I := {x : E // p x = y}
  haveI : Finite I := hf.to_subtype
  obtain ⟨s,U,ho,hy,_,hs⟩ := all_sheets hp y (Subtype.val : I → E) Subtype.val_injective
    Subtype.property (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (fun x => hl x x.property)
  filter_upwards [ho.mem_nhds hy] with z hz
  obtain ⟨hc,hi,he⟩ := hs z hz
  exact sheet_card p z _ hi (fun i => (hc i).2.1) he

theorem constant_number {B : Set Y} (hB : IsPreconnected B) (d : Y → ℕ)
    (hd : ∀ y ∈ B, ∀ᶠ z in 𝓝 y, d z = d y) {a : Y} (ha : a ∈ B) :
    ∀ y ∈ B, d y = d a := by
  let U := {x | d x = d a}
  have h : B ⊆ interior U ∪ interior Uᶜ := by
    intro z hz
    by_cases he : d z = d a
    · exact .inl (mem_interior_iff_mem_nhds.mpr
        ((hd z hz).mono fun _ h' => h'.trans he))
    exact .inr (mem_interior_iff_mem_nhds.mpr
      ((hd z hz).mono fun _ h' h'' => he (h'.symm.trans h'')))
  have ha' : a ∈ interior U := mem_interior_iff_mem_nhds.mpr (hd a ha)
  intro y hy
  rcases h hy with hu | hv
  · exact (show y ∈ U from interior_subset hu)
  obtain ⟨w,_,hw,hw'⟩ := hB _ _ isOpen_interior isOpen_interior h ⟨a,ha,ha'⟩ ⟨y,hy,hv⟩
  exact False.elim (interior_subset hw' (interior_subset hw))

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: SheetTrivial
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers

variable {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]

/-- Construct a trivialization from an enumeration of disjoint inverse branches. -/
theorem trivialize {p : E → Y} (hp : Continuous p) (s : I → Y → E)
    (U : Set Y) (ho : IsOpen U)
    (hs : ∀ z ∈ U, (∀ i, ContinuousAt (s i) z ∧ p (s i z) = z ∧
      ∀ᶠ w in 𝓝 (s i z), s i (p w) = w) ∧
      Function.Injective (fun i => s i z) ∧ ∀ x, p x = z → ∃ i, s i z = x) :
    ∃ T : Trivialization I p, T.baseSet = U := by
  classical
  have he : ∀ x, ∃ i, p x ∈ U → s i (p x) = x := by
    intro x
    by_cases h : p x ∈ U
    · obtain ⟨i,hi⟩ := (hs _ h).2.2 x rfl
      exact ⟨i,fun _ => hi⟩
    exact ⟨Classical.choice (inferInstance : Nonempty I),fun hx => False.elim (h hx)⟩
  choose k hk using he
  have hp' : ∀ y ∈ U, ∀ i, p (s i y) = y := fun y hy i => ((hs y hy).1 i).2.1
  have hki : ∀ y ∈ U, ∀ i, k (s i y) = i := by
    intro y hy i
    apply (hs y hy).2.1
    have hh := hk (s i y) (by rw [hp' y hy];exact hy)
    rw [hp' y hy] at hh
    exact hh
  have hc : ContinuousOn k (p ⁻¹' U) := by
    intro x hx
    have he' : ∀ᶠ w in 𝓝 x, s (k x) (p w) = w := by
      have h := ((hs _ hx).1 (k x)).2.2
      rwa [hk x hx] at h
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := k x)).congr
    filter_upwards [he',hp.continuousAt (ho.mem_nhds hx)] with w hw hw'
    exact ((hs (p w) hw').2.1 (show s (k w) (p w) = s (k x) (p w) from
      (hk w hw').trans hw.symm)).symm
  have hi : ContinuousOn (fun q : Y × I => s q.2 q.1) (U ×ˢ Set.univ) := by
    rintro ⟨y,i⟩ ⟨hy,_⟩
    let H := (show ContinuousAt (s i) y from ((hs y hy).1 i).1)
    apply ContinuousAt.continuousWithinAt
    apply (H.comp (continuous_fst.continuousAt (x := (y,i)))).congr
    filter_upwards [((isOpen_discrete ({i} : Set I)).preimage continuous_snd).mem_nhds
      (show (y,i) ∈ (Prod.snd : Y × I → I) ⁻¹' {i} from rfl)] with q hq
    exact congrArg (fun j => s j q.1) (show i = q.2 from Eq.symm hq)
  refine ⟨
    { toFun := fun x => (p x,k x)
      invFun := fun q => s q.2 q.1
      source := p ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun _ hx => ⟨hx,mem_univ _⟩
      map_target' := fun q hq => by
        change p (s q.2 q.1) ∈ U
        rw [hp' q.1 hq.1]
        exact hq.1
      left_inv' := fun x hx => hk x hx
      right_inv' := fun q hq => Prod.ext (hp' q.1 hq.1 q.2) (hki q.1 hq.1 q.2)
      open_source := ho.preimage hp
      open_target := ho.prod isOpen_univ
      continuousOn_toFun := hp.continuousOn.prod hc
      continuousOn_invFun := hi
      baseSet := U
      open_baseSet := ho
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl },rfl⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: SheetRestriction
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers

variable {M Y I : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]

def restricted (p : M → Y) (B : Set Y) (x : p ⁻¹' B) : B := ⟨p x.val,x.property⟩

theorem restrict_triv {p : M → Y} (hp : Continuous p) {B : Set Y} (b : B)
    (s : I → Y → M) (U : Set Y) (ho : IsOpen U) (hb : b.val ∈ U)
    (hs : ∀ z ∈ U, (∀ i, ContinuousAt (s i) z ∧ p (s i z) = z ∧
      ∀ᶠ w in 𝓝 (s i z), s i (p w) = w) ∧
      Function.Injective (fun i => s i z) ∧ ∀ x, p x = z → ∃ i, s i z = x) :
    ∃ T : Trivialization I (restricted p B), b ∈ T.baseSet := by
  classical
  have hmem : ∀ (i : I) (z : B), z.val ∈ U → s i z.val ∈ p ⁻¹' B := by
    intro i z hz
    change p (s i z.val) ∈ B
    rw [((hs z.val hz).1 i).2.1]
    exact z.property
  let t (i : I) (z : B) : p ⁻¹' B :=
    if hz : z.val ∈ U then ⟨s i z.val,hmem i z hz⟩ else ⟨s i b.val,hmem i b hb⟩
  have he : ∀ (i : I) (z : B), z.val ∈ U → (t i z).val = s i z.val := by
    intro i z hz
    simp [t,hz]
  let V : Set B := Subtype.val ⁻¹' U
  have hV : IsOpen V := ho.preimage continuous_subtype_val
  have hc : Continuous (restricted p B) := (hp.comp continuous_subtype_val).subtype_mk _
  suffices hh : ∀ z ∈ V, (∀ i, ContinuousAt (t i) z ∧ restricted p B (t i z) = z ∧
      ∀ᶠ w in 𝓝 (t i z), t i (restricted p B w) = w) ∧
      Function.Injective (fun i => t i z) ∧ ∀ x, restricted p B x = z → ∃ i, t i z = x by
    obtain ⟨T,hT⟩ := trivialize hc t V hV hh
    exact ⟨T,hT.symm ▸ (show b ∈ V from hb)⟩
  intro z hz
  obtain ⟨h1,h2,h3⟩ := hs z.val hz
  refine ⟨?_,?_,?_⟩
  · intro i
    have ht : restricted p B (t i z) = z := by
      apply Subtype.ext
      change p (t i z).val = z.val
      rw [he i z hz,(h1 i).2.1]
    refine ⟨?_,ht,?_⟩
    · apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      apply ((h1 i).1.comp (continuous_subtype_val.continuousAt (x := z))).congr
      filter_upwards [hV.mem_nhds hz] with w hw
      exact (he i w hw).symm
    have hm : ∀ᶠ w in 𝓝 (t i z), s i (p w.val) = w.val := by
      have h := (h1 i).2.2
      rw [← he i z hz] at h
      exact continuous_subtype_val.continuousAt h
    filter_upwards [hm,hc.continuousAt (hV.mem_nhds (ht.symm ▸ hz))] with w hw hw'
    exact Subtype.ext ((he i _ hw').trans hw)
  · intro i j hij
    exact h2 ((he i z hz).symm.trans ((congrArg Subtype.val hij).trans (he j z hz)))
  intro x hx
  obtain ⟨i,hi⟩ := h3 x.val (congrArg Subtype.val hx)
  exact ⟨i,Subtype.ext ((he i z hz).trans hi)⟩
end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: SheetCover
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers
variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [T2Space M]
  [T2Space Y] [CompactSpace M]

/-- On a connected subset of the regular values of a proper finite map,
use the same finite indexing type for the local sheets. -/
theorem finite_cover {p : M → Y} (hp : Continuous p)
    (B : Set Y) (hB : IsPreconnected B) (a : B)
    (hg : ∀ z ∈ B, {x | p x = z}.Finite)
    (ha : ∃ x, p x = a.val)
    (hl : ∀ x, p x ∈ B → ∃ H : PartialHomeomorph M Y,
      x ∈ H.source ∧ p =ᶠ[𝓝 x] H) :
    let d := Nat.card {x : M // p x = a.val}
    ∀ z : B, ∃ T : Trivialization (Fin d) (restricted p B), z ∈ T.baseSet := by
  classical
  let d := Nat.card {x : M // p x = a.val}
  haveI : Finite {x : M // p x = a.val} := (hg _ a.property).to_subtype
  obtain ⟨x,hx⟩ := ha
  haveI : Nonempty {x : M // p x = a.val} := ⟨⟨x,hx⟩⟩
  have hd : 0 < d := Nat.card_pos
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hc : ∀ z ∈ B, Nat.card {x : M // p x = z} = d :=
    constant_number hB (fun z => Nat.card {x : M // p x = z})
      (fun z hz => sheet_number hp z (hg _ hz) (fun x he => hl x (he.symm ▸ hz))) a.property
  dsimp only
  intro z
  haveI : Finite {x : M // p x = z.val} := (hg _ z.property).to_subtype
  let e : Fin d ≃ {x : M // p x = z.val} :=
    (finCongr (hc z.val z.property).symm).trans (Finite.equivFin _).symm
  let q : Fin d → M := Subtype.val ∘ e
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have hz : ∀ i, p (q i) = z.val := fun i => (e i).property
  have hz' : ∀ x, p x = z.val → ∃ i, q i = x := by
    intro x hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  obtain ⟨s,U,ho,hu,_,hs⟩ := all_sheets hp z.val q hq hz hz' fun i =>
    hl _ (by rw [hz];exact z.property)
  exact restrict_triv hp z s U ho hu hs
end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: CoverUnbranched
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

omit [IsManifold 𝓘(ℂ,ℂ) ω M] [ConnectedSpace M] in
theorem outside_critical (g : ℕ) (F : M → RiemannSphere) (hF : Continuous F)
    (hf : ∀ t, ∃ T : Finset M, (∀ x, x ∈ T ↔ F x = t) ∧ T.card ≤ g+1 ∧ T.Nonempty)
    (S : Finset M)
    (hl : ∀ x ∉ S, ∃ u : ℂ → ℂ, AnalyticAt ℂ u (chartAt ℂ x x) ∧
      deriv u (chartAt ℂ x x) ≠ 0 ∧ ∀ᶠ z in 𝓝 (chartAt ℂ x x),
        F ((chartAt ℂ x).symm z) = OnePoint.some (u z))
    (D : Set RiemannSphere) (hD : D.Finite) (hcrit : ∀ x ∈ S, F x ∈ D) :
    ∃ d : ℕ, 0 < d ∧ d ≤ g+1 ∧
      ∀ z : ↥(Dᶜ : Set RiemannSphere), ∃ T : Trivialization (Fin d) (restricted F Dᶜ), z ∈ T.baseSet := by
  have hI := sphere_open_infinite isOpen_univ Set.univ_nonempty
  obtain ⟨a,ha⟩ : Dᶜ.Nonempty := by
    by_contra h
    exact hI (hD.subset fun x _ => Classical.byContradiction (fun hx => h ⟨x,hx⟩))
  have hreg : ∀ x, F x ∈ Dᶜ → ∃ H : PartialHomeomorph M RiemannSphere,
      x ∈ H.source ∧ F =ᶠ[𝓝 x] H := by
    intro x hx
    obtain ⟨u,hu,hd,he⟩ := hl x (fun hs => hx (hcrit x hs))
    exact local_homeo F x u hu hd he
  have hfin : ∀ z ∈ Dᶜ, {x | F x = z}.Finite := by
    intro z _
    obtain ⟨T,hT,_⟩ := hf z
    exact T.finite_toSet.subset (fun x hx => (hT x).mpr hx)
  obtain ⟨T,hT,ht,⟨x,hx⟩⟩ := hf a
  have hx' : F x = a := (hT x).mp hx
  have he : Nat.card {x : M // F x = a} = T.card := by
    have he' : {x | F x = a} = (↑T : Set M) := Set.ext (fun x => (hT x).symm)
    change Nat.card ↥{x | F x = a} = T.card
    rw [he']
    simp [Nat.card_eq_fintype_card]
  refine ⟨Nat.card {x : M // F x = a},?_,by omega,?_⟩
  · rw [he]
    exact Finset.card_pos.mpr ⟨x,hx⟩
  exact finite_cover hF _ (sphere_compl_preconnected D hD) ⟨a,ha⟩ hfin ⟨x,hx'⟩ hreg

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
end

-- file: CoverValues
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.AN
namespace Covers
open Attach

theorem values {M : Type} {g n : ℕ} (F : M → RiemannSphere) (S : Finset M)
    (hs : S.card ≤ 3*g+1) (m : Fin n → M) :
    ∃ (r : ℕ) (q : Fin r → RiemannSphere), 3 ≤ r ∧ r ≤ 3*g+n+4 ∧ Function.Injective q ∧
      (∀ x ∈ S, F x ∈ Set.range q) ∧ ∀ j, F (m j) ∈ Set.range q := by
  classical
  let L : Finset RiemannSphere := {s0,s1,s2}
  have hL : L.card = 3 := by simp [L,s01,s02,s12]
  let R := Finset.univ.image (fun i => F (m i))
  let T := L ∪ (S.image F ∪ R)
  have h₁ := Finset.card_le_card (show L ⊆ T from Finset.subset_union_left)
  have h₂ : T.card ≤ 3*g+n+4 := by
    have hr : R.card ≤ n := by simpa using
      (Finset.card_image_le (s := Finset.univ) (f := fun i => F (m i)))
    have hx := Finset.card_union_le L (S.image F ∪ R)
    have hy := Finset.card_union_le (S.image F) R
    have hz : (S.image F).card ≤ S.card := Finset.card_image_le
    unfold T
    omega
  let e : Fin T.card ≃ ↥T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let q : Fin T.card → RiemannSphere := Subtype.val ∘ e
  have hq : ∀ z ∈ T, z ∈ Set.range q :=
    fun z hz => ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨T.card,q,by omega,h₂,Subtype.val_injective.comp e.injective,?_,?_⟩
  · exact fun x hx => hq _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem _ hx)))))
  exact fun j => hq _ (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
    (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))))

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: StableSmooth
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
variable {g n : ℕ}

theorem stable_smooth (h : stableRange g n) (A : MarkedCurve g n) (hn : A.curve.nodes = ∅) :
    IsStable (markedRelation g n) A := by
  refine stableCriterion A h ?_
  intro K hk
  obtain ⟨x,y,hx,hy,he⟩ := exists_exit A K h hk
  have hm : A.curve.ν x ∈ A.curve.nodes := ⟨x,y,fun e => hy (e ▸ hx),rfl,he.symm⟩
  rw [hn] at hm
  exact hm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: CoverTarget
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
namespace Covers

def sphere : NodalCurve where
  N := RiemannSphere
  C := RiemannSphere
  ν := id
  isQuotientMap := (Homeomorph.refl RiemannSphere).isQuotientMap
  fibre_le_two _ _ _ h _ := Or.inl h
  nodes_finite := Set.finite_empty.subset (by
    rintro _ ⟨a,b,h,ha,hb⟩
    exact False.elim (h (ha.trans hb.symm)))
  connected := inferInstance

theorem sphere_no_nodes : sphere.nodes = ∅ := by
  refine Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro _ ⟨a,b,h,ha,hb⟩
  exact False.elim (h (ha.trans hb.symm))

theorem sphere_genus : sphere.arithmeticGenus = 0 := by
  haveI : ConnectedSpace sphere.N := (inferInstance : ConnectedSpace RiemannSphere)
  let K : ConnectedComponents sphere.N := ConnectedComponents.mk Attach.s0
  letI : Unique (ConnectedComponents sphere.N) :=
    { default := K
      uniq := by
        intro x
        obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
        apply ConnectedComponents.coe_eq_coe.mpr
        rw [PreconnectedSpace.connectedComponent_eq_univ,
          PreconnectedSpace.connectedComponent_eq_univ] }
  have hm : ∀ a : sphere.N, ConnectedComponents.mk a = K := fun _ => Subsingleton.elim _ _
  let e : ↥(ConnectedComponents.mk ⁻¹' {K} : Set sphere.N) ≃ₜ sphere.N :=
    { toEquiv := ⟨Subtype.val,fun x => ⟨x,hm x⟩,fun x => Subtype.ext rfl,fun _ => rfl⟩
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hK : sphere.componentGenus K = 0 := by
    unfold NodalCurve.componentGenus
    rw [Attach.finrank_H1_congr e]
    exact (congrArg (· / 2) SphereGenus.riemannSphere_genus_zero).trans (Nat.zero_div 2)
  have hsum : (∑ᶠ i : ConnectedComponents sphere.N, (sphere.componentGenus i : ℤ)) =
      (sphere.componentGenus K : ℤ) := by
    apply finsum_eq_single _ K
    exact fun _ h => False.elim (h (Subsingleton.elim _ _))
  have hc : sphere.numComponents = 1 := Nat.card_unique
  have hn : sphere.numNodes = 0 := by simp [NodalCurve.numNodes,sphere_no_nodes]
  rw [NodalCurve.arithmeticGenus,hsum,hK,hc,hn]
  norm_num

def target {n : ℕ} (q : Fin n → RiemannSphere) (hq : Function.Injective q)
    (h : 3 ≤ n) : StableMarked 0 n := by
  have hg : stableRange 0 n := by unfold stableRange;omega
  let A : MarkedCurve 0 n :=
    { curve := sphere
      mark := q
      legal := ⟨hq,by
        rintro i ⟨a,b,h,ha,hb⟩
        exact h (ha.trans hb.symm)⟩
      genus_eq := by simpa using sphere_genus }
  exact ⟨A,stable_smooth hg A sphere_no_nodes⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: CoverRepresent
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open scoped Manifold ContDiff
open ImplicitAtlas.Full.AN
namespace Covers

variable {g n : ℕ}

theorem represent (A : StableMarked g n) (hn : A.val.curve.nodes = ∅) :
    ∃ (r : ℕ) (q : Fin r → RiemannSphere) (F : A.val.curve.N → RiemannSphere) (d : ℕ),
      3 ≤ r ∧ r ≤ 3*g+n+4 ∧ Function.Injective q ∧
      ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F ∧
      (∀ t, (F ⁻¹' {t}).Finite) ∧ Function.Surjective F ∧
      (∀ j, F ((normalizeSmooth A.val.curve hn).symm (A.val.mark j)) ∈ Set.range q) ∧
      0 < d ∧ d ≤ g+1 ∧
      ∀ z : ↥((Set.range q)ᶜ : Set RiemannSphere),
        ∃ T : Trivialization (Fin d) (restricted F (Set.range q)ᶜ), z ∈ T.baseSet := by
  haveI := A.val.curve.connected
  let e := normalizeSmooth A.val.curve hn
  obtain ⟨p⟩ := (inferInstance : Nonempty A.val.curve.C)
  obtain ⟨F,S,hF,_,hf,hs,hl⟩ := bounded_projection A hn (e.symm p)
  obtain ⟨r,q,hr,hr',hq,hq',hm⟩ := values F S hs (fun j => e.symm (A.val.mark j))
  obtain ⟨d,hd,hd',ht⟩ := outside_critical g F hF.continuous hf S hl (Set.range q)
    (Set.finite_range q) hq'
  refine ⟨r,q,F,d,hr,hr',hq,hF,?_,?_,hm,hd,hd',ht⟩
  · intro t
    obtain ⟨T,hT,_⟩ := hf t
    exact T.finite_toSet.subset fun x hx => (hT x).mpr hx
  intro t
  obtain ⟨T,hT,_,⟨x,hx⟩⟩ := hf t
  exact ⟨x,(hT x).mp hx⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
#print axioms Covers.bounded_projection
#print axioms Covers.local_homeo
#print axioms Covers.single_sheet
#print axioms Covers.all_sheets
#print axioms Covers.constant_number
#print axioms Covers.sheet_number
#print axioms Covers.trivialize
#print axioms Covers.restrict_triv
#print axioms Covers.finite_cover
#print axioms Covers.outside_critical
#print axioms Covers.represent
#print axioms Covers.target
