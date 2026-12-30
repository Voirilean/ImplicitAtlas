import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Schiffer
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

-- file: DenseInverse
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-- The inverse of a continuous bijection is continuous if it is so on a dense
stratum with dense inverse image, and that stratum is locally connected even at
the missing points. No compactness of the whole source is required. -/
theorem inverse_of_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X ≃ Y) (hf : Continuous f) (S : Set Y)
    (hk : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ U)
    (hd : Dense S) (hd' : Dense (f ⁻¹' S))
    (hl : ∀ y ∉ S, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ S))
    (hc : ∀ y ∈ S, ContinuousAt f.symm y) :
    Continuous f.symm := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hys : y ∈ S
  · exact hc _ hys
  intro A hA
  obtain ⟨K,hK,hx,hKA⟩ := hk _ A hA
  have hclosed := (hK.image hf).isClosed
  have hbound := ((hK.inter_right (isOpen_interior (s := K)).isClosed_compl).image hf).isClosed
  have hy : y ∈ (f '' (K \ interior K))ᶜ := by
    rintro ⟨x,⟨_,hn⟩,rfl⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (by simpa using hx))
  obtain ⟨V,hV,hVU,hconn⟩ := hl _ hys _ (hbound.isOpen_compl.mem_nhds hy)
  have hz : ∀ z ∈ V ∩ S, z ∈ f '' K → z ∈ interior (f '' K) := by
    rintro _ ⟨hv,hs⟩ ⟨x,hk,rfl⟩
    have hi : x ∈ interior K := by
      by_contra hn
      exact hVU hv ⟨x,⟨hk,hn⟩,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have ht : K ∈ 𝓝 (f.symm (f x)) := by
      rw [f.symm_apply_apply]
      exact mem_interior_iff_mem_nhds.mp hi
    filter_upwards [hc _ hs ht] with z h
    exact ⟨f.symm z,h,f.apply_symm_apply z⟩
  have hvs : V ∩ S ⊆ f '' K := by
    have hm : f ⁻¹' V ∈ 𝓝 (f.symm y) := hf.continuousAt (by simpa using hV)
    obtain ⟨x,⟨hxV,hxK⟩,hxS⟩ :=
      mem_closure_iff_nhds.mp (hd' (f.symm y)) _ (inter_mem hm hx)
    have ht : (V ∩ S ∩ interior (f '' K)).Nonempty :=
      ⟨f x,⟨hxV,hxS⟩,hz _ ⟨hxV,hxS⟩ ⟨x,hxK,rfl⟩⟩
    have hsub : V ∩ S ⊆ interior (f '' K) ∪ (f '' K)ᶜ :=
      fun z hz' => (em (z ∈ f '' K)).imp (hz z hz') id
    intro z h
    by_contra hn
    obtain ⟨w,_,hi,hout⟩ := hconn _ _ isOpen_interior hclosed.isOpen_compl hsub ht ⟨z,h,hn⟩
    exact hout (interior_subset hi)
  change f.symm ⁻¹' A ∈ 𝓝 y
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)] with z hz'
  have hc' : z ∈ closure (V ∩ S) := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨t,⟨ht,hv⟩,hs⟩ := mem_closure_iff_nhds.mp (hd z) _
      (inter_mem hW (mem_interior_iff_mem_nhds.mp hz'))
    exact ⟨t,ht,hv,hs⟩
  obtain ⟨x,hx',rfl⟩ := closure_minimal hvs hclosed hc'
  exact (show f.symm (f x) ∈ A by rw [f.symm_apply_apply]; exact hKA hx')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: CoordinatePunctures
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Punctures

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℝ}

def shrink (r : ℝ) (x : E) := (r / (1 + ‖x‖)) • x

theorem shrink_cont (r : ℝ) : Continuous (shrink (E := E) r) :=
  (continuous_const.div (continuous_const.add continuous_id.norm)
    (fun x => (show (1:ℝ) + ‖x‖ ≠ 0 by positivity))).smul continuous_id

theorem shrink_mem (hr : 0 < r) (x : E) : shrink r x ∈ ball (0:E) r := by
  rw [mem_ball_zero_iff,shrink,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  linarith

theorem shrink_surj (hr : 0 < r) {y : E} (hy : y ∈ ball (0:E) r) :
    shrink r ((r - ‖y‖)⁻¹ • y) = y := by
  have hp := sub_pos.mpr (mem_ball_zero_iff.mp hy)
  rw [shrink,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
  have h : r / (1 + (r - ‖y‖)⁻¹ * ‖y‖) * (r - ‖y‖)⁻¹ = 1 := by
    have hn : 0 < 1 + (r - ‖y‖)⁻¹ * ‖y‖ := by positivity
    field_simp
  rw [h,one_smul]

variable {m d : ℕ}
abbrev Coord (m d : ℕ) := (Fin m → ℂ) × (Fin d → ℂ)
def expLast (x : Coord m d) : Coord m d := (x.1,fun i => Complex.exp (x.2 i))

theorem connected (hr : 0 < r) :
    IsPreconnected {y : Coord m d | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0} := by
  have hc : Continuous (expLast (m := m) (d := d)) :=
    continuous_fst.prod_mk (continuous_pi fun i =>
      Complex.continuous_exp.comp ((continuous_apply i).comp continuous_snd))
  have he : {y : Coord m d | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0} =
      Set.range (shrink r ∘ expLast (m := m) (d := d)) := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      let x := (r - ‖y‖)⁻¹ • y
      have hp := sub_pos.mpr (mem_ball_zero_iff.mp hy)
      have hx : ∀ i, x.2 i ≠ 0 := fun i =>
        smul_ne_zero (inv_ne_zero hp.ne') (h i)
      refine ⟨(x.1,fun i => Complex.log (x.2 i)),?_⟩
      have ha : expLast (x.1,fun i => Complex.log (x.2 i)) = x :=
        Prod.ext rfl (funext fun i => Complex.exp_log (hx i))
      rw [Function.comp_apply,ha]
      exact shrink_surj hr hy
    rintro ⟨x,rfl⟩
    refine ⟨shrink_mem hr _,fun i => ?_⟩
    exact smul_ne_zero (show (r / (1 + ‖expLast x‖)) ≠ 0 by positivity)
      (Complex.exp_ne_zero (x.2 i))
  rw [he]
  exact isPreconnected_range ((shrink_cont r).comp hc)

end Punctures

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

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
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
#print axioms Covers.bounded_projection
#print axioms inverse_of_dense
#print axioms Punctures.connected
#print axioms Covers.Pole.critical
#print axioms Covers.Pole.fibres
#print axioms Covers.Pole.holomorphic
