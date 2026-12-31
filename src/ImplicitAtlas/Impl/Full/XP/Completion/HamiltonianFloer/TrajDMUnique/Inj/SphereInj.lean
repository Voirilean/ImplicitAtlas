import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.InfinityCoordinateRepair
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Rigidity of Injective Holomorphic Endomorphisms of `AN.RiemannSphere`

Shows that any injective holomorphic map `g : AN.RiemannSphere → AN.RiemannSphere` fixing
`0`, `1`, and `∞` is the identity. The finite coordinate `f : ℂ → ℂ` is entire with at most
a pole of finite order `k` at `∞` (extracted from analyticity of the infinity-chart coordinate
at `0`), hence is a polynomial by iterated `dslope` + Liouville; an injective complex polynomial
has degree `≤ 1` by the Fundamental Theorem of Algebra, and fixing `0, 1` forces `f = id`.
-/

noncomputable section

open scoped Manifold ContDiff Topology Polynomial
open Filter
open ImplicitAtlas.Full
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open Chartwise

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

private lemma ne_zero_eventually_cocompact : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [Bornology.isBounded_singleton (x := (0 : ℂ))] with z hz
  exact hz

private lemma tendsto_inv_cocompact_nhdsWithin :
    Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  · filter_upwards [ne_zero_eventually_cocompact] with z hz
    exact inv_ne_zero hz

/-- An entire function `f : ℂ → ℂ` with `f z / z^k → c` at `∞` is a polynomial. -/
private lemma exists_poly_of_tendsto_div_pow :
    ∀ (k : ℕ) {f : ℂ → ℂ}, Differentiable ℂ f →
      ∀ {c : ℂ}, Tendsto (fun z : ℂ => f z / z ^ k) (cocompact ℂ) (𝓝 c) →
      ∃ P : ℂ[X], ∀ z : ℂ, f z = P.eval z := by
  intro k
  induction k with
  | zero =>
    intro f hf c hlim
    have hlim' : Tendsto f (cocompact ℂ) (𝓝 c) := by simpa using hlim
    refine ⟨Polynomial.C c, fun z => ?_⟩
    rw [Polynomial.eval_C]
    exact hf.apply_eq_of_tendsto_cocompact z hlim'
  | succ m ih =>
    intro f hf c hlim
    have hdg : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
    have hinv0 : Tendsto (fun z : ℂ => (z⁻¹) ^ (m + 1)) (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) :=
        tendsto_inv_cocompact_nhdsWithin.mono_right nhdsWithin_le_nhds
      simpa using h1.pow (m + 1)
    have hlim_g : Tendsto (fun z : ℂ => dslope f 0 z / z ^ m) (cocompact ℂ) (𝓝 c) := by
      have hsub : Tendsto (fun z : ℂ => f z / z ^ (m + 1) - f 0 * (z⁻¹) ^ (m + 1))
          (cocompact ℂ) (𝓝 (c - f 0 * 0)) := hlim.sub (hinv0.const_mul (f 0))
      rw [mul_zero, sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [ne_zero_eventually_cocompact] with z hz
      rw [dslope_of_ne _ hz, slope_def_field, sub_zero]
      field_simp [pow_succ, hz]
      left; ring
    obtain ⟨Q, hQ⟩ := ih hdg hlim_g
    refine ⟨Polynomial.C (f 0) + Polynomial.X * Q, fun z => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ← hQ z]
    have key := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul] at key
    linear_combination -key

/-- An injective complex polynomial fixing `0` and `1` is the identity. -/
private lemma poly_eval_eq_id_of_inj (P : ℂ[X]) (hinj : Function.Injective P.eval)
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 1) (z : ℂ) : P.eval z = z := by
  have hdeg : P.natDegree ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ P.natDegree := by omega
    have hP'_ne : Polynomial.derivative P ≠ 0 := by
      intro hzero
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hzero
      omega
    have hex_z0 : ∃ z₀ : ℂ, (Polynomial.derivative P).eval z₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hinf : Set.Infinite (Set.univ : Set ℂ) := Set.infinite_univ
      have hfin : {z : ℂ | (Polynomial.derivative P).eval z = 0}.Finite := by
        have hsub : {z : ℂ | (Polynomial.derivative P).eval z = 0} ⊆
            ((Polynomial.derivative P).roots.toFinset : Set ℂ) := by
          intro z hz
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne]
          exact hz
        exact (Finset.finite_toSet _).subset hsub
      exact hinf (hfin.subset fun z _ => hall z)
    obtain ⟨z₀, hz₀⟩ := hex_z0
    let R : ℂ[X] := P - Polynomial.C (P.eval z₀)
    have hR0 : R.IsRoot z₀ := by simp [R]
    obtain ⟨Q, hRQ⟩ := Polynomial.dvd_iff_isRoot.2 hR0
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, mul_zero] at hRQ
      have hPconst : P = Polynomial.C (P.eval z₀) := sub_eq_zero.1 hRQ
      have : P.natDegree = 0 := by rw [hPconst, Polynomial.natDegree_C]
      omega
    have hRdeg : R.natDegree = P.natDegree := by
      rw [Polynomial.natDegree_sub_C]
    have hQdeg : 1 ≤ Q.natDegree := by
      have hmul : R.natDegree = (Polynomial.X - Polynomial.C z₀).natDegree + Q.natDegree := by
        rw [hRQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hQ_ne]
      rw [Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hQ_z0 : Q.eval z₀ ≠ 0 := by
      have hderiv := congrArg Polynomial.derivative hRQ
      simp only [R, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul] at hderiv
      have hev := congrArg (fun p : ℂ[X] => p.eval z₀) hderiv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      rwa [← hev]
    have hQ_deg_pos : 0 < Q.degree := by
      rw [Polynomial.degree_eq_natDegree hQ_ne]
      exact_mod_cast (by omega : 0 < Q.natDegree)
    obtain ⟨z₁, hz₁⟩ := Complex.exists_root hQ_deg_pos
    have hz10 : z₁ ≠ z₀ := fun h => hQ_z0 (h ▸ hz₁)
    have hPeq : P.eval z₁ = P.eval z₀ := by
      have hR1 : R.eval z₁ = 0 := by
        rw [hRQ, Polynomial.eval_mul, hz₁, mul_zero]
      simp only [R, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hR1
      exact hR1
    exact hz10 (hinj hPeq)
  have hPeq : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc0 : P.coeff 0 = 0 := by
    have := h0; rw [hPeq] at this; simpa using this
  have hc1 : P.coeff 1 = 1 := by
    have := h1; rw [hPeq, hc0] at this; simpa using this
  rw [hPeq, hc0, hc1]; simp

/-- Any injective holomorphic endomorphism of `AN.RiemannSphere` fixing `0`, `1`, and `∞`
is the identity. -/
theorem riemannSphere_hol_inj_fix_three
    (g : AN.RiemannSphere → AN.RiemannSphere)
    (hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g)
    (hinj : Function.Injective g)
    (h0 : g (OnePoint.some 0) = OnePoint.some 0)
    (h1 : g (OnePoint.some 1) = OnePoint.some 1)
    (hinf : g OnePoint.infty = OnePoint.infty) :
    ∀ w : AN.RiemannSphere, g w = w := by
  have hc := (contMDiff_sphere_iff (n := ω)).1 hhol
  let f : ℂ → ℂ := fun z => toC (g (OnePoint.some z))
  have hval : ∀ z : ℂ, g (OnePoint.some z) = OnePoint.some (f z) := by
    intro z
    have hne : g (OnePoint.some z) ≠ OnePoint.infty := fun h =>
      OnePoint.coe_ne_infty z (hinj (h.trans hinf.symm))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
    show _ = OnePoint.some (toC (g (OnePoint.some z)))
    rw [← hw]; rfl
  have hf_diff : Differentiable ℂ f := fun z => by
    have hz : g (OnePoint.some z) ≠ OnePoint.infty := fun h =>
      OnePoint.coe_ne_infty z (hinj (h.trans hinf.symm))
    exact (hc.2.1 z hz).differentiableAt (by simp)
  have hf_inj : Function.Injective f := fun z₁ z₂ h =>
    OnePoint.coe_injective (hinj ((hval z₁).trans ((congrArg OnePoint.some h).trans (hval z₂).symm)))
  have hf0 : f 0 = 0 := OnePoint.coe_injective ((hval 0).symm.trans h0)
  have hf1 : f 1 = 1 := OnePoint.coe_injective ((hval 1).symm.trans h1)
  let h : ℂ → ℂ := fun w => chartInf (g (chartInf.symm w))
  have hh_an : AnalyticAt ℂ h 0 := by
    have hinv0 : inv (OnePoint.some (0 : ℂ)) = (OnePoint.infty : RiemannSphere) := by
      rw [inv_coe, if_pos rfl]
    have hcd := hc.2.2.2.2 0 (by rw [hinv0, hinf]; exact OnePoint.infty_ne_coe 0)
    exact hcd.analyticAt
  have hh_off : ∀ w : ℂ, w ≠ 0 → h w = (f w⁻¹)⁻¹ := by
    intro w hw
    show chartInf (g (chartInf.symm w)) = (f w⁻¹)⁻¹
    rw [chartInf_symm_apply, inv_coe, if_neg hw, hval w⁻¹, chartInf_apply, inv_coe]
    have hfw : f w⁻¹ ≠ 0 := fun h0' => inv_ne_zero hw (hf_inj (h0'.trans hf0.symm))
    rw [if_neg hfw, toC_coe]
  have hh_not_ev0 : ¬ (h =ᶠ[𝓝 0] 0) := by
    intro hev
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 hev
    have hw_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r / 2 ≠ 0)
    have hw_dist : dist ((r / 2 : ℝ) : ℂ) 0 < r := by
      rw [Complex.dist_eq, sub_zero, Complex.abs_ofReal, abs_of_pos (by linarith)]
      linarith
    have h0' : h ((r / 2 : ℝ) : ℂ) = 0 := hr hw_dist
    rw [hh_off _ hw_ne] at h0'
    exact inv_ne_zero (fun hfz => inv_ne_zero hw_ne (hf_inj (hfz.trans hf0.symm))) h0'
  obtain ⟨k, u, hu_an, hu0, hhu⟩ :=
    (hh_an.exists_eventuallyEq_pow_smul_nonzero_iff).2 hh_not_ev0
  have hlim : Tendsto (fun z : ℂ => f z / z ^ k) (cocompact ℂ) (𝓝 (u 0)⁻¹) := by
    have hu_lim : Tendsto (fun z : ℂ => (u z⁻¹)⁻¹) (cocompact ℂ) (𝓝 (u 0)⁻¹) :=
      ((hu_an.continuousAt.tendsto.comp
        (tendsto_inv_cocompact_nhdsWithin.mono_right nhdsWithin_le_nhds)).inv₀ hu0)
    refine hu_lim.congr' ?_
    have hhu_z : ∀ᶠ z : ℂ in cocompact ℂ, h z⁻¹ = (z⁻¹ - 0) ^ k • u z⁻¹ :=
      (tendsto_inv_cocompact_nhdsWithin.mono_right nhdsWithin_le_nhds).eventually hhu
    filter_upwards [ne_zero_eventually_cocompact, hhu_z] with z hz hhz
    rw [sub_zero, smul_eq_mul, hh_off z⁻¹ (inv_ne_zero hz), _root_.inv_inv] at hhz
    have hpow : (z⁻¹) ^ k = (z ^ k)⁻¹ := inv_pow z k
    rw [hpow] at hhz
    have hmul : (f z)⁻¹ * z ^ k = u z⁻¹ := by
      rw [hhz, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hz), one_mul]
    rw [← hmul, mul_inv, _root_.inv_inv, div_eq_mul_inv]
  obtain ⟨P, hP⟩ := exists_poly_of_tendsto_div_pow k hf_diff hlim
  have hfid : ∀ z : ℂ, f z = z := fun z => by
    rw [hP z]
    exact poly_eval_eq_id_of_inj P (fun a b hab => hf_inj (by rw [hP a, hP b]; exact hab))
      (by rw [← hP 0]; exact hf0) (by rw [← hP 1]; exact hf1) z
  intro w
  induction w using OnePoint.rec with
  | infty => exact hinf
  | coe z => rw [hval z, hfid z]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj
