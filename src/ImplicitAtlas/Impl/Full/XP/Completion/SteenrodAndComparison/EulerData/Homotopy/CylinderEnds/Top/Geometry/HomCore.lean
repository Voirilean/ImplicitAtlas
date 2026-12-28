import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Setup
import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison

/-!
# The homotopy of the two chart maps, without the boundary atlas

The homotopy only uses the slice solver at the end point.  It is stated over an arbitrary space
of parameters, so that the boundary atlas never has to be unfolded while it is checked.
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

section Core

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  {S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}
  {φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}
  [CompactSpace ↥(famZeros S)]
  {I : Finset ι} {x : ↥(famZeros S)} {t₀ : Set.Icc (0:ℝ) 1}
  {e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)}
  [MemTrivializationAtlas e₀] (d : EndData S φ I x t₀ e₀)

theorem core_homotopy {Q : Type} [TopologicalSpace Q]
    (v : Q → VFC.Rn r) (hvc : Continuous v) (hvδ : ∀ q, ‖v q‖ < d.δ)
    (kc wc : Q → VFC.Rn n × Obs (famDim φ) I) (hkc : Continuous kc) (hwc : Continuous wc)
    (hkcd : ∀ q, dist ((kc q, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
      (endBase φ I x.val.1) < d.δ)
    (hwcd : ∀ q, dist ((wc q, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
      (endBase φ I x.val.1) < d.δ)
    (hbE : ∀ q, endEq S φ I x.val.1 t₀ e₀ (kc q, (0:ℝ)) = v q)
    (hwE : ∀ q, endEq S φ I x.val.1 t₀ e₀ (wc q, (0:ℝ)) = 0)
    (hkw : ∀ q, v q = 0 → kc q = wc q)
    (l : Q → unitInterval) (hl : Continuous l) (μ : unitInterval) (ct : ℝ) (hct0 : ct ≠ 0) :
    ∃ H : C(Q × unitInterval, (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I),
      (∀ q, H (q, 0) =
        (((kc q).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ (l q)), (kc q).2)) ∧
      (∀ q, H (q, 1) =
        (((d.𝔐.Ψ (v q) (wc q, d.δ/2 * (l q : ℝ))).1 - chartAt (VFC.Rn n) x.val.1 x.val.1,
          ts ct μ (l q)), (d.𝔐.Ψ (v q) (wc q, d.δ/2 * (l q : ℝ))).2)) ∧
      (∀ q s, H (q, s) = ((0, 0), 0) →
        v q = 0 ∧ wc q = (endBase φ I x.val.1).1 ∧ l q = μ) := by
  have hkc1 : ∀ q, dist (kc q) (endBase φ I x.val.1).1 < d.δ :=
    fun q => lt_of_le_of_lt (le_max_left _ _) (hkcd q)
  have hwc1 : ∀ q, dist (wc q) (endBase φ I x.val.1).1 < d.δ :=
    fun q => lt_of_le_of_lt (le_max_left _ _) (hwcd q)
  let αH : Q × unitInterval → VFC.Rn n × Obs (famDim φ) I := fun q =>
    wc q.1 + max 0 (1 - 2 * (q.2:ℝ)) • (kc q.1 - wc q.1)
  let σH : Q × unitInterval → ℝ := fun q =>
    max 0 (2 * (q.2:ℝ) - 1) * (d.δ/2 * (l q.1 : ℝ))
  have hθ1 : ∀ s : unitInterval, max 0 (1 - 2 * (s:ℝ)) ∈ Set.Icc (0:ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.1])⟩
  have hθ2 : ∀ s : unitInterval, max 0 (2 * (s:ℝ) - 1) ∈ Set.Icc (0:ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩
  have hσ0 : ∀ q, 0 ≤ σH q := fun q => mul_nonneg (hθ2 q.2).1 (d.hτs (l q.1)).1
  have hσle : ∀ q, σH q ≤ d.δ/2 := fun q =>
    (mul_le_of_le_one_left (d.hτs (l q.1)).1 (hθ2 q.2).2).trans (d.hτs (l q.1)).2
  have hαd : ∀ q, dist (αH q) (endBase φ I x.val.1).1 < d.δ := fun q =>
    (convex_ball (endBase φ I x.val.1).1 d.δ).add_smul_sub_mem (hwc1 q.1) (hkc1 q.1) (hθ1 q.2)
  have hHd : ∀ q, dist (αH q, σH q) (endBase φ I x.val.1) < d.δ := by
    intro q
    refine max_lt (hαd q) ?_
    show dist (σH q) 0 < d.δ
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hσ0 q)]
    linarith [hσle q, d.hδ]
  let hH : Q × unitInterval → VFC.Rn n × Obs (famDim φ) I := fun q =>
    d.𝔐.Ψ (v q.1) (αH q, σH q)
  have hHq : ∀ q, dist (hH q, σH q) (endBase φ I x.val.1) < d.𝔐.a/2 := fun q =>
    d.hΨ _ (αH q, σH q) (hvδ q.1) (hHd q)
  have hsc : Continuous fun q : Q × unitInterval => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hlc : Continuous fun q : Q × unitInterval => (l q.1 : ℝ) :=
    continuous_subtype_val.comp (hl.comp continuous_fst)
  have hαc : Continuous αH :=
    (hwc.comp continuous_fst).add ((continuous_const.max
      (continuous_const.sub (continuous_const.mul hsc))).smul
      ((hkc.comp continuous_fst).sub (hwc.comp continuous_fst)))
  have hσc : Continuous σH :=
    (continuous_const.max ((continuous_const.mul hsc).sub continuous_const)).mul
      (continuous_const.mul hlc)
  have hHc : Continuous hH :=
    d.𝔐.cont.comp_continuous
      ((hvc.comp continuous_fst).prod_mk (hαc.prod_mk hσc))
      fun q => ⟨mem_ball_zero_iff.2 ((hvδ q.1).trans d.hδlt), (hHd q).trans d.hδlt⟩
  let H : C(Q × unitInterval, (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) :=
    ⟨fun q => (((hH q).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ (l q.1)), (hH q).2),
      (((continuous_fst.comp hHc).sub continuous_const).prod_mk
        ((ts ct μ).continuous.comp (hl.comp continuous_fst))).prod_mk (continuous_snd.comp hHc)⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro q
    have hα0 : αH (q, 0) = kc q := by
      show wc q + max 0 (1 - 2 * ((0:unitInterval):ℝ)) • (kc q - wc q) = kc q
      rw [Set.Icc.coe_zero, mul_zero, sub_zero, max_eq_right zero_le_one, one_smul,
        add_sub_cancel]
    have hσ00 : σH (q, 0) = 0 := by
      show max 0 (2 * ((0:unitInterval):ℝ) - 1) * (d.δ/2 * (l q:ℝ)) = 0
      rw [Set.Icc.coe_zero, mul_zero, zero_sub, max_eq_left (by norm_num : (-1:ℝ) ≤ 0), zero_mul]
    have hh0 : hH (q, 0) = kc q := by
      show d.𝔐.Ψ (v q) (αH (q, 0), σH (q, 0)) = kc q
      rw [hα0, hσ00]
      exact psi_sol S φ d.𝔐 _ (kc q, 0) ((hvδ q).trans d.hδlt) ((hkcd q).trans d.hδb)
        (le_refl (0:ℝ)) (hbE q)
    show (((hH (q, 0)).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ (l q)), (hH (q, 0)).2) = _
    rw [hh0]
  · intro q
    have hα1 : αH (q, 1) = wc q := by
      show wc q + max 0 (1 - 2 * ((1:unitInterval):ℝ)) • (kc q - wc q) = wc q
      rw [Set.Icc.coe_one, max_eq_left (by norm_num : (1 - 2 * (1:ℝ)) ≤ 0), zero_smul, add_zero]
    have hσ1 : σH (q, 1) = d.δ/2 * (l q:ℝ) := by
      show max 0 (2 * ((1:unitInterval):ℝ) - 1) * (d.δ/2 * (l q:ℝ)) = d.δ/2 * (l q:ℝ)
      rw [Set.Icc.coe_one, max_eq_right (by norm_num : (0:ℝ) ≤ 2 * 1 - 1),
        show (2 * (1:ℝ) - 1) = 1 by norm_num, one_mul]
    have hh1 : hH (q, 1) = d.𝔐.Ψ (v q) (wc q, d.δ/2 * (l q:ℝ)) := by
      show d.𝔐.Ψ (v q) (αH (q, 1), σH (q, 1)) = _
      rw [hα1, hσ1]
    show (((hH (q, 1)).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ (l q)), (hH (q, 1)).2) = _
    rw [hh1]
  · intro q s h
    have hA := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
    have hB := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).2
    have hC := (Prod.ext_iff.1 h).2
    have hl' : l q = μ := by
      have h' := congrArg (fun w : VFC.Rn 1 => w 0) hB
      have h'' : ct * ((l q:ℝ) - (μ:ℝ)) = 0 := by
        have h3 : (ts ct μ (l q)) 0 = ct * ((l q:ℝ) - (μ:ℝ)) := by
          show ((ct * ((l q:ℝ) - μ)) • EuclideanSpace.single (0 : Fin 1) (1:ℝ)) 0 = _
          simp
        rw [← h3]
        exact h'
      exact Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 h'').resolve_left hct0))
    have hhz : hH (q, s) = (endBase φ I x.val.1).1 :=
      Prod.ext (sub_eq_zero.1 hA) hC
    have hvv : ‖v q‖ < d.𝔐.a := (hvδ q).trans d.hδlt
    have hsol1 : endEq S φ I x.val.1 t₀ e₀ (hH (q, s), σH (q, s)) = v q :=
      d.𝔐.solve _ (αH (q, s), σH (q, s)) hvv ((hHd _).trans d.hδlt) (hσ0 _)
    have hcol0 : endEq S φ I x.val.1 t₀ e₀ ((endBase φ I x.val.1).1, σH (q, s)) = 0 :=
      endEq_collar S φ I x.val.1 t₀ e₀ d.hx d.s₀ d.hcol d.h00 _ (hσ0 _)
        (by linarith [hσle (q, s), d.hδ8])
    have hv0 : v q = 0 := by
      rw [← hsol1, hhz]
      exact hcol0
    refine ⟨hv0, ?_, hl'⟩
    rcases le_total (s:ℝ) (1/2) with hs | hs
    · have hσs : σH (q, s) = 0 := by
        show max 0 (2 * (s:ℝ) - 1) * (d.δ/2 * (l q:ℝ)) = 0
        rw [max_eq_left (by linarith), zero_mul]
      have hkw' : kc q = wc q := hkw q hv0
      have hαs : αH (q, s) = wc q := by
        show wc q + max 0 (1 - 2 * (s:ℝ)) • (kc q - wc q) = wc q
        rw [hkw', sub_self, smul_zero, add_zero]
      have hhw : hH (q, s) = wc q := by
        show d.𝔐.Ψ (v q) (αH (q, s), σH (q, s)) = wc q
        rw [hv0, hαs, hσs]
        exact psi_sol S φ d.𝔐 0 (wc q, 0) d.hn0 ((hwcd q).trans d.hδb) (le_refl (0:ℝ)) (hwE q)
      rw [← hhw, hhz]
    · have hαs : αH (q, s) = wc q := by
        show wc q + max 0 (1 - 2 * (s:ℝ)) • (kc q - wc q) = wc q
        rw [max_eq_left (by linarith), zero_smul, add_zero]
      have hhw : d.𝔐.Ψ 0 (wc q, σH (q, s)) = (endBase φ I x.val.1).1 := by
        rw [← hhz]
        show _ = d.𝔐.Ψ (v q) (αH (q, s), σH (q, s))
        rw [hv0, hαs]
      have hd1 : dist (wc q, σH (q, s)) (endBase φ I x.val.1) < d.𝔐.a := by
        have := hHd (q, s)
        rw [hαs] at this
        exact this.trans d.hδlt
      have hback := psi_back S φ d.𝔐 (wc q, σH (q, s)) hd1 ((hwcd q).trans d.hδb) (hwE q)
        (by rw [hhw]
            have := hHq (q, s)
            rw [hhz] at this
            exact this.trans_le (by linarith [d.𝔐.ha, d.𝔐.hab]))
      have hback' : d.𝔐.Ψ 0 (d.𝔐.Ψ 0 (wc q, σH (q, s)), 0) = wc q := hback
      rw [← hback', hhw]
      exact psi_sol S φ d.𝔐 0 ((endBase φ I x.val.1).1, 0) d.hn0
        (by rw [show (((endBase φ I x.val.1).1, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ) =
              endBase φ I x.val.1 from rfl, dist_self]
            exact d.𝔐.ha.trans_le d.𝔐.hab) (le_refl (0:ℝ)) d.hz₀

end Core

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
