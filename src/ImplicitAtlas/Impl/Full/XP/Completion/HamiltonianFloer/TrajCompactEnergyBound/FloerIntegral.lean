import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.RectIntegral

/-!
# Integrated Floer energy inequality on finite cylinder rectangles

Combines the pointwise Floer identity (`FloerIdentity`) and Hamiltonian chain rule (`FloerDeriv`)
with Fubini (`RectIntegral`) and FTC to bound the Floer energy of main cylinder `i` on
`[0, 2π) × [R₁, R₂]`, and lifts sequence rectangle bounds to
`mainPieceFloerEnergyOn σ a.toData i Set.univ`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

noncomputable section

open scoped Classical Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerDeriv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.RectIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIntegral

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n k : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Integrated Floer energy upper bound on `[0, 2π) × [R₁, R₂]`. -/
theorem floerEnergy_rect_le
    {F : (Fin n → ℝ) × X × ℝ → ℝ} {C_H : ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ F
      (AN.floerSimplex n ×ˢ Set.univ))
    (hFeq : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ),
      F (p.val, x, τ) = σ.hamiltonian p x (τ : AN.FloerTime))
    (hC_H : 0 ≤ C_H)
    (hFbound : ∀ (p : AN.FloerSimplex n) (x : X) (τ : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (v : Fin n → ℝ),
        |fderivWithin ℝ (fun q : Fin n → ℝ => F (q, x, τ)) (AN.floerSimplex n) p.val v| ≤
          C_H * ‖v‖)
    (a : FloerTrajectory σ γm γp k) (i : Fin k) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc R₁ R₂,
      ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) ≤
      ENNReal.ofReal (
        (∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
        C_H * (coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁))) ∧
      0 ≤ (∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
        C_H * (coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁)) := by
  haveI := M.symp.manifold
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let rect : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc R₁ R₂
  have ⟨hdH_cont, hdpH_cont⟩ := continuous_dH_and_dpH hF hFeq a i
  have hdisk_cont : Continuous (fun q : ℝ × ℝ =>
      diskDensity M (mainCylC a i) ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)) := by
    have h1 : Continuous (diskDensity M (mainCylC a i)) := continuous_iff_continuousAt.mpr fun z =>
      (diskDensity_contDiffAt M ((mainCylC_smooth a i z).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))).continuousAt
    exact h1.comp ((Complex.continuous_ofReal.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
  have hdens_cont : Continuous (fun q : ℝ × ℝ =>
      AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) := by
    have heq : (fun q : ℝ × ℝ => AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) =
        fun q => diskDensity M (mainCylC a i) ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I) +
          (1 / (2 * Real.pi)) * dHAlongCyl a i q := by
      funext q; exact floerEnergyDensity_eq_symp_add_dH a i q.1 q.2
    rw [heq]; exact hdisk_cont.add (continuous_const.mul hdH_cont)
  have hmv_cont : Continuous (fun q : ℝ × ℝ =>
      (1 / (2 * Real.pi)) * C_H * morseVelocityNorm (a.line.line i) q.2) :=
    continuous_const.mul ((continuous_morseVelocityNorm a.line i).comp continuous_snd)
  have hdTot_cont : Continuous (fun q : ℝ × ℝ =>
      (1 / (2 * Real.pi)) * (dpHAlongCyl F a i q + dHAlongCyl a i q)) :=
    continuous_const.mul (hdpH_cont.add hdH_cont)
  have hdens_int : IntegrableOn (fun q : ℝ × ℝ =>
      AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) rect :=
    integrableOn_rect_of_continuous hdens_cont
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdens_int
    (ae_of_all _ fun q => floerEnergyDensity_nonneg a i q.1 q.2)]
  suffices hreal : ∫ q in rect, AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2 ≤
      (∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
          diskDensity M (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I)) +
        (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
          (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
           σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁))
              ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) +
        C_H * (coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁)) by
    exact ⟨ENNReal.ofReal_le_ofReal hreal,
      le_trans (MeasureTheory.setIntegral_nonneg (measurableSet_Ico.prod measurableSet_Icc)
        fun q _ => floerEnergyDensity_nonneg a i q.1 q.2) hreal⟩
  let f1 : ℝ × ℝ → ℝ := fun q => diskDensity M (mainCylC a i) ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)
  let f2 : ℝ × ℝ → ℝ := fun q => (1 / (2 * Real.pi)) * (dpHAlongCyl F a i q + dHAlongCyl a i q)
  let f3 : ℝ × ℝ → ℝ := fun q => (1 / (2 * Real.pi)) * C_H * morseVelocityNorm (a.line.line i) q.2
  have hi1 : IntegrableOn f1 rect := integrableOn_rect_of_continuous hdisk_cont
  have hi2 : IntegrableOn f2 rect := integrableOn_rect_of_continuous hdTot_cont
  have hi3 : IntegrableOn f3 rect := integrableOn_rect_of_continuous hmv_cont
  have hi12 : IntegrableOn (fun q => f1 q + f2 q) rect := hi1.add hi2
  have hrhs_int : IntegrableOn (fun q => (f1 q + f2 q) + f3 q) rect := hi12.add hi3
  have hpt : ∀ q ∈ rect,
      AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2 ≤ (f1 q + f2 q) + f3 q := by
    intro q hq
    rw [floerEnergyDensity_eq_symp_add_dH a i q.1 q.2]
    have hτ : q.1 / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hq.1.1 hpi, (div_le_one (by positivity)).mpr hq.1.2.le⟩
    have hbd1 : |dpHAlongCyl F a i q| ≤ C_H * ‖AN.FloerSimplex.velocity (a.line.line i q.2).val‖ :=
      hFbound (a.line.line i q.2) (mainCylR a i q) (q.1 / (2 * Real.pi)) hτ _
    have hbd2 : -dpHAlongCyl F a i q ≤ C_H * morseVelocityNorm (a.line.line i) q.2 :=
      le_trans (neg_le_abs _) (le_trans hbd1
        (mul_le_mul_of_nonneg_left (norm_velocity_le_morseVelocityNorm a i q.2) hC_H))
    have hpi_inv : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
    dsimp only [f1, f2, f3, dHAlongCyl]
    nlinarith
  have hle : ∫ q in rect, AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2 ≤
      ∫ q in rect, ((f1 q + f2 q) + f3 q) :=
    MeasureTheory.setIntegral_mono_on hdens_int hrhs_int
      (measurableSet_Ico.prod measurableSet_Icc) hpt
  refine le_trans hle (le_of_eq ?_)
  rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2]
  have hT1 : ∫ q in rect, f1 q =
      ∫ s in R₁..R₂, ∫ t in (0 : ℝ)..(2 * Real.pi),
        diskDensity M (mainCylC a i) ((s : ℂ) + (t : ℂ) * Complex.I) :=
    integral_rect_eq_iterated_symm hpi hR hdisk_cont
  have hT2 : ∫ q in rect, f2 q =
      (1 / (2 * Real.pi)) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        (σ.hamiltonian (a.line.line i R₂) (mainCylR a i (t, R₂))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) -
         σ.hamiltonian (a.line.line i R₁) (mainCylR a i (t, R₁))
            ((t / (2 * Real.pi) : ℝ) : AN.FloerTime))) := by
    rw [integral_rect_eq_iterated hpi hR hdTot_cont, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_hamiltonian_along_cyl hF hFeq a i t s)
      (((hdpH_cont.add hdH_cont).comp (continuous_const.prod_mk continuous_id)).intervalIntegrable R₁ R₂)
  have hT3 : ∫ q in rect, f3 q =
      C_H * (coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁)) := by
    rw [integral_rect_eq_iterated hpi hR hmv_cont]
    have hinner : ∀ t : ℝ,
        ∫ s in R₁..R₂, (1 / (2 * Real.pi)) * C_H * morseVelocityNorm (a.line.line i) s =
        (1 / (2 * Real.pi)) * C_H * (coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁)) := by
      intro t
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hasDerivAt_coordSum_line a.line i s)
          ((continuous_morseVelocityNorm a.line i).intervalIntegrable R₁ R₂)]
    have hT3' : ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in R₁..R₂, f3 (t, s) =
        ∫ _t in (0 : ℝ)..(2 * Real.pi),
          (1 / (2 * Real.pi)) * C_H * (coordSum (a.line.line i R₂) - coordSum (a.line.line i R₁)) :=
      intervalIntegral.integral_congr fun t _ => hinner t
    rw [hT3', intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [Real.pi_ne_zero]
  rw [hT1, hT2, hT3]

omit [FiniteDimensional ℝ E] in
/-- Passing from rectangle bounds along sequences `R₁ m → -∞`, `R₂ m → +∞` to the full cylinder
energy `mainPieceFloerEnergyOn σ a.toData i Set.univ`. -/
theorem mainPieceFloerEnergyOn_univ_le_of_seq
    (a : FloerTrajectory σ γm γp k) (i : Fin k) (R₁ R₂ : ℕ → ℝ)
    (hR₁ : Tendsto R₁ atTop atBot) (hR₂ : Tendsto R₂ atTop atTop)
    {B : ℝ≥0∞}
    (hB : ∀ᶠ m in atTop,
      ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (R₁ m) (R₂ m),
        ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2) ≤ B) :
    mainPieceFloerEnergyOn σ a.toData i Set.univ ≤ B := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (AN.floerEnergyDensity σ (a.line.line i) (mainCylR a i) q.1 q.2)
  have hdom : {q : ℝ × ℝ | q.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      (a.toData.tree.main i, ((a.toData.tree.mainEquiv i).symm ((q.1 : AN.AngleCircle), q.2)).1) ∈
        (Set.univ : Set a.toData.tree.Preimage)} =
      ⋃ N : ℕ, Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ) := by
    ext ⟨t, s⟩
    simp only [Set.mem_setOf_eq, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc]
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_ge |s|
      exact ⟨N, ht, neg_le_of_abs_le hN, le_of_abs_le hN⟩
    · rintro ⟨_, ht, _⟩; exact ht
  change ∫⁻ q in _, f q ≤ B
  rw [hdom]
  have hmono : Monotone (fun N : ℕ =>
      Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)) := by
    intro a b hab
    refine Set.prod_mono Subset.rfl (Set.Icc_subset_Icc ?_ ?_)
    · exact neg_le_neg (Nat.cast_le.mpr hab)
    · exact Nat.cast_le.mpr hab
  have hstep : ∀ N : ℕ, ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ), f q ≤ B := by
    intro N
    have h1 := (tendsto_atBot.mp hR₁) (-(N : ℝ))
    have h2 := (tendsto_atTop.mp hR₂) (N : ℝ)
    obtain ⟨m, ⟨hm1, hm2⟩, hmB⟩ := ((h1.and h2).and hB).exists
    refine le_trans (MeasureTheory.lintegral_mono_set ?_) hmB
    exact Set.prod_mono Subset.rfl (Set.Icc_subset_Icc hm1 hm2)
  let s : ℕ → Set (ℝ × ℝ) := fun N =>
    Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)
  have hs_meas : ∀ N, MeasurableSet (s N) := fun _ => measurableSet_Ico.prod measurableSet_Icc
  rw [← iUnion_disjointed (f := s),
    MeasureTheory.lintegral_iUnion (MeasurableSet.disjointed hs_meas) (disjoint_disjointed s),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M => ?_
  rw [← MeasureTheory.lintegral_biUnion_finset
    ((disjoint_disjointed s).set_pairwise _)
    (fun N _ => MeasurableSet.disjointed hs_meas N)]
  refine le_trans (MeasureTheory.lintegral_mono_set ?_) (hstep M)
  exact Set.iUnion₂_subset fun N hN =>
    (disjointed_subset s N).trans (hmono (Nat.le_of_lt (Finset.mem_range.mp hN)))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIntegral
end
