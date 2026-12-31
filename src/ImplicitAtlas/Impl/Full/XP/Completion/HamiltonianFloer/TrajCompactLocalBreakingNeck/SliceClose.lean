import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Orbits

/-!
# Slice closeness, orbit lock-in by connectedness, and half-line uniform asymptotics

Proves:
1. Measure-preserving identification between the cylinder `Ico 0 (2π) ×ˢ S` lintegral of
   `AN.floerEnergyDensity` and `rescaledFloerEnergy` on the complex strip.
2. Vertical `2π`-periodicity energy bound: any ball of radius `ρ ≤ 1` is covered by at most
   two `2π`-translates of a fundamental vertical strip.
3. `small_energy_slice_close`: small energy on a length-4 autonomous strip forces the middle
   slice `s = 0` to be `ε`-close to an `UncappedOrbit σ v`.
4. `connected_single_orbit`: connectedness locks a family of `sep / 3`-close slices onto a
   single `UncappedOrbit σ v`.
5. `halfLine_asymptotic_pos` and `halfLine_asymptotic_neg`: Parts 2 and 3 of `BreakingNeckProp`.
-/

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.SliceClose

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.Orbits

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}

/-! ### Fundamental strip energy and vertical `2π`-periodicity -/

/-- Fundamental-domain strip `{w : ℂ | w.re ∈ S ∧ w.im ∈ Ico 0 (2π)}`. -/
def fundStrip (S : Set ℝ) : Set ℂ :=
  {w : ℂ | w.re ∈ S ∧ w.im ∈ Set.Ico (0 : ℝ) (2 * Real.pi)}

theorem measurableSet_fundStrip {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (fundStrip S) :=
  (Complex.continuous_re.measurable hS).inter (Complex.continuous_im.measurable measurableSet_Ico)

private lemma sigmaFinite_volume_real : SigmaFinite (volume : Measure ℝ) :=
  ⟨⟨⟨fun n => Set.Icc (-(n : ℝ)) n,
    fun _ => Set.mem_univ _,
    fun n => (isCompact_Icc).measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨Nat.ceil |x|, by
      have h1 : |x| ≤ Nat.ceil |x| := Nat.le_ceil _
      exact ⟨by linarith [neg_le_abs x], le_trans (le_abs_self x) h1⟩⟩⟩⟩⟩

private lemma sigmaFinite_volume_complex : SigmaFinite (volume : Measure ℂ) :=
  ⟨⟨⟨fun n => Metric.closedBall (0 : ℂ) n,
    fun _ => Set.mem_univ _,
    fun n => (isCompact_closedBall (0 : ℂ) n).measure_lt_top,
    Set.iUnion_eq_univ_iff.mpr fun z => ⟨Nat.ceil ‖z‖, by
      simp [Metric.mem_closedBall, dist_zero_right, Nat.le_ceil]⟩⟩⟩⟩

private lemma volume_preserving_equivRealProdCLM :
    MeasurePreserving Complex.equivRealProdCLM volume volume := by
  haveI : SigmaFinite (volume : Measure ℂ) := sigmaFinite_volume_complex
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 := Complex.orthonormalBasisOneI.repr.measurePreserving
  have h2 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 := h3.comp (h2.comp h1)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rwa [heq] at h4

/-- Measurable equivalence `(t, s) ↦ (s : ℂ) + t * I` preserves Lebesgue measure. -/
theorem measurePreserving_tsToComplex :
    MeasurePreserving (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I)
      (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) := by
  haveI : SigmaFinite (volume : Measure ℝ) := sigmaFinite_volume_real
  have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
    Measure.measurePreserving_swap
  let eC : ℂ ≃ᵐ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  have h2' : MeasurePreserving eC volume volume := volume_preserving_equivRealProdCLM
  have h2 : MeasurePreserving eC.symm volume volume := h2'.symm eC
  have hcomp := h2.comp h1
  convert hcomp using 1
  funext ⟨t, s⟩
  apply Complex.equivRealProdCLM.injective
  have hl : Complex.equivRealProdCLM ((s : ℂ) + (t : ℂ) * Complex.I) = (s, t) := by
    apply Prod.ext <;> simp [Complex.equivRealProdCLM_apply]
  have hr : Complex.equivRealProdCLM (eC.symm (Prod.swap (t, s))) = (s, t) :=
    eC.apply_symm_apply (s, t)
  exact hl.trans hr.symm

/-- Exact equality between the cylinder lintegral of `AN.floerEnergyDensity` and
`rescaledFloerEnergy` on `fundStrip S`. -/
theorem cylinderEnergy_eq_fundStrip
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {W : Set (AN.FloerSimplex n)}
    (hW : ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
      σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v))
    {ℓ : ℝ → AN.FloerSimplex n} {u : AN.Cylinder → X} {S : Set ℝ} {U : Set ℂ}
    (hS : MeasurableSet S) (hU : IsOpen U)
    (hsub : fundStrip S ⊆ U)
    (hℓW : ∀ s ∈ S, ℓ s ∈ W)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re)) U) :
    (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ S,
      ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
        (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) =
    rescaledFloerEnergy σ (vertexPath v) 0 1
      (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re)) (fundStrip S) := by
  let eC : ℂ ≃ᵐ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  let e : ℝ × ℝ ≃ᵐ ℂ := (MeasurableEquiv.prodComm).trans eC.symm
  have he_apply : ∀ q : ℝ × ℝ, e q = (q.2 : ℂ) + (q.1 : ℂ) * Complex.I := by
    intro ⟨t, s⟩
    apply Complex.equivRealProdCLM.injective
    have hl : Complex.equivRealProdCLM (e (t, s)) = (s, t) :=
      eC.apply_symm_apply (s, t)
    have hr : Complex.equivRealProdCLM ((s : ℂ) + (t : ℂ) * Complex.I) = (s, t) := by
      apply Prod.ext <;> simp [Complex.equivRealProdCLM_apply]
    exact hl.trans hr.symm
  have he_mp : MeasurePreserving e volume volume := by
    convert measurePreserving_tsToComplex using 1
    funext q; exact he_apply q
  have hpre : e ⁻¹' fundStrip S = Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ S := by
    ext ⟨t, s⟩
    simp [fundStrip, he_apply, and_comm]
  unfold rescaledFloerEnergy
  rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ (fundStrip S), hpre]
  refine setLIntegral_congr_fun (measurableSet_Ico.prod hS) (ae_of_all _ fun ⟨t, s⟩ hq => ?_)
  have hwU : (s : ℂ) + (t : ℂ) * Complex.I ∈ U :=
    hsub ⟨by simpa using hq.2, by simpa using hq.1⟩
  rw [he_apply, floerEnergyDensity_eq_rescaledFloerDensity σ ℓ u hU hsm hwU,
    rescaledFloerDensity_eq_vertexPath hW (by simpa using hℓW s hq.2)]

/-- Vertical `2π k`-translation preserves `rescaledFloerDensity` for `2π`-periodic maps. -/
theorem rescaledFloerDensity_add_im_period
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hU_per : ∀ w, w ∈ U ↔ w + (2 * Real.pi : ℝ) * Complex.I ∈ U)
    (hper : ∀ w : ℂ, uC (w + (2 * Real.pi : ℝ) * Complex.I) = uC w)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC U)
    (k : ℤ) {w : ℂ} (hw : w ∈ U) :
    rescaledFloerDensity σ (vertexPath v) 0 1 uC
      (w + ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) =
    rescaledFloerDensity σ (vertexPath v) 0 1 uC w := by
  letI := M.symp.manifold
  set c : ℂ := ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I
  have hper_k : ∀ z : ℂ, uC (z + c) = uC z := by
    have haux : ∀ (m : ℤ) (z : ℂ), uC (z + ((m : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = uC z := by
      intro m
      induction m using Int.induction_on with
      | hz => intro z; simp
      | hp j ih =>
        intro z
        have heq : z + ((((j : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I =
            (z + ((((j : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I := by
          push_cast; ring
        rw [heq, hper, ih]
      | hn j ih =>
        intro z
        have heq : (z + (((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) +
            (2 * Real.pi : ℝ) * Complex.I =
            z + (((-(j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
          push_cast; ring
        rw [← hper, heq, ih]
    exact haux k
  have hwcU : w + c ∈ U := by
    have haux : ∀ (m : ℤ) (z : ℂ), z ∈ U ↔ z + ((m : ℝ) * (2 * Real.pi) : ℝ) * Complex.I ∈ U := by
      intro m
      induction m using Int.induction_on with
      | hz => intro z; simp
      | hp j ih =>
        intro z
        have heq : z + ((((j : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I =
            (z + ((((j : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I := by
          push_cast; ring
        rw [heq, ← hU_per, ← ih]
      | hn j ih =>
        intro z
        have heq : (z + (((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) +
            (2 * Real.pi : ℝ) * Complex.I =
            z + (((-(j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
          push_cast; ring
        rw [hU_per (z + _), heq, ← ih]
    exact (haux k w).mp hw
  have hsh_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => z + c) w :=
    ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ (fun z : ℂ => z + c)).contMDiff).mdifferentiableAt (by simp)
  have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + c) :=
    (hsm.contMDiffAt (hU.mem_nhds hwcU)).mdifferentiableAt (by simp)
  have hderiv : ∀ ξ : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + c) ξ : E) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w ξ : E) := by
    intro ξ
    have hcomp := mfderiv_comp w (g := uC) (f := fun z => z + c) hu_md hsh_md
    have hfun : uC ∘ (fun z => z + c) = uC := funext hper_k
    have hsh1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => z + c) w ξ = ξ := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ (fun z : ℂ => id z + c) w) ξ = ξ
      rw [((hasFDerivAt_id w).add_const c).fderiv]
      rfl
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ fun z => z + c) w ξ : E) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + c) ξ : E) := by
      have h1' := DFunLike.congr_fun hcomp ξ
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ fun z => z + c) w ξ : E) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + c) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => z + c) w ξ) : E) at h1'
      rw [hsh1] at h1'
      exact h1'
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (uC ∘ fun z => z + c) w ξ : E) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w ξ : E) := by rw [hfun]
    exact h1.symm.trans h2
  have htime : (((0 + 1 * (w + c).im) / (2 * Real.pi) : ℝ) : AN.FloerTime) =
      (((0 + 1 * w.im) / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
    have him : (w + c).im = w.im + (k : ℝ) * (2 * Real.pi) := by simp [c]
    rw [zero_add, one_mul, zero_add, one_mul, him, add_div,
      mul_div_cancel_right₀ (k : ℝ) (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-k, by simp [zsmul_eq_mul]⟩
  unfold rescaledFloerDensity
  dsimp only [vertexPath]
  have hd1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + c) (1 : ℂ) : E) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w (1 : ℂ) : E) := hderiv (1 : ℂ)
  have hdI : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC (w + c) Complex.I : E) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) uC w Complex.I : E) := hderiv Complex.I
  rw [htime, hd1, hdI]
  have hpt : uC (w + c) = uC w := hper_k w
  generalize hx : uC (w + c) = x at hpt ⊢
  subst hpt
  rfl

/-- Vertical `2π k`-translation preserves `rescaledFloerEnergy` on measurable subsets of `U`. -/
theorem rescaledFloerEnergy_add_im_period
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (hU_per : ∀ w, w ∈ U ↔ w + (2 * Real.pi : ℝ) * Complex.I ∈ U)
    (hper : ∀ w : ℂ, uC (w + (2 * Real.pi : ℝ) * Complex.I) = uC w)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC U)
    (k : ℤ) {A : Set ℂ} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    rescaledFloerEnergy σ (vertexPath v) 0 1 uC
      ((fun w : ℂ => w + ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) '' A) =
    rescaledFloerEnergy σ (vertexPath v) 0 1 uC A := by
  set c : ℂ := ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I
  let sh : ℂ ≃ᵐ ℂ := MeasurableEquiv.addRight c
  have hmp : MeasurePreserving sh volume volume := measurePreserving_add_right volume c
  have hpre : sh ⁻¹' (sh '' A) = A := Set.preimage_image_eq A sh.injective
  unfold rescaledFloerEnergy
  have hsh_eq : (fun w : ℂ => w + c) = ⇑sh := rfl
  rw [hsh_eq, ← hmp.setLIntegral_comp_preimage_emb sh.measurableEmbedding _ (sh '' A), hpre]
  refine setLIntegral_congr_fun hA (ae_of_all _ fun w hw => ?_)
  change ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC (w + c)) = _
  rw [rescaledFloerDensity_add_im_period hU hU_per hper hsm k (hAU hw)]

/-- Horizontal `s₀`-shift preserves `rescaledFloerEnergy` on measurable sets. -/
theorem rescaledFloerEnergy_shift_re
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X} {U : Set ℂ} (hU : IsOpen U) (s₀ : ℝ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC U)
    {A : Set ℂ} (hA : MeasurableSet A) (hAU : ∀ w ∈ A, w + (s₀ : ℂ) ∈ U) :
    rescaledFloerEnergy σ (vertexPath v) 0 1 (fun w => uC (w + (s₀ : ℂ))) A =
    rescaledFloerEnergy σ (vertexPath v) 0 1 uC ((fun w : ℂ => w + (s₀ : ℂ)) '' A) := by
  let sh : ℂ ≃ᵐ ℂ := MeasurableEquiv.addRight (s₀ : ℂ)
  have hmp : MeasurePreserving sh volume volume := measurePreserving_add_right volume (s₀ : ℂ)
  have hpre : sh ⁻¹' (sh '' A) = A := Set.preimage_image_eq A sh.injective
  unfold rescaledFloerEnergy
  have hsh_eq : (fun w : ℂ => w + (s₀ : ℂ)) = ⇑sh := rfl
  rw [hsh_eq, ← hmp.setLIntegral_comp_preimage_emb sh.measurableEmbedding _ (sh '' A), hpre]
  refine setLIntegral_congr_fun hA (ae_of_all _ fun w hw => ?_)
  change _ = ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC (w + (s₀ : ℂ)))
  rw [rescaledFloerDensity_shift hU s₀ hsm (hAU w hw)]

/-- Any ball of radius `ρ ≤ 1` in a `2π`-periodic strip has energy at most `2` times the
fundamental strip energy over `Ioo (z.re - ρ) (z.re + ρ)`. -/
theorem rescaledFloerEnergy_ball_le_two_fundStrip
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {a b : ℝ} {uC : ℂ → X}
    (hper : ∀ w : ℂ, uC (w + (2 * Real.pi : ℝ) * Complex.I) = uC w)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC {w : ℂ | a < w.re ∧ w.re < b})
    {z : ℂ} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (ha : a ≤ z.re - ρ) (hb : z.re + ρ ≤ b) :
    rescaledFloerEnergy σ (vertexPath v) 0 1 uC (Metric.ball z ρ) ≤
      2 * rescaledFloerEnergy σ (vertexPath v) 0 1 uC (fundStrip (Set.Ioo a b)) := by
  let U : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_per : ∀ w, w ∈ U ↔ w + (2 * Real.pi : ℝ) * Complex.I ∈ U := by
    intro w; simp [U]
  set k : ℤ := ⌊(z.im - 1) / (2 * Real.pi)⌋
  let S0 : Set ℂ := fundStrip (Set.Ioo a b)
  let sh : ℤ → ℂ → ℂ := fun m w => w + ((m : ℝ) * (2 * Real.pi) : ℝ) * Complex.I
  have hsub : Metric.ball z ρ ⊆ sh k '' S0 ∪ sh (k + 1) '' S0 := by
    intro w hw
    have hdist : Complex.abs (w - z) < ρ := by simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_eq_abs] using hw
    have hre : |w.re - z.re| < ρ := lt_of_le_of_lt (Complex.abs_re_le_abs (w - z)) hdist
    have him : |w.im - z.im| < ρ := lt_of_le_of_lt (Complex.abs_im_le_abs (w - z)) hdist
    have hwa : a < w.re := by linarith [(abs_lt.mp hre).1]
    have hwb : w.re < b := by linarith [(abs_lt.mp hre).2]
    have hpi : 0 < 2 * Real.pi := by positivity
    have hk_le : (k : ℝ) * (2 * Real.pi) ≤ z.im - 1 := by
      have := Int.floor_le ((z.im - 1) / (2 * Real.pi))
      exact (le_div_iff₀ hpi).mp this
    have hk_gt : z.im - 1 < ((k : ℝ) + 1) * (2 * Real.pi) := by
      have := Int.lt_floor_add_one ((z.im - 1) / (2 * Real.pi))
      exact (div_lt_iff₀ hpi).mp this
    have h2pi_gt : (2 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hw_lo : (k : ℝ) * (2 * Real.pi) ≤ w.im := by linarith [(abs_lt.mp him).1]
    have hw_hi : w.im < ((k : ℝ) + 2) * (2 * Real.pi) := by linarith [(abs_lt.mp him).2]
    by_cases hmid : w.im < ((k : ℝ) + 1) * (2 * Real.pi)
    · left
      refine ⟨w - ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I, ?_, by simp [sh]⟩
      refine ⟨⟨by simpa using hwa, by simpa using hwb⟩, ?_, ?_⟩
      · simp; linarith
      · simp; linarith
    · right
      push_neg at hmid
      refine ⟨w - (((k + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I, ?_, by simp [sh]⟩
      refine ⟨⟨by simpa using hwa, by simpa using hwb⟩, ?_, ?_⟩
      · simp; push_cast; linarith
      · simp; push_cast; linarith
  have hS0_meas : MeasurableSet S0 := measurableSet_fundStrip measurableSet_Ioo
  have hS0_sub : S0 ⊆ U := fun w hw => hw.1
  calc rescaledFloerEnergy σ (vertexPath v) 0 1 uC (Metric.ball z ρ)
      ≤ rescaledFloerEnergy σ (vertexPath v) 0 1 uC (sh k '' S0 ∪ sh (k + 1) '' S0) :=
        lintegral_mono_set hsub
    _ ≤ rescaledFloerEnergy σ (vertexPath v) 0 1 uC (sh k '' S0) +
        rescaledFloerEnergy σ (vertexPath v) 0 1 uC (sh (k + 1) '' S0) :=
        lintegral_union_le _ _ _
    _ = rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 +
        rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 := by
        rw [rescaledFloerEnergy_add_im_period hU hU_per hper hsm k hS0_meas hS0_sub,
            rescaledFloerEnergy_add_im_period hU hU_per hper hsm (k + 1) hS0_meas hS0_sub]
    _ = 2 * rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 := (two_mul _).symm

/-- Energy on `[-1, 1] × [0, 2π]` is at most `2` times the fundamental strip energy on `(-2, 2)`. -/
theorem rescaledFloerEnergy_box_le_two_fundStrip
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    {uC : ℂ → X}
    (hper : ∀ w : ℂ, uC (w + (2 * Real.pi : ℝ) * Complex.I) = uC w)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ uC {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2}) :
    rescaledFloerEnergy σ (vertexPath v) 0 1 uC
      {w : ℂ | (-1 : ℝ) ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi} ≤
    2 * rescaledFloerEnergy σ (vertexPath v) 0 1 uC (fundStrip (Set.Ioo (-2) 2)) := by
  let U : Set ℂ := {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_per : ∀ w, w ∈ U ↔ w + (2 * Real.pi : ℝ) * Complex.I ∈ U := fun w => by simp [U]
  let S0 : Set ℂ := fundStrip (Set.Ioo (-2) 2)
  let sh1 : ℂ → ℂ := fun w => w + (((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I
  have hsub : {w : ℂ | (-1 : ℝ) ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi} ⊆
      S0 ∪ sh1 '' S0 := by
    intro w ⟨h1, h2, h3, h4⟩
    by_cases hlt : w.im < 2 * Real.pi
    · left; exact ⟨⟨by linarith, by linarith⟩, h3, hlt⟩
    · right
      have heq : w.im = 2 * Real.pi := le_antisymm h4 (not_lt.mp hlt)
      refine ⟨w - (((1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I, ?_, by simp [sh1]⟩
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ?_, ?_⟩
      · simp [heq]
      · simp [heq]; positivity
  have hS0_meas : MeasurableSet S0 := measurableSet_fundStrip measurableSet_Ioo
  have hS0_sub : S0 ⊆ U := fun w hw => hw.1
  calc rescaledFloerEnergy σ (vertexPath v) 0 1 uC
        {w : ℂ | (-1 : ℝ) ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi}
      ≤ rescaledFloerEnergy σ (vertexPath v) 0 1 uC (S0 ∪ sh1 '' S0) := lintegral_mono_set hsub
    _ ≤ rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 +
        rescaledFloerEnergy σ (vertexPath v) 0 1 uC (sh1 '' S0) := lintegral_union_le _ _ _
    _ = rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 +
        rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 := by
        rw [rescaledFloerEnergy_add_im_period hU hU_per hper hsm 1 hS0_meas hS0_sub]
    _ = 2 * rescaledFloerEnergy σ (vertexPath v) 0 1 uC S0 := (two_mul _).symm

/-! ### Small-energy slice closeness -/

/-- Small energy on the length-4 autonomous strip `(-2, 2)` forces the `s = 0` slice to be
`ε`-close to some `UncappedOrbit σ v`. -/
theorem small_energy_slice_close
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (hMV : MeanValueProp σ) (hComp : CompactnessProp σ)
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : AN.Cylinder → X),
      IsRescaledFloerOn σ (vertexPath v) 0 1
        (fun w => u ((w.im : AN.AngleCircle), w.re)) {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} →
      rescaledFloerEnergy σ (vertexPath v) 0 1
        (fun w => u ((w.im : AN.AngleCircle), w.re)) (fundStrip (Set.Ioo (-2) 2)) ≤
        ENNReal.ofReal δ →
      ∃ γ : UncappedOrbit σ v, ∀ t : AN.AngleCircle,
        @dist X d.toDist (u (t, 0)) (γ.angleLoop t) < ε := by
  letI := M.hausdorff
  letI : MetricSpace X := d
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hdist_open : IsOpen {p : X × X | dist p.1 p.2 < ε} := by
    have hcont : Continuous (fun p : X × X => dist p.1 p.2) := by
      rw [← hd]; exact continuous_dist
    exact isOpen_lt hcont continuous_const
  by_contra hno
  push_neg at hno
  have hseq : ∀ m : ℕ, ∃ u : AN.Cylinder → X,
      IsRescaledFloerOn σ (vertexPath v) 0 1
        (fun w => u ((w.im : AN.AngleCircle), w.re)) {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} ∧
      rescaledFloerEnergy σ (vertexPath v) 0 1
        (fun w => u ((w.im : AN.AngleCircle), w.re)) (fundStrip (Set.Ioo (-2) 2)) ≤
        ENNReal.ofReal (1 / ((m : ℝ) + 1)) ∧
      ∀ γ : UncappedOrbit σ v, ∃ t : AN.AngleCircle, ε ≤ dist (u (t, 0)) (γ.angleLoop t) :=
    fun m => hno (1 / ((m : ℝ) + 1)) (by positivity)
  choose u hu_fl hu_en hu_far using hseq
  obtain ⟨δ_mv, C_mv, hδ_mv, hC_mv, hmv⟩ := hMV
  -- Find `m₀` so that `2 / (m₀ + 1) ≤ δ_mv`.
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 / δ_mv)
  let uC : ℕ → ℂ → X := fun m w => u (m + m₀) ((w.im : AN.AngleCircle), w.re)
  have huC_per : ∀ m w, uC m (w + (2 * Real.pi : ℝ) * Complex.I) = uC m w := by
    intro m w
    simp only [uC, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    congr 2
    exact AddCircle.coe_add_period (2 * Real.pi) w.im
  let U : Set ℂ := {w : ℂ | (-3 / 2 : ℝ) < w.re ∧ w.re < 3 / 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_sub : U ⊆ {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have huC_fl : ∀ m, IsRescaledFloerOn σ (vertexPath v) 0 1 (uC m) U := fun m =>
    ⟨(hu_fl (m + m₀)).1.mono hU_sub, fun w hw => (hu_fl (m + m₀)).2 w (hU_sub hw)⟩
  -- Uniform density bound on `U` via `MeanValueProp`.
  set B : ℝ := C_mv * (δ_mv / (1 / 2 : ℝ) ^ 2 + 1 ^ 2)
  have huC_dens : ∀ m, ∀ z ∈ U, rescaledFloerDensity σ (vertexPath v) 0 1 (uC m) z ≤ B := by
    intro m z hz
    have hball_sub : Metric.ball z (1 / 2) ⊆ {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} := by
      intro w hw
      have hdist : Complex.abs (w - z) < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_eq_abs] using hw
      have hre : |w.re - z.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_abs (w - z)) hdist
      exact ⟨by linarith [(abs_lt.mp hre).1, hz.1], by linarith [(abs_lt.mp hre).2, hz.2]⟩
    have hfl_ball : IsRescaledFloerOn σ (vertexPath v) 0 1 (uC m) (Metric.ball z (1 / 2)) :=
      ⟨(hu_fl (m + m₀)).1.mono hball_sub, fun w hw => (hu_fl (m + m₀)).2 w (hball_sub hw)⟩
    have hen_ball : rescaledFloerEnergy σ (vertexPath v) 0 1 (uC m) (Metric.ball z (1 / 2)) ≤
        ENNReal.ofReal δ_mv := by
      have h1 := rescaledFloerEnergy_ball_le_two_fundStrip (σ := σ) (v := v)
        (huC_per m) (hu_fl (m + m₀)).1
        (z := z) (ρ := 1 / 2) (by norm_num) (by norm_num) (by linarith [hz.1]) (by linarith [hz.2])
      have h2 : 2 * ENNReal.ofReal (1 / (((m + m₀ : ℕ) : ℝ) + 1)) ≤ ENNReal.ofReal δ_mv := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have hpos : (0 : ℝ) < ((m + m₀ : ℕ) : ℝ) + 1 := by positivity
        have hlt : 2 / δ_mv < ((m + m₀ : ℕ) : ℝ) + 1 := by
          push_cast; linarith
        rw [mul_one_div, div_le_iff₀ hpos]
        have hmul := (div_lt_iff₀ hδ_mv).mp hlt
        linarith
      exact h1.trans ((mul_le_mul_left' (hu_en (m + m₀)) 2).trans h2)
    have hbound := hmv (vertexPath v) 0 1 (isRescaledMorsePath_vertexPath v) (uC m) z (1 / 2)
      (by norm_num) (by norm_num) hfl_ball hen_ball
    have htoReal : (rescaledFloerEnergy σ (vertexPath v) 0 1 (uC m) (Metric.ball z (1 / 2))).toReal ≤ δ_mv := by
      calc (rescaledFloerEnergy σ (vertexPath v) 0 1 (uC m) (Metric.ball z (1 / 2))).toReal
          ≤ (ENNReal.ofReal δ_mv).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_ball
        _ = δ_mv := ENNReal.toReal_ofReal hδ_mv.le
    calc rescaledFloerDensity σ (vertexPath v) 0 1 (uC m) z
        ≤ C_mv * ((rescaledFloerEnergy σ (vertexPath v) 0 1 (uC m) (Metric.ball z (1 / 2))).toReal /
            (1 / 2 : ℝ) ^ 2 + 1 ^ 2) := hbound
      _ ≤ B := by
          apply mul_le_mul_of_nonneg_left _ hC_mv.le
          have : (rescaledFloerEnergy σ (vertexPath v) 0 1 (uC m) (Metric.ball z (1 / 2))).toReal /
              (1 / 2 : ℝ) ^ 2 ≤ δ_mv / (1 / 2 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right htoReal (by positivity)
          linarith
  -- Apply `CompactnessProp` on `U`.
  obtain ⟨φ, v₀, hφ_mono, hv₀_fl, hv₀_unif, hv₀_en⟩ := hComp U hU
    (fun _ => vertexPath v) (vertexPath v) (fun _ => 0) 0 (fun _ => 1) 1 uC B
    (fun _ => isRescaledMorsePath_vertexPath v) (isRescaledMorsePath_vertexPath v)
    tendsto_const_nhds tendsto_const_nhds
    (fun _ _ _ hε' => Eventually.of_forall fun _ _ _ _ => by simpa using hε')
    huC_fl huC_dens
  -- `v₀` is `2π`-periodic in `im` on `U`.
  have hv₀_per : ∀ w ∈ U, v₀ (w + (2 * Real.pi : ℝ) * Complex.I) = v₀ w := by
    intro w hw
    have hw' : w + (2 * Real.pi : ℝ) * Complex.I ∈ U := by simp [U, hw.1, hw.2]
    have ht1 : Tendsto (fun m => uC (φ m) w) atTop (𝓝 (v₀ w)) := by
      rw [← hd, Metric.tendsto_nhds]
      intro r hr
      have hopen : IsOpen {p : X × X | dist p.1 p.2 < r} := by
        have hcont : Continuous (fun p : X × X => dist p.1 p.2) := by
          rw [← hd]; exact continuous_dist
        exact isOpen_lt hcont continuous_const
      have hdiag : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < r} := by
        rintro ⟨x, y⟩ hxy
        have h : x = y := Set.mem_diagonal_iff.mp hxy
        show dist x y < r; rw [h, dist_self]; exact hr
      have hev := hv₀_unif {w} isCompact_singleton (Set.singleton_subset_iff.mpr hw)
        _ hopen hdiag
      exact hev.mono fun m hm => hm w rfl
    have ht2 : Tendsto (fun m => uC (φ m) (w + (2 * Real.pi : ℝ) * Complex.I)) atTop
        (𝓝 (v₀ (w + (2 * Real.pi : ℝ) * Complex.I))) := by
      rw [← hd, Metric.tendsto_nhds]
      intro r hr
      have hopen : IsOpen {p : X × X | dist p.1 p.2 < r} := by
        have hcont : Continuous (fun p : X × X => dist p.1 p.2) := by
          rw [← hd]; exact continuous_dist
        exact isOpen_lt hcont continuous_const
      have hdiag : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < r} := by
        rintro ⟨x, y⟩ hxy
        have h : x = y := Set.mem_diagonal_iff.mp hxy
        show dist x y < r; rw [h, dist_self]; exact hr
      have hev := hv₀_unif {w + (2 * Real.pi : ℝ) * Complex.I} isCompact_singleton
        (Set.singleton_subset_iff.mpr hw') _ hopen hdiag
      exact hev.mono fun m hm => hm _ rfl
    have ht2' : Tendsto (fun m => uC (φ m) w) atTop (𝓝 (v₀ (w + (2 * Real.pi : ℝ) * Complex.I))) := by
      simpa only [huC_per] using ht2
    exact tendsto_nhds_unique ht2' ht1
  -- Extend `v₀` periodically to a `2π`-periodic map `v₁` agreeing with `v₀` on `U`.
  let v₁ : ℂ → X := fun w => v₀ ((w.re : ℂ) +
    ((AddCircle.equivIco (2 * Real.pi) 0 (w.im : AN.AngleCircle)).val : ℂ) * Complex.I)
  have hv₁_eq : ∀ w ∈ U, v₁ w = v₀ w := by
    intro w hw
    dsimp only [v₁]
    set r := (AddCircle.equivIco (2 * Real.pi) 0 (w.im : AN.AngleCircle)).val
    have hcoe : (r : AN.AngleCircle) = (w.im : AN.AngleCircle) :=
      (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (w.im : AN.AngleCircle)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hcoe
    obtain ⟨k0, hk0⟩ := hcoe
    set k : ℤ := -k0
    have hr : r = w.im + (k : ℝ) * (2 * Real.pi) := by
      simp [zsmul_eq_mul] at hk0
      simp only [k, Int.cast_neg]
      linarith
    have heq : (w.re : ℂ) + (r : ℂ) * Complex.I = w + ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [hr]
    rw [heq]
    have haux : ∀ (m : ℤ) (z : ℂ), z ∈ U → v₀ (z + ((m : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = v₀ z := by
      intro m
      induction m using Int.induction_on with
      | hz => intro z _; simp
      | hp j ih =>
        intro z hz
        have heq' : z + ((((j : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I =
            (z + ((((j : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I)) + (2 * Real.pi : ℝ) * Complex.I := by
          push_cast; ring
        rw [heq', hv₀_per _ (by simp [U, hz.1, hz.2]), ih z hz]
      | hn j ih =>
        intro z hz
        have heq' : (z + (((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) +
            (2 * Real.pi : ℝ) * Complex.I =
            z + (((-(j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
          push_cast; ring
        have hmem : z + (((-(j : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) * Complex.I ∈ U := by
          simp [U, hz.1, hz.2]
        rw [← hv₀_per _ hmem, heq', ih z hz]
    exact haux k w hw
  have hv₁_per : ∀ w : ℂ, v₁ (w + (2 * Real.pi : ℝ) * Complex.I) = v₁ w := by
    intro w
    dsimp only [v₁]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [show ((w.im + 2 * Real.pi : ℝ) : AN.AngleCircle) = (w.im : AN.AngleCircle) from
      AddCircle.coe_add_period (2 * Real.pi) w.im]
  -- `K₀ = [-1, 1] × [0, 2π]` is compact inside `U`, and `E(v₀, K₀) = 0`.
  let K₀ : Set ℂ := {w : ℂ | (-1 : ℝ) ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi}
  have hK₀_comp : IsCompact K₀ := by
    have heq : K₀ = Complex.equivRealProd.symm '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      ext w
      constructor
      · intro ⟨h1, h2, h3, h4⟩
        exact ⟨(w.re, w.im), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
        exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hK₀_sub : K₀ ⊆ U := fun w ⟨h1, h2, _, _⟩ => ⟨by linarith, by linarith⟩
  have hv₀_en_K₀ : rescaledFloerEnergy σ (vertexPath v) 0 1 v₀ K₀ = 0 := by
    have htend := hv₀_en K₀ hK₀_comp hK₀_sub
    have hto0 : Tendsto (fun m => rescaledFloerEnergy σ (vertexPath v) 0 1 (uC (φ m)) K₀)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (h := fun m : ℕ => 2 * ENNReal.ofReal (1 / (((φ m + m₀ : ℕ) : ℝ) + 1)))
        tendsto_const_nhds ?_ (fun _ => zero_le _) ?_
      · have h1 : Tendsto (fun m : ℕ => 2 * ENNReal.ofReal (1 / (((φ m + m₀ : ℕ) : ℝ) + 1)))
            atTop (𝓝 (2 * ENNReal.ofReal 0)) := by
          refine ENNReal.Tendsto.const_mul ?_ (Or.inr (by norm_num))
          refine ENNReal.tendsto_ofReal ?_
          have hnat : Tendsto (fun m : ℕ => (((φ m + m₀ : ℕ) : ℝ) + 1)) atTop atTop := by
            refine Filter.tendsto_atTop_add_const_right _ 1 ?_
            exact tendsto_natCast_atTop_atTop.comp
              ((Filter.tendsto_add_atTop_nat m₀).comp hφ_mono.tendsto_atTop)
          exact tendsto_const_nhds.div_atTop hnat
        rw [ENNReal.ofReal_zero, mul_zero] at h1
        exact h1
      · intro m
        exact (rescaledFloerEnergy_box_le_two_fundStrip (huC_per (φ m)) (hu_fl (φ m + m₀)).1).trans
          (mul_le_mul_left' (hu_en (φ m + m₀)) 2)
    exact tendsto_nhds_unique htend hto0
  -- Transfer zero energy to `v₁` on `{w | -1 < w.re ∧ w.re < 1}`.
  let U₁ : Set ℂ := {w : ℂ | (-1 : ℝ) < w.re ∧ w.re < 1}
  have hU₁ : IsOpen U₁ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU₁_sub : U₁ ⊆ U := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hv₁_fl : IsRescaledFloerOn σ (vertexPath v) 0 1 v₁ U₁ := by
    have heq_on : Set.EqOn v₁ v₀ U := fun w hw => hv₁_eq w hw
    have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ v₁ U := hv₀_fl.1.congr heq_on
    refine ⟨hsm.mono hU₁_sub, fun w hw => ?_⟩
    have hev : v₁ =ᶠ[𝓝 w] v₀ := Filter.eventually_of_mem (hU.mem_nhds (hU₁_sub hw)) heq_on
    have hmd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₁ w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₀ w := hev.mfderiv_eq
    have hmd1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₁ w (1 : ℂ) : E) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₀ w (1 : ℂ) : E) := congrArg (fun L => L (1 : ℂ)) hmd
    have hmdI : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₁ w Complex.I : E) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₀ w Complex.I : E) := congrArg (fun L => L Complex.I) hmd
    have hpt : v₁ w = v₀ w := hv₁_eq w (hU₁_sub hw)
    have hEq := hv₀_fl.2 w (hU₁_sub hw)
    rw [hmd1, hmdI]
    generalize hx : v₁ w = x at hpt ⊢
    subst hpt
    exact hEq
  have hv₁_en_K₀ : rescaledFloerEnergy σ (vertexPath v) 0 1 v₁ K₀ = 0 := by
    have heq : rescaledFloerEnergy σ (vertexPath v) 0 1 v₁ K₀ =
        rescaledFloerEnergy σ (vertexPath v) 0 1 v₀ K₀ := by
      unfold rescaledFloerEnergy
      refine setLIntegral_congr_fun hK₀_comp.measurableSet (ae_of_all _ fun w hw => ?_)
      have hev : v₁ =ᶠ[𝓝 w] v₀ := Filter.eventually_of_mem (hU.mem_nhds (hK₀_sub hw))
        (fun z hz => hv₁_eq z hz)
      have hmd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₁ w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₀ w := hev.mfderiv_eq
      have hmd1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₁ w (1 : ℂ) : E) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₀ w (1 : ℂ) : E) := congrArg (fun L => L (1 : ℂ)) hmd
      have hmdI : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₁ w Complex.I : E) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v₀ w Complex.I : E) := congrArg (fun L => L Complex.I) hmd
      have hpt : v₁ w = v₀ w := hv₁_eq w (hK₀_sub hw)
      unfold rescaledFloerDensity
      dsimp only [vertexPath]
      rw [hmd1, hmdI]
      generalize hx : v₁ w = x at hpt ⊢
      subst hpt
      rfl
    rw [heq, hv₀_en_K₀]
  have hv₁_en_U₁ : rescaledFloerEnergy σ (vertexPath v) 0 1 v₁ U₁ = 0 := by
    let sh : ℤ → ℂ → ℂ := fun k w => w + ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I
    have hcov : U₁ ⊆ ⋃ k : ℤ, sh k '' K₀ := by
      intro w hw
      set k : ℤ := ⌊w.im / (2 * Real.pi)⌋
      refine Set.mem_iUnion.mpr ⟨k, w - ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I, ?_, by simp [sh]⟩
      have hpi : 0 < 2 * Real.pi := by positivity
      have hk_le : (k : ℝ) * (2 * Real.pi) ≤ w.im := (le_div_iff₀ hpi).mp (Int.floor_le _)
      have hk_lt : w.im < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one _)
      exact ⟨by simp; linarith [hw.1], by simp; linarith [hw.2], by simp; linarith, by simp; linarith⟩
    have hU_per : ∀ w, w ∈ U ↔ w + (2 * Real.pi : ℝ) * Complex.I ∈ U := fun w => by simp [U]
    have hv₁_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ v₁ U := hv₀_fl.1.congr (fun w hw => hv₁_eq w hw)
    have hle : rescaledFloerEnergy σ (vertexPath v) 0 1 v₁ U₁ ≤
        ∑' k : ℤ, rescaledFloerEnergy σ (vertexPath v) 0 1 v₁ (sh k '' K₀) :=
      (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    have hzero : ∀ k : ℤ, rescaledFloerEnergy σ (vertexPath v) 0 1 v₁ (sh k '' K₀) = 0 := by
      intro k
      rw [rescaledFloerEnergy_add_im_period hU hU_per hv₁_per hv₁_sm k hK₀_comp.measurableSet hK₀_sub,
        hv₁_en_K₀]
    simp_rw [hzero, tsum_zero] at hle
    exact le_antisymm hle (zero_le _)
  -- By `zero_energy_eq_orbit`, `v₁` on `U₁` is an `UncappedOrbit σ v`.
  obtain ⟨γ, hγ⟩ := zero_energy_eq_orbit (by norm_num : (-1 : ℝ) < 1) hv₁_per hv₁_fl hv₁_en_U₁
  -- Contradict `hu_far` using uniform convergence on `{w | w.re = 0 ∧ 0 ≤ w.im ∧ w.im ≤ 2π}`.
  let Kseg : Set ℂ := {w : ℂ | w.re = 0 ∧ 0 ≤ w.im ∧ w.im ≤ 2 * Real.pi}
  have hKseg_comp : IsCompact Kseg := by
    have heq : Kseg = (fun t : ℝ => (t : ℂ) * Complex.I) '' Set.Icc 0 (2 * Real.pi) := by
      ext w
      constructor
      · intro ⟨hre, h1, h2⟩
        exact ⟨w.im, ⟨h1, h2⟩, by apply Complex.ext <;> simp [hre]⟩
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simp, by simpa using h1, by simpa using h2⟩
    rw [heq]
    exact isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hKseg_sub : Kseg ⊆ U := fun w ⟨hre, _, _⟩ => ⟨by linarith, by linarith⟩
  have hdiag : Set.diagonal X ⊆ {p : X × X | dist p.1 p.2 < ε} := by
    rintro ⟨x, y⟩ hxy
    have h : x = y := Set.mem_diagonal_iff.mp hxy
    show dist x y < ε; rw [h, dist_self]; exact hε
  have hev := hv₀_unif Kseg hKseg_comp hKseg_sub _ hdist_open hdiag
  obtain ⟨m, hm⟩ := hev.exists
  obtain ⟨t, ht⟩ := hu_far (φ m + m₀) γ
  set r := (AddCircle.equivIco (2 * Real.pi) 0 t).val
  have hr_ico : r ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := (AddCircle.equivIco (2 * Real.pi) 0 t).property
  have hr_t : (r : AN.AngleCircle) = t := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply t
  let w : ℂ := (r : ℂ) * Complex.I
  have hw_seg : w ∈ Kseg := ⟨by simp [w], by simpa [w] using hr_ico.1, by simp [w]; linarith [hr_ico.2]⟩
  have hclose : dist (uC (φ m) w) (v₀ w) < ε := hm w hw_seg
  have hv₀w : v₀ w = γ.angleLoop t := by
    rw [← hv₁_eq w (hKseg_sub hw_seg), hγ w (by simp [w]) (by simp [w])]
    simp [w, hr_t]
  have huCw : uC (φ m) w = u (φ m + m₀) (t, 0) := by
    simp [uC, w, hr_t]
  rw [huCw, hv₀w] at hclose
  linarith

/-! ### Connectedness orbit lock-in -/

/-- If every slice `s ∈ I` (for open connected nonempty `I`) is `(sep / 3)`-close to some
`UncappedOrbit σ v`, then all slices `s ∈ I` are `(sep / 3)`-close to a single `UncappedOrbit σ v`. -/
theorem connected_single_orbit
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {sep : ℝ} (hsep_pos : 0 < sep)
    (hsep : ∀ γ₁ γ₂ : UncappedOrbit σ v,
      (∀ t : AN.AngleCircle, @dist X d.toDist (γ₁.angleLoop t) (γ₂.angleLoop t) < sep) →
      γ₁.angleLoop = γ₂.angleLoop)
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    {u : AN.Cylinder → X}
    (hu_cont : ContinuousOn (fun w : ℂ => u ((w.im : AN.AngleCircle), w.re)) {w : ℂ | w.re ∈ I})
    (hclose : ∀ s ∈ I, ∃ γ : UncappedOrbit σ v, ∀ t : AN.AngleCircle,
      @dist X d.toDist (u (t, s)) (γ.angleLoop t) < sep / 3) :
    ∃ γ : UncappedOrbit σ v, ∀ s ∈ I, ∀ t : AN.AngleCircle,
      @dist X d.toDist (u (t, s)) (γ.angleLoop t) < sep / 3 := by
  letI : MetricSpace X := d
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  obtain ⟨s₀, hs₀⟩ := hI_ne
  obtain ⟨γ₀, hγ₀⟩ := hclose s₀ hs₀
  -- Show `A := {s ∈ I | ∀ t, dist (u (t, s)) (γ₀.angleLoop t) < sep / 3}` is open in `I`
  -- and its complement in `I` is also open in `I`.
  have hopen_of : ∀ γ : UncappedOrbit σ v,
      IsOpen {s : ℝ | s ∈ I ∧ ∀ t : AN.AngleCircle, dist (u (t, s)) (γ.angleLoop t) < sep / 3} := by
    intro γ
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hsI, hsγ⟩
    have hγ_cont : Continuous (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) := by
      have h1 : Continuous (fun t : ℝ => γ.loop (t : AN.FloerTime)) := γ.smooth.continuous
      have h2 : (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) =
          fun t : ℝ => γ.loop ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
        funext t
        dsimp only [UncappedOrbit.angleLoop]
        congr 1
        apply AN.unitCircleToAngle.injective
        rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk,
          mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      rw [h2]
      exact h1.comp (continuous_id.div_const _)
    -- Compactness of `[0, 2π]` gives an open neighborhood `V ∋ s` with `dist < sep / 3` for all `t ∈ [0, 2π]`.
    have htube : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ∃ U_t : Set ℝ, ∃ V_t : Set ℝ, IsOpen U_t ∧ IsOpen V_t ∧ t ∈ U_t ∧ s ∈ V_t ∧
          V_t ⊆ I ∧ ∀ t' ∈ U_t, ∀ s' ∈ V_t,
            dist (u ((t' : AN.AngleCircle), s')) (γ.angleLoop (t' : AN.AngleCircle)) < sep / 3 := by
      intro t ht
      have hlt : dist (u ((t : AN.AngleCircle), s)) (γ.angleLoop (t : AN.AngleCircle)) < sep / 3 :=
        hsγ (t : AN.AngleCircle)
      have hcont_at : ContinuousAt (fun p : ℝ × ℝ =>
          dist (u ((p.1 : AN.AngleCircle), p.2)) (γ.angleLoop (p.1 : AN.AngleCircle))) (t, s) := by
        have h1 : ContinuousAt (fun p : ℝ × ℝ => u ((p.1 : AN.AngleCircle), p.2)) (t, s) := by
          have hmem : (s : ℂ) + (t : ℂ) * Complex.I ∈ {w : ℂ | w.re ∈ I} := by simpa using hsI
          have hopen : IsOpen {w : ℂ | w.re ∈ I} := hI_open.preimage Complex.continuous_re
          have hca := hu_cont.continuousAt (hopen.mem_nhds hmem)
          have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I) (t, s) :=
            ((Complex.continuous_ofReal.comp continuous_snd).add
              ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousAt
          convert ContinuousAt.comp
            (g := fun w : ℂ => u ((w.im : AN.AngleCircle), w.re))
            (f := fun p : ℝ × ℝ => (p.2 : ℂ) + (p.1 : ℂ) * Complex.I) hca hmap using 1
          funext p
          simp
        have h2 : ContinuousAt (fun p : ℝ × ℝ => γ.angleLoop (p.1 : AN.AngleCircle)) (t, s) :=
          (hγ_cont.comp continuous_fst).continuousAt
        have hcont_d : Continuous (fun q : X × X => dist q.1 q.2) := by
          rw [← hd]; exact continuous_dist
        exact (hcont_d.continuousAt).comp (h1.prod h2)
      have hmem : {p : ℝ × ℝ | dist (u ((p.1 : AN.AngleCircle), p.2))
          (γ.angleLoop (p.1 : AN.AngleCircle)) < sep / 3} ∈ 𝓝 (t, s) :=
        hcont_at.preimage_mem_nhds (Iio_mem_nhds hlt)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := hmem
      obtain ⟨U_t, hUt_sub, hUt_open, htU⟩ := mem_nhds_iff.mp hU₀
      obtain ⟨V_t, hVt_sub, hVt_open, hsV⟩ := mem_nhds_iff.mp (Filter.inter_mem hV₀ (hI_open.mem_nhds hsI))
      exact ⟨U_t, V_t, hUt_open, hVt_open, htU, hsV, fun s' hs' => (hVt_sub hs').2,
        fun t' ht' s' hs' => hsub (show (t', s') ∈ U₀ ×ˢ V₀ from ⟨hUt_sub ht', (hVt_sub hs').1⟩)⟩
    choose U_t V_t hUt_open hVt_open htU hsV hVtI hbd using
      fun (t : Set.Icc (0 : ℝ) (2 * Real.pi)) => htube t.1 t.2
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : Set.Icc (0 : ℝ) (2 * Real.pi) => U_t t)
      hUt_open (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htU ⟨t, ht⟩⟩)
    let V : Set ℝ := I ∩ ⋂ t ∈ F, V_t t
    have hV_open : IsOpen V := hI_open.inter (isOpen_biInter_finset fun t _ => hVt_open t)
    have hsV' : s ∈ V := ⟨hsI, Set.mem_iInter₂.mpr fun t _ => hsV t⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds hsV') fun s' hs' => ⟨hs'.1, fun t => ?_⟩
    set r := (AddCircle.equivIco (2 * Real.pi) 0 t).val
    have hr_ico : r ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := (AddCircle.equivIco (2 * Real.pi) 0 t).property
    have hr_icc : r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hr_ico.1, by linarith [hr_ico.2]⟩
    have hr_t : (r : AN.AngleCircle) = t := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply t
    obtain ⟨q, hqF, hrq⟩ := Set.mem_iUnion₂.mp (hF hr_icc)
    rw [← hr_t]
    exact hbd q r hrq s' (Set.mem_iInter₂.mp hs'.2 q hqF)
  let A : Set ℝ := {s : ℝ | s ∈ I ∧ ∀ t : AN.AngleCircle, dist (u (t, s)) (γ₀.angleLoop t) < sep / 3}
  let B : Set ℝ := ⋃ (γ : UncappedOrbit σ v) (_ : γ.angleLoop ≠ γ₀.angleLoop),
    {s : ℝ | s ∈ I ∧ ∀ t : AN.AngleCircle, dist (u (t, s)) (γ.angleLoop t) < sep / 3}
  have hA_open : IsOpen A := hopen_of γ₀
  have hB_open : IsOpen B := isOpen_iUnion fun γ => isOpen_iUnion fun _ => hopen_of γ
  have hcov : I ⊆ A ∪ B := by
    intro s hs
    obtain ⟨γ, hγ⟩ := hclose s hs
    haveI : Decidable (γ.angleLoop = γ₀.angleLoop) := Classical.propDecidable _
    by_cases heq : γ.angleLoop = γ₀.angleLoop
    · left; refine ⟨hs, fun t => ?_⟩; rw [← heq]; exact hγ t
    · right; exact Set.mem_iUnion₂.mpr ⟨γ, heq, hs, hγ⟩
  have hdisj : (I ∩ (A ∩ B)).Nonempty → False := by
    rintro ⟨s, -, hsA, hsB⟩
    obtain ⟨γ, hne, -, hsγ⟩ := Set.mem_iUnion₂.mp hsB
    apply hne
    apply hsep γ γ₀
    intro t
    calc dist (γ.angleLoop t) (γ₀.angleLoop t)
        ≤ dist (γ.angleLoop t) (u (t, s)) + dist (u (t, s)) (γ₀.angleLoop t) := dist_triangle _ _ _
      _ = dist (u (t, s)) (γ.angleLoop t) + dist (u (t, s)) (γ₀.angleLoop t) := by rw [dist_comm]
      _ < sep / 3 + sep / 3 := add_lt_add (hsγ t) (hsA.2 t)
      _ < sep := by linarith
  have hB_empty : ¬ (I ∩ B).Nonempty := by
    intro hBne
    exact hdisj (hI_conn A B hA_open hB_open hcov ⟨s₀, hs₀, hs₀, hγ₀⟩ hBne)
  refine ⟨γ₀, fun s hs => ?_⟩
  rcases hcov hs with hsA | hsB
  · exact hsA.2
  · exact absurd ⟨s, hs, hsB⟩ hB_empty

/-! ### Uniform convergence criterion and half-line asymptotics (Parts 2 & 3) -/

/-- Metric uniform convergence to a continuous loop `γ.angleLoop` implies `AN.TendstoLoopUniformly`. -/
theorem tendstoLoopUniformly_of_dist
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (d : MetricSpace X) (hd : d.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace X›)
    {u : AN.Cylinder → X} {γ : UncappedOrbit σ v} {l : Filter ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in l, ∀ t : AN.AngleCircle,
      @dist X d.toDist (u (t, s)) (γ.angleLoop t) < ε) :
    AN.TendstoLoopUniformly u γ.angleLoop l := by
  letI : MetricSpace X := d
  intro W hW hγW
  have hγ_cont : Continuous (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) := by
    have h1 : Continuous (fun t : ℝ => γ.loop (t : AN.FloerTime)) := γ.smooth.continuous
    have h2 : (fun t : ℝ => γ.angleLoop (t : AN.AngleCircle)) =
        fun t : ℝ => γ.loop ((t / (2 * Real.pi) : ℝ) : AN.FloerTime) := by
      funext t
      dsimp only [UncappedOrbit.angleLoop]
      congr 1
      apply AN.unitCircleToAngle.injective
      rw [AddEquiv.apply_symm_apply, AN.unitCircleToAngle_mk,
        mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    rw [h2]
    exact h1.comp (continuous_id.div_const _)
  -- For each `t ∈ [0, 2π]`, pick `r_t > 0` and open `V_t ∋ t` in `AngleCircle` with `B(γ t, r_t) × V_t ⊆ W`.
  have hloc : ∀ t : AN.AngleCircle, ∃ r : ℝ, 0 < r ∧ ∃ V : Set AN.AngleCircle,
      IsOpen V ∧ t ∈ V ∧ ∀ x : X, ∀ t' ∈ V, dist x (γ.angleLoop t') < r → (x, t') ∈ W := by
    intro t
    have hmem : W ∈ 𝓝 (γ.angleLoop t, t) := hW.mem_nhds (hγW t)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := hmem
    have hU₀' : U₀ ∈ @nhds X d.toUniformSpace.toTopologicalSpace (γ.angleLoop t) := by
      rwa [hd]
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU₀'
    have hγ_ang : Continuous γ.angleLoop := continuous_coinduced_dom.mpr hγ_cont
    have hball_nhds : Metric.ball (γ.angleLoop t) (r / 2) ∈ @nhds X ‹TopologicalSpace X› (γ.angleLoop t) := by
      have h1 : Metric.ball (γ.angleLoop t) (r / 2) ∈
          @nhds X d.toUniformSpace.toTopologicalSpace (γ.angleLoop t) :=
        Metric.ball_mem_nhds _ (half_pos hr_pos)
      exact (congrArg (fun τ => @nhds X τ (γ.angleLoop t)) hd) ▸ h1
    have hV1 : γ.angleLoop ⁻¹' Metric.ball (γ.angleLoop t) (r / 2) ∈ 𝓝 t :=
      hγ_ang.continuousAt.preimage_mem_nhds hball_nhds
    obtain ⟨V, hV_sub, hV_open, htV⟩ := mem_nhds_iff.mp (Filter.inter_mem hV₀ hV1)
    refine ⟨r / 2, half_pos hr_pos, V, hV_open, htV, fun x t' ht' hdx => ?_⟩
    have hdt : dist (γ.angleLoop t') (γ.angleLoop t) < r / 2 := (hV_sub ht').2
    have hdx0 : dist x (γ.angleLoop t) < r := by
      calc dist x (γ.angleLoop t)
          ≤ dist x (γ.angleLoop t') + dist (γ.angleLoop t') (γ.angleLoop t) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add hdx hdt
        _ = r := add_halves r
    exact hsub ⟨hr_sub hdx0, (hV_sub ht').1⟩
  choose r hr_pos V hV_open htV hVW using hloc
  haveI : CompactSpace AN.AngleCircle := by
    haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    infer_instance
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun t _ => Set.mem_iUnion.mpr ⟨t, htV t⟩)
  have hFne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : (0 : AN.AngleCircle) ∈ ⋃ t ∈ F, V t := hF (Set.mem_univ _)
    simp [h] at this
  set ε : ℝ := (F.image r).min' (hFne.image r)
  have hε_pos : 0 < ε := by
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hFne.image r))
    show 0 < (F.image r).min' (hFne.image r)
    exact ht ▸ hr_pos t
  filter_upwards [h ε hε_pos] with s hs t
  obtain ⟨t₀, ht₀F, htV₀⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ t))
  have hε_le : ε ≤ r t₀ := Finset.min'_le _ _ (Finset.mem_image_of_mem r ht₀F)
  exact hVW t₀ (u (t, s)) t htV₀ ((hs t).trans_le hε_le)

/-- Tail lintegral of a finite-integral a.e.-measurable function tends to `0` at `atTop`. -/
theorem tendsto_tail_lintegral_atTop {f : ℝ × ℝ → ℝ≥0∞} {a : ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi a)))
    (hfin : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi a, f q < ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi R, f q)
      atTop (𝓝 0) := by
  let S : ℝ → Set (ℝ × ℝ) := fun R => Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi R
  have hnat : Tendsto (fun m : ℕ => ∫⁻ q in S (a + m), f q) atTop (𝓝 0) := by
    let μ : Measure (ℝ × ℝ) := volume.restrict (S a)
    let f' : ℝ × ℝ → ℝ≥0∞ := hf_meas.mk f
    have hf'_meas : Measurable f' := hf_meas.measurable_mk
    have hf'_ae : f =ᵐ[μ] f' := hf_meas.ae_eq_mk
    let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun m q => (S (a + m)).indicator f' q
    have hEq : ∀ m : ℕ, ∫⁻ q in S (a + m), f q = ∫⁻ q, g m q ∂μ := by
      intro m
      have hsub : S (a + m) ⊆ S a := Set.prod_mono_right (Set.Ioi_subset_Ioi (by linarith))
      have hinter : S (a + m) ∩ S a = S (a + m) := Set.inter_eq_left.mpr hsub
      calc ∫⁻ q in S (a + m), f q
          = ∫⁻ q in S (a + m) ∩ S a, f q := by rw [hinter]
        _ = ∫⁻ q in S (a + m), f q ∂μ := by
            rw [Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Ioi)]
        _ = ∫⁻ q, (S (a + m)).indicator f q ∂μ := by
            rw [lintegral_indicator (measurableSet_Ico.prod measurableSet_Ioi)]
        _ = ∫⁻ q, g m q ∂μ := lintegral_congr_ae (hf'_ae.mono fun q hq => by
            by_cases hmem : q ∈ S (a + m) <;> simp [g, hmem, hq])
    simp_rw [hEq]
    have hlim : ∀ q : ℝ × ℝ, Tendsto (fun m : ℕ => g m q) atTop (𝓝 0) := by
      intro q
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (q.2 - a)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
      have hnot : q ∉ S (a + m) := by
        intro hq
        have : a + m < q.2 := hq.2
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      simp [g, hnot]
    have hfin' : ∫⁻ q, f' q ∂μ ≠ ⊤ := by
      rw [← lintegral_congr_ae hf'_ae]
      exact hfin.ne
    have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := g) (f := fun _ => (0 : ℝ≥0∞)) (bound := f')
      (fun m => hf'_meas.indicator (measurableSet_Ico.prod measurableSet_Ioi))
      (fun m => ae_of_all _ fun q => Set.indicator_le_self _ _ q)
      hfin'
      (ae_of_all _ hlim)
    rw [lintegral_zero] at hdom
    exact hdom
  rw [ENNReal.tendsto_nhds_zero] at hnat ⊢
  intro ε hε
  obtain ⟨m, hm⟩ := (hnat ε hε).exists
  filter_upwards [Filter.eventually_ge_atTop (a + m)] with R hR
  exact (lintegral_mono_set (Set.prod_mono_right (Set.Ioi_subset_Ioi hR))).trans hm

/-- Tail lintegral of a finite-integral a.e.-measurable function tends to `0` at `atBot`. -/
theorem tendsto_tail_lintegral_atBot {f : ℝ × ℝ → ℝ≥0∞} {b : ℝ}
    (hf_meas : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio b)))
    (hfin : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio b, f q < ⊤) :
    Tendsto (fun R : ℝ => ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio R, f q)
      atBot (𝓝 0) := by
  let S : ℝ → Set (ℝ × ℝ) := fun R => Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio R
  have hnat : Tendsto (fun m : ℕ => ∫⁻ q in S (b - m), f q) atTop (𝓝 0) := by
    let μ : Measure (ℝ × ℝ) := volume.restrict (S b)
    let f' : ℝ × ℝ → ℝ≥0∞ := hf_meas.mk f
    have hf'_meas : Measurable f' := hf_meas.measurable_mk
    have hf'_ae : f =ᵐ[μ] f' := hf_meas.ae_eq_mk
    let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun m q => (S (b - m)).indicator f' q
    have hEq : ∀ m : ℕ, ∫⁻ q in S (b - m), f q = ∫⁻ q, g m q ∂μ := by
      intro m
      have hsub : S (b - m) ⊆ S b := Set.prod_mono_right (Set.Iio_subset_Iio (by linarith))
      have hinter : S (b - m) ∩ S b = S (b - m) := Set.inter_eq_left.mpr hsub
      calc ∫⁻ q in S (b - m), f q
          = ∫⁻ q in S (b - m) ∩ S b, f q := by rw [hinter]
        _ = ∫⁻ q in S (b - m), f q ∂μ := by
            rw [Measure.restrict_restrict (measurableSet_Ico.prod measurableSet_Iio)]
        _ = ∫⁻ q, (S (b - m)).indicator f q ∂μ := by
            rw [lintegral_indicator (measurableSet_Ico.prod measurableSet_Iio)]
        _ = ∫⁻ q, g m q ∂μ := lintegral_congr_ae (hf'_ae.mono fun q hq => by
            by_cases hmem : q ∈ S (b - m) <;> simp [g, hmem, hq])
    simp_rw [hEq]
    have hlim : ∀ q : ℝ × ℝ, Tendsto (fun m : ℕ => g m q) atTop (𝓝 0) := by
      intro q
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (b - q.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
      have hnot : q ∉ S (b - m) := by
        intro hq
        have : q.2 < b - m := hq.2
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      simp [g, hnot]
    have hfin' : ∫⁻ q, f' q ∂μ ≠ ⊤ := by
      rw [← lintegral_congr_ae hf'_ae]
      exact hfin.ne
    have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := g) (f := fun _ => (0 : ℝ≥0∞)) (bound := f')
      (fun m => hf'_meas.indicator (measurableSet_Ico.prod measurableSet_Iio))
      (fun m => ae_of_all _ fun q => Set.indicator_le_self _ _ q)
      hfin'
      (ae_of_all _ hlim)
    rw [lintegral_zero] at hdom
    exact hdom
  rw [ENNReal.tendsto_nhds_zero] at hnat ⊢
  intro ε hε
  obtain ⟨m, hm⟩ := (hnat ε hε).exists
  filter_upwards [Filter.eventually_le_atBot (b - m)] with R hR
  exact (lintegral_mono_set (Set.prod_mono_right (Set.Iio_subset_Iio hR))).trans hm

/-- Part 2 of `BreakingNeckProp`: positive half-line finite energy implies uniform convergence
to an `UncappedOrbit σ v` at `atTop`. -/
theorem halfLine_asymptotic_pos
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (hMV : MeanValueProp σ) (hComp : CompactnessProp σ)
    {W : Set (AN.FloerSimplex n)} (hWopen : IsOpen W) (hvW : AN.FloerSimplex.vertex v ∈ W)
    (hW : ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
      σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v))
    (a : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X)
    (_hℓ : IsRescaledMorsePath 1 ℓ)
    (hℓ_lim : Tendsto ℓ atTop (𝓝 (AN.FloerSimplex.vertex v)))
    (hFl : IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
      {w : ℂ | a < w.re})
    (hEfin : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi a,
      ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
        (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤) :
    ∃ γ : UncappedOrbit σ v, AN.TendstoLoopUniformly u γ.angleLoop atTop := by
  obtain ⟨d, hd⟩ := exists_metricSpace_of_closedSymplectic M
  obtain ⟨sep, hsep_pos, hsep⟩ := exists_orbit_sep σ v d hd
  letI : MetricSpace X := d
  let uC : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  -- Find `S₀ ≥ a` such that `ℓ s ∈ W` for all `s > S₀`.
  have hevW : ∀ᶠ s in atTop, ℓ s ∈ W := hℓ_lim.eventually (hWopen.mem_nhds hvW)
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp hevW
  set S₀ : ℝ := max a S₁
  have hℓW : ∀ s > S₀, ℓ s ∈ W := fun s hs => hS₁ s (le_trans (le_max_right a S₁) hs.le)
  have hU₀ : IsOpen {w : ℂ | S₀ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFl_v : IsRescaledFloerOn σ (vertexPath v) 0 1 uC {w : ℂ | S₀ < w.re} :=
    isRescaledFloerOn_vertexPath_of_mem_W hW (fun w hw => hℓW w.re hw)
      ⟨hFl.1.mono (fun w hw => lt_of_le_of_lt (le_max_left a S₁) hw),
       fun w hw => hFl.2 w (lt_of_le_of_lt (le_max_left a S₁) hw)⟩
  -- Tail energy on `Ioi R` tends to `0` as `R → +∞`.
  let f : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
    (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)
  have hf_meas : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi S₀)) := by
    have hcont_c : ContinuousOn (rescaledFloerDensity σ (vertexPath v) 0 1 uC) {w : ℂ | S₀ < w.re} :=
      rescaledFloerDensity_continuousOn hU₀ hFl_v
    have hcont_p : ContinuousOn (fun q : ℝ × ℝ =>
        ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)))
        (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi S₀) := by
      have hmap : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact ENNReal.continuous_ofReal.comp_continuousOn
        (hcont_c.comp hmap.continuousOn (fun q hq => by simpa using hq.2))
    have hmeas_p : AEMeasurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi S₀)) :=
      hcont_p.aemeasurable (measurableSet_Ico.prod measurableSet_Ioi)
    refine hmeas_p.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with q hq
    dsimp only [f]
    congr 1
    rw [floerEnergyDensity_eq_rescaledFloerDensity σ ℓ u hU₀ hFl_v.1 (by simpa using hq.2)]
    exact (rescaledFloerDensity_eq_vertexPath hW (by simpa using hℓW q.2 hq.2)).symm
  have hEfin₀ : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi S₀, f q < ⊤ :=
    (lintegral_mono_set (Set.prod_mono_right (Set.Ioi_subset_Ioi (le_max_left a S₁)))).trans_lt hEfin
  have htail : Tendsto (fun R : ℝ => ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioi R, f q)
      atTop (𝓝 0) := tendsto_tail_lintegral_atTop hf_meas hEfin₀
  -- Helper: for any `ε > 0`, eventually every slice `s` is `ε`-close to some orbit `γ_s`.
  have hslice_ev : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, S₀ < R ∧ ∀ s > R,
      ∃ γ : UncappedOrbit σ v, ∀ t : AN.AngleCircle, dist (u (t, s)) (γ.angleLoop t) < ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := small_energy_slice_close (σ := σ) (v := v) hMV hComp d hd hε
    rw [ENNReal.tendsto_nhds_zero] at htail
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (htail (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos))
    set R : ℝ := max (S₀ + 2) (R₁ + 2)
    have hR_S₀ : S₀ + 2 ≤ R := le_max_left _ _
    have hR_R₁ : R₁ + 2 ≤ R := le_max_right _ _
    refine ⟨R, by linarith, fun s hs => ?_⟩
    let u_s : AN.Cylinder → X := fun q => u (q.1, q.2 + s)
    have hfl_s : IsRescaledFloerOn σ (vertexPath v) 0 1
        (fun w => u_s ((w.im : AN.AngleCircle), w.re)) {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} := by
      have hsh := isRescaledFloerOn_shift hU₀ s hFl_v
      have hsub : {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} ⊆ {w : ℂ | w + (s : ℂ) ∈ {z : ℂ | S₀ < z.re}} := by
        intro w hw; simp; linarith [hw.1]
      have hfun : (fun w : ℂ => u_s ((w.im : AN.AngleCircle), w.re)) = fun w => uC (w + (s : ℂ)) := by
        funext w; simp [u_s, uC]
      rw [hfun]
      exact ⟨hsh.1.mono hsub, fun w hw => hsh.2 w (hsub hw)⟩
    have hen_s : rescaledFloerEnergy σ (vertexPath v) 0 1
        (fun w => u_s ((w.im : AN.AngleCircle), w.re)) (fundStrip (Set.Ioo (-2) 2)) ≤
        ENNReal.ofReal δ := by
      have hfun : (fun w : ℂ => u_s ((w.im : AN.AngleCircle), w.re)) = fun w => uC (w + (s : ℂ)) := by
        funext w; simp [u_s, uC]
      rw [hfun, rescaledFloerEnergy_shift_re hU₀ s hFl_v.1 (measurableSet_fundStrip measurableSet_Ioo)
        (fun w hw => by simp; linarith [hw.1.1])]
      have himg : (fun w : ℂ => w + (s : ℂ)) '' fundStrip (Set.Ioo (-2) 2) =
          fundStrip (Set.Ioo (s - 2) (s + 2)) := by
        ext w
        constructor
        · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
          exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨w - (s : ℂ), ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩,
            by simp⟩
      rw [himg, ← cylinderEnergy_eq_fundStrip hW measurableSet_Ioo hU₀
        (fun w hw => show S₀ < w.re by linarith [hw.1.1])
        (fun s' hs' => hℓW s' (by linarith [hs'.1])) hFl_v.1]
      have hsub : Set.Ioo (s - 2) (s + 2) ⊆ Set.Ioi R₁ := fun s' hs' =>
        show R₁ < s' by linarith [hs'.1]
      exact (lintegral_mono_set (Set.prod_mono_right hsub)).trans (hR₁ R₁ le_rfl)
    obtain ⟨γ, hγ⟩ := hδ u_s hfl_s hen_s
    refine ⟨γ, fun t => ?_⟩
    simpa [u_s] using hγ t
  -- Lock onto a single orbit `γ` on `Ioi R₀` using `ε = sep / 3`.
  obtain ⟨R₀, hR₀_gt, hR₀⟩ := hslice_ev (sep / 3) (by positivity)
  have huC_cont : ContinuousOn uC {w : ℂ | w.re ∈ Set.Ioi R₀} :=
    hFl_v.1.continuousOn.mono (fun w hw => lt_trans hR₀_gt hw)
  obtain ⟨γ, hγ⟩ := connected_single_orbit d hd hsep_pos hsep isOpen_Ioi isPreconnected_Ioi
    ⟨R₀ + 1, show R₀ < R₀ + 1 by linarith⟩ huC_cont hR₀
  refine ⟨γ, tendstoLoopUniformly_of_dist d hd fun ε hε => ?_⟩
  obtain ⟨Rε, _, hRε⟩ := hslice_ev (min ε (sep / 3)) (lt_min hε (by positivity))
  filter_upwards [Filter.eventually_gt_atTop (max R₀ Rε)] with s hs
  have hs0 : R₀ < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hsε : Rε < s := lt_of_le_of_lt (le_max_right _ _) hs
  obtain ⟨γs, hγs⟩ := hRε s hsε
  have heq : γs.angleLoop = γ.angleLoop := by
    apply hsep γs γ
    intro t
    calc dist (γs.angleLoop t) (γ.angleLoop t)
        ≤ dist (γs.angleLoop t) (u (t, s)) + dist (u (t, s)) (γ.angleLoop t) := dist_triangle _ _ _
      _ = dist (u (t, s)) (γs.angleLoop t) + dist (u (t, s)) (γ.angleLoop t) := by rw [dist_comm]
      _ < min ε (sep / 3) + sep / 3 := add_lt_add (hγs t) (hγ s hs0 t)
      _ ≤ sep / 3 + sep / 3 := add_le_add_right (min_le_right _ _) _
      _ < sep := by linarith
  intro t
  rw [← heq]
  exact (hγs t).trans_le (min_le_left _ _)

/-- Part 3 of `BreakingNeckProp`: negative half-line finite energy implies uniform convergence
to an `UncappedOrbit σ v` at `atBot`. -/
theorem halfLine_asymptotic_neg
    {σ : AN.FloerHamiltonianSimplex M.symp n} {v : Fin (n + 1)}
    (hMV : MeanValueProp σ) (hComp : CompactnessProp σ)
    {W : Set (AN.FloerSimplex n)} (hWopen : IsOpen W) (hvW : AN.FloerSimplex.vertex v ∈ W)
    (hW : ∀ p ∈ W, σ.hamiltonian p = σ.hamiltonian (AN.FloerSimplex.vertex v) ∧
      σ.almostComplex p = σ.almostComplex (AN.FloerSimplex.vertex v))
    (b : ℝ) (ℓ : ℝ → AN.FloerSimplex n) (u : AN.Cylinder → X)
    (_hℓ : IsRescaledMorsePath 1 ℓ)
    (hℓ_lim : Tendsto ℓ atBot (𝓝 (AN.FloerSimplex.vertex v)))
    (hFl : IsRescaledFloerOn σ ℓ 0 1 (fun w => u ((w.im : AN.AngleCircle), w.re))
      {w : ℂ | w.re < b})
    (hEfin : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio b,
      ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
        (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)) < ⊤) :
    ∃ γ : UncappedOrbit σ v, AN.TendstoLoopUniformly u γ.angleLoop atBot := by
  obtain ⟨d, hd⟩ := exists_metricSpace_of_closedSymplectic M
  obtain ⟨sep, hsep_pos, hsep⟩ := exists_orbit_sep σ v d hd
  letI : MetricSpace X := d
  let uC : ℂ → X := fun w => u ((w.im : AN.AngleCircle), w.re)
  have hevW : ∀ᶠ s in atBot, ℓ s ∈ W := hℓ_lim.eventually (hWopen.mem_nhds hvW)
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atBot.mp hevW
  set S₀ : ℝ := min b S₁
  have hℓW : ∀ s < S₀, ℓ s ∈ W := fun s hs => hS₁ s (le_trans hs.le (min_le_right b S₁))
  have hU₀ : IsOpen {w : ℂ | w.re < S₀} := isOpen_lt Complex.continuous_re continuous_const
  have hFl_v : IsRescaledFloerOn σ (vertexPath v) 0 1 uC {w : ℂ | w.re < S₀} :=
    isRescaledFloerOn_vertexPath_of_mem_W hW (fun w hw => hℓW w.re hw)
      ⟨hFl.1.mono (fun w hw => lt_of_lt_of_le hw (min_le_left b S₁)),
       fun w hw => hFl.2 w (lt_of_lt_of_le hw (min_le_left b S₁))⟩
  let f : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (AN.floerEnergyDensity σ ℓ
    (fun r => u ((r.1 : AN.AngleCircle), r.2)) q.1 q.2)
  have hf_meas : AEMeasurable f (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio S₀)) := by
    have hcont_c : ContinuousOn (rescaledFloerDensity σ (vertexPath v) 0 1 uC) {w : ℂ | w.re < S₀} :=
      rescaledFloerDensity_continuousOn hU₀ hFl_v
    have hcont_p : ContinuousOn (fun q : ℝ × ℝ =>
        ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)))
        (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio S₀) := by
      have hmap : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
      exact ENNReal.continuous_ofReal.comp_continuousOn
        (hcont_c.comp hmap.continuousOn (fun q hq => by simpa using hq.2))
    have hmeas_p : AEMeasurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal (rescaledFloerDensity σ (vertexPath v) 0 1 uC ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I)))
        (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio S₀)) :=
      hcont_p.aemeasurable (measurableSet_Ico.prod measurableSet_Iio)
    refine hmeas_p.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Iio)] with q hq
    dsimp only [f]
    congr 1
    rw [floerEnergyDensity_eq_rescaledFloerDensity σ ℓ u hU₀ hFl_v.1 (by simpa using hq.2)]
    exact (rescaledFloerDensity_eq_vertexPath hW (by simpa using hℓW q.2 hq.2)).symm
  have hEfin₀ : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio S₀, f q < ⊤ :=
    (lintegral_mono_set (Set.prod_mono_right (Set.Iio_subset_Iio (min_le_left b S₁)))).trans_lt hEfin
  have htail : Tendsto (fun R : ℝ => ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Iio R, f q)
      atBot (𝓝 0) := tendsto_tail_lintegral_atBot hf_meas hEfin₀
  have hslice_ev : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, R < S₀ ∧ ∀ s < R,
      ∃ γ : UncappedOrbit σ v, ∀ t : AN.AngleCircle, dist (u (t, s)) (γ.angleLoop t) < ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := small_energy_slice_close (σ := σ) (v := v) hMV hComp d hd hε
    rw [ENNReal.tendsto_nhds_zero] at htail
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atBot.mp (htail (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos))
    set R : ℝ := min (S₀ - 2) (R₁ - 2)
    have hR_S₀ : R ≤ S₀ - 2 := min_le_left _ _
    have hR_R₁ : R ≤ R₁ - 2 := min_le_right _ _
    refine ⟨R, by linarith, fun s hs => ?_⟩
    let u_s : AN.Cylinder → X := fun q => u (q.1, q.2 + s)
    have hfl_s : IsRescaledFloerOn σ (vertexPath v) 0 1
        (fun w => u_s ((w.im : AN.AngleCircle), w.re)) {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} := by
      have hsh := isRescaledFloerOn_shift hU₀ s hFl_v
      have hsub : {w : ℂ | (-2 : ℝ) < w.re ∧ w.re < 2} ⊆ {w : ℂ | w + (s : ℂ) ∈ {z : ℂ | z.re < S₀}} := by
        intro w hw; simp; linarith [hw.2]
      have hfun : (fun w : ℂ => u_s ((w.im : AN.AngleCircle), w.re)) = fun w => uC (w + (s : ℂ)) := by
        funext w; simp [u_s, uC]
      rw [hfun]
      exact ⟨hsh.1.mono hsub, fun w hw => hsh.2 w (hsub hw)⟩
    have hen_s : rescaledFloerEnergy σ (vertexPath v) 0 1
        (fun w => u_s ((w.im : AN.AngleCircle), w.re)) (fundStrip (Set.Ioo (-2) 2)) ≤
        ENNReal.ofReal δ := by
      have hfun : (fun w : ℂ => u_s ((w.im : AN.AngleCircle), w.re)) = fun w => uC (w + (s : ℂ)) := by
        funext w; simp [u_s, uC]
      rw [hfun, rescaledFloerEnergy_shift_re hU₀ s hFl_v.1 (measurableSet_fundStrip measurableSet_Ioo)
        (fun w hw => by simp; linarith [hw.1.2])]
      have himg : (fun w : ℂ => w + (s : ℂ)) '' fundStrip (Set.Ioo (-2) 2) =
          fundStrip (Set.Ioo (s - 2) (s + 2)) := by
        ext w
        constructor
        · rintro ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
          exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          exact ⟨w - (s : ℂ), ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using h3, by simpa using h4⟩,
            by simp⟩
      rw [himg, ← cylinderEnergy_eq_fundStrip hW measurableSet_Ioo hU₀
        (fun w hw => show w.re < S₀ by linarith [hw.1.2])
        (fun s' hs' => hℓW s' (by linarith [hs'.2])) hFl_v.1]
      have hsub : Set.Ioo (s - 2) (s + 2) ⊆ Set.Iio R₁ := fun s' hs' =>
        show s' < R₁ by linarith [hs'.2]
      exact (lintegral_mono_set (Set.prod_mono_right hsub)).trans (hR₁ R₁ le_rfl)
    obtain ⟨γ, hγ⟩ := hδ u_s hfl_s hen_s
    refine ⟨γ, fun t => ?_⟩
    simpa [u_s] using hγ t
  obtain ⟨R₀, hR₀_lt, hR₀⟩ := hslice_ev (sep / 3) (by positivity)
  have huC_cont : ContinuousOn uC {w : ℂ | w.re ∈ Set.Iio R₀} :=
    hFl_v.1.continuousOn.mono (fun w hw => lt_trans hw hR₀_lt)
  obtain ⟨γ, hγ⟩ := connected_single_orbit d hd hsep_pos hsep isOpen_Iio isPreconnected_Iio
    ⟨R₀ - 1, show R₀ - 1 < R₀ by linarith⟩ huC_cont hR₀
  refine ⟨γ, tendstoLoopUniformly_of_dist d hd fun ε hε => ?_⟩
  obtain ⟨Rε, _, hRε⟩ := hslice_ev (min ε (sep / 3)) (lt_min hε (by positivity))
  filter_upwards [Filter.eventually_lt_atBot (min R₀ Rε)] with s hs
  have hs0 : s < R₀ := lt_of_lt_of_le hs (min_le_left _ _)
  have hsε : s < Rε := lt_of_lt_of_le hs (min_le_right _ _)
  obtain ⟨γs, hγs⟩ := hRε s hsε
  have heq : γs.angleLoop = γ.angleLoop := by
    apply hsep γs γ
    intro t
    calc dist (γs.angleLoop t) (γ.angleLoop t)
        ≤ dist (γs.angleLoop t) (u (t, s)) + dist (u (t, s)) (γ.angleLoop t) := dist_triangle _ _ _
      _ = dist (u (t, s)) (γs.angleLoop t) + dist (u (t, s)) (γ.angleLoop t) := by rw [dist_comm]
      _ < min ε (sep / 3) + sep / 3 := add_lt_add (hγs t) (hγ s hs0 t)
      _ ≤ sep / 3 + sep / 3 := add_le_add_right (min_le_right _ _) _
      _ < sep := by linarith
  intro t
  rw [← heq]
  exact (hγs t).trans_le (min_le_left _ _)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.SliceClose
end
