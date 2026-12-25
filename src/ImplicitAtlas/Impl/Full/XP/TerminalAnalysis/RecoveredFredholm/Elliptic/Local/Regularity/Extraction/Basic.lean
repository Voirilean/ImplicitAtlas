import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# Weak derivatives from bounded mollified gradients (Pardon B.5.2, (B.5.8))

If `g ∈ L²` of the plane and the `v`-derivatives of its mollifications are bounded in `L²`, then
`g` has a weak derivative `∂_v g ∈ L²` (Evans, *PDE*, §5.8.2; Gilbarg–Trudinger, Lemma 7.6 and
Theorem 7.45).  Integration by parts against a test function `φ` and `L²` convergence of the
mollifications give `|∫ g ∂_v φ| ≤ C^{1/2} ‖φ‖₂`; Hahn–Banach and the Riesz representation in
`L²` produce the derivative.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Extraction

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace Convolution
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

/-- The `L²` inner product of two functions. -/
theorem inner_toLp {a b : PlaneCoord → ℝ} (ha : Memℒp a 2 volume) (hb : Memℒp b 2 volume) :
    ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ x, a x * b x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- Smooth compactly supported functions on the plane. -/
def testSpace : Submodule ℝ (PlaneCoord → ℝ) where
  carrier := {φ | (∀ m : ℕ, ContDiff ℝ m φ) ∧ HasCompactSupport φ}
  add_mem' := fun ha hb => ⟨fun m => (ha.1 m).add (hb.1 m), ha.2.add hb.2⟩
  zero_mem' := ⟨fun _ => contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c _ ha => ⟨fun m => (ha.1 m).const_smul c, ha.2.smul_left (f := fun _ => c)⟩

theorem testSpace_differentiable (φ : testSpace) : Differentiable ℝ (φ : PlaneCoord → ℝ) :=
  (φ.2.1 1).differentiable le_rfl

theorem testSpace_memℒp (φ : testSpace) : Memℒp (φ : PlaneCoord → ℝ) 2 volume :=
  (φ.2.1 0).continuous.memℒp_of_hasCompactSupport φ.2.2

theorem testSpace_deriv_continuous (φ : testSpace) (v : PlaneCoord) :
    Continuous fun x => fderiv ℝ (φ : PlaneCoord → ℝ) x v :=
  ((φ.2.1 1).continuous_fderiv le_rfl).clm_apply continuous_const

set_option maxHeartbeats 1600000 in
/-- **Bounded mollified gradients give a weak derivative in `L²`.** -/
theorem weakDerivOfBoundedMollified {g : PlaneCoord → ℝ} (hg : Memℒp g 2 volume)
    {v : PlaneCoord} (h : ∃ C : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      ∫ x, (fderiv ℝ (mollify Set.univ ε g) x v) ^ 2 ∂volume ≤ C) :
    ∃ h : PlaneCoord → ℝ, chartWeakDeriv Set.univ v g h ∧
      Memℒp h 2 (volume.restrict Set.univ) := by
  obtain ⟨C, ε₀, hε₀, hC⟩ := h
  have hgloc : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hgon : LocallyIntegrableOn g Set.univ volume := hgloc.locallyIntegrableOn _
  -- a sequence of mollifications
  set e : ℕ → ℝ := fun n => ε₀ / (n + 2) with he
  have hepos : ∀ n, 0 < e n := fun n => div_pos hε₀ (by positivity)
  have helt : ∀ n, e n < ε₀ := fun n => by
    refine div_lt_self hε₀ ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have he0 : Tendsto e atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hepos⟩
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact Tendsto.div_atTop tendsto_const_nhds h2
  set f : ℕ → PlaneCoord → ℝ := fun n => mollify Set.univ (e n) g with hf
  have hfsmooth : ∀ n (m : ℕ), ContDiff ℝ m (f n) := fun n m =>
    mollify_contDiff Set.univ isOpen_univ (e n) (hepos n) g hgon m
  have hfcs : ∀ n, HasCompactSupport (f n) := by
    intro n
    have h1 : HasCompactSupport ((goodSet Set.univ (e n)).indicator g) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_goodSet Set.univ (e n))
        support_indicator_subset
    have h2 : HasCompactSupport (((goodSet Set.univ (e n)).indicator g)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer (e n)) :=
      HasCompactSupport.convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) h1
        (mollKer_compactSupport (hepos n))
    rw [← mollify_eq_conv] at h2
    exact h2
  have hfmem : ∀ n, Memℒp (f n) 2 volume := fun n =>
    (hfsmooth n 0).continuous.memℒp_of_hasCompactSupport (hfcs n)
  have hfdiff : ∀ n, Differentiable ℝ (f n) := fun n => (hfsmooth n 1).differentiable le_rfl
  have hfdc : ∀ n, Continuous fun x => fderiv ℝ (f n) x v := fun n =>
    ((hfsmooth n 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hfdcs : ∀ n, HasCompactSupport fun x => fderiv ℝ (f n) x v := fun n =>
    (hfcs n).fderiv_apply ℝ v
  have hfdmem : ∀ n, Memℒp (fun x => fderiv ℝ (f n) x v) 2 volume := fun n =>
    (hfdc n).memℒp_of_hasCompactSupport (hfdcs n)
  -- `L²` convergence of the mollifications
  have hconv : Tendsto (fun n => (hfmem n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_ℒp'' f hfmem g hg]
    have h2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
    have h3 := mollify_tendsto_eLpNorm Set.univ isOpen_univ 2 h2 g
      (by rwa [Measure.restrict_univ])
    rw [Measure.restrict_univ] at h3
    exact h3.comp he0
  -- the functional `φ ↦ ∫ g ∂_v φ` and its bound
  have hint : ∀ φ : testSpace, Integrable fun x => g x * fderiv ℝ (φ : PlaneCoord → ℝ) x v := by
    intro φ
    exact hgloc.integrable_smul_right_of_hasCompactSupport (testSpace_deriv_continuous φ v)
      (φ.2.2.fderiv_apply ℝ v)
  let L : testSpace →ₗ[ℝ] ℝ :=
    { toFun := fun φ => ∫ x, g x * fderiv ℝ (φ : PlaneCoord → ℝ) x v
      map_add' := fun φ ψ => by
        rw [← integral_add (hint φ) (hint ψ)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show g x * fderiv ℝ (fun y => (φ : PlaneCoord → ℝ) y + (ψ : PlaneCoord → ℝ) y) x v = _
        rw [fderiv_add (testSpace_differentiable φ x) (testSpace_differentiable ψ x),
          ContinuousLinearMap.add_apply, mul_add]
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show g x * fderiv ℝ (fun y => c • (φ : PlaneCoord → ℝ) y) x v = c • (g x * _)
        rw [fderiv_const_smul (testSpace_differentiable φ x), ContinuousLinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
  let T : testSpace →ₗ[ℝ] Lp ℝ 2 (volume : Measure PlaneCoord) :=
    { toFun := fun φ => (testSpace_memℒp φ).toLp _
      map_add' := fun φ ψ => Memℒp.toLp_add (testSpace_memℒp φ) (testSpace_memℒp ψ)
      map_smul' := fun c φ => Memℒp.toLp_const_smul c (testSpace_memℒp φ) }
  have hTinj : Function.Injective T := by
    intro φ ψ hφψ
    have hae : (φ : PlaneCoord → ℝ) =ᵐ[volume] (ψ : PlaneCoord → ℝ) :=
      (Memℒp.toLp_eq_toLp_iff (testSpace_memℒp φ) (testSpace_memℒp ψ)).mp hφψ
    exact Subtype.ext
      (((φ.2.1 0).continuous.ae_eq_iff_eq volume (ψ.2.1 0).continuous).mp hae)
  have hbound : ∀ φ : testSpace, ‖L φ‖ ≤ Real.sqrt C * ‖T φ‖ := by
    intro φ
    have hd : Memℒp (fun x => fderiv ℝ (φ : PlaneCoord → ℝ) x v) 2 volume :=
      (testSpace_deriv_continuous φ v).memℒp_of_hasCompactSupport (φ.2.2.fderiv_apply ℝ v)
    have hlim : Tendsto (fun n => ∫ x, f n x * fderiv ℝ (φ : PlaneCoord → ℝ) x v) atTop
        (𝓝 (L φ)) := by
      have h1 := hconv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hd.toLp _))
      rw [inner_toLp] at h1
      refine h1.congr fun n => ?_
      exact inner_toLp (hfmem n) hd
    have hle : ∀ n, ‖∫ x, f n x * fderiv ℝ (φ : PlaneCoord → ℝ) x v‖ ≤ Real.sqrt C * ‖T φ‖ := by
      intro n
      have hparts : ∫ x, f n x * fderiv ℝ (φ : PlaneCoord → ℝ) x v =
          -∫ x, fderiv ℝ (f n) x v * (φ : PlaneCoord → ℝ) x := by
        refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ (hfdiff n)
          (testSpace_differentiable φ)
        · exact ((hfdc n).mul (φ.2.1 0).continuous).integrable_of_hasCompactSupport
            (φ.2.2.mul_left)
        · exact ((hfsmooth n 0).continuous.mul
            (testSpace_deriv_continuous φ v)).integrable_of_hasCompactSupport
            ((hfcs n).mul_right)
        · exact ((hfsmooth n 0).continuous.mul
            (φ.2.1 0).continuous).integrable_of_hasCompactSupport ((hfcs n).mul_right)
      have hinner : ∫ x, fderiv ℝ (f n) x v * (φ : PlaneCoord → ℝ) x =
          ⟪(hfdmem n).toLp _, T φ⟫_ℝ := (inner_toLp (hfdmem n) (testSpace_memℒp φ)).symm
      have hnorm : ‖(hfdmem n).toLp _‖ ≤ Real.sqrt C := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [← real_inner_self_eq_norm_sq, inner_toLp]
        have h1 := hC (e n) ⟨hepos n, helt n⟩
        simpa only [sq] using h1
      rw [hparts, norm_neg, hinner]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    exact le_of_tendsto' hlim.norm hle
  -- Hahn–Banach and Riesz representation
  let E := LinearEquiv.ofInjective T hTinj
  have hE : ∀ φ : testSpace, E.symm ⟨T φ, LinearMap.mem_range_self T φ⟩ = φ := fun φ => by
    apply E.injective
    rw [E.apply_symm_apply]
    exact Subtype.ext (LinearEquiv.ofInjective_apply T φ).symm
  let Λ₀ : LinearMap.range T →ₗ[ℝ] ℝ := L.comp E.symm.toLinearMap
  have hΛ₀ : ∀ y : LinearMap.range T, ‖Λ₀ y‖ ≤ Real.sqrt C * ‖y‖ := by
    intro y
    have h1 := hbound (E.symm y)
    have h2 : T (E.symm y) = (y : Lp ℝ 2 (volume : Measure PlaneCoord)) := by
      have h3 := congrArg Subtype.val (E.apply_symm_apply y)
      rwa [LinearEquiv.ofInjective_apply] at h3
    rw [h2] at h1
    exact h1
  obtain ⟨Λ, hΛ, _⟩ := Real.exists_extension_norm_eq (LinearMap.range T)
    (Λ₀.mkContinuous (Real.sqrt C) hΛ₀)
  set H := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure PlaneCoord))).symm Λ with hH
  have hHmem : Memℒp (fun x => -(H : PlaneCoord → ℝ) x) 2 volume := (Lp.memℒp H).neg
  refine ⟨fun x => -(H : PlaneCoord → ℝ) x, ⟨hgon, ?_, fun φ hφ => ?_⟩, ?_⟩
  · exact (hHmem.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  · let ψ : testSpace := ⟨φ, hφ.1, hφ.2.1⟩
    have h1 : ⟪H, T ψ⟫_ℝ = Λ (T ψ) := by
      rw [hH]
      exact InnerProductSpace.toDual_symm_apply
    have h2 : Λ (T ψ) = L ψ := by
      have h3 := hΛ ⟨T ψ, LinearMap.mem_range_self T ψ⟩
      rw [h3]
      show L (E.symm ⟨T ψ, LinearMap.mem_range_self T ψ⟩) = L ψ
      rw [hE]
    have h4 : ⟪H, T ψ⟫_ℝ = ∫ x, (H : PlaneCoord → ℝ) x * φ x := by
      have h5 := inner_toLp (Lp.memℒp H) (testSpace_memℒp ψ)
      rwa [Lp.toLp_coeFn] at h5
    rw [Measure.restrict_univ]
    show L ψ = -∫ x, -(H : PlaneCoord → ℝ) x * φ x
    simp only [neg_mul, integral_neg, neg_neg]
    rw [← h2, ← h1, h4]
  · rwa [Measure.restrict_univ]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Extraction

end
