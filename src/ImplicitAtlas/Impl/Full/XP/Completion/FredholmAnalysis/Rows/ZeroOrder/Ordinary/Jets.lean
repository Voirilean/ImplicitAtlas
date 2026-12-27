import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound.Multiplier
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport

/-!
# Multiplication estimates through weak jets

The `W^{m,2}` norm on a cylindrical region is compared with the `L²` norms of the entries of any
weak jet, and a smooth matrix coefficient with bounded derivatives is bounded between the norms.
On an end a coefficient with exponentially decaying derivatives is moreover small far out, which
is the tail estimate for the order zero term (Pardon, arXiv:1309.2370v6, §B.5, §C.5).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (eval_le word_restrict)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (cnorm_le_sum le_cnorm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
open scoped ENNReal Topology ContDiff Matrix

variable {ι : Type} [Fintype ι]

theorem toReal_eLpNorm_le_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {σ : Type*}
    (S : Finset σ) {J : α → ℝ} {G : σ → α → ℝ} {c : σ → ℝ} (hc : ∀ s ∈ S, 0 ≤ c s)
    (hG : ∀ s ∈ S, Memℒp (G s) 2 μ) (h : ∀ᵐ x ∂μ, |J x| ≤ ∑ s ∈ S, c s * |G s x|) :
    (eLpNorm J 2 μ).toReal ≤ ∑ s ∈ S, c s * (eLpNorm (G s) 2 μ).toReal := by
  have hm : ∀ s ∈ S, Memℒp (fun x => c s * |G s x|) 2 μ := fun s hs =>
    (hG s hs).norm.const_mul (c s)
  have h1 : eLpNorm J 2 μ ≤ ∑ s ∈ S, eLpNorm (fun x => c s * |G s x|) 2 μ := by
    refine (eLpNorm_mono_ae_real (g := fun x => ∑ s ∈ S, c s * |G s x|) ?_).trans ?_
    · filter_upwards [h] with x hx
      rwa [Real.norm_eq_abs]
    · have e : (fun x => ∑ s ∈ S, c s * |G s x|) = ∑ s ∈ S, fun x => c s * |G s x| := by
        funext x
        rw [Finset.sum_apply]
      rw [e]
      exact eLpNorm_sum_le (fun s hs => (hm s hs).aestronglyMeasurable) (by norm_num)
  have h2 : ∀ s ∈ S, eLpNorm (fun x => c s * |G s x|) 2 μ =
      ENNReal.ofReal (c s) * eLpNorm (G s) 2 μ := by
    intro s hs
    have e : (fun x => c s * |G s x|) = c s • fun x => ‖G s x‖ := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [e, eLpNorm_const_smul, eLpNorm_norm]
    congr 1
    rw [← ofReal_norm_eq_coe_nnnorm, Real.norm_of_nonneg (hc s hs)]
  rw [Finset.sum_congr rfl h2] at h1
  have htop : ∀ s ∈ S, ENNReal.ofReal (c s) * eLpNorm (G s) 2 μ ≠ ⊤ := fun s hs =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hG s hs).eLpNorm_ne_top
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 htop) h1).trans_eq ?_
  rw [ENNReal.toReal_sum htop]
  exact Finset.sum_congr rfl fun s hs => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc s hs)]

/-! ### Norms on regions -/

theorem region_memLp {r : CylinderRegion}
    (hr : volume.restrict r.period ≤ volume.restrict r.strip) {m : ℕ} (hm : 1 ≤ m)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet r m f G)
    {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m) :
    Memℒp (G ab) 2 (volume.restrict r.period) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hw : IsWordJet r.strip m f G := fun ab hab => (hG ab hab).1
  refine ⟨(jet_aesm r.isOpen_strip hw hm hab).mono_measure hr, ?_⟩
  have h := (hG ab hab).2
  rw [← h2, lintegral_nnnorm_rpow_eq _ exponent_two, h2] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h

theorem region_norm_eq {r : CylinderRegion}
    (hr : volume.restrict r.period ≤ volume.restrict r.strip) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet r m f G) :
    endSobolevNorm r m f = (endJetNormPow r m G ^ (1 / 2 : ℝ)).toReal := by
  unfold endSobolevNorm
  have h : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r m f G'),
      endJetNormPow r m G') = endJetNormPow r m G := by
    refine le_antisymm (iInf₂_le G hG) (le_iInf₂ fun G' hG' => le_of_eq ?_)
    refine Finset.sum_congr rfl fun ab hab => lintegral_congr_ae ?_
    have e : G ab =ᵐ[volume.restrict r.strip] G' ab :=
      weakWordUnique_ae _ r.isOpen_strip _ _ _ _ _ EventuallyEq.rfl (hG ab hab).1 (hG' ab hab).1
    filter_upwards [e.filter_mono (ae_mono hr)] with x hx
    rw [hx]
  rw [h]

theorem region_jet_norm {r : CylinderRegion}
    (hr : volume.restrict r.period ≤ volume.restrict r.strip) {m : ℕ} (hm : 1 ≤ m)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet r m f G) :
    (∀ ab ∈ chartMultiIndices m,
      (eLpNorm (G ab) 2 (volume.restrict r.period)).toReal ≤ endSobolevNorm r m f) ∧
    endSobolevNorm r m f ≤
      ∑ ab ∈ chartMultiIndices m, (eLpNorm (G ab) 2 (volume.restrict r.period)).toReal := by
  set μ := volume.restrict r.period with hμ
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hLp : ∀ ab ∈ chartMultiIndices m, Memℒp (G ab) 2 μ := fun ab hab =>
    region_memLp hr hm hG hab
  have e : endSobolevNorm r m f = Real.sqrt (∑ ab ∈ chartMultiIndices m,
      (eLpNorm (G ab) 2 μ).toReal ^ 2) := by
    rw [region_norm_eq hr hG]
    have h := jetNorm_eq r.period m exponent_two G hLp
    rw [h2] at h
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [endJetNormPow, chartJetNormPow, h2]
    · rw [Real.sqrt_eq_rpow]
      simp only [Real.rpow_two]
      rfl
  rw [e]
  refine ⟨fun ab hab => ?_, ?_⟩
  · rw [Real.le_sqrt ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun ab => (eLpNorm (G ab) 2 μ).toReal ^ 2)
      (fun _ _ => sq_nonneg _) hab
  · exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg⟩

theorem finite_period_le_strip (a b : ℝ) :
    volume.restrict (CylinderRegion.finite a b).period ≤
      volume.restrict (CylinderRegion.finite a b).strip := by
  refine Measure.restrict_mono_ae ?_
  have h : ∀ c : ℝ, ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ c := fun c => by
    rw [ae_iff]
    simpa using null_line c
  filter_upwards [h a, h b] with y ha hb
  intro hp
  exact ⟨lt_of_le_of_ne hp.2.2.1 (Ne.symm ha), lt_of_le_of_ne hp.2.2.2 hb⟩

/-! ### Jets of a product with a matrix coefficient -/

theorem vec_jet {U P : Set PlaneCoord} (hU : IsOpen U)
    (hP : volume.restrict P ≤ volume.restrict U) {m : ℕ} (hm : 1 ≤ m)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ∀ i j, SmoothOnAll U (fun x => M x i j))
    {B : PlaneCoord → ℝ} (hB : ∀ x ∈ U, 0 ≤ B x)
    (hMb : ∀ i j, ∀ n ≤ m, ∀ x ∈ U, ‖iteratedFDeriv ℝ n (fun y => M y i j) x‖ ≤ B x)
    {K : ℝ} (hK : 0 ≤ K) (hBK : ∀ x ∈ U, B x ≤ K)
    {g : PlaneCoord → ι → ℝ} {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ j, IsWordJet U m (fun x => g x j) (G j))
    (hGm : ∀ j, ∀ cd ∈ chartMultiIndices m, Memℒp (G j cd) 2 (volume.restrict P)) :
    ∃ H : ι → ℕ × ℕ → PlaneCoord → ℝ,
      (∀ i, IsWordJet U m (fun x => (M x *ᵥ g x) i) (H i)) ∧
      (∀ i, ∀ ab ∈ chartMultiIndices m, Memℒp (H i ab) 2 (volume.restrict P)) ∧
      ∀ i, ∀ ab ∈ chartMultiIndices m, ∀ᵐ x ∂volume.restrict P,
        |H i ab x| ≤ ∑ j, ∑ cd ∈ chartMultiIndices m, 2 ^ m * B x * |G j cd x| := by
  have h : ∀ i j, IsWordJet U m (fun x => M x i j * g x j)
      (fun ab => evalTerms (termsXY (fun x => M x i j) ab.2 ab.1) (G j)) ∧
      ∀ ab ∈ chartMultiIndices m,
        Memℒp (evalTerms (termsXY (fun x => M x i j) ab.2 ab.1) (G j)) 2
          (volume.restrict P) := by
    intro i j
    refine mul_memLp (w := fun _ => (1 : ℝ)) hU hP hm (hM i j) hK (fun n hn x hx => ?_)
      (fun _ _ => zero_le_one) (hG j) (fun cd hcd => ?_)
    · rw [mul_one]
      exact (hMb i j n hn x hx).trans (hBK x hx)
    · simp only [one_mul]
      exact (hGm j cd hcd).norm
  refine ⟨fun i ab x => ∑ j, evalTerms (termsXY (fun y => M y i j) ab.2 ab.1) (G j) x,
    fun i => ?_, fun i ab hab => ?_, fun i ab hab => ?_⟩
  · exact IsWordJet.sum hU Finset.univ (fun j x => M x i j * g x j) _ fun j _ => (h i j).1
  · exact memℒp_finset_sum Finset.univ fun j _ => (h i j).2 ab hab
  · filter_upwards [ae_mono hP (ae_restrict_mem hU.measurableSet)] with x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have e := eval_le hU (hM i j) (mem_idx.1 hab) hx (hB x hx) (G := G j)
      (fun _ n hn => hMb i j n hn x hx)
    rwa [Finset.mul_sum] at e

/-- A matrix coefficient with derivatives bounded on an open chart set is bounded on
`W^{m,2}`. -/
theorem chart_matrix_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (hm : 1 ≤ m)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ∀ i j, SmoothOnAll U (fun x => M x i j))
    {K : ℝ} (hK : 0 ≤ K)
    (hMb : ∀ i j, ∀ n ≤ m, ∀ x ∈ U, ‖iteratedFDeriv ℝ n (fun y => M y i j) x‖ ≤ K)
    {g : PlaneCoord → ι → ℝ} (hg : IsChartSobolevVec U m 2 g) :
    chartSobolevNormVec U m 2 (fun x => M x *ᵥ g x) ≤
      (Fintype.card ι * ((chartMultiIndices m).card *
        ((chartMultiIndices m).card * (2 ^ m * K)))) * chartSobolevNormVec U m 2 g := by
  have hg' : ∀ j, IsChartSobolev U m 2 (fun x => g x j) := hg
  choose G hG using hg'
  have hJ : ∀ j, IsWordJet U m (fun x => g x j) (G j) := fun j ab hab => (hG j ab hab).1
  have hGm : ∀ j, ∀ cd ∈ chartMultiIndices m, Memℒp (G j cd) 2 (volume.restrict U) :=
    fun j cd h => (hG j cd h).2
  obtain ⟨H, h1, h2, h3⟩ := vec_jet hU le_rfl hm hM (B := fun _ => K) (fun _ _ => hK) hMb hK
    (fun _ _ => le_rfl) hJ hGm
  have hN : ∀ j, ∀ cd ∈ chartMultiIndices m, (eLpNorm (G j cd) 2 (volume.restrict U)).toReal ≤
      chartSobolevNorm U m 2 (fun x => g x j) :=
    fun j cd h => (le_cnorm hU ⟨G j, hG j⟩ (hJ j) h).2
  have hH : ∀ i, ∀ ab ∈ chartMultiIndices m, (eLpNorm (H i ab) 2 (volume.restrict U)).toReal ≤
      (chartMultiIndices m).card * (2 ^ m * K) * chartSobolevNormVec U m 2 g := by
    intro i ab hab
    refine (toReal_eLpNorm_le_sum (Finset.univ ×ˢ chartMultiIndices m)
      (G := fun p : ι × (ℕ × ℕ) => G p.1 p.2) (c := fun _ => 2 ^ m * K)
      (fun _ _ => by positivity) (fun p hp => hGm _ _ (Finset.mem_product.1 hp).2) ?_).trans ?_
    · filter_upwards [h3 i ab hab] with x hx
      rwa [Finset.sum_product]
    · rw [Finset.sum_product]
      unfold chartSobolevNormVec
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      refine (Finset.sum_le_sum fun cd hcd =>
        mul_le_mul_of_nonneg_left (hN j cd hcd) (by positivity)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
  have hrow : ∀ i, chartSobolevNorm U m 2 (fun x => (M x *ᵥ g x) i) ≤
      (chartMultiIndices m).card *
        ((chartMultiIndices m).card * (2 ^ m * K) * chartSobolevNormVec U m 2 g) := by
    intro i
    refine (cnorm_le_sum hU (G := H i) fun ab hab => ⟨h1 i ab hab, h2 i ab hab⟩).trans ?_
    refine (Finset.sum_le_sum (hH i)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The tail estimate: a coefficient whose derivatives are bounded by `K e^{-μ d}` is controlled
by the norm of a finite piece of the end plus `e^{-μ b}` times the norm of the whole end. -/
theorem tail_le {r s : CylinderRegion}
    (hr : volume.restrict r.period ≤ volume.restrict r.strip)
    (hs : volume.restrict s.period ≤ volume.restrict s.strip) (hsr : s.strip ⊆ r.strip)
    (hsp : s.period ⊆ r.period) {b : ℝ}
    (hsb : ∀ x ∈ r.period, r.distance x < b → x ∈ s.period)
    {m : ℕ} (hm : 1 ≤ m) {M : PlaneCoord → Matrix ι ι ℝ}
    (hM : ∀ i j, SmoothOnAll r.strip (fun x => M x i j)) {K μ : ℝ} (hK : 0 ≤ K) (hμ : 0 ≤ μ)
    (hd : ∀ x ∈ r.strip, 0 ≤ r.distance x)
    (hMb : ∀ i j, ∀ n ≤ m, ∀ x ∈ r.strip,
      ‖iteratedFDeriv ℝ n (fun y => M y i j) x‖ ≤ K * Real.exp (-μ * r.distance x))
    {g : PlaneCoord → ι → ℝ} (hg : ∀ j, ∃ G, HasEndWeakJet r m (fun x => g x j) G) :
    endSobolevNormVec r m (fun x => M x *ᵥ g x) ≤
      (Fintype.card ι * ((chartMultiIndices m).card *
        ((chartMultiIndices m).card * (2 ^ m * K)))) *
        (endSobolevNormVec s m g + Real.exp (-μ * b) * endSobolevNormVec r m g) := by
  choose G hG using hg
  have hU := r.isOpen_strip
  have hGm : ∀ j, ∀ cd ∈ chartMultiIndices m, Memℒp (G j cd) 2 (volume.restrict r.period) :=
    fun j cd h => region_memLp hr hm (hG j) h
  have hsG : ∀ j, HasEndWeakJet s m (fun x => g x j) (G j) := by
    intro j ab hab
    refine ⟨word_restrict hU s.isOpen_strip hsr _ _ _ (hG j ab hab).1, ?_⟩
    exact lt_of_le_of_lt (lintegral_mono_set hsp) (hG j ab hab).2
  obtain ⟨H, h1, h2, h3⟩ := vec_jet hU hr hm hM
    (B := fun x => K * Real.exp (-μ * r.distance x))
    (fun x _ => mul_nonneg hK (Real.exp_pos _).le) hMb hK (fun x hx => by
      refine mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg hμ (hd x hx)
      linarith) (fun j ab hab => (hG j ab hab).1) hGm
  set T : Set PlaneCoord := {x | r.distance x < b} with hT
  have hTm : MeasurableSet T :=
    (isOpen_lt r.continuous_distance continuous_const).measurableSet
  have hTG : ∀ j, ∀ cd ∈ chartMultiIndices m,
      (eLpNorm (T.indicator (G j cd)) 2 (volume.restrict r.period)).toReal ≤
        endSobolevNorm s m (fun x => g x j) := by
    intro j cd hcd
    have hle : eLpNorm (T.indicator (G j cd)) 2 (volume.restrict r.period) ≤
        eLpNorm (G j cd) 2 (volume.restrict s.period) := by
      rw [eLpNorm_indicator_eq_restrict hTm, Measure.restrict_restrict hTm]
      exact eLpNorm_mono_measure _
        (Measure.restrict_mono (fun x hx => hsb x hx.2 hx.1) le_rfl)
    refine (ENNReal.toReal_mono (region_memLp hs hm (hsG j) hcd).eLpNorm_ne_top hle).trans ?_
    exact (region_jet_norm hs hm (hsG j)).1 cd hcd
  have hrG : ∀ j, ∀ cd ∈ chartMultiIndices m,
      (eLpNorm (G j cd) 2 (volume.restrict r.period)).toReal ≤
        endSobolevNorm r m (fun x => g x j) :=
    fun j cd hcd => (region_jet_norm hr hm (hG j)).1 cd hcd
  set Vs := endSobolevNormVec s m g with hVs
  set Vr := endSobolevNormVec r m g with hVr
  set q := Real.exp (-μ * b) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hH : ∀ i, ∀ ab ∈ chartMultiIndices m,
      (eLpNorm (H i ab) 2 (volume.restrict r.period)).toReal ≤
        (chartMultiIndices m).card * (2 ^ m * K) * (Vs + q * Vr) := by
    intro i ab hab
    set S : Finset ((ι × (ℕ × ℕ)) ⊕ (ι × (ℕ × ℕ))) :=
      (Finset.univ ×ˢ chartMultiIndices m).disjSum (Finset.univ ×ˢ chartMultiIndices m) with hS
    refine (toReal_eLpNorm_le_sum S
      (G := Sum.elim (fun p => T.indicator (G p.1 p.2)) (fun p => G p.1 p.2))
      (c := Sum.elim (fun _ => 2 ^ m * K) (fun _ => 2 ^ m * K * q))
      (fun t _ => ?_) (fun t ht => ?_) ?_).trans ?_
    · rcases t with p | p
      · show (0 : ℝ) ≤ 2 ^ m * K
        positivity
      · show (0 : ℝ) ≤ 2 ^ m * K * q
        positivity
    · rcases t with p | p
      · rw [hS, Finset.inl_mem_disjSum, Finset.mem_product] at ht
        exact (hGm _ _ ht.2).indicator hTm
      · rw [hS, Finset.inr_mem_disjSum, Finset.mem_product] at ht
        exact hGm _ _ ht.2
    · filter_upwards [h3 i ab hab, ae_mono hr (ae_restrict_mem hU.measurableSet)] with x hx hxs
      refine hx.trans ?_
      rw [hS, Finset.sum_disj_sum, Finset.sum_product, Finset.sum_product,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun cd _ => ?_
      show 2 ^ m * (K * Real.exp (-μ * r.distance x)) * |G j cd x| ≤
        2 ^ m * K * |T.indicator (G j cd) x| + 2 ^ m * K * q * |G j cd x|
      have h0 : (0 : ℝ) ≤ 2 ^ m * K * |G j cd x| := by positivity
      have e0 : 2 ^ m * (K * Real.exp (-μ * r.distance x)) * |G j cd x| =
          (2 ^ m * K * |G j cd x|) * Real.exp (-μ * r.distance x) := by ring
      have e1 : 2 ^ m * K * q * |G j cd x| = (2 ^ m * K * |G j cd x|) * q := by ring
      rw [e0, e1]
      by_cases hxT : x ∈ T
      · rw [indicator_of_mem hxT]
        have h4 : Real.exp (-μ * r.distance x) ≤ 1 := by
          refine Real.exp_le_one_iff.2 ?_
          have := mul_nonneg hμ (hd x hxs)
          linarith
        exact (mul_le_of_le_one_right h0 h4).trans
          (le_add_of_nonneg_right (mul_nonneg h0 hq0))
      · rw [indicator_of_not_mem hxT, abs_zero, mul_zero, zero_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0
        have h5 : b ≤ r.distance x := not_lt.1 hxT
        have := mul_le_mul_of_nonneg_left h5 hμ
        linarith
    · rw [hS, Finset.sum_disj_sum, Finset.sum_product, Finset.sum_product, hVs, hVr]
      unfold endSobolevNormVec
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
      · refine (Finset.sum_le_sum fun cd hcd =>
          mul_le_mul_of_nonneg_left (hTG j cd hcd)
            (show (0 : ℝ) ≤ 2 ^ m * K by positivity)).trans_eq ?_
        show ∑ _cd ∈ chartMultiIndices m, 2 ^ m * K * endSobolevNorm s m (fun x => g x j) = _
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      · refine (Finset.sum_le_sum fun cd hcd =>
          mul_le_mul_of_nonneg_left (hrG j cd hcd)
            (show (0 : ℝ) ≤ 2 ^ m * K * q by positivity)).trans_eq ?_
        show ∑ _cd ∈ chartMultiIndices m, 2 ^ m * K * q * endSobolevNorm r m (fun x => g x j) = _
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hrow : ∀ i, endSobolevNorm r m (fun x => (M x *ᵥ g x) i) ≤
      (chartMultiIndices m).card * ((chartMultiIndices m).card * (2 ^ m * K) * (Vs + q * Vr)) := by
    intro i
    have hHj : HasEndWeakJet r m (fun x => (M x *ᵥ g x) i) (H i) := fun ab hab =>
      ⟨h1 i ab hab, lintegral_sq_lt_top (h2 i ab hab)⟩
    refine (region_jet_norm hr hm hHj).2.trans ?_
    refine (Finset.sum_le_sum (hH i)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### The radial cutoff of a bubble end -/

/-- Equal to one up to distance `R` and to zero beyond distance `R + 1`. -/
def cut (dir : EndDirection) (N R : ℝ) (y : PlaneCoord) : ℝ :=
  Real.smoothTransition (R + 1 - (dir.region N).distance y)

theorem cut_eq_one {dir : EndDirection} {N R : ℝ} {y : PlaneCoord}
    (h : (dir.region N).distance y ≤ R) : cut dir N R y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_decay (dir : EndDirection) (N R : ℝ) (k : ℕ) :
    SmoothOnAll (dir.region N).strip (cut dir N R) ∧
    (∀ (c : ℝ) (y : PlaneCoord), cut dir N R (y + c • planeDir 0) = cut dir N R y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ k, ∀ x ∈ (dir.region N).strip,
      ‖iteratedFDeriv ℝ m (cut dir N R) x‖ ≤ C * Real.exp (-1 * (dir.region N).distance x) := by
  obtain ⟨σ, hσ, hdist, hstrip, -, -⟩ := region_affine dir N
  have hcut : cut dir N R = fun y => Real.smoothTransition (R + 1 - σ * (y 1 - N)) := by
    funext y
    rw [cut, hdist]
  have h1c : ∀ n : ℕ, ContDiff ℝ n (fun y : PlaneCoord => y 1) := fun n =>
    contDiff_euclidean.1 contDiff_id 1
  have hsm : ∀ n : ℕ, ContDiff ℝ n (cut dir N R) := fun n => by
    rw [hcut]
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((h1c n).sub contDiff_const)))
  have htr : ∀ (c : ℝ) (y : PlaneCoord), cut dir N R (y + c • planeDir 0) = cut dir N R y := by
    intro c y
    have h1 : (y + c • planeDir 0) 1 = y 1 := by simp [planeDir]
    simp only [hcut, h1]
  refine ⟨fun n => (hsm n).contDiffOn, htr, ?_⟩
  set Ks : Set PlaneCoord := (fun t : ℝ => (!₂[0, N + σ * t] : PlaneCoord)) '' Icc 0 (R + 1)
    with hKs
  have hKc : IsCompact Ks := by
    refine isCompact_Icc.image ?_
    have h : Continuous fun t : ℝ => (![0, N + σ * t] : Fin 2 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_const.add (continuous_const.mul continuous_id)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp h
  have hb : ∀ m : ℕ, ∃ C : ℝ, ∀ x ∈ Ks, ‖iteratedFDeriv ℝ m (cut dir N R) x‖ ≤ C := fun m =>
    hKc.exists_bound_of_continuousOn
      ((hsm m).continuous_iteratedFDeriv le_rfl).continuousOn
  choose C hC using hb
  refine ⟨(∑ m ∈ Finset.range (k + 1), |C m|) * Real.exp (R + 1),
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.exp_pos _).le,
    fun m hm x hx => ?_⟩
  have hx0 : 0 < σ * (x 1 - N) := by
    rw [hstrip] at hx
    exact hx
  have hS : 0 ≤ ∑ m ∈ Finset.range (k + 1), |C m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [hdist, mul_assoc, ← Real.exp_add]
  by_cases h : σ * (x 1 - N) ≤ R + 1
  · have e1 : iteratedFDeriv ℝ m (cut dir N R) x =
        iteratedFDeriv ℝ m (cut dir N R) (x + (-(x 0)) • planeDir 0) := by
      have e2 : (fun z => cut dir N R (z + (-(x 0)) • planeDir 0)) = cut dir N R :=
        funext fun z => htr _ z
      conv_lhs => rw [← e2]
      rw [iteratedFDeriv_comp_add_right]
    have hmem : x + (-(x 0)) • planeDir 0 ∈ Ks := by
      refine ⟨σ * (x 1 - N), ⟨hx0.le, h⟩, ?_⟩
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      ext i
      fin_cases i
      · show (0 : ℝ) = (x + (-(x 0)) • planeDir 0) 0
        simp [planeDir]
      · show N + σ * (σ * (x 1 - N)) = (x + (-(x 0)) • planeDir 0) 1
        rw [← mul_assoc, hσ2]
        simp [planeDir]
    rw [e1]
    refine (hC m _ hmem).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega : m < k + 1))).trans
      (le_mul_of_one_le_right hS (Real.one_le_exp ?_))
    linarith
  · have hV : IsOpen {y : PlaneCoord | R + 1 < σ * (y 1 - N)} :=
      isOpen_lt continuous_const
        (continuous_const.mul ((h1c 0).continuous.sub continuous_const))
    have h0 : EqOn (cut dir N R) 0 {y : PlaneCoord | R + 1 < σ * (y 1 - N)} := by
      intro y hy
      have hy' : R + 1 < σ * (y 1 - N) := hy
      rw [cut, hdist, Pi.zero_apply]
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    have hxV : x ∈ {y : PlaneCoord | R + 1 < σ * (y 1 - N)} := not_le.1 h
    rw [← iteratedFDerivWithin_of_isOpen m hV hxV, iteratedFDerivWithin_congr h0 hxV m,
      iteratedFDerivWithin_of_isOpen m hV hxV]
    have h00 : (0 : PlaneCoord → ℝ) = fun _ => 0 := rfl
    simp only [h00, iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
    exact mul_nonneg hS (Real.exp_pos _).le

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary
