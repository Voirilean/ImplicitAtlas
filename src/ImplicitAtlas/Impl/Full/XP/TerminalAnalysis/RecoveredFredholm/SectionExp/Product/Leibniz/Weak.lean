import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Smooth
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Norm
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Convergence
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.WeakClosedGraph

/-!
# Weak derivatives of products (Pardon B.1.6)

The canonical multi-order weak derivative of `∏ i, g i` is the Leibniz jet of the factor jets.
Each one-step relation is checked on relatively compact open subsets, where the factors are
mollified, the classical Leibniz formula applies and the products converge in `Lᵖ`.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
  (mollifiedApproximants)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak extLocInt_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
  (wordDerivativeStep)

private theorem testIntegrals {U V : Set PlaneCoord} (h : V ⊆ U) (v : PlaneCoord)
    (f g φ : PlaneCoord → ℝ) (hφ : tsupport φ ⊆ V) :
    ((∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v) ∧
    ((∫ x in U, g x * φ x) = ∫ x in V, g x * φ x) := by
  have h1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := by
    intro x hx
    have : fderiv ℝ φ x = 0 := by
      by_contra hne
      exact hx (hφ (support_fderiv_subset ℝ hne))
    rw [this, ContinuousLinearMap.zero_apply, mul_zero]
  have h2 : ∀ x, x ∉ V → g x * φ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_nmem_tsupport (fun hc => hx (hφ hc)), mul_zero]
  constructor
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h1 x (fun hc => hx (h hc))),
      setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h2 x (fun hc => hx (h hc))),
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]

private theorem derivRestrict {U V : Set PlaneCoord} (h : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨hd.1.mono_set h, hd.2.1.mono_set h, fun φ hφ => ?_⟩
  have e := hd.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  obtain ⟨e1, e2⟩ := testIntegrals h v f g φ hφ.2.2
  rwa [e1, e2] at e

private theorem wordRestrict' {U V : Set PlaneCoord} (h : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord V w f g
  | [], f, g, hw => show f =ᵐ[volume.restrict V] g from ae_restrict_of_ae_restrict_of_subset h hw
  | v :: w, f, g, hw => by
    obtain ⟨k, hk, hd⟩ := hw
    exact ⟨k, wordRestrict' h w f k hk, derivRestrict h hd⟩

/-- A weak derivative relation is local on relatively compact open sets. -/
private theorem derivGlue {V : Set PlaneCoord} (hV : IsOpen V) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f V volume)
    (hg : LocallyIntegrableOn g V volume)
    (h : ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W V → chartWeakDeriv W v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨hf, hg, fun φ hφ => ?_⟩
  obtain ⟨W, hW, hK, hWV, hc⟩ := exists_open_between_and_isCompact_closure hφ.2.1 hV hφ.2.2
  have e := (h W hW ⟨hc, hWV⟩).2.2 φ ⟨hφ.1, hφ.2.1, hK⟩
  obtain ⟨e1, e2⟩ := testIntegrals (subset_closure.trans hWV) v f g φ hK
  rw [e1, e2]
  exact e

private theorem derivCongr {W : Set PlaneCoord} {v : PlaneCoord} {f f' g g' : PlaneCoord → ℝ}
    (h : chartWeakDeriv W v f g) (hf : f =ᵐ[volume.restrict W] f')
    (hg : g =ᵐ[volume.restrict W] g') : chartWeakDeriv W v f' g' := by
  refine ⟨extLocInt_congr h.1 hf, extLocInt_congr h.2.1 hg, fun φ hφ => ?_⟩
  have e1 : (∫ x in W, f' x * (fderiv ℝ φ x) v) = ∫ x in W, f x * (fderiv ℝ φ x) v :=
    integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
  have e2 : (∫ x in W, g' x * φ x) = ∫ x in W, g x * φ x :=
    integral_congr_ae (by filter_upwards [hg] with x hx; rw [hx])
  rw [e1, e2]
  exact h.2.2 φ hφ

private theorem toRealSmall {h : ℕ → ℝ≥0∞} (T : Tendsto h atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (h n).toReal < ε := by
  intro ε hε
  have T' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp T
  rw [ENNReal.zero_toReal] at T'
  exact eventually_atTop.1 (T'.eventually_lt_const hε)

/-- Triangle inequality for a list sum of differences. -/
private theorem listSub {ι : Type*} (μ : Measure PlaneCoord) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (a b : ι → PlaneCoord → ℝ) (c : ι → ℝ≥0∞) (L : List ι)
    (h : ∀ ω ∈ L, AEStronglyMeasurable (fun y => a ω y - b ω y) μ ∧
      eLpNorm (fun y => a ω y - b ω y) p μ ≤ c ω) :
    AEStronglyMeasurable (fun y => (L.map (fun ω => a ω y)).sum -
      (L.map (fun ω => b ω y)).sum) μ ∧
    eLpNorm (fun y => (L.map (fun ω => a ω y)).sum - (L.map (fun ω => b ω y)).sum) p μ ≤
      (L.map c).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, sub_self]
    refine ⟨aestronglyMeasurable_const, ?_⟩
    rw [eLpNorm_zero']
  | cons ω L ih =>
    have hω : ω ∈ ω :: L := List.mem_cons.2 (Or.inl rfl)
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨h3, h4⟩ := h ω hω
    have e : (fun y => ((ω :: L).map (fun ω => a ω y)).sum -
        ((ω :: L).map (fun ω => b ω y)).sum) =
        (fun y => a ω y - b ω y) + fun y => (L.map (fun ω => a ω y)).sum -
          (L.map (fun ω => b ω y)).sum := by
      funext y
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      ring
    rw [e, List.map_cons, List.sum_cons]
    exact ⟨h3.add h1, (eLpNorm_add_le h3 h1 hp).trans (add_le_add h4 h2)⟩

private theorem memIndex {ab : ℕ × ℕ} {k : ℕ} (h : ab.1 + ab.2 ≤ k) : ab ∈ chartMultiIndices k := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The Leibniz jet is the genuine weak derivative of the product. -/
theorem allocatedWeakDerivative (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (m : ℕ) (hm : 0 < m) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (s : Fin m → ℕ) (g : Fin m → PlaneCoord → ℝ) (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ))
    (hG : ∀ i : Fin m, HasChartWeakJet U (s i) p (g i) (G i)) (α : ℕ × ℕ)
    (hα : ∀ i : Fin m, α.1 + α.2 ≤ s i)
    (q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞) (hq : AllocatedHolder V m p G α q) :
    chartWeakDerivMulti V α (fun y => ∏ i, g i y) (multiLeibnizJet m G α) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := hp.1.le
  have hVU' : V ⊆ U := subset_closure.trans hVU.2
  have jetV : ∀ i : Fin m, HasChartWeakJet V (s i) p (g i) (G i) := fun i ab hab =>
    ⟨wordRestrict' hVU' _ _ _ (hG i ab hab).1,
      (hG i ab hab).2.mono_measure (Measure.restrict_mono hVU' le_rfl)⟩
  -- every factor index occurring below `α` is an index of the factor jet
  have hidx : ∀ γ : ℕ × ℕ, γ.1 ≤ α.1 → γ.2 ≤ α.2 → ∀ ω ∈ leibnizAllocations m γ.1 γ.2,
      (∑ i, (ω i).1) ≤ α.1 ∧ (∑ i, (ω i).2) ≤ α.2 ∧ ∀ i, ω i ∈ chartMultiIndices (s i) := by
    intro γ h1 h2 ω hω
    obtain ⟨ha, hb⟩ := (allocationFacts m γ.1 γ.2).2 ω hω
    refine ⟨ha.le.trans h1, hb.le.trans h2, fun i => memIndex ?_⟩
    have c1 : (ω i).1 ≤ ∑ j, (ω j).1 :=
      Finset.single_le_sum (f := fun j => (ω j).1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have c2 : (ω i).2 ≤ ∑ j, (ω j).2 :=
      Finset.single_le_sum (f := fun j => (ω j).2) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have := hα i
    omega
  have Jmem : ∀ γ : ℕ × ℕ, γ.1 ≤ α.1 → γ.2 ≤ α.2 →
      Memℒp (multiLeibnizJet m G γ) p (volume.restrict V) := fun γ h1 h2 =>
    (allocatedJetNorm V m p hp G γ q (fun ω a b => hq ω (a.trans h1) (b.trans h2))).1
  have step : ∀ (d : Fin 2) (β β' : ℕ × ℕ), β.1 ≤ α.1 → β.2 ≤ α.2 → β'.1 ≤ α.1 → β'.2 ≤ α.2 →
      chartDirectionWord β' = planeDir d :: chartDirectionWord β →
      chartWeakDeriv V (planeDir d) (multiLeibnizJet m G β) (multiLeibnizJet m G β') := by
    intro d β β' hb1 hb2 hb1' hb2' hword
    refine derivGlue hV
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((Jmem β hb1 hb2).locallyIntegrable hp1))
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Jmem β' hb1' hb2').locallyIntegrable hp1)) fun W hW hWV => ?_
    have hWV' : W ⊆ V := subset_closure.trans hWV.2
    have hμ : volume.restrict W ≤ volume.restrict V := Measure.restrict_mono hWV' le_rfl
    haveI : IsFiniteMeasure (volume.restrict W) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hWV.1.measure_lt_top⟩
    choose ε₀ hε₀ happ using fun i =>
      mollifiedApproximants V W hV hW hWV (s i) p hp (g i) (G i) (jetV i)
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    set ε₁ : ℝ := Finset.univ.inf' hne ε₀ with hε₁def
    have hε₁ : 0 < ε₁ := (Finset.lt_inf'_iff hne).2 fun i _ => hε₀ i
    set ε : ℕ → ℝ := fun n => ε₁ / ((n + 2 : ℕ) : ℝ) with hεdef
    have hεpos : ∀ n, 0 < ε n := fun n => div_pos hε₁ (by positivity)
    have hεmem : ∀ n i, ε n ∈ Set.Ioo 0 (ε₀ i) := by
      intro n i
      refine ⟨hεpos n, lt_of_lt_of_le (div_lt_self hε₁ ?_) (Finset.inf'_le _ (Finset.mem_univ i))⟩
      exact_mod_cast (by omega : 1 < n + 2)
    have hεt : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_add_atTop_iff_nat 2).2
        (tendsto_const_div_atTop_nhds_zero_nat ε₁), Eventually.of_forall hεpos⟩
    set u : ℕ → Fin m → PlaneCoord → ℝ := fun n i => mollify V (ε n) (g i) with hudef
    have hu : ∀ n i (k : ℕ), ContDiff ℝ k (u n i) := fun n i => (happ i (ε n) (hεmem n i)).1
    have hprod : ∀ n (k : ℕ), ContDiff ℝ k (fun y => ∏ i, u n i y) := fun n k =>
      contDiff_prod fun i _ => hu n i k
    set F : ℕ → ℕ × ℕ → PlaneCoord → ℝ :=
      fun n γ => chartWordDeriv (chartDirectionWord γ) (fun y => ∏ i, u n i y) with hFdef
    have hF1 : ∀ n γ, ContDiff ℝ 1 (F n γ) := fun n γ =>
      (wordDerivativeStep _ (hprod n) γ.1 γ.2).1
    have hΦ : ∀ n i (γ : ℕ × ℕ), Continuous (chartWordDeriv (chartDirectionWord γ) (u n i)) :=
      fun n i γ => (wordDerivativeStep _ (hu n i) γ.1 γ.2).1.continuous
    have Fmem : ∀ n γ, Memℒp (F n γ) p (volume.restrict W) := by
      intro n γ
      obtain ⟨C, hC⟩ := hWV.1.exists_bound_of_continuousOn (hF1 n γ).continuous.continuousOn
      exact Memℒp.of_bound (hF1 n γ).continuous.aestronglyMeasurable C
        (ae_restrict_of_forall_mem hW.measurableSet fun x hx => hC x (subset_closure hx))
    have conv : ∀ γ : ℕ × ℕ, γ.1 ≤ α.1 → γ.2 ≤ α.2 →
        Tendsto (fun n => eLpNorm (fun y => F n γ y - multiLeibnizJet m G γ y) p
          (volume.restrict W)) atTop (𝓝 0) := by
      intro γ h1 h2
      set c : ℕ → (Fin m → ℕ × ℕ) → ℝ≥0∞ := fun n ω =>
        eLpNorm (fun y => (∏ i, mollify V (ε n) (G i (ω i)) y) - ∏ i, G i (ω i) y) p
          (volume.restrict V) with hcdef
      have hc : Tendsto (fun n => ((leibnizAllocations m γ.1 γ.2).map (fun ω => c n ω)).sum)
          atTop (𝓝 0) := by
        have h := tendsto_list_sum (f := fun (ω : Fin m → ℕ × ℕ) (n : ℕ) => c n ω)
          (x := atTop) (a := fun _ => (0 : ℝ≥0∞)) (leibnizAllocations m γ.1 γ.2) (fun ω hω => by
            obtain ⟨s1, s2, smem⟩ := hidx γ h1 h2 ω hω
            obtain ⟨q1, q2, q3⟩ := hq ω s1 s2
            exact (mollifiedProductTendsto V hV m p hp (q ω) q1 q2 (fun i => G i (ω i))
              (fun i => (jetV i (ω i) (smem i)).2) q3).comp hεt)
        have z : ((leibnizAllocations m γ.1 γ.2).map (fun _ => (0 : ℝ≥0∞))).sum = 0 := by
          simp
        rwa [z] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ => bot_le) fun n => ?_
      have hL : F n γ = fun y => ((leibnizAllocations m γ.1 γ.2).map (fun ω =>
          ∏ i, chartWordDeriv (chartDirectionWord (ω i)) (u n i) y)).sum :=
        smoothLeibniz m (u n) (hu n) γ
      have hJ : multiLeibnizJet m G γ = fun y =>
          ((leibnizAllocations m γ.1 γ.2).map (fun ω => ∏ i, G i (ω i) y)).sum := rfl
      rw [hL, hJ]
      refine (listSub (volume.restrict W) p hp1
        (fun (ω : Fin m → ℕ × ℕ) (y : PlaneCoord) =>
          ∏ i, chartWordDeriv (chartDirectionWord (ω i)) (u n i) y)
        (fun (ω : Fin m → ℕ × ℕ) (y : PlaneCoord) => ∏ i, G i (ω i) y)
        (c n) (leibnizAllocations m γ.1 γ.2) fun ω hω => ?_).2
      obtain ⟨s1, s2, smem⟩ := hidx γ h1 h2 ω hω
      constructor
      · have m1 : Continuous (fun y => ∏ i, chartWordDeriv (chartDirectionWord (ω i)) (u n i) y) :=
          continuous_finset_prod _ fun i _ => hΦ n i (ω i)
        have m2 := Finset.aestronglyMeasurable_prod (Finset.univ : Finset (Fin m))
          (f := fun i => G i (ω i)) (μ := volume.restrict W)
          (fun i _ => (jetV i (ω i) (smem i)).2.aestronglyMeasurable.mono_measure hμ)
        exact m1.aestronglyMeasurable.sub m2
      · have e : (fun y => (∏ i, chartWordDeriv (chartDirectionWord (ω i)) (u n i) y) -
            ∏ i, G i (ω i) y) =ᵐ[volume.restrict W]
            fun y => (∏ i, mollify V (ε n) (G i (ω i)) y) - ∏ i, G i (ω i) y := by
          refine ae_restrict_of_forall_mem hW.measurableSet fun y hy => ?_
          have : ∀ i, chartWordDeriv (chartDirectionWord (ω i)) (u n i) y =
              mollify V (ε n) (G i (ω i)) y := fun i =>
            (happ i (ε n) (hεmem n i)).2.1 (ω i) (smem i) y hy
          simp only [this]
        rw [eLpNorm_congr_ae e]
        exact eLpNorm_mono_measure _ hμ
    have JW : ∀ γ : ℕ × ℕ, γ.1 ≤ α.1 → γ.2 ≤ α.2 →
        Memℒp (multiLeibnizJet m G γ) p (volume.restrict W) := fun γ h1 h2 =>
      (Jmem γ h1 h2).mono_measure hμ
    have small : ∀ γ (h1 : γ.1 ≤ α.1) (h2 : γ.2 ≤ α.2), ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (eLpNorm (fun x => (Fmem n γ).toLp (F n γ) x - (JW γ h1 h2).toLp _ x) p
          (volume.restrict W)).toReal < δ := by
      intro γ h1 h2 δ hδ
      obtain ⟨N, hN⟩ := toRealSmall (conv γ h1 h2) δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have e : (fun x => (Fmem n γ).toLp (F n γ) x - (JW γ h1 h2).toLp _ x)
          =ᵐ[volume.restrict W] fun x => F n γ x - multiLeibnizJet m G γ x := by
        filter_upwards [(Fmem n γ).coeFn_toLp, (JW γ h1 h2).coeFn_toLp] with x a b
        rw [a, b]
      rw [eLpNorm_congr_ae e]
      exact hN n hn
    have hd : ∀ n, chartWeakDeriv W (planeDir d) ((Fmem n β).toLp (F n β))
        ((Fmem n β').toLp (F n β')) := by
      intro n
      have hF' : F n β' = fun x => fderiv ℝ (F n β) x (planeDir d) := by
        change chartWordDeriv (chartDirectionWord β') (fun y => ∏ i, u n i y) = _
        rw [hword]
        rfl
      have h := extClassical_weak (v := planeDir d) hW (hF1 n β).contDiffOn
      rw [← hF'] at h
      exact derivCongr h (Fmem n β).coeFn_toLp.symm (Fmem n β').coeFn_toLp.symm
    have lim := ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.weakDerivLimit W hW p hp (planeDir d)
      (fun n => (Fmem n β).toLp (F n β)) (fun n => (Fmem n β').toLp (F n β'))
      ((JW β hb1 hb2).toLp _) ((JW β' hb1' hb2').toLp _) (small β hb1 hb2) (small β' hb1' hb2') hd
    exact derivCongr lim (JW β hb1 hb2).coeFn_toLp (JW β' hb1' hb2').coeFn_toLp
  -- the base case
  have nil : chartDirectionWord (0, 0) = [] := by simp [chartDirectionWord]
  have base : (fun y => ∏ i, g i y) =ᵐ[volume.restrict V] multiLeibnizJet m G (0, 0) := by
    have h : ∀ i : Fin m, g i =ᵐ[volume.restrict V] G i (0, 0) := by
      intro i
      have hi := (jetV i (0, 0) (memIndex (by simp))).1
      unfold chartWeakDerivMulti at hi
      rw [nil] at hi
      exact hi
    have e : multiLeibnizJet m G (0, 0) = fun y => ∏ i, G i (0, 0) y := by
      funext y
      simp [multiLeibnizJet, leibnizAllocations, onesAllocations]
    rw [e]
    filter_upwards [ae_all_iff.2 h] with y hy
    exact Finset.prod_congr rfl fun i _ => hy i
  have wordb : ∀ b : ℕ, b ≤ α.2 → chartWeakDerivWord V (chartDirectionWord (0, b))
      (fun y => ∏ i, g i y) (multiLeibnizJet m G (0, b)) := by
    intro b
    induction b with
    | zero =>
      intro _
      rw [nil]
      exact base
    | succ b ih =>
      intro hb
      have hw : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      rw [hw]
      exact ⟨multiLeibnizJet m G (0, b), ih (by omega),
        step 1 (0, b) (0, b + 1) (Nat.zero_le _) (by show b ≤ α.2; omega) (Nat.zero_le _) hb hw⟩
  have worda : ∀ a : ℕ, a ≤ α.1 → chartWeakDerivWord V (chartDirectionWord (a, α.2))
      (fun y => ∏ i, g i y) (multiLeibnizJet m G (a, α.2)) := by
    intro a
    induction a with
    | zero =>
      intro _
      exact wordb α.2 le_rfl
    | succ a ih =>
      intro ha
      have hw : chartDirectionWord (a + 1, α.2) = planeDir 0 :: chartDirectionWord (a, α.2) := by
        simp [chartDirectionWord, List.replicate_succ]
      rw [hw]
      exact ⟨multiLeibnizJet m G (a, α.2), ih (by omega),
        step 0 (a, α.2) (a + 1, α.2) (by show a ≤ α.1; omega) le_rfl ha le_rfl hw⟩
  exact worda α.1 le_rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
