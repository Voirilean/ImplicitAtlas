import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic

/-!
# Interior regularity: the bootstrapping step (Pardon, arXiv:1309.2370v6, §C.11.2 p. 191)

If interior regularity of order `k - 1` holds for the local first order system on `U`, then it
holds in order `k ≥ 2`.  The solution is cut off to `w = χ u`, which has weak derivatives on all
of `U`; each derivative `∂_d w` is a weak solution of the differentiated system, whose right hand
side lies in `W^{k-2,2}`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (addJet smulJet)
open scoped ENNReal ContDiff Topology Manifold

/-! ### Test functions -/

theorem test_smooth {U : Set PlaneCoord} {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) :
    ContDiff ℝ ∞ φ :=
  contDiff_infty.mpr hφ.1

theorem testDir {U : Set PlaneCoord} {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ)
    (v : PlaneCoord) : IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ :=
    closure_minimal (fun x hx => support_fderiv_subset ℝ fun h => hx (by simp [h]))
      (isClosed_tsupport φ)
  refine ⟨fun m => ?_, hφ.2.1.fderiv_apply (𝕜 := ℝ) v, hsupp.trans hφ.2.2⟩
  exact ((hφ.1 (m + 1)).fderiv_right (m := (m : WithTop ℕ∞))
    (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- A coefficient smooth on `U` times a test function is a test function. -/
theorem testMul {U : Set PlaneCoord} (hU : IsOpen U) {a φ : PlaneCoord → ℝ}
    (ha : ∀ r : ℕ, ContDiffOn ℝ r a U) (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction U (fun x => a x * φ x) := by
  refine ⟨fun m => ?_, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact ((ha m).contDiffAt (hU.mem_nhds hx)).mul (hφ.1 m).contDiffAt
  · have h0 : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp fun h => hx (hφ.2.2 h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

theorem testSub {U : Set PlaneCoord} {f g : PlaneCoord → ℝ} (hf : IsChartTestFunction U f)
    (hg : IsChartTestFunction U g) : IsChartTestFunction U (fun x => f x - g x) := by
  have hs : Function.support (fun x => f x - g x) ⊆ tsupport f ∪ tsupport g := by
    intro x hx
    by_contra h
    rw [mem_union, not_or] at h
    apply hx
    show f x - g x = 0
    rw [image_eq_zero_of_nmem_tsupport h.1, image_eq_zero_of_nmem_tsupport h.2, sub_zero]
  refine ⟨fun m => (hf.1 m).sub (hg.1 m),
    HasCompactSupport.of_support_subset_isCompact (hf.2.1.union hg.2.1) hs, ?_⟩
  exact (closure_minimal hs ((isClosed_tsupport f).union (isClosed_tsupport g))).trans
    (union_subset hf.2.2 hg.2.2)

theorem smoothDeriv {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : ∀ r : ℕ, ContDiffOn ℝ r a U) (v : PlaneCoord) :
    ∀ r : ℕ, ContDiffOn ℝ r (fun x => fderiv ℝ a x v) U := fun r =>
  ((ha (r + 1)).fderiv_of_isOpen hU (m := (r : WithTop ℕ∞))
    (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const

theorem fderiv_comm {φ : PlaneCoord → ℝ} (hφ : ContDiff ℝ ∞ φ) (v w x : PlaneCoord) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (((contDiff_infty.mp hφ 2).fderiv_right (m := 1) (by norm_num)).differentiable
      le_rfl).differentiableAt
  have key : ∀ a b : PlaneCoord,
      fderiv ℝ (fun y => fderiv ℝ φ y a) x b = fderiv ℝ (fderiv ℝ φ) x b a := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  rw [key, key]
  exact ((contDiff_infty.mp hφ 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

/-! ### Weak derivatives -/

theorem deriv_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
    (h : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  obtain ⟨hf, hg, hid⟩ := hd
  refine ⟨hf.mono_set h, hg.mono_set h, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have e1 : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← e1, ← e2]
  exact hid φ hφU

theorem locInt_congr {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (h : f =ᵐ[volume.restrict U] f') :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  refine ⟨s ∩ U, inter_mem hs self_mem_nhdsWithin,
    (hint.mono_set inter_subset_left).congr_fun_ae ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_right h

theorem deriv_congr {U : Set PlaneCoord} {v : PlaneCoord} {f f' g g' : PlaneCoord → ℝ}
    (hd : chartWeakDeriv U v f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : chartWeakDeriv U v f' g' := by
  refine ⟨locInt_congr hd.1 hf, locInt_congr hd.2.1 hg, fun φ hφ => ?_⟩
  have e1 : (∫ x in U, f' x * (fderiv ℝ φ x) v) = ∫ x in U, f x * (fderiv ℝ φ x) v := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have e2 : (∫ x in U, g' x * φ x) = ∫ x in U, g x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [e1, e2]
  exact hd.2.2 φ hφ

/-- Weak derivatives commute. -/
theorem deriv_comm {U : Set PlaneCoord} {v w : PlaneCoord} {h hv hw k : PlaneCoord → ℝ}
    (h1 : chartWeakDeriv U v h hv) (h2 : chartWeakDeriv U w h hw)
    (h3 : chartWeakDeriv U v hw k) : chartWeakDeriv U w hv k := by
  refine ⟨h1.2.1, h3.2.1, fun φ hφ => ?_⟩
  have a := h1.2.2 _ (testDir hφ w)
  have b := h2.2.2 _ (testDir hφ v)
  have c := h3.2.2 φ hφ
  have e : (∫ x in U, h x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
      ∫ x in U, h x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
    refine congrArg _ (funext fun x => ?_)
    rw [fderiv_comm (test_smooth hφ)]
  linarith

theorem word_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord V w f g
  | [], f, g, hw => show f =ᵐ[volume.restrict V] g from ae_restrict_of_ae_restrict_of_subset h hw
  | _ :: w, f, _, ⟨k, hk, hd⟩ =>
    ⟨k, word_restrict hV hU h w f k hk, deriv_restrict hV hU h hd⟩

theorem word_unique {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (l : List PlaneCoord) (f g g' : PlaneCoord → ℝ), chartWeakDerivWord U l f g →
      chartWeakDerivWord U l f g' → g =ᵐ[volume.restrict U] g'
  | [], _, _, _, h, h' => h.symm.trans h'
  | _ :: l, f, _, _, ⟨k, hk, hd⟩, ⟨k', hk', hd'⟩ =>
    chartWeakDeriv.ae_unique hU hd
      (deriv_congr hd' (word_unique hU l f k' k hk' hk) EventuallyEq.rfl)

/-- A derivative applied first is appended at the end of the word. -/
theorem word_snoc {U : Set PlaneCoord} {v : PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hd : chartWeakDeriv U v f f') :
    ∀ (l : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord U l f' g →
      chartWeakDerivWord U (l ++ [v]) f g
  | [], _, h => ⟨f, EventuallyEq.rfl, deriv_congr hd EventuallyEq.rfl h⟩
  | _ :: l, _, ⟨k, hk, hd'⟩ => ⟨k, word_snoc hd l k hk, hd'⟩

/-! ### Sobolev spaces -/

theorem hp2 : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩

theorem indices_mem {a b k : ℕ} : (a, b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

theorem sob_mono {U : Set PlaneCoord} {m k : ℕ} {p : ℝ≥0∞} (h : m ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) : IsChartSobolev U m p f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ⟨a, b⟩ hab => hG (a, b) (indices_mem.mpr ((indices_mem.mp hab).trans h))⟩

theorem sob_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) {k : ℕ}
    {p : ℝ≥0∞} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) : IsChartSobolev V k p f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨word_restrict hV hU h _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono h le_rfl)⟩⟩

theorem sob_add {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun x => f x + g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨_, addJet U hU k 2 hp2 f g F G hF hG⟩

/-- The weak derivative in a coordinate direction of a `W^{m+1,2}` function lies in `W^{m,2}`. -/
theorem sob_deriv {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (d : Fin 2) {f : PlaneCoord → ℝ}
    (h : IsChartSobolev U (m + 1) 2 f) :
    ∃ g, chartWeakDeriv U (planeDir d) f g ∧ IsChartSobolev U m 2 g := by
  obtain ⟨G, hG⟩ := h
  have word : ∀ a b, a + b ≤ m + 1 →
      chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f
        (G (a, b)) := fun a b hab => (hG (a, b) (indices_mem.mpr hab)).1
  have lp : ∀ a b, a + b ≤ m + 1 → Memℒp (G (a, b)) 2 (volume.restrict U) :=
    fun a b hab => (hG (a, b) (indices_mem.mpr hab)).2
  -- consequences of the jet
  have step1 : ∀ b, b + 1 ≤ m + 1 → ∃ h, chartWeakDerivWord U (List.replicate b (planeDir 1)) f h ∧
      chartWeakDeriv U (planeDir 1) h (G (0, b + 1)) := fun b hb => by
    have := word 0 (b + 1) (by omega)
    simpa only [List.replicate_zero, List.nil_append, List.replicate_succ, chartWeakDerivWord]
      using this
  have step0 : ∀ a b, a + 1 + b ≤ m + 1 →
      ∃ h, chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f h ∧
        chartWeakDeriv U (planeDir 0) h (G (a + 1, b)) := fun a b hab => by
    have := word (a + 1) b hab
    simpa only [List.replicate_succ, List.cons_append, chartWeakDerivWord] using this
  have first : ∀ d : Fin 2, ∀ g : ℕ × ℕ, (List.replicate g.1 (planeDir 0) ++
      List.replicate g.2 (planeDir 1) : List PlaneCoord) = [planeDir d] → g.1 + g.2 ≤ m + 1 →
      chartWeakDeriv U (planeDir d) f (G g) := fun d g e hg => by
    have := word g.1 g.2 hg
    rw [e] at this
    obtain ⟨k, hk, hd⟩ := this
    exact deriv_congr hd (EventuallyEq.symm hk) EventuallyEq.rfl
  -- `d_a G(a,b) = G(a+1,b)`
  have up0 : ∀ a b, a + 1 + b ≤ m + 1 →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := fun a b hab => by
    obtain ⟨h, hw, hd⟩ := step0 a b hab
    exact deriv_congr hd (word_unique hU _ _ _ _ hw (word a b (by omega))) EventuallyEq.rfl
  fin_cases d
  · have hg : chartWeakDeriv U (planeDir 0) f (G (1, 0)) := first 0 (1, 0) rfl (by omega)
    refine ⟨G (1, 0), hg, fun ab => G (ab.1 + 1, ab.2), fun ⟨a, b⟩ hab => ?_⟩
    rw [indices_mem] at hab
    refine ⟨?_, lp _ _ (by omega)⟩
    have base : ∀ b, b ≤ m →
        chartWeakDerivWord U (List.replicate b (planeDir 1)) (G (1, 0)) (G (1, b)) := by
      intro b
      induction b with
      | zero => intro _; exact EventuallyEq.rfl
      | succ b ih =>
        intro hb
        rw [List.replicate_succ]
        refine ⟨G (1, b), ih (by omega), ?_⟩
        obtain ⟨h0, hw0, hd0⟩ := step0 0 b (by omega)
        obtain ⟨h1, hw1, hd1⟩ := step0 0 (b + 1) (by omega)
        simp only [List.replicate_zero, List.nil_append] at hw0 hw1
        rw [List.replicate_succ] at hw1
        obtain ⟨h', hw', hd'⟩ := hw1
        have e1 : chartWeakDeriv U (planeDir 1) h0 h1 :=
          deriv_congr hd' (word_unique hU _ _ _ _ hw' hw0) EventuallyEq.rfl
        exact deriv_comm hd0 e1 hd1
    have all : ∀ a, a + b ≤ m → chartWeakDerivWord U
        (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) (G (1, 0))
          (G (a + 1, b)) := by
      intro a
      induction a with
      | zero =>
        intro h
        simpa only [List.replicate_zero, List.nil_append] using base b (by omega)
      | succ a ih =>
        intro h
        rw [List.replicate_succ, List.cons_append]
        exact ⟨G (a + 1, b), ih (by omega), up0 (a + 1) b (by omega)⟩
    exact all a hab
  · have hg : chartWeakDeriv U (planeDir 1) f (G (0, 1)) := first 1 (0, 1) rfl (by omega)
    refine ⟨G (0, 1), hg, fun ab => G (ab.1, ab.2 + 1), fun ⟨a, b⟩ hab => ?_⟩
    rw [indices_mem] at hab
    refine ⟨?_, lp _ _ (by omega)⟩
    have base : ∀ b, b ≤ m →
        chartWeakDerivWord U (List.replicate b (planeDir 1)) (G (0, 1)) (G (0, b + 1)) := by
      intro b
      induction b with
      | zero => intro _; exact EventuallyEq.rfl
      | succ b ih =>
        intro hb
        rw [List.replicate_succ]
        refine ⟨G (0, b + 1), ih (by omega), ?_⟩
        obtain ⟨h1, hw1, hd1⟩ := step1 (b + 1) (by omega)
        exact deriv_congr hd1 (word_unique hU _ _ _ _ hw1
          (by simpa only [List.replicate_zero, List.nil_append] using word 0 (b + 1) (by omega)))
          EventuallyEq.rfl
    have all : ∀ a, a + b ≤ m → chartWeakDerivWord U
        (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) (G (0, 1))
          (G (a, b + 1)) := by
      intro a
      induction a with
      | zero =>
        intro h
        simpa only [List.replicate_zero, List.nil_append] using base b (by omega)
      | succ a ih =>
        intro h
        rw [List.replicate_succ, List.cons_append]
        exact ⟨G (a, b + 1), ih (by omega), up0 a (b + 1) (by omega)⟩
    exact all a hab

/-! ### Cutoffs and extension by zero -/

theorem exists_cutoff {K O : Set PlaneCoord} (hK : IsCompact K) (hO : IsOpen O) (h : K ⊆ O) :
    ∃ χ : PlaneCoord → ℝ, IsChartTestFunction O χ ∧
      ∃ W : Set PlaneCoord, IsOpen W ∧ K ⊆ W ∧ EqOn χ 1 W := by
  obtain ⟨W, hW, hKW, hWO, hWc⟩ := exists_open_between_and_isCompact_closure hK hO h
  obtain ⟨W', hW', hWW', hW'O, hW'c⟩ := exists_open_between_and_isCompact_closure hWc hO hWO
  obtain ⟨f, hf0, hf1, -⟩ := exists_smooth_zero_one_of_isClosed (𝓘(ℝ, PlaneCoord))
    hW'.isClosed_compl (isClosed_closure (s := W))
    (disjoint_left.mpr fun x hx hx' => hx (hWW' hx'))
  have hsupp : Function.support f ⊆ W' := fun x hx => by
    by_contra h'
    exact hx (hf0 h')
  have hts : tsupport f ⊆ closure W' := closure_mono hsupp
  have hsm : ContDiff ℝ ∞ (f : PlaneCoord → ℝ) := f.contMDiff.contDiff
  exact ⟨f, ⟨fun m => hsm.of_le (by exact_mod_cast le_top),
    HasCompactSupport.of_support_subset_isCompact hW'c (hsupp.trans subset_closure),
    hts.trans hW'O⟩, W, hW, hKW, fun x hx => hf1 (subset_closure hx)⟩

theorem integral_compact {V K : Set PlaneCoord} (hK : IsCompact K) (hKV : K ⊆ V)
    {h D : PlaneCoord → ℝ} (h0 : ∀ᵐ x ∂volume.restrict V, x ∉ K → h x = 0) :
    (∫ x in V, h x * D x) = ∫ x in K, h x * D x := by
  have : (∫ x in V, h x * D x) = ∫ x in V, K.indicator (fun x => h x * D x) x := by
    refine integral_congr_ae (h0.mono fun x hx => ?_)
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · simp only [indicator_of_not_mem hxK, hx hxK, zero_mul]
  rw [this, setIntegral_indicator hK.measurableSet, inter_eq_right.mpr hKV]

theorem deriv_extend {U V K : Set PlaneCoord} (hV : IsOpen V) (hVU : V ⊆ U) (hK : IsCompact K)
    (hKV : K ⊆ V) {v : PlaneCoord} {k g : PlaneCoord → ℝ}
    (hk0 : ∀ᵐ x ∂volume.restrict V, x ∉ K → k x = 0)
    (hg0 : ∀ᵐ x ∂volume.restrict V, x ∉ K → g x = 0) (hd : chartWeakDeriv V v k g) :
    chartWeakDeriv U v (K.indicator k) (K.indicator g) := by
  have hloc : ∀ h : PlaneCoord → ℝ, LocallyIntegrableOn h V volume →
      LocallyIntegrableOn (K.indicator h) U volume := fun h hh => by
    have : Integrable (K.indicator h) volume :=
      (integrable_indicator_iff hK.measurableSet).mpr (hh.integrableOn_compact_subset hKV hK)
    exact this.locallyIntegrable.locallyIntegrableOn U
  obtain ⟨ψ, hψ, W, hW, hKW, hψ1⟩ := exists_cutoff hK hV hKV
  refine ⟨hloc k hd.1, hloc g hd.2.1, fun φ hφ => ?_⟩
  have hψφ : IsChartTestFunction V (fun x => ψ x * φ x) :=
    ⟨fun m => (hψ.1 m).mul (hφ.1 m), hψ.2.1.mul_right,
      (tsupport_mul_subset_left).trans hψ.2.2⟩
  have onU : ∀ h D : PlaneCoord → ℝ,
      (∫ x in U, K.indicator h x * D x) = ∫ x in K, h x * D x := fun h D => by
    have : (fun x => K.indicator h x * D x) = K.indicator (fun x => h x * D x) :=
      funext fun x => (indicator_mul_left K h D).symm
    rw [this, setIntegral_indicator hK.measurableSet, inter_eq_right.mpr (hKV.trans hVU)]
  have eD : (∫ x in K, k x * fderiv ℝ (fun y => ψ y * φ y) x v) =
      ∫ x in K, k x * fderiv ℝ φ x v := by
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    have : (fun y => ψ y * φ y) =ᶠ[𝓝 x] φ := by
      filter_upwards [hW.mem_nhds (hKW hx)] with y hy
      rw [hψ1 hy, Pi.one_apply, one_mul]
    simp only [this.fderiv_eq]
  have eF : (∫ x in K, g x * (ψ x * φ x)) = ∫ x in K, g x * φ x := by
    refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
    simp only [hψ1 (hKW hx), Pi.one_apply, one_mul]
  have key := hd.2.2 _ hψφ
  rw [integral_compact hK hKV hk0, integral_compact hK hKV hg0, eD, eF] at key
  rw [onU, onU]
  exact key

theorem word_extend {U V K : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hK : IsCompact K) (hKV : K ⊆ V) {f : PlaneCoord → ℝ} (hf0 : ∀ x ∉ K, f x = 0) :
    ∀ (l : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord V l f g →
      (∀ᵐ x ∂volume.restrict V, x ∉ K → g x = 0) ∧ chartWeakDerivWord U l f (K.indicator g)
  | [], g, h => by
    change f =ᵐ[volume.restrict V] g at h
    refine ⟨h.mono fun x hx hxK => by rw [← hx, hf0 x hxK], ?_⟩
    change f =ᵐ[volume.restrict U] K.indicator g
    have h' := (ae_restrict_iff' hV.measurableSet).mp h
    refine (ae_restrict_iff' hU.measurableSet).mpr (h'.mono fun x hx _ => ?_)
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, hx (hKV hxK)]
    · rw [indicator_of_not_mem hxK, hf0 x hxK]
  | v :: l, g, ⟨k, hk, hd⟩ => by
    obtain ⟨hk0, hkU⟩ := word_extend hU hV hVU hK hKV hf0 l k hk
    have hg0 : ∀ᵐ x ∂volume.restrict V, x ∉ K → g x = 0 := by
      have hO : IsOpen (V \ K) := hV.sdiff hK.isClosed
      have h1 := deriv_restrict hO hV diff_subset hd
      have hz : (fun _ => (0 : ℝ)) =ᵐ[volume.restrict (V \ K)] k := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset diff_subset hk0,
          ae_restrict_mem hO.measurableSet] with x hx hxm
        exact (hx hxm.2).symm
      have h2 : chartWeakDeriv (V \ K) v k (fun _ => 0) := by
        have h0 : chartWeakDeriv (V \ K) v (fun _ => 0) (fun _ => 0) := by
          have hz0 : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) (V \ K) volume :=
            (integrable_zero PlaneCoord ℝ volume).locallyIntegrable.locallyIntegrableOn _
          exact ⟨hz0, hz0, fun φ _ => by simp⟩
        exact deriv_congr h0 hz EventuallyEq.rfl
      have h3 := chartWeakDeriv.ae_unique hO h1 h2
      have h4 := (ae_restrict_iff' hO.measurableSet).mp h3
      refine (ae_restrict_iff' hV.measurableSet).mpr (h4.mono fun x hx hxV hxK => ?_)
      exact hx ⟨hxV, hxK⟩
    exact ⟨hg0, K.indicator k, hkU, deriv_extend hV hVU hK hKV hk0 hg0 hd⟩

theorem sob_extend {U V K : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hK : IsCompact K) (hKV : K ⊆ V) {f : PlaneCoord → ℝ} (hf0 : ∀ x ∉ K, f x = 0) {m : ℕ}
    (h : IsChartSobolev V m 2 f) : IsChartSobolev U m 2 f := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun ab => K.indicator (G ab), fun ab hab => ?_⟩
  obtain ⟨hw, hL⟩ := hG ab hab
  refine ⟨(word_extend hU hV hVU hK hKV hf0 _ _ hw).2, ?_⟩
  rw [memℒp_indicator_iff_restrict hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
    inter_eq_left.mpr (hKV.trans hVU)]
  exact hL.mono_measure (Measure.restrict_mono hKV le_rfl)

variable {ι : Type} [Fintype ι]

/-- A smooth matrix vanishing outside a compact set, applied to a `W^{m,2}_loc` vector. -/
theorem compact_mulVec {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ∀ r : ℕ, ContDiffOn ℝ r (fun x i j => M x i j) U)
    (hM0 : ∀ x ∉ K, M x = 0) {m : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevLocVec U m 2 f) (i : ι) :
    IsChartSobolev U m 2 (fun x => (M x).mulVec (f x) i) := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  have hVU' : IsChartRelCompact V U := ⟨hVc, hVU⟩
  have hfV : IsChartSobolevVec V m 2 f := fun i => hf i V hV hVU'
  obtain ⟨_, _, h⟩ := matrixMultiplier ι U hU M hM m 2 hp2 V hV hVU'
  refine sob_extend hU hV (subset_closure.trans hVU) hK hKV (fun x hx => ?_) ((h f hfV).1 i)
  rw [hM0 x hx, Matrix.zero_mulVec, Pi.zero_apply]

/-! ### The adjoint operator -/

theorem adjointTest_apply (D : ChartFirstOrder ι) (b : ι) (φ : PlaneCoord → ℝ) (x : PlaneCoord)
    (a : ι) : D.adjointTest b φ x a =
      D.B x b a * φ x - ∑ d : Fin 2, fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d) := by
  classical
  unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem adjointTest_test {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) (b a : ι) {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction U (fun x => D.adjointTest b φ x a) := by
  have e : (fun x => D.adjointTest b φ x a) = fun x =>
      (D.B x b a * φ x - fderiv ℝ (fun y => D.A y 0 b a * φ y) x (planeDir 0)) -
        fderiv ℝ (fun y => D.A y 1 b a * φ y) x (planeDir 1) := by
    funext x
    rw [adjointTest_apply, Fin.sum_univ_two, sub_sub]
  rw [e]
  exact testSub (testSub (testMul hU (hD.2.1 b a) hφ)
    (testDir (testMul hU (hD.1 0 b a) hφ) _)) (testDir (testMul hU (hD.1 1 b a) hφ) _)

/-- `χ` passes through the adjoint up to a term of order zero. -/
theorem mul_adjointTest {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) (b a : ι) {χ φ : PlaneCoord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hφ : IsChartTestFunction U φ) {x : PlaneCoord} (hx : x ∈ U) :
    χ x * D.adjointTest b φ x a = D.adjointTest b (fun y => χ y * φ y) x a +
      ∑ d : Fin 2, fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x := by
  have key : ∀ d : Fin 2, fderiv ℝ (fun y => D.A y d b a * (χ y * φ y)) x (planeDir d) =
      χ x * fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d) +
        fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x := by
    intro d
    have e : (fun y => D.A y d b a * (χ y * φ y)) = fun y => χ y * (D.A y d b a * φ y) :=
      funext fun y => by ring
    have h1 : DifferentiableAt ℝ χ x :=
      (hχ.differentiable (by exact_mod_cast le_top)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun y => D.A y d b a * φ y) x :=
      ((testMul hU (hD.1 d b a) hφ).1 1).differentiable le_rfl |>.differentiableAt
    rw [e, fderiv_mul h1 h2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [adjointTest_apply, adjointTest_apply, mul_sub, Finset.mul_sum]
  simp only [key, Finset.sum_add_distrib]
  ring

/-- Differentiating the adjoint of a test function. -/
theorem deriv_adjointTest {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) (b a : ι) {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ)
    (e : PlaneCoord) {x : PlaneCoord} (hx : x ∈ U) :
    fderiv ℝ (fun y => D.adjointTest b φ y a) x e =
      D.adjointTest b (fun y => fderiv ℝ φ y e) x a + fderiv ℝ (fun y => D.B y b a) x e * φ x -
        ∑ d : Fin 2, fderiv ℝ (fun y => fderiv ℝ (fun z => D.A z d b a) y e * φ y) x
          (planeDir d) := by
  have hB : DifferentiableAt ℝ (fun y => D.B y b a) x :=
    ((hD.2.1 b a 1).contDiffAt (hU.mem_nhds hx)).differentiableAt le_rfl
  have hφd : DifferentiableAt ℝ φ x := ((hφ.1 1).differentiable le_rfl).differentiableAt
  have hBt := testMul hU (hD.2.1 b a) hφ
  have hAt : ∀ d, IsChartTestFunction U (fun y => D.A y d b a * φ y) :=
    fun d => testMul hU (hD.1 d b a) hφ
  have hdiff : ∀ {g : PlaneCoord → ℝ}, IsChartTestFunction U g → DifferentiableAt ℝ g x :=
    fun hg => ((hg.1 1).differentiable le_rfl).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y => D.B y b a * φ y) x := hdiff hBt
  have h2 : ∀ d, DifferentiableAt ℝ
      (fun y => fderiv ℝ (fun z => D.A z d b a * φ z) y (planeDir d)) x :=
    fun d => hdiff (testDir (hAt d) _)
  have e0 : (fun y => D.adjointTest b φ y a) = fun y => D.B y b a * φ y -
      (fderiv ℝ (fun z => D.A z 0 b a * φ z) y (planeDir 0) +
        fderiv ℝ (fun z => D.A z 1 b a * φ z) y (planeDir 1)) := by
    funext y
    rw [adjointTest_apply, Fin.sum_univ_two]
  -- the mixed derivative of each principal term
  have key : ∀ d : Fin 2,
      fderiv ℝ (fun y => fderiv ℝ (fun z => D.A z d b a * φ z) y (planeDir d)) x e =
        fderiv ℝ (fun y => fderiv ℝ (fun z => D.A z d b a) y e * φ y) x (planeDir d) +
          fderiv ℝ (fun y => D.A y d b a * fderiv ℝ φ y e) x (planeDir d) := by
    intro d
    rw [fderiv_comm (test_smooth (hAt d))]
    have t1 : IsChartTestFunction U (fun y => fderiv ℝ (fun z => D.A z d b a) y e * φ y) :=
      testMul hU (smoothDeriv hU (hD.1 d b a) e) hφ
    have t2 : IsChartTestFunction U (fun y => D.A y d b a * fderiv ℝ φ y e) :=
      testMul hU (hD.1 d b a) (testDir hφ e)
    have ev : (fun y => fderiv ℝ (fun z => D.A z d b a * φ z) y e) =ᶠ[𝓝 x]
        fun y => fderiv ℝ (fun z => D.A z d b a) y e * φ y +
          D.A y d b a * fderiv ℝ φ y e := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have a1 : DifferentiableAt ℝ (fun z => D.A z d b a) y :=
        ((hD.1 d b a 1).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
      have a2 : DifferentiableAt ℝ φ y := ((hφ.1 1).differentiable le_rfl).differentiableAt
      rw [fderiv_mul a1 a2]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [ev.fderiv_eq, fderiv_add (hdiff t1) (hdiff t2), ContinuousLinearMap.add_apply]
  have eB : fderiv ℝ (fun y => D.B y b a * φ y) x e =
      fderiv ℝ (fun y => D.B y b a) x e * φ x + D.B x b a * fderiv ℝ φ x e := by
    rw [fderiv_mul hB hφd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [e0, fderiv_sub h1 ?_, fderiv_add (h2 0) (h2 1), ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, eB, key 0, key 1, adjointTest_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  · ring
  · exact (h2 0).add (h2 1)

/-! ### The bootstrapping step -/

theorem pi_locInt {U : Set PlaneCoord} {f : PlaneCoord → ι → ℝ}
    (h : ∀ i, LocallyIntegrableOn (fun x => f x i) U volume) : LocallyIntegrableOn f U volume := by
  classical
  have e : f = fun x => ∑ i, (LinearMap.single ℝ (fun _ : ι => ℝ) i).toContinuousLinearMap
      (f x i) := by
    funext x j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  intro x hx
  have : ∀ i, IntegrableAtFilter (fun x =>
      (LinearMap.single ℝ (fun _ : ι => ℝ) i).toContinuousLinearMap (f x i)) (𝓝[U] x) volume := by
    intro i
    obtain ⟨s, hs, hi⟩ := h i x hx
    exact ⟨s, hs, ContinuousLinearMap.integrable_comp _ hi⟩
  choose s hs hi using this
  refine ⟨⋂ i, s i, (Filter.iInter_mem).mpr hs, ?_⟩
  exact integrable_finset_sum _ fun i _ => (hi i).mono_set (iInter_subset _ i)

theorem comp_locInt {U : Set PlaneCoord} {f : PlaneCoord → ι → ℝ}
    (h : LocallyIntegrableOn f U volume) (a : ι) :
    LocallyIntegrableOn (fun x => f x a) U volume := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := h x hx
  exact ⟨s, hs, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).integrable_comp hi⟩

theorem coeff_locInt {U : Set PlaneCoord} (hU : IsOpen U) {M g : PlaneCoord → ℝ}
    (hM : ∀ r : ℕ, ContDiffOn ℝ r M U) (hg : LocallyIntegrableOn g U volume) :
    LocallyIntegrableOn (fun x => M x * g x) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    (hg.integrableOn_compact_subset hK hKc).continuousOn_mul ((hM 0).continuousOn.mono hK) hKc

theorem sum_locInt {U : Set PlaneCoord} (hU : IsOpen U) {α : Type*} [Fintype α]
    {F : α → PlaneCoord → ℝ} (hF : ∀ a, LocallyIntegrableOn (F a) U volume) :
    LocallyIntegrableOn (fun x => ∑ a, F a x) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    integrable_finset_sum _ fun a _ => (hF a).integrableOn_compact_subset hK hKc

theorem int_test {U : Set PlaneCoord} (hU : IsOpen U) {g φ : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) (hφ : IsChartTestFunction U φ) :
    Integrable (fun x => g x * φ x) (volume.restrict U) :=
  IsChartTestFunction.integrableOn_mul hU hφ hg

/-- The pairing of a finite sum of coefficients against a test function. -/
theorem int_sum {U : Set PlaneCoord} (hU : IsOpen U) {α : Type*} [Fintype α]
    {c g : α → PlaneCoord → ℝ} {φ : PlaneCoord → ℝ} (hg : ∀ a, LocallyIntegrableOn (g a) U volume)
    (hc : ∀ a, IsChartTestFunction U (fun x => c a x * φ x)) :
    Integrable (fun x => (∑ a, c a x * g a x) * φ x) (volume.restrict U) ∧
      (∫ x in U, (∑ a, c a x * g a x) * φ x) = ∑ a, ∫ x in U, g a x * (c a x * φ x) := by
  have e : (fun x => (∑ a, c a x * g a x) * φ x) = fun x => ∑ a, g a x * (c a x * φ x) := by
    funext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have i : ∀ a ∈ Finset.univ, Integrable (fun x => g a x * (c a x * φ x)) (volume.restrict U) :=
    fun a _ => int_test hU (hg a) (hc a)
  rw [e]
  exact ⟨integrable_finset_sum _ i, integral_finset_sum _ i⟩

theorem defect_eq {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) {f g : PlaneCoord → ι → ℝ}
    (hf : ∀ a, LocallyIntegrableOn (fun x => f x a) U volume) (b : ι) {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) : D.defect U f g b φ =
      (∑ a, ∫ x in U, f x a * D.adjointTest b φ x a) - ∫ x in U, g x b * φ x := by
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [integral_finset_sum _ fun a _ => int_test hU (hf a) (adjointTest_test hU hD b a hφ)]

/-- The right hand side of the equation solved by `χ u`. -/
def cutRhs (D : ChartFirstOrder ι) (χ : PlaneCoord → ℝ) (u η : PlaneCoord → ι → ℝ)
    (x : PlaneCoord) (b : ι) : ℝ :=
  χ x * η x b + ∑ d : Fin 2, ∑ a, (fderiv ℝ χ x (planeDir d) * D.A x d b a) * u x a

theorem cutoff_equation {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) {u η : PlaneCoord → ι → ℝ} (heq : D.WeakEquation U u η)
    {χ : PlaneCoord → ℝ} (hχ : IsChartTestFunction U χ)
    (hwl : ∀ a, LocallyIntegrableOn (fun x => χ x * u x a) U volume)
    (hθl : ∀ b, LocallyIntegrableOn (fun x => cutRhs D χ u η x b) U volume) :
    D.WeakEquation U (fun x a => χ x * u x a) (cutRhs D χ u η) := by
  refine ⟨pi_locInt hwl, pi_locInt hθl, fun b φ hφ => ?_⟩
  have hχs : ContDiff ℝ ∞ χ := test_smooth hχ
  have hχr : ∀ r : ℕ, ContDiffOn ℝ r χ U := fun r => (hχ.1 r).contDiffOn
  have hul := comp_locInt heq.1
  have hηl := comp_locInt heq.2.1
  have hχφ : IsChartTestFunction U (fun x => χ x * φ x) := testMul hU hχr hφ
  have h0 := heq.2.2 b _ hχφ
  rw [defect_eq hU hD hul b hχφ, sub_eq_zero] at h0
  rw [defect_eq hU hD (f := fun x a => χ x * u x a) hwl b hφ, sub_eq_zero]
  have hc : ∀ (d : Fin 2) (a : ι), IsChartTestFunction U
      (fun x => fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x) := fun d a =>
    testMul hU (fun r => (smoothDeriv hU hχr _ r).mul (hD.1 d b a r)) hφ
  have hN := fun d : Fin 2 => int_sum hU (φ := φ)
    (c := fun a x => fderiv ℝ χ x (planeDir d) * D.A x d b a) (g := fun a x => u x a) hul (hc d)
  have ha : ∀ a, (∫ x in U, χ x * u x a * D.adjointTest b φ x a) =
      (∫ x in U, u x a * D.adjointTest b (fun y => χ y * φ y) x a) +
        ∑ d : Fin 2, ∫ x in U, u x a * (fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x) := by
    intro a
    have i1 := int_test hU (hul a) (adjointTest_test hU hD b a hχφ)
    have i2 : ∀ d ∈ Finset.univ, Integrable
        (fun x => u x a * (fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x)) (volume.restrict U) :=
      fun d _ => int_test hU (hul a) (hc d a)
    rw [← integral_finset_sum _ i2, ← integral_add i1 (integrable_finset_sum _ i2)]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    have h := mul_adjointTest hU hD b a hχs hφ hx
    have e : (∑ d : Fin 2, u x a * (fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x)) =
        u x a * ∑ d : Fin 2, fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x :=
      (Finset.mul_sum _ _ _).symm
    dsimp only
    rw [e]
    linear_combination (u x a) * h
  have hηt : Integrable (fun x => χ x * η x b * φ x) (volume.restrict U) := by
    have : (fun x => χ x * η x b * φ x) = fun x => η x b * (χ x * φ x) := by
      funext x; ring
    rw [this]
    exact int_test hU (hηl b) hχφ
  have hθint : (∫ x in U, cutRhs D χ u η x b * φ x) = (∫ x in U, η x b * (χ x * φ x)) +
      ∑ d : Fin 2, ∑ a, ∫ x in U, u x a * (fderiv ℝ χ x (planeDir d) * D.A x d b a * φ x) := by
    have e3 : (∫ x in U, η x b * (χ x * φ x)) = ∫ x in U, χ x * η x b * φ x :=
      congrArg _ (funext fun x => by ring)
    have e4 : (fun x => cutRhs D χ u η x b * φ x) = fun x => χ x * η x b * φ x +
        ∑ d : Fin 2, (∑ a, (fderiv ℝ χ x (planeDir d) * D.A x d b a) * u x a) * φ x := by
      funext x
      rw [cutRhs, add_mul, Finset.sum_mul]
    have i : ∀ d ∈ Finset.univ, Integrable (fun x =>
        (∑ a, (fderiv ℝ χ x (planeDir d) * D.A x d b a) * u x a) * φ x) (volume.restrict U) :=
      fun d _ => (hN d).1
    rw [e3, e4, integral_add hηt (integrable_finset_sum _ i), integral_finset_sum _ i]
    exact congrArg _ (Finset.sum_congr rfl fun d _ => (hN d).2)
  rw [hθint, ← h0]
  simp only [ha, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- The right hand side of the differentiated equation. -/
def diffRhs (D : ChartFirstOrder ι) (d : Fin 2) (w : PlaneCoord → ι → ℝ)
    (dw : Fin 2 → ι → PlaneCoord → ℝ) (dθ : ι → PlaneCoord → ℝ) (x : PlaneCoord) (b : ι) : ℝ :=
  dθ b x - ((∑ a, fderiv ℝ (fun y => D.B y b a) x (planeDir d) * w x a) +
    ∑ e : Fin 2, ∑ a, fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * dw e a x)

theorem diff_equation {D : ChartFirstOrder ι} {U : Set PlaneCoord} (hU : IsOpen U)
    (hD : D.SmoothEllipticOn U) {w θ : PlaneCoord → ι → ℝ} (heq : D.WeakEquation U w θ)
    (d : Fin 2) {dw : Fin 2 → ι → PlaneCoord → ℝ}
    (hdw : ∀ e a, chartWeakDeriv U (planeDir e) (fun x => w x a) (dw e a))
    {dθ : ι → PlaneCoord → ℝ}
    (hdθ : ∀ b, chartWeakDeriv U (planeDir d) (fun x => θ x b) (dθ b)) :
    D.WeakEquation U (fun x a => dw d a x) (diffRhs D d w dw dθ) := by
  have hwl := comp_locInt heq.1
  have hdwl : ∀ e a, LocallyIntegrableOn (dw e a) U volume := fun e a => (hdw e a).2.1
  have hBs : ∀ b a, ∀ r : ℕ, ContDiffOn ℝ r
      (fun x => fderiv ℝ (fun y => D.B y b a) x (planeDir d)) U :=
    fun b a => smoothDeriv hU (hD.2.1 b a) _
  have hAs : ∀ e b a, ∀ r : ℕ, ContDiffOn ℝ r
      (fun x => fderiv ℝ (fun y => D.A y e b a) x (planeDir d)) U :=
    fun e b a => smoothDeriv hU (hD.1 e b a) _
  have hrl : ∀ b, LocallyIntegrableOn (fun x => diffRhs D d w dw dθ x b) U volume := by
    intro b
    have l0 := sum_locInt hU fun a => coeff_locInt hU (hBs b a) (hwl a)
    have l1 := sum_locInt hU (α := Fin 2) fun e =>
      sum_locInt hU fun a => coeff_locInt hU (hAs e b a) (hdwl e a)
    exact (hdθ b).2.1.sub (l0.add l1)
  refine ⟨pi_locInt fun a => hdwl d a, pi_locInt hrl, fun b φ hφ => ?_⟩
  rw [defect_eq hU hD (f := fun x a => dw d a x) (hdwl d) b hφ, sub_eq_zero]
  have htB : ∀ a, IsChartTestFunction U
      (fun x => fderiv ℝ (fun y => D.B y b a) x (planeDir d) * φ x) := fun a =>
    testMul hU (hBs b a) hφ
  have htA : ∀ (e : Fin 2) a, IsChartTestFunction U
      (fun x => fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * φ x) := fun e a =>
    testMul hU (hAs e b a) hφ
  have h0 := int_sum hU (φ := φ)
    (c := fun a x => fderiv ℝ (fun y => D.B y b a) x (planeDir d)) (g := fun a x => w x a) hwl htB
  have h1 := fun e : Fin 2 => int_sum hU (φ := φ)
    (c := fun a x => fderiv ℝ (fun y => D.A y e b a) x (planeDir d)) (g := fun a x => dw e a x)
    (hdwl e) (htA e)
  have idθ : Integrable (fun x => dθ b x * φ x) (volume.restrict U) := int_test hU (hdθ b).2.1 hφ
  have hr : (∫ x in U, diffRhs D d w dw dθ x b * φ x) = (∫ x in U, dθ b x * φ x) -
      ((∑ a, ∫ x in U, w x a * (fderiv ℝ (fun y => D.B y b a) x (planeDir d) * φ x)) +
        ∑ e : Fin 2, ∑ a,
          ∫ x in U, dw e a x * (fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * φ x)) := by
    have e : (fun x => diffRhs D d w dw dθ x b * φ x) = fun x => dθ b x * φ x -
        ((∑ a, fderiv ℝ (fun y => D.B y b a) x (planeDir d) * w x a) * φ x +
          ∑ e : Fin 2,
            (∑ a, fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * dw e a x) * φ x) := by
      funext x
      rw [diffRhs, sub_mul, add_mul, Finset.sum_mul Finset.univ (fun e : Fin 2 => ∑ a,
        fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * dw e a x)]
    have i : ∀ e ∈ Finset.univ, Integrable (fun x =>
        (∑ a, fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * dw e a x) * φ x)
        (volume.restrict U) := fun e _ => (h1 e).1
    have j : Integrable (fun x => ∑ e : Fin 2,
        (∑ a, fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * dw e a x) * φ x)
        (volume.restrict U) := integrable_finset_sum _ i
    have k : Integrable (fun x =>
        (∑ a, fderiv ℝ (fun y => D.B y b a) x (planeDir d) * w x a) * φ x +
          ∑ e : Fin 2,
            (∑ a, fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * dw e a x) * φ x)
        (volume.restrict U) := h0.1.add j
    rw [e, integral_sub idθ k, integral_add h0.1 j, integral_finset_sum _ i, h0.2]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun e _ => (h1 e).2))
  rw [hr]
  have hφd := testDir hφ (planeDir d)
  have hwθ := heq.2.2 b _ hφd
  rw [defect_eq hU hD hwl b hφd, sub_eq_zero] at hwθ
  have hθd : (∫ x in U, θ x b * fderiv ℝ φ x (planeDir d)) = -∫ x in U, dθ b x * φ x :=
    (hdθ b).2.2 φ hφ
  have ha : ∀ a, (∫ x in U, dw d a x * D.adjointTest b φ x a) =
      -(∫ x in U, w x a * D.adjointTest b (fun y => fderiv ℝ φ y (planeDir d)) x a) -
      (∫ x in U, w x a * (fderiv ℝ (fun y => D.B y b a) x (planeDir d) * φ x)) -
      ∑ e : Fin 2,
        ∫ x in U, dw e a x * (fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * φ x) := by
    intro a
    have hadv := adjointTest_test hU hD b a hφ
    have s1 := (hdw d a).2.2 _ hadv
    have t1 := adjointTest_test hU hD b a hφd
    have t3 : ∀ e : Fin 2, IsChartTestFunction U (fun x => fderiv ℝ
        (fun y => fderiv ℝ (fun z => D.A z e b a) y (planeDir d) * φ y) x (planeDir e)) :=
      fun e => testDir (htA e a) _
    have s2 : ∀ e : Fin 2, (∫ x in U, w x a * fderiv ℝ
        (fun y => fderiv ℝ (fun z => D.A z e b a) y (planeDir d) * φ y) x (planeDir e)) =
        -∫ x in U, dw e a x * (fderiv ℝ (fun y => D.A y e b a) x (planeDir d) * φ x) :=
      fun e => (hdw e a).2.2 _ (htA e a)
    have j1 := int_test hU (hwl a) t1
    have j2 := int_test hU (hwl a) (htB a)
    have j3 : ∀ e ∈ Finset.univ, Integrable (fun x => w x a * fderiv ℝ
        (fun y => fderiv ℝ (fun z => D.A z e b a) y (planeDir d) * φ y) x (planeDir e))
        (volume.restrict U) := fun e _ => int_test hU (hwl a) (t3 e)
    have j12 : Integrable (fun x =>
        w x a * D.adjointTest b (fun y => fderiv ℝ φ y (planeDir d)) x a +
          w x a * (fderiv ℝ (fun y => D.B y b a) x (planeDir d) * φ x)) (volume.restrict U) :=
      j1.add j2
    have split : (∫ x in U, w x a * fderiv ℝ (fun y => D.adjointTest b φ y a) x (planeDir d)) =
        (∫ x in U, w x a * D.adjointTest b (fun y => fderiv ℝ φ y (planeDir d)) x a) +
        (∫ x in U, w x a * (fderiv ℝ (fun y => D.B y b a) x (planeDir d) * φ x)) -
        ∑ e : Fin 2, ∫ x in U, w x a * fderiv ℝ
          (fun y => fderiv ℝ (fun z => D.A z e b a) y (planeDir d) * φ y) x (planeDir e) := by
      rw [← integral_add j1 j2, ← integral_finset_sum _ j3,
        ← integral_sub j12 (integrable_finset_sum _ j3)]
      refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      have e : (∑ e : Fin 2, w x a * fderiv ℝ
          (fun y => fderiv ℝ (fun z => D.A z e b a) y (planeDir d) * φ y) x (planeDir e)) =
          w x a * ∑ e : Fin 2, fderiv ℝ
            (fun y => fderiv ℝ (fun z => D.A z e b a) y (planeDir d) * φ y) x (planeDir e) :=
        (Finset.mul_sum _ _ _).symm
      dsimp only
      rw [e, deriv_adjointTest hU hD b a hφ (planeDir d) hx]
      ring
    have h1' : (∫ x in U, dw d a x * D.adjointTest b φ x a) =
        -∫ x in U, w x a * fderiv ℝ (fun y => D.adjointTest b φ y a) x (planeDir d) := by
      linarith
    rw [h1', split, Finset.sum_congr rfl fun e _ => s2 e, Finset.sum_neg_distrib]
    ring
  simp only [ha, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hwθ, hθd, Finset.sum_comm]
  ring

/-- A function whose first weak derivatives lie in `W^{k+1,2}` lies in `W^{k+2,2}`. -/
theorem sob_of_deriv {V : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : Memℒp f 2 (volume.restrict V)) {g : Fin 2 → PlaneCoord → ℝ}
    (hd : ∀ d, chartWeakDeriv V (planeDir d) f (g d))
    (hg : ∀ d, IsChartSobolev V (k + 1) 2 (g d)) : IsChartSobolev V (k + 2) 2 f := by
  choose G hG using hg
  refine ⟨fun ab => if ab.2 ≠ 0 then G 1 (ab.1, ab.2 - 1)
    else if ab.1 ≠ 0 then G 0 (ab.1 - 1, 0) else f, fun ⟨a, b⟩ hab => ?_⟩
  rw [indices_mem] at hab
  dsimp only
  show chartWeakDerivWord V (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f _ ∧ _
  rcases b with _ | b
  · rcases a with _ | a
    · rw [if_neg (by simp), if_neg (by simp)]
      exact ⟨EventuallyEq.rfl, hf⟩
    · rw [if_neg (by simp), if_pos (by omega)]
      obtain ⟨hw, hl⟩ := hG 0 (a, 0) (indices_mem.mpr (by omega))
      have hw' : chartWeakDerivWord V (List.replicate a (planeDir 0)) (g 0) (G 0 (a, 0)) := by
        have := (show chartWeakDerivWord V
          (List.replicate a (planeDir 0) ++ List.replicate 0 (planeDir 1)) (g 0) (G 0 (a, 0)) from hw)
        rwa [List.replicate_zero, List.append_nil] at this
      refine ⟨?_, hl⟩
      rw [List.replicate_zero, List.append_nil, List.replicate_succ']
      exact word_snoc (hd 0) _ _ hw'
  · rw [if_pos (by omega)]
    obtain ⟨hw, hl⟩ := hG 1 (a, b) (indices_mem.mpr (by omega))
    refine ⟨?_, hl⟩
    rw [List.replicate_succ' (n := b), ← List.append_assoc]
    exact word_snoc (hd 1) _ _ hw

/-- Interior regularity of order `k - 1` implies interior regularity of order `k ≥ 2`. -/
theorem bootstrapStep {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    (U : Set PlaneCoord) (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ v θ : PlaneCoord → ι → ℝ, D.WeakEquation U v θ →
      (IsChartSobolevLocVec U 0 2 v ∨ ContinuousOn v U) →
      IsChartSobolevLocVec U (k - 1 - 1) 2 θ → IsChartSobolevLocVec U (k - 1) 2 v)
    (u η : PlaneCoord → ι → ℝ) (heq : D.WeakEquation U u η)
    (hu : IsChartSobolevLocVec U 0 2 u ∨ ContinuousOn u U)
    (hη : IsChartSobolevLocVec U (k - 1) 2 η) : IsChartSobolevLocVec U k 2 u := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : m + 2 - 1 - 1 = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2] at ih
  rw [e2] at hη
  have hu1 : IsChartSobolevLocVec U (m + 1) 2 u :=
    ih u η heq hu fun i V hV hVU => sob_mono (Nat.le_succ m) (hη i V hV hVU)
  intro i V hV hVU
  obtain ⟨χ, hχ, W, hW, hVW, hχ1⟩ := exists_cutoff hVU.1 hU hVU.2
  have hK : IsCompact (tsupport χ) := hχ.2.1
  have hKU : tsupport χ ⊆ U := hχ.2.2
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hdχ0 : ∀ x ∉ tsupport χ, fderiv ℝ χ x = 0 := fun x hx => by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  have hχr : ∀ r : ℕ, ContDiffOn ℝ r χ U := fun r => (hχ.1 r).contDiffOn
  -- multiplication by the cutoff
  have mulχ : ∀ (n : ℕ) (f : PlaneCoord → ι → ℝ), IsChartSobolevLocVec U n 2 f →
      ∀ a, IsChartSobolev U n 2 (fun x => χ x * f x a) := by
    intro n f hf a
    have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun x i j => (χ x • (1 : Matrix ι ι ℝ)) i j) U :=
      fun r => contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun b => (hχr r).mul contDiffOn_const
    have h := compact_mulVec hU hK hKU (M := fun x => χ x • (1 : Matrix ι ι ℝ)) hM
      (fun x hx => by dsimp only; rw [hχ0 x hx, zero_smul]) hf a
    have e : (fun x => (χ x • (1 : Matrix ι ι ℝ)).mulVec (f x) a) = fun x => χ x * f x a := by
      funext x
      rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    rwa [e] at h
  have mulN : ∀ (d : Fin 2) (b : ι), IsChartSobolev U (m + 1) 2
      (fun x => ∑ a, (fderiv ℝ χ x (planeDir d) * D.A x d b a) * u x a) := by
    intro d b
    have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun x i j =>
        (Matrix.of fun b a => fderiv ℝ χ x (planeDir d) * D.A x d b a) i j) U := fun r =>
      contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr fun a =>
        (smoothDeriv hU hχr _ r).mul (hD.1 d b a r)
    exact compact_mulVec hU hK hKU
      (M := fun x => Matrix.of fun b a => fderiv ℝ χ x (planeDir d) * D.A x d b a) hM
      (fun x hx => by
        ext b a
        dsimp only
        rw [Matrix.of_apply, hdχ0 x hx, ContinuousLinearMap.zero_apply, zero_mul,
          Matrix.zero_apply]) hu1 b
  have hwS : ∀ a, IsChartSobolev U (m + 1) 2 (fun x => χ x * u x a) := mulχ (m + 1) u hu1
  have hθS : ∀ b, IsChartSobolev U (m + 1) 2 (fun x => cutRhs D χ u η x b) := fun b => by
    have e : (fun x => cutRhs D χ u η x b) = fun x => χ x * η x b +
        ((∑ a, (fderiv ℝ χ x (planeDir 0) * D.A x 0 b a) * u x a) +
          ∑ a, (fderiv ℝ χ x (planeDir 1) * D.A x 1 b a) * u x a) := by
      funext x
      rw [cutRhs, Fin.sum_univ_two]
    rw [e]
    exact sob_add hU (mulχ (m + 1) η hη b) (sob_add hU (mulN 0 b) (mulN 1 b))
  choose dw hdw hdwS using fun (d : Fin 2) (a : ι) => sob_deriv hU d (hwS a)
  choose dθ hdθ hdθS using fun (d : Fin 2) (b : ι) => sob_deriv hU d (hθS b)
  have eqW := cutoff_equation hU hD heq hχ (fun a => (hdw 0 a).1) (fun b => (hdθ 0 b).1)
  have main : ∀ d : Fin 2, IsChartSobolevLocVec U (m + 1) 2 (fun x a => dw d a x) := by
    intro d
    have eqV := diff_equation hU hD eqW d (dw := dw) hdw (dθ := dθ d) (hdθ d)
    have hrS : IsChartSobolevLocVec U m 2
        (diffRhs D d (fun x a => χ x * u x a) dw (dθ d)) := by
      intro b V2 hV2 hV2U
      have hV2s : V2 ⊆ U := subset_closure.trans hV2U.2
      have mm : ∀ (M : PlaneCoord → Matrix ι ι ℝ)
          (_ : ∀ r : ℕ, ContDiffOn ℝ r (fun x i j => M x i j) U) (f : PlaneCoord → ι → ℝ)
          (_ : ∀ a, IsChartSobolev U m 2 (fun x => f x a)),
          IsChartSobolev V2 m 2 (fun x => (M x).mulVec (f x) b) := by
        intro M hM f hf
        obtain ⟨_, _, h⟩ := matrixMultiplier ι U hU M hM m 2 hp2 V2 hV2 hV2U
        exact (h f fun a => sob_restrict hV2 hU hV2s (hf a)).1 b
      have s1 := mm (fun x => Matrix.of fun b a => fderiv ℝ (fun y => D.B y b a) x (planeDir d))
        (fun r => contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr fun a =>
          smoothDeriv hU (hD.2.1 b a) _ r)
        (fun x a => χ x * u x a) (fun a => sob_mono (Nat.le_succ m) (hwS a))
      have s2 := fun e : Fin 2 => mm
        (fun x => Matrix.of fun b a => fderiv ℝ (fun y => D.A y e b a) x (planeDir d))
        (fun r => contDiffOn_pi.mpr fun b => contDiffOn_pi.mpr fun a =>
          smoothDeriv hU (hD.1 e b a) _ r)
        (fun x a => dw e a x) (hdwS e)
      obtain ⟨F, hF⟩ := sob_add hV2 s1 (sob_add hV2 (s2 0) (s2 1))
      have s3 := sob_add hV2 (sob_restrict hV2 hU hV2s (hdθS d b))
        ⟨_, smulJet V2 m 2 (-1) _ F hF⟩
      have e : (fun x => diffRhs D d (fun x a => χ x * u x a) dw (dθ d) x b) = fun x =>
          dθ d b x + (-1) *
            ((Matrix.of fun b a => fderiv ℝ (fun y => D.B y b a) x (planeDir d)).mulVec
                (fun a => χ x * u x a) b +
              ((Matrix.of fun b a => fderiv ℝ (fun y => D.A y 0 b a) x (planeDir d)).mulVec
                  (fun a => dw 0 a x) b +
                (Matrix.of fun b a => fderiv ℝ (fun y => D.A y 1 b a) x (planeDir d)).mulVec
                  (fun a => dw 1 a x) b)) := by
        funext x
        rw [diffRhs, Fin.sum_univ_two, neg_one_mul, ← sub_eq_add_neg]
        rfl
      rw [e]
      exact s3
    exact ih _ _ eqV (Or.inl fun a V2 hV2 hV2U => sob_mono (Nat.zero_le _)
      (sob_restrict hV2 hU (subset_closure.trans hV2U.2) (hdwS d a))) hrS
  have hVs : V ⊆ U := subset_closure.trans hVU.2
  have hwu : (fun x => χ x * u x i) =ᵐ[volume.restrict V] fun x => u x i := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    show χ x * u x i = u x i
    rw [hχ1 (hVW (subset_closure hx)), Pi.one_apply, one_mul]
  have hL : Memℒp (fun x => u x i) 2 (volume.restrict V) := by
    obtain ⟨G0, hG0⟩ := hu1 i V hV hVU
    obtain ⟨h00, l00⟩ := hG0 (0, 0) (indices_mem.mpr (by omega))
    have h00' : (fun x => u x i) =ᵐ[volume.restrict V] G0 (0, 0) := h00
    exact l00.ae_eq h00'.symm
  exact sob_of_deriv hL (g := fun d => dw d i)
    (fun d => deriv_congr (deriv_restrict hV hU hVs (hdw d i)) hwu EventuallyEq.rfl)
    (fun d => main d i V hV hVU)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
end
