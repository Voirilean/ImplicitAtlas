import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Coeff
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
# The ordinary disc operator

The image of a disc `W^{k,2}` section under a smooth first order operator with bounded
coefficients, its weak equation on the disc, and the pull back of that equation along the
holomorphic parameter to the strip of the end.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakPullback HasSmoothChartInverse)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (SmoothOnAll DerBdd IsWordJet evalTerms termsXY productJet_bound evalTerms_aemeasurable
    smooth_termsXY index_termsXY
    weakDeriv_of_local weakEquation_of_weakDeriv ae_restrict_of_locally)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extWd_unique extMem_idx)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (deriv_restrict)
open scoped ENNReal Topology ContDiff Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Jets with `L²` bounds -/

/-- `g` has a weak jet of order `n` on the disc with `L²` components of total norm at most `M`. -/
def Bnd (n : ℕ) (g : PlaneCoord → ℝ) (M : ℝ) : Prop :=
  ∃ H : ℕ × ℕ → PlaneCoord → ℝ, IsWordJet bubbleDisc n g H ∧
    (∀ ab ∈ chartMultiIndices n, Memℒp (H ab) 2 (volume.restrict bubbleDisc)) ∧
    ∑ ab ∈ chartMultiIndices n, (eLpNorm (H ab) 2 (volume.restrict bubbleDisc)).toReal ≤ M

theorem Bnd.sobolev {n : ℕ} {g : PlaneCoord → ℝ} {M : ℝ} (h : Bnd n g M) :
    IsChartSobolev bubbleDisc n 2 g ∧ chartSobolevNorm bubbleDisc n 2 g ≤ M := by
  obtain ⟨H, hw, hm, hs⟩ := h
  have hj : HasChartWeakJet bubbleDisc n 2 g H := fun ab hab => ⟨hw ab hab, hm ab hab⟩
  refine ⟨⟨H, hj⟩, le_trans ?_ hs⟩
  have hn : chartSobolevNorm bubbleDisc n 2 g =
      (chartJetNormPow bubbleDisc n 2 H ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae bubbleDisc isOpen_bubbleDisc n 2 g H hj]
  rw [hn]
  exact (jetNormBounds bubbleDisc isOpen_bubbleDisc n 2
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.exponentTwo H hm).2

theorem toReal_eLpNorm_add_le {μ : Measure PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : Memℒp f 2 μ) (hg : Memℒp g 2 μ) :
    (eLpNorm (fun x => f x + g x) 2 μ).toReal ≤
      (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) ?_
  exact eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable one_le_two

theorem Bnd.zero (n : ℕ) : Bnd n (fun _ => 0) 0 := by
  refine ⟨fun _ _ => 0, IsWordJet.zero bubbleDisc n, fun _ _ => Memℒp.zero, le_of_eq ?_⟩
  refine Finset.sum_eq_zero fun _ _ => ?_
  rw [show (fun _ : PlaneCoord => (0 : ℝ)) = 0 from rfl, eLpNorm_zero, ENNReal.zero_toReal]

theorem Bnd.add {n : ℕ} {f g : PlaneCoord → ℝ} {M N : ℝ} (hf : Bnd n f M) (hg : Bnd n g N) :
    Bnd n (fun x => f x + g x) (M + N) := by
  obtain ⟨F, hF, hFm, hFs⟩ := hf
  obtain ⟨G, hG, hGm, hGs⟩ := hg
  refine ⟨fun ab x => F ab x + G ab x, hF.add isOpen_bubbleDisc hG,
    fun ab hab => (hFm ab hab).add (hGm ab hab), ?_⟩
  refine le_trans (Finset.sum_le_sum fun ab hab =>
    toReal_eLpNorm_add_le (hFm ab hab) (hGm ab hab)) ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add hFs hGs

theorem Bnd.sum {α : Type*} {n : ℕ} (s : Finset α) (f : α → PlaneCoord → ℝ) (M : α → ℝ)
    (h : ∀ a ∈ s, Bnd n (f a) (M a)) : Bnd n (fun x => ∑ a ∈ s, f a x) (∑ a ∈ s, M a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Bnd.zero n
  | insert ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun a has => h a (Finset.mem_insert_of_mem has))

theorem Bnd.mono_bound {n : ℕ} {f : PlaneCoord → ℝ} {M N : ℝ} (h : Bnd n f M) (hMN : M ≤ N) :
    Bnd n f N := by
  obtain ⟨F, hF, hFm, hFs⟩ := h
  exact ⟨F, hF, hFm, hFs.trans hMN⟩

/-- Smooth functions on the disc with all derivatives bounded. -/
def Good (a : PlaneCoord → ℝ) : Prop :=
  SmoothOnAll bubbleDisc a ∧ ∀ n, DerBdd bubbleDisc (fun _ => 1) n a

theorem InK.good {dir : EndDirection} {N : ℝ} {a : PlaneCoord → ℝ} (h : InK dir N a) : Good a :=
  ⟨h.smooth, fun n => h.derBdd n⟩

theorem Bnd.mul {a : PlaneCoord → ℝ} (ha : Good a) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : PlaneCoord → ℝ) (M : ℝ), Bnd n f M →
      Bnd n (fun x => a x * f x) (K * M) := by
  have h : ∀ ab : ℕ × ℕ, ∃ K : ℝ, 0 ≤ K ∧ (ab ∈ chartMultiIndices n →
      ∀ F : ℕ × ℕ → PlaneCoord → ℝ, ∀ x ∈ bubbleDisc,
        |evalTerms (termsXY a ab.2 ab.1) F x| ≤ K * ∑ cd ∈ chartMultiIndices n, |F cd x|) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices n
    · obtain ⟨K, hK, hb⟩ := productJet_bound isOpen_bubbleDisc (w := fun _ => (1 : ℝ))
        (fun _ => zero_le_one) ha.1 n (ha.2 n) hab
      exact ⟨K, hK, fun _ F x hx => by simpa only [mul_one] using hb F x hx⟩
    · exact ⟨0, le_rfl, fun h => absurd h hab⟩
  choose K hK hb using h
  refine ⟨∑ ab ∈ chartMultiIndices n, K ab, Finset.sum_nonneg fun ab _ => hK ab,
    fun f M hf => ?_⟩
  obtain ⟨F, hF, hFm, hFs⟩ := hf
  set μ := volume.restrict bubbleDisc with hμ
  set S : PlaneCoord → ℝ := fun x => ∑ cd ∈ chartMultiIndices n, ‖F cd x‖ with hS
  have hSm : Memℒp S 2 μ := memℒp_finset_sum _ fun cd hcd => (hFm cd hcd).norm
  have hSn : (eLpNorm S 2 μ).toReal ≤ M := by
    refine le_trans ?_ hFs
    rw [← ENNReal.toReal_sum fun cd hcd => (hFm cd hcd).eLpNorm_ne_top]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun cd hcd => (hFm cd hcd).eLpNorm_ne_top) ?_
    have e : S = ∑ cd ∈ chartMultiIndices n, fun x => ‖F cd x‖ := by
      funext x
      rw [hS, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le (fun cd hcd => (hFm cd hcd).aestronglyMeasurable.norm)
      one_le_two).trans_eq ?_
    exact Finset.sum_congr rfl fun cd _ => eLpNorm_norm _
  have hdom : ∀ ab ∈ chartMultiIndices n, ∀ᵐ x ∂μ,
      ‖evalTerms (termsXY a ab.2 ab.1) F x‖ ≤ K ab * ‖S x‖ := by
    intro ab hab
    filter_upwards [ae_restrict_mem isOpen_bubbleDisc.measurableSet] with x hx
    have hS0 : 0 ≤ S x := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hS0]
    exact hb ab hab F x hx
  have hmeas : ∀ ab ∈ chartMultiIndices n,
      AEStronglyMeasurable (evalTerms (termsXY a ab.2 ab.1) F) μ := by
    intro ab hab
    refine evalTerms_aemeasurable isOpen_bubbleDisc.measurableSet _
      (fun t ht => (smooth_termsXY isOpen_bubbleDisc ha.1 _ _ t ht 0).continuousOn) F
      fun t ht => (hFm t.2 ?_).aestronglyMeasurable
    have h1 := index_termsXY a ab.2 ab.1 t ht
    rw [extMem_idx] at hab ⊢
    omega
  have hHm : ∀ ab ∈ chartMultiIndices n, Memℒp (evalTerms (termsXY a ab.2 ab.1) F) 2 μ :=
    fun ab hab => hSm.of_le_mul (hmeas ab hab) (hdom ab hab)
  refine ⟨fun ab => evalTerms (termsXY a ab.2 ab.1) F, hF.mul isOpen_bubbleDisc ha.1, hHm, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ab hab => ?_
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hdom ab hab) 2
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSm.eLpNorm_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hK ab)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hSn (hK ab))

/-! ### The image of a disc section -/

/-- The multi-index of the derivative in the direction `planeDir d`. -/
def unit (d : Fin 2) : ℕ × ℕ := if d = 0 then (1, 0) else (0, 1)

/-- The image of the disc functions `f` with jets `G` under `P`. -/
def discImage (P : ChartFirstOrder ι) (f : PlaneCoord → ι → ℝ)
    (G : ι → ℕ × ℕ → PlaneCoord → ℝ) (z : PlaneCoord) : ι → ℝ :=
  P.onJet z (f z) (fun d j => G j (unit d) z)

theorem discImage_apply (P : ChartFirstOrder ι) (f : PlaneCoord → ι → ℝ)
    (G : ι → ℕ × ℕ → PlaneCoord → ℝ) (z : PlaneCoord) (i : ι) :
    discImage P f G z i = ∑ d, ∑ j, P.A z d i j * G j (unit d) z + ∑ j, P.B z i j * f z j := by
  simp only [discImage, ChartFirstOrder.onJet, Pi.add_apply, Finset.sum_apply, Matrix.mulVec]
  rfl

theorem add_unit_mem {m : ℕ} {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m) (d : Fin 2) :
    ab + unit d ∈ chartMultiIndices (m + 1) := by
  rw [extMem_idx] at hab ⊢
  unfold unit
  split <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem jet_norm_le {n : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet bubbleDisc n 2 f G) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices n) :
    (eLpNorm (G ab) 2 (volume.restrict bubbleDisc)).toReal ≤ chartSobolevNorm bubbleDisc n 2 f := by
  have hn : chartSobolevNorm bubbleDisc n 2 f =
      (chartJetNormPow bubbleDisc n 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae bubbleDisc isOpen_bubbleDisc n 2 f G hG]
  rw [hn]
  exact (jetNormBounds bubbleDisc isOpen_bubbleDisc n 2
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.exponentTwo G
    fun cd hcd => (hG cd hcd).2).1 ab hab

/-- The image of a disc section of order `m + 1` has order `m`, with a uniform bound. -/
theorem discImage_bound (P : ChartFirstOrder ι)
    (hA : ∀ d i j, Good (fun z => P.A z d i j)) (hB : ∀ i j, Good (fun z => P.B z i j))
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : PlaneCoord → ι → ℝ) (G : ι → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ j, HasChartWeakJet bubbleDisc (m + 1) 2 (fun x => f x j) (G j)) →
      IsChartSobolevVec bubbleDisc m 2 (discImage P f G) ∧
      chartSobolevNormVec bubbleDisc m 2 (discImage P f G) ≤
        C * chartSobolevNormVec bubbleDisc (m + 1) 2 f := by
  choose KA hKA hmA using fun d i j => Bnd.mul (hA d i j) m
  choose KB hKB hmB using fun i j => Bnd.mul (hB i j) m
  set c : ℝ := ((chartMultiIndices m).card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨∑ i, ((∑ d, ∑ j, KA d i j * c) + ∑ j, KB i j * c), ?_, fun f G hG => ?_⟩
  · exact Finset.sum_nonneg fun i _ => add_nonneg
      (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun j _ => mul_nonneg (hKA d i j) hc0)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hKB i j) hc0)
  set N := chartSobolevNormVec bubbleDisc (m + 1) 2 f with hN
  have hfN : ∀ j, chartSobolevNorm bubbleDisc (m + 1) 2 (fun x => f x j) ≤ N := fun j =>
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.sobolevNorm_le_vec f j
  have hshift : ∀ d j, Bnd m (G j (unit d)) (c * N) := by
    intro d j
    have hw : IsWordJet bubbleDisc (m + 1) (fun x => f x j) (G j) := fun ab hab => (hG j ab hab).1
    refine ⟨fun ab => G j (ab + unit d), ?_, fun ab hab => (hG j _ (add_unit_mem hab d)).2, ?_⟩
    · exact IsWordJet.shift isOpen_bubbleDisc hw d
    · rw [hc, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun ab hab => ?_
      exact (jet_norm_le (hG j) (add_unit_mem hab d)).trans (hfN j)
  have hzero : ∀ j, Bnd m (fun x => f x j) (c * N) := by
    intro j
    have hsub : ∀ ab ∈ chartMultiIndices m, ab ∈ chartMultiIndices (m + 1) := fun ab hab =>
      extMem_idx.mpr ((extMem_idx.mp hab).trans (Nat.le_succ m))
    have hw : IsWordJet bubbleDisc (m + 1) (fun x => f x j) (G j) := fun ab hab => (hG j ab hab).1
    refine ⟨G j, hw.mono (Nat.le_succ m), fun ab hab => (hG j _ (hsub ab hab)).2, ?_⟩
    rw [hc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun ab hab => ?_
    exact (jet_norm_le (hG j) (hsub ab hab)).trans (hfN j)
  have hcomp : ∀ i, Bnd m (fun x => discImage P f G x i)
      (((∑ d, ∑ j, KA d i j * c) + ∑ j, KB i j * c) * N) := by
    intro i
    have h1 := Bnd.add
      (Bnd.sum (n := m) (Finset.univ : Finset (Fin 2))
        (fun d x => ∑ j, P.A x d i j * G j (unit d) x) (fun d => ∑ j, KA d i j * (c * N))
        fun d _ => Bnd.sum _ _ _ fun j _ => hmA d i j _ _ (hshift d j))
      (Bnd.sum (n := m) (Finset.univ : Finset ι) (fun j x => P.B x i j * f x j)
        (fun j => KB i j * (c * N)) fun j _ => hmB i j _ _ (hzero j))
    have e : (fun x => discImage P f G x i) = fun x =>
        (∑ d, ∑ j, P.A x d i j * G j (unit d) x) + ∑ j, P.B x i j * f x j :=
      funext fun x => discImage_apply P f G x i
    rw [e]
    refine h1.mono_bound (le_of_eq ?_)
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun i => (hcomp i).sobolev.1, ?_⟩
  unfold chartSobolevNormVec
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hcomp i).sobolev.2

/-! ### Weak equations -/

theorem jet_weakDeriv {n : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet bubbleDisc (n + 1) 2 f G) (d : Fin 2) :
    chartWeakDeriv bubbleDisc (planeDir d) f (G (unit d)) := by
  have hmem : unit d ∈ chartMultiIndices (n + 1) := by
    rw [extMem_idx]
    unfold unit
    split <;> simp
  have h := (hG _ hmem).1
  have hw : chartDirectionWord (unit d) = [planeDir d] := by
    fin_cases d <;> simp [unit, chartDirectionWord]
  unfold chartWeakDerivMulti at h
  rw [hw] at h
  obtain ⟨g, hg, hd⟩ := h
  exact extWd_congr hd (show g =ᵐ[volume.restrict bubbleDisc] f from
    Filter.EventuallyEq.symm hg) Filter.EventuallyEq.rfl

theorem discImage_weak (P : ChartFirstOrder ι) (hP : P.SmoothEllipticOn bubbleDisc)
    {m : ℕ} {f : PlaneCoord → ι → ℝ} {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ j, HasChartWeakJet bubbleDisc (m + 1) 2 (fun x => f x j) (G j)) :
    P.WeakEquation bubbleDisc f (discImage P f G) :=
  weakEquation_of_weakDeriv P isOpen_bubbleDisc hP f (fun d z j => G j (unit d) z) _
    (fun d j => jet_weakDeriv (hG j) d) (Eventually.of_forall fun _ => rfl)

/-- Weak derivatives pull back along the holomorphic parameter to the whole strip. -/
theorem weakDeriv_pull (dir : EndDirection) (N : ℝ) (f : PlaneCoord → ℝ)
    (g : Fin 2 → PlaneCoord → ℝ) (hf : Memℒp f 2 (volume.restrict bubbleDisc))
    (hg : ∀ i, chartWeakDeriv bubbleDisc (planeDir i) f (g i) ∧
      Memℒp (g i) 2 (volume.restrict bubbleDisc)) (d : Fin 2) :
    chartWeakDeriv (stripOf dir N) (planeDir d) (fun y => f (bubbleParam dir N y))
      (fun y => ∑ i, jac dir N i d y * g i (bubbleParam dir N y)) := by
  set H : PlaneCoord → ℝ := fun y => ∑ i, jac dir N i d y * g i (bubbleParam dir N y) with hH
  have hlocal : ∀ y0 ∈ stripOf dir N, ∃ W : Set PlaneCoord, IsOpen W ∧ y0 ∈ W ∧
      W ⊆ stripOf dir N ∧
      chartWeakDeriv W (planeDir d) (fun y => f (bubbleParam dir N y)) H := by
    intro y0 hy0
    obtain ⟨W0, W', σ, hW0, hW', hy0W, hW0S, hσ, hmap, -, hleft, hright⟩ :=
      local_inverse_bubble dir N hy0
    have himage : bubbleParam dir N '' W0 = W' ∩ σ ⁻¹' W0 := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨hmap hy, ?_⟩
        show σ (bubbleParam dir N y) ∈ W0
        rw [hleft y hy]
        exact hy
      · rintro ⟨hz, hz'⟩
        exact ⟨σ z, hz', hright z hz⟩
    have hopen : IsOpen (bubbleParam dir N '' W0) := by
      rw [himage]
      exact ((hσ 1).continuousOn).isOpen_inter_preimage hW' hW0
    have hinv : HasSmoothChartInverse W0 (bubbleParam dir N) := by
      refine ⟨hopen, σ, fun r => (hσ r).mono ?_, fun y hy => hleft y hy⟩
      rw [himage]
      exact inter_subset_left
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW0 y0 hy0W
    set W : Set PlaneCoord := Metric.ball y0 (ε / 2) with hW
    have hcl : closure W ⊆ Metric.closedBall y0 (ε / 2) := Metric.closure_ball_subset_closedBall
    have hcl0 : closure W ⊆ W0 :=
      hcl.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
    have hWc : IsCompact (closure W) :=
      (isCompact_closedBall y0 (ε / 2)).of_isClosed_subset isClosed_closure hcl
    have hK : IsCompact (bubbleParam dir N '' closure W) :=
      hWc.image (contDiff_bubbleParam dir N).continuous
    have hKd : bubbleParam dir N '' closure W ⊆ bubbleDisc := by
      rintro z ⟨y, hy, rfl⟩
      exact (bubbleParam_ne_zero dir N (hW0S (hcl0 hy))).1
    have hne : (bubbleParam dir N '' closure W).Nonempty :=
      ⟨_, y0, subset_closure (Metric.mem_ball_self (by linarith)), rfl⟩
    obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hz0n : ‖z0‖ < 1 := mem_ball_zero_iff.1 (hKd hz0)
    set ρ : ℝ := (‖z0‖ + 1) / 2 with hρ
    have hρ1 : ρ < 1 := by rw [hρ]; linarith
    set V : Set PlaneCoord := Metric.ball 0 ρ with hV
    have hVcl : closure V ⊆ Metric.closedBall 0 ρ := Metric.closure_ball_subset_closedBall
    have hVd : closure V ⊆ bubbleDisc := hVcl.trans (Metric.closedBall_subset_ball hρ1)
    have hVsub : V ⊆ bubbleDisc := subset_closure.trans hVd
    have hmapsV : MapsTo (bubbleParam dir N) (closure W) V := by
      intro y hy
      have h1 : ‖bubbleParam dir N y‖ ≤ ‖z0‖ := hmax ⟨y, hy, rfl⟩
      rw [hV, mem_ball_zero_iff, hρ]
      linarith
    have h := weakPullback W0 bubbleDisc hW0 isOpen_bubbleDisc (bubbleParam dir N)
      (fun _ => ((contDiff_bubbleParam dir N).of_le (by exact_mod_cast le_top)).contDiffOn)
      (fun y hy => (bubbleParam_ne_zero dir N (hW0S hy)).1) hinv W Metric.isOpen_ball
      ⟨hWc, hcl0⟩ V Metric.isOpen_ball
      ⟨(isCompact_closedBall (0 : PlaneCoord) ρ).of_isClosed_subset isClosed_closure hVcl, hVd⟩
      hmapsV 2 ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.exponentTwo f g
      (hf.mono_measure (Measure.restrict_mono hVsub le_rfl))
      (fun i => ⟨deriv_restrict Metric.isOpen_ball isOpen_bubbleDisc hVsub (hg i).1,
        (hg i).2.mono_measure (Measure.restrict_mono hVsub le_rfl)⟩) (planeDir d)
    exact ⟨W, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      (subset_closure.trans hcl0).trans hW0S, h⟩
  obtain ⟨g', hg'⟩ := weakDeriv_of_local (isOpen_stripOf dir N) (v := planeDir d)
    (f := fun y => f (bubbleParam dir N y)) fun y hy => by
      obtain ⟨W, hW, hyW, hWS, h⟩ := hlocal y hy
      exact ⟨W, hW, hyW, hWS, H, h⟩
  have he : g' =ᵐ[volume.restrict (stripOf dir N)] H := by
    refine ae_restrict_of_locally (isOpen_stripOf dir N) fun y hy => ?_
    obtain ⟨W, hW, hyW, hWS, h⟩ := hlocal y hy
    exact ⟨W, hW, hyW, extWd_unique hW (deriv_restrict hW (isOpen_stripOf dir N) hWS hg') h⟩
  exact extWd_congr hg' Filter.EventuallyEq.rfl he

/-- The disc weak equation implies the weak equation of the end operator on the strip. -/
theorem discImage_weak_pull {Surf A : Type} {S : ChartSystem Surf A} (e : CylindricalEnd ι S)
    (hsm : e.op.SmoothEllipticOn (stripOf e.direction e.start)) (discOp : ChartFirstOrder ι)
    (J : Matrix ι ι ℝ)
    (hid : ∀ y ∈ e.region.strip, ∀ (v : ι → ℝ) (dv : Fin 2 → ι → ℝ),
      e.op.onJet y v (cylinderJet e y dv) = bubbleTargetPull e.direction e.start J
        (fun _ => discOp.onJet (bubbleParam e.direction e.start y) v dv) y)
    {m : ℕ} {f : PlaneCoord → ι → ℝ} {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ j, HasChartWeakJet bubbleDisc (m + 1) 2 (fun x => f x j) (G j)) :
    e.op.WeakEquation (stripOf e.direction e.start)
      (fun y => f (bubbleParam e.direction e.start y))
      (fun y => Mmat e.direction e.start J y *ᵥ
        discImage discOp f G (bubbleParam e.direction e.start y)) := by
  have h0 : ∀ j, Memℒp (fun x => f x j) 2 (volume.restrict bubbleDisc) := by
    intro j
    have h00 : (0, 0) ∈ chartMultiIndices (m + 1) := extMem_idx.mpr (Nat.zero_le _)
    have h := (hG j _ h00)
    have hw : (fun x => f x j) =ᵐ[volume.restrict bubbleDisc] G j (0, 0) := h.1
    exact h.2.ae_eq hw.symm
  have h1 : ∀ j i, chartWeakDeriv bubbleDisc (planeDir i) (fun x => f x j) (G j (unit i)) ∧
      Memℒp (G j (unit i)) 2 (volume.restrict bubbleDisc) := by
    intro j i
    have hmem : unit i ∈ chartMultiIndices (m + 1) := by
      rw [extMem_idx]
      unfold unit
      split <;> simp
    exact ⟨jet_weakDeriv (hG j) i, (hG j _ hmem).2⟩
  refine weakEquation_of_weakDeriv e.op (isOpen_stripOf _ _) hsm
    (fun y => f (bubbleParam e.direction e.start y))
    (fun d y j => ∑ i, jac e.direction e.start i d y *
      G j (unit i) (bubbleParam e.direction e.start y))
    (fun y => Mmat e.direction e.start J y *ᵥ
      discImage discOp f G (bubbleParam e.direction e.start y))
    (fun d j => weakDeriv_pull e.direction e.start (fun x => f x j) (fun i => G j (unit i))
      (h0 j) (h1 j) d) ?_
  filter_upwards [ae_restrict_mem (isOpen_stripOf e.direction e.start).measurableSet] with y hy
  set z := bubbleParam e.direction e.start y with hz
  set dv : Fin 2 → ι → ℝ := fun i j => G j (unit i) z with hdv
  have hj : cylinderJet e y dv = fun d j => ∑ i, jac e.direction e.start i d y * G j (unit i) z := by
    funext d j
    simp only [cylinderJet, jac, hdv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h := hid y hy (f z) dv
  rw [hj, bubbleTargetPull_eq] at h
  exact h.symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
