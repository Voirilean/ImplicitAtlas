import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.RieszKernel
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Words

/-!
# Pointwise bounds for derivatives of a composition `y ↦ Φ (y, z y)`
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
  (chartWordDeriv chartWordDeriv_ofFn chartWordDeriv_eq_iteratedFDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product

/-- Expansion of a multilinear map on the plane along coordinate words. -/
theorem plane_expand {s : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin s => PlaneCoord) ℝ)
    (v : Fin s → PlaneCoord) :
    m v = ∑ w : Fin s → Fin 2, (∏ i, v i (w i)) * m (fun i => planeDir (w i)) := by
  classical
  have hv : ∀ i, v i = ∑ j : Fin 2, v i j • planeDir j := by
    intro i
    ext t
    fin_cases t <;> simp [planeDir, Fin.sum_univ_two]
  conv_lhs => rw [show v = fun i => ∑ j : Fin 2, v i j • planeDir j from funext hv]
  rw [m.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [m.map_smul_univ, smul_eq_mul]

theorem wordDeriv_perm {u : PlaneCoord → ℝ} (hu : ∀ m : ℕ, ContDiff ℝ m u)
    {l l' : List PlaneCoord} (h : l.Perm l') : chartWordDeriv l u = chartWordDeriv l' u := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    funext y
    show fderiv ℝ (chartWordDeriv _ u) y x = fderiv ℝ (chartWordDeriv _ u) y x
    rw [ih]
  | swap x y l => exact Embedding.Subcritical.chartWordDeriv_swap hu y x l
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The multi-index of a coordinate word. -/
def beta {s : ℕ} (w : Fin s → Fin 2) : ℕ × ℕ :=
  ((List.ofFn w).count 0, (List.ofFn w).count 1)

theorem count_two (l : List (Fin 2)) : l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    fin_cases a <;> simp [List.count_cons] <;> omega

theorem beta_sum {s : ℕ} (w : Fin s → Fin 2) : (beta w).1 + (beta w).2 = s := by
  simpa [beta] using count_two (List.ofFn w)

theorem wordDeriv_beta {u : PlaneCoord → ℝ} (hu : ∀ m : ℕ, ContDiff ℝ m u) {s : ℕ}
    (w : Fin s → Fin 2) :
    chartWordDeriv (List.ofFn fun i => planeDir (w i)) u =
      chartWordDeriv (chartDirectionWord (beta w)) u := by
  apply wordDeriv_perm hu
  have h : (List.ofFn w).Perm
      (List.replicate (beta w).1 0 ++ List.replicate (beta w).2 1) := by
    rw [List.perm_iff_count]
    intro a
    fin_cases a <;> simp [beta, List.count_replicate]
  have h' := h.map planeDir
  rw [List.map_ofFn, List.map_append, List.map_replicate, List.map_replicate] at h'
  exact h'

/-- The coordinate form of a word. -/
def basisForm {s : ℕ} (w : Fin s → Fin 2) :
    ContinuousMultilinearMap ℝ (fun _ : Fin s => PlaneCoord) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin s) ℝ).compContinuousLinearMap
    (fun i => EuclideanSpace.proj (w i))

theorem basisForm_apply {s : ℕ} (w : Fin s → Fin 2) (v : Fin s → PlaneCoord) :
    basisForm w v = ∏ i, v i (w i) := by
  simp [basisForm]

theorem abs_basisForm_le {s : ℕ} (w : Fin s → Fin 2) (v : Fin s → PlaneCoord) :
    |basisForm w v| ≤ ∏ i, ‖v i‖ := by
  rw [basisForm_apply, Finset.abs_prod]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  rw [← Real.norm_eq_abs]
  rw [EuclideanSpace.norm_eq]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖v i j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))

theorem iterated_scalar {u : PlaneCoord → ℝ} (hu : ∀ m : ℕ, ContDiff ℝ m u) {s : ℕ}
    (x : PlaneCoord) (v : Fin s → PlaneCoord) :
    iteratedFDeriv ℝ s u x v =
      ∑ w : Fin s → Fin 2, basisForm w v * chartWordDeriv (chartDirectionWord (beta w)) u x := by
  rw [plane_expand]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [basisForm_apply, ← chartWordDeriv_ofFn u hu s (fun i => planeDir (w i)) x, wordDeriv_beta hu]

theorem iterated_id_le {s : ℕ} (hs : 1 ≤ s) (x : PlaneCoord) (v : Fin s → PlaneCoord) :
    ‖iteratedFDeriv ℝ s (id : PlaneCoord → PlaneCoord) x v‖ ≤
      (if s = 1 then (1 : ℝ) else 0) * ∏ i, ‖v i‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rcases n with _ | n
  · rw [iteratedFDeriv_one_apply, fderiv_id]
    simp
  · have h : iteratedFDeriv ℝ (n + 1 + 1) (id : PlaneCoord → PlaneCoord) x v = 0 := by
      rw [iteratedFDeriv_succ_apply_right]
      have : (fun y => fderiv ℝ (id : PlaneCoord → PlaneCoord) y) =
          fun _ => ContinuousLinearMap.id ℝ PlaneCoord := by
        funext y
        exact fderiv_id
      rw [this, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      rfl
    rw [h, norm_zero]
    positivity

section Graph

variable {κ : Type} [Fintype κ]

/-- The graph map `y ↦ (y, z y)`. -/
def graphMap (z : κ → PlaneCoord → ℝ) : PlaneCoord → PlaneCoord × (κ → ℝ) :=
  fun y => (y, fun j => z j y)

theorem graph_contDiff {z : κ → PlaneCoord → ℝ} (hz : ∀ j (m : ℕ), ContDiff ℝ m (z j)) :
    ContDiff ℝ ∞ (graphMap z) :=
  contDiff_id.prod (contDiff_pi.2 fun j => contDiff_infty.2 (hz j))

theorem iterated_graph {z : κ → PlaneCoord → ℝ} (hz : ∀ j (m : ℕ), ContDiff ℝ m (z j)) {s : ℕ}
    (x : PlaneCoord) (v : Fin s → PlaneCoord) :
    iteratedFDeriv ℝ s (graphMap z) x v =
      (iteratedFDeriv ℝ s (id : PlaneCoord → PlaneCoord) x v,
        fun j => iteratedFDeriv ℝ s (z j) x v) := by
  have hg := graph_contDiff hz
  have h1 := (ContinuousLinearMap.fst ℝ PlaneCoord (κ → ℝ)).iteratedFDeriv_comp_left
    (hg.contDiffAt : ContDiffAt ℝ ∞ (graphMap z) x) (i := s) (by exact_mod_cast le_top)
  have h2 : ∀ j : κ, _ := fun j =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ PlaneCoord (κ → ℝ))).iteratedFDeriv_comp_left
      (hg.contDiffAt : ContDiffAt ℝ ∞ (graphMap z) x) (i := s) (by exact_mod_cast le_top)
  refine Prod.ext ?_ (funext fun j => ?_)
  · exact (congrArg (fun m => m v) h1).symm
  · exact (congrArg (fun m => m v) (h2 j)).symm

/-- The factor contributed by one block of a partition. -/
def valueBound (J : κ → ℕ × ℕ → PlaneCoord → ℝ) (s : ℕ)
    (t : Option (κ × (Fin s → Fin 2))) (x : PlaneCoord) : ℝ :=
  match t with
  | none => if s = 1 then 1 else 0
  | some t => |J t.1 (beta t.2) x|

theorem valueBound_nonneg (J : κ → ℕ × ℕ → PlaneCoord → ℝ) (s : ℕ)
    (t : Option (κ × (Fin s → Fin 2))) (x : PlaneCoord) : 0 ≤ valueBound J s t x := by
  cases t with
  | none =>
    simp only [valueBound]
    split_ifs <;> norm_num
  | some t => exact abs_nonneg _

theorem norm_iterated_graph_le {z : κ → PlaneCoord → ℝ} {J : κ → ℕ × ℕ → PlaneCoord → ℝ}
    (hz : ∀ j (m : ℕ), ContDiff ℝ m (z j)) {s : ℕ} (hs : 1 ≤ s) (x : PlaneCoord)
    (hJ : ∀ j (w : Fin s → Fin 2),
      chartWordDeriv (chartDirectionWord (beta w)) (z j) x = J j (beta w) x) :
    ‖iteratedFDeriv ℝ s (graphMap z) x‖ ≤ ∑ t, valueBound J s t x := by
  have hsum : ∑ t, valueBound J s t x =
      (if s = 1 then (1 : ℝ) else 0) + ∑ j, ∑ w : Fin s → Fin 2, |J j (beta w) x| := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun t _ => valueBound_nonneg J s t x) fun v => ?_
  rw [iterated_graph hz, Prod.norm_def, hsum, add_mul]
  have h1 := iterated_id_le hs x v
  have h2 : ‖fun j => iteratedFDeriv ℝ s (z j) x v‖ ≤
      (∑ j, ∑ w : Fin s → Fin 2, |J j (beta w) x|) * ∏ i, ‖v i‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [iterated_scalar (hz j), Finset.sum_mul]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => (∑ w : Fin s → Fin 2, |J j (beta w) x|) * ∏ i, ‖v i‖)
      (fun _ _ => by positivity) (Finset.mem_univ j))
    beta_reduce
    rw [Finset.sum_mul, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul, hJ j w, mul_comm]
    exact mul_le_mul_of_nonneg_left (abs_basisForm_le w v) (abs_nonneg _)
  refine max_le (h1.trans (le_add_of_nonneg_right (by positivity)))
    (h2.trans (le_add_of_nonneg_left ?_))
  split_ifs <;> positivity

/-- The chain rule bound: a derivative of `Φ ∘ graphMap z` is controlled by finitely many
products of derivatives of `z`. -/
theorem word_comp_bound {Φ : PlaneCoord × (κ → ℝ) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (Bd : ℕ → ℝ)
    (hBd : ∀ n p, ‖iteratedFDeriv ℝ n Φ p‖ ≤ Bd n) {z : κ → PlaneCoord → ℝ}
    {J : κ → ℕ × ℕ → PlaneCoord → ℝ} (hz : ∀ j (m : ℕ), ContDiff ℝ m (z j)) (α : ℕ × ℕ)
    (x : PlaneCoord) (hJ : ∀ j (β : ℕ × ℕ), β.1 + β.2 ≤ α.1 + α.2 →
      chartWordDeriv (chartDirectionWord β) (z j) x = J j β x) :
    ‖chartWordDeriv (chartDirectionWord α) (Φ ∘ graphMap z) x‖ ≤
      ∑ c : OrderedFinpartition (α.1 + α.2),
        ∑ f : (i : Fin c.length) → Option (κ × (Fin (c.partSize i) → Fin 2)),
          Bd c.length * ∏ i, valueBound J (c.partSize i) (f i) x := by
  classical
  have hg := graph_contDiff hz
  have hu : ∀ m : ℕ, ContDiff ℝ m (Φ ∘ graphMap z) := fun m =>
    (contDiff_infty.1 (hΦ.comp hg)) m
  have hlen : (chartDirectionWord α).length = α.1 + α.2 := by simp [chartDirectionWord]
  have hunit : ∀ v ∈ chartDirectionWord α, ‖v‖ = 1 := by
    intro v hv
    simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [planeDir]
  have h1 : ‖chartWordDeriv (chartDirectionWord α) (Φ ∘ graphMap z) x‖ ≤
      ‖iteratedFDeriv ℝ (α.1 + α.2) (Φ ∘ graphMap z) x‖ := by
    rw [chartWordDeriv_eq_iteratedFDeriv _ _ hu, ← hlen]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    have h2 : ∏ i : Fin (chartDirectionWord α).length, ‖(chartDirectionWord α).get i‖ = 1 :=
      Finset.prod_eq_one fun i _ => hunit _ (List.mem_iff_get.2 ⟨i, rfl⟩)
    rw [h2, mul_one]
  refine h1.trans ?_
  rw [iteratedFDeriv_comp hΦ.contDiffAt hg.contDiffAt (by exact_mod_cast le_top)]
  change ‖∑ c : OrderedFinpartition (α.1 + α.2), c.compAlongOrderedFinpartition
    (iteratedFDeriv ℝ c.length Φ (graphMap z x))
    (fun i => iteratedFDeriv ℝ (c.partSize i) (graphMap z) x)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
  rw [← Finset.mul_sum]
  have hB0 : 0 ≤ Bd c.length := (norm_nonneg _).trans (hBd _ (graphMap z x))
  refine mul_le_mul (hBd _ _) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB0
  refine le_trans ?_ (Fintype.prod_sum fun i t => valueBound J (c.partSize i) t x).le
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  refine norm_iterated_graph_le hz (c.partSize_pos i) x fun j w => hJ j _ ?_
  rw [beta_sum]
  exact c.partSize_le i

end Graph

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

end
