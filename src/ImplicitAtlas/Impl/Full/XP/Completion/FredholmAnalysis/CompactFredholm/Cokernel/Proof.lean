import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Patch
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.CompactLp
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Banach.Basic

/-!
# `∇^{0,1}` has finite dimensional cokernel

The patch solutions are glued with a partition of unity into an approximate right inverse whose
error is compact, so the range has finite codimension.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
  (exists_common_subseq)
open MeasureTheory Set Metric Filter Matrix
open scoped ENNReal Topology Classical

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)

/-- Rellich compactness on a patch, losing one derivative. -/
theorem patch_compact (c : PlaneCoord) (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 1 ≤ k)
    (vh : ℕ → PlaneCoord → ι → ℝ) (M : ℝ)
    (hv : ∀ n, IsChartSobolevVec (ball c (5 * r / 2)) k 2 (vh n))
    (hM : ∀ n, chartSobolevNormVec (ball c (5 * r / 2)) k 2 (vh n) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i j, N ≤ i → N ≤ j →
      chartSobolevNormVec (ball c (9 * r / 4)) (k - 1) 2
        (fun y => vh (φ i) y - vh (φ j) y) < ε := by
  have hp := sobolev_two
  set V := ball c (5 * r / 2) with hV
  set U := ball c (9 * r / 4) with hU
  have hVo : IsOpen V := isOpen_ball
  have hUo : IsOpen U := isOpen_ball
  have hUV : U ⊆ V := ball_subset_ball (by linarith)
  set ψ : ContDiffBump c := ⟨9 * r / 4, 12 * r / 5, by positivity, by linarith⟩ with hψ
  have hψc : ∀ m : ℕ, ContDiff ℝ m (ψ : PlaneCoord → ℝ) := fun m => ψ.contDiff
  have hψt : tsupport (ψ : PlaneCoord → ℝ) ⊆ V := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by rw [hψ]; dsimp only; linarith)
  have hψV : IsChartTestFunction V ψ := ⟨hψc, ψ.hasCompactSupport, hψt⟩
  have hψ1 : ∀ y ∈ U, ψ y = 1 := fun y hy =>
    ψ.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hjet : ∀ (n : ℕ) (x : ι), ∃ G, HasChartWeakJet V k 2 (fun y => vh n y x) G :=
    fun n x => hv n x
  choose G hG using hjet
  have hvM : ∀ n x, chartSobolevNorm V k 2 (fun y => vh n y x) ≤ M := fun n x =>
    le_trans (Finset.single_le_sum (f := fun x => chartSobolevNorm V k 2 (fun y => vh n y x))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x)) (hM n)
  have hM0 : ∀ (x : ι), 0 ≤ M := fun x => le_trans ENNReal.toReal_nonneg (hvM 0 x)
  set P : ι × (ℕ × ℕ) → (ℕ → ℕ) → Prop := fun κ φ => κ.2 ∈ chartMultiIndices (k - 1) →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      eLpNorm (fun y => G (φ i) κ.1 κ.2 y - G (φ j) κ.1 κ.2 y) 2 (volume.restrict U) <
        ENNReal.ofReal δ with hPdef
  have hPex : ∀ κ φ, StrictMono φ → ∃ v : ℕ → ℕ, StrictMono v ∧ P κ (φ ∘ v) := by
    rintro ⟨x, e⟩ φ _
    by_cases he : e ∈ chartMultiIndices (k - 1)
    swap
    · exact ⟨id, strictMono_id, fun h => absurd h he⟩
    have he' : e.1 + e.2 ≤ k - 1 := (Finset.mem_filter.1 he).2
    have hek : e.1 + e.2 ≤ k := le_trans he' (Nat.sub_le _ _)
    set w : ℕ → PlaneCoord → ℝ := fun n => G (φ n) x e with hw
    have hsh := fun n => jet_shift_iter hVo hp (hG (φ n) x) e hek
    have hw1 : ∀ n, IsChartSobolev V 1 2 (w n) ∧ chartSobolevNorm V 1 2 (w n) ≤ M := by
      intro n
      have h0 : IsChartSobolev V (k - (e.1 + e.2)) 2 (w n) := ⟨_, (hsh n).1⟩
      have h := chartSobolevNorm_mono_order hVo (m := 1) (by omega) hp h0
      exact ⟨h.1, h.2.trans ((hsh n).2.trans (hvM (φ n) x))⟩
    obtain ⟨C, hC⟩ := chartSobolevNorm_cutoff_le_core V hVo ψ hψc ψ.hasCompactSupport hψt
      (k := 1) (k' := 1) le_rfl hp
    have hb : ∃ B' : ℝ, ∀ n, chartSobolevNorm V 1 2 (fun y => ψ y * w n y) ≤ B' :=
      ⟨|C| * M, fun n => ((hC _ (hw1 n).1).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        ENNReal.toReal_nonneg)).trans (mul_le_mul_of_nonneg_left (hw1 n).2 (abs_nonneg _))⟩
    obtain ⟨v, hv1, hv2⟩ := lp_compact_cutoff hVo ψ hψV hp w (fun n => (hw1 n).1) hb
    refine ⟨v, hv1, fun _ δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := hv2 δ hδ
    refine ⟨N, fun i j hi hj => lt_of_le_of_lt ?_ (hN i j hi hj)⟩
    have e1 : (fun y => G ((φ ∘ v) i) x e y - G ((φ ∘ v) j) x e y)
        =ᵐ[volume.restrict U] fun y => ψ y * (w (v i) y - w (v j) y) := by
      filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
      rw [hψ1 y hy, one_mul]
      rfl
    rw [eLpNorm_congr_ae e1]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)
  have hPmono : ∀ κ φ v, P κ φ → StrictMono v → P κ (φ ∘ v) := by
    intro κ φ v h hv' he δ hδ
    obtain ⟨N, hN⟩ := h he δ hδ
    exact ⟨N, fun i j hi hj => hN _ _ (hi.trans (hv'.id_le i)) (hj.trans (hv'.id_le j))⟩
  set s : Finset (ι × (ℕ × ℕ)) := Finset.univ ×ˢ chartMultiIndices (k - 1) with hs
  obtain ⟨φ, hφ, hP⟩ := exists_common_subseq P hPex hPmono s
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  set δ : ℝ := ε / (s.card + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hN : ∀ κ ∈ s, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      eLpNorm (fun y => G (φ i) κ.1 κ.2 y - G (φ j) κ.1 κ.2 y) 2 (volume.restrict U) <
        ENNReal.ofReal δ := fun κ hκ =>
    hP κ hκ (Finset.mem_product.1 hκ).2 δ hδ
  choose! N hN using hN
  refine ⟨s.sup N, fun i j hi hj => ?_⟩
  have hterm : ∀ x : ι, chartSobolevNorm U (k - 1) 2 (fun y => (vh (φ i) y - vh (φ j) y) x) ≤
      ∑ e ∈ chartMultiIndices (k - 1), δ := by
    intro x
    have hmono : chartMultiIndices (k - 1) ⊆ chartMultiIndices k := by
      intro ab hab
      have h := Finset.mem_filter.1 hab
      simp only [Finset.mem_product, Finset.mem_range] at h
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, by omega⟩
    have hlow : ∀ n, HasChartWeakJet U (k - 1) 2 (fun y => vh n y x) (G n x) := fun n ab hab =>
      jet_restrict hUo hVo hUV (hG n x) ab (hmono hab)
    have hd := addJet U hUo (k - 1) 2 hp _ _ _ _ (hlow (φ i))
      (smulJet U (k - 1) 2 (-1) _ _ (hlow (φ j)))
    have hf : (fun y => (vh (φ i) y - vh (φ j) y) x) =
        fun y => vh (φ i) y x + -1 * vh (φ j) y x := by
      funext y
      rw [Pi.sub_apply]
      ring
    rw [hf, norm_eq_jet hUo hd]
    refine ((jetNormBounds U hUo (k - 1) 2 hp _ fun ab hab => (hd ab hab).2).2).trans
      (Finset.sum_le_sum fun e he => ?_)
    have hκ : (x, e) ∈ s := Finset.mem_product.2 ⟨Finset.mem_univ _, he⟩
    have h := hN (x, e) hκ i j ((Finset.le_sup hκ).trans hi) ((Finset.le_sup hκ).trans hj)
    have e1 : (fun y => G (φ i) x e y + -1 * G (φ j) x e y) =
        fun y => G (φ i) x e y - G (φ j) x e y := by
      funext y
      ring
    rw [e1]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le h.le
  refine lt_of_le_of_lt (Finset.sum_le_sum fun x _ => hterm x) ?_
  have hcard : (∑ _x : ι, ∑ _e ∈ chartMultiIndices (k - 1), δ) = (s.card : ℝ) * δ := by
    rw [hs, Finset.card_product, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [hcard, hδdef, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

theorem solve_add_ae (J0 : Matrix ι ι ℝ) {c : PlaneCoord} {ρ : ℝ} {g g' : PlaneCoord → ι → ℝ}
    (h : ∀ i, Integrable fun y => g y i) (h' : ∀ i, Integrable fun y => g' y i)
    (hs : ∀ y ∉ closedBall c ρ, g y = 0) (hs' : ∀ y ∉ closedBall c ρ, g' y = 0) (ρ' : ℝ) :
    ∀ᵐ x ∂volume.restrict (closedBall c ρ'),
      solve J0 (fun y => g y + g' y) x = solve J0 g x + solve J0 g' x := by
  have ht : ∀ᵐ x ∂volume.restrict (closedBall c ρ'), ∀ (t : Fin 2) (i : ι),
      solT t (fun y => g y i + g' y i) x =
        solT t (fun y => g y i) x + solT t (fun y => g' y i) x :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun i => solT_add (h i) (h' i) (c := c) (ρ := ρ)
      (fun y hy => by rw [hs y hy]; rfl) (fun y hy => by rw [hs' y hy]; rfl) t ρ'
  filter_upwards [ht] with x hx
  funext i
  have e : ∀ (t : Fin 2) (j : ι), solT t (fun y => (g y + g' y) j) x =
      solT t (fun y => g y j) x + solT t (fun y => g' y j) x := fun t j => hx t j
  simp only [solve, Pi.add_apply]
  have e' : ∀ (t : Fin 2) (j : ι), solT t (fun y => g y j + g' y j) x =
      solT t (fun y => g y j) x + solT t (fun y => g' y j) x := hx
  simp only [e', mul_add, Finset.sum_add_distrib]
  ring

theorem solve_smul (J0 : Matrix ι ι ℝ) (t : ℝ) (g : PlaneCoord → ι → ℝ) (x : PlaneCoord) :
    solve J0 (fun y => t • g y) x = t • solve J0 g x := by
  funext i
  simp only [solve, Pi.smul_apply, smul_eq_mul, solT_smul]
  have e : (∑ j, J0 i j * (t * solT 1 (fun z => g z j) x)) =
      t * ∑ j, J0 i j * solT 1 (fun z => g z j) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  ring

theorem glue_sub (T : BundleCocycle B.S ι) (c : A) (u u' : PlaneCoord → ι → ℝ) (b : A)
    (y : PlaneCoord) :
    glue B T c (fun z => u z - u' z) b y = glue B T c u b y - glue B T c u' b y := by
  unfold glue
  split_ifs
  · exact Matrix.mulVec_sub _ _ _
  · rw [sub_zero]

/-! ### The patches and the partition of unity -/

/-- A finite family of patches whose small discs cover all cores. -/
theorem exists_patches :
    ∃ (t : Type) (_ : Fintype t) (a : t → A) (c : t → PlaneCoord) (r : t → ℝ),
      (∀ j, 0 < r j) ∧ (∀ j, closedBall (c j) (4 * r j) ⊆ B.S.core (a j)) ∧
      (∀ j, ∀ y ∈ ball (c j) (4 * r j), (frameP B (a j) (c j) y).det ≠ 0) ∧
      ∀ b : A, ∀ y ∈ B.S.core b, ∃ j, (B.S.chart b).symm y ∈ (B.S.chart (a j)).source ∧
        B.S.chart (a j) ((B.S.chart b).symm y) ∈ ball (c j) (r j) := by
  have data : ∀ (b : A) (y : closure (B.S.core b)), ∃ (a : A) (c : PlaneCoord) (r ρ : ℝ),
      0 < r ∧ 0 < ρ ∧ closedBall c (4 * r) ⊆ B.S.core a ∧
      (∀ z ∈ ball c (4 * r), (frameP B a c z).det ≠ 0) ∧
      closedBall (y : PlaneCoord) ρ ⊆ B.S.overlap b a ∩ B.S.change b a ⁻¹' ball c r := by
    intro b y
    have hy : (y : PlaneCoord) ∈ (B.S.chart b).target := (B.S.relCompact_core b).2 y.2
    obtain ⟨a, ha, hac⟩ := B.S.core_cover ((B.S.chart b).symm y)
    obtain ⟨r, hr, hsub, hdet⟩ := exists_patch B a hac
    have hopen : IsOpen (B.S.overlap b a ∩ B.S.change b a ⁻¹'
        ball (B.S.chart a ((B.S.chart b).symm y)) r) :=
      (B.smoothAtlas 0 b a).continuousOn.isOpen_inter_preimage (B.hasOpenOverlaps b a)
        isOpen_ball
    have hmem : (y : PlaneCoord) ∈ B.S.overlap b a ∩ B.S.change b a ⁻¹'
        ball (B.S.chart a ((B.S.chart b).symm y)) r := by
      refine ⟨(mem_overlap B).2 ⟨hy, ha⟩, ?_⟩
      show B.S.chart a ((B.S.chart b).symm y) ∈ ball (B.S.chart a ((B.S.chart b).symm y)) r
      exact mem_ball_self hr
    obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
    exact ⟨a, _, r, ρ, hr, hρ, hsub, hdet, h⟩
  choose a c r ρ hr hρ hsub hdet hball using data
  have hfin : ∀ b : A, ∃ t : Finset (closure (B.S.core b)),
      closure (B.S.core b) ⊆ ⋃ y ∈ t, ball (y : PlaneCoord) (ρ b y) := fun b =>
    (B.S.relCompact_core b).1.elim_finite_subcover
      (fun y : closure (B.S.core b) => ball (y : PlaneCoord) (ρ b y)) (fun _ => isOpen_ball)
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hρ _ _)⟩)
  choose t ht using hfin
  refine ⟨Σ b : A, t b, inferInstance, fun j => a j.1 j.2.1, fun j => c j.1 j.2.1,
    fun j => r j.1 j.2.1, fun j => hr _ _, fun j => hsub _ _, fun j => hdet _ _,
    fun b y hy => ?_⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 (ht b (subset_closure hy))
  obtain ⟨hzt, hyz⟩ := mem_iUnion.1 hz
  have h := hball b z (ball_subset_closedBall hyz)
  exact ⟨⟨b, z, hzt⟩, ((mem_overlap B).1 h.1).2, h.2⟩

section Partition

variable {t : Type} [Fintype t] (a : t → A) (c : t → PlaneCoord) (r : t → ℝ) (hr : ∀ j, 0 < r j)

def bump (j : t) : ContDiffBump (c j) :=
  ⟨r j, 2 * r j, hr j, by linarith [hr j]⟩

/-- The bump of the patch `j` as a function on the surface. -/
def beta (j : t) (x : Surf) : ℝ :=
  if x ∈ (B.S.chart (a j)).source then bump c r hr j (B.S.chart (a j) x) else 0

def total (x : Surf) : ℝ := ∑ j, beta B a c r hr j x

/-- The partition of unity, read in the chart of its patch. -/
def chi (j : t) (y : PlaneCoord) : ℝ :=
  beta B a c r hr j ((B.S.chart (a j)).symm y) / total B a c r hr ((B.S.chart (a j)).symm y)

theorem beta_nonneg (j : t) (x : Surf) : 0 ≤ beta B a c r hr j x := by
  unfold beta
  split_ifs
  · exact (bump c r hr j).nonneg
  · exact le_rfl

theorem one_le_total
    (hcov : ∀ b : A, ∀ y ∈ B.S.core b, ∃ j, (B.S.chart b).symm y ∈ (B.S.chart (a j)).source ∧
      B.S.chart (a j) ((B.S.chart b).symm y) ∈ ball (c j) (r j))
    (b : A) (y : PlaneCoord) (hy : y ∈ B.S.core b) :
    1 ≤ total B a c r hr ((B.S.chart b).symm y) := by
  obtain ⟨j, hs, hb⟩ := hcov b y hy
  have h1 : beta B a c r hr j ((B.S.chart b).symm y) = 1 := by
    unfold beta
    rw [if_pos hs]
    exact (bump c r hr j).one_of_mem_closedBall (ball_subset_closedBall hb)
  rw [← h1]
  exact Finset.single_le_sum (f := fun j => beta B a c r hr j ((B.S.chart b).symm y))
    (fun j _ => beta_nonneg B a c r hr j _) (Finset.mem_univ j)

theorem smooth_beta (hsub : ∀ j, closedBall (c j) (4 * r j) ⊆ B.S.core (a j)) (j : t) (b : A)
    (m : ℕ) :
    ContDiffOn ℝ m (fun y => beta B a c r hr j ((B.S.chart b).symm y)) (B.S.chart b).target := by
  set K := closedBall (c j) (2 * r j) with hK
  have hKt : K ⊆ (B.S.chart (a j)).target :=
    (closedBall_subset_closedBall (by linarith [hr j])).trans
      ((hsub j).trans (extCore_sub B (a j)))
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : y ∈ reach B (a j) b K
  · have ho := (reach_overlap B hKt hy h).1
    have hopen := B.hasOpenOverlaps b (a j)
    have h1 : ContDiffOn ℝ m (fun z => bump c r hr j (B.S.change b (a j) z))
        (B.S.overlap b (a j)) := by
      have hb : ContDiff ℝ m (bump c r hr j : PlaneCoord → ℝ) := (bump c r hr j).contDiff
      exact hb.comp_contDiffOn (B.smoothAtlas m b (a j))
    refine (h1.contDiffAt (hopen.mem_nhds ho)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ho] with z hz
    exact if_pos ((mem_overlap B).1 hz).2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_compl_reach B (a j) b (isCompact_closedBall _ _) hKt).mem_nhds
      ⟨hy, h⟩] with z hz
    unfold beta
    split_ifs with hs
    · refine (bump c r hr j).zero_of_le_dist ?_
      have hzo : z ∈ B.S.overlap b (a j) := (mem_overlap B).2 ⟨hz.1, hs⟩
      by_contra hlt
      exact hz.2 (mem_reach B hzo (mem_closedBall.2 (le_of_lt (not_le.1 hlt))))
    · rfl

theorem smooth_chi (hsub : ∀ j, closedBall (c j) (4 * r j) ⊆ B.S.core (a j))
    (hcov : ∀ b : A, ∀ y ∈ B.S.core b, ∃ j, (B.S.chart b).symm y ∈ (B.S.chart (a j)).source ∧
      B.S.chart (a j) ((B.S.chart b).symm y) ∈ ball (c j) (r j))
    (j : t) (m : ℕ) : ContDiffOn ℝ m (chi B a c r hr j) (ball (c j) (4 * r j)) := by
  have hcore : ball (c j) (4 * r j) ⊆ B.S.core (a j) := ball_subset_closedBall.trans (hsub j)
  have ht := hcore.trans (extCore_sub B (a j))
  refine ContDiffOn.div ((smooth_beta B a c r hr hsub j (a j) m).mono ht) ?_ fun y hy => ?_
  · exact ContDiffOn.sum fun i _ => (smooth_beta B a c r hr hsub i (a j) m).mono ht
  · exact (lt_of_lt_of_le one_pos (one_le_total B a c r hr hcov (a j) y (hcore hy))).ne'

theorem chi_zero (hsub : ∀ j, closedBall (c j) (4 * r j) ⊆ B.S.core (a j)) (j : t)
    (y : PlaneCoord) (hy : y ∈ ball (c j) (4 * r j)) (h : y ∉ closedBall (c j) (2 * r j)) :
    chi B a c r hr j y = 0 := by
  have ht : y ∈ (B.S.chart (a j)).target :=
    extCore_sub B (a j) (hsub j (ball_subset_closedBall hy))
  have hb : beta B a c r hr j ((B.S.chart (a j)).symm y) = 0 := by
    unfold beta
    rw [if_pos ((B.S.chart (a j)).map_target ht), (B.S.chart (a j)).right_inv ht]
    exact (bump c r hr j).zero_of_le_dist (le_of_lt (not_le.1 fun h' => h (mem_closedBall.2 h')))
  unfold chi
  rw [hb, zero_div]

/-- The cut off datum of a patch, transported back, is the partition coefficient times the
section. -/
theorem chi_transport (hsub : ∀ j, closedBall (c j) (4 * r j) ⊆ B.S.core (a j)) (j : t)
    (b : A) {y : PlaneCoord} (hy : y ∈ B.S.overlap b (a j)) :
    chi B a c r hr j (B.S.change b (a j) y) =
      beta B a c r hr j ((B.S.chart b).symm y) / total B a c r hr ((B.S.chart b).symm y) := by
  have h3 := (extChange_back B b (a j) hy).2.2
  unfold chi
  rw [h3]

end Partition

/-! ### The main theorem -/

theorem proved :
    ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
      ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
      (D : W →L[ℝ] Y), ActsAsOperator B k RW RY D →
      FiniteDimensional ℝ (Y ⧸ LinearMap.range D.toLinearMap) := by
  intro Surf A ι _ _ _ B k hk W Y _ _ _ _ _ _ RW RY D hD
  have hk6 : 6 ≤ k := hk
  have hp := sobolev_two
  have hFs : B.F.IsSmooth := smooth_target B
  obtain ⟨t, _, a, c, r, hr, hsub, hdet, hcov⟩ := exists_patches B
  set χ := fun j => chi B a c r hr j with hχdef
  have hχs : ∀ j, ∀ m : ℕ, ContDiffOn ℝ m (χ j) (ball (c j) (4 * r j)) := fun j m =>
    smooth_chi B a c r hr hsub hcov j m
  have hχ0 : ∀ j, ∀ y ∈ ball (c j) (4 * r j), y ∉ closedBall (c j) (2 * r j) → χ j y = 0 :=
    fun j => chi_zero B a c r hr hsub j
  obtain ⟨c1, c2, hc1, hc2, hYn⟩ := RY.norm_equiv
  have hsW : ∀ (f : Y) (j : t), IsChartSobolevVec (B.S.core (a j)) (k - 1) 2 (RY.sec f (a j)) :=
    fun f j => (RY.mem f).2 (a j)
  choose Cs hCs hsol using fun j =>
    patch_solve B (a j) (c j) (r j) (hr j) (hsub j) (hdet j) k hk6
  choose Cm hCm hmw hmh hms using fun j =>
    patch_multipliers B (a j) (c j) (r j) (χ j) (hr j) (hsub j) (hχs j) k
  set s : t → Y → PlaneCoord → ι → ℝ := fun j f => RY.sec f (a j) with hsdef
  set g : t → Y → PlaneCoord → ι → ℝ := fun j f => gfun B (a j) (c j) (r j) (s j f) with hgdef
  have hgi : ∀ j f i, Integrable fun y => g j f y i := fun j f => (hsol j _ (hsW f j)).1
  choose vh hvC hvS hvN hvae hveq using fun j (f : Y) => (hsol j _ (hsW f j)).2
  set w : t → Y → PlaneCoord → ι → ℝ := fun j f =>
    wfun B (a j) (c j) (r j) (χ j) (vh j f) with hwdef
  set h : t → Y → PlaneCoord → ι → ℝ := fun j f =>
    hfun B (a j) (c j) (r j) (χ j) (vh j f) with hhdef
  set σ : t → Y → PlaneCoord → ι → ℝ := fun j f => sfun (c j) (r j) (χ j) (s j f) with hσdef
  set K0 : t → Set PlaneCoord := fun j => closedBall (c j) (2 * r j) with hK0
  set U9 : t → Set PlaneCoord := fun j => ball (c j) (9 * r j / 4) with hU9
  have hKc : ∀ j, IsCompact (K0 j) := fun j => isCompact_closedBall _ _
  have hKU : ∀ j, K0 j ⊆ U9 j := fun j => closedBall_subset_ball (by linarith [hr j])
  have h9V : ∀ j, U9 j ⊆ ball (c j) (5 * r j / 2) := fun j =>
    ball_subset_ball (by linarith [hr j])
  have hU9c : ∀ j, U9 j ⊆ B.S.core (a j) := fun j =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr j]))).trans
      (hsub j)
  have hKcore : ∀ j, K0 j ⊆ B.S.core (a j) := fun j => (hKU j).trans (hU9c j)
  have hKt : ∀ j, K0 j ⊆ (B.S.chart (a j)).target := fun j =>
    (hKcore j).trans (extCore_sub B (a j))
  have hw0 : ∀ j f, ∀ z ∉ K0 j, w j f z = 0 := fun j f z hz =>
    wfun_zero B (a j) (c j) (r j) (χ j) (hr j) (hχ0 j) _ z hz
  have hh0 : ∀ j f, ∀ z ∉ K0 j, h j f z = 0 := fun j f z hz =>
    hfun_zero B (a j) (c j) (r j) (χ j) (hr j) (hχ0 j) _ z hz
  have hσ0 : ∀ j f, ∀ z ∉ K0 j, σ j f z = 0 := fun j f z hz =>
    sfun_zero (c j) (r j) (χ j) (hr j) (hχ0 j) _ z hz
  have hwS : ∀ j f, IsChartSobolevVec (U9 j) k 2 (w j f) := fun j f => hmw j _ (hvS j f)
  have hvl : ∀ j f, IsChartSobolevVec (U9 j) (k - 1) 2 (vh j f) := fun j f i =>
    (chartSobolevNorm_mono_order isOpen_ball (Nat.sub_le k 1) hp
      ⟨_, jet_restrict isOpen_ball isOpen_ball (h9V j) (hvS j f i).choose_spec⟩).1
  have hhS : ∀ j f, IsChartSobolevVec (U9 j) (k - 1) 2 (h j f) := fun j f =>
    (hmh j _ (hvl j f)).1
  have hσS : ∀ j f, IsChartSobolevVec (U9 j) (k - 1) 2 (σ j f) := fun j f =>
    hms j _ (hsW f j)
  -- membership of the glued sections
  have hmemW : ∀ j f, glue B B.T (a j) (w j f) ∈ sobolevSections B.S B.T k 2 := by
    intro j f
    refine ⟨glue_compatible B B.T (a j) _, fun b => ?_⟩
    obtain ⟨_, _, hb⟩ := glue_bound B B.T B.smoothT (a j) b (hKc j) isOpen_ball (hKU j)
      (hU9c j) k
    exact (hb _ (hw0 j f) (hwS j f)).1
  have hbF : ∀ j b, ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord → ι → ℝ, (∀ z ∉ K0 j, u z = 0) →
      IsChartSobolevVec (U9 j) (k - 1) 2 u →
      IsChartSobolevVec (B.S.core b) (k - 1) 2 (glue B B.F (a j) u b) ∧
        chartSobolevNormVec (B.S.core b) (k - 1) 2 (glue B B.F (a j) u b) ≤
          C * chartSobolevNormVec (U9 j) (k - 1) 2 u := fun j b =>
    glue_bound B B.F hFs (a j) b (hKc j) isOpen_ball (hKU j) (hU9c j) (k - 1)
  have hmemF : ∀ j (u : PlaneCoord → ι → ℝ), (∀ z ∉ K0 j, u z = 0) →
      IsChartSobolevVec (U9 j) (k - 1) 2 u →
      glue B B.F (a j) u ∈ sobolevSections B.S B.F (k - 1) 2 := by
    intro j u hu huS
    refine ⟨glue_compatible B B.F (a j) _, fun b => ?_⟩
    obtain ⟨_, _, hb⟩ := hbF j b
    exact (hb _ hu huS).1
  choose ξ hξ using fun j f => RW.surj _ (hmemW j f)
  choose φ hφ using fun j f => RY.surj _ (hmemF j _ (hσ0 j f) (hσS j f))
  choose Kf hKf using fun j f => RY.surj _ (hmemF j _ (hh0 j f) (hhS j f))
  -- the identity `D ξ = φ + K f`
  have hDξ : ∀ j f, D (ξ j f) = φ j f + Kf j f := by
    intro j f
    set ρ : SectionFamily A ι := glue B B.T (a j) (w j f) with hρ
    have hwC : ContDiffOn ℝ 1 (w j f) (B.S.chart (a j)).target :=
      smooth_wfun B (a j) (c j) (r j) (χ j) (hr j) (hsub j) (hχs j) (hχ0 j) _ (hvC j f)
    have hρC : ∀ b, ContDiffOn ℝ 1 (ρ b) (B.S.chart b).target := fun b =>
      glue_smooth B B.T B.smoothT (a j) b (hKc j) (hKt j) (hw0 j f) 1 hwC
    set e : PlaneCoord → ι → ℝ := (B.localOperator (a j)).applySmooth (w j f) with he
    have happ0 : ∀ (b : A) (u : PlaneCoord → ι → ℝ) (y : PlaneCoord), u =ᶠ[𝓝 y] 0 →
        (B.localOperator b).applySmooth u y = 0 := by
      intro b u y hu
      have hd : fderiv ℝ u y = 0 := by
        rw [hu.fderiv_eq]
        exact fderiv_const_apply 0
      unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
      rw [hd, hu.self_of_nhds]
      simp
    have he0 : ∀ z ∉ K0 j, e z = 0 := by
      intro z hz
      refine happ0 _ _ _ ?_
      filter_upwards [(hKc j).isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact hw0 j f y hy
    have hcompat : IsCompatibleFamily B.S B.T ρ := glue_compatible B B.T (a j) _
    have happ : ∀ b, ∀ y ∈ (B.S.chart b).target,
        (B.localOperator b).applySmooth (ρ b) y = glue B B.F (a j) e b y := by
      intro b y hy
      by_cases hr' : y ∈ reach B (a j) b (K0 j)
      · have ho := (reach_overlap B (hKt j) hy hr').1
        obtain ⟨h1, h2, h3⟩ := extChange_back B b (a j) ho
        set z := B.S.change b (a j) y with hz
        have hzt : z ∈ (B.S.chart (a j)).target := h2.1
        have hback : B.S.change (a j) b z = y := h1
        have hT := localOperator_transform_of_compatible B ρ hcompat hρC (a j) b h2
        rw [hback] at hT
        have heq : ρ (a j) =ᶠ[𝓝 z] w j f := by
          filter_upwards [(B.S.isOpen_target (a j)).mem_nhds hzt] with x hx
          exact glue_self B B.T (a j) _ hx
        have hez : (B.localOperator (a j)).applySmooth (ρ (a j)) z = e z := by
          rw [he]
          unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
          rw [heq.fderiv_eq, heq.self_of_nhds]
        rw [hT, hez, h3]
        exact (if_pos ho).symm
      · have h0 : ρ b =ᶠ[𝓝 y] 0 := by
          filter_upwards [(isOpen_compl_reach B (a j) b (hKc j) (hKt j)).mem_nhds ⟨hy, hr'⟩]
            with x hx
          exact glue_eq_zero B B.T (hw0 j f) hx.2
        rw [happ0 b _ y h0, glue_eq_zero B B.F he0 hr']
    have heae : e =ᵐ[volume.restrict (B.S.core (a j))] fun y => σ j f y + h j f y := by
      have h1 := patch_apply B (a j) (c j) (r j) (χ j) (hr j) (hsub j) (hχs j) (hχ0 j) (hdet j)
        (s j f) (vh j f) (hvC j f) (hveq j f)
      exact h1
    have hsum0 : ∀ z ∉ B.S.core (a j), σ j f z + h j f z = 0 := fun z hz => by
      rw [hσ0 j f z (fun h' => hz (hKcore j h')), hh0 j f z (fun h' => hz (hKcore j h')),
        add_zero]
    have hD1 : ∀ b, RY.sec (D (ξ j f)) b =ᵐ[volume.restrict (B.S.core b)]
        fun y => RY.sec (φ j f) b y + RY.sec (Kf j f) b y := by
      intro b
      have hbt := extCore_sub B b
      have hξb : RW.sec (ξ j f) b =ᵐ[volume.restrict (B.S.core b)] ρ b := hξ j f b
      have hweak := extWeak B b (hρC b) hξb
        (EventuallyEq.refl _ fun x => (B.localOperator b).applySmooth (ρ b) x)
      have h1 := extWeak_unique B b (hD (ξ j f) b) hweak
      have h2 : (fun x => (B.localOperator b).applySmooth (ρ b) x)
          =ᵐ[volume.restrict (B.S.core b)] glue B B.F (a j) e b := by
        filter_upwards [ae_restrict_mem (B.S.isOpen_core b).measurableSet] with x hx
        exact happ b x (hbt hx)
      have h3 := glue_ae B B.F (a j) b (u := e) (u' := fun y => σ j f y + h j f y)
        (fun z hz => he0 z fun h' => hz (hKcore j h')) hsum0 heae
      have h4 := ae_restrict_of_ae_restrict_of_subset hbt h3
      filter_upwards [h1, h2, h4, hφ j f b, hKf j f b] with x e1 e2 e3 e4 e5
      rw [e1, e2, e3, e4, e5]
      exact glue_add B B.F (a j) _ _ b x
    refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
    filter_upwards [hD1 b] with x hx
    rw [map_sub, map_add]
    show RY.sec (D (ξ j f)) b x - (RY.sec (φ j f) b x + RY.sec (Kf j f) b x) = 0
    rw [hx, sub_self]
  -- the sum of the `φ j f` is `f`
  have hφsum : ∀ f, ∑ j, φ j f = f := by
    intro f
    refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
    have hbt := extCore_sub B b
    have hj : ∀ j, ∀ᵐ y ∂volume.restrict (B.S.core b), RY.sec (φ j f) b y =
        (beta B a c r hr j ((B.S.chart b).symm y) /
          total B a c r hr ((B.S.chart b).symm y)) • RY.sec f b y := by
      intro j
      have hcomp := (RY.mem f).1 b (a j)
      have hcomp' := (ae_restrict_iff' (B.hasOpenOverlaps b (a j)).measurableSet).1 hcomp
      filter_upwards [hφ j f b, ae_restrict_of_ae hcomp',
        ae_restrict_mem (B.S.isOpen_core b).measurableSet] with y e1 e2 hy
      rw [e1]
      have hyt := hbt hy
      by_cases ho : y ∈ B.S.overlap b (a j)
      swap
      · have hb0 : beta B a c r hr j ((B.S.chart b).symm y) = 0 :=
          if_neg fun hs => ho ((mem_overlap B).2 ⟨hyt, hs⟩)
        rw [hb0, zero_div, zero_smul]
        exact if_neg ho
      have hsec : RY.sec f (a j) (B.S.change b (a j) y) =
          B.F.trans b (a j) ((B.S.chart b).symm y) *ᵥ RY.sec f b y := e2 ho
      obtain ⟨_, hxa⟩ := (mem_overlap B).1 ho
      have hxb : (B.S.chart b).symm y ∈ (B.S.chart b).source := (B.S.chart b).map_target hyt
      have hχz := chi_transport B a c r hr hsub j b ho
      have hσz : σ j f (B.S.change b (a j) y) =
          χ j (B.S.change b (a j) y) • RY.sec f (a j) (B.S.change b (a j) y) := by
        show sfun (c j) (r j) (χ j) (s j f) (B.S.change b (a j) y) = _
        unfold sfun
        split_ifs with hz
        · rfl
        · have hχ00 : χ j (B.S.change b (a j) y) = 0 := by
            show chi B a c r hr j (B.S.change b (a j) y) = 0
            rw [hχz]
            have hzt : B.S.change b (a j) y ∈ (B.S.chart (a j)).target :=
              (extChange_back B b (a j) ho).2.1.1
            have hb0 : beta B a c r hr j ((B.S.chart b).symm y) = 0 := by
              unfold beta
              rw [if_pos hxa]
              refine (bump c r hr j).zero_of_le_dist (le_of_lt (not_le.1 fun h' => hz ?_))
              exact mem_ball.2 (lt_of_le_of_lt h'
                (show 2 * r j < 5 * r j / 2 by linarith [hr j]))
            rw [hb0, zero_div]
          rw [hχ00, zero_smul]
      have hg : glue B B.F (a j) (σ j f) b y =
          B.F.trans (a j) b ((B.S.chart b).symm y) *ᵥ σ j f (B.S.change b (a j) y) := if_pos ho
      rw [hg, hσz, hsec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        B.F.trans_comp b (a j) b _ hxb hxa hxb, B.F.trans_self b _ hxb, Matrix.one_mulVec]
      exact congrArg (fun q : ℝ => q • RY.sec f b y) hχz
    have hall := ae_all_iff.2 hj
    filter_upwards [hall, ae_restrict_mem (B.S.isOpen_core b).measurableSet] with y e1 hy
    have htot := one_le_total B a c r hr hcov b y hy
    rw [map_sub, map_sum]
    show (∑ j, RY.sec (φ j f)) b y - RY.sec f b y = 0
    rw [Finset.sum_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun j _ => e1 j, ← Finset.sum_smul, ← Finset.sum_div]
    have h1 : (∑ j, beta B a c r hr j ((B.S.chart b).symm y)) /
        total B a c r hr ((B.S.chart b).symm y) = 1 :=
      div_self (lt_of_lt_of_le one_pos htot).ne'
    rw [h1, one_smul, sub_self]
  -- linearity, bounds and compactness of `K j`
  have hKlin_add : ∀ j f f', Kf j (f + f') = Kf j f + Kf j f' := by
    intro j f f'
    have hs' : s j (f + f') = fun y => s j f y + s j f' y := by
      show RY.sec (f + f') (a j) = fun y => RY.sec f (a j) y + RY.sec f' (a j) y
      rw [map_add]
      rfl
    have hg' : g j (f + f') = fun y => g j f y + g j f' y := by
      funext y
      show gfun B (a j) (c j) (r j) (s j (f + f')) y = _
      rw [hs']
      exact gfun_add B (a j) (c j) (r j) (s j f) (s j f') y
    have hg0 : ∀ f, ∀ y ∉ closedBall (c j) (3 * r j), g j f y = 0 := fun f y hy => by
      show gfun B (a j) (c j) (r j) (s j f) y = 0
      exact if_neg fun h' => hy (ball_subset_closedBall h')
    have h5 : ball (c j) (5 * r j / 2) ⊆ closedBall (c j) (3 * r j) :=
      (ball_subset_ball (by linarith [hr j])).trans ball_subset_closedBall
    have hsa := ae_restrict_of_ae_restrict_of_subset h5
      (solve_add_ae (B.J.J (a j) (c j)) (hgi j f) (hgi j f') (hg0 f) (hg0 f') (3 * r j))
    have hv : vh j (f + f') =ᵐ[volume.restrict (ball (c j) (5 * r j / 2))]
        fun y => vh j f y + vh j f' y := by
      have h1 := hvae j (f + f')
      have e : solve (B.J.J (a j) (c j)) (gfun B (a j) (c j) (r j) (RY.sec (f + f') (a j))) =
          solve (B.J.J (a j) (c j)) (fun y => g j f y + g j f' y) := congrArg _ hg'
      rw [e] at h1
      filter_upwards [h1, hsa, hvae j f, hvae j f'] with y e1 e2 e3 e4
      rw [← e1, e2]
      exact congrArg₂ (· + ·) e3 e4
    have hh' : h j (f + f') =ᵐ[volume.restrict (B.S.core (a j))]
        fun y => h j f y + h j f' y := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv] with y hy
      show hfun B (a j) (c j) (r j) (χ j) (vh j (f + f')) y =
        hfun B (a j) (c j) (r j) (χ j) (vh j f) y + hfun B (a j) (c j) (r j) (χ j) (vh j f') y
      unfold hfun
      split_ifs with hz
      · rw [hy hz, Matrix.mulVec_add]
      · rw [add_zero]
    refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
    have hbt := extCore_sub B b
    have h3 := glue_ae B B.F (a j) b (u := h j (f + f')) (u' := fun y => h j f y + h j f' y)
      (fun z hz => hh0 j _ z fun h' => hz (hKcore j h'))
      (fun z hz => by
        show h j f z + h j f' z = 0
        rw [hh0 j f z (fun h' => hz (hKcore j h')), hh0 j f' z (fun h' => hz (hKcore j h')),
          add_zero]) hh'
    have h4 := ae_restrict_of_ae_restrict_of_subset hbt h3
    filter_upwards [h4, hKf j (f + f') b, hKf j f b, hKf j f' b] with x e1 e2 e3 e4
    rw [map_sub, map_add]
    show RY.sec (Kf j (f + f')) b x - (RY.sec (Kf j f) b x + RY.sec (Kf j f') b x) = 0
    rw [e2, e3, e4, e1, glue_add, sub_self]
  have hKlin_smul : ∀ j (q : ℝ) f, Kf j (q • f) = q • Kf j f := by
    intro j q f
    have hs' : s j (q • f) = fun y => q • s j f y := by
      show RY.sec (q • f) (a j) = fun y => q • RY.sec f (a j) y
      rw [_root_.map_smul]
      rfl
    have hg' : g j (q • f) = fun y => q • g j f y := by
      funext y
      show gfun B (a j) (c j) (r j) (s j (q • f)) y = _
      rw [hs']
      exact gfun_smul B (a j) (c j) (r j) q (s j f) y
    have hv : vh j (q • f) =ᵐ[volume.restrict (ball (c j) (5 * r j / 2))]
        fun y => q • vh j f y := by
      have h1 := hvae j (q • f)
      have e : solve (B.J.J (a j) (c j)) (gfun B (a j) (c j) (r j) (RY.sec (q • f) (a j))) =
          solve (B.J.J (a j) (c j)) (fun y => q • g j f y) := congrArg _ hg'
      rw [e] at h1
      filter_upwards [h1, hvae j f] with y e1 e3
      rw [← e1, solve_smul]
      exact congrArg (q • ·) e3
    have hh' : h j (q • f) =ᵐ[volume.restrict (B.S.core (a j))] fun y => q • h j f y := by
      refine ae_restrict_of_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hv] with y hy
      show hfun B (a j) (c j) (r j) (χ j) (vh j (q • f)) y =
        q • hfun B (a j) (c j) (r j) (χ j) (vh j f) y
      unfold hfun
      split_ifs with hz
      · rw [hy hz, Matrix.mulVec_smul]
      · rw [smul_zero]
    refine sub_eq_zero.1 (RY.inj _ fun b => ?_)
    have hbt := extCore_sub B b
    have h3 := glue_ae B B.F (a j) b (u := h j (q • f)) (u' := fun y => q • h j f y)
      (fun z hz => hh0 j _ z fun h' => hz (hKcore j h'))
      (fun z hz => by
        show q • h j f z = 0
        rw [hh0 j f z (fun h' => hz (hKcore j h')), smul_zero]) hh'
    have h4 := ae_restrict_of_ae_restrict_of_subset hbt h3
    filter_upwards [h4, hKf j (q • f) b, hKf j f b] with x e1 e2 e3
    rw [map_sub, _root_.map_smul]
    show RY.sec (Kf j (q • f)) b x - q • RY.sec (Kf j f) b x = 0
    rw [e2, e3, e1, glue_smul, sub_self]
  -- the bound of `K j` in terms of the local solutions
  have hKbound : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Y) (u : PlaneCoord → ι → ℝ),
      IsChartSobolevVec (U9 j) (k - 1) 2 u →
      (∀ b, RY.sec z b =ᵐ[volume.restrict (B.S.core b)]
        glue B B.F (a j) (hfun B (a j) (c j) (r j) (χ j) u) b) →
      ‖z‖ ≤ C * chartSobolevNormVec (U9 j) (k - 1) 2 u := by
    intro j
    choose Cg hCg hbg using hbF j
    have hS : 0 ≤ ∑ b, Cg b := Finset.sum_nonneg fun b _ => (hCg b).le
    refine ⟨c1⁻¹ * ((∑ b, Cg b) * Cm j),
      mul_nonneg (inv_nonneg.2 hc1.le) (mul_nonneg hS (hCm j).le), fun z u hu hz => ?_⟩
    obtain ⟨hhu, hhn⟩ := hmh j u hu
    have h0 : ∀ z' ∉ K0 j, hfun B (a j) (c j) (r j) (χ j) u z' = 0 := fun z' hz' =>
      hfun_zero B (a j) (c j) (r j) (χ j) (hr j) (hχ0 j) u z' hz'
    have h1 : sobolevNorm B.S (k - 1) 2 (RY.sec z) ≤
        (∑ b, Cg b) * (Cm j * chartSobolevNormVec (U9 j) (k - 1) 2 u) := by
      unfold sobolevNorm
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      have e : chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec z b) =
          chartSobolevNormVec (B.S.core b) (k - 1) 2
            (glue B B.F (a j) (hfun B (a j) (c j) (r j) (χ j) u) b) :=
        Finset.sum_congr rfl fun i _ => chartSobolevNorm_congr_ae
          ((hz b).mono fun x hx => congrFun hx i)
      rw [e]
      exact (hbg b _ h0 hhu).2.trans (mul_le_mul_of_nonneg_left hhn (hCg b).le)
    have h2 := (hYn z).1.trans h1
    rw [mul_assoc, le_inv_mul_iff₀ hc1, mul_assoc]
    exact h2
  have hvbound : ∀ j f, chartSobolevNormVec (ball (c j) (5 * r j / 2)) k 2 (vh j f) ≤
      Cs j * c2 * ‖f‖ := by
    intro j f
    refine (hvN j f).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hYn f).2) (hCs j).le
    exact Finset.single_le_sum
      (f := fun b => chartSobolevNormVec (B.S.core b) (k - 1) 2 (RY.sec f b))
      (fun b _ => chartSobolevNormVec_nonneg _ _ _) (Finset.mem_univ (a j))
  have hvlow : ∀ j f, chartSobolevNormVec (U9 j) (k - 1) 2 (vh j f) ≤
      chartSobolevNormVec (ball (c j) (5 * r j / 2)) k 2 (vh j f) := by
    intro j f
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : IsChartSobolev (U9 j) k 2 (fun y => vh j f y i) :=
      ⟨_, jet_restrict isOpen_ball isOpen_ball (h9V j) (hvS j f i).choose_spec⟩
    exact (chartSobolevNorm_mono_order isOpen_ball (Nat.sub_le k 1) hp h1).2.trans
      (chartSobolevNorm_restrict (h9V j) (hvS j f i))
  have hK : ∀ j, ∃ L : Y →L[ℝ] Y, (∀ f, L f = Kf j f) ∧ IsCompactOperator L := by
    intro j
    obtain ⟨C, hC0, hC⟩ := hKbound j
    let L0 : Y →ₗ[ℝ] Y :=
      { toFun := Kf j
        map_add' := hKlin_add j
        map_smul' := hKlin_smul j }
    have hbound : ∀ f, ‖L0 f‖ ≤ (C * (Cs j * c2)) * ‖f‖ := by
      intro f
      refine (hC (Kf j f) (vh j f) (hvl j f) (hKf j f)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hvlow j f).trans (hvbound j f)) hC0
    refine ⟨L0.mkContinuous _ hbound, fun _ => rfl, ?_⟩
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (L0.mkContinuous _ hbound : Y →ₗ[ℝ] Y) one_pos).2 ?_
    refine IsSeqCompact.isCompact fun x hx => ?_
    have happrox : ∀ n : ℕ, ∃ f : Y, ‖f‖ ≤ 1 ∧ dist (x n) (Kf j f) < 1 / (n + 1) := by
      intro n
      obtain ⟨z, ⟨f, hf, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 (hx n) (1 / (n + 1))
        (by positivity)
      exact ⟨f, mem_closedBall_zero_iff.1 hf, hz⟩
    choose f hf1 hf2 using happrox
    have hM : ∀ n, chartSobolevNormVec (ball (c j) (5 * r j / 2)) k 2 (vh j (f n)) ≤
        Cs j * c2 := fun n =>
      (hvbound j (f n)).trans (mul_le_of_le_one_right (mul_nonneg (hCs j).le hc2.le) (hf1 n))
    obtain ⟨φs, hφs, hcau⟩ := patch_compact (c j) (r j) (hr j) k (by omega)
      (fun n => vh j (f n)) _ (fun n => hvS j (f n)) hM
    have hcauchy : CauchySeq fun n => Kf j (f (φs n)) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := hcau (ε / (C + 1)) (div_pos hε (by linarith))
      refine ⟨N, fun m hm n hn => ?_⟩
      set u := fun y => vh j (f (φs m)) y - vh j (f (φs n)) y with hu
      have huS : IsChartSobolevVec (U9 j) (k - 1) 2 u := by
        intro i
        obtain ⟨G1, h1⟩ := hvl j (f (φs m)) i
        obtain ⟨G2, h2⟩ := hvl j (f (φs n)) i
        have hd := addJet (U9 j) isOpen_ball (k - 1) 2 hp _ _ _ _ h1
          (smulJet (U9 j) (k - 1) 2 (-1) _ _ h2)
        have e : (fun y => u y i) =
            fun y => vh j (f (φs m)) y i + -1 * vh j (f (φs n)) y i := by
          funext y
          rw [hu]
          simp only [Pi.sub_apply]
          ring
        rw [e]
        exact ⟨_, hd⟩
      have hsec : ∀ b, RY.sec (Kf j (f (φs m)) - Kf j (f (φs n))) b
          =ᵐ[volume.restrict (B.S.core b)]
            glue B B.F (a j) (hfun B (a j) (c j) (r j) (χ j) u) b := by
        intro b
        filter_upwards [hKf j (f (φs m)) b, hKf j (f (φs n)) b] with x e1 e2
        have eh : hfun B (a j) (c j) (r j) (χ j) u =
            fun z => h j (f (φs m)) z - h j (f (φs n)) z := by
          funext z
          show hfun B (a j) (c j) (r j) (χ j) u z =
            hfun B (a j) (c j) (r j) (χ j) (vh j (f (φs m))) z -
              hfun B (a j) (c j) (r j) (χ j) (vh j (f (φs n))) z
          unfold hfun
          split_ifs
          · exact Matrix.mulVec_sub _ _ _
          · rw [sub_zero]
        rw [map_sub, eh, glue_sub]
        show RY.sec (Kf j (f (φs m))) b x - RY.sec (Kf j (f (φs n))) b x = _
        rw [e1, e2]
      rw [dist_eq_norm]
      refine lt_of_le_of_lt (hC _ u huS hsec) ?_
      have h1 := hN m n hm hn
      have h2 : C * chartSobolevNormVec (U9 j) (k - 1) 2 u ≤ C * (ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left h1.le hC0
      refine lt_of_le_of_lt h2 ?_
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      nlinarith
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hxz : Tendsto (fun n => x (φs n)) atTop (𝓝 z) := by
      refine hz.congr_dist ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφs.tendsto_atTop)
      rw [dist_comm]
      exact (hf2 (φs n)).le
    exact ⟨z, isClosed_closure.mem_of_tendsto hxz (Eventually.of_forall fun n => hx _),
      φs, hφs, hxz⟩
  choose L hL hLc using hK
  set T : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y + ∑ j, L j with hT
  have hTc : IsCompactOperator (fun y : Y => T y - y) := by
    have e : (fun y : Y => T y - y) = ⇑(∑ j, L j) := by
      funext y
      rw [hT, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left]
    rw [e]
    have : ∀ u : Finset t, IsCompactOperator ⇑(∑ j ∈ u, L j) := by
      intro u
      induction u using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty]
          exact isCompactOperator_zero
      | @insert i u hi ih =>
          rw [Finset.sum_insert hi, ContinuousLinearMap.coe_add']
          exact (hLc i).add ih
    exact this Finset.univ
  have hF := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.fredholmCondition_of_sub_id_compact
    T hTc).2.2
  have hrange : LinearMap.range T.toLinearMap ≤ LinearMap.range D.toLinearMap := by
    rintro _ ⟨f, rfl⟩
    refine ⟨∑ j, ξ j f, ?_⟩
    show D (∑ j, ξ j f) = T f
    rw [hT, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.sum_apply, map_sum]
    rw [Finset.sum_congr rfl fun j _ => hDξ j f, Finset.sum_add_distrib, hφsum]
    exact congrArg (f + ·) (Finset.sum_congr rfl fun j _ => (hL j f).symm)
  exact Module.Finite.of_surjective
    (Submodule.mapQ (LinearMap.range T.toLinearMap) (LinearMap.range D.toLinearMap)
      LinearMap.id (by rwa [Submodule.comap_id])) (by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk y, rfl⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

end
