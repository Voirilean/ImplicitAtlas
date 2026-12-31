import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Proof
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DualSmooth

/-!
# Finite ball cover by split patches and smooth partition of unity

Refines `exists_splitPatch_at` into a finite family of balls `closedBall (c j) (4 * r j)`
contained in `(P j).coordOpen` whose `r j`-balls cover every chart core `B.S.core b`, and
exposes the smooth partition of unity `χ j` from `CompactFredholm.Cokernel.Proof` together
with its global extension `χ_ext` and chart transport identities.
-/

noncomputable section

open Set Filter Metric TopologicalSpace
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped Topology Manifold ContDiff BigOperators Classical

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

/-- A finite ball cover of all chart cores by split patches `P j` with
`closedBall (c j) (4 * r j) ⊆ (P j).coordOpen`. -/
structure SplitBallCover {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι) {n : ℕ} (d : Divisors Γ n) (τ : FrameFamily Γ A ι n) where
  t : Type
  instFintype : Fintype t
  P : t → SplitPatch B d τ
  c : t → PlaneCoord
  r : t → ℝ
  hr : ∀ j, 0 < r j
  hsub : ∀ j, closedBall (c j) (4 * r j) ⊆ (P j).coordOpen
  hcov : ∀ b : A, ∀ y ∈ B.S.core b, ∃ j,
    (B.S.chart b).symm y ∈ (B.S.chart (P j).chartIdx).source ∧
    B.S.chart (P j).chartIdx ((B.S.chart b).symm y) ∈ ball (c j) (r j)

attribute [instance] SplitBallCover.instFintype

section SplitBallCoverAPI

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- Existence of a finite ball cover by split patches. -/
lemma nonempty_splitBallCover (hHol : HolomorphicCharts Γ B) (hSplit : SplitFrames Γ B d τ) :
    Nonempty (SplitBallCover B d τ) := by
  classical
  have data : ∀ (b : A) (y : closure (B.S.core b)),
      ∃ (P : SplitPatch B d τ) (c : PlaneCoord) (r ρ : ℝ),
        0 < r ∧ 0 < ρ ∧ closedBall c (4 * r) ⊆ P.coordOpen ∧
        closedBall (y : PlaneCoord) ρ ⊆
          B.S.overlap b P.chartIdx ∩ B.S.change b P.chartIdx ⁻¹' ball c r := by
    intro b y
    have hy : (y : PlaneCoord) ∈ (B.S.chart b).target := (B.S.relCompact_core b).2 y.2
    let z : Γ.N := (B.S.chart b).symm y
    obtain ⟨P, hPz⟩ := exists_splitPatch_at hHol hSplit z
    have hc_mem : P.centerCoord ∈ P.coordOpen := ⟨P.p.val, P.mem_ambientOpen, rfl⟩
    obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((P.isOpen_coordOpen hHol).mem_nhds hc_mem)
    let r : ℝ := R / 4
    have hr : 0 < r := by positivity
    have hsub : closedBall P.centerCoord (4 * r) ⊆ P.coordOpen := by
      have : 4 * r = R := by ring
      rwa [this]
    have hz_src : z ∈ (B.S.chart P.chartIdx).source := by
      rw [← hPz]; exact P.U_sub_source P.p P.mem_U
    have hopen : IsOpen (B.S.overlap b P.chartIdx ∩
        B.S.change b P.chartIdx ⁻¹' ball P.centerCoord r) :=
      (B.smoothAtlas 0 b P.chartIdx).continuousOn.isOpen_inter_preimage
        (B.hasOpenOverlaps b P.chartIdx) isOpen_ball
    have hmem : (y : PlaneCoord) ∈ B.S.overlap b P.chartIdx ∩
        B.S.change b P.chartIdx ⁻¹' ball P.centerCoord r := by
      refine ⟨⟨hy, hz_src⟩, ?_⟩
      show B.S.chart P.chartIdx z ∈ ball P.centerCoord r
      rw [← hPz]
      exact mem_ball_self hr
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
    exact ⟨P, P.centerCoord, r, ρ, hr, hρ, hsub, hball⟩
  choose P c r ρ hr hρ hsub hball using data
  have hfin : ∀ b : A, ∃ s : Finset (closure (B.S.core b)),
      closure (B.S.core b) ⊆ ⋃ y ∈ s, ball (y : PlaneCoord) (ρ b y) := fun b =>
    (B.S.relCompact_core b).1.elim_finite_subcover
      (fun y : closure (B.S.core b) => ball (y : PlaneCoord) (ρ b y)) (fun _ => isOpen_ball)
      (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hρ _ _)⟩)
  choose s hs using hfin
  refine ⟨⟨Σ b : A, s b, inferInstance,
    fun j => P j.1 j.2.1, fun j => c j.1 j.2.1, fun j => r j.1 j.2.1,
    fun j => hr _ _, fun j => hsub _ _, fun b y hy => ?_⟩⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 (hs b (subset_closure hy))
  obtain ⟨hzs, hyz⟩ := mem_iUnion.1 hz
  have h := hball b z (ball_subset_closedBall hyz)
  exact ⟨⟨b, z, hzs⟩, h.1.2, h.2⟩

namespace SplitBallCover

variable (C : SplitBallCover B d τ)

def a (j : C.t) : A := (C.P j).chartIdx

lemma hsubCore (j : C.t) : closedBall (C.c j) (4 * C.r j) ⊆ B.S.core (C.a j) :=
  (C.hsub j).trans (C.P j).coordOpen_sub_core

def χ (j : C.t) : PlaneCoord → ℝ :=
  chi B C.a C.c C.r C.hr j

lemma χ_smooth (j : C.t) (m : ℕ) : ContDiffOn ℝ m (C.χ j) (ball (C.c j) (4 * C.r j)) :=
  smooth_chi B C.a C.c C.r C.hr C.hsubCore C.hcov j m

lemma χ_zero (j : C.t) {y : PlaneCoord} (hy : y ∈ ball (C.c j) (4 * C.r j))
    (h : y ∉ closedBall (C.c j) (2 * C.r j)) : C.χ j y = 0 :=
  chi_zero B C.a C.c C.r C.hr C.hsubCore j y hy h

/-- Extension of `C.χ j` by `0` outside `ball (C.c j) (4 * C.r j)`. -/
def χ_ext (j : C.t) (y : PlaneCoord) : ℝ :=
  if y ∈ ball (C.c j) (4 * C.r j) then C.χ j y else 0

lemma χ_ext_eq_of_mem (j : C.t) {y : PlaneCoord} (hy : y ∈ ball (C.c j) (4 * C.r j)) :
    C.χ_ext j y = C.χ j y :=
  if_pos hy

lemma χ_ext_supp (j : C.t) {y : PlaneCoord} (h : y ∉ closedBall (C.c j) (2 * C.r j)) :
    C.χ_ext j y = 0 := by
  unfold χ_ext
  split_ifs with hy
  · exact C.χ_zero j hy h
  · rfl

lemma χ_ext_contDiff (j : C.t) : ContDiff ℝ ∞ (C.χ_ext j) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball (C.c j) (4 * C.r j)
  · have hcd : ContDiffOn ℝ ∞ (C.χ j) (ball (C.c j) (4 * C.r j)) :=
      contDiffOn_infty.2 fun m => C.χ_smooth j m
    refine (hcd.contDiffAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact C.χ_ext_eq_of_mem j hz
  · have hy2 : y ∉ closedBall (C.c j) (2 * C.r j) := by
      intro hmem
      apply hy
      exact (closedBall_subset_ball (by linarith [C.hr j])) hmem
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hcl : IsClosed (closedBall (C.c j) (2 * C.r j)) := isClosed_ball
    filter_upwards [hcl.isOpen_compl.mem_nhds hy2] with z hz
    exact C.χ_ext_supp j hz

/-- Partition-of-unity function `j` read directly in chart `b`. -/
def χ_in_chart (j : C.t) (b : A) (y : PlaneCoord) : ℝ :=
  beta B C.a C.c C.r C.hr j ((B.S.chart b).symm y) /
    total B C.a C.c C.r C.hr ((B.S.chart b).symm y)

lemma χ_ext_transport (j : C.t) (b : A) {y : PlaneCoord} (hy : y ∈ B.S.core b) :
    (if y ∈ B.S.overlap b (C.a j) then C.χ_ext j (B.S.change b (C.a j) y) else 0) =
      C.χ_in_chart j b y := by
  by_cases ho : y ∈ B.S.overlap b (C.a j)
  · rw [if_pos ho]
    by_cases hball : B.S.change b (C.a j) y ∈ ball (C.c j) (4 * C.r j)
    · rw [C.χ_ext_eq_of_mem j hball]
      exact chi_transport B C.a C.c C.r C.hr C.hsubCore j b ho
    · rw [χ_ext, if_neg hball]
      have hnot2 : B.S.change b (C.a j) y ∉ closedBall (C.c j) (2 * C.r j) := fun hm =>
        hball ((closedBall_subset_ball (by linarith [C.hr j])) hm)
      have hb0 : beta B C.a C.c C.r C.hr j ((B.S.chart b).symm y) = 0 := by
        have hsrc : (B.S.chart b).symm y ∈ (B.S.chart (C.a j)).source := ho.2
        unfold beta
        rw [if_pos hsrc]
        exact (bump C.c C.r C.hr j).zero_of_le_dist
          (le_of_lt (not_le.1 fun h => hnot2 (mem_closedBall.2 h)))
      unfold χ_in_chart
      rw [hb0, zero_div]
  · rw [if_neg ho]
    have hnot_src : (B.S.chart b).symm y ∉ (B.S.chart (C.a j)).source := fun hs =>
      ho ⟨extCore_sub B b hy, hs⟩
    have hb0 : beta B C.a C.c C.r C.hr j ((B.S.chart b).symm y) = 0 := by
      unfold beta; rw [if_neg hnot_src]
    unfold χ_in_chart
    rw [hb0, zero_div]

lemma χ_in_chart_sum_one (b : A) {y : PlaneCoord} (hy : y ∈ B.S.core b) :
    ∑ j : C.t, C.χ_in_chart j b y = 1 := by
  unfold χ_in_chart
  rw [← Finset.sum_div]
  have hpos : (0 : ℝ) < total B C.a C.c C.r C.hr ((B.S.chart b).symm y) :=
    lt_of_lt_of_le one_pos (one_le_total B C.a C.c C.r C.hr C.hcov b y hy)
  exact div_self hpos.ne'

lemma χ_sum_one (b : A) {y : PlaneCoord} (hy : y ∈ B.S.core b) :
    ∑ j : C.t, (if y ∈ B.S.overlap b (C.a j) then C.χ_ext j (B.S.change b (C.a j) y) else 0) = 1 := by
  rw [Finset.sum_congr rfl fun j _ => C.χ_ext_transport j b hy]
  exact C.χ_in_chart_sum_one b hy

lemma χ_in_chart_contDiffOn (j : C.t) (b : A) (m : ℕ) :
    ContDiffOn ℝ m (C.χ_in_chart j b) (B.S.core b) := by
  have ht : B.S.core b ⊆ (B.S.chart b).target := extCore_sub B b
  refine ContDiffOn.div ((smooth_beta B C.a C.c C.r C.hr C.hsubCore j b m).mono ht) ?_
    fun y hy => ?_
  · exact ContDiffOn.sum fun i _ => (smooth_beta B C.a C.c C.r C.hr C.hsubCore i b m).mono ht
  · exact (lt_of_lt_of_le one_pos (one_le_total B C.a C.c C.r C.hr C.hcov b y hy)).ne'

end SplitBallCover

end SplitBallCoverAPI

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
