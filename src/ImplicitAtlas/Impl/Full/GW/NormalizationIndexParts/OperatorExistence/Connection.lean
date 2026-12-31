import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence.GlueTensor

/-!
# The split connection `splitConnection` and split bundle `splitBundle`

Constructs the modified smooth connection `Γ₀ = Γ + (splitZ, -J · splitZ)` and proves that its
`(0,1)`-operator kills every local constant section `τ` away from the divisor support.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open Topology Filter Set Complex Matrix
open scoped Manifold ContDiff

section Connection

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
variable (B : CompactNormalizedBundle Γ.N A ι)

private def splitGamma {n : ℕ} (d : Divisors Γ n) (τ : FrameFamily Γ A ι n)
    (hSF : SplitFrames Γ B d τ) (a : A) (y : PlaneCoord) (k : Fin 2) : Matrix ι ι ℝ :=
  if k = 0 then B.Γ.gamma a y 0 + splitZ B d τ hSF a y
  else B.Γ.gamma a y 1 - B.J.J a y * splitZ B d τ hSF a y

private theorem splitGamma_contDiffOn (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (m : ℕ) (a : A) :
    ContDiffOn ℝ m (fun y (k : Fin 2) (i j : ι) => splitGamma B d τ hSF a y k i j)
      (B.S.chart a).target := by
  refine contDiffOn_pi.mpr fun k => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  have hΓ := fun k' => contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp
    (B.smoothΓ m a) k') i) j
  have hZ := fun r s => contDiffOn_pi.mp (contDiffOn_pi.mp (splitZ_smooth B hHol hSF m a) r) s
  have hJ := fun r s => contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m a) r) s
  fin_cases k
  · change ContDiffOn ℝ m (fun y => splitGamma B d τ hSF a y 0 i j) _
    have heq : (fun y => splitGamma B d τ hSF a y 0 i j) =
        fun y => B.Γ.gamma a y 0 i j + splitZ B d τ hSF a y i j := by
      ext y; simp [splitGamma]
    rw [heq]; exact (hΓ 0).add (hZ i j)
  · change ContDiffOn ℝ m (fun y => splitGamma B d τ hSF a y 1 i j) _
    have heq : (fun y => splitGamma B d τ hSF a y 1 i j) =
        fun y => B.Γ.gamma a y 1 i j - ∑ r, B.J.J a y i r * splitZ B d τ hSF a y r j := by
      ext y; simp [splitGamma, Matrix.mul_apply]
    rw [heq]; exact (hΓ 1).sub (ContDiffOn.sum fun r _ => (hJ i r).mul (hZ r j))

/-- The modified connection `Γ₀ = Γ + (Z, -J Z)` whose `(0,1)`-operator kills `τ` away from the
divisor support. -/
def splitConnection (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ) :
    BundleConnection B.S B.T where
  gamma := splitGamma B d τ hSF
  contDiffOn_gamma a := splitGamma_contDiffOn B hHol hSF B.S.regularity a
  transformation a b y hy v := by
    set x := (B.S.chart a).symm y
    set y' := B.S.change a b y
    set w := fderiv ℝ (B.S.change a b) y v
    set c₀ := (fderiv ℝ (B.S.change a b) y (planeDir 0)) 0
    set c₁ := (fderiv ℝ (B.S.change a b) y (planeDir 0)) 1
    set Za := splitZ B d τ hSF a y
    set Zb := splitZ B d τ hSF b y'
    set Ja := B.J.J a y
    set Jb := B.J.J b y'
    set Tab := B.T.trans a b x
    set Fab := B.F.trans a b x
    have hCR := B.holomorphicAtlas a b y hy
    have hw_exp : w = v 0 • fderiv ℝ (B.S.change a b) y (planeDir 0) +
        v 1 • fderiv ℝ (B.S.change a b) y (planeDir 1) := by
      change fderiv ℝ (B.S.change a b) y v = _
      conv_lhs => rw [show v = v 0 • planeDir 0 + v 1 • planeDir 1 from eq_planeDir_sum v]
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    have hw0 : w 0 = c₀ * v 0 - c₁ * v 1 := by
      have := congrFun hw_exp 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCR.1] at this; linarith
    have hw1 : w 1 = c₁ * v 0 + c₀ * v 1 := by
      have := congrFun hw_exp 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCR.2] at this; linarith
    have hJb2 : Jb * Jb = -1 := B.J.sq b y' ((B.S.chart b).map_source hy.2)
    have hZtr : Zb * Tab = Fab * Za := splitZ_transform B hHol hSF a b hy
    have h01 : (c₀ • (1 : Matrix ι ι ℝ) - c₁ • Jb) * Fab = Tab := B.zeroOne a b y hy
    have hcomm : Tab * Ja = Jb * Tab := B.J.commute a b y hy
    have hΔ : (w 0 • Zb - w 1 • (Jb * Zb)) * Tab = Tab * (v 0 • Za - v 1 • (Ja * Za)) := by
      have hM : (v 0 • (1 : Matrix ι ι ℝ) - v 1 • Jb) * (c₀ • (1 : Matrix ι ι ℝ) - c₁ • Jb) =
          w 0 • (1 : Matrix ι ι ℝ) - w 1 • Jb := by
        rw [hw0, hw1]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, hJb2]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        ring
      have hL : w 0 • Zb - w 1 • (Jb * Zb) =
          (v 0 • (1 : Matrix ι ι ℝ) - v 1 • Jb) * (c₀ • (1 : Matrix ι ι ℝ) - c₁ • Jb) * Zb := by
        rw [hM, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      calc (w 0 • Zb - w 1 • (Jb * Zb)) * Tab
          = (v 0 • (1 : Matrix ι ι ℝ) - v 1 • Jb) * ((c₀ • (1 : Matrix ι ι ℝ) - c₁ • Jb) *
              (Zb * Tab)) := by rw [hL]; simp only [Matrix.mul_assoc]
        _ = (v 0 • (1 : Matrix ι ι ℝ) - v 1 • Jb) * (((c₀ • (1 : Matrix ι ι ℝ) - c₁ • Jb) * Fab) *
              Za) := by rw [hZtr, Matrix.mul_assoc]
        _ = (v 0 • (1 : Matrix ι ι ℝ) - v 1 • Jb) * Tab * Za := by rw [h01, Matrix.mul_assoc]
        _ = Tab * (v 0 • (1 : Matrix ι ι ℝ) - v 1 • Ja) * Za := by
              congr 1
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, hcomm]
        _ = Tab * (v 0 • Za - v 1 • (Ja * Za)) := by
              simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    have hbase := B.Γ.transformation a b y hy v
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Fin.isValue, splitGamma, ↓reduceIte, h10,
      smul_add, smul_sub] at hbase ⊢
    change (w 0 • B.Γ.gamma b y' 0 + w 0 • Zb + (w 1 • B.Γ.gamma b y' 1 - w 1 • (Jb * Zb))) * Tab =
      Tab * (v 0 • B.Γ.gamma a y 0 + v 0 • Za + (v 1 • B.Γ.gamma a y 1 - v 1 • (Ja * Za))) -
        Matrix.of (fderiv ℝ (fun z i j => B.T.trans a b ((B.S.chart a).symm z) i j) y v)
    have hbase' : (w 0 • B.Γ.gamma b y' 0 + w 1 • B.Γ.gamma b y' 1) * Tab =
        Tab * (v 0 • B.Γ.gamma a y 0 + v 1 • B.Γ.gamma a y 1) -
          Matrix.of (fderiv ℝ (fun z i j => B.T.trans a b ((B.S.chart a).symm z) i j) y v) := hbase
    calc (w 0 • B.Γ.gamma b y' 0 + w 0 • Zb + (w 1 • B.Γ.gamma b y' 1 - w 1 • (Jb * Zb))) * Tab
        = (w 0 • B.Γ.gamma b y' 0 + w 1 • B.Γ.gamma b y' 1) * Tab +
            (w 0 • Zb - w 1 • (Jb * Zb)) * Tab := by
              rw [← Matrix.add_mul]; congr 1; abel
      _ = (Tab * (v 0 • B.Γ.gamma a y 0 + v 1 • B.Γ.gamma a y 1) -
            Matrix.of (fderiv ℝ (fun z i j => B.T.trans a b ((B.S.chart a).symm z) i j) y v)) +
            Tab * (v 0 • Za - v 1 • (Ja * Za)) := by rw [hbase', hΔ]
      _ = Tab * (v 0 • B.Γ.gamma a y 0 + v 0 • Za + (v 1 • B.Γ.gamma a y 1 - v 1 • (Ja * Za))) -
            Matrix.of (fderiv ℝ (fun z i j => B.T.trans a b ((B.S.chart a).symm z) i j) y v) := by
              rw [sub_add_eq_add_sub, ← Matrix.mul_add]; congr 2; abel

theorem splitConnection_isSmooth (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ) :
    (splitConnection B hHol hSF).IsSmooth :=
  fun m a => splitGamma_contDiffOn B hHol hSF m a

/-- The bundle with the split connection `splitConnection`. -/
def splitBundle (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ) :
    CompactNormalizedBundle Γ.N A ι :=
  { B with Γ := splitConnection B hHol hSF, smoothΓ := splitConnection_isSmooth B hHol hSF }

theorem splitBundle_localOperator_B (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (b : A) {y : PlaneCoord} (hy : y ∈ (B.S.chart b).target) :
    ((splitBundle B hHol hSF).localOperator b).B y =
      (B.localOperator b).B y + splitZ B d τ hSF b y := by
  have hJ2 : B.J.J b y * B.J.J b y = -1 := B.J.sq b y hy
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [splitBundle, CompactNormalizedBundle.localOperator, ChartFirstOrder.fromConnection,
    splitConnection, splitGamma, ↓reduceIte, h10, add_zero, Matrix.mul_sub, ← Matrix.mul_assoc,
    hJ2, Matrix.neg_mul, Matrix.one_mul, sub_neg_eq_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem splitBundle_localOperator_applySmooth (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (b : A) (u : PlaneCoord → ι → ℝ) {y : PlaneCoord} (hy : y ∈ (B.S.chart b).target) :
    ((splitBundle B hHol hSF).localOperator b).applySmooth u y =
      (B.localOperator b).applySmooth u y + (splitZ B d τ hSF b y).mulVec (u y) := by
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet,
    splitBundle_localOperator_B B hHol hSF b hy, Matrix.add_mulVec]
  show (∑ d : Fin 2, ((B.localOperator b).A y d).mulVec (fderiv ℝ u y (planeDir d))) +
      (((B.localOperator b).B y).mulVec (u y) + (splitZ B d τ hSF b y).mulVec (u y)) = _
  abel

/-- Away from the divisor support (`∀ j, d K j p = 0`), the split operator kills every local
constant section `y ↦ τ b ((B.S.chart b).symm y) v` at `B.S.chart b p.val`. -/
theorem splitBundle_kills_tau (hHol : HolomorphicCharts Γ B) {n : ℕ}
    {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSF : SplitFrames Γ B d τ)
    (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hd : ∀ j, d K j p = 0)
    (b : A) (hb : p.val ∈ (B.S.chart b).source) (v : Fin n → ℂ) :
    ((splitBundle B hHol hSF).localOperator b).applySmooth
        (fun y => τ b ((B.S.chart b).symm y) v) (B.S.chart b p.val) = 0 := by
  rcases hSF K p with ⟨a, U, e, hU, hpU, hUc, haU, heS, heJ, _, hτ⟩
  set y₀ : PlaneCoord := B.S.chart b p.val
  have hy₀_t : y₀ ∈ (B.S.chart b).target := (B.S.chart b).map_source hb
  have hy₀_dom : y₀ ∈ chartDomain B b U := ⟨hy₀_t, p, hpU, ((B.S.chart b).left_inv hb).symm⟩
  have hev : (fun y => τ b ((B.S.chart b).symm y) v) =ᶠ[𝓝 y₀]
      fun y => localFrame B b a p e y v := by
    refine Filter.eventually_of_mem ((isOpen_chartDomain hHol b hU).mem_nhds hy₀_dom) fun y hy => ?_
    dsimp only
    have hq := chartToPiece_mem p hy
    have hval := chartToPiece_val p hy
    have hzb : (chartToPiece B b p y).val ∈ (B.S.chart b).source :=
      hval ▸ (B.S.chart b).map_target hy.1
    rw [← hval, hτ _ hq (Or.inr hd) b hzb v, hval]
    simp [localFrame, hd]
  have hop_eq : ((splitBundle B hHol hSF).localOperator b).applySmooth
        (fun y => τ b ((B.S.chart b).symm y) v) y₀ =
      ((splitBundle B hHol hSF).localOperator b).applySmooth
        (fun y => localFrame B b a p e y v) y₀ := by
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, hev.fderiv_eq, hev.self_of_nhds]
  rw [hop_eq, splitBundle_localOperator_applySmooth B hHol hSF b _ hy₀_t,
    splitZ_eq_localZ B hHol hSF b a hU p hUc e haU heS heJ hτ hy₀_dom,
    localZ_mulVec B hHol b a hU p e haU heS hy₀_dom v, add_neg_cancel]

end Connection

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.OperatorExistence
end
