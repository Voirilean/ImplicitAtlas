import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.ZPertCompat
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.ZDbarOverlap
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.CompactZeroOrder
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Compat.Basic

/-!
# Cocycle compatibility and smoothness of the total zero-order term `Z_total`

Defines `Z_total B idx t₀ a y := Z_dbar_raw B a y - (B.bundle.localOperator a).B y + Z_pert B idx t₀ a y`
and bundles it as `zeroOneMatrix B idx t₀ : ZeroOneMatrix B.bundle` by proving smoothness on
`(B.bundle.S.chart a).target` and `(T, F)`-cocycle compatibility on every overlap `B.bundle.S.overlap a b`.
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- Zero-order difference between `dbarCoord` and `B.bundle.localOperator`. -/
def Z_dbar {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) : Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
  Z_dbar_raw B a y - (B.bundle.localOperator a).B y

/-- Total smooth zero-order `(0,1)`-matrix difference between `(w.f p).D` and `B.bundle.localOperator`. -/
def Z_total {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (idx : Fin I.r → Fin g.c.m) (t₀ : Mark I.r) (a : B.A) (y : PlaneCoord) :
    Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
  Z_dbar B a y + Z_pert B idx t₀ a y

lemma localOperator_B_smooth {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (m : ℕ) (a : B.A) :
    ContDiffOn ℝ m (fun y i j => (B.bundle.localOperator a).B y i j) (B.bundle.S.chart a).target := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  have hJ : ∀ i' j', ContDiffOn ℝ m (fun y => B.bundle.J.J a y i' j') (B.bundle.S.chart a).target :=
    fun i' j' => contDiffOn_pi.mp (contDiffOn_pi.mp (B.bundle.J.smooth m a) i') j'
  have hΓ : ∀ d i' j', ContDiffOn ℝ m (fun y => B.bundle.Γ.gamma a y d i' j') (B.bundle.S.chart a).target :=
    fun d i' j' => contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp (B.bundle.smoothΓ m a) d) i') j'
  have h2 : ContDiffOn ℝ m (fun y => ∑ k, B.bundle.J.J a y i k * B.bundle.Γ.gamma a y 1 k j)
      (B.bundle.S.chart a).target :=
    ContDiffOn.sum fun k _ => (hJ i k).mul (hΓ 1 k j)
  show ContDiffOn ℝ m (fun y => ((1 / 2 : ℝ) •
    (B.bundle.Γ.gamma a y 0 + B.bundle.J.J a y * B.bundle.Γ.gamma a y 1) + 0) i j) _
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply,
    smul_eq_mul, add_zero]
  exact contDiffOn_const.mul ((hΓ 0 i j).add h2)

/-- `Z_dbar` satisfies `(T, F)`-cocycle compatibility on `B.bundle.S.overlap a b`. -/
lemma Z_dbar_compat {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a b : B.A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ B.bundle.S.overlap a b) :
    Z_dbar B b (B.bundle.S.change a b y₀) * B.bundle.T.trans a b ((B.bundle.S.chart a).symm y₀) =
      B.bundle.F.trans a b ((B.bundle.S.chart a).symm y₀) * Z_dbar B a y₀ := by
  letI := I.J.ac.manifold
  set z₀ := (B.bundle.S.chart a).symm y₀
  set y₀' := B.bundle.S.change a b y₀
  have hy₀_a : y₀ ∈ (B.bundle.S.chart a).target := hy₀.1
  have hz₀_a : z₀ ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hy₀_a
  have hz₀_b : z₀ ∈ (B.bundle.S.chart b).source := hy₀.2
  have hy₀'_b : y₀' ∈ (B.bundle.S.chart b).target := (B.bundle.S.chart b).map_source hz₀_b
  have hsymm₀ : (B.bundle.S.chart b).symm y₀' = z₀ := (B.bundle.S.chart b).left_inv hz₀_b
  have htube := hg.2.2.2.1
  have hvec : ∀ v₀ : I.R,
      (Z_dbar B b y₀').mulVec ((B.bundle.T.trans a b z₀).mulVec v₀) =
        (B.bundle.F.trans a b z₀).mulVec ((Z_dbar B a y₀).mulVec v₀) := by
    intro v₀
    let fa : PlaneCoord → I.R := fun _ => v₀
    let fb : PlaneCoord → I.R := fun u =>
      (B.bundle.T.trans a b ((B.bundle.S.chart b).symm u)).mulVec v₀
    have hfa_d : DifferentiableAt ℝ fa y₀ := differentiableAt_const v₀
    have hfb_d : DifferentiableAt ℝ fb y₀' := by
      have hTba : ContDiffOn ℝ 1 (fun u i j => B.bundle.T.trans a b ((B.bundle.S.chart b).symm u) i j)
          (B.bundle.S.overlap b a) := by
        have hTab := B.bundle.smoothT 1 a b
        have hch := B.bundle.smoothAtlas 1 b a
        have hmaps : MapsTo (B.bundle.S.change b a) (B.bundle.S.overlap b a) (B.bundle.S.overlap a b) := by
          intro u hu
          have hu_a : (B.bundle.S.chart b).symm u ∈ (B.bundle.S.chart a).source := hu.2
          refine ⟨(B.bundle.S.chart a).map_source hu_a, ?_⟩
          show (B.bundle.S.chart a).symm ((B.bundle.S.chart a) ((B.bundle.S.chart b).symm u)) ∈ (B.bundle.S.chart b).source
          rw [(B.bundle.S.chart a).left_inv hu_a]; exact (B.bundle.S.chart b).map_target hu.1
        refine (hTab.comp hch hmaps).congr fun u hu => ?_
        have hu_a : (B.bundle.S.chart b).symm u ∈ (B.bundle.S.chart a).source := hu.2
        ext i j; simp only [Function.comp_apply, ChartSystem.change, (B.bundle.S.chart a).left_inv hu_a]
      have hy₀'_ov : y₀' ∈ B.bundle.S.overlap b a :=
        ⟨hy₀'_b, show (B.bundle.S.chart b).symm y₀' ∈ (B.bundle.S.chart a).source by rwa [hsymm₀]⟩
      have hmat_d : DifferentiableAt ℝ (fun u i j => B.bundle.T.trans a b ((B.bundle.S.chart b).symm u) i j) y₀' :=
        (hTba.differentiableOn le_rfl).differentiableAt ((B.bundle.hasOpenOverlaps b a).mem_nhds hy₀'_ov)
      refine differentiableAt_pi.mpr fun i => ?_
      change DifferentiableAt ℝ (fun u => ∑ j, B.bundle.T.trans a b ((B.bundle.S.chart b).symm u) i j * v₀ j) y₀'
      exact DifferentiableAt.sum fun j _ =>
        ((differentiableAt_pi.mp ((differentiableAt_pi.mp hmat_d) i) j).mul_const (v₀ j))
    have hcompat_ev : (fun u => fb (B.bundle.S.change a b u)) =ᶠ[𝓝 y₀]
        fun u => (B.bundle.T.trans a b ((B.bundle.S.chart a).symm u)).mulVec (fa u) := by
      filter_upwards [(B.bundle.hasOpenOverlaps a b).mem_nhds hy₀] with u hu
      have hu_b : (B.bundle.S.chart a).symm u ∈ (B.bundle.S.chart b).source := hu.2
      simp only [fb, fa, ChartSystem.change, (B.bundle.S.chart b).left_inv hu_b]
    have hlin := localOperator_transform B.bundle hy₀ fa fb hfa_d hfb_d hcompat_ev
    have hsrc₀ : frameTX B a (y₀, 0) ∈ g.tube.source := by
      simpa [frameTX] using (htube.2.2.2.2.2.1 (baseMap B a y₀)).1
    have hnonlin_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
        dbarCoord B b y₀' (s • fb y₀') (s • fderiv ℝ fb y₀') =
          (B.bundle.F.trans a b z₀).mulVec (dbarCoord B a y₀ (s • fa y₀) (s • fderiv ℝ fa y₀)) := by
      have hsrc_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), frameTX B a (y₀, s • fa y₀) ∈ g.tube.source := by
        have h0s : ((0 : ℝ) • fa y₀) = (0 : I.R) := zero_smul ℝ (fa y₀)
        have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, I.V).tangent ∞
            (fun s : ℝ => frameTX B a (y₀, s • fa y₀)) (0 : ℝ) :=
          ContMDiffAt.comp (0 : ℝ) (by simpa [h0s] using frameTX_contMDiffAt hg B hS a hy₀_a 0)
            (contDiffAt_const.prod (contDiffAt_id.smul contDiffAt_const)).contMDiffAt
        exact hcomp.continuousAt.eventually (by simpa [h0s] using htube.1.mem_nhds hsrc₀)
      filter_upwards [hsrc_ev] with s hs_src
      exact dbarCoord_overlap_eq hg B hS a b hy₀ v₀ (fun _ => rfl) hfb_d hs_src
    have hda := hasDerivAt_dbarCoord hg B hS a hy₀_a (fa y₀) (fderiv ℝ fa y₀)
    have hdb := hasDerivAt_dbarCoord hg B hS b hy₀'_b (fb y₀') (fderiv ℝ fb y₀')
    let Fmat : I.R →L[ℝ] I.R := (B.bundle.F.trans a b z₀).mulVecLin.toContinuousLinearMap
    have hdaF : HasDerivAt (Fmat ∘ fun s : ℝ => dbarCoord B a y₀ (s • fa y₀) (s • fderiv ℝ fa y₀))
        (Fmat ((1 / 2 : ℝ) • (fderiv ℝ fa y₀ (planeDir 0) + (B.bundle.J.J a y₀).mulVec (fderiv ℝ fa y₀ (planeDir 1))) +
          (Z_dbar_raw B a y₀).mulVec (fa y₀))) (0 : ℝ) :=
      Fmat.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hda
    have hder_eq := (hdb.congr_of_eventuallyEq (hnonlin_ev.mono fun _ h => h.symm)).unique hdaF
    have hop_a : (1 / 2 : ℝ) • (fderiv ℝ fa y₀ (planeDir 0) + (B.bundle.J.J a y₀).mulVec (fderiv ℝ fa y₀ (planeDir 1))) +
        (Z_dbar_raw B a y₀).mulVec (fa y₀) =
        (B.bundle.localOperator a).applySmooth fa y₀ + (Z_dbar B a y₀).mulVec (fa y₀) := by
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, CompactNormalizedBundle.localOperator,
        ChartFirstOrder.fromConnection, Z_dbar, Matrix.sub_mulVec, Fin.sum_univ_two, Fin.isValue]
      simp only [if_pos, Fin.one_eq_zero_iff, if_neg, Nat.succ_ne_self, not_false_eq_true,
        ite_true, ite_false, one_ne_zero, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
      module
    have hop_b : (1 / 2 : ℝ) • (fderiv ℝ fb y₀' (planeDir 0) + (B.bundle.J.J b y₀').mulVec (fderiv ℝ fb y₀' (planeDir 1))) +
        (Z_dbar_raw B b y₀').mulVec (fb y₀') =
        (B.bundle.localOperator b).applySmooth fb y₀' + (Z_dbar B b y₀').mulVec (fb y₀') := by
      simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, CompactNormalizedBundle.localOperator,
        ChartFirstOrder.fromConnection, Z_dbar, Matrix.sub_mulVec, Fin.sum_univ_two, Fin.isValue]
      simp only [if_pos, Fin.one_eq_zero_iff, if_neg, Nat.succ_ne_self, not_false_eq_true,
        ite_true, ite_false, one_ne_zero, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
      module
    rw [hop_a, hop_b] at hder_eq
    have hfb_val : fb y₀' = (B.bundle.T.trans a b z₀).mulVec v₀ := by simp [fb, hsymm₀, z₀]
    change (B.bundle.localOperator b).applySmooth fb y₀' + (Z_dbar B b y₀').mulVec (fb y₀') =
      (B.bundle.F.trans a b z₀).mulVec ((B.bundle.localOperator a).applySmooth fa y₀ +
        (Z_dbar B a y₀).mulVec (fa y₀)) at hder_eq
    rw [hlin, Matrix.mulVec_add, add_right_inj, hfb_val] at hder_eq
    exact hder_eq
  ext i j
  have hv := congrFun (hvec (Pi.single j 1)) i
  have hv' : (Z_dbar B b y₀' * B.bundle.T.trans a b z₀).mulVec (Pi.single j 1) i =
      (B.bundle.F.trans a b z₀ * Z_dbar B a y₀).mulVec (Pi.single j 1) i := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact hv
  simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
    Matrix.col_apply, Matrix.transpose_apply] at hv'
  exact hv'

/-- The total smooth zero-order `(0,1)`-matrix packaged as a `ZeroOneMatrix B.bundle`. -/
def zeroOneMatrix {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) :
    ZeroOneMatrix B.bundle where
  Z := Z_total B idx t₀
  smooth m a := by
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    have h1 := contDiffOn_pi.mp (contDiffOn_pi.mp (Z_dbar_raw_smooth hg B hS m a) i) j
    have h2 := contDiffOn_pi.mp (contDiffOn_pi.mp (localOperator_B_smooth B m a) i) j
    have h3 := contDiffOn_pi.mp (contDiffOn_pi.mp (Z_pert_smooth hg hp B hS idx ht₀ m a) i) j
    exact (h1.sub h2).add h3
  compat a b y hy := by
    unfold Z_total
    rw [Matrix.add_mul, Matrix.mul_add, Z_dbar_compat hg B hS a b hy, Z_pert_compat hg hp B hS idx ht₀ a b hy]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
