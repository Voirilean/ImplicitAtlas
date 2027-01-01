import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.SobolevC2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.EndInvert
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift

/-! Scratch: a source field with finite weighted norm is a C² section of the
tangent bundle near every regular point of the normalization. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.SectionC2

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

lemma continuous_coord1 : Continuous fun x : PlaneCoord => x 1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

lemma isOpen_wide (a : ℂ) : IsOpen (wide a) := by
  have h1 : IsOpen {y : PlaneCoord | -1/4 < y 1} :=
    isOpen_lt continuous_const continuous_coord1
  by_cases h0 : a = 0
  · have : wide a = {y : PlaneCoord | -1/4 < y 1} := by
      ext y; simp [wide, h0]
    rw [this]; exact h1
  · have : wide a = {y : PlaneCoord | -1/4 < y 1} ∩
        {y : PlaneCoord | y 1 < 6 * length a + 1/4} := by
      ext y; simp [wide, h0]
    rw [this]
    exact h1.inter (isOpen_lt continuous_coord1 continuous_const)

theorem section_c2 {I : Context} (g : G I) (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω)
    (w : g.Field p) (e : g.D.S.E) (r : ℝ) (h : g.SourceSq p w e r) (x : g.D.Riem p)
    (hx : ((g.D.norm p).ν x).val ∈ g.D.reg) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent 2 (fun z : g.D.Riem p =>
      (⟨g.u p ((g.D.norm p).ν z), w ((g.D.norm p).ν z)⟩ : I.TX)) x := by
  letI : TopologicalSpace I.Mod := I.τ I.B
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have hc := hg.2.1
  have hn := hg.2.2.1
  have hT := hg.2.2.2.1
  have hP := hg.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hk6, hδ0, -, -⟩ := hg.1
  have hk : 4 ≤ g.D.k := le_trans (by norm_num) hk6
  have htO : IsOpen g.tube.target := hT.2.1
  have hUs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => g.u p ((g.D.norm p).ν z)) :=
    (hP.2.2 p hp).1
  obtain ⟨-, a, b, ha, hb, -⟩ := h
  have h2 : (2 : ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h2' : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤)
  by_cases hmid : (g.D.norm p).ν x ∈ g.c.middle p (Real.exp (-1/4))
  swap
  · -- compact part
    obtain ⟨i, z1, hz1, e1⟩ := (hc.2 p hp).2.1 hmid
    have hz2 : z1 ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hz1
    have hreg := (((hc.2 p hp).2.2.2.1 i).2 z1 hz2).1
    have hz0 : g.c.patch p i z1 = x := (g.D.norm p).unique_lift _ _ hreg e1
    have hd2 : IsOpen (disk 2 : Set PlaneCoord) := Metric.isOpen_ball
    have hd1 : IsOpen (disk 1 : Set PlaneCoord) := Metric.isOpen_ball
    obtain ⟨κ, hκ, hκx, hfκ, -⟩ := local_inverse (E := PlaneCoord) (F := ℂ) hd2 hz2
      ((hc.2 p hp).2.2.2.1 i).1 (((hc.2 p hp).2.2.2.1 i).2 z1 hz2).2
    rw [hz0] at hκ hκx hfκ
    have hcore : ContDiffAt ℝ 2 (g.coreField p w i) z1 :=
      (compactSq_contDiffOn hk (ha i)).contDiffAt (hd1.mem_nhds hz1)
    let Φ : PlaneCoord × I.R → I.TX := fun t =>
      (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX)
    have hΦ : ContMDiffAt 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞ Φ
        (z1, g.coreField p w i z1) :=
      (hP.2.1 i).contMDiffAt ((hd2.prod isOpen_univ).mem_nhds ⟨hz2, mem_univ _⟩)
    have hpair : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,PlaneCoord × I.R) 2
        (fun y => (y, g.coreField p w i y)) z1 :=
      (contDiffAt_id.prod hcore).contMDiffAt
    have hG : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent 2
        (fun y => Φ (y, g.coreField p w i y)) z1 :=
      ContMDiffAt.comp (g := Φ) (f := fun y => (y, g.coreField p w i y)) z1
        (hΦ.of_le h2') hpair
    have hκ2 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) 2 κ x := hκ.of_le h2'
    have hcomp : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent 2
        (fun z => Φ (κ z, g.coreField p w i (κ z))) x := by
      refine ContMDiffAt.comp (g := fun y => Φ (y, g.coreField p w i y)) (f := κ) x ?_ hκ2
      rw [hκx]; exact hG
    refine hcomp.congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ z in 𝓝 x, κ z ∈ disk 2 :=
      hκ.continuousAt.eventually_mem (by rw [hκx]; exact hd2.mem_nhds hz2)
    filter_upwards [hfκ, hmem] with z hz hz'
    have e2 : g.u p (g.c.pos p i (κ z)) = g.u 0 (g.c.pos 0 i (κ z)) :=
      (hP.2.2 p hp).2.1 i (κ z) hz'
    have e3 : (g.frame i (κ z)).symm (g.coreField p w i (κ z)) = w (g.c.pos p i (κ z)) :=
      (g.frame i (κ z)).symm_apply_apply _
    have e4 : (g.D.norm p).ν z = g.c.pos p i (κ z) := congrArg (g.D.norm p).ν hz.symm
    refine (congrArg (fun q => (⟨g.u p q, w q⟩ : I.TX)) e4).trans ?_
    exact (congrArg (fun x => (⟨x, w (g.c.pos p i (κ z))⟩ : I.TX)) e2).trans
      (congrArg (fun v : I.V => (⟨g.u 0 (g.c.pos 0 i (κ z)), v⟩ : I.TX)) e3.symm)
  · -- neck and end part
    obtain ⟨j, side, y, hside, hy00, hy01, hyw, hyv, hys, e1⟩ :=
      middle_as_endPt hg hp hmid hx
    have hN := (hn.2 p hp).2.2 j
    have hwO : IsOpen (wide (p.1 j)) := isOpen_wide _
    have h3 := (hN.2.2.2 side).2 y hyw
    have hz0 : g.c.cyl p j side y = x :=
      (g.D.norm p).unique_lift _ _ h3.2.1 e1.symm
    obtain ⟨κ, hκ, hκx, hfκ, -⟩ := local_inverse (E := PlaneCoord) (F := ℂ) hwO hyw
      (hN.2.2.2 side).1 h3.2.2.1
    rw [hz0] at hκ hκx hfκ
    have hneck : ContDiffAt ℝ 2 (g.neckField p w j side) y := by
      have h1 := hb j
      unfold CylSq at h1
      dsimp only at h1
      by_cases h0 : p.1 j = 0
      · rw [if_pos h0] at h1 hys
        obtain ⟨x1, x2, k1, k2, -⟩ := h1
        have key : ∀ (c : Fin _ → ℝ) (s : ℝ),
            ContinuousOn (g.neckField p w j side) {y | valid (p.1 j) (y 1)} →
            IsPeriodicIn PieceKind.bubbleEnd.region (g.neckField p w j side) →
            HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ c
              (g.neckField p w j side) s → ContDiffAt ℝ 2 (g.neckField p w j side) y := by
          intro c s hcont hper hnorm
          refine pieceNormSq_contDiffAt hk hδ0.le (hcont.mono ?_) hper hnorm hys hy00 hy01
          intro y' hy'
          exact ⟨le_of_lt hy', Or.inl h0⟩
        cases side
        · exact key _ _ k2.1 k2.2.1 k2.2.2.2
        · exact key _ _ k1.1 k1.2.1 k1.2.2.2
      · rw [if_neg h0] at h1 hys
        obtain ⟨c, k1⟩ := h1
        have hs : side = true := hside h0
        subst hs
        refine pieceNormSq_contDiffAt hk hδ0.le (k1.1.mono ?_) k1.2.1 k1.2.2.2 hys hy00 hy01
        intro y' hy'
        exact ⟨le_of_lt hy'.1, Or.inr (le_of_lt hy'.2)⟩
    have htube : ∀ y' : PlaneCoord, valid (p.1 j) (y' 1) →
        (g.node j, g.u p (g.c.endPt p j side y')) ∈ g.tube.target := by
      intro y' hy'
      obtain ⟨hx', hsrc, -⟩ := ((hP.2.2 p hp).2.2.2 j).2 side y' hy'
      have h7 := (hT.2.2.2.2.2.2.1 _ hsrc).1
      change (g.node j, g.tube.exp (g.node j) (g.flat p j side (y' 1, y' 0))) ∈ g.tube.target at h7
      rwa [← hx'] at h7
    have hback : ∀ x' : I.X, (g.node j, x') ∈ g.tube.target → ∀ v : I.V,
        g.tube.pt (g.node j) x' (g.tube.pt x' (g.node j) v) = v := by
      intro x' hx' v
      have h1 := (hT.2.2.2.2.2.2.2 _ _ hx').1
      exact ((hT.2.2.2.2.2.2.2 _ _ h1).2.2.2 v).1
    -- the neck is interior, hence the field is valid on a neighbourhood
    have hV : ∀ᶠ y' : PlaneCoord in 𝓝 y, valid (p.1 j) (y' 1) := by
      have hs : ∀ᶠ y' : PlaneCoord in 𝓝 y, y' ∈ (if p.1 j = 0 then PieceKind.bubbleEnd
          else PieceKind.bubbleNeck (length (p.1 j))).region.strip :=
        (CylinderRegion.isOpen_strip _).mem_nhds hys
      refine hs.mono fun y' hy' => ?_
      by_cases h0 : p.1 j = 0
      · rw [if_pos h0] at hy'
        exact ⟨le_of_lt hy', Or.inl h0⟩
      · rw [if_neg h0] at hy'
        exact ⟨le_of_lt hy'.1, Or.inr (le_of_lt hy'.2)⟩
    let L : I.R →L[ℝ] I.V :=
      LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap
    let Ψ : I.TX × I.X → I.TX := fun t =>
      (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX)
    let A : PlaneCoord → I.TX := fun y' =>
      (⟨g.node j, L (g.neckField p w j side y')⟩ : I.TX)
    let Y : PlaneCoord → I.X := fun y' => g.u p (g.c.endPt p j side y')
    have hA : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent 2 A y :=
      ContMDiffAt.comp (g := fun v : I.R => (⟨g.node j, L v⟩ : I.TX))
        (f := g.neckField p w j side) y
        (((contMDiff_tangent_const_base_clm (g.node j) L) _).of_le h2') hneck.contMDiffAt
    have hY : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) 2 Y y := by
      have h1 : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) 2 (g.c.cyl p j side) y :=
        ((hN.2.2.2 side).1.contMDiffAt (hwO.mem_nhds hyw)).of_le h2'
      exact ContMDiffAt.comp (g := fun z => g.u p ((g.D.norm p).ν z)) (f := g.c.cyl p j side) y
        ((hUs _).of_le h2') h1
    have hO : IsOpen {t : I.TX × I.X | (t.1.1,t.2) ∈ g.tube.target} :=
      htO.preimage (((FiberBundle.continuous_proj I.V
        (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _)).comp continuous_fst).prod_mk continuous_snd)
    have hΨ : ContMDiffAt (𝓘(ℝ,I.V).tangent.prod 𝓘(ℝ,I.V)) 𝓘(ℝ,I.V).tangent ∞ Ψ (A y, Y y) :=
      hT.2.2.2.2.1.contMDiffAt (hO.mem_nhds (show (g.node j, Y y) ∈ g.tube.target from
        htube y hyv))
    have hG : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent 2 (fun y' => Ψ (A y', Y y')) y :=
      ContMDiffAt.comp (g := Ψ) (f := fun y' => (A y', Y y')) y (hΨ.of_le h2') (hA.prod_mk hY)
    have hκ2 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) 2 κ x := hκ.of_le h2'
    have hcomp : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V).tangent 2 (fun z => Ψ (A (κ z), Y (κ z))) x := by
      refine ContMDiffAt.comp (g := fun y' => Ψ (A y', Y y')) (f := κ) x ?_ hκ2
      rw [hκx]; exact hG
    refine hcomp.congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ z in 𝓝 x, valid (p.1 j) ((κ z) 1) := by
      have h1 : Tendsto κ (𝓝 x) (𝓝 y) := by
        have := hκ.continuousAt.tendsto
        rwa [hκx] at this
      exact h1.eventually hV
    filter_upwards [hfκ, hmem] with z hz hz'
    have e4 : (g.D.norm p).ν z = g.c.endPt p j side (κ z) := congrArg (g.D.norm p).ν hz.symm
    have e3 : L (g.neckField p w j side (κ z))
        = g.tube.pt (g.u p (g.c.endPt p j side (κ z))) (g.node j)
            (w (g.c.endPt p j side (κ z))) :=
      (g.nodeFrame j).symm_apply_apply _
    refine (congrArg (fun q => (⟨g.u p q, w q⟩ : I.TX)) e4).trans ?_
    exact (congrArg (fun v : I.V => (⟨g.u p (g.c.endPt p j side (κ z)), v⟩ : I.TX))
      ((congrArg (g.tube.pt (g.node j) (g.u p (g.c.endPt p j side (κ z)))) e3).trans
        (hback _ (htube _ hz') _))).symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.SectionC2
