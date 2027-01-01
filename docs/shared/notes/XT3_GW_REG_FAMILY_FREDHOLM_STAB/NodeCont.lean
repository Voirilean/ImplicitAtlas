import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Annuli
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeakJetComp

/-! Scratch: a source field with finite weighted norm is a continuous section of the
tangent bundle on the whole normalization, including the two lifts of every node. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.NodeCont

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

/-- Continuity can be read in any local parametrisation of the source. -/
lemma contAt_of_chart {T : Type} [TopologicalSpace T] {K : Type} [TopologicalSpace K]
    [ChartedSpace ℂ K] [IsManifold 𝓘(ℝ,ℂ) ∞ K] {f : PlaneCoord → K} {U : Set PlaneCoord}
    (hU : IsOpen U) {x : PlaneCoord} (hx : x ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ f U)
    (hd : Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) f x)) (s : K → T)
    (hs : ContinuousAt (fun y => s (f y)) x) : ContinuousAt s (f x) := by
  obtain ⟨κ, hκ, hκx, hfκ, -⟩ := local_inverse (E := PlaneCoord) (F := ℂ) hU hx hf hd
  have h1 : ContinuousAt (fun y => s (f (κ y))) (f x) := by
    refine ContinuousAt.comp (g := fun y => s (f y)) (f := κ) ?_ hκ.continuousAt
    rwa [hκx]
  exact h1.congr (hfκ.mono fun y hy => congrArg s hy)

lemma continuous_coord1 : Continuous fun x : PlaneCoord => x 1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

lemma diag_mem {I : Context} (g : G I) (hg : g.Good) (x : I.X) : (x, x) ∈ g.tube.target := by
  letI := I.J.ac.manifold
  have h6 := hg.2.2.2.1.2.2.2.2.2.1 x
  have h7 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ h6.1).1
  change (x, g.tube.exp x 0) ∈ g.tube.target at h7
  rwa [h6.2.1] at h7

/-- Parallel transport away from a fixed point is continuous in the tangent bundle. -/
lemma pt_cont {I : Context} (g : G I) (hg : g.Good) {Z : Type} [TopologicalSpace Z]
    (n : I.X) (A : Z → I.V) (Y : Z → I.X) (z0 : Z) (hA : ContinuousAt A z0)
    (hY : ContinuousAt Y z0) (hm : (n, Y z0) ∈ g.tube.target) :
    letI := I.J.ac.manifold
    ContinuousAt (fun z => (⟨Y z, g.tube.pt n (Y z) (A z)⟩ : I.TX)) z0 := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have htO : IsOpen g.tube.target := hT.2.1
  have hO : IsOpen {t : I.TX × I.X | (t.1.1,t.2) ∈ g.tube.target} :=
    htO.preimage (((FiberBundle.continuous_proj I.V
      (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _)).comp continuous_fst).prod_mk continuous_snd)
  have h1 : ContinuousAt
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      ((⟨n, A z0⟩ : I.TX), Y z0) :=
    (hT.2.2.2.2.1.contMDiffAt (hO.mem_nhds (show (n, Y z0) ∈ g.tube.target from hm))).continuousAt
  have hX : ContinuousAt (fun z => (⟨n, A z⟩ : I.TX)) z0 :=
    ContinuousAt.comp (g := fun v : I.V => (⟨n, v⟩ : I.TX)) (f := A)
      (FiberBundle.continuous_totalSpaceMk I.V
        (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) n).continuousAt hA
  exact ContinuousAt.comp (g := fun t : I.TX × I.X =>
      (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
    (f := fun z => ((⟨n, A z⟩ : I.TX), Y z)) h1 (hX.prod hY)

theorem section_continuous {I : Context} (g : G I) (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω)
    (w : g.Field p) (e : g.D.S.E) (r : ℝ) (h : g.SourceSq p w e r) :
    letI := I.J.ac.manifold
    Continuous (fun z : g.D.Riem p =>
      (⟨g.u p ((g.D.norm p).ν z), w ((g.D.norm p).ν z)⟩ : I.TX)) := by
  letI : TopologicalSpace I.Mod := I.τ I.B
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  have hc := hg.2.1
  have hn := hg.2.2.1
  have hT := hg.2.2.2.1
  have hP := hg.2.2.2.2.1
  have htO : IsOpen g.tube.target := hT.2.1
  have hUs : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => g.u p ((g.D.norm p).ν z)) :=
    (hP.2.2 p hp).1
  obtain ⟨-, a, b, ha, hb, -⟩ := h
  have hcyl : ∀ j (side : Bool), (p.1 j = 0 ∨ side = true) →
      ContinuousOn (g.neckField p w j side) {y | valid (p.1 j) (y 1)} := by
    intro j side hside
    have h1 := hb j
    unfold CylSq at h1
    dsimp only at h1
    by_cases h0 : p.1 j = 0
    · rw [if_pos h0] at h1
      obtain ⟨x, y, h2, h3, -⟩ := h1
      cases side
      · exact h3.1
      · exact h2.1
    · rw [if_neg h0] at h1
      obtain ⟨c, h2⟩ := h1
      rcases hside with h | h
      · exact absurd h h0
      · subst h; exact h2.1
  have hlimit : ∀ j (side : Bool), p.1 j = 0 → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ,
      ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
        ‖g.neckField p w j side y - g.nodeFrame j (w (g.c.pair p j 0))‖ < ε := by
    intro j side h0
    have h1 := hb j
    unfold CylSq at h1
    dsimp only at h1
    rw [if_pos h0] at h1
    obtain ⟨x, y, h2, h3, -⟩ := h1
    cases side
    · have := h3.2.2.1
      simpa [PieceKind.IsConstant] using this
    · have := h2.2.2.1
      simpa [PieceKind.IsConstant] using this
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  by_cases hmid : (g.D.norm p).ν z0 ∈ g.c.middle p (Real.exp (-1/4))
  swap
  · obtain ⟨i, z1, hz1, e1⟩ := (hc.2 p hp).2.1 hmid
    have hz2 : z1 ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hz1
    have hreg := (((hc.2 p hp).2.2.2.1 i).2 z1 hz2).1
    have hz0 : g.c.patch p i z1 = z0 := (g.D.norm p).unique_lift _ _ hreg e1
    rw [← hz0]
    refine contAt_of_chart (U := disk 2) Metric.isOpen_ball hz2 ((hc.2 p hp).2.2.2.1 i).1
      (((hc.2 p hp).2.2.2.1 i).2 z1 hz2).2 _ ?_
    have hΦ : ContinuousOn (fun t : PlaneCoord × I.R =>
        (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX)) (disk 2 ×ˢ univ) :=
      (hP.2.1 i).continuousOn
    have h2 : ContinuousOn (fun z => (⟨g.u p (g.c.pos p i z), w (g.c.pos p i z)⟩ : I.TX))
        (disk 2) := by
      refine (hΦ.comp (continuousOn_id.prod (ha i).1)
        (fun z hz => ⟨hz, mem_univ _⟩)).congr fun z hz => ?_
      have e2 : g.u p (g.c.pos p i z) = g.u 0 (g.c.pos 0 i z) := (hP.2.2 p hp).2.1 i z hz
      have e3 : (g.frame i z).symm (g.coreField p w i z) = w (g.c.pos p i z) :=
        (g.frame i z).symm_apply_apply _
      exact (congrArg (fun x => (⟨x, w (g.c.pos p i z)⟩ : I.TX)) e2).trans
        (congrArg (fun v : I.V => (⟨g.u 0 (g.c.pos 0 i z), v⟩ : I.TX)) e3.symm)
    exact h2.continuousAt (Metric.isOpen_ball.mem_nhds hz2)
  · obtain ⟨j, q, hq, e1⟩ := hmid
    have hN := (hn.2 p hp).2.2 j
    have hwO : IsOpen (wide (p.1 j)) := by
      have h1 : IsOpen {y : PlaneCoord | -1/4 < y 1} :=
        isOpen_lt continuous_const continuous_coord1
      by_cases h0 : p.1 j = 0
      · have : wide (p.1 j) = {y : PlaneCoord | -1/4 < y 1} := by
          ext y; simp [wide, h0]
        rw [this]; exact h1
      · have : wide (p.1 j) = {y : PlaneCoord | -1/4 < y 1} ∩
            {y : PlaneCoord | y 1 < 6 * length (p.1 j) + 1/4} := by
          ext y; simp [wide, h0]
        rw [this]
        exact h1.inter (isOpen_lt continuous_coord1 continuous_const)
    -- the tube relation on the valid part of a neck
    have htube : ∀ side (y : PlaneCoord), valid (p.1 j) (y 1) →
        (g.node j, g.u p (g.c.endPt p j side y)) ∈ g.tube.target := by
      intro side y hy
      obtain ⟨hx, hsrc, -⟩ := ((hP.2.2 p hp).2.2.2 j).2 side y hy
      have h7 := (hT.2.2.2.2.2.2.1 _ hsrc).1
      change (g.node j, g.tube.exp (g.node j) (g.flat p j side (y 1, y 0))) ∈ g.tube.target at h7
      rwa [← hx] at h7
    have hback : ∀ x : I.X, (g.node j, x) ∈ g.tube.target → ∀ v : I.V,
        g.tube.pt (g.node j) x (g.tube.pt x (g.node j) v) = v := by
      intro x hx v
      have h1 := (hT.2.2.2.2.2.2.2 _ _ hx).1
      exact ((hT.2.2.2.2.2.2.2 _ _ h1).2.2.2 v).1
    have hfs : Continuous fun v : I.R => (g.nodeFrame j).symm v :=
      (LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap).continuous
    have hsmall : ∀ t : ℂ, ‖t‖ < Real.exp (-1/4) → t ≠ 0 →
        ∃ y : PlaneCoord, disc y = t ∧ y 1 = -Real.log ‖t‖ ∧ 1/4 < y 1 := by
      intro t ht ht0
      obtain ⟨y, hy, hy1⟩ := disc_surj ht0
      refine ⟨y, hy, hy1, ?_⟩
      have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 ht0)).2 ht
      rw [hy1]; linarith
    -- points in the interior of a neck
    have hint : ∀ side (y : PlaneCoord), (p.1 j = 0 ∨ side = true) → 1/4 < y 1 →
        (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j)) →
        g.c.pair p j (box (p.1 j) side y) = (g.D.norm p).ν z0 →
        ContinuousAt (fun z : g.D.Riem p =>
          (⟨g.u p ((g.D.norm p).ν z), w ((g.D.norm p).ν z)⟩ : I.TX)) z0 := by
      intro side y hside hy1 hy2 e2
      have hyw : y ∈ wide (p.1 j) := ⟨by linarith, hy2.imp id (fun h => by linarith)⟩
      have h3 := (hN.2.2.2 side).2 y hyw
      have hz0 : g.c.cyl p j side y = z0 :=
        (g.D.norm p).unique_lift _ _ h3.2.1 (h3.1.trans e2)
      rw [← hz0]
      refine contAt_of_chart (U := wide (p.1 j)) hwO hyw (hN.2.2.2 side).1 h3.2.2.1 _ ?_
      have hV : {y' : PlaneCoord | valid (p.1 j) (y' 1)} ∈ 𝓝 y := by
        have h0y : (0:ℝ) < y 1 := by linarith
        have h1 : ∀ᶠ y' : PlaneCoord in 𝓝 y, (0:ℝ) < y' 1 :=
          (isOpen_lt continuous_const continuous_coord1).mem_nhds h0y
        rcases hy2 with h0 | hlt
        · exact h1.mono fun y' h => ⟨h.le, Or.inl h0⟩
        · have h2 : ∀ᶠ y' : PlaneCoord in 𝓝 y, y' 1 < 6 * length (p.1 j) :=
            (isOpen_lt continuous_coord1 continuous_const).mem_nhds hlt
          exact (h1.and h2).mono fun y' h => ⟨h.1.le, Or.inr h.2.le⟩
      have hA : ContinuousAt (fun y' => (g.nodeFrame j).symm (g.neckField p w j side y')) y :=
        ContinuousAt.comp (g := fun v : I.R => (g.nodeFrame j).symm v)
          (f := g.neckField p w j side) hfs.continuousAt
          ((hcyl j side hside).continuousAt hV)
      have hY : ContinuousAt (fun y' => g.u p (g.c.endPt p j side y')) y :=
        ContinuousAt.comp (g := fun z => g.u p ((g.D.norm p).ν z)) (f := g.c.cyl p j side)
          hUs.continuous.continuousAt ((hN.2.2.2 side).1.continuousOn.continuousAt
            (hwO.mem_nhds hyw))
      have hm := htube side y (mem_of_mem_nhds hV : y ∈ {y' : PlaneCoord | valid (p.1 j) (y' 1)})
      refine (pt_cont g hg (g.node j) _ _ y hA hY hm).congr ?_
      filter_upwards [hV] with y' hy'
      have hm' := htube side y' hy'
      have e3 : (g.nodeFrame j).symm (g.neckField p w j side y')
          = g.tube.pt (g.u p (g.c.endPt p j side y')) (g.node j)
              (w (g.c.endPt p j side y')) :=
        (g.nodeFrame j).symm_apply_apply _
      exact congrArg (fun v : I.V => (⟨g.u p (g.c.endPt p j side y'), v⟩ : I.TX))
        ((congrArg (g.tube.pt (g.node j) (g.u p (g.c.endPt p j side y'))) e3).trans
          (hback _ hm' _))
    have hq12 : q.1 * q.2 = p.1 j := hq.1
    have he1 : Real.exp (-1/4) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    by_cases h0 : p.1 j = 0
    swap
    · have hq1 : q.1 ≠ 0 := by
        intro h; apply h0; rw [← hq12, h, zero_mul]
      have hq2 : q.2 ≠ 0 := by
        intro h; apply h0; rw [← hq12, h, mul_zero]
      obtain ⟨y, hy, hy1, hy4⟩ := hsmall q.1 hq.2.1 hq1
      have hlt : y 1 < 6 * length (p.1 j) := by
        have h1 : ‖p.1 j‖ < ‖q.1‖ := by
          rw [← hq12, norm_mul]
          exact mul_lt_of_lt_one_right (norm_pos_iff.2 hq1) (lt_trans hq.2.2 he1)
        have h2 := Real.log_lt_log (norm_pos_iff.2 h0) h1
        rw [hy1, length]; linarith
      refine hint true y (Or.inr rfl) hy4 (Or.inr hlt) ?_
      have hbox : box (p.1 j) true y = q := by
        have : p.1 j / q.1 = q.2 := by rw [← hq12, mul_div_cancel_left₀ _ hq1]
        simp only [box, if_true, hy, this]
      rw [hbox]; exact e1
    · have hq0 : q.1 * q.2 = 0 := hq12.trans h0
      by_cases hq1 : q.1 = 0
      swap
      · have hq2 : q.2 = 0 := (mul_eq_zero.1 hq0).resolve_left hq1
        obtain ⟨y, hy, -, hy4⟩ := hsmall q.1 hq.2.1 hq1
        refine hint true y (Or.inl h0) hy4 (Or.inl h0) ?_
        have hbox : box (p.1 j) true y = q := by
          rw [h0, box_zero, hy]
          exact Prod.ext rfl hq2.symm
        rw [hbox]; exact e1
      by_cases hq2 : q.2 = 0
      swap
      · obtain ⟨y, hy, -, hy4⟩ := hsmall q.2 hq.2.2 hq2
        refine hint false y (Or.inl h0) hy4 (Or.inl h0) ?_
        have hbox : box (p.1 j) false y = q := by
          rw [h0, box_zero, hy]
          exact Prod.ext hq1.symm rfl
        rw [hbox]; exact e1
      -- the node itself
      have hq00 : q = 0 := Prod.ext hq1 hq2
      rw [hq00] at e1
      have hnode : g.u p (g.c.pair p j 0) = g.node j := ((hP.2.2 p hp).2.2.2 j).1 h0
      have hun : g.u p ((g.D.norm p).ν z0) = g.node j := by rw [← e1]; exact hnode
      set A : g.D.Riem p → I.V := fun z =>
        g.tube.pt (g.u p ((g.D.norm p).ν z)) (g.node j) (w ((g.D.norm p).ν z)) with hAdef
      have hA0 : A z0 = w (g.c.pair p j 0) := by
        change g.tube.pt (g.u p ((g.D.norm p).ν z0)) (g.node j) (w ((g.D.norm p).ν z0)) = _
        rw [hun, ← e1]
        exact (hT.2.2.2.2.2.1 (g.node j)).2.2.2 _
      haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
      have hQ : IsOpen (g.c.pair p j '' ann 0 2) := by
        have := hN.2.1
        change IsOpen (g.c.pair p j '' ann (p.1 j) 2) at this
        rwa [h0] at this
      have hgP : ∀ v ∈ ann 0 2, g.c.xy j (g.c.pair p j v).val = v := by
        intro v hv
        exact hN.2.2.1 v (by rw [h0]; exact hv)
      set O : Set (g.D.Riem p) := (g.D.norm p).ν ⁻¹' (g.c.pair p j '' ann 0 2) with hOdef
      have hO : IsOpen O := hQ.preimage (g.D.norm p).continuous
      have h00 : (0 : ℂ × ℂ) ∈ ann 0 2 := by
        refine ⟨by simp, by simp, by simp⟩
      have hzO : z0 ∈ O := ⟨0, h00, e1⟩
      have hW : ContinuousOn (fun z => g.c.xy j ((g.D.norm p).ν z).val) O := by
        refine ((hn.1 j).1.continuousOn.comp
          (continuous_subtype_val.comp (g.D.norm p).continuous).continuousOn ?_)
        rintro z ⟨v, hv, e2⟩
        exact ⟨p, hp, v, by rw [h0]; exact hv, congrArg Subtype.val e2⟩
      have hW0 : g.c.xy j ((g.D.norm p).ν z0).val = 0 := by rw [← e1]; exact hgP 0 h00
      have hfin : ((g.D.norm p).ν ⁻¹' {g.c.pair p j 0}).Finite := by
        have hns : (g.c.pair p j 0).val ∉ g.D.reg :=
          ((hn.2 p hp).1 (g.c.pair p j 0)).2 ⟨j, h0, rfl⟩
        obtain ⟨z1, z2, -, hz12⟩ := (g.D.norm p).two_lifts _ hns
        exact (Set.toFinite {z1, z2}).subset (fun x hx => (hz12 x).1 hx)
      have hne : ∀ᶠ z in 𝓝[≠] z0, (g.D.norm p).ν z ≠ g.c.pair p j 0 := by
        have hF : IsClosed (((g.D.norm p).ν ⁻¹' {g.c.pair p j 0}) \ {z0}) :=
          (hfin.subset diff_subset).isClosed
        have h1 : ∀ᶠ z in 𝓝 z0, z ∈ (((g.D.norm p).ν ⁻¹' {g.c.pair p j 0}) \ {z0})ᶜ :=
          hF.isOpen_compl.mem_nhds (fun h => h.2 rfl)
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzz h
        exact hz ⟨h, hzz⟩
      have hlim : Tendsto (fun z => g.nodeFrame j (A z)) (𝓝[≠] z0)
          (𝓝 (g.nodeFrame j (w (g.c.pair p j 0)))) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨R1, hR1⟩ := hlimit j true h0 ε hε
        obtain ⟨R2, hR2⟩ := hlimit j false h0 ε hε
        set R := max (max R1 R2) 1 with hRdef
        have hsm : ∀ᶠ z in 𝓝 z0, z ∈ O ∧ ‖g.c.xy j ((g.D.norm p).ν z).val‖ < Real.exp (-R) := by
          have h1 : Tendsto (fun z => ‖g.c.xy j ((g.D.norm p).ν z).val‖) (𝓝 z0) (𝓝 0) := by
            have h2 := (hW.continuousAt (hO.mem_nhds hzO)).norm
            rw [ContinuousAt, hW0, norm_zero] at h2
            exact h2
          have h3 : ∀ᶠ z in 𝓝 z0, z ∈ O := hO.mem_nhds hzO
          exact h3.and (h1.eventually (gt_mem_nhds (Real.exp_pos _)))
        filter_upwards [nhdsWithin_le_nhds hsm, hne] with z hz hzne
        obtain ⟨⟨v, hv, e2⟩, hsmallz⟩ := hz
        have hxy : g.c.xy j ((g.D.norm p).ν z).val = v := by rw [← e2]; exact hgP v hv
        rw [hxy] at hsmallz
        have hv0 : v ≠ 0 := by
          intro h; apply hzne; rw [← e2, h]
        have hv12 : v.1 * v.2 = 0 := hv.1
        have key : ∀ side : Bool, cmp side v ≠ 0 → cmp (!side) v = 0 →
            ∃ y : PlaneCoord, 0 < y 1 ∧ R ≤ y 1 ∧
              g.neckField p w j side y = g.nodeFrame j (A z) := by
          intro side hs1 hs2
          obtain ⟨y, hy, hy1⟩ := disc_surj hs1
          have hle : ‖cmp side v‖ ≤ ‖v‖ := by
            cases side
            · exact norm_snd_le v
            · exact norm_fst_le v
          have hR : R < y 1 := by
            have h1 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hs1)).2 (lt_of_le_of_lt hle hsmallz)
            rw [hy1]; linarith
          have hR1' : (1:ℝ) ≤ R := le_max_right _ _
          have hy0 : 0 < y 1 := by linarith
          have hyw : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl h0⟩
          have hep : g.c.endPt p j side y = (g.D.norm p).ν z := by
            rw [((hN.2.2.2 side).2 y hyw).1, h0, box_zero, hy, inc_cmp hs2, e2]
          refine ⟨y, hy0, hR.le, ?_⟩
          change g.nodeFrame j (g.tube.pt (g.u p (g.c.endPt p j side y)) (g.node j)
            (w (g.c.endPt p j side y))) = _
          rw [hep]
        rw [dist_eq_norm]
        by_cases h1 : v.1 = 0
        · have h2 : v.2 ≠ 0 := fun h2 => hv0 (Prod.ext h1 h2)
          obtain ⟨y, hy0, hyR, hy⟩ := key false h2 h1
          rw [← hy]
          exact hR2 y hy0 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hyR)
        · have h2 : v.2 = 0 := (mul_eq_zero.1 hv12).resolve_left h1
          obtain ⟨y, hy0, hyR, hy⟩ := key true h1 h2
          rw [← hy]
          exact hR1 y hy0 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hyR)
      have hA : ContinuousAt A z0 := by
        refine continuousWithinAt_compl_self.1 ?_
        unfold ContinuousWithinAt
        rw [hA0]
        have h1 := (hfs.continuousAt (x := g.nodeFrame j (w (g.c.pair p j 0)))).tendsto.comp hlim
        simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using h1
      have hm0 : (g.node j, g.u p ((g.D.norm p).ν z0)) ∈ g.tube.target := by
        rw [hun]; exact diag_mem g hg _
      have h1 := pt_cont g hg (g.node j) A (fun z => g.u p ((g.D.norm p).ν z)) z0 hA
        hUs.continuous.continuousAt hm0
      refine h1.congr ?_
      have h2 : ∀ᶠ z in 𝓝 z0, (g.node j, g.u p ((g.D.norm p).ν z)) ∈ g.tube.target :=
        (continuousAt_const.prod hUs.continuous.continuousAt).eventually_mem (htO.mem_nhds hm0)
      filter_upwards [h2] with z hz
      exact congrArg (fun v : I.V => (⟨g.u p ((g.D.norm p).ν z), v⟩ : I.TX)) (hback _ hz _)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.NodeCont
