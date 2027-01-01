import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.PerturbDef

/-!
# Smoothness of chartwise perturbation expressions across all chart targets
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1600000

/-- Smoothness of `pertTermChart` at `(y₀, t₀, 0)` for ALL `y₀ ∈ (B.bundle.S.chart a).target`
(including singular points!). -/
lemma pertTermChart_contDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m) (a : B.A)
    (k : Fin (Module.finrank ℝ g.D.S.E)) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) :
    ContDiffAt ℝ ∞
      (fun q : PlaneCoord × Mark I.r × I.R => pertTermChart B idx a k q.1 q.2.1 q.2.2)
      (y₀, t₀, 0) := by
  letI := g.D.S.P.geom.total
  letI := I.J.ac.manifold
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩ, -⟩ := hg.1
  have htube := hg.2.2.2.1
  have hpt_cont : ContinuousAt (fun y => point g p ((B.bundle.S.chart a).symm y)) y₀ := by
    have h1 := ((chartMap_contMDiffOn B a).contMDiffAt
      ((B.bundle.S.isOpen_target a).mem_nhds hy₀)).continuousAt
    have heq : (fun u => point g p ((B.bundle.S.chart a).symm u)) =
        (g.D.norm p).ν ∘ chartMap B a := funext fun u => point_eq_norm_ν g p _
    rw [heq]; exact (g.D.norm p).continuous.continuousAt.comp h1
  by_cases hreg₀ : (point g p ((B.bundle.S.chart a).symm y₀)).val ∈ g.D.reg
  · -- Regular point: agrees locally with smooth `perturbRep` expression.
    set q₀ : PlaneCoord × Mark I.r × I.R := (y₀, t₀, 0)
    set U : Set (PlaneCoord × Mark I.r × I.R) :=
      {q | q.1 ∈ (B.bundle.S.chart a).target ∧
        (point g p ((B.bundle.S.chart a).symm q.1)).val ∈ g.D.reg ∧
        (∀ j, q.2.1 j ∈ disk 2)}
    have hU_open : IsOpen U := by
      have h1 : IsOpen {q : PlaneCoord × Mark I.r × I.R | q.1 ∈ (B.bundle.S.chart a).target} :=
        (B.bundle.S.isOpen_target a).preimage continuous_fst
      have h2 : IsOpen {y ∈ (B.bundle.S.chart a).target |
          (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg} := by
        have hc : ContinuousOn (fun y => (point g p ((B.bundle.S.chart a).symm y)).val)
            (B.bundle.S.chart a).target := by
          intro y hy
          have h1 := ((chartMap_contMDiffOn B a).contMDiffAt
            ((B.bundle.S.isOpen_target a).mem_nhds hy)).continuousAt
          have heq : (fun u => (point g p ((B.bundle.S.chart a).symm u)).val) =
              (fun r => ((g.D.norm p).ν r).val) ∘ chartMap B a :=
            funext fun u => congrArg Subtype.val (point_eq_norm_ν g p _)
          rw [heq]
          exact ((continuous_subtype_val.comp (g.D.norm p).continuous).continuousAt.comp h1).continuousWithinAt
        exact hc.isOpen_inter_preimage (B.bundle.S.isOpen_target a) g.D.S.P.geom.open_smooth
      have h3 : IsOpen {q : PlaneCoord × Mark I.r × I.R | ∀ j, q.2.1 j ∈ disk 2} := by
        have heq : {q : PlaneCoord × Mark I.r × I.R | ∀ j, q.2.1 j ∈ disk 2} =
            ⋂ j : Fin I.r, {q | q.2.1 j ∈ disk 2} := by ext q; simp
        rw [heq]
        exact isOpen_iInter_of_finite fun j =>
          Metric.isOpen_ball.preimage ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
      have heqU : U = {q | q.1 ∈ {y ∈ (B.bundle.S.chart a).target |
          (point g p ((B.bundle.S.chart a).symm y)).val ∈ g.D.reg}} ∩
          {q | ∀ j, q.2.1 j ∈ disk 2} := by ext q; simp [U, and_assoc]
      rw [heqU]
      exact (h2.preimage continuous_fst).inter h3
    have hq₀U : q₀ ∈ U := ⟨hy₀, hreg₀, ht₀⟩
    let φ : PlaneCoord × Mark I.r × I.R →
        (Fin I.r → g.D.S.P.T) × TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T × I.X :=
      fun q => (fun j => g.c.fromDisk (idx j) (p, q.2.1 j), chartDirTX B a q.1, expChart B a (q.1, q.2.2))
    set S_lam : Set ((Fin I.r → g.D.S.P.T) × TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T × I.X) :=
      {r | g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) r.1 r.2.1.proj ∧
        r.2.1.snd ∈ g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) r.2.1.proj}
    have hmaps : MapsTo φ U S_lam := by
      rintro ⟨y, t, v⟩ ⟨hy, hreg, ht⟩
      refine ⟨⟨hreg, fun j => ⟨(((hg.2.1.2 p hp).2.2.2.1 (idx j)).2 (t j) (ht j)).1,
        (g.c.pos p (idx j) (t j)).2.trans (point g p ((B.bundle.S.chart a).symm y)).2.symm⟩⟩, ?_⟩
      change (chartDirTX B a y).2 ∈ g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g)
        (point g p ((B.bundle.S.chart a).symm y)).val
      rw [chartDirTX_snd_eq_dν B a hy,
        congrArg Subtype.val (point_eq_norm_ν g p ((B.bundle.S.chart a).symm y))]
      exact ((g.D.norm p).dν (chartMap B a y) (chartDir B a y)).2
    have hφ1_comp : ∀ j : Fin I.r,
        ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, TotalM I g) ∞
          (fun q => g.c.fromDisk (idx j) (p, q.2.1 j)) q₀ := fun j => by
      have hfd_at : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
          (g.c.fromDisk (idx j)) (p, t₀ j) :=
        (hg.2.1.1 (idx j)).2.2.1.contMDiffAt ((hΩ.prod Metric.isOpen_ball).mem_nhds ⟨hp, ht₀ j⟩)
      have harg : ContDiffAt ℝ ∞
          (fun q : PlaneCoord × Mark I.r × I.R => (p, q.2.1 j)) q₀ :=
        contDiffAt_const.prod
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin I.r => PlaneCoord) j).contDiff.contDiffAt.comp q₀
            (contDiffAt_fst.comp q₀ contDiffAt_snd))
      exact hfd_at.comp q₀ harg.contMDiffAt
    have hφ1 : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R)
        (ModelWithCorners.pi (fun _ : Fin I.r => 𝓘(ℝ, TotalM I g))) ∞
        (fun q => fun j => g.c.fromDisk (idx j) (p, q.2.1 j)) q₀ := by
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_pi.mpr fun j => (hφ1_comp j).continuousAt, ?_⟩
      rw [contDiffWithinAt_pi]
      intro j
      exact (contMDiffAt_iff.mp (hφ1_comp j)).2
    have hφ2 : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, TotalM I g).tangent ∞
        (fun q => chartDirTX B a q.1) q₀ :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := chartDirTX B a)
        (f := fun q : PlaneCoord × Mark I.r × I.R => q.1) q₀
        (chartDirTX_contMDiffAt B a hy₀) contDiffAt_fst.contMDiffAt
    have hsrc₀ : frameTX B a (y₀, 0) ∈ g.tube.source := by
      simpa [frameTX] using (htube.2.2.2.2.2.1 (baseMap B a y₀)).1
    have hφ3 : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V) ∞
        (fun q => expChart B a (q.1, q.2.2)) q₀ :=
      (expChart_contMDiffAt hg B hS a hy₀ hsrc₀).comp q₀
        (contDiffAt_fst.prod (contDiffAt_snd.comp q₀ contDiffAt_snd)).contMDiffAt
    have hφ_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R)
        ((ModelWithCorners.pi (fun _ : Fin I.r => 𝓘(ℝ, TotalM I g))).prod
          (𝓘(ℝ, TotalM I g).tangent.prod 𝓘(ℝ, I.V))) ∞ φ q₀ :=
      hφ1.prod_mk (hφ2.prod_mk hφ3)
    have hGk_spec := (g.D.S.lam.smooth (perturbBasis g k)).choose_spec
    have hGk_comp : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun q => perturbRep g k (φ q)) q₀ :=
      ((hGk_spec.1 (φ q₀) (hmaps hq₀U)).comp q₀ hφ_at.contMDiffWithinAt hmaps).contMDiffAt
        (hU_open.mem_nhds hq₀U)
    have hGk_tx : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V).tangent ∞
        (fun q => (⟨expChart B a (q.1, q.2.2), (perturbRep g k (φ q)).2⟩ : I.TX)) q₀ := by
      refine hGk_comp.congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hq₀U] with q hq
      have hmemS := hmaps hq
      have hval := hGk_spec.2 (φ q).1 (φ q).2.1.1 hmemS.1 (φ q).2.2 ⟨(φ q).2.1.2, hmemS.2⟩
      exact Bundle.TotalSpace.ext (congrArg Bundle.TotalSpace.proj hval).symm (by simp)
    have hdiag : (expChart B a (y₀, 0), baseMap B a y₀) ∈ g.tube.target := by
      have h0 := htube.2.2.2.2.2.1 (baseMap B a y₀)
      have hexp0 : expChart B a (y₀, 0) = baseMap B a y₀ := by simpa [expChart] using h0.2.1
      rw [hexp0]; simpa [h0.2.1] using (htube.2.2.2.2.2.2.1 ⟨baseMap B a y₀, 0⟩ h0.1).1
    have hbase : ContMDiffAt 𝓘(ℝ, PlaneCoord × Mark I.r × I.R) 𝓘(ℝ, I.V) ∞
        (fun q => baseMap B a q.1) q₀ :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := baseMap B a)
        (f := fun q : PlaneCoord × Mark I.r × I.R => q.1) q₀
        (baseMap_contMDiffAt B a hy₀) contDiffAt_fst.contMDiffAt
    have hpt := tube_pt_contMDiffAt g hg hGk_tx hbase hdiag
    have hraw := frameSymm_apply_contDiffAt hg B hS a contDiffAt_fst hy₀ hpt
    refine hraw.congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hq₀U] with q hq
    dsimp only [pertTermChart, φ]
    rw [if_pos hq.2.1]
  · -- Singular point: vanishes identically on an open neighborhood inside `g.c.middle p 1`.
    rcases ((hg.2.2.1.2 p hp).1 (point g p ((B.bundle.S.chart a).symm y₀))).1 hreg₀ with ⟨j, ha, hpair⟩
    have hmid_open : IsOpen (g.c.pair p j '' ann (p.1 j) 1) := by
      -- `ann a 1` is open inside `ann a 2`, and `g.c.xy j` pulls back `ann a 1` on open `pair '' ann a 2`!
      have hopen2 : IsOpen (g.c.pair p j '' ann (p.1 j) 2) := ((hg.2.2.1.2 p hp).2.2 j).2.1
      have hcont_xy : ContinuousOn (fun q : g.D.C p => g.c.xy j q.val) (g.c.pair p j '' ann (p.1 j) 2) := by
        intro q hq
        rcases hq with ⟨z', hz', rfl⟩
        have hS : (g.c.pair p j z').val ∈
            {r | ∃ p' ∈ g.D.Ω, ∃ z'' ∈ ann (p'.1 j) 2, (g.c.pair p' j z'').val = r} :=
          ⟨p, hp, z', hz', rfl⟩
        have h1 := ((hg.2.2.1.1 j).1 _ hS).continuousWithinAt
        have hmaps : MapsTo (fun x : g.D.C p => x.val) (g.c.pair p j '' ann (p.1 j) 2)
            {r | ∃ p' ∈ g.D.Ω, ∃ z'' ∈ ann (p'.1 j) 2, (g.c.pair p' j z'').val = r} := by
          rintro _ ⟨z'', hz'', rfl⟩; exact ⟨p, hp, z'', hz'', rfl⟩
        exact h1.comp continuous_subtype_val.continuousWithinAt hmaps
      have heq_set : g.c.pair p j '' ann (p.1 j) 1 =
          (g.c.pair p j '' ann (p.1 j) 2) ∩
            (fun q : g.D.C p => g.c.xy j q.val) ⁻¹' {z : ℂ × ℂ | ‖z.1‖ < 1 ∧ ‖z.2‖ < 1} := by
        ext q; constructor
        · rintro ⟨z', hz', rfl⟩
          have hz2 : z' ∈ ann (p.1 j) 2 := ⟨hz'.1, hz'.2.1.trans one_lt_two, hz'.2.2.trans one_lt_two⟩
          refine ⟨⟨z', hz2, rfl⟩, ?_⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq]
          rw [((hg.2.2.1.2 p hp).2.2 j).2.2.1 z' hz2]; exact hz'.2
        · rintro ⟨⟨z', hz2, rfl⟩, hlt⟩
          simp only [Set.mem_preimage, Set.mem_setOf_eq] at hlt
          rw [((hg.2.2.1.2 p hp).2.2 j).2.2.1 z' hz2] at hlt
          exact ⟨z', ⟨hz2.1, hlt⟩, rfl⟩
      rw [heq_set]
      exact hcont_xy.isOpen_inter_preimage hopen2
        ((isOpen_lt continuous_norm continuous_const).preimage continuous_fst |>.inter
          ((isOpen_lt continuous_norm continuous_const).preimage continuous_snd))
    have h0_ann1 : (0 : ℂ × ℂ) ∈ ann (p.1 j) 1 := ⟨by simp [ha], by simp, by simp⟩
    have hy₀_mid : point g p ((B.bundle.S.chart a).symm y₀) ∈ g.c.pair p j '' ann (p.1 j) 1 :=
      ⟨0, h0_ann1, hpair.symm⟩
    have hev_y : ∀ᶠ q : PlaneCoord × Mark I.r × I.R in 𝓝 (y₀, t₀, 0),
        q.1 ∈ (B.bundle.S.chart a).target ∧
        point g p ((B.bundle.S.chart a).symm q.1) ∈ g.c.pair p j '' ann (p.1 j) 1 ∧
        ∀ i, q.2.1 i ∈ disk 2 := by
      have h1 : ∀ᶠ q : PlaneCoord × Mark I.r × I.R in 𝓝 (y₀, t₀, 0),
          q.1 ∈ (B.bundle.S.chart a).target :=
        continuousAt_fst.eventually ((B.bundle.S.isOpen_target a).mem_nhds hy₀)
      have hpt_q : ContinuousAt
          (fun q : PlaneCoord × Mark I.r × I.R => point g p ((B.bundle.S.chart a).symm q.1))
          (y₀, t₀, (0 : I.R)) :=
        ContinuousAt.comp (g := fun y : PlaneCoord => point g p ((B.bundle.S.chart a).symm y))
          (f := fun q : PlaneCoord × Mark I.r × I.R => q.1) hpt_cont continuousAt_fst
      have h2 : ∀ᶠ q : PlaneCoord × Mark I.r × I.R in 𝓝 (y₀, t₀, 0),
          point g p ((B.bundle.S.chart a).symm q.1) ∈ g.c.pair p j '' ann (p.1 j) 1 :=
        hpt_q.eventually (hmid_open.mem_nhds hy₀_mid)
      have h3 : ∀ᶠ q : PlaneCoord × Mark I.r × I.R in 𝓝 (y₀, t₀, 0), ∀ i, q.2.1 i ∈ disk 2 := by
        rw [eventually_all]
        intro i
        exact (((continuous_apply i).continuousAt.comp (continuousAt_fst.comp continuousAt_snd))).eventually
          (Metric.isOpen_ball.mem_nhds (ht₀ i))
      exact h1.and (h2.and h3)
    refine (contDiffAt_const (c := (0 : I.R))).congr_of_eventuallyEq ?_
    filter_upwards [hev_y] with q ⟨hq1, hq2, hq3⟩
    exact pertTermChart_eq_zero_of_middle hg hp B idx a k hq1 ⟨j, hq2⟩ hq3 q.2.2

/-- Smoothness of `pertCoordChart` at `(y₀, e₀, t₀, 0)` for ALL `y₀ ∈ (B.bundle.S.chart a).target`. -/
lemma pertCoordChart_contDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (hS : SmoothFrame B) (idx : Fin I.r → Fin g.c.m) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) (e₀ : g.D.S.E)
    {t₀ : Mark I.r} (ht₀ : ∀ j, t₀ j ∈ disk 2) :
    ContDiffAt ℝ ∞
      (fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R => pertCoordChart B idx a q.1 q.2.1 q.2.2.1 q.2.2.2)
      (y₀, e₀, t₀, 0) := by
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  refine ContDiffAt.sum fun k _ => ?_
  let coord_k : g.D.S.E →L[ℝ] ℝ := ((perturbBasis g).coord k).toContinuousLinearMap
  have hcoeff : ContDiffAt ℝ ∞
      (fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R =>
        (perturbBasis g).repr (g.D.S.center.param + q.2.1) k) (y₀, e₀, t₀, 0) :=
    coord_k.contDiff.contDiffAt.comp _ (contDiffAt_const.add (contDiffAt_fst.comp _ contDiffAt_snd))
  have hterm : ContDiffAt ℝ ∞
      (fun q : PlaneCoord × g.D.S.E × Mark I.r × I.R =>
        pertTermChart B idx a k q.1 q.2.2.1 q.2.2.2) (y₀, e₀, t₀, (0 : I.R)) :=
    (pertTermChart_contDiffAt hg hp B hS idx a k hy₀ ht₀).comp (y₀, e₀, t₀, (0 : I.R))
      (contDiffAt_fst.prod ((contDiffAt_fst.comp (y₀, e₀, t₀, (0 : I.R))
        (contDiffAt_snd.comp (y₀, e₀, t₀, (0 : I.R)) contDiffAt_snd)).prod
        (contDiffAt_snd.comp (y₀, e₀, t₀, (0 : I.R))
          (contDiffAt_snd.comp (y₀, e₀, t₀, (0 : I.R)) contDiffAt_snd))))
  exact hcoeff.smul hterm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
