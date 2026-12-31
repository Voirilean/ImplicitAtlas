import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.NodeModel
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Covers
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry

/-!
# Vanishing of Nodal Perturbation on Cylindrical Strips

Proves `lam_pullback_eq_zero_on_valid`: the perturbation `g.D.S.lam.pullback` vanishes on the
entire closed strip `{y | valid (p.1 j) (y 1)}` (using `g.Labels` on the open strip
`g.c.middle p 1` and continuity from `g.D.S.lam.smooth` at the boundary circles).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

lemma box_mem_ann_one {a : ℂ} {b : Bool} {y : PlaneCoord}
    (hy0 : 0 < y 1) (hy1 : a = 0 ∨ y 1 < 6 * length a) :
    box a b y ∈ ann a 1 := by
  have h1 : ‖disc y‖ < 1 := by
    rw [Insert.norm_disc]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : ‖a / disc y‖ < 1 := by
    rcases hy1 with rfl | hlt
    · simp
    · by_cases ha : a = 0
      · simp [ha]
      · rw [norm_div_disc ha y]
        exact Real.exp_lt_one_iff.mpr (by linarith)
  have hmul : disc y * (a / disc y) = a := mul_div_cancel₀ a (Insert.disc_ne_zero y)
  cases b <;> refine ⟨?_, ?_, ?_⟩
  · simpa [box, mul_comm] using hmul
  · simpa [box] using h2
  · simpa [box] using h1
  · simpa [box] using hmul
  · simpa [box] using h1
  · simpa [box] using h2

private lemma lam_pullback_eq_zero_of_open {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy0 : 0 < y 1) (hy1 : p.1 j = 0 ∨ y 1 < 6 * length (p.1 j))
    (e : g.D.S.E) (pts : Fin I.r → g.D.C p) (hpts : ∀ i, (pts i).val ∈ g.D.reg)
    (x : I.X) (v : ℂ) :
    g.D.S.lam.pullback e (g.D.base p) (fun i => (pts i).val)
      (fun i => ⟨hpts i, (pts i).property⟩) (g.c.cyl p j b y) x v = 0 := by
  have hyw : y ∈ wide (p.1 j) :=
    ⟨by linarith, hy1.imp_right fun h => by linarith⟩
  have hcyl := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw
  have hmid : g.c.endPt p j b y ∈ g.c.middle p 1 :=
    ⟨j, box (p.1 j) b y, box_mem_ann_one hy0 hy1, hcyl.1.symm⟩
  have hreg : (g.c.endPt p j b y).val ∈ g.D.reg := hcyl.2.1
  unfold NodalPerturbation.pullback
  dsimp only
  rw [dif_pos hreg]
  have hlab := (hg.2.2.2.2.2.2 p hp).2.1 e
    ⟨(fun i => (pts i).val, (g.c.endPt p j b y).val),
      ⟨hreg, fun i => ⟨hpts i, (pts i).property.trans (g.c.endPt p j b y).property.symm⟩⟩⟩ x
  have hmem : (g.c.endPt p j b y).val ∈ Subtype.val '' g.c.middle p 1 := ⟨_, hmid, rfl⟩
  have hv0 := hlab.resolve_right (not_not.mpr hmem)
  rw [hv0]
  rfl

/-- `λ.pullback` vanishes on the entire closed strip `{y | valid (p.1 j) (y 1)}`. -/
theorem lam_pullback_eq_zero_on_valid {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : valid (p.1 j) (y 1))
    (e : g.D.S.E) (pts : Fin I.r → g.D.C p) (hpts : ∀ i, (pts i).val ∈ g.D.reg)
    (x : I.X) (v : ℂ) :
    g.D.S.lam.pullback e (g.D.base p) (fun i => (pts i).val)
      (fun i => ⟨hpts i, (pts i).property⟩) (g.c.cyl p j b y) x v = 0 := by
  by_cases hopen : 0 < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j))
  · exact lam_pullback_eq_zero_of_open hg hp j b hopen.1 hopen.2 e pts hpts x v
  · letI := I.J.ac.manifold
    letI := g.D.S.P.geom.total
    have hyw : y ∈ wide (p.1 j) := Cover.valid_mem_wide hy
    have hcyl_sm := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
    have hcyl_pr := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2
    obtain ⟨u, hu⟩ := (hcyl_pr y hyw).2.2.1.2 v
    let u₀ : PlaneCoord := u
    have hu₀ : g.deriv p (g.c.cyl p j b) y u₀ = v := hu
    obtain ⟨G, hG_sm, hG_eq⟩ := g.D.S.lam.smooth e
    let φ : PlaneCoord → g.D.S.P.T := fun z => (g.c.endPt p j b z).val
    have hφ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord)
        𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞ φ (wide (p.1 j)) :=
      (g.D.norm p).smooth.comp_contMDiffOn hcyl_sm
    have hwide_o : IsOpen (wide (p.1 j)) := wide_isOpen (p.1 j)
    have htan := hφ_sm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hwide_o.uniqueMDiffOn
    let sec : PlaneCoord → TangentBundle 𝓘(ℝ, PlaneCoord) PlaneCoord := fun z => ⟨z, u₀⟩
    have hsec : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord).tangent ∞ sec :=
      contMDiff_tangentBundle_const u₀
    let τ : PlaneCoord → TangentBundle 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T :=
      fun z => tangentMapWithin 𝓘(ℝ, PlaneCoord)
        𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) φ (wide (p.1 j)) ⟨z, u₀⟩
    have hτ_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord)
        𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)).tangent ∞ τ (wide (p.1 j)) :=
      htan.comp hsec.contMDiffOn fun _ hz => hz
    have hτ_val : ∀ z ∈ wide (p.1 j),
        τ z = ⟨(g.c.endPt p j b z).val,
          ((g.D.norm p).dν (g.c.cyl p j b z) (g.deriv p (g.c.cyl p j b) z u₀)).val⟩ := by
      intro z hz
      have hφ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord)
          𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) φ z :=
        (hφ_sm.contMDiffAt (hwide_o.mem_nhds hz)).mdifferentiableAt (by simp)
      have hν_md : MDifferentiableAt 𝓘(ℝ, ℂ)
          𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) (fun q => ((g.D.norm p).ν q).val)
          (g.c.cyl p j b z) :=
        ((g.D.norm p).smooth _).mdifferentiableAt (by simp)
      have hcyl_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) z :=
        (hcyl_sm.contMDiffAt (hwide_o.mem_nhds hz)).mdifferentiableAt (by simp)
      show (⟨φ z, mfderivWithin 𝓘(ℝ, PlaneCoord)
        𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) φ (wide (p.1 j)) z u₀⟩ :
        TangentBundle 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T) = _
      rw [mfderivWithin_eq_mfderiv (hwide_o.uniqueMDiffWithinAt hz) hφ_md]
      have hc := mfderiv_comp z hν_md hcyl_md
      change (⟨(g.c.endPt p j b z).val,
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
          ((fun q => ((g.D.norm p).ν q).val) ∘ g.c.cyl p j b) z u₀⟩ :
        TangentBundle 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T) = _
      rw [hc]
      rfl
    let γ : PlaneCoord → (Fin I.r → g.D.S.P.T) ×
        TangentBundle 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T × I.X :=
      fun z => (fun i => (pts i).val, τ z, x)
    have hγ_cont : ContinuousOn γ (wide (p.1 j)) :=
      continuousOn_const.prod (hτ_sm.continuousOn.prod continuousOn_const)
    have hγ_maps : MapsTo γ (wide (p.1 j))
        {q | g.D.S.P.F.InFibreProduct 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))
          𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) q.1 q.2.1.proj ∧
          q.2.1.snd ∈ g.D.S.P.F.vertical 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))
            𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) q.2.1.proj} := by
      intro z hz
      have hreg := (hcyl_pr z hz).2.1
      dsimp only [γ, mem_setOf_eq]
      rw [hτ_val z hz]
      refine ⟨⟨hreg, fun i => ⟨hpts i, (pts i).property.trans (g.c.endPt p j b z).property.symm⟩⟩,
        ((g.D.norm p).dν (g.c.cyl p j b z) (g.deriv p (g.c.cyl p j b) z u₀)).property⟩
    have hGγ_cont : ContinuousOn (G ∘ γ) (wide (p.1 j)) :=
      hG_sm.continuousOn.comp hγ_cont hγ_maps
    let p₀ : I.TX := ⟨x, 0⟩
    have hH_cont : ContinuousAt (fun z => (chartAt (ModelProd I.V I.V) p₀ (G (γ z))).2) y := by
      have hmem : G (γ y) ∈ (chartAt (ModelProd I.V I.V) p₀).source := by
        have hreg := (hcyl_pr y hyw).2.1
        have hGeq : G (γ y) = ⟨x, g.D.S.lam.value e
            ⟨(fun i => (pts i).val, (g.c.endPt p j b y).val),
              ⟨hreg, fun i => ⟨hpts i, (pts i).property.trans (g.c.endPt p j b y).property.symm⟩⟩⟩ x
            ((g.D.norm p).dν (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y u₀))⟩ := by
          dsimp only [γ]; rw [hτ_val y hyw]; exact hG_eq _ _ _ _ _
        rw [hGeq]
        simp [FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_source,
          mem_chart_source, p₀]
      have hch : ContinuousAt (chartAt (ModelProd I.V I.V) p₀) (G (γ y)) :=
        (chartAt (ModelProd I.V I.V) p₀).continuousAt hmem
      have hGγ_at : ContinuousAt (fun z => G (γ z)) y :=
        hGγ_cont.continuousAt (hwide_o.mem_nhds hyw)
      exact ContinuousAt.comp
        (g := fun q : I.TX => (chartAt (ModelProd I.V I.V) p₀ q).2)
        (f := fun z : PlaneCoord => G (γ z))
        (continuousAt_snd.comp hch) hGγ_at
    have hchart_snd : ∀ w : I.V, (chartAt (ModelProd I.V I.V) p₀ (⟨x, w⟩ : I.TX)).2 = w := by
      intro w
      change (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x ⟨x, w⟩).2 = w
      rw [TangentBundle.trivializationAt_apply]
      simp only [PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ,
        Function.comp_id, Function.id_comp]
      have hev : (↑(chartAt I.V x) ∘ ↑(chartAt I.V x).symm) =ᶠ[𝓝 (chartAt I.V x x)] id := by
        filter_upwards [(chartAt I.V x).open_target.mem_nhds
          ((chartAt I.V x).map_source (mem_chart_source I.V x))] with z hz
        exact (chartAt I.V x).right_inv hz
      rw [hev.fderiv_eq, fderiv_id]; rfl
    have hH_eq : ∀ z ∈ wide (p.1 j),
        (chartAt (ModelProd I.V I.V) p₀ (G (γ z))).2 =
          g.D.S.lam.pullback e (g.D.base p) (fun i => (pts i).val)
            (fun i => ⟨hpts i, (pts i).property⟩) (g.c.cyl p j b z) x
            (g.deriv p (g.c.cyl p j b) z u₀) := by
      intro z hz
      have hreg := (hcyl_pr z hz).2.1
      have hGeq : G (γ z) = ⟨x, g.D.S.lam.value e
          ⟨(fun i => (pts i).val, (g.c.endPt p j b z).val),
            ⟨hreg, fun i => ⟨hpts i, (pts i).property.trans (g.c.endPt p j b z).property.symm⟩⟩⟩ x
          ((g.D.norm p).dν (g.c.cyl p j b z) (g.deriv p (g.c.cyl p j b) z u₀))⟩ := by
        dsimp only [γ]; rw [hτ_val z hz]; exact hG_eq _ _ _ _ _
      rw [hGeq, hchart_snd]
      unfold NodalPerturbation.pullback
      dsimp only
      rw [dif_pos hreg]
    let sgn : ℝ := if y 1 = 0 then 1 else -1
    let ySeq : ℕ → PlaneCoord := fun n => y + (sgn / ((n : ℝ) + 2)) • planeDir 1
    have hySeq_tendsto : Tendsto ySeq atTop (𝓝 y) := by
      have h0 : Tendsto (fun n : ℕ => sgn / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add] using
          (tendsto_const_div_atTop_nhds_zero_nat sgn).comp (tendsto_add_atTop_nat 2)
      simpa using (tendsto_const_nhds (x := y)).add (h0.smul tendsto_const_nhds)
    have hySeq_open : ∀ n : ℕ, 0 < ySeq n 1 ∧ (p.1 j = 0 ∨ ySeq n 1 < 6 * length (p.1 j)) := by
      intro n
      have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt_half : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 2)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hySeq1 : ySeq n 1 = y 1 + sgn / ((n : ℝ) + 2) := by
        simp [ySeq, planeDir, EuclideanSpace.single_apply]
      by_cases hy0 : y 1 = 0
      · have hsgn : sgn = 1 := if_pos hy0
        rw [hySeq1, hy0, zero_add, hsgn]
        refine ⟨by positivity, ?_⟩
        rcases hy.2 with ha | _
        · exact Or.inl ha
        · by_cases ha : p.1 j = 0
          · exact Or.inl ha
          · right
            have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
            linarith
      · have hsgn : sgn = -1 := if_neg hy0
        have hy_pos : 0 < y 1 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        have ha : p.1 j ≠ 0 := by
          intro h0; exact hopen ⟨hy_pos, Or.inl h0⟩
        have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
        have hy_eq : y 1 = 6 * length (p.1 j) := by
          rcases hy.2 with h0 | hle
          · exact (ha h0).elim
          · by_contra hne
            exact hopen ⟨hy_pos, Or.inr (lt_of_le_of_ne hle hne)⟩
        rw [hySeq1, hsgn, hy_eq]
        have hneg : (-1 : ℝ) / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := by ring
        rw [hneg]
        refine ⟨by linarith, Or.inr (by linarith [div_pos (by norm_num : (0 : ℝ) < 1) hpos_den])⟩
    have hzero_seq : ∀ n : ℕ, (chartAt (ModelProd I.V I.V) p₀ (G (γ (ySeq n)))).2 = 0 := by
      intro n
      have ho := hySeq_open n
      have hw : ySeq n ∈ wide (p.1 j) := ⟨by linarith [ho.1], ho.2.imp_right fun h => by linarith⟩
      rw [hH_eq (ySeq n) hw]
      exact lam_pullback_eq_zero_of_open hg hp j b ho.1 ho.2 e pts hpts x _
    have hlim1 : Tendsto (fun n => (chartAt (ModelProd I.V I.V) p₀ (G (γ (ySeq n)))).2)
        atTop (𝓝 ((chartAt (ModelProd I.V I.V) p₀ (G (γ y))).2)) :=
      hH_cont.tendsto.comp hySeq_tendsto
    have hlim2 : Tendsto (fun n => (chartAt (ModelProd I.V I.V) p₀ (G (γ (ySeq n)))).2)
        atTop (𝓝 (0 : I.V)) := by
      simp_rw [hzero_seq]; exact tendsto_const_nhds
    have hval0 : (chartAt (ModelProd I.V I.V) p₀ (G (γ y))).2 = 0 :=
      tendsto_nhds_unique hlim1 hlim2
    rw [hH_eq y hyw, hu₀] at hval0
    exact hval0

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
