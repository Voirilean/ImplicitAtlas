import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
# C.13.5: Banach-model invariance of Floer–Hofer kernel gluing

Proves `FloerGluingModelChangeConnected` (Pardon arXiv:1309.2370v6, §C.13.2 and §C.13.5;
[FH93, Thm. 10]): given two matching pairs `(m₁, m₂)` and `(m₁', m₂')` with the same underlying
`(stage.path, stage.map)`, the unique Banach-model comparison isomorphisms from
`FloerDerivative.comparison` conjugate pregluing diagrams, compactly supported stabilizations,
`L²`-orthogonal projections, and kernel-gluing isomorphisms at every sufficiently large neck
length `L`, yielding a constant-in-`t` `FloerGluingKernelFamily` along the constant-stage
transports.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

open scoped TensorProduct Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.ModelChange

open Filter Topology Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm

/-! ### 1. Stage comparison and constant-stage `FloerTransport` -/

section StageAndModel

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem stage_path_eq_of_isPregluing {A : FloerTube q} {L : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (hp₁ : m₁.stage.path = m₁'.stage.path)
    (hp₂ : m₂.stage.path = m₂'.stage.path)
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hd₀ : d₀.IsPregluing A L) (hd₁ : d₁.IsPregluing A L) :
    d₀.glued.stage.path = d₁.glued.stage.path := by
  have hH : d₀.glued.stage.path.H = d₁.glued.stage.path.H := by
    funext s
    rcases le_total 0 s with hs | hs
    · rw [(hd₀.2.2.2.1 s hs).1, (hd₁.2.2.2.1 s hs).1, hp₁]
    · rw [(hd₀.2.2.2.2.1 s hs).1, (hd₁.2.2.2.2.1 s hs).1, hp₂]
  have hJ : d₀.glued.stage.path.J = d₁.glued.stage.path.J := by
    funext s
    rcases le_total 0 s with hs | hs
    · rw [(hd₀.2.2.2.1 s hs).2, (hd₁.2.2.2.1 s hs).2, hp₁]
    · rw [(hd₀.2.2.2.2.1 s hs).2, (hd₁.2.2.2.2.1 s hs).2, hp₂]
  have hminus : d₀.glued.stage.path.minus = d₁.glued.stage.path.minus := by
    let R : ℕ := max d₀.glued.R d₁.glued.R
    have h1 : d₀.glued.stage.path.J (-(R : ℝ)) = d₀.glued.stage.path.minus :=
      (d₀.glued.stage.left (-(R : ℝ))
        (neg_le_neg (Nat.cast_le.mpr (le_max_left d₀.glued.R d₁.glued.R)))).2
    have h2 : d₁.glued.stage.path.J (-(R : ℝ)) = d₁.glued.stage.path.minus :=
      (d₁.glued.stage.left (-(R : ℝ))
        (neg_le_neg (Nat.cast_le.mpr (le_max_right d₀.glued.R d₁.glued.R)))).2
    rw [← h1, ← h2, hJ]
  have hplus : d₀.glued.stage.path.plus = d₁.glued.stage.path.plus := by
    let R : ℕ := max d₀.glued.R d₁.glued.R
    have h1 : d₀.glued.stage.path.J (R : ℝ) = d₀.glued.stage.path.plus :=
      (d₀.glued.stage.right (R : ℝ)
        (Nat.cast_le.mpr (le_max_left d₀.glued.R d₁.glued.R))).2
    have h2 : d₁.glued.stage.path.J (R : ℝ) = d₁.glued.stage.path.plus :=
      (d₁.glued.stage.right (R : ℝ)
        (Nat.cast_le.mpr (le_max_right d₀.glued.R d₁.glued.R))).2
    rw [← h1, ← h2, hJ]
  cases hp₀ : d₀.glued.stage.path
  cases hp₁' : d₁.glued.stage.path
  simp only [hp₀, hp₁'] at hH hJ hminus hplus
  subst hH hJ hminus hplus
  rfl

private theorem stage_map_eq_of_isPregluing {A : FloerTube q} {L : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (hm₁ : m₁.stage.map = m₁'.stage.map)
    (hm₂ : m₂.stage.map = m₂'.stage.map)
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hd₀ : d₀.IsPregluing A L) (hd₁ : d₁.IsPregluing A L) :
    d₀.glued.stage.map = d₁.glued.stage.map := by
  have hu : d₀.glued.stage.map.u = d₁.glued.stage.map.u := by
    refine ContinuousMap.ext fun z => ?_
    rcases z with ⟨t, s⟩
    by_cases h1 : 1 ≤ s
    · rw [hd₀.2.2.2.2.2.1 t s h1, hd₁.2.2.2.2.2.1 t s h1, hm₁]
    · by_cases h2 : s ≤ -1
      · rw [hd₀.2.2.2.2.2.2.1 t s h2, hd₁.2.2.2.2.2.2.1 t s h2, hm₂]
      · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [(hd₀.2.2.2.2.2.2.2 t s habs).2.2, (hd₁.2.2.2.2.2.2.2 t s habs).2.2, hm₁, hm₂]
  cases hmu₀ : d₀.glued.stage.map
  cases hmu₁ : d₁.glued.stage.map
  simp only [hmu₀, hmu₁] at hu
  subst hu
  rfl

private theorem includeData_eq_of_stage_eq
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁
  cases s₂
  dsimp only at hpath hmap
  subst hpath
  subst hmap
  rfl

private theorem floerMetric_eq_of_stage_eq
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map)
    (s : ℝ) (x : T.M) (v w : T.E) :
    s₁.includeData.1.raw.floerMetric s x v w =
      s₂.includeData.1.raw.floerMetric s x v w := by
  cases s₁
  cases s₂
  dsimp only at hpath hmap
  subst hpath
  subst hmap
  rfl

private theorem isFloerLinearizationOn_cast {x y : FloerOperatorDatum} (h : x = y)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel x W} {tgt : FloerTargetModel x Y} {op : W →L[ℝ] Y}
    (hmod : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h
  exact hmod

private theorem src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h
  cases hξ
  rfl

private theorem tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h
  cases hη
  rfl

private theorem modelComparison_of_stage_eq
    (g₁ g₂ : FloerModelledDatum T p r k δ)
    (hpath : g₁.stage.path = g₂.stage.path) (hmap : g₁.stage.map = g₂.stage.map) :
    ∃ (eW : g₁.W ≃L[ℝ] g₂.W) (eY : g₁.Y ≃L[ℝ] g₂.Y),
      (∀ (w : g₁.W) (ξ : PlaneCoord → T.E), g₁.src.rel w ξ → g₂.src.rel (eW w) ξ) ∧
      (∀ (y : g₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        g₁.tgt.rel y η → g₂.tgt.rel (eY y) η) ∧
      (∀ w : g₁.W, eY (g₁.op w) = g₂.op (eW w)) := by
  have hdata : g₁.stage.includeData.1 = g₂.stage.includeData.1 :=
    includeData_eq_of_stage_eq hpath hmap
  let ms : FloerSourceModel g₂.stage.includeData.1 g₁.W := hdata ▸ g₁.src
  let mt : FloerTargetModel g₂.stage.includeData.1 g₁.Y := hdata ▸ g₁.tgt
  have hmod : IsFloerLinearizationOn ms mt g₁.op :=
    isFloerLinearizationOn_cast hdata g₁.models
  obtain ⟨eW, eY, heW, heY, hcomm⟩ :=
    FloerDerivative.comparison g₂.stage.includeData.1 g₁.W g₁.Y g₂.W g₂.Y
      ms mt g₂.src g₂.tgt g₁.op g₂.op hmod g₂.models
  refine ⟨eW, eY, ?_, ?_, hcomm⟩
  · intro w ξ hξ
    exact heW w ξ ((src_rel_cast hdata HEq.rfl).mpr hξ)
  · intro y η hη
    exact heY y η ((tgt_rel_cast hdata HEq.rfl).mpr hη)

private theorem continuous_floerPoint_local (u : FloerCylinderMap T p r) :
    Continuous (floerPoint u) := by
  unfold floerPoint
  exact u.u.continuous.comp
    ((QuotientAddGroup.continuous_mk.comp (continuous_apply 0)).prod_mk (continuous_apply 1))

private theorem floerFibreContinuous_const_refl (u : FloerCylinderMap T p r) :
    FloerFibreContinuous (fun _ => u) (fun _ _ => ContinuousLinearEquiv.refl ℝ T.E) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  intro x₁ x₂
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint u z.2 ∈ (extChartAt T.I x₁).source ∧
      floerPoint u z.2 ∈ (extChartAt T.I x₂).source}
  let f : T.E → T.E := extChartAt T.I x₂ ∘ (extChartAt T.I x₁).symm
  let U : Set T.E :=
    (extChartAt T.I x₁).target ∩ (extChartAt T.I x₁).symm ⁻¹' (extChartAt T.I x₂).source
  have hU_open : IsOpen U :=
    (contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₁).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target x₁) (isOpen_extChartAt_source x₂)
  have hf_smooth : ContDiffOn ℝ ∞ f U := by
    have hm₁ : ContMDiffOn 𝓘(ℝ, T.E) T.I ∞ (extChartAt T.I x₁).symm U :=
      (contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₁).mono Set.inter_subset_left
    have hm₂ : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₂) (extChartAt T.I x₂).source := by
      rw [extChartAt_source T.I x₂]
      exact contMDiffOn_extChartAt (n := (⊤ : ℕ∞))
    have hcomp : ContMDiffOn 𝓘(ℝ, T.E) 𝓘(ℝ, T.E) ∞ f U :=
      hm₂.comp hm₁ Set.inter_subset_right
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) U :=
    hf_smooth.continuousOn_fderiv_of_isOpen hU_open (by simp)
  let g : unitInterval × PlaneCoord → T.E := fun z => extChartAt T.I x₁ (floerPoint u z.2)
  have hg_cont : ContinuousOn g S := by
    have hpt : Continuous (fun z : unitInterval × PlaneCoord => floerPoint u z.2) :=
      (continuous_floerPoint_local u).comp continuous_snd
    exact (continuousOn_extChartAt x₁).comp hpt.continuousOn (fun _ hz => hz.1)
  have hg_maps : MapsTo g S U := by
    intro z hz
    refine ⟨(extChartAt T.I x₁).map_source hz.1, ?_⟩
    change (extChartAt T.I x₁).symm (extChartAt T.I x₁ (floerPoint u z.2)) ∈
      (extChartAt T.I x₂).source
    rw [(extChartAt T.I x₁).left_inv hz.1]
    exact hz.2
  have hcomp_cont : ContinuousOn (fun z => fderiv ℝ f (g z)) S :=
    hfderiv_cont.comp hg_cont hg_maps
  refine hcomp_cont.congr ?_
  intro z hz
  have ha₁ : floerPoint u z.2 ∈ (extChartAt T.I x₁).source := hz.1
  have ha₂ : floerPoint u z.2 ∈ (extChartAt T.I x₂).source := hz.2
  have hmemT : extChartAt T.I x₁ (floerPoint u z.2) ∈ (extChartAt T.I x₁).target :=
    (extChartAt T.I x₁).map_source ha₁
  have h1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₂) (floerPoint u z.2) := by
    refine mdifferentiableAt_extChartAt ?_
    rwa [← extChartAt_source T.I x₂]
  have h2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₁).symm
      (extChartAt T.I x₁ (floerPoint u z.2)) :=
    ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₁).mdifferentiableOn
      (WithTop.coe_le_coe.mpr le_top) _ hmemT).mdifferentiableAt
      ((isOpen_extChartAt_target x₁).mem_nhds hmemT)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, T.E)) (I' := T.I) (I'' := 𝓘(ℝ, T.E))
    (extChartAt T.I x₁ (floerPoint u z.2))
    (by rwa [(extChartAt T.I x₁).left_inv ha₁]) h2
  rw [(extChartAt T.I x₁).left_inv ha₁] at hcomp
  unfold floerFibreCoord
  dsimp only [f, g]
  change (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₂) (floerPoint u z.2)).comp
      ((ContinuousLinearMap.id ℝ T.E).comp
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₁).symm (extChartAt T.I x₁ (floerPoint u z.2)))) =
    fderiv ℝ (extChartAt T.I x₂ ∘ (extChartAt T.I x₁).symm)
      (extChartAt T.I x₁ (floerPoint u z.2))
  rw [ContinuousLinearMap.id_comp, ← hcomp, mfderiv_eq_fderiv]

private def constStageTransport
    (g₁ g₂ : FloerModelledDatum T p r k δ)
    (hpath : g₁.stage.path = g₂.stage.path) (hmap : g₁.stage.map = g₂.stage.map)
    (eW : g₁.W ≃L[ℝ] g₂.W) (eY : g₁.Y ≃L[ℝ] g₂.Y)
    (heW : ∀ (w : g₁.W) (ξ : PlaneCoord → T.E), g₁.src.rel w ξ → g₂.src.rel (eW w) ξ)
    (heY : ∀ (y : g₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      g₁.tgt.rel y η → g₂.tgt.rel (eY y) η)
    (hcomm : ∀ w : g₁.W, eY (g₁.op w) = g₂.op (eW w)) :
    FloerTransport g₁ g₂ :=
  let c₁ : Conjugation g₁.op eW eY := conjOfEquiv g₁.op eW eY g₁.fredholm
  let c₂ : Conjugation g₂.op (ContinuousLinearEquiv.refl ℝ g₂.W)
      (ContinuousLinearEquiv.refl ℝ g₂.Y) :=
    conjOfEquiv g₂.op (ContinuousLinearEquiv.refl ℝ g₂.W)
      (ContinuousLinearEquiv.refl ℝ g₂.Y) g₂.fredholm
  let h0 : (⟨g₂.op, g₂.fredholm⟩ : Locus g₂.W g₂.Y) =
      ⟨conjugated g₁.op eW eY, c₁.fredholm⟩ := by
    apply Subtype.ext
    ext w
    change g₂.op w = eY (g₁.op (eW.symm w))
    rw [hcomm, eW.apply_symm_apply]
  let h1 : (⟨g₂.op, g₂.fredholm⟩ : Locus g₂.W g₂.Y) =
      ⟨conjugated g₂.op (ContinuousLinearEquiv.refl ℝ g₂.W)
        (ContinuousLinearEquiv.refl ℝ g₂.Y), c₂.fredholm⟩ :=
    Subtype.ext rfl
  { W := g₂.W
    Y := g₂.Y
    entry := eW
    exit := eY
    entry' := ContinuousLinearEquiv.refl ℝ g₂.W
    exit' := ContinuousLinearEquiv.refl ℝ g₂.Y
    conj := c₁
    conj' := c₂
    path := (Path.refl ⟨g₂.op, g₂.fredholm⟩).cast h0.symm h1.symm
    geometric := ⟨{
      weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := g₂.R
      stage := fun _ => g₂.stage
      path_zero := hpath.symm
      map_zero := hmap.symm
      path_one := rfl
      map_one := rfl
      minWeight := δ
      minWeight_pos := g₂.stage.small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := @continuous_const unitInterval (FloerPair T p r) _
        (TopologicalSpace.generateFrom _) _
      Ws := fun _ => g₂.W
      Ys := fun _ => g₂.Y
      src := fun _ => g₂.src
      tgt := fun _ => g₂.tgt
      op := fun _ => g₂.op
      models := fun _ => g₂.models
      Φ := fun _ => ContinuousLinearEquiv.refl ℝ g₂.W
      Ψ := fun _ => ContinuousLinearEquiv.refl ℝ g₂.Y
      srcTransport := fun _ _ => ContinuousLinearEquiv.refl ℝ T.E
      tgtTransport := fun _ _ => ContinuousLinearEquiv.refl ℝ T.E
      srcTransport_zero := fun _ => rfl
      tgtTransport_zero := fun _ => rfl
      continuous_srcTransport := floerFibreContinuous_const_refl g₂.stage.map
      continuous_tgtTransport := floerFibreContinuous_const_refl g₂.stage.map
      src_rep := fun _ _ _ h => h
      tgt_rep := fun _ _ _ h => by
        simpa [ContinuousLinearMap.id_comp] using h
      entry_rep := heW
      exit_rep := heY
      entry_rep' := fun _ _ h => h
      exit_rep' := fun _ _ h => h
      path_eq := fun _ => rfl }⟩ }

end StageAndModel

/-! ### 2. Auxiliary inner product, `auxCast` compatibility, and finite-dimensional extension -/

section AuxAndExtension

private def stdAuxInnerProduct (n : ℕ) : AuxInnerProduct n where
  inner :=
    { toFun := fun a =>
        { toFun := fun b => ∑ i : Fin n, a i * b i
          map_add' := fun b₁ b₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r b => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring }
      map_add' := fun a₁ a₂ =>
        LinearMap.ext fun b => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
            Finset.sum_add_distrib]
      map_smul' := fun r a =>
        LinearMap.ext fun b => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring }
  symm := fun a b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => mul_comm (a i) (b i)
  nonneg := fun a => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
  pos := fun a => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro h
      funext i
      have hi : a i * a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (a j)).mp h i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    · intro h
      subst h
      simp

private theorem auxCast_rfl_apply {n : ℕ} (a : Aux n) : auxCast rfl a = a := by
  funext i
  rfl

private theorem auxCast_trans_apply {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (a : Aux n₁) :
    auxCast h₂ (auxCast h₁ a) = auxCast (h₁.trans h₂) a := by
  subst h₁
  subst h₂
  funext i
  rfl

private theorem auxCast_apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n n' : ℕ} (hn : n = n') {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y}
    (hL : HEq L L') (a : Aux n) : L' (auxCast hn a) = L a := by
  subst hn
  cases hL
  rw [auxCast_rfl_apply]

private theorem auxCast_inner_eq
    {n n' : ℕ} (hn : n = n')
    {I₁ : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ} {I₂ : Aux n' →ₗ[ℝ] Aux n' →ₗ[ℝ] ℝ}
    (hI : HEq I₁ I₂) (a b : Aux n) :
    I₂ (auxCast hn a) (auxCast hn b) = I₁ a b := by
  subst hn
  cases hI
  rw [auxCast_rfl_apply, auxCast_rfl_apply]

private theorem auxCast_addCases
    {n₁ n₁' n₂ n₂' : ℕ} (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    (e₁ : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he₁ : ∀ a₁ a₂ i, e₁.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (e₂ : (Aux n₁' × Aux n₂') ≃ₗ[ℝ] Aux (n₁' + n₂'))
    (he₂ : ∀ a₁ a₂ i, e₂.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    auxCast (congrArg₂ (· + ·) hn₁ hn₂) (e₁ (a₁, a₂)) =
      e₂ (auxCast hn₁ a₁, auxCast hn₂ a₂) := by
  subst hn₁
  subst hn₂
  rw [auxCast_rfl_apply, auxCast_rfl_apply, auxCast_rfl_apply]
  funext i
  exact (he₁ a₁ a₂ i).trans (he₂ a₁ a₂ i).symm

/-- Promote any linear map `Aux n →ₗ[ℝ] Y` into a continuous linear map via the coordinate
projections on `Fin n → ℝ`, avoiding slow `T2Space (Aux n)` typeclass search. -/
private noncomputable def auxToCLM {n : ℕ} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Aux n →ₗ[ℝ] Y) : Aux n →L[ℝ] Y :=
  ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
    (f (fun j => if j = i then 1 else 0))

private theorem auxToCLM_apply {n : ℕ} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Aux n →ₗ[ℝ] Y) (a : Aux n) : auxToCLM f a = f a := by
  unfold auxToCLM
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  have hsum : (∑ i : Fin n, a i • (fun j : Fin n => if j = i then (1 : ℝ) else 0)) = a := by
    funext j
    simp [Finset.sum_apply]
  calc
    ∑ i : Fin n, a i • f (fun j => if j = i then 1 else 0)
        = f (∑ i : Fin n, a i • (fun j : Fin n => if j = i then (1 : ℝ) else 0)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ =>
              (map_smul f (a i) (fun j => if j = i then (1 : ℝ) else 0)).symm
    _ = f a := by rw [hsum]

/-- Extend any linear map defined on a finite-dimensional submodule `K ⊆ E` into a normed space
`F` to a continuous linear map `E →L[ℝ] F` via Hahn–Banach on a finite basis of `K`. -/
private theorem exists_continuousLinearMap_extension_of_finiteDimensional
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Submodule ℝ E) [FiniteDimensional ℝ K] (f : K →ₗ[ℝ] F) :
    ∃ G : E →L[ℝ] F, ∀ z : K, G z.1 = f z := by
  haveI : Module.Free ℝ K := Module.Free.of_divisionRing ℝ K
  have hT2E : T2Space E := by
    constructor
    intro x y hxy
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hpos), Metric.mem_ball_self (half_pos hpos),
      Metric.ball_disjoint_ball (by linarith)⟩
  haveI : T2Space K := by
    constructor
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := hT2E.t2 hne
    exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
      hU.preimage continuous_subtype_val, hV.preimage continuous_subtype_val,
      hxU, hyV, hdisj.preimage Subtype.val⟩
  let b : Basis (Fin (Module.finrank ℝ K)) ℝ K := Module.finBasis ℝ K
  have hex : ∀ i : Fin (Module.finrank ℝ K),
      ∃ φ : E →L[ℝ] ℝ, ∀ z : K, φ z.1 = b.repr z i := by
    intro i
    let c : K →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
    obtain ⟨φ, hφ, _⟩ := exists_extension_norm_eq K c
    exact ⟨φ, fun z => by simpa [c] using hφ z⟩
  choose φ hφ using hex
  refine ⟨∑ i : Fin (Module.finrank ℝ K), (φ i).smulRight (f (b i)), fun z => ?_⟩
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  calc
    ∑ i : Fin (Module.finrank ℝ K), φ i z.1 • f (b i)
        = ∑ i : Fin (Module.finrank ℝ K), (b.repr z i) • f (b i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [hφ i z]
    _ = f (∑ i : Fin (Module.finrank ℝ K), (b.repr z i) • b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => (map_smul f (b.repr z i) (b i)).symm
    _ = f z := by rw [b.sum_repr z]

end AuxAndExtension

/-! ### 3. Conjugation of stabilizations, pregluing, `L²` inner product, and `κ` -/

section GluingConjugation

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private def pushCompactStabilization
    {m m' : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m)
    (eW : m.W ≃L[ℝ] m'.W) (eY : m.Y ≃L[ℝ] m'.Y)
    (heY : ∀ (y : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      m.tgt.rel y η → m'.tgt.rel (eY y) η)
    (hcomm : ∀ w : m.W, eY (m.op w) = m'.op (eW w)) :
    FloerCompactStabilization m' where
  n := C.n
  L := eY.toLinearEquiv.toLinearMap.comp C.L
  surj := fun y' => by
    obtain ⟨⟨a, w⟩, h⟩ := C.surj (eY.symm y')
    refine ⟨(a, eW w), ?_⟩
    change eY (C.L a) + m'.op (eW w) = y'
    rw [← hcomm w, ← map_add]
    have h' : C.L a + m.op w = eY.symm y' := h
    rw [h', eY.apply_symm_apply]
  away := fun a => by
    obtain ⟨η, hη, R, hR⟩ := C.away a
    exact ⟨η, heY (C.L a) η hη, R, hR⟩

private def stabKernelEquiv
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    (eW : W₁ ≃L[ℝ] W₂) (eY : Y₁ ≃L[ℝ] Y₂)
    (hcomm : ∀ w : W₁, eY (D₁ w) = D₂ (eW w))
    {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (L₂ : Aux n₂ →ₗ[ℝ] Y₂)
    (hL : ∀ a : Aux n₁, eY (L₁ a) = L₂ (auxCast hn a)) :
    stabilizedKernel D₁ L₁ ≃ₗ[ℝ] stabilizedKernel D₂ L₂ where
  toFun z := ⟨(auxCast hn z.1.1, eW z.1.2), by
    change L₂ (auxCast hn z.1.1) + D₂ (eW z.1.2) = 0
    rw [← hL z.1.1, ← hcomm z.1.2, ← map_add]
    have hz : L₁ z.1.1 + D₁ z.1.2 = 0 := z.2
    rw [hz, map_zero]⟩
  invFun z := ⟨((auxCast hn).symm z.1.1, eW.symm z.1.2), by
    change L₁ ((auxCast hn).symm z.1.1) + D₁ (eW.symm z.1.2) = 0
    apply eY.injective
    rw [map_add, map_zero, hL, (auxCast hn).apply_symm_apply, hcomm, eW.apply_symm_apply]
    exact z.2⟩
  left_inv z := Subtype.ext (Prod.ext ((auxCast hn).symm_apply_apply z.1.1) (eW.symm_apply_apply z.1.2))
  right_inv z := Subtype.ext (Prod.ext ((auxCast hn).apply_symm_apply z.1.1) (eW.apply_symm_apply z.1.2))
  map_add' z w := Subtype.ext (Prod.ext (map_add (auxCast hn) z.1.1 w.1.1) (map_add eW z.1.2 w.1.2))
  map_smul' c z := Subtype.ext (Prod.ext (map_smul (auxCast hn) c z.1.1) (map_smul eW c z.1.2))

private theorem eW_preglue_eq
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hshift : d₀.shift = d₁.shift)
    (eW₁ : m₁.W ≃L[ℝ] m₁'.W)
    (heW₁ : ∀ (w : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel w ξ → m₁'.src.rel (eW₁ w) ξ)
    (eW₂ : m₂.W ≃L[ℝ] m₂'.W)
    (heW₂ : ∀ (w : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel w ξ → m₂'.src.rel (eW₂ w) ξ)
    (eW₃ : d₀.glued.W ≃L[ℝ] d₁.glued.W)
    (heW₃ : ∀ (w : d₀.glued.W) (ξ : PlaneCoord → T.E),
      d₀.glued.src.rel w ξ → d₁.glued.src.rel (eW₃ w) ξ)
    (w₁ : m₁.W) (w₂ : m₂.W) :
    eW₃ (d₀.preglue (w₁, w₂)) = d₁.preglue (eW₁ w₁, eW₂ w₂) := by
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  obtain ⟨ξ₃, hξ₃, hae₀⟩ := d₀.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  obtain ⟨ξ₃', hξ₃', hae₁⟩ :=
    d₁.preglue_rep (eW₁ w₁) (eW₂ w₂) ξ₁ ξ₂ (heW₁ w₁ ξ₁ hξ₁) (heW₂ w₂ ξ₂ hξ₂)
  have hae : AEEqOnPlane ξ₃ ξ₃' := by
    rw [hshift] at hae₀
    filter_upwards [hae₀, hae₁] with y hy₀ hy₁
    exact hy₀.trans hy₁.symm
  have hrel : d₁.glued.src.rel (eW₃ (d₀.preglue (w₁, w₂))) ξ₃' :=
    sourceModel_rel_of_ae d₁.glued.src (heW₃ _ _ hξ₃) hae
  exact d₁.glued.src.rel_injective hrel hξ₃'

private theorem eY_L3_eq
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hshift : d₀.shift = d₁.shift)
    (S₀ : FloerStabilization d₀) (S₁ : FloerStabilization d₁)
    (hn₁ : S₀.n₁ = S₁.n₁) (hn₂ : S₀.n₂ = S₁.n₂)
    (eY₁ : m₁.Y ≃L[ℝ] m₁'.Y)
    (heY₁ : ∀ (y : m₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      m₁.tgt.rel y η → m₁'.tgt.rel (eY₁ y) η)
    (hL₁ : ∀ a : Aux S₀.n₁, eY₁ (S₀.L₁ a) = S₁.L₁ (auxCast hn₁ a))
    (eY₂ : m₂.Y ≃L[ℝ] m₂'.Y)
    (heY₂ : ∀ (y : m₂.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      m₂.tgt.rel y η → m₂'.tgt.rel (eY₂ y) η)
    (hL₂ : ∀ a : Aux S₀.n₂, eY₂ (S₀.L₂ a) = S₁.L₂ (auxCast hn₂ a))
    (eY₃ : d₀.glued.Y ≃L[ℝ] d₁.glued.Y)
    (heY₃ : ∀ (y : d₀.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      d₀.glued.tgt.rel y η → d₁.glued.tgt.rel (eY₃ y) η)
    (a : Aux (S₀.n₁ + S₀.n₂)) :
    eY₃ (S₀.L₃ a) = S₁.L₃ (auxCast (congrArg₂ (· + ·) hn₁ hn₂) a) := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := S₀.e.surjective a
  obtain ⟨η₁, hη₁, _⟩ := S₀.away₁ a₁
  obtain ⟨η₂, hη₂, _⟩ := S₀.away₂ a₂
  obtain ⟨η₃, hη₃, hae₀⟩ := S₀.Λ_glued a₁ a₂ η₁ η₂ hη₁ hη₂
  have hη₁' : m₁'.tgt.rel (S₁.L₁ (auxCast hn₁ a₁)) η₁ := by
    rw [← hL₁ a₁]
    exact heY₁ (S₀.L₁ a₁) η₁ hη₁
  have hη₂' : m₂'.tgt.rel (S₁.L₂ (auxCast hn₂ a₂)) η₂ := by
    rw [← hL₂ a₂]
    exact heY₂ (S₀.L₂ a₂) η₂ hη₂
  obtain ⟨η₃', hη₃', hae₁⟩ :=
    S₁.Λ_glued (auxCast hn₁ a₁) (auxCast hn₂ a₂) η₁ η₂ hη₁' hη₂'
  have hae : AEEqOnPlane η₃ η₃' := by
    rw [hshift] at hae₀
    filter_upwards [hae₀, hae₁] with y hy₀ hy₁
    exact hy₀.trans hy₁.symm
  have hrel : d₁.glued.tgt.rel (eY₃ (S₀.L₃ (S₀.e (a₁, a₂)))) η₃' :=
    targetModel_rel_of_ae d₁.glued.tgt (heY₃ _ _ hη₃) hae
  have heq_e := auxCast_addCases hn₁ hn₂ S₀.e S₀.e_apply S₁.e S₁.e_apply a₁ a₂
  rw [heq_e]
  exact d₁.glued.tgt.rel_injective hrel hη₃'

private theorem inner_eq_of_modelComparison
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hpath : d₀.glued.stage.path = d₁.glued.stage.path)
    (hmap : d₀.glued.stage.map = d₁.glued.stage.map)
    (eW₃ : d₀.glued.W ≃L[ℝ] d₁.glued.W)
    (heW₃ : ∀ (w : d₀.glued.W) (ξ : PlaneCoord → T.E),
      d₀.glued.src.rel w ξ → d₁.glued.src.rel (eW₃ w) ξ)
    {w z : d₀.glued.W} (hw₀ : w ∈ d₀.L2Sub) (hz₀ : z ∈ d₀.L2Sub)
    (hw₁ : eW₃ w ∈ d₁.L2Sub) (hz₁ : eW₃ z ∈ d₁.L2Sub) :
    d₀.inner ⟨w, hw₀⟩ ⟨z, hz₀⟩ = d₁.inner ⟨eW₃ w, hw₁⟩ ⟨eW₃ z, hz₁⟩ := by
  obtain ⟨ξ, hξ⟩ := d₀.glued.src.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := d₀.glued.src.isRealization.exists_rep z
  have h0 := (d₀.inner_l2 w z ξ ζ hw₀ hz₀ hξ hζ).2
  have h1 := (d₁.inner_l2 (eW₃ w) (eW₃ z) ξ ζ hw₁ hz₁ (heW₃ w ξ hξ) (heW₃ z ζ hζ)).2
  rw [h0, h1]
  congr 1
  funext y
  rw [hmap]
  exact floerMetric_eq_of_stage_eq hpath hmap (y 1) (floerPoint d₁.glued.stage.map y) (ξ y) (ζ y)

private theorem kappa_intertwine
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hpath : d₀.glued.stage.path = d₁.glued.stage.path)
    (hmap : d₀.glued.stage.map = d₁.glued.stage.map)
    (S₀ : FloerStabilization d₀) (S₁ : FloerStabilization d₁)
    (hn₁ : S₀.n₁ = S₁.n₁) (hn₂ : S₀.n₂ = S₁.n₂)
    (hI : HEq S₀.innerF S₁.innerF)
    (eW₁ : m₁.W ≃L[ℝ] m₁'.W) (eW₂ : m₂.W ≃L[ℝ] m₂'.W) (eW₃ : d₀.glued.W ≃L[ℝ] d₁.glued.W)
    (heW₃ : ∀ (w : d₀.glued.W) (ξ : PlaneCoord → T.E),
      d₀.glued.src.rel w ξ → d₁.glued.src.rel (eW₃ w) ξ)
    (hpreglue : ∀ w₁ w₂, eW₃ (d₀.preglue (w₁, w₂)) = d₁.preglue (eW₁ w₁, eW₂ w₂))
    (v₁ : stabilizedKernel m₁.op S₀.L₁ ≃ₗ[ℝ] stabilizedKernel m₁'.op S₁.L₁)
    (hv₁_fst : ∀ x, (v₁ x).1.1 = auxCast hn₁ x.1.1)
    (hv₁_snd : ∀ x, (v₁ x).1.2 = eW₁ x.1.2)
    (v₂ : stabilizedKernel m₂.op S₀.L₂ ≃ₗ[ℝ] stabilizedKernel m₂'.op S₁.L₂)
    (hv₂_fst : ∀ x, (v₂ x).1.1 = auxCast hn₂ x.1.1)
    (hv₂_snd : ∀ x, (v₂ x).1.2 = eW₂ x.1.2)
    (v₃ : stabilizedKernel d₀.glued.op S₀.L₃ ≃ₗ[ℝ] stabilizedKernel d₁.glued.op S₁.L₃)
    (hv₃_fst : ∀ x, (v₃ x).1.1 = auxCast (congrArg₂ (· + ·) hn₁ hn₂) x.1.1)
    (hv₃_snd : ∀ x, (v₃ x).1.2 = eW₃ x.1.2)
    (κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃)
    (κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (hG₀ : S₀.Glued κ₀) (hG₁ : S₁.Glued κ₁)
    (x₁ : stabilizedKernel m₁.op S₀.L₁) (x₂ : stabilizedKernel m₂.op S₀.L₂) :
    v₃ (κ₀ (x₁, x₂)) = κ₁ (v₁ x₁, v₂ x₂) := by
  let hn₁₂ : S₀.n₁ + S₀.n₂ = S₁.n₁ + S₁.n₂ := congrArg₂ (· + ·) hn₁ hn₂
  let wAux : Aux (S₀.n₁ + S₀.n₂) ≃ₗ[ℝ] Aux (S₁.n₁ + S₁.n₂) := auxCast hn₁₂
  let x : stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂ := (x₁, x₂)
  let x' : stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂ := (v₁ x₁, v₂ x₂)
  let p₀ := d₀.preglueKernel S₀.e S₀.L₁ S₀.L₂ x
  let p₁ := d₁.preglueKernel S₁.e S₁.L₁ S₁.L₂ x'
  have hp_fst : wAux p₀.1 = p₁.1 := by
    change auxCast hn₁₂ (S₀.e (x₁.1.1, x₂.1.1)) = S₁.e ((v₁ x₁).1.1, (v₂ x₂).1.1)
    rw [hv₁_fst, hv₂_fst]
    exact auxCast_addCases hn₁ hn₂ S₀.e S₀.e_apply S₁.e S₁.e_apply x₁.1.1 x₂.1.1
  have hp_snd : eW₃ p₀.2 = p₁.2 := by
    change eW₃ (d₀.preglue (x₁.1.2, x₂.1.2)) = d₁.preglue ((v₁ x₁).1.2, (v₂ x₂).1.2)
    rw [hv₁_snd, hv₂_snd]
    exact hpreglue x₁.1.2 x₂.1.2
  let u₀ : stabilizedKernel d₁.glued.op S₁.L₃ := v₃ (κ₀ x)
  let u₁ : stabilizedKernel d₁.glued.op S₁.L₃ := κ₁ x'
  have hortho : ∀ k₁ : stabilizedKernel d₁.glued.op S₁.L₃,
      S₁.innerF (u₁.1.1 - u₀.1.1) k₁.1.1 +
        d₁.inner ⟨u₁.1.2 - u₀.1.2,
          d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩
          ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ = 0 := by
    intro k₁
    have h1 : S₁.innerF (p₁.1 - u₁.1.1) k₁.1.1 +
        d₁.inner
          ⟨p₁.2 - u₁.1.2,
            d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₁.kernel_le _ u₁.2)⟩
          ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ = 0 := by
      have hu1 : (u₁ : Aux (S₁.n₁ + S₁.n₂) × d₁.glued.W) = S₁.proj p₁ := hG₁ x'
      have harg1 : p₁.1 - u₁.1.1 = p₁.1 - (S₁.proj p₁).1 := congrArg (fun q => p₁.1 - q.1) hu1
      have harg2 : (⟨p₁.2 - u₁.1.2,
          d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₁.kernel_le _ u₁.2)⟩ : d₁.L2Sub) =
        ⟨p₁.2 - (S₁.proj p₁).2,
          d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₁.kernel_le _ (S₁.proj_mem x'))⟩ :=
        Subtype.ext (congrArg (fun q => p₁.2 - q.2) hu1)
      rw [harg1, harg2]
      exact S₁.proj_ortho x' k₁
    have h0_raw : S₀.innerF (p₀.1 - (κ₀ x).1.1) (v₃.symm k₁).1.1 +
        d₀.inner
          ⟨p₀.2 - (κ₀ x).1.2,
            d₀.L2Sub.sub_mem (d₀.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₀.kernel_le _ (κ₀ x).2)⟩
          ⟨(v₃.symm k₁).1.2, S₀.kernel_le _ (v₃.symm k₁).2⟩ = 0 := by
      have hu0 : ((κ₀ x) : Aux (S₀.n₁ + S₀.n₂) × d₀.glued.W) = S₀.proj p₀ := hG₀ x
      have harg1 : p₀.1 - (κ₀ x).1.1 = p₀.1 - (S₀.proj p₀).1 := congrArg (fun q => p₀.1 - q.1) hu0
      have harg2 : (⟨p₀.2 - (κ₀ x).1.2,
          d₀.L2Sub.sub_mem (d₀.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₀.kernel_le _ (κ₀ x).2)⟩ : d₀.L2Sub) =
        ⟨p₀.2 - (S₀.proj p₀).2,
          d₀.L2Sub.sub_mem (d₀.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₀.kernel_le _ (S₀.proj_mem x))⟩ :=
        Subtype.ext (congrArg (fun q => p₀.2 - q.2) hu0)
      rw [harg1, harg2]
      exact S₀.proj_ortho x (v₃.symm k₁)
    have hv_symm_fst : wAux (v₃.symm k₁).1.1 = k₁.1.1 := by
      have h := hv₃_fst (v₃.symm k₁)
      rw [v₃.apply_symm_apply] at h
      exact h.symm
    have hv_symm_snd : eW₃ (v₃.symm k₁).1.2 = k₁.1.2 := by
      have h := hv₃_snd (v₃.symm k₁)
      rw [v₃.apply_symm_apply] at h
      exact h.symm
    have h0_aux : S₀.innerF (p₀.1 - (κ₀ x).1.1) (v₃.symm k₁).1.1 =
        S₁.innerF (p₁.1 - u₀.1.1) k₁.1.1 := by
      rw [← auxCast_inner_eq hn₁₂ hI (p₀.1 - (κ₀ x).1.1) (v₃.symm k₁).1.1]
      have ha : wAux (p₀.1 - (κ₀ x).1.1) = p₁.1 - u₀.1.1 := by
        rw [map_sub, hp_fst, ← hv₃_fst (κ₀ x)]
      change S₁.innerF (wAux (p₀.1 - (κ₀ x).1.1)) (wAux (v₃.symm k₁).1.1) = _
      rw [ha, hv_symm_fst]
    have h0_w :
        d₀.inner
            ⟨p₀.2 - (κ₀ x).1.2,
              d₀.L2Sub.sub_mem (d₀.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
                (S₀.kernel_le _ (κ₀ x).2)⟩
            ⟨(v₃.symm k₁).1.2, S₀.kernel_le _ (v₃.symm k₁).2⟩ =
        d₁.inner
            ⟨p₁.2 - u₀.1.2,
              d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
                (S₁.kernel_le _ u₀.2)⟩
            ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ := by
      have hsub_eq : eW₃ (p₀.2 - (κ₀ x).1.2) = p₁.2 - u₀.1.2 := by
        rw [map_sub, hp_snd, ← hv₃_snd (κ₀ x)]
      have hw₁ : eW₃ (p₀.2 - (κ₀ x).1.2) ∈ d₁.L2Sub := by
        rw [hsub_eq]
        exact d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
          (S₁.kernel_le _ u₀.2)
      have hz₁ : eW₃ (v₃.symm k₁).1.2 ∈ d₁.L2Sub := by
        rw [hv_symm_snd]
        exact S₁.kernel_le _ k₁.2
      rw [inner_eq_of_modelComparison hpath hmap eW₃ heW₃ _ _ hw₁ hz₁]
      exact congrArg₂ (fun a b => d₁.inner a b) (Subtype.ext hsub_eq) (Subtype.ext hv_symm_snd)
    have h0 : S₁.innerF (p₁.1 - u₀.1.1) k₁.1.1 +
        d₁.inner
          ⟨p₁.2 - u₀.1.2,
            d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₁.kernel_le _ u₀.2)⟩
          ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ = 0 := by
      rw [← h0_aux, ← h0_w]
      exact h0_raw
    have hdiff_aux :
        S₁.innerF (u₁.1.1 - u₀.1.1) k₁.1.1 =
          S₁.innerF (p₁.1 - u₀.1.1) k₁.1.1 - S₁.innerF (p₁.1 - u₁.1.1) k₁.1.1 := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 2
      abel
    have hdiff_w :
        d₁.inner ⟨u₁.1.2 - u₀.1.2,
            d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩
            ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ =
          d₁.inner
              ⟨p₁.2 - u₀.1.2,
                d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
                  (S₁.kernel_le _ u₀.2)⟩
              ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ -
            d₁.inner
              ⟨p₁.2 - u₁.1.2,
                d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
                  (S₁.kernel_le _ u₁.2)⟩
              ⟨k₁.1.2, S₁.kernel_le _ k₁.2⟩ := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 2
      apply Subtype.ext
      change u₁.1.2 - u₀.1.2 = (p₁.2 - u₀.1.2) - (p₁.2 - u₁.1.2)
      abel
    rw [hdiff_aux, hdiff_w]
    linarith
  have hself : S₁.innerF (u₁.1.1 - u₀.1.1) (u₁.1.1 - u₀.1.1) +
      d₁.inner ⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩
        ⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩ = 0 :=
    hortho (u₁ - u₀)
  have hnonneg₁ : 0 ≤ S₁.innerF (u₁.1.1 - u₀.1.1) (u₁.1.1 - u₀.1.1) :=
    S₁.innerF_nonneg (u₁.1.1 - u₀.1.1)
  have hnonneg₂ : 0 ≤ d₁.inner
      ⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩
      ⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩ :=
    d₁.inner_nonneg _
  have hzero₁ : S₁.innerF (u₁.1.1 - u₀.1.1) (u₁.1.1 - u₀.1.1) = 0 := by linarith
  have hzero₂ : d₁.inner
      ⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩
      ⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩ = 0 := by
    linarith
  have heq₁ : u₁.1.1 - u₀.1.1 = 0 := (S₁.innerF_pos _).mp hzero₁
  have heq₂_sub :
      (⟨u₁.1.2 - u₀.1.2, d₁.L2Sub.sub_mem (S₁.kernel_le _ u₁.2) (S₁.kernel_le _ u₀.2)⟩ :
        d₁.L2Sub) = 0 :=
    (d₁.inner_pos _).mp hzero₂
  have heq₂ : u₁.1.2 - u₀.1.2 = 0 := congrArg Subtype.val heq₂_sub
  apply Subtype.ext
  exact Prod.ext (sub_eq_zero.mp heq₁).symm (sub_eq_zero.mp heq₂).symm

end GluingConjugation

/-! ### 4. Main theorem: `FloerGluingModelChangeConnected` -/

theorem proved : FloerGluingModelChangeConnected := by
  intro hPreglue hLinear T p q r k δ m₁ m₁' m₂ m₂' hmatch hp₁ hm₁ hp₂ hm₂
  -- 1. Obtain Banach-model comparison isomorphisms for `(m₁, m₁')` and `(m₂, m₂')`.
  obtain ⟨eW₁, eY₁, heW₁, heY₁, hcomm₁⟩ := modelComparison_of_stage_eq m₁ m₁' hp₁ hm₁
  obtain ⟨eW₂, eY₂, heW₂, heY₂, hcomm₂⟩ := modelComparison_of_stage_eq m₂ m₂' hp₂ hm₂
  have hmatch' : m₁'.stage.path.matches m₂'.stage.path := by
    rwa [← hp₁, ← hp₂]
  -- 2. Pick an intermediate tube `A`, compactly supported stabilizations, and a shared inner product.
  obtain ⟨A⟩ := FloerEndMap.floerTubeAnalysis.1 T q
  obtain ⟨C₁₀⟩ := hPreglue.2 m₁
  obtain ⟨C₂₀⟩ := hPreglue.2 m₂
  let C₁₁ : FloerCompactStabilization m₁' := pushCompactStabilization C₁₀ eW₁ eY₁ heY₁ hcomm₁
  let C₂₁ : FloerCompactStabilization m₂' := pushCompactStabilization C₂₀ eW₂ eY₂ heY₂ hcomm₂
  let I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n) := stdAuxInnerProduct (C₁₀.n + C₂₀.n)
  let I₁ : AuxInnerProduct (C₁₁.n + C₂₁.n) := I₀
  -- 3. Combine the pregluing and linear-gluing neck-length thresholds.
  obtain ⟨L_pre0, hL_pre0⟩ := hPreglue.1 m₁ m₂ hmatch A
  obtain ⟨L_pre1, hL_pre1⟩ := hPreglue.1 m₁' m₂' hmatch' A
  obtain ⟨L_lin0, hL_lin0⟩ := hLinear m₁ m₂ hmatch A C₁₀ C₂₀ I₀
  obtain ⟨L_lin1, hL_lin1⟩ := hLinear m₁' m₂' hmatch' A C₁₁ C₂₁ I₁
  refine ⟨A, C₁₀, C₂₀, C₁₁, C₂₁, I₀, I₁, max (max L_pre0 L_pre1) (max L_lin0 L_lin1), rfl, rfl, ?_⟩
  intro L hL
  have hL0p : L_pre0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL1p : L_pre1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL0l : L_lin0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL1l : L_lin1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨d₀, hd₀_pre, hd₀_top⟩ := hL_pre0 L hL0p
  obtain ⟨d₁, hd₁_pre, hd₁_top⟩ := hL_pre1 L hL1p
  obtain ⟨S₀, κ₀, hS₀_match, hS₀_glued⟩ := hL_lin0 L d₀ hd₀_pre hd₀_top hL0l
  obtain ⟨S₁, κ₁, hS₁_match, hS₁_glued⟩ := hL_lin1 L d₁ hd₁_pre hd₁_top hL1l
  -- 4. Compare the glued diagrams `d₀.glued` and `d₁.glued` and build constant-stage transports.
  have hp₃ : d₀.glued.stage.path = d₁.glued.stage.path :=
    stage_path_eq_of_isPregluing hp₁ hp₂ hd₀_pre hd₁_pre
  have hm₃ : d₀.glued.stage.map = d₁.glued.stage.map :=
    stage_map_eq_of_isPregluing hm₁ hm₂ hd₀_pre hd₁_pre
  obtain ⟨eW₃, eY₃, heW₃, heY₃, hcomm₃⟩ :=
    modelComparison_of_stage_eq d₀.glued d₁.glued hp₃ hm₃
  let t₁ : FloerTransport m₁ m₁' :=
    constStageTransport m₁ m₁' hp₁ hm₁ eW₁ eY₁ heW₁ heY₁ hcomm₁
  let t₂ : FloerTransport m₂ m₂' :=
    constStageTransport m₂ m₂' hp₂ hm₂ eW₂ eY₂ heW₂ heY₂ hcomm₂
  let t₃ : FloerTransport d₀.glued d₁.glued :=
    constStageTransport d₀.glued d₁.glued hp₃ hm₃ eW₃ eY₃ heW₃ heY₃ hcomm₃
  refine ⟨d₀, S₀, κ₀, d₁, S₁, κ₁, t₁, t₂, t₃,
    hd₀_pre, hS₀_match, hS₀_glued, hd₁_pre, hS₁_match, hS₁_glued, ?_⟩
  -- 5. Unpack dimension and stabilization matching equalities.
  rcases hS₀_match with ⟨hn₁₀, hn₂₀, hL₁₀, hL₂₀, hI₀⟩
  rcases hS₁_match with ⟨hn₁₁, hn₂₁, hL₁₁, hL₂₁, hI₁⟩
  have hn₁ : S₀.n₁ = S₁.n₁ := hn₁₀.trans hn₁₁.symm
  have hn₂ : S₀.n₂ = S₁.n₂ := hn₂₀.trans hn₂₁.symm
  have hshift : d₀.shift = d₁.shift := hd₀_pre.1.trans hd₁_pre.1.symm
  -- Constant stabilized maps `L₁_c`, `L₂_c`, `L₃_c` on `m₁'.Y`, `m₂'.Y`, `d₁.glued.Y`.
  let L₁_lin : Aux C₁₀.n →ₗ[ℝ] m₁'.Y := C₁₁.L
  let L₂_lin : Aux C₂₀.n →ₗ[ℝ] m₂'.Y := C₂₁.L
  let hn₁₂_1 : S₁.n₁ + S₁.n₂ = C₁₀.n + C₂₀.n := congrArg₂ (· + ·) hn₁₁ hn₂₁
  let L₃_lin : Aux (C₁₀.n + C₂₀.n) →ₗ[ℝ] d₁.glued.Y :=
    S₁.L₃.comp (auxCast hn₁₂_1).symm.toLinearMap
  let L₁_c : Aux C₁₀.n →L[ℝ] m₁'.Y := auxToCLM L₁_lin
  let L₂_c : Aux C₂₀.n →L[ℝ] m₂'.Y := auxToCLM L₂_lin
  let L₃_c : Aux (C₁₀.n + C₂₀.n) →L[ℝ] d₁.glued.Y := auxToCLM L₃_lin
  have hL₁_zero : ∀ a : Aux S₀.n₁, L₁_c (auxCast hn₁₀ a) = eY₁ (S₀.L₁ a) := by
    intro a
    rw [auxToCLM_apply]
    change eY₁ (C₁₀.L (auxCast hn₁₀ a)) = eY₁ (S₀.L₁ a)
    rw [auxCast_apply_eq hn₁₀ hL₁₀ a]
  have hL₂_zero : ∀ a : Aux S₀.n₂, L₂_c (auxCast hn₂₀ a) = eY₂ (S₀.L₂ a) := by
    intro a
    rw [auxToCLM_apply]
    change eY₂ (C₂₀.L (auxCast hn₂₀ a)) = eY₂ (S₀.L₂ a)
    rw [auxCast_apply_eq hn₂₀ hL₂₀ a]
  have hL₁_one : ∀ a : Aux S₁.n₁, L₁_c (auxCast hn₁₁ a) = S₁.L₁ a := by
    intro a
    rw [auxToCLM_apply]
    exact auxCast_apply_eq hn₁₁ hL₁₁ a
  have hL₂_one : ∀ a : Aux S₁.n₂, L₂_c (auxCast hn₂₁ a) = S₁.L₂ a := by
    intro a
    rw [auxToCLM_apply]
    exact auxCast_apply_eq hn₂₁ hL₂₁ a
  have hL₃_one : ∀ a : Aux (S₁.n₁ + S₁.n₂),
      L₃_c (auxCast hn₁₂_1 a) = S₁.L₃ a := by
    intro a
    rw [auxToCLM_apply]
    change S₁.L₃ ((auxCast hn₁₂_1).symm (auxCast hn₁₂_1 a)) = S₁.L₃ a
    rw [(auxCast hn₁₂_1).symm_apply_apply]
  have hL₁_cmp : ∀ a : Aux S₀.n₁, eY₁ (S₀.L₁ a) = S₁.L₁ (auxCast hn₁ a) := by
    intro a
    rw [← hL₁_zero a, ← hL₁_one (auxCast hn₁ a), auxCast_trans_apply]
    rfl
  have hL₂_cmp : ∀ a : Aux S₀.n₂, eY₂ (S₀.L₂ a) = S₁.L₂ (auxCast hn₂ a) := by
    intro a
    rw [← hL₂_zero a, ← hL₂_one (auxCast hn₂ a), auxCast_trans_apply]
    rfl
  have hL₃_cmp : ∀ a : Aux (S₀.n₁ + S₀.n₂),
      eY₃ (S₀.L₃ a) = S₁.L₃ (auxCast (congrArg₂ (· + ·) hn₁ hn₂) a) :=
    eY_L3_eq hshift S₀ S₁ hn₁ hn₂ eY₁ heY₁ hL₁_cmp eY₂ heY₂ hL₂_cmp eY₃ heY₃
  have hL₃_zero : ∀ a : Aux (S₀.n₁ + S₀.n₂),
      L₃_c (auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀) a) = eY₃ (S₀.L₃ a) := by
    intro a
    rw [hL₃_cmp a, ← hL₃_one (auxCast (congrArg₂ (· + ·) hn₁ hn₂) a), auxCast_trans_apply]
  -- 6. Intertwine `κ₀` and `κ₁` via `eW₁, eW₂, eW₃`.
  have hpreglue_eq : ∀ w₁ w₂, eW₃ (d₀.preglue (w₁, w₂)) = d₁.preglue (eW₁ w₁, eW₂ w₂) :=
    eW_preglue_eq hshift eW₁ heW₁ eW₂ heW₂ eW₃ heW₃
  let v₁ : stabilizedKernel m₁.op S₀.L₁ ≃ₗ[ℝ] stabilizedKernel m₁'.op S₁.L₁ :=
    stabKernelEquiv m₁.op m₁'.op eW₁ eY₁ hcomm₁ hn₁ S₀.L₁ S₁.L₁ hL₁_cmp
  let v₂ : stabilizedKernel m₂.op S₀.L₂ ≃ₗ[ℝ] stabilizedKernel m₂'.op S₁.L₂ :=
    stabKernelEquiv m₂.op m₂'.op eW₂ eY₂ hcomm₂ hn₂ S₀.L₂ S₁.L₂ hL₂_cmp
  let v₃ : stabilizedKernel d₀.glued.op S₀.L₃ ≃ₗ[ℝ] stabilizedKernel d₁.glued.op S₁.L₃ :=
    stabKernelEquiv d₀.glued.op d₁.glued.op eW₃ eY₃ hcomm₃ (congrArg₂ (· + ·) hn₁ hn₂)
      S₀.L₃ S₁.L₃ hL₃_cmp
  have hI_cmp : HEq S₀.innerF S₁.innerF := hI₀.trans hI₁.symm
  have hκ_cmp : ∀ (z₁ : stabilizedKernel m₁.op S₀.L₁) (z₂ : stabilizedKernel m₂.op S₀.L₂),
      v₃ (κ₀ (z₁, z₂)) = κ₁ (v₁ z₁, v₂ z₂) :=
    kappa_intertwine hp₃ hm₃ S₀ S₁ hn₁ hn₂ hI_cmp eW₁ eW₂ eW₃ heW₃ hpreglue_eq
      v₁ (fun _ => rfl) (fun _ => rfl)
      v₂ (fun _ => rfl) (fun _ => rfl)
      v₃ (fun _ => rfl) (fun _ => rfl)
      κ₀ κ₁ hS₀_glued hS₁_glued
  -- 7. Build the constant-in-`t` continuous linear map `G₀` extending the casted `κ₁`.
  let K₁ : Submodule ℝ (Aux C₁₀.n × m₁'.W) :=
    LinearMap.ker (stabilizedValue m₁'.op L₁_c.toLinearMap)
  let K₂ : Submodule ℝ (Aux C₂₀.n × m₂'.W) :=
    LinearMap.ker (stabilizedValue m₂'.op L₂_c.toLinearMap)
  let K₃ : Submodule ℝ (Aux (C₁₀.n + C₂₀.n) × d₁.glued.W) :=
    LinearMap.ker (stabilizedValue d₁.glued.op L₃_c.toLinearMap)
  let u₁ : K₁ ≃ₗ[ℝ] stabilizedKernel m₁'.op S₁.L₁ :=
    stabKernelEquiv m₁'.op m₁'.op (ContinuousLinearEquiv.refl ℝ m₁'.W)
      (ContinuousLinearEquiv.refl ℝ m₁'.Y) (fun _ => rfl) hn₁₁.symm L₁_c.toLinearMap S₁.L₁
      (fun a => by
        change L₁_c a = S₁.L₁ (auxCast hn₁₁.symm a)
        rw [← hL₁_one (auxCast hn₁₁.symm a), auxCast_trans_apply, auxCast_rfl_apply])
  let u₂ : K₂ ≃ₗ[ℝ] stabilizedKernel m₂'.op S₁.L₂ :=
    stabKernelEquiv m₂'.op m₂'.op (ContinuousLinearEquiv.refl ℝ m₂'.W)
      (ContinuousLinearEquiv.refl ℝ m₂'.Y) (fun _ => rfl) hn₂₁.symm L₂_c.toLinearMap S₁.L₂
      (fun a => by
        change L₂_c a = S₁.L₂ (auxCast hn₂₁.symm a)
        rw [← hL₂_one (auxCast hn₂₁.symm a), auxCast_trans_apply, auxCast_rfl_apply])
  let u₃ : stabilizedKernel d₁.glued.op S₁.L₃ ≃ₗ[ℝ] K₃ :=
    stabKernelEquiv d₁.glued.op d₁.glued.op (ContinuousLinearEquiv.refl ℝ d₁.glued.W)
      (ContinuousLinearEquiv.refl ℝ d₁.glued.Y) (fun _ => rfl) hn₁₂_1 S₁.L₃ L₃_c.toLinearMap
      (fun a => (hL₃_one a).symm)
  let u₁₂ : (K₁ × K₂) ≃ₗ[ℝ]
      (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) :=
    { toFun := fun z => (u₁ z.1, u₂ z.2)
      invFun := fun z => (u₁.symm z.1, u₂.symm z.2)
      left_inv := fun z => Prod.ext (u₁.symm_apply_apply z.1) (u₂.symm_apply_apply z.2)
      right_inv := fun z => Prod.ext (u₁.apply_symm_apply z.1) (u₂.apply_symm_apply z.2)
      map_add' := fun z w => Prod.ext (u₁.map_add z.1 w.1) (u₂.map_add z.2 w.2)
      map_smul' := fun r z => Prod.ext (u₁.map_smul r z.1) (u₂.map_smul r z.2) }
  let κ_c : (K₁ × K₂) ≃ₗ[ℝ] K₃ := u₁₂.trans (κ₁.trans u₃)
  let Kprod : Submodule ℝ ((Aux C₁₀.n × m₁'.W) × (Aux C₂₀.n × m₂'.W)) := K₁.prod K₂
  let prodEq : Kprod ≃ₗ[ℝ] (K₁ × K₂) :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), ⟨z.1.2, z.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℝ K₁ := stabilized_finite m₁'.op L₁_c.toLinearMap m₁'.fredholm
  haveI : FiniteDimensional ℝ K₂ := stabilized_finite m₂'.op L₂_c.toLinearMap m₂'.fredholm
  haveI : FiniteDimensional ℝ Kprod := Module.Finite.equiv prodEq.symm
  let fK : Kprod →ₗ[ℝ] Aux (C₁₀.n + C₂₀.n) × d₁.glued.W :=
    K₃.subtype.comp (κ_c.toLinearMap.comp prodEq.toLinearMap)
  obtain ⟨G₀, hG₀_ext⟩ := exists_continuousLinearMap_extension_of_finiteDimensional Kprod fK
  have hG₀_apply : ∀ (z₁ : K₁) (z₂ : K₂), G₀ (z₁.1, z₂.1) = (κ_c (z₁, z₂)).1 := fun z₁ z₂ =>
    hG₀_ext ⟨(z₁.1, z₂.1), ⟨z₁.2, z₂.2⟩⟩
  -- 8. Assemble the constant-in-`t` `FloerGluingKernelFamily`.
  have hsurj₃ : Function.Surjective (stabilizedValue d₁.glued.op L₃_c.toLinearMap) := by
    intro y
    obtain ⟨⟨a, w⟩, h⟩ := S₁.surj₃ y
    refine ⟨(auxCast hn₁₂_1 a, w), ?_⟩
    change L₃_c (auxCast hn₁₂_1 a) + d₁.glued.op w = y
    rw [hL₃_one a]
    exact h
  exact ⟨{
    n₁ := C₁₀.n
    n₂ := C₂₀.n
    hn₁₀ := hn₁₀
    hn₂₀ := hn₂₀
    hn₁₁ := hn₁₁
    hn₂₁ := hn₂₁
    L₁ := fun _ => L₁_c
    L₂ := fun _ => L₂_c
    L₃ := fun _ => L₃_c
    continuous_L₁ := continuous_const
    continuous_L₂ := continuous_const
    continuous_L₃ := continuous_const
    surj₁ := fun _ y => by
      obtain ⟨⟨a, w⟩, h⟩ := C₁₁.surj y
      refine ⟨(a, w), ?_⟩
      change L₁_c a + m₁'.op w = y
      rw [auxToCLM_apply]
      exact h
    surj₂ := fun _ y => by
      obtain ⟨⟨a, w⟩, h⟩ := C₂₁.surj y
      refine ⟨(a, w), ?_⟩
      change L₂_c a + m₂'.op w = y
      rw [auxToCLM_apply]
      exact h
    surj₃ := fun _ => hsurj₃
    L₁_zero := hL₁_zero
    L₂_zero := hL₂_zero
    L₃_zero := hL₃_zero
    L₁_one := hL₁_one
    L₂_one := hL₂_one
    L₃_one := hL₃_one
    G := fun _ => G₀
    continuous_G := continuous_const
    G_maps := fun _ z₁ z₂ => by
      change G₀ (z₁.1, z₂.1) ∈ K₃
      rw [hG₀_apply z₁ z₂]
      exact (κ_c (z₁, z₂)).2
    G_bijective := fun _ => by
      have hfun : (fun z : K₁ × K₂ =>
          (⟨G₀ (z.1.1, z.2.1), by rw [hG₀_apply z.1 z.2]; exact (κ_c (z.1, z.2)).2⟩ : K₃)) =
          κ_c := by
        funext z
        exact Subtype.ext (hG₀_apply z.1 z.2)
      change Function.Bijective (fun z : K₁ × K₂ =>
        (⟨G₀ (z.1.1, z.2.1), _⟩ : K₃))
      rw [hfun]
      exact κ_c.bijective
    G_zero := fun z₁ z₂ => by
      let w₁ : K₁ := ⟨(auxCast hn₁₀ z₁.1.1, eW₁ z₁.1.2), by
        change L₁_c (auxCast hn₁₀ z₁.1.1) + m₁'.op (eW₁ z₁.1.2) = 0
        rw [hL₁_zero z₁.1.1, ← hcomm₁ z₁.1.2, ← map_add]
        have hz : S₀.L₁ z₁.1.1 + m₁.op z₁.1.2 = 0 := z₁.2
        rw [hz, map_zero]⟩
      let w₂ : K₂ := ⟨(auxCast hn₂₀ z₂.1.1, eW₂ z₂.1.2), by
        change L₂_c (auxCast hn₂₀ z₂.1.1) + m₂'.op (eW₂ z₂.1.2) = 0
        rw [hL₂_zero z₂.1.1, ← hcomm₂ z₂.1.2, ← map_add]
        have hz : S₀.L₂ z₂.1.1 + m₂.op z₂.1.2 = 0 := z₂.2
        rw [hz, map_zero]⟩
      change G₀ (w₁.1, w₂.1) =
        (auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀) (κ₀ (z₁, z₂)).1.1, eW₃ (κ₀ (z₁, z₂)).1.2)
      rw [hG₀_apply w₁ w₂]
      have hu₁ : u₁ w₁ = v₁ z₁ := by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change auxCast hn₁₁.symm (auxCast hn₁₀ z₁.1.1) = auxCast hn₁ z₁.1.1
        exact auxCast_trans_apply hn₁₀ hn₁₁.symm z₁.1.1
      have hu₂ : u₂ w₂ = v₂ z₂ := by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change auxCast hn₂₁.symm (auxCast hn₂₀ z₂.1.1) = auxCast hn₂ z₂.1.1
        exact auxCast_trans_apply hn₂₀ hn₂₁.symm z₂.1.1
      have hκ : κ_c (w₁, w₂) = u₃ (v₃ (κ₀ (z₁, z₂))) := by
        change u₃ (κ₁ (u₁ w₁, u₂ w₂)) = u₃ (v₃ (κ₀ (z₁, z₂)))
        rw [hu₁, hu₂, hκ_cmp z₁ z₂]
      rw [hκ]
      refine Prod.ext ?_ rfl
      change auxCast hn₁₂_1 (auxCast (congrArg₂ (· + ·) hn₁ hn₂) (κ₀ (z₁, z₂)).1.1) =
        auxCast (congrArg₂ (· + ·) hn₁₀ hn₂₀) (κ₀ (z₁, z₂)).1.1
      exact auxCast_trans_apply (congrArg₂ (· + ·) hn₁ hn₂) hn₁₂_1 (κ₀ (z₁, z₂)).1.1
    G_one := fun z₁ z₂ => by
      let w₁ : K₁ := ⟨(auxCast hn₁₁ z₁.1.1, z₁.1.2), by
        change L₁_c (auxCast hn₁₁ z₁.1.1) + m₁'.op z₁.1.2 = 0
        rw [hL₁_one z₁.1.1]
        exact z₁.2⟩
      let w₂ : K₂ := ⟨(auxCast hn₂₁ z₂.1.1, z₂.1.2), by
        change L₂_c (auxCast hn₂₁ z₂.1.1) + m₂'.op z₂.1.2 = 0
        rw [hL₂_one z₂.1.1]
        exact z₂.2⟩
      change G₀ (w₁.1, w₂.1) = (auxCast hn₁₂_1 (κ₁ (z₁, z₂)).1.1, (κ₁ (z₁, z₂)).1.2)
      rw [hG₀_apply w₁ w₂]
      have hu₁ : u₁ w₁ = z₁ := by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change auxCast hn₁₁.symm (auxCast hn₁₁ z₁.1.1) = z₁.1.1
        rw [auxCast_trans_apply, auxCast_rfl_apply]
      have hu₂ : u₂ w₂ = z₂ := by
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change auxCast hn₂₁.symm (auxCast hn₂₁ z₂.1.1) = z₂.1.1
        rw [auxCast_trans_apply, auxCast_rfl_apply]
      change (u₃ (κ₁ (u₁ w₁, u₂ w₂))).1 = _
      rw [hu₁, hu₂]
      rfl }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.ModelChange

end
