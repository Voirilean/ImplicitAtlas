import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic

/-!
# C.13.5: diagram and Banach-model invariance of Floer–Hofer kernel gluing

Proves `FloerGluingDiagramIndep` (Pardon §C.13.2 p.193, (C.13.5), §C.13.5; [FH93, Thm. 10]):
for a fixed matching pair `(m₁, m₂)`, intermediate-orbit tube `A`, neck length `L`,
compactly supported stabilizations `(C₁, C₂)`, and auxiliary inner product `I`, any two
pregluing diagrams `d₁, d₂` satisfying `IsPregluing A L` with matching stabilizations
`(S₁, κ₁)` and `(S₂, κ₂)` induce compatible gluing orientation isomorphisms under every
`FloerTransport d₁.glued d₂.glued`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

open scoped TensorProduct Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Diagram

open Filter Topology Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality

/-! ### 1. Stage uniqueness from `IsPregluing A L` -/

section StageUniqueness

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private theorem stage_path_eq_of_isPregluing {A : FloerTube q} {L : ℝ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hd₁ : d₁.IsPregluing A L) (hd₂ : d₂.IsPregluing A L) :
    d₁.glued.stage.path = d₂.glued.stage.path := by
  have hH : d₁.glued.stage.path.H = d₂.glued.stage.path.H := by
    funext s
    rcases le_total 0 s with hs | hs
    · exact (hd₁.2.2.2.1 s hs).1.trans (hd₂.2.2.2.1 s hs).1.symm
    · exact (hd₁.2.2.2.2.1 s hs).1.trans (hd₂.2.2.2.2.1 s hs).1.symm
  have hJ : d₁.glued.stage.path.J = d₂.glued.stage.path.J := by
    funext s
    rcases le_total 0 s with hs | hs
    · exact (hd₁.2.2.2.1 s hs).2.trans (hd₂.2.2.2.1 s hs).2.symm
    · exact (hd₁.2.2.2.2.1 s hs).2.trans (hd₂.2.2.2.2.1 s hs).2.symm
  have hminus : d₁.glued.stage.path.minus = d₂.glued.stage.path.minus := by
    let R : ℕ := max d₁.glued.R d₂.glued.R
    have h1 : d₁.glued.stage.path.J (-(R : ℝ)) = d₁.glued.stage.path.minus :=
      (d₁.glued.stage.left (-(R : ℝ))
        (neg_le_neg (Nat.cast_le.mpr (le_max_left d₁.glued.R d₂.glued.R)))).2
    have h2 : d₂.glued.stage.path.J (-(R : ℝ)) = d₂.glued.stage.path.minus :=
      (d₂.glued.stage.left (-(R : ℝ))
        (neg_le_neg (Nat.cast_le.mpr (le_max_right d₁.glued.R d₂.glued.R)))).2
    rw [← h1, ← h2, hJ]
  have hplus : d₁.glued.stage.path.plus = d₂.glued.stage.path.plus := by
    let R : ℕ := max d₁.glued.R d₂.glued.R
    have h1 : d₁.glued.stage.path.J (R : ℝ) = d₁.glued.stage.path.plus :=
      (d₁.glued.stage.right (R : ℝ)
        (Nat.cast_le.mpr (le_max_left d₁.glued.R d₂.glued.R))).2
    have h2 : d₂.glued.stage.path.J (R : ℝ) = d₂.glued.stage.path.plus :=
      (d₂.glued.stage.right (R : ℝ)
        (Nat.cast_le.mpr (le_max_right d₁.glued.R d₂.glued.R))).2
    rw [← h1, ← h2, hJ]
  cases hp₁ : d₁.glued.stage.path
  cases hp₂ : d₂.glued.stage.path
  simp only [hp₁, hp₂] at hH hJ hminus hplus
  subst hH hJ hminus hplus
  rfl

private theorem stage_map_eq_of_isPregluing {A : FloerTube q} {L : ℝ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hd₁ : d₁.IsPregluing A L) (hd₂ : d₂.IsPregluing A L) :
    d₁.glued.stage.map = d₂.glued.stage.map := by
  have hu : d₁.glued.stage.map.u = d₂.glued.stage.map.u := by
    refine ContinuousMap.ext fun z => ?_
    rcases z with ⟨t, s⟩
    by_cases h1 : 1 ≤ s
    · exact (hd₁.2.2.2.2.2.1 t s h1).trans (hd₂.2.2.2.2.2.1 t s h1).symm
    · by_cases h2 : s ≤ -1
      · exact (hd₁.2.2.2.2.2.2.1 t s h2).trans (hd₂.2.2.2.2.2.2.1 t s h2).symm
      · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact (hd₁.2.2.2.2.2.2.2 t s habs).2.2.trans (hd₂.2.2.2.2.2.2.2 t s habs).2.2.symm
  cases hm₁ : d₁.glued.stage.map
  cases hm₂ : d₂.glued.stage.map
  simp only [hm₁, hm₂] at hu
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

end StageUniqueness

/-! ### 2. Model comparison and constant-stage `FloerTransport` -/

section ModelComparison

variable {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ}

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

private theorem pathTransport_refl_cast (h : PathLifting) {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a b c : Locus W Y} (hab : b = a) (hac : c = a) :
    pathTransport h ((Path.refl a).cast hab hac) =
      (orientCast (congrArg Subtype.val hab)).trans
        (orientCast (congrArg Subtype.val hac)).symm := by
  subst hab
  subst hac
  have hp : (Path.refl c).cast rfl rfl = Path.refl c := by
    ext t
    rfl
  rw [hp, transport_constant]
  ext v
  rfl

private theorem push_refl {A : Type} [AddCommGroup A] [Module ℝ A]
    (b : DetFrame.Frame A) :
    DetFrame.push b (LinearEquiv.refl ℝ A) = b := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, LinearEquiv.refl_apply,
    finCongr_symm, finCongr_apply, Fin.cast_refl, id_eq]

private theorem conjugation_refl_orientation {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (c : Conjugation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y)) :
    c.orientation D (ContinuousLinearEquiv.refl ℝ W) (ContinuousLinearEquiv.refl ℝ Y) hD =
      LinearEquiv.refl ℤ (fredholmOrientation D) := by
  have hker : c.ker = LinearEquiv.refl ℝ (operatorKernel D) := by
    ext a
    exact c.ker_apply a
  have hcoker : c.coker = LinearEquiv.refl ℝ (operatorCokernel D) := by
    apply LinearEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact c.coker_apply y
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  letI : Module.Free ℝ (operatorKernel D) := Module.Free.of_divisionRing ℝ _
  letI : Module.Free ℝ (operatorCokernel D) := Module.Free.of_divisionRing ℝ _
  unfold Conjugation.orientation
  rw [hker, hcoker]
  have htr : DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
      (Module.finBasis ℝ (operatorCokernel D))
      (LinearEquiv.refl ℝ (operatorKernel D))
      (LinearEquiv.refl ℝ (operatorCokernel D)) =
      LinearEquiv.refl ℝ (determinantModel D) := by
    apply LinearEquiv.ext
    intro x
    simp only [DetFrame.transport, push_refl, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
  rw [htr]
  ext φ
  rfl

private theorem conj_orientCast_eq_transport
    {W₁ Y₁ W₂ Y₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {D₁ : W₁ →L[ℝ] Y₁} {D₂ : W₂ →L[ℝ] Y₂}
    (hD₁ : fredholmCondition D₁)
    (e : W₁ ≃L[ℝ] W₂) (f : Y₁ ≃L[ℝ] Y₂)
    (heq : conjugated D₁ e f = D₂)
    (c : Conjugation D₁ e f)
    (u : operatorKernel D₁ ≃ₗ[ℝ] operatorKernel D₂)
    (hu : ∀ a, (u a).val = e a.val)
    (z : operatorCokernel D₁ ≃ₗ[ℝ] operatorCokernel D₂)
    (hz : ∀ y, z ((LinearMap.range D₁.toLinearMap).mkQ y) =
      (LinearMap.range D₂.toLinearMap).mkQ (f y))
    (a : DetFrame.Frame (operatorKernel D₁))
    (b : DetFrame.Frame (operatorCokernel D₁)) :
    (c.orientation D₁ e f hD₁).trans (orientCast heq) =
      orientationTransport (DetFrame.transport a b u z) := by
  subst heq
  rw [orientCast_refl, LinearEquiv.trans_refl, frameIndependent D₁ e f c hD₁ a b]
  have hku : c.ker = u := by
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext ((c.ker_apply x).trans (hu x).symm)
  have hcz : c.coker = z := by
    apply LinearEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (c.coker_apply y).trans (hz y).symm
  rw [hku, hcz]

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

private theorem transport_orientation_eq_modelComparison (h : PathLifting)
    (g₁ g₂ : FloerModelledDatum T p r k δ)
    (hpath : g₁.stage.path = g₂.stage.path) (hmap : g₁.stage.map = g₂.stage.map)
    (eW : g₁.W ≃L[ℝ] g₂.W) (eY : g₁.Y ≃L[ℝ] g₂.Y)
    (heW : ∀ (w : g₁.W) (ξ : PlaneCoord → T.E), g₁.src.rel w ξ → g₂.src.rel (eW w) ξ)
    (heY : ∀ (y : g₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      g₁.tgt.rel y η → g₂.tgt.rel (eY y) η)
    (hcomm : ∀ w : g₁.W, eY (g₁.op w) = g₂.op (eW w))
    (u : operatorKernel g₁.op ≃ₗ[ℝ] operatorKernel g₂.op)
    (hu : ∀ a, (u a).val = eW a.val)
    (z : operatorCokernel g₁.op ≃ₗ[ℝ] operatorCokernel g₂.op)
    (hz : ∀ y, z ((LinearMap.range g₁.op.toLinearMap).mkQ y) =
      (LinearMap.range g₂.op.toLinearMap).mkQ (eY y))
    (a : DetFrame.Frame (operatorKernel g₁.op))
    (b : DetFrame.Frame (operatorCokernel g₁.op))
    (t : FloerTransport g₁ g₂) :
    t.orientation h = orientationTransport (DetFrame.transport a b u z) := by
  let t₀ : FloerTransport g₁ g₂ :=
    constStageTransport g₁ g₂ hpath hmap eW eY heW heY hcomm
  have ht : t.orientation h = t₀.orientation h :=
    HoferLocal.PathIndependence.proved h T p r k δ g₁ g₂ t t₀
  rw [ht]
  unfold FloerTransport.orientation t₀ constStageTransport
  dsimp only
  have heq : conjugated g₁.op eW eY = g₂.op := by
    ext w
    change eY (g₁.op (eW.symm w)) = g₂.op w
    rw [hcomm, eW.apply_symm_apply]
  rw [pathTransport_refl_cast h, conjugation_refl_orientation,
    ← conj_orientCast_eq_transport g₁.fredholm eW eY heq
      (conjOfEquiv g₁.op eW eY g₁.fredholm) u hu z hz a b]
  apply LinearEquiv.ext
  intro φ
  simp only [LinearEquiv.trans_apply, orientCast_refl, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  rfl

end ModelComparison

/-! ### 3. Compatibility of `preglue`, `L₃`, `inner`, and `κ` -/

section StabilizationComparison

private def castAux {n n' : ℕ} (hn : n = n') : Aux n ≃ₗ[ℝ] Aux n' := by
  subst hn
  exact LinearEquiv.refl ℝ (Aux n)

private theorem castAux_apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n n' : ℕ} (hn : n = n') {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y}
    (hL : HEq L L') (a : Aux n) : L' (castAux hn a) = L a := by
  subst hn
  cases hL
  rfl

private theorem castAux_inner_eq
    {n n' : ℕ} (hn : n = n')
    {I₁ : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ} {I₂ : Aux n' →ₗ[ℝ] Aux n' →ₗ[ℝ] ℝ}
    (hI : HEq I₁ I₂) (a b : Aux n) :
    I₂ (castAux hn a) (castAux hn b) = I₁ a b := by
  subst hn
  cases hI
  rfl

private theorem castAux_addCases
    {n₁ n₁' n₂ n₂' : ℕ} (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    (e₁ : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he₁ : ∀ a₁ a₂ i, e₁.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (e₂ : (Aux n₁' × Aux n₂') ≃ₗ[ℝ] Aux (n₁' + n₂'))
    (he₂ : ∀ a₁ a₂ i, e₂.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    castAux (congrArg₂ (· + ·) hn₁ hn₂) (e₁ (a₁, a₂)) =
      e₂ (castAux hn₁ a₁, castAux hn₂ a₂) := by
  subst hn₁
  subst hn₂
  funext i
  exact (he₁ a₁ a₂ i).trans (he₂ a₁ a₂ i).symm

private def castStabKernel {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) {n n' : ℕ} (hn : n = n')
    {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y} (hL : HEq L L') :
    stabilizedKernel D L ≃ₗ[ℝ] stabilizedKernel D L' where
  toFun x := ⟨(castAux hn x.1.1, x.1.2), by
    change L' (castAux hn x.1.1) + D x.1.2 = 0
    rw [castAux_apply_eq hn hL]
    exact x.2⟩
  invFun y := ⟨((castAux hn).symm y.1.1, y.1.2), by
    change L ((castAux hn).symm y.1.1) + D y.1.2 = 0
    rw [← castAux_apply_eq hn hL, (castAux hn).apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (Prod.ext ((castAux hn).symm_apply_apply x.1.1) rfl)
  right_inv y := Subtype.ext (Prod.ext ((castAux hn).apply_symm_apply y.1.1) rfl)
  map_add' x y := Subtype.ext (Prod.ext (map_add (castAux hn) x.1.1 y.1.1) rfl)
  map_smul' c x := Subtype.ext (Prod.ext (map_smul (castAux hn) c x.1.1) rfl)

private theorem stabilizationScalar_cast {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    {n n' : ℕ} (hn : n = n')
    {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y} (hL : HEq L L')
    (hs : Function.Surjective (stabilizedValue D L))
    (hs' : Function.Surjective (stabilizedValue D L'))
    (k' : DetFrame.Frame (stabilizedKernel D L'))
    (f' : DetFrame.Frame (Aux n')) :
    (stabilizationScalar D hD L hs
        (DetFrame.push k' (castStabKernel D hn hL).symm)
        (DetFrame.push f' (castAux hn).symm)).symm 1 =
      (stabilizationScalar D hD L' hs' k' f').symm 1 := by
  subst hn
  cases hL
  have hK : (castStabKernel D rfl HEq.rfl).symm = LinearEquiv.refl ℝ (stabilizedKernel D L) := by
    ext x <;> rfl
  have hF : (castAux (rfl : n = n)).symm = LinearEquiv.refl ℝ (Aux n) := rfl
  rw [hK, hF, push_refl, push_refl]

private theorem floerMetric_eq_of_stage_eq
    {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ}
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

private theorem eW_preglue_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hshift : d₁.shift = d₂.shift)
    (eW : d₁.glued.W ≃L[ℝ] d₂.glued.W)
    (heW : ∀ (w : d₁.glued.W) (ξ : PlaneCoord → T.E),
      d₁.glued.src.rel w ξ → d₂.glued.src.rel (eW w) ξ)
    (w₁ : m₁.W) (w₂ : m₂.W) :
    eW (d₁.preglue (w₁, w₂)) = d₂.preglue (w₁, w₂) := by
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  obtain ⟨ξ₃, hξ₃, hae₁⟩ := d₁.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  obtain ⟨ξ₃', hξ₃', hae₂⟩ := d₂.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  have hae : AEEqOnPlane ξ₃ ξ₃' := by
    rw [hshift] at hae₁
    filter_upwards [hae₁, hae₂] with y hy₁ hy₂
    exact hy₁.trans hy₂.symm
  have hrel : d₂.glued.src.rel (eW (d₁.preglue (w₁, w₂))) ξ₃' :=
    sourceModel_rel_of_ae d₂.glued.src (heW _ _ hξ₃) hae
  exact d₂.glued.src.rel_injective hrel hξ₃'

private theorem eY_L3_eq
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hshift : d₁.shift = d₂.shift)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
    (hn₁ : S₁.n₁ = S₂.n₁) (hn₂ : S₁.n₂ = S₂.n₂)
    (hL₁ : HEq S₁.L₁ S₂.L₁) (hL₂ : HEq S₁.L₂ S₂.L₂)
    (eY : d₁.glued.Y ≃L[ℝ] d₂.glued.Y)
    (heY : ∀ (y : d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      d₁.glued.tgt.rel y η → d₂.glued.tgt.rel (eY y) η)
    (a : Aux (S₁.n₁ + S₁.n₂)) :
    eY (S₁.L₃ a) = S₂.L₃ (castAux (congrArg₂ (· + ·) hn₁ hn₂) a) := by
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := S₁.e.surjective a
  obtain ⟨η₁, hη₁, _⟩ := S₁.away₁ a₁
  obtain ⟨η₂, hη₂, _⟩ := S₁.away₂ a₂
  obtain ⟨η₃, hη₃, hae₁⟩ := S₁.Λ_glued a₁ a₂ η₁ η₂ hη₁ hη₂
  have hη₁' : m₁.tgt.rel (S₂.L₁ (castAux hn₁ a₁)) η₁ := by
    rwa [castAux_apply_eq hn₁ hL₁]
  have hη₂' : m₂.tgt.rel (S₂.L₂ (castAux hn₂ a₂)) η₂ := by
    rwa [castAux_apply_eq hn₂ hL₂]
  obtain ⟨η₃', hη₃', hae₂⟩ :=
    S₂.Λ_glued (castAux hn₁ a₁) (castAux hn₂ a₂) η₁ η₂ hη₁' hη₂'
  have hae : AEEqOnPlane η₃ η₃' := by
    rw [hshift] at hae₁
    filter_upwards [hae₁, hae₂] with y hy₁ hy₂
    exact hy₁.trans hy₂.symm
  have hrel : d₂.glued.tgt.rel (eY (S₁.L₃ (S₁.e (a₁, a₂)))) η₃' :=
    targetModel_rel_of_ae d₂.glued.tgt (heY _ _ hη₃) hae
  have heq_e := castAux_addCases hn₁ hn₂ S₁.e S₁.e_apply S₂.e S₂.e_apply a₁ a₂
  rw [heq_e]
  exact d₂.glued.tgt.rel_injective hrel hη₃'

private theorem inner_eq_of_modelComparison
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hpath : d₁.glued.stage.path = d₂.glued.stage.path)
    (hmap : d₁.glued.stage.map = d₂.glued.stage.map)
    (eW : d₁.glued.W ≃L[ℝ] d₂.glued.W)
    (heW : ∀ (w : d₁.glued.W) (ξ : PlaneCoord → T.E),
      d₁.glued.src.rel w ξ → d₂.glued.src.rel (eW w) ξ)
    {w z : d₁.glued.W} (hw₁ : w ∈ d₁.L2Sub) (hz₁ : z ∈ d₁.L2Sub)
    (hw₂ : eW w ∈ d₂.L2Sub) (hz₂ : eW z ∈ d₂.L2Sub) :
    d₁.inner ⟨w, hw₁⟩ ⟨z, hz₁⟩ = d₂.inner ⟨eW w, hw₂⟩ ⟨eW z, hz₂⟩ := by
  obtain ⟨ξ, hξ⟩ := d₁.glued.src.isRealization.exists_rep w
  obtain ⟨ζ, hζ⟩ := d₁.glued.src.isRealization.exists_rep z
  have h1 := (d₁.inner_l2 w z ξ ζ hw₁ hz₁ hξ hζ).2
  have h2 := (d₂.inner_l2 (eW w) (eW z) ξ ζ hw₂ hz₂ (heW w ξ hξ) (heW z ζ hζ)).2
  rw [h1, h2]
  congr 1
  funext y
  rw [hmap]
  exact floerMetric_eq_of_stage_eq hpath hmap (y 1) (floerPoint d₂.glued.stage.map y) (ξ y) (ζ y)

private theorem push_joinedFrame
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup A₃] [Module ℝ A₃]
    [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
    [AddCommGroup B₃] [Module ℝ B₃]
    (e₁ : A₁ ≃ₗ[ℝ] B₁) (e₂ : A₂ ≃ₗ[ℝ] B₂) (e₃ : A₃ ≃ₗ[ℝ] B₃)
    (κ₁ : (A₁ × A₂) ≃ₗ[ℝ] A₃) (κ₂ : (B₁ × B₂) ≃ₗ[ℝ] B₃)
    (hκ : ∀ x₁ x₂, e₃ (κ₁ (x₁, x₂)) = κ₂ (e₁ x₁, e₂ x₂))
    (b₁ : DetFrame.Frame B₁) (b₂ : DetFrame.Frame B₂) :
    DetFrame.push
        (joinedFrame κ₁ (DetFrame.push b₁ e₁.symm) (DetFrame.push b₂ e₂.symm)) e₃ =
      joinedFrame κ₂ b₁ b₂ := by
  have h1 : Module.finrank ℝ A₁ = Module.finrank ℝ B₁ := e₁.finrank_eq
  have h2 : Module.finrank ℝ A₂ = Module.finrank ℝ B₂ := e₂.finrank_eq
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, joinedFrame, Basis.reindex_apply, Basis.map_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  set kL : Fin (Module.finrank ℝ A₁ + Module.finrank ℝ A₂) :=
    Fin.cast _ (Fin.cast e₃.finrank_eq.symm i)
  set kR : Fin (Module.finrank ℝ B₁ + Module.finrank ℝ B₂) := Fin.cast _ i
  have hkval : kL.1 = kR.1 := rfl
  rcases hsplit : finSumFinEquiv.symm kL with j | j
  · have hj_lt : j.1 < Module.finrank ℝ B₁ := by
      rw [← h1]
      exact j.2
    have hRHS : finSumFinEquiv.symm kR = Sum.inl ⟨j.1, hj_lt⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hLHS := congrArg finSumFinEquiv hsplit
      rw [Equiv.apply_symm_apply] at hLHS
      apply Fin.ext
      have hv := congrArg Fin.val hLHS
      rw [hkval] at hv
      simp only [finSumFinEquiv_apply_left, Fin.coe_castAdd] at hv ⊢
      exact hv
    rw [hRHS]
    simp only [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
    rw [hκ, e₁.apply_symm_apply, map_zero]
    rfl
  · have hj_lt : j.1 < Module.finrank ℝ B₂ := by
      rw [← h2]
      exact j.2
    have hRHS : finSumFinEquiv.symm kR = Sum.inr ⟨j.1, hj_lt⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hLHS := congrArg finSumFinEquiv hsplit
      rw [Equiv.apply_symm_apply] at hLHS
      apply Fin.ext
      have hv := congrArg Fin.val hLHS
      rw [hkval] at hv
      simp only [finSumFinEquiv_apply_right, Fin.coe_natAdd, h1] at hv ⊢
      exact hv
    rw [hRHS]
    simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
    rw [hκ, map_zero, e₂.apply_symm_apply]
    rfl

private theorem kappa_intertwine
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (hpath : d₁.glued.stage.path = d₂.glued.stage.path)
    (hmap : d₁.glued.stage.map = d₂.glued.stage.map)
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
    (hn₁ : S₁.n₁ = S₂.n₁) (hn₂ : S₁.n₂ = S₂.n₂)
    (hL₁ : HEq S₁.L₁ S₂.L₁) (hL₂ : HEq S₁.L₂ S₂.L₂)
    (hI : HEq S₁.innerF S₂.innerF)
    (eW : d₁.glued.W ≃L[ℝ] d₂.glued.W)
    (heW : ∀ (w : d₁.glued.W) (ξ : PlaneCoord → T.E),
      d₁.glued.src.rel w ξ → d₂.glued.src.rel (eW w) ξ)
    (hpreglue : ∀ w₁ w₂, eW (d₁.preglue (w₁, w₂)) = d₂.preglue (w₁, w₂))
    (v : stabilizedKernel d₁.glued.op S₁.L₃ ≃ₗ[ℝ] stabilizedKernel d₂.glued.op S₂.L₃)
    (hv_fst : ∀ x, (v x).1.1 = castAux (congrArg₂ (· + ·) hn₁ hn₂) x.1.1)
    (hv_snd : ∀ x, (v x).1.2 = eW x.1.2)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₂.glued.op S₂.L₃)
    (hG₁ : S₁.Glued κ₁) (hG₂ : S₂.Glued κ₂)
    (x₁ : stabilizedKernel m₁.op S₁.L₁) (x₂ : stabilizedKernel m₂.op S₁.L₂) :
    v (κ₁ (x₁, x₂)) =
      κ₂ (castStabKernel m₁.op hn₁ hL₁ x₁, castStabKernel m₂.op hn₂ hL₂ x₂) := by
  let hn₁₂ : S₁.n₁ + S₁.n₂ = S₂.n₁ + S₂.n₂ := congrArg₂ (· + ·) hn₁ hn₂
  let wAux : Aux (S₁.n₁ + S₁.n₂) ≃ₗ[ℝ] Aux (S₂.n₁ + S₂.n₂) := castAux hn₁₂
  let x : stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂ := (x₁, x₂)
  let x' : stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂ :=
    (castStabKernel m₁.op hn₁ hL₁ x₁, castStabKernel m₂.op hn₂ hL₂ x₂)
  let p₁ := d₁.preglueKernel S₁.e S₁.L₁ S₁.L₂ x
  let p₂ := d₂.preglueKernel S₂.e S₂.L₁ S₂.L₂ x'
  have hp_fst : wAux p₁.1 = p₂.1 :=
    castAux_addCases hn₁ hn₂ S₁.e S₁.e_apply S₂.e S₂.e_apply x₁.1.1 x₂.1.1
  have hp_snd : eW p₁.2 = p₂.2 := hpreglue x₁.1.2 x₂.1.2
  let u₁ : stabilizedKernel d₂.glued.op S₂.L₃ := v (κ₁ x)
  let u₂ : stabilizedKernel d₂.glued.op S₂.L₃ := κ₂ x'
  have hortho : ∀ k₂ : stabilizedKernel d₂.glued.op S₂.L₃,
      S₂.innerF (u₂.1.1 - u₁.1.1) k₂.1.1 +
        d₂.inner ⟨u₂.1.2 - u₁.1.2,
          d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩
          ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ = 0 := by
    intro k₂
    have h2 : S₂.innerF (p₂.1 - u₂.1.1) k₂.1.1 +
        d₂.inner
          ⟨p₂.2 - u₂.1.2,
            d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₂.kernel_le _ u₂.2)⟩
          ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ = 0 := by
      have hu2 : (u₂ : Aux (S₂.n₁ + S₂.n₂) × d₂.glued.W) = S₂.proj p₂ := hG₂ x'
      have harg1 : p₂.1 - u₂.1.1 = p₂.1 - (S₂.proj p₂).1 := congrArg (fun q => p₂.1 - q.1) hu2
      have harg2 : (⟨p₂.2 - u₂.1.2,
          d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₂.kernel_le _ u₂.2)⟩ : d₂.L2Sub) =
        ⟨p₂.2 - (S₂.proj p₂).2,
          d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₂.kernel_le _ (S₂.proj_mem x'))⟩ :=
        Subtype.ext (congrArg (fun q => p₂.2 - q.2) hu2)
      rw [harg1, harg2]
      exact S₂.proj_ortho x' k₂
    have h1_raw : S₁.innerF (p₁.1 - (κ₁ x).1.1) (v.symm k₂).1.1 +
        d₁.inner
          ⟨p₁.2 - (κ₁ x).1.2,
            d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₁.kernel_le _ (κ₁ x).2)⟩
          ⟨(v.symm k₂).1.2, S₁.kernel_le _ (v.symm k₂).2⟩ = 0 := by
      have hu1 : ((κ₁ x) : Aux (S₁.n₁ + S₁.n₂) × d₁.glued.W) = S₁.proj p₁ := hG₁ x
      have harg1 : p₁.1 - (κ₁ x).1.1 = p₁.1 - (S₁.proj p₁).1 := congrArg (fun q => p₁.1 - q.1) hu1
      have harg2 : (⟨p₁.2 - (κ₁ x).1.2,
          d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₁.kernel_le _ (κ₁ x).2)⟩ : d₁.L2Sub) =
        ⟨p₁.2 - (S₁.proj p₁).2,
          d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
            (S₁.kernel_le _ (S₁.proj_mem x))⟩ :=
        Subtype.ext (congrArg (fun q => p₁.2 - q.2) hu1)
      rw [harg1, harg2]
      exact S₁.proj_ortho x (v.symm k₂)
    have hv_symm_fst : wAux (v.symm k₂).1.1 = k₂.1.1 := by
      have h := hv_fst (v.symm k₂)
      rw [v.apply_symm_apply] at h
      exact h.symm
    have hv_symm_snd : eW (v.symm k₂).1.2 = k₂.1.2 := by
      have h := hv_snd (v.symm k₂)
      rw [v.apply_symm_apply] at h
      exact h.symm
    have h1_aux : S₁.innerF (p₁.1 - (κ₁ x).1.1) (v.symm k₂).1.1 =
        S₂.innerF (p₂.1 - u₁.1.1) k₂.1.1 := by
      rw [← castAux_inner_eq hn₁₂ hI (p₁.1 - (κ₁ x).1.1) (v.symm k₂).1.1]
      have ha : wAux (p₁.1 - (κ₁ x).1.1) = p₂.1 - u₁.1.1 := by
        rw [map_sub, hp_fst, ← hv_fst (κ₁ x)]
      change S₂.innerF (wAux (p₁.1 - (κ₁ x).1.1)) (wAux (v.symm k₂).1.1) = _
      rw [ha, hv_symm_fst]
    have h1_w :
        d₁.inner
            ⟨p₁.2 - (κ₁ x).1.2,
              d₁.L2Sub.sub_mem (d₁.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
                (S₁.kernel_le _ (κ₁ x).2)⟩
            ⟨(v.symm k₂).1.2, S₁.kernel_le _ (v.symm k₂).2⟩ =
        d₂.inner
            ⟨p₂.2 - u₁.1.2,
              d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
                (S₂.kernel_le _ u₁.2)⟩
            ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ := by
      have hsub_eq : eW (p₁.2 - (κ₁ x).1.2) = p₂.2 - u₁.1.2 := by
        rw [map_sub, hp_snd, ← hv_snd (κ₁ x)]
      have hw₂ : eW (p₁.2 - (κ₁ x).1.2) ∈ d₂.L2Sub := by
        rw [hsub_eq]
        exact d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
          (S₂.kernel_le _ u₁.2)
      have hz₂ : eW (v.symm k₂).1.2 ∈ d₂.L2Sub := by
        rw [hv_symm_snd]
        exact S₂.kernel_le _ k₂.2
      rw [inner_eq_of_modelComparison hpath hmap eW heW _ _ hw₂ hz₂]
      exact congrArg₂ (fun a b => d₂.inner a b) (Subtype.ext hsub_eq) (Subtype.ext hv_symm_snd)
    have h1 : S₂.innerF (p₂.1 - u₁.1.1) k₂.1.1 +
        d₂.inner
          ⟨p₂.2 - u₁.1.2,
            d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₂.kernel_le _ u₁.2)⟩
          ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ = 0 := by
      rw [← h1_aux, ← h1_w]
      exact h1_raw
    have hdiff_aux :
        S₂.innerF (u₂.1.1 - u₁.1.1) k₂.1.1 =
          S₂.innerF (p₂.1 - u₁.1.1) k₂.1.1 - S₂.innerF (p₂.1 - u₂.1.1) k₂.1.1 := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 2
      abel
    have hdiff_w :
        d₂.inner ⟨u₂.1.2 - u₁.1.2,
            d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩
            ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ =
          d₂.inner ⟨p₂.2 - u₁.1.2,
            d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₂.kernel_le _ u₁.2)⟩ ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ -
          d₂.inner ⟨p₂.2 - u₂.1.2,
            d₂.L2Sub.sub_mem (d₂.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩))
              (S₂.kernel_le _ u₂.2)⟩ ⟨k₂.1.2, S₂.kernel_le _ k₂.2⟩ := by
      rw [← LinearMap.sub_apply, ← map_sub]
      congr 2
      exact Subtype.ext (by change u₂.1.2 - u₁.1.2 = (p₂.2 - u₁.1.2) - (p₂.2 - u₂.1.2); abel)
    rw [hdiff_aux, hdiff_w]
    linarith
  have h0 : S₂.innerF (u₂.1.1 - u₁.1.1) (u₂.1.1 - u₁.1.1) +
      d₂.inner
        ⟨u₂.1.2 - u₁.1.2, d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩
        ⟨u₂.1.2 - u₁.1.2, d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩ = 0 :=
    hortho (u₂ - u₁)
  have hnonneg₁ : 0 ≤ S₂.innerF (u₂.1.1 - u₁.1.1) (u₂.1.1 - u₁.1.1) := S₂.innerF_nonneg _
  have hnonneg₂ : 0 ≤ d₂.inner
      ⟨u₂.1.2 - u₁.1.2, d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩
      ⟨u₂.1.2 - u₁.1.2, d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩ :=
    d₂.inner_nonneg _
  have hfst0 : S₂.innerF (u₂.1.1 - u₁.1.1) (u₂.1.1 - u₁.1.1) = 0 := by linarith
  have hsnd0 : d₂.inner
      ⟨u₂.1.2 - u₁.1.2, d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩
      ⟨u₂.1.2 - u₁.1.2, d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩ = 0 := by
    linarith
  have hfst : u₂.1.1 = u₁.1.1 := sub_eq_zero.mp ((S₂.innerF_pos _).mp hfst0)
  have hsnd_sub : (⟨u₂.1.2 - u₁.1.2,
      d₂.L2Sub.sub_mem (S₂.kernel_le _ u₂.2) (S₂.kernel_le _ u₁.2)⟩ : d₂.L2Sub) = 0 :=
    (d₂.inner_pos _).mp hsnd0
  have hsnd : u₂.1.2 = u₁.1.2 := sub_eq_zero.mp (congrArg Subtype.val hsnd_sub)
  exact Subtype.ext (Prod.ext hfst.symm hsnd.symm)

private theorem gluingFormula_of_transport
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ d₂ : FloerGluingDiagram m₁ m₂}
    (S₁ : FloerStabilization d₁) (S₂ : FloerStabilization d₂)
    (hn₁ : S₁.n₁ = S₂.n₁) (hn₂ : S₁.n₂ = S₂.n₂)
    (hL₁ : HEq S₁.L₁ S₂.L₁) (hL₂ : HEq S₁.L₂ S₂.L₂)
    (eW : d₁.glued.W ≃L[ℝ] d₂.glued.W) (eY : d₁.glued.Y ≃L[ℝ] d₂.glued.Y)
    (hL₃ : ∀ a, eY (S₁.L₃ a) = S₂.L₃ (castAux (congrArg₂ (· + ·) hn₁ hn₂) a))
    (u : operatorKernel d₁.glued.op ≃ₗ[ℝ] operatorKernel d₂.glued.op)
    (hu : ∀ a, (u a).val = eW a.val)
    (z : operatorCokernel d₁.glued.op ≃ₗ[ℝ] operatorCokernel d₂.glued.op)
    (hz : ∀ y, z ((LinearMap.range d₁.glued.op.toLinearMap).mkQ y) =
      (LinearMap.range d₂.glued.op.toLinearMap).mkQ (eY y))
    (v : stabilizedKernel d₁.glued.op S₁.L₃ ≃ₗ[ℝ] stabilizedKernel d₂.glued.op S₂.L₃)
    (hv_fst : ∀ x, (v x).1.1 = castAux (congrArg₂ (· + ·) hn₁ hn₂) x.1.1)
    (hv_snd : ∀ x, (v x).1.2 = eW x.1.2)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₂.glued.op S₂.L₃)
    (hvκ : ∀ x₁ x₂, v (κ₁ (x₁, x₂)) =
      κ₂ (castStabKernel m₁.op hn₁ hL₁ x₁, castStabKernel m₂.op hn₂ hL₂ x₂))
    (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d₁.glued.orientation)
    (hF₁ : FloerGluingFormula d₁ S₁ κ₁ Φ₁)
    (a₀ : DetFrame.Frame (operatorKernel d₁.glued.op))
    (b₀ : DetFrame.Frame (operatorCokernel d₁.glued.op))
    (T_or : d₁.glued.orientation ≃ₗ[ℤ] d₂.glued.orientation)
    (hT : T_or = orientationTransport (DetFrame.transport a₀ b₀ u z)) :
    FloerGluingFormula d₂ S₂ κ₂ (Φ₁.trans T_or) := by
  let hn₁₂ : S₁.n₁ + S₁.n₂ = S₂.n₁ + S₂.n₂ := congrArg₂ (· + ·) hn₁ hn₂
  let wAux : Aux (S₁.n₁ + S₁.n₂) ≃ₗ[ℝ] Aux (S₂.n₁ + S₂.n₂) := castAux hn₁₂
  let eK₁ : stabilizedKernel m₁.op S₁.L₁ ≃ₗ[ℝ] stabilizedKernel m₁.op S₂.L₁ :=
    castStabKernel m₁.op hn₁ hL₁
  let eK₂ : stabilizedKernel m₂.op S₁.L₂ ≃ₗ[ℝ] stabilizedKernel m₂.op S₂.L₂ :=
    castStabKernel m₂.op hn₂ hL₂
  let τ : determinantModel d₁.glued.op ≃ₗ[ℝ] determinantModel d₂.glued.op :=
    DetFrame.transport a₀ b₀ u z
  intro k₁' f₁' k₂' f₂' x₁ x₂
  let k₁ : DetFrame.Frame (stabilizedKernel m₁.op S₁.L₁) := DetFrame.push k₁' eK₁.symm
  let f₁ : DetFrame.Frame (Aux S₁.n₁) := DetFrame.push f₁' (castAux hn₁).symm
  let k₂ : DetFrame.Frame (stabilizedKernel m₂.op S₁.L₂) := DetFrame.push k₂' eK₂.symm
  let f₂ : DetFrame.Frame (Aux S₁.n₂) := DetFrame.push f₂' (castAux hn₂).symm
  have hK_push : DetFrame.push (joinedFrame κ₁ k₁ k₂) v = joinedFrame κ₂ k₁' k₂' :=
    push_joinedFrame eK₁ eK₂ v κ₁ κ₂ hvκ k₁' k₂'
  have hF_push : DetFrame.push (joinedFrame S₁.e f₁ f₂) wAux = joinedFrame S₂.e f₁' f₂' :=
    push_joinedFrame (castAux hn₁) (castAux hn₂) wAux S₁.e S₂.e
      (castAux_addCases hn₁ hn₂ S₁.e S₁.e_apply S₂.e S₂.e_apply) f₁' f₂'
  have hnat :=
    chartNaturality_spec d₁.glued.op S₁.L₃ d₁.glued.fredholm S₁.surj₃
      d₂.glued.op S₂.L₃ d₂.glued.fredholm S₂.surj₃
      u v wAux z
      (fun a => Subtype.ext (Prod.ext
        ((hv_fst _).trans (map_zero wAux))
        ((hv_snd _).trans (hu a).symm)))
      (fun k => (hv_fst k).symm)
      (fun f => by
        change z ((LinearMap.range d₁.glued.op.toLinearMap).mkQ (S₁.L₃ f)) =
          (LinearMap.range d₂.glued.op.toLinearMap).mkQ (S₂.L₃ (wAux f))
        rw [hz, hL₃])
      a₀ (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂) b₀
  have hvec3 :
      τ.symm ((stabilizationScalar d₂.glued.op d₂.glued.fredholm S₂.L₃ S₂.surj₃
          (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂')).symm 1) =
        (stabilizationScalar d₁.glued.op d₁.glued.fredholm S₁.L₃ S₁.surj₃
          (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂)).symm 1 := by
    rw [LinearEquiv.symm_apply_eq]
    apply (stabilizationScalar d₂.glued.op d₂.glued.fredholm S₂.L₃ S₂.surj₃
      (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂')).injective
    rw [LinearEquiv.apply_symm_apply]
    unfold stabilizationScalar
    rw [LinearEquiv.trans_apply, hnat, ← hK_push, ← hF_push]
    simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact ((stabilizationScalar d₁.glued.op d₁.glued.fredholm S₁.L₃ S₁.surj₃
      (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂)).apply_symm_apply 1).symm
  have hvec1 :
      (stabilizationScalar m₁.op m₁.fredholm S₁.L₁ S₁.surj₁ k₁ f₁).symm 1 =
        (stabilizationScalar m₁.op m₁.fredholm S₂.L₁ S₂.surj₁ k₁' f₁').symm 1 :=
    stabilizationScalar_cast m₁.op m₁.fredholm hn₁ hL₁ S₁.surj₁ S₂.surj₁ k₁' f₁'
  have hvec2 :
      (stabilizationScalar m₂.op m₂.fredholm S₁.L₂ S₁.surj₂ k₂ f₂).symm 1 =
        (stabilizationScalar m₂.op m₂.fredholm S₂.L₂ S₂.surj₂ k₂' f₂').symm 1 :=
    stabilizationScalar_cast m₂.op m₂.fredholm hn₂ hL₂ S₁.surj₂ S₂.surj₂ k₂' f₂'
  have hrank : Module.finrank ℝ (stabilizedKernel m₁.op S₁.L₁) =
      Module.finrank ℝ (stabilizedKernel m₁.op S₂.L₁) := eK₁.finrank_eq
  have hLHS :
      ((Φ₁.trans T_or) (x₁ ⊗ₜ[ℤ] x₂)).val
        ((stabilizationScalar d₂.glued.op d₂.glued.fredholm S₂.L₃ S₂.surj₃
          (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂')).symm 1) =
      (Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).val
        ((stabilizationScalar d₁.glued.op d₁.glued.fredholm S₁.L₃ S₁.surj₃
          (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂)).symm 1) := by
    rw [LinearEquiv.trans_apply, hT, orientationTransport_apply, hvec3]
  rw [hLHS, hF₁ k₁ f₁ k₂ f₂ x₁ x₂, hvec1, hvec2, hrank, hn₁, hn₂]

end StabilizationComparison

/-! ### 4. Main theorem: `FloerGluingDiagramIndep` -/

theorem proved : FloerGluingDiagramIndep := by
  intro hUnique h T p q r k δ m₁ m₂ A L C₁ C₂ I d₁ d₂ S₁ S₂ κ₁ κ₂ Φ₁ Φ₂
    hd₁ hM₁ hG₁ hF₁ hd₂ hM₂ hG₂ hF₂ t
  have hshift : d₁.shift = d₂.shift := hd₁.1.trans hd₂.1.symm
  have hpath : d₁.glued.stage.path = d₂.glued.stage.path :=
    stage_path_eq_of_isPregluing hd₁ hd₂
  have hmap : d₁.glued.stage.map = d₂.glued.stage.map :=
    stage_map_eq_of_isPregluing hd₁ hd₂
  have hn₁ : S₁.n₁ = S₂.n₁ := hM₁.1.trans hM₂.1.symm
  have hn₂ : S₁.n₂ = S₂.n₂ := hM₁.2.1.trans hM₂.2.1.symm
  have hn₁₂ : S₁.n₁ + S₁.n₂ = S₂.n₁ + S₂.n₂ := congrArg₂ (· + ·) hn₁ hn₂
  have hL₁ : HEq S₁.L₁ S₂.L₁ := hM₁.2.2.1.trans hM₂.2.2.1.symm
  have hL₂ : HEq S₁.L₂ S₂.L₂ := hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm
  have hI : HEq S₁.innerF S₂.innerF := hM₁.2.2.2.2.trans hM₂.2.2.2.2.symm
  obtain ⟨eW, eY, heW, heY, hcomm⟩ :=
    modelComparison_of_stage_eq d₁.glued d₂.glued hpath hmap
  have hpreglue : ∀ w₁ w₂, eW (d₁.preglue (w₁, w₂)) = d₂.preglue (w₁, w₂) :=
    eW_preglue_eq hshift eW heW
  have hL₃ : ∀ a, eY (S₁.L₃ a) = S₂.L₃ (castAux hn₁₂ a) :=
    eY_L3_eq hshift S₁ S₂ hn₁ hn₂ hL₁ hL₂ eY heY
  let u : operatorKernel d₁.glued.op ≃ₗ[ℝ] operatorKernel d₂.glued.op :=
    { toFun := fun a => ⟨eW a.1, by
        have ha : d₁.glued.op a.1 = 0 := a.2
        change d₂.glued.op (eW a.1) = 0
        rw [← hcomm, ha, map_zero]⟩
      invFun := fun b => ⟨eW.symm b.1, by
        have hb : d₂.glued.op b.1 = 0 := b.2
        change d₁.glued.op (eW.symm b.1) = 0
        apply eY.injective
        rw [hcomm, eW.apply_symm_apply, hb, map_zero]⟩
      left_inv := fun a => Subtype.ext (eW.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (eW.apply_symm_apply b.1)
      map_add' := fun a b => Subtype.ext (map_add eW a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul eW c a.1) }
  have hrange_map :
      Submodule.map eY.toLinearEquiv.toLinearMap (LinearMap.range d₁.glued.op.toLinearMap) =
        LinearMap.range d₂.glued.op.toLinearMap := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eW x, (hcomm x).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨d₁.glued.op (eW.symm w), ⟨eW.symm w, rfl⟩, ?_⟩
      change eY (d₁.glued.op (eW.symm w)) = d₂.glued.op w
      rw [hcomm, eW.apply_symm_apply]
  let z : operatorCokernel d₁.glued.op ≃ₗ[ℝ] operatorCokernel d₂.glued.op :=
    Submodule.Quotient.equiv (LinearMap.range d₁.glued.op.toLinearMap)
      (LinearMap.range d₂.glued.op.toLinearMap) eY.toLinearEquiv hrange_map
  let wAux : Aux (S₁.n₁ + S₁.n₂) ≃ₗ[ℝ] Aux (S₂.n₁ + S₂.n₂) := castAux hn₁₂
  let v : stabilizedKernel d₁.glued.op S₁.L₃ ≃ₗ[ℝ] stabilizedKernel d₂.glued.op S₂.L₃ :=
    { toFun := fun x => ⟨(wAux x.1.1, eW x.1.2), by
        have hx : S₁.L₃ x.1.1 + d₁.glued.op x.1.2 = 0 := x.2
        change S₂.L₃ (wAux x.1.1) + d₂.glued.op (eW x.1.2) = 0
        rw [← hL₃, ← hcomm, ← map_add, hx, map_zero]⟩
      invFun := fun y => ⟨(wAux.symm y.1.1, eW.symm y.1.2), by
        have hy : S₂.L₃ y.1.1 + d₂.glued.op y.1.2 = 0 := y.2
        change S₁.L₃ (wAux.symm y.1.1) + d₁.glued.op (eW.symm y.1.2) = 0
        apply eY.injective
        rw [map_add, hL₃, hcomm, wAux.apply_symm_apply, eW.apply_symm_apply, hy, map_zero]⟩
      left_inv := fun x =>
        Subtype.ext (Prod.ext (wAux.symm_apply_apply x.1.1) (eW.symm_apply_apply x.1.2))
      right_inv := fun y =>
        Subtype.ext (Prod.ext (wAux.apply_symm_apply y.1.1) (eW.apply_symm_apply y.1.2))
      map_add' := fun x y =>
        Subtype.ext (Prod.ext (map_add wAux x.1.1 y.1.1) (map_add eW x.1.2 y.1.2))
      map_smul' := fun c x =>
        Subtype.ext (Prod.ext (map_smul wAux c x.1.1) (map_smul eW c x.1.2)) }
  have hvκ : ∀ x₁ x₂, v (κ₁ (x₁, x₂)) =
      κ₂ (castStabKernel m₁.op hn₁ hL₁ x₁, castStabKernel m₂.op hn₂ hL₂ x₂) :=
    kappa_intertwine hpath hmap S₁ S₂ hn₁ hn₂ hL₁ hL₂ hI eW heW hpreglue
      v (fun _ => rfl) (fun _ => rfl) κ₁ κ₂ hG₁ hG₂
  letI : FiniteDimensional ℝ (operatorKernel d₁.glued.op) := d₁.glued.fredholm.2.1
  letI : FiniteDimensional ℝ (operatorCokernel d₁.glued.op) := d₁.glued.fredholm.2.2
  letI : Module.Free ℝ (operatorKernel d₁.glued.op) := Module.Free.of_divisionRing ℝ _
  letI : Module.Free ℝ (operatorCokernel d₁.glued.op) := Module.Free.of_divisionRing ℝ _
  let a₀ : DetFrame.Frame (operatorKernel d₁.glued.op) := Module.finBasis ℝ _
  let b₀ : DetFrame.Frame (operatorCokernel d₁.glued.op) := Module.finBasis ℝ _
  have ht_eq : t.orientation h = orientationTransport (DetFrame.transport a₀ b₀ u z) :=
    transport_orientation_eq_modelComparison h d₁.glued d₂.glued hpath hmap eW eY heW heY hcomm
      u (fun _ => rfl) z (fun _ => rfl) a₀ b₀ t
  have hformula : FloerGluingFormula d₂ S₂ κ₂ (Φ₁.trans (t.orientation h)) :=
    gluingFormula_of_transport S₁ S₂ hn₁ hn₂ hL₁ hL₂ eW eY hL₃
      u (fun _ => rfl) z (fun _ => rfl) v (fun _ => rfl) (fun _ => rfl)
      κ₁ κ₂ hvκ Φ₁ hF₁ a₀ b₀ (t.orientation h) ht_eq
  obtain ⟨Φ₀, _, hΦ₀_uniq⟩ := hUnique d₂ S₂ κ₂
  exact (hΦ₀_uniq _ hformula).trans (hΦ₀_uniq _ hF₂).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Diagram

end
