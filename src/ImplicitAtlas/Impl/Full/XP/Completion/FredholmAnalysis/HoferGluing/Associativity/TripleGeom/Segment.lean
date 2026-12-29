import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalInner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic

/-!
# Segment data, concatenation, local construction, and endpoint stabilization identities

1. `TripleSegmentData`: a continuous segment of triple-glued Floer data along a sub-curve
   `α : unitInterval → unitInterval` with endpoints `(s₀, m₀)` and `(s₁, m₁)`, carrying
   a constant-weight `FloerDataFamily`, continuous `M`, `G`, and `L²` `inner`.
2. `TripleSegmentData.ofLocal`: builds a segment inside a single `FloerGeometricTrivialization g`
   from `localEdgeFamily`, `exists_localM`, `exists_localG`, and `exists_localInner`.
3. `TripleSegmentData.concat`: concatenates two segments `(s₀, m₀) → (s₁, m₁) → (s₂, m₂)` using
   `FloerDataFamily.concat` and piecewise `Continuous.if_le` gluing of `α, M, G, inner`.
4. `TripleSegmentData.toTripleGluingFamily`: turns a global segment `(0, gL.dL.glued) → (1, gR.dR.glued)`
   into a `TripleGluingFamily`, proving `M_zero` and `M_one` from `Λ_glued` and `D.hSupp₁/₂/₃`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (floerCut_one_of_two_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
  (TrivOpData VertexInTriv localEdgeFamily includeData_eq_of_path_map)
open scoped unitInterval

section SegmentDef

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- A continuous triple-gluing segment joining `(s₀, m₀)` to `(s₁, m₁)` along `α : I → I`. -/
structure TripleSegmentData (D : SmoothTripleData T p q r s k δ) (L₁ L₂ L'₂ L'₁ : ℝ)
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (s₀ s₁ : unitInterval) (m₀ m₁ : FloerModelledDatum T p s k δ) : Type 1 where
  α : unitInterval → unitInterval
  continuous_α : Continuous α
  α_zero : α 0 = s₀
  α_one : α 1 = s₁
  W : Type
  Y : Type
  [instW : NormedAddCommGroup W]
  [instSW : NormedSpace ℝ W]
  [instY : NormedAddCommGroup Y]
  [instSY : NormedSpace ℝ Y]
  [completeW : CompleteSpace W]
  [completeY : CompleteSpace Y]
  entry : m₀.W ≃L[ℝ] W
  exit : m₀.Y ≃L[ℝ] Y
  entry' : m₁.W ≃L[ℝ] W
  exit' : m₁.Y ≃L[ℝ] Y
  conj : Conjugation m₀.op entry exit
  conj' : Conjugation m₁.op entry' exit'
  path : Path (⟨conjugated m₀.op entry exit, conj.fredholm⟩ : Locus W Y)
    (⟨conjugated m₁.op entry' exit', conj'.fredholm⟩ : Locus W Y)
  family : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' (fun t => (path t).1)
  weight_const : ∀ τ : unitInterval, family.weight τ = δ
  stage_path : ∀ τ : unitInterval,
    (family.stage τ).path = (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).path
  stage_map : ∀ τ : unitInterval,
    (family.stage τ).map = (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).map
  M : unitInterval → (Aux D.n →L[ℝ] Y)
  continuous_M : Continuous M
  M_rep : ∀ (τ : unitInterval) (a₁ : Aux D.C₁.n) (a₂ : Aux D.C₂.n) (a₃ : Aux D.C₃.n)
    (η₁ η₂ η₃ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₁.tgt.rel (D.C₁.L a₁) η₁ → D.m₂.tgt.rel (D.C₂.L a₂) η₂ → D.m₃.tgt.rel (D.C₃.L a₃) η₃ →
    letI := family.normedYs τ
    letI := family.spaceYs τ
    ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      (family.tgt τ).rel (family.Ψ τ (M τ (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃))))) η ∧
      AEEqOnPlane η (fun y =>
        η₁ (y - !₂[0, (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1).1]) +
        η₂ (y - !₂[0, (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1).2.1]) +
        η₃ (y - !₂[0, (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1).2.2]))
  G : unitInterval → (D.K →L[ℝ] Aux D.n × W)
  continuous_G : Continuous G
  G_aux : ∀ (τ : unitInterval) (x : D.K),
    (G τ x).1 = tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (x.1.1.1, (x.2.1.1.1, x.2.2.1.1))
  G_rep : ∀ (τ : unitInterval) (x : D.K) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
    D.m₁.src.rel x.1.1.2 ξ₁ → D.m₂.src.rel x.2.1.1.2 ξ₂ → D.m₃.src.rel x.2.2.1.2 ξ₃ →
    letI := family.normedWs τ
    letI := family.spaceWs τ
    ∃ ξ : PlaneCoord → T.E, (family.src τ).rel (family.Φ τ (G τ x).2) ξ ∧
      AEEqOnPlane ξ (triplePreglueRep (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1) ξ₁ ξ₂ ξ₃)
  inner : unitInterval → (W →L[ℝ] W →L[ℝ] ℝ)
  continuous_inner : Continuous inner
  inner_symm : ∀ τ x z, inner τ x z = inner τ z x
  inner_nonneg : ∀ τ x, 0 ≤ inner τ x x
  inner_pos : ∀ τ x, inner τ x x = 0 ↔ x = 0
  inner_l2 : ∀ (τ : unitInterval) (x z : W) (ξ ζ : PlaneCoord → T.E),
    letI := family.normedWs τ
    letI := family.spaceWs τ
    (family.src τ).rel (family.Φ τ x) ξ → (family.src τ).rel (family.Φ τ z) ζ →
    MeasureTheory.IntegrableOn (fun y : PlaneCoord =>
        (family.stage τ).includeData.1.raw.floerMetric (y 1)
          (floerPoint (family.stage τ).map y) (ξ y) (ζ y)) {y | 0 ≤ y 0 ∧ y 0 < 1} MeasureTheory.volume ∧
      inner τ x z = ∫ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1},
        (family.stage τ).includeData.1.raw.floerMetric (y 1)
          (floerPoint (family.stage τ).map y) (ξ y) (ζ y)

attribute [instance] TripleSegmentData.instW TripleSegmentData.instSW TripleSegmentData.instY
  TripleSegmentData.instSY TripleSegmentData.completeW TripleSegmentData.completeY

end SegmentDef

section LocalSegment

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Construct a `TripleSegmentData` inside a single `FloerGeometricTrivialization g`. -/
def TripleSegmentData.ofLocal (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (td : TrivOpData
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)) V g)
    {s₀ s₁ : unitInterval} {m₀ m₁ : FloerModelledDatum T p s k δ}
    {hm₀V : m₀.stage.includeData ∈ V} {hm₁V : m₁.stage.includeData ∈ V}
    (vm₀ : VertexInTriv td m₀ hm₀V) (vm₁ : VertexInTriv td m₁ hm₁V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hα0 : α 0 = s₀) (hα1 : α 1 = s₁)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V)
    (h0p : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ s₀.1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ s₀.1)).path = m₀.stage.path)
    (h0m : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ s₀.1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ s₀.1)).map = m₀.stage.map)
    (h1p : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ s₁.1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ s₁.1)).path = m₁.stage.path)
    (h1m : (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ s₁.1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ s₁.1)).map = m₁.stage.map) :
    TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₁ m₀ m₁ := by
  set R := tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let γ : unitInterval → FloerStage T p s k δ R := fun τ => tripleStage D (c (α τ).1) (hc (α τ).1)
  have hγ_cont : @Continuous unitInterval (FloerStage T p s k δ R) inferInstance
      (FloerStage.standard T p s k δ R) γ := by
    letI := FloerStage.standard T p s k δ R
    exact (continuous_tripleStage D hL₁ hL₂ hL'₂ hL'₁).comp (continuous_subtype_val.comp hα)
  have h0p' : (γ 0).path = m₀.stage.path := by dsimp only [γ]; rw [hα0]; exact h0p
  have h0m' : (γ 0).map = m₀.stage.map := by dsimp only [γ]; rw [hα0]; exact h0m
  have h1p' : (γ 1).path = m₁.stage.path := by dsimp only [γ]; rw [hα1]; exact h1p
  have h1m' : (γ 1).map = m₁.stage.map := by dsimp only [γ]; rw [hα1]; exact h1m
  let fam := localEdgeFamily td vm₀ vm₁ γ hγ_cont hγV h0p' h0m' h1p' h1m'
  have hβ_cont : @Continuous unitInterval V inferInstance
      (@instTopologicalSpaceSubtype _ _ (FloerOperatorTopology T p s k δ))
      (fun τ => ⟨(γ τ).includeData, hγV τ⟩) := by
    letI : TopologicalSpace (FloerStage T p s k δ R) := FloerStage.standard T p s k δ R
    letI : TopologicalSpace (FloerParameterFiber T p s k δ) := FloerOperatorTopology T p s k δ
    exact (FloerStage.continuous_includeData.comp hγ_cont).subtype_mk hγV
  let p_loc : Path (⟨conjugated m₀.op vm₀.entry vm₀.exit, vm₀.conj.fredholm⟩ : Locus g.W g.Y)
      (⟨conjugated m₁.op vm₁.entry vm₁.exit, vm₁.conj.fredholm⟩ : Locus g.W g.Y) :=
    { toFun := fun τ => td.pullLocus ⟨(γ τ).includeData, hγV τ⟩
      continuous_toFun := by
        letI : TopologicalSpace (FloerParameterFiber T p s k δ) := FloerOperatorTopology T p s k δ
        exact td.continuous_pullLocus.comp hβ_cont
      source' := by
        apply Subtype.ext
        dsimp only
        have heq : (⟨(γ 0).includeData, hγV 0⟩ : V) = ⟨m₀.stage.includeData, hm₀V⟩ :=
          Subtype.ext (includeData_eq_of_path_map (γ 0) m₀.stage h0p' h0m')
        rw [heq]; exact vm₀.pull_eq
      target' := by
        apply Subtype.ext
        dsimp only
        have heq : (⟨(γ 1).includeData, hγV 1⟩ : V) = ⟨m₁.stage.includeData, hm₁V⟩ :=
          Subtype.ext (includeData_eq_of_path_map (γ 1) m₁.stage h1p' h1m')
        rw [heq]; exact vm₁.pull_eq }
  have hM_ex := exists_localM D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV
  let M := Classical.choose hM_ex
  have hM := Classical.choose_spec hM_ex
  have hG_ex := exists_localG D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV
  let G := Classical.choose hG_ex
  have hG := Classical.choose_spec hG_ex
  have hI_ex := exists_localInner D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV
  let inner := Classical.choose hI_ex
  have hI := Classical.choose_spec hI_ex
  exact
    { α := α
      continuous_α := hα
      α_zero := hα0
      α_one := hα1
      W := g.W
      Y := g.Y
      entry := vm₀.entry
      exit := vm₀.exit
      entry' := vm₁.entry
      exit' := vm₁.exit
      conj := vm₀.conj
      conj' := vm₁.conj
      path := p_loc
      family := fam
      weight_const := fun _ => rfl
      stage_path := fun _ => rfl
      stage_map := fun _ => rfl
      M := M
      continuous_M := hM.1
      M_rep := hM.2
      G := G
      continuous_G := hG.1
      G_aux := hG.2.1
      G_rep := hG.2.2
      inner := inner
      continuous_inner := hI.1
      inner_symm := hI.2.1
      inner_nonneg := hI.2.2.1
      inner_pos := hI.2.2.2.1
      inner_l2 := hI.2.2.2.2 }

end LocalSegment

section ConcatSegment

open MeasureTheory

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

theorem isClassRealization_rel_injective {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : Type} [AddCommGroup α] [Module ℝ α] {rel : W → α → Prop} {S : Set α} {N : α → ℝ}
    (hR : IsClassRealization W rel S N) (w₁ w₂ : W) (f : α) (h₁ : rel w₁ f) (h₂ : rel w₂ f) :
    w₁ = w₂ := by
  have hsub : rel (w₁ - w₂) (0 : α) := by
    have hw : w₁ - w₂ = w₁ + (-1 : ℝ) • w₂ := by
      rw [sub_eq_add_neg, neg_one_smul]
    have hf : (0 : α) = f + (-1 : ℝ) • f := by
      rw [neg_one_smul, add_neg_cancel]
    rw [hw, hf]
    exact hR.rel_add _ _ _ _ h₁ (hR.rel_smul (-1) _ _ h₂)
  have hzero : rel (0 : W) (0 : α) := by
    simpa only [zero_smul] using hR.rel_smul (0 : ℝ) w₁ f h₁
  have hn : ‖w₁ - w₂‖ = 0 := by
    rw [hR.norm_rep _ _ hsub, ← hR.norm_rep _ _ hzero, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 hn)

private def castFamily {m₀ m₁ : FloerModelledDatum T p s k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₀.W ≃L[ℝ] W} {exit : m₀.Y ≃L[ℝ] Y} {entry' : m₁.W ≃L[ℝ] W} {exit' : m₁.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₁) :
    FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₂ :=
  hP ▸ F

private lemma family_weight_cast {m₀ m₁ : FloerModelledDatum T p s k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₀.W ≃L[ℝ] W} {exit : m₀.Y ≃L[ℝ] Y} {entry' : m₁.W ≃L[ℝ] W} {exit' : m₁.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    (castFamily hP F).weight τ = F.weight τ := by
  subst hP; rfl

private lemma family_stage_path_cast {m₀ m₁ : FloerModelledDatum T p s k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₀.W ≃L[ℝ] W} {exit : m₀.Y ≃L[ℝ] Y} {entry' : m₁.W ≃L[ℝ] W} {exit' : m₁.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    ((castFamily hP F).stage τ).path = (F.stage τ).path := by
  subst hP; rfl

private lemma family_stage_map_cast {m₀ m₁ : FloerModelledDatum T p s k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₀.W ≃L[ℝ] W} {exit : m₀.Y ≃L[ℝ] Y} {entry' : m₁.W ≃L[ℝ] W} {exit' : m₁.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    ((castFamily hP F).stage τ).map = (F.stage τ).map := by
  subst hP; rfl

private lemma family_srcTransport_cast {m₀ m₁ : FloerModelledDatum T p s k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₀.W ≃L[ℝ] W} {exit : m₀.Y ≃L[ℝ] Y} {entry' : m₁.W ≃L[ℝ] W} {exit' : m₁.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    (castFamily hP F).srcTransport τ = F.srcTransport τ := by
  subst hP; rfl

private lemma family_tgtTransport_cast {m₀ m₁ : FloerModelledDatum T p s k δ}
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {entry : m₀.W ≃L[ℝ] W} {exit : m₀.Y ≃L[ℝ] Y} {entry' : m₁.W ≃L[ℝ] W} {exit' : m₁.Y ≃L[ℝ] Y}
    {P₁ P₂ : unitInterval → (W →L[ℝ] Y)} (hP : P₁ = P₂)
    (F : FloerDataFamily m₀ m₁ W Y entry exit entry' exit' P₁) (τ : unitInterval) :
    (castFamily hP F).tgtTransport τ = F.tgtTransport τ := by
  subst hP; rfl

private lemma stage_path_eq_of_dite {δ₁ δ₂ : ℝ} (h : δ₁ = δ₂) {R : ℕ}
    (st : FloerStage T p s k δ₁ R) :
    (h ▸ st : FloerStage T p s k δ₂ R).path = st.path := by subst h; rfl

private lemma stage_map_eq_of_dite {δ₁ δ₂ : ℝ} (h : δ₁ = δ₂) {R : ℕ}
    (st : FloerStage T p s k δ₁ R) :
    (h ▸ st : FloerStage T p s k δ₂ R).map = st.map := by subst h; rfl

private lemma floerMetric_congr_stage {δ₁ δ₂ : ℝ} {R₁ R₂ : ℕ}
    (s₁ : FloerStage T p s k δ₁ R₁) (s₂ : FloerStage T p s k δ₂ R₂)
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) (y : PlaneCoord) (v w : T.E) :
    s₁.includeData.1.raw.floerMetric (y 1) (floerPoint s₁.map y) v w =
      s₂.includeData.1.raw.floerMetric (y 1) (floerPoint s₂.map y) v w := by
  cases s₁; cases s₂; dsimp only at hp hm; subst hp; subst hm; rfl

private def conjBilin {W₁ W₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] (e : W₁ →L[ℝ] W₂) :
    (W₂ →L[ℝ] W₂ →L[ℝ] ℝ) →L[ℝ] (W₁ →L[ℝ] W₁ →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun (B : W₂ →L[ℝ] W₂ →L[ℝ] ℝ) => B.bilinearComp e e
      map_add' := fun B₁ B₂ => by ext x z; simp
      map_smul' := fun r B => by ext x z; simp }
    (‖e‖ * ‖e‖)
    (fun B => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      change ‖B (e x) (e z)‖ ≤ ‖e‖ * ‖e‖ * ‖B‖ * ‖x‖ * ‖z‖
      calc ‖B (e x) (e z)‖ ≤ ‖B (e x)‖ * ‖e z‖ := (B (e x)).le_opNorm (e z)
        _ ≤ (‖B‖ * ‖e x‖) * (‖e‖ * ‖z‖) :=
            mul_le_mul (B.le_opNorm (e x)) (e.le_opNorm z) (norm_nonneg _) (by positivity)
        _ ≤ (‖B‖ * (‖e‖ * ‖x‖)) * (‖e‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (e.le_opNorm x) (norm_nonneg B)) (by positivity)
        _ = ‖e‖ * ‖e‖ * ‖B‖ * ‖x‖ * ‖z‖ := by ring)

private lemma path_trans_val_seg {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b c : Locus W Y} (p₁ : Path a b) (p₂ : Path b c) (t : unitInterval) :
    (p₁.trans p₂ t).val =
      if (t : ℝ) ≤ 1 / 2 then (p₁ (clampLeft t)).val else (p₂ (clampRight t)).val := by
  rw [Path.trans_apply]
  split_ifs with h
  · congr 2; apply Subtype.ext
    change 2 * (t : ℝ) = min (2 * (t : ℝ)) 1
    exact (min_eq_left (by linarith)).symm
  · congr 2; apply Subtype.ext
    change 2 * (t : ℝ) - 1 = max (2 * (t : ℝ) - 1) 0
    exact (max_eq_left (by linarith)).symm

private theorem family_src_rel_transfer_left {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    {W₁ Y₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    {entry₁ : m₀.W ≃L[ℝ] W₁} {exit₁ : m₀.Y ≃L[ℝ] Y₁}
    {entry₁' : m₁.W ≃L[ℝ] W₁} {exit₁' : m₁.Y ≃L[ℝ] Y₁}
    {entry'' : m₂.W ≃L[ℝ] W₁} {exit'' : m₂.Y ≃L[ℝ] Y₁}
    {P₁ : unitInterval → (W₁ →L[ℝ] Y₁)} {P : unitInterval → (W₁ →L[ℝ] Y₁)}
    (F₁ : FloerDataFamily m₀ m₁ W₁ Y₁ entry₁ exit₁ entry₁' exit₁' P₁)
    (F : FloerDataFamily m₀ m₂ W₁ Y₁ entry₁ exit₁ entry'' exit'' P)
    (τ : unitInterval)
    (htr : F.srcTransport τ = F₁.srcTransport (clampLeft τ))
    (w : W₁) (ξ : PlaneCoord → T.E) :
    letI := F.normedWs τ; letI := F.spaceWs τ
    letI := F₁.normedWs (clampLeft τ); letI := F₁.spaceWs (clampLeft τ)
    (F.src τ).rel (F.Φ τ w) ξ ↔ (F₁.src (clampLeft τ)).rel (F₁.Φ (clampLeft τ) w) ξ := by
  letI := F.normedWs 0; letI := F.spaceWs 0
  letI := F.normedWs τ; letI := F.spaceWs τ
  letI := F₁.normedWs 0; letI := F₁.spaceWs 0
  letI := F₁.normedWs (clampLeft τ); letI := F₁.spaceWs (clampLeft τ)
  obtain ⟨ξ₀, hξ₀⟩ := m₀.src.isRealization.exists_rep (entry₁.symm w)
  have h0_fam : (F.src 0).rel (F.Φ 0 w) ξ₀ := by
    have := F.entry_rep (entry₁.symm w) ξ₀ hξ₀
    rwa [entry₁.apply_symm_apply] at this
  have h0_1 : (F₁.src 0).rel (F₁.Φ 0 w) ξ₀ := by
    have := F₁.entry_rep (entry₁.symm w) ξ₀ hξ₀
    rwa [entry₁.apply_symm_apply] at this
  have ht_fam := F.src_rep τ w ξ₀ h0_fam
  have ht_1 := F₁.src_rep (clampLeft τ) w ξ₀ h0_1
  rw [htr] at ht_fam
  constructor
  · intro h; exact sourceModel_rel_of_ae (F₁.src (clampLeft τ)) ht_1
      (sourceModel_rel_ae_eq (F.src τ) ht_fam h)
  · intro h; exact sourceModel_rel_of_ae (F.src τ) ht_fam
      (sourceModel_rel_ae_eq (F₁.src (clampLeft τ)) ht_1 h)

private theorem family_src_rel_transfer_right {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {entry₁ : m₀.W ≃L[ℝ] W₁} {exit₁ : m₀.Y ≃L[ℝ] Y₁}
    {entry₁' : m₁.W ≃L[ℝ] W₁} {exit₁' : m₁.Y ≃L[ℝ] Y₁}
    {entry₂ : m₁.W ≃L[ℝ] W₂} {exit₂ : m₁.Y ≃L[ℝ] Y₂}
    {entry₂' : m₂.W ≃L[ℝ] W₂} {exit₂' : m₂.Y ≃L[ℝ] Y₂}
    {entry'' : m₂.W ≃L[ℝ] W₁} {exit'' : m₂.Y ≃L[ℝ] Y₁}
    {P₁ : unitInterval → (W₁ →L[ℝ] Y₁)} {P₂ : unitInterval → (W₂ →L[ℝ] Y₂)}
    {P : unitInterval → (W₁ →L[ℝ] Y₁)}
    (F₁ : FloerDataFamily m₀ m₁ W₁ Y₁ entry₁ exit₁ entry₁' exit₁' P₁)
    (F₂ : FloerDataFamily m₁ m₂ W₂ Y₂ entry₂ exit₂ entry₂' exit₂' P₂)
    (F : FloerDataFamily m₀ m₂ W₁ Y₁ entry₁ exit₁ entry'' exit'' P)
    (τ : unitInterval)
    (htr : ∀ y, F.srcTransport τ y = (F₁.srcTransport 1 y).trans (F₂.srcTransport (clampRight τ) y))
    (w : W₁) (ξ : PlaneCoord → T.E) :
    letI := F.normedWs τ; letI := F.spaceWs τ
    letI := F₂.normedWs (clampRight τ); letI := F₂.spaceWs (clampRight τ)
    (F.src τ).rel (F.Φ τ w) ξ ↔
      (F₂.src (clampRight τ)).rel (F₂.Φ (clampRight τ) ((entry₂.symm.trans entry₁').symm w)) ξ := by
  letI := F.normedWs 0; letI := F.spaceWs 0
  letI := F.normedWs τ; letI := F.spaceWs τ
  letI := F₁.normedWs 0; letI := F₁.spaceWs 0
  letI := F₁.normedWs 1; letI := F₁.spaceWs 1
  letI := F₂.normedWs 0; letI := F₂.spaceWs 0
  letI := F₂.normedWs (clampRight τ); letI := F₂.spaceWs (clampRight τ)
  obtain ⟨ξ₀, hξ₀⟩ := m₀.src.isRealization.exists_rep (entry₁.symm w)
  have h0_fam : (F.src 0).rel (F.Φ 0 w) ξ₀ := by
    have := F.entry_rep (entry₁.symm w) ξ₀ hξ₀
    rwa [entry₁.apply_symm_apply] at this
  have h0_1 : (F₁.src 0).rel (F₁.Φ 0 w) ξ₀ := by
    have := F₁.entry_rep (entry₁.symm w) ξ₀ hξ₀
    rwa [entry₁.apply_symm_apply] at this
  have h1_tr := F₁.src_rep 1 w ξ₀ h0_1
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep (entry₁'.symm w)
  have h1_mid : (F₁.src 1).rel (F₁.Φ 1 w) ξ₁ := by
    have := F₁.entry_rep' (entry₁'.symm w) ξ₁ hξ₁
    rwa [entry₁'.apply_symm_apply] at this
  have hae_mid := sourceModel_rel_ae_eq (F₁.src 1) h1_tr h1_mid
  have h2_0 : (F₂.src 0).rel (F₂.Φ 0 ((entry₂.symm.trans entry₁').symm w)) ξ₁ := by
    have := F₂.entry_rep (entry₁'.symm w) ξ₁ hξ₁
    have hew : entry₂ (entry₁'.symm w) = (entry₂.symm.trans entry₁').symm w := by
      simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm]
    rwa [hew] at this
  have ht_2 := F₂.src_rep (clampRight τ) ((entry₂.symm.trans entry₁').symm w) ξ₁ h2_0
  have ht_fam := F.src_rep τ w ξ₀ h0_fam
  have ht_fam' : (F.src τ).rel (F.Φ τ w) (fun y => F₂.srcTransport (clampRight τ) y (ξ₁ y)) := by
    refine sourceModel_rel_of_ae (F.src τ) ht_fam ?_
    filter_upwards [hae_mid] with y hy
    rw [htr y]
    change F₂.srcTransport (clampRight τ) y (F₁.srcTransport 1 y (ξ₀ y)) = _
    rw [hy]
  constructor
  · intro h; exact sourceModel_rel_of_ae (F₂.src (clampRight τ)) ht_2
      (sourceModel_rel_ae_eq (F.src τ) ht_fam' h)
  · intro h; exact sourceModel_rel_of_ae (F.src τ) ht_fam'
      (sourceModel_rel_ae_eq (F₂.src (clampRight τ)) ht_2 h)

private theorem family_tgt_rel_transfer_left {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    {W₁ Y₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    {entry₁ : m₀.W ≃L[ℝ] W₁} {exit₁ : m₀.Y ≃L[ℝ] Y₁}
    {entry₁' : m₁.W ≃L[ℝ] W₁} {exit₁' : m₁.Y ≃L[ℝ] Y₁}
    {entry'' : m₂.W ≃L[ℝ] W₁} {exit'' : m₂.Y ≃L[ℝ] Y₁}
    {P₁ : unitInterval → (W₁ →L[ℝ] Y₁)} {P : unitInterval → (W₁ →L[ℝ] Y₁)}
    (F₁ : FloerDataFamily m₀ m₁ W₁ Y₁ entry₁ exit₁ entry₁' exit₁' P₁)
    (F : FloerDataFamily m₀ m₂ W₁ Y₁ entry₁ exit₁ entry'' exit'' P)
    (τ : unitInterval)
    (htr : F.tgtTransport τ = F₁.tgtTransport (clampLeft τ))
    (w : Y₁) (η : PlaneCoord → PlaneCoord →L[ℝ] T.E) :
    letI := F.normedYs τ; letI := F.spaceYs τ
    letI := F₁.normedYs (clampLeft τ); letI := F₁.spaceYs (clampLeft τ)
    (F.tgt τ).rel (F.Ψ τ w) η ↔ (F₁.tgt (clampLeft τ)).rel (F₁.Ψ (clampLeft τ) w) η := by
  letI := F.normedYs 0; letI := F.spaceYs 0
  letI := F.normedYs τ; letI := F.spaceYs τ
  letI := F₁.normedYs 0; letI := F₁.spaceYs 0
  letI := F₁.normedYs (clampLeft τ); letI := F₁.spaceYs (clampLeft τ)
  obtain ⟨η₀, hη₀⟩ := m₀.tgt.isRealization.exists_rep (exit₁.symm w)
  have h0_fam : (F.tgt 0).rel (F.Ψ 0 w) η₀ := by
    have := F.exit_rep (exit₁.symm w) η₀ hη₀
    rwa [exit₁.apply_symm_apply] at this
  have h0_1 : (F₁.tgt 0).rel (F₁.Ψ 0 w) η₀ := by
    have := F₁.exit_rep (exit₁.symm w) η₀ hη₀
    rwa [exit₁.apply_symm_apply] at this
  have ht_fam := F.tgt_rep τ w η₀ h0_fam
  have ht_1 := F₁.tgt_rep (clampLeft τ) w η₀ h0_1
  rw [htr] at ht_fam
  constructor
  · intro h; exact targetModel_rel_of_ae (F₁.tgt (clampLeft τ)) ht_1
      (targetModel_rel_ae_eq (F.tgt τ) ht_fam h)
  · intro h; exact targetModel_rel_of_ae (F.tgt τ) ht_fam
      (targetModel_rel_ae_eq (F₁.tgt (clampLeft τ)) ht_1 h)

private theorem family_tgt_rel_transfer_right {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    {entry₁ : m₀.W ≃L[ℝ] W₁} {exit₁ : m₀.Y ≃L[ℝ] Y₁}
    {entry₁' : m₁.W ≃L[ℝ] W₁} {exit₁' : m₁.Y ≃L[ℝ] Y₁}
    {entry₂ : m₁.W ≃L[ℝ] W₂} {exit₂ : m₁.Y ≃L[ℝ] Y₂}
    {entry₂' : m₂.W ≃L[ℝ] W₂} {exit₂' : m₂.Y ≃L[ℝ] Y₂}
    {entry'' : m₂.W ≃L[ℝ] W₁} {exit'' : m₂.Y ≃L[ℝ] Y₁}
    {P₁ : unitInterval → (W₁ →L[ℝ] Y₁)} {P₂ : unitInterval → (W₂ →L[ℝ] Y₂)}
    {P : unitInterval → (W₁ →L[ℝ] Y₁)}
    (F₁ : FloerDataFamily m₀ m₁ W₁ Y₁ entry₁ exit₁ entry₁' exit₁' P₁)
    (F₂ : FloerDataFamily m₁ m₂ W₂ Y₂ entry₂ exit₂ entry₂' exit₂' P₂)
    (F : FloerDataFamily m₀ m₂ W₁ Y₁ entry₁ exit₁ entry'' exit'' P)
    (τ : unitInterval)
    (htr : ∀ y, F.tgtTransport τ y = (F₁.tgtTransport 1 y).trans (F₂.tgtTransport (clampRight τ) y))
    (w : Y₁) (η : PlaneCoord → PlaneCoord →L[ℝ] T.E) :
    letI := F.normedYs τ; letI := F.spaceYs τ
    letI := F₂.normedYs (clampRight τ); letI := F₂.spaceYs (clampRight τ)
    (F.tgt τ).rel (F.Ψ τ w) η ↔
      (F₂.tgt (clampRight τ)).rel (F₂.Ψ (clampRight τ) ((exit₂.symm.trans exit₁').symm w)) η := by
  letI := F.normedYs 0; letI := F.spaceYs 0
  letI := F.normedYs τ; letI := F.spaceYs τ
  letI := F₁.normedYs 0; letI := F₁.spaceYs 0
  letI := F₁.normedYs 1; letI := F₁.spaceYs 1
  letI := F₂.normedYs 0; letI := F₂.spaceYs 0
  letI := F₂.normedYs (clampRight τ); letI := F₂.spaceYs (clampRight τ)
  obtain ⟨η₀, hη₀⟩ := m₀.tgt.isRealization.exists_rep (exit₁.symm w)
  have h0_fam : (F.tgt 0).rel (F.Ψ 0 w) η₀ := by
    have := F.exit_rep (exit₁.symm w) η₀ hη₀
    rwa [exit₁.apply_symm_apply] at this
  have h0_1 : (F₁.tgt 0).rel (F₁.Ψ 0 w) η₀ := by
    have := F₁.exit_rep (exit₁.symm w) η₀ hη₀
    rwa [exit₁.apply_symm_apply] at this
  have h1_tr := F₁.tgt_rep 1 w η₀ h0_1
  obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (exit₁'.symm w)
  have h1_mid : (F₁.tgt 1).rel (F₁.Ψ 1 w) η₁ := by
    have := F₁.exit_rep' (exit₁'.symm w) η₁ hη₁
    rwa [exit₁'.apply_symm_apply] at this
  have hae_mid := targetModel_rel_ae_eq (F₁.tgt 1) h1_tr h1_mid
  have h2_0 : (F₂.tgt 0).rel (F₂.Ψ 0 ((exit₂.symm.trans exit₁').symm w)) η₁ := by
    have := F₂.exit_rep (exit₁'.symm w) η₁ hη₁
    have hey : exit₂ (exit₁'.symm w) = (exit₂.symm.trans exit₁').symm w := by
      simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm]
    rwa [hey] at this
  have ht_2 := F₂.tgt_rep (clampRight τ) ((exit₂.symm.trans exit₁').symm w) η₁ h2_0
  have ht_fam := F.tgt_rep τ w η₀ h0_fam
  have ht_fam' : (F.tgt τ).rel (F.Ψ τ w)
      (fun y => (F₂.tgtTransport (clampRight τ) y).toContinuousLinearMap.comp (η₁ y)) := by
    refine targetModel_rel_of_ae (F.tgt τ) ht_fam ?_
    filter_upwards [hae_mid] with y hy
    ext v
    rw [htr y]
    have hyv : F₁.tgtTransport 1 y (η₀ y v) = η₁ y v := congrArg (fun L => L v) hy
    change F₂.tgtTransport (clampRight τ) y (F₁.tgtTransport 1 y (η₀ y v)) = _
    rw [hyv]; rfl
  constructor
  · intro h; exact targetModel_rel_of_ae (F₂.tgt (clampRight τ)) ht_2
      (targetModel_rel_ae_eq (F.tgt τ) ht_fam' h)
  · intro h; exact targetModel_rel_of_ae (F.tgt τ) ht_fam'
      (targetModel_rel_ae_eq (F₂.tgt (clampRight τ)) ht_2 h)

private theorem concat_M_mid {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    {s₀ s₁ s₂ : unitInterval} {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    (S₁ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₁ m₀ m₁)
    (S₂ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₁ s₂ m₁ m₂) :
    S₁.M 1 =
      ContinuousLinearMap.compL ℝ (Aux D.n) S₂.Y S₁.Y
        (S₂.exit.symm.trans S₁.exit').toContinuousLinearMap (S₂.M 0) := by
  letI := S₁.family.normedYs 1; letI := S₁.family.spaceYs 1
  letI := S₂.family.normedYs 0; letI := S₂.family.spaceYs 0
  ext a
  obtain ⟨⟨a₁, a₂, a₃⟩, rfl⟩ := (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n).surjective a
  obtain ⟨η₁, hη₁⟩ := D.m₁.tgt.isRealization.exists_rep (D.C₁.L a₁)
  obtain ⟨η₂, hη₂⟩ := D.m₂.tgt.isRealization.exists_rep (D.C₂.L a₂)
  obtain ⟨η₃, hη₃⟩ := D.m₃.tgt.isRealization.exists_rep (D.C₃.L a₃)
  obtain ⟨η_1, hrel_1, hae_1⟩ := S₁.M_rep 1 a₁ a₂ a₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
  obtain ⟨η_2, hrel_2, hae_2⟩ := S₂.M_rep 0 a₁ a₂ a₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
  let a' : Aux D.n := tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃))
  let y₁ : m₁.Y := S₁.exit'.symm (S₁.M 1 a')
  let y₂ : m₁.Y := S₂.exit.symm (S₂.M 0 a')
  obtain ⟨ζ₁, hζ₁⟩ := m₁.tgt.isRealization.exists_rep y₁
  obtain ⟨ζ₂, hζ₂⟩ := m₁.tgt.isRealization.exists_rep y₂
  have hζ₁' : (S₁.family.tgt 1).rel (S₁.family.Ψ 1 (S₁.M 1 a')) ζ₁ := by
    have := S₁.family.exit_rep' y₁ ζ₁ hζ₁; rwa [S₁.exit'.apply_symm_apply] at this
  have hζ₂' : (S₂.family.tgt 0).rel (S₂.family.Ψ 0 (S₂.M 0 a')) ζ₂ := by
    have := S₂.family.exit_rep y₂ ζ₂ hζ₂; rwa [S₂.exit.apply_symm_apply] at this
  have hae_ζ : AEEqOnPlane ζ₁ ζ₂ := by
    have h1 := targetModel_rel_ae_eq (S₁.family.tgt 1) hζ₁' hrel_1
    have h2 := targetModel_rel_ae_eq (S₂.family.tgt 0) hζ₂' hrel_2
    rw [S₁.α_one] at hae_1; rw [S₂.α_zero] at hae_2
    filter_upwards [h1, hae_1, h2, hae_2] with y hy1 hy1' hy2 hy2'
    exact (hy1.trans hy1').trans (hy2.trans hy2').symm
  have hy_eq : y₁ = y₂ :=
    isClassRealization_rel_injective m₁.tgt.isRealization y₁ y₂ ζ₂
      (targetModel_rel_of_ae m₁.tgt hζ₁ hae_ζ) hζ₂
  change S₁.M 1 a' = S₁.exit' (S₂.exit.symm (S₂.M 0 a'))
  rw [← S₁.exit'.apply_symm_apply (S₁.M 1 a')]
  exact congrArg S₁.exit' hy_eq

private theorem concat_G_mid {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    {s₀ s₁ s₂ : unitInterval} {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    (S₁ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₁ m₀ m₁)
    (S₂ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₁ s₂ m₁ m₂) :
    S₁.G 1 =
      ContinuousLinearMap.compL ℝ D.K (Aux D.n × S₂.W) (Aux D.n × S₁.W)
        ((ContinuousLinearMap.id ℝ (Aux D.n)).prodMap
          (S₂.entry.symm.trans S₁.entry').toContinuousLinearMap) (S₂.G 0) := by
  letI := S₁.family.normedWs 1; letI := S₁.family.spaceWs 1
  letI := S₂.family.normedWs 0; letI := S₂.family.spaceWs 0
  apply ContinuousLinearMap.ext
  intro x
  apply Prod.ext
  · change (S₁.G 1 x).1 = (S₂.G 0 x).1
    rw [S₁.G_aux 1 x, S₂.G_aux 0 x]
  · obtain ⟨ξ₁, hξ₁⟩ := D.m₁.src.isRealization.exists_rep x.1.1.2
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep x.2.1.1.2
    obtain ⟨ξ₃, hξ₃⟩ := D.m₃.src.isRealization.exists_rep x.2.2.1.2
    obtain ⟨ξ_1, hrel_1, hae_1⟩ := S₁.G_rep 1 x ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃
    obtain ⟨ξ_2, hrel_2, hae_2⟩ := S₂.G_rep 0 x ξ₁ ξ₂ ξ₃ hξ₁ hξ₂ hξ₃
    let w₁ : m₁.W := S₁.entry'.symm (S₁.G 1 x).2
    let w₂ : m₁.W := S₂.entry.symm (S₂.G 0 x).2
    obtain ⟨ζ₁, hζ₁⟩ := m₁.src.isRealization.exists_rep w₁
    obtain ⟨ζ₂, hζ₂⟩ := m₁.src.isRealization.exists_rep w₂
    have hζ₁' : (S₁.family.src 1).rel (S₁.family.Φ 1 (S₁.G 1 x).2) ζ₁ := by
      have := S₁.family.entry_rep' w₁ ζ₁ hζ₁; rwa [S₁.entry'.apply_symm_apply] at this
    have hζ₂' : (S₂.family.src 0).rel (S₂.family.Φ 0 (S₂.G 0 x).2) ζ₂ := by
      have := S₂.family.entry_rep w₂ ζ₂ hζ₂; rwa [S₂.entry.apply_symm_apply] at this
    have hae_ζ : AEEqOnPlane ζ₁ ζ₂ := by
      have h1 := sourceModel_rel_ae_eq (S₁.family.src 1) hζ₁' hrel_1
      have h2 := sourceModel_rel_ae_eq (S₂.family.src 0) hζ₂' hrel_2
      rw [S₁.α_one] at hae_1; rw [S₂.α_zero] at hae_2
      filter_upwards [h1, hae_1, h2, hae_2] with y hy1 hy1' hy2 hy2'
      exact (hy1.trans hy1').trans (hy2.trans hy2').symm
    have hw_eq : w₁ = w₂ :=
      isClassRealization_rel_injective m₁.src.isRealization w₁ w₂ ζ₂
        (sourceModel_rel_of_ae m₁.src hζ₁ hae_ζ) hζ₂
    change (S₁.G 1 x).2 = S₁.entry' (S₂.entry.symm (S₂.G 0 x).2)
    rw [← S₁.entry'.apply_symm_apply (S₁.G 1 x).2]
    exact congrArg S₁.entry' hw_eq

private theorem concat_I_mid {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    {s₀ s₁ s₂ : unitInterval} {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    (S₁ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₁ m₀ m₁)
    (S₂ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₁ s₂ m₁ m₂) :
    S₁.inner 1 =
      conjBilin (S₂.entry.symm.trans S₁.entry').symm.toContinuousLinearMap (S₂.inner 0) := by
  let eW : S₂.W ≃L[ℝ] S₁.W := S₂.entry.symm.trans S₁.entry'
  letI := S₁.family.normedWs 1; letI := S₁.family.spaceWs 1
  letI := S₂.family.normedWs 0; letI := S₂.family.spaceWs 0
  ext x z
  let u₁ : m₁.W := S₁.entry'.symm x
  let u₂ : m₁.W := S₁.entry'.symm z
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep u₁
  obtain ⟨ξ₂, hξ₂⟩ := m₁.src.isRealization.exists_rep u₂
  have h1x : (S₁.family.src 1).rel (S₁.family.Φ 1 x) ξ₁ := by
    have := S₁.family.entry_rep' u₁ ξ₁ hξ₁; rwa [S₁.entry'.apply_symm_apply] at this
  have h1z : (S₁.family.src 1).rel (S₁.family.Φ 1 z) ξ₂ := by
    have := S₁.family.entry_rep' u₂ ξ₂ hξ₂; rwa [S₁.entry'.apply_symm_apply] at this
  have h2x : (S₂.family.src 0).rel (S₂.family.Φ 0 (eW.symm x)) ξ₁ := by
    have := S₂.family.entry_rep u₁ ξ₁ hξ₁
    have hew : S₂.entry u₁ = eW.symm x := by simp [u₁, eW]
    rwa [hew] at this
  have h2z : (S₂.family.src 0).rel (S₂.family.Φ 0 (eW.symm z)) ξ₂ := by
    have := S₂.family.entry_rep u₂ ξ₂ hξ₂
    have hew : S₂.entry u₂ = eW.symm z := by simp [u₂, eW]
    rwa [hew] at this
  change S₁.inner 1 x z = S₂.inner 0 (eW.symm x) (eW.symm z)
  rw [(S₁.inner_l2 1 x z ξ₁ ξ₂ h1x h1z).2, (S₂.inner_l2 0 (eW.symm x) (eW.symm z) ξ₁ ξ₂ h2x h2z).2]
  refine setIntegral_congr_fun
    ((measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const))
    fun y _ => ?_
  exact floerMetric_congr_stage (S₁.family.stage 1) (S₂.family.stage 0)
    (S₁.family.path_one.trans S₂.family.path_zero.symm)
    (S₁.family.map_one.trans S₂.family.map_zero.symm) y (ξ₁ y) (ξ₂ y)

/-- Concatenate two `TripleSegmentData`s `(s₀, m₀) → (s₁, m₁)` and `(s₁, m₁) → (s₂, m₂)`. -/
def TripleSegmentData.concat {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁} {hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂}
    {hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂} {hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁}
    {s₀ s₁ s₂ : unitInterval} {m₀ m₁ m₂ : FloerModelledDatum T p s k δ}
    (S₁ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₁ m₀ m₁)
    (S₂ : TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₁ s₂ m₁ m₂) :
    TripleSegmentData D L₁ L₂ L'₂ L'₁ hL₁ hL₂ hL'₂ hL'₁ s₀ s₂ m₀ m₂ := by
  let eW : S₂.W ≃L[ℝ] S₁.W := S₂.entry.symm.trans S₁.entry'
  let eY : S₂.Y ≃L[ℝ] S₁.Y := S₂.exit.symm.trans S₁.exit'
  let entry'' : m₂.W ≃L[ℝ] S₁.W := S₂.entry'.trans eW
  let exit'' : m₂.Y ≃L[ℝ] S₁.Y := S₂.exit'.trans eY
  let conj'' : Conjugation m₂.op entry'' exit'' := conjOfEquiv m₂.op entry'' exit'' m₂.fredholm
  have hmid : conjLocus eW eY ⟨conjugated m₁.op S₂.entry S₂.exit, S₂.conj.fredholm⟩ =
      ⟨conjugated m₁.op S₁.entry' S₁.exit', S₁.conj'.fredholm⟩ := by
    apply Subtype.ext
    have heW : S₂.entry.trans eW = S₁.entry' := by ext w; simp [eW]
    have heY : S₂.exit.trans eY = S₁.exit' := by ext y; simp [eY]
    change conjugated (conjugated m₁.op S₂.entry S₂.exit) eW eY = conjugated m₁.op S₁.entry' S₁.exit'
    rw [conjugated_trans, heW, heY]
  have hend : conjLocus eW eY ⟨conjugated m₂.op S₂.entry' S₂.exit', S₂.conj'.fredholm⟩ =
      ⟨conjugated m₂.op entry'' exit'', conj''.fredholm⟩ := by
    apply Subtype.ext
    exact conjugated_trans m₂.op S₂.entry' S₂.exit' eW eY
  let path' : Path (⟨conjugated m₀.op S₁.entry S₁.exit, S₁.conj.fredholm⟩ : Locus S₁.W S₁.Y)
      (⟨conjugated m₂.op entry'' exit'', conj''.fredholm⟩ : Locus S₁.W S₁.Y) :=
    S₁.path.trans ((conjPath eW eY S₂.path).cast hmid.symm hend.symm)
  have hpath_eq : (fun t : unitInterval => (path' t).val) =
      fun t : unitInterval =>
        if (t : ℝ) ≤ 1 / 2 then (S₁.path (clampLeft t)).val
        else conjugated (S₂.path (clampRight t)).val eW eY := by
    funext t; exact path_trans_val_seg S₁.path _ t
  let fam_raw := FloerDataFamily.concat S₁.family S₂.family
  let fam : FloerDataFamily m₀ m₂ S₁.W S₁.Y S₁.entry S₁.exit entry'' exit'' (fun t => (path' t).1) :=
    castFamily hpath_eq.symm fam_raw
  have hfam_wt : ∀ τ : unitInterval, fam.weight τ = δ := by
    intro τ
    rw [family_weight_cast hpath_eq.symm fam_raw τ]
    change (if (τ : ℝ) ≤ 1 / 2 then S₁.family.weight (clampLeft τ) else S₂.family.weight (clampRight τ)) = δ
    split_ifs <;> [exact S₁.weight_const _; exact S₂.weight_const _]
  have hfam_stage_left : ∀ (τ : unitInterval), (τ : ℝ) ≤ 1 / 2 →
      (fam.stage τ).path = (S₁.family.stage (clampLeft τ)).path ∧
      (fam.stage τ).map = (S₁.family.stage (clampLeft τ)).map := by
    intro τ hle
    rw [family_stage_path_cast hpath_eq.symm fam_raw τ, family_stage_map_cast hpath_eq.symm fam_raw τ]
    dsimp only [fam_raw, FloerDataFamily.concat]
    rw [dif_pos hle]
    exact ⟨stage_path_eq_of_dite _ _, stage_map_eq_of_dite _ _⟩
  have hfam_stage_right : ∀ (τ : unitInterval), ¬ (τ : ℝ) ≤ 1 / 2 →
      (fam.stage τ).path = (S₂.family.stage (clampRight τ)).path ∧
      (fam.stage τ).map = (S₂.family.stage (clampRight τ)).map := by
    intro τ hgt
    rw [family_stage_path_cast hpath_eq.symm fam_raw τ, family_stage_map_cast hpath_eq.symm fam_raw τ]
    dsimp only [fam_raw, FloerDataFamily.concat]
    rw [dif_neg hgt]
    exact ⟨stage_path_eq_of_dite _ _, stage_map_eq_of_dite _ _⟩
  have hsrc_left : ∀ (τ : unitInterval), (τ : ℝ) ≤ 1 / 2 → ∀ (w : S₁.W) (ξ : PlaneCoord → T.E),
      letI := fam.normedWs τ; letI := fam.spaceWs τ
      letI := S₁.family.normedWs (clampLeft τ); letI := S₁.family.spaceWs (clampLeft τ)
      (fam.src τ).rel (fam.Φ τ w) ξ ↔ (S₁.family.src (clampLeft τ)).rel (S₁.family.Φ (clampLeft τ) w) ξ :=
    fun τ hle w ξ => family_src_rel_transfer_left S₁.family fam τ (by
      rw [family_srcTransport_cast hpath_eq.symm fam_raw τ]
      change (fun y => if (τ : ℝ) ≤ 1 / 2 then S₁.family.srcTransport (clampLeft τ) y
        else (S₁.family.srcTransport 1 y).trans (S₂.family.srcTransport (clampRight τ) y)) = _
      ext y v; rw [if_pos hle]) w ξ
  have hsrc_right : ∀ (τ : unitInterval), ¬ (τ : ℝ) ≤ 1 / 2 → ∀ (w : S₁.W) (ξ : PlaneCoord → T.E),
      letI := fam.normedWs τ; letI := fam.spaceWs τ
      letI := S₂.family.normedWs (clampRight τ); letI := S₂.family.spaceWs (clampRight τ)
      (fam.src τ).rel (fam.Φ τ w) ξ ↔
        (S₂.family.src (clampRight τ)).rel (S₂.family.Φ (clampRight τ) (eW.symm w)) ξ :=
    fun τ hgt w ξ => family_src_rel_transfer_right S₁.family S₂.family fam τ (fun y => by
      rw [family_srcTransport_cast hpath_eq.symm fam_raw τ]
      change (if (τ : ℝ) ≤ 1 / 2 then S₁.family.srcTransport (clampLeft τ) y
        else (S₁.family.srcTransport 1 y).trans (S₂.family.srcTransport (clampRight τ) y)) = _
      rw [if_neg hgt]) w ξ
  have htgt_left : ∀ (τ : unitInterval), (τ : ℝ) ≤ 1 / 2 → ∀ (w : S₁.Y) (η : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      letI := fam.normedYs τ; letI := fam.spaceYs τ
      letI := S₁.family.normedYs (clampLeft τ); letI := S₁.family.spaceYs (clampLeft τ)
      (fam.tgt τ).rel (fam.Ψ τ w) η ↔ (S₁.family.tgt (clampLeft τ)).rel (S₁.family.Ψ (clampLeft τ) w) η :=
    fun τ hle w η => family_tgt_rel_transfer_left S₁.family fam τ (by
      rw [family_tgtTransport_cast hpath_eq.symm fam_raw τ]
      change (fun y => if (τ : ℝ) ≤ 1 / 2 then S₁.family.tgtTransport (clampLeft τ) y
        else (S₁.family.tgtTransport 1 y).trans (S₂.family.tgtTransport (clampRight τ) y)) = _
      ext y v; rw [if_pos hle]) w η
  have htgt_right : ∀ (τ : unitInterval), ¬ (τ : ℝ) ≤ 1 / 2 → ∀ (w : S₁.Y) (η : PlaneCoord → PlaneCoord →L[ℝ] T.E),
      letI := fam.normedYs τ; letI := fam.spaceYs τ
      letI := S₂.family.normedYs (clampRight τ); letI := S₂.family.spaceYs (clampRight τ)
      (fam.tgt τ).rel (fam.Ψ τ w) η ↔
        (S₂.family.tgt (clampRight τ)).rel (S₂.family.Ψ (clampRight τ) (eY.symm w)) η :=
    fun τ hgt w η => family_tgt_rel_transfer_right S₁.family S₂.family fam τ (fun y => by
      rw [family_tgtTransport_cast hpath_eq.symm fam_raw τ]
      change (if (τ : ℝ) ≤ 1 / 2 then S₁.family.tgtTransport (clampLeft τ) y
        else (S₁.family.tgtTransport 1 y).trans (S₂.family.tgtTransport (clampRight τ) y)) = _
      rw [if_neg hgt]) w η
  let α' : unitInterval → unitInterval := fun τ =>
    if (τ : ℝ) ≤ 1 / 2 then S₁.α (clampLeft τ) else S₂.α (clampRight τ)
  have hα'_cont : Continuous α' :=
    Continuous.if_le (S₁.continuous_α.comp continuous_clampLeft)
      (S₂.continuous_α.comp continuous_clampRight) continuous_subtype_val continuous_const
      fun τ hτ => by rw [clampLeft_half hτ, clampRight_half hτ, S₁.α_one, S₂.α_zero]
  let postM : (Aux D.n →L[ℝ] S₂.Y) →L[ℝ] (Aux D.n →L[ℝ] S₁.Y) :=
    ContinuousLinearMap.compL ℝ (Aux D.n) S₂.Y S₁.Y eY.toContinuousLinearMap
  let M' : unitInterval → (Aux D.n →L[ℝ] S₁.Y) := fun τ =>
    if (τ : ℝ) ≤ 1 / 2 then S₁.M (clampLeft τ) else postM (S₂.M (clampRight τ))
  have hM'_cont : Continuous M' :=
    Continuous.if_le (S₁.continuous_M.comp continuous_clampLeft)
      ((postM.continuous.comp S₂.continuous_M).comp continuous_clampRight)
      continuous_subtype_val continuous_const
      fun τ hτ => by rw [clampLeft_half hτ, clampRight_half hτ, concat_M_mid S₁ S₂]
  let postG : (D.K →L[ℝ] Aux D.n × S₂.W) →L[ℝ] (D.K →L[ℝ] Aux D.n × S₁.W) :=
    ContinuousLinearMap.compL ℝ D.K (Aux D.n × S₂.W) (Aux D.n × S₁.W)
      ((ContinuousLinearMap.id ℝ (Aux D.n)).prodMap eW.toContinuousLinearMap)
  let G' : unitInterval → (D.K →L[ℝ] Aux D.n × S₁.W) := fun τ =>
    if (τ : ℝ) ≤ 1 / 2 then S₁.G (clampLeft τ) else postG (S₂.G (clampRight τ))
  have hG'_cont : Continuous G' :=
    Continuous.if_le (S₁.continuous_G.comp continuous_clampLeft)
      ((postG.continuous.comp S₂.continuous_G).comp continuous_clampRight)
      continuous_subtype_val continuous_const
      fun τ hτ => by rw [clampLeft_half hτ, clampRight_half hτ, concat_G_mid S₁ S₂]
  let inner' : unitInterval → (S₁.W →L[ℝ] S₁.W →L[ℝ] ℝ) := fun τ =>
    if (τ : ℝ) ≤ 1 / 2 then S₁.inner (clampLeft τ) else conjBilin eW.symm.toContinuousLinearMap (S₂.inner (clampRight τ))
  have hI'_cont : Continuous inner' :=
    Continuous.if_le (S₁.continuous_inner.comp continuous_clampLeft)
      (((conjBilin eW.symm.toContinuousLinearMap).continuous.comp S₂.continuous_inner).comp continuous_clampRight)
      continuous_subtype_val continuous_const
      fun τ hτ => by rw [clampLeft_half hτ, clampRight_half hτ, concat_I_mid S₁ S₂]
  exact
    { α := α'
      continuous_α := hα'_cont
      α_zero := by simp [α', clampLeft_zero, S₁.α_zero]
      α_one := by
        have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
        dsimp only [α']
        rw [if_neg h1, clampRight_one, S₂.α_one]
      W := S₁.W
      Y := S₁.Y
      entry := S₁.entry
      exit := S₁.exit
      entry' := entry''
      exit' := exit''
      conj := S₁.conj
      conj' := conj''
      path := path'
      family := fam
      weight_const := hfam_wt
      stage_path := fun τ => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [α', hle, ↓reduceIte]
          exact (hfam_stage_left τ hle).1.trans (S₁.stage_path (clampLeft τ))
        · simp only [α', hle, ↓reduceIte]
          exact (hfam_stage_right τ hle).1.trans (S₂.stage_path (clampRight τ))
      stage_map := fun τ => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [α', hle, ↓reduceIte]
          exact (hfam_stage_left τ hle).2.trans (S₁.stage_map (clampLeft τ))
        · simp only [α', hle, ↓reduceIte]
          exact (hfam_stage_right τ hle).2.trans (S₂.stage_map (clampRight τ))
      M := M'
      continuous_M := hM'_cont
      M_rep := fun τ a₁ a₂ a₃ η₁ η₂ η₃ h₁ h₂ h₃ => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [M', α', hle, ↓reduceIte]
          obtain ⟨η, hrel, hae⟩ := S₁.M_rep (clampLeft τ) a₁ a₂ a₃ η₁ η₂ η₃ h₁ h₂ h₃
          exact ⟨η, (htgt_left τ hle _ _).2 hrel, hae⟩
        · simp only [M', α', hle, ↓reduceIte]
          obtain ⟨η, hrel, hae⟩ := S₂.M_rep (clampRight τ) a₁ a₂ a₃ η₁ η₂ η₃ h₁ h₂ h₃
          refine ⟨η, (htgt_right τ hle _ _).2 ?_, hae⟩
          have heq : eY.symm (postM (S₂.M (clampRight τ)) (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃)))) =
              S₂.M (clampRight τ) (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃))) :=
            eY.symm_apply_apply _
          rwa [heq]
      G := G'
      continuous_G := hG'_cont
      G_aux := fun τ x => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [G', hle, ↓reduceIte]; exact S₁.G_aux (clampLeft τ) x
        · simp only [G', hle, ↓reduceIte]; exact S₂.G_aux (clampRight τ) x
      G_rep := fun τ x ξ₁ ξ₂ ξ₃ h₁ h₂ h₃ => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [G', α', hle, ↓reduceIte]
          obtain ⟨ξ, hrel, hae⟩ := S₁.G_rep (clampLeft τ) x ξ₁ ξ₂ ξ₃ h₁ h₂ h₃
          exact ⟨ξ, (hsrc_left τ hle _ _).2 hrel, hae⟩
        · simp only [G', α', hle, ↓reduceIte]
          obtain ⟨ξ, hrel, hae⟩ := S₂.G_rep (clampRight τ) x ξ₁ ξ₂ ξ₃ h₁ h₂ h₃
          refine ⟨ξ, (hsrc_right τ hle _ _).2 ?_, hae⟩
          have heq : eW.symm (postG (S₂.G (clampRight τ)) x).2 = (S₂.G (clampRight τ) x).2 :=
            eW.symm_apply_apply _
          rwa [heq]
      inner := inner'
      continuous_inner := hI'_cont
      inner_symm := fun τ x z => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [inner', hle, ↓reduceIte]; exact S₁.inner_symm (clampLeft τ) x z
        · simp only [inner', hle, ↓reduceIte]; exact S₂.inner_symm (clampRight τ) (eW.symm x) (eW.symm z)
      inner_nonneg := fun τ x => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [inner', hle, ↓reduceIte]; exact S₁.inner_nonneg (clampLeft τ) x
        · simp only [inner', hle, ↓reduceIte]; exact S₂.inner_nonneg (clampRight τ) (eW.symm x)
      inner_pos := fun τ x => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [inner', hle, ↓reduceIte]; exact S₁.inner_pos (clampLeft τ) x
        · simp only [inner', hle, ↓reduceIte]
          change S₂.inner (clampRight τ) (eW.symm x) (eW.symm x) = 0 ↔ x = 0
          rw [S₂.inner_pos (clampRight τ) (eW.symm x)]
          exact ⟨fun h => by rw [← eW.apply_symm_apply x, h, map_zero], fun h => by rw [h, map_zero]⟩
      inner_l2 := fun τ x z ξ ζ hξ hζ => by
        by_cases hle : (τ : ℝ) ≤ 1 / 2
        · simp only [inner', hle, ↓reduceIte]
          have h1 := S₁.inner_l2 (clampLeft τ) x z ξ ζ
            ((hsrc_left τ hle x ξ).1 hξ) ((hsrc_left τ hle z ζ).1 hζ)
          have hcongr : ∀ y, (fam.stage τ).includeData.1.raw.floerMetric (y 1)
              (floerPoint (fam.stage τ).map y) (ξ y) (ζ y) =
              (S₁.family.stage (clampLeft τ)).includeData.1.raw.floerMetric (y 1)
                (floerPoint (S₁.family.stage (clampLeft τ)).map y) (ξ y) (ζ y) := fun y =>
            floerMetric_congr_stage (fam.stage τ) (S₁.family.stage (clampLeft τ))
              (hfam_stage_left τ hle).1 (hfam_stage_left τ hle).2 y (ξ y) (ζ y)
          simp only [hcongr]
          exact h1
        · simp only [inner', hle, ↓reduceIte]
          have h2 := S₂.inner_l2 (clampRight τ) (eW.symm x) (eW.symm z) ξ ζ
            ((hsrc_right τ hle x ξ).1 hξ) ((hsrc_right τ hle z ζ).1 hζ)
          have hcongr : ∀ y, (fam.stage τ).includeData.1.raw.floerMetric (y 1)
              (floerPoint (fam.stage τ).map y) (ξ y) (ζ y) =
              (S₂.family.stage (clampRight τ)).includeData.1.raw.floerMetric (y 1)
                (floerPoint (S₂.family.stage (clampRight τ)).map y) (ξ y) (ζ y) := fun y =>
            floerMetric_congr_stage (fam.stage τ) (S₂.family.stage (clampRight τ))
              (hfam_stage_right τ hle).1 (hfam_stage_right τ hle).2 y (ξ y) (ζ y)
          simp only [hcongr]
          exact h2 }

end ConcatSegment

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
