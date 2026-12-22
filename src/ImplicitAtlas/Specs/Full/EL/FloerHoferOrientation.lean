import ImplicitAtlas.Specs.Full.EL.FloerHomotopy
import ImplicitAtlas.Specs.Full.EL.FloerLinearization
import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Specs.Full.EL.IntegralOrientation

/-!
# Floer–Hofer kernel gluing and coherent orientations (Pardon C.13.2, (C.13.5), (C.13.21)–(C.13.24))

Pardon arXiv:1309.2370v6, pp. 192–194 and 197–199; the construction is [FH93, Theorem 10,
Prop. 9].  Everything below is a *statement*: `FloerHoferAnalysis` is the transparent
conjunction of all propositions to be proved.  Quantifiers range over the concrete objects
of the project (Floer stages, modelled linearized operators, determinant lines).
-/

open scoped TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.EL

open FamilyDet

/-! ### The pregluing projection -/

section Pregluing
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pregluing `g` of two kernel elements followed by the projection `p` onto the kernel of
the glued operator (Pardon p.193: "kernel pregluing map ... projection onto the kernel"). -/
def projectPregluing {K V : Type} [AddCommGroup K] [Module ℝ K] [AddCommGroup V] [Module ℝ V]
    (g : V →ₗ[ℝ] W) (p : W →ₗ[ℝ] K) (x : V) : K := p (g x)

end Pregluing

/-! ### Linearized data with models -/

section Modelled
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- A linearized Floer operator of Pardon (C.13.4) together with its model spaces: the
concrete object carrying the orientation line `o_{p,q}` of (C.13.2), p.192–193.  Positive
end `p`, negative end `q`; `W`, `Y` complete (so the determinant lines of `FredholmLine`
apply).  The Fredholm condition is a field because it is a theorem of EL05G, not of this
card. -/
structure FloerModelledDatum (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) where
  R : ℕ
  stage : FloerStage T p q k δ R
  W : Type
  Y : Type
  [instW : NormedAddCommGroup W]
  [instSW : NormedSpace ℝ W]
  [instY : NormedAddCommGroup Y]
  [instSY : NormedSpace ℝ Y]
  completeW : CompleteSpace W
  completeY : CompleteSpace Y
  op : W →L[ℝ] Y
  linearization : IsFloerLinearization stage.includeData.1 op
  fredholm : fredholmCondition op

attribute [instance] FloerModelledDatum.instW FloerModelledDatum.instSW FloerModelledDatum.instY
  FloerModelledDatum.instSY FloerModelledDatum.completeW FloerModelledDatum.completeY

/-- The orientation line `o_{p,q}` carried by a datum. -/
abbrev FloerModelledDatum.orientation (m : FloerModelledDatum T p q k δ) := fredholmOrientation m.op

theorem FloerModelledDatum.target_eq (m : FloerModelledDatum T p q k δ) :
    m.stage.includeData.1.raw.target = T := m.stage.includeData.property.1

/-- Identification of a model space of the target along an equality of targets. -/
def FloerTarget.castE {T T' : FloerTarget} (h : T = T') : T.E ≃L[ℝ] T'.E := by
  subst h
  exact ContinuousLinearEquiv.refl ℝ T.E

/-- The model space of the raw target of `m` is that of `T`. -/
def FloerModelledDatum.castE (m : FloerModelledDatum T p q k δ) :
    m.stage.includeData.1.raw.target.E ≃L[ℝ] T.E := FloerTarget.castE m.target_eq

end Modelled

/-! ### Conjugation of determinant lines -/

section Conjugation
variable {W₁ Y₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁]
  [NormedSpace ℝ Y₁]
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `f ∘ D ∘ e⁻¹`. -/
def conjugated (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) : W →L[ℝ] Y :=
  f.toContinuousLinearMap.comp (D.comp e.symm.toContinuousLinearMap)

/-- The canonical comparison of determinant lines under conjugation: the kernel and cokernel
pushes are fixed on elements. -/
structure Conjugation (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) where
  ker : operatorKernel D ≃ₗ[ℝ] operatorKernel (conjugated D e f)
  ker_apply : ∀ a, (ker a).val = e a.val
  coker : operatorCokernel D ≃ₗ[ℝ] operatorCokernel (conjugated D e f)
  coker_apply : ∀ y, coker ((LinearMap.range D.toLinearMap).mkQ y) =
    (LinearMap.range (conjugated D e f).toLinearMap).mkQ (f y)
  fredholm : fredholmCondition (conjugated D e f)

/-- Orientation transport along a conjugation (`DetFrame.transport` on determinant lines). -/
def Conjugation.orientation (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    (c : Conjugation D e f) (hD : fredholmCondition D) :
    fredholmOrientation D ≃ₗ[ℤ] fredholmOrientation (conjugated D e f) :=
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  orientationTransport (DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
    (Module.finBasis ℝ (operatorCokernel D)) c.ker c.coker)

/-- Frame independence of the conjugation comparison. -/
def FloerConjugationFrameIndependent : Prop :=
  ∀ {W₁ Y₁ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁]
    [NormedSpace ℝ Y₁] {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (c : Conjugation D e f)
    (hD : fredholmCondition D) (a : DetFrame.Frame (operatorKernel D))
    (b : DetFrame.Frame (operatorCokernel D)),
    c.orientation D e f hD = orientationTransport (DetFrame.transport a b c.ker c.coker)

end Conjugation

/-! ### Actual path transport between data and the common line `o_{p,q}` -/

section Transport
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- An actual path of Fredholm operators joining two data of the same ends through a common
complete model: this is what "carries" an isomorphism of orientation lines. -/
structure FloerTransport (m m' : FloerModelledDatum T p q k δ) where
  W : Type
  Y : Type
  [instW : NormedAddCommGroup W]
  [instSW : NormedSpace ℝ W]
  [instY : NormedAddCommGroup Y]
  [instSY : NormedSpace ℝ Y]
  [completeW : CompleteSpace W]
  [completeY : CompleteSpace Y]
  entry : m.W ≃L[ℝ] W
  exit : m.Y ≃L[ℝ] Y
  entry' : m'.W ≃L[ℝ] W
  exit' : m'.Y ≃L[ℝ] Y
  conj : Conjugation m.op entry exit
  conj' : Conjugation m'.op entry' exit'
  path : Path (⟨conjugated m.op entry exit, conj.fredholm⟩ : Locus W Y)
    (⟨conjugated m'.op entry' exit', conj'.fredholm⟩ : Locus W Y)

attribute [instance] FloerTransport.instW FloerTransport.instSW FloerTransport.instY FloerTransport.instSY
  FloerTransport.completeW FloerTransport.completeY

/-- The isomorphism of orientation lines carried by an actual path. -/
def FloerTransport.orientation (t : FloerTransport m m') (h : PathLifting) :
    m.orientation ≃ₗ[ℤ] m'.orientation :=
  (t.conj.orientation m.op t.entry t.exit m.fredholm).trans
    ((pathTransport h t.path).trans
      (t.conj'.orientation m'.op t.entry' t.exit' m'.fredholm).symm)

theorem FloerTransport.orientation_indep (t : FloerTransport m m') (h h' : PathLifting) :
    t.orientation h = t.orientation h' := by
  have hp : pathTransport h t.path = pathTransport h' t.path :=
    carries_unique (pathTransport_spec h t.path) (pathTransport_spec h' t.path)
  unfold FloerTransport.orientation
  rw [hp]

/-- Triviality of the orientation local system over a fixed pair of orbits and a relative
homotopy class ([FH93], remark after Theorem 2; Pardon p.193): for a base datum, every datum
of the same class is joined to it by an actual path, and the carried isomorphism is unique.
No absolute orientation of `o_{p,q}` is chosen. -/
def FloerOrientationLocalSystem : Prop :=
  ∀ (h : PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (base m : FloerModelledDatum T p q k δ),
    floerRelativeClass m.stage.map = floerRelativeClass base.stage.map →
    ∃! c : m.orientation ≃ₗ[ℤ] base.orientation, ∃ t : FloerTransport m base, t.orientation h = c

/-- Concatenation of actual transports exists, so the carried isomorphisms compose. -/
def FloerOrientationCoherent (h : PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (m m' m'' : FloerModelledDatum T p q k δ)
    (t : FloerTransport m m') (t' : FloerTransport m' m''),
    ∃ t'' : FloerTransport m m'', t''.orientation h = (t.orientation h).trans (t'.orientation h)

end Transport

/-! ### Kernel gluing (C.13.5) and the diagram (C.13.21) -/

section Gluing
variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/- Section-level stand-ins for the two modelled data of a gluing diagram, so that every
declaration mentioning `m₁`/`m₂` carries `T p q r k δ` as implicit parameters. -/
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

set_option linter.unusedVariables false in
/-- Cutoffs used to glue sections after translating the two halves by `shift`: the first
half contributes only for `s ≥ 1`, the second only for `s ≤ -1` (seam at `s = 0`). -/
def FloerCutoffs (shift : PlaneCoord) (R : ℝ) (c₁ c₂ : PlaneCoord → ℝ) : Prop :=
  0 < R ∧ (∀ y : PlaneCoord, R + 1 ≤ y 1 → c₁ y = 1) ∧ (∀ y : PlaneCoord, y 1 ≤ 1 → c₁ y = 0) ∧
    (∀ y : PlaneCoord, y 1 ≤ -(R + 1) → c₂ y = 1) ∧ (∀ y : PlaneCoord, 1 ≤ y 1 → c₂ y = 0)

/-- Concrete gluing data for a legal pair: `m₁` (positive end `p`, negative end `q`) and `m₂`
(positive end `q`, negative end `r`), the glued datum (class the composed class), the source
and target models, the metric and the actual `L²` inner product on a submodule of the glued
source containing the range of the pregluing and the kernel elements, and the kernel
pregluing map described on representatives. -/
structure FloerGluingDiagram (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ) where
  glued : FloerModelledDatum T p r k δ
  legal : m₁.stage.path.matches m₂.stage.path
  gluedClass : floerRelativeClass glued.stage.map =
    composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map)
  src₁ : FloerSourceModel m₁.stage.includeData.1 m₁.W
  tgt₁ : FloerTargetModel m₁.stage.includeData.1 m₁.Y
  models₁ : IsFloerLinearizationOn src₁ tgt₁ m₁.op
  src₂ : FloerSourceModel m₂.stage.includeData.1 m₂.W
  tgt₂ : FloerTargetModel m₂.stage.includeData.1 m₂.Y
  models₂ : IsFloerLinearizationOn src₂ tgt₂ m₂.op
  src₃ : FloerSourceModel glued.stage.includeData.1 glued.W
  tgt₃ : FloerTargetModel glued.stage.includeData.1 glued.Y
  models₃ : IsFloerLinearizationOn src₃ tgt₃ glued.op
  metric : T.E →L[ℝ] T.E →L[ℝ] ℝ
  metric_symm : ∀ v w, metric v w = metric w v
  metric_pos : ∀ v, metric v v = 0 ↔ v = 0
  L2Sub : Submodule ℝ glued.W
  inner : L2Sub →ₗ[ℝ] L2Sub →ₗ[ℝ] ℝ
  inner_symm : ∀ x z, inner x z = inner z x
  inner_nonneg : ∀ x, 0 ≤ inner x x
  inner_pos : ∀ x, inner x x = 0 ↔ x = 0
  inner_l2 : ∀ (x z : glued.W) (ξ ζ : FloerAlong glued.stage.includeData.1.raw) (hx : x ∈ L2Sub) (hz : z ∈ L2Sub),
    src₃.rel x ξ → src₃.rel z ζ →
    MeasureTheory.Integrable (fun y : PlaneCoord => metric (glued.castE (ξ y)) (glued.castE (ζ y))) →
    inner ⟨x, hx⟩ ⟨z, hz⟩ =
      ∫ y, metric (glued.castE (ξ y)) (glued.castE (ζ y))
  shift : PlaneCoord
  preglue : m₁.W × m₂.W →ₗ[ℝ] glued.W
  range_preglue_le : LinearMap.range preglue ≤ L2Sub
  preglue_rep : ∀ (w₁ : m₁.W) (w₂ : m₂.W) (ξ₁ : FloerAlong m₁.stage.includeData.1.raw)
    (ξ₂ : FloerAlong m₂.stage.includeData.1.raw), src₁.rel w₁ ξ₁ → src₂.rel w₂ ξ₂ →
    ∃ (ξ₃ : FloerAlong glued.stage.includeData.1.raw) (R : ℝ) (c₁ c₂ : PlaneCoord → ℝ),
      src₃.rel (preglue (w₁, w₂)) ξ₃ ∧ FloerCutoffs shift R c₁ c₂ ∧
      AEEqOnPlane (fun y => glued.castE (ξ₃ y))
        (fun y => c₁ y • m₁.castE (ξ₁ (y + shift)) + c₂ y • m₂.castE (ξ₂ (y - shift)))

/-- The pregluing of kernel elements of the stabilized operators: the auxiliary components
are summed through `e`, the sections are glued. -/
def FloerGluingDiagram.preglueKernel (d : FloerGluingDiagram m₁ m₂) {n₁ n₂ : ℕ}
    (e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)) (L₁ : Aux n₁ →ₗ[ℝ] m₁.Y) (L₂ : Aux n₂ →ₗ[ℝ] m₂.Y)
    (x : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂) : Aux (n₁ + n₂) × d.glued.W :=
  (e.toLinearMap ((x.1 : Aux n₁ × m₁.W).1, (x.2 : Aux n₂ × m₂.W).1),
    d.preglue ((x.1 : Aux n₁ × m₁.W).2, (x.2 : Aux n₂ × m₂.W).2))

/-- Stabilization data (C.13.21): finite–dimensional pieces `L₁`, `L₂` making the two
operators surjective, the glued piece `L₃` (supported away from the ends, obtained by gluing
`L₁` and `L₂`), and the `L²`-orthogonal projection onto the kernel of the glued stabilized
operator. -/
structure FloerStabilization (d : FloerGluingDiagram m₁ m₂) where
  n₁ : ℕ
  n₂ : ℕ
  L₁ : Aux n₁ →ₗ[ℝ] m₁.Y
  L₂ : Aux n₂ →ₗ[ℝ] m₂.Y
  L₃ : Aux (n₁ + n₂) →ₗ[ℝ] d.glued.Y
  surj₁ : Function.Surjective (stabilizedValue m₁.op L₁)
  surj₂ : Function.Surjective (stabilizedValue m₂.op L₂)
  surj₃ : Function.Surjective (stabilizedValue d.glued.op L₃)
  away₁ : ∀ a : Aux n₁, ∃ η : FloerForms m₁.stage.includeData.1.raw, d.tgt₁.rel (L₁ a) η ∧
    ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0
  away₂ : ∀ a : Aux n₂, ∃ η : FloerForms m₂.stage.includeData.1.raw, d.tgt₂.rel (L₂ a) η ∧
    ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0
  away₃ : ∀ a : Aux (n₁ + n₂), ∃ η : FloerForms d.glued.stage.includeData.1.raw,
    d.tgt₃.rel (L₃ a) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0
  e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)
  e_apply : ∀ (a₁ : Aux n₁) (a₂ : Aux n₂) (i : Fin (n₁ + n₂)),
    e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i
  Λ_glued : ∀ (a₁ : Aux n₁) (a₂ : Aux n₂) (η₁ : FloerForms m₁.stage.includeData.1.raw)
    (η₂ : FloerForms m₂.stage.includeData.1.raw), d.tgt₁.rel (L₁ a₁) η₁ → d.tgt₂.rel (L₂ a₂) η₂ →
    ∃ (η₃ : FloerForms d.glued.stage.includeData.1.raw) (R : ℝ) (c₁ c₂ : PlaneCoord → ℝ),
      d.tgt₃.rel (L₃ (e.toLinearMap (a₁, a₂))) η₃ ∧ FloerCutoffs d.shift R c₁ c₂ ∧
      AEEqOnPlane ((fun y => d.glued.castE.toContinuousLinearMap.comp (η₃ y) :
          PlaneCoord → (PlaneCoord →L[ℝ] T.E)))
        (fun y => c₁ y • (m₁.castE.toContinuousLinearMap.comp (η₁ (y + d.shift)) :
            PlaneCoord →L[ℝ] T.E)
          + c₂ y • (m₂.castE.toContinuousLinearMap.comp (η₂ (y - d.shift)) : PlaneCoord →L[ℝ] T.E))
  innerF : Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ
  innerF_symm : ∀ a b, innerF a b = innerF b a
  innerF_pos : ∀ a, innerF a a = 0 ↔ a = 0
  kernel_le : ∀ k ∈ LinearMap.ker (augmented d.glued.op L₃).toLinearMap,
    (k : Aux (n₁ + n₂) × d.glued.W).2 ∈ d.L2Sub
  proj : Aux (n₁ + n₂) × d.glued.W →ₗ[ℝ] Aux (n₁ + n₂) × d.glued.W
  proj_mem : ∀ x : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂,
    proj (FloerGluingDiagram.preglueKernel d e L₁ L₂ x) ∈
      LinearMap.ker (augmented d.glued.op L₃).toLinearMap
  proj_ortho : ∀ (x : stabilizedKernel m₁.op L₁ × stabilizedKernel m₂.op L₂)
    (k : stabilizedKernel d.glued.op L₃),
    innerF ((FloerGluingDiagram.preglueKernel d e L₁ L₂ x).1 - (proj (FloerGluingDiagram.preglueKernel d e L₁ L₂ x)).1)
        ((k : Aux (n₁ + n₂) × d.glued.W).1) +
      d.inner ⟨(FloerGluingDiagram.preglueKernel d e L₁ L₂ x).2 - (proj (FloerGluingDiagram.preglueKernel d e L₁ L₂ x)).2,
        d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_, rfl⟩)) (kernel_le _ (proj_mem x))⟩
        ⟨(k : Aux (n₁ + n₂) × d.glued.W).2, kernel_le _ k.property⟩ = 0

/-- At a sufficiently long neck the projected pregluing is invertible; this is asserted only
existentially, never required of an arbitrary linear pregluing. -/
def FloerStabilization.Glued (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃) : Prop :=
  ∀ x, (κ x : Aux (S.n₁ + S.n₂) × d.glued.W) =
    S.proj (FloerGluingDiagram.preglueKernel d S.e S.L₁ S.L₂ x)

/-- The frame of a direct sum pushed through an isomorphism (no sign). -/
def joinedFrame {A B C : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (e : (A × B) ≃ₗ[ℝ] C) (a : DetFrame.Frame A) (b : DetFrame.Frame B) :
    DetFrame.Frame C :=
  ((a.prod b).map e).reindex
    (finSumFinEquiv.trans (finCongr (by simpa using (Module.finrank_eq_card_basis ((a.prod b).map e)).symm)))

/-- Stabilization elimination: the determinant line of `D` read on the kernel of the
stabilized operator and the auxiliary space (`stabilizationChart`). -/
def stabilizationScalar (D : W →L[ℝ] Y) (h : fredholmCondition D) {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hs : Function.Surjective (stabilizedValue D L)) (k : DetFrame.Frame (stabilizedKernel D L))
    (f : DetFrame.Frame (Aux n)) : determinantModel D ≃ₗ[ℝ] ℝ :=
  (stabilizationChart D L h hs).trans (DetFrame.coord k f)

set_option maxHeartbeats 800000 in
/-- (C.13.5): the characterizing property of the even isomorphism `Φ : o_{p,q} ⊗ o_{q,r} → o_{p,r}`
built from the kernel isomorphism `κ` by stabilization elimination and the signed
interchange of the auxiliary piece (dimension `n₁`) with the kernel piece of the second
operator (Koszul sign `(-1)^{n₁ · dim K₂}`). -/
def FloerGluingFormula (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation) : Prop :=
  ∀ (k₁ : DetFrame.Frame (stabilizedKernel m₁.op S.L₁)) (f₁ : DetFrame.Frame (Aux S.n₁))
    (k₂ : DetFrame.Frame (stabilizedKernel m₂.op S.L₂)) (f₂ : DetFrame.Frame (Aux S.n₂))
    (x₁ : m₁.orientation) (x₂ : m₂.orientation),
    -- the integer orientation functionals are read on the unit vectors of the joined frames
    (Φ (x₁ ⊗ₜ[ℤ] x₂)).val ((stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
        (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)).symm 1 : determinantModel d.glued.op)
      = (-1 : ℝ) ^ (S.n₁ * Module.finrank ℝ (stabilizedKernel m₂.op S.L₂))
        * ((x₁.val ((stabilizationScalar m₁.op m₁.fredholm S.L₁ S.surj₁ k₁ f₁).symm 1 :
            determinantModel m₁.op) : ℝ)
          * (x₂.val ((stabilizationScalar m₂.op m₂.fredholm S.L₂ S.surj₂ k₂ f₂).symm 1 :
            determinantModel m₂.op) : ℝ))

/-- Existence of the gluing isomorphism for a legal pair (Pardon p.193, [FH93, Thm. 10]): a
long–neck glued datum, stabilization data and an invertible projected pregluing exist, and
the isomorphism satisfying the formula is unique. -/
def FloerGluingExistence : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ), m₁.stage.path.matches m₂.stage.path →
    ∃ (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
      (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S.L₃),
      S.Glued κ ∧ ∃! Φ, FloerGluingFormula d S κ Φ

set_option linter.unusedVariables false in
/-- Independence of the auxiliary choices, of the paths and of the representatives: under
actual transports of the three data the gluing isomorphisms are natural. -/
def FloerGluingNatural (h : PathLifting) : Prop :=
  ∀ {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (m₁' : FloerModelledDatum T p q k δ)
    (m₂' : FloerModelledDatum T q r k δ),
    m₁.stage.path.matches m₂.stage.path → m₁'.stage.path.matches m₂'.stage.path →
    ∀ (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
      (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S.L₃) (hκ : S.Glued κ)
      (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
      (hΦ : FloerGluingFormula d S κ Φ)
      (d' : FloerGluingDiagram m₁' m₂') (S' : FloerStabilization d')
      (κ' : (stabilizedKernel m₁'.op S'.L₁ × stabilizedKernel m₂'.op S'.L₂) ≃ₗ[ℝ]
        stabilizedKernel d'.glued.op S'.L₃) (hκ' : S'.Glued κ')
      (Φ' : (m₁'.orientation ⊗[ℤ] m₂'.orientation) ≃ₗ[ℤ] d'.glued.orientation)
      (hΦ' : FloerGluingFormula d' S' κ' Φ')
      (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂') (t₃ : FloerTransport d.glued d'.glued)
      (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      Φ' (t₁.orientation h x₁ ⊗ₜ[ℤ] t₂.orientation h x₂) = t₃.orientation h (Φ (x₁ ⊗ₜ[ℤ] x₂))

set_option linter.unusedVariables false in
/-- The two triple gluings agree ([FH93, Thm. 10]: the isomorphisms are associative), after
the actual transport joining the two glued data. -/
def FloerGluingAssociative (h : PathLifting) : Prop :=
  ∀ {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (m₃ : FloerModelledDatum T r s k δ),
    m₁.stage.path.matches m₂.stage.path → m₂.stage.path.matches m₃.stage.path →
    ∀ (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d)
      (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
        stabilizedKernel d.glued.op S.L₃) (hκ : S.Glued κ)
      (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
      (hΦ : FloerGluingFormula d S κ Φ),
      d.glued.stage.path.matches m₃.stage.path →
      ∀ (d' : FloerGluingDiagram m₂ m₃) (S' : FloerStabilization d')
        (κ' : (stabilizedKernel m₂.op S'.L₁ × stabilizedKernel m₃.op S'.L₂) ≃ₗ[ℝ]
          stabilizedKernel d'.glued.op S'.L₃) (hκ' : S'.Glued κ')
        (Φ' : (m₂.orientation ⊗[ℤ] m₃.orientation) ≃ₗ[ℤ] d'.glued.orientation)
        (hΦ' : FloerGluingFormula d' S' κ' Φ'),
        m₁.stage.path.matches d'.glued.stage.path →
        ∀ (dₗ : FloerGluingDiagram d.glued m₃) (Sₗ : FloerStabilization dₗ)
          (κₗ : (stabilizedKernel d.glued.op Sₗ.L₁ × stabilizedKernel m₃.op Sₗ.L₂) ≃ₗ[ℝ]
            stabilizedKernel dₗ.glued.op Sₗ.L₃) (hκₗ : Sₗ.Glued κₗ)
          (Φₗ : (d.glued.orientation ⊗[ℤ] m₃.orientation) ≃ₗ[ℤ] dₗ.glued.orientation)
          (hΦₗ : FloerGluingFormula dₗ Sₗ κₗ Φₗ)
          (d_r : FloerGluingDiagram m₁ d'.glued) (S_r : FloerStabilization d_r)
          (κ_r : (stabilizedKernel m₁.op S_r.L₁ × stabilizedKernel d'.glued.op S_r.L₂) ≃ₗ[ℝ]
            stabilizedKernel d_r.glued.op S_r.L₃) (hκ_r : S_r.Glued κ_r)
          (Φ_r : (m₁.orientation ⊗[ℤ] d'.glued.orientation) ≃ₗ[ℤ] d_r.glued.orientation)
          (hΦ_r : FloerGluingFormula d_r S_r κ_r Φ_r)
          (x₁ : m₁.orientation) (x₂ : m₂.orientation) (x₃ : m₃.orientation),
          ∃ t : FloerTransport d_r.glued dₗ.glued,
            Φₗ (Φ (x₁ ⊗ₜ[ℤ] x₂) ⊗ₜ[ℤ] x₃) = (t.orientation h) (Φ_r (x₁ ⊗ₜ[ℤ] (Φ' (x₂ ⊗ₜ[ℤ] x₃))))

end Gluing

/-! ### Comparison criteria (C.13.22)–(C.13.24) -/

/-- The criteria used on Pardon p.198–199: two kernel isomorphisms joined by a continuous
family of bijective maps induce the same map on orientation lines, and a difference of norm
`< 1` relative to the inverse of one of them gives such a family.  The boundary maps and
the norm estimates of (C.13.22)–(C.13.24) are left to the analytic cards. -/
def FloerComparisonCriteria : Prop :=
  (∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
      [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (f g : A ≃L[ℝ] B)
      (γ : Interval → (A →L[ℝ] B)), Continuous γ → (∀ t, Function.Bijective (γ t)) →
      γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap →
      γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap →
      orientationTransport f.toLinearEquiv = orientationTransport g.toLinearEquiv)
  ∧ (∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
      [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] (f g : A ≃L[ℝ] B),
      ‖(g.symm.toContinuousLinearMap).comp (f.toContinuousLinearMap - g.toContinuousLinearMap)‖ < 1 →
      ∃ γ : Interval → (A →L[ℝ] B), Continuous γ ∧ (∀ t, Function.Bijective (γ t)) ∧
        γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap ∧
        γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = g.toContinuousLinearMap)

/-! ### Summary -/

/-- All propositions of this card, as a transparent conjunction for `FredholmAnalysis`. -/
def FloerHoferAnalysis : Prop :=
  FloerOrientationLocalSystem ∧ (∀ h : PathLifting, FloerOrientationCoherent h) ∧
    FloerConjugationFrameIndependent ∧ FloerGluingExistence ∧
    (∀ h : PathLifting, FloerGluingNatural h) ∧ (∀ h : PathLifting, FloerGluingAssociative h) ∧
    FloerComparisonCriteria

end ImplicitAtlas.Full.EL
end
