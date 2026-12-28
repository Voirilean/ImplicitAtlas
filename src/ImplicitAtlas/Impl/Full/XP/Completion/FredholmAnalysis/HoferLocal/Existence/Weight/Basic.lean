import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.Helpers

/-! # Exponential weight-change lifting for `FloerTransport`

Proves `XT3_FA2_HOFER_LOCAL_EXIST_WEIGHT`: when `0 < δ' ≤ δ`, any `FloerTransport` between
low-weight modelled data `m'` and `base'` at weight `δ'` lifts to a `FloerTransport` between
high-weight modelled data `m` and `base` at weight `δ` with the same `(path, map)` at both ends.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open scoped Manifold ContDiff

/-! ### Stage and datum utilities -/

private lemma withWeightDatum_self (x : FloerOperatorDatum) :
    withWeightDatum x x.raw.small.2.1 le_rfl = x := by
  rcases x with ⟨⟨T, p, q, k, δ, path, small, u, weighted⟩, h1, h2⟩
  rfl
private theorem includeData_eq_of_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ R₂}
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁; cases s₂
  dsimp only at hp hm
  subst hp; subst hm
  rfl

private theorem includeData_eq_of_eq' {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ = δ₂) {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ₁ R₁} {s₂ : FloerStage T p q k δ₂ R₂}
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  subst hδ
  exact includeData_eq_of_eq hp hm

private theorem withWeightDatum_eq_includeData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ)
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ' R₂}
    (hp : s₂.path = s₁.path) (hm : s₂.map = s₁.map) :
    withWeightDatum s₁.includeData.1 hδ' hle = s₂.includeData.1 := by
  cases s₁; cases s₂
  dsimp only at hp hm
  subst hp; subst hm
  rfl

private def enlargeStage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₀ R₁ : ℕ} (hR : R₀ ≤ R₁) (s : FloerStage T p q k δ R₀) :
    FloerStage T p q k δ R₁ where
  path := s.path
  small := s.small
  map := s.map
  weighted := s.weighted
  left := fun r hr => s.left r (le_trans hr (neg_le_neg (Nat.cast_le.mpr hR)))
  right := fun r hr => s.right r (le_trans (Nat.cast_le.mpr hR) hr)

private def shrinkStage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hle : δ₀ ≤ δ) {R₀ : ℕ} (s : FloerStage T p q k δ R₀) :
    FloerStage T p q k δ₀ R₀ where
  path := s.path
  small := s.path.shrink s.small hδ₀ hle
  map := s.map
  weighted := weighted_shrink s.weighted hle
  left := s.left
  right := s.right

private lemma expWeight_add (α β : ℝ) (y : PlaneCoord) :
    expWeight (α + β) y = expWeight α y * expWeight β y := by
  unfold expWeight
  rw [add_mul, Real.exp_add]

private lemma expWeight_zero (y : PlaneCoord) : expWeight 0 y = 1 := by
  unfold expWeight; simp

private def scaleEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  { toLinearEquiv :=
      { toFun := fun v => c • e v
        map_add' := fun x y => by simp [map_add, smul_add]
        map_smul' := fun r x => by dsimp only; rw [map_smul, smul_comm]; rfl
        invFun := fun v => e.symm (c⁻¹ • v)
        left_inv := fun v => by simp [map_smul, smul_smul, inv_mul_cancel₀ hc]
        right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hc] }
    continuous_toFun := continuous_const.smul e.continuous
    continuous_invFun := e.symm.continuous.comp (continuous_const.smul continuous_id) }

private lemma scaleEquiv_coe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) :
    ((scaleEquiv c hc e : E ≃L[ℝ] E) : E →L[ℝ] E) = c • (e : E →L[ℝ] E) := by
  ext v; rfl

private lemma scaleEquiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) (v : E) :
    scaleEquiv c hc e v = c • e v := rfl

private lemma floerFibreCoord_smul {T : FloerTarget} (x₁ x₂ a b : T.M) (c : ℝ)
    (σ : T.E →L[ℝ] T.E) :
    floerFibreCoord x₁ x₂ a b (c • σ) = c • floerFibreCoord x₁ x₂ a b σ := by
  unfold floerFibreCoord
  ext v
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]

/-! ### Same-weight model-change transport (`δ' = δ`) -/

private lemma isFloerLinearizationOn_cast {x y : FloerOperatorDatum} (h : x = y)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel x W} {tgt : FloerTargetModel x Y} {op : W →L[ℝ] Y}
    (hmod : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h; exact hmod

private lemma src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h; cases hξ; rfl

private lemma tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h; cases hη; rfl

private def castStage {T : FloerTarget} {p q : FloerEnd T} {k R : ℕ} {δ₁ δ₂ : ℝ}
    (h : δ₁ = δ₂) (s : FloerStage T p q k δ₁ R) : FloerStage T p q k δ₂ R :=
  h ▸ s

private lemma castStage_view {T : FloerTarget} {p q : FloerEnd T} {k R : ℕ} {δ₁ δ₂ : ℝ}
    (h : δ₁ = δ₂) (s : FloerStage T p q k δ₁ R) :
    (castStage h s).view = s.view := by
  subst h; rfl

private lemma castStage_includeData {T : FloerTarget} {p q : FloerEnd T} {k R : ℕ} {δ₁ δ₂ : ℝ}
    (h : δ₁ = δ₂) (s : FloerStage T p q k δ₁ R) :
    (castStage h s).includeData.1 = s.includeData.1 := by
  subst h; rfl

private theorem transport_of_same_weight {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m base m' base' : FloerModelledDatum T p q k δ)
    (hmp : m'.stage.path = m.stage.path) (hmm : m'.stage.map = m.stage.map)
    (hbp : base'.stage.path = base.stage.path) (hbm : base'.stage.map = base.stage.map)
    (t : FloerTransport m' base') :
    Nonempty (FloerTransport m base) := by
  have hm_eq : m.stage.includeData.1 = m'.stage.includeData.1 :=
    (includeData_eq_of_eq hmp hmm).symm
  have hb_eq : base.stage.includeData.1 = base'.stage.includeData.1 :=
    (includeData_eq_of_eq hbp hbm).symm
  have hcm : ∃ (e : m.W ≃L[ℝ] m'.W) (f : m.Y ≃L[ℝ] m'.Y),
      (∀ w ξ, m.src.rel w ξ → m'.src.rel (e w) ξ) ∧
      (∀ w η, m.tgt.rel w η → m'.tgt.rel (f w) η) ∧
      (∀ w, f (m.op w) = m'.op (e w)) := by
    let ms : FloerSourceModel m'.stage.includeData.1 m.W := hm_eq ▸ m.src
    let mt : FloerTargetModel m'.stage.includeData.1 m.Y := hm_eq ▸ m.tgt
    have hmod : IsFloerLinearizationOn ms mt m.op :=
      isFloerLinearizationOn_cast hm_eq m.models
    obtain ⟨e, f, he, hf, hcomm⟩ :=
      FloerDerivative.comparison m'.stage.includeData.1 m.W m.Y m'.W m'.Y ms mt m'.src m'.tgt
        m.op m'.op hmod m'.models
    refine ⟨e, f, ?_, ?_, hcomm⟩
    · intro w ξ hξ; exact he w ξ ((src_rel_cast hm_eq HEq.rfl).mpr hξ)
    · intro w η hη; exact hf w η ((tgt_rel_cast hm_eq HEq.rfl).mpr hη)
  have hcb : ∃ (e : base.W ≃L[ℝ] base'.W) (f : base.Y ≃L[ℝ] base'.Y),
      (∀ w ξ, base.src.rel w ξ → base'.src.rel (e w) ξ) ∧
      (∀ w η, base.tgt.rel w η → base'.tgt.rel (f w) η) ∧
      (∀ w, f (base.op w) = base'.op (e w)) := by
    let ms : FloerSourceModel base'.stage.includeData.1 base.W := hb_eq ▸ base.src
    let mt : FloerTargetModel base'.stage.includeData.1 base.Y := hb_eq ▸ base.tgt
    have hmod : IsFloerLinearizationOn ms mt base.op :=
      isFloerLinearizationOn_cast hb_eq base.models
    obtain ⟨e, f, he, hf, hcomm⟩ :=
      FloerDerivative.comparison base'.stage.includeData.1 base.W base.Y base'.W base'.Y
        ms mt base'.src base'.tgt base.op base'.op hmod base'.models
    refine ⟨e, f, ?_, ?_, hcomm⟩
    · intro w ξ hξ; exact he w ξ ((src_rel_cast hb_eq HEq.rfl).mpr hξ)
    · intro w η hη; exact hf w η ((tgt_rel_cast hb_eq HEq.rfl).mpr hη)
  obtain ⟨em, fm, hem, hfm, hcomm_m⟩ := hcm
  obtain ⟨eb, fb, heb, hfb, hcomm_b⟩ := hcb
  let entry := em.trans t.entry
  let ex := fm.trans t.exit
  let entry' := eb.trans t.entry'
  let ex' := fb.trans t.exit'
  have hconj0 : conjugated m.op entry ex = conjugated m'.op t.entry t.exit := by
    ext w
    change t.exit (fm (m.op (em.symm (t.entry.symm w)))) = t.exit (m'.op (t.entry.symm w))
    rw [hcomm_m, em.apply_symm_apply]
  have hconj1 : conjugated base.op entry' ex' = conjugated base'.op t.entry' t.exit' := by
    ext w
    change t.exit' (fb (base.op (eb.symm (t.entry'.symm w)))) = t.exit' (base'.op (t.entry'.symm w))
    rw [hcomm_b, eb.apply_symm_apply]
  let conj := mkConjugation m.op m.fredholm entry ex
  let conj' := mkConjugation base.op base.fredholm entry' ex'
  let path : Path (⟨conjugated m.op entry ex, conj.fredholm⟩ : FamilyDet.Locus t.W t.Y)
      (⟨conjugated base.op entry' ex', conj'.fredholm⟩ : FamilyDet.Locus t.W t.Y) :=
    { toFun := t.path
      continuous_toFun := t.path.continuous
      source' := Subtype.ext ((congrArg Subtype.val t.path.source).trans hconj0.symm)
      target' := Subtype.ext ((congrArg Subtype.val t.path.target).trans hconj1.symm) }
  obtain ⟨fam⟩ := t.geometric
  exact ⟨{
    W := t.W
    Y := t.Y
    entry := entry
    exit := ex
    entry' := entry'
    exit' := ex'
    conj := conj
    conj' := conj'
    path := path
    geometric := ⟨{
      weight := fam.weight
      continuous_weight := fam.continuous_weight
      weight_zero := fam.weight_zero
      weight_one := fam.weight_one
      R := fam.R
      stage := fam.stage
      path_zero := fam.path_zero.trans hmp
      map_zero := fam.map_zero.trans hmm
      path_one := fam.path_one.trans hbp
      map_one := fam.map_one.trans hbm
      minWeight := fam.minWeight
      minWeight_pos := fam.minWeight_pos
      minWeight_le := fam.minWeight_le
      continuous_data := fam.continuous_data
      Ws := fam.Ws
      normedWs := fam.normedWs
      spaceWs := fam.spaceWs
      Ys := fam.Ys
      normedYs := fam.normedYs
      spaceYs := fam.spaceYs
      src := fam.src
      tgt := fam.tgt
      op := fam.op
      models := fam.models
      Φ := fam.Φ
      Ψ := fam.Ψ
      srcTransport := fam.srcTransport
      tgtTransport := fam.tgtTransport
      srcTransport_zero := fam.srcTransport_zero
      tgtTransport_zero := fam.tgtTransport_zero
      continuous_srcTransport := fam.continuous_srcTransport
      continuous_tgtTransport := fam.continuous_tgtTransport
      src_rep := fam.src_rep
      tgt_rep := fam.tgt_rep
      entry_rep := fun w ξ hξ => fam.entry_rep (em w) ξ (hem w ξ hξ)
      exit_rep := fun w η hη => fam.exit_rep (fm w) η (hfm w η hη)
      entry_rep' := fun w ξ hξ => fam.entry_rep' (eb w) ξ (heb w ξ hξ)
      exit_rep' := fun w η hη => fam.exit_rep' (fb w) η (hfb w η hη)
      path_eq := fam.path_eq }⟩ }⟩

/-! ### Weight-change ray at a single endpoint (`δ' < δ`) -/

private structure WeightRay {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hlt : δ' < δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ') where
  M_hi : m_hi.W ≃L[ℝ] m_lo.W
  N_hi : m_hi.Y ≃L[ℝ] m_lo.Y
  M_hi_rep : ∀ w ξ, m_hi.src.rel w ξ → m_lo.src.rel (M_hi w) (mulAlong (δ - δ') ξ)
  M_hi_symm_rep : ∀ v ξ, m_lo.src.rel v ξ → m_hi.src.rel (M_hi.symm v) (mulAlong (δ' - δ) ξ)
  N_hi_rep : ∀ w η, m_hi.tgt.rel w η → m_lo.tgt.rel (N_hi w) (mulForms (δ - δ') η)
  N_hi_symm_rep : ∀ v η, m_lo.tgt.rel v η → m_hi.tgt.rel (N_hi.symm v) (mulForms (δ' - δ) η)
  Ws : unitInterval → Type
  normedWs : ∀ s, NormedAddCommGroup (Ws s)
  spaceWs : ∀ s, NormedSpace ℝ (Ws s)
  completeWs : ∀ s, CompleteSpace (Ws s)
  Ys : unitInterval → Type
  normedYs : ∀ s, NormedAddCommGroup (Ys s)
  spaceYs : ∀ s, NormedSpace ℝ (Ys s)
  completeYs : ∀ s, CompleteSpace (Ys s)
  src : ∀ s : unitInterval,
    FloerSourceModel (withWeightDatum m_hi.stage.includeData.1
      (show 0 < δ' + (s : ℝ) * (δ - δ') by nlinarith [s.2.1, s.2.2])
      (show δ' + (s : ℝ) * (δ - δ') ≤ δ by nlinarith [s.2.1, s.2.2])) (Ws s)
  tgt : ∀ s : unitInterval,
    FloerTargetModel (withWeightDatum m_hi.stage.includeData.1
      (show 0 < δ' + (s : ℝ) * (δ - δ') by nlinarith [s.2.1, s.2.2])
      (show δ' + (s : ℝ) * (δ - δ') ≤ δ by nlinarith [s.2.1, s.2.2])) (Ys s)
  op : ∀ s, Ws s →L[ℝ] Ys s
  models : ∀ s, IsFloerLinearizationOn (src s) (tgt s) (op s)
  fred : ∀ s, fredholmCondition (op s)
  Ms : ∀ s, Ws s ≃L[ℝ] m_lo.W
  Ns : ∀ s, Ys s ≃L[ℝ] m_lo.Y
  Ms_rep : ∀ s w ξ, (src s).rel w ξ →
    m_lo.src.rel (Ms s w) (mulAlong ((δ' + (s : ℝ) * (δ - δ')) - δ') ξ)
  Ms_symm_rep : ∀ s v ξ, m_lo.src.rel v ξ →
    (src s).rel ((Ms s).symm v) (mulAlong (δ' - (δ' + (s : ℝ) * (δ - δ'))) ξ)
  Ns_rep : ∀ s w η, (tgt s).rel w η →
    m_lo.tgt.rel (Ns s w) (mulForms ((δ' + (s : ℝ) * (δ - δ')) - δ') η)
  Ns_symm_rep : ∀ s v η, m_lo.tgt.rel v η →
    (tgt s).rel ((Ns s).symm v) (mulForms (δ' - (δ' + (s : ℝ) * (δ - δ'))) η)
  affine : ∀ s : unitInterval,
    conjugated (op s) (Ms s) (Ns s) = m_lo.op + (s : ℝ) • (conjugated m_hi.op M_hi N_hi - m_lo.op)

attribute [instance] WeightRay.normedWs WeightRay.spaceWs WeightRay.completeWs
  WeightRay.normedYs WeightRay.spaceYs WeightRay.completeYs

private structure WeightSlice (x : FloerOperatorDatum) where
  W : Type
  normedW : NormedAddCommGroup W
  spaceW : NormedSpace ℝ W
  completeW : CompleteSpace W
  Y : Type
  normedY : NormedAddCommGroup Y
  spaceY : NormedSpace ℝ Y
  completeY : CompleteSpace Y
  src : letI := normedW; letI := spaceW; FloerSourceModel x W
  tgt : letI := normedY; letI := spaceY; FloerTargetModel x Y
  op : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY; W →L[ℝ] Y
  models : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY;
    IsFloerLinearizationOn src tgt op
  fred : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY;
    fredholmCondition op

attribute [instance] WeightSlice.normedW WeightSlice.spaceW WeightSlice.completeW
  WeightSlice.normedY WeightSlice.spaceY WeightSlice.completeY

private structure FibreAt (x : FloerOperatorDatum)
    (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : W →L[ℝ] Y) where
  Ws : Type
  normedWs : NormedAddCommGroup Ws
  spaceWs : NormedSpace ℝ Ws
  Ys : Type
  normedYs : NormedAddCommGroup Ys
  spaceYs : NormedSpace ℝ Ys
  src : letI := normedWs; letI := spaceWs; FloerSourceModel x Ws
  tgt : letI := normedYs; letI := spaceYs; FloerTargetModel x Ys
  op : letI := normedWs; letI := spaceWs; letI := normedYs; letI := spaceYs; Ws →L[ℝ] Ys
  models : letI := normedWs; letI := spaceWs; letI := normedYs; letI := spaceYs;
    IsFloerLinearizationOn src tgt op
  Φ : letI := normedWs; letI := spaceWs; W ≃L[ℝ] Ws
  Ψ : letI := normedYs; letI := spaceYs; Y ≃L[ℝ] Ys
  path_eq : letI := normedWs; letI := spaceWs; letI := normedYs; letI := spaceYs;
    P = conjugated op Φ.symm Ψ.symm
  fred : fredholmCondition P

attribute [instance] FibreAt.normedWs FibreAt.spaceWs FibreAt.normedYs FibreAt.spaceYs

private def FibreAt.castDatum {x x' : FloerOperatorDatum} (h : x = x')
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P P' : W →L[ℝ] Y} (hP : P = P') (F : FibreAt x W Y P) : FibreAt x' W Y P' :=
  h ▸ hP ▸ F

private lemma FibreAt.castDatum_src_rel {x x' : FloerOperatorDatum} (h : x = x')
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P P' : W →L[ℝ] Y} (hP : P = P') (F : FibreAt x W Y P)
    {w : W} {ξ : FloerAlong x'.raw} {ξ' : FloerAlong x.raw} (hξ : HEq ξ ξ') :
    (F.castDatum h hP).src.rel ((F.castDatum h hP).Φ w) ξ ↔ F.src.rel (F.Φ w) ξ' := by
  subst h; subst hP; cases hξ; rfl

private lemma FibreAt.castDatum_tgt_rel {x x' : FloerOperatorDatum} (h : x = x')
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P P' : W →L[ℝ] Y} (hP : P = P') (F : FibreAt x W Y P)
    {w : Y} {η : FloerForms x'.raw} {η' : FloerForms x.raw} (hη : HEq η η') :
    (F.castDatum h hP).tgt.rel ((F.castDatum h hP).Ψ w) η ↔ F.tgt.rel (F.Ψ w) η' := by
  subst h; subst hP; cases hη; rfl

private noncomputable def mkWeightSlice (x : FloerOperatorDatum) : WeightSlice x := by
  have h : Nonempty (WeightSlice x) := by
    obtain ⟨W, Y, instWg, instWs, instYg, instYs, op, hWc, hYc, src, tgt, hmod⟩ :=
      FloerDerivative.existence x
    letI := instWg; letI := instWs; letI := instYg; letI := instYs
    exact ⟨⟨W, instWg, instWs, hWc, Y, instYg, instYs, hYc, src, tgt, op, hmod,
      FloerOperatorFredholm.proved x W Y src tgt op hmod⟩⟩
  exact Classical.choice h

private noncomputable def mkWeightRay {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hlt : δ' < δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    WeightRay hδ' hlt m_hi m_lo := by
  let x := m_hi.stage.includeData.1
  have hx_lo : withWeightDatum x hδ' hlt.le = m_lo.stage.includeData.1 :=
    withWeightDatum_eq_includeData hδ' hlt.le hp hm
  have hx_hi : withWeightDatum x x.raw.small.2.1 le_rfl = x := withWeightDatum_self x
  let ms_lo : FloerSourceModel (withWeightDatum x hδ' hlt.le) m_lo.W := hx_lo.symm ▸ m_lo.src
  let mt_lo : FloerTargetModel (withWeightDatum x hδ' hlt.le) m_lo.Y := hx_lo.symm ▸ m_lo.tgt
  have hmod_lo : IsFloerLinearizationOn ms_lo mt_lo m_lo.op :=
    isFloerLinearizationOn_cast hx_lo.symm m_lo.models
  let ms_hi : FloerSourceModel (withWeightDatum x x.raw.small.2.1 le_rfl) m_hi.W := hx_hi.symm ▸ m_hi.src
  let mt_hi : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) m_hi.Y := hx_hi.symm ▸ m_hi.tgt
  have hmod_hi : IsFloerLinearizationOn ms_hi mt_hi m_hi.op :=
    isFloerLinearizationOn_cast hx_hi.symm m_hi.models
  have hM_hi := source_mul_iso_any ms_lo ms_hi
  have hN_hi := target_mul_iso_any mt_lo mt_hi
  let M_hi := hM_hi.choose
  let N_hi := hN_hi.choose
  have hM_hi_fwd : ∀ w ξ, m_hi.src.rel w ξ → m_lo.src.rel (M_hi w) (mulAlong (δ - δ') ξ) :=
    fun w ξ hξ => (src_rel_cast hx_lo.symm HEq.rfl).mp
      (hM_hi.choose_spec.1 w ξ ((src_rel_cast hx_hi.symm HEq.rfl).mpr hξ))
  have hM_hi_bwd : ∀ v ξ, m_lo.src.rel v ξ → m_hi.src.rel (M_hi.symm v) (mulAlong (δ' - δ) ξ) :=
    fun v ξ hξ => (src_rel_cast hx_hi.symm HEq.rfl).mp
      (hM_hi.choose_spec.2 v ξ ((src_rel_cast hx_lo.symm HEq.rfl).mpr hξ))
  have hN_hi_fwd : ∀ w η, m_hi.tgt.rel w η → m_lo.tgt.rel (N_hi w) (mulForms (δ - δ') η) :=
    fun w η hη => (tgt_rel_cast hx_lo.symm HEq.rfl).mp
      (hN_hi.choose_spec.1 w η ((tgt_rel_cast hx_hi.symm HEq.rfl).mpr hη))
  have hN_hi_bwd : ∀ v η, m_lo.tgt.rel v η → m_hi.tgt.rel (N_hi.symm v) (mulForms (δ' - δ) η) :=
    fun v η hη => (tgt_rel_cast hx_hi.symm HEq.rfl).mp
      (hN_hi.choose_spec.2 v η ((tgt_rel_cast hx_lo.symm HEq.rfl).mpr hη))
  have hδs_pos : ∀ s : unitInterval, 0 < δ' + (s : ℝ) * (δ - δ') := fun s => by
    nlinarith [s.2.1, s.2.2]
  have hδs_le : ∀ s : unitInterval, δ' + (s : ℝ) * (δ - δ') ≤ δ := fun s => by
    nlinarith [s.2.1, s.2.2]
  let sl := fun s : unitInterval => mkWeightSlice (withWeightDatum x (hδs_pos s) (hδs_le s))
  let Ws := fun s => (sl s).W
  let Ys := fun s => (sl s).Y
  let instWg := fun s => (sl s).normedW
  let instWs := fun s => (sl s).spaceW
  let hWc := fun s => (sl s).completeW
  let instYg := fun s => (sl s).normedY
  let instYs := fun s => (sl s).spaceY
  let hYc := fun s => (sl s).completeY
  let srcs := fun s => (sl s).src
  let tgts := fun s => (sl s).tgt
  let ops := fun s => (sl s).op
  have hmods : ∀ s, IsFloerLinearizationOn (srcs s) (tgts s) (ops s) := fun s => (sl s).models
  have hfreds : ∀ s, fredholmCondition (ops s) := fun s => (sl s).fred
  have hMs : ∀ s, ∃ e : Ws s ≃L[ℝ] m_lo.W,
      (∀ w ξ, (srcs s).rel w ξ → ms_lo.rel (e w) (mulAlong ((δ' + (s : ℝ) * (δ - δ')) - δ') ξ)) ∧
      (∀ v ξ, ms_lo.rel v ξ → (srcs s).rel (e.symm v) (mulAlong (δ' - (δ' + (s : ℝ) * (δ - δ'))) ξ)) :=
    fun s => source_mul_iso_any ms_lo (srcs s)
  have hNs : ∀ s, ∃ e : Ys s ≃L[ℝ] m_lo.Y,
      (∀ w η, (tgts s).rel w η → mt_lo.rel (e w) (mulForms ((δ' + (s : ℝ) * (δ - δ')) - δ') η)) ∧
      (∀ v η, mt_lo.rel v η → (tgts s).rel (e.symm v) (mulForms (δ' - (δ' + (s : ℝ) * (δ - δ'))) η)) :=
    fun s => target_mul_iso_any mt_lo (tgts s)
  let Ms := fun s => (hMs s).choose
  let Ns := fun s => (hNs s).choose
  refine
    { M_hi := M_hi
      N_hi := N_hi
      M_hi_rep := hM_hi_fwd
      M_hi_symm_rep := hM_hi_bwd
      N_hi_rep := hN_hi_fwd
      N_hi_symm_rep := hN_hi_bwd
      Ws := Ws
      normedWs := instWg
      spaceWs := instWs
      completeWs := hWc
      Ys := Ys
      normedYs := instYg
      spaceYs := instYs
      completeYs := hYc
      src := srcs
      tgt := tgts
      op := ops
      models := hmods
      fred := hfreds
      Ms := Ms
      Ns := Ns
      Ms_rep := fun s w ξ hξ =>
        (src_rel_cast hx_lo.symm HEq.rfl).mp ((hMs s).choose_spec.1 w ξ hξ)
      Ms_symm_rep := fun s v ξ hξ =>
        (hMs s).choose_spec.2 v ξ ((src_rel_cast hx_lo.symm HEq.rfl).mpr hξ)
      Ns_rep := fun s w η hη =>
        (tgt_rel_cast hx_lo.symm HEq.rfl).mp ((hNs s).choose_spec.1 w η hη)
      Ns_symm_rep := fun s v η hη =>
        (hNs s).choose_spec.2 v η ((tgt_rel_cast hx_lo.symm HEq.rfl).mpr hη)
      affine := fun s =>
        affine_conj_eq hδ' hlt (hδs_pos s) (hδs_le s) rfl
          ms_lo mt_lo ms_hi mt_hi (srcs s) (tgts s)
          m_lo.op hmod_lo m_hi.op hmod_hi (ops s) (hmods s)
          M_hi hM_hi.choose_spec.2 N_hi hN_hi.choose_spec.1
          (Ms s) (hMs s).choose_spec.2 (Ns s) (hNs s).choose_spec.1 }

/-! ### Three-piece reparametrizations of `unitInterval` -/

private def seg1 (u : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (1 - 3 * (u : ℝ))), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private def seg2 (u : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (3 * (u : ℝ) - 1)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private def seg3 (u : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (3 * (u : ℝ) - 2)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_seg1 : Continuous seg1 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)))) _

private lemma continuous_seg2 : Continuous seg2 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _

private lemma continuous_seg3 : Continuous seg3 :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_subtype_val).sub continuous_const))) _

private lemma seg1_val {u : unitInterval} (hu : (u : ℝ) ≤ 1 / 3) :
    (seg1 u : ℝ) = 1 - 3 * (u : ℝ) := by
  have h0 : 0 ≤ 1 - 3 * (u : ℝ) := by linarith
  have h1 : 1 - 3 * (u : ℝ) ≤ 1 := by linarith [u.2.1]
  simp [seg1, min_eq_right h1, max_eq_right h0]

private lemma seg2_val {u : unitInterval} (h1 : 1 / 3 ≤ (u : ℝ)) (h2 : (u : ℝ) ≤ 2 / 3) :
    (seg2 u : ℝ) = 3 * (u : ℝ) - 1 := by
  have ha : 0 ≤ 3 * (u : ℝ) - 1 := by linarith
  have hb : 3 * (u : ℝ) - 1 ≤ 1 := by linarith
  simp [seg2, min_eq_right hb, max_eq_right ha]

private lemma seg3_val {u : unitInterval} (hu : 2 / 3 ≤ (u : ℝ)) :
    (seg3 u : ℝ) = 3 * (u : ℝ) - 2 := by
  have ha : 0 ≤ 3 * (u : ℝ) - 2 := by linarith
  have hb : 3 * (u : ℝ) - 2 ≤ 1 := by linarith [u.2.2]
  simp [seg3, min_eq_right hb, max_eq_right ha]

private lemma seg1_zero : seg1 0 = 1 := Subtype.ext (by dsimp [seg1]; norm_num)
private lemma seg1_third {u : unitInterval} (hu : (u : ℝ) = 1 / 3) : seg1 u = 0 :=
  Subtype.ext (by dsimp [seg1]; rw [hu]; norm_num)
private lemma seg2_third {u : unitInterval} (hu : (u : ℝ) = 1 / 3) : seg2 u = 0 :=
  Subtype.ext (by dsimp [seg2]; rw [hu]; norm_num)
private lemma seg2_twothirds {u : unitInterval} (hu : (u : ℝ) = 2 / 3) : seg2 u = 1 :=
  Subtype.ext (by dsimp [seg2]; rw [hu]; norm_num)
private lemma seg3_twothirds {u : unitInterval} (hu : (u : ℝ) = 2 / 3) : seg3 u = 0 :=
  Subtype.ext (by dsimp [seg3]; rw [hu]; norm_num)
private lemma seg3_one : seg3 1 = 1 := Subtype.ext (by dsimp [seg3]; norm_num)

/-- Pasting lemma for three continuous maps on `[0, 1/3]`, `[1/3, 2/3]`, `[2/3, 1]`
inside `unitInterval`. -/
private lemma continuous_three_piece {X : Type*} [TopologicalSpace X]
    (f₁ f₂ f₃ : unitInterval → X)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h12 : ∀ u : unitInterval, (u : ℝ) = 1 / 3 → f₁ u = f₂ u)
    (h23 : ∀ u : unitInterval, (u : ℝ) = 2 / 3 → f₂ u = f₃ u) :
    Continuous (fun u : unitInterval =>
      if (u : ℝ) ≤ 1 / 3 then f₁ u else if (u : ℝ) ≤ 2 / 3 then f₂ u else f₃ u) := by
  have h23_cont : Continuous (fun u : unitInterval => if (u : ℝ) ≤ 2 / 3 then f₂ u else f₃ u) :=
    Continuous.if_le hf₂ hf₃ continuous_subtype_val continuous_const (fun u hu => h23 u hu)
  refine Continuous.if_le hf₁ h23_cont continuous_subtype_val continuous_const fun u hu => ?_
  have hle : (u : ℝ) ≤ 2 / 3 := by linarith
  rw [if_pos hle]
  exact h12 u hu

/-- Pasting lemma for `ContinuousOn` on `unitInterval × PlaneCoord` split at `u = 1/3` and `u = 2/3`. -/
private lemma continuousOn_three_piece {X : Type*} [TopologicalSpace X]
    {S : Set (unitInterval × PlaneCoord)}
    (f₁ f₂ f₃ : unitInterval × PlaneCoord → X)
    (hf₁ : ContinuousOn f₁ (S ∩ {z | (z.1 : ℝ) ≤ 1 / 3}))
    (hf₂ : ContinuousOn f₂ (S ∩ {z | 1 / 3 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 2 / 3}))
    (hf₃ : ContinuousOn f₃ (S ∩ {z | 2 / 3 ≤ (z.1 : ℝ)}))
    (h12 : ∀ z ∈ S, (z.1 : ℝ) = 1 / 3 → f₁ z = f₂ z)
    (h23 : ∀ z ∈ S, (z.1 : ℝ) = 2 / 3 → f₂ z = f₃ z) :
    ContinuousOn (fun z : unitInterval × PlaneCoord =>
      if (z.1 : ℝ) ≤ 1 / 3 then f₁ z else if (z.1 : ℝ) ≤ 2 / 3 then f₂ z else f₃ z) S := by
  let g : unitInterval × PlaneCoord → X := fun z =>
    if (z.1 : ℝ) ≤ 1 / 3 then f₁ z else if (z.1 : ℝ) ≤ 2 / 3 then f₂ z else f₃ z
  rw [continuousOn_iff_continuous_restrict]
  let A : Set S := {z | (z.1.1 : ℝ) ≤ 1 / 3}
  let B : Set S := {z | 1 / 3 ≤ (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) ≤ 2 / 3}
  let C : Set S := {z | 2 / 3 ≤ (z.1.1 : ℝ)}
  have hA : IsClosed A :=
    isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
  have hB : IsClosed B :=
    (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).inter
      (isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) continuous_const)
  have hC : IsClosed C :=
    isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hcov : A ∪ (B ∪ C) = Set.univ := by
    ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, C, Set.mem_setOf_eq]
    by_cases h1 : (z.1.1 : ℝ) ≤ 1 / 3
    · exact Or.inl h1
    · by_cases h2 : (z.1.1 : ℝ) ≤ 2 / 3
      · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (le_of_not_ge h2))
  have hgA : ContinuousOn (S.restrict g) A := by
    have h1 : ContinuousOn (fun z : S => f₁ z.1) A :=
      hf₁.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.2, hz⟩)
    refine h1.congr fun z hz => ?_
    dsimp only [A, Set.mem_setOf_eq] at hz
    change (if (z.1.1 : ℝ) ≤ 1 / 3 then f₁ z.1 else _) = f₁ z.1
    rw [if_pos hz]
  have hgB : ContinuousOn (S.restrict g) B := by
    have h2 : ContinuousOn (fun z : S => f₂ z.1) B :=
      hf₂.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.2, hz⟩)
    refine h2.congr fun z hz => ?_
    dsimp only [B, Set.mem_setOf_eq] at hz
    change (if (z.1.1 : ℝ) ≤ 1 / 3 then f₁ z.1 else if (z.1.1 : ℝ) ≤ 2 / 3 then f₂ z.1 else f₃ z.1) = f₂ z.1
    by_cases h1 : (z.1.1 : ℝ) ≤ 1 / 3
    · rw [if_pos h1]
      exact h12 z.1 z.2 (le_antisymm h1 hz.1)
    · rw [if_neg h1, if_pos hz.2]
  have hgC : ContinuousOn (S.restrict g) C := by
    have h3 : ContinuousOn (fun z : S => f₃ z.1) C :=
      hf₃.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.2, hz⟩)
    refine h3.congr fun z hz => ?_
    dsimp only [C, Set.mem_setOf_eq] at hz
    change (if (z.1.1 : ℝ) ≤ 1 / 3 then f₁ z.1 else if (z.1.1 : ℝ) ≤ 2 / 3 then f₂ z.1 else f₃ z.1) = f₃ z.1
    have h1 : ¬ (z.1.1 : ℝ) ≤ 1 / 3 := by linarith
    rw [if_neg h1]
    by_cases h2 : (z.1.1 : ℝ) ≤ 2 / 3
    · rw [if_pos h2]
      exact h23 z.1 z.2 (le_antisymm h2 hz)
    · rw [if_neg h2]
  rw [continuous_iff_isClosed]
  intro K hK
  have hpre : S.restrict g ⁻¹' K =
      (A ∩ S.restrict g ⁻¹' K) ∪ ((B ∩ S.restrict g ⁻¹' K) ∪ (C ∩ S.restrict g ⁻¹' K)) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff]
    have hmem : z ∈ A ∪ (B ∪ C) := by rw [hcov]; trivial
    rcases hmem with h | h | h <;> tauto
  rw [hpre]
  exact (hgA.preimage_isClosed_of_isClosed hA hK).union
    ((hgB.preimage_isClosed_of_isClosed hB hK).union (hgC.preimage_isClosed_of_isClosed hC hK))

/-! ### Main weight-lifting theorem -/

set_option maxHeartbeats 800000 in
private theorem proved_of_rays
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hlt : δ' < δ)
    (m base : FloerModelledDatum T p q k δ)
    (m' base' : FloerModelledDatum T p q k δ')
    (hmp : m'.stage.path = m.stage.path) (hmm : m'.stage.map = m.stage.map)
    (hbp : base'.stage.path = base.stage.path) (hbm : base'.stage.map = base.stage.map)
    (t : FloerTransport m' base')
    (ray_m : WeightRay hδ' hlt m m')
    (ray_b : WeightRay hδ' hlt base base') :
    Nonempty (FloerTransport m base) := by
    obtain ⟨fam⟩ := t.geometric
    let R_all : ℕ := max m.R (max base.R fam.R)
    have hRm : m.R ≤ R_all := le_max_left _ _
    have hRb : base.R ≤ R_all := (le_max_left _ _).trans (le_max_right _ _)
    have hRf : fam.R ≤ R_all := (le_max_right _ _).trans (le_max_right _ _)
    let entry : m.W ≃L[ℝ] t.W := ray_m.M_hi.trans t.entry
    let ex : m.Y ≃L[ℝ] t.Y := ray_m.N_hi.trans t.exit
    let entry' : base.W ≃L[ℝ] t.W := ray_b.M_hi.trans t.entry'
    let ex' : base.Y ≃L[ℝ] t.Y := ray_b.N_hi.trans t.exit'
    let conj := mkConjugation m.op m.fredholm entry ex
    let conj' := mkConjugation base.op base.fredholm entry' ex'
    -- Piece-wise weight function
    let wFun : unitInterval → ℝ := fun u =>
      if (u : ℝ) ≤ 1 / 3 then δ' + (seg1 u : ℝ) * (δ - δ')
      else if (u : ℝ) ≤ 2 / 3 then fam.weight (seg2 u)
      else δ' + (seg3 u : ℝ) * (δ - δ')
    have hw_cont : Continuous wFun :=
      continuous_three_piece
        (fun u => δ' + (seg1 u : ℝ) * (δ - δ'))
        (fun u => fam.weight (seg2 u))
        (fun u => δ' + (seg3 u : ℝ) * (δ - δ'))
        (continuous_const.add ((continuous_subtype_val.comp continuous_seg1).mul continuous_const))
        (fam.continuous_weight.comp continuous_seg2)
        (continuous_const.add ((continuous_subtype_val.comp continuous_seg3).mul continuous_const))
        (fun u hu => by dsimp only; rw [seg1_third hu, seg2_third hu, fam.weight_zero]; simp)
        (fun u hu => by dsimp only; rw [seg2_twothirds hu, seg3_twothirds hu, fam.weight_one]; simp)
    have hw_seg1 : ∀ {u : unitInterval}, (u : ℝ) ≤ 1 / 3 →
        wFun u = δ' + (seg1 u : ℝ) * (δ - δ') := fun {u} h1 => by
      dsimp only [wFun]; rw [if_pos h1]
    have hw_seg2 : ∀ {u : unitInterval}, ¬ (u : ℝ) ≤ 1 / 3 → (u : ℝ) ≤ 2 / 3 →
        wFun u = fam.weight (seg2 u) := fun {u} h1 h2 => by
      dsimp only [wFun]; rw [if_neg h1, if_pos h2]
    have hw_seg3 : ∀ {u : unitInterval}, ¬ (u : ℝ) ≤ 1 / 3 → ¬ (u : ℝ) ≤ 2 / 3 →
        wFun u = δ' + (seg3 u : ℝ) * (δ - δ') := fun {u} h1 h2 => by
      dsimp only [wFun]; rw [if_neg h1, if_neg h2]
    have hw0 : wFun 0 = δ := by
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      rw [hw_seg1 h0, seg1_zero]; norm_num
    have hw1 : wFun 1 = δ := by
      have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
      rw [hw_seg3 h1 h2, seg3_one]; norm_num
    have hmin_le_δ' : fam.minWeight ≤ δ' := by
      have := fam.minWeight_le 0; rwa [fam.weight_zero] at this
    have hw_min : ∀ u, fam.minWeight ≤ wFun u := by
      intro u; dsimp only [wFun]
      split_ifs with h1 h2
      · nlinarith [(seg1 u).2.1]
      · exact fam.minWeight_le (seg2 u)
      · nlinarith [(seg3 u).2.1]
    -- Operator path P : unitInterval → (t.W →L[ℝ] t.Y)
    let P0 : t.W →L[ℝ] t.Y := conjugated m.op entry ex
    let P_m' : t.W →L[ℝ] t.Y := conjugated m'.op t.entry t.exit
    let P_b' : t.W →L[ℝ] t.Y := conjugated base'.op t.entry' t.exit'
    let P1 : t.W →L[ℝ] t.Y := conjugated base.op entry' ex'
    have hP0_eq : P0 = conjugated (conjugated m.op ray_m.M_hi ray_m.N_hi) t.entry t.exit := by
      ext w; rfl
    have hP1_eq : P1 = conjugated (conjugated base.op ray_b.M_hi ray_b.N_hi) t.entry' t.exit' := by
      ext w; rfl
    let Pfun : unitInterval → (t.W →L[ℝ] t.Y) := fun u =>
      if (u : ℝ) ≤ 1 / 3 then P_m' + (seg1 u : ℝ) • (P0 - P_m')
      else if (u : ℝ) ≤ 2 / 3 then (t.path (seg2 u)).1
      else P_b' + (seg3 u : ℝ) • (P1 - P_b')
    have hP_cont : Continuous Pfun :=
      continuous_three_piece
        (fun u => P_m' + (seg1 u : ℝ) • (P0 - P_m'))
        (fun u => (t.path (seg2 u)).1)
        (fun u => P_b' + (seg3 u : ℝ) • (P1 - P_b'))
        (continuous_const.add ((continuous_subtype_val.comp continuous_seg1).smul continuous_const))
        (continuous_subtype_val.comp (t.path.continuous.comp continuous_seg2))
        (continuous_const.add ((continuous_subtype_val.comp continuous_seg3).smul continuous_const))
        (fun u hu => by
          dsimp only
          rw [seg1_third hu, seg2_third hu]
          have hs : (t.path 0).1 = P_m' := congrArg Subtype.val t.path.source
          simp [hs, P_m'])
        (fun u hu => by
          dsimp only
          rw [seg2_twothirds hu, seg3_twothirds hu]
          have ht' : (t.path 1).1 = P_b' := congrArg Subtype.val t.path.target
          simp [ht', P_b'])
    -- Stages, spaces, models, operators, Φ, Ψ on each piece
    have hseg1_pos : ∀ u : unitInterval, 0 < δ' + (seg1 u : ℝ) * (δ - δ') := fun u => by
      nlinarith [(seg1 u).2.1]
    have hseg1_le : ∀ u : unitInterval, δ' + (seg1 u : ℝ) * (δ - δ') ≤ δ := fun u => by
      nlinarith [(seg1 u).2.2]
    have hseg3_pos : ∀ u : unitInterval, 0 < δ' + (seg3 u : ℝ) * (δ - δ') := fun u => by
      nlinarith [(seg3 u).2.1]
    have hseg3_le : ∀ u : unitInterval, δ' + (seg3 u : ℝ) * (δ - δ') ≤ δ := fun u => by
      nlinarith [(seg3 u).2.2]
    let stageFun : ∀ u : unitInterval, FloerStage T p q k (wFun u) R_all := fun u =>
      if h1 : (u : ℝ) ≤ 1 / 3 then
        castStage (hw_seg1 h1).symm
          (enlargeStage hRm (shrinkStage (hseg1_pos u) (hseg1_le u) m.stage))
      else if h2 : (u : ℝ) ≤ 2 / 3 then
        castStage (hw_seg2 h1 h2).symm
          (enlargeStage hRf (fam.stage (seg2 u)))
      else
        castStage (hw_seg3 h1 h2).symm
          (enlargeStage hRb (shrinkStage (hseg3_pos u) (hseg3_le u) base.stage))
    have hstage_view : ∀ u : unitInterval, (stageFun u).view =
        if (u : ℝ) ≤ 1 / 3 then m.stage.view
        else if (u : ℝ) ≤ 2 / 3 then (fam.stage (seg2 u)).view
        else base.stage.view := by
      intro u; dsimp only [stageFun]
      split_ifs with h1 h2
      · rw [castStage_view]; rfl
      · rw [castStage_view]; rfl
      · rw [castStage_view]; rfl
    have hstage_inc : ∀ u : unitInterval,
        (stageFun u).includeData.1 =
          if (u : ℝ) ≤ 1 / 3 then
            withWeightDatum m.stage.includeData.1 (hseg1_pos u) (hseg1_le u)
          else if (u : ℝ) ≤ 2 / 3 then
            (fam.stage (seg2 u)).includeData.1
          else
            withWeightDatum base.stage.includeData.1 (hseg3_pos u) (hseg3_le u) := by
      intro u; dsimp only [stageFun]
      split_ifs with h1 h2
      · rw [castStage_includeData]; rfl
      · rw [castStage_includeData]; rfl
      · rw [castStage_includeData]; rfl
    have hcont_data : @Continuous unitInterval (FloerPair T p q) _
        (TopologicalSpace.generateFrom
          {s | FloerBasic (T := T) (p := p) (q := q) k fam.minWeight (fun _ => Set.univ) 0 s})
        (fun u => (stageFun u).view) := by
      letI : TopologicalSpace (FloerPair T p q) := TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k fam.minWeight (fun _ => Set.univ) 0 s}
      have heq : (fun u : unitInterval => (stageFun u).view) =
          (fun u : unitInterval => if (u : ℝ) ≤ 1 / 3 then m.stage.view
            else if (u : ℝ) ≤ 2 / 3 then (fam.stage (seg2 u)).view
            else base.stage.view) := funext hstage_view
      rw [heq]
      refine continuous_three_piece (fun _ => m.stage.view) (fun u => (fam.stage (seg2 u)).view)
        (fun _ => base.stage.view) continuous_const
        (fam.continuous_data.comp continuous_seg2) continuous_const ?_ ?_
      · intro u hu
        dsimp only
        rw [seg2_third hu]
        exact Prod.ext (fam.path_zero.trans hmp).symm (fam.map_zero.trans hmm).symm
      · intro u hu
        dsimp only
        rw [seg2_twothirds hu]
        exact Prod.ext (fam.path_one.trans hbp) (fam.map_one.trans hbm)
    -- Spaces, models, operators, Φ, Ψ bundled via FibreAt
    letI := fam.normedWs
    letI := fam.spaceWs
    letI := fam.normedYs
    letI := fam.spaceYs
    have hP_seg1 : ∀ {u : unitInterval}, (u : ℝ) ≤ 1 / 3 →
        Pfun u = P_m' + (seg1 u : ℝ) • (P0 - P_m') := fun {u} h1 => by
      dsimp only [Pfun]; rw [if_pos h1]
    have hP_seg2 : ∀ {u : unitInterval}, ¬ (u : ℝ) ≤ 1 / 3 → (u : ℝ) ≤ 2 / 3 →
        Pfun u = (t.path (seg2 u)).1 := fun {u} h1 h2 => by
      dsimp only [Pfun]; rw [if_neg h1, if_pos h2]
    have hP_seg3 : ∀ {u : unitInterval}, ¬ (u : ℝ) ≤ 1 / 3 → ¬ (u : ℝ) ≤ 2 / 3 →
        Pfun u = P_b' + (seg3 u : ℝ) • (P1 - P_b') := fun {u} h1 h2 => by
      dsimp only [Pfun]; rw [if_neg h1, if_neg h2]
    have hinc_seg1 : ∀ {u : unitInterval}, (u : ℝ) ≤ 1 / 3 →
        withWeightDatum m.stage.includeData.1 (hseg1_pos u) (hseg1_le u) = (stageFun u).includeData.1 :=
      fun {u} h1 => by rw [hstage_inc u, if_pos h1]
    have hinc_seg2 : ∀ {u : unitInterval}, ¬ (u : ℝ) ≤ 1 / 3 → (u : ℝ) ≤ 2 / 3 →
        (fam.stage (seg2 u)).includeData.1 = (stageFun u).includeData.1 :=
      fun {u} h1 h2 => by rw [hstage_inc u, if_neg h1, if_pos h2]
    have hinc_seg3 : ∀ {u : unitInterval}, ¬ (u : ℝ) ≤ 1 / 3 → ¬ (u : ℝ) ≤ 2 / 3 →
        withWeightDatum base.stage.includeData.1 (hseg3_pos u) (hseg3_le u) = (stageFun u).includeData.1 :=
      fun {u} h1 h2 => by rw [hstage_inc u, if_neg h1, if_neg h2]
    have hpath1 : ∀ u : unitInterval,
        P_m' + (seg1 u : ℝ) • (P0 - P_m') =
          conjugated (ray_m.op (seg1 u)) (t.entry.symm.trans (ray_m.Ms (seg1 u)).symm).symm
            (t.exit.symm.trans (ray_m.Ns (seg1 u)).symm).symm := fun u => by
      have haff := ray_m.affine (seg1 u)
      ext w
      have hstep := congrArg (fun L : m'.W →L[ℝ] m'.Y => t.exit (L (t.entry.symm w))) haff
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, map_add, map_smul, map_sub] at hstep
      simpa [P0, P_m', conjugated, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_trans_apply, entry, ex] using hstep.symm
    let fib1 : ∀ u : unitInterval,
        FibreAt (withWeightDatum m.stage.includeData.1 (hseg1_pos u) (hseg1_le u)) t.W t.Y
          (P_m' + (seg1 u : ℝ) • (P0 - P_m')) := fun u =>
      { Ws := ray_m.Ws (seg1 u)
        normedWs := ray_m.normedWs (seg1 u)
        spaceWs := ray_m.spaceWs (seg1 u)
        Ys := ray_m.Ys (seg1 u)
        normedYs := ray_m.normedYs (seg1 u)
        spaceYs := ray_m.spaceYs (seg1 u)
        src := ray_m.src (seg1 u)
        tgt := ray_m.tgt (seg1 u)
        op := ray_m.op (seg1 u)
        models := ray_m.models (seg1 u)
        Φ := t.entry.symm.trans (ray_m.Ms (seg1 u)).symm
        Ψ := t.exit.symm.trans (ray_m.Ns (seg1 u)).symm
        path_eq := hpath1 u
        fred := by
          rw [hpath1 u]
          exact (mkConjugation (ray_m.op (seg1 u)) (ray_m.fred (seg1 u)) _ _).fredholm }
    let fib2 : ∀ u : unitInterval,
        FibreAt (fam.stage (seg2 u)).includeData.1 t.W t.Y (t.path (seg2 u)).1 := fun u =>
      { Ws := fam.Ws (seg2 u)
        normedWs := fam.normedWs (seg2 u)
        spaceWs := fam.spaceWs (seg2 u)
        Ys := fam.Ys (seg2 u)
        normedYs := fam.normedYs (seg2 u)
        spaceYs := fam.spaceYs (seg2 u)
        src := fam.src (seg2 u)
        tgt := fam.tgt (seg2 u)
        op := fam.op (seg2 u)
        models := fam.models (seg2 u)
        Φ := fam.Φ (seg2 u)
        Ψ := fam.Ψ (seg2 u)
        path_eq := fam.path_eq (seg2 u)
        fred := (t.path (seg2 u)).2 }
    have hpath3 : ∀ u : unitInterval,
        P_b' + (seg3 u : ℝ) • (P1 - P_b') =
          conjugated (ray_b.op (seg3 u)) (t.entry'.symm.trans (ray_b.Ms (seg3 u)).symm).symm
            (t.exit'.symm.trans (ray_b.Ns (seg3 u)).symm).symm := fun u => by
      have haff := ray_b.affine (seg3 u)
      ext w
      have hstep := congrArg (fun L : base'.W →L[ℝ] base'.Y => t.exit' (L (t.entry'.symm w))) haff
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, map_add, map_smul, map_sub] at hstep
      simpa [P1, P_b', conjugated, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_trans_apply, entry', ex'] using hstep.symm
    let fib3 : ∀ u : unitInterval,
        FibreAt (withWeightDatum base.stage.includeData.1 (hseg3_pos u) (hseg3_le u)) t.W t.Y
          (P_b' + (seg3 u : ℝ) • (P1 - P_b')) := fun u =>
      { Ws := ray_b.Ws (seg3 u)
        normedWs := ray_b.normedWs (seg3 u)
        spaceWs := ray_b.spaceWs (seg3 u)
        Ys := ray_b.Ys (seg3 u)
        normedYs := ray_b.normedYs (seg3 u)
        spaceYs := ray_b.spaceYs (seg3 u)
        src := ray_b.src (seg3 u)
        tgt := ray_b.tgt (seg3 u)
        op := ray_b.op (seg3 u)
        models := ray_b.models (seg3 u)
        Φ := t.entry'.symm.trans (ray_b.Ms (seg3 u)).symm
        Ψ := t.exit'.symm.trans (ray_b.Ns (seg3 u)).symm
        path_eq := hpath3 u
        fred := by
          rw [hpath3 u]
          exact (mkConjugation (ray_b.op (seg3 u)) (ray_b.fred (seg3 u)) _ _).fredholm }
    let fib : ∀ u : unitInterval, FibreAt (stageFun u).includeData.1 t.W t.Y (Pfun u) := fun u =>
      if h1 : (u : ℝ) ≤ 1 / 3 then
        (fib1 u).castDatum (hinc_seg1 h1) (hP_seg1 h1).symm
      else if h2 : (u : ℝ) ≤ 2 / 3 then
        (fib2 u).castDatum (hinc_seg2 h1 h2) (hP_seg2 h1 h2).symm
      else
        (fib3 u).castDatum (hinc_seg3 h1 h2) (hP_seg3 h1 h2).symm
    have hP_fred : ∀ u, fredholmCondition (Pfun u) := fun u => (fib u).fred
    -- Build the Path in Locus t.W t.Y
    let path : Path (⟨conjugated m.op entry ex, conj.fredholm⟩ : FamilyDet.Locus t.W t.Y)
        (⟨conjugated base.op entry' ex', conj'.fredholm⟩ : FamilyDet.Locus t.W t.Y) :=
      { toFun := fun u => ⟨Pfun u, hP_fred u⟩
        continuous_toFun := hP_cont.subtype_mk hP_fred
        source' := Subtype.ext (by
          have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          dsimp only [Pfun]; rw [if_pos h0, seg1_zero]; simp [P0])
        target' := Subtype.ext (by
          have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
          dsimp only [Pfun]; rw [if_neg h1, if_neg h2, seg3_one]; simp [P1]) }
    -- Fibre transports srcTransport and tgtTransport
    have hexp_ne : ∀ α y, expWeight α y ≠ 0 := fun α y => (Real.exp_pos _).ne'
    let αFun : unitInterval → ℝ := fun u =>
      if (u : ℝ) ≤ 1 / 3 then (1 - (seg1 u : ℝ)) * (δ - δ')
      else if (u : ℝ) ≤ 2 / 3 then δ - δ'
      else (1 - (seg3 u : ℝ)) * (δ - δ')
    let srcTr : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun u y =>
      if (u : ℝ) ≤ 1 / 3 then
        scaleEquiv (expWeight ((1 - (seg1 u : ℝ)) * (δ - δ')) y) (hexp_ne _ y)
          (ContinuousLinearEquiv.refl ℝ T.E)
      else if (u : ℝ) ≤ 2 / 3 then
        scaleEquiv (expWeight (δ - δ') y) (hexp_ne _ y) (fam.srcTransport (seg2 u) y)
      else
        scaleEquiv (expWeight ((1 - (seg3 u : ℝ)) * (δ - δ')) y) (hexp_ne _ y)
          (fam.srcTransport 1 y)
    let tgtTr : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun u y =>
      if (u : ℝ) ≤ 1 / 3 then
        scaleEquiv (expWeight ((1 - (seg1 u : ℝ)) * (δ - δ')) y) (hexp_ne _ y)
          (ContinuousLinearEquiv.refl ℝ T.E)
      else if (u : ℝ) ≤ 2 / 3 then
        scaleEquiv (expWeight (δ - δ') y) (hexp_ne _ y) (fam.tgtTransport (seg2 u) y)
      else
        scaleEquiv (expWeight ((1 - (seg3 u : ℝ)) * (δ - δ')) y) (hexp_ne _ y)
          (fam.tgtTransport 1 y)
    have hsrcTr0 : ∀ y, srcTr 0 y = ContinuousLinearEquiv.refl ℝ T.E := by
      intro y
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      ext v
      simp [srcTr, if_pos h0, seg1_zero, scaleEquiv_apply, expWeight_zero]
    have htgtTr0 : ∀ y, tgtTr 0 y = ContinuousLinearEquiv.refl ℝ T.E := by
      intro y
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      ext v
      simp [tgtTr, if_pos h0, seg1_zero, scaleEquiv_apply, expWeight_zero]
    -- Helper for FloerFibreContinuous of our 3-piece scaled transport
    have hcont_tr : ∀ (orig : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)),
        (∀ y, orig 0 y = ContinuousLinearEquiv.refl ℝ T.E) →
        FloerFibreContinuous (fun s => (fam.stage s).map) orig →
        FloerFibreContinuous (fun u => (stageFun u).map)
          (fun u y =>
            if (u : ℝ) ≤ 1 / 3 then
              scaleEquiv (expWeight ((1 - (seg1 u : ℝ)) * (δ - δ')) y) (hexp_ne _ y)
                (ContinuousLinearEquiv.refl ℝ T.E)
            else if (u : ℝ) ≤ 2 / 3 then
              scaleEquiv (expWeight (δ - δ') y) (hexp_ne _ y) (orig (seg2 u) y)
            else
              scaleEquiv (expWeight ((1 - (seg3 u : ℝ)) * (δ - δ')) y) (hexp_ne _ y) (orig 1 y)) := by
      intro orig horig0 horig_cont x₁ x₂
      have hmap : ∀ u, (stageFun u).map =
          if (u : ℝ) ≤ 1 / 3 then (fam.stage 0).map
          else if (u : ℝ) ≤ 2 / 3 then (fam.stage (seg2 u)).map
          else (fam.stage 1).map := by
        intro u
        have hv := congrArg Prod.snd (hstage_view u)
        dsimp only [FloerStage.view] at hv
        rw [hv]
        split_ifs
        · exact (fam.map_zero.trans hmm).symm
        · rfl
        · exact (fam.map_one.trans hbm).symm
      have hmap0 : (stageFun 0).map = (fam.stage 0).map := by
        have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
        rw [hmap 0, if_pos h0]
      let S : Set (unitInterval × PlaneCoord) :=
        {z | floerPoint (stageFun 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
          floerPoint (stageFun z.1).map z.2 ∈ (extChartAt T.I x₂).source}
      let Sfam : Set (unitInterval × PlaneCoord) :=
        {z | floerPoint (fam.stage 0).map z.2 ∈ (extChartAt T.I x₁).source ∧
          floerPoint (fam.stage z.1).map z.2 ∈ (extChartAt T.I x₂).source}
      have hbase : ContinuousOn
          (fun z : unitInterval × PlaneCoord =>
            floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
              (floerPoint (fam.stage z.1).map z.2) (orig z.1 z.2 : T.E →L[ℝ] T.E)) Sfam :=
        horig_cont x₁ x₂
      have hexp_cont : ∀ (a : unitInterval → ℝ), Continuous a →
          Continuous (fun z : unitInterval × PlaneCoord => expWeight (a z.1) z.2) := by
        intro a ha
        unfold expWeight
        exact Real.continuous_exp.comp
          ((ha.comp continuous_fst).mul (contDiff_absSmooth.continuous.comp
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)))
      let f₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
        expWeight ((1 - (seg1 z.1 : ℝ)) * (δ - δ')) z.2 •
          floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
            (floerPoint (fam.stage 0).map z.2) (orig 0 z.2 : T.E →L[ℝ] T.E)
      let f₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
        expWeight (δ - δ') z.2 •
          floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
            (floerPoint (fam.stage (seg2 z.1)).map z.2) (orig (seg2 z.1) z.2 : T.E →L[ℝ] T.E)
      let f₃ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
        expWeight ((1 - (seg3 z.1 : ℝ)) * (δ - δ')) z.2 •
          floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
            (floerPoint (fam.stage 1).map z.2) (orig 1 z.2 : T.E →L[ℝ] T.E)
      have hf₁ : ContinuousOn f₁ (S ∩ {z | (z.1 : ℝ) ≤ 1 / 3}) := by
        refine (hexp_cont (fun u => (1 - (seg1 u : ℝ)) * (δ - δ'))
          ((continuous_const.sub (continuous_subtype_val.comp continuous_seg1)).mul continuous_const)).continuousOn.smul ?_
        have hcomp : ContinuousOn
            (fun z : unitInterval × PlaneCoord =>
              floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
                (floerPoint (fam.stage 0).map z.2) (orig 0 z.2 : T.E →L[ℝ] T.E))
            (S ∩ {z | (z.1 : ℝ) ≤ 1 / 3}) := by
          refine hbase.comp (f := fun z : unitInterval × PlaneCoord => ((0 : unitInterval), z.2))
            (continuous_const.prod_mk continuous_snd).continuousOn ?_
          rintro ⟨u, y⟩ ⟨⟨h0, hu⟩, hle1⟩
          dsimp only [Set.mem_setOf_eq] at hle1
          refine ⟨by rwa [hmap0] at h0, ?_⟩
          rw [hmap u, if_pos hle1] at hu
          exact hu
        exact hcomp
      have hf₂ : ContinuousOn f₂ (S ∩ {z | 1 / 3 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 2 / 3}) := by
        refine (hexp_cont (fun _ => δ - δ') continuous_const).continuousOn.smul ?_
        have hcomp : ContinuousOn
            (fun z : unitInterval × PlaneCoord =>
              floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
                (floerPoint (fam.stage (seg2 z.1)).map z.2) (orig (seg2 z.1) z.2 : T.E →L[ℝ] T.E))
            (S ∩ {z | 1 / 3 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ 2 / 3}) := by
          refine hbase.comp (f := fun z : unitInterval × PlaneCoord => (seg2 z.1, z.2))
            ((continuous_seg2.comp continuous_fst).prod_mk continuous_snd).continuousOn ?_
          rintro ⟨u, y⟩ ⟨⟨h0, hu⟩, hge1, hle2⟩
          dsimp only [Set.mem_setOf_eq] at hge1 hle2
          refine ⟨by rwa [hmap0] at h0, ?_⟩
          rw [hmap u] at hu
          by_cases h1 : (u : ℝ) ≤ 1 / 3
          · rw [if_pos h1] at hu
            have heq : (u : ℝ) = 1 / 3 := le_antisymm h1 hge1
            dsimp only
            rw [seg2_third heq]
            exact hu
          · rw [if_neg h1, if_pos hle2] at hu
            exact hu
        exact hcomp
      have hf₃ : ContinuousOn f₃ (S ∩ {z | 2 / 3 ≤ (z.1 : ℝ)}) := by
        refine (hexp_cont (fun u => (1 - (seg3 u : ℝ)) * (δ - δ'))
          ((continuous_const.sub (continuous_subtype_val.comp continuous_seg3)).mul continuous_const)).continuousOn.smul ?_
        have hcomp : ContinuousOn
            (fun z : unitInterval × PlaneCoord =>
              floerFibreCoord x₁ x₂ (floerPoint (fam.stage 0).map z.2)
                (floerPoint (fam.stage 1).map z.2) (orig 1 z.2 : T.E →L[ℝ] T.E))
            (S ∩ {z | 2 / 3 ≤ (z.1 : ℝ)}) := by
          refine hbase.comp (f := fun z : unitInterval × PlaneCoord => ((1 : unitInterval), z.2))
            (continuous_const.prod_mk continuous_snd).continuousOn ?_
          rintro ⟨u, y⟩ ⟨⟨h0, hu⟩, hge2⟩
          dsimp only [Set.mem_setOf_eq] at hge2
          refine ⟨by rwa [hmap0] at h0, ?_⟩
          rw [hmap u] at hu
          have h1 : ¬ (u : ℝ) ≤ 1 / 3 := by linarith
          rw [if_neg h1] at hu
          by_cases h2 : (u : ℝ) ≤ 2 / 3
          · rw [if_pos h2] at hu
            have heq : (u : ℝ) = 2 / 3 := le_antisymm h2 hge2
            rw [seg2_twothirds heq] at hu
            exact hu
          · rw [if_neg h2] at hu
            exact hu
        exact hcomp
      have hpiece := continuousOn_three_piece f₁ f₂ f₃ hf₁ hf₂ hf₃
        (fun z _ hz => by
          dsimp only [f₁, f₂]
          rw [seg1_third hz, seg2_third hz]
          simp)
        (fun z _ hz => by
          dsimp only [f₂, f₃]
          rw [seg2_twothirds hz, seg3_twothirds hz]
          simp)
      refine hpiece.congr fun z _ => ?_
      dsimp only [f₁, f₂, f₃]
      rw [hmap0, hmap z.1]
      split_ifs with h1 h2
      · rw [scaleEquiv_coe, floerFibreCoord_smul, horig0 z.2]
      · rw [scaleEquiv_coe, floerFibreCoord_smul]
      · rw [scaleEquiv_coe, floerFibreCoord_smul]
    -- Helper: transferring reps from (fam.src 1, fam.Φ 1 w) to (base'.src, t.entry'.symm w)
    have hfam1_src : ∀ (w : t.W) (ξ : PlaneCoord → T.E),
        (fam.src 1).rel (fam.Φ 1 w) ξ → base'.src.rel (t.entry'.symm w) ξ := by
      have heq : (fam.stage 1).includeData.1 = base'.stage.includeData.1 :=
        includeData_eq_of_eq' fam.weight_one fam.path_one fam.map_one
      let ms1 : FloerSourceModel base'.stage.includeData.1 (fam.Ws 1) := heq ▸ fam.src 1
      obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.1 base'.stage.includeData.1 (fam.Ws 1) base'.W ms1 base'.src
      intro w ξ hξ
      have hξ' : ms1.rel (fam.Φ 1 w) ξ := (src_rel_cast heq HEq.rfl).mpr hξ
      have h1 : base'.src.rel (e (fam.Φ 1 w)) ξ := he _ _ hξ'
      obtain ⟨ζ, hζ⟩ := base'.src.isRealization.exists_rep (t.entry'.symm w)
      have hζ1 : (fam.src 1).rel (fam.Φ 1 w) ζ := by
        simpa [t.entry'.apply_symm_apply] using fam.entry_rep' (t.entry'.symm w) ζ hζ
      have hζ1' : ms1.rel (fam.Φ 1 w) ζ := (src_rel_cast heq HEq.rfl).mpr hζ1
      have heeq : e (fam.Φ 1 w) = t.entry'.symm w :=
        base'.src.isRealization.unique _ _ _ (he _ _ hζ1') hζ
      rwa [← heeq]
    have hfam1_tgt : ∀ (w : t.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        (fam.tgt 1).rel (fam.Ψ 1 w) η → base'.tgt.rel (t.exit'.symm w) η := by
      have heq : (fam.stage 1).includeData.1 = base'.stage.includeData.1 :=
        includeData_eq_of_eq' fam.weight_one fam.path_one fam.map_one
      let mt1 : FloerTargetModel base'.stage.includeData.1 (fam.Ys 1) := heq ▸ fam.tgt 1
      obtain ⟨e, he, _⟩ := FloerModels.proved.2.2.2 base'.stage.includeData.1 (fam.Ys 1) base'.Y mt1 base'.tgt
      intro w η hη
      have hη' : mt1.rel (fam.Ψ 1 w) η := (tgt_rel_cast heq HEq.rfl).mpr hη
      have h1 : base'.tgt.rel (e (fam.Ψ 1 w)) η := he _ _ hη'
      obtain ⟨ζ, hζ⟩ := base'.tgt.isRealization.exists_rep (t.exit'.symm w)
      have hζ1 : (fam.tgt 1).rel (fam.Ψ 1 w) ζ := by
        simpa [t.exit'.apply_symm_apply] using fam.exit_rep' (t.exit'.symm w) ζ hζ
      have hζ1' : mt1.rel (fam.Ψ 1 w) ζ := (tgt_rel_cast heq HEq.rfl).mpr hζ1
      have heeq : e (fam.Ψ 1 w) = t.exit'.symm w :=
        base'.tgt.isRealization.unique _ _ _ (he _ _ hζ1') hζ
      rwa [← heeq]
    -- Helper: extracting ray_m.src 1 rel from (fib 0).src rel
    have hsrc0_eq : ∀ (w : t.W) (ξ : PlaneCoord → T.E),
        (fib 0).src.rel ((fib 0).Φ w) ξ →
          m'.src.rel (t.entry.symm w) (mulAlong (δ - δ') ξ) := by
      intro w ξ hξ
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      have hrel : (fib1 0).src.rel ((fib1 0).Φ w) ξ := by
        dsimp only [fib] at hξ
        rw [dif_pos h0] at hξ
        exact (FibreAt.castDatum_src_rel (hinc_seg1 h0) (hP_seg1 h0).symm (fib1 0) HEq.rfl).mp hξ
      have hrel1 : (ray_m.src (seg1 0)).rel ((ray_m.Ms (seg1 0)).symm (t.entry.symm w)) ξ := by
        dsimp only [fib1] at hrel
        exact hrel
      have hm' := ray_m.Ms_rep (seg1 0) _ ξ hrel1
      rw [(ray_m.Ms (seg1 0)).apply_symm_apply] at hm'
      simpa [seg1_zero] using hm'
    have htgt0_eq : ∀ (w : t.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        (fib 0).tgt.rel ((fib 0).Ψ w) η →
          m'.tgt.rel (t.exit.symm w) (mulForms (δ - δ') η) := by
      intro w η hη
      have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
      have hrel : (fib1 0).tgt.rel ((fib1 0).Ψ w) η := by
        dsimp only [fib] at hη
        rw [dif_pos h0] at hη
        exact (FibreAt.castDatum_tgt_rel (hinc_seg1 h0) (hP_seg1 h0).symm (fib1 0) HEq.rfl).mp hη
      have hrel1 : (ray_m.tgt (seg1 0)).rel ((ray_m.Ns (seg1 0)).symm (t.exit.symm w)) η := by
        dsimp only [fib1] at hrel
        exact hrel
      have hm' := ray_m.Ns_rep (seg1 0) _ η hrel1
      rw [(ray_m.Ns (seg1 0)).apply_symm_apply] at hm'
      simpa [seg1_zero] using hm'
    -- Assemble FloerTransport m base
    exact ⟨{
      W := t.W
      Y := t.Y
      entry := entry
      exit := ex
      entry' := entry'
      exit' := ex'
      conj := conj
      conj' := conj'
      path := path
      geometric := ⟨{
        weight := wFun
        continuous_weight := hw_cont
        weight_zero := hw0
        weight_one := hw1
        R := R_all
        stage := stageFun
        path_zero := by
          have hv := congrArg Prod.fst (hstage_view 0)
          have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          rw [if_pos h0] at hv
          exact hv
        map_zero := by
          have hv := congrArg Prod.snd (hstage_view 0)
          have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          rw [if_pos h0] at hv
          exact hv
        path_one := by
          have hv := congrArg Prod.fst (hstage_view 1)
          have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
          rw [if_neg h1, if_neg h2] at hv
          exact hv
        map_one := by
          have hv := congrArg Prod.snd (hstage_view 1)
          have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
          rw [if_neg h1, if_neg h2] at hv
          exact hv
        minWeight := fam.minWeight
        minWeight_pos := fam.minWeight_pos
        minWeight_le := hw_min
        continuous_data := hcont_data
        Ws := fun u => (fib u).Ws
        normedWs := fun u => (fib u).normedWs
        spaceWs := fun u => (fib u).spaceWs
        Ys := fun u => (fib u).Ys
        normedYs := fun u => (fib u).normedYs
        spaceYs := fun u => (fib u).spaceYs
        src := fun u => (fib u).src
        tgt := fun u => (fib u).tgt
        op := fun u => (fib u).op
        models := fun u => (fib u).models
        Φ := fun u => (fib u).Φ
        Ψ := fun u => (fib u).Ψ
        srcTransport := srcTr
        tgtTransport := tgtTr
        srcTransport_zero := hsrcTr0
        tgtTransport_zero := htgtTr0
        continuous_srcTransport := hcont_tr fam.srcTransport fam.srcTransport_zero fam.continuous_srcTransport
        continuous_tgtTransport := hcont_tr fam.tgtTransport fam.tgtTransport_zero fam.continuous_tgtTransport
        src_rep := fun u w ξ hξ0 => by
          have hm' := hsrc0_eq w ξ hξ0
          dsimp only [fib, srcTr]
          by_cases h1 : (u : ℝ) ≤ 1 / 3
          · rw [dif_pos h1]
            simp only [if_pos h1]
            refine (FibreAt.castDatum_src_rel (hinc_seg1 h1) (hP_seg1 h1).symm (fib1 u) HEq.rfl).mpr ?_
            have h := ray_m.Ms_symm_rep (seg1 u) (t.entry.symm w) _ hm'
            dsimp only [fib1, ContinuousLinearEquiv.trans_apply]
            convert h using 1
            funext y
            simp only [mulAlong, scaleEquiv_apply, ContinuousLinearEquiv.refl_apply, smul_smul,
              ← expWeight_add]
            congr 2; ring
          · by_cases h2 : (u : ℝ) ≤ 2 / 3
            · rw [dif_neg h1, dif_pos h2]
              simp only [if_neg h1, if_pos h2]
              refine (FibreAt.castDatum_src_rel (hinc_seg2 h1 h2) (hP_seg2 h1 h2).symm (fib2 u) HEq.rfl).mpr ?_
              have hfam0 : (fam.src 0).rel (fam.Φ 0 w) (mulAlong (δ - δ') ξ) := by
                simpa [t.entry.apply_symm_apply] using fam.entry_rep (t.entry.symm w) _ hm'
              have h := fam.src_rep (seg2 u) w _ hfam0
              dsimp only [fib2]
              convert h using 1
              funext y
              simp only [mulAlong, scaleEquiv_apply, map_smul]
            · rw [dif_neg h1, dif_neg h2]
              simp only [if_neg h1, if_neg h2]
              refine (FibreAt.castDatum_src_rel (hinc_seg3 h1 h2) (hP_seg3 h1 h2).symm (fib3 u) HEq.rfl).mpr ?_
              have hfam0 : (fam.src 0).rel (fam.Φ 0 w) (mulAlong (δ - δ') ξ) := by
                simpa [t.entry.apply_symm_apply] using fam.entry_rep (t.entry.symm w) _ hm'
              have hfam1 := fam.src_rep 1 w _ hfam0
              have hb' := hfam1_src w _ hfam1
              have h := ray_b.Ms_symm_rep (seg3 u) (t.entry'.symm w) _ hb'
              dsimp only [fib3, ContinuousLinearEquiv.trans_apply]
              convert h using 1
              funext y
              simp only [mulAlong, scaleEquiv_apply, map_smul, smul_smul, ← expWeight_add]
              congr 2; ring
        tgt_rep := fun u w η hη0 => by
          have hm' := htgt0_eq w η hη0
          dsimp only [fib, tgtTr]
          by_cases h1 : (u : ℝ) ≤ 1 / 3
          · rw [dif_pos h1]
            simp only [if_pos h1]
            refine (FibreAt.castDatum_tgt_rel (hinc_seg1 h1) (hP_seg1 h1).symm (fib1 u) HEq.rfl).mpr ?_
            have h := ray_m.Ns_symm_rep (seg1 u) (t.exit.symm w) _ hm'
            dsimp only [fib1, ContinuousLinearEquiv.trans_apply]
            convert h using 1
            funext y; ext v
            simp only [mulForms, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearEquiv.coe_coe, scaleEquiv_apply, ContinuousLinearEquiv.refl_apply,
              smul_smul, ← expWeight_add]
            congr 2; ring
          · by_cases h2 : (u : ℝ) ≤ 2 / 3
            · rw [dif_neg h1, dif_pos h2]
              simp only [if_neg h1, if_pos h2]
              refine (FibreAt.castDatum_tgt_rel (hinc_seg2 h1 h2) (hP_seg2 h1 h2).symm (fib2 u) HEq.rfl).mpr ?_
              have hfam0 : (fam.tgt 0).rel (fam.Ψ 0 w) (mulForms (δ - δ') η) := by
                simpa [t.exit.apply_symm_apply] using fam.exit_rep (t.exit.symm w) _ hm'
              have h := fam.tgt_rep (seg2 u) w _ hfam0
              dsimp only [fib2]
              convert h using 1
              funext y; ext v
              simp only [mulForms, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearEquiv.coe_coe, scaleEquiv_apply, map_smul]
            · rw [dif_neg h1, dif_neg h2]
              simp only [if_neg h1, if_neg h2]
              refine (FibreAt.castDatum_tgt_rel (hinc_seg3 h1 h2) (hP_seg3 h1 h2).symm (fib3 u) HEq.rfl).mpr ?_
              have hfam0 : (fam.tgt 0).rel (fam.Ψ 0 w) (mulForms (δ - δ') η) := by
                simpa [t.exit.apply_symm_apply] using fam.exit_rep (t.exit.symm w) _ hm'
              have hfam1 := fam.tgt_rep 1 w _ hfam0
              have hb' := hfam1_tgt w _ hfam1
              have h := ray_b.Ns_symm_rep (seg3 u) (t.exit'.symm w) _ hb'
              dsimp only [fib3, ContinuousLinearEquiv.trans_apply]
              convert h using 1
              funext y; ext v
              simp only [mulForms, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
                ContinuousLinearEquiv.coe_coe, scaleEquiv_apply, map_smul, smul_smul, ← expWeight_add]
              congr 2; ring
        entry_rep := fun w ξ hξ => by
          have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          dsimp only [fib]
          rw [dif_pos h0]
          refine (FibreAt.castDatum_src_rel (hinc_seg1 h0) (hP_seg1 h0).symm (fib1 0) HEq.rfl).mpr ?_
          have h1 : m'.src.rel (ray_m.M_hi w) (mulAlong (δ - δ') ξ) := ray_m.M_hi_rep w ξ hξ
          have h2 := ray_m.Ms_symm_rep (seg1 0) (ray_m.M_hi w) _ h1
          have harg : (t.entry.symm.trans (ray_m.Ms (seg1 0)).symm) (entry w) =
              (ray_m.Ms (seg1 0)).symm (ray_m.M_hi w) := by
            simp [entry]
          dsimp only [fib1]
          rw [harg]
          convert h2 using 1
          funext y
          simp only [mulAlong, smul_smul, ← expWeight_add, seg1_zero, Set.Icc.coe_one]
          have : δ' - (δ' + 1 * (δ - δ')) + (δ - δ') = 0 := by ring
          simp [this, expWeight_zero]
        exit_rep := fun w η hη => by
          have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          dsimp only [fib]
          rw [dif_pos h0]
          refine (FibreAt.castDatum_tgt_rel (hinc_seg1 h0) (hP_seg1 h0).symm (fib1 0) HEq.rfl).mpr ?_
          have h1 : m'.tgt.rel (ray_m.N_hi w) (mulForms (δ - δ') η) := ray_m.N_hi_rep w η hη
          have h2 := ray_m.Ns_symm_rep (seg1 0) (ray_m.N_hi w) _ h1
          have harg : (t.exit.symm.trans (ray_m.Ns (seg1 0)).symm) (ex w) =
              (ray_m.Ns (seg1 0)).symm (ray_m.N_hi w) := by
            simp [ex]
          dsimp only [fib1]
          rw [harg]
          convert h2 using 1
          funext y
          simp only [mulForms, smul_smul, ← expWeight_add, seg1_zero, Set.Icc.coe_one]
          have : δ' - (δ' + 1 * (δ - δ')) + (δ - δ') = 0 := by ring
          simp [this, expWeight_zero]
        entry_rep' := fun w ξ hξ => by
          have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
          dsimp only [fib]
          rw [dif_neg h1, dif_neg h2]
          refine (FibreAt.castDatum_src_rel (hinc_seg3 h1 h2) (hP_seg3 h1 h2).symm (fib3 1) HEq.rfl).mpr ?_
          have hm1 : base'.src.rel (ray_b.M_hi w) (mulAlong (δ - δ') ξ) := ray_b.M_hi_rep w ξ hξ
          have hm2 := ray_b.Ms_symm_rep (seg3 1) (ray_b.M_hi w) _ hm1
          have harg : (t.entry'.symm.trans (ray_b.Ms (seg3 1)).symm) (entry' w) =
              (ray_b.Ms (seg3 1)).symm (ray_b.M_hi w) := by
            simp [entry']
          dsimp only [fib3]
          rw [harg]
          convert hm2 using 1
          funext y
          simp only [mulAlong, smul_smul, ← expWeight_add, seg3_one, Set.Icc.coe_one]
          have : δ' - (δ' + 1 * (δ - δ')) + (δ - δ') = 0 := by ring
          simp [this, expWeight_zero]
        exit_rep' := fun w η hη => by
          have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 3 := by norm_num
          have h2 : ¬ ((1 : unitInterval) : ℝ) ≤ 2 / 3 := by norm_num
          dsimp only [fib]
          rw [dif_neg h1, dif_neg h2]
          refine (FibreAt.castDatum_tgt_rel (hinc_seg3 h1 h2) (hP_seg3 h1 h2).symm (fib3 1) HEq.rfl).mpr ?_
          have hm1 : base'.tgt.rel (ray_b.N_hi w) (mulForms (δ - δ') η) := ray_b.N_hi_rep w η hη
          have hm2 := ray_b.Ns_symm_rep (seg3 1) (ray_b.N_hi w) _ hm1
          have harg : (t.exit'.symm.trans (ray_b.Ns (seg3 1)).symm) (ex' w) =
              (ray_b.Ns (seg3 1)).symm (ray_b.N_hi w) := by
            simp [ex']
          dsimp only [fib3]
          rw [harg]
          convert hm2 using 1
          funext y
          simp only [mulForms, smul_smul, ← expWeight_add, seg3_one, Set.Icc.coe_one]
          have : δ' - (δ' + 1 * (δ - δ')) + (δ - δ') = 0 := by ring
          simp [this, expWeight_zero]
        path_eq := fun u => (fib u).path_eq }⟩ }⟩

theorem proved :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ δ' : ℝ),
      0 < δ' → δ' ≤ δ →
      ∀ (m base : FloerModelledDatum T p q k δ)
        (m' base' : FloerModelledDatum T p q k δ'),
        m'.stage.path = m.stage.path → m'.stage.map = m.stage.map →
        base'.stage.path = base.stage.path → base'.stage.map = base.stage.map →
        FloerTransport m' base' → Nonempty (FloerTransport m base) := by
  intro T p q k δ δ' hδ' hle m base m' base' hmp hmm hbp hbm t
  rcases hle.eq_or_lt with rfl | hlt
  · exact transport_of_same_weight m base m' base' hmp hmm hbp hbm t
  · exact proved_of_rays hδ' hlt m base m' base' hmp hmm hbp hbm t
      (mkWeightRay hδ' hlt m m' hmp hmm) (mkWeightRay hδ' hlt base base' hbp hbm)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
