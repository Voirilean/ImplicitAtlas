import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Path.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathConnected.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.RelClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.ModelChange.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Basic

/-!
# Naturality of Floer–Hofer kernel gluing under transport ([FH93, Thm. 10]; Pardon §C.13.2, §C.13.5)

Parent reduction for `XT3_FA2_HOFER_GLUE_NAT`: assembles `FloerGluingNaturalityStep` from the five
flat children (`RelClass`, `DetFamily`, `ModelChange`, `MapDeform`, `PathDeform`), together with
`HoferLocal.proved`, `HoferLocal.Existence.Smooth.proved`, `PathConnected.Basic.proved`, and
`smooth_homotopy_of_class`.
-/

open scoped TensorProduct ContDiff Manifold

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

section Helpers

private theorem exists_modelledDatum {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ : ℝ} {R : ℕ} (a : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = a.path ∧ m.stage.map = a.map := by
  obtain ⟨W, Y, _, _, _, _, _, _, _, ms, mt, _⟩ :=
    FloerDerivative.existence a.includeData.1
  obtain ⟨hW, hY, D, hD, hFred⟩ := FloerDerivative.onModels a.includeData.1 W Y ms mt
  refine ⟨{
    R := R
    stage := a
    W := W
    Y := Y
    completeW := hW
    completeY := hY
    op := D
    src := ms
    tgt := mt
    models := hD
    fredholm := hFred }, rfl, rfl⟩

private theorem transport_exists_of_class {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (h : PathLifting) (m m' : FloerModelledDatum T p q k δ)
    (hcls : floerRelativeClass m.stage.map = floerRelativeClass m'.stage.map) :
    Nonempty (FloerTransport m m') := by
  obtain ⟨_, ⟨t, _⟩, _⟩ := HoferLocal.proved.1 h T p q k δ m' m hcls
  exact ⟨t⟩

private theorem transport_self {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (h : PathLifting) (m : FloerModelledDatum T p q k δ) :
    Nonempty (FloerTransport m m) :=
  transport_exists_of_class h m m rfl

private noncomputable def stageWithPath {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ : ℝ} {R : ℕ} (s : FloerStage T p q k δ R) (x : FloerStage T p q k δ R) :
    FloerStage T p q k δ R where
  path := s.path
  small := s.small
  map := x.map
  weighted := x.weighted
  left := s.left
  right := s.right

private theorem continuous_stageWithPath {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ : ℝ} {R : ℕ} (s : FloerStage T p q k δ R) :
    @Continuous _ _ (FloerStage.standard T p q k δ R) (FloerStage.standard T p q k δ R)
      (stageWithPath s) := by
  classical
  unfold FloerStage.standard FloerStage.topology
  rw [continuous_induced_rng, continuous_generateFrom_iff]
  rintro S hS
  cases hS with
  | h a x j K hc hv ε hε =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (s.path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε) with
      hp | hp
    · have heq : (FloerStage.view ∘ stageWithPath s) ⁻¹'
          {z : FloerPair T p q | ∀ y ∈ K,
            ‖iteratedFDeriv ℝ j (z.1.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε} =
          Set.univ := by
        ext w; simpa [Function.comp_apply, stageWithPath, FloerStage.view] using hp
      exact heq ▸ @isOpen_univ _ (FloerStage.standard T p q k δ R)
    · have heq : (FloerStage.view ∘ stageWithPath s) ⁻¹'
          {z : FloerPair T p q | ∀ y ∈ K,
            ‖iteratedFDeriv ℝ j (z.1.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε} =
          ∅ := by
        ext w; simpa [Function.comp_apply, stageWithPath, FloerStage.view] using hp
      exact heq ▸ @isOpen_empty _ (FloerStage.standard T p q k δ R)
  | j a x v j K hc hv ε hε =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (s.path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε) with
      hp | hp
    · have heq : (FloerStage.view ∘ stageWithPath s) ⁻¹'
          {z : FloerPair T p q | ∀ y ∈ K,
            ‖iteratedFDeriv ℝ j (z.1.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε} =
          Set.univ := by
        ext w; simpa [Function.comp_apply, stageWithPath, FloerStage.view] using hp
      exact heq ▸ @isOpen_univ _ (FloerStage.standard T p q k δ R)
    · have heq : (FloerStage.view ∘ stageWithPath s) ⁻¹'
          {z : FloerPair T p q | ∀ y ∈ K,
            ‖iteratedFDeriv ℝ j (z.1.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε} =
          ∅ := by
        ext w; simpa [Function.comp_apply, stageWithPath, FloerStage.view] using hp
      exact heq ▸ @isOpen_empty _ (FloerStage.standard T p q k δ R)
  | core a ha x V ho hc h n e ε hε =>
    exact ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem
      (FloerBasic.core a ha x V ho hc h n e ε hε), rfl⟩
  | tail a ha b A hA N hn h ε hε =>
    exact ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem
      (FloerBasic.tail a ha b A hA N hn h ε hε), rfl⟩

private theorem bound_of_matches_aux {Y₁ Y₂ : Type}
    [AddCommGroup Y₁] [Module ℝ Y₁] [AddCommGroup Y₂] [Module ℝ Y₂]
    (R₀ : (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] Y₁) → (Aux n₂ →ₗ[ℝ] Y₂) →
      (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ)
    {n₁ n₂ m₁ m₂ : ℕ} {L₁ : Aux n₁ →ₗ[ℝ] Y₁} {L₂ : Aux n₂ →ₗ[ℝ] Y₂}
    {I : Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ}
    {L₁' : Aux m₁ →ₗ[ℝ] Y₁} {L₂' : Aux m₂ →ₗ[ℝ] Y₂}
    {I' : Aux (m₁ + m₂) →ₗ[ℝ] Aux (m₁ + m₂) →ₗ[ℝ] ℝ}
    {L : ℝ} (hn₁ : n₁ = m₁) (hn₂ : n₂ = m₂)
    (hL₁ : HEq L₁ L₁') (hL₂ : HEq L₂ L₂') (hI : HEq I I')
    (hL : R₀ m₁ m₂ L₁' L₂' I' ≤ L) :
    R₀ n₁ n₂ L₁ L₂ I ≤ L := by
  subst hn₁
  subst hn₂
  rw [eq_of_heq hL₁, eq_of_heq hL₂, eq_of_heq hI]
  exact hL

private theorem bound_of_matches {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} {S : FloerStabilization d}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)}
    (R₀ : (n₁ n₂ : ℕ) → (Aux n₁ →ₗ[ℝ] m₁.Y) → (Aux n₂ →ₗ[ℝ] m₂.Y) →
      (Aux (n₁ + n₂) →ₗ[ℝ] Aux (n₁ + n₂) →ₗ[ℝ] ℝ) → ℝ)
    {L : ℝ} (hM : S.Matches C₁ C₂ I)
    (hL : R₀ C₁.n C₂.n C₁.L C₂.L I.inner ≤ L) :
    R₀ S.n₁ S.n₂ S.L₁ S.L₂ S.innerF ≤ L :=
  bound_of_matches_aux R₀ hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2 hL

/-- Naturality relation between two matching pairs `(m₁, m₂)` and `(m₁', m₂')`. -/
private noncomputable def NatRel (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    (Φ : FloerGluingFamily T k δ) {p q r : FloerEnd T}
    (m₁ m₁' : FloerModelledDatum T p q k δ)
    (m₂ m₂' : FloerModelledDatum T q r k δ) : Prop :=
  ∀ (m₃ m₃' : FloerModelledDatum T p r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (hc : floerRelativeClass m₃.stage.map =
      composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map))
    (hm' : m₁'.stage.path.matches m₂'.stage.path)
    (hc' : floerRelativeClass m₃'.stage.map =
      composeFloerClass (floerRelativeClass m₁'.stage.map) (floerRelativeClass m₂'.stage.map))
    (t₁ : FloerTransport m₁ m₁') (t₂ : FloerTransport m₂ m₂')
    (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
    Φ p q r m₁' m₂' m₃' hm' hc' (t₁.orientation h x₁ ⊗ₜ[ℤ] t₂.orientation h x₂) =
      t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂))

set_option maxHeartbeats 800000 in
private theorem natRel_of_pairConnected (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {Φ : FloerGluingFamily T k δ}
    (hNat3 : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (m₃ m₃' : FloerModelledDatum T p r k δ)
      (hm hc hc') (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      Φ p q r m₁ m₂ m₃' hm hc' (x₁ ⊗ₜ[ℤ] x₂) =
        t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂)))
    (hComp : FloerGluingFamilyComputed Φ)
    {p q r : FloerEnd T}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (hConn : FloerGluingPairConnected m₁ m₁' m₂ m₂') :
    NatRel h Φ m₁ m₁' m₂ m₂' := by
  intro m₃ m₃' hm hc hm' hc' t₁ t₂ t₃ x₁ x₂
  obtain ⟨A, C₁₀, C₂₀, C₁₁, C₂₁, I₀, I₁, L₀, _hn₁, _hn₂, hL⟩ := hConn
  obtain ⟨R₀, hR₀⟩ := hComp p q r m₁ m₂ hm A
  obtain ⟨R₀', hR₀'⟩ := hComp p q r m₁' m₂' hm' A
  let L : ℝ := max L₀
    (max (R₀ C₁₀.n C₂₀.n C₁₀.L C₂₀.L I₀.inner) (R₀' C₁₁.n C₂₁.n C₁₁.L C₂₁.L I₁.inner))
  obtain ⟨d₀, S₀, κ₀, d₁, S₁, κ₁, t₁', t₂', t₃', hd₀, hS₀, hκ₀, hd₁, hS₁, hκ₁, ⟨KF⟩⟩ :=
    hL L (le_max_left _ _)
  have hF₀ : FloerGluingFormula d₀ S₀ κ₀ (Φ p q r m₁ m₂ d₀.glued hm d₀.gluedClass) :=
    hR₀ L d₀ S₀ κ₀ hd₀
      (bound_of_matches R₀ hS₀ ((le_max_left _ _).trans (le_max_right _ _))) hκ₀
  have hF₁ : FloerGluingFormula d₁ S₁ κ₁ (Φ p q r m₁' m₂' d₁.glued hm' d₁.gluedClass) :=
    hR₀' L d₁ S₁ κ₁ hd₁
      (bound_of_matches R₀' hS₁ ((le_max_right _ _).trans (le_max_right _ _))) hκ₁
  have hdet := DetFamily.proved h d₀ S₀ κ₀ d₁ S₁ κ₁ t₁' t₂' t₃' KF
    (Φ p q r m₁ m₂ d₀.glued hm d₀.gluedClass)
    (Φ p q r m₁' m₂' d₁.glued hm' d₁.gluedClass)
    hF₀ hF₁ x₁ x₂
  have ht₁x : t₁'.orientation h x₁ = t₁.orientation h x₁ :=
    LinearEquiv.congr_fun (PathIndependence.proved h T p q k δ m₁ m₁' t₁' t₁) x₁
  have ht₂x : t₂'.orientation h x₂ = t₂.orientation h x₂ :=
    LinearEquiv.congr_fun (PathIndependence.proved h T q r k δ m₂ m₂' t₂' t₂) x₂
  rw [ht₁x, ht₂x] at hdet
  obtain ⟨t₀₃⟩ := transport_exists_of_class h d₀.glued m₃ (d₀.gluedClass.trans hc.symm)
  obtain ⟨t₁₃⟩ := transport_exists_of_class h d₁.glued m₃' (d₁.gluedClass.trans hc'.symm)
  have hleft := hNat3 p q r m₁' m₂' d₁.glued m₃' hm' d₁.gluedClass hc' t₁₃
    (t₁.orientation h x₁) (t₂.orientation h x₂)
  have hright := hNat3 p q r m₁ m₂ d₀.glued m₃ hm d₀.gluedClass hc t₀₃ x₁ x₂
  have hsq : (transportConcat t₃' t₁₃).orientation h = (transportConcat t₀₃ t₃).orientation h :=
    PathIndependence.proved h T p r k δ d₀.glued m₃' _ _
  rw [concat_orientation, concat_orientation] at hsq
  have hsq_y : t₁₃.orientation h
        (t₃'.orientation h (Φ p q r m₁ m₂ d₀.glued hm d₀.gluedClass (x₁ ⊗ₜ[ℤ] x₂))) =
      t₃.orientation h
        (t₀₃.orientation h (Φ p q r m₁ m₂ d₀.glued hm d₀.gluedClass (x₁ ⊗ₜ[ℤ] x₂))) :=
    LinearEquiv.congr_fun hsq (Φ p q r m₁ m₂ d₀.glued hm d₀.gluedClass (x₁ ⊗ₜ[ℤ] x₂))
  rw [hleft, hdet, hsq_y, ← hright]

private theorem natRel_symm {h : PathLifting} {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {Φ : FloerGluingFamily T k δ} {p q r : FloerEnd T}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (hrel : NatRel h Φ m₁ m₁' m₂ m₂') :
    NatRel h Φ m₁' m₁ m₂' m₂ := by
  intro m₃' m₃ hm' hc' hm hc t₁ t₂ t₃ x₁' x₂'
  have h1 := hrel m₃ m₃' hm hc hm' hc' (transportRev t₁) (transportRev t₂) (transportRev t₃)
    (t₁.orientation h x₁') (t₂.orientation h x₂')
  rw [rev_orientation, rev_orientation, rev_orientation] at h1
  simp only [LinearEquiv.symm_apply_apply] at h1
  have h2 := congrArg (t₃.orientation h) h1
  simpa only [LinearEquiv.apply_symm_apply] using h2.symm

set_option maxHeartbeats 800000 in
private theorem natRel_trans {h : PathLifting} {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {Φ : FloerGluingFamily T k δ} {p q r : FloerEnd T}
    {m₁ m₁m m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂m m₂' : FloerModelledDatum T q r k δ}
    (hmm : m₁m.stage.path.matches m₂m.stage.path)
    (ht₁m : Nonempty (FloerTransport m₁ m₁m))
    (ht₂m : Nonempty (FloerTransport m₂ m₂m))
    (h0m : NatRel h Φ m₁ m₁m m₂ m₂m)
    (hm1 : NatRel h Φ m₁m m₁' m₂m m₂') :
    NatRel h Φ m₁ m₁' m₂ m₂' := by
  intro m₃ m₃' hm hc hm' hc' t₁ t₂ t₃ x₁ x₂
  rcases ht₁m with ⟨t₁a⟩
  rcases ht₂m with ⟨t₂a⟩
  obtain ⟨t₁b⟩ : Nonempty (FloerTransport m₁m m₁') := ⟨transportConcat (transportRev t₁a) t₁⟩
  obtain ⟨t₂b⟩ : Nonempty (FloerTransport m₂m m₂') := ⟨transportConcat (transportRev t₂a) t₂⟩
  obtain ⟨t₃a⟩ := transport_self h m₃
  obtain ⟨t₃b⟩ : Nonempty (FloerTransport m₃ m₃') := ⟨transportConcat (transportRev t₃a) t₃⟩
  have hcls₁ : floerRelativeClass m₁.stage.map = floerRelativeClass m₁m.stage.map :=
    RelClass.proved t₁a
  have hcls₂ : floerRelativeClass m₂.stage.map = floerRelativeClass m₂m.stage.map :=
    RelClass.proved t₂a
  have hcm : floerRelativeClass m₃.stage.map =
      composeFloerClass (floerRelativeClass m₁m.stage.map) (floerRelativeClass m₂m.stage.map) := by
    rw [← hcls₁, ← hcls₂]
    exact hc
  have ht₁_eq : (transportConcat t₁a t₁b).orientation h = t₁.orientation h :=
    PathIndependence.proved h T p q k δ m₁ m₁' _ _
  have ht₂_eq : (transportConcat t₂a t₂b).orientation h = t₂.orientation h :=
    PathIndependence.proved h T q r k δ m₂ m₂' _ _
  have ht₃_eq : (transportConcat t₃a t₃b).orientation h = t₃.orientation h :=
    PathIndependence.proved h T p r k δ m₃ m₃' _ _
  rw [concat_orientation] at ht₁_eq ht₂_eq ht₃_eq
  have ht₁x : t₁.orientation h x₁ = t₁b.orientation h (t₁a.orientation h x₁) :=
    (LinearEquiv.congr_fun ht₁_eq x₁).symm
  have ht₂x : t₂.orientation h x₂ = t₂b.orientation h (t₂a.orientation h x₂) :=
    (LinearEquiv.congr_fun ht₂_eq x₂).symm
  have ht₃y : t₃b.orientation h (t₃a.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂))) =
      t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂)) :=
    LinearEquiv.congr_fun ht₃_eq (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂))
  have hstep1 := h0m m₃ m₃ hm hc hmm hcm t₁a t₂a t₃a x₁ x₂
  have hstep2 := hm1 m₃ m₃' hmm hcm hm' hc' t₁b t₂b t₃b
    (t₁a.orientation h x₁) (t₂a.orientation h x₂)
  rw [ht₁x, ht₂x, hstep2, hstep1, ht₃y]

private theorem natRel_of_mapDeform
    (hPreglue : FloerGluingPreglue) (hLinear : FloerGluingLinear)
    (h : PathLifting) {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {Φ : FloerGluingFamily T k δ}
    (hNat3 : ∀ (p q r : FloerEnd T) (m₁ : FloerModelledDatum T p q k δ)
      (m₂ : FloerModelledDatum T q r k δ) (m₃ m₃' : FloerModelledDatum T p r k δ)
      (hm hc hc') (t₃ : FloerTransport m₃ m₃') (x₁ : m₁.orientation) (x₂ : m₂.orientation),
      Φ p q r m₁ m₂ m₃' hm hc' (x₁ ⊗ₜ[ℤ] x₂) =
        t₃.orientation h (Φ p q r m₁ m₂ m₃ hm hc (x₁ ⊗ₜ[ℤ] x₂)))
    (hComp : FloerGluingFamilyComputed Φ)
    {p q r : FloerEnd T} {R₁ R₂ : ℕ}
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hγ₁ : @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) γ₁)
    (hγ₂ : @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) γ₂)
    (hp₁ : ∀ t, (γ₁ t).path = (γ₁ 0).path)
    (hp₂ : ∀ t, (γ₂ t).path = (γ₂ 0).path)
    (hmatch : (γ₁ 0).path.matches (γ₂ 0).path) :
    ∀ (m₁₀ m₁₁ : FloerModelledDatum T p q k δ)
      (m₂₀ m₂₁ : FloerModelledDatum T q r k δ),
      m₁₀.stage.path = (γ₁ 0).path → m₁₀.stage.map = (γ₁ 0).map →
      m₁₁.stage.path = (γ₁ 1).path → m₁₁.stage.map = (γ₁ 1).map →
      m₂₀.stage.path = (γ₂ 0).path → m₂₀.stage.map = (γ₂ 0).map →
      m₂₁.stage.path = (γ₂ 1).path → m₂₁.stage.map = (γ₂ 1).map →
      NatRel h Φ m₁₀ m₁₁ m₂₀ m₂₁ := by
  have hconcat :
      ∀ (T' : FloerTarget) (p' q' : FloerEnd T') (k' : ℕ) (δ' : ℝ)
        (a b c : FloerModelledDatum T' p' q' k' δ'),
        FloerTransport a b → FloerTransport b c → Nonempty (FloerTransport a c) :=
    fun _ _ _ _ _ _ _ _ ta tb => ⟨transportConcat ta tb⟩
  let seg (s t : unitInterval) : unitInterval → unitInterval := fun τ =>
    ⟨(1 - τ.1) * s.1 + τ.1 * t.1,
      add_nonneg (mul_nonneg (sub_nonneg.2 τ.2.2) s.2.1) (mul_nonneg τ.2.1 t.2.1),
      by nlinarith [s.2.2, t.2.2, τ.2.1, τ.2.2]⟩
  have hseg_cont (s t : unitInterval) : Continuous (seg s t) :=
    Continuous.subtype_mk
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)) _
  have hseg0 (s t : unitInterval) : seg s t 0 = s := Subtype.ext (by simp [seg])
  have hseg1 (s t : unitInterval) : seg s t 1 = t := Subtype.ext (by simp [seg])
  have htr₁ (s t : unitInterval) (a b : FloerModelledDatum T p q k δ)
      (hap : a.stage.path = (γ₁ s).path) (ham : a.stage.map = (γ₁ s).map)
      (hbp : b.stage.path = (γ₁ t).path) (hbm : b.stage.map = (γ₁ t).map) :
      Nonempty (FloerTransport a b) := by
    letI : TopologicalSpace (FloerStage T p q k δ R₁) := FloerStage.standard T p q k δ R₁
    exact HoferLocal.Existence.Path.proved hconcat T p q k δ R₁ (fun τ => γ₁ (seg s t τ))
      (hγ₁.comp (hseg_cont s t)) a b
      (by simpa [hseg0] using hap) (by simpa [hseg0] using ham)
      (by simpa [hseg1] using hbp) (by simpa [hseg1] using hbm)
  have htr₂ (s t : unitInterval) (a b : FloerModelledDatum T q r k δ)
      (hap : a.stage.path = (γ₂ s).path) (ham : a.stage.map = (γ₂ s).map)
      (hbp : b.stage.path = (γ₂ t).path) (hbm : b.stage.map = (γ₂ t).map) :
      Nonempty (FloerTransport a b) := by
    letI : TopologicalSpace (FloerStage T q r k δ R₂) := FloerStage.standard T q r k δ R₂
    exact HoferLocal.Existence.Path.proved hconcat T q r k δ R₂ (fun τ => γ₂ (seg s t τ))
      (hγ₂.comp (hseg_cont s t)) a b
      (by simpa [hseg0] using hap) (by simpa [hseg0] using ham)
      (by simpa [hseg1] using hbp) (by simpa [hseg1] using hbm)
  let rel (s t : unitInterval) : Prop :=
    ∀ (m₁s m₁t : FloerModelledDatum T p q k δ)
      (m₂s m₂t : FloerModelledDatum T q r k δ),
      m₁s.stage.path = (γ₁ s).path → m₁s.stage.map = (γ₁ s).map →
      m₁t.stage.path = (γ₁ t).path → m₁t.stage.map = (γ₁ t).map →
      m₂s.stage.path = (γ₂ s).path → m₂s.stage.map = (γ₂ s).map →
      m₂t.stage.path = (γ₂ t).path → m₂t.stage.map = (γ₂ t).map →
      NatRel h Φ m₁s m₁t m₂s m₂t
  have htrans : ∀ s t u, rel s t → rel t u → rel s u := by
    intro s t u hst htu m₁s m₁u m₂s m₂u hp₁s hm₁s hp₁u hm₁u hp₂s hm₂s hp₂u hm₂u
    obtain ⟨m₁t, hp₁t, hm₁t⟩ := exists_modelledDatum (γ₁ t)
    obtain ⟨m₂t, hp₂t, hm₂t⟩ := exists_modelledDatum (γ₂ t)
    have hmt : m₁t.stage.path.matches m₂t.stage.path := by
      rw [hp₁t, hp₂t, hp₁ t, hp₂ t]
      exact hmatch
    exact natRel_trans hmt
      (htr₁ s t m₁s m₁t hp₁s hm₁s hp₁t hm₁t)
      (htr₂ s t m₂s m₂t hp₂s hm₂s hp₂t hm₂t)
      (hst m₁s m₁t m₂s m₂t hp₁s hm₁s hp₁t hm₁t hp₂s hm₂s hp₂t hm₂t)
      (htu m₁t m₁u m₂t m₂u hp₁t hm₁t hp₁u hm₁u hp₂t hm₂t hp₂u hm₂u)
  have hlocal : ∀ t₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ s ∈ U, ∀ t ∈ U, rel s t := by
    intro t₀
    obtain ⟨U, hU, ht₀U, hloc⟩ :=
      MapDeform.proved hPreglue hLinear γ₁ γ₂ hγ₁ hγ₂ hp₁ hp₂ hmatch t₀
    refine ⟨U, hU, ht₀U, fun s hs t ht m₁s m₁t m₂s m₂t
        hp₁s hm₁s hp₁t hm₁t hp₂s hm₂s hp₂t hm₂t => ?_⟩
    obtain ⟨a₁, b₁, a₂, b₂, ha₁p, ha₁m, hb₁p, hb₁m, ha₂p, ha₂m, hb₂p, hb₂m, hconn⟩ :=
      hloc s hs t ht
    have hma : a₁.stage.path.matches a₂.stage.path := by
      rw [ha₁p, ha₂p, hp₁ s, hp₂ s]
      exact hmatch
    have hmb : b₁.stage.path.matches b₂.stage.path := by
      rw [hb₁p, hb₂p, hp₁ t, hp₂ t]
      exact hmatch
    have hms : m₁s.stage.path.matches m₂s.stage.path := by
      rw [hp₁s, hp₂s, hp₁ s, hp₂ s]
      exact hmatch
    have hrel_sa : NatRel h Φ m₁s a₁ m₂s a₂ :=
      natRel_of_pairConnected h hNat3 hComp
        (ModelChange.proved hPreglue hLinear m₁s a₁ m₂s a₂ hms
          (hp₁s.trans ha₁p.symm) (hm₁s.trans ha₁m.symm)
          (hp₂s.trans ha₂p.symm) (hm₂s.trans ha₂m.symm))
    have hrel_ab : NatRel h Φ a₁ b₁ a₂ b₂ :=
      natRel_of_pairConnected h hNat3 hComp hconn
    have hrel_bt : NatRel h Φ b₁ m₁t b₂ m₂t :=
      natRel_of_pairConnected h hNat3 hComp
        (ModelChange.proved hPreglue hLinear b₁ m₁t b₂ m₂t hmb
          (hb₁p.trans hp₁t.symm) (hb₁m.trans hm₁t.symm)
          (hb₂p.trans hp₂t.symm) (hb₂m.trans hm₂t.symm))
    have hrel_sb : NatRel h Φ m₁s b₁ m₂s b₂ :=
      natRel_trans hma
        (transport_exists_of_class h m₁s a₁ (by rw [hm₁s, ha₁m]))
        (transport_exists_of_class h m₂s a₂ (by rw [hm₂s, ha₂m]))
        hrel_sa hrel_ab
    exact natRel_trans hmb
      (htr₁ s t m₁s b₁ hp₁s hm₁s hb₁p hb₁m)
      (htr₂ s t m₂s b₂ hp₂s hm₂s hb₂p hb₂m)
      hrel_sb hrel_bt
  exact HoferLocal.Existence.PathConnected.Basic.proved rel htrans hlocal

private theorem discrete_of_subsingleton {T : FloerTarget} (hsub : Subsingleton T.E) :
    DiscreteTopology T.M := by
  have hsing : ∀ x : T.M, IsOpen ({x} : Set T.M) := by
    intro x
    have heq : ({x} : Set T.M) = (extChartAt T.I x).source := by
      ext y
      constructor
      · rintro rfl
        exact mem_extChartAt_source y
      · intro hy
        have h1 : extChartAt T.I x y = extChartAt T.I x x := Subsingleton.elim _ _
        exact (extChartAt T.I x).injOn hy (mem_extChartAt_source x) h1
    rw [heq]
    exact isOpen_extChartAt_source x
  refine ⟨TopologicalSpace.ext_iff.2 fun s => iff_true_intro ?_⟩
  rw [← Set.biUnion_of_singleton s]
  exact isOpen_biUnion fun x _ => hsing x

private theorem const_of_continuous_real_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {f : ℝ → X} (hf : Continuous f) (a b : ℝ) : f a = f b := by
  have hcl : IsClopen {r : ℝ | f r = f b} :=
    ⟨(isClosed_discrete ({f b} : Set X)).preimage hf,
      (isOpen_discrete ({f b} : Set X)).preimage hf⟩
  rcases isClopen_iff.1 hcl with h0 | h1
  · exfalso
    have hb : b ∈ ({r : ℝ | f r = f b} : Set ℝ) := rfl
    rw [h0] at hb
    exact hb
  · have ha : a ∈ ({r : ℝ | f r = f b} : Set ℝ) := by rw [h1]; trivial
    exact ha

private theorem subsingleton_map_props {T : FloerTarget} {p q : FloerEnd T}
    (hsub : Subsingleton T.E) (u v : FloerCylinderMap T p q) :
    u = v ∧
    (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (u.outward true)) ∧
    (∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
      u.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) := by
  haveI : DiscreteTopology T.M := discrete_of_subsingleton hsub
  have hloop_p : ∀ t : FloerTime, p.loop t = p.loop 0 := by
    intro t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact const_of_continuous_real_discrete p.smooth.continuous θ 0
  have hloop_q : ∀ t : FloerTime, q.loop t = q.loop 0 := by
    intro t
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact const_of_continuous_real_discrete q.smooth.continuous θ 0
  have hconst_p : ∀ (w : FloerCylinderMap T p q) (z : FloerTime × ℝ), w.u z = p.loop 0 := by
    intro w z
    have hO : IsOpen (({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hmem : ∀ t : AngleCircle, (p.loop (unitCircleToAngle.symm t), t) ∈
        ({p.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle) :=
      fun t => ⟨hloop_p _, Set.mem_univ _⟩
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 (w.positive _ hO hmem)
    have hs₀' : w.u (z.1, s₀) = p.loop 0 := by
      have h1 := (hs₀ s₀ le_rfl (unitCircleToAngle z.1)).1
      simpa using h1
    have hcont_s : Continuous (fun s : ℝ => w.u (z.1, s)) :=
      w.u.continuous.comp (continuous_const.prod_mk continuous_id)
    exact (const_of_continuous_real_discrete hcont_s z.2 s₀).trans hs₀'
  have hconst_q : ∀ (w : FloerCylinderMap T p q) (z : FloerTime × ℝ), w.u z = q.loop 0 := by
    intro w z
    have hO : IsOpen (({q.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle)) :=
      (isOpen_discrete _).prod isOpen_univ
    have hmem : ∀ t : AngleCircle, (q.loop (unitCircleToAngle.symm t), t) ∈
        ({q.loop 0} : Set T.M) ×ˢ (Set.univ : Set AngleCircle) :=
      fun t => ⟨hloop_q _, Set.mem_univ _⟩
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atBot.1 (w.negative _ hO hmem)
    have hs₀' : w.u (z.1, s₀) = q.loop 0 := by
      have h1 := (hs₀ s₀ le_rfl (unitCircleToAngle z.1)).1
      simpa using h1
    have hcont_s : Continuous (fun s : ℝ => w.u (z.1, s)) :=
      w.u.continuous.comp (continuous_const.prod_mk continuous_id)
    exact (const_of_continuous_real_discrete hcont_s z.2 s₀).trans hs₀'
  have hpq : p.loop 0 = q.loop 0 := (hconst_p u (0, 0)).symm.trans (hconst_q u (0, 0))
  have huv : u = v := by
    have hu : u.u = v.u := ContinuousMap.ext fun z => (hconst_p u z).trans (hconst_p v z).symm
    cases u; cases v; simp only at hu; cases hu; rfl
  have hout : u.outward true = fun _ => p.loop 0 := by
    funext y
    exact hconst_p u ((y 0 : FloerTime), y 1)
  refine ⟨huv, ?_, 0, fun y _ => ?_⟩
  · letI := T.σ.manifold
    rw [hout]
    exact contMDiff_const
  · rw [hout]
    split_ifs
    · exact (hloop_p _).symm
    · exact hpq.trans (hloop_q _).symm

end Helpers

/-- Main theorem for `XT3_FA2_HOFER_GLUE_NAT`: naturality of any third-slot-natural,
kernel-gluing-computed gluing family under arbitrary `FloerTransport`s. -/
theorem proved : FloerGluingNaturalityStep := by
  intro _hFormula hPreglue hLinear h T k δ Φ hNat3 hComp
  intro p q r m₁ m₁' m₂ m₂' m₃ m₃' hm hc hm' hc' t₁ t₂ t₃ x₁ x₂
  have hrel : NatRel h Φ m₁ m₁' m₂ m₂' := by
    have hcls₁ : floerRelativeClass m₁.stage.map = floerRelativeClass m₁'.stage.map :=
      RelClass.proved t₁
    have hcls₂ : floerRelativeClass m₂.stage.map = floerRelativeClass m₂'.stage.map :=
      RelClass.proved t₂
    rcases subsingleton_or_nontrivial T.E with hsub | hnt
    · obtain ⟨hmap₁, hsm₁, hconst₁⟩ := subsingleton_map_props hsub m₁.stage.map m₁'.stage.map
      obtain ⟨hmap₂, hsm₂, hconst₂⟩ := subsingleton_map_props hsub m₂.stage.map m₂'.stage.map
      exact natRel_of_pairConnected h hNat3 hComp
        (PathDeform.proved hPreglue hLinear m₁ m₁' m₂ m₂' hm hm' hmap₁ hmap₂
          hsm₁ hsm₂ hconst₁ hconst₂)
    · obtain ⟨U₁, hU₁w, γ₁, hγ₁_cont, _hγ₁0p, hγ₁0m, _hγ₁1p, hγ₁1m, hU₁_cls, hU₁_sm, hU₁_const⟩ :=
        HoferLocal.Existence.Smooth.proved T p q k δ m₁.R m₁.stage hnt
      obtain ⟨U₂, hU₂w, γ₂, hγ₂_cont, _hγ₂0p, hγ₂0m, _hγ₂1p, hγ₂1m, hU₂_cls, hU₂_sm, hU₂_const⟩ :=
        HoferLocal.Existence.Smooth.proved T q r k δ m₂.R m₂.stage hnt
      obtain ⟨U₁', hU₁'w, γ₁', hγ₁'_cont, _hγ₁'0p, hγ₁'0m, _hγ₁'1p, hγ₁'1m, hU₁'_cls, hU₁'_sm, hU₁'_const⟩ :=
        HoferLocal.Existence.Smooth.proved T p q k δ m₁'.R m₁'.stage hnt
      obtain ⟨U₂', hU₂'w, γ₂', hγ₂'_cont, _hγ₂'0p, hγ₂'0m, _hγ₂'1p, hγ₂'1m, hU₂'_cls, hU₂'_sm, hU₂'_const⟩ :=
        HoferLocal.Existence.Smooth.proved T q r k δ m₂'.R m₂'.stage hnt
      let α₁ : unitInterval → FloerStage T p q k δ m₁.R := fun t => stageWithPath m₁.stage (γ₁ t)
      let α₂ : unitInterval → FloerStage T q r k δ m₂.R := fun t => stageWithPath m₂.stage (γ₂ t)
      let α₁' : unitInterval → FloerStage T p q k δ m₁'.R := fun t => stageWithPath m₁'.stage (γ₁' t)
      let α₂' : unitInterval → FloerStage T q r k δ m₂'.R := fun t => stageWithPath m₂'.stage (γ₂' t)
      have hα₁_cont : @Continuous unitInterval (FloerStage T p q k δ m₁.R) inferInstance
          (FloerStage.standard T p q k δ m₁.R) α₁ := by
        letI : TopologicalSpace (FloerStage T p q k δ m₁.R) := FloerStage.standard T p q k δ m₁.R
        exact (continuous_stageWithPath m₁.stage).comp hγ₁_cont
      have hα₂_cont : @Continuous unitInterval (FloerStage T q r k δ m₂.R) inferInstance
          (FloerStage.standard T q r k δ m₂.R) α₂ := by
        letI : TopologicalSpace (FloerStage T q r k δ m₂.R) := FloerStage.standard T q r k δ m₂.R
        exact (continuous_stageWithPath m₂.stage).comp hγ₂_cont
      have hα₁'_cont : @Continuous unitInterval (FloerStage T p q k δ m₁'.R) inferInstance
          (FloerStage.standard T p q k δ m₁'.R) α₁' := by
        letI : TopologicalSpace (FloerStage T p q k δ m₁'.R) := FloerStage.standard T p q k δ m₁'.R
        exact (continuous_stageWithPath m₁'.stage).comp hγ₁'_cont
      have hα₂'_cont : @Continuous unitInterval (FloerStage T q r k δ m₂'.R) inferInstance
          (FloerStage.standard T q r k δ m₂'.R) α₂' := by
        letI : TopologicalSpace (FloerStage T q r k δ m₂'.R) := FloerStage.standard T q r k δ m₂'.R
        exact (continuous_stageWithPath m₂'.stage).comp hγ₂'_cont
      obtain ⟨m₁s, hm₁sp, hm₁sm⟩ := exists_modelledDatum (α₁ 1)
      obtain ⟨m₂s, hm₂sp, hm₂sm⟩ := exists_modelledDatum (α₂ 1)
      obtain ⟨m₁'s, hm₁'sp, hm₁'sm⟩ := exists_modelledDatum (α₁' 1)
      obtain ⟨m₂'s, hm₂'sp, hm₂'sm⟩ := exists_modelledDatum (α₂' 1)
      have hrel_0_s : NatRel h Φ m₁ m₁s m₂ m₂s :=
        natRel_of_mapDeform hPreglue hLinear h hNat3 hComp α₁ α₂ hα₁_cont hα₂_cont
          (fun _ => rfl) (fun _ => rfl) hm m₁ m₁s m₂ m₂s
          rfl hγ₁0m.symm hm₁sp hm₁sm rfl hγ₂0m.symm hm₂sp hm₂sm
      have hrel_1_s' : NatRel h Φ m₁' m₁'s m₂' m₂'s :=
        natRel_of_mapDeform hPreglue hLinear h hNat3 hComp α₁' α₂' hα₁'_cont hα₂'_cont
          (fun _ => rfl) (fun _ => rfl) hm' m₁' m₁'s m₂' m₂'s
          rfl hγ₁'0m.symm hm₁'sp hm₁'sm rfl hγ₂'0m.symm hm₂'sp hm₂'sm
      have hU₁_eq : floerRelativeClass U₁ = floerRelativeClass U₁' :=
        hU₁_cls.trans (hcls₁.trans hU₁'_cls.symm)
      have hU₂_eq : floerRelativeClass U₂ = floerRelativeClass U₂' :=
        hU₂_cls.trans (hcls₂.trans hU₂'_cls.symm)
      obtain ⟨W₁, S₁, hS₁, hW₁0, hW₁1, hW₁w, hW₁sm, hW₁const⟩ :=
        smooth_homotopy_of_class U₁ U₁' hU₁w hU₁_sm hU₁'_sm hU₁_const hU₁'_const hU₁_eq
      obtain ⟨W₂, S₂, hS₂, hW₂0, hW₂1, hW₂w, hW₂sm, hW₂const⟩ :=
        smooth_homotopy_of_class U₂ U₂' hU₂w hU₂_sm hU₂'_sm hU₂_const hU₂'_const hU₂_eq
      let η₁ : unitInterval → FloerStage T p q k δ m₁.R := fun t =>
        FloerStage.mk m₁.stage.path m₁.stage.small (W₁ t.1) (hW₁w t.1) m₁.stage.left m₁.stage.right
      let η₂ : unitInterval → FloerStage T q r k δ m₂.R := fun t =>
        FloerStage.mk m₂.stage.path m₂.stage.small (W₂ t.1) (hW₂w t.1) m₂.stage.left m₂.stage.right
      have hη₁_cont : @Continuous unitInterval (FloerStage T p q k δ m₁.R) inferInstance
          (FloerStage.standard T p q k δ m₁.R) η₁ := by
        letI : TopologicalSpace (FloerStage T p q k δ m₁.R) := FloerStage.standard T p q k δ m₁.R
        exact (continuous_stage_of_smooth_maps m₁.stage.path m₁.stage.small m₁.stage.left m₁.stage.right
          W₁ hW₁w S₁ hS₁ hW₁sm hW₁const).comp continuous_subtype_val
      have hη₂_cont : @Continuous unitInterval (FloerStage T q r k δ m₂.R) inferInstance
          (FloerStage.standard T q r k δ m₂.R) η₂ := by
        letI : TopologicalSpace (FloerStage T q r k δ m₂.R) := FloerStage.standard T q r k δ m₂.R
        exact (continuous_stage_of_smooth_maps m₂.stage.path m₂.stage.small m₂.stage.left m₂.stage.right
          W₂ hW₂w S₂ hS₂ hW₂sm hW₂const).comp continuous_subtype_val
      obtain ⟨m₁mid, hm₁midp, hm₁midm⟩ := exists_modelledDatum (η₁ 1)
      obtain ⟨m₂mid, hm₂midp, hm₂midm⟩ := exists_modelledDatum (η₂ 1)
      have hrel_s_mid : NatRel h Φ m₁s m₁mid m₂s m₂mid :=
        natRel_of_mapDeform hPreglue hLinear h hNat3 hComp η₁ η₂ hη₁_cont hη₂_cont
          (fun _ => rfl) (fun _ => rfl) hm m₁s m₁mid m₂s m₂mid
          hm₁sp (hm₁sm.trans (hγ₁1m.trans hW₁0.symm)) hm₁midp hm₁midm
          hm₂sp (hm₂sm.trans (hγ₂1m.trans hW₂0.symm)) hm₂midp hm₂midm
      have hmmid : m₁mid.stage.path.matches m₂mid.stage.path := by
        rw [hm₁midp, hm₂midp]; exact hm
      have hm1's : m₁'s.stage.path.matches m₂'s.stage.path := by
        rw [hm₁'sp, hm₂'sp]; exact hm'
      have hms : m₁s.stage.path.matches m₂s.stage.path := by
        rw [hm₁sp, hm₂sp]; exact hm
      have hm₁mid_eq : m₁mid.stage.map = U₁' := hm₁midm.trans hW₁1
      have hm₂mid_eq : m₂mid.stage.map = U₂' := hm₂midm.trans hW₂1
      have hm₁'s_eq : m₁'s.stage.map = U₁' := hm₁'sm.trans hγ₁'1m
      have hm₂'s_eq : m₂'s.stage.map = U₂' := hm₂'sm.trans hγ₂'1m
      have hrel_mid_s' : NatRel h Φ m₁mid m₁'s m₂mid m₂'s :=
        natRel_of_pairConnected h hNat3 hComp
          (PathDeform.proved hPreglue hLinear m₁mid m₁'s m₂mid m₂'s hmmid hm1's
            (hm₁mid_eq.trans hm₁'s_eq.symm) (hm₂mid_eq.trans hm₂'s_eq.symm)
            (by rw [hm₁mid_eq]; exact hU₁'_sm)
            (by rw [hm₂mid_eq]; exact hU₂'_sm)
            (by rw [hm₁mid_eq]; exact hU₁'_const)
            (by rw [hm₂mid_eq]; exact hU₂'_const))
      have hrel_0_mid : NatRel h Φ m₁ m₁mid m₂ m₂mid :=
        natRel_trans hms
          (transport_exists_of_class h m₁ m₁s (by rw [hm₁sm]; change floerRelativeClass m₁.stage.map = floerRelativeClass (γ₁ 1).map; rw [hγ₁1m]; exact hU₁_cls.symm))
          (transport_exists_of_class h m₂ m₂s (by rw [hm₂sm]; change floerRelativeClass m₂.stage.map = floerRelativeClass (γ₂ 1).map; rw [hγ₂1m]; exact hU₂_cls.symm))
          hrel_0_s hrel_s_mid
      have hrel_0_s' : NatRel h Φ m₁ m₁'s m₂ m₂'s :=
        natRel_trans hmmid
          (transport_exists_of_class h m₁ m₁mid (by rw [hm₁mid_eq]; exact hcls₁.trans hU₁'_cls.symm))
          (transport_exists_of_class h m₂ m₂mid (by rw [hm₂mid_eq]; exact hcls₂.trans hU₂'_cls.symm))
          hrel_0_mid hrel_mid_s'
      exact natRel_trans hm1's
        (transport_exists_of_class h m₁ m₁'s (by rw [hm₁'s_eq]; exact hcls₁.trans hU₁'_cls.symm))
        (transport_exists_of_class h m₂ m₂'s (by rw [hm₂'s_eq]; exact hcls₂.trans hU₂'_cls.symm))
        hrel_0_s' (natRel_symm hrel_1_s')
  exact hrel m₃ m₃' hm hc hm' hc' t₁ t₂ t₃ x₁ x₂

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality

end
