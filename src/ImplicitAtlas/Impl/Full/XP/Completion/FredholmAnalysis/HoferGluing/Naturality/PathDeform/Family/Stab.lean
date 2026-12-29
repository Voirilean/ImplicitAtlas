import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Stabilization
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# Global compactly supported stabilization along a `FloerTransport`

For any `t : FloerTransport m m'` and its geometric `FloerDataFamily F`, constructs a single
constant-in-`s` finite-dimensional stabilization `L : Aux n →L[ℝ] t.Y` which:
1. is surjective for `(t.path s).1` at every `s : unitInterval`,
2. pulls back via `t.exit.symm` and `t.exit'.symm` to `FloerCompactStabilization m` and
   `FloerCompactStabilization m'` of the same dimension `n`, and
3. admits basis representatives `(F.tgt 0).rel (F.Ψ 0 (L (Pi.single i 1))) (ηBasis i)` with a
   uniform axial support bound `R_supp ≥ 0`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family

open Filter Topology Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (compactSupportTarget dense_compactSupportTarget)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (uniform_auxiliary)

/-- Promote any linear map `Aux n →ₗ[ℝ] Y` into a continuous linear map via coordinate
projections on `Fin n → ℝ`. -/
def auxToCLM {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Aux n →ₗ[ℝ] Y) : Aux n →L[ℝ] Y :=
  ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight
    (f (Pi.single i (1 : ℝ)))

theorem auxToCLM_apply {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Aux n →ₗ[ℝ] Y) (a : Aux n) : auxToCLM f a = f a := by
  have ha : a = ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : Aux n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [ha, map_sum]
  simp only [auxToCLM, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, LinearMap.map_smul]

theorem includeData_eq_of_weight_stage_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ₁ δ₂ : ℝ} {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p q k δ₁ R₁} {s₂ : FloerStage T p q k δ₂ R₂}
    (hδ : δ₁ = δ₂) (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  subst hδ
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

private theorem tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h
  cases hη
  rfl

/-- Pull back a target representative from a `FloerDataFamily` fibre to an endpoint
`FloerModelledDatum` when their underlying `(weight, path, map)` agree. -/
theorem endpoint_tgt_rel_of_family {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {R : ℕ} {s : FloerStage T p q k δ' R} {m : FloerModelledDatum T p q k δ}
    (hδ : δ' = δ) (hpath : s.path = m.stage.path) (hmap : s.map = m.stage.map)
    {Ws Ys : Type} [NormedAddCommGroup Ws] [NormedSpace ℝ Ws]
    [NormedAddCommGroup Ys] [NormedSpace ℝ Ys]
    {src : FloerSourceModel s.includeData.1 Ws} {tgt : FloerTargetModel s.includeData.1 Ys}
    {op : Ws →L[ℝ] Ys} (hmod : IsFloerLinearizationOn src tgt op)
    {f : m.Y → Ys}
    (hrep : ∀ (w : m.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel w η → tgt.rel (f w) η)
    {w : m.Y} {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hη : tgt.rel (f w) η) :
    m.tgt.rel w η := by
  have hdata : s.includeData.1 = m.stage.includeData.1 :=
    includeData_eq_of_weight_stage_eq hδ hpath hmap
  let ms : FloerSourceModel m.stage.includeData.1 Ws := hdata ▸ src
  let mt : FloerTargetModel m.stage.includeData.1 Ys := hdata ▸ tgt
  have hmod' : IsFloerLinearizationOn ms mt op := isFloerLinearizationOn_cast hdata hmod
  obtain ⟨_, eY, _, heY, _⟩ :=
    FloerDerivative.comparison m.stage.includeData.1 Ws Ys m.W m.Y
      ms mt m.src m.tgt op m.op hmod' m.models
  obtain ⟨η', hη'⟩ := m.tgt.isRealization.exists_rep w
  have hfη' : mt.rel (f w) η' := (tgt_rel_cast hdata HEq.rfl).mpr (hrep w η' hη')
  have heq : eY (f w) = w := m.tgt.isRealization.unique _ _ η' (heY (f w) η' hfη') hη'
  have hfη : mt.rel (f w) η := (tgt_rel_cast hdata HEq.rfl).mpr hη
  rw [← heq]
  exact heY (f w) η hfη

/-- Surjectivity of a stabilized operator transfers across Banach-space conjugation. -/
theorem surjective_stabilizedValue_of_conj {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hsurj : Function.Surjective (stabilizedValue (conjugated D e f) L)) :
    Function.Surjective (stabilizedValue D (f.symm.toLinearMap.comp L)) := by
  intro y₁
  obtain ⟨⟨a, w⟩, hw⟩ := hsurj (f y₁)
  refine ⟨(a, e.symm w), ?_⟩
  change f.symm (L a) + D (e.symm w) = y₁
  apply f.injective
  rw [map_add, f.apply_symm_apply]
  exact hw

/-- Uniform compactly supported stabilization data along a `FloerTransport` and its
`FloerDataFamily`. -/
structure UniformCompactStab {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} (t : FloerTransport m m')
    (F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) where
  n : ℕ
  L : Aux n →L[ℝ] t.Y
  surj : ∀ s : unitInterval, Function.Surjective (stabilizedValue (t.path s).1 L.toLinearMap)
  C₀ : FloerCompactStabilization m
  C₁ : FloerCompactStabilization m'
  hn₀ : C₀.n = n
  hn₁ : C₁.n = n
  hL₀ : ∀ a : Aux C₀.n, L (auxCast hn₀ a) = t.exit (C₀.L a)
  hL₁ : ∀ a : Aux C₁.n, L (auxCast hn₁ a) = t.exit' (C₁.L a)
  R_supp : ℝ
  hR_supp_nonneg : 0 ≤ R_supp
  ηBasis : Fin n → PlaneCoord → (PlaneCoord →L[ℝ] T.E)
  hηBasis_rel : ∀ i : Fin n,
    letI := F.normedYs 0
    letI := F.spaceYs 0
    (F.tgt 0).rel (F.Ψ 0 (L (Pi.single i 1))) (ηBasis i)
  hηBasis_supp : ∀ (i : Fin n) (y : PlaneCoord), R_supp ≤ |y 1| → ηBasis i y = 0

/-- Every `FloerTransport` with its `FloerDataFamily` admits a constant-in-`s` compactly
supported surjective stabilization `L : Aux n →L[ℝ] t.Y` matching compactly supported
stabilizations at both endpoints `m` and `m'`. -/
theorem exists_uniformCompactStab {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ} (t : FloerTransport m m')
    (F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) :
    Nonempty (UniformCompactStab t F) := by
  letI := F.normedWs 0
  letI := F.spaceWs 0
  letI := F.normedYs 0
  letI := F.spaceYs 0
  letI := F.normedWs 1
  letI := F.spaceWs 1
  letI := F.normedYs 1
  letI := F.spaceYs 1
  let S₀ : Submodule ℝ (F.Ys 0) := compactSupportTarget (F.tgt 0)
  have hS₀_dense : Dense (S₀ : Set (F.Ys 0)) := dense_compactSupportTarget (F.tgt 0)
  let S : Submodule ℝ t.Y := S₀.comap (F.Ψ 0).toLinearMap
  have hS_dense : Dense (S : Set t.Y) := by
    have heq : (S : Set t.Y) = (F.Ψ 0).symm '' (S₀ : Set (F.Ys 0)) := by
      ext y
      simp only [SetLike.mem_coe, Submodule.mem_comap, Set.mem_image, S]
      constructor
      · intro hy
        exact ⟨F.Ψ 0 y, hy, (F.Ψ 0).symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [heq]
    exact (F.Ψ 0).symm.surjective.denseRange.dense_image (F.Ψ 0).symm.continuous hS₀_dense
  obtain ⟨n, Llin, hLrange, hLsurj⟩ :=
    uniform_auxiliary (fun s : unitInterval => (t.path s).1)
      (continuous_subtype_val.comp t.path.continuous) (fun s => (t.path s).2) S hS_dense
  let L : Aux n →L[ℝ] t.Y := auxToCLM Llin
  have hL_eq : L.toLinearMap = Llin := LinearMap.ext fun a => auxToCLM_apply Llin a
  have hsurj : ∀ s : unitInterval, Function.Surjective (stabilizedValue (t.path s).1 L.toLinearMap) := by
    intro s
    rw [hL_eq]
    exact hLsurj s
  have hmem : ∀ a : Aux n, F.Ψ 0 (L a) ∈ compactSupportTarget (F.tgt 0) := fun a => by
    have : L a ∈ S := by
      rw [auxToCLM_apply]
      exact hLrange ⟨a, rfl⟩
    exact this
  let C₀ : FloerCompactStabilization m :=
    { n := n
      L := t.exit.symm.toLinearMap.comp L.toLinearMap
      surj := by
        have h0 : (t.path 0).1 = conjugated m.op t.entry t.exit := congrArg Subtype.val t.path.source
        have hs0 := hsurj 0
        rw [h0] at hs0
        exact surjective_stabilizedValue_of_conj m.op t.entry t.exit L.toLinearMap hs0
      away := fun a => by
        obtain ⟨η, hηrel, R, hR⟩ := hmem a
        refine ⟨η, ?_, R, hR⟩
        have hrel0 : (F.tgt 0).rel (F.Ψ 0 (t.exit (t.exit.symm (L a)))) η := by
          simpa using hηrel
        exact endpoint_tgt_rel_of_family F.weight_zero F.path_zero F.map_zero (F.models 0)
          (fun w η' hw => F.exit_rep w η' hw) hrel0 }
  let C₁ : FloerCompactStabilization m' :=
    { n := n
      L := t.exit'.symm.toLinearMap.comp L.toLinearMap
      surj := by
        have h1 : (t.path 1).1 = conjugated m'.op t.entry' t.exit' := congrArg Subtype.val t.path.target
        have hs1 := hsurj 1
        rw [h1] at hs1
        exact surjective_stabilizedValue_of_conj m'.op t.entry' t.exit' L.toLinearMap hs1
      away := fun a => by
        obtain ⟨η, hηrel, R, hR⟩ := hmem a
        let η₁ : PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
          fun y => (F.tgtTransport 1 y : T.E →L[ℝ] T.E).comp (η y)
        refine ⟨η₁, ?_, R, fun y hy => ?_⟩
        · have hrel1 : (F.tgt 1).rel (F.Ψ 1 (t.exit' (t.exit'.symm (L a)))) η₁ := by
            simpa using F.tgt_rep 1 (L a) η hηrel
          exact endpoint_tgt_rel_of_family F.weight_one F.path_one F.map_one (F.models 1)
            (fun w η' hw => F.exit_rep' w η' hw) hrel1
        · simp [η₁, hR y hy] }
  have hbasis_ex : ∀ i : Fin n, ∃ (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (R : ℝ),
      (F.tgt 0).rel (F.Ψ 0 (L (Pi.single i 1))) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := by
    intro i
    obtain ⟨η, hηrel, R, hR⟩ := hmem (Pi.single i 1)
    exact ⟨η, R, hηrel, hR⟩
  choose ηBasis RBasis hηBasis_rel hηBasis_supp using hbasis_ex
  let R_supp : ℝ := ∑ i : Fin n, max 0 (RBasis i)
  have hR_supp_nonneg : 0 ≤ R_supp :=
    Finset.sum_nonneg fun i _ => le_max_left 0 (RBasis i)
  have hR_le : ∀ i : Fin n, RBasis i ≤ R_supp := fun i =>
    (le_max_right 0 (RBasis i)).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (RBasis j)) (Finset.mem_univ i))
  refine ⟨{
    n := n
    L := L
    surj := hsurj
    C₀ := C₀
    C₁ := C₁
    hn₀ := rfl
    hn₁ := rfl
    hL₀ := fun a => by
      change L (auxCast rfl a) = t.exit (t.exit.symm (L a))
      rw [t.exit.apply_symm_apply]
      rfl
    hL₁ := fun a => by
      change L (auxCast rfl a) = t.exit' (t.exit'.symm (L a))
      rw [t.exit'.apply_symm_apply]
      rfl
    R_supp := R_supp
    hR_supp_nonneg := hR_supp_nonneg
    ηBasis := ηBasis
    hηBasis_rel := hηBasis_rel
    hηBasis_supp := fun i y hy => hηBasis_supp i y ((hR_le i).trans hy) }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family

end
