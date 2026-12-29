import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Fixed
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Continuity
import ImplicitAtlas.Specs.Full.EL.FredholmLine
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Comparison of stabilized surjectivity across weights and at a reference parameter -/

/-! Comparison across two admissible weights using the stabilization exact sequence. -/
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL

theorem surj_of_index_comparison {W Y U V F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {L : F →ₗ[ℝ] Y} {M : F →ₗ[ℝ] V}
    (hA : fredholmCondition A) (hB : fredholmCondition B) (hi : operatorIndex A = operatorIndex B)
    (j : W →ₗ[ℝ] U) (hj : Function.Injective j)
    (hc : ∀ w a, A w = L a → B (j w) = M a)
    (hs : Function.Surjective (stabilizedValue B M)) :
    Function.Surjective (stabilizedValue A L) := by
  haveI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  haveI : FiniteDimensional ℝ (operatorKernel B) := hB.2.1
  haveI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  haveI : FiniteDimensional ℝ (operatorCokernel B) := hB.2.2
  let k : operatorKernel A →ₗ[ℝ] operatorKernel B :=
    (j.comp (LinearMap.ker A.toLinearMap).subtype).codRestrict _ (by
      intro w
      change B (j w) = 0
      rw [← M.map_zero]
      have hw : A w = 0 := w.property
      exact hc _ 0 (hw.trans L.map_zero.symm))
  have hk : Function.Injective k := by
    intro x y h
    exact Subtype.ext (hj (congrArg Subtype.val h))
  have hk' := LinearMap.finrank_le_finrank_of_injective hk
  change (Module.finrank ℝ (operatorKernel A) : ℤ) - Module.finrank ℝ (operatorCokernel A) =
    (Module.finrank ℝ (operatorKernel B) : ℤ) - Module.finrank ℝ (operatorCokernel B) at hi
  have hr : Module.finrank ℝ (operatorCokernel A) ≤ Module.finrank ℝ (operatorCokernel B) := by
    omega
  let a := stabilizationBoundary A L
  let b := stabilizationBoundary B M
  have hker : LinearMap.ker a ≤ LinearMap.ker b := by
    intro x hx
    change (LinearMap.range A.toLinearMap).mkQ (L x) = 0 at hx
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨j w,hc w x hw⟩
  have hβ : LinearMap.range b = ⊤ := LinearMap.range_eq_top.mpr
    ((stabilization_surjective_iff B M).mp hs)
  have hα := a.finrank_range_add_finrank_ker
  have hβ' := b.finrank_range_add_finrank_ker
  rw [hβ, finrank_top] at hβ'
  have hle := Submodule.finrank_mono hker
  apply (stabilization_surjective_iff A L).mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℝ (LinearMap.range a) = _
  have hu := (LinearMap.range a).finrank_le
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open scoped ENNReal
private theorem floerTailBound_mono_weight {n k : ℕ} {δ₁ δ₂ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {bound : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (hN : 0 ≤ N)
    (h : FloerTailBound k δ₂ N f bound) : FloerTailBound k δ₁ N f bound := by
  obtain ⟨G, hG, hlt⟩ := h
  refine ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono' (by
    exact ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet).inter
      ((measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet))
    fun y hy => ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hN.trans hy.2.2))

variable {x : FloerOperatorDatum} {δ : ℝ} {hδ : 0 < δ} {hle : δ ≤ x.raw.δ}
  {W Y U V : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem source_inclusion (s : FloerSourceModel x W)
    (s' : FloerSourceModel (withWeightDatum x hδ hle) U) :
    ∃ j : W →ₗ[ℝ] U, Function.Injective j ∧ ∀ w ξ, s.rel w ξ → s'.rel (j w) ξ := by
  let y := withWeightDatum x hδ hle
  let c := transportChoice (hδ' := hδ) (hle := hle) s.choice
  obtain ⟨Z,_,_,_,r,hr⟩ := FloerModels.proved.1 y c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.1 y Z U r s'
  have hex : ∀ w, ∃ u, ∀ ξ, s.rel w ξ → s'.rel u ξ := by
    intro w
    obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
    have h := s.isRealization.rep_mem _ _ hξ
    have h' : ξ ∈ r.choice.sourceCarrier := by
      rw [hr]
      refine ⟨h.1,fun P => h.2.1 ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,
        P.isCompact_closure,P.inPatch⟩,fun b => ?_⟩
      exact (isFloerTail_iff_bound _ _ _ _).mpr
        (floerTailBound_mono_weight hle s.choice.zero_le_cut
          ((isFloerTail_iff_bound _ _ _ _).mp (h.2.2 b)))
    obtain ⟨z,hz⟩ := r.isRealization.surj _ h'
    exact ⟨e z,fun ζ hζ => sourceModel_rel_of_ae _ (he z _ hz) (sourceModel_rel_ae_eq _ hξ hζ)⟩
  choose j hj using hex
  let J : W →ₗ[ℝ] U :=
    { toFun := j
      map_add' := by
        intro a b
        obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_add _ _ _ _ hα hβ))
          (s'.isRealization.rel_add _ _ _ _ (hj _ _ hα) (hj _ _ hβ))
      map_smul' := by
        intro a b
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_smul a _ _ hβ))
          (s'.isRealization.rel_smul a _ _ (hj _ _ hβ)) }
  refine ⟨J,?_,hj⟩
  intro a b hab
  obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
  obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
  have ha : s'.rel (J a) α := hj _ _ hα
  rw [hab] at ha
  exact s.rel_injective (sourceModel_rel_of_ae s hα (sourceModel_rel_ae_eq s' ha (hj _ _ hβ))) hβ

theorem target_inclusion (s : FloerTargetModel x W)
    (s' : FloerTargetModel (withWeightDatum x hδ hle) U) :
    ∃ j : W →ₗ[ℝ] U, Function.Injective j ∧ ∀ w ξ, s.rel w ξ → s'.rel (j w) ξ := by
  let y := withWeightDatum x hδ hle
  let c := transportChoice (hδ' := hδ) (hle := hle) s.choice
  obtain ⟨Z,_,_,_,r,hr⟩ := FloerModels.proved.2.1 y c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.2 y Z U r s'
  have hex : ∀ w, ∃ u, ∀ ξ, s.rel w ξ → s'.rel u ξ := by
    intro w
    obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
    have h := s.isRealization.rep_mem _ _ hξ
    have h' : ξ ∈ r.choice.targetCarrier := by
      rw [hr]
      refine ⟨h.1,h.2.1,fun i => ⟨fun P => (h.2.2 i).1 ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,
        P.isCompact_closure,P.inPatch⟩,fun b => ?_⟩⟩
      exact (isFloerTail_iff_bound _ _ _ _).mpr
        (floerTailBound_mono_weight hle s.choice.zero_le_cut
          ((isFloerTail_iff_bound _ _ _ _).mp ((h.2.2 i).2 b)))
    obtain ⟨z,hz⟩ := r.isRealization.surj _ h'
    exact ⟨e z,fun ζ hζ => targetModel_rel_of_ae _ (he z _ hz) (targetModel_rel_ae_eq _ hξ hζ)⟩
  choose j hj using hex
  let J : W →ₗ[ℝ] U :=
    { toFun := j
      map_add' := by
        intro a b
        obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_add _ _ _ _ hα hβ))
          (s'.isRealization.rel_add _ _ _ _ (hj _ _ hα) (hj _ _ hβ))
      map_smul' := by
        intro a b
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_smul a _ _ hβ))
          (s'.isRealization.rel_smul a _ _ (hj _ _ hβ)) }
  refine ⟨J,?_,hj⟩
  intro a b hab
  obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
  obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
  have ha : s'.rel (J a) α := hj _ _ hα
  rw [hab] at ha
  exact s.rel_injective (targetModel_rel_of_ae s hα (targetModel_rel_ae_eq s' ha (hj _ _ hβ))) hβ

theorem lift_surjectivity [CompleteSpace W] [CompleteSpace U] [CompleteSpace Y] [CompleteSpace V]
    {s : FloerSourceModel x W} {t : FloerTargetModel x Y}
    {s' : FloerSourceModel (withWeightDatum x hδ hle) U}
    {t' : FloerTargetModel (withWeightDatum x hδ hle) V}
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {n : ℕ} {L : Aux n →ₗ[ℝ] Y} {M : Aux n →ₗ[ℝ] V}
    (hA : IsFloerLinearizationOn s t A) (hB : IsFloerLinearizationOn s' t' B)
    (hcmp : ∀ a, ∃ η, t.rel (L a) η ∧ t'.rel (M a) η)
    (hs : Function.Surjective (stabilizedValue B M)) :
    Function.Surjective (stabilizedValue A L) := by
  obtain ⟨j,hj,hrep⟩ := source_inclusion s s'
  have hi := operatorIndex_eq_of_le_weight x hδ hle hB.isFloerLinearization hA.isFloerLinearization
  refine surj_of_index_comparison (FloerOperatorFredholm.proved _ _ _ _ _ _ hA)
    (FloerOperatorFredholm.proved _ _ _ _ _ _ hB) hi.symm j hj ?_ hs
  intro w a hw
  obtain ⟨η,hη,hη'⟩ := hcmp a
  obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
  obtain ⟨C⟩ := hB.1
  rw [← hw] at hη
  refine t'.rel_injective ((hB.2 C _ _ (hrep _ _ hξ) η (t'.isRealization.rep_mem _ _ hη')).mpr ?_) hη'
  let C' : FloerConnectionData x.raw :=
    { lc := C.lc
      smooth := C.smooth
      changes := C.changes
      symmetric := C.symmetric
      metric := C.metric }
  exact fun P => hA.weak C' hξ hη
    ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (uniform_auxiliary)

theorem compact_suffices [CompleteSpace W] [CompleteSpace Y]
    (t : FloerTargetModel x Y) {A : W →L[ℝ] Y} {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hA : fredholmCondition A)
    (h : ∀ y ∈ compactSupportTarget t, ∃ w, stabilizedValue A L w = y) :
    Function.Surjective (stabilizedValue A L) := by
  obtain ⟨k,K,hK,hs⟩ := uniform_auxiliary (fun _ : Interval => A) continuous_const
    (fun _ => hA) (compactSupportTarget t) (dense_compactSupportTarget t)
  intro y
  obtain ⟨⟨a,w⟩,rfl⟩ := hs 0 y
  obtain ⟨⟨b,v⟩,hb⟩ := h (K a) (hK ⟨a,rfl⟩)
  refine ⟨(b,v+w),?_⟩
  change L b + A v = K a at hb
  change L b + A (v + w) = K a + A w
  rw [map_add,← add_assoc,hb]

private lemma target_cast_aux {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h; cases hη; rfl

theorem compact_representative [CompleteSpace Y] [CompleteSpace V]
    (t : FloerTargetModel x Y) (t' : FloerTargetModel (withWeightDatum x hδ hle) V)
    (η : FloerForms x.raw) (hη : η ∈ t'.choice.targetCarrier)
    (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) :
    ∃ y, t.rel y η := by
  have hw : withWeightDatum x x.raw.small.2.1 le_rfl = x := by
    rcases x with ⟨⟨T, p, q, k, δ, path, small, u, weighted⟩, h1, h2⟩
    rfl
  let th : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) Y := hw.symm ▸ t
  have hcast : ∀ y η, th.rel y η → t.rel y η := by
    intro v ζ hz
    exact (target_cast_aux hw.symm HEq.rfl).mp hz
  obtain ⟨e,_,he⟩ := target_mul_iso_any t' th
  let α := x.raw.δ - δ
  have hc := mul_mem t' (expWeight α) (contDiff_expWeight α) (expWeight_periodic α) η hη R hs
  obtain ⟨v,hv⟩ := t'.isRealization.surj _ hc
  have hh := he v _ hv
  refine ⟨e.symm v,hcast _ _ ?_⟩
  have heq : mulForms (δ - x.raw.δ) (fun y => expWeight α y • η y) = η := by
    funext y
    simp only [mulForms, expWeight, α, smul_smul, ← Real.exp_add,
      show ∀ r : ℝ, (δ - x.raw.δ) * r + (x.raw.δ - δ) * r = 0 by intro r; ring,
      Real.exp_zero, one_smul]
  rw [heq] at hh
  exact hh

theorem descend_surjectivity [CompleteSpace W] [CompleteSpace U] [CompleteSpace Y] [CompleteSpace V]
    {s : FloerSourceModel x W} {t : FloerTargetModel x Y}
    {s' : FloerSourceModel (withWeightDatum x hδ hle) U}
    {t' : FloerTargetModel (withWeightDatum x hδ hle) V}
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {n : ℕ} {L : Aux n →ₗ[ℝ] Y} {M : Aux n →ₗ[ℝ] V}
    (hA : IsFloerLinearizationOn s t A) (hB : IsFloerLinearizationOn s' t' B)
    (hcmp : ∀ a, ∃ η, t.rel (L a) η ∧ t'.rel (M a) η)
    (hs : Function.Surjective (stabilizedValue A L)) :
    Function.Surjective (stabilizedValue B M) := by
  obtain ⟨j,_,hrep⟩ := source_inclusion s s'
  refine compact_suffices t' M (FloerOperatorFredholm.proved _ _ _ _ _ _ hB) ?_
  rintro z ⟨η,hη,R,hR⟩
  obtain ⟨y,hy⟩ := compact_representative t t' η (t'.isRealization.rep_mem _ _ hη) R hR
  obtain ⟨⟨a,w⟩,hw⟩ := hs y
  change L a + A w = y at hw
  obtain ⟨ζ,hζ,hζ'⟩ := hcmp a
  have hA' : t.rel (A w) (η - ζ) := by
    rw [show A w = y - L a by rw [← hw]; abel]
    exact FloerOperatorBound.target_sub t hy hζ
  have hB' := FloerOperatorBound.target_sub t' hη hζ'
  obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
  obtain ⟨C⟩ := hB.1
  refine ⟨(a,j w),?_⟩
  change M a + B (j w) = z
  rw [add_comm, ← eq_sub_iff_add_eq]
  refine t'.rel_injective ((hB.2 C _ _ (hrep _ _ hξ) _ (t'.isRealization.rep_mem _ _ hB')).mpr ?_) hB'
  let C' : FloerConnectionData x.raw :=
    { lc := C.lc
      smooth := C.smooth
      changes := C.changes
      symmetric := C.symmetric
      metric := C.metric }
  exact fun P => hA.weak C' hξ hA'
    ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
theorem compare_weights {d : ℝ} (m : FloerModelledDatum T p q k δ)
    (D : FloerModelledDatum T p q k d) (hle : d ≤ δ)
    (hp : D.stage.path = m.stage.path) (hm : D.stage.map = m.stage.map)
    {n : ℕ} (L : Aux n →ₗ[ℝ] m.Y) (M : Aux n →ₗ[ℝ] D.Y)
    (h : ∀ a, ∃ η, m.tgt.rel (L a) η ∧ D.tgt.rel (M a) η) :
    Function.Surjective (stabilizedValue m.op L) ↔ Function.Surjective (stabilizedValue D.op M) := by
  haveI := m.completeW
  haveI := m.completeY
  haveI := D.completeW
  haveI := D.completeY
  have hd := D.stage.small.2.1
  have hA := m.models
  have hB := D.models
  cases m with | mk R S =>
    cases D with | mk R' S' =>
      cases S
      cases S'
      dsimp only at hp hm
      subst hp
      subst hm
      exact ⟨descend_surjectivity (hδ := hd) (hle := hle) hA hB h,
        lift_surjectivity (hδ := hd) (hle := hle) hA hB h⟩

private theorem weak_transfer {R R' : ℕ} (S : FloerStage T p q k δ R)
    (S' : FloerStage T p q k δ R') (hp : S.path = S'.path) (hm : S.map = S'.map)
    (C : FloerConnectionData S.includeData.1.raw) :
    ∃ C' : FloerConnectionData S'.includeData.1.raw, ∀ ξ η,
      FloerWeakEquation C .trajectory ξ η → FloerWeakEquation C' .trajectory ξ η := by
  cases S
  cases S'
  dsimp only at hp hm
  subst hp
  subst hm
  exact ⟨C,fun _ _ h => h⟩

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

theorem matrix_diag (s : unitInterval) (y : PlaneCoord) (v : T.E) :
    standardMatrix F s s y v = v := by
  let J := (F.stage s).path.J (y 1)
  let z := floerPoint (F.stage s).map y
  let J' : T.E →L[ℝ] T.E := J.endo z
  have hJ : J' (J' v) = -v := J.sq z v
  change (1/2 : ℝ) • (v - J' (J' v)) = v
  rw [hJ]
  module

theorem center_surj (U : UniformCompactStab t F) (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    {R : ℕ} (X : unitInterval → FloerStage T p q k d R)
    (A : unitInterval → (D.W →L[ℝ] D.Y)) (B : unitInterval → (Aux U.n →L[ℝ] D.Y))
    (s₀ : unitInterval) (hle : d ≤ F.weight (γ s₀))
    (hp : D.stage.path = (F.stage (γ s₀)).path)
    (hm : D.stage.map = (F.stage (γ s₀)).map)
    (hX : (X s₀).path = (F.stage (γ s₀)).path)
    (hX' : (X s₀).map = (F.stage (γ s₀)).map)
    (hσ : ∀ y, (σ s₀ y).toContinuousLinearMap = standardMatrix F (γ s₀) (γ s₀) y)
    (hA : RealizesOp D X σ A) (hB : RealizesStab F U γ D σ B) :
    A s₀ = D.op ∧ Function.Surjective (stabilizedValue D.op (B s₀).toLinearMap) := by
  have hpush (η : Form T) : push (σ s₀) η = η := by
    funext y
    ext v
    simp only [push, hσ, ContinuousLinearMap.comp_apply, matrix_diag]
  constructor
  · ext w
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep w
    obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep (A s₀ w)
    obtain ⟨C,hC⟩ := hA s₀
    obtain ⟨C',hC'⟩ := weak_transfer (X s₀) D.stage (hX.trans hp.symm) (hX'.trans hm.symm) C
    have hw := (hC w ξ η hξ hη).2
    rw [hpush η] at hw
    exact D.tgt.rel_injective hη ((D.models.2 C' w ξ hξ η
      (D.tgt.isRealization.rep_mem _ _ hη)).mpr (hC' ξ η hw))
  · refine (compare_weights (datum t F (γ s₀)) D hle hp hm
      (compactAt U (γ s₀)).L (B s₀).toLinearMap ?_).mp (compactAt U (γ s₀)).surj
    intro a
    obtain ⟨η,hη,hη',_⟩ := hB s₀ a
    rw [hpush η] at hη'
    exact ⟨η,hη',hη⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
theorem lower_datum (D : FloerModelledDatum T p q k δ)
    {d : ℝ} (hd : 0 < d) (hle : d ≤ δ) :
    ∃ (G : FloerModelledDatum T p q k d) (j : D.Y →ₗ[ℝ] G.Y),
      G.stage.path = D.stage.path ∧ G.stage.map = D.stage.map ∧
      (∀ v η, D.tgt.rel v η → G.tgt.rel (j v) η) ∧
      (∀ w η R, G.tgt.rel w η → (∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) →
        ∃ v, D.tgt.rel v η) := by
  let x := D.stage.includeData.1
  let x' := withWeightDatum x hd hle
  let c := transportChoice (hδ' := hd) (hle := hle) D.src.choice
  obtain ⟨W,hw,hw',hcw,S,_⟩ := FloerModels.proved.1 x' c
  obtain ⟨Y,hy,hy',hcy,M,_⟩ := FloerModels.proved.2.1 x' c
  letI := hw
  letI := hw'
  letI := hcw
  letI := hy
  letI := hy'
  letI := hcy
  haveI := D.completeY
  obtain ⟨_,_,A,hA,hfred⟩ := FloerDerivative.onModels x' W Y S M
  let G : FloerModelledDatum T p q k d :=
    { R := D.R
      stage :=
        { path := D.stage.path
          small := D.stage.path.shrink D.stage.small hd hle
          map := D.stage.map
          weighted := weighted_shrink D.stage.weighted hle
          left := D.stage.left
          right := D.stage.right }
      W := W
      Y := Y
      completeW := hcw
      completeY := hcy
      src := S
      tgt := M
      op := A
      models := hA
      fredholm := hfred }
  obtain ⟨j,_,hj⟩ := target_inclusion D.tgt M
  refine ⟨G,j,rfl,rfl,hj,fun w η R hw hs => ?_⟩
  exact compact_representative D.tgt M η (M.isRealization.rep_mem _ _ hw) R hs

/-- Solve only on compact representatives at the common weight. -/
theorem by_lowering (D : FloerModelledDatum T p q k δ) {e : ℕ}
    (L : Aux e →ₗ[ℝ] D.Y) {d : ℝ} (hd : 0 < d) (hle : d ≤ δ)
    (h : ∀ (G : FloerModelledDatum T p q k d) (j : D.Y →ₗ[ℝ] G.Y),
      G.stage.path = D.stage.path → G.stage.map = D.stage.map →
      (∀ v η, D.tgt.rel v η → G.tgt.rel (j v) η) →
      ∀ η R, (∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) →
        η ∈ D.tgt.choice.targetCarrier →
        ∃ a w, G.tgt.rel (j (L a) + G.op w) η) :
    Function.Surjective (stabilizedValue D.op L) := by
  obtain ⟨G,j,hp,hm,hj,hr⟩ := lower_datum D hd hle
  haveI := G.completeW
  haveI := G.completeY
  refine (compare_weights D G hle hp hm L (j.comp L) ?_).mpr ?_
  · intro a
    obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep (L a)
    exact ⟨η,hη,hj _ _ hη⟩
  · refine compact_suffices G.tgt _ G.fredholm ?_
    rintro y ⟨η,hη,R,hR⟩
    obtain ⟨v,hv⟩ := hr _ _ R hη hR
    obtain ⟨a,w,hw⟩ := h G j hp hm hj η R hR (D.tgt.isRealization.rep_mem v η hv)
    exact ⟨(a,w),G.tgt.rel_injective hw hη⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
