import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Rank
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Exp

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

private lemma tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h; cases hη; rfl

private theorem compact_representative [CompleteSpace Y] [CompleteSpace V]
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
    exact (tgt_rel_cast hw.symm HEq.rfl).mp hz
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
