import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import Mathlib

/-!
# Uniform stabilization on an interval and the local correction of right inverses

The two analytic inputs of Pardon C.13, (C.13.19)–(C.13.22), used by the determinant families.

* `intervalAnalysis`: a norm continuous family of Fredholm operators on `[0,1]` has one finite
  dimensional stabilization with values in any dense subspace, and a right inverse prescribed at
  `t = 1` extends to a continuous family of right inverses.
* `correctionAnalysis`: the locus where an approximate right inverse can be corrected is open,
  the correction and the projection are continuous there, and Fredholm operators with surjective
  stabilization have a bounded right inverse.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The augmented operator depends continuously on the underlying operator. -/
theorem continuous_augmented {X : Type*} [TopologicalSpace X] (D : X → W →L[ℝ] Y)
    (hD : Continuous D) {n : ℕ} (L : Aux n →ₗ[ℝ] Y) :
    Continuous fun x => augmented (D x) L := by
  have e : (fun x => augmented (D x) L) = fun x =>
      (LinearMap.toContinuousLinearMap L).comp (ContinuousLinearMap.fst ℝ (Aux n) W) +
        (D x).comp (ContinuousLinearMap.snd ℝ (Aux n) W) := by
    funext x
    refine ContinuousLinearMap.ext fun z => ?_
    rfl
  rw [e]
  exact continuous_const.add (hD.clm_comp continuous_const)

/-! ### The correction locus -/

theorem isOpen_canCorrect [CompleteSpace Y] :
    IsOpen {z : (W →L[ℝ] Y) × (Y →L[ℝ] W) | CanCorrect z.1 z.2} := by
  have h : IsOpen (Set.range ((↑) : (Y ≃L[ℝ] Y) → Y →L[ℝ] Y)) := ContinuousLinearEquiv.isOpen
  have hc : Continuous fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => z.1.comp z.2 :=
    continuous_fst.clm_comp continuous_snd
  have e : {z : (W →L[ℝ] Y) × (Y →L[ℝ] W) | CanCorrect z.1 z.2} =
      (fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => z.1.comp z.2) ⁻¹'
        Set.range ((↑) : (Y ≃L[ℝ] Y) → Y →L[ℝ] Y) := by
    ext z
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, he.symm⟩
    · rintro ⟨e, he⟩
      exact ⟨e, he.symm⟩
  rw [e]
  exact h.preimage hc

theorem continuousOn_correct [CompleteSpace Y] :
    ContinuousOn (fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => correct z.1 z.2)
      {z | CanCorrect z.1 z.2} := by
  have hi : ContinuousOn (fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => (z.1.comp z.2).inverse)
      {z | CanCorrect z.1 z.2} := by
    intro z hz
    obtain ⟨e, he⟩ := hz
    have h1 : ContinuousAt (ContinuousLinearMap.inverse : (Y →L[ℝ] Y) → Y →L[ℝ] Y)
        (z.1.comp z.2) := by
      rw [he]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
    have h2 : Continuous fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => z.1.comp z.2 :=
      continuous_fst.clm_comp continuous_snd
    exact (ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => z.1.comp z.2) h1
        h2.continuousAt).continuousWithinAt
  exact continuous_snd.continuousOn.clm_comp hi

theorem continuousOn_project [CompleteSpace Y] :
    ContinuousOn (fun z : (W →L[ℝ] Y) × (Y →L[ℝ] W) => project z.1 (correct z.1 z.2))
      {z | CanCorrect z.1 z.2} :=
  continuousOn_const.sub (continuousOn_correct.clm_comp continuous_fst.continuousOn)

theorem canCorrect_of_norm_lt [CompleteSpace Y] (A : W →L[ℝ] Y) (Q : Y →L[ℝ] W)
    (h : ‖ContinuousLinearMap.id ℝ Y - A.comp Q‖ < 1) : CanCorrect A Q := by
  have hu : IsUnit (A.comp Q : Y →L[ℝ] Y) := by
    have h1 := isUnit_one_sub_of_norm_lt_one (R := Y →L[ℝ] Y)
      (x := ContinuousLinearMap.id ℝ Y - A.comp Q) h
    have e : (1 : Y →L[ℝ] Y) - (ContinuousLinearMap.id ℝ Y - A.comp Q) = A.comp Q := by
      rw [ContinuousLinearMap.one_def]
      abel
    rwa [e] at h1
  obtain ⟨u, hu⟩ := hu
  refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
  rw [← hu]
  exact ContinuousLinearMap.ext fun _ => rfl

/-! ### Bounded right inverses -/

theorem finiteDimensional_ker_augmented (D : W →L[ℝ] Y) (h : fredholmCondition D) {n : ℕ}
    (L : Aux n →ₗ[ℝ] Y) :
    FiniteDimensional ℝ (LinearMap.ker (augmented D L).toLinearMap) := by
  have hk : FiniteDimensional ℝ (LinearMap.ker D.toLinearMap) := h.2.1
  refine Module.Finite.iff_fg.2 ?_
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst ℝ (Aux n) W) ?_ ?_
  · exact IsNoetherian.noetherian _
  · have hle : LinearMap.ker (augmented D L).toLinearMap ⊓
          LinearMap.ker (LinearMap.fst ℝ (Aux n) W) ≤
        (LinearMap.ker D.toLinearMap).map (LinearMap.inr ℝ (Aux n) W) := by
      rintro ⟨a, w⟩ ⟨h1, h2⟩
      have ha : a = 0 := by simpa using h2
      subst ha
      refine ⟨w, ?_, rfl⟩
      have h3 : L 0 + D w = 0 := h1
      simpa using h3
    have : FiniteDimensional ℝ
        (LinearMap.ker (augmented D L).toLinearMap ⊓
          LinearMap.ker (LinearMap.fst ℝ (Aux n) W) : Submodule ℝ (Aux n × W)) :=
      Submodule.finiteDimensional_of_le hle
    exact Module.Finite.iff_fg.1 this

theorem exists_right_inverse [CompleteSpace W] [CompleteSpace Y] (D : W →L[ℝ] Y)
    (h : fredholmCondition D) {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hs : Function.Surjective (stabilizedValue D L)) : ∃ Q, SplitBy (augmented D L) Q := by
  have := finiteDimensional_ker_augmented D h L
  have : CompleteSpace (LinearMap.ker (augmented D L).toLinearMap) :=
    FiniteDimensional.complete ℝ _
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.ker (augmented D L).toLinearMap)
  have hf : LinearMap.range (augmented D L) = ⊤ := LinearMap.range_eq_top.2 hs
  have hg : LinearMap.range P = ⊤ := LinearMap.range_eq_top.2 fun x => ⟨x, hP x⟩
  let e := ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl (augmented D L) P hf hg
    (LinearMap.isCompl_of_proj hP)
  refine ⟨(e.symm : (Y × LinearMap.ker (augmented D L).toLinearMap) →L[ℝ] Aux n × W).comp
    (ContinuousLinearMap.inl ℝ Y _), fun y => ?_⟩
  exact congrArg Prod.fst (e.apply_symm_apply (y, 0))

/-! ### Uniform stabilization -/

/-- A finite dimensional stabilization with values in a dense subspace, at one operator. -/
theorem exists_aux_at [CompleteSpace Y] (D : W →L[ℝ] Y) (h : fredholmCondition D)
    (S : Submodule ℝ Y) (hS : Dense (S : Set Y)) :
    ∃ (n : ℕ) (L : Aux n →ₗ[ℝ] Y), LinearMap.range L ≤ S ∧
      Function.Surjective (stabilizedValue D L) := by
  set R := LinearMap.range D.toLinearMap with hR
  have hclosed : IsClosed (R : Set Y) := by
    have e : (R : Set Y) = Set.range D := LinearMap.range_coe _
    rw [e]
    exact h.1
  have hfin : FiniteDimensional ℝ (Y ⧸ R) := h.2.2
  have htop : S.map R.mkQ = ⊤ := by
    have hd : Dense ((S.map R.mkQ : Submodule ℝ (Y ⧸ R)) : Set (Y ⧸ R)) := by
      rw [Submodule.map_coe]
      exact (Function.Surjective.denseRange (Submodule.mkQ_surjective R)).dense_image
        continuous_quot_mk hS
    have hc := Submodule.closed_of_finiteDimensional (S.map R.mkQ)
    refine SetLike.coe_injective ?_
    rw [Submodule.top_coe, ← hc.closure_eq]
    exact hd.closure_eq
  let b := Module.finBasis ℝ (Y ⧸ R)
  have hb : ∀ i, ∃ s ∈ S, R.mkQ s = b i := fun i => by
    have : b i ∈ S.map R.mkQ := by rw [htop]; trivial
    exact this
  choose s hsS hsb using hb
  let L : Aux (Module.finrank ℝ (Y ⧸ R)) →ₗ[ℝ] Y :=
    ∑ i, (LinearMap.proj i : Aux (Module.finrank ℝ (Y ⧸ R)) →ₗ[ℝ] ℝ).smulRight (s i)
  have hL : ∀ a, L a = ∑ i, a i • s i := fun a => by simp [L]
  refine ⟨_, L, ?_, fun y => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [hL]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsS i)
  · let c : Aux (Module.finrank ℝ (Y ⧸ R)) := fun i => b.repr (R.mkQ y) i
    have hc : R.mkQ (L c) = R.mkQ y := by
      rw [hL, map_sum]
      simp only [map_smul, hsb]
      exact b.sum_repr (R.mkQ y)
    have hmem : y - L c ∈ R := by
      have := (Submodule.Quotient.eq R).1 hc
      simpa using Submodule.neg_mem R this
    obtain ⟨w, hw⟩ := hmem
    refine ⟨(c, w), ?_⟩
    change L c + D w = y
    have hw' : D w = y - L c := hw
    rw [hw']
    abel

/-- Two stabilizations can be added: the sum works wherever one of them does. -/
theorem exists_aux_sum (S : Submodule ℝ Y) {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y)
    (L₂ : Aux n₂ →ₗ[ℝ] Y) (h₁ : LinearMap.range L₁ ≤ S) (h₂ : LinearMap.range L₂ ≤ S) :
    ∃ L : Aux (n₁ + n₂) →ₗ[ℝ] Y, LinearMap.range L ≤ S ∧
      ∀ D : W →L[ℝ] Y, (Function.Surjective (stabilizedValue D L₁) ∨
        Function.Surjective (stabilizedValue D L₂)) →
          Function.Surjective (stabilizedValue D L) := by
  let L : Aux (n₁ + n₂) →ₗ[ℝ] Y :=
    L₁.comp (LinearMap.funLeft ℝ ℝ (Fin.castAdd n₂)) +
      L₂.comp (LinearMap.funLeft ℝ ℝ (Fin.natAdd n₁))
  have hL : ∀ (a : Aux n₁) (b : Aux n₂), L (Fin.append a b) = L₁ a + L₂ b := fun a b => by
    have e1 : LinearMap.funLeft ℝ ℝ (Fin.castAdd n₂) (Fin.append a b) = a := by
      funext i
      exact Fin.append_left a b i
    have e2 : LinearMap.funLeft ℝ ℝ (Fin.natAdd n₁) (Fin.append a b) = b := by
      funext i
      exact Fin.append_right a b i
    change L₁ (LinearMap.funLeft ℝ ℝ (Fin.castAdd n₂) (Fin.append a b)) +
      L₂ (LinearMap.funLeft ℝ ℝ (Fin.natAdd n₁) (Fin.append a b)) = _
    rw [e1, e2]
  refine ⟨L, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact S.add_mem (h₁ ⟨_, rfl⟩) (h₂ ⟨_, rfl⟩)
  · intro D h y
    rcases h with h | h
    · obtain ⟨⟨a, w⟩, hw⟩ := h y
      refine ⟨(Fin.append a 0, w), ?_⟩
      change L (Fin.append a 0) + D w = y
      rw [hL, map_zero, add_zero]
      exact hw
    · obtain ⟨⟨b, w⟩, hw⟩ := h y
      refine ⟨(Fin.append 0 b, w), ?_⟩
      change L (Fin.append 0 b) + D w = y
      rw [hL, map_zero, zero_add]
      exact hw

theorem uniform_auxiliary [CompleteSpace W] [CompleteSpace Y] (D : Interval → W →L[ℝ] Y)
    (hD : Continuous D) (hf : ∀ t, fredholmCondition (D t)) (S : Submodule ℝ Y)
    (hS : Dense (S : Set Y)) : uniformAuxiliary D S := by
  choose n L hL hs using fun t => exists_aux_at (D t) (hf t) S hS
  choose Q hQ using fun t => exists_right_inverse (D t) (hf t) (L t) (hs t)
  let U : Interval → Set Interval := fun t => {s | CanCorrect (augmented (D s) (L t)) (Q t)}
  have hU : ∀ t, IsOpen (U t) := fun t =>
    (isOpen_canCorrect (W := Aux (n t) × W) (Y := Y)).preimage
      ((continuous_augmented D hD (L t)).prod_mk continuous_const)
  have hcov : (Set.univ : Set Interval) ⊆ ⋃ t, U t := fun t _ =>
    Set.mem_iUnion.2 ⟨t, (hQ t).canCorrect⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  have key : ∀ F : Finset Interval, ∃ (m : ℕ) (M : Aux m →ₗ[ℝ] Y), LinearMap.range M ≤ S ∧
      ∀ t ∈ F, ∀ s ∈ U t, Function.Surjective (stabilizedValue (D s) M) := by
    intro F
    induction F using Finset.induction with
    | empty => exact ⟨0, 0, by simp, by simp⟩
    | @insert a F _ ih =>
      obtain ⟨m, M, hM, hsur⟩ := ih
      obtain ⟨N, hN, hNs⟩ := exists_aux_sum (W := W) S (L a) M (hL a) hM
      refine ⟨_, N, hN, fun t ht s hst => hNs (D s) ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact Or.inl (CanCorrect.split hst).onto
      · exact Or.inr (hsur t ht s hst)
  obtain ⟨m, M, hM, hsur⟩ := key F
  refine ⟨m, M, hM, fun t => ?_⟩
  obtain ⟨i, hi, hti⟩ : ∃ i ∈ F, t ∈ U i := by simpa using hF (Set.mem_univ t)
  exact hsur i hi t hti

/-! ### Extension of a right inverse prescribed at the endpoint -/

theorem extend_endpoint [CompleteSpace W] [CompleteSpace Y] (D : Interval → W →L[ℝ] Y)
    (hD : Continuous D) (hf : ∀ t, fredholmCondition (D t)) {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hs : ∀ t, Function.Surjective (stabilizedValue (D t) L)) : extendEndpoint D L := by
  intro q hq
  have hA : Continuous fun t => augmented (D t) L := continuous_augmented D hD L
  choose Q hQ using fun t => exists_right_inverse (D t) (hf t) L (hs t)
  let U : Interval → Set Interval := fun t => {s | CanCorrect (augmented (D s) L) (Q t)}
  have hU : ∀ t, IsOpen (U t) := fun t =>
    (isOpen_canCorrect (W := Aux n × W) (Y := Y)).preimage (hA.prod_mk continuous_const)
  have hcov : (Set.univ : Set Interval) ⊆ ⋃ t, U t := fun t _ =>
    Set.mem_iUnion.2 ⟨t, (hQ t).canCorrect⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU hcov
  let C : Interval → Interval → Y →L[ℝ] Aux n × W := fun i s =>
    correct (augmented (D s) L) (Q i)
  have hC : ∀ i, ∀ s ∈ U i, ContinuousAt (C i) s := fun i s hsi => by
    have h1 : ContinuousOn (C i) (U i) :=
      (continuousOn_correct (W := Aux n × W) (Y := Y)).comp
        (hA.prod_mk continuous_const).continuousOn (fun _ h => h)
    exact h1.continuousAt ((hU i).mem_nhds hsi)
  let R' : Interval → Y →L[ℝ] Aux n × W := fun s => ∑ᶠ i, ρ i s • C i s
  have hR' : Continuous R' := ρ.continuous_finsum_smul (fun i s hsi => hC i s (hρ i hsi))
  have hsplit : ∀ s, (augmented (D s) L).comp (R' s) = ContinuousLinearMap.id ℝ Y := by
    intro s
    let T : Set (Y →L[ℝ] Aux n × W) :=
      {R | (augmented (D s) L).comp R = ContinuousLinearMap.id ℝ Y}
    have hT : Convex ℝ T :=
      (convex_singleton (ContinuousLinearMap.id ℝ Y)).linear_preimage
        ((ContinuousLinearMap.compL ℝ Y (Aux n × W) Y (augmented (D s) L)).toLinearMap)
    refine ρ.finsum_smul_mem_convex (g := C) (t := T) (Set.mem_univ s) (fun i hi => ?_) hT
    have hsi : s ∈ U i := hρ i (subset_tsupport _ hi)
    exact ContinuousLinearMap.ext (CanCorrect.split hsi)
  have hright : ∀ s y, augmented (D s) L (R' s y) = y := fun s y =>
    DFunLike.congr_fun (hsplit s) y
  refine ⟨fun s => R' s + (q - R' 1) - (R' s).comp ((augmented (D s) L).comp (q - R' 1)),
    ?_, ?_, ?_⟩
  · exact (hR'.add continuous_const).sub (hR'.clm_comp (hA.clm_comp continuous_const))
  · have h0 : (augmented (D 1) L).comp (q - R' 1) = 0 := by
      refine ContinuousLinearMap.ext fun y => ?_
      change augmented (D 1) L (q y - R' 1 y) = 0
      rw [map_sub, hq, hright, sub_self]
    change R' 1 + (q - R' 1) - (R' 1).comp ((augmented (D 1) L).comp (q - R' 1)) = q
    rw [h0, ContinuousLinearMap.comp_zero, sub_zero]
    abel
  · intro t y
    change augmented (D t) L
      (R' t y + (q y - R' 1 y) - R' t (augmented (D t) L (q y - R' 1 y))) = y
    rw [map_sub, map_add, hright, hright, add_sub_cancel_right]

theorem intervalAnalysis : IntervalAnalysis := by
  intro W Y _ _ _ _ _ _ D hD hf
  exact ⟨fun S hS => uniform_auxiliary D hD hf S hS,
    fun n L hs => extend_endpoint D hD hf L hs⟩

theorem correctionAnalysis : CorrectionAnalysis := by
  intro W Y _ _ _ _ _ _ U
  exact ⟨isOpen_canCorrect, continuousOn_correct, continuousOn_project,
    fun A Q h => canCorrect_of_norm_lt A Q h,
    fun D hD n L hs => exists_right_inverse D hD L hs⟩

theorem intervalAndCorrection : IntervalAnalysis ∧ CorrectionAnalysis :=
  ⟨intervalAnalysis, correctionAnalysis⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
