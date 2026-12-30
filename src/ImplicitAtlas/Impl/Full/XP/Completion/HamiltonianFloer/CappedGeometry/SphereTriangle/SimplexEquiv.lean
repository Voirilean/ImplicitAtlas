import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract

/-!
# Simplicial homeomorphisms `stdSimplex ℝ (Fin (n+1)) ≃ₜ AN.FloerSimplex n` (`n = 2, 3`)
and chain equivalence with `AN.FloerCap.boundaries`

Constructs explicit order-preserving homeomorphisms between standard simplices and Pardon's
ordered `FloerSimplex` in dimensions `2` and `3`, proves exact compatibility with face maps
`SingHom.faceMap 2 i` and `AN.FloerSimplex.faceInclusion (Fin.succAboveOrderEmb i)`, and deduces
the injective chain homomorphism `chainToFloer : Chain 2 X →+ AN.FloerCap.Chains X` identifying
`relBoundaries ∅ 2` with `AN.FloerCap.boundaries X`.
-/

noncomputable section

open scoped Classical Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract

/-- Standard `2`-simplex to `FloerSimplex 2`: `(w₀, w₁, w₂) ↦ (w₂, w₁ + w₂)`. -/
def stdToFloer2 : stdSimplex ℝ (Fin 3) ≃ₜ AN.FloerSimplex 2 where
  toFun w := ⟨![w.1 2, w.1 1 + w.1 2], by
    have h0 : 0 ≤ w.1 0 := w.2.1 0
    have h1 : 0 ≤ w.1 1 := w.2.1 1
    have h2 : 0 ≤ w.1 2 := w.2.1 2
    have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
      have := w.2.2
      rw [Fin.sum_univ_three] at this
      exact this
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith only [h1]
    · intro i
      fin_cases i <;> simp <;> constructor <;> linarith only [h0, h1, h2, hsum]⟩
  invFun x := ⟨![1 - x.1 1, x.1 1 - x.1 0, x.1 0], by
    have h0 := x.2.2 0
    have h1 := x.2.2 1
    have hle : x.1 0 ≤ x.1 1 := x.2.1 (by decide : (0 : Fin 2) ≤ 1)
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [h0.1, h1.2, hle]
    · rw [Fin.sum_univ_three]
      simp⟩
  left_inv w := by
    refine Subtype.ext (funext fun i => ?_)
    have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
      have := w.2.2
      rw [Fin.sum_univ_three] at this
      exact this
    fin_cases i <;> simp <;> linarith only [hsum]
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous (fun w : stdSimplex ℝ (Fin 3) => w.1 2)
      exact (continuous_apply 2).comp continuous_subtype_val
    · change Continuous (fun w : stdSimplex ℝ (Fin 3) => w.1 1 + w.1 2)
      exact ((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous (fun x : AN.FloerSimplex 2 => 1 - x.1 1)
      exact continuous_const.sub ((continuous_apply 1).comp continuous_subtype_val)
    · change Continuous (fun x : AN.FloerSimplex 2 => x.1 1 - x.1 0)
      exact ((continuous_apply 1).comp continuous_subtype_val).sub
        ((continuous_apply 0).comp continuous_subtype_val)
    · change Continuous (fun x : AN.FloerSimplex 2 => x.1 0)
      exact (continuous_apply 0).comp continuous_subtype_val

/-- Standard `3`-simplex to `FloerSimplex 3`: `(w₀, w₁, w₂, w₃) ↦ (w₃, w₂ + w₃, w₁ + w₂ + w₃)`. -/
def stdToFloer3 : stdSimplex ℝ (Fin 4) ≃ₜ AN.FloerSimplex 3 where
  toFun w := ⟨![w.1 3, w.1 2 + w.1 3, w.1 1 + w.1 2 + w.1 3], by
    have h0 : 0 ≤ w.1 0 := w.2.1 0
    have h1 : 0 ≤ w.1 1 := w.2.1 1
    have h2 : 0 ≤ w.1 2 := w.2.1 2
    have h3 : 0 ≤ w.1 3 := w.2.1 3
    have hsum : w.1 0 + w.1 1 + w.1 2 + w.1 3 = 1 := by
      have := w.2.2
      rw [Fin.sum_univ_four] at this
      exact this
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith only [h1, h2]
    · intro i
      fin_cases i <;> simp <;> constructor <;> linarith only [h0, h1, h2, h3, hsum]⟩
  invFun x := ⟨![1 - x.1 2, x.1 2 - x.1 1, x.1 1 - x.1 0, x.1 0], by
    have h0 := x.2.2 0
    have h2 := x.2.2 2
    have h01 : x.1 0 ≤ x.1 1 := x.2.1 (by decide : (0 : Fin 3) ≤ 1)
    have h12 : x.1 1 ≤ x.1 2 := x.2.1 (by decide : (1 : Fin 3) ≤ 2)
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [h0.1, h2.2, h01, h12]
    · rw [Fin.sum_univ_four]
      simp⟩
  left_inv w := by
    refine Subtype.ext (funext fun i => ?_)
    have hsum : w.1 0 + w.1 1 + w.1 2 + w.1 3 = 1 := by
      have := w.2.2
      rw [Fin.sum_univ_four] at this
      exact this
    fin_cases i <;> simp <;> linarith only [hsum]
  right_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous (fun w : stdSimplex ℝ (Fin 4) => w.1 3)
      exact (continuous_apply 3).comp continuous_subtype_val
    · change Continuous (fun w : stdSimplex ℝ (Fin 4) => w.1 2 + w.1 3)
      exact ((continuous_apply 2).comp continuous_subtype_val).add
        ((continuous_apply 3).comp continuous_subtype_val)
    · change Continuous (fun w : stdSimplex ℝ (Fin 4) => w.1 1 + w.1 2 + w.1 3)
      exact (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)).add
        ((continuous_apply 3).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous (fun x : AN.FloerSimplex 3 => 1 - x.1 2)
      exact continuous_const.sub ((continuous_apply 2).comp continuous_subtype_val)
    · change Continuous (fun x : AN.FloerSimplex 3 => x.1 2 - x.1 1)
      exact ((continuous_apply 2).comp continuous_subtype_val).sub
        ((continuous_apply 1).comp continuous_subtype_val)
    · change Continuous (fun x : AN.FloerSimplex 3 => x.1 1 - x.1 0)
      exact ((continuous_apply 1).comp continuous_subtype_val).sub
        ((continuous_apply 0).comp continuous_subtype_val)
    · change Continuous (fun x : AN.FloerSimplex 3 => x.1 0)
      exact (continuous_apply 0).comp continuous_subtype_val

private theorem sup'_fin3 (f : Fin 3 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ => ?_
    fin_cases r
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0))
      (max_le (Finset.le_sup' f (Finset.mem_univ 1))
        (Finset.le_sup' f (Finset.mem_univ 2)))

/-- Compatibility of `stdToFloer2` and `stdToFloer3` with the `4` face inclusions. -/
theorem stdToFloer3_faceMap (i : Fin 4) (w : stdSimplex ℝ (Fin 3)) :
    stdToFloer3 (faceMap 2 i w) =
      AN.FloerSimplex.faceInclusion (m := 2) (n := 3) (Fin.succAboveOrderEmb i) (stdToFloer2 w) := by
  have h0 : 0 ≤ w.1 0 := w.2.1 0
  have h1 : 0 ≤ w.1 1 := w.2.1 1
  have h2 : 0 ≤ w.1 2 := w.2.1 2
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
    have := w.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  refine Subtype.ext (funext fun j => ?_)
  have htail0 : AN.FloerSimplex.tail (stdToFloer2 w) 0 = 1 := rfl
  have htail1 : AN.FloerSimplex.tail (stdToFloer2 w) 1 = w.1 1 + w.1 2 := rfl
  have htail2 : AN.FloerSimplex.tail (stdToFloer2 w) 2 = w.1 2 := rfl
  have hins0 : ∀ k : Fin 4, (faceMap 2 0 w).1 k = (![0, w.1 0, w.1 1, w.1 2] : Fin 4 → ℝ) k := by
    intro k; fin_cases k <;> rfl
  have hins1 : ∀ k : Fin 4, (faceMap 2 1 w).1 k = (![w.1 0, 0, w.1 1, w.1 2] : Fin 4 → ℝ) k := by
    intro k; fin_cases k <;> rfl
  have hins2 : ∀ k : Fin 4, (faceMap 2 2 w).1 k = (![w.1 0, w.1 1, 0, w.1 2] : Fin 4 → ℝ) k := by
    intro k; fin_cases k <;> rfl
  have hins3 : ∀ k : Fin 4, (faceMap 2 3 w).1 k = (![w.1 0, w.1 1, w.1 2, 0] : Fin 4 → ℝ) k := by
    intro k; fin_cases k <;> rfl
  have hsucc : ∀ (k : Fin 4) (r : Fin 3),
      (Fin.succAboveOrderEmb k r).val = if r.val < k.val then r.val else r.val + 1 := fun k r => by
    change (k.succAbove r).val = _
    unfold Fin.succAbove
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  have hstep : ∀ (i : Fin 4) (j : Fin 3),
      (AN.FloerSimplex.faceInclusion (m := 2) (n := 3) (Fin.succAboveOrderEmb i) (stdToFloer2 w)).1 j =
        max (if 3 ≤ j.val + (Fin.succAboveOrderEmb i 0).val then (1 : ℝ) else 0)
          (max (if 3 ≤ j.val + (Fin.succAboveOrderEmb i 1).val then w.1 1 + w.1 2 else 0)
            (if 3 ≤ j.val + (Fin.succAboveOrderEmb i 2).val then w.1 2 else 0)) := fun i j => by
    change Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 3 =>
      if 3 ≤ j.val + (Fin.succAboveOrderEmb i r).val then
        AN.FloerSimplex.tail (stdToFloer2 w) r else 0) = _
    rw [sup'_fin3, htail0, htail1, htail2]
  rw [hstep]
  fin_cases i <;> fin_cases j
  · change (faceMap 2 0 w).1 3 = _
    simp only [hins0, hsucc]; norm_num; exact h2
  · change (faceMap 2 0 w).1 2 + (faceMap 2 0 w).1 3 = _
    simp only [hins0, hsucc]; norm_num
    rw [max_eq_left (by linarith only [h1] : w.1 2 ≤ w.1 1 + w.1 2),
      max_eq_right (by linarith only [h1, h2] : (0 : ℝ) ≤ w.1 1 + w.1 2)]
  · change (faceMap 2 0 w).1 1 + (faceMap 2 0 w).1 2 + (faceMap 2 0 w).1 3 = _
    simp only [hins0, hsucc]; norm_num
    rw [max_eq_left (by linarith only [h1] : w.1 2 ≤ w.1 1 + w.1 2),
      max_eq_left (by linarith only [h0, hsum] : w.1 1 + w.1 2 ≤ 1)]
    exact hsum
  · change (faceMap 2 1 w).1 3 = _
    simp only [hins1, hsucc]; norm_num; exact h2
  · change (faceMap 2 1 w).1 2 + (faceMap 2 1 w).1 3 = _
    simp only [hins1, hsucc]; norm_num
    rw [max_eq_left (by linarith only [h1] : w.1 2 ≤ w.1 1 + w.1 2),
      max_eq_right (by linarith only [h1, h2] : (0 : ℝ) ≤ w.1 1 + w.1 2)]
  · change (faceMap 2 1 w).1 1 + (faceMap 2 1 w).1 2 + (faceMap 2 1 w).1 3 = _
    simp only [hins1, hsucc]; norm_num
    rw [max_eq_left (by linarith only [h1] : w.1 2 ≤ w.1 1 + w.1 2),
      max_eq_right (by linarith only [h1, h2] : (0 : ℝ) ≤ w.1 1 + w.1 2)]
  · change (faceMap 2 2 w).1 3 = _
    simp only [hins2, hsucc]; norm_num; exact h2
  · change (faceMap 2 2 w).1 2 + (faceMap 2 2 w).1 3 = _
    simp only [hins2, hsucc]; norm_num; exact h2
  · change (faceMap 2 2 w).1 1 + (faceMap 2 2 w).1 2 + (faceMap 2 2 w).1 3 = _
    simp only [hins2, hsucc]; norm_num
    rw [max_eq_left (by linarith only [h1] : w.1 2 ≤ w.1 1 + w.1 2),
      max_eq_right (by linarith only [h1, h2] : (0 : ℝ) ≤ w.1 1 + w.1 2)]
  · change (faceMap 2 3 w).1 3 = _
    simp only [hins3, hsucc]; norm_num
  · change (faceMap 2 3 w).1 2 + (faceMap 2 3 w).1 3 = _
    simp only [hins3, hsucc]; norm_num; exact h2
  · change (faceMap 2 3 w).1 1 + (faceMap 2 3 w).1 2 + (faceMap 2 3 w).1 3 = _
    simp only [hins3, hsucc]; norm_num
    rw [max_eq_left (by linarith only [h1] : w.1 2 ≤ w.1 1 + w.1 2),
      max_eq_right (by linarith only [h1, h2] : (0 : ℝ) ≤ w.1 1 + w.1 2)]

theorem floerToStd3_faceInclusion (i : Fin 4) (q : AN.FloerSimplex 2) :
    stdToFloer3.symm (AN.FloerSimplex.faceInclusion (m := 2) (n := 3) (Fin.succAboveOrderEmb i) q) =
      faceMap 2 i (stdToFloer2.symm q) := by
  have h := stdToFloer3_faceMap i (stdToFloer2.symm q)
  rw [Homeomorph.apply_symm_apply] at h
  exact (stdToFloer3.symm_apply_eq.2 h.symm)

/-! ### Chain homomorphism `SingHom.Chain 2 X →+ AN.FloerCap.Chains X` -/

variable {X : Type} [TopologicalSpace X]

/-- Map a continuous `2`-simplex `stdSimplex ℝ (Fin 3) → X` to a function `FloerSimplex 2 → X`. -/
def simplexToFloerFun (σ : Simplex 2 X) : AN.FloerSimplex 2 → X :=
  fun q => σ (stdToFloer2.symm q)

theorem simplexToFloerFun_injective : Function.Injective (simplexToFloerFun (X := X)) := by
  intro σ₁ σ₂ h
  refine ContinuousMap.ext fun w => ?_
  have hq := congrFun h (stdToFloer2 w)
  simpa only [simplexToFloerFun, Homeomorph.symm_apply_apply] using hq

/-- Injective group homomorphism `SingHom.Chain 2 X →+ AN.FloerCap.Chains X`. -/
def chainToFloer : Chain 2 X →+ AN.FloerCap.Chains X :=
  (FreeAbelianGroup.equivFinsupp (AN.FloerSimplex 2 → X)).symm.toAddMonoidHom.comp
    (Finsupp.mapDomain.addMonoidHom (simplexToFloerFun (X := X)))

theorem chainToFloer_injective : Function.Injective (chainToFloer (X := X)) := by
  refine (FreeAbelianGroup.equivFinsupp _).symm.injective.comp ?_
  exact Finsupp.mapDomain_injective simplexToFloerFun_injective

theorem chainToFloer_single (σ : Simplex 2 X) (m : ℤ) :
    chainToFloer (Finsupp.single σ m) = m • FreeAbelianGroup.of (simplexToFloerFun σ) := by
  change (FreeAbelianGroup.equivFinsupp _).symm
      (Finsupp.mapDomain simplexToFloerFun (Finsupp.single σ m)) = _
  rw [Finsupp.mapDomain_single]
  have h1 : Finsupp.single (simplexToFloerFun σ) m =
      m • Finsupp.single (simplexToFloerFun σ) (1 : ℤ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_zsmul]
  congr 1
  exact (FreeAbelianGroup.equivFinsupp _).symm_apply_eq.2 (by
    symm
    change FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of (simplexToFloerFun σ)) = _
    exact FreeAbelianGroup.toFinsupp_of _)

theorem chainToFloer_single_one (σ : Simplex 2 X) :
    chainToFloer (Finsupp.single σ 1) = FreeAbelianGroup.of (simplexToFloerFun σ) := by
  rw [chainToFloer_single, one_zsmul]

theorem chainToFloer_boundaryPos_single (τ : Simplex 3 X) :
    chainToFloer (boundaryPos 2 (Finsupp.single τ 1)) =
      AN.FloerCap.tetraBoundary (τ.comp ⟨stdToFloer3.symm, stdToFloer3.symm.continuous⟩) := by
  rw [boundaryPos_single, map_sum, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    pow_zero, pow_one, one_mul, neg_mul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num,
    show ((-1 : ℤ) ^ 3) = -1 from by norm_num, chainToFloer_single, one_zsmul, neg_smul]
  have hface : ∀ i : Fin 4,
      simplexToFloerFun (τ.comp (faceMap 2 i)) =
        fun q : AN.FloerSimplex 2 =>
          (τ.comp ⟨stdToFloer3.symm, stdToFloer3.symm.continuous⟩)
            (AN.FloerSimplex.faceInclusion (m := 2) (n := 3) (Fin.succAboveOrderEmb i) q) := by
    intro i
    funext q
    change τ (faceMap 2 i (stdToFloer2.symm q)) =
      τ (stdToFloer3.symm (AN.FloerSimplex.faceInclusion (m := 2) (n := 3)
        (Fin.succAboveOrderEmb i) q))
    rw [floerToStd3_faceInclusion]
  rw [hface 0, hface 1, hface 2, hface 3]
  unfold AN.FloerCap.tetraBoundary
  abel

/-- `c ∈ relBoundaries ∅ 2` iff `chainToFloer c ∈ AN.FloerCap.boundaries X`. -/
theorem mem_relBoundaries_iff_mem_floerBoundaries (c : Chain 2 X) :
    c ∈ relBoundaries (∅ : Set X) 2 ↔ chainToFloer c ∈ AN.FloerCap.boundaries X := by
  rw [mem_relBoundaries_empty_iff]
  constructor
  · rintro ⟨b, rfl⟩
    induction b using Finsupp.induction_linear with
    | h0 =>
      rw [map_zero, map_zero]
      exact AddSubgroup.zero_mem _
    | hadd x y hx hy =>
      rw [map_add, map_add]
      exact AddSubgroup.add_mem _ hx hy
    | hsingle τ m =>
      have hm : Finsupp.single τ m = m • Finsupp.single τ 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hm, map_zsmul, map_zsmul, chainToFloer_boundaryPos_single]
      have hmem : AN.FloerCap.tetraBoundary (τ.comp ⟨stdToFloer3.symm, stdToFloer3.symm.continuous⟩) ∈
          AN.FloerCap.boundaries X :=
        AddSubgroup.subset_closure ⟨τ.comp ⟨stdToFloer3.symm, stdToFloer3.symm.continuous⟩, rfl⟩
      exact AddSubgroup.zsmul_mem (AN.FloerCap.boundaries X) hmem m
  · intro hc
    have hsub : AN.FloerCap.boundaries X ≤
        (LinearMap.range (boundaryPos (Y := X) 2)).toAddSubgroup.map chainToFloer := by
      unfold AN.FloerCap.boundaries
      rw [AddSubgroup.closure_le]
      rintro _ ⟨u, rfl⟩
      let τ : Simplex 3 X := u.comp ⟨stdToFloer3, stdToFloer3.continuous⟩
      refine ⟨boundaryPos 2 (Finsupp.single τ 1), ⟨Finsupp.single τ 1, rfl⟩, ?_⟩
      rw [chainToFloer_boundaryPos_single]
      congr 1
      refine ContinuousMap.ext fun x => ?_
      change u (stdToFloer3 (stdToFloer3.symm x)) = u x
      rw [Homeomorph.apply_symm_apply]
    obtain ⟨c', hc', hEq⟩ := hsub hc
    have hcc' : c' = c := chainToFloer_injective hEq
    subst hcc'
    exact hc'

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv

end
