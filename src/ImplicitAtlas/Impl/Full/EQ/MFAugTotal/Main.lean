import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Impl.Full.EQ.MFAugFilter.Main
import ImplicitAtlas.Impl.Full.EQ.MFAugConstant.Main

/-!
# Pardon §8.7 · Total homology identified with MF homology via the zero column (`EQ_MF_AUG_TOTAL`)

Combines `MFAugFilter.proved` (eliminating non-constant parts via column homology) and
`MFAugConstant.proved` (contracting the constant subcomplex onto the zero column) to show
that `augZero` induces a `ℤ`-linear isomorphism
`mfHomology Y.toFaceIndex X n ≃ₗ[ℤ] augmentedTotalHomology h n`.
-/

noncomputable section
set_option maxHeartbeats 800000

open Classical

namespace ImplicitAtlas.Full.EQ.MFAugTotal

open ImplicitAtlas.Full.EQ

section AugZeroMap

variable {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X]

@[simp] theorem augZero_lof (n : ℕ) (p : MFGen Y.toFaceIndex X n)
    (ω : MFOr Y.toFaceIndex p.1.1) :
    augZero Y A X n
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun r => MFOr Y.toFaceIndex r.1.1) p ω) =
    DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun q => AugmentedOr Y A X q.1)
      ⟨⟨p.1.1, 0, fun z => p.1.2 z.1, p.1.2.continuous.comp continuous_fst⟩, by
        simp [AugmentedGen.degree, augmentedDegree, p.2]⟩ ω := by
  unfold augZero
  rw [DirectSum.toModule_lof]

theorem horiz_augZero (h : AugmentedHorizontal Y A X) (n : ℕ)
    (x : mfChain Y.toFaceIndex X (n + 1)) :
    h.d n (augZero Y A X (n + 1) x) = 0 := by
  refine DirectSum.induction_on x (by simp) (fun p ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv, add_zero])
  change h.d n (augZero Y A X (n + 1)
    (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n + 1))
      (fun r => MFOr Y.toFaceIndex r.1.1) p ω)) = 0
  rw [augZero_lof, h.d_eq n]
  letI := h.indexOrder
  unfold augmentedHorizDiff
  rw [DirectSum.toModule_lof]
  unfold augmentedHorizGen
  simp

theorem diff_augZero (n : ℕ) (x : mfChain Y.toFaceIndex X (n + 1)) :
    augmentedDiff Y A X n (augZero Y A X (n + 1) x) =
      augZero Y A X n (mfDiff Y.toFaceIndex X n x) := by
  refine DirectSum.induction_on x (by simp) (fun p ω => ?_)
    (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, hu, hv])
  rcases p with ⟨⟨i, f⟩, hi⟩
  letI : Fintype (Y.toFaceIndex.face i) := @Fintype.ofFinite _ (Y.valid.1 i).2.1
  change augmentedDiff Y A X n (augZero Y A X (n + 1)
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n + 1))
        (fun r => MFOr Y.toFaceIndex r.1.1) ⟨⟨i, f⟩, hi⟩ ω)) =
    augZero Y A X n (mfDiff Y.toFaceIndex X n
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n + 1))
        (fun r => MFOr Y.toFaceIndex r.1.1) ⟨⟨i, f⟩, hi⟩ ω))
  rw [augZero_lof]
  unfold augmentedDiff mfDiff
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  unfold augmentedDiffGen mfDiffGen
  dsimp only
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.coeFn_sum, LinearMap.coeFn_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcont_iff :
      Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child i s) ×
        ((a : A) → mfSimplex ((0 : A →₀ ℕ) a)) => f (Y.toFaceIndex.incl i s z.1)) ↔
      Continuous (restrictCell Y.toFaceIndex i s ⇑f) := by
    constructor
    · intro hc
      have h0 : (a : A) → mfSimplex ((0 : A →₀ ℕ) a) := fun _ =>
        ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
      have hcomp := hc.comp (continuous_id.prod_mk (continuous_const (y := h0)))
      exact hcomp
    · intro hc
      exact hc.comp continuous_fst
  by_cases hcond : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim ∧
      Continuous (restrictCell Y.toFaceIndex i s ⇑f)
  · have hcond' : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
        (Y.toFaceIndex.obj i).topDim ∧
        Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child i s) ×
          ((a : A) → mfSimplex ((0 : A →₀ ℕ) a)) => f (Y.toFaceIndex.incl i s z.1)) :=
      ⟨hcond.1, hcont_iff.mpr hcond.2⟩
    rw [dif_pos hcond', dif_pos hcond, LinearMap.comp_apply, LinearMap.comp_apply, augZero_lof]
    rfl
  · have hcond' : ¬ ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
        (Y.toFaceIndex.obj i).topDim ∧
        Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child i s) ×
          ((a : A) → mfSimplex ((0 : A →₀ ℕ) a)) => f (Y.toFaceIndex.incl i s z.1))) :=
      fun h => hcond ⟨h.1, hcont_iff.mp h.2⟩
    rw [dif_neg hcond', dif_neg hcond, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem totalDiff_augZero (h : AugmentedHorizontal Y A X) (n : ℕ)
    (x : mfChain Y.toFaceIndex X (n + 1)) :
    augmentedTotalDiff h n (augZero Y A X (n + 1) x) =
      augZero Y A X n (mfDiff Y.toFaceIndex X n x) := by
  change augmentedDiff Y A X n (augZero Y A X (n + 1) x) + h.d n (augZero Y A X (n + 1) x) = _
  rw [diff_augZero, horiz_augZero, add_zero]

theorem augZero_mem_cycles (h : AugmentedHorizontal Y A X) (n : ℕ)
    {z : mfChain Y.toFaceIndex X n} (hz : z ∈ mfCycles Y.toFaceIndex X n) :
    augZero Y A X n z ∈ augmentedTotalCycles h n := by
  cases n with
  | zero => trivial
  | succ m =>
    change augmentedTotalDiff h m (augZero Y A X (m + 1) z) = 0
    rw [totalDiff_augZero, show mfDiff Y.toFaceIndex X m z = 0 from hz, map_zero]

theorem augZero_mem_constSub (n : ℕ) (x : mfChain Y.toFaceIndex X n) :
    augZero Y A X n x ∈ MFAugFilter.constSub Y A X n := by
  refine DirectSum.induction_on x ?_ (fun p ω => ?_) ?_
  · rw [map_zero]; exact (MFAugFilter.constSub Y A X n).zero_mem
  · change augZero Y A X n
      (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun r => MFOr Y.toFaceIndex r.1.1) p ω) ∈ _
    rw [augZero_lof]
    refine Submodule.subset_span ⟨_, ?_, LinearMap.mem_range_self _ _⟩
    intro m v w
    rfl
  · intro u v hu hv
    rw [map_add]
    exact (MFAugFilter.constSub Y A X n).add_mem hu hv

/-- Induced map on homology `mfHomology Y X n →ₗ[ℤ] augmentedTotalHomology h n`. -/
noncomputable def augZeroH (h : AugmentedHorizontal Y A X) (n : ℕ) :
    mfHomology Y.toFaceIndex X n →ₗ[ℤ] augmentedTotalHomology h n :=
  Submodule.mapQ _ _
    { toFun := fun z => ⟨augZero Y A X n z.1, augZero_mem_cycles Y A X h n z.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by
      rintro z ⟨b, hb⟩
      change augZero Y A X n z.1 ∈ augmentedTotalBoundaries h n
      refine ⟨augZero Y A X (n + 1) b, ?_⟩
      rw [totalDiff_augZero, hb]
      rfl)

end AugZeroMap

/-- Main theorem `EQ_MF_AUG_TOTAL`. -/
theorem proved :
    ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (A X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X) (n : ℕ),
        ∃ e : mfHomology Y.toFaceIndex X n ≃ₗ[ℤ] augmentedTotalHomology h n,
          ∀ z : mfCycles Y.toFaceIndex X n, ∃ w : augmentedTotalCycles h n,
            w.val = augZero Y A X n z.val ∧ e (Submodule.mkQ _ z) = Submodule.mkQ _ w := by
  intro I Y hsat A X _ h n
  have hFilt := MFAugFilter.proved Y hsat A X h
  have hConst := MFAugConstant.proved Y A X h
  have hinj : Function.Injective (augZeroH Y A X h n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hbd : augZero Y A X n z.1 ∈ augmentedTotalBoundaries h n := by
      have h0 : Submodule.Quotient.mk
          (⟨augZero Y A X n z.1, augZero_mem_cycles Y A X h n z.2⟩ :
            augmentedTotalCycles h n) = 0 := hq
      rwa [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨x, hx⟩ := hbd
    have hxS : augmentedTotalDiff h n x ∈ MFAugFilter.constSub Y A X n := by
      rw [hx]
      exact augZero_mem_constSub Y A X n z.1
    obtain ⟨b, hbS, hbd'⟩ := hFilt.2 n x hxS
    have hw : z.1 ∈ mfBoundaries Y.toFaceIndex X n :=
      hConst.2 n z b hbS (hbd'.trans hx)
    exact (Submodule.Quotient.mk_eq_zero _).mpr hw
  have hsurj : Function.Surjective (augZeroH Y A X h n) := by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨b, hb⟩ := hFilt.1 n z
    have hz' : z.1 - augmentedTotalDiff h n b ∈ augmentedTotalCycles h n := by
      cases n with
      | zero => trivial
      | succ m =>
        change augmentedTotalDiff h m (z.1 - augmentedTotalDiff h (m + 1) b) = 0
        rw [map_sub]
        have hdz : augmentedTotalDiff h m z.1 = 0 := z.2
        have hsq : augmentedTotalDiff h m (augmentedTotalDiff h (m + 1) b) = 0 := by
          have hc := LinearMap.congr_fun (augmentedTotalDiff_comp h m) b
          simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hc
        rw [hdz, hsq, sub_self]
    let z' : augmentedTotalCycles h n := ⟨z.1 - augmentedTotalDiff h n b, hz'⟩
    obtain ⟨w, hw⟩ := hConst.1 n z' hb
    obtain ⟨c, hc⟩ := hw
    refine ⟨Submodule.Quotient.mk w, ?_⟩
    change Submodule.Quotient.mk
        (⟨augZero Y A X n w.1, augZero_mem_cycles Y A X h n w.2⟩ : augmentedTotalCycles h n) =
      Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    change augZero Y A X n w.1 - z.1 ∈ augmentedTotalBoundaries h n
    refine ⟨-(b + c), ?_⟩
    rw [map_neg, map_add, hc]
    change -(augmentedTotalDiff h n b + (z.1 - augmentedTotalDiff h n b - augZero Y A X n w.1)) =
      augZero Y A X n w.1 - z.1
    abel
  refine ⟨LinearEquiv.ofBijective (augZeroH Y A X h n) ⟨hinj, hsurj⟩, fun z => ?_⟩
  exact ⟨⟨augZero Y A X n z.1, augZero_mem_cycles Y A X h n z.2⟩, rfl, rfl⟩

end ImplicitAtlas.Full.EQ.MFAugTotal

end
