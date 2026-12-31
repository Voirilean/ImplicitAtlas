import ImplicitAtlas.Impl.Full.EQ.MFAugFilter.Columns
import ImplicitAtlas.Impl.Full.EQ.MFAugE1.Main

/-!
# Pardon §8.7 · Eliminating non-constant parts via column homology (`EQ_MF_AUG_FILTER`)

Proves that in the total complex of the augmented double complex (`augmentedTotalDiff h`):
1. Every total cycle `z` is homologous to a chain in the constant-generator submodule `S n`.
2. Every total boundary lying in `S n` is the total boundary of an element of `S (n + 1)`.
-/

noncomputable section
set_option maxHeartbeats 800000

open Classical

namespace ImplicitAtlas.Full.EQ.MFAugFilter

open ImplicitAtlas.Full.EQ

section Elimination

variable {I : Type} (Y : MFSet I)
variable (A X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X)

/-- Single-column reduction: if `y` lies in column `k` and its vertical boundary (when `n > 0`)
lies in `constSubK Y A X k (n - 1)`, then `y` differs from an element of `constSubK Y A X k n`
by a vertical boundary in column `k`. -/
private theorem col_reduce (hsat : Y.toFaceIndex.IsSaturated)
    (k : A →₀ ℕ) (n : ℕ) (y : augmentedChainK Y A X k n)
    (hy : match n with
      | 0 => True
      | m + 1 => augmentedDiffK Y A X k m y ∈ constSubK Y A X k m) :
    ∃ b : augmentedChainK Y A X k (n + 1),
      y - augmentedDiffK Y A X k n b ∈ constSubK Y A X k n := by
  have hE1 := MFAugE1.proved.2 Y hsat A X k
  cases n with
  | zero =>
    obtain ⟨b, hb⟩ := hE1.1 0 ⟨y, trivial⟩
    exact ⟨b, hb⟩
  | succ m =>
    obtain ⟨c, hcS, hcdiff⟩ := hE1.2 m y hy
    have hz : y - c ∈ augmentedCyclesK Y A X k (m + 1) := by
      change augmentedDiffK Y A X k m (y - c) = 0
      rw [map_sub, hcdiff, sub_self]
    obtain ⟨b, hb⟩ := hE1.1 (m + 1) ⟨y - c, hz⟩
    refine ⟨b, ?_⟩
    have heq : y - augmentedDiffK Y A X k (m + 1) b =
        (y - c - augmentedDiffK Y A X k (m + 1) b) + c := by abel
    rw [heq]
    exact (constSubK Y A X k (m + 1)).add_mem hb hcS

/-- Filtration induction on the maximal simplicial degree `p`: if `x` has no nonzero columns of
simplicial degree `> p` and its total boundary (when `n > 0`) lies in `constSub`, then `x` is
total-homologous to an element of `constSub`. -/
private theorem elim_mod_const (hsat : Y.toFaceIndex.IsSaturated) :
    ∀ (p : ℕ) (n : ℕ) (x : augmentedChain Y A X n),
      (∀ k, p < colDeg k → projK Y A X k n x = 0) →
      (match n, x with
        | 0, _ => True
        | m + 1, x => augmentedTotalDiff h m x ∈ constSub Y A X m) →
      ∃ b : augmentedChain Y A X (n + 1),
        x - augmentedTotalDiff h n b ∈ constSub Y A X n := by
  intro p
  induction p with
  | zero =>
    intro n x hxF hxD
    let K0 : Finset (A →₀ ℕ) := (suppK Y A X x).filter (fun k => colDeg k = 0)
    have hcol : ∀ k ∈ K0, ∃ b : augmentedChainK Y A X k (n + 1),
        projK Y A X k n x - augmentedDiffK Y A X k n b ∈ constSubK Y A X k n := by
      intro k hk
      have hdeg0 : colDeg k = 0 := (Finset.mem_filter.mp hk).2
      refine col_reduce Y A X hsat k n (projK Y A X k n x) ?_
      cases n with
      | zero => trivial
      | succ m =>
        have hprojD : projK Y A X k m (augmentedTotalDiff h m x) =
            augmentedDiffK Y A X k m (projK Y A X k (m + 1) x) := by
          change projK Y A X k m (augmentedDiff Y A X m x + h.d m x) = _
          rw [map_add, projK_diff,
            projK_horiz_eq_zero_of_bounded Y A X h 0 m x hxF (by omega), add_zero]
        dsimp only
        rw [← hprojD]
        exact projK_mem_constSubK Y A X k m hxD
    choose bfun hbfun using hcol
    let btop : augmentedChain Y A X (n + 1) :=
      ∑ k ∈ K0.attach, inclK Y A X k.1 (n + 1) (bfun k.1 k.2)
    let stop : augmentedChain Y A X n :=
      ∑ k ∈ K0.attach, inclK Y A X k.1 n
        (projK Y A X k.1 n x - augmentedDiffK Y A X k.1 n (bfun k.1 k.2))
    have hstop : stop ∈ constSub Y A X n :=
      Submodule.sum_mem _ fun k _ => inclK_mem_constSub Y A X k.1 n (hbfun k.1 k.2)
    have hxeq : x - augmentedTotalDiff h n btop = stop := by
      rw [← sub_eq_zero]
      refine eq_zero_of_projK_eq_zero Y A X _ fun k => ?_
      rw [map_sub, map_sub]
      have hhoriz : projK Y A X k n (h.d n btop) = 0 := by
        simp only [btop, map_sum]
        refine Finset.sum_eq_zero fun k' _ => ?_
        have hdeg' : colDeg k'.1 = 0 := (Finset.mem_filter.mp k'.2).2
        exact projK_horiz_inclK_eq_zero_of_le Y A X h n (by omega) _
      have htot : projK Y A X k n (augmentedTotalDiff h n btop) =
          projK Y A X k n (augmentedDiff Y A X n btop) := by
        change projK Y A X k n (augmentedDiff Y A X n btop + h.d n btop) = _
        rw [map_add, hhoriz, add_zero]
      rw [htot]
      by_cases hk : k ∈ K0
      · have hdiff : projK Y A X k n (augmentedDiff Y A X n btop) =
            augmentedDiffK Y A X k n (bfun k hk) := by
          simp only [btop, map_sum]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [diff_inclK, projK_inclK_self]
          · intro k' _ hne
            have hne' : k'.1 ≠ k := fun heq => hne (Subtype.ext heq)
            rw [diff_inclK, projK_inclK_ne Y A X hne']
          · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
        have hst : projK Y A X k n stop =
            projK Y A X k n x - augmentedDiffK Y A X k n (bfun k hk) := by
          simp only [stop, map_sum]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [projK_inclK_self]
          · intro k' _ hne
            have hne' : k'.1 ≠ k := fun heq => hne (Subtype.ext heq)
            rw [projK_inclK_ne Y A X hne']
          · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
        rw [hdiff, hst, sub_self]
      · have hpx : projK Y A X k n x = 0 := by
          by_cases h0 : colDeg k = 0
          · apply projK_eq_zero_of_not_mem_suppK
            intro hmem
            exact hk (Finset.mem_filter.mpr ⟨hmem, h0⟩)
          · exact hxF k (by omega)
        have hdiff : projK Y A X k n (augmentedDiff Y A X n btop) = 0 := by
          simp only [btop, map_sum]
          refine Finset.sum_eq_zero fun k' _ => ?_
          have hne' : k'.1 ≠ k := fun heq => hk (heq ▸ k'.2)
          rw [diff_inclK, projK_inclK_ne Y A X hne']
        have hst : projK Y A X k n stop = 0 := by
          simp only [stop, map_sum]
          refine Finset.sum_eq_zero fun k' _ => ?_
          have hne' : k'.1 ≠ k := fun heq => hk (heq ▸ k'.2)
          rw [projK_inclK_ne Y A X hne']
        rw [hpx, hdiff, hst, sub_zero, sub_zero]
    exact ⟨btop, hxeq ▸ hstop⟩
  | succ p ih =>
    intro n x hxF hxD
    let Kp : Finset (A →₀ ℕ) := (suppK Y A X x).filter (fun k => colDeg k = p + 1)
    have hcol : ∀ k ∈ Kp, ∃ b : augmentedChainK Y A X k (n + 1),
        projK Y A X k n x - augmentedDiffK Y A X k n b ∈ constSubK Y A X k n := by
      intro k hk
      have hdegp : colDeg k = p + 1 := (Finset.mem_filter.mp hk).2
      refine col_reduce Y A X hsat k n (projK Y A X k n x) ?_
      cases n with
      | zero => trivial
      | succ m =>
        have hprojD : projK Y A X k m (augmentedTotalDiff h m x) =
            augmentedDiffK Y A X k m (projK Y A X k (m + 1) x) := by
          change projK Y A X k m (augmentedDiff Y A X m x + h.d m x) = _
          rw [map_add, projK_diff,
            projK_horiz_eq_zero_of_bounded Y A X h (p + 1) m x hxF (by omega), add_zero]
        dsimp only
        rw [← hprojD]
        exact projK_mem_constSubK Y A X k m hxD
    choose bfun hbfun using hcol
    let btop : augmentedChain Y A X (n + 1) :=
      ∑ k ∈ Kp.attach, inclK Y A X k.1 (n + 1) (bfun k.1 k.2)
    let stop : augmentedChain Y A X n :=
      ∑ k ∈ Kp.attach, inclK Y A X k.1 n
        (projK Y A X k.1 n x - augmentedDiffK Y A X k.1 n (bfun k.1 k.2))
    have hstop : stop ∈ constSub Y A X n :=
      Submodule.sum_mem _ fun k _ => inclK_mem_constSub Y A X k.1 n (hbfun k.1 k.2)
    let x' : augmentedChain Y A X n := x - stop - augmentedTotalDiff h n btop
    have hx'F : ∀ k, p < colDeg k → projK Y A X k n x' = 0 := by
      intro k hgt
      simp only [x', map_sub]
      have hhoriz : projK Y A X k n (h.d n btop) = 0 := by
        simp only [btop, map_sum]
        refine Finset.sum_eq_zero fun k' _ => ?_
        have hdeg' : colDeg k'.1 = p + 1 := (Finset.mem_filter.mp k'.2).2
        exact projK_horiz_inclK_eq_zero_of_le Y A X h n (by omega) _
      have htot : projK Y A X k n (augmentedTotalDiff h n btop) =
          projK Y A X k n (augmentedDiff Y A X n btop) := by
        change projK Y A X k n (augmentedDiff Y A X n btop + h.d n btop) = _
        rw [map_add, hhoriz, add_zero]
      rw [htot]
      by_cases hk : k ∈ Kp
      · have hdiff : projK Y A X k n (augmentedDiff Y A X n btop) =
            augmentedDiffK Y A X k n (bfun k hk) := by
          simp only [btop, map_sum]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [diff_inclK, projK_inclK_self]
          · intro k' _ hne
            have hne' : k'.1 ≠ k := fun heq => hne (Subtype.ext heq)
            rw [diff_inclK, projK_inclK_ne Y A X hne']
          · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
        have hst : projK Y A X k n stop =
            projK Y A X k n x - augmentedDiffK Y A X k n (bfun k hk) := by
          simp only [stop, map_sum]
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [projK_inclK_self]
          · intro k' _ hne
            have hne' : k'.1 ≠ k := fun heq => hne (Subtype.ext heq)
            rw [projK_inclK_ne Y A X hne']
          · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
        rw [hdiff, hst]
        abel
      · have hpx : projK Y A X k n x = 0 := by
          by_cases heqp : colDeg k = p + 1
          · apply projK_eq_zero_of_not_mem_suppK
            intro hmem
            exact hk (Finset.mem_filter.mpr ⟨hmem, heqp⟩)
          · exact hxF k (by omega)
        have hdiff : projK Y A X k n (augmentedDiff Y A X n btop) = 0 := by
          simp only [btop, map_sum]
          refine Finset.sum_eq_zero fun k' _ => ?_
          have hne' : k'.1 ≠ k := fun heq => hk (heq ▸ k'.2)
          rw [diff_inclK, projK_inclK_ne Y A X hne']
        have hst : projK Y A X k n stop = 0 := by
          simp only [stop, map_sum]
          refine Finset.sum_eq_zero fun k' _ => ?_
          have hne' : k'.1 ≠ k := fun heq => hk (heq ▸ k'.2)
          rw [projK_inclK_ne Y A X hne']
        rw [hpx, hdiff, hst, sub_zero, sub_zero]
    have hx'D : match n, x' with
        | 0, _ => True
        | m + 1, x' => augmentedTotalDiff h m x' ∈ constSub Y A X m := by
      cases n with
      | zero => trivial
      | succ m =>
        simp only [x', map_sub]
        have hsq : augmentedTotalDiff h m (augmentedTotalDiff h (m + 1) btop) = 0 := by
          have hc := LinearMap.congr_fun (augmentedTotalDiff_comp h m) btop
          simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hc
        rw [hsq, sub_zero]
        exact (constSub Y A X m).sub_mem hxD (totalDiff_mem_constSub Y A X h m hstop)
    obtain ⟨brest, hbrest⟩ := ih n x' hx'F hx'D
    refine ⟨btop + brest, ?_⟩
    have heq : x - augmentedTotalDiff h n (btop + brest) =
        (x' - augmentedTotalDiff h n brest) + stop := by
      simp only [x', map_add]
      abel
    rw [heq]
    exact (constSub Y A X n).add_mem hbrest hstop

end Elimination

/-- Main theorem `EQ_MF_AUG_FILTER`. -/
theorem proved :
    ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (A X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X),
        let S := fun n => Submodule.span ℤ
          {x : augmentedChain Y A X n | ∃ g : AugmentedGenN Y A X n,
            (∀ (m : Y.toFaceIndex.cell g.1.i) (v w : (a : A) → mfSimplex (g.1.k a)),
              g.1.f (m, v) = g.1.f (m, w)) ∧
            x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenN Y A X n)
              (fun p => AugmentedOr Y A X p.1) g)}
        (∀ n (z : augmentedTotalCycles h n),
          ∃ b : augmentedChain Y A X (n + 1), z.val - augmentedTotalDiff h n b ∈ S n) ∧
        (∀ n (x : augmentedChain Y A X (n + 1)), augmentedTotalDiff h n x ∈ S n →
          ∃ b ∈ S (n + 1), augmentedTotalDiff h n b = augmentedTotalDiff h n x) := by
  intro I Y hsat A X _ h
  dsimp only
  constructor
  · intro n z
    refine elim_mod_const Y A X h hsat n n z.1
      (fun k hlt => projK_eq_zero_of_lt Y A X z.1 hlt) ?_
    cases n with
    | zero => trivial
    | succ m =>
      dsimp only
      have hz : augmentedTotalDiff h m z.1 = 0 := z.2
      rw [hz]
      exact (constSub Y A X m).zero_mem
  · intro n x hx
    obtain ⟨c, hc⟩ := elim_mod_const Y A X h hsat (n + 1) (n + 1) x
      (fun k hlt => projK_eq_zero_of_lt Y A X x hlt) hx
    refine ⟨x - augmentedTotalDiff h (n + 1) c, hc, ?_⟩
    rw [map_sub]
    have hsq : augmentedTotalDiff h n (augmentedTotalDiff h (n + 1) c) = 0 := by
      have hcomp := LinearMap.congr_fun (augmentedTotalDiff_comp h n) c
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hcomp
    rw [hsq, sub_zero]

end ImplicitAtlas.Full.EQ.MFAugFilter

end
