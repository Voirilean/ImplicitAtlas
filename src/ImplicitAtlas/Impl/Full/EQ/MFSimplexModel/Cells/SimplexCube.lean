import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL

/-!
# Explicit PL homeomorphism between the standard simplex and the unit cube

Constructs `stdSimplexToCubePLEquiv k : PLEquiv (stdSimplex ℝ (Fin (k + 1))) (cube k)` via
`cornerSimplex k` and `phiMap u i = ∑ m, min (u i) (u m)`, showing that `openCube k` corresponds
to the strict interior `{x | ∀ j, 0 < x j}`.
-/

open Set
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSimplex.Cells

def openCube (k : ℕ) : Set (Euc k) := {y | ∀ i, 0 < y i ∧ y i < 1}

def cornerSimplex (k : ℕ) : Set (Euc k) := {u : Euc k | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

def phiMap {k : ℕ} (u : Euc k) : Euc k := fun i => ∑ m : Fin k, min (u i) (u m)

def ordSimplex {k : ℕ} (π : Equiv.Perm (Fin k)) : Set (Euc k) :=
  {u ∈ cornerSimplex k | Monotone (u ∘ π)}

def ordCube {k : ℕ} (π : Equiv.Perm (Fin k)) : Set (Euc k) :=
  {y ∈ cube k | Monotone (y ∘ π)}

private lemma card_filter_ge {k : ℕ} (j : Fin k) :
    (Finset.univ.filter (fun r : Fin k => j ≤ r)).card = k - (j : ℕ) := by
  have hdisj : Disjoint (Finset.univ.filter (fun r : Fin k => r < j))
      (Finset.univ.filter (fun r : Fin k => j ≤ r)) := by
    rw [Finset.disjoint_filter]; intro r _ h1 h2; exact not_le.mpr h1 h2
  have hunion : (Finset.univ.filter (fun r : Fin k => r < j)) ∪
      (Finset.univ.filter (fun r : Fin k => j ≤ r)) = Finset.univ := by
    ext r; simp [lt_or_ge]
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (Finset.univ.filter (fun r : Fin k => r < j)).card = (j : ℕ) := by
    have : Finset.univ.filter (fun r : Fin k => r < j) = Finset.Iio j := by ext r; simp
    rw [this, Fin.card_Iio]
  omega

def phiLin {k : ℕ} (π : Equiv.Perm (Fin k)) : Euc k →ₗ[ℝ] Euc k where
  toFun u i := ∑ m : Fin k, if m < π.symm i then u (π m) else u i
  map_add' u v := by
    funext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> rfl
  map_smul' c u := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by split_ifs <;> rfl

lemma phiLin_apply_perm {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Euc k) (r : Fin k) :
    phiLin π u (π r) =
      (∑ m ∈ Finset.univ.filter (· < r), u (π m)) + ((k - (r : ℕ) : ℕ) : ℝ) * u (π r) := by
  simp only [phiLin, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have h1 : Finset.univ.filter (fun m : Fin k => ¬ m < r) =
      Finset.univ.filter (fun m : Fin k => r ≤ m) := by ext m; simp [not_lt]
  rw [h1, card_filter_ge]

lemma phiMap_eq_phiLin {k : ℕ} (π : Equiv.Perm (Fin k)) {u : Euc k}
    (hmono : Monotone (u ∘ π)) : phiMap u = phiLin π u := by
  funext i
  simp only [phiMap, phiLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · exact min_eq_right (by simpa [Equiv.apply_symm_apply] using hmono (le_of_lt h))
  · exact min_eq_left (by simpa [Equiv.apply_symm_apply] using hmono (not_lt.mp h))

def ordDiff {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Euc k) (j : Fin k) : ℝ :=
  if h : (j : ℕ) = 0 then y (π j) else y (π j) - y (π ⟨j.1 - 1, by omega⟩)

def psiLin {k : ℕ} (π : Equiv.Perm (Fin k)) : Euc k →ₗ[ℝ] Euc k where
  toFun y i :=
    ∑ j : Fin k, if j ≤ π.symm i then ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ) else 0
  map_add' y z := by
    funext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold ordDiff; split_ifs <;> simp [Pi.add_apply] <;> ring
    · simp
  map_smul' c y := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold ordDiff; split_ifs <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring
    · simp

lemma sum_ordDiff {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Euc k) (r : Fin k) :
    (∑ j : Fin k, if j ≤ r then ordDiff π y j else 0) = y (π r) := by
  suffices ∀ m (r : Fin k), (r : ℕ) = m →
      (∑ j : Fin k, if j ≤ r then ordDiff π y j else 0) = y (π r) from this r.1 r rfl
  intro m
  induction m with
  | zero =>
    intro r hr
    rw [Finset.sum_eq_single r]
    · simp [ordDiff, hr]
    · intro j _ hj
      split_ifs with hle
      · exfalso
        have hle' : (j : ℕ) ≤ (r : ℕ) := hle
        exact hj (Fin.ext (by omega))
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    intro r hr
    let r' : Fin k := ⟨m, by omega⟩
    have hsplit : ∀ j : Fin k,
        (if j ≤ r then ordDiff π y j else 0) =
        (if j ≤ r' then ordDiff π y j else 0) + (if j = r then ordDiff π y j else 0) := by
      intro j
      rcases eq_or_ne j r with rfl | hjr
      · have hnot : ¬ j ≤ r' := by simp [Fin.le_iff_val_le_val, r', hr]
        simp [hnot]
      · have hiff : j ≤ r ↔ j ≤ r' := by
          simp only [Fin.le_iff_val_le_val, r', hr]
          have : (j : ℕ) ≠ m + 1 := fun h => hjr (Fin.ext (by omega))
          omega
        simp [hjr, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [ih r' rfl]
    have hne : (r : ℕ) ≠ 0 := by omega
    have hsub : (⟨r.1 - 1, by omega⟩ : Fin k) = r' := Fin.ext (by simp [r', hr])
    simp only [ordDiff, dif_neg hne, hsub]
    ring

lemma psiLin_apply_perm {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Euc k) (r : Fin k) :
    psiLin π y (π r) =
      ∑ j : Fin k, if j ≤ r then ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ) else 0 := by
  simp [psiLin]

lemma phiLin_comp_psiLin {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Euc k) :
    phiLin π (psiLin π y) = y := by
  funext i
  obtain ⟨r, rfl⟩ := π.surjective i
  rw [phiLin_apply_perm]
  simp_rw [psiLin_apply_perm]
  have h1 : (∑ m ∈ Finset.univ.filter (· < r),
        ∑ j : Fin k, if j ≤ m then ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ) else 0) =
      ∑ j : Fin k,
        (Finset.univ.filter (fun m : Fin k => m < r ∧ j ≤ m)).card •
          (ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_filter]
  have h2 : ((k - (r : ℕ) : ℕ) : ℝ) *
        (∑ j : Fin k, if j ≤ r then ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ) else 0) =
      ∑ j : Fin k, if j ≤ r then
        ((k - (r : ℕ) : ℕ) : ℝ) * (ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ)) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h1, h2, ← Finset.sum_add_distrib, ← sum_ordDiff π y r]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjr : j ≤ r
  · rw [if_pos hjr, if_pos hjr]
    have hcard : (Finset.univ.filter (fun m : Fin k => m < r ∧ j ≤ m)).card = (r : ℕ) - (j : ℕ) := by
      have : Finset.univ.filter (fun m : Fin k => m < r ∧ j ≤ m) = Finset.Ico j r := by
        ext m; simp [and_comm]
      rw [this, Fin.card_Ico]
    rw [hcard, nsmul_eq_mul]
    have hpos : ((k - (j : ℕ) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - (j : ℕ) ≠ 0 by omega)
    have hadd : (((r : ℕ) - (j : ℕ) : ℕ) : ℝ) + ((k - (r : ℕ) : ℕ) : ℝ) =
        ((k - (j : ℕ) : ℕ) : ℝ) := by
      have hjr' : (j : ℕ) ≤ (r : ℕ) := hjr
      have hrk : (r : ℕ) ≤ k := le_of_lt r.2
      exact_mod_cast (show ((r : ℕ) - (j : ℕ)) + (k - (r : ℕ)) = k - (j : ℕ) by omega)
    rw [← add_mul, hadd, mul_div_cancel₀ _ hpos]
  · rw [if_neg hjr, if_neg hjr, add_zero]
    have hempty : Finset.univ.filter (fun m : Fin k => m < r ∧ j ≤ m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m _ ⟨hmr, hjm⟩; exact hjr (le_trans hjm (le_of_lt hmr))
    rw [hempty, Finset.card_empty, zero_smul]

lemma psiLin_comp_phiLin {k : ℕ} (π : Equiv.Perm (Fin k)) (u : Euc k) :
    psiLin π (phiLin π u) = u :=
  (LinearMap.injective_iff_surjective.mpr fun y => ⟨psiLin π y, phiLin_comp_psiLin π y⟩)
    (phiLin_comp_psiLin π (phiLin π u))

lemma phiMap_mem_ordCube {k : ℕ} (π : Equiv.Perm (Fin k)) {u : Euc k}
    (hu : u ∈ ordSimplex π) : phiMap u ∈ ordCube π := by
  rcases hu with ⟨⟨hnn, hsum⟩, hmono⟩
  refine ⟨⟨fun i => Finset.sum_nonneg fun m _ => le_min (hnn i) (hnn m),
      fun i => (Finset.sum_le_sum fun m _ => min_le_right (u i) (u m)).trans hsum⟩, ?_⟩
  intro r₁ r₂ hr
  change ∑ m : Fin k, min (u (π r₁)) (u m) ≤ ∑ m : Fin k, min (u (π r₂)) (u m)
  exact Finset.sum_le_sum fun m _ => min_le_min_right (u m) (hmono hr)

lemma psiLin_mem_ordSimplex {k : ℕ} (π : Equiv.Perm (Fin k)) {y : Euc k}
    (hy : y ∈ ordCube π) : psiLin π y ∈ ordSimplex π := by
  rcases hy with ⟨⟨hy0, hy1⟩, hmono⟩
  have hdiff_nn : ∀ j : Fin k, 0 ≤ ordDiff π y j := fun j => by
    unfold ordDiff; split_ifs with h0
    · exact hy0 (π j)
    · exact sub_nonneg.mpr (hmono (show (⟨j.1 - 1, by omega⟩ : Fin k) ≤ j by
        simp [Fin.le_iff_val_le_val]))
  have hterm_nn : ∀ j : Fin k, 0 ≤ ordDiff π y j / ((k - (j : ℕ) : ℕ) : ℝ) := fun j =>
    div_nonneg (hdiff_nn j) (Nat.cast_nonneg _)
  have hmono_u : Monotone (psiLin π y ∘ π) := fun r₁ r₂ hr => by
    change psiLin π y (π r₁) ≤ psiLin π y (π r₂)
    rw [psiLin_apply_perm, psiLin_apply_perm]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_trans h1 hr) h2
    · exact hterm_nn j
    · exact le_rfl
  refine ⟨⟨fun i => ?_, ?_⟩, hmono_u⟩
  · obtain ⟨r, rfl⟩ := π.surjective i
    rw [psiLin_apply_perm]
    exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [hterm_nn j, le_rfl]
  · by_cases hk : k = 0
    · subst hk; simp
    · let rmax : Fin k := ⟨k - 1, by omega⟩
      have hval := congrFun (phiLin_comp_psiLin π y) (π rmax)
      rw [phiLin_apply_perm] at hval
      have hsum_eq : ∑ i : Fin k, psiLin π y i = y (π rmax) := by
        rw [← Equiv.sum_comp π, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < rmax)]
        have hsing : Finset.univ.filter (fun m : Fin k => ¬ m < rmax) = {rmax} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            not_lt, Fin.le_iff_val_le_val, Fin.ext_iff, rmax]; omega
        rw [hsing, Finset.sum_singleton]
        have hcoeff : ((k - (rmax : ℕ) : ℕ) : ℝ) = 1 := by
          have : k - (rmax : ℕ) = 1 := by simp [rmax]; omega
          rw [this]; norm_num
        rw [hcoeff, one_mul] at hval; exact hval
      rw [hsum_eq]; exact hy1 (π rmax)

lemma phiMap_lt_iff {k : ℕ} (u : Euc k) (i j : Fin k) :
    phiMap u i < phiMap u j ↔ u i < u j := by
  constructor
  · intro h; by_contra hle
    exact not_lt.mpr (Finset.sum_le_sum fun m _ => min_le_min_right (u m) (not_lt.mp hle)) h
  · intro h
    refine Finset.sum_lt_sum (fun m _ => min_le_min_right (u m) (le_of_lt h)) ⟨j, Finset.mem_univ j, ?_⟩
    simp [min_eq_left (le_of_lt h), h]

lemma phiMap_injective {k : ℕ} : Function.Injective (phiMap (k := k)) := by
  intro u v huv
  let π := Tuple.sort u
  have hu : Monotone (u ∘ π) := Tuple.monotone_sort u
  have hv : Monotone (v ∘ π) := fun r₁ r₂ hr => by
    by_contra hlt
    have h2 : phiMap v (π r₂) < phiMap v (π r₁) := (phiMap_lt_iff v _ _).mpr (not_le.mp hlt)
    rw [← huv] at h2
    exact not_le.mpr ((phiMap_lt_iff u _ _).mp h2) (hu hr)
  have hL : phiLin π u = phiLin π v := by rw [← phiMap_eq_phiLin π hu, ← phiMap_eq_phiLin π hv, huv]
  have := congrArg (psiLin π) hL
  rwa [psiLin_comp_phiLin, psiLin_comp_phiLin] at this

lemma phiMap_surjOn_cube (k : ℕ) : ∀ y ∈ cube k, ∃ u ∈ cornerSimplex k, phiMap u = y := by
  intro y hy
  let π := Tuple.sort y
  have hu_ord := psiLin_mem_ordSimplex π ⟨hy, Tuple.monotone_sort y⟩
  exact ⟨psiLin π y, hu_ord.1, by rw [phiMap_eq_phiLin π hu_ord.2, phiLin_comp_psiLin]⟩

lemma phiMap_mem_openCube_iff {k : ℕ} {u : Euc k} (hu : u ∈ cornerSimplex k) :
    phiMap u ∈ openCube k ↔ (∀ i, 0 < u i) ∧ ∑ i, u i < 1 := by
  rcases hu with ⟨hnn, hsum⟩
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · by_contra hle
      have h0 : u i = 0 := le_antisymm (not_lt.mp hle) (hnn i)
      have hphi0 : phiMap u i = 0 := by
        simp only [phiMap, h0]; exact Finset.sum_eq_zero fun m _ => min_eq_left (hnn m)
      exact (ne_of_gt (h i).1) hphi0
    · by_cases hk : k = 0
      · subst hk; simp
      · obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ u
          ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
        have hphi_max : phiMap u imax = ∑ m : Fin k, u m :=
          Finset.sum_congr rfl fun m _ => min_eq_right (himax m (Finset.mem_univ m))
        rw [← hphi_max]; exact (h imax).2
  · rintro ⟨hpos, hlt⟩ i
    refine ⟨lt_of_lt_of_le (hpos i) ?_,
      lt_of_le_of_lt (Finset.sum_le_sum fun m _ => min_le_right (u i) (u m)) hlt⟩
    simpa using Finset.single_le_sum (f := fun m => min (u i) (u m))
      (fun m _ => le_min (hnn i) (hnn m)) (Finset.mem_univ i)

def simplexVert {k : ℕ} (π : Equiv.Perm (Fin k)) (j : Fin k) : Euc k :=
  fun i => if j ≤ π.symm i then ((k - (j : ℕ) : ℕ) : ℝ)⁻¹ else 0

def simplexVerts {k : ℕ} (π : Equiv.Perm (Fin k)) : Finset (Euc k) :=
  insert 0 (Finset.univ.image (simplexVert π))

lemma ordSimplex_eq_convexHull {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ordSimplex π = convexHull ℝ (simplexVerts π : Set (Euc k)) := by
  apply Subset.antisymm
  · intro u ⟨⟨hnn, hsum⟩, hmono⟩
    let w0 : ℝ := 1 - ∑ i : Fin k, u i
    let w : Fin k → ℝ := fun j => ((k - (j : ℕ) : ℕ) : ℝ) * ordDiff π u j
    have hw : ∀ j : Fin k, 0 ≤ w j := fun j => mul_nonneg (Nat.cast_nonneg _) (by
      unfold ordDiff; split_ifs with h0
      · exact hnn (π j)
      · exact sub_nonneg.mpr (hmono (show (⟨j.1 - 1, by omega⟩ : Fin k) ≤ j by
          simp [Fin.le_iff_val_le_val])))
    have hsum_w : ∑ j : Fin k, w j = ∑ i : Fin k, u i := by
      rw [← Equiv.sum_comp π u]
      have hrw : ∀ r : Fin k, u (π r) = ∑ j : Fin k, if j ≤ r then ordDiff π u j else 0 :=
        fun r => (sum_ordDiff π u r).symm
      simp_rw [hrw]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_filter_ge]
    have hcomb : w0 • (0 : Euc k) + ∑ j : Fin k, w j • simplexVert π j = u := by
      rw [smul_zero, zero_add]; funext i
      obtain ⟨r, rfl⟩ := π.surjective i
      rw [Finset.sum_apply, ← sum_ordDiff π u r]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, simplexVert, Equiv.symm_apply_apply, w]
      split_ifs
      · have hne : ((k - (j : ℕ) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - (j : ℕ) ≠ 0 by omega)
        rw [mul_assoc, mul_comm (ordDiff π u j), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      · ring
    let f : Option (Fin k) → Euc k := Option.elim' 0 (simplexVert π)
    let wt : Option (Fin k) → ℝ := Option.elim' w0 w
    have hmem : ∑ o : Option (Fin k), wt o • f o ∈ convexHull ℝ (simplexVerts π : Set (Euc k)) := by
      refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => ?_)
      · cases o with | none => exact sub_nonneg.mpr hsum | some j => exact hw j
      · rw [Fintype.sum_option]; change w0 + ∑ j : Fin k, w j = 1; dsimp only [w0]; rw [hsum_w]; ring
      · apply subset_convexHull
        cases o with
        | none => exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        | some j => exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [Fintype.sum_option] at hmem
    change w0 • (0 : Euc k) + ∑ j : Fin k, w j • simplexVert π j ∈ _ at hmem
    rwa [hcomb] at hmem
  · refine convexHull_min ?_ ?_
    · intro x hx
      simp only [simplexVerts, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_insert_iff, Set.mem_range] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · exact ⟨⟨fun _ => le_rfl, by simp⟩, fun _ _ _ => le_rfl⟩
      · refine ⟨⟨fun i => by unfold simplexVert; split_ifs <;> positivity, ?_⟩, fun r₁ r₂ hr => ?_⟩
        · rw [← Equiv.sum_comp π]
          simp only [simplexVert, Equiv.symm_apply_apply, Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul, card_filter_ge]
          rw [mul_inv_cancel₀ (by exact_mod_cast (show k - (j : ℕ) ≠ 0 by omega))]
        · change simplexVert π j (π r₁) ≤ simplexVert π j (π r₂)
          simp only [simplexVert, Equiv.symm_apply_apply]
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (le_trans h1 hr) h2
          · positivity
          · exact le_rfl
    · intro u hu v hv a b ha hb hab
      refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hu.1.1 i)) (mul_nonneg hb (hv.1.1 i)), ?_⟩,
        fun r₁ r₂ hr => add_le_add (mul_le_mul_of_nonneg_left (hu.2 hr) ha)
          (mul_le_mul_of_nonneg_left (hv.2 hr) hb)⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [hu.1.2, hv.1.2]

def cubeVert {k : ℕ} (π : Equiv.Perm (Fin k)) (j : Fin k) : Euc k :=
  fun i => if j ≤ π.symm i then 1 else 0

def cubeVerts {k : ℕ} (π : Equiv.Perm (Fin k)) : Finset (Euc k) :=
  insert 0 (Finset.univ.image (cubeVert π))

lemma ordCube_eq_convexHull {k : ℕ} (π : Equiv.Perm (Fin k)) :
    ordCube π = convexHull ℝ (cubeVerts π : Set (Euc k)) := by
  apply Subset.antisymm
  · intro y hy
    by_cases hk : k = 0
    · subst hk; rw [Subsingleton.elim y 0]; exact subset_convexHull ℝ _ (by simp [cubeVerts])
    · rcases hy with ⟨⟨hy0, hy1⟩, hmono⟩
      let rmax : Fin k := ⟨k - 1, by omega⟩
      let w0 : ℝ := 1 - y (π rmax)
      let w : Fin k → ℝ := ordDiff π y
      have hw : ∀ j : Fin k, 0 ≤ w j := fun j => by
        unfold w ordDiff; split_ifs with h0
        · exact hy0 (π j)
        · exact sub_nonneg.mpr (hmono (show (⟨j.1 - 1, by omega⟩ : Fin k) ≤ j by
            simp [Fin.le_iff_val_le_val]))
      have hsum_w : ∑ j : Fin k, w j = y (π rmax) := by
        rw [← sum_ordDiff π y rmax]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hle : j ≤ rmax := by simp [Fin.le_iff_val_le_val, rmax]; omega
        simp [hle, w]
      have hcomb : w0 • (0 : Euc k) + ∑ j : Fin k, w j • cubeVert π j = y := by
        rw [smul_zero, zero_add]; funext i
        obtain ⟨r, rfl⟩ := π.surjective i
        rw [Finset.sum_apply, ← sum_ordDiff π y r]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, cubeVert, Equiv.symm_apply_apply, w]
        split_ifs <;> ring
      let f : Option (Fin k) → Euc k := Option.elim' 0 (cubeVert π)
      let wt : Option (Fin k) → ℝ := Option.elim' w0 w
      have hmem : ∑ o : Option (Fin k), wt o • f o ∈ convexHull ℝ (cubeVerts π : Set (Euc k)) := by
        refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => ?_)
        · cases o with | none => exact sub_nonneg.mpr (hy1 (π rmax)) | some j => exact hw j
        · rw [Fintype.sum_option]; change w0 + ∑ j : Fin k, w j = 1; dsimp only [w0]; rw [hsum_w]; ring
        · apply subset_convexHull
          cases o with
          | none => exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
          | some j => exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      rw [Fintype.sum_option] at hmem
      change w0 • (0 : Euc k) + ∑ j : Fin k, w j • cubeVert π j ∈ _ at hmem
      rwa [hcomb] at hmem
  · refine convexHull_min ?_ ?_
    · intro x hx
      simp only [cubeVerts, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_insert_iff, Set.mem_range] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · exact ⟨⟨fun _ => le_rfl, fun _ => zero_le_one⟩, fun _ _ _ => le_rfl⟩
      · refine ⟨⟨fun i => by unfold cubeVert; split_ifs <;> norm_num,
            fun i => by unfold cubeVert; split_ifs <;> norm_num⟩, fun r₁ r₂ hr => ?_⟩
        change cubeVert π j (π r₁) ≤ cubeVert π j (π r₂)
        simp only [cubeVert, Equiv.symm_apply_apply]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (le_trans h1 hr) h2
        · exact zero_le_one
        · exact le_rfl
    · intro u hu v hv a b ha hb hab
      refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hu.1.1 i)) (mul_nonneg hb (hv.1.1 i)),
          fun i => ?_⟩, fun r₁ r₂ hr => add_le_add (mul_le_mul_of_nonneg_left (hu.2 hr) ha)
            (mul_le_mul_of_nonneg_left (hv.2 hr) hb)⟩
      have h1 : u i ≤ 1 := hu.1.2 i
      have h2 : v i ≤ 1 := hv.1.2 i
      change a * u i + b * v i ≤ 1; nlinarith

def cornerToCubeEquiv (k : ℕ) : cornerSimplex k ≃ cube k :=
  Equiv.ofBijective (fun u : cornerSimplex k =>
    ⟨phiMap u.1, (phiMap_mem_ordCube (Tuple.sort u.1) ⟨u.2, Tuple.monotone_sort u.1⟩).1⟩)
    ⟨fun u v h => Subtype.ext (phiMap_injective (congrArg Subtype.val h)),
     fun y => by obtain ⟨u, hu, hphi⟩ := phiMap_surjOn_cube k y.1 y.2; exact ⟨⟨u, hu⟩, Subtype.ext hphi⟩⟩

def cornerToCubePLEquiv (k : ℕ) :
    PLEquiv (Subtype.val : cornerSimplex k → Euc k) (Subtype.val : cube k → Euc k) where
  toEquiv := cornerToCubeEquiv k
  pl := by
    refine ⟨Finset.univ.image (simplexVerts (k := k)), ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨simplexVerts (Tuple.sort u.1), ⟨Tuple.sort u.1, rfl⟩,
        by rw [← ordSimplex_eq_convexHull]; exact ⟨u.2, Tuple.monotone_sort u.1⟩⟩
    · intro σ hσ
      obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hσ
      refine ⟨(phiLin π).toAffineMap, fun u hu => ?_⟩
      rw [← ordSimplex_eq_convexHull] at hu
      exact phiMap_eq_phiLin π hu.2
  pl_symm := by
    refine ⟨Finset.univ.image (cubeVerts (k := k)), ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨cubeVerts (Tuple.sort y.1), ⟨Tuple.sort y.1, rfl⟩,
        by rw [← ordCube_eq_convexHull]; exact ⟨y.2, Tuple.monotone_sort y.1⟩⟩
    · intro σ hσ
      obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hσ
      refine ⟨(psiLin π).toAffineMap, fun y hy => ?_⟩
      rw [← ordCube_eq_convexHull] at hy
      have hu_ord : psiLin π y.1 ∈ ordSimplex π := psiLin_mem_ordSimplex π hy
      apply phiMap_injective
      change phiMap ((cornerToCubeEquiv k).symm y).1 = phiMap (psiLin π y.1)
      have heq : phiMap ((cornerToCubeEquiv k).symm y).1 = y.1 :=
        congrArg Subtype.val ((cornerToCubeEquiv k).apply_symm_apply y)
      rw [heq, phiMap_eq_phiLin π hu_ord.2, phiLin_comp_psiLin]

lemma isCompactPolyhedron_stdSimplex (k : ℕ) :
    IsCompactPolyhedron (stdSimplex ℝ (Fin (k + 1))) := by
  let V : Finset (Euc (k + 1)) := Finset.univ.image (fun i : Fin (k + 1) => Pi.single i (1 : ℝ))
  refine ⟨{V}, ?_⟩
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
  apply Subset.antisymm
  · intro x hx
    have hcomb : ∑ i : Fin (k + 1), x i • (Pi.single i (1 : ℝ) : Euc (k + 1)) = x := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [← hcomb]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1 i) hx.2 (fun i _ => ?_)
    exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · refine convexHull_min ?_ (convex_stdSimplex ℝ (Fin (k + 1)))
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ⟨fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num, by
      simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]⟩

def stdToCornerPLEquiv (k : ℕ) :
    PLEquiv (Subtype.val : stdSimplex ℝ (Fin (k + 1)) → Euc (k + 1))
      (Subtype.val : cornerSimplex k → Euc k) where
  toEquiv :=
    { toFun := fun x => ⟨fun i => x.1 i.succ, ⟨fun i => x.2.1 i.succ, by
        have hsum := x.2.2; rw [Fin.sum_univ_succ] at hsum; linarith [x.2.1 0]⟩⟩
      invFun := fun u => ⟨Fin.cons (1 - ∑ i, u.1 i) u.1,
        ⟨Fin.cases (sub_nonneg.mpr u.2.2) (fun i => u.2.1 i), by rw [Fin.sum_univ_succ]; simp⟩⟩
      left_inv := fun x => by
        apply Subtype.ext; funext j; refine Fin.cases ?_ (fun i => rfl) j
        have hsum := x.2.2; rw [Fin.sum_univ_succ] at hsum; simp; linarith
      right_inv := fun u => by apply Subtype.ext; funext i; simp }
  pl := by
    obtain ⟨T, hT⟩ := isCompactPolyhedron_stdSimplex k
    refine ⟨T, fun _ ⟨x, hx⟩ => hx ▸ hT ▸ x.2,
      fun _ _ => ⟨(LinearMap.funLeft ℝ ℝ Fin.succ).toAffineMap, fun _ _ => rfl⟩⟩
  pl_symm := by
    let L : Euc k →ᵃ[ℝ] Euc (k + 1) :=
      { toFun := fun u => Fin.cons (1 - ∑ i, u i) u
        linear :=
          { toFun := fun u => Fin.cons (- ∑ i, u i) u
            map_add' := fun u v => by
              funext j; refine Fin.cases ?_ (fun i => rfl) j; simp [Finset.sum_add_distrib]; ring
            map_smul' := fun c u => by
              funext j; refine Fin.cases ?_ (fun i => rfl) j; simp [Finset.mul_sum] }
        map_vadd' := fun p v => by
          funext j; refine Fin.cases ?_ (fun i => by simp [vadd_eq_add, add_comm]) j
          simp [vadd_eq_add, Finset.sum_add_distrib]; ring }
    refine ⟨Finset.univ.image (simplexVerts (k := k)), ?_, fun _ _ => ⟨L, fun _ _ => rfl⟩⟩
    rintro _ ⟨u, rfl⟩
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨simplexVerts (Tuple.sort u.1), ⟨Tuple.sort u.1, rfl⟩,
      by rw [← ordSimplex_eq_convexHull]; exact ⟨u.2, Tuple.monotone_sort u.1⟩⟩

def stdSimplexToCubePLEquiv (k : ℕ) :
    PLEquiv (Subtype.val : stdSimplex ℝ (Fin (k + 1)) → Euc (k + 1))
      (Subtype.val : cube k → Euc k) :=
  plTrans (stdToCornerPLEquiv k) (cornerToCubePLEquiv k)

theorem isPLBall_stdSimplex (k : ℕ) : IsPLBall k (stdSimplex ℝ (Fin (k + 1))) :=
  ⟨isCompactPolyhedron_stdSimplex k, ⟨stdSimplexToCubePLEquiv k⟩⟩

theorem stdSimplexToCube_mem_openCube_iff (k : ℕ) (x : stdSimplex ℝ (Fin (k + 1))) :
    ((stdSimplexToCubePLEquiv k).toEquiv x).1 ∈ openCube k ↔ ∀ j : Fin (k + 1), 0 < x.1 j := by
  change phiMap ((stdToCornerPLEquiv k).toEquiv x).1 ∈ openCube k ↔ _
  rw [phiMap_mem_openCube_iff ((stdToCornerPLEquiv k).toEquiv x).2]
  have hsum := x.2.2; rw [Fin.sum_univ_succ] at hsum
  change ((∀ i : Fin k, 0 < x.1 i.succ) ∧ ∑ i : Fin k, x.1 i.succ < 1) ↔ _
  constructor
  · rintro ⟨hpos, hlt⟩ j
    refine Fin.cases ?_ (fun i => hpos i) j; linarith
  · intro hpos; exact ⟨fun i => hpos i.succ, by linarith [hpos 0]⟩

end ImplicitAtlas.Full.EQ.MFSimplex.Cells
