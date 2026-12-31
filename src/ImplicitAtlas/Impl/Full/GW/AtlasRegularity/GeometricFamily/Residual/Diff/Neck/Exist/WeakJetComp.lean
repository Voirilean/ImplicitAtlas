import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeakProdComp

/-!
# Weak Jets for `C^∞ ∘ W^{m+1,2}` Compositions and `C^{k-1} · C^{k-2}` Products

Provides:
1. `hasCovJet_of_contDiffOn_nat` and `partialWord_ae_eq_of_hasCovJet`.
2. `compJet` and `hasCovJet_comp_top`: if `F : (κ → ℝ) → ℝ` is `C^∞` on open `Ω` and
   `z : PlaneCoord → κ → ℝ` is `C^m` (`1 ≤ m`) on open `U` with `z(U) ⊆ Ω` and
   `HasCovJet U 0 (m + 1) z Jz`, then `F ∘ z` has `HasCovJet U 0 (m + 1)` with explicit jet
   `compJet F z Jz m`.
3. `mulJet` and `hasCovJet_mul_c1`: if `3 ≤ k`, `A` is `C^{k-1}` with `HasCovJet U 0 k A JA`,
   and `g` is `C^{k-2}` with `HasCovJet U 0 k g Jg`, then `A * g` has `HasCovJet U 0 k`
   with explicit Leibniz jet `mulJet JA Jg`.
4. `hasCovJet_finset_sum` for finite sums of scalar-valued jets.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-! ### 1. Finite-order `ContDiffOn` to `HasCovJet` and coordinate `partialWord` -/

lemma hasCovJet_of_contDiffOn_nat {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U) :
    HasCovJet U 0 m f (fun w y i => partialWord w (fun z => f z i) y) := by
  intro w
  induction w with
  | nil =>
    intro _
    exact EventuallyEq.rfl
  | cons d w ih =>
    intro hlen
    have hlen' : w.length ≤ m := Nat.le_of_succ_le hlen
    refine ⟨fun y i => partialWord w (fun z => f z i) y, ih hlen', ?_⟩
    refine ⟨fun y i => partialWord (d :: w) (fun z => f z i) y, fun i => ?_,
      Eventually.of_forall fun _ => by simp⟩
    have hcd : ContDiffOn ℝ 1 (partialWord w (fun z => f z i)) U := by
      refine (partialWord_contDiffOn_nat hU (hf i) w hlen').of_le ?_
      have h1 : 1 ≤ m - w.length := by simp only [List.length_cons] at hlen; omega
      exact_mod_cast h1
    exact chartWeakDeriv_of_contDiffOn hU hcd d

lemma partialWord_ae_eq_of_hasCovJet {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {m k : ℕ} (hmk : m ≤ k) {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : ∀ i, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => f y i) U) (hJ : HasCovJet U 0 k f J)
    {w : List (Fin 2)} (hw : w.length ≤ m) :
    (fun y i => partialWord w (fun z => f z i) y) =ᵐ[volume.restrict U] J w :=
  chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl
    (hasCovJet_of_contDiffOn_nat hU hf w hw) (hJ w (hw.trans hmk))

lemma hasCovJet_step_weakDeriv {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) {d : Fin 2} {w : List (Fin 2)} (hlen : (d :: w).length ≤ k)
    (i : ι) :
    chartWeakDeriv U (planeDir d) (fun y => J w y i) (fun y => J (d :: w) y i) := by
  obtain ⟨hprev, hcov_prev, hd_vec, hwd_vec, hgd_eq⟩ := hJ (d :: w) hlen
  have hprev_eq : hprev =ᵐ[volume.restrict U] J w :=
    chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl hcov_prev
      (hJ w (Nat.le_of_succ_le hlen))
  exact chartWeakDeriv_congr_right (hgd_eq.symm.mono fun x hx => by simpa using congrFun hx i)
    (chartWeakDeriv_congr_left (hprev_eq.mono fun x hx => congrFun hx i) (hwd_vec i))

lemma partialWord_pi_apply {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U) :
    ∀ (w : List (Fin 2)), w.length ≤ m → ∀ y ∈ U, ∀ a : κ,
      partialWord w z y a = partialWord w (fun y' => z y' a) y
  | [], _, _, _, _ => rfl
  | d :: w, hlen, y, hy, a => by
    have hlen' : w.length ≤ m := Nat.le_of_succ_le hlen
    have ih := partialWord_pi_apply hU hz w hlen'
    have hcd : ContDiffOn ℝ ((m - w.length : ℕ) : WithTop ℕ∞) (partialWord w z) U :=
      partialWord_contDiffOn_nat hU hz w hlen'
    have hdiff : DifferentiableAt ℝ (partialWord w z) y := by
      have h1 : 1 ≤ m - w.length := by simp only [List.length_cons] at hlen; omega
      exact (hcd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by exact_mod_cast h1)
    have hproj : HasFDerivAt (fun y' => partialWord w z y' a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).comp
          (fderiv ℝ (partialWord w z) y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).hasFDerivAt.comp y
        hdiff.hasFDerivAt
    have hev : (fun y' => partialWord w z y' a) =ᶠ[𝓝 y] partialWord w (fun y' => z y' a) := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      exact ih y' hy' a
    change fderiv ℝ (partialWord w z) y (planeDir d) a =
      fderiv ℝ (partialWord w (fun y' => z y' a)) y (planeDir d)
    rw [← hev.fderiv_eq, hproj.fderiv]; rfl

/-! ### 2. Composition jet `compJet` and `hasCovJet_comp_top` -/

/-- Explicit jet for `F ∘ z` up to order `m + 1` where `z` is `C^m` (`1 ≤ m`) and `W^{m+1,2}`. -/
def compJet {κ : Type} [Fintype κ] (F : (κ → ℝ) → ℝ) (z : PlaneCoord → κ → ℝ)
    (Jz : List (Fin 2) → PlaneCoord → κ → ℝ) (m : ℕ) :
    List (Fin 2) → PlaneCoord → Fin 1 → ℝ
  | w, y, _ =>
    if w.length ≤ m then
      partialWord w (F ∘ z) y
    else match w with
      | [] => F (z y)
      | d :: w' =>
        (∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
            partialWord w' (fun y' => z y' a) y) +
        (∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) +
        fderiv ℝ (remComp F z w') y (planeDir d)

lemma clm_map_sum {ι E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (L : E →L[ℝ] F) (s : Finset ι) (g : ι → E) :
    L (∑ a ∈ s, g a) = ∑ a ∈ s, L (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma hasCovJet_comp_top {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {m : ℕ} (hm1 : 1 ≤ m)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U)
    (hzΩ : ∀ y ∈ U, z y ∈ Ω)
    (hJz : HasCovJet U 0 (m + 1) z Jz) :
    HasCovJet U 0 (m + 1) (fun y _ => F (z y)) (compJet F z Jz m) := by
  have hFz_cd : ContDiffOn ℝ (m : WithTop ℕ∞) (F ∘ z) U :=
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hz hzΩ
  have hlow : HasCovJet U 0 m (fun y _ => F (z y))
      (fun w y _ => partialWord w (F ∘ z) y) :=
    hasCovJet_of_contDiffOn_nat (ι := Fin 1) hU (fun _ => hFz_cd)
  have hlow_eq : ∀ w : List (Fin 2), w.length ≤ m →
      compJet F z Jz m w = fun y _ => partialWord w (F ∘ z) y := by
    intro w hw; funext y i; simp [compJet, hw]
  intro w hlen
  by_cases hwm : w.length ≤ m
  · rw [hlow_eq w hwm]
    exact hlow w hwm
  · cases w with
    | nil => exact absurd (Nat.zero_le m) hwm
    | cons d w' =>
      have hw'_len : w'.length = m := by simp only [List.length_cons] at hlen hwm; omega
      have hcov_w' : chartWeakCovWord U 0 w' (fun y _ => F (z y)) (compJet F z Jz m w') := by
        rw [hlow_eq w' (le_of_eq hw'_len)]
        exact hlow w' (le_of_eq hw'_len)
      refine ⟨compJet F z Jz m w', hcov_w', compJet F z Jz m (d :: w'), fun i => ?_,
        Eventually.of_forall fun _ => by simp⟩
      have hnotle : ¬ (d :: w').length ≤ m := hwm
      have hcw' : (fun y => compJet F z Jz m w' y i) = partialWord w' (F ∘ z) := by
        funext y; simp [compJet, hw'_len]
      have hcdw' : (fun y => compJet F z Jz m (d :: w') y i) =
          fun y =>
            (∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
                partialWord w' (fun y' => z y' a) y) +
            (∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) +
            fderiv ℝ (remComp F z w') y (planeDir d) := by
        funext y; simp only [compJet, hnotle, ↓reduceIte]
      rw [hcw', hcdw']
      obtain ⟨hdecomp, hrem_cd⟩ := partialWord_comp_decomp_and_rem hU hΩ hF hz hzΩ w'
        (by omega) (le_of_eq hw'_len)
      have hDF_cd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F x) Ω :=
        hF.fderiv_of_isOpen hΩ (by simp)
      have ha_cd : ∀ a : κ, ContDiffOn ℝ 1 (fun y => fderiv ℝ F (z y) (Pi.single a 1)) U := by
        intro a
        have hcomp : ContDiffOn ℝ 1 (fun y => fderiv ℝ F (z y)) U :=
          (hDF_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp (hz.of_le (by exact_mod_cast hm1)) hzΩ
        exact hcomp.clm_apply contDiffOn_const
      have hz_coord_cd : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => z y a) U := fun a =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
      have hzw'_ae : ∀ a : κ,
          partialWord w' (fun y' => z y' a) =ᵐ[volume.restrict U] (fun y => Jz w' y a) := by
        intro a
        have h := partialWord_ae_eq_of_hasCovJet hU (Nat.le_succ m) hz_coord_cd hJz (le_of_eq hw'_len)
        filter_upwards [h] with y hy using congrFun hy a
      have hterm_wd : ∀ a : κ,
          chartWeakDeriv U (planeDir d)
            (fun y => fderiv ℝ F (z y) (Pi.single a 1) * partialWord w' (fun y' => z y' a) y)
            (fun y =>
              fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
                partialWord w' (fun y' => z y' a) y +
              fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) := by
        intro a
        have hwd_a := hasCovJet_step_weakDeriv hU hJz hlen a
        have hmul := chartWeakDeriv_mul_c1 hU (planeDir d) (ha_cd a) hwd_a
        refine chartWeakDeriv_congr_left ?_ (chartWeakDeriv_congr_right ?_ hmul)
        · filter_upwards [hzw'_ae a] with y hy; rw [hy]
        · filter_upwards [hzw'_ae a] with y hy; rw [hy]
      have hsum_wd := chartWeakDeriv_finset_sum hU (planeDir d) Finset.univ _ _
        (fun a _ => hterm_wd a)
      have hrem_c1 : ContDiffOn ℝ 1 (remComp F z w') U := by
        have h1 : (1 : WithTop ℕ∞) ≤ ((m - w'.length + 1 : ℕ) : WithTop ℕ∞) := by
          exact_mod_cast (show 1 ≤ m - w'.length + 1 by omega)
        exact hrem_cd.of_le h1
      have hrem_wd := chartWeakDeriv_of_contDiffOn hU hrem_c1 d
      have htot := chartWeakDeriv_add hU (planeDir d) hsum_wd hrem_wd
      have hleft_ae :
          (fun y => (∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) *
              partialWord w' (fun y' => z y' a) y) + remComp F z w' y) =ᵐ[volume.restrict U]
          partialWord w' (F ∘ z) := by
        refine (ae_restrict_iff' hU.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
        dsimp only
        rw [hdecomp y hy]
        congr 1
        have hpi : partialWord w' z y =
            ∑ a : κ, partialWord w' (fun y' => z y' a) y • (Pi.single a (1 : ℝ) : κ → ℝ) := by
          ext b
          rw [partialWord_pi_apply hU hz w' (le_of_eq hw'_len) y hy b]
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hpi, clm_map_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [_root_.map_smul, smul_eq_mul, mul_comm]
      have hright_eq :
          (fun y => (∑ a : κ,
              (fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
                partialWord w' (fun y' => z y' a) y +
              fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a)) +
            fderiv ℝ (remComp F z w') y (planeDir d)) =
          (fun y =>
            (∑ a : κ, fderiv ℝ (fun y' => fderiv ℝ F (z y') (Pi.single a 1)) y (planeDir d) *
                partialWord w' (fun y' => z y' a) y) +
            (∑ a : κ, fderiv ℝ F (z y) (Pi.single a 1) * Jz (d :: w') y a) +
            fderiv ℝ (remComp F z w') y (planeDir d)) := by
        funext y; rw [Finset.sum_add_distrib]
      rw [hright_eq] at htot
      exact chartWeakDeriv_congr_left hleft_ae htot

/-! ### 3. Scalar product jet `mulJet` and `hasCovJet_mul_c1` -/

/-- Leibniz jet for the product of two scalar (`Fin 1 → ℝ`) jets. -/
def mulJet (JA Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ) :
    List (Fin 2) → PlaneCoord → Fin 1 → ℝ
  | w, y, _ => ((leibnizTerms w).map fun p => JA p.1 y 0 * Jg p.2 y 0).sum

lemma hasCovJet_mul_c1 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 3 ≤ k)
    {A g : PlaneCoord → Fin 1 → ℝ} {JA Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    (hA_cd : ContDiffOn ℝ ((k - 1 : ℕ) : WithTop ℕ∞) (fun y => A y 0) U)
    (hg_cd : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun y => g y 0) U)
    (hJA : HasCovJet U 0 k A JA) (hJg : HasCovJet U 0 k g Jg) :
    HasCovJet U 0 k (fun y _ => A y 0 * g y 0) (mulJet JA Jg) := by
  have hA_ae : ∀ u : List (Fin 2), u.length ≤ k - 1 →
      (fun y => partialWord u (fun y' => A y' 0) y) =ᵐ[volume.restrict U] (fun y => JA u y 0) := by
    intro u hu
    have h := partialWord_ae_eq_of_hasCovJet hU (Nat.sub_le k 1)
      (fun i => by fin_cases i; exact hA_cd) hJA hu
    filter_upwards [h] with y hy using congrFun hy 0
  have hg_ae : ∀ v : List (Fin 2), v.length ≤ k - 2 →
      (fun y => partialWord v (fun y' => g y' 0) y) =ᵐ[volume.restrict U] (fun y => Jg v y 0) := by
    intro v hv
    have h := partialWord_ae_eq_of_hasCovJet hU (Nat.sub_le k 2)
      (fun i => by fin_cases i; exact hg_cd) hJg hv
    filter_upwards [h] with y hy using congrFun hy 0
  intro w
  induction w with
  | nil =>
    intro _
    filter_upwards [hJA [] (Nat.zero_le k), hJg [] (Nat.zero_le k)] with y h1 h2
    funext i; fin_cases i
    simp [mulJet, leibnizTerms, congrFun h1 0, congrFun h2 0]
  | cons d w ih =>
    intro hlen
    refine ⟨mulJet JA Jg w, ih (Nat.le_of_succ_le hlen), mulJet JA Jg (d :: w), fun i => ?_,
      Eventually.of_forall fun _ => by simp⟩
    have hterm : ∀ p ∈ leibnizTerms w,
        chartWeakDeriv U (planeDir d)
          (fun y => JA p.1 y 0 * Jg p.2 y 0)
          (fun y => JA (d :: p.1) y 0 * Jg p.2 y 0 + JA p.1 y 0 * Jg (d :: p.2) y 0) := by
      intro p hp
      have hpl := leibnizTerms_lengths w p hp
      have hdu : (d :: p.1).length ≤ k := by simp only [List.length_cons] at hlen ⊢; omega
      have hdv : (d :: p.2).length ≤ k := by simp only [List.length_cons] at hlen ⊢; omega
      by_cases hu : p.1.length ≤ k - 2
      · have hcd : ContDiffOn ℝ 1 (partialWord p.1 (fun y' => A y' 0)) U := by
          refine (partialWord_contDiffOn_nat hU hA_cd p.1 (by omega)).of_le ?_
          exact_mod_cast (show 1 ≤ (k - 1) - p.1.length by omega)
        have hmul := chartWeakDeriv_mul_c1 hU (planeDir d) hcd
          (hasCovJet_step_weakDeriv hU hJg hdv 0)
        have h1 : (fun y => partialWord p.1 (fun y' => A y' 0) y * Jg p.2 y 0) =ᵐ[volume.restrict U]
            (fun y => JA p.1 y 0 * Jg p.2 y 0) := by
          filter_upwards [hA_ae p.1 (by omega)] with y hy; rw [hy]
        have h2 : (fun y => fderiv ℝ (partialWord p.1 (fun y' => A y' 0)) y (planeDir d) * Jg p.2 y 0 +
              partialWord p.1 (fun y' => A y' 0) y * Jg (d :: p.2) y 0) =ᵐ[volume.restrict U]
            (fun y => JA (d :: p.1) y 0 * Jg p.2 y 0 + JA p.1 y 0 * Jg (d :: p.2) y 0) := by
          filter_upwards [hA_ae p.1 (by omega), hA_ae (d :: p.1) (by simp only [List.length_cons]; omega)]
            with y hy1 hy2
          change partialWord (d :: p.1) (fun y' => A y' 0) y * Jg p.2 y 0 + _ = _
          rw [hy1, hy2]
        exact chartWeakDeriv_congr_right h2 (chartWeakDeriv_congr_left h1 hmul)
      · have hv0 : p.2.length = 0 := by simp only [List.length_cons] at hlen; omega
        have hcd : ContDiffOn ℝ 1 (partialWord p.2 (fun y' => g y' 0)) U := by
          refine (partialWord_contDiffOn_nat hU hg_cd p.2 (by omega)).of_le ?_
          exact_mod_cast (show 1 ≤ (k - 2) - p.2.length by omega)
        have hmul := chartWeakDeriv_mul_c1 hU (planeDir d) hcd
          (hasCovJet_step_weakDeriv hU hJA hdu 0)
        have h1 : (fun y => partialWord p.2 (fun y' => g y' 0) y * JA p.1 y 0) =ᵐ[volume.restrict U]
            (fun y => JA p.1 y 0 * Jg p.2 y 0) := by
          filter_upwards [hg_ae p.2 (by omega)] with y hy; rw [hy, mul_comm]
        have h2 : (fun y => fderiv ℝ (partialWord p.2 (fun y' => g y' 0)) y (planeDir d) * JA p.1 y 0 +
              partialWord p.2 (fun y' => g y' 0) y * JA (d :: p.1) y 0) =ᵐ[volume.restrict U]
            (fun y => JA (d :: p.1) y 0 * Jg p.2 y 0 + JA p.1 y 0 * Jg (d :: p.2) y 0) := by
          filter_upwards [hg_ae p.2 (by omega), hg_ae (d :: p.2) (by simp only [List.length_cons]; omega)]
            with y hy1 hy2
          change partialWord (d :: p.2) (fun y' => g y' 0) y * JA p.1 y 0 + _ = _
          rw [hy1, hy2]; ring
        exact chartWeakDeriv_congr_right h2 (chartWeakDeriv_congr_left h1 hmul)
    have hLsum := chartWeakDeriv_list_sum hU (planeDir d)
      ((leibnizTerms w).map fun p =>
        (fun y => JA p.1 y 0 * Jg p.2 y 0,
         fun y => JA (d :: p.1) y 0 * Jg p.2 y 0 + JA p.1 y 0 * Jg (d :: p.2) y 0))
      (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hterm p hp)
    have hL1 : (fun y => (((leibnizTerms w).map fun p =>
        (fun y => JA p.1 y 0 * Jg p.2 y 0,
         fun y => JA (d :: p.1) y 0 * Jg p.2 y 0 + JA p.1 y 0 * Jg (d :: p.2) y 0)).map
        fun q => q.1 y).sum) = fun y => mulJet JA Jg w y i := by
      funext y; simp only [mulJet, List.map_map]; rfl
    have hL2 : (fun y => (((leibnizTerms w).map fun p =>
        (fun y => JA p.1 y 0 * Jg p.2 y 0,
         fun y => JA (d :: p.1) y 0 * Jg p.2 y 0 + JA p.1 y 0 * Jg (d :: p.2) y 0)).map
        fun q => q.2 y).sum) = fun y => mulJet JA Jg (d :: w) y i := by
      funext y
      simp only [mulJet, leibnizTerms, List.map_append, List.sum_append, List.map_map]
      clear hLsum hterm ih hlen
      induction leibnizTerms w with
      | nil => simp
      | cons p ps ihp => simp [Function.comp]; linarith
    rw [hL1, hL2] at hLsum
    exact hLsum

lemma hasCovJet_finset_sum {ι : Type} [Fintype ι] {α : Type*} {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} (s : Finset α) (f : α → PlaneCoord → ι → ℝ) (J : α → List (Fin 2) → PlaneCoord → ι → ℝ)
    (h : ∀ a ∈ s, HasCovJet U 0 k (f a) (J a)) :
    HasCovJet U 0 k (fun y i => ∑ a ∈ s, f a y i) (fun w y i => ∑ a ∈ s, J a w y i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro w
    induction w with
    | nil => intro _; exact EventuallyEq.rfl
    | cons d w ih =>
      intro hlen
      refine ⟨fun _ _ => 0, by simpa using ih (Nat.le_of_succ_le hlen), fun _ _ => 0,
        fun _ => chartWeakDeriv_zero (planeDir d), Eventually.of_forall fun _ => by simp⟩
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha, Pi.add_apply] using hasCovJet_add hU h1 h2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
