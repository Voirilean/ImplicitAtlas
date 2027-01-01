import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeakJetComp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.CompDerivBound

/-!
# Generic Faà di Bruno Weak Jets (`WeakFdb`)

For `6 ≤ k`, an open set `U ⊆ PlaneCoord`, an open set `Ω ⊆ (κ → ℝ)`, a smooth function
`F : (κ → ℝ) → ℝ` on `Ω`, and a map `z : PlaneCoord → κ → ℝ` that is `ContDiffOn ℝ (k - 3) z U`
with `HasCovJet U 0 (k - 1) z Jz`:
1. `fdbJet F z Jz` is the explicit Faà di Bruno weak jet of `F ∘ z` up to order `k - 1`.
2. `hasCovJet_comp_fdb`: `HasCovJet U 0 (k - 1) (fun y _ => F (z y)) (fdbJet F z Jz)`.
3. `hasCovJet_mul_k6`: `HasCovJet U 0 (k - 1) (fun y i => A y i * B y i) (mulJet JA JB)`
   whenever both `A, B : PlaneCoord → Fin 1 → ℝ` are `ContDiffOn ℝ (k - 3)` with
   `HasCovJet U 0 (k - 1)`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-! ### 1. Combinatorial Faà di Bruno word lists -/

/-- One differentiation step on a list of non-empty derivative words. -/
def fdbStep (d : Fin 2) (ws : List (List (Fin 2))) : List (List (List (Fin 2))) :=
  ([d] :: ws) :: (List.finRange ws.length).map (fun r => ws.set r.val (d :: ws.get r))

/-- All Faà di Bruno derivative-word lists for differentiating along `w`. -/
def fdbTerms : List (Fin 2) → List (List (List (Fin 2)))
  | [] => [[]]
  | d :: w => (fdbTerms w).flatMap (fdbStep d)

lemma fdbStep_nonempty {d : Fin 2} {ws : List (List (Fin 2))}
    (hws : ∀ u ∈ ws, u ≠ []) :
    ∀ ws' ∈ fdbStep d ws, ∀ u ∈ ws', u ≠ [] := by
  intro ws' hws' u hu
  simp only [fdbStep, List.mem_cons, List.mem_map] at hws'
  rcases hws' with rfl | ⟨r, _, rfl⟩
  · rcases List.mem_cons.mp hu with rfl | hu
    · simp
    · exact hws u hu
  · rcases List.mem_iff_get.mp hu with ⟨i, rfl⟩
    by_cases h : i.val = r.val
    · have : (ws.set r.val (d :: ws.get r)).get i = d :: ws.get r := by
        simp [List.get_eq_getElem, h]
      rw [this]; simp
    · have hi : i.val < ws.length := by simpa using i.isLt
      have : (ws.set r.val (d :: ws.get r)).get i = ws.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_set_ne (Ne.symm h)]
      rw [this]; exact hws _ (List.get_mem ws ⟨i.val, hi⟩)

lemma fdbTerms_nonempty :
    ∀ (w : List (Fin 2)) (ws : List (List (Fin 2))), ws ∈ fdbTerms w → ∀ u ∈ ws, u ≠ []
  | [], ws, hws => by
    simp only [fdbTerms, List.mem_singleton] at hws; subst hws; intro u hu; simp at hu
  | d :: w, ws', hws' => by
    simp only [fdbTerms, List.mem_flatMap] at hws'
    obtain ⟨ws, hws, hstep⟩ := hws'
    exact fdbStep_nonempty (fdbTerms_nonempty w ws hws) ws' hstep

private lemma sum_map_length_set (ws : List (List (Fin 2))) (r : Fin ws.length) (d : Fin 2) :
    ((ws.set r.val (d :: ws.get r)).map List.length).sum = (ws.map List.length).sum + 1 := by
  induction ws with
  | nil => exact Fin.elim0 r
  | cons a t ih =>
    cases r using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.set_cons_zero, List.get_eq_getElem, List.getElem_cons_zero,
        List.map_cons, List.length_cons, List.sum_cons]
      omega
    | succ r =>
      simp only [Fin.val_succ, List.set_cons_succ, List.get_eq_getElem, List.getElem_cons_succ,
        List.map_cons, List.sum_cons]
      have := ih r
      simp only [List.get_eq_getElem] at this
      omega

lemma fdbTerms_sum_length :
    ∀ (w : List (Fin 2)) (ws : List (List (Fin 2))), ws ∈ fdbTerms w →
      (ws.map List.length).sum = w.length
  | [], ws, hws => by
    simp only [fdbTerms, List.mem_singleton] at hws; subst hws; rfl
  | d :: w, ws', hws' => by
    simp only [fdbTerms, List.mem_flatMap] at hws'
    obtain ⟨ws, hws, hstep⟩ := hws'
    have ih := fdbTerms_sum_length w ws hws
    simp only [fdbStep, List.mem_cons, List.mem_map] at hstep
    rcases hstep with rfl | ⟨r, _, rfl⟩
    · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, ih]; omega
    · rw [sum_map_length_set, ih]; simp

lemma fdbTerms_length_le {w : List (Fin 2)} {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w) :
    ws.length ≤ w.length := by
  rw [← fdbTerms_sum_length w ws hws]
  have hpos : ∀ u ∈ ws, 1 ≤ u.length := fun u hu =>
    List.length_pos.mpr (fdbTerms_nonempty w ws hws u hu)
  clear hws w
  induction ws with
  | nil => simp
  | cons u us ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 := hpos u (List.mem_cons_self u us)
    have h2 := ih fun v hv => hpos v (List.mem_cons_of_mem u hv)
    omega

lemma fdbTerms_ne_nil_of_ne_nil {w : List (Fin 2)} (hw : w ≠ [])
    {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w) : ws ≠ [] := by
  intro hnil
  have hsum := fdbTerms_sum_length w ws hws
  rw [hnil] at hsum
  simp at hsum
  exact hw (List.eq_nil_of_length_eq_zero hsum.symm)

lemma fdbTerms_mem_length_le {w : List (Fin 2)} {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w)
    {u : List (Fin 2)} (hu : u ∈ ws) : u.length ≤ w.length := by
  rw [← fdbTerms_sum_length w ws hws]
  exact List.le_sum_of_mem (List.mem_map_of_mem List.length hu)

private lemma two_get_lengths_le_sum (ws : List (List (Fin 2))) {r₁ r₂ : Fin ws.length}
    (hne : r₁ ≠ r₂) :
    (ws.get r₁).length + (ws.get r₂).length ≤ (ws.map List.length).sum := by
  have hsum_eq : (ws.map List.length).sum = ∑ r : Fin ws.length, (ws.get r).length := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_get (by simp) (fun i h1 h2 => by simp)
  rw [hsum_eq]
  have hpair : ({r₁, r₂} : Finset (Fin ws.length)) ⊆ Finset.univ := Finset.subset_univ _
  calc (ws.get r₁).length + (ws.get r₂).length
      = ∑ r ∈ ({r₁, r₂} : Finset (Fin ws.length)), (ws.get r).length := by
        rw [Finset.sum_pair hne]
    _ ≤ ∑ r : Fin ws.length, (ws.get r).length :=
        Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ => Nat.zero_le _)

lemma fdbTerms_unique_ge {k : ℕ} (hk : 6 ≤ k) {w : List (Fin 2)} (hw : w.length ≤ k - 1)
    {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w) {r₁ r₂ : Fin ws.length}
    (h1 : k - 2 ≤ (ws.get r₁).length) (h2 : k - 2 ≤ (ws.get r₂).length) : r₁ = r₂ := by
  by_contra hne
  have hle := two_get_lengths_le_sum ws hne
  rw [fdbTerms_sum_length w ws hws] at hle
  omega

lemma fdbTerms_unique_nonC1 {k : ℕ} (hk : 6 ≤ k) {w : List (Fin 2)} (hw : w.length ≤ k - 2)
    {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w) {r₁ r₂ : Fin ws.length}
    (h1 : k - 3 ≤ (ws.get r₁).length) (h2 : k - 3 ≤ (ws.get r₂).length) : r₁ = r₂ := by
  by_contra hne
  have hle := two_get_lengths_le_sum ws hne
  rw [fdbTerms_sum_length w ws hws] at hle
  omega

/-! ### 2. `fdbEval`, `fdbJet`, and multilinear calculus helpers -/

/-- Single Faà di Bruno term evaluated on a weak jet `Jz`. -/
def fdbEval {κ : Type} [Fintype κ] (F : (κ → ℝ) → ℝ) (z : PlaneCoord → κ → ℝ)
    (Jz : List (Fin 2) → PlaneCoord → κ → ℝ) (ws : List (List (Fin 2))) (y : PlaneCoord) : ℝ :=
  iteratedFDeriv ℝ ws.length F (z y) (fun r : Fin ws.length => Jz (ws.get r) y)

/-- Explicit Faà di Bruno jet of `F ∘ z`. -/
def fdbJet {κ : Type} [Fintype κ] (F : (κ → ℝ) → ℝ) (z : PlaneCoord → κ → ℝ)
    (Jz : List (Fin 2) → PlaneCoord → κ → ℝ) :
    List (Fin 2) → PlaneCoord → Fin 1 → ℝ
  | w, y, _ => ((fdbTerms w).map (fun ws => fdbEval F z Jz ws y)).sum

private lemma list_sum_flatMap_real {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map (fun a => (f a).sum)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_sum_finRange_real {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ r : Fin n, f r := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_get (by simp) (fun i h1 h2 => by simp)

private lemma cmm_map_update_sum_r {ι κ : Type*} [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ) (v : ι → E) (i : ι)
    (s : Finset κ) (f : κ → E) :
    L (Function.update v i (∑ j ∈ s, f j)) = ∑ j ∈ s, L (Function.update v i (f j)) := by
  induction s using Finset.induction with
  | empty => simp [L.map_coord_zero i (Function.update_self i 0 v)]
  | insert ha ih =>
    rw [Finset.sum_insert ha, L.map_update_add, ih, Finset.sum_insert ha]

private lemma chartWeakDeriv_list_sum {U : Set PlaneCoord} (hU : IsOpen U) {α : Type*}
    (L : List α) (f g : α → PlaneCoord → ℝ) (d : Fin 2)
    (h : ∀ a ∈ L, chartWeakDeriv U (planeDir d) (f a) (g a)) :
    chartWeakDeriv U (planeDir d)
      (fun y => (L.map (fun a => f a y)).sum)
      (fun y => (L.map (fun a => g a y)).sum) := by
  induction L with
  | nil =>
    simpa using chartWeakDeriv_of_contDiffOn hU (contDiffOn_const (c := (0 : ℝ))) d
  | cons a t ih =>
    have ha := h a (List.mem_cons_self a t)
    have ht := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have hadd := chartWeakDeriv_add hU (planeDir d) ha ht
    simpa [List.map_cons, List.sum_cons] using hadd

private lemma chartWeakDeriv_finset_sum_r {U : Set PlaneCoord} (hU : IsOpen U) {α : Type*}
    (s : Finset α) (f g : α → PlaneCoord → ℝ) (d : Fin 2)
    (h : ∀ a ∈ s, chartWeakDeriv U (planeDir d) (f a) (g a)) :
    chartWeakDeriv U (planeDir d)
      (fun y => ∑ a ∈ s, f a y) (fun y => ∑ a ∈ s, g a y) := by
  induction s using Finset.induction with
  | empty =>
    simpa using chartWeakDeriv_of_contDiffOn hU (contDiffOn_const (c := (0 : ℝ))) d
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using chartWeakDeriv_add hU (planeDir d) h1 h2

lemma contDiffOn_iteratedFDeriv_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (m : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m f) Ω :=
  fun x hx => ((hf.contDiffAt (hΩ.mem_nhds hx)).iteratedFDeriv_right (m := (∞ : WithTop ℕ∞))
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (m : ℕ∞) ≤ ⊤))).contDiffWithinAt

/-- Classical directional derivative of `y ↦ iteratedFDeriv ℝ m F (z y) (fun r => v r y)`. -/
private lemma fderiv_iteratedFDeriv_apply {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {z : PlaneCoord → κ → ℝ} (hz : ContDiffOn ℝ 1 z U) (hzΩ : ∀ y ∈ U, z y ∈ Ω)
    {m : ℕ} (v : Fin m → PlaneCoord → κ → ℝ) (hv : ∀ r, ContDiffOn ℝ 1 (v r) U)
    (d : Fin 2) {y : PlaneCoord} (hy : y ∈ U) :
    fderiv ℝ (fun y' => iteratedFDeriv ℝ m F (z y') (fun r => v r y')) y (planeDir d) =
      iteratedFDeriv ℝ (m + 1) F (z y) (Fin.cons (partialWord [d] z y) (fun r => v r y)) +
      ∑ r : Fin m, iteratedFDeriv ℝ m F (z y)
        (Function.update (fun i => v i y) r (partialWord [d] (v r) y)) := by
  have hF_m : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m F) Ω := contDiffOn_iteratedFDeriv_infty hΩ hF m
  have hMz_cd : ContDiffOn ℝ 1 (fun y' => iteratedFDeriv ℝ m F (z y')) U :=
    (hF_m.of_le (WithTop.coe_le_coe.mpr le_top)).comp hz hzΩ
  have hprod_cd : ContDiffOn ℝ 1 (fun y' => iteratedFDeriv ℝ m F (z y') (fun r => v r y')) U :=
    contDiffOn_multilinear_apply m hMz_cd hv
  have hdiff_tot : DifferentiableAt ℝ (fun y' => iteratedFDeriv ℝ m F (z y') (fun r => v r y')) y :=
    (hprod_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
  let γ : ℝ → PlaneCoord := fun t => y + t • planeDir d
  have hγ : HasDerivAt γ (planeDir d) 0 := by
    simpa [γ] using (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const (planeDir d))
  have hγ0 : γ 0 = y := by simp [γ]
  have hL : HasDerivAt (fun t => iteratedFDeriv ℝ m F (z (γ t)) (fun r => v r (γ t)))
      (fderiv ℝ (fun y' => iteratedFDeriv ℝ m F (z y') (fun r => v r y')) y (planeDir d)) 0 := by
    have h1 : HasFDerivAt (fun y' => iteratedFDeriv ℝ m F (z y') (fun r => v r y'))
        (fderiv ℝ (fun y' => iteratedFDeriv ℝ m F (z y') (fun r => v r y')) y) (γ 0) := by
      rw [hγ0]; exact hdiff_tot.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ
  have hz_diff : DifferentiableAt ℝ z y := (hz.contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
  have hF_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) (z y) :=
    (hF_m.contDiffAt (hΩ.mem_nhds (hzΩ y hy))).differentiableAt (by simp)
  have hM_deriv : HasDerivAt (fun t => iteratedFDeriv ℝ m F (z (γ t)))
      (fderiv ℝ (iteratedFDeriv ℝ m F) (z y) (partialWord [d] z y)) 0 := by
    have h1 : HasFDerivAt (iteratedFDeriv ℝ m F ∘ z)
        ((fderiv ℝ (iteratedFDeriv ℝ m F) (z y)).comp (fderiv ℝ z y)) (γ 0) := by
      rw [hγ0]; exact hF_diff.hasFDerivAt.comp y hz_diff.hasFDerivAt
    simpa [partialWord] using h1.comp_hasDerivAt 0 hγ
  have hv_deriv : ∀ r : Fin m, HasDerivAt (fun t => v r (γ t)) (partialWord [d] (v r) y) 0 := by
    intro r
    have hvr := ((hv r).contDiffAt (hU.mem_nhds hy)).differentiableAt le_rfl
    have h1 : HasFDerivAt (v r) (fderiv ℝ (v r) y) (γ 0) := by rw [hγ0]; exact hvr.hasFDerivAt
    simpa [partialWord] using h1.comp_hasDerivAt 0 hγ
  have hR := hasDerivAt_multilinear_apply m hM_deriv hv_deriv
  have heq := hL.unique hR
  simp only [hγ0] at heq
  rw [heq]
  simp only [iteratedFDeriv_succ_apply_left]; rfl

private lemma fdbEval_cons {κ : Type} [Fintype κ] (F : (κ → ℝ) → ℝ) (z : PlaneCoord → κ → ℝ)
    (Jz : List (Fin 2) → PlaneCoord → κ → ℝ) (u : List (Fin 2)) (ws : List (List (Fin 2)))
    (y : PlaneCoord) :
    fdbEval F z Jz (u :: ws) y =
      iteratedFDeriv ℝ (ws.length + 1) F (z y)
        (Fin.cons (Jz u y) (fun r : Fin ws.length => Jz (ws.get r) y)) := by
  unfold fdbEval
  simp only [List.length_cons]
  congr 1
  funext r
  cases r using Fin.cases with
  | zero => rfl
  | succ r => rfl

private lemma fdbEval_set {κ : Type} [Fintype κ] (F : (κ → ℝ) → ℝ) (z : PlaneCoord → κ → ℝ)
    (Jz : List (Fin 2) → PlaneCoord → κ → ℝ) (ws : List (List (Fin 2)))
    (r : Fin ws.length) (u : List (Fin 2)) (y : PlaneCoord) :
    fdbEval F z Jz (ws.set r.val u) y =
      iteratedFDeriv ℝ ws.length F (z y)
        (Function.update (fun i : Fin ws.length => Jz (ws.get i) y) r (Jz u y)) := by
  unfold fdbEval
  have hlen : (ws.set r.val u).length = ws.length := List.length_set ws r.val u
  have hcast : ∀ (n : ℕ) (hn : n = ws.length) (v : Fin n → κ → ℝ),
      iteratedFDeriv ℝ n F (z y) v =
        iteratedFDeriv ℝ ws.length F (z y) (fun i : Fin ws.length => v (Fin.cast hn.symm i)) := by
    rintro _ rfl v; rfl
  rw [hcast _ hlen]
  congr 1
  funext i
  by_cases hi : i = r
  · subst hi; simp [List.get_eq_getElem]
  · have hne : i.val ≠ r.val := fun h => hi (Fin.ext h)
    simp [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hne), hi]

/-! ### 3. Single-term weak differentiation and `hasCovJet_comp_fdb` -/

private lemma partialWord_ae_eq_Jz {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {m k : ℕ} (hmk : m ≤ k) {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ (m : WithTop ℕ∞) z U) (hJz : HasCovJet U 0 k z Jz)
    {u : List (Fin 2)} (hu : u.length ≤ m) :
    partialWord u z =ᵐ[volume.restrict U] Jz u := by
  have hcoord : ∀ a : κ, ContDiffOn ℝ (m : WithTop ℕ∞) (fun y => z y a) U := fun a =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) a).contDiff.comp_contDiffOn hz
  have hae := partialWord_ae_eq_of_hasCovJet hU hmk hcoord hJz hu
  filter_upwards [ae_restrict_mem hU.measurableSet, hae] with y hy hyeq
  funext a
  rw [partialWord_pi_apply hU hz u hu y hy a]
  exact congrFun hyeq a

private lemma chartWeakDeriv_fdbEval {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {k : ℕ} (hk : 6 ≤ k) {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) z U) (hzΩ : ∀ y ∈ U, z y ∈ Ω)
    (hJz : HasCovJet U 0 (k - 1) z Jz)
    {w : List (Fin 2)} (hw : w.length ≤ k - 2) {ws : List (List (Fin 2))} (hws : ws ∈ fdbTerms w)
    (d : Fin 2) :
    chartWeakDeriv U (planeDir d) (fdbEval F z Jz ws)
      (fun y => ((fdbStep d ws).map (fun ws' => fdbEval F z Jz ws' y)).sum) := by
  have hz1 : ContDiffOn ℝ 1 z U := hz.of_le (by exact_mod_cast (by omega : 1 ≤ k - 3))
  have hae_d : partialWord [d] z =ᵐ[volume.restrict U] Jz [d] :=
    partialWord_ae_eq_Jz hU (by omega) hz hJz (by simp; omega)
  have hstep_eq : ∀ y, ((fdbStep d ws).map (fun ws' => fdbEval F z Jz ws' y)).sum =
      iteratedFDeriv ℝ (ws.length + 1) F (z y)
        (Fin.cons (Jz [d] y) (fun r : Fin ws.length => Jz (ws.get r) y)) +
      ∑ r : Fin ws.length, iteratedFDeriv ℝ ws.length F (z y)
        (Function.update (fun i : Fin ws.length => Jz (ws.get i) y) r (Jz (d :: ws.get r) y)) := by
    intro y
    simp only [fdbStep, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      list_sum_finRange_real, fdbEval_cons, fdbEval_set]
  by_cases hlong : ∃ r₀ : Fin ws.length, k - 3 ≤ (ws.get r₀).length
  · rcases hlong with ⟨r₀, hr₀⟩
    have hother_le : ∀ r : Fin ws.length, r ≠ r₀ → (ws.get r).length ≤ k - 4 := by
      intro r hne
      by_contra hlt
      push_neg at hlt
      exact hne (fdbTerms_unique_nonC1 hk hw hws (by omega) hr₀)
    have hother_cd : ∀ r : Fin ws.length, r ≠ r₀ →
        ContDiffOn ℝ 1 (partialWord (ws.get r) z) U := fun r hne =>
      (partialWord_contDiffOn_nat hU hz (ws.get r) (by have := hother_le r hne; omega)).of_le
        (by exact_mod_cast (by have := hother_le r hne; omega : 1 ≤ k - 3 - (ws.get r).length))
    have hother_ae : ∀ r : Fin ws.length, r ≠ r₀ →
        partialWord (ws.get r) z =ᵐ[volume.restrict U] Jz (ws.get r) := fun r hne =>
      partialWord_ae_eq_Jz hU (by omega) hz hJz (by have := hother_le r hne; omega)
    have hother_d_ae : ∀ r : Fin ws.length, r ≠ r₀ →
        partialWord (d :: ws.get r) z =ᵐ[volume.restrict U] Jz (d :: ws.get r) := fun r hne =>
      partialWord_ae_eq_Jz hU (by omega) hz hJz
        (by have := hother_le r hne; simp only [List.length_cons]; omega)
    let vec : κ → Fin ws.length → PlaneCoord → κ → ℝ := fun a r y =>
      if h : r = r₀ then Pi.single a (1 : ℝ) else partialWord (ws.get r) z y
    let coeff : κ → PlaneCoord → ℝ := fun a y =>
      iteratedFDeriv ℝ ws.length F (z y) (fun r => vec a r y)
    have hvec_cd : ∀ a : κ, ∀ r : Fin ws.length, ContDiffOn ℝ 1 (vec a r) U := by
      intro a r
      by_cases hr : r = r₀
      · simp only [vec, hr, ↓reduceDIte]; exact contDiffOn_const
      · simp only [vec, hr, ↓reduceDIte]; exact hother_cd r hr
    have hcoeff_cd : ∀ a : κ, ContDiffOn ℝ 1 (coeff a) U := by
      intro a
      have hFm : ContDiffOn ℝ 1 (fun y => iteratedFDeriv ℝ ws.length F (z y)) U :=
        ((contDiffOn_iteratedFDeriv_infty hΩ hF ws.length).of_le
          (WithTop.coe_le_coe.mpr le_top)).comp hz1 hzΩ
      exact contDiffOn_multilinear_apply ws.length hFm (hvec_cd a)
    have hstep_r₀ : ∀ a : κ, chartWeakDeriv U (planeDir d)
        (fun y => Jz (ws.get r₀) y a) (fun y => Jz (d :: ws.get r₀) y a) := fun a =>
      hasCovJet_step_weakDeriv hU hJz (by
        have := fdbTerms_mem_length_le hws (List.get_mem ws r₀)
        simp only [List.length_cons]; omega) a
    have hterm_wd : ∀ a : κ, chartWeakDeriv U (planeDir d)
        (fun y => coeff a y * Jz (ws.get r₀) y a)
        (fun y => fderiv ℝ (coeff a) y (planeDir d) * Jz (ws.get r₀) y a +
          coeff a y * Jz (d :: ws.get r₀) y a) := fun a =>
      chartWeakDeriv_mul_c1 hU (planeDir d) (hcoeff_cd a) (hstep_r₀ a)
    have hsum_wd := chartWeakDeriv_finset_sum_r hU Finset.univ _ _ d fun a _ => hterm_wd a
    have hall_other_ae : ∀ᵐ y ∂(volume.restrict U),
        (∀ r : Fin ws.length, r ≠ r₀ → partialWord (ws.get r) z y = Jz (ws.get r) y) ∧
        (∀ r : Fin ws.length, r ≠ r₀ → partialWord (d :: ws.get r) z y = Jz (d :: ws.get r) y) := by
      refine (ae_all_iff.mpr fun r => ?_).and (ae_all_iff.mpr fun r => ?_)
      · by_cases hr : r = r₀
        · exact Eventually.of_forall fun _ h => absurd hr h
        · filter_upwards [hother_ae r hr] with y hy _; exact hy
      · by_cases hr : r = r₀
        · exact Eventually.of_forall fun _ h => absurd hr h
        · filter_upwards [hother_d_ae r hr] with y hy _; exact hy
    have hvec_upd : ∀ (a : κ) (y : PlaneCoord),
        (∀ r : Fin ws.length, r ≠ r₀ → partialWord (ws.get r) z y = Jz (ws.get r) y) →
        (fun r => vec a r y) = Function.update (fun r => Jz (ws.get r) y) r₀ (Pi.single a 1) := by
      intro a y hy
      funext r
      by_cases hr : r = r₀
      · subst hr; simp only [vec, ↓reduceDIte, Function.update_self]
      · simp only [vec, hr, ↓reduceDIte, Function.update_of_ne hr]; exact hy r hr
    have hpi_decomp : ∀ (v : κ → ℝ), ∑ a : κ, v a • (Pi.single a (1 : ℝ) : κ → ℝ) = v := by
      intro v; funext b; simp [Finset.sum_apply, Pi.single_apply]
    refine chartWeakDeriv_congr_right ?_ (chartWeakDeriv_congr_left ?_ hsum_wd)
    · filter_upwards [ae_restrict_mem hU.measurableSet, hae_d, hall_other_ae] with y hy hd_y ⟨h1, h2⟩
      rw [hstep_eq y]
      have hfd : ∀ a : κ, fderiv ℝ (coeff a) y (planeDir d) =
          iteratedFDeriv ℝ (ws.length + 1) F (z y)
            (Fin.cons (Jz [d] y) (Function.update (fun r => Jz (ws.get r) y) r₀ (Pi.single a 1))) +
          ∑ r ∈ Finset.univ.erase r₀, iteratedFDeriv ℝ ws.length F (z y)
            (Function.update (Function.update (fun i => Jz (ws.get i) y) r₀ (Pi.single a 1))
              r (Jz (d :: ws.get r) y)) := by
        intro a
        rw [fderiv_iteratedFDeriv_apply hU hΩ hF hz1 hzΩ (vec a) (hvec_cd a) d hy,
          hvec_upd a y h1, hd_y]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
        have hr0_zero : iteratedFDeriv ℝ ws.length F (z y)
            (Function.update (Function.update (fun i => Jz (ws.get i) y) r₀ (Pi.single a 1))
              r₀ (partialWord [d] (vec a r₀) y)) = 0 := by
          have h0 : partialWord [d] (vec a r₀) y = 0 := by
            have : vec a r₀ = fun _ => Pi.single a (1 : ℝ) := by funext z'; simp [vec]
            rw [this]; simp [partialWord, fderiv_const]
          rw [h0]
          exact (iteratedFDeriv ℝ ws.length F (z y)).map_coord_zero r₀ (Function.update_self _ _ _)
        rw [hr0_zero, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hvec_r : vec a r = partialWord (ws.get r) z := by funext z'; simp [vec, hne]
        have hpw_r : partialWord [d] (vec a r) y = Jz (d :: ws.get r) y := by
          rw [hvec_r]; exact h2 r hne
        rw [hpw_r]
      have hterm1 : (∑ a : κ, iteratedFDeriv ℝ (ws.length + 1) F (z y)
            (Fin.cons (Jz [d] y) (Function.update (fun r => Jz (ws.get r) y) r₀ (Pi.single a 1))) *
            Jz (ws.get r₀) y a) =
          iteratedFDeriv ℝ (ws.length + 1) F (z y)
            (Fin.cons (Jz [d] y) (fun r => Jz (ws.get r) y)) := by
        have hcons_upd : ∀ a : κ,
            Fin.cons (α := fun _ => κ → ℝ) (Jz [d] y)
              (Function.update (fun r => Jz (ws.get r) y) r₀ (Pi.single a (1 : ℝ))) =
            Function.update (Fin.cons (α := fun _ => κ → ℝ) (Jz [d] y) (fun r => Jz (ws.get r) y))
              r₀.succ (Pi.single a (1 : ℝ)) := by
          intro a; funext i; cases i using Fin.cases with
          | zero => simp [(Fin.succ_ne_zero r₀).symm]
          | succ j =>
            by_cases hj : j = r₀
            · subst hj; simp
            · simp [hj, Fin.succ_injective _ |>.ne hj]
        simp_rw [hcons_upd, mul_comm _ (Jz (ws.get r₀) y _), ← smul_eq_mul,
          ← (iteratedFDeriv ℝ (ws.length + 1) F (z y)).map_update_smul,
          ← cmm_map_update_sum_r, hpi_decomp]
        congr 1; funext i; cases i using Fin.cases with
        | zero => simp [(Fin.succ_ne_zero r₀).symm]
        | succ j =>
          by_cases hj : j = r₀
          · subst hj; simp
          · simp [hj, Fin.succ_injective _ |>.ne hj]
      have hterm2 : (∑ a : κ, (∑ r ∈ Finset.univ.erase r₀, iteratedFDeriv ℝ ws.length F (z y)
            (Function.update (Function.update (fun i => Jz (ws.get i) y) r₀ (Pi.single a 1))
              r (Jz (d :: ws.get r) y))) * Jz (ws.get r₀) y a) =
          ∑ r ∈ Finset.univ.erase r₀, iteratedFDeriv ℝ ws.length F (z y)
            (Function.update (fun i => Jz (ws.get i) y) r (Jz (d :: ws.get r) y)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hcomm : ∀ a : κ,
            Function.update (Function.update (fun i => Jz (ws.get i) y) r₀ (Pi.single a (1 : ℝ)))
              r (Jz (d :: ws.get r) y) =
            Function.update (Function.update (fun i => Jz (ws.get i) y) r (Jz (d :: ws.get r) y))
              r₀ (Pi.single a (1 : ℝ)) := fun a =>
          Function.update_comm hne.symm (Pi.single a (1 : ℝ)) (Jz (d :: ws.get r) y)
            (fun i => Jz (ws.get i) y)
        simp_rw [hcomm, mul_comm _ (Jz (ws.get r₀) y _), ← smul_eq_mul,
          ← (iteratedFDeriv ℝ ws.length F (z y)).map_update_smul,
          ← cmm_map_update_sum_r, hpi_decomp]
        congr 1; funext i
        by_cases hi : i = r₀
        · subst hi; simp [hne.symm]
        · simp [hi]
      have hterm3 : (∑ a : κ, coeff a y * Jz (d :: ws.get r₀) y a) =
          iteratedFDeriv ℝ ws.length F (z y)
            (Function.update (fun i => Jz (ws.get i) y) r₀ (Jz (d :: ws.get r₀) y)) := by
        simp_rw [coeff, hvec_upd _ y h1, mul_comm _ (Jz (d :: ws.get r₀) y _), ← smul_eq_mul,
          ← (iteratedFDeriv ℝ ws.length F (z y)).map_update_smul,
          ← cmm_map_update_sum_r, hpi_decomp]
      calc (∑ a : κ, (fderiv ℝ (coeff a) y (planeDir d) * Jz (ws.get r₀) y a +
              coeff a y * Jz (d :: ws.get r₀) y a))
          = (∑ a : κ, fderiv ℝ (coeff a) y (planeDir d) * Jz (ws.get r₀) y a) +
              (∑ a : κ, coeff a y * Jz (d :: ws.get r₀) y a) := Finset.sum_add_distrib
        _ = ((∑ a : κ, iteratedFDeriv ℝ (ws.length + 1) F (z y)
              (Fin.cons (Jz [d] y) (Function.update (fun r => Jz (ws.get r) y) r₀ (Pi.single a 1))) *
              Jz (ws.get r₀) y a) +
            (∑ a : κ, (∑ r ∈ Finset.univ.erase r₀, iteratedFDeriv ℝ ws.length F (z y)
              (Function.update (Function.update (fun i => Jz (ws.get i) y) r₀ (Pi.single a 1))
                r (Jz (d :: ws.get r) y))) * Jz (ws.get r₀) y a)) +
            (∑ a : κ, coeff a y * Jz (d :: ws.get r₀) y a) := by
              congr 1; simp_rw [hfd, add_mul, Finset.sum_add_distrib]
        _ = iteratedFDeriv ℝ (ws.length + 1) F (z y)
              (Fin.cons (Jz [d] y) (fun r => Jz (ws.get r) y)) +
            ((∑ r ∈ Finset.univ.erase r₀, iteratedFDeriv ℝ ws.length F (z y)
              (Function.update (fun i => Jz (ws.get i) y) r (Jz (d :: ws.get r) y))) +
             iteratedFDeriv ℝ ws.length F (z y)
              (Function.update (fun i => Jz (ws.get i) y) r₀ (Jz (d :: ws.get r₀) y))) := by
              rw [hterm1, hterm2, hterm3, add_assoc]
        _ = _ := by
              congr 1; rw [add_comm]
              exact Finset.add_sum_erase Finset.univ
                (fun r : Fin ws.length => iteratedFDeriv ℝ ws.length F (z y)
                  (Function.update (fun i => Jz (ws.get i) y) r (Jz (d :: ws.get r) y)))
                (Finset.mem_univ r₀)
    · filter_upwards [hall_other_ae] with y ⟨h1, _⟩
      simp_rw [coeff, hvec_upd _ y h1, mul_comm _ (Jz (ws.get r₀) y _), ← smul_eq_mul,
        ← (iteratedFDeriv ℝ ws.length F (z y)).map_update_smul,
        ← cmm_map_update_sum_r, hpi_decomp]
      unfold fdbEval; congr 1; funext i
      by_cases hi : i = r₀ <;> simp [hi]
  · push_neg at hlong
    have hall_le : ∀ r : Fin ws.length, (ws.get r).length ≤ k - 4 := fun r => by
      have := hlong r; omega
    have hall_cd : ∀ r : Fin ws.length, ContDiffOn ℝ 1 (partialWord (ws.get r) z) U := fun r =>
      (partialWord_contDiffOn_nat hU hz (ws.get r) (by have := hall_le r; omega)).of_le
        (by exact_mod_cast (by have := hall_le r; omega : 1 ≤ k - 3 - (ws.get r).length))
    let g : PlaneCoord → ℝ := fun y =>
      iteratedFDeriv ℝ ws.length F (z y) (fun r => partialWord (ws.get r) z y)
    have hg_cd : ContDiffOn ℝ 1 g U := by
      have hFm : ContDiffOn ℝ 1 (fun y => iteratedFDeriv ℝ ws.length F (z y)) U :=
        ((contDiffOn_iteratedFDeriv_infty hΩ hF ws.length).of_le
          (WithTop.coe_le_coe.mpr le_top)).comp hz1 hzΩ
      exact contDiffOn_multilinear_apply ws.length hFm hall_cd
    have hwd_g := chartWeakDeriv_of_contDiffOn hU hg_cd d
    have hall_ae : ∀ᵐ y ∂(volume.restrict U),
        (∀ r : Fin ws.length, partialWord (ws.get r) z y = Jz (ws.get r) y) ∧
        (∀ r : Fin ws.length, partialWord (d :: ws.get r) z y = Jz (d :: ws.get r) y) := by
      refine (ae_all_iff.mpr fun r =>
        partialWord_ae_eq_Jz hU (by omega) hz hJz (by have := hall_le r; omega)).and
        (ae_all_iff.mpr fun r =>
        partialWord_ae_eq_Jz hU (by omega) hz hJz
          (by have := hall_le r; simp only [List.length_cons]; omega))
    refine chartWeakDeriv_congr_right ?_ (chartWeakDeriv_congr_left ?_ hwd_g)
    · filter_upwards [ae_restrict_mem hU.measurableSet, hae_d, hall_ae] with y hy hd_y ⟨h1, h2⟩
      rw [hstep_eq y, fderiv_iteratedFDeriv_apply hU hΩ hF hz1 hzΩ
        (fun r => partialWord (ws.get r) z) hall_cd d hy, hd_y]
      have hf1 : (fun r : Fin ws.length => partialWord (ws.get r) z y) =
          fun r => Jz (ws.get r) y := funext h1
      rw [hf1]
      congr 1; refine Finset.sum_congr rfl fun r _ => ?_
      rw [show partialWord [d] (partialWord (ws.get r) z) y = Jz (d :: ws.get r) y from h2 r]
    · filter_upwards [hall_ae] with y ⟨h1, _⟩
      dsimp only [g, fdbEval]
      congr 1; exact funext h1

/-- Generic Faà di Bruno weak jet theorem for `F ∘ z` with `6 ≤ k`, `z` of class `C^{k-3}` and
`HasCovJet U 0 (k - 1) z Jz`. -/
theorem hasCovJet_comp_fdb {κ : Type} [Fintype κ] {U : Set PlaneCoord} (hU : IsOpen U)
    {Ω : Set (κ → ℝ)} (hΩ : IsOpen Ω) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {k : ℕ} (hk : 6 ≤ k) {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) z U) (hzΩ : ∀ y ∈ U, z y ∈ Ω)
    (hJz : HasCovJet U 0 (k - 1) z Jz) :
    HasCovJet U 0 (k - 1) (fun y (_ : Fin 1) => F (z y)) (fdbJet F z Jz) := by
  intro w
  induction w with
  | nil =>
    intro _
    exact Eventually.of_forall fun y => by
      funext _
      simp [fdbJet, fdbTerms, fdbEval, iteratedFDeriv_zero_apply]
  | cons d w ih =>
    intro hlen
    have hlen' : w.length ≤ k - 2 := by simp only [List.length_cons] at hlen; omega
    refine ⟨fdbJet F z Jz w, ih (by omega), fdbJet F z Jz (d :: w), fun _ => ?_,
      Eventually.of_forall fun _ => by simp⟩
    have hlist := chartWeakDeriv_list_sum hU (fdbTerms w)
      (fun ws y => fdbEval F z Jz ws y)
      (fun ws y => ((fdbStep d ws).map (fun ws' => fdbEval F z Jz ws' y)).sum) d
      (fun ws hws => chartWeakDeriv_fdbEval hU hΩ hF hk hz hzΩ hJz hlen' hws d)
    refine chartWeakDeriv_congr_right ?_ hlist
    exact Eventually.of_forall fun y => by
      simp only [fdbJet, fdbTerms, List.map_flatMap, list_sum_flatMap_real, List.map_map,
        Function.comp_def]

/-! ### 4. Weak product rule for two `C^{k-3}` + `HasCovJet U 0 (k - 1)` functions (`6 ≤ k`) -/

/-- Weak product jet theorem `HasCovJet U 0 (k - 1) (A * B) (mulJet JA JB)` when `6 ≤ k` and
both `A, B` are `ContDiffOn ℝ (k - 3)` with `HasCovJet U 0 (k - 1)`. -/
theorem hasCovJet_mul_k6 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 6 ≤ k)
    {A B : PlaneCoord → Fin 1 → ℝ} {JA JB : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    (hA_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) (fun y => A y 0) U)
    (hB_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) (fun y => B y 0) U)
    (hJA : HasCovJet U 0 (k - 1) A JA) (hJB : HasCovJet U 0 (k - 1) B JB) :
    HasCovJet U 0 (k - 1) (fun y i => A y i * B y i) (mulJet JA JB) := by
  have hA_ae : ∀ u : List (Fin 2), u.length ≤ k - 3 →
      partialWord u (fun y => A y 0) =ᵐ[volume.restrict U] (fun y => JA u y 0) := fun u hu => by
    have h := partialWord_ae_eq_of_hasCovJet hU (by omega)
      (fun i : Fin 1 => by simpa [Fin.eq_zero i] using hA_cd) hJA hu
    filter_upwards [h] with y hy using congrFun hy 0
  have hB_ae : ∀ u : List (Fin 2), u.length ≤ k - 3 →
      partialWord u (fun y => B y 0) =ᵐ[volume.restrict U] (fun y => JB u y 0) := fun u hu => by
    have h := partialWord_ae_eq_of_hasCovJet hU (by omega)
      (fun i : Fin 1 => by simpa [Fin.eq_zero i] using hB_cd) hJB hu
    filter_upwards [h] with y hy using congrFun hy 0
  intro w
  induction w with
  | nil =>
    intro _
    filter_upwards [hJA [] (Nat.zero_le _), hJB [] (Nat.zero_le _)] with y hyA hyB
    funext i
    simp [mulJet, leibnizTerms, Fin.eq_zero i, congrFun hyA 0, congrFun hyB 0]
  | cons d w ih =>
    intro hlen
    have hlen' : w.length ≤ k - 2 := by simp only [List.length_cons] at hlen; omega
    refine ⟨mulJet JA JB w, ih (by omega), mulJet JA JB (d :: w), fun i => ?_,
      Eventually.of_forall fun _ => by simp⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hterm : ∀ p ∈ leibnizTerms w,
        chartWeakDeriv U (planeDir d)
          (fun y => JA p.1 y 0 * JB p.2 y 0)
          (fun y => JA (d :: p.1) y 0 * JB p.2 y 0 + JA p.1 y 0 * JB (d :: p.2) y 0) := by
      intro p hp
      have hpl := leibnizTerms_lengths w p hp
      by_cases hp1 : p.1.length ≤ k - 4
      · have hcd1 : ContDiffOn ℝ 1 (partialWord p.1 (fun y => A y 0)) U :=
          (partialWord_contDiffOn_nat hU hA_cd p.1 (by omega)).of_le
            (by exact_mod_cast (by omega : 1 ≤ k - 3 - p.1.length))
        have hwd2 := hasCovJet_step_weakDeriv hU hJB (d := d) (w := p.2) (by simp; omega) 0
        have hmul := chartWeakDeriv_mul_c1 hU (planeDir d) hcd1 hwd2
        refine chartWeakDeriv_congr_right ?_ (chartWeakDeriv_congr_left ?_ hmul)
        · filter_upwards [hA_ae p.1 (by omega), hA_ae (d :: p.1) (by simp; omega)] with y hy1 hy2
          have h1 : fderiv ℝ (partialWord p.1 (fun z => A z 0)) y (planeDir d) =
              partialWord (d :: p.1) (fun z => A z 0) y := rfl
          rw [h1, hy1, hy2]
        · filter_upwards [hA_ae p.1 (by omega)] with y hy1
          rw [hy1]
      · have hp2 : p.2.length ≤ k - 4 := by omega
        have hcd2 : ContDiffOn ℝ 1 (partialWord p.2 (fun y => B y 0)) U :=
          (partialWord_contDiffOn_nat hU hB_cd p.2 (by omega)).of_le
            (by exact_mod_cast (by omega : 1 ≤ k - 3 - p.2.length))
        have hwd1 := hasCovJet_step_weakDeriv hU hJA (d := d) (w := p.1) (by simp; omega) 0
        have hmul := chartWeakDeriv_mul_c1 hU (planeDir d) hcd2 hwd1
        refine chartWeakDeriv_congr_right ?_ (chartWeakDeriv_congr_left ?_ hmul)
        · filter_upwards [hB_ae p.2 (by omega), hB_ae (d :: p.2) (by simp; omega)] with y hy1 hy2
          have h1 : fderiv ℝ (partialWord p.2 (fun z => B z 0)) y (planeDir d) =
              partialWord (d :: p.2) (fun z => B z 0) y := rfl
          rw [h1, hy1, hy2]; ring
        · filter_upwards [hB_ae p.2 (by omega)] with y hy1
          rw [hy1]; ring
    have hsum := chartWeakDeriv_list_sum hU (leibnizTerms w)
      (fun p y => JA p.1 y 0 * JB p.2 y 0)
      (fun p y => JA (d :: p.1) y 0 * JB p.2 y 0 + JA p.1 y 0 * JB (d :: p.2) y 0) d hterm
    refine chartWeakDeriv_congr_right ?_ hsum
    exact Eventually.of_forall fun y => by
      simp only [mulJet, leibnizTerms, List.map_append, List.sum_append, List.map_map,
        Function.comp_def]
      clear hsum hterm ih
      induction leibnizTerms w with
      | nil => simp
      | cons p ps ihp => simp only [List.map_cons, List.sum_cons, ihp]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
