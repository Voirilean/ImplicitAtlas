import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
Helper lemmas for `ImplicitAtlas.Full.GW.AtlasFamilyNeck.Multipliers`:
1. Relating `dirDerivWord` of matrix entries to `iteratedFDeriv` of `M b, K b : PlaneCoord → Mat I`.
2. Rectangular smooth matrix multiplication on `HasCovJet` (`rectMatrixJet`).
3. Shifted jet `shiftedJet v G` for `f - const v` and its weighted `L²` integral bound on the bubble neck.
4. Tail exponential integral bound on `[S - 1, 6S] × [0, 1)`.
-/

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open AN EL Filter Topology Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers

set_option maxHeartbeats 1200000

/-! ### 1. `dirDerivWord` via `iteratedFDeriv` -/

theorem norm_planeDir (d : Fin 2) : ‖planeDir d‖ = 1 := by
  simp [planeDir, EuclideanSpace.norm_single]

theorem dirDerivWord_clm_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set PlaneCoord} (hU : IsOpen U) {A : PlaneCoord → E} (hA : ContDiffOn ℝ ∞ A U)
    (ev : E →L[ℝ] ℝ) (w : List (Fin 2)) :
    ∀ y ∈ U, dirDerivWord w (fun z => ev (A z)) y =
      ev (iteratedFDeriv ℝ w.length A y (fun i => planeDir (w.get i))) := by
  induction w with
  | nil =>
    intro y _
    simp [dirDerivWord, iteratedFDeriv_zero_apply]
  | cons d w ih =>
    intro y hy
    let v : Fin w.length → PlaneCoord := fun i => planeDir (w.get i)
    let L : (ContinuousMultilinearMap ℝ (fun _ : Fin w.length => PlaneCoord) E) →L[ℝ] ℝ :=
      ev.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => PlaneCoord) E v)
    have hEq : dirDerivWord w (fun z => ev (A z)) =ᶠ[𝓝 y]
        fun z => L (iteratedFDeriv ℝ w.length A z) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact ih z hz
    have hA_at : ContDiffAt ℝ ∞ A y := hA.contDiffAt (hU.mem_nhds hy)
    have hit_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ w.length A) y := by
      have hle : (1 : WithTop ℕ∞) + (w.length : WithTop ℕ∞) ≤ ∞ := by
        change ((1 : ℕ∞) : WithTop ℕ∞) + ((w.length : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top
      exact hA_at.iteratedFDeriv_right hle
    have hit_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length A) y :=
      hit_cd.differentiableAt le_rfl
    have hfd_comp : HasFDerivAt (fun z => L (iteratedFDeriv ℝ w.length A z))
        (L.comp (fderiv ℝ (iteratedFDeriv ℝ w.length A) y)) y :=
      L.hasFDerivAt.comp y hit_diff.hasFDerivAt
    have hfd : fderiv ℝ (dirDerivWord w (fun z => ev (A z))) y =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ w.length A) y) :=
      (hfd_comp.congr_of_eventuallyEq hEq).fderiv
    change fderiv ℝ (dirDerivWord w (fun z => ev (A z))) y (planeDir d) = _
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, L, ContinuousMultilinearMap.apply_apply]
    exact congrArg ev (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (n := w.length) (f := A) (x := y)
      (m := fun i : Fin (w.length + 1) => planeDir ((d :: w).get i))).symm

/-- Scalar `(row, col)` entry of a matrix-valued map `A : PlaneCoord → Mat I`. -/
def matEntry {I : Context} (A : PlaneCoord → Mat I) (row : Row I)
    (col : Fin (Module.finrank ℝ I.V)) (y : PlaneCoord) : ℝ :=
  A y (Pi.single col 1) row

/-- Evaluation of a `Mat I` at `(row, col)` as a continuous linear functional. -/
def evMat (I : Context) (row : Row I) (col : Fin (Module.finrank ℝ I.V)) : Mat I →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) row).comp
    (ContinuousLinearMap.apply ℝ (Values I) (Pi.single col (1 : ℝ)))

theorem matEntry_eq_evMat {I : Context} (A : PlaneCoord → Mat I) (row : Row I)
    (col : Fin (Module.finrank ℝ I.V)) (y : PlaneCoord) :
    matEntry A row col y = evMat I row col (A y) := rfl

theorem contDiffOn_matEntry {I : Context} {U : Set PlaneCoord} {A : PlaneCoord → Mat I}
    (hA : ContDiffOn ℝ ∞ A U) (row : Row I) (col : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (matEntry A row col) U :=
  (evMat I row col).contDiff.comp_contDiffOn hA

theorem norm_evMat_le_one (I : Context) (row : Row I) (col : Fin (Module.finrank ℝ I.V))
    (L : Mat I) : |evMat I row col L| ≤ ‖L‖ := by
  have h1 : |L (Pi.single col (1 : ℝ)) row| ≤ ‖L (Pi.single col (1 : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (L (Pi.single col (1 : ℝ))) row
  have h2 : ‖L (Pi.single col (1 : ℝ))‖ ≤ ‖L‖ * ‖(Pi.single col (1 : ℝ) : I.R)‖ :=
    L.le_opNorm _
  have h3 : ‖(Pi.single col (1 : ℝ) : I.R)‖ = 1 := by
    simp [Pi.norm_single]
  rw [h3, mul_one] at h2
  exact h1.trans h2

theorem abs_dirDerivWord_matEntry_le {I : Context} {U : Set PlaneCoord} (hU : IsOpen U)
    {A : PlaneCoord → Mat I} (hA : ContDiffOn ℝ ∞ A U)
    (row : Row I) (col : Fin (Module.finrank ℝ I.V)) (w : List (Fin 2)) {y : PlaneCoord}
    (hy : y ∈ U) :
    |dirDerivWord w (matEntry A row col) y| ≤ ‖iteratedFDeriv ℝ w.length A y‖ := by
  have heq := dirDerivWord_clm_eq_iteratedFDeriv hU hA (evMat I row col) w y hy
  change |dirDerivWord w (fun z => evMat I row col (A z)) y| ≤ _
  rw [heq]
  refine (norm_evMat_le_one I row col _).trans ?_
  have hmul := (iteratedFDeriv ℝ w.length A y).le_opNorm (fun i => planeDir (w.get i))
  have hprod : ∏ i : Fin w.length, ‖planeDir (w.get i)‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => norm_planeDir (w.get i)
  rw [hprod, mul_one] at hmul
  exact hmul

theorem dirDerivWord_matEntry_eq_zero {I : Context} {U : Set PlaneCoord} (hU : IsOpen U)
    {A : PlaneCoord → Mat I} (hA : ContDiffOn ℝ ∞ A U)
    (row : Row I) (col : Fin (Module.finrank ℝ I.V)) (w : List (Fin 2)) {y : PlaneCoord}
    (hy : y ∈ U) (h0 : iteratedFDeriv ℝ w.length A y = 0) :
    dirDerivWord w (matEntry A row col) y = 0 := by
  have heq := dirDerivWord_clm_eq_iteratedFDeriv hU hA (evMat I row col) w y hy
  change dirDerivWord w (fun z => evMat I row col (A z)) y = 0
  rw [heq, h0]
  simp

theorem mat_apply_eq_sum {I : Context} (A : PlaneCoord → Mat I) (y : PlaneCoord)
    (x : I.R) (row : Row I) :
    A y x row = ∑ col : Fin (Module.finrank ℝ I.V), matEntry A row col y * x col := by
  have hx : x = ∑ col : Fin (Module.finrank ℝ I.V), x col • (Pi.single col (1 : ℝ) : I.R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul, matEntry]
  refine Finset.sum_congr rfl fun col _ => mul_comm _ _

/-! ### 2. Rectangular smooth matrix multiplication on `HasCovJet` -/

/-- Leibniz jet for rectangular matrix multiplication `(A x) (f x)`. -/
def rectMatrixJet {α β : Type*} [Fintype β]
    (A : PlaneCoord → α → β → ℝ) (G : List (Fin 2) → PlaneCoord → β → ℝ)
    (w : List (Fin 2)) (x : PlaneCoord) (r : α) : ℝ :=
  ∑ c : β, ((wordSplits w).map (fun p => dirDerivWord p.1 (fun y => A y r c) x * G p.2 x c)).sum

private theorem hasCovJet_embed_coord {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → β → ℝ} {G : List (Fin 2) → PlaneCoord → β → ℝ}
    (hG : HasCovJet U 0 k f G) (r₀ : α) (c₀ : β) :
    HasCovJet U 0 k
      (fun x r => if r = r₀ then f x c₀ else 0)
      (fun w x r => if r = r₀ then G w x c₀ else 0) := by
  intro w hw
  induction w with
  | nil =>
    filter_upwards [hG [] hw] with x hx
    ext r
    split_ifs <;> simp [hx]
  | cons d w ih =>
    refine ⟨fun x r => if r = r₀ then G w x c₀ else 0, ih (Nat.le_of_succ_le hw), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro r
    by_cases hr : r = r₀
    · subst hr
      simp only [↓reduceIte]
      rcases hG (d :: w) hw with ⟨m, hm, hd⟩
      have heq : G w =ᵐ[volume.restrict U] m :=
        chartWeakCovWord_zero_ae_unique hU w EventuallyEq.rfl (hG w (Nat.le_of_succ_le hw)) hm
      have heqc : (fun x => G w x c₀) =ᵐ[volume.restrict U] (fun x => m x c₀) :=
        heq.mono fun x hx => congrFun hx c₀
      exact chartWeakDeriv_congr heqc.symm EventuallyEq.rfl
        ((chartWeakCovDeriv_zero_iff d m _).mp hd c₀)
    · simp only [hr, ↓reduceIte]
      exact chartWeakDeriv_const hU (planeDir d) 0

private theorem hasCovJet_finset_sum {α γ : Type*} [Fintype α] [DecidableEq γ]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (s : Finset γ)
    (F : γ → PlaneCoord → α → ℝ) (J : γ → List (Fin 2) → PlaneCoord → α → ℝ)
    (hJ : ∀ i ∈ s, HasCovJet U 0 k (F i) (J i)) :
    HasCovJet U 0 k (fun x r => ∑ i ∈ s, F i x r) (fun w x r => ∑ i ∈ s, J i w x r) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hasCovJet_const (ι := α) (k := k) hU 0
    intro w hw
    have hw0 := h0 w hw
    have heq_f : (fun (_ : PlaneCoord) (_ : α) => (0 : ℝ)) = fun x r => ∑ i ∈ (∅ : Finset γ), F i x r := by
      ext x r; simp
    have heq_g : (if w = [] then fun (_ : PlaneCoord) => (0 : α → ℝ) else 0) =
        fun x r => ∑ i ∈ (∅ : Finset γ), J i w x r := by
      ext x r; split_ifs <;> simp
    simpa [heq_f, heq_g] using hw0
  | @insert a s ha ih =>
    have haJ := hJ a (Finset.mem_insert_self a s)
    have hsJ := ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
    have hadd := hasCovJet_add hU haJ hsJ
    have heq_f : (fun x => F a x + fun r => ∑ i ∈ s, F i x r) =
        fun x r => ∑ i ∈ insert a s, F i x r := by
      ext x r; simp [Finset.sum_insert ha]
    have heq_g : (fun w x => J a w x + fun r => ∑ i ∈ s, J i w x r) =
        fun w x r => ∑ i ∈ insert a s, J i w x r := by
      ext w x r; simp [Finset.sum_insert ha]
    simpa [heq_f, heq_g] using hadd

theorem hasCovJet_rectMatrix_smooth {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {A : PlaneCoord → α → β → ℝ}
    (hA : ∀ r c, ContDiffOn ℝ ∞ (fun x => A x r c) U)
    {f : PlaneCoord → β → ℝ} {G : List (Fin 2) → PlaneCoord → β → ℝ}
    (hG : HasCovJet U 0 k f G) :
    HasCovJet U 0 k (fun x r => ∑ c : β, A x r c * f x c) (rectMatrixJet A G) := by
  have hterm : ∀ p : α × β, HasCovJet U 0 k
      (fun x r => A x p.1 p.2 * (if r = p.1 then f x p.2 else 0))
      (leibnizJet (fun x => A x p.1 p.2) (fun w x r => if r = p.1 then G w x p.2 else 0)) := by
    intro p
    have hsm := hasCovJet_smul_smooth hU (hA p.1 p.2) (hasCovJet_embed_coord hU hG p.1 p.2)
    have hfn : (fun x => A x p.1 p.2 • fun r => if r = p.1 then f x p.2 else 0) =
        fun x r => A x p.1 p.2 * (if r = p.1 then f x p.2 else 0) := by
      ext x r; simp [Pi.smul_apply, smul_eq_mul]
    rw [hfn] at hsm
    exact hsm
  have hsum := hasCovJet_finset_sum hU (Finset.univ : Finset (α × β))
    (fun p x r => A x p.1 p.2 * (if r = p.1 then f x p.2 else 0))
    (fun p => leibnizJet (fun x => A x p.1 p.2) (fun w x r => if r = p.1 then G w x p.2 else 0))
    (fun p _ => hterm p)
  have heq_f : (fun x r => ∑ p : α × β, A x p.1 p.2 * (if r = p.1 then f x p.2 else 0)) =
      fun x r => ∑ c : β, A x r c * f x c := by
    ext x r
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq]
  have heq_g : (fun w x r => ∑ p : α × β,
        leibnizJet (fun z => A z p.1 p.2) (fun u z s => if s = p.1 then G u z p.2 else 0) w x r) =
      rectMatrixJet A G := by
    ext w x r
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ r' : α, (∑ c : β,
        leibnizJet (fun z => A z r' c) (fun u z s => if s = r' then G u z c else 0) w x r) =
        if r = r' then rectMatrixJet A G w x r else 0 := by
      intro r'
      by_cases hr : r = r'
      · subst hr
        simp [leibnizJet, rectMatrixJet]
      · simp only [hr, ↓reduceIte, leibnizJet, mul_zero]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hzero : ∀ L : List (List (Fin 2) × List (Fin 2)),
            (L.map (fun _ => (0 : ℝ))).sum = 0 := by
          intro L; induction L with | nil => rfl | cons _ _ ih => simp [ih]
        exact hzero _
    simp_rw [hsplit]
    simp
  rw [heq_f, heq_g] at hsum
  exact hsum

theorem hasCovJet_sub {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f₁ f₂ : PlaneCoord → ι → ℝ} {G₁ G₂ : List (Fin 2) → PlaneCoord → ι → ℝ}
    (h₁ : HasCovJet U 0 k f₁ G₁) (h₂ : HasCovJet U 0 k f₂ G₂) :
    HasCovJet U 0 k (fun x => f₁ x - f₂ x) (fun w x => G₁ w x - G₂ w x) := by
  have hneg : HasCovJet U 0 k (fun x => (-1 : ℝ) • f₂ x) (leibnizJet (fun _ => (-1 : ℝ)) G₂) :=
    hasCovJet_smul_smooth hU contDiffOn_const h₂
  have hleib_neg : leibnizJet (fun _ => (-1 : ℝ)) G₂ = fun w x => -G₂ w x := by
    ext w x i
    have hdd : ∀ u : List (Fin 2), dirDerivWord u (fun _ => (-1 : ℝ)) x = if u = [] then -1 else 0 := by
      intro u
      induction u with
      | nil => simp [dirDerivWord]
      | cons d u ih =>
        have hconst : dirDerivWord u (fun _ => (-1 : ℝ)) = fun _ => if u = [] then -1 else 0 := by
          ext z
          cases u with
          | nil => simp [dirDerivWord]
          | cons d' u' =>
            have h0 : ∀ v : List (Fin 2), v ≠ [] → dirDerivWord v (fun _ => (-1 : ℝ)) = 0 := by
              intro v hv
              cases v with
              | nil => exact absurd rfl hv
              | cons d₁ v₁ =>
                clear hv
                induction v₁ generalizing d₁ with
                | nil => ext y; simp [dirDerivWord]
                | cons d₂ v₂ ihv =>
                  ext y
                  change fderiv ℝ (dirDerivWord (d₂ :: v₂) (fun _ => (-1 : ℝ))) y (planeDir d₁) = 0
                  rw [ihv d₂]
                  change fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) y (planeDir d₁) = 0
                  simp
            exact congrFun (h0 (d' :: u') (by simp)) z
        change fderiv ℝ (dirDerivWord u (fun _ => (-1 : ℝ))) x (planeDir d) = _
        rw [hconst]
        simp
    have hfilter : ∀ v : List (Fin 2),
        (wordSplits v).filter (fun p => p.1.isEmpty) = [([], v)] := by
      intro v
      induction v with
      | nil => rfl
      | cons d v ih =>
        simp only [wordSplits, List.filter_flatMap]
        have h1 : ∀ p : List (Fin 2) × List (Fin 2),
            List.filter (fun q => q.1.isEmpty) [(d :: p.1, p.2), (p.1, d :: p.2)] =
              if p.1.isEmpty then [(p.1, d :: p.2)] else [] := by
          intro p; cases hp : p.1 <;> simp
        simp_rw [h1]
        have h2 : ∀ (L : List (List (Fin 2) × List (Fin 2))),
            (L.flatMap fun p => if p.1.isEmpty then [(p.1, d :: p.2)] else []) =
              (L.filter fun p => p.1.isEmpty).map (fun p => (p.1, d :: p.2)) := by
          intro L
          induction L with
          | nil => rfl
          | cons y ys ihL =>
            cases hy : y.1.isEmpty <;>
              simp only [List.flatMap_cons, List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte,
                List.nil_append, List.singleton_append, List.map_cons, ihL]
        rw [h2, ih]
        rfl
    have hsum_filter : ∀ (L : List (List (Fin 2) × List (Fin 2)))
        (g : List (Fin 2) × List (Fin 2) → ℝ),
        (∀ p, ¬p.1.isEmpty → g p = 0) →
        (L.map g).sum = ((L.filter fun p => p.1.isEmpty).map g).sum := by
      intro L g hg
      induction L with
      | nil => rfl
      | cons y ys ihL =>
        cases hy : y.1.isEmpty
        · simp [hy, hg y (by simp [hy]), ihL]
        · simp [hy, ihL]
    unfold leibnizJet
    rw [hsum_filter (wordSplits w) _ (fun p hp => by
      have hne : p.1 ≠ [] := by intro h; simp [h] at hp
      simp [hdd p.1, hne])]
    rw [hfilter w]
    simp [hdd []]
  rw [hleib_neg] at hneg
  have hadd := hasCovJet_add hU h₁ hneg
  have heq_f : (fun x => f₁ x + (-1 : ℝ) • f₂ x) = fun x => f₁ x - f₂ x := by
    ext x i; simp [sub_eq_add_neg]
  have heq_g : (fun w x => G₁ w x + -G₂ w x) = fun w x => G₁ w x - G₂ w x := by
    ext w x i; simp [sub_eq_add_neg]
  simpa [heq_f, heq_g] using hadd

theorem rectMatrixJet_constJet {α β : Type*} [Fintype β]
    (A : PlaneCoord → α → β → ℝ) (v : β → ℝ) (w : List (Fin 2)) (x : PlaneCoord) (r : α) :
    rectMatrixJet A (fun u => if u = [] then fun _ => v else 0) w x r =
      ∑ c : β, dirDerivWord w (fun y => A y r c) x * v c := by
  unfold rectMatrixJet
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfilter : ∀ u : List (Fin 2),
      (wordSplits u).filter (fun p => p.2.isEmpty) = [(u, [])] := by
    intro u
    induction u with
    | nil => rfl
    | cons d u ih =>
      simp only [wordSplits, List.filter_flatMap]
      have h1 : ∀ p : List (Fin 2) × List (Fin 2),
          List.filter (fun q => q.2.isEmpty) [(d :: p.1, p.2), (p.1, d :: p.2)] =
            if p.2.isEmpty then [(d :: p.1, p.2)] else [] := by
        intro p; cases hp : p.2 <;> simp
      simp_rw [h1]
      have h2 : ∀ (L : List (List (Fin 2) × List (Fin 2))),
          (L.flatMap fun p => if p.2.isEmpty then [(d :: p.1, p.2)] else []) =
            (L.filter fun p => p.2.isEmpty).map (fun p => (d :: p.1, p.2)) := by
        intro L
        induction L with
        | nil => rfl
        | cons y ys ihL =>
          cases hy : y.2.isEmpty <;>
            simp only [List.flatMap_cons, List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte,
              List.nil_append, List.singleton_append, List.map_cons, ihL]
      rw [h2, ih]
      rfl
  have hsum_filter : ∀ (L : List (List (Fin 2) × List (Fin 2)))
      (g : List (Fin 2) × List (Fin 2) → ℝ),
      (∀ p, ¬p.2.isEmpty → g p = 0) →
      (L.map g).sum = ((L.filter fun p => p.2.isEmpty).map g).sum := by
    intro L g hg
    induction L with
    | nil => rfl
    | cons y ys ihL =>
      cases hy : y.2.isEmpty
      · simp [hy, hg y (by simp [hy]), ihL]
      · simp [hy, ihL]
  rw [hsum_filter (wordSplits w) _ (fun p hp => by
    have hne : p.2 ≠ [] := by intro h; simp [h] at hp
    simp [hne])]
  rw [hfilter w]
  simp

theorem wordSplits_length (w : List (Fin 2)) : (wordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have haux : ∀ L : List (List (Fin 2) × List (Fin 2)),
        (L.map (List.length ∘ fun p => [(d :: p.1, p.2), (p.1, d :: p.2)])).sum = 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ihL =>
        simp only [List.map_cons, Function.comp_apply, List.length_cons, List.length_nil, List.sum_cons, ihL]
        omega
    simp only [wordSplits, List.length_flatMap, haux, ih, List.length_cons, pow_succ]
    ring

/-! ### 3. Shifted jet `f - const v` and weighted `L²` bound on the bubble neck -/

/-- Jet of `y ↦ f y - v` obtained from a jet `G` of `f`. -/
def shiftedJet {β : Type*} (v : β → ℝ) (G : List (Fin 2) → PlaneCoord → β → ℝ)
    (w : List (Fin 2)) (y : PlaneCoord) : β → ℝ :=
  if w = [] then G [] y - v else G w y

theorem hasCovJet_shifted {β : Type*} [Fintype β] {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → β → ℝ} {G : List (Fin 2) → PlaneCoord → β → ℝ} (v : β → ℝ)
    (hG : HasCovJet U 0 k f G) :
    HasCovJet U 0 k (fun y => f y - v) (shiftedJet v G) := by
  have hsub := hasCovJet_sub hU hG (hasCovJet_const hU (k := k) v)
  have heq : (fun w y => G w y -
      (if w = [] then fun (_ : PlaneCoord) => v else (0 : PlaneCoord → β → ℝ)) y) =
      shiftedJet v G := by
    ext w y c
    by_cases hw : w = [] <;> simp [shiftedJet, hw]
  rw [heq] at hsub
  exact hsub

theorem hasCovJet_of_le {β : Type*} [Fintype β] {U : Set PlaneCoord} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {f : PlaneCoord → β → ℝ} {G : List (Fin 2) → PlaneCoord → β → ℝ}
    (hG : HasCovJet U 0 k₂ f G) :
    HasCovJet U 0 k₁ f G :=
  fun w hw => hG w (hw.trans hk)

theorem bubbleEnd_shiftedJet_weighted_bound {β : Type*} [Fintype β] {k : ℕ} (hk : 1 ≤ k)
    {δ S : ℝ} (_hS : 0 < S) {v : β → ℝ} {f : PlaneCoord → β → ℝ}
    {G : List (Fin 2) → PlaneCoord → β → ℝ} {s : ℝ}
    (hper : IsPeriodicIn PieceKind.bubbleEnd.region f)
    (hG : HasCovJet PieceKind.bubbleEnd.region.strip 0 k f G)
    (hW : HasWeightedNormSq (volume.restrict PieceKind.bubbleEnd.region.period) k δ
      PieceKind.bubbleEnd.region.distance (frameNormSq v) (pieceJets v f G) s) :
    0 ≤ s ∧ frameNormSq v ≤ s ∧
    (∀ (w : List (Fin 2)), w.length ≤ k → ∀ c : β,
      IntegrableOn (fun y => (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1))
        (PieceKind.bubbleNeck S).region.period volume ∧
      (∫ y in (PieceKind.bubbleNeck S).region.period,
        (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1)) ≤ s ∧
      (∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck S).region.strip),
        (shiftedJet v G w (y + planeDir 0) c) ^ 2 * Real.exp (2 * δ * (y + planeDir 0) 1) =
        (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1))) := by
  set P_end := PieceKind.bubbleEnd.region.period
  set U_end := PieceKind.bubbleEnd.region.strip
  set P_neck := (PieceKind.bubbleNeck S).region.period
  set U_neck := (PieceKind.bubbleNeck S).region.strip
  have hP_sub : P_neck ⊆ P_end := fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩
  have hU_sub : U_neck ⊆ U_end := fun y hy => hy.1
  rcases hW with ⟨hfin, hs_eq⟩
  have hint_nn : 0 ≤ weightedIntegral (volume.restrict P_end) k δ
      PieceKind.bubbleEnd.region.distance (pieceJets v f G) := by
    refine integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Real.exp_pos _).le
  have hfv_le : frameNormSq v ≤ s := by linarith [frameNormSq_nonneg v]
  have hs_nn : 0 ≤ s := le_trans (frameNormSq_nonneg v) hfv_le
  have hfin_neck : IntegrableOn (fun y =>
      (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) * Real.exp (2 * δ * y 1))
      P_neck volume := by
    have h1 : IntegrableOn (fun y =>
        (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) P_neck volume :=
      IntegrableOn.mono_set hfin hP_sub
    simpa [PieceKind.region, CylinderRegion.distance] using h1
  have hint_neck_le : (∫ y in P_neck,
      (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) * Real.exp (2 * δ * y 1)) ≤ s := by
    have hsub_le : (∫ y in P_neck,
        (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y)) ≤
        ∫ y in P_end,
        (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
      refine setIntegral_mono_set hfin ?_ hP_sub.eventuallyLE
      exact Filter.Eventually.of_forall fun y =>
        mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (Real.exp_pos _).le
    have hdist : (fun y : PlaneCoord =>
        (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) * Real.exp (2 * δ * y 1)) =
        fun y => (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) *
          Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
      ext y; simp [PieceKind.region, CylinderRegion.distance]
    rw [hdist]
    unfold weightedIntegral at hs_eq
    have := frameNormSq_nonneg v
    linarith [hs_eq]
  refine ⟨hs_nn, hfv_le, fun w hw c => ?_⟩
  -- Measurability of `shiftedJet v G w · c` on `P_neck`
  have hG_meas : AEStronglyMeasurable (fun y => (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1))
      (volume.restrict P_neck) := by
    have hloc : LocallyIntegrableOn (fun y => G w y c) U_end volume := by
      cases w with
      | nil =>
        rcases hG [0] hk with ⟨m, hm, hd⟩
        have heq := chartWeakCovWord_zero_ae_unique PieceKind.bubbleEnd.region.isOpen_strip []
          EventuallyEq.rfl (hG [] (Nat.zero_le k)) hm
        have heqc : (fun x => G [] x c) =ᵐ[volume.restrict U_end] (fun x => m x c) :=
          heq.mono fun x hx => congrFun hx c
        exact locallyIntegrableOn_congr_ae ((chartWeakCovDeriv_zero_iff 0 m _).mp hd c).1 heqc.symm
      | cons d w' =>
        rcases hG (d :: w') hw with ⟨m, _, hd⟩
        exact ((chartWeakCovDeriv_zero_iff d m _).mp hd c).2.1
    have hsm_U : AEStronglyMeasurable (fun y => shiftedJet v G w y c) (volume.restrict U_neck) := by
      have h1 : AEStronglyMeasurable (fun y => G w y c) (volume.restrict U_neck) :=
        hloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hU_sub le_rfl)
      by_cases hw0 : w = []
      · subst hw0
        have heq_fn : (fun y => shiftedJet v G [] y c) = fun y => G [] y c - v c := by
          ext y; simp [shiftedJet]
        rw [heq_fn]
        exact h1.sub aestronglyMeasurable_const
      · have heq_fn : (fun y => shiftedJet v G w y c) = fun y => G w y c := by
          ext y; simp [shiftedJet, hw0]
        rw [heq_fn]
        exact h1
    have hP_eq : volume.restrict P_neck = volume.restrict (P_neck ∩ U_neck) := by
      have hdiff : volume (P_neck \ (P_neck ∩ U_neck)) = 0 := by
        refine measure_mono_null ?_ (volume_period_diff_strip (PieceKind.bubbleNeck S).region)
        intro y ⟨hp, hn⟩; exact ⟨hp, fun hu => hn ⟨hp, hu⟩⟩
      have hdiff2 : volume ((P_neck ∩ U_neck) \ P_neck) = 0 := by
        rw [Set.diff_eq_empty.mpr Set.inter_subset_left, measure_empty]
      exact Measure.restrict_congr_set (ae_eq_set.mpr ⟨hdiff, hdiff2⟩)
    have hsm_P : AEStronglyMeasurable (fun y => shiftedJet v G w y c) (volume.restrict P_neck) := by
      rw [hP_eq]
      exact hsm_U.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
    have hexp_m : AEStronglyMeasurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1))
        (volume.restrict P_neck) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))).aestronglyMeasurable
    exact (hsm_P.pow 2).mul hexp_m
  -- Pointwise a.e. domination on `P_neck`
  have hdom : ∀ᵐ y ∂(volume.restrict P_neck),
      ‖(shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1)‖ ≤
      (∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2) * Real.exp (2 * δ * y 1) := by
    cases w with
    | nil =>
      have hae0 : G [] =ᵐ[volume.restrict P_neck] f :=
        ae_restrict_period_of_ae_restrict_strip
          (ae_restrict_of_ae_restrict_of_subset hU_sub (hG [] hw).symm)
      filter_upwards [hae0] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      simp only [shiftedJet, ↓reduceIte, hy, Pi.sub_apply]
      calc (f y c - v c) ^ 2 ≤ frameNormSq (f y - v) :=
            Finset.single_le_sum (f := fun j => (f y j - v j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ c)
        _ = (pieceJets v f G y 0) ^ 2 := (pieceJets_zero_sq v f G y).symm
        _ ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2 :=
            Finset.single_le_sum (f := fun j => (pieceJets v f G y j) ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    | cons d w' =>
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      simp only [shiftedJet, List.cons_ne_nil, ↓reduceIte]
      have h1 : (G (d :: w') y c) ^ 2 ≤ frameNormSq (G (d :: w') y) :=
        Finset.single_le_sum (f := fun j => (G (d :: w') y j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ c)
      let wfn : Fin (w'.length + 1) → Fin 2 := fun i => (d :: w').get i
      have hofFn : List.ofFn wfn = d :: w' := List.ofFn_get (d :: w')
      have h2 : frameNormSq (G (d :: w') y) ≤ (pieceJets v f G y (w'.length + 1)) ^ 2 := by
        rw [pieceJets_succ_sq, covTensorNormSq, ← hofFn]
        exact Finset.single_le_sum
          (f := fun u : Fin (w'.length + 1) → Fin 2 => frameNormSq (G (List.ofFn u) y))
          (fun u _ => frameNormSq_nonneg _) (Finset.mem_univ wfn)
      have h3 : (pieceJets v f G y (w'.length + 1)) ^ 2 ≤
          ∑ j ∈ Finset.range (k + 1), (pieceJets v f G y j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (pieceJets v f G y j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))
      exact h1.trans (h2.trans h3)
  have hint : IntegrableOn (fun y => (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1))
      P_neck volume :=
    Integrable.mono' hfin_neck hG_meas hdom
  have hle : (∫ y in P_neck, (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1)) ≤ s := by
    have h1 := integral_mono_ae hint hfin_neck (hdom.mono fun y hy => le_trans (le_abs_self _) hy)
    exact h1.trans hint_neck_le
  have hper_ae : ∀ᵐ y ∂(volume.restrict U_neck),
      (shiftedJet v G w (y + planeDir 0) c) ^ 2 * Real.exp (2 * δ * (y + planeDir 0) 1) =
      (shiftedJet v G w y c) ^ 2 * Real.exp (2 * δ * y 1) := by
    have hae := ae_restrict_of_ae_restrict_of_subset hU_sub
      (hasCovJet_bubbleEnd_periodic_ae hper hG w hw)
    filter_upwards [hae] with y hy
    have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [hy1]
    by_cases hw0 : w = []
    · subst hw0
      simp [shiftedJet, congrFun hy c]
    · simp [shiftedJet, hw0, congrFun hy c]
  exact ⟨hint, hle, hper_ae⟩

/-! ### 4. Exponential tail integral on `[S - 1, 6S] × [0, 1)` -/

/-- Indicator of `y 1 ≥ S - 1` times `exp (-α * y 1)`. -/
def tailExp (S α : ℝ) (y : PlaneCoord) : ℝ :=
  if S - 1 ≤ y 1 then Real.exp (-α * y 1) else 0

theorem tailExp_nonneg (S α : ℝ) (y : PlaneCoord) : 0 ≤ tailExp S α y := by
  unfold tailExp
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem tailExp_periodic (S α : ℝ) (y : PlaneCoord) :
    tailExp S α (y + planeDir 0) = tailExp S α y := by
  simp [tailExp, planeDir]

theorem integral_tailExp_le {S α : ℝ} (hS : 1 < S) (hα : 0 < α) :
    IntegrableOn (tailExp S α) (PieceKind.bubbleNeck S).region.period volume ∧
    (∫ y in (PieceKind.bubbleNeck S).region.period, tailExp S α y) ≤
      Real.exp (-α * (S - 1)) / α := by
  set P_neck := (PieceKind.bubbleNeck S).region.period
  let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.finTwoArrow)
  have hemp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
  let g1 : ℝ → ℝ := fun s => if S - 1 ≤ s then Real.exp (-α * s) else 0
  have hpre : e ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) = P_neck := by
    ext y
    simp [e, P_neck, PieceKind.region, CylinderRegion.period, Set.Ico, Set.Icc]
    tauto
  have hcomp : ∀ y : PlaneCoord, tailExp S α y = g1 (e y).2 := fun y => rfl
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ))
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) (volume.prod volume) :=
    integrableOn_const.mpr (Or.inr (by
      rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hg1_meas : Measurable g1 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ite
      measurableSet_Ici measurable_const
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * g1 p.2)
      (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S)) (volume.prod volume) := by
    refine Integrable.mono' hconst_int
      (measurable_const.mul (hg1_meas.comp measurable_snd)).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_Ico.prod measurableSet_Icc) fun p hp => ?_)
    rw [one_mul, Real.norm_eq_abs]
    have hg1_nn : 0 ≤ g1 p.2 := by
      unfold g1; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    rw [abs_of_nonneg hg1_nn]
    unfold g1
    split_ifs with h
    · exact Real.exp_le_one_iff.mpr (by nlinarith [hp.2.1])
    · norm_num
  have hP_meas : MeasurableSet P_neck := by
    rw [← hpre]
    exact e.measurable (measurableSet_Ico.prod measurableSet_Icc)
  have hint_P : IntegrableOn (tailExp S α) P_neck volume := by
    have h1 : IntegrableOn ((fun p : ℝ × ℝ => (1 : ℝ) * g1 p.2) ∘ e)
        (e ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S))) volume :=
      (hemp.integrableOn_comp_preimage e.measurableEmbedding).mpr hprod_int
    rw [hpre] at h1
    exact h1.congr_fun (fun y _ => by simp only [Function.comp_apply, one_mul, hcomp]) hP_meas
  refine ⟨hint_P, ?_⟩
  have heq_int : (∫ y in P_neck, tailExp S α y) =
      ∫ p in Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S), (1 : ℝ) * g1 p.2 ∂(volume.prod volume) := by
    have h1 := hemp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × ℝ => (1 : ℝ) * g1 p.2) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (6 * S))
    rw [hpre] at h1
    rw [← h1]
    exact setIntegral_congr_fun hP_meas (fun y _ => by simp only [one_mul, hcomp])
  rw [heq_int, setIntegral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := g1),
    setIntegral_const, smul_eq_mul, Real.volume_Ico]
  simp only [sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one, one_mul]
  -- Now `∫ s in Icc 0 (6*S), g1 s = ∫ s in Ioc (S - 1) (6*S), exp (-α * s)`
  have hIcc_eq : (∫ s in Set.Icc (0 : ℝ) (6 * S), g1 s) =
      ∫ s in Set.Ioc (S - 1) (6 * S), Real.exp (-α * s) := by
    have hsub : Set.Icc (S - 1) (6 * S) ⊆ Set.Icc (0 : ℝ) (6 * S) :=
      fun s hs => ⟨by linarith [hs.1], hs.2⟩
    have hind : ∀ s ∈ Set.Icc (0 : ℝ) (6 * S),
        g1 s = Set.indicator (Set.Icc (S - 1) (6 * S)) (fun t => Real.exp (-α * t)) s := by
      intro s hs
      unfold g1
      by_cases h : S - 1 ≤ s
      · simp [h, Set.indicator_of_mem (show s ∈ Set.Icc (S - 1) (6 * S) from ⟨h, hs.2⟩)]
      · simp [h, Set.indicator_of_not_mem (show s ∉ Set.Icc (S - 1) (6 * S) from fun hc => h hc.1)]
    rw [setIntegral_congr_fun measurableSet_Icc hind,
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rw [hIcc_eq, ← intervalIntegral.integral_of_le (by linarith : S - 1 ≤ 6 * S)]
  have hderiv : ∀ s ∈ Set.uIcc (S - 1) (6 * S),
      HasDerivAt (fun t => -Real.exp (-α * t) / α) (Real.exp (-α * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t => -α * t) (-α) s := by
      simpa using (hasDerivAt_id s).const_mul (-α)
    have h2 : HasDerivAt (fun t => Real.exp (-α * t)) (Real.exp (-α * s) * (-α)) s :=
      h1.exp
    have h3 : HasDerivAt (fun t => -Real.exp (-α * t) / α) (-(Real.exp (-α * s) * (-α)) / α) s :=
      h2.neg.div_const α
    convert h3 using 1
    field_simp [hα.ne']
  have hcont : IntervalIntegrable (fun s => Real.exp (-α * s)) volume (S - 1) (6 * S) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  have hexp_pos : 0 < Real.exp (-α * (6 * S)) := Real.exp_pos _
  have hsub_eq : -Real.exp (-α * (6 * S)) / α - -Real.exp (-α * (S - 1)) / α =
      (Real.exp (-α * (S - 1)) - Real.exp (-α * (6 * S))) / α := by ring
  rw [hsub_eq]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers
end
