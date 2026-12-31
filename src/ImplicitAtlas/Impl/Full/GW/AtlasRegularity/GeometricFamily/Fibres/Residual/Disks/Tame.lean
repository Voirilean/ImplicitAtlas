import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Leibniz

/-!
# Weak derivatives of a composition `z ↦ F (z, y z)` on a planar domain

The components of `y` have classical derivatives up to order `m - 2` and weak derivatives up to
order `m`.  Each derivative word of `F (z, y z)` of length at most `m` is a finite sum of terms
(a smooth function of `(z, y z)` times a product of derivatives of `y`), with at most one factor
of order above `m - 2`.  This gives weak differentiability and `L²` bounds whose constants do
not depend on `y`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
  (chartWeakDeriv_add chartWeakDeriv_of_contDiffOn)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def partialZ (B : PlaneCoord × (κ → ℝ) → ℝ) (d : Fin 2) : PlaneCoord × (κ → ℝ) → ℝ :=
  fun q => fderiv ℝ B q (planeDir d, 0)

def partialY (B : PlaneCoord × (κ → ℝ) → ℝ) (c : κ) : PlaneCoord × (κ → ℝ) → ℝ :=
  fun q => fderiv ℝ B q (0, Pi.single c 1)

/-- Differentiate one factor of a product of derivative words. -/
def bump (d : Fin 2) : List (κ × List (Fin 2)) → List (List (κ × List (Fin 2)))
  | [] => []
  | f :: fs => ((f.1, d :: f.2) :: fs) :: (bump d fs).map (f :: ·)

/-- The terms of the derivative of a term. -/
def derivTerm (d : Fin 2)
    (t : (PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2))) :
    List ((PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2))) :=
  (partialZ t.1 d, t.2) ::
    ((Finset.univ : Finset κ).toList.map fun c => (partialY t.1 c, (c, [d]) :: t.2)) ++
    (bump d t.2).map fun fs => (t.1, fs)

def terms (F : PlaneCoord × (κ → ℝ) → ℝ) :
    List (Fin 2) → List ((PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2)))
  | [] => [(F, [])]
  | d :: w => (terms F w).flatMap (derivTerm d)

variable (Y : κ → List (Fin 2) → PlaneCoord → ℝ)

def point (z : PlaneCoord) : PlaneCoord × (κ → ℝ) := (z, fun c => Y c [] z)

def prodF (fs : List (κ × List (Fin 2))) (z : PlaneCoord) : ℝ :=
  (fs.map fun f => Y f.1 f.2 z).prod

def dprodF (d : Fin 2) : List (κ × List (Fin 2)) → PlaneCoord → ℝ
  | [], _ => 0
  | f :: fs, z => Y f.1 (d :: f.2) z * prodF Y fs z + Y f.1 f.2 z * dprodF d fs z

def evalT (t : (PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2))) (z : PlaneCoord) : ℝ :=
  t.1 (point Y z) * prodF Y t.2 z

/-- The derivative word `w` of `z ↦ F (z, y z)`. -/
def jet (F : PlaneCoord × (κ → ℝ) → ℝ) (w : List (Fin 2)) (z : PlaneCoord) : ℝ :=
  ((terms F w).map fun t => evalT Y t z).sum

/-- Classical and weak derivatives of the components of `y`. -/
structure Jets (U : Set PlaneCoord) (m : ℕ) (Y : κ → List (Fin 2) → PlaneCoord → ℝ) : Prop where
  c1 : ∀ c w, w.length + 3 ≤ m → ContDiffOn ℝ 1 (Y c w) U
  cd : ∀ c w, w.length + 3 ≤ m → ∀ d, ∀ z ∈ U, fderiv ℝ (Y c w) z (planeDir d) = Y c (d :: w) z
  weak : ∀ c w, w.length + 1 ≤ m → ∀ d,
    chartWeakDeriv U (planeDir d) (Y c w) (Y c (d :: w))

@[simp] lemma jet_nil (F : PlaneCoord × (κ → ℝ) → ℝ) (z : PlaneCoord) :
    jet Y F [] z = F (point Y z) := by
  simp [jet, terms, evalT, prodF]

lemma prodF_cons (f : κ × List (Fin 2)) (fs : List (κ × List (Fin 2))) (z : PlaneCoord) :
    prodF Y (f :: fs) z = Y f.1 f.2 z * prodF Y fs z := by
  simp [prodF]

lemma bump_sum (d : Fin 2) (z : PlaneCoord) : ∀ fs : List (κ × List (Fin 2)),
    ((bump d fs).map fun gs => prodF Y gs z).sum = dprodF Y d fs z
  | [] => by simp [bump, dprodF]
  | f :: fs => by
    have h1 : (((bump d fs).map (f :: ·)).map fun gs => prodF Y gs z) =
        (bump d fs).map fun gs => Y f.1 f.2 z * prodF Y gs z := by
      rw [List.map_map]
      exact List.map_congr_left fun gs _ => prodF_cons Y f gs z
    rw [bump, List.map_cons, List.sum_cons, h1, List.sum_map_mul_left, bump_sum d z fs, dprodF,
      prodF_cons]

lemma chartWeakDeriv_congr {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ} (hf : EqOn f f' U) (hg : EqOn g g' U)
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  have loc : ∀ a b : PlaneCoord → ℝ, EqOn a b U → LocallyIntegrableOn a U volume →
      LocallyIntegrableOn b U volume := by
    intro a b hab ha x hx
    obtain ⟨t, ht, hi⟩ := ha x hx
    refine ⟨t ∩ U, inter_mem ht self_mem_nhdsWithin, ?_⟩
    have hae : a =ᵐ[volume.restrict U] b := (ae_restrict_iff' hU.measurableSet).2
      (Eventually.of_forall fun y hy => hab hy)
    exact (hi.mono_set inter_subset_left).congr_fun_ae
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hae)
  refine ⟨loc _ _ hf h.1, loc _ _ hg h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ x in U, f' x * fderiv ℝ φ x v) = ∫ x in U, f x * fderiv ℝ φ x v :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hf hx]
  have e2 : (∫ x in U, g' x * φ x) = ∫ x in U, g x * φ x :=
    setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hg hx]
  rw [e1, e2]; exact h.2.2 φ hφ

lemma chartWeakDeriv_list_sum {α : Type*} {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    (f g : α → PlaneCoord → ℝ) : ∀ l : List α, (∀ a ∈ l, chartWeakDeriv U v (f a) (g a)) →
    chartWeakDeriv U v (fun x => (l.map fun a => f a x).sum) (fun x => (l.map fun a => g a x).sum)
  | [], _ => by
    have h0 : chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => 0) :=
      ⟨(locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U,
        (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U, fun φ _ => by simp⟩
    simpa using h0
  | a :: l, h => by
    have h1 := chartWeakDeriv_add hU v (h a (List.mem_cons_self _ _))
      (chartWeakDeriv_list_sum hU v f g l fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa using h1

section Weak

variable {Y} {U : Set PlaneCoord} {m : ℕ}

/-- A product of low order factors is `C¹` with the expected derivative. -/
lemma small_prod (hU : IsOpen U) (hj : Jets U m Y) : ∀ fs : List (κ × List (Fin 2)),
    (∀ f ∈ fs, f.2.length + 3 ≤ m) → ContDiffOn ℝ 1 (prodF Y fs) U ∧
      ∀ d, ∀ z ∈ U, fderiv ℝ (prodF Y fs) z (planeDir d) = dprodF Y d fs z
  | [], _ => by
    have e : prodF Y ([] : List (κ × List (Fin 2))) = fun _ => (1 : ℝ) := by
      funext z; simp [prodF]
    rw [e]
    exact ⟨contDiffOn_const, fun d z _ => by simp [dprodF]⟩
  | f :: fs, h => by
    have hf := h f (List.mem_cons_self _ _)
    obtain ⟨ih1, ih2⟩ := small_prod hU hj fs fun g hg => h g (List.mem_cons_of_mem _ hg)
    have e : prodF Y (f :: fs) = fun z => Y f.1 f.2 z * prodF Y fs z := by
      funext z; exact prodF_cons Y f fs z
    rw [e]
    refine ⟨(hj.c1 _ _ hf).mul ih1, fun d z hz => ?_⟩
    have d1 : DifferentiableAt ℝ (Y f.1 f.2) z :=
      ((hj.c1 _ _ hf).contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
    have d2 : DifferentiableAt ℝ (prodF Y fs) z :=
      (ih1.contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
    rw [fderiv_mul d1 d2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [ih2 d z hz, hj.cd _ _ hf d z hz, dprodF]
    ring

/-- The weak product rule for a `C¹` coefficient and a product with at most one high order
factor. -/
lemma weak_prod (hU : IsOpen U) (hj : Jets U m Y) (d : Fin 2) :
    ∀ fs : List (κ × List (Fin 2)), (∀ f ∈ fs, f.2.length + 1 ≤ m) →
    fs.Pairwise (fun a b => a.2.length + 3 ≤ m ∨ b.2.length + 3 ≤ m) →
    ∀ c : PlaneCoord → ℝ, ContDiffOn ℝ 1 c U →
    chartWeakDeriv U (planeDir d) (fun z => c z * prodF Y fs z)
      (fun z => fderiv ℝ c z (planeDir d) * prodF Y fs z + c z * dprodF Y d fs z)
  | [], _, _, c, hc => by
    refine chartWeakDeriv_congr hU ?_ ?_ (chartWeakDeriv_of_contDiffOn hU hc d)
    · intro z _; simp [prodF]
    · intro z _; simp [prodF, dprodF]
  | f :: fs, hle, hpw, c, hc => by
    rw [List.pairwise_cons] at hpw
    have hfm := hle f (List.mem_cons_self _ _)
    have hle' : ∀ g ∈ fs, g.2.length + 1 ≤ m := fun g hg => hle g (List.mem_cons_of_mem _ hg)
    by_cases hf : f.2.length + 3 ≤ m
    · have hY : ContDiffOn ℝ 1 (Y f.1 f.2) U := hj.c1 _ _ hf
      have ih := weak_prod hU hj d fs hle' hpw.2 (fun z => c z * Y f.1 f.2 z) (hc.mul hY)
      refine chartWeakDeriv_congr hU ?_ ?_ ih
      · intro z _; dsimp only; rw [prodF_cons]; ring
      · intro z hz
        have d1 : DifferentiableAt ℝ c z := (hc.contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
        have d2 : DifferentiableAt ℝ (Y f.1 f.2) z :=
          (hY.contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
        dsimp only
        rw [fderiv_mul d1 d2]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [hj.cd _ _ hf d z hz, prodF_cons, dprodF]
        ring
    · have hsm : ∀ g ∈ fs, g.2.length + 3 ≤ m := fun g hg => (hpw.1 g hg).resolve_left hf
      obtain ⟨s1, s2⟩ := small_prod hU hj fs hsm
      have h := chartWeakDeriv_mul_contDiffOn hU (c := fun z => c z * prodF Y fs z) (hc.mul s1)
        (planeDir d) (hj.weak f.1 f.2 hfm d)
      refine chartWeakDeriv_congr hU ?_ ?_ h
      · intro z _; dsimp only; rw [prodF_cons]; ring
      · intro z hz
        have d1 : DifferentiableAt ℝ c z := (hc.contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
        have d2 : DifferentiableAt ℝ (prodF Y fs) z :=
          (s1.contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
        dsimp only
        rw [fderiv_mul d1 d2]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [s2 d z hz, prodF_cons, dprodF]
        ring

lemma point_contDiffOn (hj : Jets U m Y) (hm : 3 ≤ m) : ContDiffOn ℝ 1 (point Y) U :=
  contDiffOn_id.prod (contDiffOn_pi.2 fun c => hj.c1 c [] (by simpa using hm))

/-- The weak derivative of one term is the sum of the terms of its derivative. -/
lemma weak_term (hU : IsOpen U) (hj : Jets U m Y) (hm : 3 ≤ m) (d : Fin 2)
    {O : Set (PlaneCoord × (κ → ℝ))} (hO : IsOpen O) (hy : ∀ z ∈ U, point Y z ∈ O)
    (t : (PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2))) (hB : ContDiffOn ℝ ∞ t.1 O)
    (hle : ∀ f ∈ t.2, f.2.length + 1 ≤ m)
    (hpw : t.2.Pairwise (fun a b => a.2.length + 3 ≤ m ∨ b.2.length + 3 ≤ m)) :
    chartWeakDeriv U (planeDir d) (evalT Y t)
      (fun z => ((derivTerm d t).map fun t' => evalT Y t' z).sum) := by
  have hB1 : ContDiffOn ℝ 1 t.1 O := hB.of_le (by exact_mod_cast le_top)
  have hc : ContDiffOn ℝ 1 (fun z => t.1 (point Y z)) U :=
    hB1.comp (point_contDiffOn hj hm) hy
  have h := weak_prod hU hj d t.2 hle hpw _ hc
  refine chartWeakDeriv_congr hU (fun z _ => rfl) (fun z hz => ?_) h
  have hdY : ∀ c, DifferentiableAt ℝ (Y c []) z := fun c =>
    ((hj.c1 c [] (by simpa using hm)).contDiffAt (hU.mem_nhds hz)).differentiableAt le_rfl
  have hP : HasFDerivAt (point Y) ((ContinuousLinearMap.id ℝ PlaneCoord).prod
      (ContinuousLinearMap.pi fun c => fderiv ℝ (Y c []) z)) z :=
    (hasFDerivAt_id z).prod (hasFDerivAt_pi.2 fun c => (hdY c).hasFDerivAt)
  have hBd : DifferentiableAt ℝ t.1 (point Y z) :=
    (hB1.contDiffAt (hO.mem_nhds (hy z hz))).differentiableAt le_rfl
  have hcd : fderiv ℝ (fun z => t.1 (point Y z)) z (planeDir d) =
      partialZ t.1 d (point Y z) + ∑ c, partialY t.1 c (point Y z) * Y c [d] z := by
    have hcomp : HasFDerivAt (fun z => t.1 (point Y z)) ((fderiv ℝ t.1 (point Y z)).comp
        ((ContinuousLinearMap.id ℝ PlaneCoord).prod
          (ContinuousLinearMap.pi fun c => fderiv ℝ (Y c []) z))) z :=
      hBd.hasFDerivAt.comp z hP
    rw [hcomp.fderiv]
    have hv : ((ContinuousLinearMap.id ℝ PlaneCoord).prod
          (ContinuousLinearMap.pi fun c => fderiv ℝ (Y c []) z)) (planeDir d) =
        (planeDir d, (0 : κ → ℝ)) + ∑ c, Y c [d] z • ((0 : PlaneCoord), (Pi.single c 1 : κ → ℝ)) := by
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [Prod.fst_sum]
      · have h2 := hj.cd c [] (by simpa using hm) d z hz
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, h2]
    rw [ContinuousLinearMap.comp_apply, hv, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [_root_.map_smul, smul_eq_mul, mul_comm]
    rfl
  have hmid : (((Finset.univ : Finset κ).toList.map fun c =>
      (partialY t.1 c, (c, [d]) :: t.2)).map fun t' => evalT Y t' z).sum =
      (∑ c, partialY t.1 c (point Y z) * Y c [d] z) * prodF Y t.2 z := by
    have htl : ∀ f : κ → ℝ, ((Finset.univ : Finset κ).toList.map f).sum = ∑ c, f c := fun f => by
      rw [← List.sum_toFinset f (Finset.univ : Finset κ).nodup_toList, Finset.toList_toFinset]
    rw [List.map_map, htl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.comp, evalT, prodF_cons]
    ring
  have hlast : (((bump d t.2).map fun fs => (t.1, fs)).map fun t' => evalT Y t' z).sum =
      t.1 (point Y z) * dprodF Y d t.2 z := by
    rw [List.map_map, ← bump_sum Y d z, ← List.sum_map_mul_left]
    rfl
  dsimp only
  rw [derivTerm, List.cons_append, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    hmid, hlast, hcd]
  simp only [evalT]
  ring

end Weak

/-! ### Invariants of the terms -/

/-- `B` vanishes to order `r ≤ 2` along `y = 0`, over `Z`. -/
def Van (Z : Set PlaneCoord) : ℕ → (PlaneCoord × (κ → ℝ) → ℝ) → Prop
  | 0, _ => True
  | 1, B => ∀ z ∈ Z, B (z, 0) = 0
  | _ + 2, B => ∀ z ∈ Z, B (z, 0) = 0 ∧ fderiv ℝ B (z, 0) = 0

variable {O : Set (PlaneCoord × (κ → ℝ))} {Z : Set PlaneCoord}

lemma contDiffOn_dir (hO : IsOpen O) {B : PlaneCoord × (κ → ℝ) → ℝ} (hB : ContDiffOn ℝ ∞ B O)
    (v : PlaneCoord × (κ → ℝ)) : ContDiffOn ℝ ∞ (fun q => fderiv ℝ B q v) O :=
  (hB.fderiv_of_isOpen hO (by exact le_rfl)).clm_apply contDiffOn_const

private lemma fderiv_zero_section (hZ : IsOpen Z) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : PlaneCoord × (κ → ℝ) → E} {z : PlaneCoord} (hz : z ∈ Z)
    (hg : DifferentiableAt ℝ g (z, 0)) (h0 : ∀ z ∈ Z, g (z, 0) = 0) (v : PlaneCoord) :
    fderiv ℝ g (z, 0) (v, 0) = 0 := by
  have h1 : HasFDerivAt (fun x : PlaneCoord => g (x, 0))
      ((fderiv ℝ g (z, 0)).comp (ContinuousLinearMap.inl ℝ PlaneCoord (κ → ℝ))) z := by
    have h2 : HasFDerivAt (fun x : PlaneCoord => (x, (0 : κ → ℝ)))
        (ContinuousLinearMap.inl ℝ PlaneCoord (κ → ℝ)) z :=
      (hasFDerivAt_id z).prod (hasFDerivAt_const 0 z)
    exact hg.hasFDerivAt.comp z h2
  have h3 : HasFDerivAt (fun x : PlaneCoord => g (x, 0)) (0 : PlaneCoord →L[ℝ] E) z := by
    refine (hasFDerivAt_const (0 : E) z).congr_of_eventuallyEq ?_
    filter_upwards [hZ.mem_nhds hz] with x hx using h0 x hx
  have h4 := DFunLike.congr_fun (h1.unique h3) v
  simpa using h4

lemma van_partialY (B : PlaneCoord × (κ → ℝ) → ℝ) (c : κ) :
    ∀ r, r ≤ 2 → Van Z r B → Van Z (r - 1) (partialY B c)
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | 2, _, h => fun z hz => by
    have h2 := (h z hz).2
    simp [partialY, h2]

lemma van_partialZ (hO : IsOpen O) (hZ : IsOpen Z) (hZO : ∀ z ∈ Z, (z, (0 : κ → ℝ)) ∈ O)
    {B : PlaneCoord × (κ → ℝ) → ℝ} (hB : ContDiffOn ℝ ∞ B O) (d : Fin 2) :
    ∀ r, r ≤ 2 → Van Z r B → Van Z r (partialZ B d)
  | 0, _, _ => trivial
  | 1, _, h => fun z hz =>
    fderiv_zero_section hZ hz ((hB.contDiffAt (hO.mem_nhds (hZO z hz))).differentiableAt
      (by exact_mod_cast le_top)) h _
  | 2, _, h => fun z hz => by
    refine ⟨by simp [partialZ, (h z hz).2], ?_⟩
    have hBat : ∀ q ∈ O, HasFDerivAt B (fderiv ℝ B q) q := fun q hq =>
      ((hB.contDiffAt (hO.mem_nhds hq)).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ B) O := hB.fderiv_of_isOpen hO (by exact le_rfl)
    have hDd : DifferentiableAt ℝ (fderiv ℝ B) (z, 0) :=
      (hD.contDiffAt (hO.mem_nhds (hZO z hz))).differentiableAt (by exact_mod_cast le_top)
    have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ B) (z, 0) v w = fderiv ℝ (fderiv ℝ B) (z, 0) w v :=
      second_derivative_symmetric_of_eventually
        (by filter_upwards [hO.mem_nhds (hZO z hz)] with q hq using hBat q hq) hDd.hasFDerivAt
    have hP : HasFDerivAt (partialZ B d)
        ((ContinuousLinearMap.apply ℝ ℝ ((planeDir d, 0) : PlaneCoord × (κ → ℝ))).comp
          (fderiv ℝ (fderiv ℝ B) (z, 0))) (z, 0) :=
      (ContinuousLinearMap.apply ℝ ℝ ((planeDir d, 0) : PlaneCoord × (κ → ℝ))).hasFDerivAt.comp
        (z, 0) hDd.hasFDerivAt
    rw [hP.fderiv]
    refine ContinuousLinearMap.ext fun η => ?_
    show fderiv ℝ (fderiv ℝ B) (z, 0) η (planeDir d, 0) = 0
    rw [hsymm]
    have h0 := fderiv_zero_section hZ hz hDd (fun x hx => (h x hx).2) (planeDir d)
    rw [h0]; rfl

lemma bump_spec (d : Fin 2) : ∀ (fs gs : List (κ × List (Fin 2))), gs ∈ bump d fs →
    gs.length = fs.length ∧ ((∀ f ∈ fs, 1 ≤ f.2.length) → ∀ g ∈ gs, 1 ≤ g.2.length) ∧
      (gs.map fun g => g.2.length).sum = (fs.map fun f => f.2.length).sum + 1
  | [], gs, h => by simp [bump] at h
  | f :: fs, gs, h => by
    rw [bump, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨rfl, fun h1 g hg => ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · simp
        · exact h1 g (List.mem_cons_of_mem _ hg)
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2, h3⟩ := bump_spec d fs a ha
      refine ⟨by simp [h1], fun h4 g hg => ?_, ?_⟩
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact h4 _ (List.mem_cons_self _ _)
        · exact h2 (fun f hf => h4 f (List.mem_cons_of_mem _ hf)) g hg
      · simp only [List.map_cons, List.sum_cons, h3]; omega

lemma terms_spec (hO : IsOpen O) (hZ : IsOpen Z) (hZO : ∀ z ∈ Z, (z, (0 : κ → ℝ)) ∈ O)
    {F : PlaneCoord × (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F O) {r : ℕ} (hr : r ≤ 2)
    (hVan : Van Z r F) : ∀ w, ∀ t ∈ terms F w, ContDiffOn ℝ ∞ t.1 O ∧
      (∀ f ∈ t.2, 1 ≤ f.2.length) ∧ (t.2.map fun f => f.2.length).sum ≤ w.length ∧
      Van Z (r - t.2.length) t.1
  | [], t, ht => by
    simp only [terms, List.mem_singleton] at ht
    subst ht
    exact ⟨hF, by simp, by simp, by simpa using hVan⟩
  | d :: w, t', ht' => by
    rw [terms, List.mem_flatMap] at ht'
    obtain ⟨t, ht, ht'⟩ := ht'
    obtain ⟨hB, h1, hs, hv⟩ := terms_spec hO hZ hZO hF hr hVan w t ht
    have hrt : r - t.2.length ≤ 2 := le_trans (Nat.sub_le _ _) hr
    rw [derivTerm, List.cons_append, List.mem_cons, List.mem_append] at ht'
    rcases ht' with rfl | ht' | ht'
    · exact ⟨contDiffOn_dir hO hB _, h1, le_trans hs (by simp),
        van_partialZ hO hZ hZO hB d _ hrt hv⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 ht'
      refine ⟨contDiffOn_dir hO hB _, fun f hf => ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hf with rfl | hf
        · simp
        · exact h1 f hf
      · simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]; omega
      · have h2 := van_partialY t.1 c _ hrt hv
        have e : r - ((c, [d]) :: t.2).length = r - t.2.length - 1 := by
          simp only [List.length_cons]; omega
        rw [e]; exact h2
    · obtain ⟨fs, hfs, rfl⟩ := List.mem_map.1 ht'
      obtain ⟨b1, b2, b3⟩ := bump_spec d t.2 fs hfs
      refine ⟨hB, b2 h1, ?_, ?_⟩
      · simp only [b3, List.length_cons]; omega
      · simp only [b1]; exact hv

lemma pairwise_of_sum {m k S : ℕ} (h : S + 2 * k < 2 * m + 2) :
    ∀ fs : List (κ × List (Fin 2)), (fs.map fun f => f.2.length).sum ≤ S →
      fs.Pairwise (fun a b => a.2.length + k ≤ m ∨ b.2.length + k ≤ m)
  | [], _ => List.Pairwise.nil
  | f :: fs, hs => by
    simp only [List.map_cons, List.sum_cons] at hs
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, pairwise_of_sum h fs (by omega)⟩
    have hb' : b.2.length ≤ (fs.map fun f => f.2.length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    omega

lemma length_le_of_sum {S : ℕ} {fs : List (κ × List (Fin 2))}
    (hs : (fs.map fun f => f.2.length).sum ≤ S) : ∀ f ∈ fs, f.2.length ≤ S := fun f hf =>
  le_trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨f, hf, rfl⟩)) hs

/-- The words of `terms` are weak derivatives of each other. -/
theorem jet_weak {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ} (hj : Jets U m Y) (hm : 4 ≤ m)
    (hO : IsOpen O) (hy : ∀ z ∈ U, point Y z ∈ O) {F : PlaneCoord × (κ → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F O) (d : Fin 2) (w : List (Fin 2)) (hw : w.length + 1 ≤ m) :
    chartWeakDeriv U (planeDir d) (jet Y F w) (jet Y F (d :: w)) := by
  have hspec := terms_spec (Z := ∅) (r := 0) hO isOpen_empty (by simp) hF (by omega) trivial w
  have h := chartWeakDeriv_list_sum hU (planeDir d) (fun t => evalT Y t)
    (fun t z => ((derivTerm d t).map fun t' => evalT Y t' z).sum) (terms F w) (fun t ht => by
      obtain ⟨hB, -, hs, -⟩ := hspec t ht
      refine weak_term hU hj (by omega) d hO hy t hB (fun f hf => ?_) ?_
      · have := length_le_of_sum hs f hf; omega
      · exact pairwise_of_sum (S := m - 1) (by omega) t.2 (by omega))
  refine chartWeakDeriv_congr hU (fun z _ => rfl) (fun z _ => ?_) h
  show _ = jet Y F (d :: w) z
  have e : ∀ l : List ((PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2))),
      (l.map fun t => ((derivTerm d t).map fun t' => evalT Y t' z).sum).sum =
        ((l.flatMap (derivTerm d)).map fun t' => evalT Y t' z).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih]
  exact e (terms F w)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
