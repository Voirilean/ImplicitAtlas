import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Tame
import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
# `L²` bounds for the derivative words of a composition, and packaging as `CompactSq`
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily (disk CompactSq)

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {Y : κ → List (Fin 2) → PlaneCoord → ℝ} {U D : Set PlaneCoord} {m : ℕ} {M : ℝ}
variable {O : Set (PlaneCoord × (κ → ℝ))} {Z : Set PlaneCoord}

/-- Uniform bounds for the components of `y` on `D`. -/
structure Bounds (D : Set PlaneCoord) (m : ℕ) (M : ℝ)
    (Y : κ → List (Fin 2) → PlaneCoord → ℝ) : Prop where
  sup : ∀ c w, w.length + 2 ≤ m → ∀ z ∈ D, |Y c w z| ≤ M
  int : ∀ c w, w.length ≤ m → IntegrableOn (fun z => Y c w z ^ 2) D volume
  l2 : ∀ c w, w.length ≤ m → (∫ z in D, Y c w z ^ 2) ≤ M ^ 2

lemma jets_aesm (hU : IsOpen U) (hj : Jets U m Y) (hm : 3 ≤ m) (hDU : D ⊆ U) (c : κ)
    (w : List (Fin 2)) (hw : w.length ≤ m) : AEStronglyMeasurable (Y c w) (volume.restrict D) := by
  have h : AEStronglyMeasurable (Y c w) (volume.restrict U) := by
    cases w with
    | nil => exact (hj.c1 c [] (by simpa using hm)).continuousOn.aestronglyMeasurable hU.measurableSet
    | cons d w => exact (hj.weak c w (by simpa using hw) d).2.1.aestronglyMeasurable
  exact h.mono_measure (Measure.restrict_mono hDU le_rfl)

lemma prodF_aesm (hU : IsOpen U) (hj : Jets U m Y) (hm : 3 ≤ m) (hDU : D ⊆ U) :
    ∀ fs : List (κ × List (Fin 2)), (∀ f ∈ fs, f.2.length ≤ m) →
      AEStronglyMeasurable (prodF Y fs) (volume.restrict D)
  | [], _ => by
    have e : prodF Y ([] : List (κ × List (Fin 2))) = fun _ => (1 : ℝ) := by
      funext z; simp [prodF]
    rw [e]; exact aestronglyMeasurable_const
  | f :: fs, h => by
    have e : prodF Y (f :: fs) = fun z => Y f.1 f.2 z * prodF Y fs z := by
      funext z; exact prodF_cons Y f fs z
    rw [e]
    exact (jets_aesm hU hj hm hDU _ _ (h f (List.mem_cons_self _ _))).mul
      (prodF_aesm hU hj hm hDU fs fun g hg => h g (List.mem_cons_of_mem _ hg))

lemma abs_prodF_le (hb : Bounds D m M Y) (hM : 0 ≤ M) :
    ∀ fs : List (κ × List (Fin 2)), (∀ f ∈ fs, f.2.length + 2 ≤ m) →
      ∀ z ∈ D, |prodF Y fs z| ≤ M ^ fs.length
  | [], _, z, _ => by simp [prodF]
  | f :: fs, h, z, hz => by
    rw [prodF_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hb.sup _ _ (h f (List.mem_cons_self _ _)) z hz)
      (abs_prodF_le hb hM fs (fun g hg => h g (List.mem_cons_of_mem _ hg)) z hz) (abs_nonneg _) hM

/-- Domination on `D` by a constant multiple of an integrable function. -/
lemma integrableOn_dom (hDm : MeasurableSet D) {a g : PlaneCoord → ℝ} {c : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict D)) (ha0 : ∀ z, 0 ≤ a z)
    (hg : IntegrableOn g D volume) (h : ∀ z ∈ D, a z ≤ c * g z) :
    IntegrableOn a D volume ∧ (∫ z in D, a z) ≤ c * ∫ z in D, g z := by
  have hae : ∀ᵐ z ∂(volume.restrict D), a z ≤ c * g z :=
    (ae_restrict_iff' hDm).2 (Eventually.of_forall h)
  have hi : IntegrableOn a D volume := by
    refine Integrable.mono' (hg.const_mul c) ha ?_
    filter_upwards [hae] with z hz
    rwa [Real.norm_of_nonneg (ha0 z)]
  refine ⟨hi, ?_⟩
  rw [← integral_mul_left]
  exact integral_mono_ae hi (hg.const_mul c) hae

/-- A product with at most one factor of high order is square integrable. -/
lemma prod_L2 (hU : IsOpen U) (hj : Jets U m Y) (hm : 3 ≤ m) (hDm : MeasurableSet D)
    (hDU : D ⊆ U) (hfin : volume D < ⊤) (hb : Bounds D m M Y) (hM : 0 ≤ M) :
    ∀ fs : List (κ × List (Fin 2)), (∀ f ∈ fs, f.2.length ≤ m) →
    fs.Pairwise (fun a b => a.2.length + 2 ≤ m ∨ b.2.length + 2 ≤ m) →
    IntegrableOn (fun z => prodF Y fs z ^ 2) D volume ∧
      (∫ z in D, prodF Y fs z ^ 2) ≤ (1 + (volume D).toReal) * M ^ (2 * fs.length)
  | [], _, _ => by
    have e : (fun z => prodF Y ([] : List (κ × List (Fin 2))) z ^ 2) = fun _ => (1 : ℝ) := by
      funext z; simp [prodF]
    rw [e]
    refine ⟨integrableOn_const.2 (Or.inr hfin), ?_⟩
    rw [setIntegral_const]
    simp
  | f :: fs, hle, hpw => by
    rw [List.pairwise_cons] at hpw
    have hV : (0 : ℝ) ≤ (volume D).toReal := ENNReal.toReal_nonneg
    have hle' : ∀ g ∈ fs, g.2.length ≤ m := fun g hg => hle g (List.mem_cons_of_mem _ hg)
    have hfm := hle f (List.mem_cons_self _ _)
    have hae : AEStronglyMeasurable (fun z => prodF Y (f :: fs) z ^ 2) (volume.restrict D) :=
      (prodF_aesm hU hj hm hDU _ hle).pow 2
    have hpow : M ^ (2 * (f :: fs).length) = M ^ 2 * M ^ (2 * fs.length) := by
      rw [← pow_add]; congr 1; simp only [List.length_cons]; ring
    by_cases hf : f.2.length + 2 ≤ m
    · obtain ⟨i1, i2⟩ := prod_L2 hU hj hm hDm hDU hfin hb hM fs hle' hpw.2
      have h := integrableOn_dom hDm (c := M ^ 2) hae (fun z => sq_nonneg _) i1 (fun z hz => by
        rw [prodF_cons, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left (abs_nonneg _) (hb.sup _ _ hf z hz) 2)
      refine ⟨h.1, le_trans h.2 ?_⟩
      rw [hpow]
      calc M ^ 2 * ∫ z in D, prodF Y fs z ^ 2
          ≤ M ^ 2 * ((1 + (volume D).toReal) * M ^ (2 * fs.length)) :=
            mul_le_mul_of_nonneg_left i2 (sq_nonneg _)
        _ = _ := by ring
    · have hsm : ∀ g ∈ fs, g.2.length + 2 ≤ m := fun g hg => (hpw.1 g hg).resolve_left hf
      have h := integrableOn_dom hDm (c := M ^ (2 * fs.length)) hae (fun z => sq_nonneg _)
        (hb.int f.1 f.2 hfm) (fun z hz => by
          rw [prodF_cons, mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs, mul_comm 2, pow_mul]
          exact pow_le_pow_left (abs_nonneg _) (abs_prodF_le hb hM fs hsm z hz) 2)
      refine ⟨h.1, le_trans h.2 ?_⟩
      rw [hpow]
      have h1 : M ^ (2 * fs.length) * ∫ z in D, Y f.1 f.2 z ^ 2 ≤ M ^ (2 * fs.length) * M ^ 2 :=
        mul_le_mul_of_nonneg_left (hb.l2 _ _ hfm) (pow_nonneg hM _)
      refine le_trans h1 ?_
      have h2 : (0 : ℝ) ≤ (volume D).toReal * (M ^ 2 * M ^ (2 * fs.length)) :=
        mul_nonneg hV (mul_nonneg (sq_nonneg _) (pow_nonneg hM _))
      nlinarith

/-- A bounded factor times a square integrable factor. -/
lemma mul_L2 (hDm : MeasurableSet D) (a c : PlaneCoord → ℝ) (b S : ℝ)
    (ha : AEStronglyMeasurable a (volume.restrict D))
    (hc : AEStronglyMeasurable c (volume.restrict D)) (hbd : ∀ z ∈ D, |a z| ≤ b)
    (hint : IntegrableOn (fun z => c z ^ 2) D volume) (hS : (∫ z in D, c z ^ 2) ≤ S) :
    AEStronglyMeasurable (fun z => a z * c z) (volume.restrict D) ∧
    IntegrableOn (fun z => (a z * c z) ^ 2) D volume ∧
      (∫ z in D, (a z * c z) ^ 2) ≤ b ^ 2 * S := by
  have hae : AEStronglyMeasurable (fun z => a z * c z) (volume.restrict D) := ha.mul hc
  have hae2 : AEStronglyMeasurable (fun z => (a z * c z) ^ 2) (volume.restrict D) := by
    simp only [sq]; exact hae.mul hae
  have hsq : ∀ z ∈ D, (a z * c z) ^ 2 ≤ b ^ 2 * c z ^ 2 := by
    intro z hz
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (c z))
    have h1 : |a z| ^ 2 ≤ b ^ 2 := pow_le_pow_left (abs_nonneg _) (hbd z hz) 2
    rwa [sq_abs] at h1
  have h := integrableOn_dom hDm (a := fun z => (a z * c z) ^ 2) (g := fun z => c z ^ 2)
    (c := b ^ 2) hae2 (fun z => sq_nonneg (a z * c z)) hint hsq
  exact ⟨hae, h.1, le_trans h.2 (mul_le_mul_of_nonneg_left hS (sq_nonneg b))⟩

lemma term_L2 (hU : IsOpen U) (hj : Jets U m Y) (hm : 3 ≤ m) (hDm : MeasurableSet D)
    (hDU : D ⊆ U) (hfin : volume D < ⊤) (hb : Bounds D m M Y) (hM : 0 ≤ M)
    (B : PlaneCoord × (κ → ℝ) → ℝ) (fs : List (κ × List (Fin 2)))
    (hle : ∀ f ∈ fs, f.2.length ≤ m)
    (hpw : fs.Pairwise (fun a b => a.2.length + 2 ≤ m ∨ b.2.length + 2 ≤ m))
    (hmeas : AEStronglyMeasurable (fun z => B (point Y z)) (volume.restrict D))
    (b : ℝ) (hbd : ∀ z ∈ D, |B (point Y z)| ≤ b) :
    AEStronglyMeasurable (fun z => B (point Y z) * prodF Y fs z) (volume.restrict D) ∧
    IntegrableOn (fun z => (B (point Y z) * prodF Y fs z) ^ 2) D volume ∧
      (∫ z in D, (B (point Y z) * prodF Y fs z) ^ 2) ≤
        b ^ 2 * ((1 + (volume D).toReal) * M ^ (2 * fs.length)) := by
  have h := prod_L2 hU hj hm hDm hDU hfin hb hM fs hle hpw
  exact mul_L2 hDm (fun z => B (point Y z)) (prodF Y fs) b _ hmeas
    (prodF_aesm hU hj hm hDU fs hle) hbd h.1 h.2

lemma sum_L2 {α X : Type*} [MeasurableSpace X] (μ : Measure X) (h : α → X → ℝ) (β : ℝ)
    (hβ : 0 ≤ β) : ∀ l : List α, (∀ a ∈ l, AEStronglyMeasurable (h a) μ ∧
      Integrable (fun x => h a x ^ 2) μ ∧ (∫ x, h a x ^ 2 ∂μ) ≤ β) →
    AEStronglyMeasurable (fun x => (l.map fun a => h a x).sum) μ ∧
      Integrable (fun x => (l.map fun a => h a x).sum ^ 2) μ ∧
      (∫ x, (l.map fun a => h a x).sum ^ 2 ∂μ) ≤ 4 ^ l.length * β
  | [], _ => by
    simp only [List.map_nil, List.sum_nil, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, List.length_nil, pow_zero, one_mul]
    exact ⟨aestronglyMeasurable_const, integrable_zero _ _ _, hβ⟩
  | a :: l, H => by
    obtain ⟨a1, a2, a3⟩ := H a (List.mem_cons_self _ _)
    obtain ⟨s1, s2, s3⟩ := sum_L2 μ h β hβ l fun b hb => H b (List.mem_cons_of_mem _ hb)
    have e : (fun x => ((a :: l).map fun a => h a x).sum) =
        fun x => h a x + (l.map fun a => h a x).sum := by
      funext x; simp
    have e2 : (fun x => ((a :: l).map fun a => h a x).sum ^ 2) =
        fun x => (h a x + (l.map fun a => h a x).sum) ^ 2 := by
      funext x; simp
    rw [e, e2]
    have m1 := a1.add s1
    have hg : Integrable (fun x => 2 * h a x ^ 2 + 2 * (l.map fun a => h a x).sum ^ 2) μ :=
      (a2.const_mul 2).add (s2.const_mul 2)
    have hle : ∀ x, (h a x + (l.map fun a => h a x).sum) ^ 2 ≤
        2 * h a x ^ 2 + 2 * (l.map fun a => h a x).sum ^ 2 := fun x => by
      nlinarith [sq_nonneg (h a x - (l.map fun a => h a x).sum)]
    have hi : Integrable (fun x => (h a x + (l.map fun a => h a x).sum) ^ 2) μ :=
      Integrable.mono' hg (m1.pow 2) (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
    refine ⟨m1, hi, le_trans (integral_mono hi hg hle) ?_⟩
    rw [integral_add (a2.const_mul 2) (s2.const_mul 2), integral_mul_left, integral_mul_left,
      List.length_cons, pow_succ]
    have h4 : (1 : ℝ) ≤ 4 ^ l.length := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h4 hβ]

lemma exists_uniform {α : Type*} (P : α → ℝ → Prop) (mono : ∀ a C C', C ≤ C' → P a C → P a C') :
    ∀ l : List α, (∀ a ∈ l, ∃ C, P a C) → ∃ C, 0 ≤ C ∧ ∀ a ∈ l, P a C
  | [], _ => ⟨0, le_rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨C1, h1⟩ := h a (List.mem_cons_self _ _)
    obtain ⟨C2, h2, h3⟩ :=
      exists_uniform P mono l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max C1 C2, le_trans h2 (le_max_right _ _), fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact mono _ _ _ (le_max_left _ _) h1
    · exact mono _ _ _ (le_max_right _ _) (h3 b hb)

lemma term_meas (hU : IsOpen U) (hj : Jets U m Y) (hm : 3 ≤ m) (hDU : D ⊆ U)
    (hy : ∀ z ∈ U, point Y z ∈ O) {B : PlaneCoord × (κ → ℝ) → ℝ} (hB : ContDiffOn ℝ ∞ B O) :
    AEStronglyMeasurable (fun z => B (point Y z)) (volume.restrict D) :=
  ((hB.continuousOn.comp (point_contDiffOn hj hm).continuousOn hy).aestronglyMeasurable
    hU.measurableSet).mono_measure (Measure.restrict_mono hDU le_rfl)

/-- Square integrability of every derivative word up to order `m`. -/
theorem jet_integrable (hU : IsOpen U) (hj : Jets U m Y) (hm : 4 ≤ m) (hDm : MeasurableSet D)
    (hDU : D ⊆ U) (hfin : volume D < ⊤) (hb : Bounds D m M Y) (hM : 0 ≤ M) (hO : IsOpen O)
    (hy : ∀ z ∈ U, point Y z ∈ O) {F : PlaneCoord × (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F O)
    {K : Set (PlaneCoord × (κ → ℝ))} (hK : IsCompact K) (hKO : K ⊆ O)
    (hyK : ∀ z ∈ D, point Y z ∈ K) (w : List (Fin 2)) (hw : w.length ≤ m) :
    IntegrableOn (fun z => jet Y F w z ^ 2) D volume := by
  have H : ∀ t ∈ terms F w, AEStronglyMeasurable (evalT Y t) (volume.restrict D) ∧
      IntegrableOn (fun z => evalT Y t z ^ 2) D volume := by
    intro t ht
    obtain ⟨hB, -, hs, -⟩ := terms_spec (Z := ∅) (r := 0) hO isOpen_empty (by simp) hF
      (by omega) trivial w t ht
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hB.continuousOn.mono hKO)
    have h := term_L2 hU hj (by omega) hDm hDU hfin hb hM t.1 t.2
      (fun f hf => le_trans (length_le_of_sum hs f hf) hw)
      (pairwise_of_sum (S := m) (by omega) t.2 (le_trans hs hw))
      (term_meas hU hj (by omega) hDU hy hB) C (fun z hz => by
        rw [← Real.norm_eq_abs]; exact hC _ (hyK z hz))
    exact ⟨h.1, h.2.1⟩
  have hnn : ∀ x ∈ (terms F w).map (fun t => ∫ z in D, evalT Y t z ^ 2), (0 : ℝ) ≤ x := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact integral_nonneg fun z => sq_nonneg _
  exact (sum_L2 (volume.restrict D) (fun t => evalT Y t)
    ((terms F w).map fun t => ∫ z in D, evalT Y t z ^ 2).sum (List.sum_nonneg hnn) (terms F w)
    fun t ht => ⟨(H t ht).1, (H t ht).2, List.single_le_sum hnn _ (List.mem_map.2 ⟨t, ht, rfl⟩)⟩).2.1

/-- A smooth function vanishing along `y = 0` is `O(‖y‖)` near the unit disk. -/
lemma van_bound_one (hO : IsOpen O) {B : PlaneCoord × (κ → ℝ) → ℝ} (hB : ContDiffOn ℝ ∞ B O)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKO : closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ ⊆ O)
    (hKZ : closedBall (0 : PlaneCoord) 1 ⊆ Z) (hv : ∀ z ∈ Z, B (z, 0) = 0) :
    ∃ C, ∀ q ∈ closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ,
      |B q| ≤ C * ‖q.2‖ := by
  set K := closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ with hKdef
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKc : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hBd : ∀ x ∈ K, DifferentiableAt ℝ B x := fun x hx =>
    (hB.contDiffAt (hO.mem_nhds (hKO hx))).differentiableAt (by exact_mod_cast le_top)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ B) O := hB.fderiv_of_isOpen hO (by exact le_rfl)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hD.continuousOn.mono hKO)
  refine ⟨C, fun q hq => ?_⟩
  have h0 : (q.1, (0 : κ → ℝ)) ∈ K := ⟨hq.1, mem_closedBall_self hρ⟩
  have hn : ‖q - (q.1, (0 : κ → ℝ))‖ = ‖q.2‖ := by
    have e : q - (q.1, (0 : κ → ℝ)) = (0, q.2) := Prod.ext (by simp) (by simp)
    rw [e, Prod.norm_def]; simp
  have h := hKc.norm_image_sub_le_of_norm_fderiv_le hBd hC h0 hq
  rw [hv q.1 (hKZ hq.1), sub_zero, Real.norm_eq_abs, hn] at h
  exact h

/-- A smooth function vanishing to order `r` along `y = 0` is `O(‖y‖ ^ r)` near the unit
disk. -/
lemma van_bound (hO : IsOpen O) {B : PlaneCoord × (κ → ℝ) → ℝ} (hB : ContDiffOn ℝ ∞ B O)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKO : closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ ⊆ O)
    (hKZ : closedBall (0 : PlaneCoord) 1 ⊆ Z) {r : ℕ} (hr : r ≤ 2) (hv : Van Z r B) :
    ∃ C, ∀ q ∈ closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ,
      |B q| ≤ C * ‖q.2‖ ^ r := by
  match r, hr, hv with
  | 0, _, _ =>
    have hK : IsCompact (closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hB.continuousOn.mono hKO)
    exact ⟨C, fun q hq => by simpa using hC q hq⟩
  | 1, _, hv =>
    obtain ⟨C, hC⟩ := van_bound_one hO hB hρ hKO hKZ hv
    exact ⟨C, fun q hq => by simpa using hC q hq⟩
  | 2, _, hv =>
    have H : ∀ c : κ, ∃ C, ∀ x ∈ closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ,
        |partialY B c x| ≤ C * ‖x.2‖ := fun c =>
      van_bound_one hO (contDiffOn_dir hO hB _) hρ hKO hKZ
        (van_partialY (Z := Z) B c 2 le_rfl hv)
    choose C hC using H
    refine ⟨∑ c, max (C c) 0, fun q hq => ?_⟩
    have hq2 : ‖q.2‖ ≤ ρ := mem_closedBall_zero_iff.1 hq.2
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
        (q.1, t • q.2) ∈ closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ ∧
          ‖t • q.2‖ ≤ ‖q.2‖ := by
      intro t ht
      have h1 : ‖t • q.2‖ ≤ ‖q.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      exact ⟨⟨hq.1, mem_closedBall_zero_iff.2 (le_trans h1 hq2)⟩, h1⟩
    have hdir : ((0 : PlaneCoord), q.2) =
        ∑ c, q.2 c • ((0 : PlaneCoord), (Pi.single c 1 : κ → ℝ)) := by
      refine Prod.ext ?_ (funext fun c => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => B (q.1, t • q.2))
        (∑ c, q.2 c * partialY B c (q.1, t • q.2)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => (q.1, t • q.2)) ((0 : PlaneCoord), q.2) t := by
        have h2 := (hasDerivAt_id t).smul_const q.2
        rw [one_smul] at h2
        exact (hasDerivAt_const t q.1).prod h2
      have hBt : DifferentiableAt ℝ B (q.1, t • q.2) :=
        (hB.contDiffAt (hO.mem_nhds (hKO (hmem t ht).1))).differentiableAt
          (by exact_mod_cast le_top)
      have h3 := hBt.hasFDerivAt.comp_hasDerivAt t h1
      have e : fderiv ℝ B (q.1, t • q.2) ((0 : PlaneCoord), q.2) =
          ∑ c, q.2 c * partialY B c (q.1, t • q.2) := by
        conv_lhs => rw [hdir]
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [_root_.map_smul, smul_eq_mul]
        rfl
      rw [e] at h3
      exact h3
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (fun t : ℝ => B (q.1, t • q.2)) t‖ ≤
        (∑ c, max (C c) 0) * ‖q.2‖ ^ 2 := by
      intro t ht
      rw [(hd t ht).deriv, Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_mul, Real.norm_eq_abs (partialY B c (q.1, t • q.2)), sq,
        show max (C c) 0 * (‖q.2‖ * ‖q.2‖) = ‖q.2‖ * (max (C c) 0 * ‖q.2‖) by ring]
      refine mul_le_mul (norm_le_pi_norm q.2 c) ?_ (abs_nonneg _) (norm_nonneg _)
      exact le_trans (hC c _ (hmem t ht).1)
        (mul_le_mul (le_max_left _ _) (hmem t ht).2 (norm_nonneg _) (le_max_right _ _))
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := fun t : ℝ => B (q.1, t • q.2)) (fun t ht => (hd t ht).differentiableAt) hbd
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have h00 : B (q.1, (0 : ℝ) • q.2) = 0 := by
      have e0 : (0 : ℝ) • q.2 = (0 : κ → ℝ) := funext fun c => by simp
      rw [e0]; exact (hv q.1 (hKZ hq.1)).1
    have h11 : B (q.1, (1 : ℝ) • q.2) = B q := by
      have e1 : (1 : ℝ) • q.2 = q.2 := funext fun c => by simp
      rw [e1]
    dsimp only at h
    rw [h00, h11, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at h
    exact h

/-- `L²` bounds with a constant independent of `y`. -/
theorem jet_bound (hO : IsOpen O) (hZ : IsOpen Z) (hZO : ∀ z ∈ Z, (z, (0 : κ → ℝ)) ∈ O)
    {F : PlaneCoord × (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F O) {r : ℕ} (hr : r ≤ 2)
    (hVan : Van Z r F) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hKO : closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ ⊆ O)
    (hKZ : closedBall (0 : PlaneCoord) 1 ⊆ Z) (hU : IsOpen U) (hDm : MeasurableSet D)
    (hDU : D ⊆ U) (hD1 : D ⊆ closedBall 0 1) (m : ℕ) (hm : 4 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : κ → List (Fin 2) → PlaneCoord → ℝ) (M : ℝ), Jets U m Y → 0 ≤ M →
      M ≤ 1 → M ≤ ρ → Bounds D m M Y → (∀ z ∈ U, point Y z ∈ O) → ∀ w : List (Fin 2),
        w.length ≤ m → IntegrableOn (fun z => jet Y F w z ^ 2) D volume ∧
          (∫ z in D, jet Y F w z ^ 2) ≤ C * M ^ (2 * r) := by
  have hfin : volume D < ⊤ := lt_of_le_of_lt (measure_mono hD1) measure_closedBall_lt_top
  have hV : (0 : ℝ) ≤ 1 + (volume D).toReal := add_nonneg zero_le_one ENNReal.toReal_nonneg
  set W := (List.finite_length_le (Fin 2) m).toFinset.toList with hW
  have hP : ∀ w ∈ W, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : κ → List (Fin 2) → PlaneCoord → ℝ) (M : ℝ),
      Jets U m Y → 0 ≤ M → M ≤ 1 → M ≤ ρ → Bounds D m M Y → (∀ z ∈ U, point Y z ∈ O) →
        w.length ≤ m → IntegrableOn (fun z => jet Y F w z ^ 2) D volume ∧
          (∫ z in D, jet Y F w z ^ 2) ≤ C * M ^ (2 * r) := by
    intro w _
    have hspec := terms_spec hO hZ hZO hF hr hVan w
    obtain ⟨A, hA0, hA⟩ := exists_uniform
      (fun t : (PlaneCoord × (κ → ℝ) → ℝ) × List (κ × List (Fin 2)) => fun C =>
        ∀ q ∈ closedBall (0 : PlaneCoord) 1 ×ˢ closedBall (0 : κ → ℝ) ρ,
          |t.1 q| ≤ C * ‖q.2‖ ^ (r - t.2.length))
      (fun t C C' h H q hq => le_trans (H q hq)
        (mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)))
      (terms F w) (fun t ht => by
        obtain ⟨hB, -, -, hv⟩ := hspec t ht
        exact van_bound hO hB hρ hKO hKZ (le_trans (Nat.sub_le _ _) hr) hv)
    refine ⟨4 ^ (terms F w).length * (A ^ 2 * (1 + (volume D).toReal)),
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hV), ?_⟩
    intro Y M hj hM0 hM1 hMρ hb hy hw
    have H : ∀ t ∈ terms F w, AEStronglyMeasurable (evalT Y t) (volume.restrict D) ∧
        IntegrableOn (fun z => evalT Y t z ^ 2) D volume ∧
        (∫ z in D, evalT Y t z ^ 2) ≤ A ^ 2 * (1 + (volume D).toReal) * M ^ (2 * r) := by
      intro t ht
      obtain ⟨hB, -, hs, -⟩ := hspec t ht
      have h := term_L2 hU hj (by omega) hDm hDU hfin hb hM0 t.1 t.2
        (fun f hf => le_trans (length_le_of_sum hs f hf) hw)
        (pairwise_of_sum (S := m) (by omega) t.2 (le_trans hs hw))
        (term_meas hU hj (by omega) hDU hy hB) (A * M ^ (r - t.2.length)) (fun z hz => by
          have hn : ‖fun c => Y c [] z‖ ≤ M := (pi_norm_le_iff_of_nonneg hM0).2 fun c => by
            rw [Real.norm_eq_abs]; exact hb.sup c [] (by simp; omega) z hz
          have h := hA t ht (point Y z) ⟨hD1 hz, mem_closedBall_zero_iff.2 (le_trans hn hMρ)⟩
          exact le_trans h (mul_le_mul_of_nonneg_left (pow_le_pow_left (norm_nonneg _) hn _) hA0))
      refine ⟨h.1, h.2.1, le_trans h.2.2 ?_⟩
      have e : (A * M ^ (r - t.2.length)) ^ 2 * ((1 + (volume D).toReal) * M ^ (2 * t.2.length)) =
          A ^ 2 * (1 + (volume D).toReal) * M ^ ((r - t.2.length) * 2 + 2 * t.2.length) := by
        rw [pow_add, pow_mul M (r - t.2.length) 2]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hM0 hM1 (by omega))
        (mul_nonneg (sq_nonneg _) hV)
    have h := sum_L2 (volume.restrict D) (fun t => evalT Y t)
      (A ^ 2 * (1 + (volume D).toReal) * M ^ (2 * r))
      (mul_nonneg (mul_nonneg (sq_nonneg _) hV) (pow_nonneg hM0 _)) (terms F w) H
    refine ⟨h.2.1, le_trans h.2.2 (le_of_eq ?_)⟩
    ring
  obtain ⟨C, hC0, hC⟩ := exists_uniform
    (fun w : List (Fin 2) => fun C => ∀ (Y : κ → List (Fin 2) → PlaneCoord → ℝ) (M : ℝ),
      Jets U m Y → 0 ≤ M → M ≤ 1 → M ≤ ρ → Bounds D m M Y → (∀ z ∈ U, point Y z ∈ O) →
        w.length ≤ m → IntegrableOn (fun z => jet Y F w z ^ 2) D volume ∧
          (∫ z in D, jet Y F w z ^ 2) ≤ C * M ^ (2 * r))
    (fun w C C' h H Y M a b c d e f g => ⟨(H Y M a b c d e f g).1,
      le_trans (H Y M a b c d e f g).2 (mul_le_mul_of_nonneg_right h (pow_nonneg b _))⟩)
    W (fun w hw => by obtain ⟨C, -, h⟩ := hP w hw; exact ⟨C, h⟩)
  refine ⟨C, hC0, fun Y M hj a b c hb hy w hw => hC w ?_ Y M hj a b c hb hy hw⟩
  rw [hW, Finset.mem_toList, Set.Finite.mem_toFinset]
  exact hw

/-- Weak jets with square integrable entries give `CompactSq`, with the obvious bound. -/
theorem compactSq_of_jets {ι : Type} [Fintype ι] (k : ℕ) (f : PlaneCoord → ι → ℝ)
    (G : ι → List (Fin 2) → PlaneCoord → ℝ)
    (h0 : ∀ z ∈ disk 2, ∀ i, f z i = G i [] z) (hc : ∀ i, ContinuousOn (G i []) (disk 2))
    (hweak : ∀ i w, w.length + 1 ≤ k → ∀ d,
      chartWeakDeriv (disk 2) (planeDir d) (G i w) (G i (d :: w)))
    (hint : ∀ i w, w.length ≤ k → IntegrableOn (fun z => G i w z ^ 2) (disk 1) volume) :
    ∃ a, CompactSq k f a ∧ ∀ b, (∀ i w, w.length ≤ k → (∫ z in disk 1, G i w z ^ 2) ≤ b) →
      a ≤ (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j) * Fintype.card ι * b := by
  have hd1 : MeasurableSet (disk 1) := isOpen_ball.measurableSet
  have hd2 : MeasurableSet (disk 2) := isOpen_ball.measurableSet
  set J : List (Fin 2) → PlaneCoord → ι → ℝ := fun w z i => G i w z with hJdef
  set Sq : PlaneCoord → ℝ := fun y => ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin 2,
    ∑ i, G i (List.ofFn w) y ^ 2 with hSq
  have hJ : HasCovJet (disk 2) 0 k f J := by
    intro w
    induction w with
    | nil =>
      intro _
      exact (ae_restrict_iff' hd2).2 (Eventually.of_forall fun z hz => funext fun i => h0 z hz i)
    | cons d w ih =>
      intro hw
      simp only [List.length_cons] at hw
      refine ⟨J w, ih (by omega), J (d :: w), fun i => hweak i w hw d, ?_⟩
      exact Eventually.of_forall fun x => by simp [Matrix.zero_mulVec]
  have heq : ∀ y ∈ disk 1,
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J y j) ^ 2) * Real.exp (2 * 0 * 0) = Sq y := by
    intro y hy
    have hy2 : y ∈ disk 2 := ball_subset_ball (by norm_num) hy
    simp only [mul_zero, Real.exp_zero, mul_one, hSq]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero =>
      show Real.sqrt (frameNormSq (f y - 0)) ^ 2 = _
      rw [sub_zero, Real.sq_sqrt (by unfold frameNormSq; positivity)]
      simp [frameNormSq, h0 y hy2]
    | succ j =>
      show Real.sqrt (covTensorNormSq J (j + 1) y) ^ 2 = _
      rw [Real.sq_sqrt (by unfold covTensorNormSq frameNormSq; positivity)]
      rfl
  have hterm : ∀ j ∈ Finset.range (k + 1), ∀ w : Fin j → Fin 2, ∀ i,
      Integrable (fun y => G i (List.ofFn w) y ^ 2) (volume.restrict (disk 1)) := by
    intro j hj w i
    rw [Finset.mem_range] at hj
    exact hint i _ (by simp; omega)
  have hi2 : ∀ j ∈ Finset.range (k + 1), ∀ w : Fin j → Fin 2,
      Integrable (fun y => ∑ i, G i (List.ofFn w) y ^ 2) (volume.restrict (disk 1)) :=
    fun j hj w => integrable_finset_sum _ fun i _ => hterm j hj w i
  have hi1 : ∀ j ∈ Finset.range (k + 1),
      Integrable (fun y => ∑ w : Fin j → Fin 2, ∑ i, G i (List.ofFn w) y ^ 2)
        (volume.restrict (disk 1)) :=
    fun j hj => integrable_finset_sum _ fun w _ => hi2 j hj w
  have hSi : Integrable Sq (volume.restrict (disk 1)) := integrable_finset_sum _ hi1
  have hae : (fun y => (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J y j) ^ 2) *
      Real.exp (2 * 0 * 0)) =ᵐ[volume.restrict (disk 1)] Sq :=
    (ae_restrict_iff' hd1).2 (Eventually.of_forall heq)
  refine ⟨∫ y in disk 1, Sq y, ⟨?_, J, hJ, hSi.congr hae.symm, ?_⟩, ?_⟩
  · exact continuousOn_pi.2 fun i => (hc i).congr fun z hz => h0 z hz i
  · rw [zero_add]; exact (integral_congr_ae hae).symm
  · intro b hbound
    have e1 : (∫ y in disk 1, Sq y) = ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin 2, ∑ i,
        ∫ y in disk 1, G i (List.ofFn w) y ^ 2 := by
      rw [hSq, integral_finset_sum _ hi1]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finset_sum _ fun w _ => hi2 j hj w]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_finset_sum _ fun i _ => hterm j hj w i]
    rw [e1, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h : (∑ w : Fin j → Fin 2, ∑ i, ∫ y in disk 1, G i (List.ofFn w) y ^ 2) ≤
        ∑ _w : Fin j → Fin 2, ∑ _i : ι, b :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
        hbound i _ (by simp; omega)
    refine le_trans h (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, mul_assoc]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
