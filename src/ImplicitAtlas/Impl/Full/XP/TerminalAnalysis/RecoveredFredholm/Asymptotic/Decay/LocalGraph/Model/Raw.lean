import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis

/-!
# The raw linear complex structure of C.11.2

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), proof of Lemma C.11.2 (pp. 188--191).
Before passing to exponential coordinates and to the periodic-coefficient graph chart, the
almost complex structure on a neighbourhood of a periodic orbit is written in a fixed
(trivialised) fibre coordinate as a period-one family of linear complex structures on
`PlaneCoord × V × V`:

`J_t(a, b, v, w) = (-b, a, -K(t + a?, v) v - a • R - b • K R, -K w)`

where `K` and `R` are the linearised operator and the zero-order coefficient of the Floer
equation, evaluated at the actual time `t + base 0` and first fibre coordinate.

The file defines:

* `RawModel V = PlaneCoord × V × V`, the raw model space;
* `rawLinear k r`, the unscaled linear endomorphism `(a,b,v,w) ↦ (-b, a, -k v - a•r - b•(k r), -k w)`;
* `rawJAt K R s z = rawLinear (K (s, z)) (R (s, z))`;
* `RawGraphStructure δ K R`, the collected data of the raw complex structure: a period-one
  family `j : ℝ → RawModel V → RawModel V →L[ℝ] RawModel V` given by `rawJAt` on the open
  fibre ball `‖p.2.1‖ < δ` and by `0` outside, together with global periodicity, joint
  smoothness on the fibre ball and the square identity `j t p (j t p v) = -v`;
* `rawGraphStructure`, constructing this structure from the smoothness, periodicity and
  `K² = -id` hypotheses on `K` and `R`.

This is an algebraic/endomorphism statement only: no elliptic estimate or decay is proved
here.  The analytic content (`K`, `R` arising from the Floer equation) enters through the
hypotheses `hc`.
-/

noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

/-- Model space of the raw graph structure: `PlaneCoord × V × V`.  The second `V` factor is the
auxiliary fibre on which `J` acts by `-K`. -/
abbrev RawModel (V : Type*) : Type _ := PlaneCoord × V × V

section Defs
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinate functional `u ↦ u i` on the base plane of `RawModel`. -/
def rawBaseCoord (i : Fin 2) : RawModel V →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ PlaneCoord (V × V))

/-- First fibre coordinate projection of `RawModel`. -/
def rawFibreFst : RawModel V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ PlaneCoord (V × V))

/-- Second (auxiliary) fibre coordinate projection of `RawModel`. -/
def rawFibreSnd : RawModel V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ PlaneCoord (V × V))

/-- Base projection of `RawModel`. -/
def rawBaseFst : RawModel V →L[ℝ] PlaneCoord :=
  ContinuousLinearMap.fst ℝ PlaneCoord (V × V)

/-- Rotation `(a, b) ↦ (-b, a)` on the base plane. -/
def rawRot : PlaneCoord →L[ℝ] PlaneCoord :=
  (ContinuousLinearMap.smulRightL ℝ PlaneCoord PlaneCoord (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
      (-planeDir 0) +
    (ContinuousLinearMap.smulRightL ℝ PlaneCoord PlaneCoord (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
      (planeDir 1)

theorem rawRot_coord0 (u : PlaneCoord) : rawRot u 0 = -u 1 := by
  simp [rawRot, ContinuousLinearMap.smulRightL, EuclideanSpace.proj, planeDir,
    EuclideanSpace.single_apply, Fin.sum_univ_two]

theorem rawRot_coord1 (u : PlaneCoord) : rawRot u 1 = u 0 := by
  simp [rawRot, ContinuousLinearMap.smulRightL, EuclideanSpace.proj, planeDir,
    EuclideanSpace.single_apply, Fin.sum_univ_two]

theorem rawRot_sq (u : PlaneCoord) : rawRot (rawRot u) = -u := by
  have h0 : (rawRot (rawRot u)) 0 = -u 0 := by rw [rawRot_coord0, rawRot_coord1]
  have h1 : (rawRot (rawRot u)) 1 = -u 1 := by rw [rawRot_coord1, rawRot_coord0]
  exact PiLp.ext (by intro i; fin_cases i <;> simp [h0, h1])

/-- The unscaled linear complex structure `J(k, r)` on `PlaneCoord × V × V`:
`(a, b, v, w) ↦ (-b, a, -k v - a • r - b • (k r), -k w)`. -/
def rawLinear (k : V →L[ℝ] V) (r : V) : RawModel V →L[ℝ] RawModel V :=
  (rawRot.comp rawBaseFst).prod
    ((-(k.comp rawFibreFst) - ContinuousLinearMap.smulRightL ℝ (RawModel V) V (rawBaseCoord 0) r -
        ContinuousLinearMap.smulRightL ℝ (RawModel V) V (rawBaseCoord 1) (k r)).prod
      (-(k.comp rawFibreSnd)))

theorem rawLinear_apply (k : V →L[ℝ] V) (r : V) (w : RawModel V) :
    rawLinear k r w =
      (rawRot w.1,
        - k w.2.1 - (w.1 0) • r - (w.1 1) • (k r),
        - k w.2.2) := by
  simp [rawLinear, rawBaseCoord, rawFibreFst, rawFibreSnd, rawBaseFst,
    ContinuousLinearMap.smulRightL, EuclideanSpace.proj, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply]

/-- `J(k, r)` squares to `-id` as soon as `k` does.  The mixed terms `a • k r` and `b • r`
coming from the two applications cancel. -/
theorem rawLinear_sq (k : V →L[ℝ] V) (r : V) (hk : ∀ v, k (k v) = -v) (w : RawModel V) :
    rawLinear k r (rawLinear k r w) = -w := by
  simp only [rawLinear_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact rawRot_sq w.1
  · rw [rawRot_coord0, rawRot_coord1]
    simp only [_root_.map_sub, _root_.map_smul, _root_.map_neg, hk]
    simp only [Prod.fst_neg, Prod.snd_neg, neg_smul, smul_neg, neg_neg]
    module
  · simp [map_neg, hk]

/-- The raw complex structure of Pardon C.11.2 at parameter `s` and fibre `z`. -/
def rawJAt (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) (s : ℝ) (z : V) :
    RawModel V →L[ℝ] RawModel V :=
  rawLinear (K (s, z)) (R (s, z))

@[simp] theorem rawJAt_apply (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) (s : ℝ) (z : V)
    (w : RawModel V) :
    rawJAt K R s z w =
      (rawRot w.1,
        - K (s, z) w.2.1 - (w.1 0) • R (s, z) - (w.1 1) • (K (s, z) (R (s, z))),
        - K (s, z) w.2.2) :=
  rawLinear_apply (K (s, z)) (R (s, z)) w

theorem rawJAt_def (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) (s : ℝ) (z : V) :
    rawJAt K R s z = rawLinear (K (s, z)) (R (s, z)) := rfl

/-- The argument map `(t, (q, v, w)) ↦ (t + q 0, v)`, through which `K` and `R` are pulled
back to the parameter-and-model-point space. -/
def rawArgCLM : (ℝ × RawModel V) →L[ℝ] (ℝ × V) :=
  ((ContinuousLinearMap.fst ℝ ℝ (RawModel V)) +
      (rawBaseCoord (V := V) 0).comp (ContinuousLinearMap.snd ℝ ℝ (RawModel V))).prod
    ((rawFibreFst (V := V)).comp (ContinuousLinearMap.snd ℝ ℝ (RawModel V)))

theorem rawArgCLM_apply (q : ℝ × RawModel V) :
    rawArgCLM q = (q.1 + q.2.1 0, q.2.2.1) := by
  simp [rawArgCLM, rawBaseCoord, rawFibreFst, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply]

/-- The raw graph structure of Pardon C.11.2.  It consists of a period-one family of linear
complex structures `j t p` on `RawModel V = PlaneCoord × V × V`, equal to `rawJAt K R` on the
open fibre ball `‖p.2.1‖ < δ` and to `0` outside, with joint smoothness on the fibre ball and
the square identity `j t p (j t p v) = -v` there. -/
structure RawGraphStructure (δ : ℝ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) where
  j : ℝ → RawModel V → RawModel V →L[ℝ] RawModel V
  j_apply : ∀ (t : ℝ) (p : RawModel V),
    j t p = if ‖p.2.1‖ < δ then rawJAt K R (t + p.1 0) p.2.1 else 0
  periodic : ∀ (t : ℝ) (p : RawModel V), j (t + 1) p = j t p
  smooth : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => j q.1 q.2)
    {q : ℝ × RawModel V | ‖q.2.2.1‖ < δ}
  square : ∀ (t : ℝ) (p : RawModel V), ‖p.2.1‖ < δ →
    ∀ v : RawModel V, j t p (j t p v) = -v

end Defs

section Construction
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The candidate `j`, defined by the formula inside the fibre ball and by `0` outside. -/
def rawJ (δ : ℝ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V) :
    ℝ → RawModel V → RawModel V →L[ℝ] RawModel V :=
  fun t p => if ‖p.2.1‖ < δ then rawJAt K R (t + p.1 0) p.2.1 else 0

@[simp] theorem rawJ_of_mem {δ : ℝ} {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    {t : ℝ} {p : RawModel V} (hp : ‖p.2.1‖ < δ) :
    rawJ δ K R t p = rawJAt K R (t + p.1 0) p.2.1 := by
  simp [rawJ, hp]

@[simp] theorem rawJ_of_not_mem {δ : ℝ} {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    {t : ℝ} {p : RawModel V} (hp : ¬ ‖p.2.1‖ < δ) :
    rawJ δ K R t p = 0 := by
  simp [rawJ, hp]

/-- Pointwise action of the raw complex structure on the fibre ball. -/
theorem rawJ_apply_of_mem {δ : ℝ} {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    {t : ℝ} {p : RawModel V} (hp : ‖p.2.1‖ < δ) (w : RawModel V) :
    rawJ δ K R t p w =
      (rawRot w.1,
        - K (t + p.1 0, p.2.1) w.2.1 - (w.1 0) • R (t + p.1 0, p.2.1)
          - (w.1 1) • (K (t + p.1 0, p.2.1) (R (t + p.1 0, p.2.1))),
        - K (t + p.1 0, p.2.1) w.2.2) := by
  rw [rawJ_of_mem hp, rawJAt_apply]

/-- Global period one of the raw complex structure. -/
theorem rawJ_periodic {δ : ℝ} {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (hc : (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
      (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z))) :
    ∀ (t : ℝ) (p : RawModel V), rawJ δ K R (t + 1) p = rawJ δ K R t p := by
  intro t p
  by_cases hp : ‖p.2.1‖ < δ
  · simp only [rawJ_of_mem hp]
    have hk : K (t + 1 + p.1 0, p.2.1) = K (t + p.1 0, p.2.1) := by
      have h := hc.1 (t + p.1 0) p.2.1 hp
      rw [show t + 1 + p.1 0 = (t + p.1 0) + 1 by ring]
      exact h
    have hr : R (t + 1 + p.1 0, p.2.1) = R (t + p.1 0, p.2.1) := by
      have h := hc.2 (t + p.1 0) p.2.1 hp
      rw [show t + 1 + p.1 0 = (t + p.1 0) + 1 by ring]
      exact h
    simp only [rawJAt_def, hk, hr]
  · simp only [rawJ_of_not_mem hp]

/-- A family of maps out of a finite-dimensional space is `C^n` on `U` if it is `C^n` on
vectors. -/
theorem contDiffOn_clm_of_apply {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : WithTop ℕ∞} {U : Set E} {A : E → V →L[ℝ] W}
    (h : ∀ v, ContDiffOn ℝ n (fun x => A x v) U) :
    ContDiffOn ℝ n A U := by
  classical
  let b := Module.finBasis ℝ V
  let φ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have e : A = fun x => ∑ i, ContinuousLinearMap.smulRightL ℝ V W (φ i) (A x (b i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul]
    rfl
  rw [e]
  refine ContDiffOn.sum fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ V W (φ i)).contDiff.comp_contDiffOn (h (b i))

/-- Joint smoothness of the CLM-valued map `(t, p) ↦ rawJAt K R (t + p.1 0) p.2.1` on the open
fibre ball, obtained from the smoothness of `K` and `R` by pulling back along the affine map
`rawArgCLM`. -/
theorem rawJAt_smooth {δ : ℝ} {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    [FiniteDimensional ℝ V]
    (hK : ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ})
    (hR : ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ}) :
    ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => rawJAt K R (q.1 + q.2.1 0) q.2.2.1)
      {q : ℝ × RawModel V | ‖q.2.2.1‖ < δ} := by
  set U : Set (ℝ × RawModel V) := {q : ℝ × RawModel V | ‖q.2.2.1‖ < δ} with hU
  have hmaps : Set.MapsTo rawArgCLM U {p : ℝ × V | ‖p.2‖ < δ} := by
    intro q hq
    simp only [Set.mem_setOf_eq] at hq ⊢
    rw [rawArgCLM_apply]
    exact hq
  have hΘ0 : ContDiff ℝ ∞ (rawArgCLM (V := V) : ℝ × RawModel V → ℝ × V) :=
    ContinuousLinearMap.contDiff (rawArgCLM (V := V))
  have hΘ : ContDiffOn ℝ ∞ (rawArgCLM (V := V) : ℝ × RawModel V → ℝ × V) U := hΘ0.contDiffOn
  have hKc : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => K (rawArgCLM q)) U :=
    hK.comp hΘ hmaps
  have hRc : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => R (rawArgCLM q)) U :=
    hR.comp hΘ hmaps
  apply contDiffOn_clm_of_apply (V := RawModel V) (U := U)
  intro w
  have hσ : (fun q : ℝ × RawModel V => rawJAt K R (q.1 + q.2.1 0) q.2.2.1 w)
      = fun q => rawLinear (K (rawArgCLM q)) (R (rawArgCLM q)) w := by
    funext q
    rw [rawArgCLM_apply]
    rfl
  rw [hσ]
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => rawRot w.1) U := contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => - K (rawArgCLM q) w.2.1) U :=
    ContDiffOn.neg (hKc.clm_apply (contDiffOn_const (c := w.2.1)))
  have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => (w.1 0) • R (rawArgCLM q)) U :=
    ContDiffOn.const_smul (w.1 0) hRc
  have h4 : ContDiffOn ℝ ∞
      (fun q : ℝ × RawModel V => (w.1 1) • (K (rawArgCLM q) (R (rawArgCLM q)))) U :=
    ContDiffOn.const_smul (w.1 1) (hKc.clm_apply hRc)
  have h5 : ContDiffOn ℝ ∞ (fun q : ℝ × RawModel V => - K (rawArgCLM q) w.2.2) U :=
    ContDiffOn.neg (hKc.clm_apply (contDiffOn_const (c := w.2.2)))
  have h234 : ContDiffOn ℝ ∞
      (fun q : ℝ × RawModel V =>
        - K (rawArgCLM q) w.2.1 - (w.1 0) • R (rawArgCLM q) -
          (w.1 1) • (K (rawArgCLM q) (R (rawArgCLM q)))) U :=
    (h2.sub h3).sub h4
  have hprod : ContDiffOn ℝ ∞
      (fun q : ℝ × RawModel V =>
        (rawRot w.1,
          (- K (rawArgCLM q) w.2.1 - (w.1 0) • R (rawArgCLM q) -
            (w.1 1) • (K (rawArgCLM q) (R (rawArgCLM q))),
          - K (rawArgCLM q) w.2.2))) U :=
    h1.prod (h234.prod h5)
  refine hprod.congr ?_
  intro q _
  rw [rawLinear_apply]

/-- Pardon C.11.2: existence of the raw continuous-linear graph complex structure.  The
hypotheses on `K` and `R` are exactly those extracted from the actual Floer data: joint
smoothness on the open fibre ball, period one in time and `K² = -id`.  The zero-order
condition `R(t, 0) = 0` is recorded in the hypotheses for use in the conjugated/reference graph
but is not needed for the raw structure itself. -/
theorem rawGraphStructure {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (δ : ℝ) (_hδ : 0 < δ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V)
    (hc : ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ} ∧
    ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ} ∧
    (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
    (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z)) ∧
    (∀ t z, ‖z‖ < δ → ∀ v, K (t,z) (K (t,z) v) = -v) ∧
    (∀ t, R (t,0) = 0)) :
    Nonempty (RawGraphStructure δ K R) := by
  refine ⟨{ j := rawJ δ K R
            j_apply := fun t p => rfl
            periodic := ?_
            smooth := ?_
            square := ?_ }⟩
  · exact rawJ_periodic ⟨hc.2.2.1, hc.2.2.2.1⟩
  · have hΦ := rawJAt_smooth (δ := δ) (K := K) (R := R) hc.1 hc.2.1
    refine hΦ.congr ?_
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    simp [rawJ, hq]
  · intro t p hp v
    simp only [rawJ_of_mem hp, rawJAt_def]
    exact rawLinear_sq _ _ (hc.2.2.2.2.1 (t + p.1 0) p.2.1 hp) v

end Construction

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
