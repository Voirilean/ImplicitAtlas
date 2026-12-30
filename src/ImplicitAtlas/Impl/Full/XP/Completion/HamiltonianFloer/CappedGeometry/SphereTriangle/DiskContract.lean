import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic

/-!
# Contractibility of the capping disk and canonical `DiskChain`

Establishes:
1. Augmentation `chainSum` on singular `2`-chains and `chainSum1` on singular `1`-chains,
   with `chainSum1 (boundary 2 c) = chainSum c` and hence `chainSum D.chain = 1` for every
   `D : DiskChain`.
2. Radial contraction of `CappingDisk`, yielding `disk_cycle_is_boundary`: every `2`-cycle in
   `CappingDisk` with zero coefficient sum is a `2`-boundary.
3. Independence of `gluedClass D u v` from the choice of `D : DiskChain`.
4. An explicit one-simplex `canonicalDiskChain : DiskChain` obtained by coning `rim` to `0`.
-/

noncomputable section

open scoped Classical Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Constant `k`-simplex at a point `y : Y`. -/
def constSimplex (k : ℕ) (y : Y) : Simplex k Y :=
  ContinuousMap.const _ y

/-- Sum of integer coefficients of a singular `k`-chain. -/
def chainSum (k : ℕ) : Chain k Y →ₗ[ℤ] ℤ :=
  Finsupp.lift ℤ ℤ (Simplex k Y) (fun _ => (1 : ℤ))

@[simp]
theorem chainSum_single (k : ℕ) (σ : Simplex k Y) (m : ℤ) :
    chainSum k (Finsupp.single σ m) = m := by
  simp only [chainSum, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, smul_eq_mul, mul_one]

theorem chainSum_pushChain (f : C(Y, Z)) (k : ℕ) (c : Chain k Y) :
    chainSum k (pushChain f k c) = chainSum k c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m => simp only [pushChain_single, chainSum_single]

theorem chainSum_boundary2 (c : Chain 2 Y) :
    chainSum 1 (boundary 2 c) = chainSum 2 c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    change chainSum 1 (boundaryPos 1 (Finsupp.single σ m)) = chainSum 2 (Finsupp.single σ m)
    rw [boundaryPos_single, map_sum, Fin.sum_univ_three, chainSum_single]
    simp only [chainSum_single, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul, neg_mul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num]
    ring

theorem chainSum_diskChain (D : DiskChain) : chainSum 2 D.chain = 1 := by
  rw [← chainSum_boundary2, D.oriented, chainSum_single]

theorem pushChain_const (k : ℕ) (z : Z) (c : Chain k Y) :
    pushChain (ContinuousMap.const Y z) k c =
      (chainSum k c) • Finsupp.single (constSimplex k z) 1 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero, zero_smul]
  | hadd a b ha hb => simp only [map_add, ha, hb, add_smul]
  | hsingle σ m =>
    rw [pushChain_single, chainSum_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem pushChain_comp (g : C(Y, Z)) {W : Type} [TopologicalSpace W] (f : C(W, Y))
    (k : ℕ) (c : Chain k W) :
    pushChain (g.comp f) k c = pushChain g k (pushChain f k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    simp only [pushChain_single, ContinuousMap.comp_assoc]

/-- The origin `0` in `CappingDisk`. -/
def diskZero : CappingDisk := ⟨0, by simp⟩

/-- Radial contraction `(t, z) ↦ t • z` of `CappingDisk` from `diskZero` to `id`. -/
def radialHomotopy : C(unitInterval × CappingDisk, CappingDisk) where
  toFun p := ⟨(p.1 : ℝ) • p.2.1, by
    rw [norm_smul, Real.norm_of_nonneg p.1.2.1]
    exact mul_le_one₀ p.1.2.2 (norm_nonneg _) p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)

theorem radialHomotopy_zero (z : CappingDisk) : radialHomotopy (0, z) = diskZero := by
  ext
  simp [radialHomotopy, diskZero]

theorem radialHomotopy_one (z : CappingDisk) : radialHomotopy (1, z) = z := by
  ext
  simp [radialHomotopy]

/-- Every singular `2`-cycle in `CappingDisk` with zero coefficient sum is a `2`-boundary. -/
theorem disk_cycle_is_boundary (c : Chain 2 CappingDisk)
    (hcyc : boundary 2 c = 0) (hsum : chainSum 2 c = 0) :
    ∃ b : Chain 3 CappingDisk, boundaryPos 2 b = c := by
  refine ⟨prism2 radialHomotopy c, ?_⟩
  have h := LinearMap.congr_fun
    (prism_formula radialHomotopy (ContinuousMap.const CappingDisk diskZero)
      (ContinuousMap.id CappingDisk) radialHomotopy_zero radialHomotopy_one) c
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply] at h
  have hbd : boundaryPos 1 c = 0 := hcyc
  rw [hbd, map_zero, add_zero, pushChain_id, pushChain_const, hsum, zero_smul, sub_zero] at h
  exact h

/-- A `2`-chain is in `relBoundaries ∅ 2` iff it is in the range of `boundaryPos 2`. -/
theorem mem_relBoundaries_empty_iff (c : Chain 2 Y) :
    c ∈ relBoundaries (∅ : Set Y) 2 ↔ ∃ b : Chain 3 Y, boundaryPos 2 b = c := by
  constructor
  · intro hc
    obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hc
    rw [relChains_empty 2 a ha, add_zero]
    exact hb
  · rintro ⟨b, rfl⟩
    exact Submodule.mem_sup_left ⟨b, rfl⟩

/-- `gluedClass D u v = 0` iff `diskChain D u - diskChain D v` is a `2`-boundary. -/
theorem gluedClass_eq_zero_iff (D : DiskChain) {γ : LoopCircle → Y} (u v : Cap γ) :
    gluedClass D u v = 0 ↔ ∃ b : Chain 3 Y, boundaryPos 2 b = diskChain D u - diskChain D v := by
  rw [gluedClass, relClass, Submodule.Quotient.mk_eq_zero]
  exact mem_relBoundaries_empty_iff (diskChain D u - diskChain D v)

/-- `gluedClass D u v` is independent of the choice of `DiskChain`. -/
theorem gluedClass_indep (D D' : DiskChain) {γ : LoopCircle → Y} (u v : Cap γ) :
    gluedClass D u v = gluedClass D' u v := by
  have hcyc : boundary 2 (D.chain - D'.chain) = 0 := by
    rw [map_sub, D.oriented, D'.oriented, sub_self]
  have hsum : chainSum 2 (D.chain - D'.chain) = 0 := by
    rw [map_sub, chainSum_diskChain D, chainSum_diskChain D', sub_self]
  obtain ⟨b, hb⟩ := disk_cycle_is_boundary (D.chain - D'.chain) hcyc hsum
  rw [gluedClass, gluedClass, relClass, relClass, Submodule.Quotient.eq]
  refine (mem_relBoundaries_empty_iff _).2 ⟨pushChain u.val 3 b - pushChain v.val 3 b, ?_⟩
  change boundaryPos 2 (pushChain u.val 3 b - pushChain v.val 3 b) =
    (diskChain D u - diskChain D v) - (diskChain D' u - diskChain D' v)
  have hu : boundaryPos 2 (pushChain u.val 3 b) = diskChain D u - diskChain D' u := by
    calc boundaryPos 2 (pushChain u.val 3 b)
        = boundary 3 (pushChain u.val 3 b) := rfl
      _ = pushChain u.val 2 (boundary 3 b) := boundary_pushChain u.val 3 b
      _ = pushChain u.val 2 (D.chain - D'.chain) := by rw [show boundary 3 b = boundaryPos 2 b from rfl, hb]
      _ = diskChain D u - diskChain D' u := map_sub _ _ _
  have hv : boundaryPos 2 (pushChain v.val 3 b) = diskChain D v - diskChain D' v := by
    calc boundaryPos 2 (pushChain v.val 3 b)
        = boundary 3 (pushChain v.val 3 b) := rfl
      _ = pushChain v.val 2 (boundary 3 b) := boundary_pushChain v.val 3 b
      _ = pushChain v.val 2 (D.chain - D'.chain) := by rw [show boundary 3 b = boundaryPos 2 b from rfl, hb]
      _ = diskChain D v - diskChain D' v := map_sub _ _ _
  rw [map_sub, hu, hv]
  abel

/-! ### Explicit one-simplex `DiskChain` by coning `rim` to `0` -/

private def coneRimFun (p : stdSimplex ℝ (Fin 3)) : ℂ :=
  let r : ℝ := p.1 1 + p.1 2
  if r = 0 then 0
  else (r : ℂ) * (Circle.exp (2 * Real.pi * (p.1 2 / r)) : ℂ)

private theorem norm_coneRimFun (p : stdSimplex ℝ (Fin 3)) :
    ‖coneRimFun p‖ = p.1 1 + p.1 2 := by
  have h1 : 0 ≤ p.1 1 := p.2.1 1
  have h2 : 0 ≤ p.1 2 := p.2.1 2
  have hr : 0 ≤ p.1 1 + p.1 2 := add_nonneg h1 h2
  dsimp only [coneRimFun]
  split_ifs with h
  · simp [h]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      show ‖(Circle.exp (2 * Real.pi * (p.1 2 / (p.1 1 + p.1 2))) : ℂ)‖ = 1 by
        rw [← dist_zero_right]; exact (Circle.exp _).2, mul_one]

private theorem norm_coneRimFun_le_one (p : stdSimplex ℝ (Fin 3)) :
    ‖coneRimFun p‖ ≤ 1 := by
  rw [norm_coneRimFun]
  have h0 : 0 ≤ p.1 0 := p.2.1 0
  have hsum : p.1 0 + p.1 1 + p.1 2 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  linarith only [h0, hsum]

private theorem continuous_coneRimFun : Continuous coneRimFun := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hr : p.1 1 + p.1 2 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hrcont : Continuous (fun q : stdSimplex ℝ (Fin 3) => q.1 1 + q.1 2) :=
      ((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hrcont.continuousAt ε hε
    refine ⟨δ, hδpos, fun q hq => ?_⟩
    have hq' := hδ hq
    rw [hr, Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (q.2.1 1) (q.2.1 2))] at hq'
    have hp0 : coneRimFun p = 0 := by simp [coneRimFun, hr]
    rw [hp0, dist_zero_right, norm_coneRimFun]
    exact hq'
  · have hopen : IsOpen {q : stdSimplex ℝ (Fin 3) | q.1 1 + q.1 2 ≠ 0} :=
      isOpen_ne.preimage (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val))
    have hcontOn : ContinuousOn
        (fun q : stdSimplex ℝ (Fin 3) =>
          ((q.1 1 + q.1 2 : ℝ) : ℂ) *
            (Circle.exp (2 * Real.pi * (q.1 2 / (q.1 1 + q.1 2))) : ℂ))
        {q : stdSimplex ℝ (Fin 3) | q.1 1 + q.1 2 ≠ 0} := by
      have hrcont : Continuous (fun q : stdSimplex ℝ (Fin 3) => q.1 1 + q.1 2) :=
        ((continuous_apply 1).comp continuous_subtype_val).add
          ((continuous_apply 2).comp continuous_subtype_val)
      have h2cont : Continuous (fun q : stdSimplex ℝ (Fin 3) => q.1 2) :=
        (continuous_apply 2).comp continuous_subtype_val
      refine (Complex.continuous_ofReal.comp hrcont).continuousOn.mul ?_
      refine (continuous_subtype_val.comp Circle.exp.continuous).comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      exact h2cont.continuousOn.div hrcont.continuousOn (fun q hq => hq)
    have hEq : coneRimFun =ᶠ[𝓝 p]
        fun q : stdSimplex ℝ (Fin 3) =>
          ((q.1 1 + q.1 2 : ℝ) : ℂ) *
            (Circle.exp (2 * Real.pi * (q.1 2 / (q.1 1 + q.1 2))) : ℂ) := by
      filter_upwards [hopen.mem_nhds hr] with q hq
      simp only [coneRimFun, if_neg hq]
    exact (hcontOn.continuousAt (hopen.mem_nhds hr)).congr hEq.symm

/-- The single `2`-simplex coning `rim` to `0 : CappingDisk`. -/
def coneRim : Simplex 2 CappingDisk where
  toFun p := ⟨coneRimFun p, norm_coneRimFun_le_one p⟩
  continuous_toFun := continuous_coneRimFun.subtype_mk _

private def radialEdge : Simplex 1 CappingDisk where
  toFun p := ⟨(p.1 1 : ℂ), by
    rw [Complex.norm_real, Real.norm_of_nonneg (p.2.1 1)]
    have h0 : 0 ≤ p.1 0 := p.2.1 0
    have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2
      rw [Fin.sum_univ_two] at this
      exact this
    linarith only [h0, hsum]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)

private theorem coneRim_face0 : coneRim.comp (faceMap 1 0) = rim := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  change coneRimFun (faceMap 1 0 p) = (Circle.exp (2 * Real.pi * p.1 1) : ℂ)
  have hf1 : (faceMap 1 0 p).1 1 = p.1 0 := rfl
  have hf2 : (faceMap 1 0 p).1 2 = p.1 1 := rfl
  simp only [coneRimFun, hf1, hf2, hsum, one_ne_zero, ↓reduceIte, div_one, Complex.ofReal_one,
    one_mul]

private theorem coneRim_face1 : coneRim.comp (faceMap 1 1) = radialEdge := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change coneRimFun (faceMap 1 1 p) = (p.1 1 : ℂ)
  have hf1 : (faceMap 1 1 p).1 1 = 0 := rfl
  have hf2 : (faceMap 1 1 p).1 2 = p.1 1 := rfl
  simp only [coneRimFun, hf1, hf2, zero_add]
  by_cases h : p.1 1 = 0
  · simp [h]
  · rw [if_neg h, div_self h, mul_one]
    have hexp : (Circle.exp (2 * Real.pi) : ℂ) = 1 := by
      change Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [hexp, mul_one]

private theorem coneRim_face2 : coneRim.comp (faceMap 1 2) = radialEdge := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change coneRimFun (faceMap 1 2 p) = (p.1 1 : ℂ)
  have hf1 : (faceMap 1 2 p).1 1 = p.1 1 := rfl
  have hf2 : (faceMap 1 2 p).1 2 = 0 := rfl
  simp only [coneRimFun, hf1, hf2, add_zero]
  by_cases h : p.1 1 = 0
  · simp [h]
  · rw [if_neg h, zero_div, mul_zero]
    have hexp : (Circle.exp 0 : ℂ) = 1 := by
      change Complex.exp ((0 : ℝ) * Complex.I) = 1
      simp
    rw [hexp, mul_one]

/-- Canonical one-simplex `DiskChain` coning `rim` to the center `0`. -/
def canonicalDiskChain : DiskChain where
  chain := Finsupp.single coneRim 1
  oriented := by
    change boundaryPos 1 (Finsupp.single coneRim 1) = Finsupp.single rim 1
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, coneRim_face0, coneRim_face1, coneRim_face2]
    rw [Finsupp.single_neg]
    abel

theorem nonempty_diskChain : Nonempty DiskChain := ⟨canonicalDiskChain⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract

end
