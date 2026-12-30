import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract

/-!
# Spherical Hurewicz image (`SphereImageStatement`)

Proves `ImplicitAtlas.Full.HF.SphereImageStatement X` (Pardon Def. 10.1.1, p. 101):
1. Relative-boundary homotopy invariance of `gluedClass D u v`, showing `hurewiczGraph D x` is
   the graph of a well-defined map `piTwo x → GW.H₂ X`.
2. Closure of `spherical D x` under `0` (constant cap), negation (disk conjugation `z ↦ conj z`),
   and addition (pinching along the diameter `[-1, 1]` via explicit half-disk homeomorphisms),
   yielding `(sphereGroup D x : Set (GW.H₂ X)) = spherical D x`.
3. Combined with `nonempty_diskChain` and `gluedClass_indep` from `DiskContract`.
-/

noncomputable section

open scoped Classical Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract

variable {X : Type} [TopologicalSpace X]

/-! ### 1. Relative-boundary homotopy invariance -/

private theorem circleExp_two_pi : (Circle.exp (2 * Real.pi) : ℂ) = 1 := by
  change Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1
  push_cast
  exact Complex.exp_two_pi_mul_I

private theorem circleExp_zero : (Circle.exp 0 : ℂ) = 1 := by
  change Complex.exp ((0 : ℝ) * Complex.I) = 1
  simp

private def diskOne : CappingDisk := ⟨1, by simp⟩

private theorem rim_mem_range_boundaryPoint (p : stdSimplex ℝ (Fin 2)) :
    rim p ∈ Set.range boundaryPoint :=
  ⟨circleModel (Circle.exp (2 * Real.pi * p.1 1)), rfl⟩

/-- If two caps `u, v : Cap γ` are homotopic rel `Set.range boundaryPoint`, then `gluedClass D u v = 0`. -/
theorem gluedClass_eq_zero_of_homotopicRel (D : DiskChain) {γ : LoopCircle → X}
    {u v : Cap γ} (huv : ContinuousMap.HomotopicRel u.val v.val (Set.range boundaryPoint)) :
    gluedClass D u v = 0 := by
  obtain ⟨H⟩ := huv
  let Hc : C(unitInterval × CappingDisk, X) := H.toContinuousMap
  have h0 : ∀ z, Hc (0, z) = u.val z := fun z => H.apply_zero z
  have h1 : ∀ z, Hc (1, z) = v.val z := fun z => H.apply_one z
  have hrel : ∀ (t : unitInterval) (z : CappingDisk), z ∈ Set.range boundaryPoint →
      Hc (t, z) = u.val z := fun t z hz => H.prop' t z hz
  have hprism := LinearMap.congr_fun (prism_formula Hc u.val v.val h0 h1) D.chain
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hprism
  have hbd : boundaryPos 1 D.chain = Finsupp.single rim 1 := D.oriented
  rw [hbd] at hprism
  let σ₁ : Simplex 2 X := term Hc rim ![(0, false), (0, true), (1, true)]
  let σ₂ : Simplex 2 X := term Hc rim ![(0, false), (1, false), (1, true)]
  have hP1 : prism1 Hc (Finsupp.single rim 1) = Finsupp.single σ₁ 1 - Finsupp.single σ₂ 1 :=
    lift_single_one _ rim
  have hσ₁ : ∀ p : stdSimplex ℝ (Fin (2 + 1)),
      σ₁ p = u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * p.1 2)))) := by
    intro p
    change Hc (timeCoord ![(0, false), (0, true), (1, true)] p,
      rim (spaceCoord ![(0, false), (0, true), (1, true)] p)) = _
    rw [hrel _ _ (rim_mem_range_boundaryPoint _)]
    congr 1
    refine Subtype.ext ?_
    change (Circle.exp (2 * Real.pi * (spaceCoord ![(0, false), (0, true), (1, true)] p).1 1) : ℂ) = _
    congr 3
    change (∑ j : Fin 3, if (![(0, false), (0, true), (1, true)] j).1 = (1 : Fin 2) then p.1 j else 0) = p.1 2
    rw [Fin.sum_univ_three]
    simp
  have hσ₂ : ∀ p : stdSimplex ℝ (Fin (2 + 1)),
      σ₂ p = u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p.1 1 + p.1 2))))) := by
    intro p
    change Hc (timeCoord ![(0, false), (1, false), (1, true)] p,
      rim (spaceCoord ![(0, false), (1, false), (1, true)] p)) = _
    rw [hrel _ _ (rim_mem_range_boundaryPoint _)]
    congr 1
    refine Subtype.ext ?_
    change (Circle.exp (2 * Real.pi * (spaceCoord ![(0, false), (1, false), (1, true)] p).1 1) : ℂ) = _
    congr 3
    change (∑ j : Fin 3, if (![(0, false), (1, false), (1, true)] j).1 = (1 : Fin 2) then p.1 j else 0) =
      p.1 1 + p.1 2
    rw [Fin.sum_univ_three]
    simp
  have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
  let τ₁ : Simplex 3 X :=
    ⟨fun w => u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * w.1 3)))),
      u.val.continuous.comp (hbp.comp (circleModel.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))))⟩
  let τ₂ : Simplex 3 X :=
    ⟨fun w => u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (w.1 1 + w.1 2 + w.1 3))))),
      u.val.continuous.comp (hbp.comp (circleModel.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul
          ((((continuous_apply 1).comp continuous_subtype_val).add
            ((continuous_apply 2).comp continuous_subtype_val)).add
            ((continuous_apply 3).comp continuous_subtype_val))))))⟩
  let c₀ : Simplex 2 X := constSimplex 2 (u.val diskOne)
  have hτ₁_0 : τ₁.comp (faceMap 2 0) = σ₁ :=
    ContinuousMap.ext fun p => (hσ₁ p).symm
  have hτ₁_1 : τ₁.comp (faceMap 2 1) = σ₁ :=
    ContinuousMap.ext fun p => (hσ₁ p).symm
  have hτ₁_2 : τ₁.comp (faceMap 2 2) = σ₁ :=
    ContinuousMap.ext fun p => (hσ₁ p).symm
  have hτ₁_3 : τ₁.comp (faceMap 2 3) = c₀ := by
    refine ContinuousMap.ext fun p => ?_
    change u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * 0)))) = u.val diskOne
    congr 1
    refine Subtype.ext ?_
    change (Circle.exp (2 * Real.pi * 0) : ℂ) = 1
    rw [mul_zero]
    exact circleExp_zero
  have hτ₂_0 : τ₂.comp (faceMap 2 0) = c₀ := by
    refine ContinuousMap.ext fun p => ?_
    have hsum : p.1 0 + p.1 1 + p.1 2 = 1 := by
      have := p.2.2
      rw [Fin.sum_univ_three] at this
      exact this
    change u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p.1 0 + p.1 1 + p.1 2))))) =
      u.val diskOne
    rw [hsum, mul_one]
    congr 1
    refine Subtype.ext ?_
    change (Circle.exp (2 * Real.pi) : ℂ) = 1
    exact circleExp_two_pi
  have hτ₂_1 : τ₂.comp (faceMap 2 1) = σ₂ := by
    refine ContinuousMap.ext fun p => ?_
    change u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (0 + p.1 1 + p.1 2))))) = σ₂ p
    rw [zero_add, hσ₂ p]
  have hτ₂_2 : τ₂.comp (faceMap 2 2) = σ₂ := by
    refine ContinuousMap.ext fun p => ?_
    change u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p.1 1 + 0 + p.1 2))))) = σ₂ p
    rw [add_zero, hσ₂ p]
  have hτ₂_3 : τ₂.comp (faceMap 2 3) = σ₂ := by
    refine ContinuousMap.ext fun p => ?_
    change u.val (boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p.1 1 + p.1 2 + 0))))) = σ₂ p
    rw [add_zero, hσ₂ p]
  have hbdτ₁ : boundaryPos 2 (Finsupp.single τ₁ 1) = Finsupp.single σ₁ 1 - Finsupp.single c₀ 1 := by
    rw [boundaryPos_single, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      pow_zero, pow_one, one_mul, neg_mul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num,
      show ((-1 : ℤ) ^ 3) = -1 from by norm_num, hτ₁_0, hτ₁_1, hτ₁_2, hτ₁_3, Finsupp.single_neg]
    abel
  have hbdτ₂ : boundaryPos 2 (Finsupp.single τ₂ 1) = Finsupp.single c₀ 1 - Finsupp.single σ₂ 1 := by
    rw [boundaryPos_single, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      pow_zero, pow_one, one_mul, neg_mul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num,
      show ((-1 : ℤ) ^ 3) = -1 from by norm_num, hτ₂_0, hτ₂_1, hτ₂_2, hτ₂_3, Finsupp.single_neg]
    abel
  have hP1_eq : prism1 Hc (Finsupp.single rim 1) =
      boundaryPos 2 (Finsupp.single τ₁ 1 + Finsupp.single τ₂ 1) := by
    rw [map_add, hbdτ₁, hbdτ₂, hP1]
    abel
  rw [gluedClass_eq_zero_iff]
  refine ⟨-(prism2 Hc D.chain + (Finsupp.single τ₁ 1 + Finsupp.single τ₂ 1)), ?_⟩
  rw [map_neg, map_add, ← hP1_eq, hprism]
  change -(diskChain D v - diskChain D u) = diskChain D u - diskChain D v
  abel

theorem gluedClass_eq_of_homotopicRel (D : DiskChain) (x : X) {u v : BasedDisk x}
    (huv : ContinuousMap.HomotopicRel u.val v.val (Set.range boundaryPoint)) :
    gluedClass D u (constantCap x) = gluedClass D v (constantCap x) := by
  have hzero := gluedClass_eq_zero_of_homotopicRel D huv
  rw [gluedClass_eq_zero_iff] at hzero
  obtain ⟨b, hb⟩ := hzero
  rw [gluedClass, gluedClass, relClass, relClass, Submodule.Quotient.eq]
  refine (mem_relBoundaries_empty_iff _).2 ⟨b, ?_⟩
  change boundaryPos 2 b =
    (diskChain D u - diskChain D (constantCap x)) - (diskChain D v - diskChain D (constantCap x))
  rw [hb]
  abel

/-- Well-defined Hurewicz map `piTwo x → GW.H₂ X`. -/
def hurewiczMap (D : DiskChain) (x : X) : piTwo x → GW.H₂ X :=
  Quot.lift (fun u : BasedDisk x => gluedClass D u (constantCap x))
    (fun _ _ huv => gluedClass_eq_of_homotopicRel D x huv)

theorem hurewiczGraph_iff (D : DiskChain) (x : X) (s : piTwo x) (a : GW.H₂ X) :
    hurewiczGraph D x s a ↔ hurewiczMap D x s = a := by
  constructor
  · rintro ⟨u, rfl, rfl⟩
    rfl
  · intro ha
    obtain ⟨u, rfl⟩ := Quot.exists_rep s
    exact ⟨u, rfl, ha⟩

theorem hurewiczGraph_existsUnique (D : DiskChain) (x : X) (s : piTwo x) :
    ∃! a, hurewiczGraph D x s a :=
  ⟨hurewiczMap D x s, (hurewiczGraph_iff D x s _).2 rfl,
    fun _ ha => ((hurewiczGraph_iff D x s _).1 ha).symm⟩

/-! ### 2. `spherical D x` is an additive subgroup of `GW.H₂ X` -/

private theorem diskChain_constantCap (D : DiskChain) (x : X) :
    diskChain D (constantCap x) = Finsupp.single (constSimplex 2 x) 1 := by
  change pushChain (ContinuousMap.const CappingDisk x) 2 D.chain = _
  rw [pushChain_const, chainSum_diskChain D, one_smul]

theorem zero_mem_spherical (D : DiskChain) (x : X) : (0 : GW.H₂ X) ∈ spherical D x := by
  refine ⟨Quot.mk _ (constantCap x), constantCap x, rfl, ?_⟩
  rw [gluedClass_eq_zero_iff]
  exact ⟨0, by rw [map_zero, sub_self]⟩

/-- Complex conjugation on `CappingDisk`. -/
private def conjDisk : C(CappingDisk, CappingDisk) where
  toFun z := ⟨star z.1, by rw [norm_star]; exact z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_star.comp continuous_subtype_val

private def negCap {x : X} (u : BasedDisk x) : BasedDisk x where
  val := u.val.comp conjDisk
  property z := by
    have hz : conjDisk (boundaryPoint z) = boundaryPoint ⟨star z.1, by rw [norm_star]; exact z.2⟩ := rfl
    change u.val (conjDisk (boundaryPoint z)) = x
    rw [hz]
    exact u.property _

private theorem circleExp_conj_rim (p : stdSimplex ℝ (Fin 2)) :
    star (Circle.exp (2 * Real.pi * p.1 1) : ℂ) =
      (Circle.exp (2 * Real.pi * p.1 0) : ℂ) := by
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  change star (Complex.exp ((2 * Real.pi * p.1 1 : ℝ) * Complex.I)) =
    Complex.exp ((2 * Real.pi * p.1 0 : ℝ) * Complex.I)
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have h0 : p.1 0 = 1 - p.1 1 := by linarith only [hsum]
  rw [h0]
  have hexp : ((2 * Real.pi * (1 - p.1 1) : ℝ) : ℂ) * Complex.I =
      (2 * Real.pi : ℂ) * Complex.I + -(((2 * Real.pi * p.1 1 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

private def negFiller : Simplex 2 CappingDisk where
  toFun p := boundaryPoint (circleModel (Circle.exp (2 * Real.pi * p.1 1)))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hbp.comp (circleModel.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))))

private theorem negFiller_face0 : negFiller.comp (faceMap 1 0) = conjDisk.comp rim := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change (Circle.exp (2 * Real.pi * p.1 0) : ℂ) = star (Circle.exp (2 * Real.pi * p.1 1) : ℂ)
  exact (circleExp_conj_rim p).symm

private theorem negFiller_face1 : negFiller.comp (faceMap 1 1) = constSimplex 1 diskOne := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change (Circle.exp (2 * Real.pi * 0) : ℂ) = 1
  rw [mul_zero]
  exact circleExp_zero

private theorem negFiller_face2 : negFiller.comp (faceMap 1 2) = rim := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  rfl

private theorem boundary_constSimplex2 (y : CappingDisk) :
    boundary 2 (Finsupp.single (constSimplex 2 y) 1) = Finsupp.single (constSimplex 1 y) 1 := by
  change boundaryPos 1 (Finsupp.single (constSimplex 2 y) 1) = Finsupp.single (constSimplex 1 y) 1
  rw [boundaryPos_single, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show ((-1 : ℤ) ^ 2) = 1 from by norm_num, Finsupp.single_neg]
  have h0 : (constSimplex 2 y).comp (faceMap 1 0) = constSimplex 1 y := rfl
  have h1 : (constSimplex 2 y).comp (faceMap 1 1) = constSimplex 1 y := rfl
  have h2 : (constSimplex 2 y).comp (faceMap 1 2) = constSimplex 1 y := rfl
  rw [h0, h1, h2]
  abel

theorem neg_mem_spherical (D : DiskChain) (x : X) {a : GW.H₂ X} (ha : a ∈ spherical D x) :
    -a ∈ spherical D x := by
  rcases ha with ⟨_, u, rfl, rfl⟩
  refine ⟨Quot.mk _ (negCap u), negCap u, rfl, ?_⟩
  let c : Chain 2 CappingDisk :=
    D.chain + pushChain conjDisk 2 D.chain -
      Finsupp.single negFiller 1 - Finsupp.single (constSimplex 2 diskOne) 1
  have hcyc : boundary 2 c = 0 := by
    have hneg : boundary 2 (Finsupp.single negFiller 1) =
        Finsupp.single (conjDisk.comp rim) 1 - Finsupp.single (constSimplex 1 diskOne) 1 +
          Finsupp.single rim 1 := by
      change boundaryPos 1 (Finsupp.single negFiller 1) = _
      rw [boundaryPos_single, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
        show ((-1 : ℤ) ^ 2) = 1 from by norm_num, negFiller_face0, negFiller_face1,
        negFiller_face2, Finsupp.single_neg]
      abel
    have hconj : boundary 2 (pushChain conjDisk 2 D.chain) =
        Finsupp.single (conjDisk.comp rim) 1 := by
      rw [boundary_pushChain, D.oriented, pushChain_single]
    simp only [c, map_sub, map_add, D.oriented, hconj, hneg, boundary_constSimplex2]
    abel
  have hsum : chainSum 2 c = 0 := by
    simp only [c, map_sub, map_add, chainSum_pushChain, chainSum_diskChain D, chainSum_single]
    ring
  obtain ⟨b, hb⟩ := disk_cycle_is_boundary c hcyc hsum
  have hadd : gluedClass D (negCap u) (constantCap x) + gluedClass D u (constantCap x) = 0 := by
    rw [gluedClass, gluedClass, relClass, relClass, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_eq_zero]
    refine (mem_relBoundaries_empty_iff _).2 ⟨pushChain u.val 3 b, ?_⟩
    have hu1 : u.val.comp negFiller = constSimplex 2 x :=
      ContinuousMap.ext fun p => u.property _
    have hu2 : u.val.comp (constSimplex 2 diskOne) = constSimplex 2 x :=
      ContinuousMap.ext fun _ => u.property ⟨1, by simp⟩
    have hpush : boundaryPos 2 (pushChain u.val 3 b) = pushChain u.val 2 c := by
      calc boundaryPos 2 (pushChain u.val 3 b)
          = boundary 3 (pushChain u.val 3 b) := rfl
        _ = pushChain u.val 2 (boundary 3 b) := boundary_pushChain u.val 3 b
        _ = pushChain u.val 2 c := by rw [show boundary 3 b = boundaryPos 2 b from rfl, hb]
    rw [hpush]
    simp only [c, map_sub, map_add, pushChain_single, hu1, hu2, ← pushChain_comp]
    change (diskChain D u + diskChain D (negCap u) - Finsupp.single (constSimplex 2 x) 1 -
        Finsupp.single (constSimplex 2 x) 1) =
      (diskChain D (negCap u) - diskChain D (constantCap x)) +
        (diskChain D u - diskChain D (constantCap x))
    rw [diskChain_constantCap D x]
    abel
  exact eq_neg_of_add_eq_zero_left hadd

/-! ### 3. Addition on `spherical D x` via half-disk pinching -/

private theorem complex_sq_norm (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  rw [Complex.normSq_eq_abs, Complex.norm_eq_abs]

private theorem sq_re_le_one (z : CappingDisk) : z.1.re ^ 2 ≤ 1 := by
  have h : z.1.re ^ 2 + z.1.im ^ 2 ≤ 1 := by
    have hz := z.2
    have hsq : ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.1]
    rw [complex_sq_norm, Complex.normSq_apply] at hsq
    nlinarith
  nlinarith [sq_nonneg z.1.im]

private theorem abs_im_le_sqrt (z : CappingDisk) :
    |z.1.im| ≤ Real.sqrt (1 - z.1.re ^ 2) := by
  have h : z.1.im ^ 2 ≤ 1 - z.1.re ^ 2 := by
    have hz := z.2
    have hsq : ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.1]
    rw [complex_sq_norm, Complex.normSq_apply] at hsq
    nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

private theorem norm_mk_le_one_of_abs_le_sqrt (x y : ℝ) (hx : x ^ 2 ≤ 1)
    (hy : |y| ≤ Real.sqrt (1 - x ^ 2)) :
    ‖(⟨x, y⟩ : ℂ)‖ ≤ 1 := by
  have hnonneg : 0 ≤ 1 - x ^ 2 := by linarith only [hx]
  have hy2 : y ^ 2 ≤ 1 - x ^ 2 := by
    have h1 : |y| ^ 2 ≤ (Real.sqrt (1 - x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs, Real.sq_sqrt hnonneg] at h1
    exact h1
  have hns : Complex.normSq (⟨x, y⟩ : ℂ) ≤ 1 := by
    rw [Complex.normSq_apply]
    nlinarith
  have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 ≤ 1 ^ 2 := by
    rw [complex_sq_norm, one_pow]
    exact hns
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

private theorem continuous_complex_mk {α : Type} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => (⟨f a, g a⟩ : ℂ)) := by
  have hEq : (fun a => (⟨f a, g a⟩ : ℂ)) = fun a => (f a : ℂ) + (g a : ℂ) * Complex.I := by
    funext a
    apply Complex.ext <;> simp
  rw [hEq]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

/-- Embedding of `CappingDisk` onto the upper half-disk `{Im z ≥ 0}`. -/
private def hPlusInv : C(CappingDisk, CappingDisk) where
  toFun z := ⟨⟨z.1.re, (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2⟩, by
    refine norm_mk_le_one_of_abs_le_sqrt _ _ (sq_re_le_one z) ?_
    have him := abs_le.1 (abs_im_le_sqrt z)
    rw [abs_le]
    constructor <;> linarith only [him.1, him.2, Real.sqrt_nonneg (1 - z.1.re ^ 2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_complex_mk (Complex.continuous_re.comp continuous_subtype_val) ?_
    exact (((Complex.continuous_im.comp continuous_subtype_val).add
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((Complex.continuous_re.comp continuous_subtype_val).pow 2)))).div_const 2)

/-- Embedding of `CappingDisk` onto the lower half-disk `{Im z ≤ 0}`. -/
private def hMinusInv : C(CappingDisk, CappingDisk) where
  toFun z := ⟨⟨z.1.re, (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2⟩, by
    refine norm_mk_le_one_of_abs_le_sqrt _ _ (sq_re_le_one z) ?_
    have him := abs_le.1 (abs_im_le_sqrt z)
    rw [abs_le]
    constructor <;> linarith only [him.1, him.2, Real.sqrt_nonneg (1 - z.1.re ^ 2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_complex_mk (Complex.continuous_re.comp continuous_subtype_val) ?_
    exact (((Complex.continuous_im.comp continuous_subtype_val).sub
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((Complex.continuous_re.comp continuous_subtype_val).pow 2)))).div_const 2)

/-- Total map stretching the upper half-disk onto `CappingDisk`, sending `{Im ≤ 0}` to the lower arc. -/
private def hPlus : C(CappingDisk, CappingDisk) where
  toFun z := ⟨⟨z.1.re, 2 * max 0 z.1.im - Real.sqrt (1 - z.1.re ^ 2)⟩, by
    refine norm_mk_le_one_of_abs_le_sqrt _ _ (sq_re_le_one z) ?_
    have him := abs_le.1 (abs_im_le_sqrt z)
    have hmax_lo : 0 ≤ max 0 z.1.im := le_max_left _ _
    have hmax_hi : max 0 z.1.im ≤ Real.sqrt (1 - z.1.re ^ 2) :=
      max_le (Real.sqrt_nonneg _) him.2
    rw [abs_le]
    constructor <;> linarith only [hmax_lo, hmax_hi]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_complex_mk (Complex.continuous_re.comp continuous_subtype_val) ?_
    exact (continuous_const.mul (continuous_const.max
      (Complex.continuous_im.comp continuous_subtype_val))).sub
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((Complex.continuous_re.comp continuous_subtype_val).pow 2)))

/-- Total map stretching the lower half-disk onto `CappingDisk`, sending `{Im ≥ 0}` to the upper arc. -/
private def hMinus : C(CappingDisk, CappingDisk) where
  toFun z := ⟨⟨z.1.re, 2 * min 0 z.1.im + Real.sqrt (1 - z.1.re ^ 2)⟩, by
    refine norm_mk_le_one_of_abs_le_sqrt _ _ (sq_re_le_one z) ?_
    have him := abs_le.1 (abs_im_le_sqrt z)
    have hmin_hi : min 0 z.1.im ≤ 0 := min_le_left _ _
    have hmin_lo : -Real.sqrt (1 - z.1.re ^ 2) ≤ min 0 z.1.im :=
      le_min (neg_nonpos.2 (Real.sqrt_nonneg _)) him.1
    rw [abs_le]
    constructor <;> linarith only [hmin_lo, hmin_hi]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_complex_mk (Complex.continuous_re.comp continuous_subtype_val) ?_
    exact (continuous_const.mul (continuous_const.min
      (Complex.continuous_im.comp continuous_subtype_val))).add
      (Real.continuous_sqrt.comp (continuous_const.sub
        ((Complex.continuous_re.comp continuous_subtype_val).pow 2)))

private theorem norm_eq_one_of_im_sq (x y : ℝ) (hx : x ^ 2 ≤ 1)
    (hy : y = Real.sqrt (1 - x ^ 2) ∨ y = -Real.sqrt (1 - x ^ 2)) :
    ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  have hnonneg : 0 ≤ 1 - x ^ 2 := by linarith only [hx]
  have hy2 : y ^ 2 = 1 - x ^ 2 := by
    rcases hy with rfl | rfl
    · exact Real.sq_sqrt hnonneg
    · rw [neg_sq, Real.sq_sqrt hnonneg]
  have hns : Complex.normSq (⟨x, y⟩ : ℂ) = 1 := by
    rw [Complex.normSq_apply]
    nlinarith
  have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [complex_sq_norm]
    exact hns
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

private theorem hPlus_im_zero_norm (z : CappingDisk) (hz : z.1.im = 0) :
    ‖(hPlus z).1‖ = 1 := by
  change ‖(⟨z.1.re, 2 * max 0 z.1.im - Real.sqrt (1 - z.1.re ^ 2)⟩ : ℂ)‖ = 1
  rw [hz, max_self, mul_zero, zero_sub]
  exact norm_eq_one_of_im_sq z.1.re _ (sq_re_le_one z) (Or.inr rfl)

private theorem hMinus_im_zero_norm (z : CappingDisk) (hz : z.1.im = 0) :
    ‖(hMinus z).1‖ = 1 := by
  change ‖(⟨z.1.re, 2 * min 0 z.1.im + Real.sqrt (1 - z.1.re ^ 2)⟩ : ℂ)‖ = 1
  rw [hz, min_self, mul_zero, zero_add]
  exact norm_eq_one_of_im_sq z.1.re _ (sq_re_le_one z) (Or.inl rfl)

private theorem hPlus_boundary (z : CappingDisk) (hz : ‖z.1‖ = 1) (him : 0 ≤ z.1.im) :
    hPlus z = z := by
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [complex_sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have hrt : Real.sqrt (1 - z.1.re ^ 2) = z.1.im := by
    rw [show 1 - z.1.re ^ 2 = z.1.im ^ 2 by linarith only [hsq], Real.sqrt_sq him]
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change 2 * max 0 z.1.im - Real.sqrt (1 - z.1.re ^ 2) = z.1.im
    rw [max_eq_right him, hrt]
    ring

private theorem hMinus_boundary (z : CappingDisk) (hz : ‖z.1‖ = 1) (him : z.1.im ≤ 0) :
    hMinus z = z := by
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [complex_sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have hrt : Real.sqrt (1 - z.1.re ^ 2) = -z.1.im := by
    have hneg : 0 ≤ -z.1.im := by linarith only [him]
    rw [show 1 - z.1.re ^ 2 = (-z.1.im) ^ 2 by nlinarith only [hsq], Real.sqrt_sq hneg]
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change 2 * min 0 z.1.im + Real.sqrt (1 - z.1.re ^ 2) = z.1.im
    rw [min_eq_right him, hrt]
    ring

private theorem hPlusInv_im_nonneg (z : CappingDisk) : 0 ≤ (hPlusInv z).1.im := by
  have him := abs_le.1 (abs_im_le_sqrt z)
  change 0 ≤ (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2
  linarith only [him.1]

private theorem hMinusInv_im_nonpos (z : CappingDisk) : (hMinusInv z).1.im ≤ 0 := by
  have him := abs_le.1 (abs_im_le_sqrt z)
  change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 ≤ 0
  linarith only [him.2]

private theorem hPlus_hPlusInv (z : CappingDisk) : hPlus (hPlusInv z) = z := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · have hnn : 0 ≤ (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2 := hPlusInv_im_nonneg z
    change 2 * max 0 ((z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2) -
        Real.sqrt (1 - z.1.re ^ 2) = z.1.im
    rw [max_eq_right hnn]
    ring

private theorem hMinus_hMinusInv (z : CappingDisk) : hMinus (hMinusInv z) = z := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · have hnp : (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 ≤ 0 := hMinusInv_im_nonpos z
    change 2 * min 0 ((z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2) +
        Real.sqrt (1 - z.1.re ^ 2) = z.1.im
    rw [min_eq_right hnp]
    ring

/-- Pinch two based disks `u, v : BasedDisk x` into one along the diameter `[-1, 1]`. -/
private def pinchCap {x : X} (u v : BasedDisk x) : BasedDisk x where
  val :=
    { toFun := fun z => if 0 ≤ z.1.im then u.val (hPlus z) else v.val (hMinus z)
      continuous_toFun := by
        refine Continuous.if_le (u.val.continuous.comp hPlus.continuous)
          (v.val.continuous.comp hMinus.continuous) continuous_const
          (Complex.continuous_im.comp continuous_subtype_val) ?_
        intro z hz
        have him : z.1.im = 0 := hz.symm
        have hu : u.val (hPlus z) = x :=
          u.property ⟨(hPlus z).1, hPlus_im_zero_norm z him⟩
        have hv : v.val (hMinus z) = x :=
          v.property ⟨(hMinus z).1, hMinus_im_zero_norm z him⟩
        exact hu.trans hv.symm }
  property z := by
    change (if 0 ≤ z.1.im then u.val (hPlus (boundaryPoint z)) else v.val (hMinus (boundaryPoint z))) = x
    split_ifs with h
    · rw [hPlus_boundary (boundaryPoint z) z.2 h]
      exact u.property z
    · rw [hMinus_boundary (boundaryPoint z) z.2 (le_of_not_ge h)]
      exact v.property z

private theorem pinchCap_comp_hPlusInv {x : X} (u v : BasedDisk x) :
    (pinchCap u v).val.comp hPlusInv = u.val := by
  refine ContinuousMap.ext fun z => ?_
  change (if 0 ≤ (hPlusInv z).1.im then u.val (hPlus (hPlusInv z)) else v.val (hMinus (hPlusInv z))) =
    u.val z
  rw [if_pos (hPlusInv_im_nonneg z), hPlus_hPlusInv]

private theorem pinchCap_comp_hMinusInv {x : X} (u v : BasedDisk x) :
    (pinchCap u v).val.comp hMinusInv = v.val := by
  refine ContinuousMap.ext fun z => ?_
  change (if 0 ≤ (hMinusInv z).1.im then u.val (hPlus (hMinusInv z)) else v.val (hMinus (hMinusInv z))) =
    v.val z
  split_ifs with h
  · have him0 : (hMinusInv z).1.im = 0 := le_antisymm (hMinusInv_im_nonpos z) h
    have hu : u.val (hPlus (hMinusInv z)) = x :=
      u.property ⟨(hPlus (hMinusInv z)).1, hPlus_im_zero_norm _ him0⟩
    have hz1 : ‖z.1‖ = 1 := by
      have him_eq : z.1.im = Real.sqrt (1 - z.1.re ^ 2) := by
        change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 = 0 at him0
        linarith only [him0]
      exact norm_eq_one_of_im_sq z.1.re z.1.im (sq_re_le_one z) (Or.inl him_eq)
    have hv : v.val z = x := v.property ⟨z.1, hz1⟩
    exact hu.trans hv.symm
  · rw [hMinus_hMinusInv]

private theorem pinchCap_eq_const_of_bdry_or_real {x : X} (u v : BasedDisk x)
    (z : CappingDisk) (hz : ‖z.1‖ = 1 ∨ z.1.im = 0) :
    (pinchCap u v).val z = x := by
  rcases hz with hnorm | him0
  · exact (pinchCap u v).property ⟨z.1, hnorm⟩
  · change (if 0 ≤ z.1.im then u.val (hPlus z) else v.val (hMinus z)) = x
    rw [him0, if_pos le_rfl]
    exact u.property ⟨(hPlus z).1, hPlus_im_zero_norm z him0⟩

private theorem hPlusInv_on_circle (z : CappingDisk) (hz : ‖z.1‖ = 1) :
    ‖(hPlusInv z).1‖ = 1 ∨ (hPlusInv z).1.im = 0 := by
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [complex_sq_norm, Complex.normSq_apply] at h1
    nlinarith
  by_cases him : 0 ≤ z.1.im
  · left
    have hrt : Real.sqrt (1 - z.1.re ^ 2) = z.1.im := by
      rw [show 1 - z.1.re ^ 2 = z.1.im ^ 2 by linarith only [hsq], Real.sqrt_sq him]
    have hEq : hPlusInv z = z := by
      apply Subtype.ext
      apply Complex.ext
      · rfl
      · change (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2 = z.1.im
        rw [hrt]
        ring
    rw [hEq]
    exact hz
  · right
    have hneg : 0 ≤ -z.1.im := by linarith only [him]
    have hrt : Real.sqrt (1 - z.1.re ^ 2) = -z.1.im := by
      rw [show 1 - z.1.re ^ 2 = (-z.1.im) ^ 2 by nlinarith only [hsq], Real.sqrt_sq hneg]
    change (z.1.im + Real.sqrt (1 - z.1.re ^ 2)) / 2 = 0
    rw [hrt]
    ring

private theorem hMinusInv_on_circle (z : CappingDisk) (hz : ‖z.1‖ = 1) :
    ‖(hMinusInv z).1‖ = 1 ∨ (hMinusInv z).1.im = 0 := by
  have hsq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [hz, one_pow]
    rw [complex_sq_norm, Complex.normSq_apply] at h1
    nlinarith
  by_cases him : z.1.im ≤ 0
  · left
    have hneg : 0 ≤ -z.1.im := by linarith only [him]
    have hrt : Real.sqrt (1 - z.1.re ^ 2) = -z.1.im := by
      rw [show 1 - z.1.re ^ 2 = (-z.1.im) ^ 2 by nlinarith only [hsq], Real.sqrt_sq hneg]
    have hEq : hMinusInv z = z := by
      apply Subtype.ext
      apply Complex.ext
      · rfl
      · change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 = z.1.im
        rw [hrt]
        ring
    rw [hEq]
    exact hz
  · right
    have hpos : 0 ≤ z.1.im := by linarith only [him]
    have hrt : Real.sqrt (1 - z.1.re ^ 2) = z.1.im := by
      rw [show 1 - z.1.re ^ 2 = z.1.im ^ 2 by linarith only [hsq], Real.sqrt_sq hpos]
    change (z.1.im - Real.sqrt (1 - z.1.re ^ 2)) / 2 = 0
    rw [hrt]
    ring

private def rimSplit : Simplex 2 CappingDisk where
  toFun p := boundaryPoint (circleModel (Circle.exp (2 * Real.pi * (p.1 1 / 2 + p.1 2))))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hbp.comp (circleModel.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul ((((continuous_apply 1).comp continuous_subtype_val).div_const 2).add
        ((continuous_apply 2).comp continuous_subtype_val)))))

private def upperArc : Simplex 1 CappingDisk where
  toFun p := boundaryPoint (circleModel (Circle.exp (Real.pi * p.1 1)))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hbp.comp (circleModel.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))))

private def lowerArc : Simplex 1 CappingDisk where
  toFun p := boundaryPoint (circleModel (Circle.exp (Real.pi * (1 + p.1 1))))
  continuous_toFun := by
    have hbp : Continuous boundaryPoint := Continuous.subtype_mk continuous_subtype_val _
    exact hbp.comp (circleModel.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul (continuous_const.add ((continuous_apply 1).comp continuous_subtype_val)))))

private def diamFwd : Simplex 1 CappingDisk where
  toFun p := ⟨(Real.cos (Real.pi * p.1 0) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)))

private def diamBwd : Simplex 1 CappingDisk where
  toFun p := ⟨(Real.cos (Real.pi * p.1 1) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))

private def diamFiller : Simplex 2 CappingDisk where
  toFun p := ⟨(Real.cos (Real.pi * p.1 1) : ℂ), by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))

private theorem rimSplit_face0 : rimSplit.comp (faceMap 1 0) = lowerArc := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  change (Circle.exp (2 * Real.pi * (p.1 0 / 2 + p.1 1)) : ℂ) =
    (Circle.exp (Real.pi * (1 + p.1 1)) : ℂ)
  congr 2
  have h0 : p.1 0 = 1 - p.1 1 := by linarith only [hsum]
  rw [h0]
  ring

private theorem rimSplit_face1 : rimSplit.comp (faceMap 1 1) = rim := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change (Circle.exp (2 * Real.pi * (0 / 2 + p.1 1)) : ℂ) = (Circle.exp (2 * Real.pi * p.1 1) : ℂ)
  congr 2
  ring

private theorem rimSplit_face2 : rimSplit.comp (faceMap 1 2) = upperArc := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change (Circle.exp (2 * Real.pi * (p.1 1 / 2 + 0)) : ℂ) = (Circle.exp (Real.pi * p.1 1) : ℂ)
  congr 2
  ring

private theorem circleExp_re_im (θ : ℝ) :
    ((Circle.exp θ : ℂ)).re = Real.cos θ ∧ ((Circle.exp θ : ℂ)).im = Real.sin θ := by
  change (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ ∧
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ
  exact ⟨Complex.exp_ofReal_mul_I_re θ, Complex.exp_ofReal_mul_I_im θ⟩

private theorem hPlusInv_upperArc : hPlusInv.comp upperArc = upperArc := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have h0 : 0 ≤ p.1 0 := p.2.1 0
  have h1 : 0 ≤ p.1 1 := p.2.1 1
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  have hθ0 : 0 ≤ Real.pi * p.1 1 := mul_nonneg (le_of_lt Real.pi_pos) h1
  have hθ1 : Real.pi * p.1 1 ≤ Real.pi := by nlinarith only [Real.pi_pos, h0, hsum]
  have hsin : 0 ≤ Real.sin (Real.pi * p.1 1) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have hreim := circleExp_re_im (Real.pi * p.1 1)
  have hrt : Real.sqrt (1 - Real.cos (Real.pi * p.1 1) ^ 2) = Real.sin (Real.pi * p.1 1) := by
    rw [show 1 - Real.cos (Real.pi * p.1 1) ^ 2 = Real.sin (Real.pi * p.1 1) ^ 2 by
      linarith only [Real.sin_sq_add_cos_sq (Real.pi * p.1 1)], Real.sqrt_sq hsin]
  apply Complex.ext
  · rfl
  · change ((upperArc p).1.im + Real.sqrt (1 - (upperArc p).1.re ^ 2)) / 2 = (upperArc p).1.im
    have hre : (upperArc p).1.re = Real.cos (Real.pi * p.1 1) := hreim.1
    have him : (upperArc p).1.im = Real.sin (Real.pi * p.1 1) := hreim.2
    rw [hre, him, hrt]
    ring

private theorem hPlusInv_lowerArc : hPlusInv.comp lowerArc = diamFwd := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have h0 : 0 ≤ p.1 0 := p.2.1 0
  have h1 : 0 ≤ p.1 1 := p.2.1 1
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  have hθ0 : 0 ≤ Real.pi * p.1 1 := mul_nonneg (le_of_lt Real.pi_pos) h1
  have hθ1 : Real.pi * p.1 1 ≤ Real.pi := by nlinarith only [Real.pi_pos, h0, hsum]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * p.1 1) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have hangle : Real.pi * (1 + p.1 1) = Real.pi * p.1 1 + Real.pi := by ring
  have hreim := circleExp_re_im (Real.pi * (1 + p.1 1))
  have hcos : Real.cos (Real.pi * (1 + p.1 1)) = Real.cos (Real.pi * p.1 0) := by
    have h0eq : p.1 0 = 1 - p.1 1 := by linarith only [hsum]
    rw [hangle, Real.cos_add_pi, h0eq, show Real.pi * (1 - p.1 1) = Real.pi - Real.pi * p.1 1 by ring,
      Real.cos_pi_sub]
  have hsin : Real.sin (Real.pi * (1 + p.1 1)) = -Real.sin (Real.pi * p.1 1) := by
    rw [hangle, Real.sin_add_pi]
  have hrt : Real.sqrt (1 - Real.cos (Real.pi * (1 + p.1 1)) ^ 2) = Real.sin (Real.pi * p.1 1) := by
    rw [show 1 - Real.cos (Real.pi * (1 + p.1 1)) ^ 2 = Real.sin (Real.pi * (1 + p.1 1)) ^ 2 by
      linarith only [Real.sin_sq_add_cos_sq (Real.pi * (1 + p.1 1))], hsin, neg_sq,
      Real.sqrt_sq hsin_nn]
  apply Complex.ext
  · change (lowerArc p).1.re = Real.cos (Real.pi * p.1 0)
    exact hreim.1.trans hcos
  · change ((lowerArc p).1.im + Real.sqrt (1 - (lowerArc p).1.re ^ 2)) / 2 = 0
    have hre : (lowerArc p).1.re = Real.cos (Real.pi * (1 + p.1 1)) := hreim.1
    have him : (lowerArc p).1.im = Real.sin (Real.pi * (1 + p.1 1)) := hreim.2
    rw [hre, him, hrt, hsin]
    ring

private theorem hMinusInv_lowerArc : hMinusInv.comp lowerArc = lowerArc := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have h0 : 0 ≤ p.1 0 := p.2.1 0
  have h1 : 0 ≤ p.1 1 := p.2.1 1
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  have hθ0 : 0 ≤ Real.pi * p.1 1 := mul_nonneg (le_of_lt Real.pi_pos) h1
  have hθ1 : Real.pi * p.1 1 ≤ Real.pi := by nlinarith only [Real.pi_pos, h0, hsum]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * p.1 1) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have hangle : Real.pi * (1 + p.1 1) = Real.pi * p.1 1 + Real.pi := by ring
  have hreim := circleExp_re_im (Real.pi * (1 + p.1 1))
  have hsin : Real.sin (Real.pi * (1 + p.1 1)) = -Real.sin (Real.pi * p.1 1) := by
    rw [hangle, Real.sin_add_pi]
  have hrt : Real.sqrt (1 - Real.cos (Real.pi * (1 + p.1 1)) ^ 2) = Real.sin (Real.pi * p.1 1) := by
    rw [show 1 - Real.cos (Real.pi * (1 + p.1 1)) ^ 2 = Real.sin (Real.pi * (1 + p.1 1)) ^ 2 by
      linarith only [Real.sin_sq_add_cos_sq (Real.pi * (1 + p.1 1))], hsin, neg_sq,
      Real.sqrt_sq hsin_nn]
  apply Complex.ext
  · rfl
  · change ((lowerArc p).1.im - Real.sqrt (1 - (lowerArc p).1.re ^ 2)) / 2 = (lowerArc p).1.im
    have hre : (lowerArc p).1.re = Real.cos (Real.pi * (1 + p.1 1)) := hreim.1
    have him : (lowerArc p).1.im = Real.sin (Real.pi * (1 + p.1 1)) := hreim.2
    rw [hre, him, hrt, hsin]
    ring

private theorem hMinusInv_upperArc : hMinusInv.comp upperArc = diamBwd := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  have h0 : 0 ≤ p.1 0 := p.2.1 0
  have h1 : 0 ≤ p.1 1 := p.2.1 1
  have hsum : p.1 0 + p.1 1 = 1 := by
    have := p.2.2
    rw [Fin.sum_univ_two] at this
    exact this
  have hθ0 : 0 ≤ Real.pi * p.1 1 := mul_nonneg (le_of_lt Real.pi_pos) h1
  have hθ1 : Real.pi * p.1 1 ≤ Real.pi := by nlinarith only [Real.pi_pos, h0, hsum]
  have hsin : 0 ≤ Real.sin (Real.pi * p.1 1) := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ1
  have hreim := circleExp_re_im (Real.pi * p.1 1)
  have hrt : Real.sqrt (1 - Real.cos (Real.pi * p.1 1) ^ 2) = Real.sin (Real.pi * p.1 1) := by
    rw [show 1 - Real.cos (Real.pi * p.1 1) ^ 2 = Real.sin (Real.pi * p.1 1) ^ 2 by
      linarith only [Real.sin_sq_add_cos_sq (Real.pi * p.1 1)], Real.sqrt_sq hsin]
  apply Complex.ext
  · change (upperArc p).1.re = Real.cos (Real.pi * p.1 1)
    exact hreim.1
  · change ((upperArc p).1.im - Real.sqrt (1 - (upperArc p).1.re ^ 2)) / 2 = 0
    have hre : (upperArc p).1.re = Real.cos (Real.pi * p.1 1) := hreim.1
    have him : (upperArc p).1.im = Real.sin (Real.pi * p.1 1) := hreim.2
    rw [hre, him, hrt]
    ring

private theorem diamFiller_face0 : diamFiller.comp (faceMap 1 0) = diamFwd := rfl

private theorem diamFiller_face1 : diamFiller.comp (faceMap 1 1) = constSimplex 1 diskOne := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  change (Real.cos (Real.pi * 0) : ℂ) = 1
  simp

private theorem diamFiller_face2 : diamFiller.comp (faceMap 1 2) = diamBwd := rfl

theorem add_mem_spherical (D : DiskChain) (x : X) {a b : GW.H₂ X}
    (ha : a ∈ spherical D x) (hb : b ∈ spherical D x) :
    a + b ∈ spherical D x := by
  rcases ha with ⟨_, u, rfl, rfl⟩
  rcases hb with ⟨_, v, rfl, rfl⟩
  let w : BasedDisk x := pinchCap u v
  refine ⟨Quot.mk _ w, w, rfl, ?_⟩
  let filler : Chain 2 CappingDisk :=
    Finsupp.single (hPlusInv.comp rimSplit) 1 +
    Finsupp.single (hMinusInv.comp rimSplit) 1 -
    Finsupp.single rimSplit 1 -
    Finsupp.single diamFiller 1 -
    Finsupp.single (constSimplex 2 diskOne) 1
  let c : Chain 2 CappingDisk :=
    D.chain - pushChain hPlusInv 2 D.chain - pushChain hMinusInv 2 D.chain - filler
  have hbd_rimSplit : boundary 2 (Finsupp.single rimSplit 1) =
      Finsupp.single lowerArc 1 - Finsupp.single rim 1 + Finsupp.single upperArc 1 := by
    change boundaryPos 1 (Finsupp.single rimSplit 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, rimSplit_face0, rimSplit_face1, rimSplit_face2,
      Finsupp.single_neg]
    abel
  have hbd_plus : boundary 2 (Finsupp.single (hPlusInv.comp rimSplit) 1) =
      Finsupp.single diamFwd 1 - Finsupp.single (hPlusInv.comp rim) 1 + Finsupp.single upperArc 1 := by
    rw [← pushChain_single, boundary_pushChain, hbd_rimSplit]
    simp only [map_add, map_sub, pushChain_single, hPlusInv_lowerArc, hPlusInv_upperArc]
  have hbd_minus : boundary 2 (Finsupp.single (hMinusInv.comp rimSplit) 1) =
      Finsupp.single lowerArc 1 - Finsupp.single (hMinusInv.comp rim) 1 + Finsupp.single diamBwd 1 := by
    rw [← pushChain_single, boundary_pushChain, hbd_rimSplit]
    simp only [map_add, map_sub, pushChain_single, hMinusInv_lowerArc, hMinusInv_upperArc]
  have hbd_diam : boundary 2 (Finsupp.single diamFiller 1) =
      Finsupp.single diamFwd 1 - Finsupp.single (constSimplex 1 diskOne) 1 +
        Finsupp.single diamBwd 1 := by
    change boundaryPos 1 (Finsupp.single diamFiller 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, diamFiller_face0, diamFiller_face1,
      diamFiller_face2, Finsupp.single_neg]
    abel
  have hcyc : boundary 2 c = 0 := by
    have hpD : boundary 2 (pushChain hPlusInv 2 D.chain) =
        Finsupp.single (hPlusInv.comp rim) 1 := by
      rw [boundary_pushChain, D.oriented, pushChain_single]
    have hmD : boundary 2 (pushChain hMinusInv 2 D.chain) =
        Finsupp.single (hMinusInv.comp rim) 1 := by
      rw [boundary_pushChain, D.oriented, pushChain_single]
    simp only [c, filler, map_sub, map_add, D.oriented, hpD, hmD, hbd_plus, hbd_minus,
      hbd_rimSplit, hbd_diam, boundary_constSimplex2]
    abel
  have hsum : chainSum 2 c = 0 := by
    simp only [c, filler, map_sub, map_add, chainSum_pushChain, chainSum_diskChain D, chainSum_single]
    ring
  obtain ⟨b3, hb3⟩ := disk_cycle_is_boundary c hcyc hsum
  have hw_rimSplit : w.val.comp rimSplit = constSimplex 2 x :=
    ContinuousMap.ext fun p => pinchCap_eq_const_of_bdry_or_real u v _
      (Or.inl (by change ‖(Circle.exp _ : ℂ)‖ = 1; rw [← dist_zero_right]; exact (Circle.exp _).2))
  have hw_plus : w.val.comp (hPlusInv.comp rimSplit) = constSimplex 2 x :=
    ContinuousMap.ext fun p => pinchCap_eq_const_of_bdry_or_real u v _
      (hPlusInv_on_circle (rimSplit p)
        (by change ‖(Circle.exp _ : ℂ)‖ = 1; rw [← dist_zero_right]; exact (Circle.exp _).2))
  have hw_minus : w.val.comp (hMinusInv.comp rimSplit) = constSimplex 2 x :=
    ContinuousMap.ext fun p => pinchCap_eq_const_of_bdry_or_real u v _
      (hMinusInv_on_circle (rimSplit p)
        (by change ‖(Circle.exp _ : ℂ)‖ = 1; rw [← dist_zero_right]; exact (Circle.exp _).2))
  have hw_diam : w.val.comp diamFiller = constSimplex 2 x :=
    ContinuousMap.ext fun p => pinchCap_eq_const_of_bdry_or_real u v _
      (Or.inr (Complex.ofReal_im (Real.cos (Real.pi * p.1 1))))
  have hw_one : w.val.comp (constSimplex 2 diskOne) = constSimplex 2 x :=
    ContinuousMap.ext fun _ => pinchCap_eq_const_of_bdry_or_real u v diskOne (Or.inl (by simp [diskOne]))
  rw [gluedClass, gluedClass, gluedClass, relClass, relClass, relClass,
    ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  refine (mem_relBoundaries_empty_iff _).2 ⟨pushChain w.val 3 b3, ?_⟩
  have hpush : boundaryPos 2 (pushChain w.val 3 b3) = pushChain w.val 2 c := by
    calc boundaryPos 2 (pushChain w.val 3 b3)
        = boundary 3 (pushChain w.val 3 b3) := rfl
      _ = pushChain w.val 2 (boundary 3 b3) := boundary_pushChain w.val 3 b3
      _ = pushChain w.val 2 c := by rw [show boundary 3 b3 = boundaryPos 2 b3 from rfl, hb3]
  rw [hpush]
  simp only [c, filler, map_sub, map_add, pushChain_single, hw_plus, hw_minus, hw_rimSplit,
    hw_diam, hw_one, ← pushChain_comp]
  dsimp only [w]
  rw [pinchCap_comp_hPlusInv, pinchCap_comp_hMinusInv]
  change (diskChain D (pinchCap u v) - diskChain D u - diskChain D v -
      (Finsupp.single (constSimplex 2 x) 1 + Finsupp.single (constSimplex 2 x) 1 -
        Finsupp.single (constSimplex 2 x) 1 - Finsupp.single (constSimplex 2 x) 1 -
        Finsupp.single (constSimplex 2 x) 1)) =
    (diskChain D (pinchCap u v) - diskChain D (constantCap x)) -
      ((diskChain D u - diskChain D (constantCap x)) +
        (diskChain D v - diskChain D (constantCap x)))
  rw [diskChain_constantCap D x]
  abel

theorem sphereGroup_eq_spherical (D : DiskChain) (x : X) :
    (sphereGroup D x : Set (GW.H₂ X)) = spherical D x := by
  let S : AddSubgroup (GW.H₂ X) :=
    { carrier := spherical D x
      zero_mem' := zero_mem_spherical D x
      add_mem' := fun ha hb => add_mem_spherical D x ha hb
      neg_mem' := fun ha => neg_mem_spherical D x ha }
  have hEq : sphereGroup D x = S := AddSubgroup.closure_eq S
  exact congrArg SetLike.coe hEq

/-- Complete proof of `SphereImageStatement X` for any topological space `X`. -/
theorem sphereImage_proved (X : Type) [TopologicalSpace X] : SphereImageStatement X := by
  refine ⟨nonempty_diskChain, fun D x => ?_⟩
  refine ⟨hurewiczGraph_existsUnique D x, sphereGroup_eq_spherical D x, ?_⟩
  intro D' γ u v
  exact gluedClass_indep D D' u v

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage

end
