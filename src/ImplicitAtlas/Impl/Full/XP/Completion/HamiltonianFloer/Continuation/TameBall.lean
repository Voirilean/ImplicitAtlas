import Mathlib
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import ImplicitAtlas.Impl.Full.GW.TamePath.Fiber
import ImplicitAtlas.Impl.Full.GW.TamePath.Chart

/-!
# Smooth diffeomorphism between `om`-tame complex structures and `J₀`-antilinear endomorphisms

On a finite-dimensional real symplectic vector space `(E, om)` equipped with an `om`-compatible
complex structure `J₀` (so `g₀(u, v) = om(u, J₀ v)` is a symmetric positive-definite inner product),
we construct explicit mutually inverse `C^∞` maps between:
* the space of `om`-tame complex structures `J` (`J² = -1`, `om(v, J v) > 0` for `v ≠ 0`), and
* the unconstrained real vector space of `J₀`-antilinear endomorphisms `B` (`J₀ B = -B J₀`).

The bijection is the composition of:
1. The Cayley transform `J ↦ A = (J + J₀)⁻¹ (J - J₀)` with inverse `A ↦ (1 - A) J₀ (1 - A)⁻¹`,
   mapping `om`-tame `J` onto the open `g₀`-operator-norm unit ball `{A | J₀ A = -A J₀, 1 - A* A > 0}`.
2. The polar diffeomorphism `A ↦ B = A (1 - A* A)^{-1/2}` with inverse
   `B ↦ A = B (1 + B* B)^{-1/2}`, where the positive-definite `g₀`-self-adjoint square root
   `sqrtPos` is proved `C^∞` in `(om, J₀, M)` via the Inverse Function Theorem applied to `P ↦ P²`.

Both maps are equivariant under conjugation by any `C : E ≃L[ℝ] E`, so they descend canonically to
smooth bundle maps on any closed symplectic manifold `M`.
-/

noncomputable section

open scoped Classical ContDiff Topology BigOperators RealInnerProductSpace
open Set Filter
open ImplicitAtlas.Impl.Full.GW.TamePath.Fiber (inv_unique conj_inv)
open ImplicitAtlas.Impl.Full.GW.TamePath.Chart (contDiffOn_ring_inverse)

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.TameBall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convert a continuous bilinear map `E →L[ℝ] E →L[ℝ] ℝ` to a bilinear `LinearMap`. -/
def clmBilin (om : E →L[ℝ] E →L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (om u).toLinearMap
  map_add' u₁ u₂ := by ext v; simp
  map_smul' c u := by ext v; simp

theorem isUnit_ringInverse {X : E →L[ℝ] E} (hu : IsUnit X) : IsUnit (Ring.inverse X) :=
  ⟨Units.mk (Ring.inverse X) X (Ring.inverse_mul_cancel X hu) (Ring.mul_inverse_cancel X hu), rfl⟩

/-- Pointwise compatibility data `(om, J₀)` on a finite-dimensional real vector space `E`. -/
structure CompatData (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ : E →L[ℝ] E) : Prop where
  skew : ∀ v w, om v w = -om w v
  sq : ∀ v, J₀ (J₀ v) = -v
  pos : ∀ v, v ≠ 0 → 0 < om v (J₀ v)
  symm : ∀ v w, om v (J₀ w) = om w (J₀ v)

/-- Pointwise `om`-tameness of a complex structure `J` on `E`. -/
structure TameData (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J : E →L[ℝ] E) : Prop where
  sq : ∀ v, J (J v) = -v
  pos : ∀ v, v ≠ 0 → 0 < om v (J v)

/-- `M` is `g₀`-self-adjoint and strictly positive definite for `g₀(u, v) = om(u, J₀ v)`. -/
structure IsPosSelfAdj (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ : E →L[ℝ] E) (M : E →L[ℝ] E) : Prop where
  symm : ∀ u v, om (M u) (J₀ v) = om u (J₀ (M v))
  pos : ∀ v, v ≠ 0 → 0 < om (M v) (J₀ v)

section MetricAndAdjoint

/-- Fixed basis-induced Euclidean inner product on `E` (only used as an auxiliary coordinate frame
for proving smoothness of the `g₀`-adjoint). -/
def auxDot (u v : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v i

/-- The matrix/operator `G` representing `g₀(u, v) = om(u, J₀ v)` in the auxiliary frame:
`auxDot u (metricOp om J₀ v) = om u (J₀ v)`. -/
def metricOp (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ : E →L[ℝ] E) : E →L[ℝ] E :=
  let b := Module.finBasis ℝ E
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ i : Fin (Module.finrank ℝ E), om (b i) (J₀ v) • b i
      map_add' := fun v₁ v₂ => by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }

theorem auxDot_metricOp (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ : E →L[ℝ] E) (u v : E) :
    auxDot u (metricOp om J₀ v) = om u (J₀ v) := by
  let b := Module.finBasis ℝ E
  have hrepr : ∀ i, b.repr (metricOp om J₀ v) i = om (b i) (J₀ v) := by
    intro i
    change b.repr (∑ j, om (b j) (J₀ v) • b j) i = om (b i) (J₀ v)
    rw [map_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne hji, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  unfold auxDot
  dsimp only [b] at hrepr
  simp_rw [hrepr]
  have hu : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The `auxDot`-transpose of a continuous linear endomorphism of `E`. -/
def auxTrans (A : E →L[ℝ] E) : E →L[ℝ] E :=
  let b := Module.finBasis ℝ E
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ i : Fin (Module.finrank ℝ E), auxDot (A (b i)) v • b i
      map_add' := fun v₁ v₂ => by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← add_smul]
        congr 1
        unfold auxDot
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        unfold auxDot
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
          ← Finset.mul_sum] }

theorem auxDot_auxTrans (A : E →L[ℝ] E) (u v : E) :
    auxDot u (auxTrans A v) = auxDot (A u) v := by
  let b := Module.finBasis ℝ E
  have hrepr : ∀ i, b.repr (auxTrans A v) i = auxDot (A (b i)) v := by
    intro i
    change b.repr (∑ j, auxDot (A (b j)) v • b j) i = auxDot (A (b i)) v
    rw [map_sum, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hji
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_of_ne hji, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  unfold auxDot
  dsimp only [b] at hrepr
  simp_rw [hrepr]
  have hu : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold auxDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [b]
  ring

/-- `auxTrans` as a continuous linear map `(E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)`. -/
def auxTransCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  let b := Module.finBasis ℝ E
  LinearMap.toContinuousLinearMap
    { toFun := auxTrans
      map_add' := fun A B => by
        ext v
        change (∑ i, auxDot (A (b i) + B (b i)) v • b i) =
          (∑ i, auxDot (A (b i)) v • b i) + ∑ i, auxDot (B (b i)) v • b i
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← add_smul]
        congr 1
        unfold auxDot
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext v
        change (∑ i, auxDot (c • A (b i)) v • b i) = c • ∑ i, auxDot (A (b i)) v • b i
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul]
        congr 1
        unfold auxDot
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum] }

theorem isUnit_of_injective (L : E →L[ℝ] E) (hinj : Function.Injective L) : IsUnit L := by
  have hsurj : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  refine ⟨Units.mk L (e.symm : E →L[ℝ] E) ?_ ?_, rfl⟩
  · ext v; exact e.apply_symm_apply v
  · ext v; exact e.symm_apply_apply v

theorem metricOp_isUnit {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀) :
    IsUnit (metricOp om J₀) := by
  apply isUnit_of_injective
  intro u v huv
  by_contra hne
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := h₀.pos (u - v) hsub
  have h0 : metricOp om J₀ (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hdot := auxDot_metricOp om J₀ (u - v) (u - v)
  rw [h0] at hdot
  have hz : auxDot (u - v) 0 = 0 := by simp [auxDot]
  linarith

/-- The `g₀`-adjoint `A*` of `A : E →L[ℝ] E`, defined explicitly via `metricOp` and `auxTrans`. -/
def gAdj (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ : E →L[ℝ] E) (A : E →L[ℝ] E) : E →L[ℝ] E :=
  Ring.inverse (metricOp om J₀) * auxTrans A * metricOp om J₀

theorem gAdj_spec {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (A : E →L[ℝ] E) (u v : E) :
    om (gAdj om J₀ A u) (J₀ v) = om u (J₀ (A v)) := by
  rw [h₀.symm (gAdj om J₀ A u) v, ← auxDot_metricOp om J₀ v (gAdj om J₀ A u)]
  have hinv : metricOp om J₀ * Ring.inverse (metricOp om J₀) = 1 :=
    Ring.mul_inverse_cancel _ (metricOp_isUnit h₀)
  have hstep : metricOp om J₀ (gAdj om J₀ A u) = auxTrans A (metricOp om J₀ u) := by
    change (metricOp om J₀ * (Ring.inverse (metricOp om J₀) * auxTrans A * metricOp om J₀)) u = _
    rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
    rfl
  rw [hstep, auxDot_auxTrans, auxDot_metricOp, h₀.symm (A v) u]

theorem gAdj_unique {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {A B : E →L[ℝ] E} (h : ∀ u v, om (B u) (J₀ v) = om u (J₀ (A v))) :
    B = gAdj om J₀ A := by
  ext u
  by_contra hne
  have hdiff : B u - gAdj om J₀ A u ≠ 0 := sub_ne_zero.mpr hne
  have hpos := h₀.pos (B u - gAdj om J₀ A u) hdiff
  have h0 : om (B u - gAdj om J₀ A u) (J₀ (B u - gAdj om J₀ A u)) = 0 := by
    rw [map_sub, LinearMap.sub_apply, h u _, gAdj_spec h₀ A u _, sub_self]
  linarith

theorem gAdj_one {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀) :
    gAdj om J₀ 1 = 1 :=
  (gAdj_unique h₀ (fun _ _ => rfl)).symm

theorem gAdj_mul {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (A B : E →L[ℝ] E) :
    gAdj om J₀ (A * B) = gAdj om J₀ B * gAdj om J₀ A := by
  symm
  apply gAdj_unique h₀
  intro u v
  change om (gAdj om J₀ B (gAdj om J₀ A u)) (J₀ v) = om u (J₀ (A (B v)))
  rw [gAdj_spec h₀ B, gAdj_spec h₀ A]

theorem gAdj_sub {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (A B : E →L[ℝ] E) :
    gAdj om J₀ (A - B) = gAdj om J₀ A - gAdj om J₀ B := by
  symm
  apply gAdj_unique h₀
  intro u v
  simp only [ContinuousLinearMap.sub_apply, map_sub, LinearMap.sub_apply, gAdj_spec h₀]

theorem gAdj_add {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (A B : E →L[ℝ] E) :
    gAdj om J₀ (A + B) = gAdj om J₀ A + gAdj om J₀ B := by
  symm
  apply gAdj_unique h₀
  intro u v
  simp only [ContinuousLinearMap.add_apply, map_add, LinearMap.add_apply, gAdj_spec h₀]

theorem gAdj_J₀ {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀) :
    gAdj om J₀ J₀ = -J₀ := by
  symm
  apply gAdj_unique h₀
  intro u v
  simp only [ContinuousLinearMap.neg_apply, map_neg, LinearMap.neg_apply, h₀.sq]
  have h1 : om (J₀ u) (J₀ v) = om u v := by
    rw [h₀.symm (J₀ u) v, h₀.sq u, map_neg, h₀.skew v u, neg_neg]
  rw [h1]

theorem gAdj_anticomm {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {A : E →L[ℝ] E} (hA : J₀ * A = -A * J₀) :
    J₀ * gAdj om J₀ A = -gAdj om J₀ A * J₀ := by
  have h1 : gAdj om J₀ (J₀ * A) = gAdj om J₀ (-A * J₀) := congrArg (gAdj om J₀) hA
  have hneg : ∀ X : E →L[ℝ] E, gAdj om J₀ (-X) = -gAdj om J₀ X := by
    intro X
    symm
    apply gAdj_unique h₀
    intro u v
    simp only [ContinuousLinearMap.neg_apply, map_neg, LinearMap.neg_apply, gAdj_spec h₀]
  rw [gAdj_mul h₀, gAdj_mul h₀, gAdj_J₀ h₀, hneg] at h1
  simp only [mul_neg, neg_mul, neg_neg] at h1
  rw [neg_mul]
  exact h1.symm

theorem gAdj_conj {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (C : E ≃L[ℝ] E) (A : E →L[ℝ] E) :
    let om' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      { toFun := fun u => (om (C u)).comp C.toLinearMap
        map_add' := fun u₁ u₂ => by ext v; simp
        map_smul' := fun c u => by ext v; simp }
    let J₀' : E →L[ℝ] E := (C.symm : E →L[ℝ] E) * J₀ * (C : E →L[ℝ] E)
    gAdj om' J₀' ((C.symm : E →L[ℝ] E) * A * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * gAdj om J₀ A * (C : E →L[ℝ] E) := by
  intro om' J₀'
  have h₀' : CompatData om' J₀' :=
    { skew := fun u v => h₀.skew (C u) (C v)
      sq := fun v => by
        change C.symm (J₀ (C (C.symm (J₀ (C v))))) = -v
        rw [C.apply_symm_apply, h₀.sq, map_neg, C.symm_apply_apply]
      pos := fun v hv => by
        change 0 < om (C v) (C (C.symm (J₀ (C v))))
        rw [C.apply_symm_apply]
        exact h₀.pos (C v) (fun h => hv (C.injective (h.trans (map_zero C).symm)))
      symm := fun u v => by
        change om (C u) (C (C.symm (J₀ (C v)))) = om (C v) (C (C.symm (J₀ (C u))))
        rw [C.apply_symm_apply, C.apply_symm_apply]
        exact h₀.symm (C u) (C v) }
  symm
  apply gAdj_unique h₀'
  intro u v
  change om (C (C.symm (gAdj om J₀ A (C u)))) (C (C.symm (J₀ (C v)))) =
    om (C u) (C (C.symm (J₀ (C (C.symm (A (C v)))))))
  simp only [C.apply_symm_apply]
  exact gAdj_spec h₀ A (C u) (C v)

end MetricAndAdjoint

section PositiveSquareRoot

/-- Wrapper type carrying the inner product `g₀(u, v) = om(u, J₀ v)` without clashing with the
existing `NormedAddCommGroup E` instance. -/
structure GVec (E : Type) where
  val : E

namespace GVec

instance : AddCommGroup (GVec E) :=
  { add := fun x y => ⟨x.val + y.val⟩
    zero := ⟨0⟩
    neg := fun x => ⟨-x.val⟩
    sub := fun x y => ⟨x.val - y.val⟩
    nsmul := fun n x => ⟨n • x.val⟩
    zsmul := fun n x => ⟨n • x.val⟩
    add_assoc := fun a b c => by cases a; cases b; cases c; exact congrArg GVec.mk (add_assoc _ _ _)
    zero_add := fun a => by cases a; exact congrArg GVec.mk (zero_add _)
    add_zero := fun a => by cases a; exact congrArg GVec.mk (add_zero _)
    nsmul_zero := fun a => by cases a; exact congrArg GVec.mk (zero_nsmul _)
    nsmul_succ := fun n a => by cases a; exact congrArg GVec.mk (succ_nsmul _ _)
    zsmul_zero' := fun a => by cases a; exact congrArg GVec.mk (zero_zsmul _)
    zsmul_succ' := fun n a => by cases a; exact congrArg GVec.mk (SubNegMonoid.zsmul_succ' n _)
    zsmul_neg' := fun n a => by cases a; exact congrArg GVec.mk (SubNegMonoid.zsmul_neg' n _)
    neg_add_cancel := fun a => by cases a; exact congrArg GVec.mk (neg_add_cancel _)
    add_comm := fun a b => by cases a; cases b; exact congrArg GVec.mk (add_comm _ _)
    sub_eq_add_neg := fun a b => by cases a; cases b; exact congrArg GVec.mk (sub_eq_add_neg _ _) }

instance : Module ℝ (GVec E) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by cases x; exact congrArg GVec.mk (one_smul ℝ _)
  mul_smul a b x := by cases x; exact congrArg GVec.mk (mul_smul a b _)
  smul_zero a := congrArg GVec.mk (smul_zero a)
  smul_add a x y := by cases x; cases y; exact congrArg GVec.mk (smul_add a _ _)
  add_smul a b x := by cases x; exact congrArg GVec.mk (add_smul a b _)
  zero_smul x := by cases x; exact congrArg GVec.mk (zero_smul ℝ _)

def equiv : GVec E ≃ₗ[ℝ] E where
  toFun := GVec.val
  invFun := GVec.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (GVec E) :=
  Module.Finite.equiv equiv.symm

def innerCore {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀) :
    InnerProductSpace.Core ℝ (GVec E) where
  inner x y := om x.val (J₀ y.val)
  conj_symm x y := by simpa using h₀.symm y.val x.val
  nonneg_re x := by
    by_cases hx : x.val = 0
    · simp [hx]
    · exact (h₀.pos x.val hx).le
  definite x hx := by
    cases x with | mk v =>
    by_contra hne
    have hv : v ≠ 0 := fun h => hne (by subst h; rfl)
    exact (ne_of_gt (h₀.pos v hv)) hx
  add_left x y z := by
    change om (x.val + y.val) (J₀ z.val) = om x.val (J₀ z.val) + om y.val (J₀ z.val)
    simp
  smul_left x y r := by
    change om (r • x.val) (J₀ y.val) = r * om x.val (J₀ y.val)
    simp

end GVec

/-- Existence of a positive-definite `g₀`-self-adjoint square root via the spectral theorem. -/
theorem exists_sqrtPos {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) :
    ∃ P : E →L[ℝ] E, IsPosSelfAdj om J₀ P ∧ P * P = M := by
  let core := GVec.innerCore h₀
  letI : NormedAddCommGroup (GVec E) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (GVec E) := InnerProductSpace.ofCore core
  let MG : GVec E →ₗ[ℝ] GVec E :=
    { toFun := fun x => ⟨M x.val⟩
      map_add' := fun x y => congrArg GVec.mk (map_add M x.val y.val)
      map_smul' := fun c x => congrArg GVec.mk (map_smul M c x.val) }
  have hsym : MG.IsSymmetric := fun x y => hM.symm x.val y.val
  let n := Module.finrank ℝ (GVec E)
  let eb := hsym.eigenvectorBasis (rfl : Module.finrank ℝ (GVec E) = n)
  let ev := hsym.eigenvalues (rfl : Module.finrank ℝ (GVec E) = n)
  have hev_pos : ∀ i : Fin n, 0 < ev i := by
    intro i
    have hne : (eb i : GVec E).val ≠ 0 := by
      intro hz
      have h0 : (eb i : GVec E) = 0 := by cases h : eb i; simp_all; rfl
      exact eb.toBasis.ne_zero i h0
    have hpos : 0 < ⟪MG (eb i), eb i⟫ := hM.pos (eb i).val hne
    have hact : MG (eb i) = ev i • eb i := hsym.apply_eigenvectorBasis (rfl : _ = n) i
    have hnorm1 : ⟪(eb i : GVec E), (eb i : GVec E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
    rw [hact, real_inner_smul_left, hnorm1, mul_one] at hpos
    exact hpos
  let PG : GVec E →ₗ[ℝ] GVec E :=
    eb.toBasis.constr ℝ (fun i => Real.sqrt (ev i) • (eb i : GVec E))
  have hPG_apply : ∀ i, PG (eb i) = Real.sqrt (ev i) • (eb i : GVec E) := fun i =>
    eb.toBasis.constr_basis ℝ _ i
  let P : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    ((GVec.equiv.toLinearMap.comp PG).comp GVec.equiv.symm.toLinearMap)
  have hP_val : ∀ x : GVec E, (⟨P x.val⟩ : GVec E) = PG x := fun _ => rfl
  refine ⟨P, ⟨?_, ?_⟩, ?_⟩
  · intro u v
    change ⟪PG ⟨u⟩, ⟨v⟩⟫ = ⟪⟨u⟩, PG ⟨v⟩⟫
    have hu : (⟨u⟩ : GVec E) = ∑ i, ⟪(eb i : GVec E), ⟨u⟩⟫ • (eb i : GVec E) :=
      (eb.sum_repr' ⟨u⟩).symm
    have hv : (⟨v⟩ : GVec E) = ∑ j, ⟪(eb j : GVec E), ⟨v⟩⟫ • (eb j : GVec E) :=
      (eb.sum_repr' ⟨v⟩).symm
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    simp only [map_sum, map_smul, hPG_apply, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, smul_smul, orthonormal_iff_ite.mp eb.orthonormal]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji; simp; ring
    · simp [hji]
  · intro v hv
    have hvG : (⟨v⟩ : GVec E) ≠ 0 := fun h => hv (congrArg GVec.val h)
    change 0 < ⟪PG ⟨v⟩, ⟨v⟩⟫
    have hrep : (⟨v⟩ : GVec E) = ∑ i, ⟪(eb i : GVec E), ⟨v⟩⟫ • (eb i : GVec E) :=
      (eb.sum_repr' ⟨v⟩).symm
    have hformula : ⟪PG ⟨v⟩, ⟨v⟩⟫ = ∑ i, Real.sqrt (ev i) * ⟪(eb i : GVec E), ⟨v⟩⟫ ^ 2 := by
      conv_lhs => rw [hrep]
      simp only [map_sum, map_smul, hPG_apply, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, smul_smul, orthonormal_iff_ite.mp eb.orthonormal]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hformula]
    have hex : ∃ i : Fin n, ⟪(eb i : GVec E), ⟨v⟩⟫ ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hvG
      rw [hrep]
      exact Finset.sum_eq_zero (fun i _ => by rw [hall i, zero_smul])
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm_pos : 0 < Real.sqrt (ev i₀) * ⟪(eb i₀ : GVec E), ⟨v⟩⟫ ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr (hev_pos i₀)) (sq_pos_of_ne_zero hi₀)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun i : Fin n => Real.sqrt (ev i) * ⟪(eb i : GVec E), ⟨v⟩⟫ ^ 2)
        (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  · ext v
    have hG : PG (PG ⟨v⟩) = MG ⟨v⟩ := by
      have hrep : (⟨v⟩ : GVec E) = ∑ i, ⟪(eb i : GVec E), ⟨v⟩⟫ • (eb i : GVec E) :=
        (eb.sum_repr' ⟨v⟩).symm
      rw [hrep]
      simp only [map_sum, map_smul, hPG_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsym.apply_eigenvectorBasis (rfl : _ = n) i, smul_smul, smul_smul, smul_smul,
        mul_assoc, Real.mul_self_sqrt (hev_pos i).le]
      rfl
    exact congrArg GVec.val hG

/-- Uniqueness of the positive-definite `g₀`-self-adjoint square root. -/
theorem sqrtPos_unique {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {P Q : E →L[ℝ] E} (hP : IsPosSelfAdj om J₀ P) (hQ : IsPosSelfAdj om J₀ Q)
    (hsq : P * P = Q * Q) : P = Q := by
  let core := GVec.innerCore h₀
  letI : NormedAddCommGroup (GVec E) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (GVec E) := InnerProductSpace.ofCore core
  let QG : GVec E →ₗ[ℝ] GVec E :=
    { toFun := fun x => ⟨Q x.val⟩
      map_add' := fun x y => congrArg GVec.mk (map_add Q x.val y.val)
      map_smul' := fun c x => congrArg GVec.mk (map_smul Q c x.val) }
  have hsym : QG.IsSymmetric := fun x y => hQ.symm x.val y.val
  let n := Module.finrank ℝ (GVec E)
  let eb := hsym.eigenvectorBasis (rfl : Module.finrank ℝ (GVec E) = n)
  let ev := hsym.eigenvalues (rfl : Module.finrank ℝ (GVec E) = n)
  have hbasis : ∀ i : Fin n, P (eb i).val = Q (eb i).val := by
    intro i
    have hne : (eb i : GVec E).val ≠ 0 := by
      intro hz
      have h0 : (eb i : GVec E) = 0 := by cases h : eb i; simp_all; rfl
      exact eb.toBasis.ne_zero i h0
    have hact : Q (eb i).val = ev i • (eb i).val :=
      congrArg GVec.val (hsym.apply_eigenvectorBasis (rfl : _ = n) i)
    have hev_pos : 0 < ev i := by
      have hpos : 0 < ⟪QG (eb i), eb i⟫ := hQ.pos (eb i).val hne
      have hnorm1 : ⟪(eb i : GVec E), (eb i : GVec E)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
      have hactG : QG (eb i) = ev i • eb i := hsym.apply_eigenvectorBasis (rfl : _ = n) i
      rw [hactG, real_inner_smul_left, hnorm1, mul_one] at hpos
      exact hpos
    set w : E := P (eb i).val - ev i • (eb i).val
    have hPw : P w + ev i • w = 0 := by
      have h1 : P (P (eb i).val) = Q (Q (eb i).val) := congrFun (congrArg DFunLike.coe hsq) (eb i).val
      rw [hact, map_smul, hact, smul_smul] at h1
      dsimp only [w]
      rw [map_sub, map_smul, smul_sub, smul_smul, h1]
      abel
    have hw0 : w = 0 := by
      by_contra hwn
      have hpos1 : 0 < om (P w) (J₀ w) := hP.pos w hwn
      have hpos2 : 0 < ev i * om w (J₀ w) := mul_pos hev_pos (h₀.pos w hwn)
      have hsum : om (P w + ev i • w) (J₀ w) = om (P w) (J₀ w) + ev i * om w (J₀ w) := by
        simp [map_add, map_smul]
      rw [hPw, map_zero, LinearMap.zero_apply] at hsum
      linarith
    rw [hact]
    exact sub_eq_zero.mp hw0
  ext v
  have hrep : (⟨v⟩ : GVec E) = ∑ i, ⟪(eb i : GVec E), ⟨v⟩⟫ • (eb i : GVec E) :=
    (eb.sum_repr' ⟨v⟩).symm
  have hv : v = ∑ i, ⟪(eb i : GVec E), ⟨v⟩⟫ • (eb i : GVec E).val := by
    have := congrArg GVec.equiv hrep
    simpa only [map_sum, map_smul] using this
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, hbasis]

/-- The canonical positive-definite `g₀`-self-adjoint square root (defaulting to `0` off domain). -/
def sqrtPos (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ : E →L[ℝ] E) (M : E →L[ℝ] E) : E →L[ℝ] E :=
  if h : CompatData om J₀ ∧ IsPosSelfAdj om J₀ M then
    Classical.choose (exists_sqrtPos h.1 h.2)
  else 0

theorem sqrtPos_isPosSelfAdj {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) :
    IsPosSelfAdj om J₀ (sqrtPos om J₀ M) := by
  unfold sqrtPos
  rw [dif_pos ⟨h₀, hM⟩]
  exact (Classical.choose_spec (exists_sqrtPos h₀ hM)).1

theorem sqrtPos_sq {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) :
    sqrtPos om J₀ M * sqrtPos om J₀ M = M := by
  unfold sqrtPos
  rw [dif_pos ⟨h₀, hM⟩]
  exact (Classical.choose_spec (exists_sqrtPos h₀ hM)).2

theorem sqrtPos_eq_of {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M P : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) (hP : IsPosSelfAdj om J₀ P) (hsq : P * P = M) :
    sqrtPos om J₀ M = P :=
  sqrtPos_unique h₀ (sqrtPos_isPosSelfAdj h₀ hM) hP ((sqrtPos_sq h₀ hM).trans hsq.symm)

theorem isPosSelfAdj_isUnit {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E}
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) : IsUnit M := by
  apply isUnit_of_injective
  intro u v huv
  by_contra hne
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hM.pos (u - v) hsub
  have h0 : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
  rw [h0, map_zero, LinearMap.zero_apply] at hpos
  linarith

theorem isPosSelfAdj_inv {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) :
    IsPosSelfAdj om J₀ (Ring.inverse M) := by
  have hu : IsUnit M := isPosSelfAdj_isUnit hM
  have hmul : M * Ring.inverse M = 1 := Ring.mul_inverse_cancel M hu
  have hmul' : Ring.inverse M * M = 1 := Ring.inverse_mul_cancel M hu
  refine ⟨fun u v => ?_, fun v hv => ?_⟩
  · have h1 : u = M (Ring.inverse M u) := by
      have := congrFun (congrArg DFunLike.coe hmul) u; simpa using this.symm
    have h2 : v = M (Ring.inverse M v) := by
      have := congrFun (congrArg DFunLike.coe hmul) v; simpa using this.symm
    conv_lhs => rw [h2]
    conv_rhs => rw [h1]
    exact (hM.symm (Ring.inverse M u) (Ring.inverse M v)).symm
  · have hne : Ring.inverse M v ≠ 0 := by
      intro h0
      apply hv
      have := congrFun (congrArg DFunLike.coe hmul) v
      change M (Ring.inverse M v) = v at this
      rw [h0, map_zero] at this
      exact this.symm
    have h1 : v = M (Ring.inverse M v) := by
      have := congrFun (congrArg DFunLike.coe hmul) v; simpa using this.symm
    have heq : om (Ring.inverse M v) (J₀ v) = om (M (Ring.inverse M v)) (J₀ (Ring.inverse M v)) := by
      conv_lhs => arg 2; rw [h1]
      exact h₀.symm (Ring.inverse M v) (M (Ring.inverse M v))
    rw [heq]
    exact hM.pos (Ring.inverse M v) hne

theorem sqrtPos_inv {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) :
    sqrtPos om J₀ (Ring.inverse M) = Ring.inverse (sqrtPos om J₀ M) := by
  set P := sqrtPos om J₀ M
  have hP := sqrtPos_isPosSelfAdj h₀ hM
  have hPsq : P * P = M := sqrtPos_sq h₀ hM
  have hPu : IsUnit P := isPosSelfAdj_isUnit hP
  have hMu : IsUnit M := isPosSelfAdj_isUnit hM
  have hinv_sq : Ring.inverse P * Ring.inverse P = Ring.inverse M := by
    apply inv_unique (Y := M)
    · rw [← hPsq, mul_assoc, ← mul_assoc (Ring.inverse P) P P, Ring.inverse_mul_cancel P hPu,
        one_mul, Ring.inverse_mul_cancel P hPu]
    · exact Ring.mul_inverse_cancel M hMu
  exact sqrtPos_eq_of h₀ (isPosSelfAdj_inv h₀ hM) (isPosSelfAdj_inv h₀ hP) hinv_sq

theorem sqrtPos_comm_J₀ {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) (hcomm : J₀ * M = M * J₀) :
    J₀ * sqrtPos om J₀ M = sqrtPos om J₀ M * J₀ := by
  set P := sqrtPos om J₀ M
  have hP := sqrtPos_isPosSelfAdj h₀ hM
  have hJsq : J₀ * J₀ = -1 := by ext v; exact h₀.sq v
  let Q : E →L[ℝ] E := (-J₀) * P * J₀
  have hiso : ∀ a b, om (J₀ a) (J₀ b) = om a b := by
    intro a b
    rw [h₀.symm (J₀ a) b, h₀.sq a, map_neg, h₀.skew b a, neg_neg]
  have hQ_pos : IsPosSelfAdj om J₀ Q := by
    refine ⟨fun u v => ?_, fun v hv => ?_⟩
    · change om (-J₀ (P (J₀ u))) (J₀ v) = om u (J₀ (-J₀ (P (J₀ v))))
      have hLHS : om (-J₀ (P (J₀ u))) (J₀ v) = om (P (J₀ u)) (J₀ (J₀ v)) := by
        rw [map_neg, LinearMap.neg_apply, hiso, h₀.sq, map_neg]
      have hRHS : om u (J₀ (-J₀ (P (J₀ v)))) = om (J₀ u) (J₀ (P (J₀ v))) := by
        rw [map_neg, h₀.sq, neg_neg, ← hiso u (P (J₀ v))]
      rw [hLHS, hRHS]
      exact hP.symm (J₀ u) (J₀ v)
    · change 0 < om (-J₀ (P (J₀ v))) (J₀ v)
      have hLHS : om (-J₀ (P (J₀ v))) (J₀ v) = om (P (J₀ v)) (J₀ (J₀ v)) := by
        rw [map_neg, LinearMap.neg_apply, hiso, h₀.sq, map_neg]
      rw [hLHS]
      have hJv : J₀ v ≠ 0 := by
        intro h0
        apply hv
        have := congrArg J₀ h0
        rw [h₀.sq, map_zero, neg_eq_zero] at this
        exact this
      exact hP.pos (J₀ v) hJv
  have hQ_sq : Q * Q = M := by
    dsimp only [Q]
    calc (-J₀) * P * J₀ * ((-J₀) * P * J₀)
        = (-J₀) * P * (-(J₀ * J₀)) * P * J₀ := by simp only [mul_assoc, neg_mul, mul_neg]
      _ = (-J₀) * (P * P) * J₀ := by rw [hJsq, neg_neg, mul_one]; simp only [mul_assoc]
      _ = (-J₀) * M * J₀ := by rw [sqrtPos_sq h₀ hM]
      _ = (-J₀) * J₀ * M := by rw [mul_assoc, ← hcomm, ← mul_assoc]
      _ = M := by rw [neg_mul, hJsq, neg_neg, one_mul]
  have hPQ : P = Q := sqrtPos_eq_of h₀ hM hQ_pos hQ_sq
  calc J₀ * P = J₀ * Q := by rw [hPQ]
    _ = (-(J₀ * J₀)) * P * J₀ := by dsimp only [Q]; simp only [mul_assoc, mul_neg, neg_mul]
    _ = P * J₀ := by rw [hJsq, neg_neg, one_mul]

theorem sqrtPos_conj {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (C : E ≃L[ℝ] E) {M : E →L[ℝ] E} (hM : IsPosSelfAdj om J₀ M) :
    let om' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      { toFun := fun u => (om (C u)).comp C.toLinearMap
        map_add' := fun u₁ u₂ => by ext v; simp
        map_smul' := fun c u => by ext v; simp }
    let J₀' : E →L[ℝ] E := (C.symm : E →L[ℝ] E) * J₀ * (C : E →L[ℝ] E)
    sqrtPos om' J₀' ((C.symm : E →L[ℝ] E) * M * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * sqrtPos om J₀ M * (C : E →L[ℝ] E) := by
  intro om' J₀'
  have h₀' : CompatData om' J₀' :=
    { skew := fun u v => h₀.skew (C u) (C v)
      sq := fun v => by
        change C.symm (J₀ (C (C.symm (J₀ (C v))))) = -v
        rw [C.apply_symm_apply, h₀.sq, map_neg, C.symm_apply_apply]
      pos := fun v hv => by
        change 0 < om (C v) (C (C.symm (J₀ (C v))))
        rw [C.apply_symm_apply]
        exact h₀.pos (C v) (fun h => hv (C.injective (h.trans (map_zero C).symm)))
      symm := fun u v => by
        change om (C u) (C (C.symm (J₀ (C v)))) = om (C v) (C (C.symm (J₀ (C u))))
        rw [C.apply_symm_apply, C.apply_symm_apply]
        exact h₀.symm (C u) (C v) }
  have hM' : IsPosSelfAdj om' J₀' ((C.symm : E →L[ℝ] E) * M * (C : E →L[ℝ] E)) :=
    { symm := fun u v => by
        change om (C (C.symm (M (C u)))) (C (C.symm (J₀ (C v)))) =
          om (C u) (C (C.symm (J₀ (C (C.symm (M (C v)))))))
        simp only [C.apply_symm_apply]
        exact hM.symm (C u) (C v)
      pos := fun v hv => by
        change 0 < om (C (C.symm (M (C v)))) (C (C.symm (J₀ (C v))))
        simp only [C.apply_symm_apply]
        exact hM.pos (C v) (fun h => hv (C.injective (h.trans (map_zero C).symm))) }
  set P := sqrtPos om J₀ M
  have hP := sqrtPos_isPosSelfAdj h₀ hM
  have hP' : IsPosSelfAdj om' J₀' ((C.symm : E →L[ℝ] E) * P * (C : E →L[ℝ] E)) :=
    { symm := fun u v => by
        change om (C (C.symm (P (C u)))) (C (C.symm (J₀ (C v)))) =
          om (C u) (C (C.symm (J₀ (C (C.symm (P (C v)))))))
        simp only [C.apply_symm_apply]
        exact hP.symm (C u) (C v)
      pos := fun v hv => by
        change 0 < om (C (C.symm (P (C v)))) (C (C.symm (J₀ (C v))))
        simp only [C.apply_symm_apply]
        exact hP.pos (C v) (fun h => hv (C.injective (h.trans (map_zero C).symm))) }
  have hsq : ((C.symm : E →L[ℝ] E) * P * (C : E →L[ℝ] E)) *
      ((C.symm : E →L[ℝ] E) * P * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * M * (C : E →L[ℝ] E) := by
    ext v
    change C.symm (P (C (C.symm (P (C v))))) = C.symm (M (C v))
    rw [C.apply_symm_apply]
    have h := congrFun (congrArg DFunLike.coe (sqrtPos_sq h₀ hM)) (C v)
    exact congrArg C.symm h
  exact sqrtPos_eq_of h₀' hM' hP' hsq

/-- For any positive-definite `g₀`-self-adjoint `P`, the Sylvester operator `H ↦ P H + H P` is
injective on `E →L[ℝ] E`. -/
theorem sylvester_injective {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {P : E →L[ℝ] E} (hP : IsPosSelfAdj om J₀ P) :
    Function.Injective (fun H : E →L[ℝ] E => P * H + H * P) := by
  let core := GVec.innerCore h₀
  letI : NormedAddCommGroup (GVec E) := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ (GVec E) := InnerProductSpace.ofCore core
  let PG : GVec E →ₗ[ℝ] GVec E :=
    { toFun := fun x => ⟨P x.val⟩
      map_add' := fun x y => congrArg GVec.mk (map_add P x.val y.val)
      map_smul' := fun c x => congrArg GVec.mk (map_smul P c x.val) }
  have hsym : PG.IsSymmetric := fun x y => hP.symm x.val y.val
  let n := Module.finrank ℝ (GVec E)
  let eb := hsym.eigenvectorBasis (rfl : Module.finrank ℝ (GVec E) = n)
  let ev := hsym.eigenvalues (rfl : Module.finrank ℝ (GVec E) = n)
  have hev_pos : ∀ i : Fin n, 0 < ev i := by
    intro i
    have hne : (eb i : GVec E).val ≠ 0 := by
      intro hz
      have h0 : (eb i : GVec E) = 0 := by cases h : eb i; simp_all; rfl
      exact eb.toBasis.ne_zero i h0
    have hpos : 0 < ⟪PG (eb i), eb i⟫ := hP.pos (eb i).val hne
    have hnorm1 : ⟪(eb i : GVec E), (eb i : GVec E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
    have hactG : PG (eb i) = ev i • eb i := hsym.apply_eigenvectorBasis (rfl : _ = n) i
    rw [hactG, real_inner_smul_left, hnorm1, mul_one] at hpos
    exact hpos
  intro H₁ H₂ hEq
  have h0 : P * (H₁ - H₂) + (H₁ - H₂) * P = 0 := by
    have hsub : (P * H₁ + H₁ * P) - (P * H₂ + H₂ * P) = 0 := sub_eq_zero.mpr hEq
    calc P * (H₁ - H₂) + (H₁ - H₂) * P
        = (P * H₁ + H₁ * P) - (P * H₂ + H₂ * P) := by rw [mul_sub, sub_mul]; abel
      _ = 0 := hsub
  set H := H₁ - H₂
  have hH_zero : ∀ i j : Fin n, ⟪(⟨H (eb j).val⟩ : GVec E), eb i⟫ = 0 := by
    intro i j
    have hact_i : PG (eb i) = ev i • eb i := hsym.apply_eigenvectorBasis (rfl : _ = n) i
    have hact_j : P (eb j).val = ev j • (eb j).val :=
      congrArg GVec.val (hsym.apply_eigenvectorBasis (rfl : _ = n) j)
    have hval := congrFun (congrArg DFunLike.coe h0) (eb j).val
    change P (H (eb j).val) + H (P (eb j).val) = 0 at hval
    have hinner : ⟪(⟨P (H (eb j).val) + H (P (eb j).val)⟩ : GVec E), eb i⟫ = 0 := by
      rw [hval]; exact inner_zero_left _
    have h1 : ⟪(⟨P (H (eb j).val)⟩ : GVec E), eb i⟫ =
        ev i * ⟪(⟨H (eb j).val⟩ : GVec E), eb i⟫ := by
      change ⟪PG ⟨H (eb j).val⟩, eb i⟫ = _
      rw [hsym, hact_i, real_inner_smul_right]
    have h2 : ⟪(⟨H (P (eb j).val)⟩ : GVec E), eb i⟫ =
        ev j * ⟪(⟨H (eb j).val⟩ : GVec E), eb i⟫ := by
      rw [hact_j, map_smul]
      exact real_inner_smul_left (⟨H (eb j).val⟩ : GVec E) (eb i) (ev j)
    have hsplit : ⟪(⟨P (H (eb j).val) + H (P (eb j).val)⟩ : GVec E), eb i⟫ =
        (ev i + ev j) * ⟪(⟨H (eb j).val⟩ : GVec E), eb i⟫ := by
      have ha : (⟨P (H (eb j).val) + H (P (eb j).val)⟩ : GVec E) =
          ⟨P (H (eb j).val)⟩ + ⟨H (P (eb j).val)⟩ := rfl
      rw [ha, inner_add_left, h1, h2, add_mul]
    rw [hsplit] at hinner
    have hsum_pos : 0 < ev i + ev j := add_pos (hev_pos i) (hev_pos j)
    exact (mul_eq_zero.mp hinner).resolve_left hsum_pos.ne'
  have hH0 : H = 0 := by
    ext v
    have hrep : (⟨v⟩ : GVec E) = ∑ j, ⟪(eb j : GVec E), ⟨v⟩⟫ • (eb j : GVec E) :=
      (eb.sum_repr' ⟨v⟩).symm
    have hv : v = ∑ j, ⟪(eb j : GVec E), ⟨v⟩⟫ • (eb j : GVec E).val := by
      have := congrArg GVec.equiv hrep
      simpa only [map_sum, map_smul] using this
    rw [hv, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    have hHj : H (eb j).val = 0 := by
      have hrep2 : (⟨H (eb j).val⟩ : GVec E) =
          ∑ i, ⟪(eb i : GVec E), ⟨H (eb j).val⟩⟫ • (eb i : GVec E) :=
        (eb.sum_repr' _).symm
      have hzero : (⟨H (eb j).val⟩ : GVec E) = 0 := by
        rw [hrep2]
        apply Finset.sum_eq_zero
        intro i _
        rw [real_inner_comm, hH_zero i j, zero_smul]
      exact congrArg GVec.val hzero
    rw [hHj, smul_zero]
  exact sub_eq_zero.mp hH0

end PositiveSquareRoot

section SmoothSquareRoot

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Smoothness of `metricOp` in a smooth family `(om, J₀)`. -/
theorem contDiffOn_metricOp {U : Set D}
    {om : D → E →L[ℝ] E →L[ℝ] ℝ} {J₀ : D → E →L[ℝ] E}
    (hom : ContDiffOn ℝ ∞ om U) (hJ₀ : ContDiffOn ℝ ∞ J₀ U) :
    ContDiffOn ℝ ∞ (fun q => metricOp (clmBilin (om q)) (J₀ q)) U := by
  let b := Module.finBasis ℝ E
  let rank_n := Module.finrank ℝ E
  have hfun : (fun q => metricOp (clmBilin (om q)) (J₀ q)) =
      fun q => ∑ i : Fin rank_n,
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b i)).comp
          ((om q (b i)).comp (J₀ q))) := by
    funext q
    ext v
    simp [metricOp, clmBilin, b, rank_n, ContinuousLinearMap.sum_apply]
  rw [hfun]
  refine ContDiffOn.sum fun i _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun q => om q (b i)) U :=
    hom.clm_apply contDiffOn_const
  have hcomp1 : ContDiffOn ℝ ∞ (fun q => (om q (b i)).comp (J₀ q)) U :=
    h1.clm_comp hJ₀
  exact contDiffOn_const.clm_comp hcomp1

/-- Smoothness of `gAdj` in a smooth family `(om, J₀, A)`. -/
theorem contDiffOn_gAdj {U : Set D}
    {om : D → E →L[ℝ] E →L[ℝ] ℝ} {J₀ A : D → E →L[ℝ] E}
    (hom : ContDiffOn ℝ ∞ om U) (hJ₀ : ContDiffOn ℝ ∞ J₀ U) (hA : ContDiffOn ℝ ∞ A U)
    (hcompat : ∀ q ∈ U, CompatData (clmBilin (om q)) (J₀ q)) :
    ContDiffOn ℝ ∞ (fun q => gAdj (clmBilin (om q)) (J₀ q) (A q)) U := by
  unfold gAdj
  have hG : ContDiffOn ℝ ∞ (fun q => metricOp (clmBilin (om q)) (J₀ q)) U :=
    contDiffOn_metricOp hom hJ₀
  have hGinv := contDiffOn_ring_inverse hG (fun q hq => metricOp_isUnit (hcompat q hq))
  have htr : ContDiffOn ℝ ∞ (fun q => auxTrans (A q)) U :=
    (contDiffOn_const (c := auxTransCLM)).clm_apply hA
  exact (hGinv.mul htr).mul hG

/-- Smoothness of `sqrtPos` in a smooth family `(om, J₀, M)` on an open set `U`, proved via the
Inverse Function Theorem on `P ↦ P * P`. -/
theorem contDiffOn_sqrtPos {U : Set D} (hUo : IsOpen U)
    {om : D → E →L[ℝ] E →L[ℝ] ℝ} {J₀ M : D → E →L[ℝ] E}
    (hom : ContDiffOn ℝ ∞ om U) (hJ₀ : ContDiffOn ℝ ∞ J₀ U) (hM : ContDiffOn ℝ ∞ M U)
    (hcompat : ∀ q ∈ U, CompatData (clmBilin (om q)) (J₀ q))
    (hpos : ∀ q ∈ U, IsPosSelfAdj (clmBilin (om q)) (J₀ q) (M q)) :
    ContDiffOn ℝ ∞ (fun q => sqrtPos (clmBilin (om q)) (J₀ q) (M q)) U := by
  haveI : CompleteSpace (E →L[ℝ] E) := FiniteDimensional.complete ℝ (E →L[ℝ] E)
  intro q₀ hq₀
  refine ContDiffAt.contDiffWithinAt ?_
  set P₀ := sqrtPos (clmBilin (om q₀)) (J₀ q₀) (M q₀)
  have hP₀ : IsPosSelfAdj (clmBilin (om q₀)) (J₀ q₀) P₀ :=
    sqrtPos_isPosSelfAdj (hcompat q₀ hq₀) (hpos q₀ hq₀)
  have hP₀sq : P₀ * P₀ = M q₀ := sqrtPos_sq (hcompat q₀ hq₀) (hpos q₀ hq₀)
  let sqFn : (E →L[ℝ] E) → (E →L[ℝ] E) := fun P => P * P
  have hsq_cd : ContDiff ℝ ∞ sqFn := contDiff_id.mul contDiff_id
  let Llin : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun H => P₀ * H + H * P₀
      map_add' := fun H₁ H₂ => by dsimp only; rw [mul_add, add_mul]; abel
      map_smul' := fun c H => by dsimp only; simp [smul_add, mul_smul_comm, smul_mul_assoc] }
  have hLinj : Function.Injective Llin := sylvester_injective (hcompat q₀ hq₀) hP₀
  have hLsurj : Function.Surjective Llin := LinearMap.injective_iff_surjective.mp hLinj
  let Leq : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E) :=
    (LinearEquiv.ofBijective Llin ⟨hLinj, hLsurj⟩).toContinuousLinearEquiv
  have hderiv : HasFDerivAt sqFn (Leq : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) P₀ := by
    have hd : HasFDerivAt sqFn _ P₀ :=
      (hasFDerivAt_id P₀).clm_comp (hasFDerivAt_id P₀)
    refine hd.congr_fderiv ?_
    ext H
    simp [Leq, Llin, ContinuousLinearMap.mul_def, add_comm]
  have hstrict : HasStrictFDerivAt sqFn (Leq : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) P₀ := by
    have hs := (hsq_cd.contDiffAt (x := P₀)).hasStrictFDerivAt (by norm_num)
    rwa [hderiv.fderiv] at hs
  let e := hstrict.toPartialHomeomorph sqFn
  have he_coe : ⇑e = sqFn := hstrict.toPartialHomeomorph_coe
  have hP₀_src : P₀ ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hM₀_tgt : M q₀ ∈ e.target := by
    rw [← hP₀sq]
    exact e.map_source hP₀_src
  have he_symm_M₀ : e.symm (M q₀) = P₀ := by
    rw [← hP₀sq]
    exact e.left_inv hP₀_src
  have hsymm_cd : ContDiffAt ℝ ∞ e.symm (M q₀) := by
    have hD' : HasFDerivAt e (Leq : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (e.symm (M q₀)) := by
      rw [he_coe, he_symm_M₀]; exact hderiv
    have hs' : ContDiffAt ℝ ∞ e (e.symm (M q₀)) := by
      rw [he_coe]; exact hsq_cd.contDiffAt
    exact e.contDiffAt_symm hM₀_tgt hD' hs'
  -- Compose `e.symm` with `M` near `q₀` to get a smooth local square root `K`.
  let K : D → E →L[ℝ] E := fun q => e.symm (M q)
  have hK_cd : ContDiffAt ℝ ∞ K q₀ := by
    have hMat : ContDiffAt ℝ ∞ M q₀ := hM.contDiffAt (hUo.mem_nhds hq₀)
    exact hsymm_cd.comp q₀ hMat
  have hK_q₀ : K q₀ = P₀ := he_symm_M₀
  -- Show `K q = sqrtPos (om q) (J₀ q) (M q)` for all `q` near `q₀`.
  refine hK_cd.congr_of_eventuallyEq ?_
  have hM_mem : ∀ᶠ q in 𝓝 q₀, M q ∈ e.target :=
    (hM.contDiffAt (hUo.mem_nhds hq₀)).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hM₀_tgt)
  have hK_mem : ∀ᶠ q in 𝓝 q₀, K q ∈ e.source :=
    hK_cd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hK_q₀.symm ▸ hP₀_src))
  have hAdj_at : ContinuousAt (fun q => gAdj (clmBilin (om q)) (J₀ q) (K q)) q₀ := by
    unfold gAdj
    have hG_on : ContDiffOn ℝ ∞ (fun q => metricOp (clmBilin (om q)) (J₀ q)) U :=
      contDiffOn_metricOp hom hJ₀
    have hG_at : ContinuousAt (fun q => metricOp (clmBilin (om q)) (J₀ q)) q₀ :=
      (hG_on.contDiffAt (hUo.mem_nhds hq₀)).continuousAt
    have hGinv_at : ContinuousAt (fun q => Ring.inverse (metricOp (clmBilin (om q)) (J₀ q))) q₀ :=
      ((contDiffOn_ring_inverse hG_on (fun q hq => metricOp_isUnit (hcompat q hq))).contDiffAt
        (hUo.mem_nhds hq₀)).continuousAt
    have htr_at : ContinuousAt (fun q => auxTrans (K q)) q₀ :=
      auxTransCLM.continuous.continuousAt.comp hK_cd.continuousAt
    exact (hGinv_at.mul htr_at).mul hG_at
  have hAdj_q₀ : gAdj (clmBilin (om q₀)) (J₀ q₀) (K q₀) = P₀ := by
    rw [hK_q₀]
    symm
    exact gAdj_unique (hcompat q₀ hq₀) hP₀.symm
  have hAdj_mem : ∀ᶠ q in 𝓝 q₀,
      gAdj (clmBilin (om q)) (J₀ q) (K q) ∈ e.source :=
    hAdj_at.preimage_mem_nhds (e.open_source.mem_nhds (hAdj_q₀.symm ▸ hP₀_src))
  -- Strict positivity on the compact unit sphere `{v : E | ‖v‖ = 1}` is open in `q`.
  have hPos_ev : ∀ᶠ q in 𝓝 q₀, ∀ v : E, v ≠ 0 → 0 < om q (K q v) (J₀ q v) := by
    by_cases hnt : Nontrivial E
    · let S : Set E := Metric.sphere (0 : E) 1
      have hS_comp : IsCompact S := isCompact_sphere (0 : E) 1
      let F : D × E → ℝ := fun p => om p.1 (K p.1 p.2) (J₀ p.1 p.2)
      have hF_cont : ∀ v ∈ S, ContinuousAt F (q₀, v) := by
        intro v _
        have homc : ContDiffAt ℝ ∞ om q₀ := hom.contDiffAt (hUo.mem_nhds hq₀)
        have hJ₀c : ContDiffAt ℝ ∞ J₀ q₀ := hJ₀.contDiffAt (hUo.mem_nhds hq₀)
        have h1 : ContDiffAt ℝ ∞ (fun p : D × E => om p.1 (K p.1 p.2)) (q₀, v) :=
          (homc.comp (q₀, v) contDiffAt_fst).clm_apply
            ((hK_cd.comp (q₀, v) contDiffAt_fst).clm_apply contDiffAt_snd)
        have h2 : ContDiffAt ℝ ∞ (fun p : D × E => J₀ p.1 p.2) (q₀, v) :=
          (hJ₀c.comp (q₀, v) contDiffAt_fst).clm_apply contDiffAt_snd
        exact (h1.clm_apply h2).continuousAt
      have hF_pos : ∀ v ∈ S, 0 < F (q₀, v) := by
        intro v hv
        have hne : v ≠ 0 := by
          intro h0; subst h0; simp [S] at hv
        change 0 < om q₀ (K q₀ v) (J₀ q₀ v)
        rw [hK_q₀]
        exact hP₀.pos v hne
      have hopen : ∀ v ∈ S, ∀ᶠ p : D × E in 𝓝 (q₀, v), 0 < F p := fun v hv =>
        (hF_cont v hv).preimage_mem_nhds (isOpen_Ioi.mem_nhds (hF_pos v hv))
      -- By tube lemma / compactness of S, there is a single neighborhood of `q₀` working for all `v ∈ S`.
      have htube : ∃ W ∈ 𝓝 q₀, ∀ q ∈ W, ∀ v ∈ S, 0 < F (q, v) := by
        have hcov : ∀ v ∈ S, ∃ W ∈ 𝓝 q₀, ∃ V ∈ 𝓝 v, ∀ q ∈ W, ∀ w ∈ V, 0 < F (q, w) := by
          intro v hv
          have hv_open := hopen v hv
          rw [nhds_prod_eq, Filter.eventually_prod_iff] at hv_open
          obtain ⟨pa, hpa, pb, hpb, h⟩ := hv_open
          exact ⟨{q | pa q}, hpa, {w | pb w}, hpb, fun q hq w hw => h hq hw⟩
        choose Wf hWf Vf hVf hFV using hcov
        obtain ⟨t, htS, hcov_t⟩ := hS_comp.elim_nhds_subcover
          (fun v => if hv : v ∈ S then Vf v hv else Set.univ)
          (fun v hv => by dsimp only; rw [dif_pos hv]; exact hVf v hv)
        refine ⟨⋂ v ∈ t, if hv : v ∈ S then Wf v hv else Set.univ,
          Filter.biInter_mem t.finite_toSet |>.mpr (fun v hv => by
            rw [dif_pos (htS v hv)]; exact hWf v (htS v hv)),
          fun q hq w hw => ?_⟩
        obtain ⟨v, hvt, hwu⟩ := Set.mem_iUnion₂.mp (hcov_t hw)
        have hvS : v ∈ S := htS v hvt
        rw [dif_pos hvS] at hwu
        have hqW : q ∈ Wf v hvS := by
          have := Set.mem_iInter₂.mp hq v hvt
          rwa [dif_pos hvS] at this
        exact hFV v hvS q hqW w hwu
      obtain ⟨W, hW, hWF⟩ := htube
      filter_upwards [hW] with q hq v hv
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := (‖v‖⁻¹) • v
      have huS : u ∈ S := by
        simp [S, u, norm_smul, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      have hu_pos : 0 < om q (K q u) (J₀ q u) := hWF q hq u huS
      have hscale : om q (K q u) (J₀ q u) = (‖v‖⁻¹) ^ 2 * om q (K q v) (J₀ q v) := by
        dsimp only [u]
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hscale] at hu_pos
      exact pos_of_mul_pos_right hu_pos (sq_nonneg _)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Filter.Eventually.of_forall fun _ v hv => (hv (Subsingleton.elim v 0)).elim
  filter_upwards [hUo.mem_nhds hq₀, hM_mem, hK_mem, hAdj_mem, hPos_ev] with q hqU hMq hKq hAdj_q hPosq
  have hK_sq : K q * K q = M q := by
    change sqFn (e.symm (M q)) = M q
    rw [← he_coe]
    exact e.right_inv hMq
  have hAdj_sq : gAdj (clmBilin (om q)) (J₀ q) (K q) *
      gAdj (clmBilin (om q)) (J₀ q) (K q) = M q := by
    rw [← gAdj_mul (hcompat q hqU), hK_sq]
    exact (gAdj_unique (hcompat q hqU) (hpos q hqU).symm).symm
  have hK_symm : gAdj (clmBilin (om q)) (J₀ q) (K q) = K q := by
    have heq : e (gAdj (clmBilin (om q)) (J₀ q) (K q)) = e (K q) := by
      rw [he_coe]
      exact hAdj_sq.trans hK_sq.symm
    exact e.injOn hAdj_q hKq heq
  have hK_pos : IsPosSelfAdj (clmBilin (om q)) (J₀ q) (K q) :=
    { symm := fun u v => by
        have h := gAdj_spec (hcompat q hqU) (K q) u v
        rwa [hK_symm] at h
      pos := hPosq }
  exact sqrtPos_eq_of (hcompat q hqU) (hpos q hqU) hK_pos hK_sq

end SmoothSquareRoot

section CayleyPolar

/-- Cayley transform `J ↦ A = (J + J₀)⁻¹ (J - J₀)`. -/
def cayley (J₀ J : E →L[ℝ] E) : E →L[ℝ] E :=
  Ring.inverse (J + J₀) * (J - J₀)

/-- Inverse Cayley transform `A ↦ (1 - A) J₀ (1 - A)⁻¹`. -/
def invCayley (J₀ A : E →L[ℝ] E) : E →L[ℝ] E :=
  (1 - A) * J₀ * Ring.inverse (1 - A)

/-- Forward diffeomorphism `om`-tame `J ↦ B = A · (1 - A* A)^{-1/2}` (`J₀`-antilinear). -/
def tameToAnti (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ J : E →L[ℝ] E) : E →L[ℝ] E :=
  let A := cayley J₀ J
  A * Ring.inverse (sqrtPos om J₀ (1 - gAdj om J₀ A * A))

/-- Inverse diffeomorphism `J₀`-antilinear `B ↦ J = invCayley J₀ (B · (1 + B* B)^{-1/2})`. -/
def antiToTame (om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (J₀ B : E →L[ℝ] E) : E →L[ℝ] E :=
  let A := B * Ring.inverse (sqrtPos om J₀ (1 + gAdj om J₀ B * B))
  invCayley J₀ A

theorem isUnit_add_tame {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ J : E →L[ℝ] E}
    (h₀ : CompatData om J₀) (hJ : TameData om J) : IsUnit (J + J₀) := by
  apply isUnit_of_injective
  intro u v huv
  by_contra hne
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  have h0 : J (u - v) + J₀ (u - v) = 0 := by
    have h1 : (J + J₀) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    exact h1
  have hJeq : J (u - v) = -J₀ (u - v) := eq_neg_of_add_eq_zero_left h0
  have h1 := hJ.pos (u - v) hsub
  have h2 := h₀.pos (u - v) hsub
  rw [hJeq, map_neg] at h1
  linarith

theorem cayley_properties {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ J : E →L[ℝ] E}
    (h₀ : CompatData om J₀) (hJ : TameData om J) :
    let A := cayley J₀ J
    J₀ * A = -A * J₀ ∧ IsUnit (1 - A) ∧ invCayley J₀ A = J ∧
    IsPosSelfAdj om J₀ (1 - gAdj om J₀ A * A) := by
  intro A
  have hu : IsUnit (J + J₀) := isUnit_add_tame h₀ hJ
  have hRL : Ring.inverse (J + J₀) * (J + J₀) = 1 := Ring.inverse_mul_cancel _ hu
  have hLR : (J + J₀) * Ring.inverse (J + J₀) = 1 := Ring.mul_inverse_cancel _ hu
  have hJ₀sq : J₀ * J₀ = -1 := by ext v; exact h₀.sq v
  have hJsq : J * J = -1 := by ext v; exact hJ.sq v
  have hcomm1 : J * (J + J₀) = (J + J₀) * J₀ := by
    rw [mul_add, add_mul, hJsq, hJ₀sq, add_comm]
  have hcomm2 : J * (J - J₀) = -(J - J₀) * J₀ := by
    rw [mul_sub, neg_mul, sub_mul, hJsq, hJ₀sq]
    abel
  have hRcomm : Ring.inverse (J + J₀) * J = J₀ * Ring.inverse (J + J₀) := by
    calc Ring.inverse (J + J₀) * J
        = Ring.inverse (J + J₀) * J * ((J + J₀) * Ring.inverse (J + J₀)) := by rw [hLR, mul_one]
      _ = Ring.inverse (J + J₀) * (J * (J + J₀)) * Ring.inverse (J + J₀) := by simp only [mul_assoc]
      _ = Ring.inverse (J + J₀) * ((J + J₀) * J₀) * Ring.inverse (J + J₀) := by rw [hcomm1]
      _ = (Ring.inverse (J + J₀) * (J + J₀)) * J₀ * Ring.inverse (J + J₀) := by simp only [mul_assoc]
      _ = J₀ * Ring.inverse (J + J₀) := by rw [hRL, one_mul]
  have hanti : J₀ * A = -A * J₀ := by
    dsimp only [A, cayley]
    calc J₀ * (Ring.inverse (J + J₀) * (J - J₀))
        = (J₀ * Ring.inverse (J + J₀)) * (J - J₀) := by rw [mul_assoc]
      _ = (Ring.inverse (J + J₀) * J) * (J - J₀) := by rw [← hRcomm]
      _ = Ring.inverse (J + J₀) * (J * (J - J₀)) := by rw [mul_assoc]
      _ = Ring.inverse (J + J₀) * (-(J - J₀) * J₀) := by rw [hcomm2]
      _ = -(Ring.inverse (J + J₀) * (J - J₀)) * J₀ := by simp only [mul_assoc, neg_mul, mul_neg]
  have hone_sub : 1 - A = (2 : ℝ) • (Ring.inverse (J + J₀) * J₀) := by
    dsimp only [A, cayley]
    have hdiff : (J + J₀) - (J - J₀) = (2 : ℝ) • J₀ := by rw [two_smul]; abel
    calc 1 - Ring.inverse (J + J₀) * (J - J₀)
        = Ring.inverse (J + J₀) * (J + J₀) - Ring.inverse (J + J₀) * (J - J₀) := by rw [hRL]
      _ = Ring.inverse (J + J₀) * ((J + J₀) - (J - J₀)) := by rw [← mul_sub]
      _ = Ring.inverse (J + J₀) * ((2 : ℝ) • J₀) := by rw [hdiff]
      _ = (2 : ℝ) • (Ring.inverse (J + J₀) * J₀) := by rw [mul_smul_comm]
  have hJ₀u : IsUnit J₀ := ⟨Units.mk J₀ (-J₀) (by rw [mul_neg, hJ₀sq, neg_neg])
    (by rw [neg_mul, hJ₀sq, neg_neg]), rfl⟩
  have h1Au : IsUnit (1 - A) := by
    rw [hone_sub]
    have h2u : IsUnit ((2 : ℝ) • (1 : E →L[ℝ] E)) :=
      ⟨Units.mk ((2 : ℝ) • (1 : E →L[ℝ] E)) ((2⁻¹ : ℝ) • (1 : E →L[ℝ] E))
        (by ext v; simp)
        (by ext v; simp), rfl⟩
    have hprod : (2 : ℝ) • (Ring.inverse (J + J₀) * J₀) =
        ((2 : ℝ) • (1 : E →L[ℝ] E)) * (Ring.inverse (J + J₀) * J₀) := by
      ext v; simp
    rw [hprod]
    exact h2u.mul ((isUnit_ringInverse hu).mul hJ₀u)
  have hJA : J * (1 - A) = (1 - A) * J₀ := by
    have h1 : (J + J₀) * A = J - J₀ := by
      dsimp only [A, cayley]
      rw [← mul_assoc, hLR, one_mul]
    have h1' : J * A + J₀ * A = J - J₀ := by rwa [add_mul] at h1
    have h2 : J * (1 - A) = J₀ * (1 + A) := by
      rw [mul_sub, mul_one, mul_add, mul_one]
      have hJA_eq : J * A = (J - J₀) - J₀ * A := eq_sub_of_add_eq h1'
      rw [hJA_eq]
      abel
    rw [h2, mul_add, mul_one, hanti, sub_mul, one_mul, neg_mul]
    abel
  have hinvC : invCayley J₀ A = J := by
    unfold invCayley
    rw [← hJA, mul_assoc, Ring.mul_inverse_cancel _ h1Au, mul_one]
  have hposA : IsPosSelfAdj om J₀ (1 - gAdj om J₀ A * A) := by
    refine ⟨fun u v => ?_, fun w hw => ?_⟩
    · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.mul_apply, map_sub, LinearMap.sub_apply]
      congr 1
      rw [gAdj_spec h₀ A, h₀.symm (A u) (A v), ← gAdj_spec h₀ A, h₀.symm]
    · set v : E := (1 - A) w
      have hv : v ≠ 0 := by
        intro h0
        apply hw
        have := congrFun (congrArg DFunLike.coe (Ring.inverse_mul_cancel _ h1Au)) w
        change Ring.inverse (1 - A) v = w at this
        rw [h0, map_zero] at this
        exact this.symm
      have hJv : J v = J₀ ((1 + A) w) := by
        have h1 : J ((1 - A) w) = (1 - A) (J₀ w) := congrFun (congrArg DFunLike.coe hJA) w
        have h2 : (1 - A) (J₀ w) = J₀ ((1 + A) w) := by
          have := congrFun (congrArg DFunLike.coe hanti) w
          change J₀ (A w) = -(A (J₀ w)) at this
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.one_apply, map_add, this, sub_eq_add_neg, neg_neg]
          rfl
        exact h1.trans h2
      have htame := hJ.pos v hv
      rw [hJv] at htame
      have hexp : om v (J₀ ((1 + A) w)) = om ((1 - gAdj om J₀ A * A) w) (J₀ w) := by
        dsimp only [v]
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, map_sub, map_add,
          LinearMap.sub_apply, LinearMap.add_apply]
        have hcancel : om w (J₀ (A w)) - om (A w) (J₀ w) = 0 := by
          rw [h₀.symm (A w) w, sub_self]
        have hlast : om (A w) (J₀ (A w)) = om (gAdj om J₀ A (A w)) (J₀ w) :=
          (gAdj_spec h₀ A (A w) w).symm
        linarith
      linarith
  exact ⟨hanti, h1Au, hinvC, hposA⟩

theorem anti_pos_one_add {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    (B : E →L[ℝ] E) : IsPosSelfAdj om J₀ (1 + gAdj om J₀ B * B) := by
  refine ⟨fun u v => ?_, fun w hw => ?_⟩
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply, map_add, LinearMap.add_apply]
    congr 1
    rw [gAdj_spec h₀ B, h₀.symm (B u) (B v), ← gAdj_spec h₀ B, h₀.symm]
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply, map_add, LinearMap.add_apply]
    have h1 := h₀.pos w hw
    have h2 : 0 ≤ om (gAdj om J₀ B (B w)) (J₀ w) := by
      rw [gAdj_spec h₀ B]
      by_cases hBw : B w = 0
      · simp [hBw]
      · exact (h₀.pos (B w) hBw).le
    linarith

theorem antiToTame_properties {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ : E →L[ℝ] E} (h₀ : CompatData om J₀)
    {B : E →L[ℝ] E} (hB : J₀ * B = -B * J₀) :
    let M := 1 + gAdj om J₀ B * B
    let P := sqrtPos om J₀ M
    let A := B * Ring.inverse P
    IsPosSelfAdj om J₀ M ∧ J₀ * A = -A * J₀ ∧
    1 - gAdj om J₀ A * A = Ring.inverse M ∧
    IsUnit (1 - A) ∧ TameData om (antiToTame om J₀ B) ∧
    tameToAnti om J₀ (antiToTame om J₀ B) = B := by
  intro M P A
  have hM : IsPosSelfAdj om J₀ M := anti_pos_one_add h₀ B
  have hP : IsPosSelfAdj om J₀ P := sqrtPos_isPosSelfAdj h₀ hM
  have hPsq : P * P = M := sqrtPos_sq h₀ hM
  have hPu : IsUnit P := isPosSelfAdj_isUnit hP
  have hMu : IsUnit M := isPosSelfAdj_isUnit hM
  have hM_comm : J₀ * M = M * J₀ := by
    dsimp only [M]
    have hBstar := gAdj_anticomm h₀ hB
    rw [mul_add, mul_one, add_mul, one_mul]
    congr 1
    calc J₀ * (gAdj om J₀ B * B) = (J₀ * gAdj om J₀ B) * B := by rw [mul_assoc]
      _ = (-gAdj om J₀ B * J₀) * B := by rw [hBstar]
      _ = (-gAdj om J₀ B) * (J₀ * B) := by rw [mul_assoc]
      _ = (-gAdj om J₀ B) * (-B * J₀) := by rw [hB]
      _ = gAdj om J₀ B * B * J₀ := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  have hP_comm : J₀ * P = P * J₀ := sqrtPos_comm_J₀ h₀ hM hM_comm
  have hPinv_comm : J₀ * Ring.inverse P = Ring.inverse P * J₀ := by
    calc J₀ * Ring.inverse P
        = Ring.inverse P * P * (J₀ * Ring.inverse P) := by rw [Ring.inverse_mul_cancel P hPu, one_mul]
      _ = Ring.inverse P * (P * J₀) * Ring.inverse P := by simp only [mul_assoc]
      _ = Ring.inverse P * (J₀ * P) * Ring.inverse P := by rw [← hP_comm]
      _ = Ring.inverse P * J₀ * (P * Ring.inverse P) := by simp only [mul_assoc]
      _ = Ring.inverse P * J₀ := by rw [Ring.mul_inverse_cancel P hPu, mul_one]
  have hA_anti : J₀ * A = -A * J₀ := by
    dsimp only [A]
    calc J₀ * (B * Ring.inverse P) = (J₀ * B) * Ring.inverse P := by rw [mul_assoc]
      _ = (-B * J₀) * Ring.inverse P := by rw [hB]
      _ = (-B) * (J₀ * Ring.inverse P) := by rw [mul_assoc]
      _ = (-B) * (Ring.inverse P * J₀) := by rw [hPinv_comm]
      _ = -(B * Ring.inverse P) * J₀ := by simp only [neg_mul, mul_assoc]
  have hPinv_adj : gAdj om J₀ (Ring.inverse P) = Ring.inverse P :=
    (gAdj_unique h₀ (isPosSelfAdj_inv h₀ hP).symm).symm
  have hPinv_sq : Ring.inverse P * Ring.inverse P = Ring.inverse M := by
    apply inv_unique (Y := M)
    · rw [← hPsq, mul_assoc, ← mul_assoc (Ring.inverse P) P P, Ring.inverse_mul_cancel P hPu,
        one_mul, Ring.inverse_mul_cancel P hPu]
    · exact Ring.mul_inverse_cancel M hMu
  have hP_comm_M : Ring.inverse P * M = M * Ring.inverse P := by
    rw [← hPsq]
    calc Ring.inverse P * (P * P) = (Ring.inverse P * P) * P := by rw [mul_assoc]
      _ = P := by rw [Ring.inverse_mul_cancel P hPu, one_mul]
      _ = P * (P * Ring.inverse P) := by rw [Ring.mul_inverse_cancel P hPu, mul_one]
      _ = (P * P) * Ring.inverse P := by rw [mul_assoc]
  have h1AA : 1 - gAdj om J₀ A * A = Ring.inverse M := by
    dsimp only [A]
    rw [gAdj_mul h₀, hPinv_adj]
    have hBB : gAdj om J₀ B * B = M - 1 := by dsimp only [M]; abel
    calc 1 - Ring.inverse P * gAdj om J₀ B * (B * Ring.inverse P)
        = 1 - Ring.inverse P * (gAdj om J₀ B * B) * Ring.inverse P := by simp only [mul_assoc]
      _ = 1 - Ring.inverse P * (M - 1) * Ring.inverse P := by rw [hBB]
      _ = 1 - (Ring.inverse P * M - Ring.inverse P) * Ring.inverse P := by rw [mul_sub, mul_one]
      _ = 1 - (M * Ring.inverse P * Ring.inverse P - Ring.inverse P * Ring.inverse P) := by
            rw [hP_comm_M, sub_mul]
      _ = 1 - (M * (Ring.inverse P * Ring.inverse P) - (Ring.inverse P * Ring.inverse P)) := by
            rw [mul_assoc]
      _ = 1 - (M * Ring.inverse M - Ring.inverse M) := by rw [hPinv_sq]
      _ = 1 - (1 - Ring.inverse M) := by rw [Ring.mul_inverse_cancel M hMu]
      _ = Ring.inverse M := by abel
  have hpos_1AA : IsPosSelfAdj om J₀ (1 - gAdj om J₀ A * A) := by
    rw [h1AA]
    exact isPosSelfAdj_inv h₀ hM
  have h1Au : IsUnit (1 - A) := by
    apply isUnit_of_injective
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hAw : A (u - v) = u - v := by
      have h0 : (1 - A) (u - v) = 0 := by rw [map_sub, huv, sub_self]
      exact (sub_eq_zero.mp h0).symm
    have hpos := hpos_1AA.pos (u - v) hsub
    have h0 : om ((1 - gAdj om J₀ A * A) (u - v)) (J₀ (u - v)) = 0 := by
      set z := u - v
      have h1 : (1 - gAdj om J₀ A * A) z = z - gAdj om J₀ A (A z) := rfl
      rw [h1, map_sub, LinearMap.sub_apply, gAdj_spec h₀ A, hAw, sub_self]
    linarith
  have hJ_tame : TameData om (antiToTame om J₀ B) := by
    change TameData om (invCayley J₀ A)
    have hLR : (1 - A) * Ring.inverse (1 - A) = 1 := Ring.mul_inverse_cancel _ h1Au
    have hRL : Ring.inverse (1 - A) * (1 - A) = 1 := Ring.inverse_mul_cancel _ h1Au
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · have hsq : invCayley J₀ A * invCayley J₀ A = -1 := by
        unfold invCayley
        have hJ₀sq : J₀ * J₀ = -1 := by ext x; exact h₀.sq x
        calc (1 - A) * J₀ * Ring.inverse (1 - A) * ((1 - A) * J₀ * Ring.inverse (1 - A))
            = (1 - A) * J₀ * ((Ring.inverse (1 - A) * (1 - A)) * J₀ * Ring.inverse (1 - A)) := by
                simp only [mul_assoc]
          _ = (1 - A) * (J₀ * J₀) * Ring.inverse (1 - A) := by rw [hRL, one_mul]; simp only [mul_assoc]
          _ = -((1 - A) * Ring.inverse (1 - A)) := by rw [hJ₀sq, mul_neg, mul_one, neg_mul]
          _ = -1 := by rw [hLR]
      exact congrFun (congrArg DFunLike.coe hsq) v
    · set w : E := Ring.inverse (1 - A) v
      have hw : w ≠ 0 := by
        intro h0
        apply hv
        have := congrFun (congrArg DFunLike.coe hLR) v
        change (1 - A) w = v at this
        rw [h0, map_zero] at this
        exact this.symm
      have hv_eq : v = (1 - A) w := by
        have := congrFun (congrArg DFunLike.coe hLR) v
        exact this.symm
      have hJv : invCayley J₀ A v = J₀ ((1 + A) w) := by
        change (1 - A) (J₀ w) = J₀ ((1 + A) w)
        have h := congrFun (congrArg DFunLike.coe hA_anti) w
        change J₀ (A w) = -(A (J₀ w)) at h
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.one_apply, map_add, h, sub_eq_add_neg]
        rfl
      rw [hJv, hv_eq]
      have hexp : om ((1 - A) w) (J₀ ((1 + A) w)) = om ((1 - gAdj om J₀ A * A) w) (J₀ w) := by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, map_sub, map_add,
          LinearMap.sub_apply, LinearMap.add_apply]
        have hcancel : om w (J₀ (A w)) - om (A w) (J₀ w) = 0 := by
          rw [h₀.symm (A w) w, sub_self]
        have hlast : om (A w) (J₀ (A w)) = om (gAdj om J₀ A (A w)) (J₀ w) :=
          (gAdj_spec h₀ A (A w) w).symm
        linarith
      rw [hexp]
      exact hpos_1AA.pos w hw
  have hcayley_back : cayley J₀ (invCayley J₀ A) = A := by
    have hJ : invCayley J₀ A = (1 - A) * J₀ * Ring.inverse (1 - A) := rfl
    have hJA : invCayley J₀ A * (1 - A) = (1 - A) * J₀ := by
      rw [hJ, mul_assoc, Ring.inverse_mul_cancel _ h1Au, mul_one]
    have h1A_J₀ : (1 - A) * J₀ = J₀ * (1 + A) := by
      rw [sub_mul, one_mul, mul_add, mul_one, hA_anti, neg_mul, sub_eq_add_neg]
    have hsum : (invCayley J₀ A + J₀) * A = invCayley J₀ A - J₀ := by
      have h1 : invCayley J₀ A - invCayley J₀ A * A = J₀ + J₀ * A := by
        have := hJA.trans h1A_J₀
        simpa only [mul_sub, mul_add, mul_one] using this
      rw [add_mul]
      calc invCayley J₀ A * A + J₀ * A
          = (J₀ + J₀ * A) + invCayley J₀ A * A - J₀ := by abel
        _ = (invCayley J₀ A - invCayley J₀ A * A) + invCayley J₀ A * A - J₀ := by rw [← h1]
        _ = invCayley J₀ A - J₀ := by abel
    have hu_sum : IsUnit (invCayley J₀ A + J₀) := isUnit_add_tame h₀ hJ_tame
    unfold cayley
    rw [← hsum, ← mul_assoc, Ring.inverse_mul_cancel _ hu_sum, one_mul]
  have hround : tameToAnti om J₀ (antiToTame om J₀ B) = B := by
    change cayley J₀ (invCayley J₀ A) *
      Ring.inverse (sqrtPos om J₀ (1 - gAdj om J₀ (cayley J₀ (invCayley J₀ A)) *
        cayley J₀ (invCayley J₀ A))) = B
    rw [hcayley_back, h1AA, sqrtPos_inv h₀ hM]
    have hinv_inv : Ring.inverse (Ring.inverse P) = P :=
      inv_unique (Ring.inverse_mul_cancel _ (isUnit_ringInverse hPu)) (Ring.inverse_mul_cancel P hPu)
    rw [hinv_inv]
    dsimp only [A]
    rw [mul_assoc, Ring.inverse_mul_cancel P hPu, mul_one]
  exact ⟨hM, hA_anti, h1AA, h1Au, hJ_tame, hround⟩

theorem tameToAnti_anti {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ J : E →L[ℝ] E}
    (h₀ : CompatData om J₀) (hJ : TameData om J) :
    J₀ * tameToAnti om J₀ J = -tameToAnti om J₀ J * J₀ := by
  obtain ⟨hA_anti, _, _, hN⟩ := cayley_properties h₀ hJ
  set A := cayley J₀ J
  set N := 1 - gAdj om J₀ A * A
  set Q := sqrtPos om J₀ N
  have hQu : IsUnit Q := isPosSelfAdj_isUnit (sqrtPos_isPosSelfAdj h₀ hN)
  have hN_comm : J₀ * N = N * J₀ := by
    dsimp only [N]
    have hAs := gAdj_anticomm h₀ hA_anti
    rw [mul_sub, mul_one, sub_mul, one_mul]
    congr 1
    calc J₀ * (gAdj om J₀ A * A) = (J₀ * gAdj om J₀ A) * A := by rw [mul_assoc]
      _ = (-gAdj om J₀ A * J₀) * A := by rw [hAs]
      _ = (-gAdj om J₀ A) * (J₀ * A) := by rw [mul_assoc]
      _ = (-gAdj om J₀ A) * (-A * J₀) := by rw [hA_anti]
      _ = gAdj om J₀ A * A * J₀ := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  have hQ_comm : J₀ * Q = Q * J₀ := sqrtPos_comm_J₀ h₀ hN hN_comm
  have hQinv_comm : J₀ * Ring.inverse Q = Ring.inverse Q * J₀ := by
    calc J₀ * Ring.inverse Q
        = Ring.inverse Q * Q * (J₀ * Ring.inverse Q) := by rw [Ring.inverse_mul_cancel Q hQu, one_mul]
      _ = Ring.inverse Q * (Q * J₀) * Ring.inverse Q := by simp only [mul_assoc]
      _ = Ring.inverse Q * (J₀ * Q) * Ring.inverse Q := by rw [← hQ_comm]
      _ = Ring.inverse Q * J₀ * (Q * Ring.inverse Q) := by simp only [mul_assoc]
      _ = Ring.inverse Q * J₀ := by rw [Ring.mul_inverse_cancel Q hQu, mul_one]
  change J₀ * (A * Ring.inverse Q) = -(A * Ring.inverse Q) * J₀
  calc J₀ * (A * Ring.inverse Q) = (J₀ * A) * Ring.inverse Q := by rw [mul_assoc]
    _ = (-A * J₀) * Ring.inverse Q := by rw [hA_anti]
    _ = (-A) * (J₀ * Ring.inverse Q) := by rw [mul_assoc]
    _ = (-A) * (Ring.inverse Q * J₀) := by rw [hQinv_comm]
    _ = -(A * Ring.inverse Q) * J₀ := by simp only [neg_mul, mul_assoc]

theorem antiToTame_tameToAnti {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ J : E →L[ℝ] E}
    (h₀ : CompatData om J₀) (hJ : TameData om J) :
    antiToTame om J₀ (tameToAnti om J₀ J) = J := by
  obtain ⟨_, _, hinvC, hN⟩ := cayley_properties h₀ hJ
  set A := cayley J₀ J
  set N := 1 - gAdj om J₀ A * A
  set Q := sqrtPos om J₀ N
  have hQ := sqrtPos_isPosSelfAdj h₀ hN
  have hQsq : Q * Q = N := sqrtPos_sq h₀ hN
  have hQu : IsUnit Q := isPosSelfAdj_isUnit hQ
  have hNu : IsUnit N := isPosSelfAdj_isUnit hN
  set B := A * Ring.inverse Q
  have hQinv_adj : gAdj om J₀ (Ring.inverse Q) = Ring.inverse Q :=
    (gAdj_unique h₀ (isPosSelfAdj_inv h₀ hQ).symm).symm
  have hQinv_sq : Ring.inverse Q * Ring.inverse Q = Ring.inverse N := by
    apply inv_unique (Y := N)
    · rw [← hQsq, mul_assoc, ← mul_assoc (Ring.inverse Q) Q Q, Ring.inverse_mul_cancel Q hQu,
        one_mul, Ring.inverse_mul_cancel Q hQu]
    · exact Ring.mul_inverse_cancel N hNu
  have hQ_comm_N : Ring.inverse Q * N = N * Ring.inverse Q := by
    rw [← hQsq]
    calc Ring.inverse Q * (Q * Q) = (Ring.inverse Q * Q) * Q := by rw [mul_assoc]
      _ = Q := by rw [Ring.inverse_mul_cancel Q hQu, one_mul]
      _ = Q * (Q * Ring.inverse Q) := by rw [Ring.mul_inverse_cancel Q hQu, mul_one]
      _ = (Q * Q) * Ring.inverse Q := by rw [mul_assoc]
  have h1BB : 1 + gAdj om J₀ B * B = Ring.inverse N := by
    dsimp only [B]
    rw [gAdj_mul h₀, hQinv_adj]
    have hAA : gAdj om J₀ A * A = 1 - N := by dsimp only [N]; abel
    calc 1 + Ring.inverse Q * gAdj om J₀ A * (A * Ring.inverse Q)
        = 1 + Ring.inverse Q * (gAdj om J₀ A * A) * Ring.inverse Q := by simp only [mul_assoc]
      _ = 1 + Ring.inverse Q * (1 - N) * Ring.inverse Q := by rw [hAA]
      _ = 1 + (Ring.inverse Q - Ring.inverse Q * N) * Ring.inverse Q := by rw [mul_sub, mul_one]
      _ = 1 + (Ring.inverse Q * Ring.inverse Q - N * Ring.inverse Q * Ring.inverse Q) := by
            rw [hQ_comm_N, sub_mul]
      _ = 1 + (Ring.inverse Q * Ring.inverse Q - N * (Ring.inverse Q * Ring.inverse Q)) := by
            rw [mul_assoc]
      _ = 1 + (Ring.inverse N - N * Ring.inverse N) := by rw [hQinv_sq]
      _ = 1 + (Ring.inverse N - 1) := by rw [Ring.mul_inverse_cancel N hNu]
      _ = Ring.inverse N := by abel
  change invCayley J₀ (B * Ring.inverse (sqrtPos om J₀ (1 + gAdj om J₀ B * B))) = J
  rw [h1BB, sqrtPos_inv h₀ hN]
  have hinv_inv : Ring.inverse (Ring.inverse Q) = Q :=
    inv_unique (Ring.inverse_mul_cancel _ (isUnit_ringInverse hQu)) (Ring.inverse_mul_cancel Q hQu)
  rw [hinv_inv]
  dsimp only [B]
  rw [mul_assoc, Ring.inverse_mul_cancel Q hQu, mul_one]
  exact hinvC

theorem tameToAnti_conj {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ J : E →L[ℝ] E}
    (h₀ : CompatData om J₀) (hJ : TameData om J) (C : E ≃L[ℝ] E) :
    let om' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      { toFun := fun u => (om (C u)).comp C.toLinearMap
        map_add' := fun u₁ u₂ => by ext v; simp
        map_smul' := fun c u => by ext v; simp }
    let J₀' : E →L[ℝ] E := (C.symm : E →L[ℝ] E) * J₀ * (C : E →L[ℝ] E)
    tameToAnti om' J₀' ((C.symm : E →L[ℝ] E) * J * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * tameToAnti om J₀ J * (C : E →L[ℝ] E) := by
  intro om' J₀'
  have hcd : (C : E →L[ℝ] E) * (C.symm : E →L[ℝ] E) = 1 := by ext x; simp
  have hdc : (C.symm : E →L[ℝ] E) * (C : E →L[ℝ] E) = 1 := by ext x; simp
  have hcancel : ∀ X : E →L[ℝ] E, (C : E →L[ℝ] E) * ((C.symm : E →L[ℝ] E) * X) = X := fun X => by
    rw [← mul_assoc, hcd, one_mul]
  have hcay : cayley J₀' ((C.symm : E →L[ℝ] E) * J * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * cayley J₀ J * (C : E →L[ℝ] E) := by
    unfold cayley
    have hsum : (C.symm : E →L[ℝ] E) * J * (C : E →L[ℝ] E) + J₀' =
        (C.symm : E →L[ℝ] E) * (J + J₀) * (C : E →L[ℝ] E) := by
      dsimp only [J₀']; rw [← add_mul, ← mul_add]
    have hdiff : (C.symm : E →L[ℝ] E) * J * (C : E →L[ℝ] E) - J₀' =
        (C.symm : E →L[ℝ] E) * (J - J₀) * (C : E →L[ℝ] E) := by
      dsimp only [J₀']; rw [← sub_mul, ← mul_sub]
    rw [hsum, hdiff, conj_inv hcd hdc]
    simp only [mul_assoc, hcancel]
  have hN := (cayley_properties h₀ hJ).2.2.2
  unfold tameToAnti
  dsimp only
  rw [hcay, gAdj_conj h₀ C]
  have hinner : 1 - (C.symm : E →L[ℝ] E) * gAdj om J₀ (cayley J₀ J) * (C : E →L[ℝ] E) *
      ((C.symm : E →L[ℝ] E) * cayley J₀ J * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * (1 - gAdj om J₀ (cayley J₀ J) * cayley J₀ J) * (C : E →L[ℝ] E) := by
    have hprod : (C.symm : E →L[ℝ] E) * gAdj om J₀ (cayley J₀ J) * (C : E →L[ℝ] E) *
        ((C.symm : E →L[ℝ] E) * cayley J₀ J * (C : E →L[ℝ] E)) =
        (C.symm : E →L[ℝ] E) * (gAdj om J₀ (cayley J₀ J) * cayley J₀ J) * (C : E →L[ℝ] E) := by
      simp only [mul_assoc, hcancel]
    rw [hprod, mul_sub, sub_mul, mul_one, hdc]
  rw [hinner, sqrtPos_conj h₀ C hN, conj_inv hcd hdc]
  simp only [mul_assoc, hcancel]

theorem antiToTame_conj {om : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {J₀ B : E →L[ℝ] E}
    (h₀ : CompatData om J₀) (C : E ≃L[ℝ] E) :
    let om' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      { toFun := fun u => (om (C u)).comp C.toLinearMap
        map_add' := fun u₁ u₂ => by ext v; simp
        map_smul' := fun c u => by ext v; simp }
    let J₀' : E →L[ℝ] E := (C.symm : E →L[ℝ] E) * J₀ * (C : E →L[ℝ] E)
    antiToTame om' J₀' ((C.symm : E →L[ℝ] E) * B * (C : E →L[ℝ] E)) =
      (C.symm : E →L[ℝ] E) * antiToTame om J₀ B * (C : E →L[ℝ] E) := by
  intro om' J₀'
  have hcd : (C : E →L[ℝ] E) * (C.symm : E →L[ℝ] E) = 1 := by ext x; simp
  have hdc : (C.symm : E →L[ℝ] E) * (C : E →L[ℝ] E) = 1 := by ext x; simp
  have hcancel : ∀ X : E →L[ℝ] E, (C : E →L[ℝ] E) * ((C.symm : E →L[ℝ] E) * X) = X := fun X => by
    rw [← mul_assoc, hcd, one_mul]
  have hM := anti_pos_one_add h₀ B
  have hA : ((C.symm : E →L[ℝ] E) * B * (C : E →L[ℝ] E)) *
      Ring.inverse (sqrtPos om' J₀' (1 + gAdj om' J₀' ((C.symm : E →L[ℝ] E) * B * (C : E →L[ℝ] E)) *
        ((C.symm : E →L[ℝ] E) * B * (C : E →L[ℝ] E)))) =
      (C.symm : E →L[ℝ] E) * (B * Ring.inverse (sqrtPos om J₀ (1 + gAdj om J₀ B * B))) *
        (C : E →L[ℝ] E) := by
    rw [gAdj_conj h₀ C]
    have hinner : 1 + (C.symm : E →L[ℝ] E) * gAdj om J₀ B * (C : E →L[ℝ] E) *
        ((C.symm : E →L[ℝ] E) * B * (C : E →L[ℝ] E)) =
        (C.symm : E →L[ℝ] E) * (1 + gAdj om J₀ B * B) * (C : E →L[ℝ] E) := by
      have hprod : (C.symm : E →L[ℝ] E) * gAdj om J₀ B * (C : E →L[ℝ] E) *
          ((C.symm : E →L[ℝ] E) * B * (C : E →L[ℝ] E)) =
          (C.symm : E →L[ℝ] E) * (gAdj om J₀ B * B) * (C : E →L[ℝ] E) := by
        simp only [mul_assoc, hcancel]
      rw [hprod, mul_add, add_mul, mul_one, hdc]
    rw [hinner, sqrtPos_conj h₀ C hM, conj_inv hcd hdc]
    simp only [mul_assoc, hcancel]
  unfold antiToTame invCayley
  dsimp only
  rw [hA]
  set A := B * Ring.inverse (sqrtPos om J₀ (1 + gAdj om J₀ B * B))
  have h1A : 1 - (C.symm : E →L[ℝ] E) * A * (C : E →L[ℝ] E) =
      (C.symm : E →L[ℝ] E) * (1 - A) * (C : E →L[ℝ] E) := by
    rw [mul_sub, sub_mul, mul_one, hdc]
  rw [h1A, conj_inv hcd hdc]
  dsimp only [J₀']
  simp only [mul_assoc, hcancel]

section SmoothDiffeo

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem contDiffOn_tameToAnti {U : Set D} (hUo : IsOpen U)
    {om : D → E →L[ℝ] E →L[ℝ] ℝ} {J₀ J : D → E →L[ℝ] E}
    (hom : ContDiffOn ℝ ∞ om U) (hJ₀ : ContDiffOn ℝ ∞ J₀ U) (hJ : ContDiffOn ℝ ∞ J U)
    (hcompat : ∀ q ∈ U, CompatData (clmBilin (om q)) (J₀ q))
    (htame : ∀ q ∈ U, TameData (clmBilin (om q)) (J q)) :
    ContDiffOn ℝ ∞ (fun q => tameToAnti (clmBilin (om q)) (J₀ q) (J q)) U := by
  have hA : ContDiffOn ℝ ∞ (fun q => cayley (J₀ q) (J q)) U := by
    unfold cayley
    exact (contDiffOn_ring_inverse (hJ.add hJ₀)
      (fun q hq => isUnit_add_tame (hcompat q hq) (htame q hq))).mul (hJ.sub hJ₀)
  have hAdj : ContDiffOn ℝ ∞ (fun q => gAdj (clmBilin (om q)) (J₀ q)
      (cayley (J₀ q) (J q))) U :=
    contDiffOn_gAdj hom hJ₀ hA hcompat
  have hN : ContDiffOn ℝ ∞ (fun q => 1 - gAdj (clmBilin (om q)) (J₀ q)
      (cayley (J₀ q) (J q)) * cayley (J₀ q) (J q)) U :=
    contDiffOn_const.sub (hAdj.mul hA)
  have hNpos : ∀ q ∈ U, IsPosSelfAdj (clmBilin (om q)) (J₀ q)
      (1 - gAdj (clmBilin (om q)) (J₀ q) (cayley (J₀ q) (J q)) *
        cayley (J₀ q) (J q)) :=
    fun q hq => (cayley_properties (hcompat q hq) (htame q hq)).2.2.2
  have hQ := contDiffOn_sqrtPos hUo hom hJ₀ hN hcompat hNpos
  have hQinv := contDiffOn_ring_inverse hQ
    (fun q hq => isPosSelfAdj_isUnit (sqrtPos_isPosSelfAdj (hcompat q hq) (hNpos q hq)))
  exact hA.mul hQinv

theorem contDiffOn_antiToTame {U : Set D} (hUo : IsOpen U)
    {om : D → E →L[ℝ] E →L[ℝ] ℝ} {J₀ B : D → E →L[ℝ] E}
    (hom : ContDiffOn ℝ ∞ om U) (hJ₀ : ContDiffOn ℝ ∞ J₀ U) (hB : ContDiffOn ℝ ∞ B U)
    (hcompat : ∀ q ∈ U, CompatData (clmBilin (om q)) (J₀ q))
    (hanti : ∀ q ∈ U, J₀ q * B q = -B q * J₀ q) :
    ContDiffOn ℝ ∞ (fun q => antiToTame (clmBilin (om q)) (J₀ q) (B q)) U := by
  have hAdj := contDiffOn_gAdj hom hJ₀ hB hcompat
  have hM : ContDiffOn ℝ ∞ (fun q => 1 + gAdj (clmBilin (om q)) (J₀ q) (B q) * B q) U :=
    contDiffOn_const.add (hAdj.mul hB)
  have hMpos : ∀ q ∈ U, IsPosSelfAdj (clmBilin (om q)) (J₀ q)
      (1 + gAdj (clmBilin (om q)) (J₀ q) (B q) * B q) :=
    fun q hq => anti_pos_one_add (hcompat q hq) (B q)
  have hP := contDiffOn_sqrtPos hUo hom hJ₀ hM hcompat hMpos
  have hPinv := contDiffOn_ring_inverse hP
    (fun q hq => isPosSelfAdj_isUnit (sqrtPos_isPosSelfAdj (hcompat q hq) (hMpos q hq)))
  have hA : ContDiffOn ℝ ∞ (fun q => B q * Ring.inverse (sqrtPos (clmBilin (om q))
      (J₀ q) (1 + gAdj (clmBilin (om q)) (J₀ q) (B q) * B q))) U :=
    hB.mul hPinv
  have h1A : ContDiffOn ℝ ∞ (fun q => 1 - B q * Ring.inverse (sqrtPos (clmBilin (om q))
      (J₀ q) (1 + gAdj (clmBilin (om q)) (J₀ q) (B q) * B q))) U :=
    contDiffOn_const.sub hA
  have h1Ainv := contDiffOn_ring_inverse h1A
    (fun q hq => (antiToTame_properties (hcompat q hq) (hanti q hq)).2.2.2.1)
  unfold antiToTame invCayley
  exact (h1A.mul hJ₀).mul h1Ainv

end SmoothDiffeo

end CayleyPolar

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.TameBall
end
