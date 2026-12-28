import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Frames
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.TopStratum
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Orient

/-!
# The cellular model inside the stratified complex of Proposition 6.2.2

For the corner atlas of the top stratum, the cellular complex of the proper strata is identified,
with a shift of one and with signs, with the summands of the proper strata in the stratified
virtual cochains.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 600000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- The classical decidable equality, as used by the generic cellular definitions. -/
local instance (priority := high) decEqProperPhi : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

/-- The top stratum is above every stratum. -/
theorem le_topS (a : c.F.X.Strata t) : a ≤ c.top t h := FModule.Strata.le_top _ _ _ a

theorem not_topPair (a : Proper c.F.X h) : ¬ IsTopPair a.1 (c.top t h) := fun e =>
  a.2 ((FModule.Strata.codim_eq_zero_iff _ t h _).1 e.1)

/-- The terms below the top stratum. -/
abbrev topG : Proper c.F.X h ⥤ ComplexOf c.R :=
  topFunctor (bdDiag (c.coh t)) (c.top t h) (le_topS c t h)

/-- The cellular data of the proper strata. -/
abbrev topB : BoolStrata (Proper c.F.X h) := cellB c.F.X h

theorem theta (a : Proper c.F.X h) :
    bdTerm c.data t (le_topS c t h a.1) = relTerm c.data t (le_topS c t h a.1) :=
  bdTerm_of_not c.data t _ (not_topPair c t h a)

theorem eqToHom_cancel_f {X Y : ComplexOf c.R} (e : X = Y) (q : ℤ) (x : X.X q) :
    (eqToHom e.symm).f q ((eqToHom e).f q x) = x := by
  subst e
  rfl

/-- The relative cochains of the closed stratum `≤ a`. -/
abbrev rlv (a : c.F.X.Strata t) : ComplexOf c.R := relV c.data t (le_topS c t h a)

/-- A cochain of a proper stratum as a relative cochain. -/
def toRel (a : Proper c.F.X h) (q m : ℤ) (hq : q - (a.1.codim : ℤ) = m) :
    ((topG c t h).obj a).X q →ₗ[c.R] (rlv c t h a.1).X m :=
  (castX (rlv c t h a.1) hq).comp ((eqToHom (theta c t h a)).f q).hom

/-- The inverse of `toRel`. -/
def ofRel (a : Proper c.F.X h) (q m : ℤ) (hq : q - (a.1.codim : ℤ) = m) :
    (rlv c t h a.1).X m →ₗ[c.R] ((topG c t h).obj a).X q :=
  ((eqToHom (theta c t h a).symm).f q).hom.comp (castX (rlv c t h a.1) hq.symm)

theorem ofRel_toRel (a : Proper c.F.X h) (q m : ℤ) (hq : q - (a.1.codim : ℤ) = m)
    (x : ((topG c t h).obj a).X q) : ofRel c t h a q m hq (toRel c t h a q m hq x) = x := by
  subst hq
  simp only [ofRel, toRel, LinearMap.comp_apply, castX, eqToHom_refl]
  exact eqToHom_cancel_f c (theta c t h a) q x

theorem toRel_ofRel (a : Proper c.F.X h) (q m : ℤ) (hq : q - (a.1.codim : ℤ) = m)
    (y : (rlv c t h a.1).X m) : toRel c t h a q m hq (ofRel c t h a q m hq y) = y := by
  subst hq
  simp only [ofRel, toRel, LinearMap.comp_apply, castX, eqToHom_refl]
  exact eqToHom_cancel_f c (theta c t h a).symm q y

theorem toRel_d (a : Proper c.F.X h) (q m q' m' : ℤ) (hq : q - (a.1.codim : ℤ) = m)
    (hq' : q' - (a.1.codim : ℤ) = m') (x : ((topG c t h).obj a).X q) :
    (rlv c t h a.1).d m m' (toRel c t h a q m hq x) =
      toRel c t h a q' m' hq' (((topG c t h).obj a).d q q' x) := by
  simp only [toRel, LinearMap.comp_apply]
  rw [castX_d (rlv c t h a.1) hq hq']
  refine congrArg (castX (rlv c t h a.1) hq') ?_
  exact ConcreteCategory.congr_hom ((eqToHom (theta c t h a)).comm q q') x

theorem codim_eq (a : Proper c.F.X h) : (a.1.codim : ℤ) = (rank a : ℤ) + 1 := by
  have := codim_of_rank c.F.X h a
  omega

theorem cell_degree (a : Proper c.F.X h) {m n : ℤ} (hmn : m + 1 = n) :
    n + (rank a : ℤ) - (a.1.codim : ℤ) = m := by
  rw [codim_eq]
  omega

/-- The stratified complex of the corner atlas of the top stratum. -/
abbrev topTerm (q : ℤ) : Type :=
  StratumTerm (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
    (fullSupport _) q

/-- The inclusion of the summand of a stratum. -/
abbrev topIn (a : c.F.X.Strata t) (q : ℤ) :=
  stratumIn (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
    (fullSupport _) (cs c t h a) q

variable (lam : ((topAtlas c t h).orientData.line (cs c t h (c.top t h))).carrier ≃ₗ[ℤ] ℤ)

/-- The basis of the orientation line over the coefficient ring. -/
def eR (a : c.F.X.Strata t) : lineR (topAtlas c t h) c.R (cs c t h a) :=
  ((1 : c.R) ⊗ₜ[ℤ] basis c t h lam a : c.R ⊗[ℤ]
    ((topAtlas c t h).orientData.line (cs c t h a)).carrier)

/-- `γ ↦ γ ⊗ e_a`. -/
def gen (a : c.F.X.Strata t) (q : ℤ) : (rlv c t h a).X q →ₗ[c.R] topTerm c t h q :=
  (topIn c t h a q).comp
    ((TensorProduct.mk c.R _ (lineR (topAtlas c t h) c.R (cs c t h a))).flip (eR c t h lam a))

/-- The sign of the comparison in the cellular degree `n`. -/
def sig (a : Proper c.F.X h) (n : ℤ) : ℤˣ := (-1) ^ ((rank a : ℤ) * n)

theorem sig_sq (a : Proper c.F.X h) (n : ℤ) :
    ((sig c t h a n : ℤˣ) : ℤ) * ((sig c t h a n : ℤˣ) : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The comparison on one summand. -/
def phiAt (m n : ℤ) (hmn : m + 1 = n) (a : Proper c.F.X h) :
    ((topG c t h).obj a).X (n + (rank a : ℤ)) →ₗ[c.R] topTerm c t h m :=
  ((sig c t h a n : ℤˣ) : ℤ) •
    (gen c t h lam a.1 m).comp (toRel c t h a _ m (cell_degree c t h a hmn))

/-- The comparison of the cellular complex with the stratified complex. -/
def phi (m n : ℤ) (hmn : m + 1 = n) : CellTerm (topB c t h) (topG c t h) n →ₗ[c.R] topTerm c t h m :=
  DirectSum.toModule c.R _ _ fun a => phiAt c t h lam m n hmn a

theorem phi_lof (m n : ℤ) (hmn : m + 1 = n) (a : Proper c.F.X h)
    (y : ((topG c t h).obj a).X (n + (rank a : ℤ))) :
    phi c t h lam m n hmn (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) a y) =
      phiAt c t h lam m n hmn a y :=
  DirectSum.toModule_lof (ι := Proper c.F.X h) c.R
    (M := fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a)))
    (φ := fun a => phiAt c t h lam m n hmn a) a y

/-- The component of the comparison on a proper stratum. -/
theorem phi_component (m n : ℤ) (hmn : m + 1 = n) (a : Proper c.F.X h)
    (x : CellTerm (topB c t h) (topG c t h) n) :
    DirectSum.component c.R _ (fun s => stratumSummand (topAtlas c t h)
        (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h)) (fullSupport _) s m)
        (cs c t h a.1) (phi c t h lam m n hmn x) =
      ((sig c t h a n : ℤˣ) : ℤ) •
        ((toRel c t h a _ m (cell_degree c t h a hmn) (x a) :
          (rlv c t h a.1).X m) ⊗ₜ[c.R] eR c t h lam a.1) := by
  refine DirectSum.induction_on x ?_ (fun b y => ?_) (fun x y hx hy => ?_)
  · rw [map_zero, map_zero]
    change (0 : _) = ((sig c t h a n : ℤˣ) : ℤ) • (toRel c t h a _ m (cell_degree c t h a hmn) 0 ⊗ₜ[c.R] eR c t h lam a.1)
    rw [map_zero, TensorProduct.zero_tmul, smul_zero]
  · rw [show DirectSum.of _ b y = DirectSum.lof c.R _
      (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) b y from rfl, phi_lof]
    by_cases hb : b = a
    · subst hb
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      have e : phiAt c t h lam m n hmn b y = ((sig c t h b n : ℤˣ) : ℤ) •
          topIn c t h b.1 m (toRel c t h b _ m (cell_degree c t h b hmn) y ⊗ₜ[c.R]
            eR c t h lam b.1) := rfl
      rw [e, map_zsmul]
      erw [DirectSum.component.lof_self]
      simp only [← Int.cast_smul_eq_zsmul c.R]
      try rfl
    · have hne : cs c t h b.1 ≠ cs c t h a.1 := fun e =>
        hb (Subtype.ext (congrArg Subtype.val e : _))
      have h0 : (DirectSum.lof c.R _
          (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) b y :
            CellTerm (topB c t h) (topG c t h) n) a = 0 := by
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hb]
      rw [h0, map_zero, TensorProduct.zero_tmul, smul_zero]
      simp only [phiAt, LinearMap.smul_apply, LinearMap.comp_apply, gen, map_zsmul]
      rw [DirectSum.component.of, dif_neg hne, smul_zero]
  · rw [map_add, map_add, hx, hy, DirectSum.add_apply, map_add, TensorProduct.add_tmul, smul_add]

theorem tmul_eR (a : c.F.X.Strata t) {M : Type} [AddCommGroup M] [Module c.R M]
    (z : M ⊗[c.R] lineR (topAtlas c t h) c.R (cs c t h a)) :
    contractLine c.R (frame c t h lam a) z ⊗ₜ[c.R]
      eR c t h lam a = z := by
  refine TensorProduct.induction_on z ?_ (fun x w => ?_) (fun x y hx hy => ?_)
  · rw [map_zero, TensorProduct.zero_tmul]
  · change (c.R ⊗[ℤ] ((topAtlas c t h).orientData.line (cs c t h a)).carrier) at w
    refine TensorProduct.induction_on w ?_ (fun r v => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
    · change contractLine c.R (frame c t h lam a) (x ⊗ₜ[c.R] (0 : lineR (topAtlas c t h) c.R
        (cs c t h a))) ⊗ₜ[c.R] eR c t h lam a = x ⊗ₜ[c.R] (0 : lineR (topAtlas c t h) c.R
        (cs c t h a))
      rw [TensorProduct.tmul_zero, map_zero, TensorProduct.zero_tmul]
    · have e : (r ⊗ₜ[ℤ] v : c.R ⊗[ℤ] ((topAtlas c t h).orientData.line (cs c t h a)).carrier) =
          r • ((1 : c.R) ⊗ₜ[ℤ] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have e' : (x ⊗ₜ[c.R] (r ⊗ₜ[ℤ] v : c.R ⊗[ℤ]
            ((topAtlas c t h).orientData.line (cs c t h a)).carrier) :
            M ⊗[c.R] lineR (topAtlas c t h) c.R (cs c t h a)) =
          (r • x) ⊗ₜ[c.R] ((1 : c.R) ⊗ₜ[ℤ] v : c.R ⊗[ℤ]
            ((topAtlas c t h).orientData.line (cs c t h a)).carrier) := by
        rw [e, TensorProduct.smul_tmul]
      change contractLine c.R (frame c t h lam a) (x ⊗ₜ[c.R] (r ⊗ₜ[ℤ] v : c.R ⊗[ℤ]
          ((topAtlas c t h).orientData.line (cs c t h a)).carrier)) ⊗ₜ[c.R] eR c t h lam a = _
      refine Eq.trans ?_ e'.symm
      rw [e']
      rw [ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.contractLine_tmul]
      have hv := frame_smul_basis c t h lam a v
      have h1 : ((1 : c.R) ⊗ₜ[ℤ] v : c.R ⊗[ℤ]
            ((topAtlas c t h).orientData.line (cs c t h a)).carrier) =
          ((frame c t h lam a v : ℤ) : c.R) •
            ((1 : c.R) ⊗ₜ[ℤ] basis c t h lam a) := by
        conv_lhs => rw [← hv]
        rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
      conv_rhs => rw [show (((1 : c.R) ⊗ₜ[ℤ] v : c.R ⊗[ℤ]
          ((topAtlas c t h).orientData.line (cs c t h a)).carrier) :
          lineR (topAtlas c t h) c.R (cs c t h a)) =
          ((frame c t h lam a v : ℤ) : c.R) • eR c t h lam a from h1]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · change contractLine c.R (frame c t h lam a) (x ⊗ₜ[c.R] ((w₁ + w₂ : c.R ⊗[ℤ]
          ((topAtlas c t h).orientData.line (cs c t h a)).carrier) :
          lineR (topAtlas c t h) c.R (cs c t h a))) ⊗ₜ[c.R] eR c t h lam a = _
      erw [TensorProduct.tmul_add, map_add, TensorProduct.add_tmul]
      exact congrArg₂ (· + ·) h₁ h₂
  · rw [map_add, TensorProduct.add_tmul, hx, hy]

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
