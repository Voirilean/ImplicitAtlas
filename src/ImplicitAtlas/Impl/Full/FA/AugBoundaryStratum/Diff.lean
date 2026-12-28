import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Phi
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic

/-!
# The differential of the comparison of the cellular model

`d (φ x) = φ (d x) + e_top ⊗ t x`, where `t x` collects the pushes into the top stratum.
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
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- The classical decidable equality, as used by the generic cellular definitions. -/
local instance (priority := high) decEqProperDiff : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

/-- The diagram of relative cochains of the closed stratum `≤ a` of the top stratum. -/
abbrev dRel (a : c.F.X.Strata t) :=
  stratumDiagram (topAtlas c t h) (c.data.valid t (c.top t h)) c.R
    (c.data.units t (c.top t h)) (fullSupport _) (cs c t h a)

theorem tot_d {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram c.R S) (m : ℤ)
    (x : HA.flagSum F m) : (HA.totalDiagram F).d m (m+1) x = HA.flagD F m x := by
  rw [HA.totalDiagram_d]
  rfl

theorem rlv_zero (a : c.F.X.Strata t) (hr : ¬ Reg c t h a) (m : ℤ)
    (z : HA.flagSum (dRel c t h a) m) : z = 0 := by
  refine flagSum_eq_zero (fun a' b _ m y => ?_) m z
  haveI : IsEmpty ↥(deform (closedAtlas (topAtlas c t h) (c.data.valid t (c.top t h))
      (cs c t h a)) a' b) :=
    ⟨fun p => hr ⟨b, p.val.2.2.val, p.property.2.1, p.val.2.2.property⟩⟩
  exact partialRel_eq_zero_of_isEmpty (closedAtlas (topAtlas c t h)
    (c.data.valid t (c.top t h)) (cs c t h a)) c.R a' b _ m y

theorem shiftSign_eq_zpow (n : ℤ) :
    HA.shiftSign c.R n = ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) : c.R) := by
  refine Int.induction_on n ?_ (fun i ih => ?_) (fun i ih => ?_)
  · simp [HA.shiftSign, HA.parityOf]
  · rw [HA.shiftSign_succ, ih, zpow_add_one]
    simp
  · have e : HA.shiftSign c.R (-(i:ℤ) - 1 + 1) = - HA.shiftSign c.R (-(i:ℤ) - 1) := by
      rw [HA.shiftSign_succ]
    rw [sub_add_cancel, ih] at e
    rw [zpow_sub_one, show (-1 : ℤˣ)⁻¹ = -1 from rfl, Units.val_mul, Units.val_neg,
      Units.val_one, mul_neg_one, Int.cast_neg, e, neg_neg]

theorem shiftSign_smul {M : Type} [AddCommGroup M] [Module c.R M] (n : ℤ) (x : M) :
    HA.shiftSign c.R n • x = (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) • x := by
  rw [shiftSign_eq_zpow, Int.cast_smul_eq_zsmul]

theorem neg_one_zpow_congr {a b : ℤ} (hab : Even (a - b)) : (-1 : ℤˣ) ^ a = (-1) ^ b := by
  obtain ⟨k, hk⟩ := hab
  rw [show a = b + (k + k) by omega, zpow_add, zpow_add, Int.units_mul_self, mul_one]

theorem sum_strata {M : Type} [AddCommMonoid M]
    (G : {u : c.F.X.Strata t // u ≤ c.top t h} → M) :
    ∑ u, G u = G (cs c t h (c.top t h)) + ∑ a : Proper c.F.X h, G (cs c t h a.1) := by
  have hbij : Function.Bijective (fun a : c.F.X.Strata t => cs c t h a) :=
    ⟨fun a b e => congrArg Subtype.val e, fun u => ⟨u.1, Subtype.ext rfl⟩⟩
  rw [← Fintype.sum_bijective (fun a : c.F.X.Strata t => cs c t h a) hbij
    (fun a => G (cs c t h a)) G (fun _ => rfl)]
  rw [← Finset.add_sum_erase Finset.univ (fun a => G (cs c t h a)) (Finset.mem_univ (c.top t h))]
  refine congrArg (G (cs c t h (c.top t h)) + ·) ?_
  exact Finset.sum_subtype _ (fun x => ⟨fun hx => (Finset.mem_erase.1 hx).1,
    fun hx => Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩⟩) (fun a => G (cs c t h a))

variable (lam : ((topAtlas c t h).orientData.line (cs c t h (c.top t h))).carrier ≃ₗ[ℤ] ℤ)

/-- The term of the stratified differential from the stratum `a` into the stratum `u`. -/
def dTerm (a : c.F.X.Strata t) (m : ℤ) (z : HA.flagSum (dRel c t h a) m)
    (u : {u : c.F.X.Strata t // u ≤ c.top t h}) : topTerm c t h (m+1) :=
  if h' : cs c t h a ≤ u ∧ (topAtlas c t h).baseStrata.dim u =
      (topAtlas c t h).baseStrata.dim (cs c t h a) + 1 then
    stratumIn (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
      (fullSupport _) u (m+1)
      (pushOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) h'.1 1 h'.2 m (m+1) rfl z ⊗ₜ[c.R]
        coboundaryR (topAtlas c t h) c.R h'.1 h'.2 (eR c t h lam a))
  else 0

theorem stratumD_gen (a : c.F.X.Strata t) (m : ℤ) (z : HA.flagSum (dRel c t h a) m) :
    stratumD (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) m (gen c t h lam a m z) =
      gen c t h lam a (m+1) (HA.flagD (dRel c t h a) m z) +
        HA.shiftSign c.R m • ∑ u, dTerm c t h lam a m z u := by
  change stratumD (topAtlas c t h) (c.data.valid t (c.top t h)) c.R
    (c.data.units t (c.top t h)) (fullSupport _) m
    (stratumIn (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
      (fullSupport _) (cs c t h a) m (z ⊗ₜ[c.R] eR c t h lam a)) = _
  refine (stratumD_tmul _ _ _ _ _ _ _ _ _).trans ?_
  have hs : ∀ f g : {u : c.F.X.Strata t // u ≤ c.top t h} → topTerm c t h (m+1),
      (∀ u, f u = g u) → ∑ u, f u = ∑ u, g u :=
    fun f g e => Finset.sum_congr rfl fun u _ => e u
  refine congrArg₂ (· + ·) rfl (congrArg (fun x => HA.shiftSign c.R m • x)
    (hs _ _ fun u => ?_))
  unfold dTerm
  split_ifs <;> rfl

theorem cob_eR (a b : c.F.X.Strata t) (hr : Reg c t h a) (hab : a ≤ b)
    (hc : b.codim + 1 = a.codim) (h1 : cs c t h a ≤ cs c t h b)
    (h2 : (topAtlas c t h).baseStrata.dim (cs c t h b) =
      (topAtlas c t h).baseStrata.dim (cs c t h a) + 1) :
    coboundaryR (topAtlas c t h) c.R h1 h2 (eR c t h lam a) =
      (((-1 : ℤˣ) ^ (a.codim - 1) * sgn a b : ℤˣ) : ℤ) • eR c t h lam b := by
  have e := frame_cob c t h lam a b hr hab hc
  change ((1 : c.R) ⊗ₜ[ℤ] (cob c t h hab hc (basis c t h lam a)) :
    c.R ⊗[ℤ] ((topAtlas c t h).orientData.line (cs c t h b)).carrier) = _
  rw [e, TensorProduct.tmul_smul]
  rfl

theorem pushOp_congr {s u : {u : c.F.X.Strata t // u ≤ c.top t h}} (hst : s ≤ u) (k k' : ℤ)
    (e : k = k')
    (hk : (topAtlas c t h).baseStrata.dim u = (topAtlas c t h).baseStrata.dim s + k)
    (hk' : (topAtlas c t h).baseStrata.dim u = (topAtlas c t h).baseStrata.dim s + k')
    (q q' : ℤ) (hq : q' = q + k) (hq' : q' = q + k')
    (z : HA.flagSum (stratumDiagram (topAtlas c t h) (c.data.valid t (c.top t h)) c.R
      (c.data.units t (c.top t h)) (fullSupport _) s) q) :
    pushOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) hst k hk q q' hq z =
      pushOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) hst k' hk' q q' hq' z := by
  subst e
  rfl

/-- The structure maps between proper strata are the pushforwards. -/
theorem push_compat (a c' : Proper c.F.X h) (hac : a ≤ c') (hcod : c'.1.codim + 1 = a.1.codim)
    (h1 : cs c t h a.1 ≤ cs c t h c'.1)
    (h2 : (topAtlas c t h).baseStrata.dim (cs c t h c'.1) =
      (topAtlas c t h).baseStrata.dim (cs c t h a.1) + 1)
    (q q' : ℤ) (e : q = q') (m m' : ℤ) (hm : q - (a.1.codim : ℤ) = m)
    (hm' : q' - (c'.1.codim : ℤ) = m') (hmm : m' = m + 1) (y : ((topG c t h).obj a).X q) :
    toRel c t h c' q' m' hm'
        ((((topG c t h).map (homOfLE hac)).f q ≫
          (((topG c t h).obj c').XIsoOfEq e).hom).hom y) =
      pushOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) h1 1 h2 m m' hmm (toRel c t h a q m hm y) := by
  subst e
  subst hm
  subst hm'
  have hne : a.1 ≠ c'.1 := fun e => by rw [e] at hcod; omega
  have hcd : ¬ IsTopPair c'.1 (c.top t h) := not_topPair c t h c'
  have hle : a.1 ≤ c'.1 := hac
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  simp only [toRel, LinearMap.comp_apply, castX]
  change (eqToHom (theta c t h c')).f q
    ((bdMap c.data t (le_topS c t h a.1) (le_topS c t h c'.1) hle le_rfl).f q y) = _
  rw [bdMap, dif_neg hcd, relMap, (c.coh t).extend_self, AugmentedFlow.shiftMap_id]
  erw [Category.id_comp, pushMap_of_ne c.data t hle (le_topS c t h c'.1) hne]
  change (eqToHom (theta c t h c')).f q ((eqToHom (theta c t h c').symm).f q
    ((pushHom c.data t hle (le_topS c t h c'.1)).f q ((eqToHom (theta c t h a)).f q y))) = _
  have e1 := eqToHom_cancel_f c (theta c t h c').symm q
    ((pushHom c.data t hle (le_topS c t h c'.1)).f q ((eqToHom (theta c t h a)).f q y))
  refine e1.trans ?_
  exact pushOp_congr c t h h1 ((a.1.codim : ℤ) - c'.1.codim) 1 (by omega) (cs_dim c t h hle) h2
    (q - (a.1.codim : ℤ)) (q - (c'.1.codim : ℤ)) (by omega) hmm _

/-- The pushforward of a codimension one stratum into the top stratum. -/
def pushTop (a : Proper c.F.X h) (ha : a.1.codim = 1) (m n : ℤ) (hmn : n = m + 1) :
    HA.flagSum (dRel c t h a.1) m →ₗ[c.R] HA.flagSum (dRel c t h (c.top t h)) n :=
  pushOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
    (fullSupport _) (s := cs c t h a.1) (t := cs c t h (c.top t h)) (le_topS c t h a.1) 1
    (cs_dim_cover c t h (le_topS c t h a.1) (by rw [c.codim_top t h, ha])) m n hmn

/-- The top component of `d (φ x)` on one stratum. -/
def tAt (m n : ℤ) (hmn : m + 1 = n) (a : Proper c.F.X h) :
    ((topG c t h).obj a).X (n + (rank a : ℤ)) →ₗ[c.R] HA.flagSum (dRel c t h (c.top t h)) n :=
  if ha : a.1.codim = 1 then
    (((-1 : ℤˣ) ^ m : ℤˣ) : ℤ) •
      (pushTop c t h a ha m n hmn.symm).comp (toRel c t h a _ m (cell_degree c t h a hmn))
  else 0

/-- The top component of `d (φ x)`. -/
def tM (m n : ℤ) (hmn : m + 1 = n) :
    CellTerm (topB c t h) (topG c t h) n →ₗ[c.R] HA.flagSum (dRel c t h (c.top t h)) n :=
  DirectSum.toModule c.R _ _ fun a => tAt c t h m n hmn a

theorem tM_lof (m n : ℤ) (hmn : m + 1 = n) (a : Proper c.F.X h)
    (y : ((topG c t h).obj a).X (n + (rank a : ℤ))) :
    tM c t h m n hmn (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) a y) =
      tAt c t h m n hmn a y :=
  DirectSum.toModule_lof (ι := Proper c.F.X h) c.R
    (M := fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a)))
    (φ := fun a => tAt c t h m n hmn a) a y

theorem tM_congr (m m' n : ℤ) (e : m = m') (hmn : m + 1 = n) (hmn' : m' + 1 = n) :
    tM c t h m n hmn = tM c t h m' n hmn' := by
  subst e
  rfl

/-- The component of the cellular differential from `a` to `c'`. -/
def cTerm (n : ℤ) (a c' : Proper c.F.X h) (y : ((topG c t h).obj a).X (n + (rank a : ℤ))) :
    CellTerm (topB c t h) (topG c t h) (n+1) :=
  if h' : a < c' ∧ rank a = rank c' + 1 then
    ((sgn a.1 c'.1 : ℤˣ) : ℤ) • DirectSum.lof c.R _
      (fun a => ↥(((topG c t h).obj a).X (n + 1 + (topB c t h).rank a))) c'
      ((((topG c t h).map (homOfLE h'.1.le)).f (n + (rank a : ℤ)) ≫
        (((topG c t h).obj c').XIsoOfEq
          (show n + (rank a : ℤ) = n + 1 + rank c' by have := h'.2; omega)).hom).hom y)
  else 0

theorem cellD_lof (n : ℤ) (a : Proper c.F.X h)
    (y : ((topG c t h).obj a).X (n + (rank a : ℤ))) :
    cellD (topB c t h) (topG c t h) n (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) a y) =
      ((-1 : c.R) ^ rank a) • DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (n + 1 + (topB c t h).rank a))) a
        (((topG c t h).obj a).d (n + (rank a : ℤ)) (n + 1 + (rank a : ℤ)) y) +
      ∑ c' : Proper c.F.X h, cTerm c t h n a c' y := by
  refine (DirectSum.toModule_lof (ι := Proper c.F.X h) c.R
    (M := fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a)))
    (φ := fun a => cellDAt (topB c t h) (topG c t h) n a) a y).trans ?_
  unfold cellDAt
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.coeFn_sum, Finset.sum_apply]
  have hs : ∀ f g : Proper c.F.X h → CellTerm (topB c t h) (topG c t h) (n+1),
      (∀ u, f u = g u) → ∑ u, f u = ∑ u, g u :=
    fun f g e => Finset.sum_congr rfl fun u _ => e u
  refine congrArg₂ (· + ·) ?_ (hs _ _ fun c' => ?_)
  · with_unfolding_all rfl
  unfold cTerm
  by_cases hc : a < c' ∧ rank a = rank c' + 1
  · rw [dif_pos hc, dif_pos (show a < c' ∧ (topB c t h).rank a = (topB c t h).rank c' + 1 from hc)]
    with_unfolding_all rfl
  · rw [dif_neg hc,
      dif_neg (show ¬ (a < c' ∧ (topB c t h).rank a = (topB c t h).rank c' + 1) from hc)]
    rfl

theorem lt_iff_cover (a c' : Proper c.F.X h) :
    (a < c' ∧ rank a = rank c' + 1) ↔
      (cs c t h a.1 ≤ cs c t h c'.1 ∧ (topAtlas c t h).baseStrata.dim (cs c t h c'.1) =
        (topAtlas c t h).baseStrata.dim (cs c t h a.1) + 1) := by
  have ha := codim_of_rank c.F.X h a
  have hb := codim_of_rank c.F.X h c'
  constructor
  · rintro ⟨h1, h2⟩
    have hle : a.1 ≤ c'.1 := h1.le
    exact ⟨hle, cs_dim_cover c t h hle (by omega)⟩
  · rintro ⟨h1, h2⟩
    have hle : a.1 ≤ c'.1 := h1
    have := cs_dim c t h hle
    have hr : rank a = rank c' + 1 := by omega
    refine ⟨lt_of_le_of_ne hle (fun e => ?_), hr⟩
    rw [e] at hr
    omega

theorem d_phi_lof (m : ℤ) (a : Proper c.F.X h)
    (y : ((topG c t h).obj a).X (m + 1 + (rank a : ℤ))) :
    stratumD (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) m (phi c t h lam m (m+1) rfl (DirectSum.lof c.R _
          (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y)) =
      phi c t h lam (m+1) (m+1+1) rfl (cellD (topB c t h) (topG c t h) (m+1)
          (DirectSum.lof c.R _
            (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y)) +
        gen c t h lam (c.top t h) (m+1) (tM c t h m (m+1) rfl (DirectSum.lof c.R _
          (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y)) := by
  by_cases hr : Reg c t h a.1
  swap
  · have hz : toRel c t h a _ m (cell_degree c t h a rfl) y = 0 := rlv_zero c t h a.1 hr _ _
    have hy : y = 0 := by
      rw [← ofRel_toRel c t h a _ m (cell_degree c t h a rfl) y, hz, map_zero]
    subst hy
    simp only [map_zero, add_zero]
  have har := codim_of_rank c.F.X h a
  have hD : HA.flagD (dRel c t h a.1) m (toRel c t h a _ m (cell_degree c t h a rfl) y) =
      toRel c t h a (m+1+1+(rank a : ℤ)) (m+1) (cell_degree c t h a rfl)
        (((topG c t h).obj a).d (m+1+(rank a : ℤ)) (m+1+1+(rank a : ℤ)) y) := by
    rw [← toRel_d c t h a _ m _ (m+1) (cell_degree c t h a rfl) (cell_degree c t h a rfl) y]
    exact (tot_d c (dRel c t h a.1) m _).symm
  set z := toRel c t h a _ m (cell_degree c t h a rfl) y with hz
  rw [phi_lof]
  have hL : phiAt c t h lam m (m+1) rfl a y =
      ((sig c t h a (m+1) : ℤˣ) : ℤ) • gen c t h lam a.1 m z := rfl
  rw [hL, map_zsmul, stratumD_gen, sum_strata c t h]
  rw [cellD_lof, map_add, map_smul, map_sum, phi_lof]
  have h1 : ((sig c t h a (m+1) : ℤˣ) : ℤ) •
        gen c t h lam a.1 (m+1) (HA.flagD (dRel c t h a.1) m z) =
      ((-1 : c.R) ^ rank a) • phiAt c t h lam (m+1) (m+1+1) rfl a
        (((topG c t h).obj a).d (m+1+(rank a : ℤ)) (m+1+1+(rank a : ℤ)) y) := by
    have hR : phiAt c t h lam (m+1) (m+1+1) rfl a
          (((topG c t h).obj a).d (m+1+(rank a : ℤ)) (m+1+1+(rank a : ℤ)) y) =
        ((sig c t h a (m+1+1) : ℤˣ) : ℤ) • gen c t h lam a.1 (m+1)
          (toRel c t h a (m+1+1+(rank a : ℤ)) (m+1) (cell_degree c t h a rfl)
            (((topG c t h).obj a).d (m+1+(rank a : ℤ)) (m+1+1+(rank a : ℤ)) y)) := rfl
    rw [hR, ← hD]
    have hs : ((-1 : c.R) ^ rank a) = ((((-1 : ℤˣ) ^ rank a : ℤˣ) : ℤ) : c.R) := by simp
    rw [hs, Int.cast_smul_eq_zsmul, smul_smul, ← Units.val_mul]
    have hu : sig c t h a (m+1) = (-1 : ℤˣ) ^ rank a * sig c t h a (m+1+1) := by
      rw [sig, sig, ← zpow_natCast (-1 : ℤˣ) (rank a), ← zpow_add]
      exact neg_one_zpow_congr ⟨-(rank a : ℤ), by ring⟩
    rw [hu]
  have h2 : ((sig c t h a (m+1) : ℤˣ) : ℤ) • HA.shiftSign c.R m •
        dTerm c t h lam a.1 m z (cs c t h (c.top t h)) =
      gen c t h lam (c.top t h) (m+1) (tM c t h m (m+1) rfl (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y)) := by
    rw [tM_lof]
    unfold tAt dTerm
    by_cases ha : a.1.codim = 1
    · have h' : cs c t h a.1 ≤ cs c t h (c.top t h) ∧
          (topAtlas c t h).baseStrata.dim (cs c t h (c.top t h)) =
            (topAtlas c t h).baseStrata.dim (cs c t h a.1) + 1 :=
        ⟨le_topS c t h a.1, cs_dim_cover c t h (le_topS c t h a.1)
          (by rw [c.codim_top t h, ha])⟩
      rw [dif_pos h', dif_pos ha, cob_eR c t h lam a.1 (c.top t h) hr (le_topS c t h a.1)
        (by rw [c.codim_top t h, ha]) h'.1 h'.2]
      have h0 : rank a = 0 := by omega
      have hs1 : sig c t h a (m+1) = 1 := by
        rw [sig, h0, Nat.cast_zero, zero_mul, zpow_zero]
      have hs2 : (-1 : ℤˣ) ^ (a.1.codim - 1) * sgn a.1 (c.top t h) = 1 := by
        rw [ha, sgn_top]
        simp
      rw [hs1, hs2, Units.val_one, one_smul, one_smul, shiftSign_smul, LinearMap.smul_apply,
        LinearMap.comp_apply, map_zsmul]
      rfl
    · have h' : ¬ (cs c t h a.1 ≤ cs c t h (c.top t h) ∧
          (topAtlas c t h).baseStrata.dim (cs c t h (c.top t h)) =
            (topAtlas c t h).baseStrata.dim (cs c t h a.1) + 1) := by
        rintro ⟨_, e⟩
        have := cs_dim c t h (le_topS c t h a.1)
        have h0 := c.codim_top t h
        omega
      rw [dif_neg h', dif_neg ha, smul_zero, smul_zero, LinearMap.zero_apply, map_zero]
  have h3 : ∀ c' : Proper c.F.X h, ((sig c t h a (m+1) : ℤˣ) : ℤ) • HA.shiftSign c.R m •
        dTerm c t h lam a.1 m z (cs c t h c'.1) =
      phi c t h lam (m+1) (m+1+1) rfl (cTerm c t h (m+1) a c' y) := by
    intro c'
    unfold dTerm cTerm
    by_cases hc : a < c' ∧ rank a = rank c' + 1
    · have h' := (lt_iff_cover c t h a c').1 hc
      have hbr := codim_of_rank c.F.X h c'
      have hcod : c'.1.codim + 1 = a.1.codim := by omega
      have hle : a.1 ≤ c'.1 := hc.1.le
      rw [dif_pos h', dif_pos hc, cob_eR c t h lam a.1 c'.1 hr hle hcod h'.1 h'.2, map_zsmul,
        phi_lof]
      have hR : ∀ w : ((topG c t h).obj c').X (m+1+1+(rank c' : ℤ)),
          phiAt c t h lam (m+1) (m+1+1) rfl c' w =
            ((sig c t h c' (m+1+1) : ℤˣ) : ℤ) • gen c t h lam c'.1 (m+1)
              (toRel c t h c' (m+1+1+(rank c' : ℤ)) (m+1) (cell_degree c t h c' rfl) w) :=
        fun w => rfl
      rw [hR, push_compat c t h a c' hc.1.le hcod h'.1 h'.2 (m+1+(rank a : ℤ))
        (m+1+1+(rank c' : ℤ)) (by have := hc.2; omega) m (m+1) (cell_degree c t h a rfl)
        (cell_degree c t h c' rfl) rfl y, ← hz]
      have hT : ∀ (k : ℤ) (w : HA.flagSum (dRel c t h c'.1) (m+1)),
          stratumIn (topAtlas c t h) (c.data.valid t (c.top t h)) c.R
              (c.data.units t (c.top t h)) (fullSupport _) (cs c t h c'.1) (m+1)
              (w ⊗ₜ[c.R] (k • eR c t h lam c'.1)) =
            k • gen c t h lam c'.1 (m+1) w := by
        intro k w
        rw [← Int.cast_smul_eq_zsmul c.R k (eR c t h lam c'.1), TensorProduct.tmul_smul,
          map_smul, Int.cast_smul_eq_zsmul]
        rfl
      erw [hT]
      rw [shiftSign_smul, smul_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
        ← Units.val_mul]
      have hu : sig c t h a (m+1) * (-1 : ℤˣ) ^ m *
            ((-1 : ℤˣ) ^ (a.1.codim - 1) * sgn a.1 c'.1) =
          sgn a.1 c'.1 * sig c t h c' (m+1+1) := by
        have hn : a.1.codim - 1 = rank a := by omega
        have key : sig c t h a (m+1) * (-1 : ℤˣ) ^ m * (-1 : ℤˣ) ^ rank a =
            sig c t h c' (m+1+1) := by
          rw [sig, sig, ← zpow_natCast (-1 : ℤˣ) (rank a), ← zpow_add, ← zpow_add]
          refine neg_one_zpow_congr ⟨m + 1, ?_⟩
          rw [hc.2]
          push_cast
          ring
        rw [hn, ← mul_assoc, key, mul_comm]
      rw [hu]
      try rfl
    · have h' : ¬ (cs c t h a.1 ≤ cs c t h c'.1 ∧
          (topAtlas c t h).baseStrata.dim (cs c t h c'.1) =
            (topAtlas c t h).baseStrata.dim (cs c t h a.1) + 1) :=
        fun h' => hc ((lt_iff_cover c t h a c').2 h')
      rw [dif_neg h', dif_neg hc, smul_zero, smul_zero, map_zero]
  rw [smul_add, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum]
  rw [h1, h2, Finset.sum_congr rfl fun c' _ => h3 c']
  abel

theorem d_phi (m : ℤ) (x : CellTerm (topB c t h) (topG c t h) (m+1)) :
    stratumD (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (c.data.units t (c.top t h))
        (fullSupport _) m (phi c t h lam m (m+1) rfl x) =
      phi c t h lam (m+1) (m+1+1) rfl (cellD (topB c t h) (topG c t h) (m+1) x) +
        gen c t h lam (c.top t h) (m+1) (tM c t h m (m+1) rfl x) := by
  refine DirectSum.induction_on x ?_ (fun a y => ?_) (fun x y hx hy => ?_)
  · simp only [map_zero, add_zero]
  · exact d_phi_lof c t h lam m a y
  · simp only [map_add]
    rw [hx, hy]
    abel

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
