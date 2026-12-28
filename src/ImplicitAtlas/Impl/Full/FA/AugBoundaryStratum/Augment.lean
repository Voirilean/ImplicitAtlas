import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.AugPush
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.TopStratum
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Orient

/-!
# The comparison maps of the chase
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

local instance (priority := high) decEqProperAug : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

local instance (priority := high) decEqSubAug :
    DecidableEq {u : c.F.X.Strata t // u ≤ c.top t h} :=
  fun a b => Classical.propDecidable (a = b)

/-! ### The data of the chase -/

variable (lam : ((topAtlas c t h).orientData.line (cs c t h (c.top t h))).carrier ≃ₗ[ℤ] ℤ)
variable (hd : ∀ (n : ℤ) (x : CellTerm (topB c t h) (topG c t h) n),
  cellD (topB c t h) (topG c t h) (n+1) (cellD (topB c t h) (topG c t h) n x) = 0)
variable (Ψ : cellComplex (topB c t h) (topG c t h) hd ⟶
  totalDiagram (firstDiagram (topG c t h)))

abbrev lamT := frame c t h lam (c.top t h)

abbrev hAT := coboundaryAnticommute (topAtlas c t h)

abbrev totT := stratumTotal (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
  (fullSupport _) (hAT c t h)

def gT : totT c t h ⟶ HA.totalDiagram (dAbs c t h) :=
  gHom (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _)
    (cs c t h (c.top t h)) (lamT c t h lam) (hAT c t h)

theorem sum_dTerm_top (m : ℤ) (z : HA.flagSum (dRel c t h (c.top t h)) m) :
    ∑ u, dTerm c t h lam (c.top t h) m z u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  refine dif_neg ?_
  rintro ⟨h1, h2⟩
  have : u = cs c t h (c.top t h) := le_antisymm u.2 h1
  subst this
  omega

def topArrow : HA.totalDiagram (dRl c t h) ⟶ totT c t h where
  f q := ModuleCat.ofHom (gen c t h lam (c.top t h) q)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (totT c t h).d i (i+1) (gen c t h lam (c.top t h) i z) =
      gen c t h lam (c.top t h) (i+1) ((HA.totalDiagram (dRl c t h)).d i (i+1) z)
    rw [stratumTotal_d, tot_d]
    refine (stratumD_gen c t h lam (c.top t h) i z).trans ?_
    rw [sum_dTerm_top, smul_zero, add_zero]

theorem g_top (m : ℤ) (r : HA.flagSum (dRl c t h) m) :
    (gT c t h lam).f m (gen c t h lam (c.top t h) m r) = (incT c t h).f m r := by
  change gMap (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _)
    (cs c t h (c.top t h)) (lamT c t h lam) m
    (stratumIn (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _)
      (cs c t h (c.top t h)) m
      (r ⊗ₜ[c.R] ((1 : c.R) ⊗ₜ[ℤ] basis c t h lam (c.top t h)))) = _
  rw [gMap_self]
  have e : lamT c t h lam (basis c t h lam (c.top t h)) = 1 := LinearEquiv.apply_symm_apply _ _
  rw [e, Int.cast_one, one_smul]
  rfl

def augM (n : ℤ) : CellTerm (topB c t h) (topG c t h) n →ₗ[c.R]
    (HA.totalDiagram (dBd c t h)).X n :=
  (((-1 : ℤˣ) ^ (n-1) : ℤˣ) : ℤ) • (theta0 c t h n).comp
    ((augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) n).comp (Ψ.f n).hom)

variable (hΨ : ∀ (n : ℤ) (a : Proper c.F.X h)
  (x : ((topG c t h).obj a).X (n + (rank a : ℤ))),
  Ψ.f n (DirectSum.lof c.R _
    (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) a x) =
      psiValue (topB c t h) (topG c t h) n a x)

include hΨ in
theorem haug_lof (m : ℤ) (a : Proper c.F.X h)
    (y : ((topG c t h).obj a).X (m + 1 + (rank a : ℤ))) :
    (spl c t h).fwd₁ m ((gT c t h lam).f m (phi c t h lam m (m+1) rfl (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y))) =
      augM c t h hd Ψ (m+1) (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y) := by
  by_cases hr : Reg c t h a.1
  swap
  · have hz : toRel c t h a _ m (cell_degree c t h a rfl) y = 0 := rlv_zero c t h a.1 hr _ _
    have hy : y = 0 := by
      rw [← ofRel_toRel c t h a _ m (cell_degree c t h a rfl) y, hz, map_zero]
    subst hy
    simp only [map_zero]
  have har := codim_of_rank c.F.X h a
  have hR : augM c t h hd Ψ (m+1) (DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (m + 1 + (topB c t h).rank a))) a y) =
      (((-1 : ℤˣ) ^ (m+1-1) : ℤˣ) : ℤ) • theta0 c t h (m+1)
        (augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) (m+1)
          (psiValue (topB c t h) (topG c t h) (m+1) a y)) := by
    rw [← hΨ]
    rfl
  rw [hR, phi_lof]
  set z := toRel c t h a _ m (cell_degree c t h a rfl) y with hz
  have hL : phiAt c t h lam m (m+1) rfl a y =
      ((sig c t h a (m+1) : ℤˣ) : ℤ) • gen c t h lam a.1 m z := rfl
  rw [hL, map_zsmul, map_zsmul]
  by_cases ha : a.1.codim = 1
  · have h0 : rank a = 0 := by omega
    have hle : a.1 ≤ c.top t h := le_topS c t h a.1
    have hc : (c.top t h).codim + 1 = a.1.codim := by rw [c.codim_top t h, ha]
    have h1 : cs c t h a.1 < cs c t h (c.top t h) := top_lt c t h a
    have h2 := cs_dim_cover c t h hle hc
    have hcob : (topAtlas c t h).orientData.coboundary h1.le h2 (basis c t h lam a.1) =
        basis c t h lam (c.top t h) := by
      refine (frame_cob c t h lam a.1 (c.top t h) hr hle hc).trans ?_
      have hs : (-1 : ℤˣ) ^ (a.1.codim - 1) * sgn a.1 (c.top t h) = 1 := by
        rw [ha, sgn_top]
        simp
      rw [hs, Units.val_one, one_smul]
    have hg : (gT c t h lam).f m (gen c t h lam a.1 m z) =
        lowBdyOp (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
          (fullSupport _) h1 h2 m z := by
      change gMap (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _)
        (cs c t h (c.top t h)) (lamT c t h lam) m
        (stratumIn (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
          (fullSupport _) (cs c t h a.1) m
          (z ⊗ₜ[c.R] ((1 : c.R) ⊗ₜ[ℤ] basis c t h lam a.1))) = _
      rw [gMap_cover (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
        (fullSupport _) (cs c t h (c.top t h)) (lamT c t h lam) (cs c t h a.1) h1.le h2 h1,
        hcob]
      have e : lamT c t h lam (basis c t h lam (c.top t h)) = 1 :=
        LinearEquiv.apply_symm_apply _ _
      rw [e, Int.cast_one, one_smul]
    have hs1 : sig c t h a (m+1) = 1 := by
      rw [sig, h0, Nat.cast_zero, zero_mul, zpow_zero]
    have pf : m + 1 = m + (a.1.codim : ℤ) := by rw [ha]; rfl
    rw [hs1, Units.val_one, one_smul, hg, push_low c t h a ha h1 h2 m pf z,
      augTop_psi_zero c t h (m+1) a h0 y, theta0_castX, top_map]
    rw [show m + 1 - 1 = m by ring]
    refine congrArg _ ?_
    exact (bdPush_toRel c t h a m (m+1+(rank a : ℤ)) (by omega)
      (cell_degree c t h a rfl) pf ((eqToHom (theta c t h a)).f _ y)).symm
  · have h0 : rank a ≠ 0 := by
      intro e
      omega
    have hg : (gT c t h lam).f m (gen c t h lam a.1 m z) = 0 := by
      refine gMap_other (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
        (fullSupport _) (cs c t h (c.top t h)) (lamT c t h lam) (cs c t h a.1)
        (fun e => a.2 (congrArg Subtype.val e)) ?_ m (z ⊗ₜ[c.R] eR c t h lam a.1)
      rintro ⟨_, e⟩
      have := cs_dim c t h (le_topS c t h a.1)
      have h0 := c.codim_top t h
      omega
    rw [hg, map_zero, smul_zero, augTop_psi_pos c t h (m+1) a h0 y, map_zero, smul_zero]

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
