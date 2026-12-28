import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.AugSplit
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.AugGeneric

/-!
# The augmentation at the top stratum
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

local instance (priority := high) decEqProperTop : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

/-! ### The augmentation -/

theorem augTop_psi_zero (n : ℤ) (a : Proper c.F.X h) (h0 : rank a = 0)
    (y : ((topG c t h).obj a).X (n + (rank a : ℤ))) :
    augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) n
        (psiValue (topB c t h) (topG c t h) n a y) =
      HA.castX ((bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl)
        (show n + (rank a : ℤ) = n by omega)
        (((bdDiag (c.coh t)).map (le_topS c t h a.1) le_rfl (le_topS c t h a.1)
          le_rfl).f (n + (rank a : ℤ)) y) :=
  augTop_psiValue_zero (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) (topB c t h)
    (fun _ => rfl) n a h0 y

theorem augTop_psi_pos (n : ℤ) (a : Proper c.F.X h) (h0 : rank a ≠ 0)
    (y : ((topG c t h).obj a).X (n + (rank a : ℤ))) :
    augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) n
        (psiValue (topB c t h) (topG c t h) n a y) = 0 :=
  augTop_psiValue_pos (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) (topB c t h) n a h0 y

theorem top_codim : (c.top t h).codim = 0 := c.codim_top t h

/-- The identification of the top term of the augmented diagram with the boundary cochains. -/
def theta0 (n : ℤ) : ((bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl).X n →ₗ[c.R]
    (HA.totalDiagram (dBd c t h)).X n :=
  ((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
    ⟨top_codim c t h, top_codim c t h⟩)).f n).hom

theorem theta0_castX (q n : ℤ) (e : q = n)
    (v : ((bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl).X q) :
    theta0 c t h n (HA.castX ((bdDiag (c.coh t)).obj (c.top t h) (c.top t h) le_rfl) e v) =
      HA.castX (HA.totalDiagram (dBd c t h)) e (theta0 c t h q v) := by
  subst e
  rw [castX_id, castX_id]

theorem top_lt (a : Proper c.F.X h) : a.1 < c.top t h :=
  lt_of_le_of_ne (le_topS c t h a.1) a.2

theorem top_map (a : Proper c.F.X h) (q : ℤ) (y : ((topG c t h).obj a).X q) :
    theta0 c t h q (((bdDiag (c.coh t)).map (le_topS c t h a.1) le_rfl (le_topS c t h a.1)
        le_rfl).f q y) =
      (bdPush c.data t (top_lt c t h a) le_rfl (top_codim c t h)).f q
        ((eqToHom (theta c t h a)).f q y) := by
  have hab : ¬ IsTopPair a.1 (c.top t h) := not_topPair c t h a
  have hcd : IsTopPair (c.top t h) (c.top t h) := ⟨top_codim c t h, top_codim c t h⟩
  change theta0 c t h q ((bdMap c.data t (le_topS c t h a.1) le_rfl (le_topS c t h a.1)
    le_rfl).f q y) = _
  unfold bdMap
  rw [dif_pos hcd, dif_neg hab, (c.coh t).extend_self,
    AugmentedFlow.shiftMap_id]
  erw [Category.id_comp]
  exact eqToHom_cancel_f c (bdTerm_top c.data t (le_refl (c.top t h))
    ⟨top_codim c t h, top_codim c t h⟩).symm q _

theorem bdPush_toRel (a : Proper c.F.X h) (m q : ℤ) (e : q = m + 1)
    (hq : q - (a.1.codim : ℤ) = m) (pf : m + 1 = m + (a.1.codim : ℤ))
    (u : (relTerm c.data t (le_topS c t h a.1)).X q) :
    HA.castX (HA.totalDiagram (dBd c t h)) e
        ((bdPush c.data t (top_lt c t h a) le_rfl (top_codim c t h)).f q u) =
      bdFlag c.data t (top_lt c t h a) le_rfl (top_codim c t h) m (m+1) pf
        (HA.castX (rlv c t h a.1) hq u) := by
  subst e
  rw [castX_id]
  have gen' : ∀ (k : ℤ) (hk : m + 1 - (a.1.codim : ℤ) = k) (pf' : m + 1 = k + (a.1.codim : ℤ)),
      bdFlag c.data t (top_lt c t h a) le_rfl (top_codim c t h) (m + 1 - (a.1.codim : ℤ))
          (m+1) (by omega) u =
        bdFlag c.data t (top_lt c t h a) le_rfl (top_codim c t h) k (m+1) pf'
          (HA.castX (rlv c t h a.1) hk u) := by
    intro k hk pf'
    subst hk
    rw [castX_id]
  exact gen' m hq pf

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
