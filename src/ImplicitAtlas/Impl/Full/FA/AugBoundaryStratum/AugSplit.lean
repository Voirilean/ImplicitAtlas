import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Diff
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.TopStratum
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Orient
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic

/-!
# The splitting of the cone of the boundary arrow of the top stratum
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

local instance (priority := high) decEqProperSplit : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

abbrev closedT :=
  closedAtlas (topAtlas c t h) (c.data.valid t (c.top t h)) (cs c t h (c.top t h))

abbrev topK := closedK (topAtlas c t h) (fullSupport _) (cs c t h (c.top t h))

abbrev unT := c.data.units t (c.top t h)

abbrev dAbs := absDiagram (closedT c t h) c.R (unT c t h) (topK c t h)

abbrev dBd := bdDiagram (closedT c t h) c.R (unT c t h) (topK c t h)

abbrev dRl := relDiagram (closedT c t h) c.R (unT c t h) (topK c t h)

abbrev spl := LongExact.split (closedT c t h) c.R (unT c t h) (topK c t h)

/-! ### The splitting of the cone -/

theorem spl_eq (m : ℤ) (y : HA.flagSum (dBd c t h) (m+1)) (z : HA.flagSum (dRl c t h) m) :
    (spl c t h).fwd₁ m ((spl c t h).bwd₁ m y + (spl c t h).bwd₂ m z) = y ∧
      (spl c t h).fwd₂ m ((spl c t h).bwd₁ m y + (spl c t h).bwd₂ m z) = z :=
  ⟨congrArg Prod.fst (((spl c t h).equiv m).apply_symm_apply (y, z)),
    congrArg Prod.snd (((spl c t h).equiv m).apply_symm_apply (y, z))⟩

theorem spl_dec (m : ℤ) (x : HA.flagSum (dAbs c t h) m) :
    (spl c t h).bwd₁ m ((spl c t h).fwd₁ m x) + (spl c t h).bwd₂ m ((spl c t h).fwd₂ m x) = x :=
  ((spl c t h).equiv m).symm_apply_apply x

abbrev incT := HA.totalMap (inclDiagramHom (closedT c t h) c.R (unT c t h) (topK c t h))

abbrev uT := HA.totalMap (bdDiagramArrow (closedT c t h) c.R (unT c t h) (topK c t h))

theorem fwd_inc (m : ℤ) (r : HA.flagSum (dRl c t h) m) :
    (spl c t h).fwd₁ m ((incT c t h).f m r) = 0 ∧
      (spl c t h).fwd₂ m ((incT c t h).f m r) = r := by
  have e := congrArg (fun φ => (φ.f m).hom r) ((spl c t h).incl
    (inclDiagramHom (closedT c t h) c.R (unT c t h) (topK c t h)) (fun _ _ _ _ _ => rfl))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at e
  rw [LongExact.Split.iso_hom_f] at e
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem inc_eq (m : ℤ) (r : HA.flagSum (dRl c t h) m) :
    (incT c t h).f m r = (spl c t h).bwd₂ m r := by
  refine (spl_dec c t h m ((incT c t h).f m r)).symm.trans ?_
  rw [(fwd_inc c t h m r).1, (fwd_inc c t h m r).2, map_zero, zero_add]

theorem castX_id (C : ComplexOf c.R) {a : ℤ} (e : a = a) (x : C.X a) : HA.castX C e x = x :=
  LongExact.castX_self C e x

theorem XIso_castX (C : ComplexOf c.R) {a b : ℤ} (e : a = b) (x : C.X a) :
    (C.XIsoOfEq e).hom x = HA.castX C e x := by
  subst e
  rw [HomologicalComplex.XIsoOfEq_rfl, castX_id]
  rfl

def piM (m n : ℤ) (hmn : m + 1 = n) :
    HA.flagSum (dAbs c t h) m →ₗ[c.R] (HA.totalDiagram (dBd c t h)).X n :=
  (HA.castX (HA.totalDiagram (dBd c t h)) hmn).comp ((spl c t h).fwd₁ m)

def iotaM (m n : ℤ) (hmn : m + 1 = n) :
    (HA.totalDiagram (dBd c t h)).X n →ₗ[c.R] HA.flagSum (dAbs c t h) m :=
  ((spl c t h).bwd₁ m).comp (HA.castX (HA.totalDiagram (dBd c t h)) hmn.symm)

theorem piM_rfl (m : ℤ) (x : HA.flagSum (dAbs c t h) m) :
    piM c t h m (m+1) rfl x = (spl c t h).fwd₁ m x :=
  castX_id c (HA.totalDiagram (dBd c t h)) (a := m+1) rfl ((spl c t h).fwd₁ m x)

theorem iotaM_rfl (m : ℤ) (y : HA.flagSum (dBd c t h) (m+1)) :
    iotaM c t h m (m+1) rfl y = (spl c t h).bwd₁ m y :=
  congrArg ((spl c t h).bwd₁ m) (castX_id c (HA.totalDiagram (dBd c t h)) (a := m+1) rfl y)

theorem iota_d (m : ℤ) (y : HA.flagSum (dBd c t h) (m+1)) :
    HA.flagD (dAbs c t h) m ((spl c t h).bwd₁ m y) =
      -((spl c t h).bwd₁ (m+1) (HA.flagD (dBd c t h) (m+1) y)) +
        (spl c t h).bwd₂ (m+1) ((uT c t h).f (m+1) y) := by
  have s0 := spl_eq c t h m y 0
  rw [map_zero, add_zero] at s0
  have e1 := (spl c t h).comm₁ m ((spl c t h).bwd₁ m y)
  have e2 := (spl c t h).comm₂ m ((spl c t h).bwd₁ m y)
  rw [s0.1] at e1 e2
  rw [s0.2, map_zero, add_zero] at e2
  refine (spl_dec c t h (m+1) (HA.flagD (dAbs c t h) m ((spl c t h).bwd₁ m y))).symm.trans ?_
  rw [e1, e2, map_neg]
  rfl

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
