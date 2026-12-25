import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConePres.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Truncation.Proof

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech ImplicitAtlas.Full.DR
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F G : KComplex R X} {n k : ℕ}

/-- The signed column identification of a shifted total commutes with refinement. -/
theorem shiftTotal_refine (C : CompactCover X n) (D : CompactCover X k)
    (f : Fin k → Fin n) (h : C.Refines D f) (F : KComplex R X) :
    cechRefine C D f h (objectwiseShift F 1) ≫ shiftTotalTo D F =
      shiftTotalTo C F ≫ shiftMap (cechRefine C D f h F) 1 := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change shiftGradedTo D F q ((cechRefine C D f h (objectwiseShift F 1)).f q x) =
    (cechRefine C D f h F).f (q+1) (shiftGradedTo C F q x)
  funext p
  change ((-1 : R)^p) • castL D F p
    (show (q - (p : ℤ)) + 1 = q+1 - (p : ℤ) by omega)
    (refineCol C D f h F p ((q - (p : ℤ)) + 1) (x p)) =
    refineCol C D f h F p (q+1 - (p : ℤ))
      (((-1 : R)^p) • castL C F p
        (show (q - (p : ℤ)) + 1 = q+1 - (p : ℤ) by omega) (x p))
  rw [map_smul, castL_apply, castL_apply, refineCol_cast] <;> omega

/-- Project a normalized cone on to the shifted total of the original coefficients. -/
def coneShiftProj (C : CompactCover X n) (u : KArrow F G) :
    compactTotal C (kCone u) ⟶ shiftComplex (compactTotal C F) 1 :=
  cechCoeffMap C (kConeProj u) ≫ shiftTotalTo C F

theorem coneShiftProj_refine (C : CompactCover X n) (D : CompactCover X k)
    (f : Fin k → Fin n) (h : C.Refines D f) (u : KArrow F G) :
    cechRefine C D f h (kCone u) ≫ coneShiftProj D u =
      coneShiftProj C u ≫ shiftMap (cechRefine C D f h F) 1 := by
  unfold coneShiftProj
  rw [← Category.assoc, ← cechCoeffMap_refine, Category.assoc,
    shiftTotal_refine, ← Category.assoc]

/-- A vanishing cone colimit class detects every kernel class after refinement,
without needing a separate colimit presentation of shifted cohomology. -/
theorem colimit_kernel_zero (u : KArrow F G)
    (hvan : ∀ q, Subsingleton (compactCechH (kCone u) q))
    (q : ℤ) (a : compactCechH F q) (ha : coefficient u q a = 0) : a = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = m+1+1 := ⟨q-2, by omega⟩
  obtain ⟨i, v, hv⟩ := (coverSys F (m+1+1)).exists_rep ((eqvH F (m+1+1)) a)
  have hz : (coverSys G (m+1+1)).ι i
      (HomologicalComplex.homologyMap (cechCoeffMap i.2 u) (m+1+1) v) = 0 := by
    have hh := eqvH_coefficient F G u (m+1+1) a
    rw [ha, map_zero, hv, Sys.map_ι] at hh
    exact hh.symm
  obtain ⟨j, f, hf⟩ := (coverSys G (m+1+1)).zero_exact i _ hz
  let vj := (coverSys F (m+1+1)).T i j f v
  have hkill : HomologicalComplex.homologyMap (cechCoeffMap j.2 u) (m+1+1) vj = 0 := by
    change (HomologicalComplex.homologyMap (cechCoeffMap j.2 u) (m+1+1))
      ((HomologicalComplex.homologyMap (cechRefine i.2 j.2 f.1 f.2 F) (m+1+1)) v) = 0
    rw [← CechCoeffAux.homologyMap_coeff_refine u i.2 j.2 f.1 f.2 (m+1+1) v]
    exact hf
  obtain ⟨z, hzj⟩ := class_surj_int (compactTotal j.2 F) (m+1+1) vj
  rw [← hzj, map_class_int, kernel_iff_succ] at hkill
  obtain ⟨b, hb⟩ := hkill
  rw [map_cycle_int] at hb
  let p := (compactTotal j.2 F).iCycles (m+1+1) z
  let c : (cone (cechCoeffMap j.2 u)).X (m+1) := (p, -b)
  have hc : (cone (cechCoeffMap j.2 u)).d (m+1) (m+1+1) c = 0 := by
    change (cone (cechCoeffMap j.2 u)).d (m+1) (m+1+1) (p,-b) = 0
    rw [cone_d_pair, cycle_closed_int, map_neg, hb]
    simp [p]
  let c' := (coneTotalFrom j.2 u).f (m+1) c
  have hc' : (compactTotal j.2 (kCone u)).d (m+1) (m+1+1) c' = 0 := by
    dsimp [c']
    rw [differential_map_int, hc, map_zero]
  obtain ⟨w, hw⟩ := HomProduct.lift_exists (compactTotal j.2 (kCone u)) (m+1) c' hc'
  have hp : (coneShiftProj j.2 u).f (m+1) c' = p := by
    unfold coneShiftProj
    rw [kConeProj_shiftTotalTo]
    change (coneProj (cechCoeffMap j.2 u)).f (m+1)
      ((coneTotalTo j.2 u).f (m+1) ((coneTotalFrom j.2 u).f (m+1) c)) = p
    have hrt := congrArg (fun a => a.f (m+1) c) (coneTotalIso j.2 u).inv_hom_id
    change (coneTotalTo j.2 u).f (m+1) ((coneTotalFrom j.2 u).f (m+1) c) = c at hrt
    rw [hrt]
    rfl
  haveI : Subsingleton (compactCechH (kCone u) (m+1)) := hvan (m+1)
  haveI : Subsingleton (coverSys (kCone u) (m+1)).Colim :=
    (eqvH (kCone u) (m+1)).symm.injective.subsingleton
  obtain ⟨l, g, hg⟩ := (coverSys (kCone u) (m+1)).zero_exact j
    ((compactTotal j.2 (kCone u)).homologyπ (m+1) w) (Subsingleton.elim _ 0)
  change HomologicalComplex.homologyMap (cechRefine j.2 l.2 g.1 g.2 (kCone u))
    (m+1) ((compactTotal j.2 (kCone u)).homologyπ (m+1) w) = 0 at hg
  rw [map_class_int, kernel_iff_succ] at hg
  obtain ⟨t, ht⟩ := hg
  rw [map_cycle_int, hw] at ht
  have hmap := differential_map_int (coneShiftProj l.2 u) m (m+1) t
  rw [ht] at hmap
  have hnat := congrArg (fun a => a.f (m+1) c') (coneShiftProj_refine j.2 l.2 g.1 g.2 u)
  change (coneShiftProj l.2 u).f (m+1)
    ((cechRefine j.2 l.2 g.1 g.2 (kCone u)).f (m+1) c') =
    (cechRefine j.2 l.2 g.1 g.2 F).f (m+1+1) ((coneShiftProj j.2 u).f (m+1) c') at hnat
  rw [hnat, hp, shiftComplex_d_one_apply] at hmap
  have hzero : (coverSys F (m+1+1)).T j l g vj = 0 := by
    rw [← hzj]
    change HomologicalComplex.homologyMap (cechRefine j.2 l.2 g.1 g.2 F)
      (m+1+1) ((compactTotal j.2 F).homologyπ (m+1+1) z) = 0
    rw [map_class_int, kernel_iff_succ]
    refine ⟨- (coneShiftProj l.2 u).f m t, ?_⟩
    rw [map_neg, map_cycle_int]
    exact hmap
  apply (eqvH F (m+1+1)).injective
  rw [map_zero, hv, ← (coverSys F (m+1+1)).ι_T f v]
  change (coverSys F (m+1+1)).ι j vj = 0
  rw [← (coverSys F (m+1+1)).ι_T g vj, hzero, map_zero]
end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

namespace ImplicitAtlas.Full.XP
open ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

/-- Pardon A.4.18: stalkwise quasi-isomorphism is detected by the normalized Čech
coefficient map via the empty-normalized cone and exactness. -/
theorem cech_norm_stalkwise :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.StalkwiseInvarianceStatement R X := by
  intro R _ X _ _ _ F G hF hG hcF hcG hlF hlG u hu q
  have hpres := cech_norm_cone_preserved R X F G u
  have hvan := cech_norm_acyclic R X (kCone u) (hpres.1 hF hG)
    (hpres.2.1 hcF hcG) (hpres.2.2.1 hlF hlG) (hpres.2.2.2 hu)
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply colimit_kernel_zero u hvan q
    rw [map_sub, hab, sub_self]
  · intro y
    haveI := hvan q
    apply (colimit_exact₁ u q y).mp
    exact Subsingleton.elim _ _
end ImplicitAtlas.Full.XP
