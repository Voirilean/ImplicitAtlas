import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqChain
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Sheaf
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Compare
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.RelAbs

/-!
# Generation at points of the open stratum of a closed stratum

At a point of level `s` the generator of the absolute virtual cochains of `X_{≤ s}` comes from a
relative class, which lifts through the filtration of the stratified complex.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct DirectSum Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
  (hA : CoboundaryAnticommute SA)

theorem stage_acyclic1 (hlo : GA.LocallyOrientable SA.atlas) (y : X) :
    ∀ j ≤ Fintype.card S,
      AcyclicAt (stageC SA hv R h hA j ⟨{y}, isCompact_singleton⟩) 1 := by
  intro j
  induction j with
  | zero =>
    intro _ z _
    haveI := stageK_zero_subsingleton SA hv R h (⟨{y}, isCompact_singleton⟩ : KSet X) 1
    exact ⟨0, Subsingleton.elim (α := stageSub SA hv R h 0 ⟨{y}, isCompact_singleton⟩ 1) _ _⟩
  | succ j ih =>
    intro hj
    let s : S := atRank ⟨Fintype.card S - 1 - j, by omega⟩
    have hs : rank s + (j+1) = Fintype.card S := rank_step ⟨j, by omega⟩
    exact acyclicAt_of_ses (stageInc SA hv R h hA j _) (gradedHom SA hv R h hA j s hs _)
      (fun i => stageIncLin_injective SA hv R h j _ i)
      (fun i => gradedLin_exact SA hv R h j s hs _ i)
      (fun i => gradedLin_surjective SA hv R h j s hs _ i) 1 (ih (by omega))
      (graded_acyclic1 SA hv R h hlo y s)

/-- A cocycle of the graded piece of `s` lifts to a cocycle of the stratified complex with no
components below `s`. -/
theorem graded_lift (K : KSet X)
    (hac : ∀ j ≤ Fintype.card S, AcyclicAt (stageC SA hv R h hA j K) 1) (s : S)
    (c : HA.flagSum (stratumDiagram SA hv R h K s) 0)
    (hc : HA.flagD (stratumDiagram SA hv R h K s) 0 c = 0) :
    ∃ z : StratumTerm SA hv R h K 0, stratumD SA hv R h K 0 z = 0 ∧
      (∀ r, rank r < rank s →
        DirectSum.component R S (fun r => stratumSummand SA hv R h K r 0) r z = 0) ∧
      contractLine R (lineTriv SA s)
        (DirectSum.component R S (fun r => stratumSummand SA hv R h K r 0) s z) = c := by
  let j := Fintype.card S - 1 - rank s
  have hlt := rank_lt s
  have hs : rank s + (j+1) = Fintype.card S := by omega
  obtain ⟨z1, hz1⟩ := gradedLin_surjective SA hv R h j s hs K 0 c
  have h1 : gradedLin SA hv R h j s K (0+1) (stageD SA hv R h (j+1) K 0 z1) = 0 := by
    rw [← gradedLin_d SA hv R h j s hs K 0 z1, hz1, hc]
  obtain ⟨a, ha⟩ := (gradedLin_exact SA hv R h j s hs K (0+1) _).1 h1
  have hav : a.val = stratumD SA hv R h K 0 z1.val := congrArg Subtype.val ha
  have hDa : stageD SA hv R h j K (0+1) a = 0 := by
    apply Subtype.ext
    show stratumD SA hv R h K (0+1) a.val = 0
    rw [hav]
    exact stratumD_sq SA hv R h K hA 0 z1.val
  obtain ⟨b, hb⟩ := hac j (by omega) a (by rw [stageC_d]; exact hDa)
  let b' : stageSub SA hv R h j K 0 := b
  have hbv : stratumD SA hv R h K 0 b'.val = a.val := by
    have e : (stageC SA hv R h hA j K).d 0 (0+1) b' = a := hb
    rw [stageC_d] at e
    exact congrArg Subtype.val e
  refine ⟨z1.val - b'.val, ?_, ?_, ?_⟩
  · rw [map_sub, hbv, hav, sub_self]
  · intro r hr
    rw [map_sub, z1.property r (by omega), b'.property r (by omega), sub_zero]
  · rw [map_sub, b'.property s (by omega), sub_zero]
    exact hz1

/-- `g` on a cochain with no components below `s` only sees the component of `s`. -/
theorem gMap_lift (K : KSet X) (s : S) (lam : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ)
    (z : StratumTerm SA hv R h K 0)
    (hz : ∀ r, rank r < rank s →
      DirectSum.component R S (fun r => stratumSummand SA hv R h K r 0) r z = 0) :
    gMap SA hv R h K s lam 0 z = lamUnit SA R s lam •
      HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K s)) 0
        (contractLine R (lineTriv SA s)
          (DirectSum.component R S (fun r => stratumSummand SA hv R h K r 0) s z)) := by
  have hsum : ∑ r, stratumIn SA hv R h K r 0
      (DirectSum.component R S (fun r => stratumSummand SA hv R h K r 0) r z) = z :=
    DirectSum.sum_univ_of z
  refine (congrArg (gMap SA hv R h K s lam 0) hsum.symm).trans ?_
  rw [map_sum]
  refine (Finset.sum_eq_single s (fun r _ hr => ?_)
    (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_
  · by_cases hlt : rank r < rank s
    · rw [hz r hlt, map_zero, map_zero]
    · refine gMap_other SA hv R h K s lam r hr (fun h' => hr ?_) 0 _
      exact rank_injective (le_antisymm (rank_mono h'.1) (not_lt.1 hlt))
  · have key : (gMap SA hv R h K s lam 0).comp (stratumIn SA hv R h K s 0) =
        lamUnit SA R s lam •
          (HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K s)) 0).comp
            (contractLine R (lineTriv SA s)) := by
      refine line_ext fun γ v => ?_
      have ev : (lineTriv SA s v) • lineGen SA s = v := by
        unfold lineGen
        rw [← map_zsmul (lineTriv SA s).symm, smul_eq_mul, mul_one,
          LinearEquiv.symm_apply_apply]
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, contractLine_tmul]
      refine (gMap_self SA hv R h K s lam 0 γ v).trans ?_
      rw [map_smul, smul_smul]
      refine congrArg (· • _) ?_
      unfold lamUnit
      rw [← Int.cast_mul]
      refine congrArg _ ?_
      conv_lhs => rw [← ev]
      rw [map_zsmul, smul_eq_mul, mul_comm]
    exact LinearMap.congr_fun key _

include h in
/-- At a point of level `s` the comparison map hits a generator of the local cohomology of
`X_{≤ s}`. -/
theorem level_gen (hlo : GA.LocallyOrientable SA.atlas) (s : S)
    (lam : (SA.orientData.line s).carrier ≃ₗ[ℤ] ℤ) (y : X) (hy : SA.baseStrata.level y = s) :
    ∃ a : (stratumTotal SA hv R h ⟨{y}, isCompact_singleton⟩ hA).homology 0,
      Gen (R := R) ((HomologicalComplex.homologyMap
        (gHom SA hv R h ⟨{y}, isCompact_singleton⟩ s lam hA) 0).hom a) := by
  let K0 : KSet X := ⟨{y}, isCompact_singleton⟩
  let ys : ↥(closedStratum SA.baseStrata s) := ⟨y, le_of_eq hy⟩
  have hys : ys ∉ (closedAtlas SA hv s).boundary := by
    change ¬ SA.chartLevel ∅ (SA.atlas.base y) < s
    rw [SA.agree.2.1, hy]
    exact lt_irrefl _
  have hlo_s : GA.LocallyOrientable (closedAtlas SA hv s) := closed_orientable SA hv hlo s
  have hK' : closedK SA K0 s = ⟨{ys}, isCompact_singleton⟩ := by
    apply Subtype.ext
    ext x
    change x.val ∈ ({y} : Set X) ↔ x ∈ ({ys} : Set _)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have pts : ∀ L : KSet ↥(closedStratum SA.baseStrata s), L = ⟨{ys}, isCompact_singleton⟩ →
      Nonempty (R ≃ₗ[R] (((virtualAbs (closedAtlas SA hv s) R h).obj L).homology 0)) ∧
      Function.Surjective (HomologicalComplex.homologyMap
        ((virtualIncl (closedAtlas SA hv s) R h).app L) 0).hom := by
    rintro L rfl
    exact ⟨abs_point (closedAtlas SA hv s) h hlo_s ys,
      virtualIncl_point_surjective (closedAtlas SA hv s) R h ys hys⟩
  obtain ⟨⟨e⟩, surj⟩ := pts _ hK'
  obtain ⟨v, hvw⟩ := surj (e 1)
  obtain ⟨zv, hzv⟩ := homologyπ_surjective
    (C := (virtualRel (closedAtlas SA hv s) R h).obj (closedK SA K0 s)) 0 v
  let c : HA.flagSum (stratumDiagram SA hv R h K0 s) 0 :=
    (((virtualRel (closedAtlas SA hv s) R h).obj (closedK SA K0 s)).iCycles 0).hom zv
  have hc : HA.flagD (stratumDiagram SA hv R h K0 s) 0 c = 0 := by
    have := d_iCycles_apply
      (C := (virtualRel (closedAtlas SA hv s) R h).obj (closedK SA K0 s)) 0 (0+1) zv
    change ((HA.totalDiagram (stratumDiagram SA hv R h K0 s)).d 0 (0+1)).hom c = 0 at this
    rwa [HA.totalDiagram_d] at this
  obtain ⟨z, hz1, hz2, hz3⟩ :=
    graded_lift SA hv R h hA K0 (stage_acyclic1 SA hv R h hA hlo y) s c hc
  obtain ⟨zx, hzx⟩ := exists_cycle (R := R) (C := stratumTotal SA hv R h K0 hA) 0 z (by
    rw [stratumTotal_d]
    exact hz1)
  refine ⟨((stratumTotal SA hv R h K0 hA).homologyπ 0).hom zx, ?_⟩
  have h1 : (HomologicalComplex.cyclesMap (gHom SA hv R h K0 s lam hA) 0).hom zx =
      lamUnit SA R s lam • (HomologicalComplex.cyclesMap
        ((virtualIncl (closedAtlas SA hv s) R h).app (closedK SA K0 s)) 0).hom zv := by
    apply (ModuleCat.mono_iff_injective
      (((virtualAbs (closedAtlas SA hv s) R h).obj (closedK SA K0 s)).iCycles 0)).1 inferInstance
    have a1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (gHom SA hv R h K0 s lam hA) 0) zx
    have a2 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i
        ((virtualIncl (closedAtlas SA hv s) R h).app (closedK SA K0 s)) 0) zv
    rw [map_smul]
    refine a1.trans (Eq.trans ?_ (congrArg (lamUnit SA R s lam • ·) a2).symm)
    change gMap SA hv R h K0 s lam 0 (((stratumTotal SA hv R h K0 hA).iCycles 0).hom zx) =
      lamUnit SA R s lam •
        HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K0 s)) 0 c
    rw [hzx, gMap_lift SA hv R h K0 s lam z hz2, hz3]
  have b1 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (gHom SA hv R h K0 s lam hA) 0) zx
  have b2 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((virtualIncl (closedAtlas SA hv s) R h).app (closedK SA K0 s)) 0) zv
  have e2 : (HomologicalComplex.homologyMap (gHom SA hv R h K0 s lam hA) 0).hom
        (((stratumTotal SA hv R h K0 hA).homologyπ 0).hom zx) =
      lamUnit SA R s lam • e 1 := by
    refine b1.trans ?_
    change (((virtualAbs (closedAtlas SA hv s) R h).obj (closedK SA K0 s)).homologyπ 0).hom
      ((HomologicalComplex.cyclesMap (gHom SA hv R h K0 s lam hA) 0).hom zx) = _
    rw [h1, map_smul]
    refine congrArg _ ?_
    refine b2.symm.trans ?_
    change (HomologicalComplex.homologyMap
        ((virtualIncl (closedAtlas SA hv s) R h).app (closedK SA K0 s)) 0).hom
      ((((virtualRel (closedAtlas SA hv s) R h).obj (closedK SA K0 s)).homologyπ 0).hom zv) = e 1
    rw [hzv, hvw]
  rw [e2]
  exact gen_unit_smul (lamUnit_isUnit SA R s lam) (gen_map e.toLinearMap e.surjective gen_self)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
