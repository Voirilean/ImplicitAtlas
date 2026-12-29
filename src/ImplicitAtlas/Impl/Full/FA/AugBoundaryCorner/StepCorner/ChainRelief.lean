import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.OrientMain
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainHelpers
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg

/-!
# Singular-chain extraction of `Orient.CornerReliefMatch` for `StepCorner.Chain`

Given the boundary slice chains `a0`, `b0`, `a1_sc`, `r_sl`, `ξ_sl` satisfying the
descended excision relation modulo `D_exc` (with `t0 ∉ D_exc`), lifts them to singular
chains and constructs `Orient.CornerReliefMatch`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel supp_mono
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainHelpers
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainAlg
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepFinal
open scoped Classical TensorProduct DirectSum

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainRelief

theorem extract_cornerReliefMatch
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R]
    {t0 t1 : S} (ht01 : t0 < t1)
    (x0 : ↥(closedStratum SA.baseStrata t0)) (x1 : ↥(closedStratum SA.baseStrata t1))
    (hK01 : ∀ z ∈ (pointK x1).1, ∀ hz : SA.baseStrata.level z.val ≤ t0,
      (⟨z.val, hz⟩ : ↥(closedStratum SA.baseStrata t0)) ∈ (pointK x0).1)
    (u1 : GA.NormalProductLaws (closedAtlas SA hv t1) R)
    (u0 : GA.NormalProductLaws (closedAtlas SA hv t0) R)
    (σ : R)
    (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t0) I)
    (p0 : GA.Foot (closedAtlas SA hv t0).transitions ∅ I y0.val.val
      ((closedAtlas SA hv t0).base x0))
    (p1 : GA.Foot (closedAtlas SA hv t1).transitions ∅ I
      (inclBd SA hv t0 t1 ht01 I y0).val.val
      ((closedAtlas SA hv t1).base x1))
    (hm01 : (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) + 1 =
      GA.regDim (closedAtlas SA hv t0) I + GA.dimE SA.atlas.lab (Finset.univ \ I))
    (hm1s : GA.regDim (closedAtlas SA hv t0) I + GA.dimE SA.atlas.lab (Finset.univ \ I) =
      GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
    (D_exc : Set S) (hD_ne : t0 ∉ D_exc)
    (w : GA.ObsLine (closedAtlas SA hv t0).lab I R)
    (v : GA.ObsLine (closedAtlas SA hv t0).lab (Finset.univ \ I) R)
    (c1 : GA.boundaryLine (closedAtlas SA hv t1) I
      (inclBd SA hv t0 t1 ht01 I y0).val
      (inclBd SA hv t0 t1 ht01 I y0).property R)
    (a0 : (boundarySliceChains (closedAtlas SA hv t0) R I (pointK x0)).X
      (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (b0 : (sliceChains (closedAtlas SA hv t0) R I (pointK x0)).X
      (GA.regDim (closedAtlas SA hv t0) I + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (a1 : (boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).X
      (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (r_sl : (strataSliceChains SA hv t1 R D_exc I (pointK x1)).X
      (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (ξ_sl : (boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).X
      ((GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) + 1))
    (ζ0 : (boundarySlicePair (closedAtlas SA hv t0) R I y0).cycles
      (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (ζ1 : (boundarySlicePair (closedAtlas SA hv t1) R I (inclBd SA hv t0 t1 ht01 I y0)).cycles
      (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (hda0 : ((boundarySliceChains (closedAtlas SA hv t0) R I (pointK x0)).d
      (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
      ((ComplexShape.down ℕ).next
        (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))).hom a0 = 0)
    (hdb0 : ((sliceChains (closedAtlas SA hv t0) R I (pointK x0)).d
      (GA.regDim (closedAtlas SA hv t0) I + GA.dimE SA.atlas.lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom b0 =
      -(((boundarySliceInclChains (closedAtlas SA hv t0) R I (pointK x0)).f
        (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom a0))
    (hda1_m0 : ((boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).d
      (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom a1 = 0)
    (hx_sl_eq : σ • a1 -
      (eqToHom (congrArg (boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).X hm1s)).hom
        (((StepFinal.kappaCh SA hv R ht01 (pointK x0) (pointK x1) hK01 I).f
          (GA.regDim (closedAtlas SA hv t0) I + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom b0) =
      ((strataSliceIncl SA hv t1 R D_exc I (pointK x1)).f
        (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom r_sl +
      ((boundarySliceChains (closedAtlas SA hv t1) R I (pointK x1)).d
        ((GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) + 1)
        (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom ξ_sl)
    (hζ0 : ((boundarySlicePair (closedAtlas SA hv t0) R I y0).iCycles
      (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom ζ0 =
      ((evalChains (closedAtlas SA hv t0).lab Finset.univ _
          (boundarySliceChainAct (closedAtlas SA hv t0) R I (pointK x0))
          (obsCross (closedAtlas SA hv t0) R u0 I w v) ≫
        toPoint (boundarySliceSupport (closedAtlas SA hv t0) I (pointK x0)) (y0, 0)
          (boundarySlice_point_mem (closedAtlas SA hv t0) I (pointK x0) x0
            (Set.mem_singleton _) y0 p0)).f
        (GA.regDim (closedAtlas SA hv t0) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom a0)
    (hζ1 : ((boundarySlicePair (closedAtlas SA hv t1) R I (inclBd SA hv t0 t1 ht01 I y0)).iCycles
      (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom ζ1 =
      ((evalChains (closedAtlas SA hv t1).lab Finset.univ _
          (boundarySliceChainAct (closedAtlas SA hv t1) R I (pointK x1))
          (obsCross (closedAtlas SA hv t1) R u1 I w v) ≫
        toPoint (boundarySliceSupport (closedAtlas SA hv t1) I (pointK x1))
          (inclBd SA hv t0 t1 ht01 I y0, 0)
          (boundarySlice_point_mem (closedAtlas SA hv t1) I (pointK x1) x1
            (Set.mem_singleton _) (inclBd SA hv t0 t1 ht01 I y0) p1)).f
        (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom a1)
    (hζ1_val : ((boundarySlicePair (closedAtlas SA hv t1) R I
        (inclBd SA hv t0 t1 ht01 I y0)).homologyπ
      (GA.regDim (closedAtlas SA hv t1) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))).hom ζ1 =
      HA.pointCross R u1.leibniz (inclBd SA hv t0 t1 ht01 I y0)
        (0 : GA.E (closedAtlas SA hv t1).lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv t1) I - 1)
        (GA.dimE (closedAtlas SA hv t1).lab (Finset.univ \ I)) (c1 ⊗ₜ[R] v)) :
    Orient.CornerReliefMatch SA hv R t0 t1 ht01 I y0
      (Orient.orientCross (closedAtlas SA hv t1) rfl R u1 I
        (inclBd SA hv t0 t1 ht01 I y0) (σ • c1) v)
      (((boundarySlicePair (closedAtlas SA hv t0) R I y0).homologyπ
        (GA.regDim (closedAtlas SA hv t0) I - 1 +
          GA.dimE SA.atlas.lab (Finset.univ \ I))).hom ζ0) := by
  let A0 := closedAtlas SA hv t0
  let A1 := closedAtlas SA hv t1
  let K0 := pointK x0
  let K1 := pointK x1
  let y1 := inclBd SA hv t0 t1 ht01 I y0
  let m0 := GA.regDim A0 I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)
  let m1 := GA.regDim A0 I + GA.dimE SA.atlas.lab (Finset.univ \ I)
  let m1s := GA.regDim A1 I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)
  have hm01' : m0 + 1 = m1 := hm01
  have hm1s' : m1 = m1s := hm1s
  let a1_sc : (boundarySliceChains A1 R I K1).X m1s := σ • a1
  let b0_k : (boundarySliceChains A1 R I K1).X m1s :=
    (eqToHom (congrArg (boundarySliceChains A1 R I K1).X hm1s')).hom
      (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0)
  let ω : GA.ObsLine SA.atlas.lab Finset.univ R := obsCross A0 R u0 I w v
  let A_sp := BoundarySliceSpace A0 I
  let M_sp := SliceSpace A0 I
  let Y_sp := BoundarySliceSpace A1 I
  let f0 : C(M_sp, Y_sp) :=
    ⟨fun z => (faceIncl SA hv t0 t1 ht01 I z.1, z.2),
      (faceIncl SA hv t0 t1 ht01 I).continuous.prodMap continuous_id⟩
  let i0 : C(A_sp, M_sp) :=
    ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
  let ev_a0 := ((evalChains A0.lab Finset.univ _ (boundarySliceChainAct A0 R I K0) ω).f m0).hom a0
  let ev_b0 := ((evalChains A0.lab Finset.univ _ (sliceChainAct A0 R I K0) ω).f m1).hom b0
  let ev_a1 := ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f m1s).hom a1_sc
  let ev_r := ((evalChains A1.lab Finset.univ _ (strataSliceChainAct SA hv t1 R D_exc I K1) ω).f m1s).hom r_sl
  let ev_ξ := ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f (m1s + 1)).hom ξ_sl
  obtain ⟨a0_c, ha0_c⟩ : ∃ c : singularChain R A_sp m0,
      pr R (boundarySliceSupport A0 I K0)ᶜ m0 c = ev_a0 :=
    pr_surj (R := R) (boundarySliceSupport A0 I K0)ᶜ m0 ev_a0
  obtain ⟨b0_c, hb0_c⟩ : ∃ c : singularChain R M_sp m1,
      pr R (sliceSupport A0 I K0)ᶜ m1 c = ev_b0 :=
    pr_surj (R := R) (sliceSupport A0 I K0)ᶜ m1 ev_b0
  obtain ⟨a1_c, ha1_c⟩ : ∃ c : singularChain R Y_sp m1s,
      pr R (boundarySliceSupport A1 I K1)ᶜ m1s c = ev_a1 :=
    pr_surj (R := R) (boundarySliceSupport A1 I K1)ᶜ m1s ev_a1
  obtain ⟨r_c, hr_c⟩ : ∃ c : singularChain R (strataSliceSpace SA hv t1 D_exc I) m1s,
      pr R (strataSliceSupport SA hv t1 D_exc I K1)ᶜ m1s c = ev_r :=
    pr_surj (R := R) (strataSliceSupport SA hv t1 D_exc I K1)ᶜ m1s ev_r
  obtain ⟨ξ_c, hξ_c⟩ : ∃ c : singularChain R Y_sp (m1s + 1),
      pr R (boundarySliceSupport A1 I K1)ᶜ (m1s + 1) c = ev_ξ :=
    pr_surj (R := R) (boundarySliceSupport A1 I K1)ᶜ (m1s + 1) ev_ξ
  haveI : T2Space (A0.charts.space I) := A0.charts.hausdorff I
  haveI : T2Space (A1.charts.space I) := A1.charts.hausdorff I
  haveI : T2Space (A0.Regular I) := inferInstance
  haveI : T2Space (A1.Regular I) := inferInstance
  haveI : T2Space (GA.BoundaryRegular A0 I) := inferInstance
  haveI : T2Space (GA.BoundaryRegular A1 I) := inferInstance
  haveI : T2Space (GA.E A0.lab (Finset.univ \ I)) := StepFinal.t2_E A0.lab (Finset.univ \ I)
  haveI : T2Space (GA.E A1.lab (Finset.univ \ I)) := StepFinal.t2_E A1.lab (Finset.univ \ I)
  haveI : T2Space A_sp := Prod.t2Space
  haveI : T2Space M_sp := Prod.t2Space
  haveI : T2Space Y_sp := Prod.t2Space
  have hy0_mem_A : (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ boundarySliceSupport A0 I K0 :=
    boundarySlice_point_mem A0 I K0 x0 (Set.mem_singleton x0) y0 p0
  have hy0_mem_M : (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ sliceSupport A0 I K0 :=
    slice_point_mem A0 I K0 x0 (Set.mem_singleton x0) y0.val p0
  have hy1_mem_Y : (y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ boundarySliceSupport A1 I K1 :=
    boundarySlice_point_mem A1 I K1 x1 (Set.mem_singleton x1) y1 p1
  -- Compact carrier K1_M for d a0_c
  have hK1_ex : ∃ K1_M : Set M_sp, IsClosed K1_M ∧
      (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∉ K1_M ∧
      RelC R (i0 ⁻¹' K1_M) m0 a0_c := by
    by_cases hm0_z : m0 = 0
    · refine ⟨∅, isClosed_empty, Set.not_mem_empty _, ?_⟩
      have haux : ∀ (k : ℕ) (hk : k = 0) (c : singularChain R A_sp k), RelC R (i0 ⁻¹' ∅) k c := by
        intro k hk c; subst hk; exact rel_zero _ _
      exact haux m0 hm0_z a0_c
    · have hpred : m0 - 1 + 1 = m0 := by omega
      have hsupp : bd R (m0 - 1) (hpred.symm ▸ a0_c) ∈
          ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (boundarySliceSupport A0 I K0)ᶜ (m0 - 1) := by
        rw [← pr_eq_zero]
        have hbd_proj : pr R (boundarySliceSupport A0 I K0)ᶜ (m0 - 1)
            (bd R (m0 - 1) (hpred.symm ▸ a0_c)) =
            ((HA.singularPair R (boundarySliceSupport A0 I K0)ᶜ).d m0 (m0 - 1)).hom ev_a0 := by
          rw [← ha0_c]
          have aux : ∀ (k : ℕ) (hk : m0 - 1 + 1 = k) (c0 : singularChain R A_sp k),
              pr R (boundarySliceSupport A0 I K0)ᶜ (m0 - 1) (bd R (m0 - 1) (hk.symm ▸ c0)) =
              ((HA.singularPair R (boundarySliceSupport A0 I K0)ᶜ).d k (m0 - 1)).hom
                (pr R (boundarySliceSupport A0 I K0)ᶜ k c0) := by
            intro k hk c0; subst hk; exact (proj_d R _ (m0 - 1) c0).symm
          exact aux m0 hpred a0_c
        rw [hbd_proj]
        have hcomm := congrArg (fun φ => φ.hom a0)
          ((evalChains A0.lab Finset.univ _ (boundarySliceChainAct A0 R I K0) ω).comm m0 (m0 - 1))
        dsimp only at hcomm
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hcomm
        have hnext : (ComplexShape.down ℕ).next m0 = m0 - 1 :=
          ComplexShape.next_eq' (ComplexShape.down ℕ) hpred
        dsimp only [ev_a0]
        rw [hcomm, ← hnext]
        change ((evalChains A0.lab Finset.univ _ (boundarySliceChainAct A0 R I K0) ω).f ((ComplexShape.down ℕ).next m0)).hom
          (((boundarySliceChains A0 R I K0).d m0 ((ComplexShape.down ℕ).next m0)).hom a0) = 0
        rw [hda0, map_zero]
      obtain ⟨K1A, hK1A_cpt, _, hK1A_sub, hK1A_mem⟩ := compact_supp_of_mem_supp hsupp
      refine ⟨i0 '' K1A, (hK1A_cpt.image i0.continuous).isClosed, ?_, ?_⟩
      · rintro ⟨z, hz, heq⟩
        have hzy : z = (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) :=
          Prod.ext (Subtype.ext (Prod.ext_iff.mp heq).1) (Prod.ext_iff.mp heq).2
        subst hzy
        exact hK1A_sub hz hy0_mem_A
      · have hrel_aux : ∀ (k : ℕ) (hk : m0 - 1 + 1 = k) (c : singularChain R A_sp k),
            bd R (m0 - 1) (hk.symm ▸ c) ∈
              ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (i0 ⁻¹' (i0 '' K1A)) (m0 - 1) →
            RelC R (i0 ⁻¹' (i0 '' K1A)) k c := by
          intro k hk c hc; subst hk; exact (rel_succ _ _ _).mpr hc
        have hsub : K1A ⊆ i0 ⁻¹' (i0 '' K1A) := fun z hz => ⟨z, hz, rfl⟩
        exact hrel_aux m0 hpred a0_c (GA.Impl.ReliefStalk.supp_mono hsub _ hK1A_mem)
  obtain ⟨K1_M, hK1_M_cl, hy0_not_K1, hrel_a0_K1⟩ := hK1_ex
  -- Compact carrier K2_M for d b0_c + push i0 a0_c
  have hbd_b0_supp : bd R m0 (hm01' ▸ b0_c) + SmallChains.push R m0 i0 a0_c ∈
      ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (sliceSupport A0 I K0)ᶜ m0 := by
    rw [← pr_eq_zero, map_add]
    have h1 : pr R (sliceSupport A0 I K0)ᶜ m0 (bd R m0 (hm01' ▸ b0_c)) =
        ((HA.singularPair R (sliceSupport A0 I K0)ᶜ).d m1 m0).hom ev_b0 := by
      rw [← hb0_c]
      have aux : ∀ (k : ℕ) (hk : m0 + 1 = k) (c0 : singularChain R M_sp k),
          pr R (sliceSupport A0 I K0)ᶜ m0 (bd R m0 (hk ▸ c0)) =
          ((HA.singularPair R (sliceSupport A0 I K0)ᶜ).d k m0).hom
            (pr R (sliceSupport A0 I K0)ᶜ k c0) := by
        intro k hk c0; subst hk; exact (proj_d R _ m0 c0).symm
      exact aux m1 hm01' b0_c
    have h2 : pr R (sliceSupport A0 I K0)ᶜ m0 (SmallChains.push R m0 i0 a0_c) =
        ((boundarySliceInclRaw A0 R I K0).f m0).hom ev_a0 := by
      rw [← ha0_c]; exact (pairMap_proj_apply R _ _ i0 _ m0 a0_c).symm
    rw [h1, h2]
    have hc1 := congrArg (fun φ => φ.hom b0)
      ((evalChains A0.lab Finset.univ _ (sliceChainAct A0 R I K0) ω).comm m1 m0)
    dsimp only at hc1
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc1
    have hc2 := congrArg (fun φ => (φ.f m0).hom a0)
      (StepFinal.fixedMap_evalChains (boundarySliceChainAct A0 R I K0) (sliceChainAct A0 R I K0)
        (boundarySliceInclRaw A0 R I K0)
        (fun g => by
          unfold VA.boundarySliceChainAct boundarySliceInclRaw VA.sliceChainAct
          rw [HA.pairMap_comp, HA.pairMap_comp]; rfl) ω)
    dsimp only at hc2
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc2
    dsimp only [ev_b0, ev_a0]
    rw [hc1]
    change ((evalChains A0.lab Finset.univ _ (sliceChainAct A0 R I K0) ω).f m0).hom
        (((sliceChains A0 R I K0).d m1 m0).hom b0) +
      ((boundarySliceInclRaw A0 R I K0).f m0).hom
        (((evalChains A0.lab Finset.univ _ (boundarySliceChainAct A0 R I K0) ω).f m0).hom a0) = 0
    rw [hdb0, map_neg, ← hc2]
    exact neg_add_cancel _
  obtain ⟨K2_M, _, hK2_M_cl, hK2_sub, hK2_mem⟩ := compact_supp_of_mem_supp hbd_b0_supp
  have hy0_not_K2 : (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∉ K2_M :=
    fun h => hK2_sub h hy0_mem_M
  -- Compact carrier K3_Y for d a1_c
  have hm0_m1s : m0 + 1 = m1s := hm01'.trans hm1s'
  have hbd_a1_supp : bd R m0 (hm0_m1s ▸ a1_c) ∈
      ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (boundarySliceSupport A1 I K1)ᶜ m0 := by
    rw [← pr_eq_zero]
    have h1 : pr R (boundarySliceSupport A1 I K1)ᶜ m0 (bd R m0 (hm0_m1s ▸ a1_c)) =
        ((HA.singularPair R (boundarySliceSupport A1 I K1)ᶜ).d m1s m0).hom ev_a1 := by
      rw [← ha1_c]
      have aux : ∀ (k : ℕ) (hk : m0 + 1 = k) (c0 : singularChain R Y_sp k),
          pr R (boundarySliceSupport A1 I K1)ᶜ m0 (bd R m0 (hk ▸ c0)) =
          ((HA.singularPair R (boundarySliceSupport A1 I K1)ᶜ).d k m0).hom
            (pr R (boundarySliceSupport A1 I K1)ᶜ k c0) := by
        intro k hk c0; subst hk; exact (proj_d R _ m0 c0).symm
      exact aux m1s hm0_m1s a1_c
    rw [h1]
    have hc1 := congrArg (fun φ => φ.hom a1_sc)
      ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).comm m1s m0)
    dsimp only at hc1
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc1
    dsimp only [ev_a1]
    rw [hc1]
    dsimp only [a1_sc]
    rw [map_smul]
    change ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f m0).hom
      (σ • (((boundarySliceChains A1 R I K1).d m1s m0).hom a1)) = 0
    rw [hda1_m0, smul_zero, map_zero]
  obtain ⟨K3_Y, _, hK3_Y_cl, hK3_sub, hK3_mem⟩ := compact_supp_of_mem_supp hbd_a1_supp
  have hy1_not_K3 : (y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∉ K3_Y :=
    fun h => hK3_sub h hy1_mem_Y
  -- Compact carrier K4_Y for a1_c - push f0 b0_c - push strataIncl r_c - bd ξ_c
  let e4 : singularChain R Y_sp m1s :=
    a1_c - SmallChains.push R m1s f0 (hm1s' ▸ b0_c) -
      SmallChains.push R m1s (strataSliceSpaceIncl SA hv t1 D_exc I) r_c -
      bd R m1s ξ_c
  have he4_supp : e4 ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R (boundarySliceSupport A1 I K1)ᶜ m1s := by
    rw [← pr_eq_zero]
    dsimp only [e4]
    rw [map_sub, map_sub, map_sub, ha1_c]
    have hp_b0 : pr R (boundarySliceSupport A1 I K1)ᶜ m1s (SmallChains.push R m1s f0 (hm1s' ▸ b0_c)) =
        ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f m1s).hom b0_k := by
      have aux : ∀ (k : ℕ) (hk : m1 = k) (c0 : singularChain R M_sp m1),
          pr R (boundarySliceSupport A1 I K1)ᶜ k (SmallChains.push R k f0 (hk ▸ c0)) =
          ((StepFinal.kappaRaw SA hv R ht01 K0 K1 hK01 I).f k).hom
            ((eqToHom (congrArg (HA.singularPair R (sliceSupport A0 I K0)ᶜ).X hk)).hom
              (pr R (sliceSupport A0 I K0)ᶜ m1 c0)) := by
        intro k hk c0; subst hk; exact (pairMap_proj_apply R _ _ f0 _ m1 c0).symm
      rw [aux m1s hm1s' b0_c, hb0_c]
      have hc := congrArg (fun φ => (φ.f m1).hom b0)
        (StepFinal.fixedMap_evalChains (sliceChainAct A0 R I K0) (boundarySliceChainAct A1 R I K1)
          (StepFinal.kappaRaw SA hv R ht01 K0 K1 hK01 I)
          (StepFinal.kappaRaw_equivariant SA hv R ht01 K0 K1 hK01 I) ω)
      dsimp only at hc
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
      have aux2 : ∀ (k : ℕ) (hk : m1 = k),
          ((StepFinal.kappaRaw SA hv R ht01 K0 K1 hK01 I).f k).hom
            ((eqToHom (congrArg (HA.singularPair R (sliceSupport A0 I K0)ᶜ).X hk)).hom ev_b0) =
          ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f k).hom
            ((eqToHom (congrArg (boundarySliceChains A1 R I K1).X hk)).hom
              (((StepFinal.kappaCh SA hv R ht01 K0 K1 hK01 I).f m1).hom b0)) := by
        intro k hk; subst hk; exact hc.symm
      exact aux2 m1s hm1s'
    have hp_r : pr R (boundarySliceSupport A1 I K1)ᶜ m1s
        (SmallChains.push R m1s (strataSliceSpaceIncl SA hv t1 D_exc I) r_c) =
        ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f m1s).hom
          (((strataSliceIncl SA hv t1 R D_exc I K1).f m1s).hom r_sl) := by
      have h1 : pr R (boundarySliceSupport A1 I K1)ᶜ m1s
          (SmallChains.push R m1s (strataSliceSpaceIncl SA hv t1 D_exc I) r_c) =
          ((strataSliceRawIncl SA hv t1 R D_exc I K1).f m1s).hom ev_r := by
        rw [← hr_c]; exact (pairMap_proj_apply R _ _ _ _ m1s r_c).symm
      rw [h1]
      have hc := congrArg (fun φ => (φ.f m1s).hom r_sl)
        (StepFinal.fixedMap_evalChains (strataSliceChainAct SA hv t1 R D_exc I K1)
          (boundarySliceChainAct A1 R I K1)
          (strataSliceRawIncl SA hv t1 R D_exc I K1)
          (fun g => by
            unfold strataSliceChainAct strataSliceRawIncl VA.boundarySliceChainAct
            rw [HA.pairMap_comp, HA.pairMap_comp]; rfl) ω)
      dsimp only at hc
      simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
      exact hc.symm
    have hp_ξ : pr R (boundarySliceSupport A1 I K1)ᶜ m1s (bd R m1s ξ_c) =
        ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).f m1s).hom
          (((boundarySliceChains A1 R I K1).d (m1s + 1) m1s).hom ξ_sl) := by
      have h1 : pr R (boundarySliceSupport A1 I K1)ᶜ m1s (bd R m1s ξ_c) =
          ((HA.singularPair R (boundarySliceSupport A1 I K1)ᶜ).d (m1s + 1) m1s).hom ev_ξ := by
        rw [← hξ_c]; exact (proj_d R _ m1s ξ_c).symm
      rw [h1]
      have hc := congrArg (fun φ => φ.hom ξ_sl)
        ((evalChains A1.lab Finset.univ _ (boundarySliceChainAct A1 R I K1) ω).comm (m1s + 1) m1s)
      dsimp only at hc
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at hc
      exact hc
    rw [hp_b0, hp_r, hp_ξ, ← map_sub, ← map_sub, ← map_sub]
    have hzero : a1_sc - b0_k - ((strataSliceIncl SA hv t1 R D_exc I K1).f m1s).hom r_sl -
        ((boundarySliceChains A1 R I K1).d (m1s + 1) m1s).hom ξ_sl = 0 := by
      rw [hx_sl_eq]; abel
    rw [hzero, map_zero]
  obtain ⟨K4_Y, _, hK4_Y_cl, hK4_sub, hK4_mem⟩ := compact_supp_of_mem_supp he4_supp
  have hy1_not_K4 : (y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∉ K4_Y :=
    fun h => hK4_sub h hy1_mem_Y
  -- Define N0 as complement of K1_M ∪ K2_M ∪ f0⁻¹(K3_Y) ∪ f0⁻¹(K4_Y)
  let K3_M : Set M_sp := f0 ⁻¹' K3_Y
  let K4_M : Set M_sp := f0 ⁻¹' K4_Y
  have hK3_M_cl : IsClosed K3_M := hK3_Y_cl.preimage f0.continuous
  have hK4_M_cl : IsClosed K4_M := hK4_Y_cl.preimage f0.continuous
  let N0 : Opens M_sp :=
    ⟨(K1_M ∪ K2_M ∪ K3_M ∪ K4_M)ᶜ,
      (((hK1_M_cl.union hK2_M_cl).union hK3_M_cl).union hK4_M_cl).isOpen_compl⟩
  have hy0_N0 : (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ N0 := by
    rintro (((h | h) | h) | h)
    · exact hy0_not_K1 h
    · exact hy0_not_K2 h
    · exact hy1_not_K3 h
    · exact hy1_not_K4 h
  -- Assemble CornerReliefMatch
  refine ⟨N0, a0_c, b0_c, a1_c, hy0_N0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 2: RelC R (i0 ⁻¹' (N0 : Set M)ᶜ) m0 a0_c
    have hsub : i0 ⁻¹' K1_M ⊆ i0 ⁻¹' (N0 : Set M_sp)ᶜ :=
      fun z hz hN => hN (Or.inl (Or.inl (Or.inl hz)))
    exact rel_mono hsub hrel_a0_K1
  · -- Clause 3: cl R ({(y0, 0)}ᶜ) m0 a0_c = [ζ0]
    have hsub_y0 : i0 ⁻¹' K1_M ⊆ ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set A_sp) := by
      intro z hz hmem
      have hzy : z = (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) := hmem
      subst hzy
      exact hy0_not_K1 hz
    have hrel_a0_y0 : RelC R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set A_sp) m0 a0_c :=
      rel_mono hsub_y0 hrel_a0_K1
    rw [cl_of hrel_a0_y0]
    refine chainClass_eq (boundarySlicePair A0 R I y0) m0 (pr R _ m0 a0_c) hrel_a0_y0 ζ0 ?_
    rw [hζ0]
    have hto : ((toPoint (boundarySliceSupport A0 I K0) (y0, 0) hy0_mem_A).f m0).hom ev_a0 =
        pr R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set A_sp) m0 a0_c := by
      rw [← ha0_c]
      refine (pairMap_proj_apply R _ _ (ContinuousMap.id A_sp) _ m0 a0_c).trans ?_
      rw [GA.Impl.ReliefStalk.push_id]
      rfl
    exact hto
  · -- Clause 4: bd R m0 (hm ▸ b0_c) + push R m0 i0 a0_c ∈ supp R (N0 : Set M)ᶜ m0
    intro hm
    have hsub : K2_M ⊆ (N0 : Set M_sp)ᶜ :=
      fun z hz hN => hN (Or.inl (Or.inl (Or.inr hz)))
    exact GA.Impl.ReliefStalk.supp_mono hsub _ hK2_mem
  · -- Clause 5: RelC R ({(y1, 0)}ᶜ) m1s a1_c
    have hrel_aux : ∀ (k : ℕ) (hk : m0 + 1 = k) (c : singularChain R Y_sp k),
        bd R m0 (hk ▸ c) ∈
          ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
            ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m0 →
        RelC R ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) k c := by
      intro k hk c hc; subst hk; exact (rel_succ _ _ _).mpr hc
    have hsub : K3_Y ⊆ ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) := by
      intro z hz hmem; rw [Set.mem_singleton_iff.mp hmem] at hz; exact hy1_not_K3 hz
    exact hrel_aux m1s hm0_m1s a1_c (GA.Impl.ReliefStalk.supp_mono hsub _ hK3_mem)
  · -- Clause 6: cl R ({(y1, 0)}ᶜ) m1s a1_c = orientCross A1 rfl R u1 I y1 (σ • c1) v
    have hrel_a1_y1 : RelC R ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s a1_c := by
      have hrel_aux : ∀ (k : ℕ) (hk : m0 + 1 = k) (c : singularChain R Y_sp k),
          bd R m0 (hk ▸ c) ∈
            ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
              ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m0 →
          RelC R ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) k c := by
        intro k hk c hc; subst hk; exact (rel_succ _ _ _).mpr hc
      have hsub : K3_Y ⊆ ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) := by
        intro z hz hmem; rw [Set.mem_singleton_iff.mp hmem] at hz; exact hy1_not_K3 hz
      exact hrel_aux m1s hm0_m1s a1_c (GA.Impl.ReliefStalk.supp_mono hsub _ hK3_mem)
    rw [cl_of hrel_a1_y1]
    have hcl_eq : GA.chainClass (boundarySlicePair A1 R I y1) m1s (pr R _ m1s a1_c) hrel_a1_y1 =
        σ • ((boundarySlicePair A1 R I y1).homologyπ m1s).hom ζ1 := by
      rw [← map_smul]
      refine chainClass_eq (boundarySlicePair A1 R I y1) m1s (pr R _ m1s a1_c) hrel_a1_y1 (σ • ζ1) ?_
      rw [map_smul, hζ1]
      have hto : ((toPoint (boundarySliceSupport A1 I K1) (y1, 0) hy1_mem_Y).f m1s).hom ev_a1 =
          pr R ({(y1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s a1_c := by
        rw [← ha1_c]
        refine (pairMap_proj_apply R _ _ (ContinuousMap.id Y_sp) _ m1s a1_c).trans ?_
        rw [GA.Impl.ReliefStalk.push_id]
        rfl
      rw [← hto]
      dsimp only [ev_a1, a1_sc]
      rw [map_smul, map_smul]
      rfl
    rw [hcl_eq, hζ1_val]
    change σ • HA.pointCross R u1.leibniz y1 (0 : GA.E A1.lab (Finset.univ \ I))
        (GA.regDim A1 I - 1) (GA.dimE A1.lab (Finset.univ \ I)) (c1 ⊗ₜ[R] v) =
      HA.pointCross R u1.leibniz y1 (0 : GA.E A1.lab (Finset.univ \ I))
        (GA.regDim A1 I - 1) (GA.dimE A1.lab (Finset.univ \ I)) ((σ • c1) ⊗ₜ[R] v)
    rw [← map_smul, TensorProduct.smul_tmul']
  · -- Clause 7: For interior x_int ∈ N0 \ bdSet A0 I, f0_* [b0_c] = [a1_c]
    intro x_int hx_N0 hx_not_bd
    have hx_not_K3 : (faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∉ K3_Y :=
      fun h => hx_N0 (Or.inl (Or.inr h))
    have hx_not_K4 : (faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∉ K4_Y :=
      fun h => hx_N0 (Or.inr h)
    have hrel_a1_x : RelC R
        ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
        m1s a1_c := by
      have hrel_aux : ∀ (k : ℕ) (hk : m0 + 1 = k) (c : singularChain R Y_sp k),
          bd R m0 (hk ▸ c) ∈
            ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
              ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m0 →
          RelC R ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) k c := by
        intro k hk c hc; subst hk; exact (rel_succ _ _ _).mpr hc
      have hsub : K3_Y ⊆ ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) := by
        intro z hz hmem; rw [Set.mem_singleton_iff.mp hmem] at hz; exact hx_not_K3 hz
      exact hrel_aux m1s hm0_m1s a1_c (GA.Impl.ReliefStalk.supp_mono hsub _ hK3_mem)
    refine ⟨hrel_a1_x, fun hdeg_m hmaps => ?_⟩
    have hdeg_m' : m1 = m1s := hdeg_m
    have hrel_b0_x : RelC R
        ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) m1 b0_c := by
      have hrel_aux : ∀ (k : ℕ) (hk : m0 + 1 = k) (c : singularChain R M_sp k),
          bd R m0 (hk ▸ c) ∈
            ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
              ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) m0 →
          RelC R ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) k c := by
        intro k hk c hc; subst hk; exact (rel_succ _ _ _).mpr hc
      refine hrel_aux m1 hm01' b0_c ?_
      have hsub : K2_M ⊆ ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) := by
        intro z hz hmem; rw [Set.mem_singleton_iff.mp hmem] at hz; exact hx_N0 (Or.inl (Or.inl (Or.inr hz)))
      have hsum : bd R m0 (hm01' ▸ b0_c) + SmallChains.push R m0 i0 a0_c ∈
          ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) m0 :=
        GA.Impl.ReliefStalk.supp_mono hsub _ hK2_mem
      have hi0_supp : SmallChains.push R m0 i0 a0_c ∈
          ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) m0 := by
        have hmaps_i : Set.MapsTo i0 (Set.univ : Set A_sp)
            ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) := by
          intro z _ hmem
          have h1 : z.1.val = x_int := congrArg Prod.fst (Set.mem_singleton_iff.mp hmem)
          exact hx_not_bd (h1 ▸ z.1.property)
        exact push_supp i0 hmaps_i
          (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.supp_univ_mem m0 a0_c)
      simpa using Submodule.sub_mem _ hsum hi0_supp
    have hpm_eq : (eqToHom (congrArg (fun k => (HA.singularPair R
        ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)).homology k)
        hdeg_m')).hom
        (pm (R := R) ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp)
          ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
          f0 hmaps m1 (cl R ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp) m1 b0_c)) =
      cl R ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
        m1s (SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c)) := by
      have aux : ∀ (k : ℕ) (hk : m1 = k) (hm_k : Set.MapsTo f0
          ({(x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M_sp)
          ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)),
          (eqToHom (congrArg (fun j => (HA.singularPair R
            ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)).homology j)
            hk)).hom
            (pm (R := R) _ _ f0 hm_k m1 (cl R _ m1 b0_c)) =
          cl R _ k (SmallChains.push R k f0 (hk ▸ b0_c)) := by
        intro k hk hm_k; subst hk
        simpa using (pm_cl f0 hm_k hrel_b0_x).2
      exact aux m1s hdeg_m' hmaps
    rw [hpm_eq]
    have hrel_fb : RelC R
        ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
        m1s (SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c)) := by
      have aux : ∀ (k : ℕ) (hk : m1 = k),
          RelC R ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
            k (SmallChains.push R k f0 (hk ▸ b0_c)) := by
        intro k hk; subst hk
        exact (pm_cl f0 hmaps hrel_b0_x).1
      exact aux m1s hdeg_m'
    symm
    rw [← sub_eq_zero]
    have hneg : RelC R
        ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
        m1s (-(SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c))) := by
      simpa [neg_one_smul] using rel_smul (-1 : R) hrel_fb
    have hdiff_rel : RelC R
        ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp)
        m1s (a1_c - SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c)) := by
      rw [sub_eq_add_neg]; exact rel_add hrel_a1_x hneg
    have hdiff_cl :
        cl R ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s a1_c -
        cl R ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s
          (SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c)) =
        cl R ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s
          (a1_c - SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, cl_add hrel_a1_x hneg]
      congr 1
      simpa [neg_one_smul] using (cl_smul (-1 : R) hrel_fb).symm
    rw [hdiff_cl, cl_eq_zero_iff hdiff_rel]
    refine ⟨ξ_c, ?_⟩
    have hr_supp : SmallChains.push R m1s (strataSliceSpaceIncl SA hv t1 D_exc I) r_c ∈
        ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
          ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s := by
      have hmaps_r : Set.MapsTo (strataSliceSpaceIncl SA hv t1 D_exc I) Set.univ
          ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) := by
        intro z _ hmem
        have h1 : z.val.1 = faceIncl SA hv t0 t1 ht01 I x_int :=
          congrArg Prod.fst (Set.mem_singleton_iff.mp hmem)
        have hlv_eq : SA.chartLevel I x_int.val.val = t0 := by
          have hle : SA.chartLevel I x_int.val.val ≤ t0 := x_int.val.property
          have hnl : ¬ SA.chartLevel I x_int.val.val < t0 := fun h => hx_not_bd h
          exact eq_of_le_of_not_lt hle hnl
        have hmemD : SA.chartLevel I z.val.1.val.val.val ∈ D_exc := z.property
        have hval_eq : z.val.1.val.val.val = x_int.val.val := congrArg (fun q => q.val.val.val) h1
        rw [hval_eq, hlv_eq] at hmemD
        exact hD_ne hmemD
      exact push_supp _ hmaps_r
        (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.supp_univ_mem m1s r_c)
    have hsub4 : K4_Y ⊆ ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) := by
      intro z hz hmem; rw [Set.mem_singleton_iff.mp hmem] at hz; exact hx_not_K4 hz
    have he4_x : e4 ∈
        ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
          ({(faceIncl SA hv t0 t1 ht01 I x_int, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y_sp) m1s :=
      GA.Impl.ReliefStalk.supp_mono hsub4 _ hK4_mem
    have hsum_eq : a1_c - SmallChains.push R m1s f0 (hdeg_m' ▸ b0_c) - bd R m1s ξ_c =
        e4 + SmallChains.push R m1s (strataSliceSpaceIncl SA hv t1 D_exc I) r_c := by
      dsimp only [e4]; abel
    rw [hsum_eq]
    exact Submodule.add_mem _ he4_x hr_supp

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ChainRelief

end
