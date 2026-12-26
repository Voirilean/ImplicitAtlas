import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift

/-!
Pardon, arXiv:1309.2370v6, Proposition 4.4.2: purity of the boundary virtual cochains
`C^•_vir(∂X)`.

The boundary cochains are a homotopy colimit of the boundary partial complexes, each of which is
a natural retract of the chains of a support family, so they satisfy homotopy descent.  Lower
vanishing and the vanishing of the stalks away from degree zero follow from the long exact
sequence of the cone `virtualAbs ≅ cone(virtualBoundary → virtualRel)`.
-/

noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory TopologicalSpace ImplicitAtlas.Full ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA.PartialPurity

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The boundary partial complexes as a diagram of complexes of `K`-presheaves. -/
def bdK : KDiagram R X (Finset ι) where
  obj I J _ := VA.boundaryK A R I J
  map e e' a b :=
    { app := fun K => (VA.bdDiagram A R h K).map e e' a b
      naturality := fun K L hKL => ((VA.bdDiagramRes A R h K L hKL).naturality e e' a b).symm }
  map_id K _ _ e := (VA.bdDiagram A R h K).map_id e
  map_comp K _ _ _ _ _ _ e e' e'' a b c f := (VA.bdDiagram A R h K).map_comp e e' e'' a b c f

/-- A boundary partial complex satisfies homotopy descent: it is a natural retract (averaging
over the finite group) of the chains of a support family. -/
theorem homK_boundaryK (hU : GA.UnitsAt A.lab R) (I J : Finset ι) (hIJ : I ⊆ J) :
    homK (VA.boundaryK A R I J) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A R hU
  let m : ℤ := d + (GA.dimE A.lab Finset.univ : ℤ)
  have hmulb : ∀ (K : KSet X) (g h : GA.Gamma A.lab Finset.univ),
      VA.boundaryChainAct A R I J K (g * h) =
        VA.boundaryChainAct A R I J K h ≫ VA.boundaryChainAct A R I J K g :=
    fun K g h => VA.boundaryChainAct_mul A R I J K g h
  let h1 : KRetract (VA.boundaryK A R I J)
      (supportPairK R m (famN A I J (VA.boundaryPart A I J))) :=
    { i :=
        { app := fun K => (regradeFunctor R m).map (fixedIncl R A.lab Finset.univ _
            (VA.boundaryChainAct A R I J K) θ)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedIncl_naturality R A.lab Finset.univ _
              (VA.boundaryChainAct A R I J K) _ (VA.boundaryChainAct A R I J L)
              (VA.boundaryRawRestrict A R I J K L h) θ
              (VA.boundaryRawRestrict_equivariant A R I J K L h)) }
      r :=
        { app := fun K => (regradeFunctor R m).map (fixedAvg R A.lab Finset.univ _
            (VA.boundaryChainAct A R I J K) θ (hmulb K) hu)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedAvg_naturality R A.lab Finset.univ _
              (VA.boundaryChainAct A R I J K) _ (VA.boundaryChainAct A R I J L)
              (VA.boundaryRawRestrict A R I J K L h) θ (hmulb K) hu
              (VA.boundaryRawRestrict_equivariant A R I J K L h) (hmulb L)).symm }
      ri := fun K =>
        ((regradeFunctor R m).map_comp _ _).symm.trans ((congrArg (regradeFunctor R m).map
          (fixedIncl_avg R A.lab Finset.univ _ (VA.boundaryChainAct A R I J K) θ (hmulb K) hu)).trans
            ((regradeFunctor R m).map_id _)) }
  have hN := homK_N A I J R m (VA.boundaryPart A I J)
  exact ⟨fun q => h1.acyclic _ (hN.1) q, h1.mv hN.2.1, h1.compact hN.2.2⟩

theorem homK_virtualBd : homK (VA.virtualBd A R h) := by
  obtain ⟨n, P, hP⟩ := ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration R X
    (Finset ι) (bdK A R h)
  have e : totalKDiagram (bdK A R h) = VA.virtualBd A R h := rfl
  rw [← e]
  refine (ImplicitAtlas.Full.XP.descent_proved (R := R) (X := X)).2.2.1 P (fun j => ?_)
  obtain ⟨p, σ, hσ⟩ := hP j
  rw [hσ]
  exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X _ _
    (homK_boundaryK A R h _ _ (σ.monotone (Fin.zero_le _)))

theorem homK_virtualBoundary : homK (VA.virtualBoundary A R h) :=
  ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X _ _ (homK_virtualBd A R h)

/-- The long exact sequence of the cone on one compactum: `H^q_vir(∂X)` vanishes when
`H^q_vir(X)` does and the map `H^{q+1}_vir(X rel ∂) → H^{q+1}_vir(X)` is injective. -/
theorem bd_vanish (φ : VA.VirtualCone A R h) (K : KSet X) (q : ℤ)
    (hG : Subsingleton (((VA.virtualAbs A R h).obj K).homology q))
    (hF : ∀ r : ((VA.virtualRel A R h).obj K).homology (q + 1),
      HomologicalComplex.homologyMap ((VA.virtualIncl A R h).app K) (q + 1) r = 0 → r = 0) :
    Subsingleton (((VA.virtualBoundary A R h).obj K).homology q) := by
  suffices ∀ y : ((VA.virtualBoundary A R h).obj K).homology q, y = 0 from
    ⟨fun a b => (this a).trans (this b).symm⟩
  intro y
  obtain ⟨x, rfl⟩ := π_surjective (C := (VA.virtualBoundary A R h).obj K) q y
  set x' : ((VA.virtualBd A R h).obj K).X (q + 1) :=
    ((VA.virtualBoundary A R h).obj K).iCycles q x with hx'
  have hd : ((VA.virtualBd A R h).obj K).d (q + 1) (q + 1 + 1) x' = 0 := by
    have h0 := d_iCycles_apply (C := (VA.virtualBoundary A R h).obj K) q (q + 1) x
    exact neg_eq_zero.1 ((sdiff (A := (VA.virtualBd A R h).obj K) q x').symm.trans h0)
  have hr : ((VA.virtualRel A R h).obj K).d (q + 1) (q + 1 + 1)
      (((VA.virtualBoundaryArrow A R h).app K).f (q + 1) x') = 0 := by
    rw [u_d, hd, map_zero]
  obtain ⟨r, hr'⟩ := exists_cycle (C := (VA.virtualRel A R h).obj K) (q + 1) (q + 1 + 1) rfl _ hr
  have h1 : HomologicalComplex.homologyMap ((VA.virtualIncl A R h).app K) (q + 1)
      (((VA.virtualRel A R h).obj K).homologyπ (q + 1) r) = 0 :=
    (cone_exact_incl ((VA.virtualBoundaryArrow A R h).app K) (φ.iso K)
      ((VA.virtualIncl A R h).app K) (φ.incl K) q _).2 ⟨x, x', r, HEq.rfl, hr', rfl⟩
  obtain ⟨z, hz⟩ := (cone_exact_boundary ((VA.virtualBoundaryArrow A R h).app K) (φ.iso K)
    q x x' r HEq.rfl hr').1 (hF _ h1)
  have hz0 : z = 0 := hG.elim _ _
  rw [hz0, map_zero] at hz
  exact hz.symm

/-- The boundary virtual cochains are a pure homotopy `K`-sheaf (Proposition 4.4.2). -/
theorem pure_virtualBoundary (φ : VA.VirtualCone A R h)
    (habs : pureK (VA.virtualAbs A R h)) (hrel : pureK (VA.virtualRel A R h))
    (hinj : ∀ x : X, Function.Injective (HomologicalComplex.homologyMap
      ((VA.virtualIncl A R h).app ⟨{x}, isCompact_singleton⟩) 0)) :
    pureK (VA.virtualBoundary A R h) := by
  refine ⟨homK_virtualBoundary A R h, fun x q hq => ?_, fun x => ?_⟩
  · refine bd_vanish A R h φ ⟨{x}, isCompact_singleton⟩ q (habs.2.1 x q hq) (fun r hr => ?_)
    by_cases h1 : q + 1 = 0
    · have hinj' : Function.Injective (HomologicalComplex.homologyMap
          ((VA.virtualIncl A R h).app ⟨{x}, isCompact_singleton⟩) (q + 1)) := by
        rw [h1]
        exact hinj x
      exact hinj' (hr.trans (map_zero _).symm)
    · exact (hrel.2.1 x (q + 1) h1).elim _ _
  · obtain ⟨U1, N1, hU1, hx1, hv1⟩ := hrel.2.2 x
    obtain ⟨U2, N2, hU2, hx2, hv2⟩ := habs.2.2 x
    refine ⟨U1 ∩ U2, min (N1 - 1) N2, hU1.inter hU2, ⟨hx1, hx2⟩, fun K hK i hi => ?_⟩
    refine bd_vanish A R h φ K i (hv2 K (hK.trans Set.inter_subset_right) i
      (hi.trans (min_le_right _ _))) (fun r _ => ?_)
    have := min_le_left (N1 - 1) N2
    exact (hv1 K (hK.trans Set.inter_subset_left) (i + 1) (by omega)).elim _ _

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect
end
