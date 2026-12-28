import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Transfer
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-! Two framing relations in compatible local product charts differ exactly by `ψ_{IJ}`, for an
arbitrary atlas. -/

noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped TensorProduct Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_bijective mapsTo_punctured
  pointCrossLocalIso)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply rankOne_normed)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (transfer_class)

variable {R : Type} [CommRing R] {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)

/-- The framing relation of a chart `χ` of a local product structure at a regular point. -/
def FrameRel (l : HA.RelativeShuffleLeibniz R) (I : Finset ι) (y : A.Regular I)
    (hy : y.val ∉ A.charts.bd I) (r q : ℕ) {Q : Type} [TopologicalSpace Q] [Zero Q]
    (M : Opens (VFC.Rn r × A.Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (χ : C(M, Q × GA.E A.lab I)) (s : HA.pointH R (0 : VFC.Rn r) r)
    (t : (GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) → HA.pointH R (0 : Q) q) : Prop :=
  ∀ (ιM : C(M, VFC.Rn r × A.Regular I)) (_hι : ∀ m : M, ιM m = m.val)
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : Q), (0 : GA.E A.lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim A I = k) (h2 : q + GA.dimE A.lab I = k)
    (f : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) (w : GA.ObsLine A.lab I R)
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim A I)
          (s ⊗ₜ[R] (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (f w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : Q), (0 : GA.E A.lab I)) k χ hchart a =
      HA.relCast R (congrArg (HA.pointH R ((0 : Q), (0 : GA.E A.lab I))) h2)
        (HA.pointCross R l (0 : Q) (0 : GA.E A.lab I) q (GA.dimE A.lab I) (t f ⊗ₜ[R] w))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- Framing relations in compatible product charts give classes matching under `ψ_{IJ}`. -/
theorem transfer_frames (u : GA.NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (pJI : GA.Foot A.transitions I J z.val y.val)
    (NM : GA.NormalModel A I J y z) (hyI : y.val ∉ A.charts.bd I) (hyJ : z.val ∉ A.charts.bd J)
    (r q : ℕ) {Q : Type} [AddCommGroup Q] [Module ℝ Q] [TopologicalSpace Q] [ContinuousAdd Q]
    [ContinuousSMul ℝ Q] [T2Space Q] (LQ : Q ≃ₜ VFC.Rn q)
    (hrq : r + GA.regDim A I = q + GA.dimE A.lab I)
    (hE : Module.finrank ℝ (GA.E A.lab J) = GA.dimE A.lab J)
    (MI : Opens (VFC.Rn r × A.Regular I)) (MJ : Opens (VFC.Rn r × A.Regular J))
    (hyM : ((0 : VFC.Rn r), y) ∈ MI) (hzM : ((0 : VFC.Rn r), z) ∈ MJ)
    (χI : C(MI, Q × GA.E A.lab I)) (χJ : C(MJ, Q × GA.E A.lab J))
    (hχIinj : Function.Injective χI) (hχJinj : Function.Injective χJ)
    (hχI0 : χI ⟨(0, y), hyM⟩ = (0, 0)) (hχJ0 : χJ ⟨(0, z), hzM⟩ = (0, 0))
    (hnormal : ∀ (w : MJ) (v : A.Regular I) (b : GA.E A.lab (J \ I)),
      (v, b) ∈ NM.chart.target → w.val.2 = NM.chart.symm (v, b) →
        (GA.NormalProduct.coordinates A.lab h (χJ w).2).2 = b)
    (hslice : ∀ (w : MI) (w' : MJ), w'.val.1 = w.val.1 →
      (w.val.2, (0 : GA.E A.lab (J \ I))) ∈ NM.chart.target →
      w'.val.2 = NM.chart.symm (w.val.2, 0) →
      χJ w' = ((χI w).1, (GA.NormalProduct.coordinates A.lab h).symm ((χI w).2, 0)))
    (s : HA.pointH R (0 : VFC.Rn r) r)
    (tI : (GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) → HA.pointH R (0 : Q) q)
    (tJ : (GA.ObsLine A.lab J R →ₗ[R] GA.chartLine A J z R) → HA.pointH R (0 : Q) q)
    (hI : FrameRel A u.leibniz I y hyI r q MI hyM χI s tI)
    (hJ : FrameRel A u.leibniz J z hyJ r q MJ hzM χJ s tJ)
    (f : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) :
    tJ (GA.normalExtension A R u I J h y z pJI NM f) = tI f := by
  classical
  let coords := GA.NormalProduct.coordinates A.lab h
  let mI : MI := ⟨((0 : VFC.Rn r), y), hyM⟩
  let mJ : MJ := ⟨((0 : VFC.Rn r), z), hzM⟩
  let ιI : C(MI, VFC.Rn r × A.Regular I) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιJ : C(MJ, VFC.Rn r × A.Regular J) := ⟨Subtype.val, continuous_subtype_val⟩
  have mιI := mapsTo_punctured ιI Subtype.val_injective mI ((0 : VFC.Rn r), y) rfl
  have mιJ := mapsTo_punctured ιJ Subtype.val_injective mJ ((0 : VFC.Rn r), z) rfl
  have mχI := mapsTo_punctured χI hχIinj mI (0, 0) hχI0
  have mχJ := mapsTo_punctured χJ hχJinj mJ (0, 0) hχJ0
  have hg : GA.regDim A J = GA.regDim A I + GA.dimE A.lab (J \ I) :=
    ImplicitAtlas.Full.GA.Impl.BoundaryExact.regDim_split A I J h y
  have hg' : GA.dimE A.lab J = GA.dimE A.lab I + GA.dimE A.lab (J \ I) :=
    GA.NormalProduct.sum_dim A.lab h
  have h1' : r + GA.regDim A J = r + GA.regDim A I + GA.dimE A.lab (J \ I) := by omega
  have h2' : q + GA.dimE A.lab J = r + GA.regDim A I + GA.dimE A.lab (J \ I) := by omega
  have key : ∀ (wI : GA.ObsLine A.lab I R) (wN : GA.ObsLine A.lab (J \ I) R),
      HA.pointCross R u.leibniz (0 : Q) (0 : GA.E A.lab J) q (GA.dimE A.lab J)
        (tJ (GA.normalExtension A R u I J h y z pJI NM f) ⊗ₜ[R]
          (GA.obsDecomposition A R u I J h).symm (wI ⊗ₜ[R] wN)) =
      HA.pointCross R u.leibniz (0 : Q) (0 : GA.E A.lab J) q (GA.dimE A.lab J)
        (tI f ⊗ₜ[R] (GA.obsDecomposition A R u I J h).symm (wI ⊗ₜ[R] wN)) := by
    intro wI wN
    let ph : HA.pointH R y (GA.regDim A I) :=
      (eqToHom (GA.chartLine_of_not_bd A I y hyI R)).hom (f wI)
    have hιIo : Topology.IsOpenEmbedding ιI := MI.2.isOpenEmbedding_subtypeVal
    obtain ⟨aI, haI⟩ := (pointMap_bijective R ιI hιIo mI ((0 : VFC.Rn r), y) rfl
      (r + GA.regDim A I) mιI).2
      (HA.pointCross R u.leibniz (0 : VFC.Rn r) y r (GA.regDim A I) (s ⊗ₜ[R] ph))
    have hχa := hI ιI (fun _ => rfl) mιI mχI (r + GA.regDim A I) rfl hrq.symm f wI aI haI
    obtain ⟨aJ, hJι, hJχ⟩ := transfer_class R u.leibniz u.excision (0 : VFC.Rn r) y z NM.chart
      NM.atSource NM.atPoint coords (GA.NormalProduct.coordinates_zero A.lab h)
      (fun _ _ => rfl) (fun _ _ => rfl) MI MJ hyM hzM χI χJ hχIinj hχI0 hnormal hslice ιI
      (fun _ => rfl) ιJ (fun _ => rfl) mιI mχI mιJ mχJ r q (GA.regDim A I) (GA.dimE A.lab I)
      (GA.dimE A.lab (J \ I)) (GA.regDim A J) (GA.dimE A.lab J) hg hg'
      (u.interior I J h y z pJI NM hyI) (u.obs I J h) hrq.symm h1' h2' aI s ph (tI f) wI wN haI
      hχa
    have hfJ' : (eqToHom (GA.chartLine_of_not_bd A J z hyJ R)).hom
        (GA.normalExtension A R u I J h y z pJI NM f
          ((GA.obsDecomposition A R u I J h).symm (wI ⊗ₜ[R] wN))) =
        (HA.pointTransport R u.excision NM.chart z NM.atSource (GA.regDim A J)).symm
          ((GA.NormalProduct.inverseCross R u.leibniz (NM.chart z) y 0 NM.atPoint
            (GA.regDim A J) (GA.regDim A I) (GA.dimE A.lab (J \ I)) hg
            (u.interior I J h y z pJI NM hyI)).symm (ph ⊗ₜ[R] wN)) := by
      have h3 : GA.normalExtension A R u I J h y z pJI NM f
          ((GA.obsDecomposition A R u I J h).symm (wI ⊗ₜ[R] wN)) =
          (GA.chartDecomposition A R u I J h y z pJI NM).symm (f wI ⊗ₜ[R] wN) := by
        show (GA.chartDecomposition A R u I J h y z pJI NM).symm
          ((TensorProduct.map f LinearMap.id)
            ((GA.obsDecomposition A R u I J h)
              ((GA.obsDecomposition A R u I J h).symm (wI ⊗ₜ[R] wN)))) = _
        rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [h3, ImplicitAtlas.Full.GA.Impl.BoundaryExact.chartDecomposition_symm_interior A R u
        I J h y z pJI NM hyI hyJ hg, ← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl]
      rfl
    have hχb := hJ ιJ (fun _ => rfl) mιJ mχJ
      (r + GA.regDim A I + GA.dimE A.lab (J \ I)) h1' h2'
      (GA.normalExtension A R u I J h y z pJI NM f)
      ((GA.obsDecomposition A R u I J h).symm (wI ⊗ₜ[R] wN)) aJ
      (by rw [hfJ', hJι, castH_apply])
    have h4 := hχb.symm.trans hJχ
    rw [← castH_apply] at h4
    exact (castH R _ h2').injective h4
  have all : ∀ w : GA.ObsLine A.lab J R,
      HA.pointCross R u.leibniz (0 : Q) (0 : GA.E A.lab J) q (GA.dimE A.lab J)
        (tJ (GA.normalExtension A R u I J h y z pJI NM f) ⊗ₜ[R] w) =
      HA.pointCross R u.leibniz (0 : Q) (0 : GA.E A.lab J) q (GA.dimE A.lab J)
        (tI f ⊗ₜ[R] w) := by
    intro w
    obtain ⟨t, rfl⟩ := (GA.obsDecomposition A R u I J h).symm.surjective w
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    | tmul wI wN => exact key wI wN
    | add a b ha hb =>
      rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, map_add, map_add, ha, hb]
  have LE : GA.E A.lab J ≃L[ℝ] VFC.Rn (GA.dimE A.lab J) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [hE]
      exact finrank_euclideanSpace_fin.symm)
  have crossB : Function.Bijective (HA.pointCross R u.leibniz (0 : Q) (0 : GA.E A.lab J) q
      (GA.dimE A.lab J)) :=
    pointCrossLocalIso R u.leibniz _ _ _ _ LQ.toPartialHomeomorph
      LE.toHomeomorph.toPartialHomeomorph trivial trivial
  obtain ⟨eO⟩ : CanonicalOrientation.Chart.RankOne R (GA.ObsLine A.lab J R) :=
    rankOne_normed R (GA.E A.lab J) _ hE 0
  have h5 := crossB.1 (all (eO 1))
  have h6 := congrArg (fun t => (TensorProduct.rid R _)
    (TensorProduct.map (LinearMap.id) eO.symm.toLinearMap t)) h5
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul] at h6
  exact h6

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep
end
