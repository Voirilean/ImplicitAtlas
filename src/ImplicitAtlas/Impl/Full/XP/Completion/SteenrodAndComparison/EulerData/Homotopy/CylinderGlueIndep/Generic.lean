import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Frames
import ImplicitAtlas.Specs.Full.SA.ThomEuler

/-! The gluing comparison of two framing relations, for an arbitrary atlas. -/

noncomputable section
open CategoryTheory TopologicalSpace Set
open scoped TensorProduct Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointCrossLocalIso)

/-- The generator of the interval direction. -/
def lineGen (R : Type) [CommRing R] : HA.pointH R (0 : VFC.Rn 1) 1 :=
  HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)

/-- Crossing with the generator of the interval direction is injective. -/
theorem cross_line_cancel (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R) (n : ℕ)
    (a b : HA.pointH R (0 : VFC.Rn n) n)
    (h : HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (a ⊗ₜ[R] lineGen R) =
      HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1 (b ⊗ₜ[R] lineGen R)) : a = b := by
  have crossN : Function.Bijective (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1) :=
    pointCrossLocalIso R l _ _ _ _ (PartialHomeomorph.refl (VFC.Rn n))
      (PartialHomeomorph.refl (VFC.Rn 1)) trivial trivial
  have h7 := crossN.1 h
  have hg1 : Function.Bijective (fun c : R => c • lineGen R) := by
    have k : ∀ {M N : ModuleCat.{0} R} (e : M = N) (m : M),
        Function.Bijective (fun c : R => c • m) →
          Function.Bijective (fun c : R => c • HA.relCast R e m) := by
      intro M N e m hm
      subst e
      exact hm
    exact k _ _ (standardGenerator_bijective R 1)
  obtain ⟨g, hg⟩ : ∃ g : HA.pointH R (0 : VFC.Rn 1) 1, g = lineGen R := ⟨_, rfl⟩
  rw [← hg] at h7 hg1
  let eg : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ g) hg1
  have heg : eg.symm g = 1 := by
    apply eg.injective
    rw [eg.apply_symm_apply]
    exact (one_smul R g).symm
  have h8 := congrArg (fun t => (TensorProduct.rid R _)
    (TensorProduct.map (LinearMap.id) eg.symm.toLinearMap t)) h7
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, heg,
    TensorProduct.rid_tmul, one_smul] at h8
  exact h8

variable {R : Type} [CommRing R] {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)

attribute [local irreducible] FrameRel lineGen

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- Two framing relations for local product charts which are compatible over `I ⊆ J` give framings
which correspond under `ψ_{IJ}`. -/
theorem glue_transfer (u : GA.NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J) (pJI : GA.Foot A.transitions I J z.val y.val)
    (NM : GA.NormalModel A I J y z) (hyI : y.val ∉ A.charts.bd I) (hyJ : z.val ∉ A.charts.bd J)
    (r n : ℕ) (hrq : r + GA.regDim A I = n + 1 + GA.dimE A.lab I)
    (hE : Module.finrank ℝ (GA.E A.lab J) = GA.dimE A.lab J)
    (MI : Opens (VFC.Rn r × A.Regular I)) (MJ : Opens (VFC.Rn r × A.Regular J))
    (hyM : ((0 : VFC.Rn r), y) ∈ MI) (hzM : ((0 : VFC.Rn r), z) ∈ MJ)
    (χI : C(MI, (VFC.Rn n × VFC.Rn 1) × GA.E A.lab I))
    (χJ : C(MJ, (VFC.Rn n × VFC.Rn 1) × GA.E A.lab J))
    (hχIinj : Function.Injective χI) (hχJinj : Function.Injective χJ)
    (hχI0 : χI ⟨(0, y), hyM⟩ = (0, 0)) (hχJ0 : χJ ⟨(0, z), hzM⟩ = (0, 0))
    (hnrm : ∀ w : MJ, (GA.NormalProduct.coordinates A.lab h (χJ w).2).2 =
      GA.added A.charts I J w.val.2.val)
    (hsl : ∀ (w : MI) (w' : MJ), w'.val.1 = w.val.1 →
      GA.added A.charts I J w'.val.2.val = 0 →
      GA.Foot A.transitions I J w'.val.2.val w.val.2.val →
      χJ w' = ((χI w).1, (GA.NormalProduct.coordinates A.lab h).symm ((χI w).2, 0)))
    (s : HA.pointH R (0 : VFC.Rn r) r)
    (aI : (GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) → HA.pointH R (0 : VFC.Rn n) n)
    (aJ : (GA.ObsLine A.lab J R →ₗ[R] GA.chartLine A J z R) → HA.pointH R (0 : VFC.Rn n) n)
    (hI : FrameRel A u.leibniz I y hyI r (n + 1) MI hyM χI s
      (fun g => HA.pointCross R u.leibniz (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (aI g ⊗ₜ[R] lineGen R)))
    (hJ : FrameRel A u.leibniz J z hyJ r (n + 1) MJ hzM χJ s
      (fun g => HA.pointCross R u.leibniz (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (aJ g ⊗ₜ[R] lineGen R)))
    (f : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) :
    aJ (GA.normalExtension A R u I J h y z pJI NM f) = aI f := by
  classical
  have hnormal : ∀ (w : MJ) (v : A.Regular I) (b : GA.E A.lab (J \ I)),
      (v, b) ∈ NM.chart.target → w.val.2 = NM.chart.symm (v, b) →
      (GA.NormalProduct.coordinates A.lab h (χJ w).2).2 = b := by
    intro w v b hvb hw
    have hsrc : w.val.2 ∈ NM.chart.source := hw ▸ NM.chart.map_target hvb
    have hch : NM.chart w.val.2 = (v, b) := by rw [hw, NM.chart.right_inv hvb]
    have hn := NM.normal w.val.2 hsrc
    rw [hch] at hn
    exact (hnrm w).trans hn.symm
  have hslice : ∀ (w : MI) (w' : MJ), w'.val.1 = w.val.1 →
      (w.val.2, (0 : GA.E A.lab (J \ I))) ∈ NM.chart.target →
      w'.val.2 = NM.chart.symm (w.val.2, 0) →
      χJ w' = ((χI w).1, (GA.NormalProduct.coordinates A.lab h).symm ((χI w).2, 0)) := by
    intro w w' hv' hvb hw
    have hsrc : w'.val.2 ∈ NM.chart.source := hw ▸ NM.chart.map_target hvb
    have hch : NM.chart w'.val.2 = (w.val.2, 0) := by rw [hw, NM.chart.right_inv hvb]
    have hn := NM.normal w'.val.2 hsrc
    rw [hch] at hn
    have hez : w'.val.2.val ∈ GA.extraZero A.charts I J := by
      intro a ha
      exact (congrFun hn ⟨a.val, Finset.mem_sdiff.2 ⟨a.property, ha⟩⟩).symm
    have hft := NM.slice w'.val.2 hsrc hez
    rw [hch] at hft
    exact hsl w w' hv' hn.symm hft
  obtain ⟨LQ⟩ : Nonempty ((VFC.Rn n × VFC.Rn 1) ≃ₜ VFC.Rn (n + 1)) := by
    have hfr : Module.finrank ℝ (VFC.Rn n × VFC.Rn 1) = Module.finrank ℝ (VFC.Rn (n + 1)) := by
      simp [VFC.Rn]
    exact ⟨(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) hfr).toHomeomorph⟩
  exact cross_line_cancel R u.leibniz n _ _
    (transfer_frames A u I J h y z pJI NM hyI hyJ r (n + 1) LQ hrq hE MI MJ hyM hzM χI χJ
      hχIinj hχJinj hχI0 hχJ0 hnormal hslice s _ _ hI hJ f)

/-- A partial homeomorphism applied to the first coordinate of an injective map. -/
theorem chart_first {M A O V : Type*} [TopologicalSpace M] [TopologicalSpace A]
    [TopologicalSpace O] [TopologicalSpace V] (c : PartialHomeomorph A V) (ψ : C(M, A × O))
    (hψ : Function.Injective ψ) (hs : ∀ w, (ψ w).1 ∈ c.source) :
    ∃ χ : C(M, V × O), (∀ w, χ w = (c (ψ w).1, (ψ w).2)) ∧ Function.Injective χ := by
  refine ⟨⟨fun w => (c (ψ w).1, (ψ w).2),
    (c.continuousOn.comp_continuous (continuous_fst.comp ψ.continuous) hs).prod_mk
      (continuous_snd.comp ψ.continuous)⟩, fun _ => rfl, fun w w' e => ?_⟩
  have e' : (c (ψ w).1, (ψ w).2) = (c (ψ w').1, (ψ w').2) := e
  obtain ⟨h1, h2⟩ := Prod.mk.inj e'
  exact hψ (Prod.ext (c.injOn (hs w) (hs w') h1) h2)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

end
