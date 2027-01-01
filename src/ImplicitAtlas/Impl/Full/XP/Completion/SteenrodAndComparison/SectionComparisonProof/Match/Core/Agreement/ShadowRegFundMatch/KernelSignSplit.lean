import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic

/-! # Kernel-sign computation for split linearizations -/

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

/-- Explicit `kernelSign` computation for the split derivative `M : Rn n ≃L[ℝ] Rn r × Rn d`. -/
theorem kernelSign_of_split {n r d : ℕ} (hdr : d + r = n)
    (F' : VFC.Rn n →L[ℝ] VFC.Rn r) (M : VFC.Rn n ≃L[ℝ] (VFC.Rn r × VFC.Rn d))
    (hM1 : ∀ z, (M z).1 = F' z)
    (o : Orientation ℝ (VFC.Rn n) (Fin n)) (e : Orientation ℝ (VFC.Rn r) (Fin r)) :
    let L : VFC.Rn n ≃L[ℝ] VFC.Rn n := M.trans (linearBlocks r d hdr).symm
    let A : VFC.Rn d →L[ℝ] VFC.Rn n :=
      M.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (VFC.Rn r) (VFC.Rn d))
    VFC.kernelSign (m := n) F' A o e
      (Frame.detSign L *
        VFC.frameSign (EuclideanSpace.basisFun (Fin r) ℝ).toBasis e *
        VFC.frameSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis o) := by
  intro L A
  have hA_inj : Function.Injective A := fun u v huv => congrArg Prod.snd (M.symm.injective huv)
  have hA_range : LinearMap.range A.toLinearMap = LinearMap.ker F'.toLinearMap := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨u, rfl⟩; change F' (M.symm (0, u)) = 0; rw [← hM1, M.apply_symm_apply]
    · intro hv; refine ⟨(M v).2, ?_⟩; change M.symm (0, (M v).2) = v
      have h0 : (M v).1 = 0 := (hM1 v).trans hv
      have hp : ((0 : VFC.Rn r), (M v).2) = M v := Prod.ext h0.symm rfl
      exact (congrArg M.symm hp).trans (M.symm_apply_apply v)
  refine ⟨hA_inj, hA_range, hdr, (EuclideanSpace.basisFun (Fin r) ℝ).toBasis,
    fun j => M.symm (EuclideanSpace.single j 1, 0),
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map L.symm.toLinearEquiv, ?_, ?_, ?_⟩
  · intro j; rw [← hM1, M.apply_symm_apply]
    ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  · intro i
    have hcast : ∀ (k : Fin (d + r)),
        linearBlocks r d hdr (EuclideanSpace.single (Fin.cast hdr k) (1 : ℝ)) =
          Fin.addCases (m := d) (n := r)
            (fun j => (0, EuclideanSpace.single j (1 : ℝ)))
            (fun j => (EuclideanSpace.single j (1 : ℝ), 0)) k := by
      intro k; subst hdr
      refine k.addCases (fun j => ?_) (fun j => ?_)
      · rw [Fin.addCases_left]
        refine Prod.ext (PiLp.ext fun t => ?_) (PiLp.ext fun t => ?_)
        · rw [linearBlocks_first]
          change (EuclideanSpace.single (Fin.castAdd r j) (1 : ℝ)) (Fin.natAdd d t) = 0
          rw [EuclideanSpace.single_apply, if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
        · rw [linearBlocks_second]
          change (EuclideanSpace.single (Fin.castAdd r j) (1 : ℝ)) (Fin.castAdd r t) =
            (EuclideanSpace.single j (1 : ℝ)) t
          simp [EuclideanSpace.single_apply, Fin.ext_iff]
      · rw [Fin.addCases_right]
        refine Prod.ext (PiLp.ext fun t => ?_) (PiLp.ext fun t => ?_)
        · rw [linearBlocks_first]
          change (EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.natAdd d t) =
            (EuclideanSpace.single j (1 : ℝ)) t
          simp [EuclideanSpace.single_apply, Fin.ext_iff]
        · rw [linearBlocks_second]
          change (EuclideanSpace.single (Fin.natAdd d j) (1 : ℝ)) (Fin.castAdd r t) = 0
          rw [EuclideanSpace.single_apply, if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
    rw [Basis.map_apply]
    have hb : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Fin.cast hdr i) =
        EuclideanSpace.single (Fin.cast hdr i) (1 : ℝ) := by
      ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
    rw [hb]
    change M.symm (linearBlocks r d hdr (EuclideanSpace.single (Fin.cast hdr i) (1 : ℝ))) = _
    rw [hcast i]
    refine i.addCases (fun j => ?_) (fun j => ?_)
    · rw [Fin.addCases_left, Fin.append_left]; rfl
    · rw [Fin.addCases_right, Fin.append_right]
  · have hfs : VFC.frameSign ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map L.symm.toLinearEquiv) o =
        VFC.frameSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis o * Frame.detSign L := by
      rw [← Frame.frameSign_mapL n L o]
      unfold VFC.frameSign
      have hiff : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map L.symm.toLinearEquiv).orientation = o ↔
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation =
            Orientation.map (Fin n) L.toLinearEquiv o := by
        rw [Basis.orientation_map]
        constructor
        · intro h; rw [← h, Frame.orientation_map_trans]
          have : L.symm.toLinearEquiv.trans L.toLinearEquiv = LinearEquiv.refl ℝ (VFC.Rn n) := by ext v; simp
          rw [this]; simp [Orientation.map_refl]
        · intro h; rw [h, Frame.orientation_map_trans]
          have : L.toLinearEquiv.trans L.symm.toLinearEquiv = LinearEquiv.refl ℝ (VFC.Rn n) := by ext v; simp
          rw [this]; simp [Orientation.map_refl]
      by_cases h : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation =
          Orientation.map (Fin n) L.toLinearEquiv o
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    rw [hfs]; ring

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
