import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Side

/-! The canonical frames at interior points of the cylinder are compatible with `ψ_{IJ}`. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Set Filter
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointCrossLocalIso)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply rankOne_normed)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO resO_glueO nrmO_glueO glueO_res_nrm)

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

local instance : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
  VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))

local instance : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
    (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
  ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
    (cylProj 𝓘(ℝ, VFC.Rn n))

attribute [local irreducible] cylEq cylChart famEq IsFrame FrameRel lineGen

set_option maxHeartbeats 3000000 in
/-- The canonical frames at interior points are compatible with `ψ_{IJ}`. -/
theorem frame_compatible (u : GA.NormalProductLaws (boundaryAtlas S φ hv) R) (I J : Finset ι)
    (h : I ⊆ J) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
    (z : (boundaryAtlas S φ hv).Regular J)
    (pI : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
    (pJ : GA.Foot (boundaryAtlas S φ hv).transitions ∅ J z.val ((boundaryAtlas S φ hv).base x))
    (pJI : GA.Foot (boundaryAtlas S φ hv).transitions I J z.val y.val)
    (NM : GA.NormalModel (boundaryAtlas S φ hv) I J y z)
    (hyI : y.val ∉ (boundaryAtlas S φ hv).charts.bd I)
    (hyJ : z.val ∉ (boundaryAtlas S φ hv).charts.bd J)
    (KI : (GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R]
        GA.chartLine (boundaryAtlas S φ hv) I y R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))
    (KJ : (GA.ObsLine (boundaryAtlas S φ hv).lab J R →ₗ[R]
        GA.chartLine (boundaryAtlas S φ hv) J z R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))
    (hKI : IsFrame S φ hv u.leibniz I x y pI hyI KI)
    (hKJ : IsFrame S φ hv u.leibniz J x z pJ hyJ KJ)
    (f : GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R]
      GA.chartLine (boundaryAtlas S φ hv) I y R) :
    KJ (GA.normalExtension (boundaryAtlas S φ hv) R u I J h y z pJI NM f) = KI f := by
  classical
  have yv := foot_point S φ hv I x y pI
  have zv := foot_point S φ hv J x z pJ
  obtain ⟨ht0, ht1⟩ := interior_time S φ hv I x y pI hyI
  obtain ⟨⟨MI, hyM, ψI, MJ, hzM, ψJ, ⟨hψI, h0I, hbI, heqI⟩, ⟨hψJ, h0J, hbJ, heqJ⟩, hnrm, hsl⟩⟩ :=
    cyl_products S φ I J h x.val ht0 ht1 y z yv zv ((boundaryAtlas S φ hv).reg_open I)
      ((boundaryAtlas S φ hv).reg_open J)
  obtain ⟨χI, hχI, hχIinj, hχI0, relI⟩ := frame_side S φ hv u.leibniz I x y hyI pI KI hKI MI hyM
    ψI ⟨hψI, h0I, hbI, heqI⟩ yv
  obtain ⟨χJ, hχJ, hχJinj, hχJ0, relJ⟩ := frame_side S φ hv u.leibniz J x z hyJ pJ KJ hKJ MJ hzM
    ψJ ⟨hψJ, h0J, hbJ, heqJ⟩ zv
  have hnrm' : ∀ w : MJ, (GA.NormalProduct.coordinates (boundaryAtlas S φ hv).lab h (χJ w).2).2 =
      GA.added (boundaryAtlas S φ hv).charts I J w.val.2.val := fun w => by
    rw [hχJ]
    exact hnrm w
  have hsl' : ∀ (w : MI) (w' : MJ), w'.val.1 = w.val.1 →
      GA.added (boundaryAtlas S φ hv).charts I J w'.val.2.val = 0 →
      GA.Foot (boundaryAtlas S φ hv).transitions I J w'.val.2.val w.val.2.val →
      χJ w' = ((χI w).1,
        (GA.NormalProduct.coordinates (boundaryAtlas S φ hv).lab h).symm ((χI w).2, 0)) := by
    intro w w' hv' h0 hft
    have hfoot := (Atlas.foot_iff S φ I J w'.val.2.val w.val.2.val).1 hft
    obtain ⟨_, _, hf3⟩ := hfoot
    have h1 : w.val.2.val.val.1 = w'.val.2.val.val.1 := congrArg Prod.fst hf3
    have hf4 : w.val.2.val.val.2 = obsRestrict h w'.val.2.val.val.2 := congrArg Prod.snd hf3
    obtain ⟨e1, e2⟩ := hsl w w' hv' h1 (funext fun a => (congrFun hf4 a).symm) h0
    have hcs : ∀ v : GA.E (boundaryAtlas S φ hv).lab I ×
          GA.E (boundaryAtlas S φ hv).lab (J \ I),
        (GA.NormalProduct.coordinates (boundaryAtlas S φ hv).lab h).symm v =
          glueO (k := famDim φ) I J v := fun v => by
      apply (GA.NormalProduct.coordinates (boundaryAtlas S φ hv).lab h).injective
      rw [(GA.NormalProduct.coordinates (boundaryAtlas S φ hv).lab h).apply_symm_apply]
      exact (Prod.ext (resO_glueO h v) (nrmO_glueO I J v)).symm
    rw [hχJ, hχI, hcs]
    exact Prod.ext (congrArg (cylChart (n := n) x.val) e1) e2
  let τ := (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ
    x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1)
  refine LinearMap.ext fun ε => ?_
  apply (orientPoint R n τ).injective
  exact glue_transfer (boundaryAtlas S φ hv) u I J h y z pJI NM hyI hyJ r n
    (reg_add_rank S φ hv I y) (finrank_obs S φ hv J) MI MJ hyM hzM χI χJ hχIinj hχJinj hχI0 hχJ0
    hnrm' hsl' _ (fun g => orientPoint R n τ (KI g ε)) (fun g => orientPoint R n τ (KJ g ε))
    (relI ε) (relJ ε) f

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

end
