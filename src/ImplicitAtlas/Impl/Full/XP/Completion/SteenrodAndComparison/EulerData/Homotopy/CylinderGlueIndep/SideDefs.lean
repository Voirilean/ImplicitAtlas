import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.CylProducts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Generic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic

/-! The canonical frame relation at an interior point and basic facts about regular points. -/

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

set_option profiler true
set_option profiler.threshold 3000

local instance : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
  VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))

local instance : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
    (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
  ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
    (cylProj 𝓘(ℝ, VFC.Rn n))

attribute [local irreducible] cylEq cylChart famEq

/-- The defining relation of the canonical frame in one chart at an interior point. -/
def IsFrame (l : HA.RelativeShuffleLeibniz R) (I : Finset ι) (x : ↥(famZeros S))
    (y : (boundaryAtlas S φ hv).Regular I)
    (_p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val
      ((boundaryAtlas S φ hv).base x))
    (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I)
    (KK : (GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R]
        GA.chartLine (boundaryAtlas S φ hv) I y R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1))) : Prop :=
  ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (_hψ : Topology.IsOpenEmbedding ψ)
    (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = cylPoint S φ hv I m.val.2)
    (_hbase : ∀ m : M, (ψ m).1.1 ∈ e₀.baseSet ∧
      (ψ m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1.1
      (famEq S φ I (ψ m).1 (ψ m).2))).2 = m.val.1)
    (ιM : C(M, VFC.Rn r × (boundaryAtlas S φ hv).Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab I))
    (_hχ : ∀ m : M, χ m =
      ((chartAt (VFC.Rn n) x.val.1 (ψ m).1.1 - chartAt (VFC.Rn n) x.val.1 x.val.1,
          EuclideanSpace.single (0 : Fin 1) (((ψ m).1.2 : ℝ) - (x.val.2 : ℝ))), (ψ m).2))
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim (boundaryAtlas S φ hv) I = k)
    (h2 : n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I = k)
    (f : GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R]
      GA.chartLine (boundaryAtlas S φ hv) I y R)
    (w : GA.ObsLine (boundaryAtlas S φ hv).lab I R)
    (ε : vectorOrientation R r (E x.val.1))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (boundaryAtlas S φ hv) I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd (boundaryAtlas S φ hv) I y hy R)).hom (f w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M)
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))
        k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R
          (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (boundaryAtlas S φ hv).lab I))) h2)
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
          (0 : GA.E (boundaryAtlas S φ hv).lab I) (n + 1) (GA.dimE (boundaryAtlas S φ hv).lab I)
          (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
              (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                  (orientationMap R n
                    ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                        x.val.1).continuousLinearEquivAt ℝ x.val.1
                      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                        x.val.1))
                    (KK f ε)) ⊗ₜ[R]
                HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
            w))

/-- The regular point of a chart over `x` is `(x, 0)`. -/
theorem foot_point (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val
      ((boundaryAtlas S φ hv).base x)) : y.val.val = (x.val, 0) := by
  have hfoot := (Atlas.foot_iff S φ ∅ I y.val ((boundaryAtlas S φ hv).base x)).1 p
  obtain ⟨_, h2, h3⟩ := hfoot
  have hyx : x.val = y.val.val.1 := congrArg Prod.fst h3
  have hy2 : y.val.val.2 = 0 := by
    funext a
    exact h2 a (Finset.not_mem_empty _)
  exact Prod.ext hyx.symm hy2

/-- A regular chart point away from the boundary lies over the interior of `[0,1]`. -/
theorem interior_time (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
    (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val
      ((boundaryAtlas S φ hv).base x))
    (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I) :
    0 < (x.val.2 : ℝ) ∧ (x.val.2 : ℝ) < 1 := by
  have hyv := foot_point S φ hv I x y p
  have hb : x.val ∉ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) := by
    intro h
    apply hy
    show y.val.val.1 ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1)
    rw [hyv]
    exact h
  rw [Atlas.Ends.boundary_cyl 𝓘(ℝ, VFC.Rn n) (by simp)] at hb
  obtain ⟨h0, h1⟩ := not_or.1 hb
  exact ⟨lt_of_le_of_ne x.val.2.2.1 (Ne.symm h0), lt_of_le_of_ne x.val.2.2.2 h1⟩

theorem reg_add_rank (I : Finset ι) (y : (boundaryAtlas S φ hv).Regular I) :
    r + GA.regDim (boundaryAtlas S φ hv) I =
      n + 1 + GA.dimE (boundaryAtlas S φ hv).lab I := by
  have h := (boundaryAtlas S φ hv).regular_dimension I y.val y.property
  have hf : Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) = n + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  show r + ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r +
    (GA.dimE (boundaryAtlas S φ hv).lab I : ℤ)).toNat = _
  have h1 : 0 ≤ (Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r +
    (GA.dimE (boundaryAtlas S φ hv).lab I : ℤ) := h.1
  omega

theorem finrank_obs (I : Finset ι) :
    Module.finrank ℝ (GA.E (boundaryAtlas S φ hv).lab I) =
      GA.dimE (boundaryAtlas S φ hv).lab I := by
  have hd : GA.dimE (boundaryAtlas S φ hv).lab I = ∑ a ∈ I, (φ a).dim := by
    have h := GA.Trivial.dim_eq (famChartData S φ) I
    exact_mod_cast h
  rw [hd]
  show Module.finrank ℝ (Obs (famDim φ) I) = ∑ a ∈ I, (φ a).dim
  rw [Module.finrank_pi_fintype ℝ]
  simp only [finrank_euclideanSpace_fin]
  exact Finset.sum_coe_sort I fun a => (φ a).dim

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

end
