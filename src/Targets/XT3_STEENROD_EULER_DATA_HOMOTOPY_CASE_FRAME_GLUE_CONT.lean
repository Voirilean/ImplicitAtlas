import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- (5.3.3) 柱面内点典范框架的局部连续性 -/
theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_CASE_FRAME_GLUE_CONT : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀
    (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (l : HA.RelativeShuffleLeibniz R)
    (O : GA.OrientationSystem ↥(famZeros S) R)
    (e : GA.OrientationIdentification (boundaryAtlas S φ hv) R O),
    GA.CompatibleIdentification (boundaryAtlas S φ hv) R O e →
  ∀ (K : ∀ (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
      (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
      (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I),
      (GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R] GA.chartLine (boundaryAtlas S φ hv) I y R) ≃ₗ[R]
        (vectorOrientation R r (E x.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val.1))),
    (∀ (I : Finset ι) (x : ↥(famZeros S)) (y : (boundaryAtlas S φ hv).Regular I)
      (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
      (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I),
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
        (f : GA.ObsLine (boundaryAtlas S φ hv).lab I R →ₗ[R] GA.chartLine (boundaryAtlas S φ hv) I y R)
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
                        ((K I x y p hy) f ε)) ⊗ₜ[R]
                    HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
                w))) →
    ∀ (θ : ∀ x : ↥(famZeros S), 0 < x.val.2.val → x.val.2.val < 1 →
      (O.fiber x ≃ₗ[R] (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))),
    (∀ (I : Finset ι) (x : ↥(famZeros S)) (h0 : 0 < x.val.2.val) (h1 : x.val.2.val < 1)
        (y : (boundaryAtlas S φ hv).Regular I)
        (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
        (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I) (t : O.fiber x),
        θ x h0 h1 t = K I x y p hy (e I x y p t)) →
    ∀ (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
      (x : ↥(famZeros S)), 0 < x.val.2.val → x.val.2.val < 1 → x.val.1 ∈ V →
      ∃ (N : Opens ↥(famZeros S)) (_ : x ∈ N) (a : O.openModule.obj N),
        ∀ (z : ↥(famZeros S)) (hz : z ∈ N),
          ∃ (h0 : 0 < z.val.2.val) (h1 : z.val.2.val < 1) (hV : z.val.1 ∈ V),
            θ z h0 h1 (HA.openGerm O.openModule N z hz a) = σ.1 ⟨z.val.1, hV⟩ :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.proved
