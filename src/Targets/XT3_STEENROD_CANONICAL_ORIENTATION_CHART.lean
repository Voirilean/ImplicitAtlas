import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- §5.3.1 pointwise canonical frames of the section atlas -/
theorem verify_XT3_STEENROD_CANONICAL_ORIENTATION_CHART :
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι) (l : HA.RelativeShuffleLeibniz R),
    ∀ (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
      (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
      (hy : y.val ∉ A.toGA.charts.bd I),
    ∃! KK : (GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) ≃ₗ[R]
        (vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val)),
        ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e₀] (hx : x.val ∈ e₀.baseSet)
        (M : Opens (VFC.Rn r × A.toGA.Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
        (ψ : C(M, B × Obs (fun a => (A.datum a).dim) I)) (_hψ : Topology.IsOpenEmbedding ψ)
        (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = thickPoint s A I m.val.2)
        (_hbase : ∀ m : M, (ψ m).1 ∈ e₀.baseSet ∧ (ψ m).1 ∈ (chartAt (VFC.Rn n) x.val).source)
        (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1
          (thickEq s (toThickening A.datum) I (ψ m).1 (ψ m).2))).2 = m.val.1)
        (ιM : C(M, VFC.Rn r × A.toGA.Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
        (χ : C(M, VFC.Rn n × GA.E A.toGA.lab I))
        (_hχ : ∀ m : M, χ m =
          (chartAt (VFC.Rn n) x.val (ψ m).1 - chartAt (VFC.Rn n) x.val x.val, (ψ m).2))
        (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
        (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
          {((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))}ᶜ)
        (k : ℕ) (h1 : r + GA.regDim A.toGA I = k) (h2 : n + GA.dimE A.toGA.lab I = k)
        (f : GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) (w : GA.ObsLine A.toGA.lab I R) (ε : vectorOrientation R r (E x.val))
        (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
        HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
          HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
            (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim A.toGA I)
              (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
                  (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val hx) ε) ⊗ₜ[R]
                (eqToHom (GA.chartLine_of_not_bd A.toGA I y hy R)).hom (f w))) →
        HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I)) k χ hchart a =
          HA.relCast R
            (congrArg (HA.pointH R ((0 : VFC.Rn n), (0 : GA.E A.toGA.lab I))) h2)
            (HA.pointCross R l (0 : VFC.Rn n) (0 : GA.E A.toGA.lab I) n (GA.dimE A.toGA.lab I)
              (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                (orientationMap R n
                  ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
                    x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                      x.val))
                  (KK f ε)) ⊗ₜ[R] w)) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.proved
