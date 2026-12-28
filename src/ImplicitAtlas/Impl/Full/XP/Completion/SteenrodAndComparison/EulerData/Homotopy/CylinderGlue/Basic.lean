import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCollar.Basic

/-!
# (5.3.3) Gluing canonical frames on the cylinder into a continuous fibre comparison

Assembles the three sub-results:
* `CylinderGlueIndep.proved`: chart independence of `K I x y p hy ∘ e I x y p` at interior points;
* `CylinderGlueCont.proved`: local continuity of the induced interior comparison `θ`;
* `CylinderGlueCollar.proved`: extension of `θ` along the collar to `t = 0, 1` satisfying
  `IsCylStalkComparison`.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlue

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence (good_cover)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

private theorem exists_interior_chart
    (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid
      ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
    (x : ↥(famZeros S)) (h0 : 0 < x.val.2.val) (h1 : x.val.2.val < 1) :
    ∃ (I : Finset ι) (y : (boundaryAtlas S φ hv).Regular I)
      (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x)),
      y.val ∉ (boundaryAtlas S φ hv).charts.bd I := by
  obtain ⟨I, y, p⟩ := good_cover (boundaryAtlas S φ hv) x
  refine ⟨I, y, p, ?_⟩
  intro hbd
  have hyv := CylinderGlueIndep.foot_point S φ hv I x y p
  have hb : y.val.val.1 ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (B × Set.Icc (0 : ℝ) 1) := hbd
  rw [hyv, Atlas.Ends.boundary_cyl 𝓘(ℝ, VFC.Rn n) (by simp)] at hb
  rcases hb with h0' | h1'
  · exact (ne_of_gt h0) h0'
  · exact (ne_of_lt h1) h1'

/-- (5.3.3) Gluing canonical frames on the cylinder into a continuous fibre comparison `θ`
(including collar extension to the boundary ends). -/
theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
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
    ∃ θ : CylFibreComparison R S O,
      IsCylStalkComparison R S O θ ∧ IsCylInteriorFrame R S φ hv l O θ e := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hcol ι _ φ _ hv l O e he K hK
  have hindep := CylinderGlueIndep.proved R B n r E s s' S hcol ι φ hv l O e he K hK
  have hchart_int := exists_interior_chart B n r E S ι φ hv
  obtain ⟨θ, hθ_eq⟩ : ∃ (θ : ∀ x : ↥(famZeros S), 0 < x.val.2.val → x.val.2.val < 1 →
      (O.fiber x ≃ₗ[R] (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))),
      ∀ (I : Finset ι) (x : ↥(famZeros S)) (h0 : 0 < x.val.2.val) (h1 : x.val.2.val < 1)
        (y : (boundaryAtlas S φ hv).Regular I)
        (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
        (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I) (t : O.fiber x),
        θ x h0 h1 t = K I x y p hy (e I x y p t) := by
    refine ⟨fun x h0 h1 =>
      (e (hchart_int x h0 h1).choose x
        (hchart_int x h0 h1).choose_spec.choose
        (hchart_int x h0 h1).choose_spec.choose_spec.choose).trans
      (K (hchart_int x h0 h1).choose x
        (hchart_int x h0 h1).choose_spec.choose
        (hchart_int x h0 h1).choose_spec.choose_spec.choose
        (hchart_int x h0 h1).choose_spec.choose_spec.choose_spec), ?_⟩
    intro I x h0 h1 y p hy t
    exact hindep (hchart_int x h0 h1).choose I x
      (hchart_int x h0 h1).choose_spec.choose y
      (hchart_int x h0 h1).choose_spec.choose_spec.choose p
      (hchart_int x h0 h1).choose_spec.choose_spec.choose_spec hy t
  have hcont := CylinderGlueCont.proved R B n r E s s' S hcol ι φ hv l O e he K hK θ hθ_eq
  obtain ⟨θ', hθ'_int, hstalk⟩ := CylinderGlueCollar.proved R B n r E s s' S hcol O θ hcont
  refine ⟨θ', hstalk, ?_⟩
  intro I x y p hy e₀ _ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart k h1 h2 t w ε a ha
  obtain ⟨ht0, ht1⟩ := CylinderGlueIndep.interior_time S φ hv I x y p hy
  have heq_t : K I x y p hy (e I x y p t) ε = θ' x t ε :=
    (congrArg (fun f => f ε)
      ((DFunLike.congr_fun (hθ'_int x ht0 ht1) t).trans (hθ_eq I x ht0 ht1 y p hy t))).symm
  exact (hK I x y p hy e₀ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart k h1 h2
    (e I x y p t) w ε a ha).trans
    (congrArg (fun v =>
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
                    v) ⊗ₜ[R]
                HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
            w))) heq_t)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlue

end
