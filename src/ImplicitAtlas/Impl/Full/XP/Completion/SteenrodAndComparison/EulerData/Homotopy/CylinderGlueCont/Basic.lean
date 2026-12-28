import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Continuity
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-! (5.3.3): the canonical frames at interior points of the cylinder are locally constant. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 3200000 in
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
            θ z h0 h1 (HA.openGerm O.openModule N z hz a) = σ.1 ⟨z.val.1, hV⟩ := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' Sc _hcol ι _ φ _ hv l O e he K hK θ hθ V σ x
    hx0 hx1 hxV
  classical
  obtain ⟨hsheaf, -⟩ := he
  have hlines : GA.LocalOrientationLineFacts (boundaryAtlas Sc φ hv) R := by
    have h1 := ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι ↥(famZeros Sc) _
      (boundaryAtlas Sc φ hv) R
    refine ⟨h1.1, h1.2.1, ?_, ?_, ?_⟩
    · exact ImplicitAtlas.Full.GA.locallyOrientableOver_of_subsingleton (boundaryAtlas Sc φ hv) R
        (fun _ => ⟨fun _ _ => funext fun _ => rfl⟩)
    · exact ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws ι
        ↥(famZeros Sc) _ (boundaryAtlas Sc φ hv) R
    · exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief ι ↥(famZeros Sc) _
        (boundaryAtlas Sc φ hv) R
  obtain ⟨I0, y0, hreg0, p0⟩ := (boundaryAtlas Sc φ hv).covering x
  obtain ⟨W0, N, τ, U, c0, hregS, hNo, hyN, hNW, hU, hxU, hmain⟩ :=
    frame_continuous_cyl l hlines I0 x ⟨y0, hreg0⟩ p0 hx0 hx1 (K I0) (hK I0) V σ hxV
  let S : Set (GA.RegularZero (boundaryAtlas Sc φ hv) I0) := {zr | zr.chart ∈ N}
  have hSo : IsOpen S := hNo.preimage (GA.RegularZero.pr₂ (boundaryAtlas Sc φ hv) I0).continuous
  let t : ∀ z : S, GA.ObsLine (boundaryAtlas Sc φ hv).lab I0 R →ₗ[R]
      GA.chartLine (boundaryAtlas Sc φ hv) I0 z.1.chart R := fun z => c0 • τ z.1.chart (hNW z.2)
  have ht : GA.IsRegularSection (boundaryAtlas Sc φ hv) I0 R S t :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.isRegularSection_of_eq_smul
      (boundaryAtlas Sc φ hv) R I0 S t fun z0 => ⟨N, hNo, z0.2, {zr | zr.chart ∈ W0},
        fun z => τ z.1.chart z.2, hregS, c0, fun z hz => ⟨hNW hz, rfl⟩⟩
  have hpb := (hsheaf I0 S hSo).2 t ht
  let zr0 : S := ⟨⟨x, ⟨y0, hreg0⟩, p0⟩, hyN⟩
  obtain ⟨Wp, hzr0, V', hV', a, ha⟩ := hpb zr0
  let O1 : Set ↥(famZeros Sc) :=
    GA.RegularZero.pr₁ (boundaryAtlas Sc φ hv) I0 '' (Subtype.val '' (Wp : Set S))
  have hO1 : IsOpen O1 :=
    GA.RegularZero.pr₁_isOpenMap (boundaryAtlas Sc φ hv) I0 _ (hSo.isOpenMap_subtype_val _ Wp.2)
  have hb : Continuous fun z : ↥(famZeros Sc) => z.val.1 :=
    continuous_fst.comp continuous_subtype_val
  have ht2 : Continuous fun z : ↥(famZeros Sc) => (z.val.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  let W : Opens ↥(famZeros Sc) := ⟨(O1 ∩ V'.carrier) ∩
      (((fun z : ↥(famZeros Sc) => z.val.1) ⁻¹' ((V : Set B) ∩ U)) ∩
        ((fun z : ↥(famZeros Sc) => (z.val.2 : ℝ)) ⁻¹' Set.Ioo 0 1)),
    (hO1.inter V'.2).inter (((V.2.inter hU).preimage hb).inter (isOpen_Ioo.preimage ht2))⟩
  have hWV' : W ≤ V' := fun z hz => hz.1.2
  have hxW : x ∈ W := ⟨⟨⟨_, ⟨zr0, hzr0, rfl⟩, rfl⟩, hV' ⟨zr0, hzr0⟩⟩, ⟨hxV, hxU⟩, hx0, hx1⟩
  refine ⟨W, hxW, O.openModule.res V' W hWV' a, fun z hz => ?_⟩
  obtain ⟨⟨hzO, -⟩, ⟨hzV, hzU⟩, hz0, hz1⟩ := hz
  refine ⟨hz0, hz1, hzV, ?_⟩
  rw [HA.openGerm_res]
  obtain ⟨zr, ⟨t', ht', rfl⟩, hbz⟩ := hzO
  subst hbz
  have h2 := ha ⟨t', ht'⟩
  have hpt := foot_point_cyl (S := Sc) (φ := φ) (hv := hv) I0 t'.1.base t'.1.chart t'.1.foot
  have hy : t'.1.chart.val ∉ (boundaryAtlas Sc φ hv).charts.bd I0 :=
    not_bd_cyl I0 t'.1.chart (by rw [hpt]; exact hz0) (by rw [hpt]; exact hz1)
  refine (hθ I0 t'.1.base hz0 hz1 t'.1.chart t'.1.foot hy _).trans ?_
  have h3 : e I0 t'.1.base t'.1.chart t'.1.foot
      (HA.openGerm O.openModule V' t'.1.base (hV' ⟨t', ht'⟩) a) = t t' := by
    rw [← h2]
    exact LinearEquiv.apply_symm_apply _ _
  exact (congrArg (K I0 t'.1.base t'.1.chart t'.1.foot hy) h3).trans
    (hmain t'.1.base t'.1.chart t'.1.foot hy (hNW t'.2) t'.2 hzU hzV)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end
