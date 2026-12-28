import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.Independence
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres

/-! Proposition 5.3.4: on the interior of `B × [0,1]` the canonical frames of the section atlas
do not depend on the chart. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence (Good good_union
  regular_of_over)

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
    ∀ (I J : Finset ι) (x : ↥(famZeros S))
      (y : (boundaryAtlas S φ hv).Regular I) (z : (boundaryAtlas S φ hv).Regular J)
      (p : GA.Foot (boundaryAtlas S φ hv).transitions ∅ I y.val ((boundaryAtlas S φ hv).base x))
      (q : GA.Foot (boundaryAtlas S φ hv).transitions ∅ J z.val ((boundaryAtlas S φ hv).base x))
      (hy : y.val ∉ (boundaryAtlas S φ hv).charts.bd I)
      (hz : z.val ∉ (boundaryAtlas S φ hv).charts.bd J) (t : O.fiber x),
      K I x y p hy (e I x y p t) = K J x z q hz (e J x z q t) := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S _ ι _ φ _ hv l O e he K hK I J x y z p q hy hz t
  classical
  obtain ⟨-, -, u, hm, -, -, -, -, hc⟩ := he
  have hxt := interior_time S φ hv I x y p hy
  have hbd : ∀ (H : Finset ι) (w : (boundaryAtlas S φ hv).Regular H),
      GA.Foot (boundaryAtlas S φ hv).transitions ∅ H w.val ((boundaryAtlas S φ hv).base x) →
      w.val ∉ (boundaryAtlas S φ hv).charts.bd H := by
    intro H w pw h
    have hwv := foot_point S φ hv H x w pw
    have hb : w.val.val.1 ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (B × Set.Icc (0 : ℝ) 1) := h
    rw [hwv, Atlas.Ends.boundary_cyl 𝓘(ℝ, VFC.Rn n) (by simp)] at hb
    rcases hb with h0 | h1
    · exact (ne_of_gt hxt.1) h0
    · exact (ne_of_lt hxt.2) h1
  -- the comparison in two nested charts
  have hle : ∀ (H H' : Finset ι) (h : H ⊆ H') (y : (boundaryAtlas S φ hv).Regular H)
      (z : (boundaryAtlas S φ hv).Regular H')
      (pI : GA.Foot (boundaryAtlas S φ hv).transitions ∅ H y.val
        ((boundaryAtlas S φ hv).base x))
      (pJ : GA.Foot (boundaryAtlas S φ hv).transitions ∅ H' z.val
        ((boundaryAtlas S φ hv).base x))
      (_pJI : GA.Foot (boundaryAtlas S φ hv).transitions H H' z.val y.val) (v : O.fiber x),
      K H' x z pJ (hbd H' z pJ) (e H' x z pJ v) =
        K H x y pI (hbd H y pI) (e H x y pI v) := by
    intro H H' h y z pI pJ pJI v
    obtain ⟨NM⟩ := hm H H' h y z pJI
    have h1 : e H' x z pJ v = GA.normalExtension (boundaryAtlas S φ hv) R u.toNormalProductLaws
        H H' h y z pJI NM (e H x y pI v) := by
      rw [hc H H' h y z x pI pJI NM v]
      exact ((GA.NormalComparison (boundaryAtlas S φ hv) R u H H' h y z pJI
        NM).symm_apply_apply _).symm
    rw [h1]
    exact frame_compatible S φ hv u.toNormalProductLaws H H' h x y z pI pJ pJI NM (hbd _ _ pI)
      (hbd _ _ pJ) _ _ (hK H x y pI _) (hK H' x z pJ _) _
  have g1 : Good (boundaryAtlas S φ hv) x I := ⟨y, p⟩
  have g2 : Good (boundaryAtlas S φ hv) x J := ⟨z, q⟩
  obtain ⟨z', pz⟩ := good_union (boundaryAtlas S φ hv) g1 g2
  have step : ∀ (H : Finset ι) (_hH : H ⊆ I ∪ J) (w : (boundaryAtlas S φ hv).Regular H)
      (pw : GA.Foot (boundaryAtlas S φ hv).transitions ∅ H w.val
        ((boundaryAtlas S φ hv).base x)),
      K (I ∪ J) x z' pz (hbd _ z' pz) (e (I ∪ J) x z' pz t) =
        K H x w pw (hbd H w pw) (e H x w pw t) := by
    intro H hH w pw
    obtain ⟨w1, q1, q2⟩ := ((boundaryAtlas S φ hv).compatible.2.1 ∅ H (I ∪ J)
      (Finset.empty_subset H) hH z'.val ((boundaryAtlas S φ hv).base x)).mp pz
    have hw1 : w1 ∈ (boundaryAtlas S φ hv).charts.reg H :=
      regular_of_over (boundaryAtlas S φ hv) ⟨w, pw⟩ q2
    have e1 : (⟨w1, hw1⟩ : (boundaryAtlas S φ hv).Regular H) = w :=
      Subtype.ext (Subtype.ext ((foot_point S φ hv H x ⟨w1, hw1⟩ q2).trans
        (foot_point S φ hv H x w pw).symm))
    have q3 : GA.Foot (boundaryAtlas S φ hv).transitions H (I ∪ J) z'.val w.val := by
      rw [← e1]
      exact q1
    exact hle H (I ∪ J) hH w z' pw pz q3 t
  exact (step I Finset.subset_union_left y p).symm.trans (step J Finset.subset_union_right z q)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep
end
