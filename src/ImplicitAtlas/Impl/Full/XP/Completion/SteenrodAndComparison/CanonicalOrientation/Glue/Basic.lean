import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Continuity
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-! Proposition 5.3.4: the canonical frames of the section atlas glue to
`o_X ≅ o_B ⊗ o_E^∨`. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι) (l : HA.RelativeShuffleLeibniz R),
    ∀ (O : GA.OrientationSystem ↥(VFC.zeros s) R)
      (e : GA.OrientationIdentification A.toGA R O),
      GA.CompatibleIdentification A.toGA R O e →
    ∀ (K : ∀ (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I),
        GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x) →
        y.val ∉ A.toGA.charts.bd I →
        (GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R) ≃ₗ[R]
        (vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val))),
      (∀ (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
        (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
        (hy : y.val ∉ A.toGA.charts.bd I),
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
            (f : GA.ObsLine A.toGA.lab I R →ₗ[R] GA.chartLine A.toGA I y R)
            (w : GA.ObsLine A.toGA.lab I R) (ε : vectorOrientation R r (E x.val))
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
                      ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                        x.val).continuousLinearEquivAt ℝ x.val
                        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                          x.val))
                      (K I x y p hy f ε)) ⊗ₜ[R] w))) →
    ∃ θ : FibreComparison R s O,
      IsStalkComparison R s O θ ∧ IsCanonicalSectionFrame R s A l O θ e := by
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A l O e he K hK
  classical
  obtain ⟨hsheaf, -, u, hm, -, -, -, -, hc⟩ := he
  have hbd : ∀ (I : Finset ι) (y : A.toGA.Regular I), y.val ∉ A.toGA.charts.bd I := fun _ _ h => h
  have huniq : ∀ (I : Finset ι) (x : ↥(VFC.zeros s)) (y y' : A.toGA.Regular I),
      GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x) →
      GA.Foot A.toGA.transitions ∅ I y'.val (A.toGA.base x) → y = y' := by
    intro I x y y' p p'
    exact Subtype.ext (Subtype.ext ((foot_point A I x y p).trans (foot_point A I x y' p').symm))
  -- the comparison in two nested charts
  have hle : ∀ (I J : Finset ι) (h : I ⊆ J) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
      (z : A.toGA.Regular J) (pI : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
      (pJ : GA.Foot A.toGA.transitions ∅ J z.val (A.toGA.base x))
      (pJI : GA.Foot A.toGA.transitions I J z.val y.val) (v : O.fiber x),
      K J x z pJ (hbd _ _) (e J x z pJ v) = K I x y pI (hbd _ _) (e I x y pI v) := by
    intro I J h x y z pI pJ pJI v
    obtain ⟨NM⟩ := hm I J h y z pJI
    have h1 : e J x z pJ v = GA.normalExtension A.toGA R u.toNormalProductLaws I J h y z pJI NM
        (e I x y pI v) := by
      rw [hc I J h y z x pI pJI NM v]
      exact ((GA.NormalComparison A.toGA R u I J h y z pJI NM).symm_apply_apply _).symm
    rw [h1]
    exact frame_compatible A u.toNormalProductLaws I J h x y z pI pJ pJI NM (hbd _ _) (hbd _ _) _ _
      (hK I x y pI _) (hK J x z pJ _) _
  have hind : ∀ (I I' : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
      (y' : A.toGA.Regular I') (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
      (p' : GA.Foot A.toGA.transitions ∅ I' y'.val (A.toGA.base x)) (v : O.fiber x),
      K I x y p (hbd _ _) (e I x y p v) = K I' x y' p' (hbd _ _) (e I' x y' p' v) := by
    intro I I' x y y' p p' v
    have g1 : ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A.toGA x I :=
      ⟨y, p⟩
    have g2 : ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A.toGA x I' :=
      ⟨y', p'⟩
    obtain ⟨z, pz⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.good_union A.toGA g1 g2
    have step : ∀ (H : Finset ι) (hH : H ⊆ I ∪ I') (w : A.toGA.Regular H)
        (pw : GA.Foot A.toGA.transitions ∅ H w.val (A.toGA.base x)),
        K (I ∪ I') x z pz (hbd _ _) (e (I ∪ I') x z pz v) =
          K H x w pw (hbd _ _) (e H x w pw v) := by
      intro H hH w pw
      obtain ⟨w1, q1, q2⟩ := (A.toGA.compatible.2.1 ∅ H (I ∪ I') (Finset.empty_subset H) hH
        z.val (A.toGA.base x)).mp pz
      have hw1 : w1 ∈ A.toGA.charts.reg H :=
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.regular_of_over A.toGA
          ⟨w, pw⟩ q2
      have e1 : (⟨w1, hw1⟩ : A.toGA.Regular H) = w := huniq H x _ _ q2 pw
      have q3 : GA.Foot A.toGA.transitions H (I ∪ I') z.val w.val := by
        rw [← e1]
        exact q1
      exact hle H (I ∪ I') hH x w z pw pz q3 v
    exact (step I Finset.subset_union_left y p).symm.trans
      (step I' Finset.subset_union_right y' p')
  -- a chart at every point
  choose I0 y0 hreg0 p0 using A.toGA.covering
  let θ : FibreComparison R s O := fun x =>
    (e (I0 x) x ⟨y0 x, hreg0 x⟩ (p0 x)).trans (K (I0 x) x ⟨y0 x, hreg0 x⟩ (p0 x) (hbd _ _))
  have hθ : ∀ (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
      (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x)) (v : O.fiber x),
      θ x v = K I x y p (hbd _ _) (e I x y p v) := fun I x y p v =>
    hind (I0 x) I x ⟨y0 x, hreg0 x⟩ y (p0 x) p v
  have hlines : GA.LocalOrientationLineFacts A.toGA R := by
    have h1 := ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks ι ↥(VFC.zeros s) _ A.toGA R
    refine ⟨h1.1, h1.2.1, ?_, ?_, ?_⟩
    · exact ImplicitAtlas.Full.GA.locallyOrientableOver_of_subsingleton A.toGA R
        (fun _ => ⟨fun _ _ => funext fun _ => rfl⟩)
    · exact ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws ι
        ↥(VFC.zeros s) _ A.toGA R
    · exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief ι ↥(VFC.zeros s) _ A.toGA R
  refine ⟨θ, ?_, ?_⟩
  · intro V σ x hxV
    obtain ⟨W0, N, τ, U, c0, hregS, hNo, hyN, hNW, hU, hxU, hmain⟩ :=
      frame_continuous A l hlines (I0 x) x ⟨y0 x, hreg0 x⟩ (p0 x) (K (I0 x)) (hK (I0 x)) V σ hxV
    let S : Set (GA.RegularZero A.toGA (I0 x)) := {zr | zr.chart ∈ N}
    have hSo : IsOpen S := hNo.preimage (GA.RegularZero.pr₂ A.toGA (I0 x)).continuous
    let t : ∀ z : S, GA.ObsLine A.toGA.lab (I0 x) R →ₗ[R]
        GA.chartLine A.toGA (I0 x) z.1.chart R := fun z => c0 • τ z.1.chart (hNW z.2)
    have ht : GA.IsRegularSection A.toGA (I0 x) R S t :=
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.isRegularSection_of_eq_smul
        A.toGA R (I0 x) S t fun z0 => ⟨N, hNo, z0.2, {zr | zr.chart ∈ W0},
          fun z => τ z.1.chart z.2, hregS, c0, fun z hz => ⟨hNW hz, rfl⟩⟩
    have hpb := (hsheaf (I0 x) S hSo).2 t ht
    let zr0 : S := ⟨⟨x, ⟨y0 x, hreg0 x⟩, p0 x⟩, hyN⟩
    obtain ⟨Wp, hzr0, V', hV', a, ha⟩ := hpb zr0
    let O1 : Set ↥(VFC.zeros s) :=
      GA.RegularZero.pr₁ A.toGA (I0 x) '' (Subtype.val '' (Wp : Set S))
    have hO1 : IsOpen O1 :=
      GA.RegularZero.pr₁_isOpenMap A.toGA (I0 x) _ (hSo.isOpenMap_subtype_val _ Wp.2)
    obtain ⟨U1, hU1, hU1eq⟩ := isOpen_induced_iff.1 (hO1.inter V'.2)
    let W : Opens B := ⟨U1 ∩ (V : Set B) ∩ U, (hU1.inter V.2).inter hU⟩
    have hWV : W ≤ V := fun b hb => hb.1.2
    have hpre : preOpen (zerosIncl s) W ≤ V' := by
      intro z hz
      have h1 : z ∈ Subtype.val ⁻¹' U1 := hz.1.1
      rw [hU1eq] at h1
      exact h1.2
    have hxW : x.val ∈ W := by
      refine ⟨⟨?_, hxV⟩, hxU⟩
      have h1 : x ∈ O1 ∩ V'.carrier :=
        ⟨⟨_, ⟨zr0, hzr0, rfl⟩, rfl⟩, hV' ⟨zr0, hzr0⟩⟩
      rw [← hU1eq] at h1
      exact h1
    refine ⟨W, hWV, hxW, O.openModule.res V' (preOpen (zerosIncl s) W) hpre a,
      fun z hz => ?_⟩
    rw [HA.openGerm_res]
    have h1 : z ∈ Subtype.val ⁻¹' U1 := hz.1.1
    rw [hU1eq] at h1
    obtain ⟨zr, ⟨t', ht', rfl⟩, hb⟩ := h1.1
    subst hb
    have h2 := ha ⟨t', ht'⟩
    refine (hθ (I0 x) t'.1.base t'.1.chart t'.1.foot _).trans ?_
    have h3 : e (I0 x) t'.1.base t'.1.chart t'.1.foot
        (HA.openGerm O.openModule V' t'.1.base (hV' ⟨t', ht'⟩) a) = t t' := by
      rw [← h2]
      exact LinearEquiv.apply_symm_apply _ _
    exact (congrArg (K (I0 x) t'.1.base t'.1.chart t'.1.foot (hbd _ _)) h3).trans
      (hmain t'.1.base t'.1.chart t'.1.foot (hbd _ _) (hNW t'.2) t'.2 hz.2 (hWV hz))
  · intro I x y p hy e₀ _ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart k h1 h2 t w ε a ha
    rw [hθ I x y p t]
    exact hK I x y p hy e₀ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart k h1 h2
      (e I x y p t) w ε a ha

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
end
