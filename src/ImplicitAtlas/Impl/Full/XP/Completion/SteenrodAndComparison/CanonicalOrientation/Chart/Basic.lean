import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Frame

/-! XT3: the canonical orientation chart comparison of the section atlas.  At a regular point
`y = (x, 0)` there is a unique isomorphism `KK : Hom(o_E, o_reg) ≃ Hom(o_{E_x}, o_{T_x B})` such
that for every local product structure `ψ` around `y`, a local class which is `ε × f w` in
`ℝ^r × X^reg` is `KK f ε × w` in (chart of `B`) `× E_I`. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA.Impl.LocalCross

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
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
                  ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
                    x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                      x.val))
                  (KK f ε)) ⊗ₜ[R] w)) := by
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A l I x y p hy
  have hfoot := (sectionFoot_iff s (toThickening A.datum) ∅ I (Finset.empty_subset I) y.val
    (A.toGA.base x)).1 p
  have hyx : x.val = y.val.val.1 := hfoot.2.1
  have hy2 : y.val.val.2 = 0 := by
    funext a
    exact hfoot.1 a (Finset.not_mem_empty _)
  have hopen : IsOpen (thickRegular s (toThickening A.datum) I) := A.toGA.reg_open I
  have hd : GA.dimE A.toGA.lab I = ∑ a ∈ I, (A.datum a).dim := by
    have h := GA.Trivial.dim_eq (sectionCharts s (toThickening A.datum)) I
    exact_mod_cast h
  have hq : GA.regDim A.toGA I + r = n + ∑ a ∈ I, (A.datum a).dim := by
    obtain ⟨m, hm, -⟩ := exists_product s (toThickening A.datum) I hopen y x.val hyx
    show ((n : ℤ) - r + (GA.dimE A.toGA.lab I : ℤ)).toNat + r = _
    rw [hd]
    omega
  have hE : Module.finrank ℝ (GA.E A.toGA.lab I) = GA.dimE A.toGA.lab I := by
    rw [hd]
    show Module.finrank ℝ (Obs (fun a => (A.datum a).dim) I) = ∑ a ∈ I, (A.datum a).dim
    rw [Module.finrank_pi_fintype ℝ]
    simp only [finrank_euclideanSpace_fin]
    exact Finset.sum_coe_sort I fun a => (A.datum a).dim
  let τ := (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ
    x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
  obtain ⟨gV⟩ := rankOne_model R r
  obtain ⟨eO⟩ : RankOne R (GA.ObsLine A.toGA.lab I R) :=
    rankOne_normed R (GA.E A.toGA.lab I) _ hE 0
  have key := exists_unique_frame R l (B := B) (n := n) (r := r) (E := E) s
    (toThickening A.datum) I hopen y x.val hyx hy2 (GA.regDim A.toGA I) (GA.dimE A.toGA.lab I)
    hq hd (C := GA.chartLine A.toGA I y R)
    (W := vectorOrientation R n (TangentFibre n B x.val))
    (V := vectorOrientation R r (E x.val)) (O := GA.ObsLine A.toGA.lab I R)
    (eqToIso (GA.chartLine_of_not_bd A.toGA I y hy R)).toLinearEquiv
    (orientPoint R n τ)
    (gV ≪≫ₗ (orientPoint R r ((trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ
      x.val (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val))).symm)
    (fun e₀ _ hx => orientPoint R r (e₀.continuousLinearEquivAt ℝ x.val hx))
    (fun e₀ e₁ _ _ h₀ h₁ L hL mL ε => orientPoint_comp R r (e₁.continuousLinearEquivAt ℝ x.val h₁)
      (e₀.continuousLinearEquivAt ℝ x.val h₀) L hL mL ε)
    eO (LinearEquiv.refl R _)
  obtain ⟨K, hK, hKu⟩ := key
  refine ⟨K, fun e₀ _ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart kk h1 h2 f w ε a ha => ?_,
    fun K' hK' => hKu K' fun e₀ _ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart kk h1 h2 f w
      ε a ha => ?_⟩
  · have h := hK e₀ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart kk h1 h2 f w ε a
      (by rw [orientPoint_apply]; exact ha)
    rw [orientPoint_apply] at h
    exact h
  · have h := hK' e₀ hx M hyM ψ hψ h0 hbase heq ιM hιM χ hχ hincl hchart kk h1 h2 f w ε a
      (by rw [orientPoint_apply] at ha; exact ha)
    rw [orientPoint_apply]
    exact h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
end
