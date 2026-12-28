import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Ends
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-! The interior frame relation of the cylinder atlas and elementary facts about its interior
points and relief cycles. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  {S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}
  {φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))}
  [CompactSpace ↥(famZeros S)]
  {hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)}

local notation "BA" => boundaryAtlas S φ hv

/-- The obstruction coordinates of a chart, read in the obstruction space of the boundary atlas.
The two sides are equal by definition but carry their topology and zero along different
instance paths; they are compared only here. -/
def obsE (I : Finset ι) : C(Obs (famDim φ) I, GA.E (BA).lab I) :=
  ⟨fun v a => v a, continuous_pi fun a => continuous_apply a⟩

/-- The defining relation of the canonical frame at an interior point, in one chart. -/
def IsCylFrame (l : HA.RelativeShuffleLeibniz R) (I : Finset ι) (x : ↥(famZeros S))
    (y : (BA).Regular I) (_p : GA.Foot (BA).transitions ∅ I y.val ((BA).base x))
    (hy : y.val ∉ (BA).charts.bd I)
    (KK : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val.1))) :
    Prop :=
  ∀ (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hx : x.val.1 ∈ e₀.baseSet)
    (M : Opens (VFC.Rn r × (BA).Regular I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (_hψ : Topology.IsOpenEmbedding ψ)
    (_h0 : ∀ m : M, m.val.1 = 0 → ψ m = cylPoint S φ hv I m.val.2)
    (_hbase : ∀ m : M, (ψ m).1.1 ∈ e₀.baseSet ∧
      (ψ m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (_heq : ∀ m : M, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ m).1.1
      (famEq S φ I (ψ m).1 (ψ m).2))).2 = m.val.1)
    (ιM : C(M, VFC.Rn r × (BA).Regular I)) (_hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (BA).lab I))
    (_hχ : ∀ m : M, χ m =
      ((chartAt (VFC.Rn n) x.val.1 (ψ m).1.1 - chartAt (VFC.Rn n) x.val.1 x.val.1,
          EuclideanSpace.single (0 : Fin 1) (((ψ m).1.2 : ℝ) - (x.val.2 : ℝ))), (ψ m).2))
    (hincl : Set.MapsTo ιM {(⟨(0, y), hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (hchart : Set.MapsTo χ {(⟨(0, y), hyM⟩ : M)}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (BA).lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim (BA) I = k) (h2 : n + 1 + GA.dimE (BA).lab I = k)
    (f : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (w : GA.ObsLine (BA).lab I R) (ε : vectorOrientation R r (E x.val.1))
    (a : HA.pointH R (⟨(0, y), hyM⟩ : M) k),
    HA.pointMap R (⟨(0, y), hyM⟩ : M) ((0 : VFC.Rn r), y) k ιM hincl a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (BA) I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ x.val.1 hx) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (f w))) →
    HA.pointMap R (⟨(0, y), hyM⟩ : M)
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (BA).lab I)) k χ hchart a =
      HA.relCast R
        (congrArg (HA.pointH R
          (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (BA).lab I))) h2)
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
          (0 : GA.E (BA).lab I) (n + 1) (GA.dimE (BA).lab I)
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

/-- The point of the thickening over `x` is `(x, 0)`. -/
theorem foot_point_cyl (I : Finset ι) (x : ↥(famZeros S)) (y : (BA).Regular I)
    (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base x)) :
    cylPoint S φ hv I y = (x.val, 0) := by
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  have h := (Atlas.foot_iff S φ ∅ I
    (show (famCharts S φ).space I from y.val)
    (show (famCharts S φ).space ∅ from (BA).base x)).1 p
  obtain ⟨hsub, hz, hx⟩ := h
  have hz0 : (cylPoint S φ hv I y).2 = 0 := by
    funext a
    exact hz a (Finset.not_mem_empty _)
  have hx1 : x.val = (cylPoint S φ hv I y).1 := congrArg Prod.fst hx
  exact Prod.ext hx1.symm hz0

theorem not_bd_cyl (I : Finset ι) (y : (BA).Regular I)
    (h0 : 0 < (cylPoint S φ hv I y).1.2.val) (h1 : (cylPoint S φ hv I y).1.2.val < 1) :
    y.val ∉ (BA).charts.bd I := by
  intro h
  have h2 : (cylPoint S φ hv I y).1 ∈
      baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) := h
  rw [Atlas.Ends.boundary_cyl 𝓘(ℝ, VFC.Rn n) (by simp)] at h2
  rcases h2 with h2 | h2
  · exact h0.ne' h2
  · exact h1.ne h2

theorem reg_add_rank_cyl (I : Finset ι) (y : (BA).Regular I) :
    r + GA.regDim (BA) I = n + 1 + GA.dimE (BA).lab I := by
  have h := (BA).regular_dimension I y.val y.property
  have hd : (Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) = (n : ℤ) + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    norm_num
  show r + (((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)
    + (GA.dimE (BA).lab I : ℤ)).toNat = n + 1 + GA.dimE (BA).lab I
  have h1 : 0 ≤ ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)
    + (GA.dimE (BA).lab I : ℤ) := h.1
  omega

theorem finrank_obs_cyl (I : Finset ι) :
    Module.finrank ℝ (GA.E (BA).lab I) = GA.dimE (BA).lab I := by
  have hd : GA.dimE (BA).lab I = ∑ a ∈ I, (φ a).dim := by
    have h := GA.Trivial.dim_eq (famChartData S φ) I
    exact_mod_cast h
  rw [hd]
  show Module.finrank ℝ (Obs (famDim φ) I) = ∑ a ∈ I, (φ a).dim
  rw [Module.finrank_pi_fintype ℝ]
  simp only [finrank_euclideanSpace_fin]
  exact Finset.sum_coe_sort I fun a => (φ a).dim

section Chains

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
  ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk

/-- A chain whose boundary comes from a space mapped into a subset is a cycle of the pair. -/
theorem rel_of_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (j : C(Y, X))
    (A : Set Y) (B' K' : Set X) (hj : Set.MapsTo j A B') (hsub : B' ⊆ K') (hrange : ∀ y, j y ∈ K')
    (m : ℕ) (a : (HA.singularPair R A).X (m - 1)) (b : (HA.singularPair R B').X m)
    (h : (HA.singularPair R B').d m (m - 1) b = -((HA.pairMap R A B' j hj).f (m - 1) a)) :
    ∃ c : HA.singularChain R X m, pr R B' m c = b ∧ Rel R K' m c := by
  obtain ⟨c, rfl⟩ := pr_surj (R := R) B' m b
  refine ⟨c, rfl, ?_⟩
  cases m with
  | zero => exact rel_zero _ _
  | succ m =>
    obtain ⟨q, hq⟩ := pr_surj (R := R) A m a
    have e1 : (HA.pairMap R A B' j hj).f m (pr R A m q) = pr R B' m (push R m j q) :=
      congrArg (fun g : (HA.singularFunctor R).obj (TopCat.of Y) ⟶ HA.singularPair R B' => g.f m q)
        (HA.pairMap_proj R A B' j hj)
    have e2 : (HA.singularPair R B').d (m + 1) m (pr R B' (m + 1) c) = pr R B' m (bd R m c) :=
      proj_d R B' m c
    have e3 : pr R B' m (bd R m c + push R m j q) = 0 := by
      have h' : (HA.singularPair R B').d (m + 1) m (pr R B' (m + 1) c) =
          -((HA.pairMap R A B' j hj).f m a) := h
      rw [e2, ← hq, e1] at h'
      rw [map_add, h', neg_add_cancel]
    have h4 : bd R m c + push R m j q ∈ supp R B' m := (pr_eq_zero B' m _).1 e3
    have h5 : push R m j q ∈ supp R K' m := by
      refine chain_induction R m (P := fun q => push R m j q ∈ supp R K' m) ?_ ?_ ?_ q
      · show push R m j 0 ∈ supp R K' m
        rw [map_zero]
        exact zero_mem _
      · intro x y hx hy
        show push R m j (x + y) ∈ supp R K' m
        rw [map_add]
        exact add_mem hx hy
      · intro σ t
        show push R m j (single R σ t) ∈ supp R K' m
        rw [push_single]
        refine single_mem_supp R ?_ t
        rintro _ ⟨z, rfl⟩
        exact hrange _
    rw [rel_succ]
    have h6 := sub_mem (supp_mono (R := R) hsub m h4) h5
    rwa [add_sub_cancel_right] at h6

end Chains

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end
