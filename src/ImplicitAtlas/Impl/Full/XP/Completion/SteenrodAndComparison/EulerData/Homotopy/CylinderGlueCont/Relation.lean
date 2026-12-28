import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Frame
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Compare

/-! The frame relation of the cylinder atlas, read along a product structure, is a chart
relation. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Metric
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_comp pointMap_bijective mapsTo_punctured
  pointCrossLocalIso pointCross_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply orientPoint_comp rankOne_model
    pointMap_homotopy pointMap_id pointMap_congr linear_punctured)

/-- A cross product class moved by a change of the second coordinate. -/
theorem translate_cross (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R) {F V Y : Type}
    [TopologicalSpace F] [TopologicalSpace V] [TopologicalSpace Y] (D : Opens (F × V))
    (f0 : F) (v0 : V) (y : Y) (p q : ℕ) (a : HA.pointH R f0 p) (β : HA.pointH R v0 q)
    (γ : HA.pointH R y q) (p00 : D) (hp00 : p00.val = (f0, v0)) (b2 : HA.pointH R p00 (p + q))
    (hb2 : ∀ m, HA.pointMap R p00 (f0, v0) (p + q) ⟨Subtype.val, continuous_subtype_val⟩ m b2 =
      HA.pointCross R l f0 v0 p q (a ⊗ₜ[R] β))
    (σ : C(V, Y)) (hσ0 : σ v0 = y) (hσinj : Function.Injective σ)
    (hσβ : ∀ m : Set.MapsTo σ {v0}ᶜ {y}ᶜ, HA.pointMap R v0 y q σ m β = γ)
    (g : C(D, F × Y)) (hg : ∀ d : D, g d = (d.val.1, σ d.val.2))
    (m : Set.MapsTo g {p00}ᶜ {(f0, y)}ᶜ) :
    HA.pointMap R p00 (f0, y) (p + q) g m b2 = HA.pointCross R l f0 y p q (a ⊗ₜ[R] γ) := by
  have mσ := mapsTo_punctured σ hσinj v0 y hσ0
  let P : C(F × V, F × Y) := (ContinuousMap.id F).prodMap σ
  have mP : Set.MapsTo P {(f0, v0)}ᶜ {(f0, y)}ᶜ :=
    mapsTo_punctured P (Function.Injective.prodMap Function.injective_id hσinj) _ _
      (Prod.ext rfl hσ0)
  let vD : C(D, F × V) := ⟨Subtype.val, continuous_subtype_val⟩
  have mvD : Set.MapsTo vD {p00}ᶜ {(f0, v0)}ᶜ :=
    mapsTo_punctured vD Subtype.val_injective _ _ hp00
  have e2 : HA.pointMap R p00 (f0, y) (p + q) g m b2 =
      HA.pointMap R p00 (f0, y) (p + q) (P.comp vD) (mP.comp mvD) b2 :=
    pointMap_congr R _ _ _ _ _ (fun d => hg d) _ _ _
  have e4 := pointMap_comp R p00 (f0, v0) (f0, y) (p + q) vD P mvD mP b2
  have e5 := pointCross_natural R l f0 v0 f0 y (ContinuousMap.id F) σ (fun _ h => h) mσ mP p q a β
  rw [pointMap_id, hσβ mσ] at e5
  rw [e2, e4, hb2 mvD]
  exact e5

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

/-- A product structure with its obstruction coordinates read in the boundary atlas. -/
def cylPsi (I : Finset ι) {M1 : Opens (VFC.Rn r × (BA).Regular I)}
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) :
    C(M1, (B × Set.Icc (0 : ℝ) 1) × GA.E (BA).lab I) :=
  ⟨fun m => ((ψ0 m).1, obsE (S := S) (hv := hv) I (ψ0 m).2),
    (continuous_fst.comp ψ0.continuous).prod_mk
      ((obsE (S := S) (hv := hv) I).continuous.comp (continuous_snd.comp ψ0.continuous))⟩

theorem cylPsi_injective (I : Finset ι) {M1 : Opens (VFC.Rn r × (BA).Regular I)}
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (hψ0 : Function.Injective ψ0) :
    Function.Injective (cylPsi (S := S) (hv := hv) I ψ0) := by
  intro a b h
  have h1 := Prod.ext_iff.1 h
  exact hψ0 (Prod.ext h1.1 (funext fun c => congrFun h1.2 c))

theorem cylPsi_zero (I : Finset ι) {M1 : Opens (VFC.Rn r × (BA).Regular I)}
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (m : M1)
    (x : B × Set.Icc (0 : ℝ) 1) (h : ψ0 m = (x, 0)) :
    cylPsi (S := S) (hv := hv) I ψ0 m = (x, 0) := by
  show ((ψ0 m).1, obsE (S := S) (hv := hv) I (ψ0 m).2) = _
  rw [h]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The frame relation on a neighbourhood supplied by `chartRel_of_local`, in the form in which
`IsCylFrame` states it. -/
theorem cyl_frame_step (l : HA.RelativeShuffleLeibniz R) (I : Finset ι)
    (z : ↥(famZeros S)) (y : (BA).Regular I)
    (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z)) (hy : y.val ∉ (BA).charts.bd I)
    (KK : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
      (vectorOrientation R r (E z.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B z.val.1)))
    (hKK : IsCylFrame l I z y p hy KK)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hze : z.val.1 ∈ e₀.baseSet)
    (M1 : Opens (VFC.Rn r × (BA).Regular I))
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (hψ0 : Topology.IsOpenEmbedding ψ0)
    (h0ψ : ∀ m : M1, m.val.1 = 0 → ψ0 m = cylPoint S φ hv I m.val.2)
    (hbase0 : ∀ m : M1, (ψ0 m).1.1 ∈ e₀.baseSet)
    (heq0 : ∀ m : M1, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ0 m).1.1
      (famEq S φ I (ψ0 m).1 (ψ0 m).2))).2 = m.val.1)
    (M : Opens (VFC.Rn r × (BA).Regular I)) (h0M : ((0 : VFC.Rn r), y) ∈ M)
    (j : C(M, M1)) (hj : ∀ m : M, (j m).val = m.val) (hjo : Topology.IsOpenEmbedding j)
    (hjsrc : ∀ m : M, (ψ0 (j m)).1.1 ∈ (chartAt (VFC.Rn n) z.val.1).source)
    (ιM : C(M, VFC.Rn r × (BA).Regular I)) (hιM : ∀ m : M, ιM m = m.val)
    (χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (BA).lab I))
    (hχ : ∀ m : M, χ m =
      ((chartAt (VFC.Rn n) z.val.1 (ψ0 (j m)).1.1 - chartAt (VFC.Rn n) z.val.1 z.val.1,
        EuclideanSpace.single (0 : Fin 1) (((ψ0 (j m)).1.2 : ℝ) - (z.val.2 : ℝ))),
        obsE (S := S) (hv := hv) I (ψ0 (j m)).2))
    (mι : Set.MapsTo ιM {(⟨((0 : VFC.Rn r), y), h0M⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
    (mχ : Set.MapsTo χ {(⟨((0 : VFC.Rn r), y), h0M⟩ : M)}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (BA).lab I))}ᶜ)
    (k : ℕ) (h1 : r + GA.regDim (BA) I = k) (h2 : n + 1 + GA.dimE (BA).lab I = k)
    (f : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (w : GA.ObsLine (BA).lab I R) (ε : vectorOrientation R r (E z.val.1))
    (a : HA.pointH R (⟨((0 : VFC.Rn r), y), h0M⟩ : M) k)
    (ha : HA.pointMap R (⟨((0 : VFC.Rn r), y), h0M⟩ : M) ((0 : VFC.Rn r), y) k ιM mι a =
      HA.relCast R (congrArg (HA.pointH R ((0 : VFC.Rn r), y)) h1)
        (HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (BA) I)
          (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
              (orientationMap R r (e₀.continuousLinearEquivAt ℝ z.val.1 hze) ε) ⊗ₜ[R]
            (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (f w)))) :
    HA.pointMap R (⟨((0 : VFC.Rn r), y), h0M⟩ : M)
        (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (BA).lab I)) k χ mχ a =
      HA.relCast R
        (congrArg (HA.pointH R
          (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : GA.E (BA).lab I))) h2)
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : VFC.Rn 1))
          (0 : GA.E (BA).lab I) (n + 1) (GA.dimE (BA).lab I)
          (HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
              (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
                  (orientationMap R n
                    ((trivializationAt (VFC.Rn n) (TangentFibre n B)
                        z.val.1).continuousLinearEquivAt ℝ z.val.1
                      (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                        z.val.1))
                    (KK f ε)) ⊗ₜ[R]
                HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1)) ⊗ₜ[R]
            w)) := by
  have hψz : Topology.IsOpenEmbedding (ψ0.comp j) := hψ0.comp hjo
  have h0' : ∀ q : M, q.val.1 = 0 → (ψ0.comp j) q = cylPoint S φ hv I q.val.2 := by
    intro q hq
    have h := h0ψ (j q) (by rw [hj]; exact hq)
    rw [hj] at h
    exact h
  have hbase' : ∀ q : M, ((ψ0.comp j) q).1.1 ∈ e₀.baseSet ∧
      ((ψ0.comp j) q).1.1 ∈ (chartAt (VFC.Rn n) z.val.1).source :=
    fun q => ⟨hbase0 (j q), hjsrc q⟩
  have heq' : ∀ q : M, (e₀ (TotalSpace.mk' (VFC.Rn r) ((ψ0.comp j) q).1.1
      (famEq S φ I ((ψ0.comp j) q).1 ((ψ0.comp j) q).2))).2 = q.val.1 :=
    fun q => (heq0 (j q)).trans (congrArg Prod.fst (hj q))
  exact hKK e₀ hze M h0M (ψ0.comp j) hψz h0' hbase' heq' ιM hιM χ (fun q => hχ q) mι mχ
    k h1 h2 f w ε a ha

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The frame relation gives the chart relation along any product structure through the point. -/
theorem chartRel_of_isCylFrame (l : HA.RelativeShuffleLeibniz R) (I : Finset ι)
    (z : ↥(famZeros S)) (y : (BA).Regular I)
    (p : GA.Foot (BA).transitions ∅ I y.val ((BA).base z)) (hy : y.val ∉ (BA).charts.bd I)
    (KK : (GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R) ≃ₗ[R]
      (vectorOrientation R r (E z.val.1) →ₗ[R] vectorOrientation R n (TangentFibre n B z.val.1)))
    (hKK : IsCylFrame l I z y p hy KK)
    (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] (hze : z.val.1 ∈ e₀.baseSet)
    (M1 : Opens (VFC.Rn r × (BA).Regular I))
    (ψ0 : C(M1, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) (hψ0 : Topology.IsOpenEmbedding ψ0)
    (h0ψ : ∀ m : M1, m.val.1 = 0 → ψ0 m = cylPoint S φ hv I m.val.2)
    (hbase0 : ∀ m : M1, (ψ0 m).1.1 ∈ e₀.baseSet)
    (heq0 : ∀ m : M1, (e₀ (TotalSpace.mk' (VFC.Rn r) (ψ0 m).1.1
      (famEq S φ I (ψ0 m).1 (ψ0 m).2))).2 = m.val.1)
    {D : Type} [TopologicalSpace D] [T2Space D] (p00 : D)
    (b2 : HA.pointH R p00 (r + GA.regDim (BA) I))
    (Λ1 : C(D, M1)) (hΛinj : Function.Injective Λ1) (hΛ0 : (Λ1 p00).val = ((0 : VFC.Rn r), y))
    (τ : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (ε : vectorOrientation R r (E z.val.1))
    (ψO : R ≃ₗ[R] HA.pointH R (0 : GA.E (BA).lab I) (GA.dimE (BA).lab I))
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (heT : eT 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1))
    (hb : ∀ m : Set.MapsTo (fun q => (Λ1 q).val) {p00}ᶜ {((0 : VFC.Rn r), y)}ᶜ,
      HA.pointMap R p00 ((0 : VFC.Rn r), y) (r + GA.regDim (BA) I)
        ⟨fun q => (Λ1 q).val, continuous_subtype_val.comp Λ1.continuous⟩ m b2 =
      HA.pointCross R l (0 : VFC.Rn r) y r (GA.regDim (BA) I)
        (orientPoint R r (e₀.continuousLinearEquivAt ℝ z.val.1 hze) ε ⊗ₜ[R]
          (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ (ψO 1)))) :
    ChartRel R (r + GA.regDim (BA) I) p00 b2
      (fun q => cylPsi (S := S) (hv := hv) I ψ0 (Λ1 q)) z.val
      (modelClass R l (GA.dimE (BA).lab I) (reg_add_rank_cyl I y).symm ψO eT z.val.1
        (KK τ ε)) := by
  classical
  have yv : cylPoint S φ hv I y = (z.val, 0) := foot_point_cyl I z y p
  refine chartRel_of_local R (F := VFC.Rn r) (Y := (BA).Regular I) (W := GA.E (BA).lab I)
    (r + GA.regDim (BA) I) p00 b2 z.val y 0 M1 (cylPsi (S := S) (hv := hv) I ψ0)
    (cylPsi_injective I ψ0 hψ0.injective)
    (fun m hm => cylPsi_zero I ψ0 m z.val ((h0ψ m (congrArg Prod.fst hm)).trans
      ((congrArg (cylPoint S φ hv I) (congrArg Prod.snd hm)).trans yv)))
    Λ1 hΛinj hΛ0 _ hb _
    (fun M h0M j hj hjo hjsrc ιM hιM χ hχ mι mχ a ha => ?_)
  exact to_modelClass R l (GA.dimE (BA).lab I) (reg_add_rank_cyl I y).symm ψO eT heT z.val.1
    (KK τ ε) _
    (cyl_frame_step l I z y p hy KK hKK e₀ hze M1 ψ0 hψ0 h0ψ hbase0 heq0 M h0M j hj hjo hjsrc
      ιM hιM χ hχ mι mχ (r + GA.regDim (BA) I) rfl (reg_add_rank_cyl I y).symm τ (ψO 1) ε a
      (to_frame_input l r (GA.regDim (BA) I) y (e₀.continuousLinearEquivAt ℝ z.val.1 hze) ε
        ((eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ (ψO 1))) _ ha))

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end
