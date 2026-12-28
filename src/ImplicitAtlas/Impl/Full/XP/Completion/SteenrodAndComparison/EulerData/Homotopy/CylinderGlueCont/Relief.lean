import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Continuity
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Frame
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Compare
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont.Relation

/-! Generic algebra, the local relief cycle of a frame and the translated chart relation. -/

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
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (relH translate_class pointMap_eq_derivative transition_deriv orientationMap_bijective
    cross_left_inj relCast_injective pointMap_castH)
open ImplicitAtlas.Full.GA.Impl.ReliefStalk (cl pr Rel cl_of pm_cl push_id)

theorem eqToIso_apply_eq_relCast (R : Type) [CommRing R] {M N : ModuleCat.{0} R} (h : M = N)
    (x : M) : (eqToIso h).toLinearEquiv x = HA.relCast R h x := by
  subst h
  rfl

/-- The standard generator of the orientation of the time coordinate. -/
theorem exists_timeGen (R : Type) [CommRing R] : ∃ eO : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1,
    eO 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1) := by
  let g := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (standardGenerator R 1))
    (standardGenerator_bijective R 1)
  refine ⟨g ≪≫ₗ (eqToIso (vectorOrientation_eq R 1 (VFC.Rn 1))).toLinearEquiv, ?_⟩
  have hg : g 1 = standardGenerator R 1 := by
    show (1 : R) • standardGenerator R 1 = _
    exact one_smul R _
  show (eqToIso (vectorOrientation_eq R 1 (VFC.Rn 1))).toLinearEquiv (g 1) = _
  rw [hg]
  exact eqToIso_apply_eq_relCast R _ _

theorem chainClass_congr {R : Type} [CommRing R] (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ)
    {b b' : P.X k} (e : b = b') (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (hb' : P.d k ((ComplexShape.down ℕ).next k) b' = 0) :
    GA.chainClass P k b hb = GA.chainClass P k b' hb' := by
  subst e
  rfl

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

/-- A frame whose value at one point is a generator produces every vector after transport. -/
theorem exists_smul_frame {R : Type} [CommRing R] {M A B C : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (K : M ≃ₗ[R] (A →ₗ[R] B)) (t0 : M) (ht : Function.Surjective fun a : R => a • t0)
    (F : B →ₗ[R] C) (hF : Function.Bijective F) (ev : R ≃ₗ[R] A) (mm : C) :
    ∃ a : R, a • F (K t0 (ev 1)) = mm := by
  obtain ⟨g, hg⟩ := hF.2 mm
  let ψ : A →ₗ[R] B := (LinearMap.toSpanSingleton R B g).comp ev.symm.toLinearMap
  obtain ⟨a, ha⟩ := ht (K.symm ψ)
  have h1 : a • K t0 = ψ := by
    rw [← map_smul, show a • t0 = K.symm ψ from ha, K.apply_symm_apply]
  have h2 : ψ (ev 1) = g := by
    show (ev.symm (ev 1)) • g = g
    rw [ev.symm_apply_apply, one_smul]
  refine ⟨a, ?_⟩
  rw [← map_smul, ← LinearMap.smul_apply, h1, h2, hg]

/-- The comparison of two frames through transports determines the second section. -/
theorem smul_frame_eq {R : Type} [CommRing R] {M A B A' B' C C' : Type} [AddCommGroup M]
    [Module R M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup A']
    [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C] [Module R C]
    [AddCommGroup C'] [Module R C']
    (K : M ≃ₗ[R] (A' →ₗ[R] B')) (t : M) (σ : A' →ₗ[R] B') (c0 : R) (ev : R ≃ₗ[R] A)
    (ev' : R ≃ₗ[R] A') (Tx : A →ₗ[R] C') (Tz : A' →ₗ[R] C') (f : C' →ₗ[R] C) (Fx : B →ₗ[R] C)
    (Fz : B' →ₗ[R] C) (hFz : Function.Injective Fz) (X : A →ₗ[R] B)
    (hfz : Fz (σ (ev' 1)) = f (Tz (ev' 1))) (hv : Tz (ev' 1) = Tx (ev 1))
    (hc0 : c0 • Fx (X (ev 1)) = f (Tx (ev 1))) (hconst : Fx (X (ev 1)) = Fz (K t (ev' 1))) :
    K (c0 • t) = σ := by
  have h : Fz (σ (ev' 1)) = Fz (c0 • K t (ev' 1)) := by
    rw [hfz, hv, ← hc0, hconst, map_smul]
  have h' := hFz h
  rw [map_smul]
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := ev'.surjective v
  have ha : ev' a = a • ev' 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [ha, map_smul, map_smul, LinearMap.smul_apply]
  exact congrArg (a • ·) h'.symm

theorem relCast_orientationMap_symm {R : Type} [CommRing R] {r : ℕ} {U : Type} [AddCommGroup U]
    [Module ℝ U] [TopologicalSpace U] (L : U ≃L[ℝ] VFC.Rn r) (g : HA.pointH R (0 : VFC.Rn r) r) :
    HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
      (orientationMap R r L ((orientPoint R r L).symm g)) = g := by
  rw [← orientPoint_apply]
  exact (orientPoint R r L).apply_symm_apply g

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- A local frame at `y0`, its relief cycle away from the boundary, and the class of that cycle. -/
theorem relief_data {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {d : ℤ}
    (A : GA.Atlas Z ι d) (hlines : GA.LocalOrientationLineFacts A R) (I : Finset ι)
    (x : Z) (y0 : A.Regular I)
    (p0 : GA.Foot A.transitions ∅ I y0.val (A.base x))
    (hy0bd : y0.val ∉ A.charts.bd I) :
    ∃ (W0 : Set (A.Regular I))
      (τ : ∀ y, y ∈ W0 → (GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R))
      (ψO : R ≃ₗ[R] GA.ObsLine A.lab I R) (K' : Set (A.Regular I))
      (Γ : (HA.singularPair R K'ᶜ).homology (GA.regDim A I)),
      IsOpen W0 ∧ y0 ∈ W0 ∧
      (∀ y (hy : y ∈ W0), Function.Surjective fun a : R => a • τ y hy) ∧
      GA.IsRegularSection A I R {zr : GA.RegularZero A I | zr.chart ∈ W0}
        (fun zr => τ zr.1.chart zr.2) ∧
      (∀ y ∈ K', y.val ∉ A.charts.bd I) ∧ y0 ∈ interior K' ∧
      ∀ (y : A.Regular I) (hyW : y ∈ W0) (z : Z)
        (_p : GA.Foot A.transitions ∅ I y.val (A.base z)) (hyK : y ∈ K')
        (hy : y.val ∉ A.charts.bd I)
        (hm : Set.MapsTo (ContinuousMap.id (A.Regular I)) K'ᶜ {y}ᶜ),
        relH R K'ᶜ {y}ᶜ (ContinuousMap.id _) hm (GA.regDim A I) Γ =
          (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom (τ y hyW (ψO 1)) := by
  classical
  obtain ⟨W0, hW0, hy0W, τ, hτ, hreg, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_local_frame
      A R hlines I y0
  obtain ⟨ψO⟩ := hlines.1 I
  have hz0 : (⟨x, y0, p0⟩ : GA.RegularZero A I).chart ∈ W0 := hy0W
  obtain ⟨Kc, hKc, hcyc⟩ := hreg ⟨⟨x, y0, p0⟩, hz0⟩
  obtain ⟨cyc, hcyc⟩ := hcyc (ψO 1)
  -- away from the boundary the relief cycle is an honest relative cycle
  obtain ⟨K', hK'def⟩ : ∃ K' : Set (A.Regular I),
      K' = Kc.1 ∩ {y | y.val ∉ A.charts.bd I} := ⟨_, rfl⟩
  have hK'bd : ∀ y ∈ K', y.val ∉ A.charts.bd I := by
    intro y h
    rw [hK'def] at h
    exact h.2
  have hK'K : ∀ y ∈ K', y ∈ Kc.1 := by
    intro y h
    rw [hK'def] at h
    exact h.1
  have hbdo : IsOpen {y : A.Regular I | y.val ∉ A.charts.bd I} :=
    (A.charts.bd_closed I).isOpen_compl.preimage continuous_subtype_val
  have hK'int : y0 ∈ interior K' := by
    rw [hK'def, interior_inter, hbdo.interior_eq]
    exact ⟨hKc, hy0bd⟩
  obtain ⟨c, hc1, hc2⟩ := rel_of_boundary (R := R) (GA.bdSetIncl A I)
    (GA.reliefBdSet A I Kc)ᶜ Kc.1ᶜ K'ᶜ (fun _ h => h) (fun y hy h => hy (hK'K y h))
    (fun y h => hK'bd _ h y.2) (GA.regDim A I) cyc.bdChain cyc.chain cyc.boundary_eq
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : (HA.singularPair R K'ᶜ).homology (GA.regDim A I),
      Γ = cl R K'ᶜ (GA.regDim A I) c := ⟨_, rfl⟩
  refine ⟨W0, τ, ψO, K', Γ, hW0, hy0W, fun y hy => (hτ y hy).2, hreg, hK'bd, hK'int,
    fun y hyW z p hyK hy hm => ?_⟩
  have h := hcyc ⟨⟨z, y, p⟩, hyW⟩ (hK'K y hyK)
  unfold GA.ReliefCycle.Represents at h
  rw [dif_neg (hK'bd y hyK)] at h
  obtain ⟨hb, h⟩ := h
  have e1 : cyc.pointChain y (hK'K y hyK) = pr R {y}ᶜ (GA.regDim A I) c := by
    unfold GA.ReliefCycle.pointChain
    rw [← hc1]
    have e0 := congrArg
      (fun g : (HA.singularFunctor R).obj (TopCat.of (A.Regular I)) ⟶
          HA.singularPair R ({y}ᶜ : Set (A.Regular I)) => g.f (GA.regDim A I) c)
      (HA.pairMap_proj R Kc.1ᶜ {y}ᶜ (ContinuousMap.id _)
        (GA.mapsTo_compl_singleton (A := A) (I := I) (K := Kc) y (hK'K y hyK)))
    exact e0.trans (congrArg _ (push_id _ _))
  have hr : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R {y}ᶜ (GA.regDim A I) c := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [← e1]
    exact hb
  have h2 := pm_cl (R := R) (A := K'ᶜ) (B := {y}ᶜ) (ContinuousMap.id _) hm hc2
  have h3 := (congrArg (cl R {y}ᶜ (GA.regDim A I)) (push_id (R := R) (GA.regDim A I) c)).trans
    ((cl_of hr).trans ((chainClass_congr _ _ e1.symm _ _).trans h.symm))
  rw [hΓ]
  exact h2.2.trans h3

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- The chart relation of the product structure translated to the point over `z`. -/
theorem chartRel_of_translate (l : HA.RelativeShuffleLeibniz R) (I : Finset ι)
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
    {V : Type} [TopologicalSpace V] [T2Space V] (Dom : Opens (VFC.Rn r × V)) (v0 : V)
    (p00 : Dom) (hp00 : p00.val = ((0 : VFC.Rn r), v0))
    (β : HA.pointH R v0 (GA.regDim (BA) I)) (b2 : HA.pointH R p00 (r + GA.regDim (BA) I))
    (g : HA.pointH R (0 : VFC.Rn r) r)
    (hb2 : ∀ m, HA.pointMap R p00 ((0 : VFC.Rn r), v0) (r + GA.regDim (BA) I)
      ⟨Subtype.val, continuous_subtype_val⟩ m b2 =
      HA.pointCross R l (0 : VFC.Rn r) v0 r (GA.regDim (BA) I) (g ⊗ₜ[R] β))
    (σ : C(V, (BA).Regular I)) (hσ0 : σ v0 = y) (hσinj : Function.Injective σ)
    (τ : GA.ObsLine (BA).lab I R →ₗ[R] GA.chartLine (BA) I y R)
    (ψO : R ≃ₗ[R] HA.pointH R (0 : GA.E (BA).lab I) (GA.dimE (BA).lab I))
    (eT : R ≃ₗ[R] HA.pointH R (0 : VFC.Rn 1) 1)
    (heT : eT 1 = HA.relCast R (vectorOrientation_eq R 1 (VFC.Rn 1)) (standardGenerator R 1))
    (hσβ : ∀ mσ : Set.MapsTo σ {v0}ᶜ {y}ᶜ,
      HA.pointMap R v0 y (GA.regDim (BA) I) σ mσ β =
        (eqToHom (GA.chartLine_of_not_bd (BA) I y hy R)).hom (τ (ψO 1)))
    (Λ1 : C(Dom, M1)) (hΛinj : Function.Injective Λ1)
    (hΛ1 : ∀ d : Dom, (Λ1 d).val = (d.val.1, σ d.val.2)) :
    ChartRel R (r + GA.regDim (BA) I) p00 b2 (fun q => cylPsi (S := S) (hv := hv) I ψ0 (Λ1 q))
      z.val
      (modelClass R l (GA.dimE (BA).lab I) (reg_add_rank_cyl I y).symm ψO eT z.val.1
        (KK τ ((orientPoint R r (e₀.continuousLinearEquivAt ℝ z.val.1 hze)).symm g))) := by
  have hΛ0 : (Λ1 p00).val = ((0 : VFC.Rn r), y) := by
    rw [hΛ1, hp00]
    exact Prod.ext rfl hσ0
  refine chartRel_of_isCylFrame (R := R) l I z y p hy KK hKK e₀ hze M1 ψ0 hψ0 h0ψ hbase0 heq0
    p00 b2 Λ1 hΛinj hΛ0 τ _ ψO eT heT (fun m => ?_)
  rw [LinearEquiv.apply_symm_apply]
  exact translate_cross R l Dom (0 : VFC.Rn r) v0 y r (GA.regDim (BA) I) g β _ p00 hp00 b2 hb2 σ
    hσ0 hσinj hσβ _ (fun d => hΛ1 d) m


end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end
