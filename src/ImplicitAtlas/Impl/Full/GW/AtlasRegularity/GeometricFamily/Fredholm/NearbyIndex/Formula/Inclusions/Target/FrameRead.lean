import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target.Rep
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Annuli
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Norm
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue

/-! Shared moving-frame smoothness, chart/normalization derivative bijectivity,
and unweighted Sobolev jet integrability helpers. -/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
  (contMDiff_norm_real contMDiff_norm_symm_real)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 800000

variable {I : Context} {g : G I} {p : g.D.P}

/-- Reading a smooth section in a smooth moving frame. -/
lemma frame_read_smooth {EX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X]
    {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    {u₀ : PlaneCoord → X} {A : PlaneCoord → EX ≃ₗ[ℝ] R} {D : Set PlaneCoord} (hD : IsOpen D)
    (hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord × R) 𝓘(ℝ, EX).tangent ∞
      (fun t => (⟨u₀ t.1, (A t.1).symm t.2⟩ : TangentBundle 𝓘(ℝ, EX) X)) (D ×ˢ univ))
    {σ : PlaneCoord → EX}
    (hσ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX).tangent ∞
      (fun n => (⟨u₀ n, σ n⟩ : TangentBundle 𝓘(ℝ, EX) X)) D) :
    ContDiffOn ℝ ∞ (fun n => A n (σ n)) D := by
  intro n₀ hn₀
  apply ContDiffAt.contDiffWithinAt
  let x₀ := u₀ n₀
  let e := trivializationAt EX (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀
  have hinc : ∀ t : R, ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × R) ∞
      (fun z : PlaneCoord => (z, t)) :=
    fun t => (contDiff_id.prod contDiff_const).contMDiff
  have hsect : ∀ t : R, ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX).tangent ∞
      (fun z => (⟨u₀ z, (A z).symm t⟩ : TangentBundle 𝓘(ℝ, EX) X)) D :=
    fun t => hsec.comp (hinc t).contMDiffOn fun z hz => ⟨hz, mem_univ _⟩
  have hu : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞ u₀ D :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, EX) : X → Type _)).comp_contMDiffOn (hsect 0)
  let V := D ∩ u₀ ⁻¹' e.baseSet
  have hV : IsOpen V := hu.continuousOn.isOpen_inter_preimage hD e.open_baseSet
  have hz₀V : n₀ ∈ V := ⟨hn₀, mem_baseSet_trivializationAt EX
    (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀⟩
  have hsnd : ContMDiffOn 𝓘(ℝ, EX).tangent 𝓘(ℝ, EX) ∞
      (fun p : TangentBundle 𝓘(ℝ, EX) X => (e p).2) e.source :=
    (contMDiffOn_snd (s := univ)).comp (e.contMDiffOn (IB := 𝓘(ℝ, EX)) (n := ∞))
      fun _ _ => mem_univ _
  let B : PlaneCoord → R →L[ℝ] EX := fun z =>
    LinearMap.toContinuousLinearMap
      ((show EX →ₗ[ℝ] EX from e.linearMapAt ℝ (u₀ z)).comp (A z).symm.toLinearMap)
  have hB : ∀ z ∈ V, ∀ t, B z t = (e ⟨u₀ z, (A z).symm t⟩).2 := by
    intro z hz t
    exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hz.2) ((A z).symm t)
  have hBcd : ContDiffOn ℝ ∞ B V := by
    refine contDiffOn_clm_apply.2 fun t => ?_
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞
        (fun z => (e ⟨u₀ z, (A z).symm t⟩).2) V :=
      hsnd.comp ((hsect t).mono inter_subset_left) fun z hz => e.mem_source.2 hz.2
    exact h1.contDiffOn.congr fun z hz => hB z hz t
  have hE : ∀ z ∈ V, ∃ E : R ≃L[ℝ] EX, B z = (E : R →L[ℝ] EX) ∧
      ∀ v : EX, E (A z v) = (e ⟨u₀ z, v⟩).2 := by
    intro z hz
    let E₁ : R ≃L[ℝ] EX := (A z).symm.toContinuousLinearEquiv
    let E₂ : EX ≃L[ℝ] EX := e.continuousLinearEquivAt ℝ (u₀ z) hz.2
    refine ⟨E₁.trans E₂, ?_, fun v => ?_⟩
    · ext t
      rw [hB z hz t]
      rfl
    · show E₂ ((A z).symm (A z v)) = _
      rw [(A z).symm_apply_apply]
      rfl
  have hread : ContDiffOn ℝ ∞ (fun n => (e ⟨u₀ n, σ n⟩).2) V := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞ (fun n => (e ⟨u₀ n, σ n⟩).2) V :=
      hsnd.comp (hσ.mono inter_subset_left) fun n hn => e.mem_source.2 hn.2
    exact h1.contDiffOn
  have hinv : ContDiffAt ℝ ∞ (fun n => ContinuousLinearMap.inverse (B n)) n₀ := by
    obtain ⟨E, hBE, -⟩ := hE _ hz₀V
    have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (R →L[ℝ] EX) → _) (B n₀) := by
      rw [hBE]
      exact contDiffAt_map_inverse E
    exact h2.comp n₀ (hBcd.contDiffAt (hV.mem_nhds hz₀V))
  refine (hinv.clm_apply (hread.contDiffAt (hV.mem_nhds hz₀V))).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz₀V] with n hn
  obtain ⟨E, hBE, hEA⟩ := hE n hn
  rw [hBE, ContinuousLinearMap.inverse_equiv, ← hEA (σ n)]
  exact (E.symm_apply_apply _).symm

/-- Every `C¹` representative `H` of `RY.sec η` belongs to `IsChartSobolevVec (core a) (k-1) 2`. -/
lemma reps_sobolev (B : BundleData I g p)
    {Ysp : Type} [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp]
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp) (η : Ysp)
    (H : B.A → PlaneCoord → I.R)
    (hHae : ∀ a, RY.sec η a =ᵐ[volume.restrict (B.bundle.S.core a)] H a) :
    ∀ a, IsChartSobolevVec (B.bundle.S.core a) (g.D.k - 1) 2 (H a) := by
  intro a i
  have hp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hae : (fun y => RY.sec η a y i) =ᵐ[volume.restrict (B.bundle.S.core a)]
      (fun y => H a y i) := (hHae a).fun_comp (fun v => v i)
  exact (aeInvariant (B.bundle.S.core a) (B.bundle.S.isOpen_core a) (g.D.k - 1) 2 hp2
    _ _ hae ((RY.mem η).2 a i)).1

lemma mfderiv_bijective_of_local_inv
    {E₁ E₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {f : M₁ → M₂} {g : M₂ → M₁} {x : M₁}
    (hf : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) g (f x))
    (hfg : g ∘ f =ᶠ[𝓝 x] id)
    (hgf : f ∘ g =ᶠ[𝓝 (f x)] id)
    (hfx : g (f x) = x) :
    Function.Bijective (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x) := by
  have hleft : (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) g (f x)).comp (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E₁) x) := by
    rw [← mfderiv_comp x hg hf, hfg.mfderiv_eq, mfderiv_id]
  have hf' : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f (g (f x)) := by rwa [hfx]
  have hright : (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f x).comp (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) g (f x)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E₂) (f x)) := by
    have hcomp := mfderiv_comp (f x) hf' hg
    rw [hfx] at hcomp
    rw [← hcomp, hgf.mfderiv_eq, mfderiv_id]
  refine ⟨fun v₁ v₂ heq => ?_, fun w => ⟨mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) g (f x) w, ?_⟩⟩
  · have hl1 := DFunLike.congr_fun hleft v₁
    have hl2 := DFunLike.congr_fun hleft v₂
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hl1 hl2
    exact hl1.symm.trans ((congrArg (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) g (f x)) heq).trans hl2)
  · have hr := DFunLike.congr_fun hright w
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hr

/-- `mfderiv (B.bundle.S.chart a) z` is bijective at every `z ∈ (B.bundle.S.chart a).source`. -/
lemma chart_mfderiv_bijective (B : BundleData I g p) (a : B.A) {z : (fibCurve g p).N}
    (hz : z ∈ (B.bundle.S.chart a).source) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (B.bundle.S.chart a) z) := by
  have hy : B.bundle.S.chart a z ∈ (B.bundle.S.chart a).target :=
    (B.bundle.S.chart a).map_source hz
  exact mfderiv_bijective_of_local_inv
    (((chart_contMDiffOn B a).contMDiffAt ((B.chart_holo a).1.mem_nhds hz)).mdifferentiableAt (by simp))
    (((chart_symm_contMDiffOn B a).contMDiffAt
      ((B.bundle.S.isOpen_target a).mem_nhds hy)).mdifferentiableAt (by simp))
    (Filter.eventually_of_mem ((B.chart_holo a).1.mem_nhds hz) fun w hw => (B.bundle.S.chart a).left_inv hw)
    (Filter.eventually_of_mem ((B.bundle.S.isOpen_target a).mem_nhds hy) fun u hu => (B.bundle.S.chart a).right_inv hu)
    ((B.bundle.S.chart a).left_inv hz)

/-- `mfderiv (g.D.S.P.norm (g.D.base p)).symm q` is bijective at every `q : g.D.Riem p`. -/
lemma norm_symm_mfderiv_bijective (q : g.D.Riem p) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g.D.S.P.norm (g.D.base p)).symm q) := by
  set n := g.D.S.P.norm (g.D.base p)
  exact mfderiv_bijective_of_local_inv (f := n.symm) (g := n)
    ((contMDiff_norm_symm_real (g.D.base p)).mdifferentiable (by simp) q)
    ((contMDiff_norm_real (g.D.base p)).mdifferentiable (by simp) (n.symm q))
    (Filter.Eventually.of_forall fun x => n.apply_symm_apply x)
    (Filter.Eventually.of_forall fun x => n.symm_apply_apply x)
    (n.apply_symm_apply q)

lemma local_mat_mulVec_sub_eq {α : Type*} [Fintype α]
    (N J : Matrix α α ℝ) (v : α → ℝ) (c₀ c₁ : ℝ) (i : α) :
    ∑ j : α, N i j * (c₀ • v - c₁ • J.mulVec v) j =
      ∑ m : Fin 2 × α, (if m.1 = 0 then c₀ * N i m.2 - c₁ * (N * J) i m.2 else 0) * v m.2 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, zero_mul, Finset.sum_const_zero,
    add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    sub_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by ring
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

/-- Evaluating `formOfRep B H` at `toRiem g p z` on a tangent vector `v = (c₀ + c₁ i) * chartDir0`. -/
lemma formOfRep_chart_eval (B : BundleData I g p) (H : B.A → PlaneCoord → I.R)
    (hcompat : ∀ a b, ∀ y ∈ B.bundle.S.core a,
      (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source →
      B.bundle.S.chart b ((B.bundle.S.chart a).symm y) ∈ B.bundle.S.core b →
      H b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
        Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (H a y))
    (a : B.A) (z : (fibCurve g p).N) (y : PlaneCoord)
    (hza : z ∈ (B.bundle.S.chart a).source)
    (hch : B.bundle.S.chart a z = y)
    (hya : y ∈ B.bundle.S.core a)
    (hreg : ((g.D.norm p).ν (toRiem g p z)).val ∈ g.D.reg)
    (v : ℂ) (c₀ c₁ : ℝ)
    (hv : v = ((c₀ : ℂ) + (c₁ : ℂ) * Complex.I) * chartDir0 B a y) :
    formOfRep B H (toRiem g p z) v =
      B.e a z (c₀ • H a y - c₁ • (B.bundle.J.J a y).mulVec (H a y)) := by
  have hyt : y ∈ (B.bundle.S.chart a).target :=
    (B.bundle.S.relCompact_core a).2 (subset_closure hya)
  have hne : chartDir0 B a y ≠ 0 := chartDir0_ne_zero B a hyt
  have hdiv : v / chartDir0 B a y = (c₀ : ℂ) + (c₁ : ℂ) * Complex.I := by
    rw [hv, mul_div_cancel_right₀ _ hne]
  have hre : (v / chartDir0 B a y).re = c₀ := by rw [hdiv]; simp
  have him : (v / chartDir0 B a y).im = c₁ := by rw [hdiv]; simp
  have hfc := formOfRep_eq_chart B H hcompat a hza (by rwa [hch]) hreg v
  have hJeq : I.J.ac.endo (g.u p ((g.D.norm p).ν (toRiem g p z))) (B.e a z (H a y)) =
      B.e a z ((B.bundle.J.J a y).mulVec (H a y)) := by
    have h := B.e_J a z hza (H a y)
    rw [hch] at h
    exact (congrArg (fun q' => I.J.ac.endo q' (B.e a z (H a y)))
      (fibMap_eq_u_norm_nu g p z).symm).trans h.symm
  rw [hfc]
  simp only [chartFormAt]
  rw [hch, hre, him, hJeq, map_sub, _root_.map_smul, _root_.map_smul]

/-- From `IsChartSobolevVec V k 2 f` and `HasCovJet V 0 k f G`, the unweighted jet sum
`∑ j ∈ range (k+1), (pieceJets 0 f G x j)^2` is integrable on `V`. -/
lemma integrableOn_jetSum_of_sobolev {ι : Type} [Fintype ι] {V : Set PlaneCoord}
    (hV : IsOpen V) {k : ℕ} {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hsob : IsChartSobolevVec V k 2 f) (hG : HasCovJet V 0 k f G) :
    IntegrableOn (fun x => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G x j) ^ 2) V volume := by
  have hsq : ∀ (x : PlaneCoord) (j : ℕ),
      (pieceJets 0 f G x j) ^ 2 =
        if j = 0 then ∑ i, (f x i) ^ 2
        else ∑ w : Fin j → Fin 2, ∑ i, (G (List.ofFn w) x i) ^ 2 := by
    intro x j
    cases j with
    | zero =>
      simp only [pieceJets, frameNormSq, sub_zero, ↓reduceIte]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    | succ j =>
      simp only [pieceJets, covTensorNormSq, frameNormSq, Nat.succ_ne_zero, ↓reduceIte]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => sq_nonneg _)]
  obtain ⟨G', hG', hG'_mem⟩ := (ordered_iff hV).mpr hsob
  have hG_mem : ∀ (w : List (Fin 2)), w.length ≤ k → ∀ i : ι,
      IntegrableOn (fun x => (G w x i) ^ 2) V volume := by
    intro w hw i
    have hae : (fun x => G' w x i) =ᵐ[volume.restrict V] (fun x => G w x i) :=
      (wordUnique hV w (hG' w hw) (hG w hw)).fun_comp (fun v => v i)
    have hL2 : Memℒp (fun x => G w x i) 2 (volume.restrict V) :=
      (hG'_mem w hw i).ae_eq hae
    exact hL2.integrable_sq
  have hf_mem : ∀ i : ι, IntegrableOn (fun x => (f x i) ^ 2) V volume := by
    intro i
    have hae : (fun x => G [] x i) =ᵐ[volume.restrict V] (fun x => f x i) :=
      ((hG [] (Nat.zero_le k)).symm).fun_comp (fun v => v i)
    exact ((hG_mem [] (Nat.zero_le k) i).congr_fun_ae
      (hae.mono fun x hx => by simp [hx]))
  refine integrable_finset_sum _ fun j hj => ?_
  have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have heq : (fun x => (pieceJets 0 f G x j) ^ 2) =
      fun x => if j = 0 then ∑ i, (f x i) ^ 2
        else ∑ w : Fin j → Fin 2, ∑ i, (G (List.ofFn w) x i) ^ 2 :=
    funext fun x => hsq x j
  rw [heq]
  by_cases hj0 : j = 0
  · simp only [if_pos hj0]
    exact integrable_finset_sum _ fun i _ => hf_mem i
  · simp only [if_neg hj0]
    exact integrable_finset_sum _ fun w _ => integrable_finset_sum _ fun i _ =>
      hG_mem (List.ofFn w) (by rw [List.length_ofFn]; exact hjle) i

lemma wide_isOpen_local (a : ℂ) : IsOpen (wide a) := by
  have hc1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h1 : IsOpen {y : PlaneCoord | -1 / 4 < y 1} := isOpen_lt continuous_const hc1
  by_cases ha : a = 0
  · have : wide a = {y | -1 / 4 < y 1} := by ext y; simp [wide, ha]
    rw [this]; exact h1
  · have : wide a = {y | -1 / 4 < y 1} ∩ {y | y 1 < 6 * length a + 1 / 4} := by
      ext y; simp [wide, ha]
    rw [this]; exact h1.inter (isOpen_lt hc1 continuous_const)

lemma valid_mem_wide_local {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) : y ∈ wide a :=
  ⟨by have := hy.1; linarith, hy.2.imp id fun h => by linarith⟩

lemma disc_shift_local (y : PlaneCoord) : disc (y + planeDir 0) = disc y := by
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have hl : logDisc (y + planeDir 0) = logDisc y - 2 * Real.pi * Complex.I := by
    apply Complex.ext
    · change -((y + planeDir 0) 1) = (logDisc y - 2 * Real.pi * Complex.I).re
      rw [h1]; simp [logDisc]
    · change -(2 * Real.pi * ((y + planeDir 0) 0)) = (logDisc y - 2 * Real.pi * Complex.I).im
      rw [h0]; simp [logDisc]; ring
  rw [disc_exp, disc_exp, hl, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Compact rectangle `[0, 1] × [a, b]` in `PlaneCoord`. -/
def box2Local (a b : ℝ) : Set PlaneCoord :=
  (fun q : ℝ × ℝ => !₂[q.1, q.2]) '' (Icc 0 1 ×ˢ Icc a b)

lemma isCompact_box2Local (a b : ℝ) : IsCompact (box2Local a b) := by
  refine (isCompact_Icc.prod isCompact_Icc).image ?_
  exact (PiLp.continuous_equiv_symm 2 _).comp (continuous_pi fun i => by
    fin_cases i
    exacts [continuous_fst, continuous_snd])

lemma mem_box2Local {a b : ℝ} {x : PlaneCoord} (h0 : x 0 ∈ Icc (0 : ℝ) 1)
    (h1 : x 1 ∈ Icc a b) : x ∈ box2Local a b := by
  refine ⟨(x 0, x 1), ⟨h0, h1⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
