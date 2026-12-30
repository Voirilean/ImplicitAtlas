import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse.Proof

/-!
# Small autonomous Morse Hamiltonian flow and constant-cap Conley–Zehnder index

Establishes that for any Morse function `H₀` on a closed symplectic manifold `(M, ω)` with
compatible almost complex structure `J₀`, there exists `δ > 0` such that for every `ε ∈ (0, δ)`,
there is an autonomous Hamiltonian `H` representing `smallMorse H₀ ε = ε * H₀` and a flow
`flow : Flow H` satisfying `AutonomousMorseInput (smallMorse H₀ ε) H flow`, such that every
constant critical orbit with constant capping disk has Conley–Zehnder index `MC.morseIndex E H₀ y`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance 2000] t2_normed

namespace ImplicitAtlas.Full.HF.SmallMorseGenerators

section Scaling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

private lemma contDiffAt_chart_comp {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (p : X) :
    ContDiffAt ℝ ∞ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f p := hf p
  rw [contMDiffAt_iff] at h1
  exact h1.2.contDiffAt (by
    change Set.range (id : E → E) ∈ 𝓝 (chartAt E p p)
    simp only [Set.range_id, Filter.univ_mem])

private lemma fderiv_smallMorse_chart {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (p : X) :
    ∀ᶠ y in 𝓝 (chartAt E p p),
      fderiv ℝ (fun v : E => smallMorse f ε ((chartAt E p).symm v)) y =
        ε • fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) y := by
  have hcd : ContDiffAt ℝ 1 (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) :=
    (contDiffAt_chart_comp hf p).of_le (by simp)
  have hdiff : ∀ᶠ y in 𝓝 (chartAt E p p),
      DifferentiableAt ℝ (fun v : E => f ((chartAt E p).symm v)) y :=
    (hcd.eventually (by simp)).mono fun y hy => hy.differentiableAt le_rfl
  refine hdiff.mono fun y hy => ?_
  change fderiv ℝ (fun v : E => ε * f ((chartAt E p).symm v)) y = _
  exact fderiv_const_mul hy ε

theorem criticalLocus_smallMorse {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (hε : 0 < ε) :
    MC.criticalLocus E (smallMorse f ε) = MC.criticalLocus E f := by
  ext p
  simp only [MC.criticalLocus, Set.mem_setOf_eq]
  rw [(fderiv_smallMorse_chart hf p).self_of_nhds]
  constructor
  · intro h
    ext v
    have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) h
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
      mul_eq_zero, ne_of_gt hε, false_or] at hv
    exact hv
  · intro h
    rw [h, smul_zero]

theorem hessian_smallMorse {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    {ε : ℝ} (p : X) :
    MC.hessian E (smallMorse f ε) p = ε • MC.hessian E f p := by
  unfold MC.hessian
  rw [Filter.EventuallyEq.fderiv_eq (fderiv_smallMorse_chart hf p)]
  have h2 : ContDiffAt ℝ 2 (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) :=
    (contDiffAt_chart_comp hf p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun v : E => f ((chartAt E p).symm v)))
      (chartAt E p p) :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  exact fderiv_const_smul hd2 ε

theorem isMorse_smallMorse {f : X → ℝ} (hm : MC.IsMorse E f) {ε : ℝ} (hε : 0 < ε) :
    MC.IsMorse E (smallMorse f ε) := by
  refine ⟨contMDiff_const.mul hm.1, ?_⟩
  intro p hp
  rw [criticalLocus_smallMorse hm.1 hε] at hp
  intro v w hvw
  rw [hessian_smallMorse hm.1 p, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply] at hvw
  apply hm.2 p hp
  ext u
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L u) hvw
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hu
  exact mul_left_cancel₀ (ne_of_gt hε) hu

end Scaling

section ConstantCap

/-- For sufficiently small `ε > 0`, `smallMorse H₀ ε` admits an autonomous Hamiltonian `H` and
flow `flow : Flow H` satisfying `AutonomousMorseInput`, such that every constant critical orbit
equipped with the constant capping disk has Conley–Zehnder index equal to `MC.morseIndex E H₀ y`. -/
theorem smallMorse_constantCap_cz
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    (M : GW.ClosedSymplectic E X) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ)
    (hM : MC.IsMorse E H₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ (H : Hamiltonian M) (flow : Flow H),
        AutonomousMorseInput (smallMorse H₀ ε) H flow ∧
        ∀ (D : DiskChain) (x : X) (p : P_H D H x) (y : X),
          y ∈ MC.criticalLocus E H₀ →
          p.val.base.loop = (fun _ => y) →
          (∃ u : Cap p.val.base.loop, capClass D u = p.val.cap ∧
            ∀ z : CappingDisk, u.val z = y) →
          conleyZehnder D flow p (MC.morseIndex E H₀ y : ℤ) := by
  have hf := hM.1
  letI := M.symp.manifold
  haveI := M.symp.finite
  haveI := M.compact
  haveI := M.hausdorff
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set Z := fun x => AN.hamiltonianField M.symp H₀ x with hZdef
  have hZ := contMDiff_hamiltonian M H₀ hf
  have hZ1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x => (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) X)) := hZ.of_le (by exact_mod_cast le_top)
  obtain ⟨φ, h0, hφ, hg, hs⟩ := exists_flow Z hZ
  have hcrit : ∀ p, p ∈ MC.criticalLocus E H₀ ↔ Z p = 0 := by
    intro p
    rw [mem_criticalLocus_iff M J₀ H₀ hf]
    change J₀.val.ac.endo p (Z p) = 0 ↔ Z p = 0
    constructor
    · intro h
      have := J₀.val.ac.sq p (Z p)
      rw [h, map_zero] at this
      exact neg_eq_zero.mp this.symm
    · intro h
      rw [h, map_zero]
  have hfix : ∀ q, Z q = 0 → ∀ s, φ s q = q := by
    intro q hq s
    have hconst : IsIntegralCurve (fun _ : ℝ => q) Z := by
      intro t
      have h : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => q) t
          (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, E) q) := hasMFDerivAt_const q t
      have e : ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q : E)) = (0 : ℝ →L[ℝ] E) := by
        refine ContinuousLinearMap.ext fun a => ?_
        change a • (Z q : E) = 0
        rw [hq]
        exact smul_zero a
      change HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => q) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q : E))
      rw [e]
      exact h
    exact congrFun (isIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hZ1 (hφ q) hconst (h0 q)) s
  have hcurve : ∀ (ε : ℝ) (τ : ℝ → ℝ), (∀ s, HasDerivAt τ ε s) → ∀ (s : ℝ) (x : X),
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => φ (τ s) x) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (AN.hamiltonianField M.symp (fun y => ε * H₀ y) (φ (τ s) x))) := by
    intro ε τ hτ s x
    have h := (hφ x (τ s)).comp s (hτ s).hasFDerivAt.hasMFDerivAt
    refine h.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change ((1 : ℝ) • ε) • (Z (φ (τ s) x) : E) =
      (1 : ℝ) • (AN.hamiltonianField M.symp (fun y => ε * H₀ y) (φ (τ s) x) : E)
    rw [ham_smul M H₀ hf, one_smul, one_smul]
  have hlin : ∀ (ε s : ℝ), HasDerivAt (fun s : ℝ => ε * s) ε s := fun ε s => by
    simpa using (hasDerivAt_id s).const_mul ε
  have hslice : ∀ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ s) := smooth_time φ hs
  have hfin := finite_criticalLocus M H₀ hM
  set A : X → (E →L[ℝ] E) := fun p =>
    fderiv ℝ (chartField Z p) (extChartAt 𝓘(ℝ, E) p p) with hAdef
  have hAh : ∀ p ∈ MC.criticalLocus E H₀, ∀ u w : E,
      M.symp.omega p (A p u) w = MC.hessian E H₀ p u w := fun p hp u w =>
    omega_fderiv_field M H₀ hf p ((hcrit p).mp hp) u w
  have hAinj : ∀ p ∈ MC.criticalLocus E H₀, Function.Injective (A p) := by
    intro p hp
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    refine hM.2 p hp ?_
    rw [map_zero]
    refine ContinuousLinearMap.ext fun w => ?_
    have h := hAh p hp u w
    rw [hu, map_zero, LinearMap.zero_apply] at h
    exact h.symm
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (∀ x, 0 < s → φ s x = x → Z x = 0) ∧
      ∀ p ∈ MC.criticalLocus E H₀, ∀ v : E,
        NormedSpace.exp ℝ (s • A p) v = v → s = 0 ∨ v = 0 :=
    (no_short_period Z hZ φ h0 hφ hs).and
      (hfin.eventually_all.mpr fun p hp => eventually_exp_nondeg (A p) (hAinj p hp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsmall : ∀ s : ℝ, 0 < s → s < δ → (∀ x, φ s x = x → Z x = 0) ∧
      ∀ p ∈ MC.criticalLocus E H₀, ∀ v : E, NormedSpace.exp ℝ (s • A p) v = v → v = 0 := by
    intro s hs0 hsδ
    have h := hball (show dist s 0 < δ by rwa [Real.dist_eq, sub_zero, abs_of_pos hs0])
    exact ⟨fun x => h.1 x hs0, fun p hp v hv => (h.2 p hp v hv).resolve_left hs0.ne'⟩
  have hD : ∀ p, Z p = 0 → ∀ s : ℝ,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ s) p : E →L[ℝ] E) = NormedSpace.exp ℝ (s • A p) :=
    fun p hp s => mfderiv_flow Z hZ φ h0 hφ hg hs p (hfix p hp) s
  refine ⟨δ, hδ, ?_⟩
  rintro ε ⟨hε0, hεδ⟩
  let H : Hamiltonian M :=
    ⟨fun x _ => ε * H₀ x, (smooth_mul hf ε).comp contMDiff_fst⟩
  let flow : Flow H :=
    { evolution := fun t x => φ (ε * t) x
      initial := fun x => by change φ (ε * 0) x = x; rw [mul_zero, h0]
      smooth := by
        refine (hs.comp (ContMDiff.prod_mk ?_ contMDiff_snd)).contMDiffOn
        exact (ContinuousLinearMap.mul ℝ ℝ ε).contDiff.contMDiff.comp contMDiff_fst
      solves := fun x t _ => by
        have h := hcurve ε (fun s => ε * s) (hlin ε) t x
        refine ⟨h.mdifferentiableAt, ?_⟩
        rw [h.mfderiv]
        exact one_smul ℝ _
      slice := fun t _ => hslice _ }
  refine ⟨H, flow, ?_, ?_⟩
  · refine ⟨isMorse_smallMorse hM hε0, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro x e v hv
      have hxe : φ ε x = x := by simpa [timeOne, flow, mul_one] using e
      have hZx := (hsmall ε hε0 hεδ).1 x hxe
      have hxv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ε) x : E →L[ℝ] E) v = v := by
        have hfeq : timeOne flow = φ ε := by funext z; change φ (ε * 1) z = φ ε z; rw [mul_one]
        have aux : ∀ (g g' : X → X), g = g' → ∀ (e' : g x = x),
            (e' ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g x v : TangentSpace 𝓘(ℝ, E) x) = v →
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g' x : E →L[ℝ] E) v = v := by
          rintro g _ rfl e' hv'
          have key : ∀ (y : X) (e'' : y = x) (w : E),
              (e'' ▸ (w : TangentSpace 𝓘(ℝ, E) y) : TangentSpace 𝓘(ℝ, E) x) = w := by
            intro y e'' w; subst e''; rfl
          exact (key _ e' _).symm.trans hv'
        exact aux _ _ hfeq e hv
      rw [hD x hZx] at hxv
      exact (hsmall ε hε0 hεδ).2 x ((hcrit x).mpr hZx) v hxv
    · intro x
      rw [criticalLocus_smallMorse hf hε0, hcrit]
      change φ (ε * 1) x = x ↔ Z x = 0
      rw [mul_one]
      exact ⟨(hsmall ε hε0 hεδ).1 x, fun h => hfix x h ε⟩
    · intro x hx t _
      rw [criticalLocus_smallMorse hf hε0, hcrit] at hx
      exact hfix x hx (ε * t)
  · intro D x p y hy hloop ⟨u, hucap, huval⟩
    have hZy := (hcrit y).mp hy
    let u₀ : Cap p.val.base.loop :=
      ⟨ContinuousMap.const _ y, fun z => (congrFun hloop z).symm⟩
    have hu_eq : u = u₀ := Subtype.ext (ContinuousMap.ext fun z => huval z)
    have hcap₀ : capClass D u₀ = p.val.cap := hu_eq ▸ hucap
    obtain ⟨n, T, hT⟩ := exists_symplectic_frame (E := E) (M.symp.omega y)
      (J₀.val.ac.endo y).toLinearMap (M.symp.skew y) (J₀.val.ac.sq y) (J₀.property.2 y)
      (J₀.property.1 y)
    let h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun a b => MC.hessian E H₀ y a b)
      (fun a b c => by simp only [map_add, ContinuousLinearMap.add_apply])
      (fun r a b => by simp only [_root_.map_smul, ContinuousLinearMap.smul_apply])
      (fun a b c => map_add _ _ _) (fun r a b => _root_.map_smul _ _ _)
    have hsymm : ∀ a b, h a b = h b a := fun a b => hessian_symm M H₀ hf y a b
    have hnd : ∀ a, (∀ b, h a b = 0) → a = 0 := by
      intro a ha
      refine hM.2 y hy ?_
      rw [map_zero]
      exact ContinuousLinearMap.ext ha
    obtain ⟨N, P, hN, hsum, hdim, hneg, hpos⟩ :=
      exists_splitting h hsymm hnd (MC.morseIndex E H₀ y) rfl
    set B : ℝ → CZ.Mat n := fun t => T.symm.toLinearMap ∘ₗ
      (NormedSpace.exp ℝ ((t * ε) • A y)).toLinearMap ∘ₗ T.toLinearMap with hBdef
    have hindex : CZ.index B (MC.morseIndex E H₀ y : ℤ) := by
      refine regularIndex_exp (F := E) (M.symp.omega y) h (A y) (M.symp.skew y)
        (hAh y hy) hsymm ε hε0 (fun s hs0 hsε v hv => ?_) T hT N P hsum hdim hneg hpos _ hN
        B (fun _ _ => rfl)
      exact (hsmall s hs0 (lt_of_le_of_lt hsε hεδ)).2 y hy v hv
    refine ⟨u₀, n, B, hcap₀, ⟨fun _ => T, fun _ v w => hT v w,
      fun v => show Continuous (fun _ : CappingDisk =>
        (⟨y, T v⟩ : TangentBundle 𝓘(ℝ, E) X)) from continuous_const, ?_⟩, hindex⟩
    intro t _ v
    have hyt : flow.evolution t y = y := hfix y hZy (ε * t)
    have hdt : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flow.evolution t) y : E →L[ℝ] E) (T v) = T (B t v) := by
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ (ε * t)) y : E →L[ℝ] E) (T v) = _
      rw [hD y hZy]
      change _ = T (T.symm (NormedSpace.exp ℝ ((t * ε) • A y) (T v)))
      rw [T.apply_symm_apply, mul_comm ε t]
      rfl
    have key : ∀ (z : X) (w : E), z = y → w = T (B t v) →
        (⟨y, T (B t v)⟩ : TangentBundle 𝓘(ℝ, E) X) = ⟨z, w⟩ := by
      rintro z w rfl rfl; rfl
    exact key _ _ hyt hdt

end ConstantCap

end ImplicitAtlas.Full.HF.SmallMorseGenerators
