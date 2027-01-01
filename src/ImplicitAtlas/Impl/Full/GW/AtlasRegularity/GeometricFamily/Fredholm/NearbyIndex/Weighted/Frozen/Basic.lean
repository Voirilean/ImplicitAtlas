import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedParts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools.Basic

/-!
# Finite-codimension reduction to the frozen subspace

Pardon, arXiv:1309.2370v6, §B.5.2. For `p` near `0`, the subspace `FrozenSubspace w p` of
`(w.f p).X` where the obstruction coefficient vanishes and the field vanishes at all `I.r`
central marked points `w.pts p 0 i` is closed of finite codimension. Consequently, if the
restriction of `(w.f p).D` to `FrozenSubspace w p` is Fredholm, then `(w.f p).D` itself is
Fredholm.
-/

noncomputable section

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.FredholmTools
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Frozen.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

section Abstract

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace X] [CompleteSpace H]

/-- A bounded linear operator whose restriction to a closed subspace of finite codimension is
Fredholm is itself Fredholm. -/
theorem fredholmCondition_of_restrict (D : X →L[ℝ] H) (V : Submodule ℝ X)
    (hV : IsClosed (V : Set X)) [FiniteDimensional ℝ (X ⧸ V)]
    (h : fredholmCondition (D.comp V.subtypeL)) : fredholmCondition D := by
  haveI : CompleteSpace V := hV.completeSpace_coe
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_quotient_finiteDimensional hV
  let R : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - V.subtypeL.comp P
  have hRapply : ∀ x, R x = x - (P x : X) := fun x => rfl
  have hRV : V ≤ LinearMap.ker R.toLinearMap := by
    intro x hx
    have hPx : (P x : X) = x := congrArg Subtype.val (hP ⟨x, hx⟩)
    change R x = 0
    rw [hRapply, hPx, sub_self]
  haveI hRfin : FiniteDimensional ℝ (LinearMap.range R.toLinearMap) := by
    rw [← V.liftQ_mkQ R.toLinearMap hRV, LinearMap.range_comp_of_range_eq_top _ V.range_mkQ]
    infer_instance
  have hsurj : Function.Surjective P := fun v => ⟨v, hP v⟩
  have hAP : fredholmCondition ((D.comp V.subtypeL).comp P) := by
    refine ⟨?_, ?_, ?_⟩
    · have hr : Set.range ((D.comp V.subtypeL).comp P) = Set.range (D.comp V.subtypeL) :=
        hsurj.range_comp (D.comp V.subtypeL)
      rw [hr]
      exact h.1
    · haveI := h.2.1
      refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range R.toLinearMap ⊔
        (LinearMap.ker (D.comp V.subtypeL).toLinearMap).map V.subtype) ?_
      intro x hx
      refine Submodule.mem_sup.2 ⟨R x, ⟨x, rfl⟩, (P x : X), ⟨P x, hx, rfl⟩, ?_⟩
      rw [hRapply, sub_add_cancel]
    · have hr : LinearMap.range ((D.comp V.subtypeL).comp P).toLinearMap
          = LinearMap.range (D.comp V.subtypeL).toLinearMap :=
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)
      rw [hr]
      exact h.2.2
  have hDR : IsCompactOperator (fun x : X => (D.comp R) x) := by
    refine isCompactOperator_of_finiteDimensional_range (D.comp R) ?_
    have hr : LinearMap.range (D.comp R).toLinearMap
        = (LinearMap.range R.toLinearMap).map D.toLinearMap :=
      LinearMap.range_comp R.toLinearMap D.toLinearMap
    rw [hr]
    infer_instance
  have hsum : (D.comp V.subtypeL).comp P + D.comp R = D := by
    ext x
    change D (P x : X) + D (R x) = D x
    rw [← map_add, hRapply, add_sub_cancel]
  rw [← hsum]
  exact fredholmCondition_add_compact _ _ hAP hDR

end Abstract

section Geometric

variable {I : Context} {g : G I} (w : W g)

/-- The finite-dimensional linear map recording the obstruction coefficient and the field values
at the central marked points `w.pts p 0 i`. -/
def constraint (p : g.D.P) : (w.f p).X →ₗ[ℝ] g.D.S.E × (Fin I.r → I.V) :=
  (w.coeff p).toLinearMap.prod
    (LinearMap.pi fun i =>
      (LinearMap.proj (R := ℝ) (φ := fun _ : g.D.C p => I.V) (w.pts p 0 i)).comp (w.fld p))

theorem frozenSubspace_eq_ker (p : g.D.P) :
    FrozenSubspace w p = LinearMap.ker (constraint w p) := by
  ext ξ
  simp [FrozenSubspace, constraint, Prod.ext_iff, funext_iff]

theorem core_subset_compl_middle (p : g.D.P) :
    g.c.core p ⊆ (g.c.middle p (Real.exp (-1/4)))ᶜ := by
  have hle : Real.exp (-1/4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  intro q hq hmid
  apply hq
  obtain ⟨j, z, hz, hzq⟩ := hmid
  exact ⟨j, z, ⟨hz.1, lt_of_lt_of_le hz.2.1 hle, lt_of_lt_of_le hz.2.2 hle⟩, hzq⟩

/-- For nearby parameters `p`, `FrozenSubspace w p` is closed of finite codimension in
`(w.f p).X`. -/
theorem eventually_frozen (hg : g.Good) (hemb : w.Embedded)
    (heqs : ∀ᶠ p in 𝓝 (0 : g.D.P), w.EquationAt p) :
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      IsClosed (FrozenSubspace w p : Set (w.f p).X) ∧
        FiniteDimensional ℝ ((w.f p).X ⧸ FrozenSubspace w p) := by
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨C, r, hC, hr, hev⟩ := hemb
  have hD : g.D.Good := hg.1
  have hk : 6 ≤ g.D.k := hD.2.2.2.2.2.2.2.2.1
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hD.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hev, hΩ, heqs] with p hp hpΩ heq
  have h0 : (0 : (w.f p).X) ∈ w.dom p := (hp 0).1 (by rw [norm_zero]; exact hr.le)
  obtain ⟨_, h0pts, _⟩ := heq.1 0 h0
  have hbound : ∀ i : Fin I.r, ∃ M : ℝ, ∀ ξ : (w.f p).X,
      ‖w.fld p ξ (w.pts p 0 i)‖ ≤ M * ‖ξ‖ := by
    intro i
    have hmem : (w.pts p 0 i).val ∈ g.branch i := (h0pts i).1
    have hcore : w.pts p 0 i ∈ g.c.core p :=
      ((hg.2.2.2.2.2.2 p hpΩ).1 i _ (subset_closure hmem)).1
    have hdisk : w.pts p 0 i ∈ g.c.disks p 1 :=
      (hg.2.1.2 p hpΩ).2.1 (core_subset_compl_middle p hcore)
    obtain ⟨idx, z, hz, hzq⟩ := hdisk
    let A : I.V →L[ℝ] I.R := LinearMap.toContinuousLinearMap (g.frame idx z).toLinearMap
    let B : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap (g.frame idx z).symm.toLinearMap
    refine ⟨‖B‖ * C, fun ξ => ?_⟩
    have h := (hp ξ).2.2.1 idx z hz 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at h
    have hfield : g.coreField p (w.fld p ξ) idx z = A (w.fld p ξ (w.pts p 0 i)) := by
      rw [← hzq]
      rfl
    have hinv : B (A (w.fld p ξ (w.pts p 0 i))) = w.fld p ξ (w.pts p 0 i) :=
      (g.frame idx z).symm_apply_apply _
    calc ‖w.fld p ξ (w.pts p 0 i)‖ = ‖B (g.coreField p (w.fld p ξ) idx z)‖ := by
          rw [hfield, hinv]
      _ ≤ ‖B‖ * ‖g.coreField p (w.fld p ξ) idx z‖ := B.le_opNorm _
      _ ≤ ‖B‖ * (C * ‖ξ‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = ‖B‖ * C * ‖ξ‖ := (mul_assoc _ _ _).symm
  rw [frozenSubspace_eq_ker w p]
  constructor
  · choose M hM using hbound
    have hcont : ∀ i : Fin I.r, Continuous fun ξ : (w.f p).X => w.fld p ξ (w.pts p 0 i) :=
      fun i => (((LinearMap.proj (R := ℝ) (φ := fun _ : g.D.C p => I.V) (w.pts p 0 i)).comp
        (w.fld p)).mkContinuous (M i) (hM i)).continuous
    have hc : Continuous (constraint w p) :=
      (w.coeff p).continuous.prod_mk (continuous_pi hcont)
    have hset : (LinearMap.ker (constraint w p) : Set (w.f p).X) = constraint w p ⁻¹' {0} := by
      ext ξ
      simp
    rw [hset]
    exact isClosed_singleton.preimage hc
  · exact (constraint w p).quotKerEquivRange.symm.finiteDimensional

end Geometric

theorem proved : NearbyFrozenReduction := by
  intro I g w hg hw
  have hemb : w.Embedded := hw.2.2.2.2.1
  have heqs : ∀ᶠ p in 𝓝 (0 : g.D.P), w.EquationAt p := hw.2.2.2.2.2.mono fun _ h => h.2.1
  filter_upwards [eventually_frozen w hg hemb heqs] with p hfr hfred
  haveI : CompleteSpace (w.f p).X := hw.1 p
  haveI := hfr.2
  exact (fredholmCondition_iff_isFredholmOperator _).1
    (fredholmCondition_of_restrict (w.f p).D (FrozenSubspace w p) hfr.1
      ((fredholmCondition_iff_isFredholmOperator _).2 hfred))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Frozen.Basic
