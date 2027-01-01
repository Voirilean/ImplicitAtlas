import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedModel
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Transfer

/-!
# Freezing the marked points (reduction of `INDEX_WEIGHTED`)

For `p` near `0` the subspace of the nearby domain on which the obstruction coefficient vanishes
and the field vanishes at the central marked points is closed of finite codimension. On it the
marked points do not move, so it suffices to prove the Fredholm property there.
-/

noncomputable section
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Weighted
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} (w : W g)

theorem coeff_eq_zero_of_mem {p : g.D.P} {ξ : (w.f p).X} (hξ : ξ ∈ frozen w p) :
    w.coeff p ξ = 0 :=
  congrArg Prod.fst (LinearMap.mem_ker.1 hξ)

theorem fld_pts_of_mem {p : g.D.P} {ξ : (w.f p).X} (hξ : ξ ∈ frozen w p) (i : Fin I.r) :
    w.fld p ξ (w.pts p 0 i) = 0 :=
  congrFun (congrArg Prod.snd (LinearMap.mem_ker.1 hξ)) i

/-- The marked points do not move along the frozen subspace. -/
theorem pts_smul_eq {p : g.D.P} (heq : w.EquationAt p) {ξ : (w.f p).X}
    (h0 : (0 : (w.f p).X) ∈ w.dom p) (hξ : ξ ∈ frozen w p) {s : ℝ}
    (hs : s • ξ ∈ w.dom p) : w.pts p (s • ξ) = w.pts p 0 := by
  obtain ⟨_, h0pts, _⟩ := heq.1 0 h0
  obtain ⟨_, hspts, _⟩ := heq.1 _ hs
  funext i
  have hq : w.fld p ξ (w.pts p 0 i) = 0 := fld_pts_of_mem w hξ i
  have hmap : (w.tuple p (s • ξ)).map (w.pts p 0 i) = (w.tuple p 0).map (w.pts p 0 i) := by
    change g.tube.exp (g.u p (w.pts p 0 i)) (w.fld p (s • ξ) (w.pts p 0 i))
      = g.tube.exp (g.u p (w.pts p 0 i)) (w.fld p 0 (w.pts p 0 i))
    have h1 : w.fld p (s • ξ) (w.pts p 0 i) = 0 := by
      rw [map_smul, Pi.smul_apply, hq, smul_zero]
    have h2 : w.fld p 0 (w.pts p 0 i) = 0 := by
      rw [map_zero, Pi.zero_apply]
    rw [h1, h2]
  refine (hs.2.2.2 i).unique ⟨(hspts i).1, (hspts i).2.1⟩ ⟨(h0pts i).1, ?_⟩
  exact (congrArg (fun y => y ∈ (g.D.S.input.Dpt i).interior) hmap).mpr (h0pts i).2.1

theorem core_subset_compl_middle (p : g.D.P) :
    g.c.core p ⊆ (g.c.middle p (Real.exp (-1/4)))ᶜ := by
  have hle : Real.exp (-1/4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  intro q hq hmid
  apply hq
  obtain ⟨j, z, hz, hzq⟩ := hmid
  exact ⟨j, z, ⟨hz.1, lt_of_lt_of_le hz.2.1 hle, lt_of_lt_of_le hz.2.2 hle⟩, hzq⟩

/-- For nearby parameters the frozen subspace is closed of finite codimension. -/
theorem eventually_frozen (hg : g.Good) (hemb : w.Embedded)
    (heqs : ∀ᶠ p in 𝓝 (0 : g.D.P), w.EquationAt p) :
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      IsClosed (frozen w p : Set (w.f p).X) ∧
        FiniteDimensional ℝ ((w.f p).X ⧸ frozen w p) := by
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
  constructor
  · choose M hM using hbound
    have hcont : ∀ i : Fin I.r, Continuous fun ξ : (w.f p).X => w.fld p ξ (w.pts p 0 i) :=
      fun i => (((LinearMap.proj (R := ℝ) (φ := fun _ : g.D.C p => I.V) (w.pts p 0 i)).comp
        (w.fld p)).mkContinuous (M i) (hM i)).continuous
    have hc : Continuous (constraint w p) :=
      (w.coeff p).continuous.prod_mk (continuous_pi hcont)
    have hset : (frozen w p : Set (w.f p).X) = constraint w p ⁻¹' {0} := by
      ext ξ
      simp [frozen]
    rw [hset]
    exact isClosed_singleton.preimage hc
  · exact (constraint w p).quotKerEquivRange.symm.finiteDimensional

/-- It suffices to prove the Fredholm condition on the frozen subspace. -/
theorem nearbyFredholm_of_frozen
    (h : ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), fredholmCondition ((w.f p).D.comp (frozen w p).subtypeL)) :
    ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D := by
  intro I g w hg hw
  have hemb : w.Embedded := hw.2.2.2.2.1
  have heqs : ∀ᶠ p in 𝓝 (0 : g.D.P), w.EquationAt p := hw.2.2.2.2.2.mono fun _ h => h.2.1
  filter_upwards [h I g w hg hw, eventually_frozen w hg hemb heqs] with p hp hfr
  haveI : CompleteSpace (w.f p).X := hw.1 p
  haveI := hfr.2
  exact (fredholmCondition_iff_isFredholmOperator _).1
    (fredholmCondition_of_restrict (w.f p).D (frozen w p) hfr.1 hp)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted
