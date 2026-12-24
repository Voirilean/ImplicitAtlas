import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Basic
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Deriv
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Complex
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.FixedFinite.Basic
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.Basic
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.DiscreteSubgroup.Basic
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.SurfaceTopology.Basic
import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.H1Torus.Basic

/-!
# Finiteness of automorphisms of a pointed compact Riemann surface

For a compact connected Riemann surface `K` of genus `g` and a finite set `S` with
`2g + |S| > 2`, only finitely many biholomorphisms fix `S` pointwise.  Infinitely many would give a
nontrivial holomorphic `ℂ`-flow fixing `S` (`automorphismFlow`); the orbit of a moving point is
open, the complement of the fixed set is a single orbit `ℂ / Γ` with `Γ` discrete, and the three
types of `Γ` contradict either the genus or the number of fixed points.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Chart
open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Complex
open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Deriv

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

theorem finite_fixing (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K] (S : Finset K)
    (hst : 2 < 2 * (Module.finrank ℚ (VFC.HQ 1 K) / 2) + S.card) :
    Set.Finite {e : K ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ K | ∀ s ∈ S, e s = s} := by
  by_contra hinf
  have hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 K) ≠ 0 := by
    by_cases h : Module.finrank ℚ (VFC.HQ 1 K) = 0
    · rw [h] at hst
      exact Or.inl (by omega)
    · exact Or.inr h
  obtain ⟨Φ, hc, hx, ht, h0, hadd, hfix, hne⟩ :=
    ImplicitAtlas.Full.DM.Impl.AutomorphismFlow.automorphismFlow K S hS hinf
  set F : Set K := {y | ∀ t, Φ t y = y} with hFdef
  have hF : F.Finite := fixedSet_finite K Φ hc hx ht h0 hadd hne
  have hSF : (S : Set K) ⊆ F := fun s hs t => hfix t s hs
  obtain ⟨t1, x, hx1⟩ := hne
  have hxF : x ∉ F := fun h => hx1 (h t1)
  have hmoving : ∀ y ∉ F, ∃ t, Φ t y ≠ y := fun y hy => by
    simpa only [hFdef, mem_setOf_eq, not_forall] using hy
  have hmem : ∀ y ∉ F, ∀ t, Φ t y ∉ F := by
    intro y hy t h
    apply hy
    have e : y = Φ t y := by
      calc y = Φ (-t + t) y := by rw [neg_add_cancel, h0]
        _ = Φ (-t) (Φ t y) := hadd _ _ _
        _ = Φ t y := h (-t)
    rw [e]
    exact h
  have orbit_open : ∀ y ∉ F, IsOpenMap (fun t => Φ t y) := by
    intro y hy s hs
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t0, ht0, rfl⟩
    set α : ℂ → K := fun t => Φ t y with hα
    have hαh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α := ht y
    have hd := deriv_chartCoord_ne_zero K Φ hc hx ht h0 hadd y (hmoving y hy) t0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (hs.inter (isOpen_preimage_source hαh (α t0))) t0 ⟨ht0, mem_chart_source ℂ _⟩
    have hsub : Metric.ball t0 r ⊆ α ⁻¹' (chartAt ℂ (α t0)).source := fun z hz => (hball hz).2
    have hopen : IsOpen (chartCoord α (α t0) '' Metric.ball t0 r) :=
      isOpen_image_of_deriv_ne_zero ((differentiableOn_chartCoord hαh (α t0)).mono hsub)
        Metric.isOpen_ball Subset.rfl Metric.isOpen_ball (convex_ball t0 r).isPreconnected
        ⟨t0, Metric.mem_ball_self hr, hd⟩
    have h1 := (chartAt ℂ (α t0)).isOpen_image_symm_of_subset_target hopen
      (mapsTo_target (α t0) hsub).image_subset
    rw [image_eq_symm_image (α t0) hsub] at h1
    exact Filter.mem_of_superset (h1.mem_nhds ⟨t0, Metric.mem_ball_self hr, rfl⟩)
      (image_subset _ fun z hz => (hball hz).1)
  have hFc : IsOpen Fᶜ := hF.isClosed.isOpen_compl
  haveI : Nonempty K := ⟨x⟩
  have horb : range (fun t => Φ t x) = Fᶜ := by
    refine Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact hmem x hxF t) ?_
    set O : Set K := range (fun t => Φ t x) with hO
    have hOo : IsOpen O := (orbit_open x hxF).isOpen_range
    set W : Set K := ⋃ y ∈ Fᶜ \ O, range (fun t => Φ t y) with hW
    have hWo : IsOpen W := isOpen_biUnion fun y hy => (orbit_open y hy.1).isOpen_range
    have hdisj : Disjoint O W := by
      rw [Set.disjoint_left]
      rintro z ⟨a, rfl⟩ hz
      obtain ⟨y, hy, b, hb⟩ := mem_iUnion₂.1 hz
      apply hy.2
      refine ⟨-b + a, ?_⟩
      show Φ (-b + a) x = y
      calc Φ (-b + a) x = Φ (-b) (Φ a x) := hadd _ _ _
        _ = Φ (-b) (Φ b y) := by rw [show Φ b y = Φ a x from hb]
        _ = Φ (-b + b) y := (hadd _ _ _).symm
        _ = y := by rw [neg_add_cancel, h0]
    have hcov : Fᶜ ⊆ O ∪ W := fun y hy => by
      by_cases h : y ∈ O
      · exact Or.inl h
      · exact Or.inr (mem_iUnion₂.2 ⟨y, ⟨hy, h⟩, 0, h0 y⟩)
    exact (isConnected_compl_finite K F hF).isPreconnected.subset_left_of_subset_union hOo hWo
      hdisj hcov ⟨x, hxF, 0, h0 x⟩
  let Γ : AddSubgroup ℂ :=
    { carrier := {t | Φ t x = x}
      zero_mem' := h0 x
      add_mem' := fun {a b} ha hb => by
        show Φ (a + b) x = x
        rw [hadd, show Φ b x = x from hb]
        exact ha
      neg_mem' := fun {a} ha => by
        show Φ (-a) x = x
        calc Φ (-a) x = Φ (-a) (Φ a x) := by rw [show Φ a x = x from ha]
          _ = Φ (-a + a) x := (hadd _ _ _).symm
          _ = x := by rw [neg_add_cancel, h0] }
  have hdisc : ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, Complex.abs γ < r → γ = 0 := by
    set α : ℂ → K := fun t => Φ t x with hα
    have hαh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α := ht x
    have hα0 : α 0 = x := h0 x
    have hd := deriv_chartCoord_ne_zero K Φ hc hx ht h0 hadd x (hmoving x hxF) 0
    rw [show Φ 0 x = x from h0 x] at hd
    have h0U : (0 : ℂ) ∈ α ⁻¹' (chartAt ℂ x).source := by
      rw [mem_preimage, hα0]
      exact mem_chart_source ℂ x
    obtain ⟨r, hr, -, hinj⟩ := exists_ball_inj_of_deriv_ne_zero
      (differentiableOn_chartCoord hαh x) (isOpen_preimage_source hαh x) h0U hd
    refine ⟨r, hr, fun γ hγ hlt => hinj γ ?_ ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_eq_abs]
      exact hlt
    · show chartAt ℂ x (α γ) = chartAt ℂ x (α 0)
      rw [hα0, show α γ = x from hγ]
  let f : ℂ ⧸ Γ → ↥(Fᶜ) := Quotient.lift (fun t => (⟨Φ t x, hmem x hxF t⟩ : ↥(Fᶜ)))
    (fun a b hab => Subtype.ext (by
      have h : Φ (-a + b) x = x := QuotientAddGroup.leftRel_apply.1 hab
      show Φ a x = Φ b x
      calc Φ a x = Φ a (Φ (-a + b) x) := by rw [h]
        _ = Φ (a + (-a + b)) x := (hadd _ _ _).symm
        _ = Φ b x := by rw [add_neg_cancel_left]))
  have hfmk : ∀ t : ℂ, (f (QuotientAddGroup.mk t) : K) = Φ t x := fun _ => rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using QuotientAddGroup.induction_on with
      | _ a =>
      induction b using QuotientAddGroup.induction_on with
      | _ b =>
      refine QuotientAddGroup.eq.2 ?_
      show Φ (-a + b) x = x
      have h : Φ a x = Φ b x := congrArg Subtype.val hab
      calc Φ (-a + b) x = Φ (-a) (Φ b x) := hadd _ _ _
        _ = Φ (-a) (Φ a x) := by rw [h]
        _ = Φ (-a + a) x := (hadd _ _ _).symm
        _ = x := by rw [neg_add_cancel, h0]
    · rintro ⟨y, hy⟩
      rw [← horb] at hy
      obtain ⟨t, rfl⟩ := hy
      exact ⟨QuotientAddGroup.mk t, rfl⟩
  have hfc : Continuous f := Continuous.quotient_lift
    ((hc.comp (continuous_id.prod_mk continuous_const)).subtype_mk _) _
  have hfo : IsOpenMap f := by
    intro V hV
    have h1 : IsOpen ((fun t => Φ t x) '' (QuotientAddGroup.mk ⁻¹' V : Set ℂ)) :=
      orbit_open x hxF _ (hV.preimage continuous_quot_mk)
    have h2 : f '' V = Subtype.val ⁻¹' ((fun t => Φ t x) '' (QuotientAddGroup.mk ⁻¹' V : Set ℂ)) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        induction q using QuotientAddGroup.induction_on with
        | _ q => exact ⟨q, hq, rfl⟩
      · rintro ⟨t, htV, hty⟩
        exact ⟨QuotientAddGroup.mk t, htV, Subtype.ext hty⟩
    rw [h2]
    exact h1.preimage continuous_subtype_val
  let φ : (ℂ ⧸ Γ) ≃ₜ ↥(Fᶜ) :=
    Homeomorph.homeomorphOfContinuousOpen (Equiv.ofBijective f hbij) hfc hfo
  have hcard : S.card ≤ F.ncard := by
    rw [← Set.ncard_coe_Finset]
    exact ncard_le_ncard hSF hF
  rcases discrete_subgroup_classification Γ hdisc with h | ⟨w, hw, h⟩ | ⟨w1, w2, hw, h⟩
  · obtain ⟨eq⟩ := quotient_homeo_plane Γ h
    obtain ⟨⟨p, hp⟩, hr⟩ := surface_plane_case K F hF (φ.symm.trans eq)
    rw [hp, ncard_singleton] at hcard
    rw [hr] at hst
    omega
  · obtain ⟨eq⟩ := quotient_homeo_cylinder Γ w hw h
    obtain ⟨⟨p, q, hpq, hp⟩, hr⟩ := surface_cylinder_case K F hF (φ.symm.trans eq)
    rw [hp, ncard_pair hpq] at hcard
    rw [hr] at hst
    omega
  · haveI := quotient_compact_of_lattice Γ w1 w2 hw h
    haveI : CompactSpace ↥(Fᶜ) := φ.compactSpace
    have hFcc : IsClosed Fᶜ := (isCompact_iff_compactSpace.2 inferInstance).isClosed
    have huniv : Fᶜ = univ := IsClopen.eq_univ ⟨hFcc, hFc⟩ ⟨x, hxF⟩
    have hF0 : F = ∅ := compl_univ_iff.1 huniv
    have e : K ≃ₜ (ℂ ⧸ Γ) :=
      ((Homeomorph.Set.univ K).symm.trans (Homeomorph.setCongr huniv.symm)).trans φ.symm
    have hrank := finrank_H1_torus Γ w1 w2 hw h K e
    have hS0 : S.card = 0 := by
      rw [hF0, ncard_empty] at hcard
      omega
    omega

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
