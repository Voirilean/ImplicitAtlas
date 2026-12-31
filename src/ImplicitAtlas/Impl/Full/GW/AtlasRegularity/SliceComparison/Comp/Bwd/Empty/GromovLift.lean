import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

/-!
# Bidirectional Bridge Between `CurvePatch` Graph Metrics and Gromov `forgottenBall`s

Provides:
1. `exists_graphMetric`: every `CurvePatch` satisfying `patchTopology D.curves Q` admits an
   `AN.GraphMetric Q.T X` (since `Q.total` is an open finite-to-one map onto a compact metric
   space, making `Q.T` second-countable and hence `Q.T × X` metrizable);
2. `patch_to_graphClose`: forward bridge from `AN.GraphMetric Q.T X` Hausdorff closeness to
   `graphClose` in `D.product g (n + m)`;
3. `forgottenBall_to_patch`: backward bridge from `forgottenBall D b₀ ρ ε` to a nearby fibre
   `q ∈ U_B` and `J`-holomorphic map `u_b` Hausdorff-close to `u₀` in `gm`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift

section MetricConstruction

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- A `CurvePatch` satisfying `patchTopology D.curves Q` with `CompactSpace (PointedClasses g k)`
has a second-countable total space `Q.T`. -/
lemma secondCountable_total {g k : ℕ} (D : GraphMetrics X) (Q : CurvePatch g k)
    (hPatch : patchTopology D.curves Q)
    (hComp : @CompactSpace (PointedClasses g k) (D.curves.points g k).toUniformSpace.toTopologicalSpace) :
    SecondCountableTopology Q.T := by
  letI : MetricSpace (PointedClasses g k) := D.curves.points g k
  haveI : CompactSpace (PointedClasses g k) := hComp
  haveI : SecondCountableTopology (PointedClasses g k) := inferInstance
  -- Each chart source is open and second-countable.
  let U : Q.T → Set Q.T := fun w => (chartAt (TotalModel g k) w).source
  have hU_open : ∀ w, IsOpen (U w) := fun w => (chartAt (TotalModel g k) w).open_source
  have hU_sc : ∀ w, SecondCountableTopology (U w) := fun w => by
    let e := (chartAt (TotalModel g k) w).toHomeomorphSourceTarget
    exact e.isInducing.secondCountableTopology
  -- Cover `Q.total '' univ` by countably many `Q.total '' U w`.
  have hImg_open : ∀ w, IsOpen (Q.total '' U w) := fun w => hPatch.2.2.2.1 _ (hU_open w)
  obtain ⟨s, hs_count, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun w => Q.total '' U w) hImg_open
  -- For each `γ : Q.G`, `γ • ·` is a homeomorphism of `Q.T`.
  let actHomeo (γ : Q.G) : Q.T ≃ₜ Q.T :=
    { toFun := fun z => γ • z
      invFun := fun z => γ⁻¹ • z
      left_inv := fun z => inv_smul_smul γ z
      right_inv := fun z => smul_inv_smul γ z
      continuous_toFun := (Q.actT γ).continuous
      continuous_invFun := (Q.actT γ⁻¹).continuous }
  -- Countable open cover of `Q.T` by second-countable sets `(actHomeo γ) '' U w`.
  have hcover : ∀ z : Q.T, ∃ w ∈ s, ∃ γ : Q.G, z ∈ (actHomeo γ) '' U w := by
    intro z
    have hz_mem : Q.total z ∈ ⋃ w, Q.total '' U w :=
      mem_iUnion.mpr ⟨z, ⟨z, mem_chart_source (TotalModel g k) z, rfl⟩⟩
    rw [← hs_eq] at hz_mem
    rcases mem_iUnion₂.mp hz_mem with ⟨w, hw, z', hz', htot⟩
    obtain ⟨γ, hγ⟩ := (hPatch.2.2.2.2.2 z' z).mp htot
    exact ⟨w, hw, γ, z', hz', hγ⟩
  -- Build a countable topological basis of `Q.T` from bases of each `U w`.
  haveI : Countable s := hs_count.to_subtype
  haveI : Countable (s × Q.G) := inferInstance
  let B_sub : ∀ p : s × Q.G, Set (Set Q.T) := fun p =>
    letI := hU_sc p.1.1
    (fun V : Set (U p.1.1) => (actHomeo p.2) '' ((Subtype.val : U p.1.1 → Q.T) '' V)) ''
      TopologicalSpace.countableBasis (U p.1.1)
  have hB_count : (⋃ p : s × Q.G, B_sub p).Countable := by
    refine Set.countable_iUnion fun p => ?_
    letI := hU_sc p.1.1
    exact (TopologicalSpace.countable_countableBasis (U p.1.1)).image _
  have hB_basis : TopologicalSpace.IsTopologicalBasis (⋃ p : s × Q.G, B_sub p) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨p, rfl⟩, V, hV, rfl⟩
      letI := hU_sc p.1.1
      have hV_open : IsOpen V := (TopologicalSpace.isBasis_countableBasis (U p.1.1)).isOpen hV
      have hval_open : IsOpen ((Subtype.val : U p.1.1 → Q.T) '' V) :=
        (hU_open p.1.1).isOpenMap_subtype_val V hV_open
      exact (actHomeo p.2).isOpenMap _ hval_open
    · intro z W hzW hW_open
      obtain ⟨w, hw, γ, z', hz', hγ⟩ := hcover z
      let p : s × Q.G := ⟨⟨w, hw⟩, γ⟩
      letI := hU_sc w
      let W' : Set (U w) := Subtype.val ⁻¹' ((actHomeo γ) ⁻¹' W)
      have hW'_open : IsOpen W' :=
        ((hW_open.preimage (actHomeo γ).continuous).preimage continuous_subtype_val)
      have hz'_mem : (⟨z', hz'⟩ : U w) ∈ W' := by
        show (actHomeo γ) z' ∈ W
        rw [hγ]; exact hzW
      obtain ⟨V, hV_mem, hz'_V, hV_sub⟩ :=
        (TopologicalSpace.isBasis_countableBasis (U w)).mem_nhds_iff.mp (hW'_open.mem_nhds hz'_mem)
      refine ⟨(actHomeo γ) '' ((Subtype.val : U w → Q.T) '' V),
        mem_iUnion.mpr ⟨p, ⟨V, hV_mem, rfl⟩⟩,
        ⟨z', ⟨⟨z', hz'⟩, hz'_V, rfl⟩, hγ⟩, ?_⟩
      rintro _ ⟨_, ⟨y, hyV, rfl⟩, rfl⟩
      exact hV_sub hyV
  exact ⟨⟨⋃ p : s × Q.G, B_sub p, hB_count, hB_basis.eq_generateFrom⟩⟩

/-- Existence of a compatible `AN.GraphMetric Q.T X` for any `CurvePatch` with `patchTopology`. -/
theorem exists_graphMetric (M : ClosedSymplectic E X) (D : GraphMetrics X)
    {g k : ℕ} (Q : CurvePatch g k) (hPatch : patchTopology D.curves Q)
    (hComp : @CompactSpace (PointedClasses g k) (D.curves.points g k).toUniformSpace.toTopologicalSpace) :
    Nonempty (AN.GraphMetric Q.T X) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI : FiniteDimensional ℝ E := M.symp.finite
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  haveI : T2Space Q.T := Q.geom.total_hausdorff
  haveI : SecondCountableTopology Q.T := secondCountable_total D Q hPatch hComp
  haveI : ProperSpace (TotalModel g k) := FiniteDimensional.proper ℝ _
  haveI : LocallyCompactSpace Q.T := ChartedSpace.locallyCompactSpace (TotalModel g k) Q.T
  letI := TopologicalSpace.metrizableSpaceMetric (Q.T × X)
  exact ⟨⟨inferInstance, rfl⟩⟩

end MetricConstruction

section ForwardBridge

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- Forward bridge: Hausdorff-close graphs in `AN.GraphMetric Q.T X` over a compact neighborhood of
`q₀` map to `graphClose` graphs in `D.product g k` under `(p, x) ↦ (x, Q.total p)`. -/
theorem patch_to_graphClose [CompactSpace X]
    (D : GraphMetrics X) {g k : ℕ} (Q : CurvePatch g k) (hPatch : patchTopology D.curves Q)
    (gm : AN.GraphMetric Q.T X) (q₀ : Q.B)
    (u₀ : Q.F.fibre q₀ → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U_B : Set Q.B), IsOpen U_B ∧ q₀ ∈ U_B ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (b : Q.B), b ∈ U_B → ∀ (u : Q.F.fibre b → X),
          gm.hausdorffEdist (Set.range fun w : Q.F.fibre b => (w.1, u w))
            (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) < ENNReal.ofReal δ →
          letI := D.product g k
          graphClose (Set.range fun w : Q.F.fibre b => (u w, Q.total w.1))
            (Set.range fun w : Q.F.fibre q₀ => (u₀ w, Q.total w.1)) ε := by
  haveI : T2Space Q.B := Q.geom.base_hausdorff
  haveI : ProperSpace (BaseModel g k) := FiniteDimensional.proper ℝ _
  haveI : LocallyCompactSpace Q.B := ChartedSpace.locallyCompactSpace (BaseModel g k) Q.B
  obtain ⟨K_B, hKB_comp, hKB_nhds⟩ := exists_compact_mem_nhds q₀
  let U_B : Set Q.B := interior K_B
  have hUB_open : IsOpen U_B := isOpen_interior
  have hq₀_UB : q₀ ∈ U_B := mem_interior_iff_mem_nhds.mpr hKB_nhds
  have hUB_sub : U_B ⊆ K_B := interior_subset
  let K_T : Set Q.T := Q.F.proj ⁻¹' K_B
  have hKT_comp : IsCompact K_T := Q.proper K_B hKB_comp
  let K : Set (Q.T × X) := K_T ×ˢ Set.univ
  have hK_comp : IsCompact K := hKT_comp.prod isCompact_univ
  -- Define `Φ : Q.T × X → X × PointedClasses g k` by `(p, x) ↦ (x, Q.total p)`.
  let Φ : Q.T × X → X × PointedClasses g k := fun p => (p.2, Q.total p.1)
  have hΦ_cont : @Continuous (Q.T × X) (X × PointedClasses g k)
      gm.metric.toUniformSpace.toTopologicalSpace
      (D.product g k).toUniformSpace.toTopologicalSpace Φ := by
    rw [gm.compatible]
    have h1 : @Continuous (Q.T × X) (X × PointedClasses g k) _
        (@instTopologicalSpaceProd X (PointedClasses g k) _
          (D.curves.points g k).toUniformSpace.toTopologicalSpace) Φ := by
      letI := D.curves.points g k
      exact continuous_snd.prod_mk (hPatch.2.2.1.comp continuous_fst)
    have hcomp := D.compatible g k
    exact (congrArg (fun t => @Continuous (Q.T × X) (X × PointedClasses g k) _ t Φ) hcomp).mpr h1
  -- Uniform continuity of `Φ` on the compact set `K`.
  have hK_comp_m : @IsCompact (Q.T × X) gm.metric.toUniformSpace.toTopologicalSpace K := by
    rwa [gm.compatible]
  have hΦ_uc : @UniformContinuousOn (Q.T × X) (X × PointedClasses g k)
      gm.metric.toUniformSpace (D.product g k).toUniformSpace Φ K :=
    @IsCompact.uniformContinuousOn_of_continuous _ _
      gm.metric.toUniformSpace (D.product g k).toUniformSpace K Φ hK_comp_m
      (@Continuous.continuousOn _ _ gm.metric.toUniformSpace.toTopologicalSpace
        (D.product g k).toUniformSpace.toTopologicalSpace Φ K hΦ_cont)
  obtain ⟨δ, hδ_pos, hδ⟩ := (@Metric.uniformContinuousOn_iff (Q.T × X) (X × PointedClasses g k)
    gm.metric.toPseudoMetricSpace (D.product g k).toPseudoMetricSpace Φ K).mp hΦ_uc ε hε
  refine ⟨U_B, hUB_open, hq₀_UB, δ, hδ_pos, fun b hb u hhd => ?_⟩
  letI : MetricSpace (Q.T × X) := gm.metric
  letI : MetricSpace (X × PointedClasses g k) := D.product g k
  unfold AN.GraphMetric.hausdorffEdist at hhd
  have hb_K : ∀ w : Q.F.fibre b, (w.1, u w) ∈ K := fun w =>
    ⟨by change Q.F.proj w.1 ∈ K_B; rw [w.2]; exact hUB_sub hb, mem_univ _⟩
  have hq₀_K : ∀ w : Q.F.fibre q₀, (w.1, u₀ w) ∈ K := fun w =>
    ⟨by change Q.F.proj w.1 ∈ K_B; rw [w.2]; exact hUB_sub hq₀_UB, mem_univ _⟩
  constructor
  · rintro _ ⟨w, rfl⟩
    have hlt : EMetric.infEdist (w.1, u w) (Set.range fun w' : Q.F.fibre q₀ => (w'.1, u₀ w')) <
        ENNReal.ofReal δ :=
      lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem (Set.mem_range_self w)) hhd
    obtain ⟨_, ⟨w', rfl⟩, hdist⟩ := EMetric.infEdist_lt_iff.mp hlt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hdist
    exact ⟨Φ (w'.1, u₀ w'), ⟨w', rfl⟩, hδ (w.1, u w) (hb_K w) (w'.1, u₀ w') (hq₀_K w') hdist⟩
  · rintro _ ⟨w', rfl⟩
    have hhd' : EMetric.hausdorffEdist (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w))
        (Set.range fun w : Q.F.fibre b => (w.1, u w)) < ENNReal.ofReal δ := by
      rwa [EMetric.hausdorffEdist_comm]
    have hlt : EMetric.infEdist (w'.1, u₀ w') (Set.range fun w : Q.F.fibre b => (w.1, u w)) <
        ENNReal.ofReal δ :=
      lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem (Set.mem_range_self w')) hhd'
    obtain ⟨_, ⟨w, rfl⟩, hdist⟩ := EMetric.infEdist_lt_iff.mp hlt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hdist
    exact ⟨Φ (w.1, u w), ⟨w, rfl⟩, hδ (w'.1, u₀ w') (hq₀_K w') (w.1, u w) (hb_K w) hdist⟩

end ForwardBridge

section BackwardBridge

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}

/-- Pulling back a `J`-holomorphic map `b.u` along a marked curve isomorphism `κ` to `Q.F.fibre q`
yields a `J`-holomorphic map on the normalization `(Q.geom.norm q)`. -/
lemma jhol_transport {J : TameJ M} {β : H₂ X} {g n k : ℕ}
    (Q : CurvePatch g (n + k)) (q : Q.B)
    (b : StableMap J β g n)
    (κ : MarkedCurve.Iso b.domain (dropAux (n := n) (r := k) (Q.obj q).val)) :
    let u_b : Q.F.fibre q → X := fun z => b.u (κ.hom.symm ((Q.realise q).symm z))
    IsHolomorphicOnNormalization J (Q.geom.norm q).surface (Q.geom.norm q).ν u_b := by
  intro u_b
  let Φ : b.domain.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (Q.geom.norm q).surface.carrier :=
    κ.lift.trans (Q.norm q)
  have hcomp : u_b ∘ (Q.geom.norm q).ν = (b.u ∘ b.domain.curve.ν) ∘ Φ.symm := by
    funext z
    simp only [Function.comp_apply, u_b]
    have h1 : (Q.geom.norm q).ν z = Q.realise q ((Q.obj q).val.curve.ν ((Q.norm q).symm z)) := by
      rw [Q.descent q ((Q.norm q).symm z), (Q.norm q).apply_symm_apply]
    have h2 : (Q.obj q).val.curve.ν ((Q.norm q).symm z) =
        κ.hom (b.domain.curve.ν (Φ.symm z)) := by
      have := κ.hom_ν (Φ.symm z)
      change κ.hom (b.domain.curve.ν (Φ.symm z)) =
        (Q.obj q).val.curve.ν (κ.lift (Φ.symm z)) at this
      rw [this]
      congr 1
      exact (κ.lift.apply_symm_apply ((Q.norm q).symm z)).symm
    rw [h1, h2, Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · change ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u_b ∘ (Q.geom.norm q).ν)
    rw [hcomp]
    exact b.hol.1.comp (contMDiff_real_of_complex Φ.symm.contMDiff)
  · intro z v
    have hΦ_C : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.symm z (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.symm z) :=
      (Φ.symm.contMDiff.mdifferentiable le_top z).hasMFDerivAt
    have hΦ_R : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.symm z).restrictScalars ℝ) :=
      ⟨hΦ_C.1, hΦ_C.2.restrictScalars ℝ⟩
    have hΦ_j : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z ((Q.geom.norm q).surface.j z v) =
        b.domain.curve.surface.j (Φ.symm z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z v) := by
      rw [hΦ_R.mfderiv]
      let vC : TangentSpace 𝓘(ℂ, ℂ) z := v
      exact map_smul (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ.symm z) Complex.I vC
    have hdiff_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (b.u ∘ b.domain.curve.ν) (Φ.symm z) :=
      b.hol.1.mdifferentiable (by simp) _
    have hdiff_Φ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z := hΦ_R.mdifferentiableAt
    have hval : u_b ((Q.geom.norm q).ν z) = b.u (b.domain.curve.ν (Φ.symm z)) :=
      congrFun hcomp z
    have hmd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u_b ∘ (Q.geom.norm q).ν) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (b.u ∘ b.domain.curve.ν) (Φ.symm z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z) := by
      rw [hcomp]
      exact mfderiv_comp z hdiff_u hdiff_Φ
    have h0 := b.hol.2 (Φ.symm z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z v)
    dsimp only [normalizedDbar, curveDbar, AN.antilinearPart] at h0 ⊢
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u_b ∘ (Q.geom.norm q).ν) z) v =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (b.u ∘ b.domain.curve.ν) (Φ.symm z))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z) v) := by
      rw [hmd]; rfl
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u_b ∘ (Q.geom.norm q).ν) z)
        ((Q.geom.norm q).surface.j z v) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (b.u ∘ b.domain.curve.ν) (Φ.symm z))
          (b.domain.curve.surface.j (Φ.symm z) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ.symm z) v)) := by
      rw [hmd, ← hΦ_j]; rfl
    rw [h1, h2, hval]
    exact h0

/-- Backward bridge: for a rigidified stable map `(b₀, ρ)` in a holomorphic patch `Q` with
`patchTopology D.curves Q` and `AN.GraphMetric Q.T X`, every point in a small `forgottenBall`
lifts to a fibre `q ∈ U_B` with a `J`-holomorphic map `u_b` Hausdorff-close to `u₀` in `gm`. -/
theorem forgottenBall_to_patch {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (D : GraphMetrics X) (b₀ : StableMap J β g n) (ρ : DM.Rigidification b₀.domain)
    (Q : CurvePatch g (n + ρ.ℓ)) (hPatch : patchTopology D.curves Q)
    (hProj_cont : @Continuous (PointedClasses g (n + ρ.ℓ)) (StableClasses g (n + ρ.ℓ))
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (D.curves.curves g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (UniversalCurve.coarseProjQuot (markedRelation g (n + ρ.ℓ))))
    (q₀ : Q.B) (e₀ : MarkedCurve.Iso (rigidCentre b₀ ρ).curve.val (Q.obj q₀).val)
    (gm : AN.GraphMetric Q.T X)
    {U_B : Set Q.B} (hUB_open : IsOpen U_B) (hq₀_UB : q₀ ∈ U_B)
    {δ : ℝ} (hδ : 0 < δ) :
    let u₀ : Q.F.fibre q₀ → X := fun z => b₀.u (e₀.hom.symm ((Q.realise q₀).symm z))
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ forgottenBall D b₀ ρ ε,
        ∃ (b : StableMap J β g n), b.classOf = y ∧
          ∃ (q : Q.B), q ∈ U_B ∧
            ∃ (κ : MarkedCurve.Iso b.domain (dropAux (n := n) (r := ρ.ℓ) (Q.obj q).val)),
              let u_b : Q.F.fibre q → X := fun z => b.u (κ.hom.symm ((Q.realise q).symm z))
              IsHolomorphicOnNormalization J (Q.geom.norm q).surface (Q.geom.norm q).ν u_b ∧
              gm.hausdorffEdist (Set.range fun w : Q.F.fibre q => (w.1, u_b w))
                (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) < ENNReal.ofReal δ := by
  intro u₀
  haveI : CompactSpace X := M.compact
  haveI : T2Space Q.B := Q.geom.base_hausdorff
  haveI : T2Space Q.T := Q.geom.total_hausdorff
  haveI : ProperSpace (BaseModel g (n + ρ.ℓ)) := FiniteDimensional.proper ℝ _
  haveI : LocallyCompactSpace Q.B := ChartedSpace.locallyCompactSpace (BaseModel g (n + ρ.ℓ)) Q.B
  -- Step 1: Since `(rigidCentre b₀ ρ).curve` is rigid, `Q.G` acts freely at `q₀`.
  have hfree_q₀ : ∀ γ : Q.G, γ • q₀ = q₀ → γ = 1 := by
    intro γ hγ
    let i_γ : MarkedCurve.Iso (Q.obj q₀).val (Q.obj q₀).val :=
      (Q.lift γ q₀).trans (by rw [hγ]; exact MarkedCurve.Iso.refl _)
    let aut_γ : DM.automorphismGroup (markedRelation g (n + ρ.ℓ)) (rigidCentre b₀ ρ).curve.val :=
      ⟨(e₀.trans (i_γ.trans e₀.symm)).hom,
       ⟨e₀.trans (i_γ.trans e₀.symm), rfl⟩,
       (e₀.trans (i_γ.trans e₀.symm)).hom_mark⟩
    have haut : aut_γ = 1 := ρ.rigid.elim _ _
    have hhom : ∀ x, i_γ.hom x = x := fun x => by
      have h1 : aut_γ.val (e₀.hom.symm x) = e₀.hom.symm x :=
        congrArg (fun f => (f : DM.automorphismGroup _ _).val (e₀.hom.symm x)) haut
      change e₀.hom.symm (i_γ.hom (e₀.hom (e₀.hom.symm x))) = e₀.hom.symm x at h1
      rw [Equiv.apply_symm_apply] at h1
      exact e₀.hom.symm.injective h1
    have hγ_spec : γ • q₀ = q₀ ∧ ∀ x, γ • (Q.realise q₀ x).val = (Q.realise q₀ x).val := by
      refine ⟨hγ, fun x => ?_⟩
      have htr := Q.transport γ q₀ x
      have hcast : ∀ (q' : Q.B) (hq : q' = q₀) (f : MarkedCurve.Iso (Q.obj q₀).val (Q.obj q').val),
          (∀ y, (f.trans (by rw [hq]; exact MarkedCurve.Iso.refl _)).hom y = y) →
          (Q.realise q' (f.hom x)).val = (Q.realise q₀ x).val := by
        intro q' hq f hf
        subst hq
        have hfx : f.hom x = x := hf x
        rw [hfx]
      rw [htr]
      exact hcast (γ • q₀) hγ (Q.lift γ q₀) hhom
    have h1_spec : (1 : Q.G) • q₀ = q₀ ∧
        ∀ x, (1 : Q.G) • (Q.realise q₀ x).val = (Q.realise q₀ x).val :=
      ⟨one_smul _ _, fun _ => one_smul _ _⟩
    obtain ⟨γ₀, _, huniq⟩ := Q.full q₀ q₀ (MarkedCurve.Iso.refl _)
    exact (huniq γ hγ_spec).trans (huniq 1 h1_spec).symm
  -- Step 2: Shrink an open neighborhood `U_disj ⊆ U_B` of `q₀` whose `Q.G`-translates are disjoint.
  have hU_sep : ∀ γ : Q.G, γ ≠ 1 →
      ∃ W : Set Q.B, IsOpen W ∧ q₀ ∈ W ∧ ∀ b₁ ∈ W, ∀ b₂ ∈ W, γ • b₁ ≠ b₂ := by
    intro γ hγ
    have hne : γ • q₀ ≠ q₀ := fun h => hγ (hfree_q₀ γ h)
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hdisj⟩ := t2_separation hne
    let W := W₂ ∩ (fun b => γ • b) ⁻¹' W₁
    refine ⟨W, hW₂.inter (hW₁.preimage (Q.actB γ).continuous), ⟨h2, h1⟩, fun b₁ hb₁ b₂ hb₂ heq => ?_⟩
    exact Set.disjoint_left.mp hdisj (heq ▸ hb₁.2) hb₂.1
  choose W_γ hWγ_open hWγ_mem hWγ_disj using hU_sep
  let U_disj : Set Q.B := U_B ∩ ⋂ (γ : Q.G) (hγ : γ ≠ 1), W_γ γ hγ
  have hUdisj_open : IsOpen U_disj :=
    hUB_open.inter (isOpen_iInter_of_finite fun γ => isOpen_iInter_of_finite fun hγ => hWγ_open γ hγ)
  have hq₀_Udisj : q₀ ∈ U_disj :=
    ⟨hq₀_UB, mem_iInter₂.mpr fun γ hγ => hWγ_mem γ hγ⟩
  have hdisj : ∀ b₁ ∈ U_disj, ∀ b₂ ∈ U_disj, ∀ γ : Q.G, γ • b₁ = b₂ → γ = 1 := by
    intro b₁ hb₁ b₂ hb₂ γ hγ
    by_contra hne
    exact hWγ_disj γ hne b₁ (mem_iInter₂.mp hb₁.2 γ hne) b₂ (mem_iInter₂.mp hb₂.2 γ hne) hγ
  -- Step 3: Pick a compact neighborhood `K_B ⊆ U_disj` of `q₀`, with `U₀ := interior K_B`.
  obtain ⟨K_B, hKB_comp, hq₀_U₀, hKB_sub⟩ :=
    exists_compact_subset hUdisj_open hq₀_Udisj
  let U₀ : Set Q.B := interior K_B
  have hU₀_open : IsOpen U₀ := isOpen_interior
  let K_T : Set Q.T := Q.F.proj ⁻¹' K_B
  have hKT_comp : IsCompact K_T := Q.proper K_B hKB_comp
  -- `Q.total` is injective on `Q.F.proj ⁻¹' U_disj`, hence on `K_T`.
  have htot_inj : Set.InjOn Q.total K_T := by
    intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨γ, hγ⟩ := (hPatch.2.2.2.2.2 z₁ z₂).mp heq
    have hb : γ • Q.F.proj z₁ = Q.F.proj z₂ := by rw [← Q.equivariant, hγ]
    have hγ1 : γ = 1 := hdisj _ (hKB_sub hz₁) _ (hKB_sub hz₂) γ hb
    rw [hγ1, one_smul] at hγ
    exact hγ
  -- Step 4: Homeomorphism from `Q.total '' K_T` back to `K_T`, hence uniform continuity of
  -- `(x, Q.total p) ↦ (p, x)` on `X × Q.total '' K_T`.
  letI : MetricSpace (PointedClasses g (n + ρ.ℓ)) := D.curves.points g (n + ρ.ℓ)
  letI : MetricSpace (StableClasses g (n + ρ.ℓ)) := D.curves.curves g (n + ρ.ℓ)
  have hImg_comp : IsCompact (Q.total '' K_T) := hKT_comp.image hPatch.2.2.1
  -- Define inverse `invTot : PointedClasses g (n + ρ.ℓ) → Q.T` on `Q.total '' K_T`.
  haveI : ConnectedSpace b₀.domain.curve.C := b₀.domain.curve.connected
  let invTot : PointedClasses g (n + ρ.ℓ) → Q.T := fun z =>
    if hz : ∃ p ∈ K_T, Q.total p = z then hz.choose
    else (Q.realise q₀ (e₀.hom (Classical.arbitrary b₀.domain.curve.C))).val
  have hinv_left : ∀ p ∈ K_T, invTot (Q.total p) = p := by
    intro p hp
    have hex : ∃ p' ∈ K_T, Q.total p' = Q.total p := ⟨p, hp, rfl⟩
    simp only [invTot, dif_pos hex]
    exact htot_inj hex.choose_spec.1 hp hex.choose_spec.2
  have hinv_cont : ContinuousOn invTot (Q.total '' K_T) := by
    -- `Q.total` restricted to `K_T → Q.total '' K_T` is a continuous bijection from compact to T2.
    let fK : K_T → Q.total '' K_T := fun p => ⟨Q.total p.1, p.1, p.2, rfl⟩
    have hfK_cont : Continuous fK :=
      (hPatch.2.2.1.comp continuous_subtype_val).subtype_mk _
    have hfK_bij : Function.Bijective fK := by
      refine ⟨fun p₁ p₂ h => Subtype.ext (htot_inj p₁.2 p₂.2 (congrArg Subtype.val h)), ?_⟩
      rintro ⟨_, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    haveI : CompactSpace K_T := isCompact_iff_compactSpace.mp hKT_comp
    let eK : K_T ≃ₜ Q.total '' K_T := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fK hfK_bij) hfK_cont
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_subtype_val.comp eK.symm.continuous).congr fun z => ?_
    rcases z with ⟨_, p, hp, rfl⟩
    change (eK.symm (eK ⟨p, hp⟩)).1 = invTot (Q.total p)
    rw [eK.symm_apply_apply, hinv_left p hp]
  -- Step 5: `Q.base '' U₀` is an open neighborhood of `Q.base q₀` in `StableClasses g (n + ρ.ℓ)`.
  have hBase_open : IsOpen (Q.base '' U₀) := hPatch.2.1 _ hU₀_open
  have hq₀_Base : Q.base q₀ ∈ Q.base '' U₀ := ⟨q₀, hq₀_U₀, rfl⟩
  -- Pull back `Q.base '' U₀` along `coarseProjQuot` to an open set in `PointedClasses`,
  -- so every point near `pointedImage (Q.obj q₀)` projects into `Q.base '' U₀`.
  have hProj_pre : IsOpen ((UniversalCurve.coarseProjQuot (markedRelation g (n + ρ.ℓ))) ⁻¹' (Q.base '' U₀)) :=
    hBase_open.preimage hProj_cont
  -- Pick `ε₁ > 0` such that the `ε₁`-neighborhood of `(rigidCentre b₀ ρ).image` stays inside
  -- `X × (coarseProjQuot ⁻¹' (Q.base '' U₀))` (which is contained in `X × Q.total '' K_T`!).
  let Ψ : X × PointedClasses g (n + ρ.ℓ) → Q.T × X := fun p => (invTot p.2, p.1)
  have hΨ_cont : @ContinuousOn (X × PointedClasses g (n + ρ.ℓ)) (Q.T × X)
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      gm.metric.toUniformSpace.toTopologicalSpace Ψ (Set.univ ×ˢ (Q.total '' K_T)) := by
    rw [gm.compatible]
    have h1 : @ContinuousOn (X × PointedClasses g (n + ρ.ℓ)) (Q.T × X)
        (@instTopologicalSpaceProd X (PointedClasses g (n + ρ.ℓ)) _
          (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace) _
        Ψ (Set.univ ×ˢ (Q.total '' K_T)) :=
      (hinv_cont.comp continuousOn_snd (fun _ hp => hp.2)).prod continuousOn_fst
    exact (congrArg (fun t => @ContinuousOn (X × PointedClasses g (n + ρ.ℓ)) (Q.T × X) t _
      Ψ (Set.univ ×ˢ (Q.total '' K_T))) (D.compatible g (n + ρ.ℓ))).mpr h1
  have hDom_comp : @IsCompact (X × PointedClasses g (n + ρ.ℓ))
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace (Set.univ ×ˢ (Q.total '' K_T)) :=
    (congrArg (fun t => @IsCompact _ t (Set.univ ×ˢ (Q.total '' K_T))) (D.compatible g (n + ρ.ℓ))).mpr
      (isCompact_univ.prod hImg_comp)
  have hΨ_uc : @UniformContinuousOn (X × PointedClasses g (n + ρ.ℓ)) (Q.T × X)
      (D.product g (n + ρ.ℓ)).toUniformSpace gm.metric.toUniformSpace Ψ
      (Set.univ ×ˢ (Q.total '' K_T)) := by
    letI : UniformSpace (X × PointedClasses g (n + ρ.ℓ)) := (D.product g (n + ρ.ℓ)).toUniformSpace
    letI : UniformSpace (Q.T × X) := gm.metric.toUniformSpace
    exact hDom_comp.uniformContinuousOn_of_continuous hΨ_cont
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := (@Metric.uniformContinuousOn_iff (X × PointedClasses g (n + ρ.ℓ))
    (Q.T × X) (D.product g (n + ρ.ℓ)).toPseudoMetricSpace gm.metric.toPseudoMetricSpace
    Ψ (Set.univ ×ˢ (Q.total '' K_T))).mp hΨ_uc (δ / 2) (half_pos hδ)
  -- Also find `ε₁ > 0` so that the `ε₁`-thickening of `(rigidCentre b₀ ρ).image` is contained in
  -- `W_open := univ ×ˢ (coarseProjQuot ⁻¹' (Q.base '' U₀))`.
  let W_open : Set (X × PointedClasses g (n + ρ.ℓ)) :=
    Set.univ ×ˢ ((UniversalCurve.coarseProjQuot (markedRelation g (n + ρ.ℓ))) ⁻¹' (Q.base '' U₀))
  have hW_open : @IsOpen (X × PointedClasses g (n + ρ.ℓ))
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace W_open :=
    (congrArg (fun t => @IsOpen _ t W_open) (D.compatible g (n + ρ.ℓ))).mpr
      (isOpen_univ.prod hProj_pre)
  have himg_eq : (rigidCentre b₀ ρ).image =
      Set.range (fun w : Q.F.fibre q₀ => (u₀ w, Q.total w.1)) := by
    have hpt_eq : ∀ (q' : Q.B) (w : Q.F.fibre q')
        (e : MarkedCurve.Iso (rigidCentre b₀ ρ).curve.val (Q.obj q').val),
        Q.total w.1 = intoUniversal (rigidCentre b₀ ρ).curve (e.hom.symm ((Q.realise q').symm w)) := by
      intro q' w e
      rcases w with ⟨pt, hpt⟩
      have hproj : Q.F.proj pt = q' := hpt
      subst hproj
      refine Quotient.sound (s := DM.UniversalCurve.setoid (markedRelation g (n + ρ.ℓ))) ?_
      exact ⟨e.symm.hom, ⟨e.symm, rfl⟩, e.symm.hom_mark, rfl⟩
    ext p
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨Q.realise q₀ (e₀.hom c), Prod.ext ?_ ?_⟩
      · simp only [u₀, Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
      · dsimp only
        rw [hpt_eq q₀ (Q.realise q₀ (e₀.hom c)) e₀, Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
    · rintro ⟨w, rfl⟩
      exact ⟨e₀.hom.symm ((Q.realise q₀).symm w), Prod.ext rfl (hpt_eq q₀ w e₀).symm⟩
  have himg_sub : (rigidCentre b₀ ρ).image ⊆ W_open := by
    rw [himg_eq]
    rintro _ ⟨w, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    rw [mem_preimage, Q.over w.1, w.2]
    exact hq₀_Base
  have himg_comp : @IsCompact (X × PointedClasses g (n + ρ.ℓ))
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace (rigidCentre b₀ ρ).image := by
    rw [himg_eq]
    have hcomp_fib : IsCompact (Q.F.fibre q₀) := Q.proper {q₀} isCompact_singleton
    haveI : CompactSpace (Q.F.fibre q₀) := isCompact_iff_compactSpace.mp hcomp_fib
    let κ₀ : MarkedCurve.Iso b₀.domain (dropAux (n := n) (r := ρ.ℓ) (Q.obj q₀).val) :=
      { hom := e₀.hom
        lift := e₀.lift
        hom_ν := e₀.hom_ν
        hom_mark := fun i => by
          simpa [dropAux, rigidCentre, ExtraMarks.curve, DM.addMarks] using
            e₀.hom_mark (Fin.castAdd ρ.ℓ i) }
    have hu₀_cont : Continuous u₀ :=
      continuous_fibre_of_isSmooth (jhol_transport Q q₀ b₀ κ₀).1
    have hmap_cont : @Continuous (Q.F.fibre q₀) (X × PointedClasses g (n + ρ.ℓ)) _
        (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
        (fun w => (u₀ w, Q.total w.1)) := by
      have h1 : @Continuous (Q.F.fibre q₀) (X × PointedClasses g (n + ρ.ℓ)) _
          (@instTopologicalSpaceProd X (PointedClasses g (n + ρ.ℓ)) _
            (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace)
          (fun w => (u₀ w, Q.total w.1)) := by
        letI := D.curves.points g (n + ρ.ℓ)
        exact hu₀_cont.prod_mk (hPatch.2.2.1.comp continuous_subtype_val)
      exact (congrArg (fun t => @Continuous _ _ _ t _) (D.compatible g (n + ρ.ℓ))).mpr h1
    exact @isCompact_range _ _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _ hmap_cont
  -- By compactness, get `ε₁ > 0` such that every point within `ε₁` of `(rigidCentre b₀ ρ).image` is in `W_open`.
  have hε₁_ex : ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ p : X × PointedClasses g (n + ρ.ℓ),
        (∃ q ∈ (rigidCentre b₀ ρ).image, @dist _ (D.product g (n + ρ.ℓ)).toDist p q < ε₁) →
        p ∈ W_open := by
    letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
    have hcov : ∀ q : (rigidCentre b₀ ρ).image, ∃ r > 0, ball q.1 (2 * r) ⊆ W_open := fun q => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW_open q.1 (himg_sub q.2)
      exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀] using hsub⟩
    choose r hr_pos hr_sub using hcov
    obtain ⟨t, ht_sub⟩ := @IsCompact.elim_finite_subcover _
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _
      himg_comp (fun q : (rigidCentre b₀ ρ).image => ball q.1 (r q))
      (fun _ => isOpen_ball)
      (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hr_pos ⟨q, hq⟩)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨q, hq⟩ := (rigidCentre b₀ ρ).image_nonempty
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_sub hq)
      exact ⟨i, hi⟩
    let ε₁ := t.inf' ht_ne r
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff ht_ne).mpr fun i _ => hr_pos i
    refine ⟨ε₁, hε₁_pos, fun p ⟨q, hq, hpq⟩ => ?_⟩
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (ht_sub hq)
    have hri : ε₁ ≤ r i := Finset.inf'_le r hi
    have hp_ball : p ∈ ball i.1 (2 * r i) := by
      rw [mem_ball] at hqi ⊢
      calc dist p i.1 ≤ dist p q + dist q i.1 := dist_triangle p q i.1
        _ < ε₁ + r i := add_lt_add hpq hqi
        _ ≤ r i + r i := add_le_add_right hri _
        _ = 2 * r i := (two_mul _).symm
    exact hr_sub i hp_ball
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hε₁_ex
  -- Step 6: Combine `ε₁` and `ε₂`.
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun y hy => ?_⟩
  rcases hy with ⟨b, rfl, L, hclose⟩
  -- Pick a point of `L.image` to see that `[L.curve] ∈ Q.base '' U₀`.
  obtain ⟨_, c₀, rfl⟩ := L.image_nonempty
  have hmem_W : (b.u c₀, intoUniversal L.curve c₀) ∈ W_open := by
    obtain ⟨p₀, hp₀, hdist⟩ := hclose.1 (b.u c₀, intoUniversal L.curve c₀) ⟨c₀, rfl⟩
    exact hε₁ _ ⟨p₀, hp₀, lt_of_lt_of_le hdist (min_le_left _ _)⟩
  have hbase_mem :
      UniversalCurve.coarseProjQuot (markedRelation g (n + ρ.ℓ)) (intoUniversal L.curve c₀) ∈
        Q.base '' U₀ := hmem_W.2
  obtain ⟨q, hq_U₀, hq_eq⟩ := hbase_mem
  have hq_KB : q ∈ K_B := interior_subset hq_U₀
  have hq_UB : q ∈ U_B := (hKB_sub hq_KB).1
  -- Extract the marked curve isomorphism `e_L : MarkedCurve.Iso L.curve.val (Q.obj q).val`.
  have hdm_eq : DM.DMcoarsePoint (DM.markedRelation g (n + ρ.ℓ)) L.curve =
      DM.DMcoarsePoint (DM.markedRelation g (n + ρ.ℓ)) (Q.obj q) := hq_eq.symm
  obtain ⟨_, ⟨e_L, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (DM.markedRelation g (n + ρ.ℓ)) L.curve (Q.obj q)).mp hdm_eq
  let κ : MarkedCurve.Iso b.domain (dropAux (n := n) (r := ρ.ℓ) (Q.obj q).val) :=
    { hom := e_L.hom
      lift := e_L.lift
      hom_ν := e_L.hom_ν
      hom_mark := fun i => by
        simpa [dropAux, ExtraMarks.curve, DM.addMarks] using e_L.hom_mark (Fin.castAdd ρ.ℓ i) }
  refine ⟨b, rfl, q, hq_UB, κ, ?_, ?_⟩
  · exact jhol_transport Q q b κ
  · -- Show `L.image = Set.range (fun w : Q.F.fibre q => (u_b w, Q.total w.1))` and transport distances via `Ψ`.
    let u_b : Q.F.fibre q → X := fun z => b.u (κ.hom.symm ((Q.realise q).symm z))
    have hL_eq : L.image = Set.range (fun w : Q.F.fibre q => (u_b w, Q.total w.1)) := by
      have hpt_L : ∀ (q' : Q.B) (w : Q.F.fibre q')
          (e : MarkedCurve.Iso L.curve.val (Q.obj q').val),
          Q.total w.1 = intoUniversal L.curve (e.hom.symm ((Q.realise q').symm w)) := by
        intro q' w e
        rcases w with ⟨pt, hpt⟩
        have hproj : Q.F.proj pt = q' := hpt
        subst hproj
        refine Quotient.sound (s := DM.UniversalCurve.setoid (markedRelation g (n + ρ.ℓ))) ?_
        exact ⟨e.symm.hom, ⟨e.symm, rfl⟩, e.symm.hom_mark, rfl⟩
      ext p
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨Q.realise q (e_L.hom c), Prod.ext ?_ ?_⟩
        · dsimp only [u_b, κ]
          rw [Homeomorph.symm_apply_apply]
          exact congrArg b.u (e_L.hom.symm_apply_apply c)
        · dsimp only
          rw [hpt_L q (Q.realise q (e_L.hom c)) e_L, Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
      · rintro ⟨w, rfl⟩
        exact ⟨e_L.hom.symm ((Q.realise q).symm w), Prod.ext rfl (hpt_L q w e_L).symm⟩
    have hΨ_b : ∀ w : Q.F.fibre q, Ψ (u_b w, Q.total w.1) = (w.1, u_b w) := fun w => by
      have hw_KT : w.1 ∈ K_T := by change Q.F.proj w.1 ∈ K_B; rw [w.2]; exact hq_KB
      simp only [Ψ, hinv_left w.1 hw_KT]
    have hΨ_0 : ∀ w : Q.F.fibre q₀, Ψ (u₀ w, Q.total w.1) = (w.1, u₀ w) := fun w => by
      have hw_KT : w.1 ∈ K_T := by change Q.F.proj w.1 ∈ K_B; rw [w.2]; exact interior_subset hq₀_U₀
      simp only [Ψ, hinv_left w.1 hw_KT]
    have hdom_b : ∀ w : Q.F.fibre q, (u_b w, Q.total w.1) ∈ Set.univ ×ˢ (Q.total '' K_T) := fun w =>
      ⟨mem_univ _, w.1, by change Q.F.proj w.1 ∈ K_B; rw [w.2]; exact hq_KB, rfl⟩
    have hdom_0 : ∀ w : Q.F.fibre q₀, (u₀ w, Q.total w.1) ∈ Set.univ ×ˢ (Q.total '' K_T) := fun w =>
      ⟨mem_univ _, w.1, by change Q.F.proj w.1 ∈ K_B; rw [w.2]; exact interior_subset hq₀_U₀, rfl⟩
    have hhd_le : gm.hausdorffEdist (Set.range fun w : Q.F.fibre q => (w.1, u_b w))
        (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) ≤ ENNReal.ofReal (δ / 2) := by
      letI : MetricSpace (Q.T × X) := gm.metric
      unfold AN.GraphMetric.hausdorffEdist
      refine EMetric.hausdorffEdist_le_of_infEdist ?_ ?_
      · rintro _ ⟨w, rfl⟩
        have hmem : (u_b w, Q.total w.1) ∈ L.image := by rw [hL_eq]; exact ⟨w, rfl⟩
        obtain ⟨p₀, hp₀, hdist⟩ := hclose.1 _ hmem
        rw [himg_eq] at hp₀
        rcases hp₀ with ⟨w', rfl⟩
        have hdist2 : @dist _ (D.product g (n + ρ.ℓ)).toDist
            (u_b w, Q.total w.1) (u₀ w', Q.total w'.1) < ε₂ :=
          lt_of_lt_of_le hdist (min_le_right _ _)
        have hgm := hε₂ (u_b w, Q.total w.1) (hdom_b w) (u₀ w', Q.total w'.1) (hdom_0 w') hdist2
        rw [hΨ_b w, hΨ_0 w'] at hgm
        refine le_trans (EMetric.infEdist_le_edist_of_mem ⟨w', rfl⟩) ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hgm.le
      · rintro _ ⟨w', rfl⟩
        have hmem : (u₀ w', Q.total w'.1) ∈ (rigidCentre b₀ ρ).image := by rw [himg_eq]; exact ⟨w', rfl⟩
        obtain ⟨p, hp, hdist⟩ := hclose.2 _ hmem
        rw [hL_eq] at hp
        rcases hp with ⟨w, rfl⟩
        have hdist2 : @dist _ (D.product g (n + ρ.ℓ)).toDist
            (u₀ w', Q.total w'.1) (u_b w, Q.total w.1) < ε₂ :=
          lt_of_lt_of_le hdist (min_le_right _ _)
        have hgm := hε₂ (u₀ w', Q.total w'.1) (hdom_0 w') (u_b w, Q.total w.1) (hdom_b w) hdist2
        rw [hΨ_0 w', hΨ_b w] at hgm
        refine le_trans (EMetric.infEdist_le_edist_of_mem ⟨w, rfl⟩) ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hgm.le
    exact lt_of_le_of_lt hhd_le ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))

end BackwardBridge

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift
end
