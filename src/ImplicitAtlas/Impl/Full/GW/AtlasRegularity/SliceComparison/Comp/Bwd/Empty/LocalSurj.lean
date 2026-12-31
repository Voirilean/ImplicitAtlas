import ImplicitAtlas.Impl.Full.GW.TopologyExists.Main
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.TransverseNhds
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.RemarkGraph

/-!
# Local Surjectivity of `Slice.Same` for `IsEmpty ↥B`

Proves `local_surj_at`: at any `t : S.Solutions` where all auxiliary marks hit `S.stab.D`
transversely inside adapted charts `dc`, any `y` with `S.Same t y`, and any open neighborhood
`U_sol ∋ t` in `S.Solutions`, there is an open neighborhood `V' ∋ y` in `τ_B` such that every
`y' ∈ V'` has a lift `t' ∈ U_sol` with `S.Same t' y'`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.TransverseNhds
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.RemarkGraph

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalSurj

set_option maxHeartbeats 1600000

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}

/-- Local surjectivity of `S.Same` into any open neighborhood `U_sol` of `t : S.Solutions`
when `IsEmpty ι` and `t` hits `S.stab.D` transversely at every auxiliary mark. -/
theorem local_surj_at {D : GraphMetrics X} (hD : D.DMCompatible) (hol : atlas.Holomorphic)
    (hC1 : PerturbedC1Close)
    {ι : Type} [Fintype ι] [IsEmpty ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} (S : Slice a) (hAssem : S.Assembled)
    (τ_B : TopologicalSpace (ThickenedMapSpace J β α))
    (hPres : PresentsGromov D J β g n
      (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ_B))
    (dc : Fin S.stab.ℓ → LocalDivChart J S.stab.D)
    (t : S.Solutions)
    (ht_trans : ∀ j : Fin S.stab.ℓ,
      let pt : S.P.F.fibre t.val.base :=
        ⟨S.P.F.mark (Fin.natAdd n j) t.val.base, S.P.F.mark_section _ _⟩
      t.val.map pt ∈ (dc j).c.source ∧
      (dc j).p_lin ((dc j).c (t.val.map pt)) = 0 ∧
      ∀ w_n : (S.P.geom.norm t.val.base).surface.carrier,
        ((S.P.geom.norm t.val.base).ν w_n).val = pt.1 →
        Function.Surjective ((dc j).p_lin.comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (dc j).c (t.val.map ((S.P.geom.norm t.val.base).ν w_n))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (t.val.map ∘ (S.P.geom.norm t.val.base).ν) w_n))))
    (y : ThickenedMapSpace J β α) (hsame : S.Same t y)
    (U_sol : Set S.Solutions) (hU_open : IsOpen U_sol) (ht_U : t ∈ U_sol) :
    letI := τ_B
    ∃ V' : Set (ThickenedMapSpace J β α), IsOpen V' ∧ y ∈ V' ∧
      ∀ y' ∈ V', ∃ t' ∈ U_sol, S.Same t' y' := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  -- Step 1: Extract a basic `(U_B_S, δ_S)` neighborhood of `t` inside `U_sol`.
  obtain ⟨U_B_S, δ_S, hUBS_open, ht_UBS, hδS_pos, hUBS_sub⟩ :=
    solutions_nhds_basis S t U_sol hU_open ht_U
  -- Step 2: Unpack `S.Same t y` and choose a rigidification `ρ` of `b₀ := emptyToStable r`.
  obtain ⟨r, rfl, e_r, _, hu_r, _, _⟩ := hsame
  let b₀ : StableMap J β g n := emptyToStable (J := J) (β := β) (α := α) r
  obtain ⟨ρ⟩ := (ImplicitAtlas.Impl.Full.GW.TopologyExists.gromovTests M D hD J β g n).1 b₀
  have hrange_ρ : stableRange g (n + ρ.ℓ) :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic.proved
      (rigidCentre b₀ ρ).curve ρ.rigid
  -- Step 3: Obtain a holomorphic curve patch `Q` around `(rigidCentre b₀ ρ).curve` and a `GraphMetric`.
  obtain ⟨A, hA⟩ := hD.1
  obtain ⟨hHolQ_all, hAtlasQ, _, _⟩ := hA g (n + ρ.ℓ) hrange_ρ
  let x₀ : StableClasses g (n + ρ.ℓ) :=
    DM.DMcoarsePoint (markedRelation g (n + ρ.ℓ)) (rigidCentre b₀ ρ).curve
  let Q : CurvePatch g (n + ρ.ℓ) := A g (n + ρ.ℓ) hrange_ρ x₀
  have hQ_hol : CurvePatchHolomorphic Q := hHolQ_all x₀
  have hQ_mem : x₀ ∈ Set.range Q.base := (hAtlasQ.2.2.2.2.2.1 x₀).1
  have hQ_patch : patchTopology D.curves Q := (hAtlasQ.2.2.2.2.2.1 x₀).2
  have hQ_comp : @CompactSpace (PointedClasses g (n + ρ.ℓ))
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace := hAtlasQ.2.2.1
  have hQ_proj_cont : @Continuous (PointedClasses g (n + ρ.ℓ)) (StableClasses g (n + ρ.ℓ))
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (D.curves.curves g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (UniversalCurve.coarseProjQuot (markedRelation g (n + ρ.ℓ))) := hAtlasQ.2.2.2.2.1
  obtain ⟨q₀, hq₀_eq⟩ := hQ_mem
  obtain ⟨_, ⟨e₀, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (markedRelation g (n + ρ.ℓ)) (rigidCentre b₀ ρ).curve (Q.obj q₀)).mp
      hq₀_eq.symm
  obtain ⟨gm⟩ := exists_graphMetric M D Q hQ_patch hQ_comp
  -- Step 4: Transport the `S.stab.ℓ` auxiliary marks of `S.P.obj t.val.base` to `Q.obj q₀`.
  let ψ₀ : (Q.obj q₀).val.curve.C ≃ (S.P.obj t.val.base).val.curve.C := e₀.hom.symm.trans e_r.hom
  let lift₀ : (Q.obj q₀).val.curve.surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (S.P.obj t.val.base).val.curve.surface.carrier := e₀.lift.symm.trans e_r.lift
  have hψ₀_ν : ∀ z, ψ₀ ((Q.obj q₀).val.curve.ν z) = (S.P.obj t.val.base).val.curve.ν (lift₀ z) := by
    intro z
    have h1 : e₀.hom.symm ((Q.obj q₀).val.curve.ν z) = b₀.domain.curve.ν (e₀.lift.symm z) := by
      apply e₀.hom.injective
      rw [Equiv.apply_symm_apply]
      erw [e₀.hom_ν (e₀.lift.symm z)]
      rw [Diffeomorph.apply_symm_apply]
    change e_r.hom (e₀.hom.symm ((Q.obj q₀).val.curve.ν z)) =
      (S.P.obj t.val.base).val.curve.ν (e_r.lift (e₀.lift.symm z))
    rw [h1]
    exact e_r.hom_ν (e₀.lift.symm z)
  let y₀ : Fin S.stab.ℓ → (Q.obj q₀).val.curve.C :=
    fun j => ψ₀.symm ((S.P.obj t.val.base).val.mark (Fin.natAdd n j))
  have hψ₀_marks : ∀ k : Fin (n + S.stab.ℓ),
      ψ₀ (newLabels (n := n) (ℓ := ρ.ℓ) (Q.obj q₀).val y₀ k) =
        (S.P.obj t.val.base).val.mark k := by
    intro k
    obtain ⟨a_k, rfl⟩ := (finSumFinEquiv (m := n) (n := S.stab.ℓ)).surjective k
    rcases a_k with i | j
    · have hl : newLabels (n := n) (ℓ := ρ.ℓ) (Q.obj q₀).val y₀
          (finSumFinEquiv (Sum.inl i)) = (Q.obj q₀).val.mark (Fin.castAdd ρ.ℓ i) := by
        simp [newLabels, dropAux]
      rw [hl]
      have h1 : e₀.hom.symm ((Q.obj q₀).val.mark (Fin.castAdd ρ.ℓ i)) = b₀.domain.mark i := by
        apply e₀.hom.injective
        rw [Equiv.apply_symm_apply]
        have hm := e₀.hom_mark (Fin.castAdd ρ.ℓ i)
        simpa [rigidCentre, ExtraMarks.curve, DM.addMarks] using hm.symm
      change e_r.hom (e₀.hom.symm ((Q.obj q₀).val.mark (Fin.castAdd ρ.ℓ i))) = _
      rw [h1]
      have h2 := e_r.hom_mark i
      simpa [dropAux] using h2
    · have hr : newLabels (n := n) (ℓ := ρ.ℓ) (Q.obj q₀).val y₀
          (finSumFinEquiv (Sum.inr j)) = y₀ j := by
        simp [newLabels]
      rw [hr]
      have hnat : finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin S.stab.ℓ) = Fin.natAdd n j := by simp
      rw [hnat]
      exact ψ₀.apply_symm_apply _
  have hleg₀ : Label.valid (n := n) (ℓ := ρ.ℓ) (P := Q) ⟨q₀, y₀⟩ := by
    have hlegS := (S.P.obj t.val.base).val.legal
    refine ⟨fun i j hij => hlegS.1 (by rw [← hψ₀_marks i, ← hψ₀_marks j, hij]), ?_⟩
    rintro k ⟨z₁, z₂, hne, hz₁, hz₂⟩
    refine hlegS.2 k ⟨lift₀ z₁, lift₀ z₂, fun heq => hne (lift₀.injective heq), ?_, ?_⟩
    · rw [← hψ₀_ν z₁, hz₁, hψ₀_marks k]
    · rw [← hψ₀_ν z₂, hz₂, hψ₀_marks k]
  let iso₀ : MarkedCurve.Iso
      (Label.marked (n := n) (ℓ := ρ.ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀)
      (S.P.obj t.val.base).val :=
    { hom := ψ₀
      lift := lift₀
      hom_ν := hψ₀_ν
      hom_mark := hψ₀_marks }
  -- Step 5: Build the local continuous remarking `(U_rem, c_rem, F_rem)` from `Q` to `S.P`.
  have hP_hol : CurvePatchHolomorphic S.P := by
    obtain ⟨x, hx⟩ := S.fromAtlas
    rw [hx]; exact hol g (n + S.stab.ℓ) S.stab.range_ok x
  obtain ⟨U_rem, c_rem, F_rem, hUrem_open, hz₀_Urem, hc_cont, hF_cont,
      hc_center, hF_center, hrem_iso⟩ :=
    Remark.exists_local_remarking hrange_ρ S.stab.range_ok Q hQ_hol S.P hP_hol
      q₀ y₀ hleg₀ t.val.base iso₀
  let U_rem' : Set (PatchLabels Q S.stab.ℓ) := U_rem ∩ c_rem ⁻¹' U_B_S
  have hUrem'_open : @IsOpen (PatchLabels Q S.stab.ℓ) (Label.labelTop Q S.stab.ℓ) U_rem' := by
    letI : TopologicalSpace (PatchLabels Q S.stab.ℓ) := Label.labelTop Q S.stab.ℓ
    exact hc_cont.isOpen_inter_preimage hUrem_open hUBS_open
  have hz₀_Urem' : (⟨q₀, y₀⟩ : PatchLabels Q S.stab.ℓ) ∈ U_rem' :=
    ⟨hz₀_Urem, by change c_rem ⟨q₀, y₀⟩ ∈ U_B_S; rw [hc_center]; exact ht_UBS⟩
  -- Step 6: Apply `remark_graph_close` to `(U_rem', F_rem)` at `u₀`.
  let κ₀ : MarkedCurve.Iso b₀.domain (dropAux (n := n) (r := ρ.ℓ) (Q.obj q₀).val) :=
    { hom := e₀.hom
      lift := e₀.lift
      hom_ν := e₀.hom_ν
      hom_mark := fun i => by
        simpa [dropAux, rigidCentre, ExtraMarks.curve, DM.addMarks] using
          e₀.hom_mark (Fin.castAdd ρ.ℓ i) }
  let u₀ : Q.F.fibre q₀ → X := fun z => b₀.u (e₀.hom.symm ((Q.realise q₀).symm z))
  have hu₀_hol : IsHolomorphicOnNormalization J (Q.geom.norm q₀).surface (Q.geom.norm q₀).ν u₀ :=
    jhol_transport Q q₀ b₀ κ₀
  have hu₀_cont : Continuous u₀ := by
    haveI : CompactSpace (Q.geom.norm q₀).surface.carrier := (Q.geom.norm q₀).surface.compact
    haveI : T2Space (Q.F.fibre q₀) := by
      haveI : T2Space Q.T := Q.geom.total_hausdorff
      exact inferInstance
    have hquot : Topology.IsQuotientMap (Q.geom.norm q₀).ν :=
      (Q.geom.norm q₀).continuous.isClosedMap.isQuotientMap (Q.geom.norm q₀).continuous
        (Q.geom.norm q₀).onto
    exact hquot.continuous_iff.mpr hu₀_hol.1.continuous
  have hF_cont' : @ContinuousOn (PatchLabels Q S.stab.ℓ × Q.T) S.P.T
      (@instTopologicalSpaceProd _ _ (Label.labelTop Q S.stab.ℓ) Q.topT) S.P.topT
      F_rem (Label.domain U_rem') := by
    letI : TopologicalSpace (PatchLabels Q S.stab.ℓ) := Label.labelTop Q S.stab.ℓ
    exact hF_cont.mono fun p hp => ⟨hp.1.1, hp.2⟩
  obtain ⟨U_Q₁, W_j, δ_Q₁, hUQ₁_open, hq₀_UQ₁, hWj_prop, hδQ₁_pos, hrem_close⟩ :=
    remark_graph_close Q S.P gm S.metric U_rem' F_rem hUrem'_open
      hF_cont' q₀ y₀ hz₀_Urem' u₀ hu₀_cont hδS_pos
  -- Step 7: For each `j : Fin S.stab.ℓ`, apply `ChartSolve` on `Q` at `(Q.realise q₀ (y₀ j)).val`.
  let Φ_norm : (Q.geom.norm q₀).surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (S.P.geom.norm t.val.base).surface.carrier :=
    ((Q.norm q₀).symm.trans iso₀.lift).trans (S.P.norm t.val.base)
  have hΦ_ν : ∀ w : (Q.geom.norm q₀).surface.carrier,
      (S.P.geom.norm t.val.base).ν (Φ_norm w) =
        S.P.realise t.val.base (iso₀.hom ((Q.realise q₀).symm ((Q.geom.norm q₀).ν w))) := by
    intro w
    let z := (Q.norm q₀).symm w
    have hQν : (Q.geom.norm q₀).ν w = Q.realise q₀ ((Q.obj q₀).val.curve.ν z) := by
      have := Q.descent q₀ z
      simpa only [z, Diffeomorph.apply_symm_apply] using this.symm
    rw [hQν, Homeomorph.symm_apply_apply]
    change (S.P.geom.norm t.val.base).ν (S.P.norm t.val.base (iso₀.lift z)) = _
    rw [← S.P.descent t.val.base]
    exact congrArg (S.P.realise t.val.base) (hψ₀_ν z).symm
  have hΦ_map : ∀ w : (Q.geom.norm q₀).surface.carrier,
      u₀ ((Q.geom.norm q₀).ν w) = t.val.map ((S.P.geom.norm t.val.base).ν (Φ_norm w)) := by
    intro w
    rw [hΦ_ν w]
    change b₀.u (e₀.hom.symm ((Q.realise q₀).symm ((Q.geom.norm q₀).ν w))) =
      t.val.map (S.P.realise t.val.base (e_r.hom (e₀.hom.symm ((Q.realise q₀).symm ((Q.geom.norm q₀).ν w)))))
    exact (hu_r _).symm
  have hchart_step : ∀ j : Fin S.stab.ℓ,
      ∃ (U_Qj : Set Q.B) (δ_Qj : ℝ), IsOpen U_Qj ∧ q₀ ∈ U_Qj ∧ 0 < δ_Qj ∧
        ∀ (q : Q.B), q ∈ U_Qj → ∀ (u : Q.F.fibre q → X),
          IsHolomorphicOnNormalization J (Q.geom.norm q).surface (Q.geom.norm q).ν u →
          gm.hausdorffEdist (Set.range fun w : Q.F.fibre q => (w.1, u w))
            (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) < ENNReal.ofReal δ_Qj →
          ∃ w : Q.F.fibre q, w.1 ∈ W_j j ∧ u w ∈ S.stab.D.interior := by
    intro j
    let p₀ : Q.T := (Q.realise q₀ (y₀ j)).val
    have hp₀_proj : Q.F.proj p₀ = q₀ := (Q.realise q₀ (y₀ j)).property
    have hp₀_smooth : p₀ ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n + ρ.ℓ))
        𝓘(ℝ, TotalModel g (n + ρ.ℓ)) := by
      by_contra hns
      obtain ⟨w₁, w₂, hne, hlifts⟩ := (Q.geom.norm q₀).two_lifts ⟨p₀, hp₀_proj⟩ hns
      have h1 : (Q.geom.norm q₀).ν w₁ = Q.realise q₀ (y₀ j) := (hlifts w₁).mpr (Or.inl rfl)
      have h2 : (Q.geom.norm q₀).ν w₂ = Q.realise q₀ (y₀ j) := (hlifts w₂).mpr (Or.inr rfl)
      have hQ1 : (Q.obj q₀).val.curve.ν ((Q.norm q₀).symm w₁) = y₀ j := by
        apply (Q.realise q₀).injective
        rw [← h1]
        have := Q.descent q₀ ((Q.norm q₀).symm w₁)
        simpa only [Diffeomorph.apply_symm_apply] using this
      have hQ2 : (Q.obj q₀).val.curve.ν ((Q.norm q₀).symm w₂) = y₀ j := by
        apply (Q.realise q₀).injective
        rw [← h2]
        have := Q.descent q₀ ((Q.norm q₀).symm w₂)
        simpa only [Diffeomorph.apply_symm_apply] using this
      have hyn : newLabels (n := n) (ℓ := ρ.ℓ) (Q.obj q₀).val y₀ (Fin.natAdd n j) = y₀ j := by
        have hfin : Fin.natAdd n j = finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin S.stab.ℓ) := by simp
        rw [hfin]; simp [newLabels]
      exact hleg₀.2 (Fin.natAdd n j) ⟨(Q.norm q₀).symm w₁, (Q.norm q₀).symm w₂,
        fun heq => hne ((Q.norm q₀).symm.injective heq), hQ1.trans hyn.symm, hQ2.trans hyn.symm⟩
    have hpt_eq : (⟨S.P.F.mark (Fin.natAdd n j) t.val.base, S.P.F.mark_section _ _⟩ :
        S.P.F.fibre t.val.base) = S.P.realise t.val.base (iso₀.hom (y₀ j)) := by
      apply Subtype.ext
      have hy : iso₀.hom (y₀ j) = (S.P.obj t.val.base).val.mark (Fin.natAdd n j) :=
        ψ₀.apply_symm_apply _
      rw [hy, S.P.mark t.val.base (Fin.natAdd n j)]
    have hu₀_eq : u₀ ⟨p₀, hp₀_proj⟩ =
        t.val.map ⟨S.P.F.mark (Fin.natAdd n j) t.val.base, S.P.F.mark_section _ _⟩ := by
      rw [hpt_eq]
      have hsub : (⟨p₀, hp₀_proj⟩ : Q.F.fibre q₀) = Q.realise q₀ (y₀ j) := rfl
      rw [hsub]
      dsimp only [u₀]
      rw [Homeomorph.symm_apply_apply]
      exact (hu_r (e₀.hom.symm (y₀ j))).symm
    obtain ⟨hsrc_j, hzero_j, htrans_j⟩ := ht_trans j
    have hu₀_src : u₀ ⟨p₀, hp₀_proj⟩ ∈ (dc j).c.source := hu₀_eq.symm ▸ hsrc_j
    have hu₀_zero : (dc j).p_lin ((dc j).c (u₀ ⟨p₀, hp₀_proj⟩)) = 0 := by
      rw [hu₀_eq]; exact hzero_j
    have htrans_Q : ∀ w₀ : (Q.geom.norm q₀).surface.carrier,
        ((Q.geom.norm q₀).ν w₀).val = p₀ →
        Function.Surjective ((dc j).p_lin.comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (dc j).c (u₀ ((Q.geom.norm q₀).ν w₀))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u₀ ∘ (Q.geom.norm q₀).ν) w₀))) := by
      intro w₀ hw₀
      have hΦw₀_val : ((S.P.geom.norm t.val.base).ν (Φ_norm w₀)).val =
          S.P.F.mark (Fin.natAdd n j) t.val.base := by
        rw [hΦ_ν w₀]
        have hw₀' : (Q.geom.norm q₀).ν w₀ = Q.realise q₀ (y₀ j) := Subtype.ext hw₀
        rw [hw₀', Homeomorph.symm_apply_apply]
        exact (congrArg Subtype.val hpt_eq).symm
      have hsurj_S := htrans_j (Φ_norm w₀) hΦw₀_val
      have hΦdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm w₀ :=
        (contMDiff_real_of_complex Φ_norm.contMDiff).mdifferentiable (by simp) w₀
      have hΦsdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm.symm (Φ_norm w₀) :=
        (contMDiff_real_of_complex Φ_norm.symm.contMDiff).mdifferentiable (by simp) (Φ_norm w₀)
      have ht_hol := holomorphic_of_isModuliPoint S hAssem t
      have hudiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
          (t.val.map ∘ (S.P.geom.norm t.val.base).ν) (Φ_norm w₀) :=
        ht_hol.1.mdifferentiable (by simp) (Φ_norm w₀)
      have hfun_eq : (u₀ ∘ (Q.geom.norm q₀).ν) =
          (t.val.map ∘ (S.P.geom.norm t.val.base).ν) ∘ Φ_norm := funext hΦ_map
      have hdΦ_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm w₀) := by
        intro v
        refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm.symm (Φ_norm w₀) v, ?_⟩
        have hΦdiff' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm (Φ_norm.symm (Φ_norm w₀)) := by
          rw [Φ_norm.symm_apply_apply]; exact hΦdiff
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (Φ_norm w₀) hΦdiff' hΦsdiff
        have hid : (Φ_norm ∘ Φ_norm.symm) = id := funext Φ_norm.apply_symm_apply
        rw [hid, mfderiv_id] at hc
        have hc' := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) (Φ_norm w₀) →L[ℝ]
            TangentSpace 𝓘(ℝ, ℂ) (Φ_norm w₀) => L v) hc.symm
        change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm (Φ_norm.symm (Φ_norm w₀)))
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm.symm (Φ_norm w₀)) v) = v at hc'
        rwa [Φ_norm.symm_apply_apply] at hc'
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, E))
        w₀ hudiff hΦdiff
      intro target
      obtain ⟨v_S, hv_S⟩ := hsurj_S target
      obtain ⟨v_Q, hv_Q⟩ := hdΦ_surj v_S
      refine ⟨v_Q, ?_⟩
      have hval := hΦ_map w₀
      simp only [ContinuousLinearMap.comp_apply] at hv_S ⊢
      rw [← hv_S]
      congr 1
      rw [hfun_eq, hcomp]
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (dc j).c (u₀ ((Q.geom.norm q₀).ν w₀)))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (t.val.map ∘ (S.P.geom.norm t.val.base).ν) (Φ_norm w₀))
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ_norm w₀) v_Q)) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (dc j).c (t.val.map ((S.P.geom.norm t.val.base).ν (Φ_norm w₀))))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (t.val.map ∘ (S.P.geom.norm t.val.base).ν) (Φ_norm w₀)) v_S)
      rw [hv_Q, hval]
    obtain ⟨W_p, U_Qj, δ_Qj, _, _, hWp_sub, hUQj_open, hq₀_UQj, hδQj_pos, hsolve⟩ :=
      exists_unique_transverse_intersection hQ_hol J hC1 gm hp₀_proj hp₀_smooth
        (W_j j) (hWj_prop j).1 (hWj_prop j).2 u₀ hu₀_hol (dc j).c (dc j).hc (dc j).p_lin
        (dc j).c.source S.stab.D.carrier (dc j).c.open_source Subset.rfl hu₀_src hu₀_zero
        (fun x hx => ((dc j).hchar x hx).1) htrans_Q
    refine ⟨U_Qj, δ_Qj, hUQj_open, hq₀_UQj, hδQj_pos, fun q hq u hu hhd => ?_⟩
    obtain ⟨w, hw_Wp, hw_car, hw_src, _, _⟩ := hsolve q hq u hu hhd
    exact ⟨w, hWp_sub hw_Wp, hw_car, ((dc j).hchar _ hw_src).2⟩
  choose U_Qj δ_Qj hUQj_open hq₀_UQj hδQj_pos hchart_j using hchart_step
  -- Step 8: Intersect `U_Q₁` and `U_Qj`, take minimum `δ_Q`, and apply `forgottenBall_to_patch`.
  let U_Q : Set Q.B := U_Q₁ ∩ ⋂ j : Fin S.stab.ℓ, U_Qj j
  have hUQ_open : IsOpen U_Q := hUQ₁_open.inter (isOpen_iInter_of_finite hUQj_open)
  have hq₀_UQ : q₀ ∈ U_Q := ⟨hq₀_UQ₁, mem_iInter.mpr hq₀_UQj⟩
  let δ_Q : ℝ :=
    if hℓ : (Finset.univ : Finset (Fin S.stab.ℓ)).Nonempty then
      min δ_Q₁ (Finset.univ.inf' hℓ δ_Qj)
    else δ_Q₁
  have hδQ_pos : 0 < δ_Q := by
    dsimp only [δ_Q]
    split_ifs with hℓ
    · exact lt_min hδQ₁_pos ((Finset.lt_inf'_iff hℓ).mpr fun j _ => hδQj_pos j)
    · exact hδQ₁_pos
  have hδQ_le₁ : δ_Q ≤ δ_Q₁ := by
    dsimp only [δ_Q]; split_ifs with hℓ; exact min_le_left _ _; exact le_rfl
  have hδQ_lej : ∀ j : Fin S.stab.ℓ, δ_Q ≤ δ_Qj j := fun j => by
    dsimp only [δ_Q]
    have hℓ : (Finset.univ : Finset (Fin S.stab.ℓ)).Nonempty := ⟨j, Finset.mem_univ j⟩
    rw [dif_pos hℓ]
    exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ j))
  obtain ⟨ε, hε_pos, hfb⟩ :=
    forgottenBall_to_patch D b₀ ρ Q hQ_patch hQ_proj_cont q₀ e₀ gm hUQ_open hq₀_UQ hδQ_pos
  -- Step 9: Show every `y_S ∈ forgottenBall D b₀ ρ ε` lifts to `t' ∈ U_sol`.
  have hgraph₀ : Set.range (fun w : Q.F.fibre q₀ => (F_rem (⟨q₀, y₀⟩, w.1), u₀ w)) =
      t.val.graph := by
    ext ⟨pt, x⟩
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨S.P.realise t.val.base (iso₀.hom ((Q.realise q₀).symm w)), ?_⟩
      have hF : F_rem (⟨q₀, y₀⟩, w.1) =
          (S.P.realise t.val.base (iso₀.hom ((Q.realise q₀).symm w))).val := by
        have h1 := hF_center ((Q.realise q₀).symm w)
        simpa only [Homeomorph.apply_symm_apply] using h1
      have hu : u₀ w = t.val.map (S.P.realise t.val.base (iso₀.hom ((Q.realise q₀).symm w))) := by
        exact (hu_r (e₀.hom.symm ((Q.realise q₀).symm w))).symm
      dsimp only at hw ⊢
      rw [← hF, ← hu]; exact hw
    · rintro ⟨p, hp⟩
      let w : Q.F.fibre q₀ := Q.realise q₀ (iso₀.hom.symm ((S.P.realise t.val.base).symm p))
      refine ⟨w, ?_⟩
      have hw : (Q.realise q₀).symm w = iso₀.hom.symm ((S.P.realise t.val.base).symm p) :=
        Homeomorph.symm_apply_apply _ _
      have hF : F_rem (⟨q₀, y₀⟩, w.1) = p.1 := by
        have h1 := hF_center ((Q.realise q₀).symm w)
        rw [Homeomorph.apply_symm_apply] at h1
        rw [h1, hw, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
      have hu : u₀ w = t.val.map p := by
        have h1 := hu_r (e₀.hom.symm ((Q.realise q₀).symm w))
        change t.val.map (S.P.realise t.val.base (iso₀.hom ((Q.realise q₀).symm w))) = u₀ w at h1
        rw [hw, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at h1
        exact h1.symm
      dsimp only at hp ⊢
      rw [hF, hu]; exact hp
  have hlift : ∀ y_S ∈ forgottenBall D b₀ ρ ε,
      ∃ t' ∈ U_sol, S.Same t' ((emptyEquiv (J := J) (β := β) (α := α)).symm y_S) := by
    intro y_S hy_S
    obtain ⟨b, rfl, q, hq_UQ, κ, hub_hol, hub_hd⟩ := hfb y_S hy_S
    let u_b : Q.F.fibre q → X := fun z => b.u (κ.hom.symm ((Q.realise q).symm z))
    have hpts_j : ∀ j : Fin S.stab.ℓ,
        ∃ w : Q.F.fibre q, w.1 ∈ W_j j ∧ u_b w ∈ S.stab.D.interior := fun j =>
      hchart_j j q (mem_iInter.mp hq_UQ.2 j) u_b hub_hol
        (lt_of_lt_of_le hub_hd (ENNReal.ofReal_le_ofReal (hδQ_lej j)))
    choose w_j hw_j_W hw_j_int using hpts_j
    let y_new : Fin S.stab.ℓ → (Q.obj q).val.curve.C := fun j => (Q.realise q).symm (w_j j)
    have hy_new_W : ∀ j, (Q.realise q (y_new j)).val ∈ W_j j := fun j => by
      simpa only [y_new, Homeomorph.apply_symm_apply] using hw_j_W j
    obtain ⟨hmem_Urem', hhd_P⟩ := hrem_close q hq_UQ.1 y_new hy_new_W
    have hhd_S := hhd_P u_b (lt_of_lt_of_le hub_hd (ENNReal.ofReal_le_ofReal hδQ_le₁))
    obtain ⟨hy_leg, i_rem, hi_rem⟩ := hrem_iso ⟨q, y_new⟩ hmem_Urem'.1
    have hy_div : ∀ j : Fin S.stab.ℓ, b.u (κ.hom.symm (y_new j)) ∈ S.stab.D.interior := fun j =>
      hw_j_int j
    obtain ⟨t', ht'_base, ht'_graph, ht'_same⟩ :=
      build_solution_from_remark S hAssem Q q b κ y_new hy_leg (c_rem ⟨q, y_new⟩) i_rem hy_div
    have hgraph_eq : t'.val.graph =
        Set.range (fun w : Q.F.fibre q => (F_rem (⟨q, y_new⟩, w.1), u_b w)) := by
      rw [ht'_graph]
      apply congrArg Set.range
      funext w
      have hF : F_rem (⟨q, y_new⟩, w.1) =
          (S.P.realise (c_rem ⟨q, y_new⟩) (i_rem.hom ((Q.realise q).symm w))).val := by
        have h1 := hi_rem ((Q.realise q).symm w)
        simpa only [Homeomorph.apply_symm_apply] using h1
      rw [hF]
    have ht'_U : t' ∈ U_sol := by
      refine hUBS_sub t' (ht'_base.symm ▸ hmem_Urem'.2) ?_
      rw [hgraph_eq, ← hgraph₀]
      exact hhd_S
    exact ⟨t', ht'_U, ht'_same⟩
  -- Step 10: Pull back `@interior _ (coinduced emptyEquiv τ_B) (forgottenBall D b₀ ρ ε)` to `τ_B`.
  letI : TopologicalSpace (StableMapSpace J β g n) :=
    TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ_B
  let V_S : Set (StableMapSpace J β g n) := interior (forgottenBall D b₀ ρ ε)
  have hVS_open : IsOpen V_S := isOpen_interior
  have hb₀_VS : b₀.classOf ∈ V_S := (hPres b₀ ρ (forgottenBall D b₀ ρ ε)).mpr ⟨ε, hε_pos, Subset.rfl⟩
  let V' : Set (ThickenedMapSpace J β α) :=
    (emptyEquiv (J := J) (β := β) (α := α)) ⁻¹' V_S
  refine ⟨V', hVS_open, ?_, ?_⟩
  · show (emptyEquiv (J := J) (β := β) (α := α)) r.classOf ∈ V_S
    exact hb₀_VS
  · intro y' hy'
    have hmem_fb : (emptyEquiv (J := J) (β := β) (α := α)) y' ∈ forgottenBall D b₀ ρ ε :=
      interior_subset hy'
    obtain ⟨t', ht'_U, ht'_same⟩ := hlift _ hmem_fb
    rw [Equiv.symm_apply_apply] at ht'_same
    exact ⟨t', ht'_U, ht'_same⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalSurj
end
