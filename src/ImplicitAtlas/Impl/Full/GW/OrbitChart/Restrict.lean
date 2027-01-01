import ImplicitAtlas.Impl.Full.GW.OrbitChart.OrbitNeighborhood
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic

/-!
# Restricting a versal patch to an invariant orbit neighborhood as a `ThickeningFamily`

Given `OrbitData P b₀`, we restrict `P.toData hP.1` to the `Γ`-invariant open neighborhood
`D.U ⊆ P.B`, drop the `n + r` global marking sections to `0` sections, establish
`SecondCountableTopology` on both base and total space (via the single chart containing
`D.U`, properness, and `ChartedSpace.secondCountable_of_sigmaCompact`), and assemble
the `ThickeningFamily g n r` with full faithfulness.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation

namespace ImplicitAtlas.Impl.Full.GW.OrbitChart

variable {g n r : ℕ}

/-- Drop all `m` global marking sections of a `NodalCurveFamily` to `0` sections, keeping the
projection unchanged. -/
def dropMarksFamily {B T : Type} [TopologicalSpace B] [TopologicalSpace T] {m : ℕ}
    (F : NodalCurveFamily B T m) : NodalCurveFamily B T 0 where
  proj := F.proj
  mark := Fin.elim0
  mark_section i := Fin.elim0 i
  distinct _ i := Fin.elim0 i
  proj_continuous := F.proj_continuous
  mark_continuous i := Fin.elim0 i

/-- Differential geometry of `dropMarksFamily F` is inherited verbatim from `F`. -/
def dropMarksGeometry {B T : Type} [TopologicalSpace B] [TopologicalSpace T] {m : ℕ}
    {EM HM EC HC : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
    {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HM B] [ChartedSpace HC T]
    {F : NodalCurveFamily B T m} (G : NodalGeometry F IM IC) :
    NodalGeometry (dropMarksFamily F) IM IC where
  base := G.base
  total := G.total
  base_finite := G.base_finite
  total_finite := G.total_finite
  base_hausdorff := G.base_hausdorff
  total_hausdorff := G.total_hausdorff
  projection := G.projection
  sections i := Fin.elim0 i
  marked_smooth i := Fin.elim0 i
  open_smooth := G.open_smooth
  nodes := G.nodes
  norm s :=
    { surface := (G.norm s).surface
      ν := (G.norm s).ν
      continuous := (G.norm s).continuous
      onto := (G.norm s).onto
      unique_lift := (G.norm s).unique_lift
      two_lifts := (G.norm s).two_lifts
      smooth := (G.norm s).smooth
      vertical := (G.norm s).vertical
      immersion := (G.norm s).immersion
      spans := (G.norm s).spans }
  j := G.j
  sq := G.sq
  smooth_j := G.smooth_j
  compatible := G.compatible

/-- An open subset contained in a single coordinate chart of a manifold modeled on `BaseModel`
is second-countable. -/
lemma secondCountable_of_sub_chart (P : CurvePatch g (n + r)) (b₀ : P.B)
    {U : Set P.B} (hU : IsOpen U) (hsub : U ⊆ (chartAt (BaseModel g (n + r)) b₀).source) :
    SecondCountableTopology (⟨U, hU⟩ : Opens P.B) := by
  let φ := chartAt (BaseModel g (n + r)) b₀
  let f : (⟨U, hU⟩ : Opens P.B) → BaseModel g (n + r) := fun m => φ m.1
  have hind : Topology.IsInducing f := by
    let g1 : (⟨U, hU⟩ : Opens P.B) → φ.source := fun m => ⟨m.1, hsub m.2⟩
    have hg1 : Topology.IsInducing g1 :=
      Topology.IsInducing.of_comp (continuous_subtype_val.subtype_mk _)
        continuous_subtype_val Topology.IsInducing.subtypeVal
    have hg2 : Topology.IsInducing (fun x : φ.source => (φ x.1 : BaseModel g (n + r))) := by
      exact Topology.IsInducing.subtypeVal.comp φ.toHomeomorphSourceTarget.isInducing
    exact hg2.comp hg1
  exact hind.secondCountableTopology

/-- Assemble the `ThickeningFamily g n r` on the invariant orbit neighborhood `D.U`. -/
def buildThickeningFamily (P : CurvePatch g (n + r)) (hP : WT.HolomorphicPatch P)
    (b₀ : P.B) (D : OrbitData P b₀) : ThickeningFamily g n r := by
  let Q := P.toData hP
  let M : Opens P.B := restrictBase Q D.U D.isOpen_U
  let C : Opens P.T := restrictTotal Q D.U D.isOpen_U
  let F_res := restrictFamily Q D.U D.isOpen_U
  let G_res := restrictGeometry Q D.U D.isOpen_U
  let Q_res := restrictData Q D.U D.isOpen_U
  letI : SecondCountableTopology M := secondCountable_of_sub_chart P b₀ D.isOpen_U D.sub_chart
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (BaseModel g (n + r)) M
  letI : SigmaCompactSpace M := inferInstance
  have hSigmaC : SigmaCompactSpace C := by
    refine ⟨⟨fun k => F_res.proj ⁻¹' compactCovering M k,
      fun k => Q_res.proper _ (isCompact_compactCovering M k), ?_⟩⟩
    rw [← Set.preimage_iUnion, iUnion_compactCovering M, Set.preimage_univ]
  letI : SigmaCompactSpace C := hSigmaC
  letI : SecondCountableTopology C :=
    ChartedSpace.secondCountable_of_sigmaCompact (TotalModel g (n + r)) C
  let baseAct : MulAction (AuxAut (P.obj b₀)) M :=
    { smul := fun γ m => ⟨(D.loc γ).f m.1, D.mapsTo_base γ m.2⟩
      one_smul := fun m => Subtype.ext (D.one_base m.1 m.2)
      mul_smul := fun γ₁ γ₂ m => Subtype.ext (D.mul_base γ₁ γ₂ m.1 m.2).symm }
  let totalAct : MulAction (AuxAut (P.obj b₀)) C :=
    { smul := fun γ z =>
        ⟨(D.loc γ).u z.1, by
          show P.F.proj ((D.loc γ).u z.1) ∈ D.U
          have hzsrc : z.1 ∈ (D.loc γ).u.source := by
            rw [(D.loc γ).u_source]
            exact D.sub_source γ z.2
          rw [(D.loc γ).proj_u hzsrc]
          exact D.mapsTo_base γ z.2⟩
      one_smul := fun z => Subtype.ext (D.one_total z.1 z.2)
      mul_smul := fun γ₁ γ₂ z => Subtype.ext (D.mul_total γ₁ γ₂ z.1 z.2).symm }
  letI : MulAction (AuxAut (P.obj b₀)) M := baseAct
  letI : MulAction (AuxAut (P.obj b₀)) C := totalAct
  letI : MulAction (AuxAut (P.obj b₀)) (restrictTotal Q D.U D.isOpen_U) := totalAct
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + r)) ∞ P.B := P.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + r)) ∞ P.T := P.geom.total
  exact
    { Γ := AuxAut (P.obj b₀)
      M := M
      C := C
      F := dropMarksFamily F_res
      geom := dropMarksGeometry G_res
      proper := Q_res.proper
      obj := fun m => P.obj m.1
      realise := fun m => (P.realise m.1).trans (restrictFibreHomeo Q D.U D.isOpen_U m)
      norm := fun m => P.norm m.1
      descent := fun m z => by
        apply Subtype.ext
        apply Subtype.ext
        change ((P.realise m.1) ((P.obj m.1).val.curve.ν z)).val =
          ((P.geom.norm m.1).ν (P.norm m.1 z)).val
        exact congrArg Subtype.val (P.descent m.1 z)
      actM := fun γ m => by
        rw [← contMDiffWithinAt_univ, contMDiffWithinAt_opens_iff M (fun x : M => γ • x) univ m]
        have hf : ContMDiffOn 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, BaseModel g (n + r)) ∞
            (D.loc γ).f (D.loc γ).f.source := contMDiffOn_real_of_hol (D.loc γ).f_hol
        have hfat := (hf m.1 (D.sub_source γ m.2)).contMDiffAt
          ((D.loc γ).f.open_source.mem_nhds (D.sub_source γ m.2))
        exact (hfat.comp m (contMDiff_subtype_val (n := ∞) m)).contMDiffWithinAt
      actC := fun γ z => by
        rw [← contMDiffWithinAt_univ, contMDiffWithinAt_opens_iff C (fun x : C => γ • x) univ z]
        have hu : ContMDiffOn 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) ∞
            (D.loc γ).u (D.loc γ).u.source := contMDiffOn_real_of_hol (D.loc γ).u_hol
        have hzsrc : z.1 ∈ (D.loc γ).u.source := by
          rw [(D.loc γ).u_source]; exact D.sub_source γ z.2
        have huat := (hu z.1 hzsrc).contMDiffAt ((D.loc γ).u.open_source.mem_nhds hzsrc)
        exact (huat.comp z (contMDiff_subtype_val (n := ∞) z)).contMDiffWithinAt
      equivariant := fun γ z => by
        apply Subtype.ext
        have hzsrc : z.1 ∈ (D.loc γ).u.source := by
          rw [(D.loc γ).u_source]; exact D.sub_source γ z.2
        exact (D.loc γ).proj_u hzsrc
      actsByIso := fun γ m => by
        obtain ⟨i, hi⟩ := (D.loc γ).fibre_iso m.1 (D.sub_source γ m.2)
        refine ⟨γ.perm, i, fun x => ?_⟩
        apply Subtype.ext
        exact hi x
      full := fun m b σ e => by
        -- Existence
        have hbase_eq : P.base m.1 = (reindexPatch P σ).base b.1 :=
          (DMcoarsePoint_eq _ (P.obj m.1) (reindexStable (P.obj b.1) σ)).mpr
            (markedIso_iff_nonemptyIso.mpr ⟨e⟩)
        have hbase₀ : P.base b₀ = (reindexPatch P σ).base b₀ := by
          by_contra hne
          exact D.perm_sep σ hne m.1 m.2 b.1 b.2 hbase_eq
        obtain ⟨e₀⟩ := markedIso_iff_nonemptyIso.mp
          ((DMcoarsePoint_eq _ (P.obj b₀) (reindexStable (P.obj b₀) σ)).mp hbase₀)
        let γ₀ : AuxAut (P.obj b₀) := AuxAut.ofIso σ e₀
        obtain ⟨i₀, hi₀⟩ := (D.loc γ₀).fibre_iso m.1 (D.sub_source γ₀ m.2)
        let e' : MarkedCurve.Iso (P.obj (γ₀ • m).1).val (P.obj b.1).val :=
          unreindexIso σ (i₀.symm.trans e)
        obtain ⟨g, ⟨hgm, hgx⟩, -⟩ := P.full (γ₀ • m).1 b.1 e'
        have hgb₀ : g • b₀ = b₀ := by
          by_contra hne
          exact D.group_disjoint g hne (γ₀ • m).1 (γ₀ • m).2 (hgm.symm ▸ b.2)
        obtain ⟨γ_g, -, hγg_b, hγg_z⟩ := D.group_agree g hgb₀
        let γ : AuxAut (P.obj b₀) := γ_g * γ₀
        have hγ_m : γ • m = b := by
          apply Subtype.ext
          change (D.loc (γ_g * γ₀)).f m.1 = b.1
          rw [← D.mul_base γ_g γ₀ m.1 m.2, hγg_b ((D.loc γ₀).f m.1) (D.mapsTo_base γ₀ m.2)]
          exact hgm
        have hγ_x : ∀ x, γ • (((P.realise m.1).trans (restrictFibreHomeo Q D.U D.isOpen_U m) x).val : C) =
            (((P.realise b.1).trans (restrictFibreHomeo Q D.U D.isOpen_U b) (e.hom x)).val : C) := by
          intro x
          apply Subtype.ext
          change (D.loc (γ_g * γ₀)).u (P.realise m.1 x).val = (P.realise b.1 (e.hom x)).val
          have hm_mem : (P.realise m.1 x).val ∈ P.F.proj ⁻¹' D.U := by
            show P.F.proj (P.realise m.1 x).val ∈ D.U
            rw [(P.realise m.1 x).property]; exact m.2
          rw [← D.mul_total γ_g γ₀ _ hm_mem, hi₀ x]
          have hγm_mem : (P.realise (γ₀ • m).1 (i₀.hom x)).val ∈ P.F.proj ⁻¹' D.U := by
            show P.F.proj (P.realise (γ₀ • m).1 (i₀.hom x)).val ∈ D.U
            rw [(P.realise (γ₀ • m).1 (i₀.hom x)).property]; exact (γ₀ • m).2
          change (D.loc γ_g).u (P.realise (γ₀ • m).1 (i₀.hom x)).val = _
          rw [hγg_z _ hγm_mem, hgx (i₀.hom x)]
          show (P.realise b.1 (e.hom (i₀.hom.symm (i₀.hom x)))).val = _
          rw [Equiv.symm_apply_apply]
        refine ⟨γ, ⟨hγ_m, hγ_x⟩, ?_⟩
        -- Uniqueness
        rintro γ' ⟨hγ'm, hγ'x⟩
        let δ : AuxAut (P.obj b₀) := γ⁻¹ * γ'
        have hδm : δ • m = m := by
          rw [mul_smul, hγ'm, ← hγ_m, inv_smul_smul]
        have hδx : ∀ x, (D.loc δ).u (P.realise m.1 x).val = (P.realise m.1 x).val := by
          intro x
          let z := ((P.realise m.1).trans (restrictFibreHomeo Q D.U D.isOpen_U m) x).val
          have h1 : δ • z = z := by
            calc δ • z = γ⁻¹ • (γ' • z) := mul_smul γ⁻¹ γ' z
              _ = γ⁻¹ • (γ • z) := congrArg (fun w => γ⁻¹ • w) ((hγ'x x).trans (hγ_x x).symm)
              _ = z := inv_smul_smul γ z
          exact congrArg Subtype.val h1
        have hδperm : δ.perm = 1 := by
          have hmeq : (D.loc δ).f m.1 = m.1 := congrArg Subtype.val hδm
          have hfi := (D.loc δ).fibre_iso m.1 (D.sub_source δ m.2)
          rw [hmeq] at hfi
          obtain ⟨i', hi'⟩ := hfi
          have hihom : ∀ x, i'.hom x = x := fun x =>
            (P.realise m.1).injective (Subtype.ext ((hi' x).symm.trans (hδx x)))
          apply auxIndex_inj (n := n)
          refine Equiv.ext fun j => ?_
          have hmj := i'.hom_mark j
          rw [hihom] at hmj
          rw [auxIndex_one]
          exact ((P.obj m.1).val.legal.1 hmj).symm
        let eδ : MarkedCurve.Iso (P.obj b₀).val (P.obj b₀).val :=
          { lift := δ.chosenIso.lift
            hom := δ.chosenIso.hom
            hom_ν := δ.chosenIso.hom_ν
            hom_mark := fun j => by
              have hj := δ.chosenIso.hom_mark j
              refine hj.trans ?_
              show (P.obj b₀).val.mark (auxIndex n δ.perm j) = (P.obj b₀).val.mark j
              rw [hδperm, auxIndex_one]; rfl }
        obtain ⟨g, ⟨hgb₀, hgx₀⟩, -⟩ := P.full b₀ b₀ eδ
        obtain ⟨γ_g, -, -, hγg_z⟩ := D.group_agree g hgb₀
        have hδeq : γ_g = δ := by
          apply AuxAut.ext
          refine Equiv.ext fun x => ?_
          have hb₀_mem : (P.realise b₀ x).val ∈ P.F.proj ⁻¹' D.U := by
            show P.F.proj (P.realise b₀ x).val ∈ D.U
            rw [(P.realise b₀ x).property]; exact D.mem_U
          have hval : (P.realise b₀ (γ_g.hom x)).val = (P.realise b₀ (δ.hom x)).val := by
            rw [← (D.loc γ_g).central x, hγg_z _ hb₀_mem, hgx₀ x]
            exact congrArg (fun q => (P.realise b₀ q).val)
              (congrFun (congrArg DFunLike.coe δ.chosenIso_hom) x)
          exact (P.realise b₀).injective (Subtype.ext hval)
        have hgm : g • m.1 = m.1 := by
          have hm1 : (D.loc γ_g).f m.1 = m.1 := by
            rw [hδeq]; exact congrArg Subtype.val hδm
          have hgb := (D.group_agree g hgb₀).choose_spec.2.1
          -- Use `equivariant` via any point of the fibre over `m`
          obtain ⟨z0⟩ := (P.geom.norm m.1).surface.nonempty
          let x0 := (P.realise m.1).symm ((P.geom.norm m.1).ν z0)
          have hm_mem : (P.realise m.1 x0).val ∈ P.F.proj ⁻¹' D.U := by
            show P.F.proj (P.realise m.1 x0).val ∈ D.U
            rw [(P.realise m.1 x0).property]; exact m.2
          have hfx0 : g • (P.realise m.1 x0).val = (P.realise m.1 x0).val := by
            rw [← hγg_z _ hm_mem, hδeq]; exact hδx x0
          have hp := (P.realise m.1 x0).property
          calc g • m.1 = g • P.F.proj (P.realise m.1 x0).val := by rw [hp]
            _ = P.F.proj (g • (P.realise m.1 x0).val) := (P.equivariant g _).symm
            _ = P.F.proj (P.realise m.1 x0).val := by rw [hfx0]
            _ = m.1 := hp
        have hg_fix : ∀ x, g • (P.realise m.1 x).val = (P.realise m.1 x).val := by
          intro x
          have hm_mem : (P.realise m.1 x).val ∈ P.F.proj ⁻¹' D.U := by
            show P.F.proj (P.realise m.1 x).val ∈ D.U
            rw [(P.realise m.1 x).property]; exact m.2
          rw [← hγg_z _ hm_mem, hδeq]
          exact hδx x
        obtain ⟨g', -, huniq⟩ := P.full m.1 m.1 (MarkedCurve.Iso.refl (P.obj m.1).val)
        have hg1 : g = 1 :=
          (huniq g ⟨hgm, hg_fix⟩).trans (huniq 1 ⟨one_smul P.G m.1, fun x => one_smul P.G _⟩).symm
        have hδ1 : δ = 1 := by
          apply AuxAut.ext
          refine Equiv.ext fun x => ?_
          have hval : (P.realise b₀ (δ.hom x)).val = (P.realise b₀ x).val := by
            have h1 := hgx₀ x
            rw [hg1, one_smul] at h1
            have h2 := congrArg (fun q => (P.realise b₀ q).val)
              (congrFun (congrArg DFunLike.coe δ.chosenIso_hom) x)
            exact h2.symm.trans h1.symm
          exact (P.realise b₀).injective (Subtype.ext hval)
        exact (inv_mul_eq_one.mp hδ1).symm }

end ImplicitAtlas.Impl.Full.GW.OrbitChart
