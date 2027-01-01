import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Injectivity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Smoothness

/-!
# Smooth Banach Core Op Solution Map `toTuple`

Assembles the open neighborhood `B ⊆ pde.B_pde` of `0` and the continuous injective solution map
`toTuple : E_tot → AN.GWTuple setup.S.input` characterizing `IsModuliPoint` via
`(pde.F_pde w, geom.F_inc w) = 0`, proving `SmoothBanachCoreOpTuple`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Main

set_option maxHeartbeats 2000000

private lemma gwTuple_map_eq_of_eq {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x}
    {t₁ t₂ : AN.GWTuple setup.S.input} (h : t₁ = t₂)
    (q₁ : setup.S.P.F.fibre t₁.base) (q₂ : setup.S.P.F.fibre t₂.base)
    (hq : q₁.val = q₂.val) : t₁.map q₁ = t₂.map q₂ := by
  subst h
  rw [Subtype.ext hq]

/-- Construct `SmoothBanachOpTuple` for any smooth regular point setup, trivialization,
geometric family, and local PDE operator. -/
theorem exists_smoothBanachOpTuple {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {τR : TopologicalSpace ↥(locus J β α)}
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)
    (triv : SmoothFibreTriv setup)
    (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom)
    (hol : atlas.Holomorphic) :
    Nonempty (SmoothBanachOpTuple setup triv geom pde) := by
  letI := τR
  obtain ⟨hcenter, -⟩ := setup.S_comp
  obtain ⟨mp⟩ := exists_movingPtsData geom pde hcenter
  obtain ⟨B_cont, hB_cont_open, h0_Bcont, hB_cont_sub, hcont⟩ :=
    exists_open_toTuple_cont geom pde mp
  obtain ⟨B_mod, hB_mod_open, h0_Bmod, hB_mod_sub, hmod⟩ :=
    exists_open_moduli_iff hol geom pde mp hcenter hB_cont_open h0_Bcont hB_cont_sub hcont
  obtain ⟨B_inj, hB_inj_open, h0_Binj, hinj⟩ := exists_open_tuple_inj geom
  let B := B_mod ∩ B_inj
  refine ⟨{
    B := B
    isOpen_B := hB_mod_open.inter hB_inj_open
    zero_mem_B := ⟨h0_Bmod, h0_Binj⟩
    B_sub := inter_subset_left.trans (hB_mod_sub.trans (hB_cont_sub.trans mp.B_pts_sub))
    toTuple := toTupleOf geom pde mp
    toTuple_zero := toTupleOf_zero geom pde mp
    toTuple_base := fun w _ => toTupleOf_base geom pde mp w
    toTuple_param := fun w _ => toTupleOf_param geom pde mp w
    toTuple_map := fun w _ z => toTupleOf_map geom pde mp w z
    toTuple_moduli_iff := fun w hw => hmod w hw.1
    toTuple_continuousOn := hcont.mono (fun _ hw => hB_mod_sub hw.1.1)
    toTuple_injOn := fun w₁ hw₁ w₂ hw₂ heq => by
      have hb : geom.b w₁ = geom.b w₂ := congrArg AN.GWTuple.base heq
      have hκ : geom.κ w₁ = geom.κ w₂ := by
        rw [← toTupleOf_param geom pde mp w₁, ← toTupleOf_param geom pde mp w₂, heq]
      have hU : ∀ q : setup.S.P.F.fibre (geom.b w₁),
          geom.U (w₁, q.val) = geom.U (w₂, q.val) := fun q =>
        gwTuple_map_eq_of_eq heq q ⟨q.val, q.property.trans hb⟩ rfl
      exact hinj w₁ hw₁.1.2 w₂ hw₂.1.2 hb hκ hU
  }⟩

/-- Target theorem for `XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE_OP_TUPLE`. -/
theorem proved : SmoothBanachCoreOpTuple := by
  unfold SmoothBanachCoreOpTuple AtlasRegularityStages.Statement SmoothBanachCoreOpTupleAt
    SmoothOrient.AtRegular
  dsimp only
  intros
  rename_i setup triv geom pde
  exact exists_smoothBanachOpTuple setup triv geom pde (by assumption)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Main
