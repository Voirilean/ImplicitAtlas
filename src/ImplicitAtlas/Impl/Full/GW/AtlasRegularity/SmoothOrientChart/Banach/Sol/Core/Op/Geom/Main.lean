import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.IncidenceOp

/-!
# Entry Point for `XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE_OP_GEOM`

Assembles `SmoothBanachOpGeom setup triv` from `GeomFamily` and `IncidenceOp`, and proves
`SmoothBanachCoreOpGeom`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.Main

/-- Assemble `SmoothBanachOpGeom setup triv` for any smooth regular slice setup and fibre trivialization. -/
theorem build_smoothBanachOpGeom {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup) :
    Nonempty (SmoothBanachOpGeom setup triv) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.B :=
    isManifold_real_of_complex
  obtain ⟨R₁, hR₁_open, h0R₁, _, hvary⟩ :=
    exists_vary_contMDiffOn_one setup.M setup.ch.toCoordinates
  let inc := buildIncidenceOp setup triv hR₁_open h0R₁ hvary
  let B_geom : Set (ParamSpace setup) := triv.Ω_B ×ˢ inc.U_inc ×ˢ Set.univ
  have hB_open : IsOpen B_geom := triv.isOpen_Ω_B.prod (inc.isOpen_U_inc.prod isOpen_univ)
  have h0B : (0 : ParamSpace setup) ∈ B_geom := ⟨triv.zero_mem_Ω_B, inc.zero_mem_U_inc, mem_univ _⟩
  have hU_sm := contMDiffOn_U setup triv hvary (B := B_geom) (fun w hw => inc.U_inc_sub hw.2.1)
  refine ⟨{
    B_geom := B_geom
    isOpen_B_geom := hB_open
    zero_mem_B_geom := h0B
    b := fun w => triv.b₀ w.1
    κ := fun w => setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2)
    U := fun p => vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2))
    b_def := fun _ => rfl
    κ_def := fun _ => rfl
    U_def := fun _ _ => rfl
    contMDiffOn_b := triv.contMDiffOn_b₀.comp (contDiff_fst.contMDiff.contMDiffOn.of_le le_top)
      (fun w hw => hw.1)
    contDiffOn_κ := contDiffOn_kappa setup B_geom
    smooth_zero := by
      have h0 : triv.b₀ 0 = setup.S.s := triv.b₀_zero
      refine ⟨setup.a, ?_, setup.a_class, setup.a_smooth, setup.S.stab.transverse, ?_, ?_⟩
      · dsimp only
        exact h0.symm ▸ dropAuxIso setup
      · simp
      · intro c
        dsimp only
        have hπ := triv.π_N_central c
        have hgen : ∀ (s' : setup.S.P.B) (hs : s' = setup.S.s),
            setup.a.val.u c =
              vary setup.ch.toCoordinates 0
                (setup.a.val.domain.curve.ν
                  (triv.π_N (setup.S.P.realise s'
                    ((hs.symm ▸ dropAuxIso setup : MarkedCurve.Iso setup.a.val.domain
                      (dropAux (setup.S.P.obj s').val)).hom c)).val)) := by
          rintro _ rfl
          change setup.a.val.u c = vary setup.ch.toCoordinates 0
            (setup.a.val.domain.curve.ν
              (triv.π_N (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val))
          rw [vary_zero, hπ]
        exact hgen (triv.b₀ 0) h0
    mark_zero := fun j => by
      simp only [Prod.snd_zero, Prod.fst_zero, vary_zero, triv.π_N_mark 0 triv.zero_mem_Ω_B j]
      exact setup.S.stab.hits j
    extends_on := fun w hw q hproj =>
      ⟨B_geom ×ˢ triv.W_T,
       fun p => vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2)),
       ⟨hw, triv.fibre_sub_W_T w.1 hw.1 q hproj⟩,
       ⟨hB_open.prod triv.isOpen_W_T, hU_sm, fun _ _ _ _ => rfl⟩⟩
    deriv_inj_zero_geom := deriv_inj_zero_geom setup triv hB_open h0B (fun _ hw => hw.1) hU_sm
    F_inc := inc.F_inc
    F_inc_zero := inc.F_inc_zero
    contDiffOn_F_inc := inc.contDiffOn_F_inc
    F_inc_vert_indep := inc.F_inc_vert_indep
    F_inc_vert_ker := inc.F_inc_vert_ker
    F_inc_vert_surj := inc.F_inc_vert_surj
    F_inc_eq_zero_iff := inc.F_inc_eq_zero_iff
  }⟩

theorem proved : SmoothBanachCoreOpGeom := by
  unfold SmoothBanachCoreOpGeom Statement SmoothBanachCoreOpGeomAt AtRegular
  dsimp only
  intros
  rename_i setup triv
  exact build_smoothBanachOpGeom setup triv

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom.Main
