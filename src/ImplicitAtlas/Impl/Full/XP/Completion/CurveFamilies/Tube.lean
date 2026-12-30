import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Centred
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Cutoff
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PointHol

/-! Neighbourhoods for a moving point, with its collision permitted only along one section. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} (F : CurveFamilyData g n)

structure Tube (a : F.B) (i : Fin n) where
  φ : PartialHomeomorph F.T (BaseModel g n × ℂ)
  center : centred F a i φ
  c : F.T → ℂ
  cont : Continuous c
  outside : ∀ x ∉ φ.source, ∀ᶠ y in 𝓝 x, c y = 0
  V : Opens F.B
  U : Opens (Coord 1)
  ha : a ∈ V
  hz : (0 : Coord 1) ∈ U
  section_in : ∀ b ∈ V, F.F.mark i b ∈ φ.source
  section_one : ∀ b ∈ V, ∀ᶠ y in 𝓝 (F.F.mark i b), c y = 1
  coords : ∀ b ∈ V, ∀ w ∈ U, ok F a φ b (w 0)
  moving_one : ∀ b ∈ V, ∀ w ∈ U, c (point F a φ b (w 0)) = 1
  avoid : ∀ b ∈ V, ∀ w ∈ U, ∀ j, point F a φ b (w 0) = F.F.mark j b → i = j

set_option maxHeartbeats 1200000 in
theorem tube (a : F.B) (i : Fin n) : Nonempty (Tube F a i) := by
  haveI := F.geom.total_hausdorff
  haveI := ChartedSpace.locallyCompactSpace (TotalModel g n) F.T
  obtain ⟨φ,hφ⟩ := get_centred F a i
  obtain ⟨c,hc,hout,hin⟩ := cutoff φ.open_source hφ.1.1
  have hm : ∀ᶠ b in 𝓝 a, F.F.mark i b ∈ φ.source ∧
      ∀ᶠ y in 𝓝 (F.F.mark i b), c y = 1 := by
    have h : ∀ᶠ y in 𝓝 (F.F.mark i a), ∀ᶠ z in 𝓝 y, c z = 1 := eventually_eventually_nhds.mpr hin
    exact ((F.sections i a).continuousAt.tendsto.eventually
      ((show ∀ᶠ y in 𝓝 (F.F.mark i a), y ∈ φ.source from φ.open_source.mem_nhds hφ.1.1).and h))
  have ht : Continuous (fun t : F.B × Coord 1 => (t.1,t.2 0)) :=
    continuous_fst.prod_mk ((continuous_apply _).comp continuous_snd)
  have hp : Tendsto (fun t : F.B × Coord 1 => point F a φ t.1 (t.2 0)) (𝓝 (a,0))
      (𝓝 (F.F.mark i a)) := (point_cont F hφ.1).comp (ht.tendsto (a,0))
  have ho : ∀ᶠ t in 𝓝 (a,(0 : Coord 1)), ok F a φ t.1 (t.2 0) :=
    (ht.tendsto (a,0)).eventually (ok_near F hφ.1)
  have hd : ∀ᶠ t in 𝓝 (a,(0 : Coord 1)), ∀ j, point F a φ t.1 (t.2 0) = F.F.mark j t.1 → i = j := by
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    obtain ⟨V,W,hV,hW,hv,hw,hdis⟩ := t2_separation ((F.F.distinct a).ne hij)
    have hj := ((F.F.mark_continuous j).comp continuous_fst).tendsto (a,(0 : Coord 1))
    filter_upwards [hp (hV.mem_nhds hv),hj (hW.mem_nhds hw)] with t ht' hw'
    exact fun e => (Set.disjoint_left.mp hdis ht' ((congrArg (fun z => z ∈ W) e).mpr hw')).elim
  obtain ⟨V,hV,U,hU,h⟩ := mem_nhds_prod_iff.mp (ho.and ((hp.eventually hin).and hd))
  obtain ⟨S,hS,hSo,ha⟩ := mem_nhds_iff.mp (inter_mem hV hm)
  obtain ⟨R,hR,hRo,hz⟩ := mem_nhds_iff.mp hU
  refine ⟨⟨φ,hφ,c,hc,hout,⟨S,hSo⟩,⟨R,hRo⟩,ha,hz,
    fun _ hb => (hS hb).2.1,fun _ hb => (hS hb).2.2,?_,?_,?_⟩⟩
  · exact fun b hb w hw => (h (show (b,w) ∈ V ×ˢ U from ⟨(hS hb).1,hR hw⟩)).1
  · exact fun b hb w hw => (h (show (b,w) ∈ V ×ˢ U from ⟨(hS hb).1,hR hw⟩)).2.1
  exact fun b hb w hw => (h (show (b,w) ∈ V ×ˢ U from ⟨(hS hb).1,hR hw⟩)).2.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
