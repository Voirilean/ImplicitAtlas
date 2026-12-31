import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing

/-! Domain restrictions in the fixed smooth family of Pardon B.1.7–9, B.2.1–6. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {I : Context} {A : Pointed I} {P : Parameters A} {c : Disks P}
  {U : Set (GWChartParameters P.N P.b)} {d : Disks (restrictBase P U)}

theorem restrictChart (h : ChartOK P) (hU : U ⊆ P.Ω) (ho : IsOpen U) (hz : 0 ∈ U) :
    ChartOK (restrictBase P U) := by
  obtain ⟨hd,_,_,h0,hb,hi,hf,hg⟩ := h
  refine ⟨hd, ho, hz, h0, ?_, fun _ hx => hi (hU hx), hf.mono hU, hg.mono (image_mono hU)⟩
  change IsOpen (P.base '' U)
  have he : P.base '' U = P.base '' P.Ω ∩ P.inv ⁻¹' U := by
    ext q
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hU hx,rfl⟩, show P.inv (P.base x) ∈ U by rwa [hi (hU hx)]⟩
    · rintro ⟨⟨x,hx,rfl⟩,hm⟩
      exact ⟨x,(hi hx) ▸ (show P.inv (P.base x) ∈ U from hm),rfl⟩
  rw [he]
  exact hg.continuousOn.isOpen_inter_preimage hb ho

theorem shrink (h : ChartOK P) {V : Set A.S.P.B} (ho : IsOpen V) (hs : A.S.s ∈ V)
    (hU : U ∈ 𝓝 0) :
    ∃ T ⊆ U, T ⊆ P.Ω ∧ IsOpen T ∧ 0 ∈ T ∧ MapsTo P.base T V := by
  obtain ⟨_,hop,h0,hs',_,_,hc,_⟩ := h
  have hv : P.base ⁻¹' V ∈ 𝓝 0 :=
    (hc.continuousOn.continuousAt (hop.mem_nhds h0)).preimage_mem_nhds
      (ho.mem_nhds (by rwa [hs']))
  obtain ⟨T,ht,ht',ht0⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem (hop.mem_nhds h0) hv))
  exact ⟨T,fun _ hx => (ht hx).1,fun _ hx => (ht hx).2.1,ht',ht0,
    fun _ hx => (ht hx).2.2⟩

/-- Replace only the finite compact charts. All three node parametrizations
are kept, even at parameters outside the restricted open set. -/
def replaceDisks (c : Disks P) (U : Set (GWChartParameters P.N P.b))
    {m : ℕ} (f : ∀ p, Fin m → PlaneCoord → (presentation P).Riem p)
    (g : Fin m → A.S.P.T → GWChartParameters P.N P.b × PlaneCoord) :
    Disks (restrictBase P U) :=
  ⟨m,f,g,c.pair,c.xy,c.cyl⟩

theorem retain_nodes (h : c.NodeAtlas) (hr : Retains c U d) : d.NodeAtlas := by
  obtain ⟨hU,_,_,_,hp,hx,hy⟩ := hr
  unfold Cover.NodeAtlas Cover.endPt
  rw [hp,hx,hy]
  refine ⟨fun j => ⟨(h.1 j).1.mono ?_, (h.1 j).2.mono ?_⟩,fun p hpu => h.2 p (hU hpu)⟩
  · rintro q ⟨p,hp',z,hz,rfl⟩
    exact ⟨p,hU hp',z,hz,rfl⟩
  · exact fun t ht => ⟨hU ht.1,ht.2⟩

theorem retain_clearance {K : Set A.S.P.T} {W : Central A → Set I.X}
    (h : Clearance c K W) (hr : Retains c U d) : Clearance d K W := by
  unfold Clearance Cover.middle
  rw [hr.2.2.2.2.1]
  exact ⟨fun p hp => h.1 p (hr.1 hp),h.2⟩

theorem conclude {V : Set A.S.P.B} {O : Set A.S.P.T}
    {B : Fin I.r → Set A.S.P.T} {W : Central A → Set I.X}
    (hw : Windows A.S V O B) (hp : ChartOK P) (hn : c.NodeAtlas)
    (hc : Clearance c Oᶜ W) (hr : Retains c U d) (hv : MapsTo P.base U V)
    (ha : d.CoreAtlas) :
    Retains c U d ∧ MapsTo P.base U V ∧ ChartOK (restrictBase P U) ∧
      d.NodeAtlas ∧ Clearance d Oᶜ W ∧ d.CoreAtlas ∧ LabelData d B := by
  have h := retain_clearance hc hr
  exact ⟨hr,hv,restrictChart hp hr.1 hr.2.1 hr.2.2.1,retain_nodes hn hr,h,ha,
    labelData_of_windows hw d hv h⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
