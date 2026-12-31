import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing

/-! Shrink the diagonal neighbourhood uniformly over the closed cutoff interval. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X]
local notation "𝕀" => 𝓘(ℝ, V)
local notation "TX" => TangentBundle 𝕀 X
local notation "𝕋" => ModelWithCorners.tangent 𝕀
local notation "𝔻" => ModelWithCorners.prod 𝕀 𝕀

theorem smulAt {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {K : ModelWithCorners ℝ E H}
    [TopologicalSpace N] [ChartedSpace H N]
    {u : N → TX} {r : N → ℝ} {z : N} (hu : ContMDiffAt K 𝕋 ∞ u z)
    (hr : ContMDiffAt K 𝓘(ℝ) ∞ r z) :
    ContMDiffAt K 𝕋 ∞ (fun a => (⟨(u a).1, r a • (u a).2⟩ : TX)) z := by
  rw [Bundle.contMDiffAt_totalSpace] at hu ⊢
  refine ⟨hu.1, (hr.smul hu.2).congr_of_eventuallyEq ?_⟩
  filter_upwards with a
  simp only [TangentBundle.trivializationAt_apply, map_smul]

/-- An open neighbourhood working simultaneously for both inputs and every cutoff value. -/
theorem windows {I : Context} {T : AtlasFamily.Tube I} (h : T.Good) (x : I.X) :
    ∃ U, TubeWindow T x U := by
  letI := I.J.ac.manifold
  obtain ⟨hos, hot, he, hl, _, h0, hle, _⟩ := h
  obtain ⟨hx, hz, _⟩ := h0 x
  have hd := hle (⟨x,0⟩ : I.TX) hx
  change (x,T.exp x 0) ∈ T.target ∧ T.log x (T.exp x 0) = 0 at hd
  rw [hz] at hd
  let L : ℝ × I.X × I.X → I.TX := fun a => ⟨x,a.1 • T.log x a.2.1⟩
  let R : Set (ℝ × I.X × I.X) := {a | (x,a.2.1) ∈ T.target ∧ L a ∈ T.source ∧
    (a.2.2,T.exp x (L a).2) ∈ T.target}
  have hsub : Icc (0:ℝ) 1 ×ˢ {(x,x)} ⊆ interior R := by
    rintro ⟨t,z,w⟩ ⟨_,hz'⟩
    change (z,w) = (x,x) at hz'
    obtain ⟨hz1,hz2⟩ := Prod.mk.inj hz'
    subst z w
    let K := 𝓘(ℝ).prod (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V))
    have p : ContMDiffAt K (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞
        (fun a : ℝ × I.X × I.X => (x,a.2.1)) (t,x,x) :=
      contMDiffAt_const.prod_mk (contMDiffAt_fst.comp _ contMDiffAt_snd)
    have hl' : ContMDiffAt K 𝓘(ℝ,I.V).tangent ∞ L (t,x,x) :=
      smulAt (X := I.X) (V := I.V) (K := K) (u := fun a : ℝ × I.X × I.X => (⟨x,T.log x a.2.1⟩ : I.TX)) (r := Prod.fst) ((hl.contMDiffAt (hot.mem_nhds hd.1)).comp (f := fun a : ℝ × I.X × I.X => (x,a.2.1)) (t,x,x) p) contMDiffAt_fst
    have hL : L (t,x,x) = ⟨x,0⟩ := by simp only [L,hd.2,smul_zero]
    have hsrc : L (t,x,x) ∈ T.source := hL.symm ▸ hx
    have he' := (he.contMDiffAt (hos.mem_nhds hsrc)).comp _ hl'
    have hp : ContinuousAt (fun a : ℝ × I.X × I.X => (a.2.2,T.exp x (L a).2)) (t,x,x) :=
      (continuous_snd.snd.continuousAt).prod he'.continuousAt
    have ht : (x,T.exp x (L (t,x,x)).2) ∈ T.target := by rw [hL]; change (x,T.exp x 0) ∈ T.target; rw [hz]; exact hd.1
    exact mem_interior_iff_mem_nhds.mpr (inter_mem
      (p.continuousAt.preimage_mem_nhds (hot.mem_nhds hd.1))
      (inter_mem (hl'.continuousAt.preimage_mem_nhds (hos.mem_nhds hsrc))
        (hp.preimage_mem_nhds (hot.mem_nhds ht))))
  obtain ⟨A,B,_,hB,ha,hb,hAB⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior hsub
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hB.mem_nhds (hb (mem_singleton (x,x))))
  refine ⟨interior U ∩ interior V, isOpen_interior.inter isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.mpr hU,mem_interior_iff_mem_nhds.mpr hV⟩,?_⟩
  intro z hZ
  have haux (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : I.X) (hw : w ∈ V) :
      (t,z,w) ∈ R := interior_subset (hAB ⟨ha ht,hUV ⟨interior_subset hZ.1,hw⟩⟩)
  refine ⟨(haux 0 ⟨le_rfl,zero_le_one⟩ z (interior_subset hZ.2)).1,fun t ht => ?_⟩
  exact ⟨(haux t ht z (interior_subset hZ.2)).2.1,
    fun w hw => (haux t ht w (interior_subset hw.2)).2.2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube
