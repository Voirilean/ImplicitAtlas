import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Ordinary
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothLimits

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open scoped Manifold ContDiff
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
variable {g n : ℕ} (h : stableRange g n)

/-- Track smoothness in the construction of SmoothPoint.smoothPoint_lift. -/
theorem lift_smooth (Γ : StableMarked g n) (x : Γ.val.curve.C)
    (hs : Γ.val.curve.nodes = ∅) (hm : x ∉ range Γ.val.mark) :
    (forgetLast h).symm (intoUniversal Γ x) ∈ smoothClasses g (n+1) := by
  have hx : x ∉ Γ.val.curve.nodes := by rw [hs];simp
  let A : StableMarked g (n+1) := ⟨addMark Γ x hx hm,stable_addMark _ _ hx hm⟩
  let e : MarkedCurve.Iso (dropAux (n := n) (r := 1) A.val) Γ.val :=
    { lift := Diffeomorph.refl 𝓘(ℂ,ℂ) Γ.val.curve.N ω
      hom := Equiv.refl Γ.val.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun j => by
        change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x j.castSucc = Γ.val.mark j
        rw [Fin.snoc_castSucc] }
  let s : Stabilization (n := n) (r := 1) A.val :=
    ⟨h,Γ,⇑(Equiv.refl Γ.val.curve.C),Contraction.iso e⟩
  refine ⟨A,hs,((forgetLast h).apply_eq_iff_eq_symm_apply).mp ?_⟩
  rw [forgetLast_apply h _ s]
  have hlast : (A.val.mark (Fin.last n) : Γ.val.curve.C) = x := by
    change Fin.snoc (α := fun _ => Γ.val.curve.C) Γ.val.mark x (Fin.last n) = x
    rw [Fin.snoc_last]
  exact congrArg (intoUniversal Γ) hlast

theorem dense_lift
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    letI := pointedTopology g n
    Dense ((forgetLast h).symm ⁻¹' smoothClasses g (n+1)) := by
  letI := pointedTopology g n
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨x,hx⟩
  obtain ⟨P,hp,b,hb⟩ := hc (UniversalCurve.coarseProjQuot _ x)
  obtain ⟨z,_,rfl⟩ := paired_lift P b hb
  have ho := hu.preimage (total_cont P hp.1)
  obtain ⟨_,hv,a,y,rfl,hs,hm⟩ :=
    dense_iff_inter_open.mp (dense_ordinary h P hp.1) _ ho ⟨z,hx⟩
  refine ⟨_,hv,?_⟩
  change (forgetLast h).symm (P.total (P.realise a y).val) ∈ smoothClasses g (n+1)
  rw [total_realise]
  exact lift_smooth h _ _ hs hm

theorem local_pointed
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    letI := pointedTopology g n
    ∀ x : PointedClasses g n, ∀ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ U := by
  letI := pointedTopology g n
  intro x U hu
  obtain ⟨P,hp,b,hb⟩ := hc (UniversalCurve.coarseProjQuot _ x)
  obtain ⟨z,_,rfl⟩ := paired_lift P b hb
  haveI := P.geom.total_hausdorff
  haveI := ChartedSpace.locallyCompactSpace (TotalModel g n) P.T
  obtain ⟨K,hK,hz⟩ := exists_compact_mem_nhds z
  have ht := total_cont P hp.1
  have hU : P.total ⁻¹' U ∈ 𝓝 z := ht.continuousAt hu
  obtain ⟨W,hw,hc',hs⟩ := exists_mem_nhds_isClosed_subset hU
  exact ⟨P.total '' (K ∩ W), (hK.inter_right hc').image ht,
    (total_open P hp).image_mem_nhds (inter_mem hz hw),
    image_subset_iff.mpr (fun _ h => hs h.2)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
