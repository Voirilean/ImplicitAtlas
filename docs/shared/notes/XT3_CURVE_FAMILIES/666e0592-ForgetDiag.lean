import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OrdinaryDrop
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Ordinary
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothLimits
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeNeck
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeRead
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeOld
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticBase
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterBridge

-- file: DenseInverse
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-- The inverse of a continuous bijection is continuous if it is so on a dense
stratum with dense inverse image, and that stratum is locally connected even at
the missing points. No compactness of the whole source is required. -/
theorem inverse_of_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X ≃ Y) (hf : Continuous f) (S : Set Y)
    (hk : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ U)
    (hd : Dense S) (hd' : Dense (f ⁻¹' S))
    (hl : ∀ y ∉ S, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ S))
    (hc : ∀ y ∈ S, ContinuousAt f.symm y) :
    Continuous f.symm := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hys : y ∈ S
  · exact hc _ hys
  intro A hA
  obtain ⟨K,hK,hx,hKA⟩ := hk _ A hA
  have hclosed := (hK.image hf).isClosed
  have hbound := ((hK.inter_right (isOpen_interior (s := K)).isClosed_compl).image hf).isClosed
  have hy : y ∈ (f '' (K \ interior K))ᶜ := by
    rintro ⟨x,⟨_,hn⟩,rfl⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (by simpa using hx))
  obtain ⟨V,hV,hVU,hconn⟩ := hl _ hys _ (hbound.isOpen_compl.mem_nhds hy)
  have hz : ∀ z ∈ V ∩ S, z ∈ f '' K → z ∈ interior (f '' K) := by
    rintro _ ⟨hv,hs⟩ ⟨x,hk,rfl⟩
    have hi : x ∈ interior K := by
      by_contra hn
      exact hVU hv ⟨x,⟨hk,hn⟩,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have ht : K ∈ 𝓝 (f.symm (f x)) := by
      rw [f.symm_apply_apply]
      exact mem_interior_iff_mem_nhds.mp hi
    filter_upwards [hc _ hs ht] with z h
    exact ⟨f.symm z,h,f.apply_symm_apply z⟩
  have hvs : V ∩ S ⊆ f '' K := by
    have hm : f ⁻¹' V ∈ 𝓝 (f.symm y) := hf.continuousAt (by simpa using hV)
    obtain ⟨x,⟨hxV,hxK⟩,hxS⟩ :=
      mem_closure_iff_nhds.mp (hd' (f.symm y)) _ (inter_mem hm hx)
    have ht : (V ∩ S ∩ interior (f '' K)).Nonempty :=
      ⟨f x,⟨hxV,hxS⟩,hz _ ⟨hxV,hxS⟩ ⟨x,hxK,rfl⟩⟩
    have hsub : V ∩ S ⊆ interior (f '' K) ∪ (f '' K)ᶜ :=
      fun z hz' => (em (z ∈ f '' K)).imp (hz z hz') id
    intro z h
    by_contra hn
    obtain ⟨w,_,hi,hout⟩ := hconn _ _ isOpen_interior hclosed.isOpen_compl hsub ht ⟨z,h,hn⟩
    exact hout (interior_subset hi)
  change f.symm ⁻¹' A ∈ 𝓝 y
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)] with z hz'
  have hc' : z ∈ closure (V ∩ S) := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨t,⟨ht,hv⟩,hs⟩ := mem_closure_iff_nhds.mp (hd z) _
      (inter_mem hW (mem_interior_iff_mem_nhds.mp hz'))
    exact ⟨t,ht,hv,hs⟩
  obtain ⟨x,hx',rfl⟩ := closure_minimal hvs hclosed hc'
  exact (show f.symm (f x) ∈ A by rw [f.symm_apply_apply]; exact hKA hx')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: CoordinatePunctures
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Punctures

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℝ}

def shrink (r : ℝ) (x : E) := (r / (1 + ‖x‖)) • x

theorem shrink_cont (r : ℝ) : Continuous (shrink (E := E) r) :=
  (continuous_const.div (continuous_const.add continuous_id.norm)
    (fun x => (show (1:ℝ) + ‖x‖ ≠ 0 by positivity))).smul continuous_id

theorem shrink_mem (hr : 0 < r) (x : E) : shrink r x ∈ ball (0:E) r := by
  rw [mem_ball_zero_iff,shrink,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  linarith

theorem shrink_surj (hr : 0 < r) {y : E} (hy : y ∈ ball (0:E) r) :
    shrink r ((r - ‖y‖)⁻¹ • y) = y := by
  have hp := sub_pos.mpr (mem_ball_zero_iff.mp hy)
  rw [shrink,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
  have h : r / (1 + (r - ‖y‖)⁻¹ * ‖y‖) * (r - ‖y‖)⁻¹ = 1 := by
    have hn : 0 < 1 + (r - ‖y‖)⁻¹ * ‖y‖ := by positivity
    field_simp
  rw [h,one_smul]

variable {m d : ℕ}
abbrev Coord (m d : ℕ) := (Fin m → ℂ) × (Fin d → ℂ)
def expLast (x : Coord m d) : Coord m d := (x.1,fun i => Complex.exp (x.2 i))

theorem connected (hr : 0 < r) :
    IsPreconnected {y : Coord m d | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0} := by
  have hc : Continuous (expLast (m := m) (d := d)) :=
    continuous_fst.prod_mk (continuous_pi fun i =>
      Complex.continuous_exp.comp ((continuous_apply i).comp continuous_snd))
  have he : {y : Coord m d | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0} =
      Set.range (shrink r ∘ expLast (m := m) (d := d)) := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      let x := (r - ‖y‖)⁻¹ • y
      have hp := sub_pos.mpr (mem_ball_zero_iff.mp hy)
      have hx : ∀ i, x.2 i ≠ 0 := fun i =>
        smul_ne_zero (inv_ne_zero hp.ne') (h i)
      refine ⟨(x.1,fun i => Complex.log (x.2 i)),?_⟩
      have ha : expLast (x.1,fun i => Complex.log (x.2 i)) = x :=
        Prod.ext rfl (funext fun i => Complex.exp_log (hx i))
      rw [Function.comp_apply,ha]
      exact shrink_surj hr hy
    rintro ⟨x,rfl⟩
    refine ⟨shrink_mem hr _,fun i => ?_⟩
    exact smul_ne_zero (show (r / (1 + ‖expLast x‖)) ≠ 0 by positivity)
      (Complex.exp_ne_zero (x.2 i))
  rw [he]
  exact isPreconnected_range ((shrink_cont r).comp hc)

end Punctures

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: DropSmooth
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
variable {g n : ℕ}

theorem stable_smooth (h : stableRange g n) (A : MarkedCurve g n) (hn : A.curve.nodes = ∅) :
    IsStable (markedRelation g n) A := by
  refine stableCriterion A h ?_
  intro K hk
  obtain ⟨x,y,hx,hy,he⟩ := exists_exit A K h hk
  have hm : A.curve.ν x ∈ A.curve.nodes := ⟨x,y,fun e => hy (e ▸ hx),rfl,he.symm⟩
  rw [hn] at hm
  exact hm

theorem drop_in_family (h : stableRange g n) (Q : CurvePatch g (n+1))
    (hQ : WT.HolomorphicPatch Q) (c : Q.B) (hs : (Q.obj c).val.curve.nodes = ∅) :
    letI := pointedTopology g n
    ContinuousAt (forgetLast h ∘ Q.base) c := by
  letI := pointedTopology g n
  have ht := stable_smooth h (dropAux (n := n) (r := 1) (Q.obj c).val) hs
  obtain ⟨P,hP,U,f,u,ho,hc,hf,hu,he⟩ :=
    Move.drop_locally (n := n) (k := 1) rfl h (Q.toData hQ) c ht
  let s : Q.B → Q.T := Q.F.mark (Fin.last n)
  have hcont : Continuous s := (Q.toData hQ).sections (Fin.last n) |>.continuous
  have hx : Q.F.proj (s c) = c := Q.F.mark_section _ _
  have hm : Q.F.proj ⁻¹' U ∈ 𝓝 (s c) :=
    (ho.preimage Q.F.proj_continuous).mem_nhds (show Q.F.proj (s c) ∈ U by rw [hx];exact hc)
  have huc : ContinuousAt u (s c) := hu.continuousAt hm
  apply ((total_cont P hP.1).continuousAt.comp (huc.comp hcont.continuousAt)).congr
  filter_upwards [ho.mem_nhds hc] with b hb
  obtain ⟨i,hi⟩ := he b hb
  let st : Stabilization (n := n) (r := 1) (Q.obj b).val :=
    ⟨h,P.obj (f b),i.hom,Contraction.iso i⟩
  have hy : u (s b) = (P.realise (f b) (i.hom ((Q.obj b).val.mark (Fin.last n)))).val := by
    have hm' : (Q.realise b ((Q.obj b).val.mark (Fin.last n))).val = s b := Q.mark _ _
    rw [← hm']
    exact hi _
  change P.total (u (s b)) = forgetLast h (DMcoarsePoint _ (Q.obj b))
  rw [hy,total_realise,forgetLast_apply h _ st]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end

-- file: LiftOrdinary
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
end

-- file: PuncturedCfg
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


open Punctures Metric

theorem smooth_iff (b : C.B) :
    (C.obj b).val.curve.nodes = ∅ ↔ ∀ j, C.σ b j ≠ 0 := by
  refine ⟨fun h j => nonzero C j b h,fun h => Set.Subset.antisymm ?_ (empty_subset _)⟩
  rintro x ⟨u,v,hne,hu,hv⟩
  have he : C.ν b u = C.ν b v := congrArg Subtype.val (hu.trans hv.symm)
  rcases C.ν_eq b he with he'|⟨j,_,hj,_⟩
  · exact False.elim (hne he')
  exact False.elim (h j hj)

theorem collar (U : Set C.B) (hu : U ∈ 𝓝 C.b0) :
    ∃ V ∈ 𝓝 C.b0, V ⊆ U ∧ IsPreconnected (V ∩ {b | (C.obj b).val.curve.nodes = ∅}) := by
  have hv : (Subtype.val '' U) ∈ 𝓝 (C.ΛB 0) :=
    C.B.isOpen.isOpenMap_subtype_val.image_mem_nhds hu
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (C.ΛB.continuous.continuousAt hv)
  let V : Set C.B := {b | C.ΛB.symm b.val ∈ ball 0 r}
  have hV : V ∈ 𝓝 C.b0 := by
    have hh := (C.ΛB.symm.continuous.comp continuous_subtype_val).continuousAt
      (x := C.b0)
    apply hh
    change ball (0 : Coord C.m C.δ) r ∈ 𝓝 (C.ΛB.symm (C.ΛB 0))
    rw [C.ΛB.symm_apply_apply]
    exact ball_mem_nhds _ hr
  have hVU : V ⊆ U := by
    intro b hb
    obtain ⟨c,hc,he⟩ := hsub hb
    change c.val = C.ΛB (C.ΛB.symm b.val) at he
    rw [C.ΛB.apply_symm_apply] at he
    exact (Subtype.ext he : c = b) ▸ hc
  refine ⟨V,hV,hVU,?_⟩
  let Z := {y : Coord C.m C.δ | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0}
  have hh : Subtype.val '' (V ∩ {b | (C.obj b).val.curve.nodes = ∅}) = C.ΛB '' Z := by
    ext y
    constructor
    · rintro ⟨b,⟨hb,hs⟩,rfl⟩
      exact ⟨_,⟨hb,(smooth_iff C b).mp hs⟩,C.ΛB.apply_symm_apply _⟩
    rintro ⟨w,⟨hw,hs⟩,rfl⟩
    obtain ⟨b,_,he⟩ := hsub hw
    have hwb : C.ΛB.symm b.val = w := C.ΛB.symm_apply_eq.mpr he
    refine ⟨b,⟨?_,(smooth_iff C b).mpr ?_⟩,he⟩
    · change C.ΛB.symm b.val ∈ ball 0 r
      rw [hwb]
      exact hw
    change ∀ j, (C.ΛB.symm b.val).2 j ≠ 0
    rw [hwb]
    exact hs
  have hconn : IsPreconnected (Subtype.val '' (V ∩ {b | (C.obj b).val.curve.nodes = ∅})) := by
    rw [hh]
    exact (Punctures.connected hr).image _ C.ΛB.continuous.continuousOn
  have hp := hconn.preimage_of_isOpenMap Subtype.val_injective
    C.B.isOpen.isOpenMap_subtype_val (Set.image_subset_range _ _)
  have hsub' : Function.Injective (Subtype.val : C.B → BaseModel g n) := Subtype.val_injective
  rw [← Set.preimage_image_eq (V ∩ {b | (C.obj b).val.curve.nodes = ∅}) hsub']
  exact hp


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
end

-- file: SmoothCollar
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis

theorem smooth_at_class (B : StableMarked g n) :
    DMcoarsePoint _ B ∈ smoothClasses g n ↔ B.val.curve.nodes = ∅ := by
  constructor
  · rintro ⟨A,ha,he⟩
    obtain ⟨i⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ A B).mp he)
    exact preserve_smooth i ha
  exact fun h => ⟨B,h,rfl⟩

theorem cover_near (h : stableRange g n) (hk : KSInjective C.data C.b0)
    (V : Set C.B) (hv : V ∈ 𝓝 C.b0) :
    letI := WT.dmTopology g n
    (fun b => DMcoarsePoint _ (C.obj b)) '' V ∈ 𝓝 (DMcoarsePoint _ Γ) := by
  letI := WT.dmTopology g n
  obtain ⟨P,hP,b,_,⟨i⟩⟩ := KSChart.exists_chart g n h Γ
  obtain ⟨L⟩ := KSChart.classify g n h C.data C.b0 hk (P.toData hP.1) b (C.iso0.trans i.symm)
  have hf : ContinuousAt L.f b := L.holBase.continuousOn.continuousAt (L.isOpen.mem_nhds L.mem)
  have hV : L.f ⁻¹' V ∈ 𝓝 b := hf (by rw [L.base_eq];exact hv)
  have he : P.base b = DMcoarsePoint _ Γ :=
    (DMcoarsePoint_eq _ (P.obj b) Γ).mpr (markedIso_iff_nonemptyIso.mpr ⟨i⟩)
  rw [← he]
  apply mem_of_superset ((versalBase_isOpenMap g n P hP).image_mem_nhds
    (inter_mem hV (L.isOpen.mem_nhds L.mem)))
  rintro _ ⟨a,⟨ha,ha'⟩,rfl⟩
  obtain ⟨j,_⟩ := L.fibre a ha'
  exact ⟨_,ha,(DMcoarsePoint_eq _ (C.obj (L.f a)) (P.obj a)).mpr
    (markedIso_iff_nonemptyIso.mpr ⟨j.symm⟩)⟩

theorem smooth_collar (h : stableRange g n) :
    letI := WT.dmTopology g n
    ∀ y ∉ smoothClasses g n, ∀ U ∈ 𝓝 y,
      ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ smoothClasses g n) := by
  letI := WT.dmTopology g n
  intro y hy U hu
  obtain ⟨A,rfl⟩ := Quotient.exists_rep y
  have hn : A.val.curve.nodes.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun he => hy ⟨A,he,rfl⟩)
  obtain ⟨B,_,_,_,hk⟩ := choose_old g n h A _ hn.choose_spec
  let f := fun b => DMcoarsePoint (markedRelation g n) (B.obj b)
  have he : f B.b0 = DMcoarsePoint _ A :=
    (DMcoarsePoint_eq _ (B.obj B.b0) A).mpr (markedIso_iff_nonemptyIso.mpr ⟨B.iso0⟩)
  have hf : Continuous f := analytic_base h B.data
  have hU : f ⁻¹' U ∈ 𝓝 B.b0 := hf.continuousAt (by rw [he];exact hu)
  obtain ⟨V,hv,hvU,hp⟩ := collar B _ hU
  refine ⟨f '' V,cover_near B h hk V hv,image_subset_iff.mpr hvU,?_⟩
  have hh : (f '' V ∩ smoothClasses g n) =
      f '' (V ∩ {b | (B.obj b).val.curve.nodes = ∅}) := by
    ext z
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hz⟩
      exact ⟨b,⟨hb,(smooth_at_class _).mp hz⟩,rfl⟩
    rintro ⟨b,⟨hb,hb'⟩,rfl⟩
    exact ⟨⟨b,hb,rfl⟩,(smooth_at_class _).mpr hb'⟩
  rw [hh]
  exact hp.image _ hf.continuousOn


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
end

-- file: AllForget
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
variable {g n : ℕ} (h : stableRange g n)

theorem add_all :
    @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm := by
  have h' : stableRange g (n+1) := by unfold stableRange at h ⊢;omega
  letI := WT.dmTopology g (n+1)
  refine add_continuous h (versal_cover _ _ h) (versal_cover _ _ h')
    (all_changes g n 0 1 h h') ?_
  intro P hp b x _
  have hc : Continuous ((forgetLast h).symm ∘ P.total) := by
    refine continuous_of_within_dense
      (coarse_closed_neighbourhood h' (versal_cover _ _ h')) (dense_ordinary h P hp.1) ?_
    intro z
    obtain ⟨u,y,rfl⟩ := total_rep P z
    by_cases hy : y ∈ (P.obj u).val.curve.nodes ∪ range (P.obj u).val.mark
    · exact all_special g n h P hp u y hy
    exact (Label.add_regular h (forgetLast h) (forgetLast_apply h) (versal_cover _ _ h')
      (fun Q hq => all_changes g n 0 1 h h' P Q hp hq) u y
      (fun hn => hy (.inl hn)) (fun hm => hy (.inr hm))).continuousWithinAt
  exact hc.continuousAt

theorem forget_smooth :
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    ∀ x ∈ smoothClasses g (n+1), ContinuousAt (forgetLast h) x := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  have h' : stableRange g (n+1) := by unfold stableRange at h ⊢;omega
  intro x hx
  obtain ⟨Q,hQ,b,rfl⟩ := versal_cover _ _ h' x
  have hc := drop_in_family h Q hQ.1 b ((Bridge.smooth_at_class _).mp hx)
  intro U hu
  have hU : (forgetLast h ∘ Q.base) ⁻¹' U ∈ 𝓝 b := hc hu
  change (forgetLast h) ⁻¹' U ∈ 𝓝 (Q.base b)
  exact mem_of_superset ((versalBase_isOpenMap g (n+1) Q hQ).image_mem_nhds hU)
    (by rintro _ ⟨y,hy,rfl⟩;exact hy)

theorem forget_all :
    @Continuous _ _ (WT.dmTopology g (n+1)) (pointedTopology g n) (forgetLast h) := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  have h' : stableRange g (n+1) := by unfold stableRange at h ⊢;omega
  haveI := (separated_all _ _ h').1
  exact inverse_of_dense (forgetLast h).symm (add_all h) (smoothClasses g (n+1))
    (local_pointed (versal_cover _ _ h)) (dense_classes h' (versal_cover _ _ h'))
    (dense_lift h (versal_cover _ _ h)) (Bridge.smooth_collar h') (forget_smooth h)

def universalHomeo :
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    StableClasses g (n+1) ≃ₜ PointedClasses g n :=
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  ⟨forgetLast h,forget_all h,add_all h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
end
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
#print axioms universalHomeo
#print axioms forget_all
#print axioms Bridge.smooth_collar
#print axioms drop_in_family
#print axioms add_all
#print axioms dense_lift
