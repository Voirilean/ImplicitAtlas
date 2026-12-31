import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Labels
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Implicit
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Normal
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Disc
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.FibreDerivative

/-! Transverse intersections in the moving source family, using the
transversality of the original representative in the first witness. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]
  {e d : PartialHomeomorph ↥(locus J β α) (Par m)} {z : ↥(locus J β α)}
  (A : Gauge e z)
  (B : Gauge d z)

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

/-- Transfer the first chart's central normalization into the second
total space with its actual holomorphic fibre structure. -/
theorem central_map (p : B.P.T) (hp : B.P.F.proj p = B.b (d z))
    (hz : p ∈ A.intersections B (d z)) :
    ∃ (C : MarkedCurve g n) (u : C.curve.C → X) (c : C.curve.N) (r : C.curve.N → B.P.T),
      TransverseToDivisor A.Div C u ∧ u (C.curve.ν c) ∈ A.Div.interior ∧ r c = p ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+B.ℓ)) ∞ r ∧
      (∀ t, B.P.F.proj (r t) = B.b (d z)) ∧ ∀ t, u (C.curve.ν t) = B.U (d z,r t) := by
  obtain ⟨a,_,ha,_,htr,_⟩ := A.center_rep
  obtain ⟨j,hj⟩ := B.center_on a ha
  let R : a.val.domain.curve.N → B.P.T := fun t =>
    (B.P.realise (B.b (d z)) (j.hom (a.val.domain.curve.ν t))).val
  obtain ⟨y,hy⟩ := (B.P.realise (B.b (d z))).surjective ⟨p,hp⟩
  obtain ⟨x,rfl⟩ := j.hom.surjective y
  obtain ⟨c,rfl⟩ := a.val.domain.curve.ν_surjective x
  have he : R c = p := congrArg Subtype.val hy
  refine ⟨a.val.domain,a.val.u,c,R,htr,?_,he,?_,fun t =>
    (B.P.realise (B.b (d z)) _).property,fun t => hj _⟩
  · have h := (hj (a.val.domain.curve.ν c)).trans (congrArg (fun y => B.U (d z,y)) he)
    rw [h]
    exact hz
  · have hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n+B.ℓ)) ω R := by
      have hr : R = fun t => ((B.P.geom.norm (B.b (d z))).ν (B.P.norm (B.b (d z)) (j.lift t))).val := by
        funext t
        unfold R
        rw [j.hom_ν t]
        exact congrArg Subtype.val (B.P.descent _ _)
      rw [hr]
      exact (B.hol _).comp ((B.P.norm _).contMDiff.comp j.lift.contMDiff)
    exact fun t => contMDiffOn_real_of_complex hh.contMDiffOn t (mem_univ t)

set_option maxHeartbeats 2000000 in
theorem local_roots : A.LocalRoots B := by
  intro p hp hz
  obtain ⟨C,u,c,r,htr,h0,hr,hs,hπ,hu⟩ := A.central_map B p hp hz
  obtain ⟨H,hH,hH0,hV,hsur⟩ := normal_equation A.Div C u htr c h0
  have ho := B.op.mem_nhds B.mem
  have hb := B.base.contMDiffAt ho
  obtain ⟨D,w,hD0,hw0,hD,hw,hproj,hcoord⟩ := pullback_disc B.P B.hol B.b (d z) hb B.no_nodes p hp
  let F : Par m × ℂ → X := fun q => B.U (q.1,D q)
  have hF : ContMDiffAt 𝓘(ℝ, Par m × ℂ) 𝓘(ℝ, V) 1 F (d z,0) := by
    obtain ⟨N,G,hN,hg⟩ := B.ext p hp
    have hm : (d z,D (d z,0)) ∈ N := by rw [hD0]; exact hN
    have hG := hg.2.1.contMDiffAt (hg.1.mem_nhds hm)
    have hq : ContMDiffAt 𝓘(ℝ, Par m × ℂ)
        (𝓘(ℝ, Par m).prod 𝓘(ℝ, TotalModel g (n+B.ℓ))) 1 (fun q => (q.1,D q)) (d z,0) :=
      contDiffAt_fst.contMDiffAt.prod_mk hD
    refine (hG.comp (d z,0) hq).congr_of_eventuallyEq ?_
    filter_upwards [hproj,hq.continuousAt.eventually (hg.1.eventually_mem hm),
      (show ContinuousAt Prod.fst (d z,(0 : ℂ)) from continuousAt_fst).eventually (B.op.eventually_mem B.mem)] with q hq₁ hq₂ hq₃
    exact (hg.2.2 _ hq₂ hq₃ hq₁.1).symm
  have hc : F (d z,0) = u (C.curve.ν c) := by
    change B.U (d z,D (d z,0)) = _
    rw [hD0,hu,hr]
  rw [← hc] at hH hV hH0
  let G := H ∘ F
  have hG : ContDiffAt ℝ 1 G (d z,0) := (hH.comp _ hF).contDiffAt
  have hslice : ContDiffAt ℝ 1 (fun t => G (d z,t)) 0 :=
    hG.comp 0 (contDiffAt_const.prod contDiffAt_id)
  have hwr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (w ∘ r) c := by
    rw [← hr] at hw
    exact hw.comp c ((hs c).of_le (by simp))
  have hedge : (H ∘ (u ∘ C.curve.ν)) =ᶠ[𝓝 c] (fun t => G (d z,t)) ∘ (w ∘ r) := by
    rw [← hr] at hcoord
    filter_upwards [(hs c).continuousAt.eventually hcoord] with t ht
    change H (u (C.curve.ν t)) = H (B.U (d z,D (d z,w (r t))))
    rw [hu,ht _ (hπ t)]
  have hbij := bijective_on_disc hwr (by rw [Function.comp_apply,hr,hw0]) hslice hedge hsur
  obtain ⟨t,ht0,ht,htz,htu⟩ := implicit_disc G (d z) 0 hH0 hG hbij
  let σ : Par m → Par m × ℂ := fun v => (v,t v)
  have hσ : ContDiffAt ℝ 1 σ (d z) := contDiffAt_id.prod ht
  have hσ0 : σ (d z) = (d z,0) := Prod.ext rfl ht0
  have hσt : Tendsto σ (𝓝 (d z)) (𝓝 (d z,0)) := by rw [← hσ0]; exact hσ.continuousAt
  refine ⟨D ∘ σ,(congrArg D hσ0).trans hD0,?_,?_,?_⟩
  · rw [← hσ0] at hD
    exact hD.comp _ hσ.contMDiffAt
  · filter_upwards [hσt.eventually hproj,hσt.eventually (hF.continuousAt.eventually hV),htz]
      with v hv₁ hv₂ hv₃
    exact ⟨hv₁.1,hv₂.mpr hv₃⟩
  · have hq : Tendsto (fun q : Par m × B.P.T => (q.1,w q.2)) (𝓝 (d z,p)) (𝓝 (d z,0)) := by
      rw [← hw0]
      exact continuousAt_fst.tendsto.prod_mk_nhds (hw.continuousAt.comp continuousAt_snd)
    filter_upwards [hq.eventually htu,hq.eventually (hF.continuousAt.eventually hV),
      (show ContinuousAt Prod.snd (d z,p) from continuousAt_snd).eventually hcoord] with q hq₁ hq₂ hq₃
    intro hπ' hh
    have hqD := hq₃ q.1 hπ'
    have hm : F (q.1,w q.2) ∈ A.Div.interior := by
      change B.U (q.1,D (q.1,w q.2)) ∈ A.Div.interior
      rw [hqD]; exact hh
    have he : w q.2 = t q.1 := hq₁ (hq₂.mp hm)
    rw [he] at hqD
    exact hqD.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Gauge
