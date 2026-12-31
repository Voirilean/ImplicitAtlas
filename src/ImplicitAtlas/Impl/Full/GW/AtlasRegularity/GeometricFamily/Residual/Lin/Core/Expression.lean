import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Calculus
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Movement
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.TangentOps

/-! The forward frame is smooth on smooth sections, using the given inverse frame. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open Bundle FiberBundle
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {I : Context} {g : G I}

/-- Passing from the given inverse frame to coordinates in that frame.
We invert only in Euclidean space, after a smooth tangent trivialization. -/
theorem in_frame (hg : g.Good) (i : Fin g.c.m) {a : P} {z : P → PlaneCoord}
    (hz : ContDiffAt ℝ ∞ z a) (hm : z a ∈ disk 2) {v : P → I.V}
    (hv : letI := I.J.ac.manifold
          ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,I.V).tangent ∞
            (fun q => (⟨g.u 0 (g.c.pos 0 i (z q)),v q⟩ : I.TX)) a) :
    ContDiffAt ℝ ∞ (fun q => g.frame i (z q) (v q)) a := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let b := fun q => g.u 0 (g.c.pos 0 i (z q))
  let t := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) (b a)
  have ht : b a ∈ t.baseSet := mem_baseSet_trivializationAt I.V _ _
  let T := fun q (u : I.V) => (t (⟨b q,u⟩ : I.TX)).2
  have hs {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : D → I.TX} {p : D}
      (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,I.V).tangent ∞ f p) (hb : (f p).1 = b a) :
      ContDiffAt ℝ ∞ (fun q => (t (f q)).2) p := by
    have hmem : f p ∈ t.source := by
      change (f p).1 ∈ t.baseSet
      rw [hb]
      exact ht
    have htr : ContMDiffAt 𝓘(ℝ,I.V).tangent (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞ t (f p) :=
      (Trivialization.contMDiffOn (IB := 𝓘(ℝ,I.V)) (n := ∞) t).contMDiffAt
        (t.open_source.mem_nhds hmem)
    exact (contMDiffAt_snd.comp p (htr.comp p hf)).contDiffAt
  let y := g.frame i (z a) (v a)
  let H := fun q : P × I.R => T q.1 ((g.frame i (z q.1)).symm q.2) - T q.1 (v q.1)
  have hH : ContDiffAt ℝ ∞ H (a,y) := by
    have hr : ContDiffAt ℝ ∞ (fun q : P × I.R => (z q.1,q.2)) (a,y) :=
      (hz.comp (a,y) contDiffAt_fst).prod contDiffAt_snd
    have hA := (hg.2.2.2.2.1.2.1 i).contMDiffAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds (show (z a,y) ∈ disk 2 ×ˢ (univ : Set I.R)
        from ⟨hm,mem_univ _⟩))
    have hB : ContMDiffAt 𝓘(ℝ,P × I.R) 𝓘(ℝ,I.V).tangent ∞
        (fun q : P × I.R => (⟨b q.1, (g.frame i (z q.1)).symm q.2⟩ : I.TX)) (a,y) :=
      hA.comp (f := fun q : P × I.R => (z q.1,q.2)) (a,y) hr.contMDiffAt
    have hV : ContDiffAt ℝ ∞ (fun q => T q (v q)) a := hs hv rfl
    exact (hs hB rfl).sub (hV.comp (f := Prod.fst) (a,y) contDiffAt_fst)
  have hH0 : H (a,y) = 0 := by simp [H,y]
  let L := (g.frame i (z a)).symm.toContinuousLinearEquiv.trans
    (t.continuousLinearEquivAt ℝ _ ht)
  have he : HasFDerivAt (fun u => H (a,u)) L.toContinuousLinearMap y :=
    L.toContinuousLinearMap.hasFDerivAt.sub_const (T a (v a))
  obtain ⟨γ,hγ,_,heq⟩ := local_solve (g.frame i (z a)).symm.finrank_eq H hH hH0
    (by rw [he.fderiv]; exact L.surjective)
  have hb : ContinuousAt b a := ((Bundle.contMDiff_proj _).contMDiffAt.comp a hv).continuousAt
  refine hγ.congr_of_eventuallyEq ?_
  filter_upwards [heq,hb.eventually (t.open_baseSet.mem_nhds ht)] with q hq hq'
  have h := (t.continuousLinearEquivAt ℝ _ hq').injective
    (show (t.continuousLinearEquivAt ℝ _ hq') ((g.frame i (z q)).symm (γ q)) =
      (t.continuousLinearEquivAt ℝ _ hq') (v q) from sub_eq_zero.mp hq)
  rw [← h]
  exact LinearEquiv.apply_symm_apply _ _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Differentiation of the total-space coordinates for vertical vectors
without identification of the varying normalization surfaces. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL DM Set Filter Topology Bundle FiberBundle
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

section Tangent
variable {P E V M : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

theorem tangent_coord (x : E) (v : TangentBundle 𝓘(ℝ,E) E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x v).2 = (v.2 : E) := by
  rcases v with ⟨y,v⟩
  rw [TangentBundle.trivializationAt_apply]
  simp only [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  change fderiv ℝ (id : E → E) y v = v
  simp

theorem tangent_make {p : P} {f v : P → E}
    (hf : ContDiffAt ℝ ∞ f p) (hv : ContDiffAt ℝ ∞ v p) :
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E).tangent ∞
      (fun q => (⟨f q,v q⟩ : TangentBundle 𝓘(ℝ,E) E)) p := by
  let t := trivializationAt E (TangentSpace 𝓘(ℝ,E)) (f p)
  let m := fun q => (⟨f q,v q⟩ : TangentBundle 𝓘(ℝ,E) E)
  have hm : m p ∈ t.source := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ,E)) (f p)
  have hpair : ContMDiffAt 𝓘(ℝ,P) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ (t ∘ m) p := by
    refine (hf.contMDiffAt.prod_mk hv.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually (t.open_baseSet.mem_nhds hm)] with q hq
    exact Prod.ext (t.coe_fst (show m q ∈ t.source from hq)) (tangent_coord _ _)
  have hinv : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E).tangent ∞ t.toPartialHomeomorph.symm
      (t (m p)) := (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ,E)) (n := ∞) t).contMDiffAt
        (t.open_target.mem_nhds (t.map_source hm))
  refine (hinv.comp (f := t ∘ m) p hpair).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually (t.open_baseSet.mem_nhds hm)] with q hq
  exact (t.left_inv (show m q ∈ t.source from hq)).symm

theorem tangent_extract {p : P} {v : P → TangentBundle 𝓘(ℝ,E) E}
    (hv : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E).tangent ∞ v p) :
    ContDiffAt ℝ ∞ (fun q => ((v q).2 : E)) p := by
  let t := trivializationAt E (TangentSpace 𝓘(ℝ,E)) (v p).1
  have hm : v p ∈ t.source := mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ,E)) (v p).1
  have htr : ContMDiffAt 𝓘(ℝ,E).tangent (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞ t (v p) :=
    (Trivialization.contMDiffOn (IB := 𝓘(ℝ,E)) (n := ∞) t).contMDiffAt
      (t.open_source.mem_nhds hm)
  exact (contMDiffAt_snd.comp p (htr.comp p hv)).contDiffAt.congr_of_eventuallyEq
    (Eventually.of_forall fun q => (tangent_coord _ _).symm)

theorem tangent_apply {W : Type} [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℝ,E) ∞ W]
    {f : M → W} {U : Set M} (ho : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f U)
    {p : P} {v : P → TangentBundle 𝓘(ℝ,V) M} (hp : (v p).1 ∈ U)
    (hv : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,V).tangent ∞ v p) :
    ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,E).tangent ∞ (tangentMap 𝓘(ℝ,V) 𝓘(ℝ,E) f ∘ v) p := by
  have ht := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ho.uniqueMDiffOn
  have hproj : ContinuousAt (fun q => (v q).1) p :=
    ((Bundle.contMDiff_proj _).contMDiffAt.comp p hv).continuousAt
  have hp' : ContinuousAt (fun q : TangentBundle 𝓘(ℝ,V) M => q.1) (v p) := by
    exact (show ContMDiffAt 𝓘(ℝ,V).tangent 𝓘(ℝ,V) ∞ _ (v p) from
      (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ,V))).contMDiffAt).continuousAt
  have ht' := ht.contMDiffAt (hp'.preimage_mem_nhds (ho.mem_nhds hp))
  refine (ht'.comp p hv).congr_of_eventuallyEq ?_
  filter_upwards [hproj.eventually (ho.mem_nhds hp)] with q hq
  have hd := (hf.contMDiffAt (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  simp only [Function.comp_apply, tangentMap, tangentMapWithin,
    mfderivWithin_eq_mfderiv (ho.uniqueMDiffWithinAt hq) hd]

end Tangent


theorem smooth_pi {P V M ι : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M] [ChartedSpace V M]
    {p : P} {m : ι → P → M} (h : ∀ j, ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,V) ∞ (m j) p) :
    ContMDiffAt 𝓘(ℝ,P) (ModelWithCorners.pi (fun _ : ι => 𝓘(ℝ,V))) ∞
      (fun q j => m j q) p := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_pi.mpr (fun j => (h j).continuousAt),?_⟩
  apply contDiffWithinAt_pi.mpr
  intro j
  exact (contMDiffAt_iff.mp (h j)).2

theorem smooth_relative {P E V H K M N : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V K}
    {p : P} {g : M → N} {f : P → M} {S : Set M}
    (hg : ContMDiffOn I J ∞ g S) (hf : ContMDiffAt 𝓘(ℝ,P) I ∞ f p)
    (h : ∀ᶠ q in 𝓝 p, f q ∈ S) : ContMDiffAt 𝓘(ℝ,P) J ∞ (g ∘ f) p :=
  ((hg _ h.self_of_nhds).comp p (hf.contMDiffWithinAt (s := f ⁻¹' S)) (fun _ hq => hq)).contMDiffAt h

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Vertical derivatives and the complex structure on a fixed core disk. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

variable {I : Context} {g : G I}

abbrev IC (g : G I) := 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
abbrev diskDeriv (g : G I) (i : Fin g.c.m) (q : g.D.P × PlaneCoord) (d : PlaneCoord) :=
  g.deriv q.1 (g.c.patch q.1 i) q.2 d

def diskLift (g : G I) (i : Fin g.c.m) (q : g.D.P × PlaneCoord) (v : ℂ) :=
  (g.D.norm q.1).dν (g.c.patch q.1 i q.2) v

def diskTangent (g : G I) (i : Fin g.c.m) (d : PlaneCoord) (q : g.D.P × PlaneCoord) :
    TangentBundle (IC g) g.D.S.P.T :=
  ⟨g.c.fromDisk i q, (diskLift g i q (diskDeriv g i q d)).val⟩

def diskJTangent (g : G I) (i : Fin g.c.m) (d : PlaneCoord) (q : g.D.P × PlaneCoord) :
    TangentBundle (IC g) g.D.S.P.T :=
  ⟨g.c.fromDisk i q, (diskLift g i q (Complex.I * diskDeriv g i q d)).val⟩

def diskJ (g : G I) (i : Fin g.c.m) (d : PlaneCoord) (q : g.D.P × PlaneCoord) : PlaneCoord :=
  ((mfderiv (IC g) 𝓘(ℝ,g.D.P × PlaneCoord) (g.c.coord i)
    (g.c.fromDisk i q) (diskJTangent g i d q).2) : g.D.P × PlaneCoord).2

theorem prod_open (hg : g.Good) : IsOpen (g.D.Ω ×ˢ disk 2) := by
  have ho : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ho.prod Metric.isOpen_ball

theorem lift_eq (hg : g.Good) (i : Fin g.c.m) (d : PlaneCoord) (q : g.D.P × PlaneCoord)
    (hq : q ∈ g.D.Ω ×ˢ disk 2) :
    (diskTangent g i d q).2 =
    mfderiv 𝓘(ℝ,g.D.P × PlaneCoord) (IC g) (g.c.fromDisk i) q ((0:g.D.P),d) := by
  letI := g.D.S.P.geom.total
  let f : PlaneCoord → g.D.P × PlaneCoord := fun u => (q.1,u)
  let n := fun u => ((g.D.norm q.1).ν u).val
  have hd := (((hg.2.1.2 q.1 hq.1).2.2.2.1 i).1.contMDiffAt
    (Metric.isOpen_ball.mem_nhds hq.2)).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt 𝓘(ℝ,ℂ) (IC g) n (g.c.patch q.1 i q.2) :=
    (g.D.norm q.1).smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hf : HasFDerivAt f ((0 : PlaneCoord →L[ℝ] g.D.P).prod (ContinuousLinearMap.id ℝ PlaneCoord)) q.2 :=
    (hasFDerivAt_const _ _).prod (hasFDerivAt_id _)
  have hF := ((hg.2.1.1 i).2.2.1.contMDiffAt ((prod_open hg).mem_nhds hq)).mdifferentiableAt (by simp)
  have he : mfderiv 𝓘(ℝ,PlaneCoord) (IC g) (n ∘ g.c.patch q.1 i) q.2 =
      mfderiv 𝓘(ℝ,PlaneCoord) (IC g) (g.c.fromDisk i ∘ f) q.2 := rfl
  rw [mfderiv_comp _ hn hd, mfderiv_comp _ hF
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt), mfderiv_eq_fderiv, hf.fderiv] at he
  exact congrArg (fun L => L d) he

theorem tangent_smooth (hg : g.Good) (i : Fin g.c.m) (d : PlaneCoord)
    {q : g.D.P × PlaneCoord} (hq : q ∈ g.D.Ω ×ˢ disk 2) :
    letI := g.D.S.P.geom.total
    ContMDiffAt 𝓘(ℝ,g.D.P × PlaneCoord) (IC g).tangent ∞ (diskTangent g i d) q := by
  letI := g.D.S.P.geom.total
  have h := tangent_apply (prod_open hg) (hg.2.1.1 i).2.2.1
    (v := fun u => (⟨u,((0:g.D.P),d)⟩ : TangentBundle 𝓘(ℝ,g.D.P × PlaneCoord) (g.D.P × PlaneCoord)))
    (p := q) hq (tangent_make contDiffAt_id contDiffAt_const)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(prod_open hg).mem_nhds hq] with u hu
  exact congrArg (fun v => (⟨g.c.fromDisk i u,v⟩ : TangentBundle (IC g) g.D.S.P.T)) (lift_eq hg i d u hu)

theorem tangentJ_smooth (hg : g.Good) (i : Fin g.c.m) (d : PlaneCoord)
    {q : g.D.P × PlaneCoord} (hq : q ∈ g.D.Ω ×ˢ disk 2) :
    letI := g.D.S.P.geom.total
    ContMDiffAt 𝓘(ℝ,g.D.P × PlaneCoord) (IC g).tangent ∞ (diskJTangent g i d) q := by
  letI := g.D.S.P.geom.total
  obtain ⟨J,hJ,hj⟩ := g.D.S.P.geom.smooth_j
  have hreg (r : g.D.P × PlaneCoord) (hr : r ∈ g.D.Ω ×ˢ disk 2) :
      g.c.fromDisk i r ∈ g.D.reg := (((hg.2.1.2 r.1 hr.1).2.2.2.1 i).2 r.2 hr.2).1
  have h := smooth_relative hJ (tangent_smooth hg i d hq)
    (Eventually.mono (show ∀ᶠ u in 𝓝 q, u ∈ g.D.Ω ×ˢ disk 2 from (prod_open hg).mem_nhds hq)
      (fun u hu => ⟨hreg u hu, (diskLift g i u (diskDeriv g i u d)).property⟩))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(prod_open hg).mem_nhds hq] with u hu
  have he := hj _ (hreg u hu) (diskLift g i u (diskDeriv g i u d))
  unfold diskLift at he
  rw [g.D.S.P.geom.compatible] at he
  exact he.symm

theorem diskJ_smooth (hg : g.Good) (i : Fin g.c.m) (d : PlaneCoord)
    {q : g.D.P × PlaneCoord} (hq : q ∈ g.D.Ω ×ˢ disk 2) :
    ContDiffAt ℝ ∞ (diskJ g i d) q := by
  letI := g.D.S.P.geom.total
  have h := hg.2.1.1 i
  have hs := tangent_apply h.1 h.2.2.2 (v := diskJTangent g i d) (p := q)
    (show g.c.fromDisk i q ∈ g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2) from ⟨q,hq,rfl⟩)
    (tangentJ_smooth hg i d hq)
  exact (tangent_extract hs).snd

theorem diskJ_eq (hg : g.Good) (i : Fin g.c.m) (d : PlaneCoord)
    {q : g.D.P × PlaneCoord} (hq : q ∈ g.D.Ω ×ˢ disk 2) :
    diskDeriv g i q (diskJ g i d q) = Complex.I * diskDeriv g i q d := by
  letI := g.D.S.P.geom.total
  have h := hg.2.1.1 i
  have hF := (h.2.2.1.contMDiffAt ((prod_open hg).mem_nhds hq)).mdifferentiableAt (by simp)
  have hc := (h.2.2.2.contMDiffAt (h.1.mem_nhds
    (show g.c.fromDisk i q ∈ g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2) from ⟨q,hq,rfl⟩))).mdifferentiableAt (by simp)
  have he : (g.c.coord i ∘ g.c.fromDisk i) =ᶠ[𝓝 q] id := by
    filter_upwards [(prod_open hg).mem_nhds hq] with u hu using h.2.1 hu
  have hh := mfderiv_comp q hc hF
  rw [mfderiv_eq_fderiv, he.fderiv_eq, fderiv_id] at hh
  obtain ⟨u,hu⟩ := ((((hg.2.1.2 q.1 hq.1).2.2.2.1 i).2 q.2 hq.2).2.2 (Complex.I * diskDeriv g i q d))
  change diskDeriv g i q u = Complex.I * diskDeriv g i q d at hu
  have hju : diskJ g i d q = u := by
    unfold diskJ diskJTangent
    rw [← hu]
    have hl := lift_eq hg i u q hq
    unfold diskTangent at hl
    rw [hl]
    exact congrArg (fun L => (L ((0:g.D.P),u)).2) hh.symm
  rw [hju,hu]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Smoothness of complex multiplication, reverse transport and framing on the core. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {I : Context} {g : G I} {w : W g} {σ : Sites w}

def SectionAt (I : Context) (x : P → I.X) (v : P → I.V) (a : P) : Prop :=
  letI := I.J.ac.manifold
  ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,I.V).tangent ∞ (fun q => (⟨x q,v q⟩ : I.TX)) a

theorem tube_diag (hg : g.Good) (x : I.X) : (x,x) ∈ g.tube.target := by
  have h := hg.2.2.2.1.2.2.2.2.2.1 x
  have he := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨x,0⟩ h.1).1
  simpa only [h.2.1] using he

omit [FiniteDimensional ℝ P] in
theorem SectionAt.pt (hg : g.Good) {x y : P → I.X} {v : P → I.V} {a : P}
    (hv : SectionAt I x v a) (hy : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,I.V) ∞ y a) (he : x a = y a) :
    SectionAt I y (fun q => g.tube.pt (x q) (y q) (v q)) a := by
  letI := I.J.ac.manifold
  unfold SectionAt at hv
  have hx : ContinuousAt x a := ((Bundle.contMDiff_proj _).contMDiffAt.comp a hv).continuousAt
  have ht : (x a, y a) ∈ g.tube.target := by rw [he]; exact tube_diag hg _
  exact smooth_relative hg.2.2.2.1.2.2.2.2.1 (hv.prod_mk hy)
    ((hx.prod hy.continuousAt).eventually (hg.2.2.2.1.2.1.mem_nhds ht))

abbrev anchor (g : G I) (i : Fin g.c.m) (z : PlaneCoord) := g.u 0 (g.c.pos 0 i z)

theorem anchor_smooth (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) :
    ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) ∞ (anchor g i) z := by
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  have hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ ((g.u 0) ∘ (g.D.norm 0).ν) :=
    (hg.2.2.2.2.1.2.2 0 h0).1
  exact hu.contMDiffAt.comp z ((((hg.2.1.2 0 h0).2.2.2.1 i).1).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hz))

/-- Conjugate through transport to a fixed fibre. This avoids identifying
the varying tangent spaces with a globally trivial bundle. -/
theorem SectionAt.endo (hg : g.Good) (i : Fin g.c.m) {a : P} {z : PlaneCoord} (hz : z ∈ disk 2)
    {x : P → I.X} {v : P → I.V} (hv : SectionAt I x v a) (he : x a = anchor g i z) :
    SectionAt I x (fun q => I.J.ac.endo (x q) (v q)) a := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let b := anchor g i z
  let u := fun q => g.tube.pt (x q) b (v q)
  have hu : SectionAt I (fun _ => b) u a := hv.pt hg contMDiffAt_const he
  have hf : ContDiffAt ℝ ∞ (fun q => g.frame i z (u q)) a :=
    in_frame hg i (z := fun _ => z) contDiffAt_const hz hu
  let L : I.R →L[ℝ] I.R := (g.frame i z).toLinearMap.toContinuousLinearMap.comp
    ((I.J.ac.endo b).comp (g.frame i z).symm.toLinearMap.toContinuousLinearMap)
  have hL : ContDiffAt ℝ ∞ (fun q => g.frame i z (I.J.ac.endo b (u q))) a := by
    have h := L.contDiff.contDiffAt.comp a hf
    change ContDiffAt ℝ ∞ (fun q => g.frame i z
      (I.J.ac.endo b ((g.frame i z).symm (g.frame i z (u q))))) a at h
    simpa only [LinearEquiv.symm_apply_apply] using h
  have hj : SectionAt I (fun _ => b) (fun q => I.J.ac.endo b (u q)) a := by
    have hm := (hg.2.2.2.2.1.2.1 i).contMDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      (show (z,g.frame i z (I.J.ac.endo b (u a))) ∈ disk 2 ×ˢ (univ : Set I.R) from ⟨hz,mem_univ _⟩))
    have hh := hm.comp (f := fun q => (z,g.frame i z (I.J.ac.endo b (u q)))) a
      ((contDiffAt_const.prod hL).contMDiffAt)
    unfold SectionAt
    simpa only [Function.comp_def,LinearEquiv.symm_apply_apply, b, anchor] using hh
  have hx : ContMDiffAt 𝓘(ℝ,P) 𝓘(ℝ,I.V) ∞ x a :=
    (Bundle.contMDiff_proj _).contMDiffAt.comp a hv
  have h := hj.pt hg hx he.symm
  have ht : (x a,b) ∈ g.tube.target := by rw [he]; exact tube_diag hg _
  unfold SectionAt at h ⊢
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(hx.continuousAt.prod (continuousAt_const (y := b))).eventually
    (hg.2.2.2.1.2.1.mem_nhds ht)] with q hq
  have hp := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hq).2.2.2 (v q)
  have hp' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hq).2.2.2 (I.J.ac.endo (x q) (v q))
  change (⟨x q, I.J.ac.endo (x q) (v q)⟩ : I.TX) =
    ⟨x q, g.tube.pt b (x q) (I.J.ac.endo b (g.tube.pt (x q) b (v q)))⟩
  rw [← hp.2, hp'.1]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Smooth variation of the disk derivative, and comparison with the
derivative on the normalization in the original equation. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {I : Context} {g : G I} {w : W g} {σ : Sites w}

abbrev Joint (g : G I) := (g.D.P × PlaneCoord) × ℝ
abbrev valueAt (x : w.K) (i : Fin g.c.m) (a : Joint g) := varied x i (a.2,a.1.2)
def dValue (x : w.K) (i : Fin g.c.m) (d : PlaneCoord) (a : Joint g) : I.V :=
  mfderiv 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V) (varied x i) (a.2,a.1.2) ((0:ℝ), d)

theorem varied_zero (hg : g.Good) (x : w.K) (i : Fin g.c.m) (z : PlaneCoord) :
    varied x i (0,z) = anchor g i z := by
  simp only [varied, W.tuple, zero_smul, map_zero, Pi.zero_apply]
  exact (hg.2.2.2.1.2.2.2.2.2.1 _).2.1

theorem varied_near (hg : g.Good) (hi : Indexed σ) (x : w.K) (i : Fin g.c.m)
    (z : PlaneCoord) (hz : z ∈ disk 2) :
    ∃ S, IsOpen S ∧ ((0:ℝ),z) ∈ S ∧ ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V) ∞ (varied x i) S := by
  letI := I.J.ac.manifold
  let U : Set (ℝ × PlaneCoord) := univ ×ˢ disk 2
  let b := fun a : ℝ × PlaneCoord => g.u 0 (g.c.pos 0 i a.2)
  let v := fun a : ℝ × PlaneCoord => w.fld 0 x.val (g.c.pos 0 i a.2)
  let h0 := mem_of_mem_nhds (omega_nhds hg)
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V).tangent ∞
      (fun a => (⟨b a, v a⟩ : I.TX)) U :=
    (hi.2.1.1 x).comp_contMDiffOn ((((hg.2.1.2 0 h0).2.2.2.1 i).1).comp
      (contDiff_snd.contMDiff.contMDiffOn) (fun _ ha => ha.2))
  let H := fun a : ℝ × PlaneCoord => (⟨b a,a.1 • v a⟩ : I.TX)
  have ht : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord) 𝓘(ℝ,I.V).tangent ∞ H U :=
    contMDiffOn_tangent_smul (base := b) (v := v) contDiff_fst.contMDiff.contMDiffOn hs
  have hmem : H (0,z) ∈ g.tube.source := by
    simpa only [H, zero_smul] using (hg.2.2.2.1.2.2.2.2.2.1 (b (0,z))).1
  refine ⟨U ∩ H ⁻¹' g.tube.source,
    ht.continuousOn.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) hg.2.2.2.1.1,
    ⟨⟨mem_univ _,hz⟩,hmem⟩,?_⟩
  have h := hg.2.2.2.1.2.2.1.comp (ht.mono (show U ∩ H ⁻¹' g.tube.source ⊆ U from inter_subset_left))
    (fun _ hu => hu.2)
  unfold varied
  simpa only [W.tuple, map_smul, Pi.smul_apply, Function.comp_def, H,b,v] using h

theorem dValue_smooth (hg : g.Good) (hi : Indexed σ) (x : w.K) (i : Fin g.c.m)
    {q : g.D.P × PlaneCoord} (hz : q.2 ∈ disk 2)
    {d : g.D.P × PlaneCoord → PlaneCoord} (hd : ContDiffAt ℝ ∞ d q) :
    SectionAt I (valueAt x i) (fun a : Joint g => dValue x i (d a.1) a) (q,0) := by
  letI := I.J.ac.manifold
  obtain ⟨S,ho,hm,hs⟩ := varied_near hg hi x i q.2 hz
  have h1 : ContDiffAt ℝ ∞ (fun a : Joint g => (a.2,a.1.2)) (q,0) :=
    contDiffAt_snd.prod contDiffAt_fst.snd
  have h2 : ContDiffAt ℝ ∞ (fun a : Joint g => ((0:ℝ),d a.1)) (q,0) :=
    contDiffAt_const.prod (hd.comp (f := Prod.fst) (q,0) contDiffAt_fst)
  exact tangent_apply ho hs (v := fun a : Joint g => (⟨(a.2,a.1.2),((0:ℝ),d a.1)⟩ :
    TangentBundle 𝓘(ℝ,ℝ × PlaneCoord) (ℝ × PlaneCoord))) (p := (q,0)) hm (tangent_make h1 h2)

theorem dValue_eq (hg : g.Good) (hi : Indexed σ) (x : w.K) (i : Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hin : w.Insert p true x.val (w.pre p x))
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ d : PlaneCoord,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V)
        (fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν y)) (g.c.patch p i z)
          (diskDeriv g i (p,z) d) = dValue x i d ((p,z),t) := by
  letI := I.J.ac.manifold
  obtain ⟨S,ho,hm,hs⟩ := varied_near hg hi x i z hz
  have ht : ContinuousAt (fun t : ℝ => (t,z)) 0 := continuousAt_id.prod continuousAt_const
  have hpatch := (hg.2.1.2 p hp).2.2.2.1 i
  have hnear : ∀ᶠ r in 𝓝 z, ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (g.c.patch p i) r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with r hr
    exact hpatch.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hr)
  obtain ⟨inv,hInv⟩ := smooth_inverse hnear (hpatch.2 z hz).2
  filter_upwards [ht.eventually (ho.mem_nhds hm)] with t ht'
  let f := fun y => (w.tuple p (t • w.pre p x)).map ((g.D.norm p).ν y)
  let A := fun u : PlaneCoord => (t,u)
  have ha : HasFDerivAt A ((0 : PlaneCoord →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ PlaneCoord)) z :=
    (hasFDerivAt_const _ _).prod (hasFDerivAt_id _)
  have hv := (hs.contMDiffAt (ho.mem_nhds ht')).mdifferentiableAt (by simp)
  have ha' := mdifferentiableAt_iff_differentiableAt.mpr ha.differentiableAt
  have he : f ∘ g.c.patch p i =ᶠ[𝓝 z] varied x i ∘ A := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with r hr using varied_eq hg x hp hin i r hr t
  have he' : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (f ∘ g.c.patch p i) z :=
    (hv.comp z ha').congr_of_eventuallyEq he
  have hn : inv (g.c.patch p i z) = z := hInv.1.self_of_nhds.2
  have hf : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) f (g.c.patch p i z) := by
    have hc := hInv.2.self_of_nhds.1.mdifferentiableAt (by simp)
    have hcomp := (show MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V)
      (f ∘ g.c.patch p i) (inv (g.c.patch p i z)) from hn.symm ▸ he').comp _ hc
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hInv.2] with y hy
    simp only [Function.comp_apply,hy.2]
  have hh := he.mfderiv_eq (I := 𝓘(ℝ,PlaneCoord)) (I' := 𝓘(ℝ,I.V))
  rw [mfderiv_comp z hf (hnear.self_of_nhds.mdifferentiableAt (by simp)),
    mfderiv_comp z hv ha', mfderiv_eq_fderiv, ha.fderiv] at hh
  exact fun d => congrArg (fun L => L d) hh

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Holomorphic perturbations are evaluated with all incidence arguments,
including the terms along the moving incidence points, before differentiation. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
variable {I : Context} {g : G I} {w : W g} {σ : Sites w}

theorem value_smooth (hg : g.Good) (hi : Indexed σ) (x : w.K) (i : Fin g.c.m)
    {q : g.D.P × PlaneCoord} (hz : q.2 ∈ disk 2) :
    ContMDiffAt 𝓘(ℝ,Joint g) 𝓘(ℝ,I.V) ∞ (valueAt x i) (q,0) := by
  have h : ContDiffAt ℝ ∞ (fun a : Joint g => (a.2,a.1.2)) (q,0) :=
    contDiffAt_snd.prod contDiffAt_fst.snd
  exact (varied_smooth hg hi x i q.2 hz).comp (f := fun a : Joint g => (a.2,a.1.2)) (q,0) h.contMDiffAt

theorem perturbation (hg : g.Good) (hi : Indexed σ) (x : w.K) (i : Fin g.c.m)
    {m : Fin I.r → g.D.P × ℝ → g.D.S.P.T} (hm : Tracks (w := w) x m)
    (e : g.D.S.E) (d : PlaneCoord) :
    ∃ L : Joint g → I.V, ∀ᶠ p in 𝓝 (0:g.D.P), ∀ z ∈ disk 2,
      SectionAt I (valueAt x i) L ((p,z),0) ∧ ∀ᶠ t : ℝ in 𝓝 0,
      ∀ h : ∀ j, (w.pts p (t • w.pre p x) j).val ∈ g.D.reg,
        L ((p,z),t) = g.D.S.lam.pullback e (g.D.base p)
          (fun j => (w.pts p (t • w.pre p x) j).val)
          (fun j => ⟨h j,(w.pts p (t • w.pre p x) j).property⟩)
          (g.c.patch p i z) (varied x i (t,z)) (diskDeriv g i (p,z) d) := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  obtain ⟨A,hA,hval⟩ := g.D.S.lam.smooth e
  let f := fun a : Joint g => ((fun j => m j (a.1.1,a.2)), diskTangent g i d a.1, valueAt x i a)
  let L := fun a => ((A (f a)).2 : I.V)
  refine ⟨L,?_⟩
  filter_upwards [hm,omega_nhds hg] with p ht hp
  intro z hz
  let a : Joint g := ((p,z),0)
  have hq : (p,z) ∈ g.D.Ω ×ˢ disk 2 := ⟨hp,hz⟩
  have hpr : ContDiffAt ℝ ∞ (fun r : Joint g => (r.1.1,r.2)) a :=
    contDiffAt_fst.fst.prod contDiffAt_snd
  have hms := (smooth_pi ht.1).comp (f := fun r : Joint g => (r.1.1,r.2)) a hpr.contMDiffAt
  have hvt := (tangent_smooth hg i d hq).comp (f := Prod.fst) a contDiffAt_fst.contMDiffAt
  have hf := hms.prod_mk (hvt.prod_mk (value_smooth hg hi x i (q := (p,z)) hz))
  have hreg : ∀ᶠ r in 𝓝 a, g.D.S.P.F.InFibreProduct
      𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ)) (IC g) (f r).1 (g.c.fromDisk i r.1) := by
    filter_upwards [hpr.continuousAt.eventually ht.2.1,
      (show ContinuousAt Prod.fst a from continuousAt_fst).eventually ((prod_open hg).mem_nhds hq)] with r hr hr'
    exact ⟨(((hg.2.1.2 r.1.1 hr'.1).2.2.2.1 i).2 _ hr'.2).1, fun j =>
      ⟨(hr j).1,(hr j).2.trans (show g.D.S.P.F.proj (g.c.fromDisk i r.1) = g.D.base r.1.1
        from (g.c.pos r.1.1 i r.1.2).property).symm⟩⟩
  have he (r : Joint g) (hr : g.D.S.P.F.InFibreProduct
      𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ)) (IC g) (f r).1 (g.c.fromDisk i r.1)) :
      A (f r) = (⟨valueAt x i r,g.D.S.lam.value e ⟨((f r).1,g.c.fromDisk i r.1),hr⟩
        (valueAt x i r) (diskLift g i r.1 (diskDeriv g i r.1 d))⟩ : I.TX) :=
    hval _ _ hr _ (diskLift g i r.1 (diskDeriv g i r.1 d))
  constructor
  · have hs := smooth_relative hA hf (hreg.mono fun r hr =>
      ⟨hr,(diskLift g i r.1 (diskDeriv g i r.1 d)).property⟩)
    unfold SectionAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [hreg] with r hr
    change (⟨valueAt x i r, ((A (f r)).2 : I.V)⟩ : I.TX) = A (f r)
    exact (congrArg (fun u : I.TX => (⟨valueAt x i r, (u.2 : I.V)⟩ : I.TX)) (he r hr)).trans (he r hr).symm
  · have hline : ContinuousAt (fun t : ℝ => ((p,z),t)) 0 := continuousAt_const.prod continuousAt_id
    filter_upwards [hline.eventually hreg, ht.2.2] with t hrt heq
    intro h
    have hpt : (f ((p,z),t)).1 = (fun j => (w.pts p (t • w.pre p x) j).val) := funext heq
    have hc := (((hg.2.1.2 p hp).2.2.2.1 i).2 _ hz).1
    suffices ∀ (u : Fin I.r → g.D.S.P.T)
      (hu : ∀ j, u j ∈ g.D.reg ∧ g.D.S.P.F.proj (u j) = g.D.base p), (f ((p,z),t)).1 = u →
      L ((p,z),t) = g.D.S.lam.pullback e (g.D.base p) u hu
        (g.c.patch p i z) (varied x i (t,z)) (diskDeriv g i (p,z) d) from
      this _ (fun j => ⟨h j,(w.pts p (t • w.pre p x) j).property⟩) hpt
    rintro _ hu rfl
    unfold NodalPerturbation.pullback
    dsimp only
    rw [dif_pos hc]
    exact congrArg (fun u : I.TX => (u.2 : I.V)) (he ((p,z),t) hrt)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
end

/-! Smooth representatives of the nonlinear residual on each disk, Pardon
B.5.1–6. The perturbation coefficient, every incidence
point, the target variation, and parallel transport remain inside the line. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open AN EL DM Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
variable {I : Context} {g : G I} {w : W g} {σ : Sites w}

def readFrame (x : w.K) (i : Fin g.c.m) (a : Joint g) : I.V ≃ₗ[ℝ] I.R :=
  (g.tube.pt (valueAt x i a) (anchor g i a.1.2)).trans (g.frame i a.1.2)

theorem read_smooth (hg : g.Good) (x : w.K) (i : Fin g.c.m)
    {q : g.D.P × PlaneCoord} (hz : q.2 ∈ disk 2) {V : Joint g → I.V}
    (hv : SectionAt I (valueAt x i) V (q,0)) :
    ContDiffAt ℝ ∞ (fun a => readFrame x i a (V a)) (q,0) := by
  have h : ContDiffAt ℝ ∞ (fun a : Joint g => a.1.2) (q,0) := contDiffAt_fst.snd
  have ha := (anchor_smooth hg i hz).comp (f := fun a : Joint g => a.1.2) (q,0) h.contMDiffAt
  exact in_frame hg i h hz (hv.pt hg ha (varied_zero hg x i q.2))

theorem lam_add (g : G I) (e f : g.D.S.E) (t : ℝ) (p : g.D.P)
    (r : Fin I.r → g.D.S.P.T) (h : ∀ j, r j ∈ g.D.reg ∧ g.D.S.P.F.proj (r j) = g.D.base p)
    (z : g.D.Riem p) (x : I.X) (v : ℂ) :
    g.D.S.lam.pullback (e+t • f) (g.D.base p) r h z x v =
      g.D.S.lam.pullback e (g.D.base p) r h z x v + t • g.D.S.lam.pullback f (g.D.base p) r h z x v := by
  classical
  unfold NodalPerturbation.pullback
  dsimp only
  split_ifs <;> simp [map_add, map_smul]

theorem disk_expression : DiskExpression := by
  intro I g w σ hg hw hi x i m hm l
  let d := planeDir l.1
  obtain ⟨L,hL⟩ := perturbation hg hi x i hm g.D.S.center.param d
  obtain ⟨M,hM⟩ := perturbation hg hi x i hm (w.coeff 0 x.val) d
  let A := fun a : Joint g => dValue x i d a
  let B := fun a : Joint g => dValue x i (diskJ g i d a.1) a
  let JB := fun a : Joint g => I.J.ac.endo (valueAt x i a) (B a)
  let R := fun a : Joint g => (1/2:ℝ) • (readFrame x i a (A a) + readFrame x i a (JB a)) +
    (readFrame x i a (L a) + a.2 • readFrame x i a (M a))
  refine ⟨fun a => R a l.2,?_⟩
  filter_upwards [hL,hM,hw.2.2.2.2.2,omega_nhds hg] with p hpL hpM he hp
  intro z hz
  have hq : (p,z) ∈ g.D.Ω ×ˢ disk 2 := ⟨hp,hz⟩
  have hA : SectionAt I (valueAt x i) A ((p,z),0) :=
    dValue_smooth hg hi x i (q := (p,z)) hz (d := fun _ => d) contDiffAt_const
  have hB : SectionAt I (valueAt x i) B ((p,z),0) :=
    dValue_smooth hg hi x i (q := (p,z)) hz (diskJ_smooth hg i d hq)
  have hJB : SectionAt I (valueAt x i) JB ((p,z),0) :=
    hB.endo hg i hz (varied_zero hg x i z)
  obtain ⟨hsL,heL⟩ := hpL z hz
  obtain ⟨hsM,heM⟩ := hpM z hz
  constructor
  · have A' := read_smooth hg x i (q := (p,z)) (V := A) hz hA
    have B' := read_smooth hg x i (q := (p,z)) (V := JB) hz hJB
    have L' := read_smooth hg x i (q := (p,z)) (V := L) hz hsL
    have M' := read_smooth hg x i (q := (p,z)) (V := M) hz hsM
    have hc : ContDiffAt ℝ ∞ (fun _ : Joint g => (1/2:ℝ)) ((p,z),0) := contDiffAt_const
    have ht : ContDiffAt ℝ ∞ (fun a : Joint g => a.2) ((p,z),0) := contDiffAt_snd
    have hR : ContDiffAt ℝ ∞ R ((p,z),0) :=
      (hc.smul (A'.add B')).add (L'.add (ht.smul M'))
    let read : I.R →L[ℝ] ℝ := ContinuousLinearMap.proj l.2
    exact read.contDiff.contDiffAt.comp (f := R) _ hR
  · have hin := he.2.2.1 x
    filter_upwards [heL,heM,dValue_eq hg hi x i hp hin hz] with t htL htM htD
    rintro η ⟨hx,_,hr⟩
    have hreg := (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
    have hr' := hr (g.c.patch p i z) hreg (diskDeriv g i (p,z) d)
    have hj : (g.D.norm p).surface.j (g.c.patch p i z) (diskDeriv g i (p,z) d) =
        diskDeriv g i (p,z) (diskJ g i d (p,z)) := (diskJ_eq hg i d hq).symm
    have hparam : (w.tuple p (t • w.pre p x)).param = g.D.S.center.param + t • w.coeff 0 x.val := by
      simp only [W.tuple, map_smul, hin.1]
    have hv := varied_eq hg x hp hin i z hz t
    have hu := (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
    change R ((p,z),t) l.2 = g.frame i z (w.form p η (g.c.patch p i z) (diskDeriv g i (p,z) d)) l.2
    rw [hr']
    unfold Cover.pos at hv hu
    simp only [gwResidual, antilinearPart, hj, htD, hparam]
    rw [hv, hu, lam_add, ← htL hx, ← htM hx]
    simp only [R,A,JB,B,readFrame,LinearEquiv.trans_apply,map_add,map_smul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
