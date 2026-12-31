import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Frame

/-!
# Pulled-back complex structure `j_{p,z}` and chain rule on core disks

Pulls back the vertical complex structure `g.D.S.P.geom.j` to `PlaneCoord` via `g.c.fromDisk i`
and `g.c.coord i`, proving smoothness on `g.D.Ω ×ˢ disk 2` and the chain-rule identity for
actual maps `(w.tuple p x).map ∘ (g.D.norm p).ν`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

set_option maxHeartbeats 2400000

variable {I : Context} (g : G I)

abbrev TotalM (I : Context) (g : G I) := TotalModel I.g (I.n + g.D.S.stab.ℓ)
abbrev BaseM (I : Context) (g : G I) := BaseModel I.g (I.n + g.D.S.stab.ℓ)

/-- `tangentMap` of a `C^∞` map on an open set is `C^∞` at every tangent vector over the open set. -/
lemma contMDiffAt_tangentMap_of_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {f : M → M'} {s : Set M} (hs : IsOpen s) (hf : ContMDiffOn I I' ∞ f s)
    {p : TangentBundle I M} (hp : p.1 ∈ s) :
    ContMDiffAt I.tangent I'.tangent ∞ (tangentMap I I' f) p := by
  have htm := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle I M → M) ⁻¹' s) :=
    hs.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have h1 := htm.contMDiffAt (hopen.mem_nhds hp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hp] with q hq
  have hd : MDifferentiableAt I I' f q.1 :=
    (hf.contMDiffAt (hs.mem_nhds hq)).mdifferentiableAt (by simp)
  have heq : mfderivWithin I I' f s q.1 = mfderiv I I' f q.1 :=
    hd.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin (hs.uniqueMDiffWithinAt hq)
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [tangentMapWithin, tangentMap, heq]))

/-- `MDifferentiableAt` from `ContMDiffOn ... ∞` on an open set, polymorphic to avoid unfolding
heavy concrete model spaces during `whnf`. -/
lemma mdifferentiableAt_of_contMDiffOn_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : M → M'} {s : Set M} (hs : IsOpen s) (hf : ContMDiffOn I I' ∞ f s)
    {x : M} (hx : x ∈ s) :
    MDifferentiableAt I I' f x :=
  (hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt (by simp)

/-- Pushforward of the vertical vector `(0, a)` along `g.c.fromDisk i` at `(p, z)`. -/
def fromDiskTX (i : Fin g.c.m) (q : g.D.P × PlaneCoord) (a : PlaneCoord) :
    TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T :=
  tangentMap 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i) ⟨q, (0, a)⟩

lemma fromDiskTX_contMDiffAt (hg : g.Good) (i : Fin g.c.m) (a : PlaneCoord)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2) :
    letI := g.D.S.P.geom.total
    ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g).tangent ∞
      (fun q => fromDiskTX g i q a) (p, z) := by
  letI := g.D.S.P.geom.total
  have hΩ : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : IsOpen (g.D.Ω ×ˢ disk 2) := hΩ.prod Metric.isOpen_ball
  have hfd : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
      (g.c.fromDisk i) (g.D.Ω ×ˢ disk 2) := (hg.2.1.1 i).2.2.1
  have htm_at : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord).tangent 𝓘(ℝ, TotalM I g).tangent ∞
      (tangentMap 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i))
      ⟨(p, z), (0, a)⟩ :=
    contMDiffAt_tangentMap_of_contMDiffOn hU hfd ⟨hp, hz⟩
  have hsec : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, g.D.P × PlaneCoord).tangent ∞
      (fun q => (⟨q, (0, a)⟩ : TangentBundle 𝓘(ℝ, g.D.P × PlaneCoord) (g.D.P × PlaneCoord)))
      (p, z) :=
    contMDiffAt_tangentBundle_self contDiffAt_id contDiffAt_const
  exact htm_at.comp (p, z) hsec

/-- `fromDiskTX g i (p, z) a` equals the normalization differential `dν` applied to `g.deriv`. -/
lemma fromDiskTX_snd_eq_dν (hg : g.Good) (i : Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2) (a : PlaneCoord) :
    ((fromDiskTX g i (p, z) a).2 : TotalM I g) =
      (((g.D.norm p).dν (g.c.patch p i z) (g.deriv p (g.c.patch p i) z a)).val : TotalM I g) := by
  letI := g.D.S.P.geom.total
  have hΩ : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : IsOpen (g.D.Ω ×ˢ disk 2) := hΩ.prod Metric.isOpen_ball
  have hfd : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
      (g.c.fromDisk i) (g.D.Ω ×ˢ disk 2) := (hg.2.1.1 i).2.2.1
  have hfd_at : MDifferentiableAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g)
      (g.c.fromDisk i) (p, z) :=
    mdifferentiableAt_of_contMDiffOn_top hU hfd ⟨hp, hz⟩
  have h_inj : HasFDerivAt (fun w : PlaneCoord => (p, w))
      ((0 : PlaneCoord →L[ℝ] g.D.P).prod (ContinuousLinearMap.id ℝ PlaneCoord)) z :=
    (hasFDerivAt_const p z).prod (hasFDerivAt_id z)
  have hpatch_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z :=
    (((hg.2.1.2 p hp).2.2.2.1 i).1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hν_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalM I g)
      (fun q => ((g.D.norm p).ν q).val) (g.c.patch p i z) :=
    ((g.D.norm p).smooth.contMDiffAt).mdifferentiableAt (by simp)
  have h1 := (hfd_at.hasMFDerivAt.comp z h_inj.hasMFDerivAt).mfderiv
  have h2 := (hν_at.hasMFDerivAt.comp z hpatch_at.hasMFDerivAt).mfderiv
  have h3 : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g)
      (g.c.fromDisk i ∘ fun w : PlaneCoord => (p, w)) z =
      mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalM I g)
        ((fun q => ((g.D.norm p).ν q).val) ∘ g.c.patch p i) z := rfl
  exact congrArg (fun L => L a) (h1.symm.trans (h3.trans h2))

/-- Smooth representative of the vertical complex structure `g.D.S.P.geom.j` on the total space. -/
def smoothJRep :
    TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T → TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T :=
  (g.D.S.P.geom.smooth_j).choose

/-- Pulled-back complex structure on `PlaneCoord` at `(p, z)` for core chart `i`. -/
def jCoord (i : Fin g.c.m) (q : g.D.P × PlaneCoord) (a : PlaneCoord) : PlaneCoord :=
  (tangentMap 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) (g.c.coord i)
    (smoothJRep g (fromDiskTX g i q a))).2.2

lemma jCoord_contDiffAt (hg : g.Good) (i : Fin g.c.m) (a : PlaneCoord)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2) :
    ContDiffAt ℝ ∞ (fun q => jCoord g i q a) (p, z) := by
  letI := g.D.S.P.geom.total
  have hΩ : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : IsOpen (g.D.Ω ×ˢ disk 2) := hΩ.prod Metric.isOpen_ball
  have hJspec := (g.D.S.P.geom.smooth_j).choose_spec
  set S : Set (TangentBundle 𝓘(ℝ, TotalM I g) g.D.S.P.T) :=
    {r | r.1 ∈ g.D.reg ∧ r.2 ∈ g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) r.1}
  have hmaps : MapsTo (fun q => fromDiskTX g i q a) (g.D.Ω ×ˢ disk 2) S := by
    rintro ⟨p', z'⟩ ⟨hp', hz'⟩
    refine ⟨((hg.2.1.2 p' hp').2.2.2.1 i).2 z' hz' |>.1, ?_⟩
    rw [fromDiskTX_snd_eq_dν g hg i hp' hz' a]
    exact ((g.D.norm p').dν (g.c.patch p' i z') (g.deriv p' (g.c.patch p' i) z' a)).2
  have hfd_on : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g).tangent ∞
      (fun q => fromDiskTX g i q a) (g.D.Ω ×ˢ disk 2) :=
    fun q hq => (fromDiskTX_contMDiffAt g hg i a hq.1 hq.2).contMDiffWithinAt
  have hJcomp_on : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g).tangent ∞
      (fun q => smoothJRep g (fromDiskTX g i q a)) (g.D.Ω ×ˢ disk 2) :=
    hJspec.1.comp hfd_on hmaps
  have hJcomp_at : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g).tangent ∞
      (fun q => smoothJRep g (fromDiskTX g i q a)) (p, z) :=
    hJcomp_on.contMDiffAt (hU.mem_nhds ⟨hp, hz⟩)
  -- `g.c.coord i` is smooth on the open set `g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)`:
  have hV_open : IsOpen (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).1
  have hcoord_on : ContMDiffOn 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
      (g.c.coord i) (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).2.2.2
  have hJproj : (smoothJRep g (fromDiskTX g i (p, z) a)).1 = g.c.fromDisk i (p, z) := by
    have hreg : g.c.fromDisk i (p, z) ∈ g.D.reg :=
      (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
    have hv : (fromDiskTX g i (p, z) a).2 ∈
        g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i (p, z)) := by
      rw [fromDiskTX_snd_eq_dν g hg i hp hz a]
      exact ((g.D.norm p).dν (g.c.patch p i z) (g.deriv p (g.c.patch p i) z a)).2
    have hval := hJspec.2 (g.c.fromDisk i (p, z)) hreg ⟨(fromDiskTX g i (p, z) a).2, hv⟩
    exact congrArg Bundle.TotalSpace.proj hval
  have hcoord_at : ContMDiffAt 𝓘(ℝ, TotalM I g).tangent 𝓘(ℝ, g.D.P × PlaneCoord).tangent ∞
      (tangentMap 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) (g.c.coord i))
      (smoothJRep g (fromDiskTX g i (p, z) a)) :=
    contMDiffAt_tangentMap_of_contMDiffOn hV_open hcoord_on
      (by rw [hJproj]; exact ⟨(p, z), ⟨hp, hz⟩, rfl⟩)
  have hfull := hcoord_at.comp (p, z) hJcomp_at
  exact contDiffAt_snd.comp (p, z) (contDiffAt_tangentBundle_self_snd hfull)

/-- `jCoord g i (p, z)` intertwines `g.deriv p (g.c.patch p i) z` with `(g.D.norm p).surface.j`. -/
lemma deriv_patch_jCoord (hg : g.Good) (i : Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2) (a : PlaneCoord) :
    g.deriv p (g.c.patch p i) z (jCoord g i (p, z) a) =
      (g.D.norm p).surface.j (g.c.patch p i z) (g.deriv p (g.c.patch p i) z a) := by
  letI := g.D.S.P.geom.total
  have hΩ : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : IsOpen (g.D.Ω ×ˢ disk 2) := hΩ.prod Metric.isOpen_ball
  have hJspec := (g.D.S.P.geom.smooth_j).choose_spec
  have hreg : g.c.fromDisk i (p, z) ∈ g.D.reg := (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
  have hbij : Function.Bijective (g.deriv p (g.c.patch p i) z) :=
    (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).2
  obtain ⟨b, hb⟩ := hbij.2 ((g.D.norm p).surface.j (g.c.patch p i z)
    (g.deriv p (g.c.patch p i) z a))
  suffices hj : jCoord g i (p, z) a = b by rw [hj, hb]
  -- Evaluate `smoothJRep g (fromDiskTX g i (p, z) a)`:
  have hv_eq := fromDiskTX_snd_eq_dν g hg i hp hz a
  set v : g.D.S.P.F.vertical 𝓘(ℝ, BaseM I g) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i (p, z)) :=
    (g.D.norm p).dν (g.c.patch p i z) (g.deriv p (g.c.patch p i) z a)
  have htx_eq : fromDiskTX g i (p, z) a = ⟨g.c.fromDisk i (p, z), v.val⟩ :=
    Bundle.TotalSpace.ext rfl (heq_of_eq hv_eq)
  have hJval : smoothJRep g (fromDiskTX g i (p, z) a) =
      ⟨g.c.fromDisk i (p, z), (g.D.S.P.geom.j (g.c.fromDisk i (p, z)) hreg v).val⟩ := by
    rw [htx_eq]
    exact hJspec.2 (g.c.fromDisk i (p, z)) hreg v
  have hcompat : g.D.S.P.geom.j (g.c.fromDisk i (p, z)) hreg v =
      (g.D.norm p).dν (g.c.patch p i z) (g.deriv p (g.c.patch p i) z b) := by
    rw [hb]
    exact g.D.S.P.geom.compatible (g.D.base p) (g.c.patch p i z) hreg
      (g.deriv p (g.c.patch p i) z a)
  have hbv : (((g.D.norm p).dν (g.c.patch p i z) (g.deriv p (g.c.patch p i) z b)).val : TotalM I g) =
      ((fromDiskTX g i (p, z) b).2 : TotalM I g) :=
    (fromDiskTX_snd_eq_dν g hg i hp hz b).symm
  -- Now apply `mfderiv (g.c.coord i) (g.c.fromDisk i (p, z))` to `mfderiv (g.c.fromDisk i) (p, z) (0, b)`:
  have hfd_on : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) ∞
      (g.c.fromDisk i) (g.D.Ω ×ˢ disk 2) := (hg.2.1.1 i).2.2.1
  have hfd_at : MDifferentiableAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g)
      (g.c.fromDisk i) (p, z) :=
    mdifferentiableAt_of_contMDiffOn_top hU hfd_on ⟨hp, hz⟩
  have hV_open : IsOpen (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).1
  have hcoord_on : ContMDiffOn 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
      (g.c.coord i) (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).2.2.2
  have hcoord_at : MDifferentiableAt 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord)
      (g.c.coord i) (g.c.fromDisk i (p, z)) :=
    mdifferentiableAt_of_contMDiffOn_top hV_open hcoord_on ⟨(p, z), ⟨hp, hz⟩, rfl⟩
  have hlinv : (g.c.coord i ∘ g.c.fromDisk i) =ᶠ[𝓝 (p, z)] id :=
    Filter.eventually_of_mem (hU.mem_nhds ⟨hp, hz⟩) fun q hq => (hg.2.1.1 i).2.1 hq
  have hcomp_id : mfderiv 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord)
      (g.c.coord i) (g.c.fromDisk i (p, z))
      (mfderiv 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i) (p, z) (0, b)) =
      (0, b) := by
    have h := mfderiv_comp (p, z) hcoord_at hfd_at
    have hid : mfderiv 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, g.D.P × PlaneCoord)
        (g.c.coord i ∘ g.c.fromDisk i) (p, z) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, g.D.P × PlaneCoord) (p, z)) := by
      rw [hlinv.mfderiv_eq, mfderiv_id]
    have h1 := congrArg (fun L => L (0, b)) (h.symm.trans hid)
    exact h1
  unfold jCoord
  rw [hJval, hcompat, hbv]
  change (mfderiv 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) (g.c.coord i) (g.c.fromDisk i (p, z))
    (mfderiv 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, TotalM I g) (g.c.fromDisk i) (p, z) (0, b))).2 = b
  rw [hcomp_id]

/-- Chain rule on core disk `i`: the differential of `(w.tuple p x).map ∘ (g.D.norm p).ν` along
`g.deriv p (g.c.patch p i) z a` equals the differential of `expMap g i` along `(a, fderiv u z a)`. -/
lemma tuple_mfderiv_eq (hg : g.Good) (w : W g) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {x : (w.f p).X} (hx : x ∈ w.dom p) (i : Fin g.c.m)
    (hdiff : DifferentiableOn ℝ (field w p i x) (disk 2))
    {z : PlaneCoord} (hz : z ∈ disk 2) (a : PlaneCoord) :
    letI := I.J.ac.manifold
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p x).map ((g.D.norm p).ν l))
      (g.c.patch p i z) (g.deriv p (g.c.patch p i) z a) =
      mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expMap g i)
        (z, field w p i x z) (a, fderiv ℝ (field w p i x) z a) := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  have hΩ : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU : IsOpen (g.D.Ω ×ˢ disk 2) := hΩ.prod Metric.isOpen_ball
  -- Equality `(w.tuple p x).map (g.c.pos p i w') = expMap g i (w', field w p i x w')` on `disk 2`:
  have hpre_u : ∀ w' ∈ disk 2, g.u p (g.c.pos p i w') = basePt g i w' :=
    fun w' hw' => (hg.2.2.2.2.1.2.2 p hp).2.1 i w' hw'
  have htuple_eq : ∀ w' ∈ disk 2,
      (w.tuple p x).map (g.c.pos p i w') = expMap g i (w', field w p i x w') := by
    intro w' hw'
    simp only [W.tuple, expMap, field, LinearMap.coe_mk, AddHom.coe_mk, G.coreField,
      LinearEquiv.symm_apply_apply, hpre_u w' hw']
  -- Smoothness of `expMap g i` at `(z, field w p i x z)`:
  have hsrc : frameInvTX g i (z, field w p i x z) ∈ g.tube.source := by
    have hmem := hx.2.2.1 (g.c.pos p i z)
    rw [hpre_u z hz] at hmem
    simpa [frameInvTX, field, G.coreField] using hmem
  have hexp_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V)
      (expMap g i) (z, field w p i x z) :=
    (expMap_contMDiffAt g hg i hz hsrc).mdifferentiableAt (by simp)
  have hu_at : DifferentiableAt ℝ (field w p i x) z :=
    hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hpair_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
      (fun w' => (w', field w p i x w')) z :=
    (differentiableAt_id.prod hu_at).mdifferentiableAt
  -- Local inverse `ψ l := (g.c.coord i ((g.D.norm p).ν l).val).2` near `g.c.patch p i z`:
  let ψ : g.D.Riem p → PlaneCoord := fun l => (g.c.coord i ((g.D.norm p).ν l).val).2
  have hV_open : IsOpen (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hg.2.1.1 i).1
  have hν_cont : Continuous (fun l : g.D.Riem p => ((g.D.norm p).ν l).val) :=
    (g.D.norm p).smooth.continuous
  have hmem_l : ∀ᶠ l in 𝓝 (g.c.patch p i z),
      ((g.D.norm p).ν l).val ∈ g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2) :=
    hν_cont.continuousAt.eventually (hV_open.mem_nhds ⟨(p, z), ⟨hp, hz⟩, rfl⟩)
  have hfactor : (fun l => (w.tuple p x).map ((g.D.norm p).ν l)) =ᶠ[𝓝 (g.c.patch p i z)]
      (fun w' => expMap g i (w', field w p i x w')) ∘ ψ := by
    filter_upwards [hmem_l] with l hl
    obtain ⟨⟨p', w'⟩, ⟨hp', hw'⟩, hpw⟩ := hl
    -- Project to base to show `p' = p`:
    have hbase_eq : g.D.base p' = g.D.base p := by
      have h1 : g.D.S.P.F.proj (g.c.fromDisk i (p', w')) = g.D.base p' := (g.c.pos p' i w').2
      have h2 : g.D.S.P.F.proj ((g.D.norm p).ν l).val = g.D.base p := ((g.D.norm p).ν l).2
      rw [← h1, hpw, h2]
    have hp_eq : p' = p := by
      have hlinv := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      change p' ∈ g.D.Ω at hp'
      rw [← hlinv hp', hbase_eq, hlinv hp]
    cases hp_eq
    have hcoord_eq : g.c.coord i ((g.D.norm p).ν l).val = (p, w') := by
      rw [← hpw]
      exact (hg.2.1.1 i).2.1 ⟨hp, hw'⟩
    have hψ_eq : ψ l = w' := congrArg Prod.snd hcoord_eq
    have hν_eq : (g.D.norm p).ν l = g.c.pos p i w' := Subtype.ext hpw.symm
    change (w.tuple p x).map ((g.D.norm p).ν l) = expMap g i (ψ l, field w p i x (ψ l))
    rw [hψ_eq, hν_eq]
    exact htuple_eq w' hw'
  -- Differentiability of `ψ` at `g.c.patch p i z`:
  have hψ_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ (g.c.patch p i z) := by
    have hcoord_at : ContMDiffAt 𝓘(ℝ, TotalM I g) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
        (g.c.coord i) ((g.D.norm p).ν (g.c.patch p i z)).val :=
      (hg.2.1.1 i).2.2.2.contMDiffAt (hV_open.mem_nhds ⟨(p, z), ⟨hp, hz⟩, rfl⟩)
    have h1 := hcoord_at.comp (g.c.patch p i z) (g.D.norm p).smooth.contMDiffAt
    exact (contDiffAt_snd.contMDiffAt.comp (g.c.patch p i z) h1).mdifferentiableAt (by simp)
  -- Therefore `(w.tuple p x).map ∘ (g.D.norm p).ν` is `MDifferentiableAt` at `g.c.patch p i z`:
  have hmap_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun l => (w.tuple p x).map ((g.D.norm p).ν l)) (g.c.patch p i z) := by
    have hψz : ψ (g.c.patch p i z) = z := by
      have hli : g.c.coord i (g.c.fromDisk i (p, z)) = (p, z) := (hg.2.1.1 i).2.1 ⟨hp, hz⟩
      exact congrArg Prod.snd hli
    have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun w' => expMap g i (w', field w p i x w')) (ψ (g.c.patch p i z)) := by
      rw [hψz]
      exact hexp_at.comp z hpair_at
    have hcomp_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        ((fun w' => expMap g i (w', field w p i x w')) ∘ ψ) (g.c.patch p i z) :=
      h1.comp (g.c.patch p i z) hψ_at
    exact hcomp_at.congr_of_eventuallyEq hfactor
  have hpatch_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z :=
    (((hg.2.1.2 p hp).2.2.2.1 i).1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hcomp_lhs := mfderiv_comp z hmap_at hpatch_at
  have heq_on : (fun w' => (w.tuple p x).map ((g.D.norm p).ν (g.c.patch p i w'))) =ᶠ[𝓝 z]
      (fun w' => expMap g i (w', field w p i x w')) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) htuple_eq
  have hcomp_rhs := mfderiv_comp z hexp_at hpair_at
  have hpair_deriv : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
      (fun w' => (w', field w p i x w')) z a = (a, fderiv ℝ (field w p i x) z a) := by
    rw [mfderiv_eq_fderiv]
    have hfdp : HasFDerivAt (fun w' => (w', field w p i x w'))
        ((ContinuousLinearMap.id ℝ PlaneCoord).prod (fderiv ℝ (field w p i x) z)) z :=
      (hasFDerivAt_id z).prod hu_at.hasFDerivAt
    rw [hfdp.fderiv]
    rfl
  calc
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (fun l => (w.tuple p x).map ((g.D.norm p).ν l))
        (g.c.patch p i z) (g.deriv p (g.c.patch p i) z a)
      = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
          (fun w' => (w.tuple p x).map ((g.D.norm p).ν (g.c.patch p i w'))) z a :=
        (congrArg (fun L => L a) hcomp_lhs).symm
    _ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
          (fun w' => expMap g i (w', field w p i x w')) z a :=
        congrArg (fun L => L a) (heq_on.mfderiv_eq (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, I.V)))
    _ = mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expMap g i)
          (z, field w p i x z) (a, fderiv ℝ (field w p i x) z a) := by
        have h1 := congrArg (fun L => L a) hcomp_rhs
        change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
            (fun w' => expMap g i (w', field w p i x w')) z a =
            mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expMap g i) (z, field w p i x z)
              (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
                (fun w' => (w', field w p i x w')) z a) at h1
        rw [hpair_deriv] at h1
        exact h1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula
