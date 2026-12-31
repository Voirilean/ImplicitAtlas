import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Geometry

/-!
# Fibre maps of the composite defect in a node frame (Pardon B.7.7)

On a core disk the tube exponential, the parallel transport back to the node map
and the complex structure at the node map, all read in the frame of the disk,
are smooth.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Filter AN EL DM Bundle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

variable {I : Context} {g : G I}

local instance vfin (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
local instance xmfd (I : Context) : IsManifold 𝓘(ℝ,I.V) ∞ I.X := I.J.ac.manifold

/-- The node map on a core disk. -/
def coreU (g : G I) (i : Fin g.c.m) (z : PlaneCoord) : I.X := g.u 0 (g.c.pos 0 i z)

/-- The tangent vector with frame coordinates `c` over the node map. -/
def sec (g : G I) (i : Fin g.c.m) (t : PlaneCoord × I.R) : I.TX :=
  ⟨coreU g i t.1, (g.frame i t.1).symm t.2⟩

/-- The tube exponential in the frame of a core disk. -/
def coreN (g : G I) (i : Fin g.c.m) (t : PlaneCoord × I.R) : I.X :=
  g.tube.exp (coreU g i t.1) ((g.frame i t.1).symm t.2)

/-- Where the exponential is defined. -/
def coreO (g : G I) (i : Fin g.c.m) : Set (PlaneCoord × I.R) :=
  (disk 2 ×ˢ univ) ∩ sec g i ⁻¹' g.tube.source

theorem contMDiffOn_sec (hg : g.Good) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞ (sec g i) (disk 2 ×ˢ univ) :=
  hg.2.2.2.2.1.2.1 i

theorem isOpen_coreO (hg : g.Good) (i : Fin g.c.m) : IsOpen (coreO g i) :=
  (contMDiffOn_sec hg i).continuousOn.isOpen_inter_preimage
    ((isOpen_disk 2).prod isOpen_univ) hg.2.2.2.1.1

theorem sec_zero (g : G I) (i : Fin g.c.m) (z : PlaneCoord) :
    sec g i (z, 0) = (⟨coreU g i z, (0 : I.V)⟩ : I.TX) := by
  simp only [sec, map_zero]

theorem mem_coreO_zero (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) :
    (z, (0 : I.R)) ∈ coreO g i := by
  refine ⟨⟨hz, mem_univ _⟩, ?_⟩
  rw [mem_preimage, sec_zero]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (coreU g i z)).1

theorem coreN_zero (hg : g.Good) (i : Fin g.c.m) (z : PlaneCoord) :
    coreN g i (z, 0) = coreU g i z := by
  simp only [coreN, map_zero]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (coreU g i z)).2.1

theorem contMDiffOn_coreN (hg : g.Good) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ (coreN g i) (coreO g i) := by
  have h := hg.2.2.2.1.2.2.1
  exact h.comp ((contMDiffOn_sec hg i).mono inter_subset_left) (fun t ht => ht.2)

theorem contMDiffOn_coreU (hg : g.Good) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) ∞ (coreU g i) (disk 2) := by
  have hs : ContDiff ℝ ∞ (fun z : PlaneCoord => (z, (0 : I.R))) := contDiff_id.prod contDiff_const
  have h := (contMDiffOn_sec hg i).comp (hs.contMDiff.contMDiffOn (s := disk 2))
    (fun z hz => ⟨hz, mem_univ _⟩)
  exact (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _)).comp_contMDiffOn h

/-- Trivialization coordinates of a smooth tangent vector are smooth. -/
theorem contDiffOn_triv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (x0 : I.X) {σ : E → I.TX}
    (hσ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,I.V).tangent ∞ σ S)
    (hb : ∀ a ∈ S, (σ a).proj ∈
      (trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) x0).baseSet) :
    ContDiffOn ℝ ∞
      (fun a => (trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) x0 (σ a)).2) S := by
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) x0
  have hmaps : MapsTo σ S e.source := fun a ha => e.mem_source.2 (hb a ha)
  have h := (e.contMDiffOn (IB := 𝓘(ℝ,I.V)) (n := ∞)).comp hσ hmaps
  exact contMDiffOn_iff_contDiffOn.mp (contMDiff_snd.comp_contMDiffOn h)

/-- A smooth tangent vector over a fixed point has a smooth fibre part. -/
theorem contDiffOn_snd_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (x0 : I.X) {σ : E → I.TX}
    (hσ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,I.V).tangent ∞ σ S) (hb : ∀ a ∈ S, (σ a).proj = x0) :
    ContDiffOn ℝ ∞ (fun a => ((σ a).snd : I.V)) S := by
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) x0
  have hx0 : x0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x0
  let L : I.V ≃L[ℝ] I.V := e.continuousLinearEquivAt ℝ x0 hx0
  have h := contDiffOn_triv x0 hσ (fun a ha => by rw [hb a ha]; exact hx0)
  refine (L.symm.contDiff.comp_contDiffOn h).congr fun a ha => ?_
  have key : ∀ t : I.TX, t.proj = x0 → (t.snd : I.V) = L.symm (e t).2 := by
    rintro ⟨x, v⟩ hx
    change x = x0 at hx
    subst x
    exact (L.symm_apply_apply v).symm
  exact key (σ a) (hb a ha)

/-- A smooth fibre vector over a fixed point is a smooth tangent vector. -/
theorem contMDiffOn_mk_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (x0 : I.X) {w : E → I.V} (hw : ContDiffOn ℝ ∞ w S) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,I.V).tangent ∞ (fun a => (⟨x0, w a⟩ : I.TX)) S := by
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) x0
  have hx0 : x0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x0
  let L : I.V ≃L[ℝ] I.V := e.continuousLinearEquivAt ℝ x0 hx0
  have h1 : ContDiffOn ℝ ∞ (fun a => L (w a)) S := L.contDiff.comp_contDiffOn hw
  have h2 : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞ (fun a => (x0, L (w a))) S :=
    contMDiffOn_const.prod_mk h1.contMDiffOn
  have h3 := (e.contMDiffOn_symm (IB := 𝓘(ℝ,I.V)) (n := ∞)).comp h2
    (fun a _ => by rw [mem_preimage, e.mem_target]; exact hx0)
  refine h3.congr fun a _ => ?_
  have hmem : (⟨x0, w a⟩ : I.TX) ∈ e.source := e.mem_source.2 hx0
  have he : e (⟨x0, w a⟩ : I.TX) = (x0, L (w a)) := by
    refine Prod.ext (e.coe_fst hmem) ?_
    rfl
  change (⟨x0, w a⟩ : I.TX) = e.toPartialHomeomorph.symm (x0, L (w a))
  rw [← he]
  exact (e.toPartialHomeomorph.left_inv hmem).symm

/-- A smooth tangent vector over the node map has smooth frame coordinates. -/
theorem contDiffOn_frame_snd (hg : g.Good) (i : Fin g.c.m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsOpen S)
    {q : E → PlaneCoord} (hq : ContDiffOn ℝ ∞ q S) (hqm : MapsTo q S (disk 2))
    {s : E → I.TX} (hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,I.V).tangent ∞ s S)
    (hb : ∀ a ∈ S, (s a).proj = coreU g i (q a)) :
    ContDiffOn ℝ ∞ (fun a => g.frame i (q a) ((s a).snd)) S := by
  intro a0 ha0
  let x0 := coreU g i (q a0)
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V) : I.X → Type _) x0
  let W := S ∩ (fun a => coreU g i (q a)) ⁻¹' e.baseSet
  have hUq : ContinuousOn (fun a => coreU g i (q a)) S :=
    (contMDiffOn_coreU hg i).continuousOn.comp hq.continuousOn hqm
  have hW : IsOpen W := hUq.isOpen_inter_preimage hS e.open_baseSet
  have hx0 : x0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x0
  have ha0W : a0 ∈ W := ⟨ha0, hx0⟩
  have hsecσ : ∀ c : I.R,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,I.V).tangent ∞ (fun a => sec g i (q a, c)) W := fun c => by
    have hp : ContDiffOn ℝ ∞ (fun a => (q a, c)) W :=
      (hq.mono inter_subset_left).prod contDiffOn_const
    exact (contMDiffOn_sec hg i).comp hp.contMDiffOn (fun a ha => ⟨hqm ha.1, mem_univ _⟩)
  let M : E → I.R →L[ℝ] I.V := fun a =>
    (e.continuousLinearMapAt ℝ (coreU g i (q a)) : I.V →L[ℝ] I.V).comp
      (LinearMap.toContinuousLinearMap (g.frame i (q a)).symm.toLinearMap)
  have hMa : ∀ a ∈ W, ∀ c, M a c = (e (sec g i (q a, c))).2 := fun a ha c => by
    change e.linearMapAt ℝ (coreU g i (q a)) ((g.frame i (q a)).symm c) = _
    rw [e.coe_linearMapAt_of_mem ha.2]
    rfl
  have hM : ContDiffOn ℝ ∞ M W := contDiffOn_clm_apply.mpr fun c =>
    (contDiffOn_triv x0 (hsecσ c) (fun a ha => ha.2)).congr fun a ha => hMa a ha c
  let Q : ∀ a ∈ W, I.R ≃L[ℝ] I.V := fun a ha =>
    (LinearEquiv.toContinuousLinearEquiv (g.frame i (q a)).symm).trans
      (e.continuousLinearEquivAt ℝ (coreU g i (q a)) ha.2 : I.V ≃L[ℝ] I.V)
  have hQ : ∀ a (ha : a ∈ W), (Q a ha : I.R →L[ℝ] I.V) = M a := fun a ha => by
    ext c
    rw [hMa a ha c]
    rfl
  have hfin : ContDiffOn ℝ ∞ (fun a => (M a).inverse ((e (s a)).2)) W := by
    intro a ha
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (M a) := by
      rw [← hQ a ha]; exact contDiffAt_map_inverse (Q a ha)
    refine (hinv.comp_contDiffWithinAt a (hM a ha)).clm_apply ?_
    exact contDiffOn_triv x0 (hs.mono inter_subset_left)
      (fun a ha => by rw [hb a ha.1]; exact ha.2) a ha
  have heq : ∀ a ∈ W, g.frame i (q a) ((s a).snd) = (M a).inverse ((e (s a)).2) := fun a ha => by
    have h1 : (e (s a)).2 = M a (g.frame i (q a) ((s a).snd)) := by
      rw [hMa a ha]
      have key : ∀ t : I.TX, t.proj = coreU g i (q a) →
          sec g i (q a, g.frame i (q a) t.snd) = t := by
        rintro ⟨x, v⟩ hx
        change x = coreU g i (q a) at hx
        subst x
        simp only [sec, LinearEquiv.symm_apply_apply]
      rw [key (s a) (hb a ha.1)]
    rw [h1, ← hQ a ha, ContinuousLinearMap.inverse_equiv]
    exact ((Q a ha).symm_apply_apply _).symm
  exact (((hfin.congr heq).contDiffAt (hW.mem_nhds ha0W))).contDiffWithinAt

/-- Derivative of the exponential in the frame of a core disk. -/
def coreDN (g : G I) (i : Fin g.c.m) (t a : PlaneCoord × I.R) : I.V :=
  mfderiv 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V) (coreN g i) t a

/-- The derivative of the exponential, transported back to the node map. -/
def coreP (g : G I) (i : Fin g.c.m) (t a : PlaneCoord × I.R) : I.R :=
  g.frame i t.1 (g.tube.pt (coreN g i t) (coreU g i t.1) (coreDN g i t a))

theorem target_coreN (hg : g.Good) (i : Fin g.c.m) {t : PlaneCoord × I.R} (ht : t ∈ coreO g i) :
    (coreU g i t.1, coreN g i t) ∈ g.tube.target ∧
      (coreN g i t, coreU g i t.1) ∈ g.tube.target := by
  have h : (coreU g i t.1, coreN g i t) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.1 (sec g i t) ht.2).1
  exact ⟨h, (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h).1⟩

theorem mdifferentiableAt_coreN (hg : g.Good) (i : Fin g.c.m) {t : PlaneCoord × I.R}
    (ht : t ∈ coreO g i) :
    MDifferentiableAt 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V) (coreN g i) t :=
  ((contMDiffOn_coreN hg i).contMDiffAt ((isOpen_coreO hg i).mem_nhds ht)).mdifferentiableAt
    (by simp)

set_option maxHeartbeats 1000000 in
theorem contDiffOn_coreP (hg : g.Good) (i : Fin g.c.m) :
    ContDiffOn ℝ ∞
      (fun y : (PlaneCoord × I.R) × (PlaneCoord × I.R) => coreP g i y.1 y.2)
      (coreO g i ×ˢ univ) := by
  set S : Set ((PlaneCoord × I.R) × (PlaneCoord × I.R)) := coreO g i ×ˢ univ with hSdef
  have hS : IsOpen S := (isOpen_coreO hg i).prod isOpen_univ
  let m : (PlaneCoord × I.R) × (PlaneCoord × I.R) →
      TangentBundle 𝓘(ℝ,PlaneCoord × I.R) (PlaneCoord × I.R) := fun y => ⟨y.1, y.2⟩
  have hm : ContMDiff 𝓘(ℝ,(PlaneCoord × I.R) × (PlaneCoord × I.R))
      𝓘(ℝ,PlaneCoord × I.R).tangent ∞ m :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,PlaneCoord × I.R))).comp
      ((contDiff_fst.contMDiff).prod_mk_space (contDiff_snd.contMDiff))
  have hF := (contMDiffOn_coreN hg i).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) (isOpen_coreO hg i).uniqueMDiffOn
  have hmS : MapsTo m S (TotalSpace.proj ⁻¹' coreO g i) := fun y hy => hy.1
  have hFm := hF.comp (hm.contMDiffOn (s := S)) hmS
  have hs1 : ContMDiffOn 𝓘(ℝ,(PlaneCoord × I.R) × (PlaneCoord × I.R)) 𝓘(ℝ,I.V).tangent ∞
      (fun y => (⟨coreN g i y.1, coreDN g i y.1 y.2⟩ : I.TX)) S := by
    refine hFm.congr fun y hy => ?_
    exact (tangentMapWithin_of_isOpen (isOpen_coreO hg i) hy.1
      (mdifferentiableAt_coreN hg i hy.1) _).symm
  have hfst : MapsTo (fun y : (PlaneCoord × I.R) × (PlaneCoord × I.R) => y.1.1) S (disk 2) :=
    fun y hy => hy.1.1.1
  have hU : ContMDiffOn 𝓘(ℝ,(PlaneCoord × I.R) × (PlaneCoord × I.R)) 𝓘(ℝ,I.V) ∞
      (fun y => coreU g i y.1.1) S :=
    (contMDiffOn_coreU hg i).comp
      (contDiff_fst.comp contDiff_fst).contMDiff.contMDiffOn hfst
  have hpt := hg.2.2.2.1.2.2.2.2.1
  have hs2 := hpt.comp (hs1.prod_mk hU) (fun y hy => (target_coreN hg i hy.1).2)
  exact contDiffOn_frame_snd hg i hS (contDiff_fst.comp contDiff_fst).contDiffOn hfst hs2
    (fun _ _ => rfl)

/-- The complex structure at the node map, in the frame of a core disk. -/
def coreJ (g : G I) (i : Fin g.c.m) (z : PlaneCoord) (c : I.R) : I.R :=
  g.frame i z (I.J.ac.endo (coreU g i z) ((g.frame i z).symm c))

set_option maxHeartbeats 1000000 in
theorem contDiffOn_coreJ (hg : g.Good) (i : Fin g.c.m) (c : I.R) :
    ContDiffOn ℝ ∞ (fun z => coreJ g i z c) (disk 2) := by
  intro z0 hz0
  set x0 : I.X := coreU g i z0 with hx0
  set S : Set PlaneCoord := disk 2 ∩ coreU g i ⁻¹' {y | (x0, y) ∈ g.tube.target} with hSdef
  have hS : IsOpen S := by
    refine (contMDiffOn_coreU hg i).continuousOn.isOpen_inter_preimage (isOpen_disk 2) ?_
    exact hg.2.2.2.1.2.1.preimage (continuous_const.prod_mk continuous_id)
  have hdiag : (x0, x0) ∈ g.tube.target := by
    have h := hg.2.2.2.1.2.2.2.2.2.1 x0
    have h2 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨x0, 0⟩ h.1).1
    rwa [h.2.1] at h2
  have hz0S : z0 ∈ S := ⟨hz0, hdiag⟩
  have hpt := hg.2.2.2.1.2.2.2.2.1
  have hs : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V).tangent ∞ (fun z => sec g i (z, c)) S := by
    have hp : ContDiff ℝ ∞ (fun z : PlaneCoord => (z, c)) := contDiff_id.prod contDiff_const
    exact (contMDiffOn_sec hg i).comp hp.contMDiff.contMDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)
  have h1 := hpt.comp (hs.prod_mk (contMDiffOn_const (c := x0)))
    (fun z hz => (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hz.2).1)
  have h2 := contDiffOn_snd_const x0 h1 (fun _ _ => rfl)
  let Jx : I.V →L[ℝ] I.V := I.J.ac.endo x0
  have h3 : ContDiffOn ℝ ∞ (fun z => Jx
      (g.tube.pt (coreU g i z) x0 ((g.frame i z).symm c))) S :=
    Jx.contDiff.comp_contDiffOn h2
  have h4 := contMDiffOn_mk_const x0 h3
  have hU : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) ∞ (coreU g i) S :=
    (contMDiffOn_coreU hg i).mono inter_subset_left
  have h5 := hpt.comp (h4.prod_mk hU) (fun z hz => hz.2)
  have h6 := contDiffOn_frame_snd hg i hS (q := id) contDiffOn_id (fun z hz => hz.1) h5
    (fun _ _ => rfl)
  have h7 : ContDiffOn ℝ ∞ (fun z => coreJ g i z c) S := by
    refine h6.congr fun z hz => ?_
    have hsym := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hz.2).1
    have hinv := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hsym).2.2.2 ((g.frame i z).symm c)).1
    have hJ := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hz.2).2.2.2
      (g.tube.pt (coreU g i z) x0 ((g.frame i z).symm c))).2
    change g.frame i z (I.J.ac.endo (coreU g i z) ((g.frame i z).symm c)) =
      g.frame i z (g.tube.pt x0 (coreU g i z) (I.J.ac.endo x0
        (g.tube.pt (coreU g i z) x0 ((g.frame i z).symm c))))
    rw [hJ, hinv]
  exact (h7.contDiffAt (hS.mem_nhds hz0S)).contDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

end
