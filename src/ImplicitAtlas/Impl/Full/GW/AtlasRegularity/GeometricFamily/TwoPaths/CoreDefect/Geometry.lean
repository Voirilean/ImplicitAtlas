import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths

/-!
# Core-disk geometry for the composite defect (Pardon B.7.7)

The pulled back complex structure of the fibre in the fixed plane coordinates of a
core disk depends smoothly on the parameter and on the point, and the chart
`patch p i` has a differentiable local inverse.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

variable {I : Context} {g : G I}

/-- Parameters times the open plane disk of radius two. -/
def coreDomain (g : G I) : Set (g.D.P × PlaneCoord) := g.D.Ω ×ˢ disk 2

theorem isOpen_disk (r : ℝ) : IsOpen (disk r) := Metric.isOpen_ball

theorem isOpen_omega (hg : g.Good) : IsOpen g.D.Ω := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hg.1
  exact h

theorem zero_mem_omega (hg : g.Good) : (0 : g.D.P) ∈ g.D.Ω := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hg.1
  exact h

theorem six_le_k (hg : g.Good) : 6 ≤ g.D.k := by
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hg.1
  exact h

theorem leftInvOn_base (hg : g.Good) : LeftInvOn g.D.inv g.D.base g.D.Ω := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hg.1
  exact h

theorem isOpen_coreDomain (hg : g.Good) : IsOpen (coreDomain g) :=
  (isOpen_omega hg).prod (isOpen_disk 2)

/-- Derivative of the fibre chart on a core disk. -/
def dpatch (g : G I) (p : g.D.P) (i : Fin g.c.m) (z : PlaneCoord) : PlaneCoord →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch p i) z

/-- The complex structure of the fibre pulled back to the plane. -/
def pullJ (g : G I) (p : g.D.P) (i : Fin g.c.m) (z : PlaneCoord) : PlaneCoord →L[ℝ] PlaneCoord :=
  (dpatch g p i z).inverse.comp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (dpatch g p i z))

theorem patch_contMDiffOn (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ (g.c.patch p i) (disk 2) :=
  ((hg.2.1.2 p hp).2.2.2.1 i).1

theorem patch_mdifferentiableAt (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch p i) z :=
  ((patch_contMDiffOn hg hp i).contMDiffAt ((isOpen_disk 2).mem_nhds hz)).mdifferentiableAt
    (by simp)

theorem pos_mem_reg (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) : (g.c.pos p i z).val ∈ g.D.reg :=
  (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1

theorem dpatch_bijective (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) : Function.Bijective (dpatch g p i z) :=
  (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).2

theorem dpatch_pullJ (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) (w : PlaneCoord) :
    dpatch g p i z (pullJ g p i z w) = Complex.I * dpatch g p i z w := by
  have hb := dpatch_bijective hg hp i hz
  let e : PlaneCoord ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (dpatch g p i z).toLinearMap hb).toContinuousLinearEquiv
  have he : dpatch g p i z = (e : PlaneCoord →L[ℝ] ℂ) := by
    ext1 v
    rfl
  unfold pullJ
  rw [he, ContinuousLinearMap.inverse_equiv]
  simp

theorem fromDisk_contMDiffOn (hg : g.Good) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞
      (g.c.fromDisk i) (coreDomain g) :=
  (hg.2.1.1 i).2.2.1

theorem coord_contMDiffOn (hg : g.Good) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) 𝓘(ℝ,g.D.P × PlaneCoord) ∞
      (g.c.coord i) (g.c.fromDisk i '' coreDomain g) :=
  (hg.2.1.1 i).2.2.2

theorem isOpen_image_fromDisk (hg : g.Good) (i : Fin g.c.m) :
    IsOpen (g.c.fromDisk i '' coreDomain g) :=
  (hg.2.1.1 i).1

theorem leftInvOn_coord (hg : g.Good) (i : Fin g.c.m) :
    LeftInvOn (g.c.coord i) (g.c.fromDisk i) (coreDomain g) :=
  (hg.2.1.1 i).2.1

theorem fromDisk_mdifferentiableAt (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    MDifferentiableAt 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
      (g.c.fromDisk i) (p, z) :=
  ((fromDisk_contMDiffOn hg i).contMDiffAt
    ((isOpen_coreDomain hg).mem_nhds (show (p, z) ∈ coreDomain g from ⟨hp, hz⟩))).mdifferentiableAt
    (by simp)

theorem valNorm_contMDiff (p : g.D.P) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞
      (fun q : g.D.Riem p => ((g.D.norm p).ν q).val) :=
  (g.D.norm p).smooth

/-- The plane derivative of the disk chart is the normalization derivative after `dpatch`. -/
theorem mfderiv_fromDisk_snd (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) (w : PlaneCoord) :
    mfderiv 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
        (g.c.fromDisk i) (p, z) ((0, w) : g.D.P × PlaneCoord) =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
        (fun q : g.D.Riem p => ((g.D.norm p).ν q).val) (g.c.patch p i z) (dpatch g p i z w) := by
  have hincl : HasMFDerivAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,g.D.P × PlaneCoord)
      (fun y : PlaneCoord => (p, y)) z (ContinuousLinearMap.inr ℝ g.D.P PlaneCoord) := by
    exact (hasFDerivAt_prod_mk_right p z).hasMFDerivAt
  have h1 := (fromDisk_mdifferentiableAt hg hp i hz).hasMFDerivAt.comp z hincl
  have h2 : HasMFDerivAt 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
      (fun q : g.D.Riem p => ((g.D.norm p).ν q).val) (g.c.patch p i z)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
        (fun q : g.D.Riem p => ((g.D.norm p).ν q).val) (g.c.patch p i z)) :=
    ((valNorm_contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := h2.comp z (patch_mdifferentiableAt hg hp i hz).hasMFDerivAt
  have h := hasMFDerivAt_unique h1 h3
  exact DFunLike.congr_fun h w

theorem mfderiv_fromDisk_mem_vertical (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) (w : PlaneCoord) :
    mfderiv 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
        (g.c.fromDisk i) (p, z) ((0, w) : g.D.P × PlaneCoord) ∈
      g.D.S.P.F.vertical 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
        𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) (g.c.fromDisk i (p, z)) := by
  rw [mfderiv_fromDisk_snd hg hp i hz w]
  exact (g.D.norm p).vertical (g.c.patch p i z) (dpatch g p i z w)

theorem tangentMapWithin_of_isOpen {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {IA : ModelWithCorners ℝ E H} {IB : ModelWithCorners ℝ F H'} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} {U : Set M}
    (hU : IsOpen U) {x : M} (hx : x ∈ U) (hf : MDifferentiableAt IA IB f x)
    (v : TangentSpace IA x) :
    tangentMapWithin IA IB f U ⟨x, v⟩ = ⟨f x, mfderiv IA IB f x v⟩ :=
  tangentMapWithin_eq_tangentMap (p := ⟨x, v⟩) (hU.uniqueMDiffOn x hx) hf

theorem contMDiff_model_section {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : F) :
    ContMDiff 𝓘(ℝ,E × F) 𝓘(ℝ,E × F).tangent ∞
      (fun t : E × F => (⟨t, ((0, w) : E × F)⟩ : TangentBundle 𝓘(ℝ,E × F) (E × F))) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,E × F))).comp
    (contMDiff_id.prod_mk_space contMDiff_const)

set_option maxHeartbeats 1000000 in
theorem contDiffOn_pullJ_apply (hg : g.Good) (i : Fin g.c.m) (w : PlaneCoord) :
    ContDiffOn ℝ ∞ (fun t : g.D.P × PlaneCoord => pullJ g t.1 i t.2 w) (coreDomain g) := by
  letI := g.D.S.P.geom.total
  obtain ⟨gj, hgj, hgjv⟩ := g.D.S.P.geom.smooth_j
  have hU := isOpen_coreDomain hg
  let s : g.D.P × PlaneCoord → TangentBundle 𝓘(ℝ,g.D.P × PlaneCoord) (g.D.P × PlaneCoord) :=
    fun t => ⟨t, ((0, w) : g.D.P × PlaneCoord)⟩
  have hs : ContMDiff 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,g.D.P × PlaneCoord).tangent ∞ s :=
    contMDiff_model_section w
  have hF := (fromDisk_contMDiffOn hg i).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) hU.uniqueMDiffOn
  have hFs := hF.comp (hs.contMDiffOn (s := coreDomain g)) (fun t ht => ht)
  have hFsval : ∀ t ∈ coreDomain g,
      tangentMapWithin 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
          (g.c.fromDisk i) (coreDomain g) (s t) =
        ⟨g.c.fromDisk i t, mfderiv 𝓘(ℝ,g.D.P × PlaneCoord)
          𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) (g.c.fromDisk i) t
          ((0, w) : g.D.P × PlaneCoord)⟩ := by
    intro t ht
    exact tangentMapWithin_of_isOpen hU ht (fromDisk_mdifferentiableAt hg ht.1 i ht.2) _
  have hG := hgj.comp hFs (fun t ht => by
    rw [mem_preimage, Function.comp_apply, hFsval t ht]
    exact ⟨pos_mem_reg hg ht.1 i ht.2, mfderiv_fromDisk_mem_vertical hg ht.1 i ht.2 w⟩)
  have hGval : ∀ t ∈ coreDomain g,
      gj (tangentMapWithin 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
          (g.c.fromDisk i) (coreDomain g) (s t)) =
        ⟨g.c.fromDisk i t, mfderiv 𝓘(ℝ,g.D.P × PlaneCoord)
          𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) (g.c.fromDisk i) t
          ((0, pullJ g t.1 i t.2 w) : g.D.P × PlaneCoord)⟩ := by
    intro t ht
    obtain ⟨p, z⟩ := t
    have hp : p ∈ g.D.Ω := ht.1
    have hz : z ∈ disk 2 := ht.2
    rw [hFsval _ ht]
    have hreg := pos_mem_reg hg hp i hz
    have hv := mfderiv_fromDisk_mem_vertical hg hp i hz w
    refine (hgjv (g.c.fromDisk i (p, z)) hreg ⟨_, hv⟩).trans ?_
    congr 1
    have hdν : (⟨_, hv⟩ : g.D.S.P.F.vertical 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
          𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) (g.c.fromDisk i (p, z))) =
        (g.D.norm p).dν (g.c.patch p i z) (dpatch g p i z w) :=
      Subtype.ext (mfderiv_fromDisk_snd hg hp i hz w)
    rw [hdν]
    have hc := g.D.S.P.geom.compatible (g.D.base p) (g.c.patch p i z) hreg (dpatch g p i z w)
    refine (congrArg Subtype.val hc).trans ?_
    change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
        (fun q : g.D.Riem p => ((g.D.norm p).ν q).val) (g.c.patch p i z)
        (Complex.I * dpatch g p i z w) = _
    rw [← dpatch_pullJ hg hp i hz w, ← mfderiv_fromDisk_snd hg hp i hz]
  have hC := (coord_contMDiffOn hg i).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) (isOpen_image_fromDisk hg i).uniqueMDiffOn
  have hCG := hC.comp hG (fun t ht => by
    rw [mem_preimage, Function.comp_apply, Function.comp_apply, hGval t ht]
    exact ⟨t, ht, rfl⟩)
  have hsnd := (contMDiff_snd_tangentBundle_modelSpace (g.D.P × PlaneCoord)
    𝓘(ℝ,g.D.P × PlaneCoord) (n := (⊤ : ℕ∞))).comp_contMDiffOn hCG
  have hres := (contMDiffOn_iff_contDiffOn.mp hsnd).snd
  refine hres.congr fun t ht => ?_
  simp only [Function.comp_apply]
  rw [hGval t ht]
  have hmem : g.c.fromDisk i t ∈ g.c.fromDisk i '' coreDomain g := ⟨t, ht, rfl⟩
  have hopen := isOpen_image_fromDisk hg i
  have hCd : MDifferentiableAt 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) 𝓘(ℝ,g.D.P × PlaneCoord)
      (g.c.coord i) (g.c.fromDisk i t) :=
    ((coord_contMDiffOn hg i).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hFd := fromDisk_mdifferentiableAt hg ht.1 i ht.2
  have hid : (g.c.coord i ∘ g.c.fromDisk i) =ᶠ[𝓝 t] id :=
    eventually_of_mem (hU.mem_nhds ht) fun u hu => leftInvOn_coord hg i hu
  have hd := (hCd.hasMFDerivAt.comp t hFd.hasMFDerivAt).congr_of_eventuallyEq hid.symm
  have hd' := hasMFDerivAt_unique hd (hasMFDerivAt_id (I := 𝓘(ℝ,g.D.P × PlaneCoord)) t)
  have happ := DFunLike.congr_fun hd' ((0, pullJ g t.1 i t.2 w) : g.D.P × PlaneCoord)
  rw [tangentMapWithin_of_isOpen hopen hmem hCd]
  exact (congrArg Prod.snd happ).symm

theorem contDiffOn_pullJ (hg : g.Good) (i : Fin g.c.m) :
    ContDiffOn ℝ ∞ (fun t : g.D.P × PlaneCoord => pullJ g t.1 i t.2) (coreDomain g) :=
  contDiffOn_clm_apply.mpr fun w => contDiffOn_pullJ_apply hg i w

/-- The plane coordinate of a fibre point near a point of a core disk. -/
theorem exists_patch_inverse (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    ∃ ψ : g.D.Riem p → PlaneCoord,
      MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,PlaneCoord) ψ (g.c.patch p i z) ∧
      ψ (g.c.patch p i z) = z ∧
      ∀ᶠ x in 𝓝 (g.c.patch p i z), ψ x ∈ disk 2 ∧ g.c.patch p i (ψ x) = x := by
  let ν := fun q : g.D.Riem p => ((g.D.norm p).ν q).val
  let ψ : g.D.Riem p → PlaneCoord := fun x => (g.c.coord i (ν x)).2
  have hopen := isOpen_image_fromDisk hg i
  have hmem : ν (g.c.patch p i z) ∈ g.c.fromDisk i '' coreDomain g := ⟨(p, z), ⟨hp, hz⟩, rfl⟩
  have hνc : Continuous ν := (valNorm_contMDiff p).continuous
  have hcd : MDifferentiableAt 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) 𝓘(ℝ,g.D.P × PlaneCoord)
      (g.c.coord i) (ν (g.c.patch p i z)) :=
    ((coord_contMDiffOn hg i).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt (by simp)
  have hψ1 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,g.D.P × PlaneCoord)
      (fun x => g.c.coord i (ν x)) (g.c.patch p i z) :=
    hcd.comp (g.c.patch p i z) ((valNorm_contMDiff p).mdifferentiableAt (by simp))
  have hsnd : MDifferentiableAt 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,PlaneCoord)
      (Prod.snd : g.D.P × PlaneCoord → PlaneCoord) (g.c.coord i (ν (g.c.patch p i z))) :=
    differentiableAt_snd.mdifferentiableAt
  refine ⟨ψ, hsnd.comp (g.c.patch p i z) hψ1, ?_, ?_⟩
  · exact congrArg Prod.snd (leftInvOn_coord hg i (x := (p, z)) ⟨hp, hz⟩)
  · have hev : ∀ᶠ x in 𝓝 (g.c.patch p i z), ν x ∈ g.c.fromDisk i '' coreDomain g :=
      hνc.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
    filter_upwards [hev] with x hx
    obtain ⟨⟨p', z'⟩, ⟨hp', hz'⟩, hval⟩ := hx
    have hbase : g.D.base p' = g.D.base p := by
      have h1 := (g.c.pos p' i z').property
      have h2 := ((g.D.norm p).ν x).property
      exact h1.symm.trans ((congrArg g.D.S.P.F.proj hval).trans h2)
    have hpp : p' = p := by
      have hl := leftInvOn_base hg
      calc p' = g.D.inv (g.D.base p') := (hl hp').symm
        _ = g.D.inv (g.D.base p) := by rw [hbase]
        _ = p := hl hp
    subst p'
    have hψx : ψ x = z' := by
      have h := leftInvOn_coord hg i (x := (p, z')) ⟨hp, hz'⟩
      change (g.c.coord i (ν x)).2 = z'
      rw [← hval, h]
    refine ⟨hψx ▸ hz', ?_⟩
    rw [hψx]
    have hpos : g.c.pos p i z' = (g.D.norm p).ν x := Subtype.ext hval
    have hreg : (g.c.pos p i z').val ∈ g.D.reg := pos_mem_reg hg hp i hz'
    exact (g.D.norm p).unique_lift _ _ hreg hpos

/-- A map of the normalization is differentiable where its disk representative is. -/
theorem mdifferentiableAt_of_patch (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IN : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : g.D.Riem p → M}
    (hf : MDifferentiableAt 𝓘(ℝ,PlaneCoord) IN (f ∘ g.c.patch p i) z) :
    MDifferentiableAt 𝓘(ℝ,ℂ) IN f (g.c.patch p i z) ∧
      ∀ w, mfderiv 𝓘(ℝ,ℂ) IN f (g.c.patch p i z) (dpatch g p i z w) =
        mfderiv 𝓘(ℝ,PlaneCoord) IN (f ∘ g.c.patch p i) z w := by
  obtain ⟨ψ, hψd, hψz, hψ⟩ := exists_patch_inverse hg hp i hz
  have hcomp : MDifferentiableAt 𝓘(ℝ,ℂ) IN ((f ∘ g.c.patch p i) ∘ ψ) (g.c.patch p i z) := by
    refine MDifferentiableAt.comp (g.c.patch p i z) ?_ hψd
    rwa [hψz]
  have hev : f =ᶠ[𝓝 (g.c.patch p i z)] (f ∘ g.c.patch p i) ∘ ψ := by
    filter_upwards [hψ] with x hx
    simp only [Function.comp_apply, hx.2]
  have hfd : MDifferentiableAt 𝓘(ℝ,ℂ) IN f (g.c.patch p i z) :=
    hcomp.congr_of_eventuallyEq hev
  refine ⟨hfd, fun w => ?_⟩
  have h := hfd.hasMFDerivAt.comp z (patch_mdifferentiableAt hg hp i hz).hasMFDerivAt
  have h' := hasMFDerivAt_unique h hf.hasMFDerivAt
  exact DFunLike.congr_fun h' w

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

end
