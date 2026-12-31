import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Points

/-!
# The linearized residual on a core disk (Pardon B.7.7)

The frame coordinates of `D_p ζ` consist of a first order operator in the core
field which does not involve the gluing parameter, the fibre complex structure,
and the derivative of the obstruction perturbation.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

attribute [local instance] vfin xmfd

variable {I : Context} {g : G I}

/-- The derivative of the transported exponential in the field slot. -/
def coreA (g : G I) (i : Fin g.c.m) (z a : PlaneCoord) (c : I.R) : I.R :=
  fderiv ℝ (fun c' => coreP g i (z, c') (a, 0)) 0 c

/-- The linearized derivative `du` of a core field. -/
def coreL (g : G I) (i : Fin g.c.m) (z : PlaneCoord) (V : PlaneCoord → I.R) (a : PlaneCoord) :
    I.R :=
  coreA g i z a (V z) + coreP g i (z, 0) (0, fderiv ℝ V z a)

/-- The derivative of the obstruction perturbation. -/
def coreLam (g : G I) (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (i : Fin g.c.m)
    (p : g.D.P) (z v : PlaneCoord) (e : g.D.S.E) (c : I.R) (dy : Fin I.r → PlaneCoord) : I.R :=
  ∑ k, ((Module.finBasis ℝ g.D.S.E).repr e k •
      lamK g (Module.finBasis ℝ g.D.S.E k) i l (((p, z), (v, zs)), 0) +
    (Module.finBasis ℝ g.D.S.E).repr g.D.S.center.param k •
      fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (((p, z), (v, zs)), 0)
        (((0, 0), (0, dy)), c))

theorem coreP_add (g : G I) (i : Fin g.c.m) (t a b : PlaneCoord × I.R) :
    coreP g i t (a + b) = coreP g i t a + coreP g i t b := by
  unfold coreP coreDN
  rw [map_add, map_add, map_add]

theorem coreP_smul (g : G I) (i : Fin g.c.m) (t : PlaneCoord × I.R) (r : ℝ)
    (a : PlaneCoord × I.R) : coreP g i t (r • a) = r • coreP g i t a := by
  unfold coreP coreDN
  rw [map_smul, map_smul, map_smul]

theorem coreP_split (g : G I) (i : Fin g.c.m) (t : PlaneCoord × I.R) (a : PlaneCoord)
    (r : ℝ) (b : I.R) : coreP g i t (a, r • b) = coreP g i t (a, 0) + r • coreP g i t (0, b) := by
  have h : ((a, r • b) : PlaneCoord × I.R) = (a, 0) + r • (0, b) := by
    simp
  rw [h, coreP_add, coreP_smul]

theorem differentiableAt_coreP_field (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord}
    (hz : z ∈ disk 2) (a : PlaneCoord × I.R) :
    DifferentiableAt ℝ (fun c : I.R => coreP g i (z, c) a) 0 := by
  have hmem : (((z, 0), a) : (PlaneCoord × I.R) × (PlaneCoord × I.R)) ∈ coreO g i ×ˢ univ :=
    ⟨mem_coreO_zero hg i hz, mem_univ _⟩
  have h : DifferentiableAt ℝ
      (fun y : (PlaneCoord × I.R) × (PlaneCoord × I.R) => coreP g i y.1 y.2) ((z, 0), a) :=
    ((contDiffOn_coreP hg i).contDiffAt
      (((isOpen_coreO hg i).prod isOpen_univ).mem_nhds hmem)).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ
      (fun c : I.R => (((z, c), a) : (PlaneCoord × I.R) × (PlaneCoord × I.R))) 0 :=
    ((differentiableAt_const z).prod differentiableAt_id).prod (differentiableAt_const a)
  exact DifferentiableAt.comp (g := fun y : (PlaneCoord × I.R) × (PlaneCoord × I.R) =>
    coreP g i y.1 y.2) (0 : I.R) h hm

theorem coreA_add (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (a b : PlaneCoord) (c : I.R) : coreA g i z (a + b) c = coreA g i z a c + coreA g i z b c := by
  unfold coreA
  have h : (fun c' : I.R => coreP g i (z, c') (a + b, 0)) =
      fun c' => coreP g i (z, c') (a, 0) + coreP g i (z, c') (b, 0) := by
    funext c'
    rw [← coreP_add, Prod.mk_add_mk, add_zero]
  rw [h, fderiv_add (differentiableAt_coreP_field hg i hz _)
    (differentiableAt_coreP_field hg i hz _)]
  rfl

theorem coreA_smul (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (r : ℝ) (a : PlaneCoord) (c : I.R) : coreA g i z (r • a) c = r • coreA g i z a c := by
  unfold coreA
  have h : (fun c' : I.R => coreP g i (z, c') (r • a, 0)) =
      fun c' => r • coreP g i (z, c') (a, 0) := by
    funext c'
    rw [← coreP_smul, Prod.smul_mk, smul_zero]
  rw [h, fderiv_const_smul (differentiableAt_coreP_field hg i hz _)]
  rfl

theorem coreL_add (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (V : PlaneCoord → I.R) (a b : PlaneCoord) :
    coreL g i z V (a + b) = coreL g i z V a + coreL g i z V b := by
  unfold coreL
  have h : ((0, fderiv ℝ V z (a + b)) : PlaneCoord × I.R) =
      (0, fderiv ℝ V z a) + (0, fderiv ℝ V z b) := by
    rw [Prod.mk_add_mk, add_zero, map_add]
  rw [h, coreP_add, coreA_add hg i hz]
  abel

theorem coreL_smul (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (V : PlaneCoord → I.R) (r : ℝ) (a : PlaneCoord) :
    coreL g i z V (r • a) = r • coreL g i z V a := by
  unfold coreL
  have h : ((0, fderiv ℝ V z (r • a)) : PlaneCoord × I.R) = r • (0, fderiv ℝ V z a) := by
    rw [Prod.smul_mk, smul_zero, map_smul]
  rw [h, coreP_smul, coreA_smul hg i hz, smul_add]

theorem coreL_sub (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (V : PlaneCoord → I.R) (a b : PlaneCoord) :
    coreL g i z V (a - b) = coreL g i z V a - coreL g i z V b := by
  rw [eq_sub_iff_add_eq, ← coreL_add hg i hz, sub_add_cancel]

/-- The fibre complex structure in frame coordinates. -/
def coreJL (g : G I) (i : Fin g.c.m) (z : PlaneCoord) : I.R →L[ℝ] I.R :=
  LinearMap.toContinuousLinearMap
    { toFun := coreJ g i z
      map_add' := fun a b => by
        show coreJ g i z (a + b) = coreJ g i z a + coreJ g i z b
        unfold coreJ
        rw [map_add, map_add]
        exact map_add _ _ _
      map_smul' := fun r a => by
        show coreJ g i z (r • a) = r • coreJ g i z a
        unfold coreJ
        rw [map_smul, map_smul]
        exact map_smul _ _ _ }

theorem coreJL_apply (g : G I) (i : Fin g.c.m) (z : PlaneCoord) (c : I.R) :
    coreJL g i z c = coreJ g i z c := rfl

theorem coreJ_frame (g : G I) (i : Fin g.c.m) (z : PlaneCoord) (x : I.V) :
    coreJ g i z (g.frame i z x) = g.frame i z (I.J.ac.endo (coreU g i z) x) := by
  unfold coreJ
  rw [LinearEquiv.symm_apply_apply]

theorem coreJ_coreJ (g : G I) (i : Fin g.c.m) (z : PlaneCoord) (c : I.R) :
    coreJ g i z (coreJ g i z c) = -c := by
  have h : coreJ g i z (coreJ g i z c) =
      g.frame i z (I.J.ac.endo (coreU g i z) (I.J.ac.endo (coreU g i z) ((g.frame i z).symm c))) :=
    coreJ_frame g i z _
  rw [h, I.J.ac.sq]
  exact (map_neg (g.frame i z) _).trans (by rw [LinearEquiv.apply_symm_apply])

theorem coreN_pt_J (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} {c : I.R}
    (h : (z, c) ∈ coreO g i) (x : I.V) :
    g.frame i z (g.tube.pt (coreN g i (z, c)) (coreU g i z)
        (I.J.ac.endo (coreN g i (z, c)) x)) =
      coreJ g i z (g.frame i z (g.tube.pt (coreN g i (z, c)) (coreU g i z) x)) := by
  have ht := (target_coreN hg i h).2
  have e := ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht).2.2.2 x).2
  rw [coreJ_frame]
  exact congrArg (g.frame i z) e

set_option maxHeartbeats 2000000 in
theorem core_linearization (hg : g.Good) (w : W g) (l : Fin I.r → Fin g.c.m)
    (zs : Fin I.r → PlaneCoord) (hzs : ∀ j, zs j ∈ disk 2) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f 0).X} {ζ : (w.f p).X} (hcoeff : w.coeff p ζ = w.coeff 0 ξ)
    (hcore : ∀ i z, z ∈ disk 2 → g.coreField p (w.fld p ζ) i z = g.coreField 0 (w.fld 0 ξ) i z)
    (hres : ∀ᶠ s in 𝓝 (0:ℝ), w.ResidueAt p (s • ζ) ((w.f p).F (s • ζ)))
    (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) (v : PlaneCoord)
    (hder : HasDerivAt
      (fun s : ℝ => w.form p ((w.f p).F (s • ζ)) (g.c.patch p i z) (dpatch g p i z v))
      (w.form p ((w.f p).D ζ) (g.c.patch p i z) (dpatch g p i z v)) 0)
    (hV : DifferentiableAt ℝ (g.coreField 0 (w.fld 0 ξ) i) z)
    {y : Fin I.r → ℝ → PlaneCoord} {dy : Fin I.r → PlaneCoord}
    (hy0 : ∀ j, y j 0 = zs j) (hyd : ∀ j, HasDerivAt (y j) (dy j) 0)
    (hpts : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, (w.pts p (s • ζ) j).val = g.c.fromDisk (l j) (p, y j s)) :
    g.frame i z (w.form p ((w.f p).D ζ) (g.c.patch p i z) (dpatch g p i z v)) =
      (1/2 : ℝ) • (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) v +
          coreJ g i z (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) (pullJ g p i z v))) +
        coreLam g l zs i p z v (w.coeff 0 ξ) (g.coreField 0 (w.fld 0 ξ) i z) dy := by
  set V := g.coreField 0 (w.fld 0 ξ) i with hVdef
  set v' := pullJ g p i z v with hv'
  -- the explicit representative of the left hand side
  set H : ℝ → I.R := fun s =>
    (1/2 : ℝ) • ((coreP g i (z, s • V z) (v, 0) +
          s • coreP g i (z, s • V z) (0, fderiv ℝ V z v)) +
        coreJL g i z (coreP g i (z, s • V z) (v', 0) +
          s • coreP g i (z, s • V z) (0, fderiv ℝ V z v'))) +
      ∑ k, (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + s • w.coeff 0 ξ) k •
        lamK g (Module.finBasis ℝ g.D.S.E k) i l
          (((p, z), (v, fun j => y j s)), s • V z) with hH
  have hsm : Tendsto (fun s : ℝ => ((z, s • V z) : PlaneCoord × I.R)) (𝓝 0) (𝓝 (z, 0)) := by
    have h : Continuous (fun s : ℝ => ((z, s • V z) : PlaneCoord × I.R)) :=
      continuous_const.prod_mk (continuous_id.smul continuous_const)
    have h0 := h.tendsto 0
    simpa using h0
  have hO : ∀ᶠ s in 𝓝 (0:ℝ), ((z, s • V z) : PlaneCoord × I.R) ∈ coreO g i :=
    hsm.eventually ((isOpen_coreO hg i).mem_nhds (mem_coreO_zero hg i hz))
  have hyV : ∀ᶠ s in 𝓝 (0:ℝ), ∀ j, y j s ∈ disk 2 :=
    eventually_all.2 fun j => (hyd j).continuousAt.preimage_mem_nhds
      (by rw [hy0 j]; exact (isOpen_disk 2).mem_nhds (hzs j))
  have heq : (fun s : ℝ => g.frame i z
      (w.form p ((w.f p).F (s • ζ)) (g.c.patch p i z) (dpatch g p i z v))) =ᶠ[𝓝 0] H := by
    filter_upwards [hres, hO, hyV, hpts] with s hs hsO hsy hsp
    obtain ⟨hx, -, hform⟩ := hs
    have hq : ((g.D.norm p).ν (g.c.patch p i z)).val ∈ g.D.reg := pos_mem_reg hg hp i hz
    have h1 := hform (g.c.patch p i z) hq (dpatch g p i z v)
    have hcf : ∀ z' ∈ disk 2,
        (w.tuple p (s • ζ)).map ((g.D.norm p).ν (g.c.patch p i z')) = coreN g i (z', s • V z') :=
      fun z' hz' => tuple_map_pos hg w hp i hz' (hcore i z' hz') s
    have hu : g.u p ((g.D.norm p).ν (g.c.patch p i z)) = coreU g i z :=
      (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
    let f : g.D.Riem p → I.X := fun q => (w.tuple p (s • ζ)).map ((g.D.norm p).ν q)
    have hfp : f ∘ g.c.patch p i =ᶠ[𝓝 z] fun z' => coreN g i (z', s • V z') := by
      filter_upwards [(isOpen_disk 2).mem_nhds hz] with z' hz' using hcf z' hz'
    have hmk : HasFDerivAt (fun z' : PlaneCoord => ((z', s • V z') : PlaneCoord × I.R))
        ((ContinuousLinearMap.id ℝ PlaneCoord).prod (s • fderiv ℝ V z)) z :=
      (hasFDerivAt_id z).prod (hV.hasFDerivAt.const_smul s)
    have hNd := mdifferentiableAt_coreN hg i hsO
    have hcd : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V)
        (fun z' => coreN g i (z', s • V z')) z :=
      MDifferentiableAt.comp (g := coreN g i) z hNd
        hmk.differentiableAt.mdifferentiableAt
    have hfd : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (f ∘ g.c.patch p i) z :=
      hcd.congr_of_eventuallyEq hfp
    have hdu : ∀ a : PlaneCoord,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) f (g.c.patch p i z) (dpatch g p i z a) =
          coreDN g i (z, s • V z) (a, s • fderiv ℝ V z a) := by
      intro a
      rw [(mdifferentiableAt_of_patch hg hp i hz hfd).2 a, hfp.mfderiv_eq]
      have h := mfderiv_comp z (g := coreN g i) hNd
        (hmk.differentiableAt.mdifferentiableAt)
      rw [mfderiv_eq_fderiv, hmk.fderiv] at h
      exact DFunLike.congr_fun h a
    have hj : (g.D.norm p).surface.j (g.c.patch p i z) (dpatch g p i z v) =
        dpatch g p i z v' := by
      show Complex.I * dpatch g p i z v = _
      exact (dpatch_pullJ hg hp i hz v).symm
    have hN : (w.tuple p (s • ζ)).map ((g.D.norm p).ν (g.c.patch p i z)) =
        coreN g i (z, s • V z) := hcf z hz
    have htp : (fun j => (w.pts p (s • ζ) j).val) = labelPts g l p (fun j => y j s) := by
      funext j
      exact hsp j
    have ht : ∀ j, (w.pts p (s • ζ) j).val ∈ g.D.reg ∧
        g.D.S.P.F.proj (w.pts p (s • ζ) j).val = g.D.base p :=
      fun j => ⟨hx j, (w.pts p (s • ζ) j).property⟩
    have hθ : (w.tuple p (s • ζ)).param = g.D.S.center.param + s • w.coeff 0 ξ := by
      show g.D.S.center.param + w.coeff p (s • ζ) = _
      rw [map_smul, hcoeff]
    have hlam := frame_pt_pullback hg i l hp hz (y := fun j => y j s) hsy
      (w.tuple p (s • ζ)).param (fun j => (w.pts p (s • ζ) j).val) htp ht v (s • V z)
    rw [hθ] at hlam
    rw [h1]
    unfold AN.gwResidual AN.antilinearPart
    rw [hj, hu, hθ]
    change g.frame i z (g.tube.pt ((w.tuple p (s • ζ)).map
          ((g.D.norm p).ν (g.c.patch p i z))) (coreU g i z)
        ((1/2 : ℝ) • (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) f (g.c.patch p i z) (dpatch g p i z v) +
            I.J.ac.endo ((w.tuple p (s • ζ)).map ((g.D.norm p).ν (g.c.patch p i z)))
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) f (g.c.patch p i z) (dpatch g p i z v'))) +
          g.D.S.lam.pullback (g.D.S.center.param + s • w.coeff 0 ξ) (g.D.base p)
            (fun j => (w.pts p (s • ζ) j).val) ht (g.c.patch p i z)
            ((w.tuple p (s • ζ)).map ((g.D.norm p).ν (g.c.patch p i z)))
            (dpatch g p i z v))) = H s
    rw [hN, hdu v, hdu v', map_add, map_add, map_smul, map_smul, map_add, map_add,
      coreN_pt_J hg i hsO, hlam]
    have hP : ∀ a : PlaneCoord, g.frame i z (g.tube.pt (coreN g i (z, s • V z)) (coreU g i z)
        (coreDN g i (z, s • V z) (a, s • fderiv ℝ V z a))) =
        coreP g i (z, s • V z) (a, 0) + s • coreP g i (z, s • V z) (0, fderiv ℝ V z a) :=
      fun a => coreP_split g i (z, s • V z) a s (fderiv ℝ V z a)
    rw [hP v, hP v']
    rfl
  -- differentiate the representative
  have hcP : ∀ a : PlaneCoord × I.R,
      HasDerivAt (fun s : ℝ => coreP g i (z, s • V z) a)
        (fderiv ℝ (fun c : I.R => coreP g i (z, c) a) 0 (V z)) 0 := by
    intro a
    have h1 : HasDerivAt (fun s : ℝ => s • V z) (V z) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (V z)
    have h2 : HasFDerivAt (fun c : I.R => coreP g i (z, c) a)
        (fderiv ℝ (fun c : I.R => coreP g i (z, c) a) 0) ((0:ℝ) • V z) := by
      rw [zero_smul]
      exact (differentiableAt_coreP_field hg i hz a).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := fun c : I.R => coreP g i (z, c) a) (0:ℝ) h2 h1
  have hDu : ∀ a : PlaneCoord, HasDerivAt (fun s : ℝ => coreP g i (z, s • V z) (a, 0) +
      s • coreP g i (z, s • V z) (0, fderiv ℝ V z a)) (coreL g i z V a) 0 := by
    intro a
    have h1 := hcP (a, 0)
    have h2 := (hasDerivAt_id (0:ℝ)).smul (hcP (0, fderiv ℝ V z a))
    refine (h1.add h2).congr_deriv ?_
    simp only [id_eq, zero_smul, zero_add, one_smul]
    rfl
  have hXd : HasDerivAt (fun s : ℝ => (((p, z), (v, fun j => y j s)), s • V z))
      (((0, 0), (0, dy)), V z) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • V z) (V z) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (V z)
    have h2 : HasDerivAt (fun s : ℝ => fun j => y j s) dy 0 := hasDerivAt_pi.2 hyd
    have h3 := (hasDerivAt_const (0:ℝ) v).prod h2
    have h4 := (hasDerivAt_const (0:ℝ) ((p, z) : g.D.P × PlaneCoord)).prod h3
    exact h4.prod h1
  have hX0 : (((p, z), (v, fun j => y j 0)), (0:ℝ) • V z) =
      ((((p, z), (v, zs)), 0) : LamVar g × I.R) := by
    rw [zero_smul, show (fun j => y j 0) = zs from funext hy0]
  have hmem : ((((p, z), (v, zs)), 0) : LamVar g × I.R) ∈ lamS g i :=
    ⟨⟨hp, hz⟩, hzs, mem_coreO_zero hg i hz⟩
  have hK : ∀ k, HasDerivAt (fun s : ℝ => lamK g (Module.finBasis ℝ g.D.S.E k) i l
        (((p, z), (v, fun j => y j s)), s • V z))
      (fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (((p, z), (v, zs)), 0)
        (((0, 0), (0, dy)), V z)) 0 := by
    intro k
    have hd : HasFDerivAt (lamK g (Module.finBasis ℝ g.D.S.E k) i l)
        (fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (((p, z), (v, zs)), 0))
        (((p, z), (v, fun j => y j 0)), (0:ℝ) • V z) := by
      rw [hX0]
      exact (((contDiffOn_lamK hg _ i l).contDiffAt
        ((isOpen_lamS hg i).mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (l := lamK g (Module.finBasis ℝ g.D.S.E k) i l) (0:ℝ) hd hXd
  have hc : ∀ k, HasDerivAt (fun s : ℝ =>
        (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + s • w.coeff 0 ξ) k)
      ((Module.finBasis ℝ g.D.S.E).repr (w.coeff 0 ξ) k) 0 := by
    intro k
    have e : (fun s : ℝ =>
          (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + s • w.coeff 0 ξ) k) =
        fun s : ℝ => (Module.finBasis ℝ g.D.S.E).repr g.D.S.center.param k +
          s * (Module.finBasis ℝ g.D.S.E).repr (w.coeff 0 ξ) k := by
      funext s
      rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [e]
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const
      ((Module.finBasis ℝ g.D.S.E).repr (w.coeff 0 ξ) k)).const_add
        ((Module.finBasis ℝ g.D.S.E).repr g.D.S.center.param k))
  have hHd : HasDerivAt H ((1/2 : ℝ) • (coreL g i z V v + coreJL g i z (coreL g i z V v')) +
      coreLam g l zs i p z v (w.coeff 0 ξ) (V z) dy) 0 := by
    have h1 := hDu v
    have h2 := HasFDerivAt.comp_hasDerivAt (l := coreJL g i z) (0:ℝ)
      (coreJL g i z).hasFDerivAt (hDu v')
    have h3 := HasDerivAt.sum (u := Finset.univ) (fun k _ => (hc k).smul (hK k))
    refine (((h1.add h2).const_smul (1/2 : ℝ)).add h3).congr_deriv ?_
    unfold coreLam
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e0 : (((p, z), (v, fun j => y j 0)), (0:ℝ) • V z) =
        ((((p, z), (v, zs)), 0) : LamVar g × I.R) := hX0
    simp only [zero_smul, add_zero] at e0 ⊢
    rw [e0, add_comm]
  have hG : HasDerivAt (fun s : ℝ => g.frame i z
        (w.form p ((w.f p).F (s • ζ)) (g.c.patch p i z) (dpatch g p i z v)))
      (g.frame i z (w.form p ((w.f p).D ζ) (g.c.patch p i z) (dpatch g p i z v))) 0 := by
    let e : I.V →L[ℝ] I.R := LinearMap.toContinuousLinearMap (g.frame i z).toLinearMap
    exact HasFDerivAt.comp_hasDerivAt (l := e) (0:ℝ) e.hasFDerivAt hder
  exact hG.unique (hHd.congr_of_eventuallyEq heq)

/-- The core defect: the difference to the form `η` on the glued fibre. -/
theorem core_defect (hg : g.Good) (w : W g) (l : Fin I.r → Fin g.c.m)
    (zs : Fin I.r → PlaneCoord) {p : g.D.P} (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {z : PlaneCoord} (hz : z ∈ disk 2) (ξ : (w.f 0).X) (η : (w.f p).H)
    (hξ : (w.f 0).D ξ = w.back p η) (hret : w.Return p η)
    (hanti : ∀ a : ℂ, w.form p η (g.c.patch p i z) (Complex.I * a) =
      -I.J.ac.endo (coreU g i z) (w.form p η (g.c.patch p i z) a))
    (hlin : ∃ m : ℂ →ₗ[ℝ] I.V, w.form p η (g.c.patch p i z) = ⇑m)
    (v : PlaneCoord) (dy : Fin I.r → PlaneCoord) (Xp : I.R)
    (hXp : Xp = (1/2 : ℝ) • (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) v +
          coreJ g i z (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) (pullJ g p i z v))) +
        coreLam g l zs i p z v (w.coeff 0 ξ) (g.coreField 0 (w.fld 0 ξ) i z) dy)
    (hX0 : g.frame i z (w.form 0 ((w.f 0).D ξ) (g.c.patch 0 i z) (dpatch g 0 i z v)) =
        (1/2 : ℝ) • (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) v +
          coreJ g i z (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) (pullJ g 0 i z v))) +
        coreLam g l zs i 0 z v (w.coeff 0 ξ) (g.coreField 0 (w.fld 0 ξ) i z) dy) :
    Xp - g.frame i z (w.form p η (g.c.patch p i z) (dpatch g p i z v)) =
      (1/2 : ℝ) • coreJ g i z
          (coreL g i z (g.coreField 0 (w.fld 0 ξ) i) (pullJ g p i z v - pullJ g 0 i z v) -
            g.frame i z (w.form p η (g.c.patch p i z)
              (dpatch g p i z (pullJ g p i z v - pullJ g 0 i z v)))) +
        (coreLam g l zs i p z v (w.coeff 0 ξ) (g.coreField 0 (w.fld 0 ξ) i z) dy -
          coreLam g l zs i 0 z v (w.coeff 0 ξ) (g.coreField 0 (w.fld 0 ξ) i z) dy) := by
  set V := g.coreField 0 (w.fld 0 ξ) i with hVdef
  obtain ⟨m, hm⟩ := hlin
  set E : PlaneCoord → I.R := fun a =>
    g.frame i z (w.form p η (g.c.patch p i z) (dpatch g p i z a)) with hE
  have hEsub : ∀ a b, E (a - b) = E a - E b := by
    intro a b
    simp only [hE, hm, map_sub]
  have hEsmul : ∀ (r : ℝ) a, E (r • a) = r • E a := by
    intro r a
    simp only [hE, hm, map_smul]
  have hEJ : ∀ a, E (pullJ g p i z a) = -coreJ g i z (E a) := by
    intro a
    have h1 : E (pullJ g p i z a) = g.frame i z
        (-I.J.ac.endo (coreU g i z) (w.form p η (g.c.patch p i z) (dpatch g p i z a))) := by
      simp only [hE]
      rw [dpatch_pullJ hg hp i hz, hanti]
    rw [h1, map_neg]
    exact congrArg Neg.neg (coreJ_frame g i z _).symm
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := zero_mem_omega hg
  have hRet : g.frame i z (w.form 0 ((w.f 0).D ξ) (g.c.patch 0 i z) (dpatch g 0 i z v)) =
      E ((1/2 : ℝ) • (v - pullJ g p i z (pullJ g 0 i z v))) := by
    have h := hret.1 i z hz v (pullJ g 0 i z v) (dpatch_pullJ hg h0Ω i hz v)
    rw [hξ]
    refine (congrArg (g.frame i z) h).trans ?_
    simp only [hE]
    refine congrArg (fun a : ℂ => g.frame i z (w.form p η (g.c.patch p i z) a)) ?_
    change (dpatch g p i z v - Complex.I * dpatch g p i z (pullJ g 0 i z v)) / 2 =
      dpatch g p i z ((1/2 : ℝ) • (v - pullJ g p i z (pullJ g 0 i z v)))
    rw [← dpatch_pullJ hg hp i hz (pullJ g 0 i z v), ← map_sub, map_smul,
      Complex.real_smul]
    push_cast
    ring
  have hJJ : E ((1/2 : ℝ) • (v - pullJ g p i z (pullJ g 0 i z v))) =
      E v - (1/2 : ℝ) • coreJ g i z (E (pullJ g p i z v - pullJ g 0 i z v)) := by
    have h0 : pullJ g 0 i z v = pullJ g p i z v - (pullJ g p i z v - pullJ g 0 i z v) := by
      abel
    set Δ := pullJ g p i z v - pullJ g 0 i z v with hΔ
    rw [hEsmul, hEsub, hEJ, h0, hEsub, hEJ]
    have hJ : ∀ c, coreJ g i z c = coreJL g i z c := fun c => rfl
    have hJJ' := coreJ_coreJ g i z (E v)
    simp only [hJ] at hJJ' ⊢
    rw [map_sub, map_neg, hJJ']
    module
  have hX0' := hRet.symm.trans hX0
  rw [hJJ] at hX0'
  have hL : coreL g i z V (pullJ g p i z v - pullJ g 0 i z v) =
      coreL g i z V (pullJ g p i z v) - coreL g i z V (pullJ g 0 i z v) :=
    coreL_sub hg i hz V _ _
  have hJ : ∀ c, coreJ g i z c = coreJL g i z c := fun c => rfl
  have hEv : g.frame i z (w.form p η (g.c.patch p i z) (dpatch g p i z v)) = E v := rfl
  have hEΔ : g.frame i z (w.form p η (g.c.patch p i z)
      (dpatch g p i z (pullJ g p i z v - pullJ g 0 i z v))) =
      E (pullJ g p i z v - pullJ g 0 i z v) := rfl
  rw [hEv, hEΔ, hXp, hL]
  rw [sub_eq_iff_eq_add] at hX0'
  rw [hX0']
  simp only [hJ, map_sub]
  module

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
end
