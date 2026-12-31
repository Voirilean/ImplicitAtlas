import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Rot
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Smooth
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.TangentLift

/-!
# The residual on a core disk as one smooth function of finitely many local data

`coordF` is a smooth function of the chart point, the marked points, the obstruction
coefficient, and the value and derivative of the framed field. `coordF_raw` shows that
the residual read on a core disk is `coordF` of those data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open Set Topology Filter Bundle
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual

variable {I : Context} (g : G I)

/-- The base map read in the central core chart. -/
def base0 (i : Fin g.c.m) (z : PlaneCoord) : I.X := g.u 0 (g.c.pos 0 i z)

/-- The framed tangent vector over the base map. -/
def secAt (i : Fin g.c.m) (t : PlaneCoord × I.R) : I.TX :=
  ⟨base0 g i t.1, (g.frame i t.1).symm t.2⟩

/-- The local addition of a framed field value. -/
def expAt (i : Fin g.c.m) (t : PlaneCoord × I.R) : I.X :=
  g.tube.exp (base0 g i t.1) ((g.frame i t.1).symm t.2)

/-- The open set on which the local addition is smooth. -/
def expDom (i : Fin g.c.m) : Set (PlaneCoord × I.R) :=
  (disk 2 ×ˢ univ) ∩ secAt g i ⁻¹' g.tube.source

lemma secAt_smooth (hg : g.Good) (i : Fin g.c.m) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ (secAt g i) (disk 2 ×ˢ univ) :=
  hg.2.2.2.2.1.2.1 i

lemma base0_smooth (hg : g.Good) (i : Fin g.c.m) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (base0 g i) (disk 2) := by
  letI := I.J.ac.manifold
  have hinc : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) ∞
      (fun z : PlaneCoord => (z, (0 : I.R))) := (contDiff_id.prod contDiff_const).contMDiff
  have h := (secAt_smooth g hg i).comp hinc.contMDiffOn
    (fun z (hz : z ∈ disk 2) => ⟨hz, mem_univ _⟩)
  exact (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, I.V) : I.X → Type _)).comp_contMDiffOn h

lemma isOpen_expDom (hg : g.Good) (i : Fin g.c.m) : IsOpen (expDom g i) := by
  letI := I.J.ac.manifold
  exact (secAt_smooth g hg i).continuousOn.isOpen_inter_preimage
    (Metric.isOpen_ball.prod isOpen_univ) hg.2.2.2.1.1

lemma expAt_smooth (hg : g.Good) (i : Fin g.c.m) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ (expAt g i) (expDom g i) := by
  letI := I.J.ac.manifold
  exact hg.2.2.2.1.2.2.1.comp ((secAt_smooth g hg i).mono inter_subset_left)
    (fun t ht => ht.2)

lemma expAt_target (hg : g.Good) (i : Fin g.c.m) {t : PlaneCoord × I.R} (ht : t ∈ expDom g i) :
    (expAt g i t, base0 g i t.1) ∈ g.tube.target := by
  have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ ht.2).1
  exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h1).1

/-- The point of the total space over a core disk. -/
def Gpt (p : g.D.P) (i : Fin g.c.m) (z : PlaneCoord) : g.D.S.P.T := g.c.fromDisk i (p, z)

lemma Gpt_smooth (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (Gpt g p i) (disk 2) := by
  have h := hg.2.1.1 i
  dsimp only at h
  have hinc : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
      (fun z : PlaneCoord => (p, z)) := (contDiff_const.prod contDiff_id).contMDiff
  exact h.2.2.1.comp hinc.contMDiffOn (fun z (hz : z ∈ disk 2) => ⟨hp, hz⟩)

lemma patch_smooth (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.patch p i) (disk 2) :=
  ((hg.2.1.2 p hp).2.2.2.1 i).1

lemma pos_reg (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) {z : PlaneCoord}
    (hz : z ∈ disk 2) : (g.c.pos p i z).val ∈ g.D.reg :=
  (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1

lemma patch_bij (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) {z : PlaneCoord}
    (hz : z ∈ disk 2) :
    Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z) :=
  (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).2

lemma u_pos (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) {z : PlaneCoord}
    (hz : z ∈ disk 2) : g.u p (g.c.pos p i z) = base0 g i z :=
  (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz

lemma mfderiv_Gpt (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m) {z : PlaneCoord}
    (hz : z ∈ disk 2) (η : PlaneCoord) :
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) (Gpt g p i) z η =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))
        (fun q => ((g.D.norm p).ν q).val) (g.c.patch p i z)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z η) := by
  have hφ : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z :=
    ((patch_smooth g hg p hp i).contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hN : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))
      (fun q => ((g.D.norm p).ν q).val) (g.c.patch p i z) :=
    ((g.D.norm p).smooth.contMDiffAt).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hN hφ
  exact DFunLike.congr_fun h η

/-! ## The coordinate function -/

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Parallel transport to the base map, read in the frame. -/
def Pread (i : Fin g.c.m)
    (x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R)))) (X : I.V) : I.R :=
  g.frame i x.1 (g.tube.pt (expAt g i (x.1, x.2.2.1)) (base0 g i x.1) X)

/-- The derivative of the moved map in the direction `v₀`. -/
def Xone (i : Fin g.c.m) (v₀ : PlaneCoord)
    (x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R)))) : I.V :=
  mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expAt g i) (x.1, x.2.2.1) (v₀, x.2.2.2 v₀)

/-- The almost complex structure applied to the derivative in the rotated direction. -/
def Xtwo (i : Fin g.c.m) (w : PlaneCoord → PlaneCoord)
    (x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R)))) : I.V :=
  I.J.ac.endo (expAt g i (x.1, x.2.2.1))
    (mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expAt g i) (x.1, x.2.2.1)
      (w x.1, x.2.2.2 (w x.1)))

/-- One perturbation basis term, evaluated through its smooth representative. -/
def Xpert (p : g.D.P) (i : Fin g.c.m) (μ : K → Fin I.r → g.D.S.P.T) (v₀ : PlaneCoord)
    (e : g.D.S.E)
    (x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R)))) : I.V :=
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  ((g.D.S.lam.smooth e).choose
    (μ x.2.1.1,
      (⟨Gpt g p i x.1, mfderiv 𝓘(ℝ, PlaneCoord)
          𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) (Gpt g p i) x.1 v₀⟩ :
        TangentBundle 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.P.T),
      expAt g i (x.1, x.2.2.1))).2

/-- The residual on a core disk as a function of local data. -/
def coordF (p : g.D.P) (i : Fin g.c.m) (μ : K → Fin I.r → g.D.S.P.T) (v₀ : PlaneCoord)
    (w : PlaneCoord → PlaneCoord)
    (x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R)))) : I.R :=
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  (1 / 2 : ℝ) • (Pread g i x (Xone g i v₀ x) + Pread g i x (Xtwo g i w x)) +
    ∑ k, (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + x.2.1.2) k •
      Pread g i x (Xpert g p i μ v₀ (Module.finBasis ℝ g.D.S.E k) x)

/-- The open set on which `coordF` is smooth. -/
def coordDom (i : Fin g.c.m) (N : Set K) :
    Set (PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R)))) :=
  {x | x.2.1.1 ∈ N ∧ (x.1, x.2.2.1) ∈ expDom g i}

lemma isOpen_coordDom (hg : g.Good) (i : Fin g.c.m) {N : Set K} (hN : IsOpen N) :
    IsOpen (coordDom g i N) := by
  have h1 : Continuous
      (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) => x.2.1.1) := by
    fun_prop
  have h2 : Continuous
      (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) =>
        (x.1, x.2.2.1)) := by
    fun_prop
  exact (hN.preimage h1).inter ((isOpen_expDom g hg i).preimage h2)

theorem coordF_smooth (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    {N : Set K} (hN : IsOpen N) {μ : K → Fin I.r → g.D.S.P.T}
    (hμ : ContMDiffOn 𝓘(ℝ, K)
      (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
      ∞ μ N)
    (hμ' : ∀ κ ∈ N, ∀ j, μ κ j ∈ g.D.reg ∧ g.D.S.P.F.proj (μ κ j) = g.D.base p)
    (v₀ : PlaneCoord) {w : PlaneCoord → PlaneCoord} (hw : ContDiffOn ℝ ∞ w (disk 2)) :
    ContDiffOn ℝ ∞ (coordF g p i μ v₀ w) (coordDom g i N) := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  have hO := isOpen_coordDom g hg i (N := N) hN
  have hfst : ContDiffOn ℝ ∞
      (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) => x.1)
      (coordDom g i N) := contDiff_fst.contDiffOn
  have hpair : ContDiffOn ℝ ∞
      (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) => (x.1, x.2.2.1))
      (coordDom g i N) := (contDiff_fst.prod (contDiff_fst.comp (contDiff_snd.comp
        contDiff_snd))).contDiffOn
  have hD : ContDiffOn ℝ ∞
      (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) => x.2.2.2)
      (coordDom g i N) := (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hread : ∀ X : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) → I.V,
      ContMDiffOn 𝓘(ℝ, PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))))
        𝓘(ℝ, I.V).tangent ∞
        (fun x => (⟨expAt g i (x.1, x.2.2.1), X x⟩ : I.TX)) (coordDom g i N) →
      ContDiffOn ℝ ∞ (fun x => Pread g i x (X x)) (coordDom g i N) := by
    intro X hX
    have hy : ContMDiffOn 𝓘(ℝ, PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))))
        𝓘(ℝ, I.V) ∞ (fun x => base0 g i x.1) (coordDom g i N) :=
      (base0_smooth g hg i).comp hfst.contMDiffOn fun x hx => hx.2.1.1
    have hpt := contMDiffOn_pt_section (g := g) hg hX hy
      (fun x hx => expAt_target g hg i hx.2)
    exact contDiffOn_frameRead (R := I.R) (u₀ := base0 g i) (A := g.frame i)
      Metric.isOpen_ball (secAt_smooth g hg i) hO hfst (fun x hx => hx.2.1.1) hpt
  have hexpD := expAt_smooth g hg i
  have hexpO := isOpen_expDom g hg i
  have h1 : ContDiffOn ℝ ∞ (fun x => Pread g i x (Xone g i v₀ x)) (coordDom g i N) := by
    refine hread _ ?_
    exact contMDiffOn_mfderiv_section (M := expAt g i) hexpO hexpD hpair
      (contDiffOn_const.prod (hD.clm_apply contDiffOn_const)) (fun x hx => hx.2)
  have h2 : ContDiffOn ℝ ∞ (fun x => Pread g i x (Xtwo g i w x)) (coordDom g i N) := by
    refine hread _ ?_
    have hwx : ContDiffOn ℝ ∞
        (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) => w x.1)
        (coordDom g i N) := hw.comp hfst fun x hx => hx.2.1.1
    have hs := contMDiffOn_mfderiv_section (M := expAt g i) hexpO hexpD hpair
      (hwx.prod (hD.clm_apply hwx)) (fun x hx => hx.2)
    exact I.J.smooth.comp_contMDiffOn hs
  have h3 : ∀ e : g.D.S.E,
      ContDiffOn ℝ ∞ (fun x => Pread g i x (Xpert g p i μ v₀ e x)) (coordDom g i N) := by
    intro e
    refine hread _ ?_
    have hmarks : ContMDiffOn
        𝓘(ℝ, PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))))
        (ModelWithCorners.pi fun _ : Fin I.r => 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)))
        ∞ (fun x => μ x.2.1.1) (coordDom g i N) := by
      have hκ : ContDiff ℝ ∞
          (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) => x.2.1.1) :=
        contDiff_fst.comp (contDiff_fst.comp contDiff_snd)
      exact hμ.comp hκ.contMDiff.contMDiffOn fun x hx => hx.1
    have htan := contMDiffOn_mfderiv_section (M := Gpt g p i) Metric.isOpen_ball
      (Gpt_smooth g hg p hp i) hfst (contDiffOn_const (c := v₀)) (fun x hx => hx.2.1.1)
    have hM : ContMDiffOn
        𝓘(ℝ, PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))))
        𝓘(ℝ, I.V) ∞ (fun x => expAt g i (x.1, x.2.2.1)) (coordDom g i N) :=
      hexpD.comp hpair.contMDiffOn fun x hx => hx.2
    have hfp : ∀ x ∈ coordDom g i N, g.D.S.P.F.InFibreProduct
        𝓘(ℝ, DM.BaseModel I.g (I.n + g.D.S.stab.ℓ))
        𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) (μ x.2.1.1) (Gpt g p i x.1) := by
      intro x hx
      refine ⟨pos_reg g hg p hp i hx.2.1.1, fun j => ⟨(hμ' _ hx.1 j).1, ?_⟩⟩
      exact (hμ' _ hx.1 j).2.trans
        (show g.D.S.P.F.proj (Gpt g p i x.1) = g.D.base p from
          (g.c.pos p i x.1).property).symm
    have hvert : ∀ x ∈ coordDom g i N,
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))
          (Gpt g p i) x.1 v₀ ∈ g.D.S.P.F.vertical
            𝓘(ℝ, DM.BaseModel I.g (I.n + g.D.S.stab.ℓ))
            𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) (Gpt g p i x.1) := by
      intro x hx
      rw [mfderiv_Gpt g hg p hp i hx.2.1.1 v₀]
      exact (g.D.norm p).vertical (g.c.patch p i x.1)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) x.1 v₀)
    have hspec := (g.D.S.lam.smooth e).choose_spec
    have hcomp := hspec.1.comp (hmarks.prod_mk (htan.prod_mk hM))
      (fun x hx => ⟨hfp x hx, hvert x hx⟩)
    refine hcomp.congr fun x hx => ?_
    have hval := hspec.2 (μ x.2.1.1) (Gpt g p i x.1) (hfp x hx) (expAt g i (x.1, x.2.2.1))
      ⟨_, hvert x hx⟩
    have hsnd := congrArg Bundle.TotalSpace.snd hval
    refine Eq.trans ?_ hval.symm
    exact congrArg (fun v => (⟨expAt g i (x.1, x.2.2.1), v⟩ : I.TX)) hsnd
  have hc : ∀ k, ContDiffOn ℝ ∞
      (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) =>
        (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + x.2.1.2) k)
      (coordDom g i N) := by
    intro k
    have he : ContDiff ℝ ∞
        (fun x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) =>
          g.D.S.center.param + x.2.1.2) :=
      contDiff_const.add (contDiff_snd.comp (contDiff_fst.comp contDiff_snd))
    exact ((LinearMap.toContinuousLinearMap
      ((Module.finBasis ℝ g.D.S.E).coord k)).contDiff.comp he).contDiffOn
  exact ((h1.add h2).const_smul (1 / 2 : ℝ)).add
    (ContDiffOn.sum fun k _ => (hc k).smul (h3 _))

/-! ## The identity with the residual -/

/-- A tangent field read in the frame of a core disk. -/
def acoord (p : g.D.P) (i : Fin g.c.m) (ξ : g.Field p) : PlaneCoord → I.R :=
  fun z => g.coreField p ξ i z

variable (S : FiberSpaces g)

theorem coordF_raw (hg : g.Good) (p : g.D.P) (hp : p ∈ g.D.Ω) (i : Fin g.c.m)
    (t : Picks S p) (y : S.X p) {μ : K → Fin I.r → g.D.S.P.T} {κ : K}
    (hμκ : ∀ j, μ κ j = (t y j).val) (hreg : ∀ j, (t y j).val ∈ g.D.reg)
    (hsource : ∀ q, (⟨g.u p q, S.fld p y q⟩ : I.TX) ∈ g.tube.source)
    {z : PlaneCoord} (hz : z ∈ disk 2)
    (had : DifferentiableAt ℝ (acoord g p i (S.fld p y)) z)
    {v₀ : PlaneCoord} {w : PlaneCoord → PlaneCoord}
    (hw : (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z (w z)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z v₀)) :
    (z, acoord g p i (S.fld p y) z) ∈ expDom g i ∧
    g.frame i z (raw S p t y (g.c.patch p i z) (g.deriv p (g.c.patch p i) z v₀)) =
      coordF g p i μ v₀ w (z, ((κ, S.coeff p y),
        (acoord g p i (S.fld p y) z, fderiv ℝ (acoord g p i (S.fld p y)) z))) := by
  letI := I.J.ac.manifold
  letI := g.D.S.P.geom.total
  letI : FiniteDimensional ℝ g.D.S.E := g.D.S.lam.finite
  obtain ⟨a, ha⟩ : ∃ a, a = acoord g p i (S.fld p y) := ⟨_, rfl⟩
  rw [← ha] at had ⊢
  have haz : ∀ z', g.frame i z' (S.fld p y (g.c.pos p i z')) = a z' := fun z' => by
    rw [ha]; rfl
  have hsec : ∀ z' ∈ disk 2, secAt g i (z', a z') =
      (⟨g.u p (g.c.pos p i z'), S.fld p y (g.c.pos p i z')⟩ : I.TX) := by
    intro z' hz'
    rw [u_pos g hg p hp i hz']
    exact congrArg (fun v => (⟨base0 g i z', v⟩ : I.TX))
      (by rw [← haz z']; exact (g.frame i z').symm_apply_apply _)
  have hmem : (z, a z) ∈ expDom g i := by
    refine ⟨⟨hz, mem_univ _⟩, ?_⟩
    show secAt g i (z, a z) ∈ g.tube.source
    rw [hsec z hz]
    exact hsource _
  refine ⟨hmem, ?_⟩
  set f : g.D.Riem p → I.X := fun q => (moving S p t y).map ((g.D.norm p).ν q) with hf
  set m : PlaneCoord → I.X := fun z' => expAt g i (z', a z') with hm
  have hfm : ∀ z' ∈ disk 2, f (g.c.patch p i z') = m z' := by
    intro z' hz'
    have h := hsec z' hz'
    have h' := congrArg (fun v : I.TX => g.tube.exp v.1 v.2) h
    exact h'.symm
  have hmd : HasMFDerivAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) m z
      ((mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expAt g i) (z, a z)).comp
        ((ContinuousLinearMap.id ℝ PlaneCoord).prod (fderiv ℝ a z))) := by
    have hexp : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expAt g i) (z, a z) :=
      ((expAt_smooth g hg i).contMDiffAt ((isOpen_expDom g hg i).mem_nhds hmem)).mdifferentiableAt
        (by simp)
    have hin : HasMFDerivAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R) (fun z' => (z', a z')) z
        ((ContinuousLinearMap.id ℝ PlaneCoord).prod (fderiv ℝ a z)) :=
      ((hasFDerivAt_id z).prod had.hasFDerivAt).hasMFDerivAt
    exact hexp.hasMFDerivAt.comp z hin
  obtain ⟨ψ, hψd, hψz, hψinv⟩ :=
    Residual.Diff.Pointwise.exists_local_inverse_chart (S := g.D.Riem p)
      (φ := g.c.patch p i) Metric.isOpen_ball hz (patch_smooth g hg p hp i)
      (patch_bij g hg p hp i hz)
  have hfmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z) := by
    have hmψ : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) m (ψ (g.c.patch p i z)) := by
      rw [hψz]; exact hmd.mdifferentiableAt
    refine (hmψ.comp _ hψd).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ q in 𝓝 (g.c.patch p i z), ψ q ∈ disk 2 :=
      hψd.continuousAt.preimage_mem_nhds (by rw [hψz]; exact Metric.isOpen_ball.mem_nhds hz)
    filter_upwards [hψinv, hnear] with q hq hqd
    show f q = m (ψ q)
    rw [← hfm _ hqd, hq]
  have hder : ∀ η : PlaneCoord,
      (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z η)) =
      (show I.V from mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expAt g i) (z, a z)
        (η, fderiv ℝ a z η)) := by
    intro η
    have hφ : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z :=
      ((patch_smooth g hg p hp i).contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp)
    have heq : (f ∘ g.c.patch p i) =ᶠ[𝓝 z] m := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with z' hz'
      exact hfm z' hz'
    have h1 : HasMFDerivAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (f ∘ g.c.patch p i) z
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z)).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z)) :=
      hfmd.hasMFDerivAt.comp z hφ.hasMFDerivAt
    have h2 := h1.mfderiv.symm.trans (heq.mfderiv_eq.trans hmd.mfderiv)
    exact DFunLike.congr_fun h2 η
  have hq : (g.c.pos p i z).val ∈ g.D.reg := pos_reg g hg p hp i hz
  have hfz : f (g.c.patch p i z) = expAt g i (z, a z) := hfm z hz
  set x : PlaneCoord × ((K × g.D.S.E) × (I.R × (PlaneCoord →L[ℝ] I.R))) :=
    (z, ((κ, S.coeff p y), (a z, fderiv ℝ a z))) with hx
  set v : ℂ := g.deriv p (g.c.patch p i) z v₀ with hv
  have hres : (moving S p t y).residualSection g.D.S.input hreg (g.c.patch p i z) v =
      (1 / 2 : ℝ) • ((show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z) v) +
        (show I.V from I.J.ac.endo (f (g.c.patch p i z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z)
            ((g.D.norm p).surface.j (g.c.patch p i z) v)))) +
      (show I.V from g.D.S.lam.pullback (g.D.S.center.param + S.coeff p y) (g.D.base p)
        (fun j => (t y j).val) (fun j => ⟨hreg j, (t y j).property⟩)
        (g.c.patch p i z) (f (g.c.patch p i z)) v) := rfl
  have h1 : (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z) v) =
      Xone g i v₀ x := hder v₀
  have h2 : (show I.V from I.J.ac.endo (f (g.c.patch p i z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z)
          ((g.D.norm p).surface.j (g.c.patch p i z) v))) = Xtwo g i w x := by
    have hj : (show ℂ from (g.D.norm p).surface.j (g.c.patch p i z) v) =
        (show ℂ from mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z (w z)) := hw.symm
    have hd : (show I.V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z)
        ((g.D.norm p).surface.j (g.c.patch p i z) v)) =
        (show I.V from mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expAt g i) (z, a z)
          (w z, fderiv ℝ a z (w z))) :=
      (congrArg (fun u : ℂ => (show I.V from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) f (g.c.patch p i z) u)) hj).trans (hder (w z))
    have key : ∀ (b b' : I.X) (Y Y' : I.V), b = b' → Y = Y' →
        (show I.V from I.J.ac.endo b Y) = (show I.V from I.J.ac.endo b' Y') := by
      intro b b' Y Y' hb hY
      subst hb; subst hY; rfl
    exact key _ _ _ _ hfz hd
  have h3 : (show I.V from g.D.S.lam.pullback (g.D.S.center.param + S.coeff p y) (g.D.base p)
        (fun j => (t y j).val) (fun j => ⟨hreg j, (t y j).property⟩)
        (g.c.patch p i z) (f (g.c.patch p i z)) v) =
      ∑ k, (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + S.coeff p y) k •
        Xpert g p i μ v₀ (Module.finBasis ℝ g.D.S.E k) x := by
    have hfp : g.D.S.P.F.InFibreProduct
        𝓘(ℝ, DM.BaseModel I.g (I.n + g.D.S.stab.ℓ))
        𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ)) (fun j => (t y j).val)
        (g.c.pos p i z).val :=
      ⟨hq, fun j => ⟨hreg j, (t y j).property.trans (g.c.pos p i z).property.symm⟩⟩
    let dv := (g.D.norm p).dν (g.c.patch p i z) v
    have hpert : ∀ e : g.D.S.E,
        (show I.V from g.D.S.lam.value e ⟨(fun j => (t y j).val, (g.c.pos p i z).val), hfp⟩
          (f (g.c.patch p i z)) dv) = Xpert g p i μ v₀ e x := by
      intro e
      have hval := (g.D.S.lam.smooth e).choose_spec.2 (fun j => (t y j).val)
        (g.c.pos p i z).val hfp (expAt g i (z, a z)) dv
      have hsnd := congrArg Bundle.TotalSpace.snd hval
      have hpt : (show I.V from g.D.S.lam.value e
          ⟨(fun j => (t y j).val, (g.c.pos p i z).val), hfp⟩ (f (g.c.patch p i z)) dv) =
          (show I.V from g.D.S.lam.value e
            ⟨(fun j => (t y j).val, (g.c.pos p i z).val), hfp⟩ (expAt g i (z, a z)) dv) := by
        have key : ∀ b b' : I.X, b = b' →
            (show I.V from g.D.S.lam.value e
              ⟨(fun j => (t y j).val, (g.c.pos p i z).val), hfp⟩ b dv) =
            (show I.V from g.D.S.lam.value e
              ⟨(fun j => (t y j).val, (g.c.pos p i z).val), hfp⟩ b' dv) := by
          intro b b' hb
          subst hb; rfl
        exact key _ _ hfz
      refine hpt.trans (hsnd.symm.trans ?_)
      have hμ : μ κ = fun j => (t y j).val := funext hμκ
      have hdG : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, DM.TotalModel I.g (I.n + g.D.S.stab.ℓ))
            (Gpt g p i) z v₀ = dv.val := mfderiv_Gpt g hg p hp i hz v₀
      unfold Xpert
      simp only [hx]
      rw [hμ, hdG]
      rfl
    let Φ : g.D.S.E →ₗ[ℝ] I.V :=
      { toFun := fun e => g.D.S.lam.value e
          ⟨(fun j => (t y j).val, (g.c.pos p i z).val), hfp⟩ (f (g.c.patch p i z)) dv
        map_add' := fun e₁ e₂ => by simp [_root_.map_add]
        map_smul' := fun c e => by simp [_root_.map_smul] }
    have hΦ : (show I.V from g.D.S.lam.pullback (g.D.S.center.param + S.coeff p y) (g.D.base p)
        (fun j => (t y j).val) (fun j => ⟨hreg j, (t y j).property⟩)
        (g.c.patch p i z) (f (g.c.patch p i z)) v) = Φ (g.D.S.center.param + S.coeff p y) := by
      unfold NodalPerturbation.pullback
      dsimp only
      exact dif_pos hq
    rw [hΦ]
    conv_lhs => rw [← (Module.finBasis ℝ g.D.S.E).sum_repr (g.D.S.center.param + S.coeff p y)]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.map_smul]
    exact congrArg _ (hpert _)
  have hraw : raw S p t y (g.c.patch p i z) v =
      g.tube.pt (f (g.c.patch p i z)) (g.u p (g.c.pos p i z))
        ((moving S p t y).residualSection g.D.S.input hreg (g.c.patch p i z) v) := by
    unfold raw
    dsimp only
    rw [dif_pos hreg]
    exact if_pos hq
  have htr : ∀ (b b' : I.X) (c c' : I.X) (Y Y' : I.V), b = b' → c = c' → Y = Y' →
      g.tube.pt b c Y = g.tube.pt b' c' Y' := by
    intro b b' c c' Y Y' hb hc hY
    subst hb; subst hc; subst hY; rfl
  have hsum : (show I.V from (moving S p t y).residualSection g.D.S.input hreg
        (g.c.patch p i z) v) =
      (1 / 2 : ℝ) • (Xone g i v₀ x + Xtwo g i w x) +
        ∑ k, (Module.finBasis ℝ g.D.S.E).repr (g.D.S.center.param + S.coeff p y) k •
          Xpert g p i μ v₀ (Module.finBasis ℝ g.D.S.E k) x := by
    refine hres.trans ?_
    exact congrArg₂ (fun A B : I.V => A + B)
      (congrArg (fun A : I.V => (1 / 2 : ℝ) • A) (congrArg₂ (fun A B : I.V => A + B) h1 h2)) h3
  rw [hraw, htr _ _ _ _ _ _ hfz (u_pos g hg p hp i hz) hsum]
  unfold coordF Pread
  simp only [hx, _root_.map_add, _root_.map_smul, _root_.map_sum, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
