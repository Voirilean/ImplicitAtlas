import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Fibre

/-!
# The perturbation term of the composite defect (Pardon B.7.7)

The movable marked points are written in core-disk coordinates.  Every basis
component of the perturbation, pulled back to a core disk, evaluated at the tube
exponential and transported back to the node map, is a smooth function of the
gluing parameter, the disk point, the direction, the disk coordinates of the
marked points and the frame coordinates of the displacement.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open Set Filter AN EL DM Bundle

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

variable {I : Context} {g : G I}

local instance vfin' (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite
local instance xmfd' (I : Context) : IsManifold 𝓘(ℝ,I.V) ∞ I.X := I.J.ac.manifold
local instance tmfd (g : G I) :
    IsManifold 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞ g.D.S.P.T :=
  g.D.S.P.geom.total

theorem isManifold_pi_self {κ E M : Type*} [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] :
    IsManifold (ModelWithCorners.pi (fun _ : κ => 𝓘(ℝ, E))) ∞ (κ → M) := by
  have hG : HasGroupoid (κ → M)
      (contDiffGroupoid ∞ (ModelWithCorners.pi (fun _ : κ => 𝓘(ℝ, E)))) := by
    refine ⟨fun {e e'} he he' => ?_⟩
    rcases he with ⟨f, hf, rfl⟩; rcases he' with ⟨g, hg, rfl⟩
    have hcomp : ∀ j, ((f j).symm.trans (g j)) ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) :=
      fun j => HasGroupoid.compatible (hf j (mem_univ j)) (hg j (mem_univ j))
    refine ⟨contDiffOn_pi.mpr fun j => ?_, contDiffOn_pi.mpr fun j => ?_⟩
    · exact (hcomp j).1.comp (contDiff_apply ℝ E j).contDiffOn fun x hx =>
        ⟨⟨hx.1.1 j (mem_univ j), hx.1.2 j (mem_univ j)⟩, ⟨x j, rfl⟩⟩
    · exact (hcomp j).2.comp (contDiff_apply ℝ E j).contDiffOn fun x hx =>
        ⟨⟨hx.1.1 j (mem_univ j), hx.1.2 j (mem_univ j)⟩, ⟨x j, rfl⟩⟩
  exact @IsManifold.mk _ _ _ _ _ _ _ _ _ _ _ _ hG

theorem contMDiffOn_pi_target {ι : Type*} [Fintype ι] {E F H M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {IA : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace E M]
    {f : N → ι → M} {S : Set N}
    (hf : ∀ j, ContMDiffOn IA 𝓘(ℝ,E) ∞ (fun a => f a j) S) :
    ContMDiffOn IA (ModelWithCorners.pi (fun _ : ι => 𝓘(ℝ,E))) ∞ f S := by
  intro a ha
  rw [contMDiffWithinAt_iff]
  refine ⟨tendsto_pi_nhds.2 fun j => (hf j a ha).continuousWithinAt, ?_⟩
  refine contDiffWithinAt_pi.2 fun j => ?_
  exact (contMDiffWithinAt_iff.1 (hf j a ha)).2

/-! ### Global representatives of the perturbation -/

/-- A global smooth representative of one perturbation covector. -/
def lamGlobal (g : G I) (e : g.D.S.E) :
    (Fin I.r → g.D.S.P.T) ×
      TangentBundle 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) g.D.S.P.T × I.X →
    TangentBundle 𝓘(ℝ,I.V) I.X :=
  Classical.choose (g.D.S.lam.smooth e)

/-- The embedded set on which the representative is smooth. -/
def fibreVectors (g : G I) : Set ((Fin I.r → g.D.S.P.T) ×
    TangentBundle 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) g.D.S.P.T × I.X) :=
  {q | g.D.S.P.F.InFibreProduct 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
      𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) q.1 q.2.1.proj ∧
    q.2.1.snd ∈ g.D.S.P.F.vertical 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
      𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) q.2.1.proj}

theorem lamGlobal_spec (g : G I) (e : g.D.S.E) :
    ContMDiffOn ((ModelWithCorners.pi (fun _ : Fin I.r =>
          𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)))).prod
        ((𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))).tangent.prod 𝓘(ℝ,I.V)))
      𝓘(ℝ,I.V).tangent ∞ (lamGlobal g e) (fibreVectors g) ∧
    ∀ t c (h : g.D.S.P.F.InFibreProduct 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
        𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) t c) x
      (v : g.D.S.P.F.vertical 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
        𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) c),
      lamGlobal g e (t, ⟨c, v.val⟩, x) = ⟨x, g.D.S.lam.value e ⟨(t, c), h⟩ x v⟩ :=
  Classical.choose_spec (g.D.S.lam.smooth e)

/-! ### Marked points and the evaluation point in disk coordinates -/

/-- Marked points placed on core disks. -/
def labelPts (g : G I) (l : Fin I.r → Fin g.c.m) (p : g.D.P) (y : Fin I.r → PlaneCoord) :
    Fin I.r → g.D.S.P.T :=
  fun j => g.c.fromDisk (l j) (p, y j)

/-- Parameter, disk point, direction and disk coordinates of the marked points. -/
abbrev LamVar (g : G I) := (g.D.P × PlaneCoord) × (PlaneCoord × (Fin I.r → PlaneCoord))

def lamDom (g : G I) : Set (LamVar g × I.X) :=
  {a | a.1.1 ∈ coreDomain g ∧ ∀ j, a.1.2.2 j ∈ disk 2}

def lamArg (g : G I) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m) (a : LamVar g × I.X) :
    (Fin I.r → g.D.S.P.T) ×
      TangentBundle 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) g.D.S.P.T × I.X :=
  (labelPts g l a.1.1.1 a.1.2.2,
    ⟨g.c.fromDisk i a.1.1,
      mfderiv 𝓘(ℝ,g.D.P × PlaneCoord) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
        (g.c.fromDisk i) a.1.1 ((0, a.1.2.1) : g.D.P × PlaneCoord)⟩,
    a.2)

set_option maxHeartbeats 1000000 in
theorem contMDiffOn_lamArg (hg : g.Good) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m) :
    ContMDiffOn (𝓘(ℝ,LamVar g).prod 𝓘(ℝ,I.V))
      ((ModelWithCorners.pi (fun _ : Fin I.r =>
          𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)))).prod
        ((𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))).tangent.prod 𝓘(ℝ,I.V)))
      ∞ (lamArg g i l) (lamDom g) := by
  have hfst : ContMDiff (𝓘(ℝ,LamVar g).prod 𝓘(ℝ,I.V)) 𝓘(ℝ,LamVar g) ∞
      (fun a : LamVar g × I.X => a.1) := contMDiff_fst
  have h1 : ContMDiffOn (𝓘(ℝ,LamVar g).prod 𝓘(ℝ,I.V))
      (ModelWithCorners.pi (fun _ : Fin I.r => 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)))) ∞
      (fun a : LamVar g × I.X => labelPts g l a.1.1.1 a.1.2.2) (lamDom g) := by
    refine contMDiffOn_pi_target fun j => ?_
    have hm : ContDiff ℝ ∞ (fun b : LamVar g => (b.1.1, b.2.2 j)) :=
      (contDiff_fst.comp contDiff_fst).prod
        ((contDiff_apply ℝ PlaneCoord j).comp (contDiff_snd.comp contDiff_snd))
    exact (fromDisk_contMDiffOn hg (l j)).comp (hm.contMDiff.comp hfst).contMDiffOn
      (fun a ha => ⟨ha.1.1, ha.2 j⟩)
  let m : LamVar g × I.X →
      TangentBundle 𝓘(ℝ,g.D.P × PlaneCoord) (g.D.P × PlaneCoord) :=
    fun a => ⟨a.1.1, ((0, a.1.2.1) : g.D.P × PlaneCoord)⟩
  have hm : ContMDiff (𝓘(ℝ,LamVar g).prod 𝓘(ℝ,I.V)) 𝓘(ℝ,g.D.P × PlaneCoord).tangent ∞ m := by
    have ha : ContDiff ℝ ∞ (fun b : LamVar g => b.1) := contDiff_fst
    have hb : ContDiff ℝ ∞ (fun b : LamVar g => ((0, b.2.1) : g.D.P × PlaneCoord)) :=
      contDiff_const.prod (contDiff_fst.comp contDiff_snd)
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
        (I := 𝓘(ℝ,g.D.P × PlaneCoord))).comp
      ((ha.contMDiff.comp hfst).prod_mk_space (hb.contMDiff.comp hfst))
  have hF := (fromDisk_contMDiffOn hg i).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) (isOpen_coreDomain hg).uniqueMDiffOn
  have h2 := (hF.comp (hm.contMDiffOn (s := lamDom g)) (fun a ha => ha.1)).congr
    (f₁ := fun a : LamVar g × I.X => (lamArg g i l a).2.1) (fun a ha => by
      obtain ⟨⟨⟨p, z⟩, v, y⟩, x⟩ := a
      have hp : p ∈ g.D.Ω := ha.1.1
      have hz : z ∈ disk 2 := ha.1.2
      exact (tangentMapWithin_of_isOpen (isOpen_coreDomain hg) (show (p, z) ∈ coreDomain g from ha.1)
        (fromDisk_mdifferentiableAt hg hp i hz) _).symm)
  exact h1.prod_mk (h2.prod_mk contMDiff_snd.contMDiffOn)

theorem mapsTo_lamArg (hg : g.Good) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m) :
    MapsTo (lamArg g i l) (lamDom g) (fibreVectors g) := by
  intro a ha
  have hp : a.1.1.1 ∈ g.D.Ω := ha.1.1
  have hz : a.1.1.2 ∈ disk 2 := ha.1.2
  refine ⟨⟨pos_mem_reg hg hp i hz, fun j => ⟨pos_mem_reg hg hp (l j) (ha.2 j), ?_⟩⟩,
    mfderiv_fromDisk_mem_vertical hg hp i hz a.1.2.1⟩
  have h1 : g.D.S.P.F.proj (g.c.fromDisk (l j) (a.1.1.1, a.1.2.2 j)) = g.D.base a.1.1.1 :=
    (g.c.pos a.1.1.1 (l j) (a.1.2.2 j)).property
  have h2 : g.D.S.P.F.proj (g.c.fromDisk i (a.1.1.1, a.1.1.2)) = g.D.base a.1.1.1 :=
    (g.c.pos a.1.1.1 i a.1.1.2).property
  exact h1.trans h2.symm

/-! ### The smooth components -/

/-- One perturbation covector, transported to the node map and read in the frame. -/
def lamK (g : G I) (e : g.D.S.E) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m)
    (t : LamVar g × I.R) : I.R :=
  g.frame i t.1.1.2 (g.tube.pt (coreN g i (t.1.1.2, t.2)) (coreU g i t.1.1.2)
    ((lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))).snd))

def lamS (g : G I) (i : Fin g.c.m) : Set (LamVar g × I.R) :=
  {t | t.1.1 ∈ coreDomain g ∧ (∀ j, t.1.2.2 j ∈ disk 2) ∧ (t.1.1.2, t.2) ∈ coreO g i}

theorem isOpen_lamS (hg : g.Good) (i : Fin g.c.m) : IsOpen (lamS g i) := by
  have h1 : IsOpen {t : LamVar g × I.R | t.1.1 ∈ coreDomain g} :=
    (isOpen_coreDomain hg).preimage (continuous_fst.comp continuous_fst)
  have h2 : IsOpen {t : LamVar g × I.R | ∀ j, t.1.2.2 j ∈ disk 2} := by
    have : {t : LamVar g × I.R | ∀ j, t.1.2.2 j ∈ disk 2} =
        ⋂ j, (fun t : LamVar g × I.R => t.1.2.2 j) ⁻¹' disk 2 := by
      ext t; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j => (isOpen_disk 2).preimage
      ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have h3 : IsOpen {t : LamVar g × I.R | (t.1.1.2, t.2) ∈ coreO g i} :=
    (isOpen_coreO hg i).preimage
      ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prod_mk continuous_snd)
  exact h1.inter (h2.inter h3)

set_option maxHeartbeats 1000000 in
theorem contDiffOn_lamK (hg : g.Good) (e : g.D.S.E) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m) :
    ContDiffOn ℝ ∞ (lamK g e i l) (lamS g i) := by
  have hq : ContDiff ℝ ∞ (fun t : LamVar g × I.R => t.1.1.2) :=
    contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hN : ContMDiffOn 𝓘(ℝ,LamVar g × I.R) 𝓘(ℝ,I.V) ∞
      (fun t : LamVar g × I.R => coreN g i (t.1.1.2, t.2)) (lamS g i) := by
    have hm : ContDiff ℝ ∞ (fun t : LamVar g × I.R => (t.1.1.2, t.2)) := hq.prod contDiff_snd
    exact (contMDiffOn_coreN hg i).comp hm.contMDiff.contMDiffOn (fun t ht => ht.2.2)
  have hU : ContMDiffOn 𝓘(ℝ,LamVar g × I.R) 𝓘(ℝ,I.V) ∞
      (fun t : LamVar g × I.R => coreU g i t.1.1.2) (lamS g i) :=
    (contMDiffOn_coreU hg i).comp hq.contMDiff.contMDiffOn (fun t ht => ht.1.2)
  have hfst : ContDiff ℝ ∞ (fun t : LamVar g × I.R => t.1) := contDiff_fst
  have hA : ContMDiffOn 𝓘(ℝ,LamVar g × I.R) (𝓘(ℝ,LamVar g).prod 𝓘(ℝ,I.V)) ∞
      (fun t : LamVar g × I.R => (t.1, coreN g i (t.1.1.2, t.2))) (lamS g i) :=
    hfst.contMDiff.contMDiffOn.prod_mk hN
  have hG : ContMDiffOn 𝓘(ℝ,LamVar g × I.R) 𝓘(ℝ,I.V).tangent ∞
      (fun t : LamVar g × I.R =>
        lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))) (lamS g i) := by
    haveI := isManifold_pi_self (κ := Fin I.r) (E := TotalModel I.g (I.n+g.D.S.stab.ℓ))
      (M := g.D.S.P.T)
    have h1 := (contMDiffOn_lamArg hg i l).comp hA
      (fun t ht => show (t.1, coreN g i (t.1.1.2, t.2)) ∈ lamDom g from ⟨ht.1, ht.2.1⟩)
    exact (lamGlobal_spec g e).1.comp h1
      (fun t ht => mapsTo_lamArg hg i l
        (show (t.1, coreN g i (t.1.1.2, t.2)) ∈ lamDom g from ⟨ht.1, ht.2.1⟩))
  have hproj : ∀ t ∈ lamS g i,
      (lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))).proj =
        coreN g i (t.1.1.2, t.2) := by
    intro t ht
    have hm := mapsTo_lamArg hg i l
      (show (t.1, coreN g i (t.1.1.2, t.2)) ∈ lamDom g from ⟨ht.1, ht.2.1⟩)
    have h := (lamGlobal_spec g e).2 _ _ hm.1 (coreN g i (t.1.1.2, t.2)) ⟨_, hm.2⟩
    exact congrArg TotalSpace.proj h
  have hs : ContMDiffOn 𝓘(ℝ,LamVar g × I.R) 𝓘(ℝ,I.V).tangent ∞
      (fun t : LamVar g × I.R => (⟨coreU g i t.1.1.2,
        g.tube.pt (coreN g i (t.1.1.2, t.2)) (coreU g i t.1.1.2)
          ((lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))).snd)⟩ : I.TX))
      (lamS g i) := by
    have h := (hg.2.2.2.1.2.2.2.2.1).comp (hG.prod_mk hU) (fun t ht => by
      show ((lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))).proj,
        coreU g i t.1.1.2) ∈ g.tube.target
      rw [hproj t ht]
      exact (target_coreN hg i ht.2.2).2)
    refine h.congr fun t ht => ?_
    show _ = (⟨coreU g i t.1.1.2,
      g.tube.pt (lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))).proj
        (coreU g i t.1.1.2)
        (lamGlobal g e (lamArg g i l (t.1, coreN g i (t.1.1.2, t.2)))).snd⟩ : I.TX)
    rw [hproj t ht]
  exact contDiffOn_frame_snd hg i (isOpen_lamS hg i) (q := fun t : LamVar g × I.R => t.1.1.2)
    hq.contDiffOn (fun t ht => ht.1.2) hs (fun t _ => rfl)

/-! ### The perturbation in the frame -/

set_option maxHeartbeats 1000000 in
theorem frame_pt_pullback (hg : g.Good) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m)
    {p : g.D.P} (hp : p ∈ g.D.Ω) {z : PlaneCoord} (hz : z ∈ disk 2)
    {y : Fin I.r → PlaneCoord} (hy : ∀ j, y j ∈ disk 2) (θ : g.D.S.E)
    (t : Fin I.r → g.D.S.P.T) (htp : t = labelPts g l p y)
    (ht : ∀ j, t j ∈ g.D.reg ∧ g.D.S.P.F.proj (t j) = g.D.base p)
    (v : PlaneCoord) (c : I.R) :
    g.frame i z (g.tube.pt (coreN g i (z, c)) (coreU g i z)
        (g.D.S.lam.pullback θ (g.D.base p) t ht (g.c.patch p i z) (coreN g i (z, c))
          (dpatch g p i z v))) =
      ∑ k, (Module.finBasis ℝ g.D.S.E).repr θ k •
        lamK g (Module.finBasis ℝ g.D.S.E k) i l (((p, z), (v, y)), c) := by
  subst htp
  have hreg := pos_mem_reg hg hp i hz
  have hv := mfderiv_fromDisk_mem_vertical hg hp i hz v
  have hfib : g.D.S.P.F.InFibreProduct 𝓘(ℝ,BaseModel I.g (I.n+g.D.S.stab.ℓ))
      𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) (labelPts g l p y) (g.c.fromDisk i (p, z)) :=
    (mapsTo_lamArg hg i l
      (show (((p, z), (v, y)), coreN g i (z, c)) ∈ lamDom g from ⟨⟨hp, hz⟩, hy⟩)).1
  have hpull : g.D.S.lam.pullback θ (g.D.base p) (labelPts g l p y) ht (g.c.patch p i z)
        (coreN g i (z, c)) (dpatch g p i z v) =
      g.D.S.lam.value θ ⟨(labelPts g l p y, g.c.fromDisk i (p, z)), hfib⟩ (coreN g i (z, c))
        ⟨_, hv⟩ := by
    unfold NodalPerturbation.pullback
    dsimp only
    rw [dif_pos hreg]
    exact congrArg (g.D.S.lam.value θ _ (coreN g i (z, c)))
      (Subtype.ext (mfderiv_fromDisk_snd hg hp i hz v).symm)
  have hval : g.D.S.lam.value θ =
      ∑ k, (Module.finBasis ℝ g.D.S.E).repr θ k •
        g.D.S.lam.value (Module.finBasis ℝ g.D.S.E k) := by
    conv_lhs => rw [← (Module.finBasis ℝ g.D.S.E).sum_repr θ]
    rw [map_sum]
    simp only [map_smul]
  have hk : ∀ e : g.D.S.E,
      (g.D.S.lam.value e ⟨(labelPts g l p y, g.c.fromDisk i (p, z)), hfib⟩ (coreN g i (z, c))
          ⟨_, hv⟩ : I.V) =
        ((lamGlobal g e (lamArg g i l (((p, z), (v, y)), coreN g i (z, c)))).snd : I.V) := by
    intro e
    exact (congrArg (fun q : TangentBundle 𝓘(ℝ,I.V) I.X => (q.snd : I.V))
      ((lamGlobal_spec g e).2 _ _ hfib (coreN g i (z, c)) ⟨_, hv⟩)).symm
  rw [hpull, hval]
  simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  have hsum : ∀ V W : Fin (Module.finrank ℝ g.D.S.E) → I.V, (∀ k, V k = W k) →
      g.frame i z (g.tube.pt (coreN g i (z, c)) (coreU g i z)
          (∑ k, (Module.finBasis ℝ g.D.S.E).repr θ k • V k)) =
        ∑ k, (Module.finBasis ℝ g.D.S.E).repr θ k •
          g.frame i z (g.tube.pt (coreN g i (z, c)) (coreU g i z) (W k)) := by
    intro V W hVW
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, hVW k]
  exact hsum _ _ fun k => hk (Module.finBasis ℝ g.D.S.E k)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
end
