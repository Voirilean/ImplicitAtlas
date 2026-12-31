import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Jets
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Linearize
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.NeckHelpers

/-!
# The composite defect on the core disks (Pardon B.7.7)

For a fibre one-form `η`, set `ξ = A (back p η)` and `ζ = forward p ξ`. In the frame of a core
disk each component of `D_p ζ - η` is a finite sum of products `coefficient × datum`, where the
coefficients are smooth in the parameter and vanish at `p = 0`, and every datum has weak jets of
order `k - 1` bounded by a multiple of `‖η‖²`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyTwoPaths
open MeasureTheory Set Filter AN EL DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert (dirDerivWord)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect

attribute [local instance] vfin xmfd

variable {I : Context} {g : G I}

/-! ### Coefficients -/

/-- A smooth function on the core domain minus its value at the parameter `0`. -/
theorem contDiffOn_sub_zero (hg : g.Good) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : g.D.P × PlaneCoord → E} (hΦ : ContDiffOn ℝ ∞ Φ (coreDomain g)) :
    ContDiffOn ℝ ∞ (fun t => Φ t - Φ (0, t.2)) (coreDomain g) := by
  have hm : ContDiff ℝ ∞ (fun t : g.D.P × PlaneCoord => ((0 : g.D.P), t.2)) :=
    contDiff_const.prod contDiff_snd
  exact hΦ.sub (hΦ.comp hm.contDiffOn (fun t ht => ⟨zero_mem_omega hg, ht.2⟩))

/-- The change of the fibre complex structure in one matrix entry. -/
def pullDiff (g : G I) (i : Fin g.c.m) (j m : Fin 2) (t : g.D.P × PlaneCoord) : ℝ :=
  (pullJ g t.1 i t.2 (planeDir j) - pullJ g 0 i t.2 (planeDir j)) m

theorem contDiffOn_pullDiff (hg : g.Good) (i : Fin g.c.m) (j m : Fin 2) :
    ContDiffOn ℝ ∞ (pullDiff g i j m) (coreDomain g) := by
  have h := contDiffOn_sub_zero hg (contDiffOn_pullJ_apply hg i (planeDir j))
  exact contDiffOn_euclidean.mp h m

theorem pullDiff_zero (g : G I) (i : Fin g.c.m) (j m : Fin 2) (z : PlaneCoord) :
    pullDiff g i j m (0, z) = 0 := by
  simp [pullDiff]

theorem contDiffOn_coreP_zero (hg : g.Good) (i : Fin g.c.m) (a : PlaneCoord × I.R) :
    ContDiffOn ℝ ∞ (fun z : PlaneCoord => coreP g i (z, 0) a) (disk 2) := by
  have hm : ContDiff ℝ ∞ (fun z : PlaneCoord => ((z, (0 : I.R)), a)) :=
    (contDiff_id.prod contDiff_const).prod contDiff_const
  exact (contDiffOn_coreP hg i).comp hm.contDiffOn
    (fun z hz => ⟨mem_coreO_zero hg i hz, mem_univ _⟩)

theorem contDiffOn_coreA (hg : g.Good) (i : Fin g.c.m) (a : PlaneCoord) (c : I.R) :
    ContDiffOn ℝ ∞ (fun z => coreA g i z a c) (disk 2) := by
  set F : PlaneCoord × I.R → I.R := fun t => coreP g i t (a, 0) with hF
  have hFs : ContDiffOn ℝ ∞ F (coreO g i) := by
    have hm : ContDiff ℝ ∞ (fun t : PlaneCoord × I.R => (t, (a, (0 : I.R)))) :=
      contDiff_id.prod contDiff_const
    exact (contDiffOn_coreP hg i).comp hm.contDiffOn (fun t ht => ⟨ht, mem_univ _⟩)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) (coreO g i) :=
    hFs.fderiv_of_isOpen (isOpen_coreO hg i) (by simp)
  have hm : ContDiff ℝ ∞ (fun z : PlaneCoord => (z, (0 : I.R))) := contDiff_id.prod contDiff_const
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F (z, 0) (0, c)) (disk 2) :=
    (hD.comp hm.contDiffOn (fun z hz => mem_coreO_zero hg i hz)).clm_apply contDiffOn_const
  refine h1.congr fun z hz => ?_
  have hd : DifferentiableAt ℝ F (z, (0 : I.R)) :=
    (hFs.contDiffAt ((isOpen_coreO hg i).mem_nhds (mem_coreO_zero hg i hz))).differentiableAt
      (by simp)
  have h2 : HasFDerivAt (fun c' : I.R => F (z, c'))
      ((fderiv ℝ F (z, 0)).comp (ContinuousLinearMap.inr ℝ PlaneCoord I.R)) 0 :=
    hd.hasFDerivAt.comp (0 : I.R) (hasFDerivAt_prod_mk_right z (0 : I.R))
  show fderiv ℝ (fun c' : I.R => F (z, c')) 0 c = fderiv ℝ F (z, 0) (0, c)
  rw [h2.fderiv]
  rfl

theorem lin_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : (ι → ℝ) →ₗ[ℝ] E) (c : ι → ℝ) : T c = ∑ b, c b • T (Pi.single b 1) := by
  conv_lhs => rw [← Finset.univ_sum_single c]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← _root_.map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem plane_expand (v : PlaneCoord) : v = ∑ a : Fin 2, v a • planeDir a := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
  exact h.symm

theorem contDiffOn_coreJ_apply (hg : g.Good) (i : Fin g.c.m) {x : PlaneCoord → I.R}
    (hx : ContDiffOn ℝ ∞ x (disk 2)) (n : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (fun z => coreJ g i z (x z) n) (disk 2) := by
  have h : ContDiffOn ℝ ∞ (fun z => ∑ b, x z b • coreJ g i z (Pi.single b 1)) (disk 2) :=
    ContDiffOn.sum fun b _ =>
      (contDiffOn_pi.mp hx b).smul (contDiffOn_coreJ hg i (Pi.single b 1))
  refine (contDiffOn_pi.mp h n).congr fun z _ => ?_
  exact congrFun (lin_pi (coreJL g i z).toLinearMap (x z)) n

/-! ### The expansion of one component -/

/-- The index set of the products making up one component of the defect. -/
abbrev DefTerm (g : G I) :=
  (Fin 2 × Fin (Module.finrank ℝ I.V)) ⊕ (Fin 2 × Fin (Module.finrank ℝ I.V)) ⊕
  (Fin 2 × Fin (Module.finrank ℝ I.V)) ⊕ Fin (Module.finrank ℝ g.D.S.E) ⊕
  (Fin (Module.finrank ℝ g.D.S.E) × Fin I.r × Fin 2) ⊕
  (Fin (Module.finrank ℝ g.D.S.E) × Fin (Module.finrank ℝ I.V))

/-- The base point of the representative `lamK`. -/
def lamPt (g : G I) (zs : Fin I.r → PlaneCoord) (j : Fin 2) (t : g.D.P × PlaneCoord) :
    LamVar g × I.R :=
  (((t.1, t.2), (planeDir j, zs)), 0)

def dyUnit (g : G I) (s : Fin I.r) (a : Fin 2) : LamVar g × I.R :=
  (((0, 0), (0, Pi.single s (planeDir a))), 0)

def cUnit (g : G I) (b : Fin (Module.finrank ℝ I.V)) : LamVar g × I.R :=
  (((0, 0), (0, 0)), Pi.single b 1)

theorem lamPt_mem (hg : g.Good) (i : Fin g.c.m) (zs : Fin I.r → PlaneCoord)
    (hzs : ∀ s, zs s ∈ disk 2) (j : Fin 2) {t : g.D.P × PlaneCoord} (ht : t ∈ coreDomain g) :
    lamPt g zs j t ∈ lamS g i :=
  ⟨ht, hzs, mem_coreO_zero hg i ht.2⟩

theorem contDiffOn_lamK_pt (hg : g.Good) (e : g.D.S.E) (i : Fin g.c.m)
    (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (hzs : ∀ s, zs s ∈ disk 2)
    (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun t => lamK g e i l (lamPt g zs j t)) (coreDomain g) := by
  have hm : ContDiff ℝ ∞ (lamPt g zs j) :=
    ((contDiff_fst.prod contDiff_snd).prod contDiff_const).prod contDiff_const
  exact (contDiffOn_lamK hg e i l).comp hm.contDiffOn (fun t ht => lamPt_mem hg i zs hzs j ht)

theorem contDiffOn_dlamK_pt (hg : g.Good) (e : g.D.S.E) (i : Fin g.c.m)
    (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (hzs : ∀ s, zs s ∈ disk 2)
    (j : Fin 2) (u : LamVar g × I.R) :
    ContDiffOn ℝ ∞ (fun t => fderiv ℝ (lamK g e i l) (lamPt g zs j t) u) (coreDomain g) := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (lamK g e i l)) (lamS g i) :=
    (contDiffOn_lamK hg e i l).fderiv_of_isOpen (isOpen_lamS hg i) (by simp)
  have hm : ContDiff ℝ ∞ (lamPt g zs j) :=
    ((contDiff_fst.prod contDiff_snd).prod contDiff_const).prod contDiff_const
  exact (hD.comp hm.contDiffOn (fun t ht => lamPt_mem hg i zs hzs j ht)).clm_apply
    contDiffOn_const

/-- The coefficient of one term. -/
def coefF (g : G I) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord)
    (j : Fin 2) (n : Fin (Module.finrank ℝ I.V)) :
    DefTerm g → g.D.P × PlaneCoord → ℝ
  | .inl (m, c) => fun t =>
      (1/2 : ℝ) * (pullDiff g i j m t * coreJ g i t.2 (coreA g i t.2 (planeDir m) (Pi.single c 1)) n)
  | .inr (.inl (m, c)) => fun t =>
      (1/2 : ℝ) * (pullDiff g i j m t * coreJ g i t.2 (coreP g i (t.2, 0) (0, Pi.single c 1)) n)
  | .inr (.inr (.inl (m, c))) => fun t =>
      -((1/2 : ℝ) * (pullDiff g i j m t * coreJ g i t.2 (Pi.single c 1) n))
  | .inr (.inr (.inr (.inl k))) => fun t =>
      lamK g (Module.finBasis ℝ g.D.S.E k) i l (lamPt g zs j t) n -
        lamK g (Module.finBasis ℝ g.D.S.E k) i l (lamPt g zs j (0, t.2)) n
  | .inr (.inr (.inr (.inr (.inl (k, s, a))))) => fun t =>
      (Module.finBasis ℝ g.D.S.E).repr g.D.S.center.param k *
        (fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (lamPt g zs j t) (dyUnit g s a) n -
          fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (lamPt g zs j (0, t.2))
            (dyUnit g s a) n)
  | .inr (.inr (.inr (.inr (.inr (k, c))))) => fun t =>
      (Module.finBasis ℝ g.D.S.E).repr g.D.S.center.param k *
        (fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (lamPt g zs j t) (cUnit g c) n -
          fderiv ℝ (lamK g (Module.finBasis ℝ g.D.S.E k) i l) (lamPt g zs j (0, t.2))
            (cUnit g c) n)

theorem coefF_zero (g : G I) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m)
    (zs : Fin I.r → PlaneCoord) (j : Fin 2) (n : Fin (Module.finrank ℝ I.V)) (τ : DefTerm g)
    (z : PlaneCoord) : coefF g i l zs j n τ (0, z) = 0 := by
  rcases τ with ⟨m, c⟩ | ⟨m, c⟩ | ⟨m, c⟩ | k | ⟨k, s, a⟩ | ⟨k, c⟩ <;>
    simp [coefF, pullDiff_zero]

theorem contDiffOn_coefF (hg : g.Good) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m)
    (zs : Fin I.r → PlaneCoord) (hzs : ∀ s, zs s ∈ disk 2) (j : Fin 2)
    (n : Fin (Module.finrank ℝ I.V)) (τ : DefTerm g) :
    ContDiffOn ℝ ∞ (coefF g i l zs j n τ) (coreDomain g) := by
  have hsnd : MapsTo (fun t : g.D.P × PlaneCoord => t.2) (coreDomain g) (disk 2) :=
    fun t ht => ht.2
  have hpull : ∀ (m : Fin 2) (x : PlaneCoord → I.R), ContDiffOn ℝ ∞ x (disk 2) →
      ContDiffOn ℝ ∞ (fun t : g.D.P × PlaneCoord =>
        pullDiff g i j m t * coreJ g i t.2 (x t.2) n) (coreDomain g) :=
    fun m x hx => (contDiffOn_pullDiff hg i j m).mul
      ((contDiffOn_coreJ_apply hg i hx n).comp contDiff_snd.contDiffOn hsnd)
  rcases τ with ⟨m, c⟩ | ⟨m, c⟩ | ⟨m, c⟩ | k | ⟨k, s, a⟩ | ⟨k, c⟩
  · exact contDiffOn_const.mul (hpull m _ (contDiffOn_coreA hg i (planeDir m) (Pi.single c 1)))
  · exact contDiffOn_const.mul (hpull m _ (contDiffOn_coreP_zero hg i (0, Pi.single c 1)))
  · exact (contDiffOn_const.mul (hpull m (fun _ => Pi.single c 1) contDiffOn_const)).neg
  · exact contDiffOn_pi.mp
      (contDiffOn_sub_zero hg
        (contDiffOn_lamK_pt hg (Module.finBasis ℝ g.D.S.E k) i l zs hzs j)) n
  · exact contDiffOn_const.mul (contDiffOn_pi.mp
      (contDiffOn_sub_zero hg
        (contDiffOn_dlamK_pt hg (Module.finBasis ℝ g.D.S.E k) i l zs hzs j (dyUnit g s a))) n)
  · exact contDiffOn_const.mul (contDiffOn_pi.mp
      (contDiffOn_sub_zero hg
        (contDiffOn_dlamK_pt hg (Module.finBasis ℝ g.D.S.E k) i l zs hzs j (cUnit g c))) n)

/-- The datum of one term. `V` is the core field and `F m` the frame components of the given
one-form. -/
def datF (g : G I) (V : PlaneCoord → I.R) (F : Fin 2 → PlaneCoord → I.R) (e : g.D.S.E)
    (dy : Fin I.r → PlaneCoord) : DefTerm g → PlaneCoord → ℝ
  | .inl (_, c) => fun z => V z c
  | .inr (.inl (m, c)) => fun z => fderiv ℝ (fun x => V x c) z (planeDir m)
  | .inr (.inr (.inl (m, c))) => fun z => F m z c
  | .inr (.inr (.inr (.inl k))) => fun _ => (Module.finBasis ℝ g.D.S.E).repr e k
  | .inr (.inr (.inr (.inr (.inl (_, s, a))))) => fun _ => dy s a
  | .inr (.inr (.inr (.inr (.inr (_, c))))) => fun z => V z c

theorem lam_dir (g : G I) (dy : Fin I.r → PlaneCoord) (c : I.R)
    (T : LamVar g × I.R →L[ℝ] I.R) :
    T (((0, 0), (0, dy)), c) =
      (∑ s, ∑ a, dy s a • T (dyUnit g s a)) + ∑ b, c b • T (cUnit g b) := by
  have h1 : ((((0, 0), (0, dy)), c) : LamVar g × I.R) =
      (((0, 0), (0, dy)), (0 : I.R)) + (((0, 0), (0, 0)), c) := by
    simp [Prod.mk_add_mk]
  rw [h1, map_add]
  congr 1
  · let Ld : (Fin I.r → PlaneCoord) →ₗ[ℝ] LamVar g × I.R :=
      (LinearMap.inl ℝ (LamVar g) I.R).comp
        ((LinearMap.inr ℝ (g.D.P × PlaneCoord) (PlaneCoord × (Fin I.r → PlaneCoord))).comp
          (LinearMap.inr ℝ PlaneCoord (Fin I.r → PlaneCoord)))
    have h2 : ∀ x : Fin I.r → PlaneCoord, (((0, 0), (0, x)), (0 : I.R)) = Ld x :=
      fun x => rfl
    have h3 : dy = ∑ s, ∑ a, dy s a • (Pi.single s (planeDir a) : Fin I.r → PlaneCoord) := by
      conv_lhs => rw [← Finset.univ_sum_single dy]
      refine Finset.sum_congr rfl fun s _ => ?_
      conv_lhs => rw [plane_expand (dy s)]
      rw [show (Pi.single s (∑ a, dy s a • planeDir a) : Fin I.r → PlaneCoord) =
          ∑ a, Pi.single s (dy s a • planeDir a) from
        map_sum (AddMonoidHom.single (fun _ : Fin I.r => PlaneCoord) s) _ _]
      refine Finset.sum_congr rfl fun a _ => ?_
      funext t
      by_cases h : t = s
      · subst h
        simp only [Pi.single_eq_same, Pi.smul_apply]
      · simp only [Pi.single_eq_of_ne h, Pi.smul_apply, smul_zero]
    rw [h2 dy]
    conv_lhs => rw [h3]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.map_smul, _root_.map_smul]
    rfl
  · let Lc : I.R →ₗ[ℝ] LamVar g × I.R := LinearMap.inr ℝ (LamVar g) I.R
    exact lin_pi (T.toLinearMap.comp Lc) c

theorem lam_diff (g : G I) (i : Fin g.c.m) (l : Fin I.r → Fin g.c.m)
    (zs : Fin I.r → PlaneCoord) (p : g.D.P) (z : PlaneCoord) (j : Fin 2) (e : g.D.S.E) (c : I.R)
    (dy : Fin I.r → PlaneCoord) (V : PlaneCoord → I.R) (hV : V z = c)
    (F : Fin 2 → PlaneCoord → I.R) (n : Fin (Module.finrank ℝ I.V)) :
    coreLam g l zs i p z (planeDir j) e c dy n - coreLam g l zs i 0 z (planeDir j) e c dy n =
      (∑ k, coefF g i l zs j n (.inr (.inr (.inr (.inl k)))) (p, z) *
          datF g V F e dy (.inr (.inr (.inr (.inl k)))) z) +
      ((∑ q : Fin (Module.finrank ℝ g.D.S.E) × Fin I.r × Fin 2,
          coefF g i l zs j n (.inr (.inr (.inr (.inr (.inl q))))) (p, z) *
            datF g V F e dy (.inr (.inr (.inr (.inr (.inl q))))) z) +
        ∑ q : Fin (Module.finrank ℝ g.D.S.E) × Fin (Module.finrank ℝ I.V),
          coefF g i l zs j n (.inr (.inr (.inr (.inr (.inr q))))) (p, z) *
            datF g V F e dy (.inr (.inr (.inr (.inr (.inr q))))) z) := by
  set b := Module.finBasis ℝ g.D.S.E with hb
  set P : Fin (Module.finrank ℝ g.D.S.E) → ℝ := fun k => b.repr g.D.S.center.param k with hP
  set Tp : Fin (Module.finrank ℝ g.D.S.E) → (LamVar g × I.R →L[ℝ] I.R) :=
    fun k => fderiv ℝ (lamK g (b k) i l) (lamPt g zs j (p, z)) with hTp
  set T0 : Fin (Module.finrank ℝ g.D.S.E) → (LamVar g × I.R →L[ℝ] I.R) :=
    fun k => fderiv ℝ (lamK g (b k) i l) (lamPt g zs j (0, z)) with hT0
  have hdy : (∑ q : Fin (Module.finrank ℝ g.D.S.E) × Fin I.r × Fin 2,
        coefF g i l zs j n (.inr (.inr (.inr (.inr (.inl q))))) (p, z) *
          datF g V F e dy (.inr (.inr (.inr (.inr (.inl q))))) z) =
      ∑ k, ∑ s, ∑ a, (P k * (Tp k (dyUnit g s a) n - T0 k (dyUnit g s a) n)) * dy s a := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  have hc : (∑ q : Fin (Module.finrank ℝ g.D.S.E) × Fin (Module.finrank ℝ I.V),
        coefF g i l zs j n (.inr (.inr (.inr (.inr (.inr q))))) (p, z) *
          datF g V F e dy (.inr (.inr (.inr (.inr (.inr q))))) z) =
      ∑ k, ∑ d, (P k * (Tp k (cUnit g d) n - T0 k (cUnit g d) n)) * V z d := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hdy, hc]
  unfold coreLam
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show (b.repr e k • lamK g (b k) i l (lamPt g zs j (p, z)) +
        P k • Tp k (((0, 0), (0, dy)), c)) n -
      (b.repr e k • lamK g (b k) i l (lamPt g zs j (0, z)) +
        P k • T0 k (((0, 0), (0, dy)), c)) n =
    (lamK g (b k) i l (lamPt g zs j (p, z)) n - lamK g (b k) i l (lamPt g zs j (0, z)) n) *
        b.repr e k +
      ((∑ s, ∑ a, (P k * (Tp k (dyUnit g s a) n - T0 k (dyUnit g s a) n)) * dy s a) +
        ∑ d, (P k * (Tp k (cUnit g d) n - T0 k (cUnit g d) n)) * V z d)
  have e1 : (∑ s, ∑ a, (P k * (Tp k (dyUnit g s a) n - T0 k (dyUnit g s a) n)) * dy s a) =
      P k * (∑ s, ∑ a, dy s a * Tp k (dyUnit g s a) n) -
        P k * (∑ s, ∑ a, dy s a * T0 k (dyUnit g s a) n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have e2 : (∑ d, (P k * (Tp k (cUnit g d) n - T0 k (cUnit g d) n)) * V z d) =
      P k * (∑ d, c d * Tp k (cUnit g d) n) - P k * (∑ d, c d * T0 k (cUnit g d) n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hV]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [e1, e2, lam_dir g dy c (Tp k), lam_dir g dy c (T0 k)]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  ring

theorem jet_diff (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (p : g.D.P) (j : Fin 2)
    (V : PlaneCoord → I.R) (hV : DifferentiableAt ℝ V z)
    (F : Fin 2 → PlaneCoord → I.R) (e : g.D.S.E) (dy : Fin I.r → PlaneCoord)
    (n : Fin (Module.finrank ℝ I.V)) :
    (1/2 : ℝ) * coreJ g i z
        (∑ m, pullDiff g i j m (p, z) • (coreL g i z V (planeDir m) - F m z)) n =
      (∑ q : Fin 2 × Fin (Module.finrank ℝ I.V),
          coefF g i l zs j n (.inl q) (p, z) * datF g V F e dy (.inl q) z) +
      ((∑ q : Fin 2 × Fin (Module.finrank ℝ I.V),
          coefF g i l zs j n (.inr (.inl q)) (p, z) * datF g V F e dy (.inr (.inl q)) z) +
        ∑ q : Fin 2 × Fin (Module.finrank ℝ I.V),
          coefF g i l zs j n (.inr (.inr (.inl q))) (p, z) *
            datF g V F e dy (.inr (.inr (.inl q))) z) := by
  have hdV : ∀ m : Fin 2, fderiv ℝ V z (planeDir m) =
      fun c => fderiv ℝ (fun x => V x c) z (planeDir m) := by
    intro m
    funext c
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ)
      c).hasFDerivAt.comp z hV.hasFDerivAt
    have h' : HasFDerivAt (fun x => V x c)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ)
          c).comp (fderiv ℝ V z)) z := h
    rw [h'.fderiv]
    rfl
  have hA : ∀ m : Fin 2, coreA g i z (planeDir m) (V z) =
      ∑ c, V z c • coreA g i z (planeDir m) (Pi.single c 1) := fun m =>
    lin_pi (fderiv ℝ (fun c' => coreP g i (z, c') (planeDir m, 0)) 0).toLinearMap (V z)
  have hP : ∀ m : Fin 2, coreP g i (z, 0) (0, fderiv ℝ V z (planeDir m)) =
      ∑ c, fderiv ℝ (fun x => V x c) z (planeDir m) • coreP g i (z, 0) (0, Pi.single c 1) := by
    intro m
    let T : I.R →ₗ[ℝ] I.R :=
      { toFun := fun a => coreP g i (z, 0) (0, a)
        map_add' := fun a b => by
          show coreP g i (z, 0) (0, a + b) = coreP g i (z, 0) (0, a) + coreP g i (z, 0) (0, b)
          rw [← coreP_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r a => by
          show coreP g i (z, 0) (0, r • a) = r • coreP g i (z, 0) (0, a)
          rw [← coreP_smul, Prod.smul_mk, smul_zero] }
    have h := lin_pi T (fderiv ℝ V z (planeDir m))
    simp only [hdV m] at h ⊢
    exact h
  have hFm : ∀ m : Fin 2, F m z = ∑ c, F m z c • (Pi.single c (1:ℝ) : I.R) := fun m =>
    lin_pi (LinearMap.id : I.R →ₗ[ℝ] I.R) (F m z)
  have key : coreJ g i z (∑ m, pullDiff g i j m (p, z) • (coreL g i z V (planeDir m) - F m z)) =
      ∑ m, pullDiff g i j m (p, z) •
        ((∑ c, V z c • coreJ g i z (coreA g i z (planeDir m) (Pi.single c 1))) +
          (∑ c, fderiv ℝ (fun x => V x c) z (planeDir m) •
            coreJ g i z (coreP g i (z, 0) (0, Pi.single c 1))) -
          ∑ c, F m z c • coreJ g i z (Pi.single c 1)) := by
    rw [← coreJL_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [_root_.map_smul, map_sub]
    congr 1
    unfold coreL
    rw [hA m, hP m]
    conv_lhs => rw [hFm m]
    rw [map_add, map_sum, map_sum, map_sum]
    simp only [_root_.map_smul, coreJL_apply]
  rw [key]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    Fintype.sum_prod_type, coefF, datF]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_sub, mul_add, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun c _ => by ring
  · congr 1
    · exact Finset.sum_congr rfl fun c _ => by ring
    · exact Finset.sum_congr rfl fun c _ => by ring

/-- One component of the defect is the sum of all the products. -/
theorem defect_sum (hg : g.Good) (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2)
    (l : Fin I.r → Fin g.c.m) (zs : Fin I.r → PlaneCoord) (p : g.D.P) (j : Fin 2)
    (V : PlaneCoord → I.R) (hV : DifferentiableAt ℝ V z)
    (F : Fin 2 → PlaneCoord → I.R) (e : g.D.S.E) (dy : Fin I.r → PlaneCoord)
    (n : Fin (Module.finrank ℝ I.V)) :
    (1/2 : ℝ) * coreJ g i z
        (∑ m, pullDiff g i j m (p, z) • (coreL g i z V (planeDir m) - F m z)) n +
      (coreLam g l zs i p z (planeDir j) e (V z) dy n -
        coreLam g l zs i 0 z (planeDir j) e (V z) dy n) =
      ∑ τ : DefTerm g, coefF g i l zs j n τ (p, z) * datF g V F e dy τ z := by
  rw [jet_diff hg i hz l zs p j V hV F e dy n,
    lam_diff g i l zs p z j e (V z) dy V rfl F n]
  simp only [Fintype.sum_sum_type]
  ring

/-! ### Bounds for the data -/

theorem cylSq_nonneg_any {ι : Type} [Fintype ι] {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {s : ℝ} (h : CylSq src k δ a f v s) : 0 ≤ s := by
  by_cases ha : a = 0 <;> simp only [CylSq, ha, ↓reduceIte] at h
  · rcases h with ⟨x, y, ⟨_, _, _, hx⟩, ⟨_, _, _, hy⟩, rfl⟩
    exact add_nonneg
      (Fibres.Spaces.Sobolev.hasPieceNormSq_nonneg_and_const hx).1
      (Fibres.Spaces.Sobolev.hasPieceNormSq_nonneg_and_const hy).1
  · rcases h with ⟨c, _, _, _, hs⟩
    exact (Fibres.Spaces.Sobolev.hasPieceNormSq_nonneg_and_const hs).1

theorem source_core_le {p : g.D.P} {v : g.Field p} {e : g.D.S.E} {r : ℝ}
    (h : g.SourceSq p v e r) (i : Fin g.c.m) :
    ∃ a, a ≤ r ∧ CompactSq g.D.k (g.coreField p v i) a := by
  obtain ⟨-, a, b, ha, hb, hr⟩ := h
  refine ⟨a i, ?_, ha i⟩
  have h1 : a i ≤ ∑ i, a i := Finset.single_le_sum
    (fun i _ => Fibres.Spaces.Sobolev.compactSq_nonneg (ha i)) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => cylSq_nonneg_any (hb j)
  have h3 : 0 ≤ ‖e‖ ^ 2 := sq_nonneg _
  linarith

theorem target_core_le {p : g.D.P} {h : g.Form p} {r : ℝ} (ht : g.TargetSq p h r)
    (i : Fin g.c.m) : ∃ a, a ≤ r ∧ CompactSq (g.D.k - 1) (g.coreForm p h i) a := by
  obtain ⟨-, a, b, ha, hb, hr⟩ := ht
  refine ⟨a i, ?_, ha i⟩
  have h1 : a i ≤ ∑ i, a i := Finset.single_le_sum
    (fun i _ => Fibres.Spaces.Sobolev.compactSq_nonneg (ha i)) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => cylSq_nonneg_any (hb j)
  linarith

/-- Coordinates in a finite basis are bounded by multiples of the norm. -/
theorem exists_repr_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ K : Fin (Module.finrank ℝ E) → ℝ, (∀ k, 0 ≤ K k) ∧
      ∀ (k) (e : E), |(Module.finBasis ℝ E).repr e k| ≤ K k * ‖e‖ :=
  ⟨fun k => ‖LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k)‖,
    fun _ => norm_nonneg _, fun k e =>
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k)).le_opNorm e⟩

/-- The constant of one datum, relative to the square of the norm of `ξ` and `η`. -/
def datConst (g : G I) (CA CE : ℝ) (K : Fin (Module.finrank ℝ g.D.S.E) → ℝ)
    (M : Fin I.r → I.R →L[ℝ] PlaneCoord) : DefTerm g → ℝ
  | .inl _ => CA ^ 2
  | .inr (.inl _) => CA ^ 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl k))) => (K k * CE * CA) ^ 2 * (volume (disk 1)).toReal
  | .inr (.inr (.inr (.inr (.inl (_, s, _))))) =>
      (‖M s‖ * CE * CA) ^ 2 * (volume (disk 1)).toReal
  | .inr (.inr (.inr (.inr (.inr _)))) => CA ^ 2

theorem datConst_nonneg (g : G I) (CA CE : ℝ) (K : Fin (Module.finrank ℝ g.D.S.E) → ℝ)
    (M : Fin I.r → I.R →L[ℝ] PlaneCoord) (τ : DefTerm g) : 0 ≤ datConst g CA CE K M τ := by
  rcases τ with x | x | x | k | ⟨k, s, a⟩ | ⟨k, c⟩
  · exact sq_nonneg _
  · exact sq_nonneg _
  · exact zero_le_one
  · exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  · exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  · exact sq_nonneg _

theorem jetBound_datF (hk : 4 ≤ g.D.k) {CA CE N : ℝ} (hCA : 0 ≤ CA) (hCE : 0 ≤ CE)
    (hN : 0 ≤ N) {K : Fin (Module.finrank ℝ g.D.S.E) → ℝ} (hK0 : ∀ k, 0 ≤ K k)
    {M : Fin I.r → I.R →L[ℝ] PlaneCoord} {V : PlaneCoord → I.R}
    {F : Fin 2 → PlaneCoord → I.R} {e : g.D.S.E} {dy : Fin I.r → PlaneCoord}
    (hVc : ContinuousOn V (disk 2))
    (hV : ∀ c, JetBound g.D.k (fun x => V x c) (CA ^ 2 * N ^ 2))
    (hF : ∀ m c, JetBound (g.D.k - 1) (fun x => F m x c) (N ^ 2))
    (hK : ∀ k, |(Module.finBasis ℝ g.D.S.E).repr e k| ≤ K k * ‖e‖)
    (he : ‖e‖ ≤ CE * (CA * N)) (hdy : ∀ s, ‖dy s‖ ≤ ‖M s‖ * (CE * (CA * N))) (τ : DefTerm g) :
    JetBound (g.D.k - 1) (datF g V F e dy τ) (datConst g CA CE K M τ * N ^ 2) := by
  have hk1 : g.D.k - 1 + 1 = g.D.k := by omega
  have hsq : ∀ {x y : ℝ}, |x| ≤ y → x ^ 2 ≤ y ^ 2 := by
    intro x y h
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hconst : ∀ (c B : ℝ), |c| ≤ B * N →
      JetBound (g.D.k - 1) (fun _ => c) (B ^ 2 * (volume (disk 1)).toReal * N ^ 2) := by
    intro c B hc
    refine (jetBound_const (g.D.k - 1) c).mono ?_
    have h1 : c ^ 2 ≤ (B * N) ^ 2 := hsq hc
    calc c ^ 2 * (volume (disk 1)).toReal
        ≤ (B * N) ^ 2 * (volume (disk 1)).toReal :=
          mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
      _ = B ^ 2 * (volume (disk 1)).toReal * N ^ 2 := by ring
  rcases τ with ⟨m, c⟩ | ⟨m, c⟩ | ⟨m, c⟩ | k | ⟨k, s, a⟩ | ⟨k, c⟩
  · exact (hV c).mono_order (show g.D.k - 1 ≤ g.D.k by omega)
  · have h : JetBound (g.D.k - 1 + 1) (fun x => V x c) (CA ^ 2 * N ^ 2) := by
      rw [hk1]; exact hV c
    have hC1 : ContDiffOn ℝ (1:ℕ) (fun x => V x c) (disk 1) :=
      contDiffOn_one_of_jetBound (show 3 ≤ g.D.k by omega) (hV c)
        ((continuous_apply c).comp_continuousOn (hVc.mono unitDisk_subset))
    exact h.deriv hC1 m
  · refine (hF m c).mono ?_
    show N ^ 2 ≤ 1 * N ^ 2
    rw [one_mul]
  · refine hconst _ (K k * CE * CA) ?_
    refine (hK k).trans ?_
    calc K k * ‖e‖ ≤ K k * (CE * (CA * N)) := mul_le_mul_of_nonneg_left he (hK0 k)
      _ = K k * CE * CA * N := by ring
  · refine hconst _ (‖M s‖ * CE * CA) ?_
    have h1 : |dy s a| ≤ ‖M s‖ * (CE * (CA * N)) := by
      refine le_trans ?_ (hdy s)
      rw [EuclideanSpace.norm_eq]
      refine Real.abs_le_sqrt ?_
      have h2 : ‖dy s a‖ ^ 2 ≤ ∑ i, ‖dy s i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖dy s i‖ ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ a)
      rwa [Real.norm_eq_abs, sq_abs] at h2
    exact h1.trans_eq (by ring)
  · exact (hV c).mono_order (show g.D.k - 1 ≤ g.D.k by omega)

/-! ### The limit -/

theorem eventually_norm_smul_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ s in 𝓝 (0:ℝ), ‖s • x‖ ≤ r := by
  have h : Tendsto (fun s : ℝ => ‖s • x‖) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous (fun s : ℝ => ‖s • x‖) := (continuous_id.smul continuous_const).norm
    have h2 := h1.tendsto 0
    simp only [zero_smul, norm_zero] at h2
    exact h2
  exact h.eventually (eventually_le_nhds hr)

set_option maxHeartbeats 2000000 in
theorem coreDefectLimit : CoreDefectLimit := by
  intro I g w σ hg hw _ hbf A hA ε hε
  obtain ⟨Cb, hCb, hbf⟩ := hbf
  obtain ⟨l, zs, M, hzs1, -, hder, hmove⟩ := exists_moving_points hg w hw
  obtain ⟨CE, rE, hCE, hrE, hE⟩ := hw.2.2.2.2.1
  have hev := hw.2.2.2.2.2
  have hzs : ∀ s, zs s ∈ disk 2 := fun s => unitDisk_subset (hzs1 s)
  have hk : 6 ≤ g.D.k := six_le_k hg
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := zero_mem_omega hg
  obtain ⟨K, hK0, hK⟩ := exists_repr_bound g.D.S.E
  set CA : ℝ := ‖A‖ * Cb with hCA
  have hCA0 : 0 ≤ CA := mul_nonneg (norm_nonneg _) hCb.le
  set S : ℝ := ∑ τ : DefTerm g, datConst g CA CE K M τ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun τ _ => datConst_nonneg g CA CE K M τ
  set Cst : ℝ := (g.c.m : ℝ) * ((∑ j ∈ Finset.range (g.D.k - 1 + 1), (2:ℝ) ^ j) *
      (Fintype.card (Fin 2 × Fin (Module.finrank ℝ I.V)) : ℝ) *
      ((Fintype.card (DefTerm g) : ℝ) * ((4:ℝ) ^ (g.D.k - 1) * S))) with hCst
  have hCst0 : 0 ≤ Cst := by
    rw [hCst]
    have h2 : (0:ℝ) ≤ ∑ j ∈ Finset.range (g.D.k - 1 + 1), (2:ℝ) ^ j :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h4 : (0:ℝ) ≤ (4:ℝ) ^ (g.D.k - 1) := by positivity
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg h2 (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h4 hS0)))
  set δ : ℝ := Real.sqrt (ε / (Cst + 1)) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  have hδ2 : δ ^ 2 = ε / (Cst + 1) :=
    Real.sq_sqrt (div_nonneg hε.le (by linarith))
  have hsmall : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ (i : Fin g.c.m) (j : Fin 2)
      (n : Fin (Module.finrank ℝ I.V)) (τ : DefTerm g),
      ContDiffOn ℝ ∞ (fun y => coefF g i l zs j n τ (p, y)) (disk 1) ∧
        ∀ v : List (Fin 2), v.length ≤ g.D.k - 1 → ∀ x ∈ disk 1,
          |dirDerivWord v (fun y => coefF g i l zs j n τ (p, y)) x| ≤ δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun n => eventually_all.mpr fun τ => ?_
    exact eventually_small_dirDerivWord (isOpen_coreDomain hg)
      (contDiffOn_coefF hg i l zs hzs j n τ) (fun x hx => ⟨h0Ω, hx⟩)
      (fun x _ => coefF_zero g i l zs j n τ x) (g.D.k - 1) hδ
  filter_upwards [hsmall, hev, hmove, hE, hbf, (isOpen_omega hg).mem_nhds h0Ω] with
    p hp1 hp2 hp3 hp4 hp5 hp6
  intro η a ha
  have h0 := hev.self_of_nhds
  have hE0 := hE.self_of_nhds
  have hmove0 := hmove.self_of_nhds
  set ξ : (w.f 0).X := A (w.back p η) with hξ
  set ζ : (w.f p).X := w.forward p ξ with hζ
  have hξD : (w.f 0).D ξ = w.back p η := hA.1 _
  have hξn : ‖ξ‖ ≤ CA * ‖η‖ := by
    calc ‖ξ‖ ≤ ‖A‖ * ‖w.back p η‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (Cb * ‖η‖) := mul_le_mul_of_nonneg_left
        ((w.back p).le_of_opNorm_le hp5.1 η) (norm_nonneg _)
      _ = CA * ‖η‖ := by rw [hCA]; ring
  have hξ2 : ‖ξ‖ ^ 2 ≤ CA ^ 2 * ‖η‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hξn 2
  have hsrc : g.SourceSq 0 (w.fld 0 ξ) (w.coeff 0 ξ) (‖ξ‖ ^ 2) := h0.1.2.2.1 ξ
  have htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2) := hp2.1.2.2.2.1 η
  have hVc : ∀ i, ContinuousOn (g.coreField 0 (w.fld 0 ξ) i) (disk 2) := by
    intro i
    obtain ⟨a0, -, h⟩ := source_core_le hsrc i
    exact h.1
  have hVj : ∀ i c, JetBound g.D.k (fun x => g.coreField 0 (w.fld 0 ξ) i x c)
      (CA ^ 2 * ‖η‖ ^ 2) := by
    intro i c
    obtain ⟨a0, ha0, h⟩ := source_core_le hsrc i
    exact (jetBound_of_compactSq h c).mono (ha0.trans hξ2)
  have hVd : ∀ i, ContDiffOn ℝ (1:ℕ) (g.coreField 0 (w.fld 0 ξ) i) (disk 1) := by
    intro i
    exact contDiffOn_pi.mpr fun c =>
      contDiffOn_one_of_jetBound (show 3 ≤ g.D.k by omega) (hVj i c)
        ((continuous_apply c).comp_continuousOn ((hVc i).mono unitDisk_subset))
  have hFj : ∀ i (m : Fin 2) (c : Fin (Module.finrank ℝ I.V)),
      JetBound (g.D.k - 1) (fun x => g.coreForm p (w.form p η) i x (m, c)) (‖η‖ ^ 2) := by
    intro i m c
    obtain ⟨aF, haF, h⟩ := target_core_le htgt i
    exact (jetBound_of_compactSq h (m, c)).mono haF
  have he : ‖w.coeff 0 ξ‖ ≤ CE * (CA * ‖η‖) :=
    (hE0 ξ).2.1.trans (mul_le_mul_of_nonneg_left hξn hCE.le)
  set dy : Fin I.r → PlaneCoord := fun s => M s (g.coreField 0 (w.fld 0 ξ) (l s) (zs s)) with hdy
  have hdyn : ∀ s, ‖dy s‖ ≤ ‖M s‖ * (CE * (CA * ‖η‖)) := by
    intro s
    have h1 := (hE0 ξ).2.2.1 (l s) (zs s) (hzs1 s) 0 (by omega)
    rw [norm_iteratedFDeriv_zero] at h1
    refine (M s).le_opNorm_of_le ?_
    exact h1.trans (mul_le_mul_of_nonneg_left hξn hCE.le)
  obtain ⟨y, hsol, hyd⟩ := hder ξ (fun s =>
    (hVd (l s)).contDiffAt (isOpen_unitDisk.mem_nhds (hzs1 s)))
  have hcore : ∀ i z, z ∈ disk 2 →
      g.coreField p (w.fld p ζ) i z = g.coreField 0 (w.fld 0 ξ) i z := (hp2.2.2.2.1 ξ).2.1
  have hcoeff : w.coeff p ζ = w.coeff 0 ξ := (hp2.2.2.2.1 ξ).1
  have hres : ∀ᶠ s in 𝓝 (0:ℝ), w.ResidueAt p (s • ζ) ((w.f p).F (s • ζ)) := by
    filter_upwards [eventually_norm_smul_le ζ hrE] with s hs
    exact hp2.2.1.1 _ ((hp4 (s • ζ)).1 hs)
  have hres0 : ∀ᶠ s in 𝓝 (0:ℝ), w.ResidueAt 0 (s • ξ) ((w.f 0).F (s • ξ)) := by
    filter_upwards [eventually_norm_smul_le ξ hrE] with s hs
    exact h0.2.1.1 _ ((hE0 (s • ξ)).1 hs)
  have hpts := hp3 ξ y hsol ζ hcore
  have hpts0 := hmove0 ξ y hsol ξ (fun _ _ _ => rfl)
  -- one component of the defect
  have hcomp : ∀ (i : Fin g.c.m) (q : Fin 2 × Fin (Module.finrank ℝ I.V)),
      JetBound (g.D.k - 1)
        (fun x => g.coreForm p (w.form p ((w.f p).D ζ - η)) i x q)
        ((Fintype.card (DefTerm g) : ℝ) * ((4:ℝ) ^ (g.D.k - 1) * δ ^ 2 * (S * ‖η‖ ^ 2))) := by
    rintro i ⟨j, n⟩
    set F : Fin 2 → PlaneCoord → I.R := fun m x c => g.coreForm p (w.form p η) i x (m, c) with hF
    have hterm : ∀ τ : DefTerm g, JetBound (g.D.k - 1)
        (fun x => coefF g i l zs j n τ (p, x) *
          datF g (g.coreField 0 (w.fld 0 ξ) i) F (w.coeff 0 ξ) dy τ x)
        ((4:ℝ) ^ (g.D.k - 1) * δ ^ 2 * (datConst g CA CE K M τ * ‖η‖ ^ 2)) := by
      intro τ
      exact (jetBound_datF (show 4 ≤ g.D.k by omega) hCA0 hCE.le (norm_nonneg η) hK0 (hVc i)
        (hVj i) (hFj i) (fun k => hK k (w.coeff 0 ξ)) he hdyn τ).mul_smooth (hp1 i j n τ).1 (hp1 i j n τ).2
    have hsum := JetBound.sum (Finset.univ : Finset (DefTerm g)) _ _ (fun τ _ => hterm τ)
    rw [Finset.card_univ, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    refine hsum.congr fun z hz => ?_
    dsimp only
    have hz2 : z ∈ disk 2 := unitDisk_subset hz
    have hV : DifferentiableAt ℝ (g.coreField 0 (w.fld 0 ξ) i) z :=
      ((hVd i).contDiffAt (isOpen_unitDisk.mem_nhds hz)).differentiableAt le_rfl
    have hXp := core_linearization hg w l zs hzs hp6 (ξ := ξ) (ζ := ζ) hcoeff hcore hres i hz2
      (planeDir j)
      (hp2.2.1.2.2.2 ζ (g.c.patch p i z) (pos_mem_reg hg hp6 i hz2) (dpatch g p i z (planeDir j)))
      hV hsol.1 hyd hpts
    have hX0 := core_linearization hg w l zs hzs h0Ω (ξ := ξ) (ζ := ξ) rfl (fun _ _ _ => rfl)
      hres0 i hz2 (planeDir j)
      (h0.2.1.2.2.2 ξ (g.c.patch 0 i z) (pos_mem_reg hg h0Ω i hz2) (dpatch g 0 i z (planeDir j)))
      hV hsol.1 hyd hpts0
    have hη := htgt.1 (g.c.patch p i z)
    have hlin : ∃ m : ℂ →ₗ[ℝ] I.V, w.form p η (g.c.patch p i z) = ⇑m := hη.1
    have hu : g.u p ((g.D.norm p).ν (g.c.patch p i z)) = coreU g i z :=
      (hg.2.2.2.2.1.2.2 p hp6).2.1 i z hz2
    have hanti : ∀ b : ℂ, w.form p η (g.c.patch p i z) (Complex.I * b) =
        -I.J.ac.endo (coreU g i z) (w.form p η (g.c.patch p i z) b) := by
      intro b
      rw [← hu]
      exact hη.2.2 b
    have hdef := core_defect hg w l zs hp6 i hz2 ξ η hξD (hp2.2.2.2.2 η) hanti hlin
      (planeDir j) dy _ hXp hX0
    -- rewrite the right hand side
    have hΔ : pullJ g p i z (planeDir j) - pullJ g 0 i z (planeDir j) =
        ∑ m, pullDiff g i j m (p, z) • planeDir m :=
      plane_expand _
    let T : PlaneCoord →ₗ[ℝ] I.R :=
      { toFun := coreL g i z (g.coreField 0 (w.fld 0 ξ) i)
        map_add' := coreL_add hg i hz2 _
        map_smul' := coreL_smul hg i hz2 _ }
    have h1 : coreL g i z (g.coreField 0 (w.fld 0 ξ) i)
          (∑ m, pullDiff g i j m (p, z) • planeDir m) =
        ∑ m, pullDiff g i j m (p, z) •
          coreL g i z (g.coreField 0 (w.fld 0 ξ) i) (planeDir m) := by
      show T (∑ m, pullDiff g i j m (p, z) • planeDir m) =
        ∑ m, pullDiff g i j m (p, z) • T (planeDir m)
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => _root_.map_smul T _ _
    have h2 : g.frame i z (w.form p η (g.c.patch p i z)
          (dpatch g p i z (∑ m, pullDiff g i j m (p, z) • planeDir m))) =
        ∑ m, pullDiff g i j m (p, z) • F m z := by
      obtain ⟨lm, hlm⟩ := hlin
      have hFm : ∀ m, F m z = g.frame i z (lm (dpatch g p i z (planeDir m))) := by
        intro m
        show g.frame i z (w.form p η (g.c.patch p i z) (dpatch g p i z (planeDir m))) = _
        rw [hlm]
      simp only [hFm, hlm, map_sum, _root_.map_smul]
    have h3 : g.coreForm p (w.form p ((w.f p).D ζ - η)) i z (j, n) =
        (g.frame i z (w.form p ((w.f p).D ζ) (g.c.patch p i z) (dpatch g p i z (planeDir j))) -
          g.frame i z (w.form p η (g.c.patch p i z) (dpatch g p i z (planeDir j)))) n := by
      show g.frame i z (w.form p ((w.f p).D ζ - η) (g.c.patch p i z)
        (dpatch g p i z (planeDir j))) n = _
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, map_sub]
    rw [h3, hdef, hΔ, h1, h2, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    exact (defect_sum hg i hz2 l zs p j _ hV F (w.coeff 0 ξ) dy n).symm
  have hi : ∀ i, a i ≤ (∑ j ∈ Finset.range (g.D.k - 1 + 1), (2:ℝ) ^ j) *
      (Fintype.card (Fin 2 × Fin (Module.finrank ℝ I.V)) : ℝ) *
      ((Fintype.card (DefTerm g) : ℝ) * ((4:ℝ) ^ (g.D.k - 1) * δ ^ 2 * (S * ‖η‖ ^ 2))) :=
    fun i => compactSq_le_of_jetBound (ha i) (hcomp i)
  have hsum : ∑ i, a i ≤ Cst * δ ^ 2 * ‖η‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCst]
    ring
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [hδ2, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- The statement requested by the card. -/
theorem Basic.proved : CoreDefectLimit := coreDefectLimit

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
