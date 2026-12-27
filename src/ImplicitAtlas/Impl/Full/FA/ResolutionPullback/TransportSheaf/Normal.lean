import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Sheaf

/-!
# Compatibility with the comparison of a pulled back identification

Normal models of the target atlas are pulled back to normal models of the source atlas, and the
two decompositions of the orientation lines are natural for the identification.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap obsAbstract
  inverseCross_symm_heq)

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- Naturality of the point transport followed by the inverse of the point product. -/
theorem chartNat (l : HA.RelativeShuffleLeibniz R) (exA exB : HA.PointExcision R)
    {Z Z' U U' V V' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] [TopologicalSpace U]
    [TopologicalSpace U'] [TopologicalSpace V] [TopologicalSpace V'] [T2Space Z] [T2Space Z']
    [T2Space U] [T2Space U'] [T2Space V] [T2Space V']
    (rZ : Z ≃ₜ Z') (rU : U ≃ₜ U') (rV : V ≃ₜ V')
    (eB : PartialHomeomorph Z (U × V)) (eA : PartialHomeomorph Z' (U' × V'))
    (hs : ∀ w, w ∈ eB.source ↔ rZ w ∈ eA.source)
    (hv : ∀ w ∈ eB.source, eA (rZ w) = (rU (eB w).1, rV (eB w).2))
    (z : Z) (z' : Z') (hZ : rZ z = z') (hzB : z ∈ eB.source) (hzA : z' ∈ eA.source)
    (y : U) (y' : U') (v0 : V) (v0' : V') (hU : rU y = y') (hV : rV v0 = v0')
    (hB : eB z = (y, v0)) (hA : eA z' = (y', v0'))
    (r m n r' m' n' : ℕ) (hr : r = m + n) (hr' : r' = m' + n') (er : r = r') (em : m = m')
    (en : n = n')
    (hbB : Function.Bijective (HA.pointCross R l y v0 m n))
    (hbA : Function.Bijective (HA.pointCross R l y' v0' m' n'))
    (hmZ : Set.MapsTo (⟨rZ, rZ.continuous⟩ : C(Z, Z')) {z}ᶜ {z'}ᶜ)
    (hmU : Set.MapsTo (⟨rU, rU.continuous⟩ : C(U, U')) {y}ᶜ {y'}ᶜ)
    (hmV : Set.MapsTo (⟨rV, rV.continuous⟩ : C(V, V')) {v0}ᶜ {v0'}ᶜ)
    (a : HA.pointH R y m) (a' : HA.pointH R y' m')
    (ha : HEq a' (HA.pointMap R y y' m ⟨rU, rU.continuous⟩ hmU a))
    (b : HA.pointH R v0 n) (b' : HA.pointH R v0' n')
    (hb : HEq b' (HA.pointMap R v0 v0' n ⟨rV, rV.continuous⟩ hmV b)) :
    HEq (HA.pointMap R z z' r ⟨rZ, rZ.continuous⟩ hmZ
          ((HA.pointTransport R exB eB z hzB r).symm
            ((GA.NormalProduct.inverseCross R l (eB z) y v0 hB r m n hr hbB).symm (a ⊗ₜ[R] b))))
      ((HA.pointTransport R exA eA z' hzA r').symm
          ((GA.NormalProduct.inverseCross R l (eA z') y' v0' hA r' m' n' hr' hbA).symm
            (a' ⊗ₜ[R] b'))) := by
  subst em en er hZ hU hV
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  refine heq_of_eq ?_
  rw [LinearEquiv.eq_symm_apply]
  apply eq_of_heq
  let k : (U × V) ≃ₜ (U' × V') := Homeomorph.prodCongr rU rV
  have hk : ∀ w ∈ eB.source, eA (rZ w) = k (eB w) := fun w hw => hv w hw
  have sq := GA.Impl.BoundaryExact.transportSquare R exB rZ k eB eA hs hk z hzB r
    ((HA.pointTransport R exB eB z hzB r).symm
      ((GA.NormalProduct.inverseCross R l (eB z) y v0 hB r m n hr hbB).symm (a ⊗ₜ[R] b)))
  rw [LinearEquiv.apply_symm_apply] at sq
  refine HEq.trans ((cast_heq _ _).symm.trans (heq_of_eq sq)) ?_
  have hmp : Set.MapsTo (ContinuousMap.prodMap (⟨rU, rU.continuous⟩ : C(U, U'))
      (⟨rV, rV.continuous⟩ : C(V, V'))) {(y, v0)}ᶜ {(rU y, rV v0)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _
      (fun p q h => Prod.ext (rU.injective (congrArg Prod.fst h))
        (rV.injective (congrArg Prod.snd h))) _ _ rfl
  have hnat := HA.Impl.LocalCross.pointCross_natural R l y v0 (rU y) (rV v0)
    ⟨rU, rU.continuous⟩ ⟨rV, rV.continuous⟩ hmU hmV hmp m n a b
  have hy : k (eB z) = (rU y, rV v0) := by rw [hB]; rfl
  have hm' : Set.MapsTo (⟨k, k.continuous⟩ : C(U × V, U' × V')) {eB z}ᶜ {k (eB z)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _ k.injective _ _ rfl
  refine HEq.trans ?_ ((heq_of_eq hnat).trans
    (inverseCross_symm_heq l _ _ _ hA _ _ _ hr' hbA _).symm)
  exact heq_pointMap hB hy (⟨k, k.continuous⟩ : C(U × V, U' × V')) hm' hmp hr
    (inverseCross_symm_heq l _ _ _ hB _ _ _ hr hbB _)

section Atlas

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)

include hr

omit hr in
theorem memN (I J : Finset κ) : ∀ a, a ∈ J \ I ↔ r a ∈ J.image r \ I.image r := fun a => by
  rw [Finset.mem_sdiff, Finset.mem_sdiff, r.injective.mem_finset_image,
    r.injective.mem_finset_image]

theorem coordinates_natural {I J : Finset κ} (hIJ : I ⊆ J) (w : GA.E A.lab J) :
    GA.NormalProduct.coordinates A'.lab (Finset.image_subset_image (f := r) hIJ)
        (phi hr (memI J) w) =
      (phi hr (memI I) (GA.NormalProduct.coordinates A.lab hIJ w).1,
        phi hr (memN I J) (GA.NormalProduct.coordinates A.lab hIJ w).2) := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨a, rfl⟩ := (idx (memI (r := r) I)).surjective b
    exact (phi_apply hr (memI J) w ⟨a.1, hIJ a.2⟩).trans
      (phi_apply hr (memI I) (GA.NormalProduct.coordinates A.lab hIJ w).1 a).symm
  · obtain ⟨a, rfl⟩ := (idx (memN (r := r) I J)).surjective b
    exact (phi_apply hr (memI J) w ⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩).trans
      (phi_apply hr (memN I J) (GA.NormalProduct.coordinates A.lab hIJ w).2 a).symm

theorem added_natural (I J : Finset κ) (z : A.charts.space J) :
    phi hr (memN I J) (GA.added A.charts I J z) =
      GA.added A'.charts (I.image r) (J.image r) (h J z) := by
  funext b
  obtain ⟨a, rfl⟩ := (idx (memN (r := r) I J)).surjective b
  rw [phi_apply]
  apply eq_of_heq
  exact (eps_heq hr a.1 _).trans
    (R_coord hr J ⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩ z).symm

theorem extraZero_natural (I J : Finset κ) (w : A.charts.space J)
    (hw : w ∈ GA.extraZero A.charts I J) :
    h J w ∈ GA.extraZero A'.charts (I.image r) (J.image r) := by
  intro b hb
  obtain ⟨a, haJ, hab⟩ := Finset.mem_image.1 b.2
  have haI : a ∉ I := fun ha => hb (hab ▸ Finset.mem_image_of_mem r ha)
  have h1 := R_coord hr J ⟨a, haJ⟩ w
  rw [hw ⟨a, haJ⟩ haI] at h1
  have key : ∀ (b1 b2 : ↥(J.image r)), b1 = b2 →
      A'.charts.coord (J.image r) b1 (h J w) = 0 →
      A'.charts.coord (J.image r) b2 (h J w) = 0 := by
    rintro b1 b2 rfl h0
    exact h0
  refine key ⟨r a, Finset.mem_image_of_mem r haJ⟩ b (Subtype.ext hab) ?_
  have key2 : ∀ (c : ι) (e : r a = c) (hc : c ∈ J.image r),
      HEq (A'.charts.coord (J.image r) ⟨r a, Finset.mem_image_of_mem r haJ⟩ (h J w))
        (0 : A.lab.E a) →
      A'.charts.coord (J.image r) ⟨r a, Finset.mem_image_of_mem r haJ⟩ (h J w) = 0 := by
    intro _ _ _ h2
    exact eq_of_heq (h2.trans ((eps_heq hr a 0).symm.trans
      (heq_of_eq (map_zero (eps hr a)))))
  exact key2 (r a) rfl (Finset.mem_image_of_mem r haJ) h1

theorem bd_symm (I : Finset κ) (p : A'.Regular (I.image r)) :
    ((chi hr I).symm p).val ∈ A.charts.bd I ↔ p.val ∈ A'.charts.bd (I.image r) := by
  refine (R_bd hr I ((chi hr I).symm p).val).trans ?_
  rw [← chi_val hr, (chi hr I).apply_symm_apply]

/-- The coordinate change on the target of a normal model. -/
def modelTarget (I J : Finset κ) :
    (A'.Regular (I.image r) × GA.E A'.lab (J.image r \ I.image r)) ≃ₜ
      (A.Regular I × GA.E A.lab (J \ I)) :=
  Homeomorph.prodCongr (chi hr I).symm (phi hr (memN I J)).symm

/-- A normal model of the target atlas, pulled back to the source atlas. -/
def pbModel {I J : Finset κ} (hIJ : I ⊆ J) {y : A.Regular I} {z : A.Regular J}
    (pJI : GA.Foot A.transitions I J z.val y.val)
    (cA : GA.NormalModel A' (I.image r) (J.image r) (chi hr I y) (chi hr J z)) :
    GA.NormalModel A I J y z where
  projection := (A.lifts I J hIJ z.val y.val pJI y.property).2.1
  chart := (chi hr J).transPartialHomeomorph (cA.chart.transHomeomorph (modelTarget hr I J))
  atSource := by
    have h1 := cA.atSource
    simpa using h1
  atPoint := by
    show ((chi hr I).symm (cA.chart (chi hr J z)).1,
      (phi hr (memN I J)).symm (cA.chart (chi hr J z)).2) = (y, 0)
    rw [cA.atPoint]
    refine Prod.ext ((chi hr I).symm_apply_apply y) ?_
    exact (phi hr (memN I J)).symm_apply_eq.2 (phi_zero hr (memN I J)).symm
  normal w hw := by
    have h1 := cA.normal (chi hr J w) (by simpa using hw)
    show (phi hr (memN I J)).symm (cA.chart (chi hr J w)).2 = GA.added A.charts I J w.val
    rw [h1, chi_val, ← added_natural hr, (phi hr (memN I J)).symm_apply_apply]
  slice w hw hz := by
    have h1 := cA.slice (chi hr J w) (by simpa using hw)
      (extraZero_natural hr I J w.val hz)
    refine (R_foot hr I J w.val _).2 ?_
    show GA.Foot A'.transitions (I.image r) (J.image r) (h J w.val)
      (h I ((chi hr I).symm (cA.chart (chi hr J w)).1).val)
    rw [← chi_val hr I, (chi hr I).apply_symm_apply]
    exact h1
  boundary w hw := by
    have h1 := cA.boundary (chi hr J w) (by simpa using hw)
    refine (R_bd hr J w.val).trans (h1.trans ?_)
    exact (bd_symm hr I _).symm

theorem pbModel_mem_source {I J : Finset κ} (hIJ : I ⊆ J) {y : A.Regular I} {z : A.Regular J}
    (pJI : GA.Foot A.transitions I J z.val y.val)
    (cA : GA.NormalModel A' (I.image r) (J.image r) (chi hr I y) (chi hr J z))
    (w : A.Regular J) :
    w ∈ (pbModel hr hIJ pJI cA).chart.source ↔ chi hr J w ∈ cA.chart.source := by
  simp [pbModel]

theorem pbModel_chart {I J : Finset κ} (hIJ : I ⊆ J) {y : A.Regular I} {z : A.Regular J}
    (pJI : GA.Foot A.transitions I J z.val y.val)
    (cA : GA.NormalModel A' (I.image r) (J.image r) (chi hr I y) (chi hr J z))
    (w : A.Regular J) :
    (pbModel hr hIJ pJI cA).chart w =
      ((chi hr I).symm (cA.chart (chi hr J w)).1,
        (phi hr (memN I J)).symm (cA.chart (chi hr J w)).2) := rfl

theorem chart_of_pbModel {I J : Finset κ} (hIJ : I ⊆ J) {y : A.Regular I} {z : A.Regular J}
    (pJI : GA.Foot A.transitions I J z.val y.val)
    (cA : GA.NormalModel A' (I.image r) (J.image r) (chi hr I y) (chi hr J z))
    (w : A.Regular J) :
    cA.chart (chi hr J w) =
      (chi hr I ((pbModel hr hIJ pJI cA).chart w).1,
        phi hr (memN I J) ((pbModel hr hIJ pJI cA).chart w).2) := by
  rw [pbModel_chart]
  exact Prod.ext ((chi hr I).apply_symm_apply _).symm
    ((phi hr (memN I J)).apply_symm_apply _).symm

theorem obs_natural (uA : GA.NormalProductLaws A' R) (uB : GA.NormalProductLaws A R)
    {I J : Finset κ} (hIJ : I ⊆ J) (o : GA.ObsLine A.lab J R) :
    GA.obsDecomposition A' R uA (I.image r) (J.image r) (Finset.image_subset_image hIJ)
        (obsEq hr (memI J) o) =
      TensorProduct.map (obsEq (R := R) hr (memI I)).toLinearMap
        (obsEq (R := R) hr (memN I J)).toLinearMap
        (GA.obsDecomposition A R uB I J hIJ o) := by
  unfold GA.obsDecomposition
  simp only [LinearEquiv.trans_apply]
  exact obsAbstract (R := R) uA.leibniz
    (GA.NormalProduct.coordinates A.lab hIJ)
    (GA.NormalProduct.coordinates A'.lab (Finset.image_subset_image hIJ))
    (phi hr (memI J)) (phi hr (memI I)) (phi hr (memN I J))
    (fun w => coordinates_natural hr hIJ w) 0 0 0 0 0 0
    (GA.NormalProduct.coordinates_zero _ hIJ)
    (GA.NormalProduct.coordinates_zero _ (Finset.image_subset_image hIJ))
    (phi_zero hr (memI J)) (phi_zero hr (memI I)) (phi_zero hr (memN I J))
    (GA.dimE A.lab J) (GA.dimE A.lab I) (GA.dimE A.lab (J \ I))
    (GA.dimE A'.lab (J.image r)) (GA.dimE A'.lab (I.image r))
    (GA.dimE A'.lab (J.image r \ I.image r))
    (GA.NormalProduct.sum_dim _ hIJ)
    (GA.NormalProduct.sum_dim _ (Finset.image_subset_image hIJ))
    (dim_eq hr (memI J)) (dim_eq hr (memI I)) (dim_eq hr (memN I J))
    (uB.obs I J hIJ) (uA.obs _ _ (Finset.image_subset_image hIJ))
    (obsEq (R := R) hr (memI J)).toLinearMap (obsEq (R := R) hr (memI I)).toLinearMap
    (obsEq (R := R) hr (memN I J)).toLinearMap
    (mapsTo_homeo _ _ _ (phi_zero hr (memI J))) (mapsTo_homeo _ _ _ (phi_zero hr (memI I)))
    (mapsTo_homeo _ _ _ (phi_zero hr (memN I J)))
    (fun a => obsEq_heq hr (memI J) a) (fun a => obsEq_heq hr (memI I) a)
    (fun a => obsEq_heq hr (memN I J) a) o

variable (hd : d = d')

theorem chart_natural (uA : GA.NormalProductLaws A' R) (uB : GA.NormalProductLaws A R)
    {I J : Finset κ} (hIJ : I ⊆ J) (y : A.Regular I) (z : A.Regular J)
    (pB : GA.Foot A.transitions I J z.val y.val)
    (pA : GA.Foot A'.transitions (I.image r) (J.image r) (chi hr J z).val (chi hr I y).val)
    (cA : GA.NormalModel A' (I.image r) (J.image r) (chi hr I y) (chi hr J z))
    (a : GA.chartLine A I y R) (b : GA.ObsLine A.lab (J \ I) R) :
    chartEq hr hd J z ((GA.chartDecomposition A R uB I J hIJ y z pB
          (pbModel hr hIJ pB cA)).symm (a ⊗ₜ[R] b)) =
      (GA.chartDecomposition A' R uA (I.image r) (J.image r) (Finset.image_subset_image hIJ)
          (chi hr I y) (chi hr J z) pA cA).symm
        (chartEq hr hd I y a ⊗ₜ[R] obsEq hr (memN I J) b) := by
  apply eq_of_heq
  have hbd := (pbModel hr hIJ pB cA).boundary z (pbModel hr hIJ pB cA).atSource
  rw [(pbModel hr hIJ pB cA).atPoint] at hbd
  change z.val ∈ A.charts.bd J ↔ y.val ∈ A.charts.bd I at hbd
  by_cases hy : y.val ∈ A.charts.bd I
  · have hz : z.val ∈ A.charts.bd J := hbd.2 hy
    have hy' : (chi hr I y).val ∈ A'.charts.bd (I.image r) := (R_bd hr I y.val).1 hy
    have hz' : (chi hr J z).val ∈ A'.charts.bd (J.image r) := (R_bd hr J z.val).1 hz
    have heA : (⟨chi hr J z, hz'⟩ : GA.BoundaryRegular A' (J.image r)) ∈ (cA.edgeAt hz').source :=
      (cA.edgeAtSource hz' _).2 cA.atSource
    have hqA : (cA.edgeAt hz') ⟨chi hr J z, hz'⟩ =
        ((⟨chi hr I y, hy'⟩ : GA.BoundaryRegular A' (I.image r)),
          (0 : GA.E A'.lab (J.image r \ I.image r))) := by
      have eq := (cA.edgeAtEq hz' _ heA).trans cA.atPoint
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext h1) h2
    let c0 := pbModel hr hIJ pB cA
    have heB : (⟨z, hz⟩ : GA.BoundaryRegular A J) ∈ (c0.edgeAt hz).source :=
      (c0.edgeAtSource hz _).2 c0.atSource
    have hqB : (c0.edgeAt hz) ⟨z, hz⟩ =
        ((⟨y, hy⟩ : GA.BoundaryRegular A I), (0 : GA.E A.lab (J \ I))) := by
      have eq := (c0.edgeAtEq hz _ heB).trans c0.atPoint
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext h1) h2
    refine (chartEq_heq_bd hr hd J z hz _).trans ?_
    rw [GA.Impl.BoundaryExact.chartDecomposition_symm_boundary A R uB I J hIJ y z pB c0 hy hz
        heB hqB (GA.Impl.BoundaryExact.regDim_split_boundary _ I J hIJ y hy),
      GA.Impl.BoundaryExact.chartDecomposition_symm_boundary A' R uA _ _ _ _ _ pA cA hy' hz' heA
        hqA (GA.Impl.BoundaryExact.regDim_split_boundary _ _ _ (Finset.image_subset_image hIJ)
          _ hy')]
    erw [GA.Impl.BoundaryExact.eqToHom_cancel]
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    have hsrc : ∀ w : GA.BoundaryRegular A J,
        w ∈ (c0.edgeAt hz).source ↔ beta hr J w ∈ (cA.edgeAt hz').source := by
      intro w
      refine (c0.edgeAtSource hz w).trans (Iff.trans ?_ (cA.edgeAtSource hz' (beta hr J w)).symm)
      exact pbModel_mem_source hr hIJ pB cA w.val
    refine chartNat (R := R) (Z := GA.BoundaryRegular A J) (Z' := GA.BoundaryRegular A' (J.image r))
      (U := GA.BoundaryRegular A I) (U' := GA.BoundaryRegular A' (I.image r))
      (V := GA.E A.lab (J \ I)) (V' := GA.E A'.lab (J.image r \ I.image r))
      uA.leibniz uA.excision uB.excision (beta hr J) (beta hr I) (phi hr (memN I J))
      (c0.edgeAt hz) (cA.edgeAt hz') hsrc (fun w hw => ?_)
      ⟨z, hz⟩ ⟨chi hr J z, hz'⟩ rfl heB heA ⟨y, hy⟩ ⟨chi hr I y, hy'⟩ 0 0 rfl
      (phi_zero hr (memN I J)) hqB hqA
      (GA.regDim A J - 1) (GA.regDim A I - 1) (GA.dimE A.lab (J \ I))
      (GA.regDim A' (J.image r) - 1) (GA.regDim A' (I.image r) - 1)
      (GA.dimE A'.lab (J.image r \ I.image r))
      (GA.Impl.BoundaryExact.regDim_split_boundary _ I J hIJ y hy)
      (GA.Impl.BoundaryExact.regDim_split_boundary _ _ _ (Finset.image_subset_image hIJ) _ hy')
      (congrArg (· - 1) (regDim_img hr hd J)) (congrArg (· - 1) (regDim_img hr hd I))
      (dim_eq hr (memN I J)) (uB.boundary I J hIJ y z pB c0 hy)
      (uA.boundary _ _ (Finset.image_subset_image hIJ) _ _ pA cA hy')
      (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (mapsTo_homeo _ _ _ (phi_zero hr (memN I J))) _ _
      ((heq_eqToHom _ _).trans (chartEq_heq_bd hr hd I y hy a))
      b _ (obsEq_heq hr (memN I J) b)
    have h1 := cA.edgeAtEq hz' (beta hr J w) ((hsrc w).1 hw)
    have h2 := c0.edgeAtEq hz w hw
    have h3 := h1.trans (chart_of_pbModel hr hIJ pB cA w.val)
    obtain ⟨h31, h32⟩ := Prod.mk.inj h3
    obtain ⟨h21, h22⟩ := Prod.mk.inj (h2.trans
      (rfl : c0.chart w.val = ((c0.chart w.val).1, (c0.chart w.val).2)))
    refine Prod.ext (Subtype.ext (h31.trans ?_)) (h32.trans ?_)
    · exact congrArg (fun p => (chi hr I p)) h21.symm
    · exact congrArg (phi hr (memN I J)) h22.symm
  · have hz : z.val ∉ A.charts.bd J := fun hz => hy (hbd.1 hz)
    have hy' : (chi hr I y).val ∉ A'.charts.bd (I.image r) := mt (R_bd hr I y.val).2 hy
    have hz' : (chi hr J z).val ∉ A'.charts.bd (J.image r) := mt (R_bd hr J z.val).2 hz
    let c0 := pbModel hr hIJ pB cA
    refine (chartEq_heq_int hr hd J z hz _).trans ?_
    rw [GA.Impl.BoundaryExact.chartDecomposition_symm_interior A R uB I J hIJ y z pB c0 hy hz
        (GA.Impl.BoundaryExact.regDim_split _ I J hIJ y),
      GA.Impl.BoundaryExact.chartDecomposition_symm_interior A' R uA _ _ _ _ _ pA cA hy' hz'
        (GA.Impl.BoundaryExact.regDim_split _ _ _ (Finset.image_subset_image hIJ) (chi hr I y))]
    erw [GA.Impl.BoundaryExact.eqToHom_cancel]
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    have hsrc : ∀ w : A.Regular J, w ∈ c0.chart.source ↔ chi hr J w ∈ cA.chart.source :=
      fun w => pbModel_mem_source hr hIJ pB cA w
    exact chartNat (R := R) (Z := A.Regular J) (Z' := A'.Regular (J.image r))
      (U := A.Regular I) (U' := A'.Regular (I.image r))
      (V := GA.E A.lab (J \ I)) (V' := GA.E A'.lab (J.image r \ I.image r))
      uA.leibniz uA.excision uB.excision (chi hr J) (chi hr I) (phi hr (memN I J))
      c0.chart cA.chart hsrc (fun w _ => chart_of_pbModel hr hIJ pB cA w)
      z (chi hr J z) rfl c0.atSource cA.atSource y (chi hr I y) 0 0 rfl
      (phi_zero hr (memN I J)) c0.atPoint cA.atPoint
      (GA.regDim A J) (GA.regDim A I) (GA.dimE A.lab (J \ I))
      (GA.regDim A' (J.image r)) (GA.regDim A' (I.image r))
      (GA.dimE A'.lab (J.image r \ I.image r))
      (GA.Impl.BoundaryExact.regDim_split _ I J hIJ y)
      (GA.Impl.BoundaryExact.regDim_split _ _ _ (Finset.image_subset_image hIJ) (chi hr I y))
      (regDim_img hr hd J) (regDim_img hr hd I) (dim_eq hr (memN I J))
      (uB.interior I J hIJ y z pB c0 hy)
      (uA.interior _ _ (Finset.image_subset_image hIJ) _ _ pA cA hy')
      (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (mapsTo_homeo _ _ _ (phi_zero hr (memN I J))) _ _
      ((heq_eqToHom _ _).trans (chartEq_heq_int hr hd I y hy a))
      b _ (obsEq_heq hr (memN I J) b)

variable (O : GA.OrientationSystem X' R) (e : GA.OrientationIdentification A' R O)

theorem normalCompatible_pullback (he : GA.NormalCompatible A' R O e) :
    GA.NormalCompatible A R (pullbackOrientation g O) (pullbackIdentification hr hd O e) := by
  obtain ⟨uA, _, _, _, _, _, compat⟩ := he
  let uB : GA.NormalComparisonLaws A R :=
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws κ X d A R,
      ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne A R _
        (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks κ X d A R).1⟩
  refine ⟨uB, ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence A,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent A R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant A R,
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp A R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity A R, ?_⟩
  intro I J hIJ y z x pI pJI c v
  have pJI' : GA.Foot A'.transitions (I.image r) (J.image r) (chi hr J z).val (chi hr I y).val :=
    (R_foot hr I J z.val y.val).1 pJI
  obtain ⟨cA⟩ := ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence A'
    (I.image r) (J.image r) (Finset.image_subset_image hIJ) (chi hr I y) (chi hr J z) pJI'
  rw [ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent A R uB I J hIJ y z
    pJI c (pbModel hr hIJ pJI cA)]
  have pJ := (A.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ z.val (A.base x)).mpr
    ⟨y.val, pJI, pI⟩
  have key : GA.normalExtension A R uB.toNormalProductLaws I J hIJ y z pJI
      (pbModel hr hIJ pJI cA) (pullbackIdentification hr hd O e I x y pI v) =
      pullbackIdentification hr hd O e J x z pJ v := by
    apply LinearMap.ext
    intro o
    have hA := compat (I.image r) (J.image r) (Finset.image_subset_image hIJ) (chi hr I y)
      (chi hr J z) (g x) (footPush hr I x y pI) pJI' cA (pullbackFiber g O x v)
    have hA' : GA.normalExtension A' R uA.toNormalProductLaws (I.image r) (J.image r)
        (Finset.image_subset_image hIJ) (chi hr I y) (chi hr J z) pJI' cA
        (e (I.image r) (g x) (chi hr I y) (footPush hr I x y pI) (pullbackFiber g O x v)) =
        e (J.image r) (g x) (chi hr J z) (footPush hr J x z pJ) (pullbackFiber g O x v) := by
      rw [hA]
      exact (LinearEquiv.ofBijective _ (uA.extension_bijective _ _ _ _ _ pJI' cA)).apply_symm_apply
        _
    have hA'' := LinearMap.congr_fun hA' (obsEq hr (memI J) o)
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply,
      obs_natural hr uA.toNormalProductLaws uB.toNormalProductLaws hIJ o] at hA''
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply]
    apply (chartEq hr hd J z).injective
    rw [chartEq_pullbackIdentification, ← hA'']
    generalize GA.obsDecomposition A R uB.toNormalProductLaws I J hIJ o = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      erw [chart_natural hr hd uA.toNormalProductLaws uB.toNormalProductLaws hIJ y z pJI pJI' cA]
      rw [chartEq_pullbackIdentification]
  rw [← key]
  exact ((LinearEquiv.ofBijective _ (uB.extension_bijective I J hIJ y z pJI
    (pbModel hr hIJ pJI cA))).symm_apply_apply _).symm

end Atlas

end ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
