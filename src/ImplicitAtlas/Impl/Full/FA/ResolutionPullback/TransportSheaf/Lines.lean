import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification.Restrict
import ImplicitAtlas.Specs.Full.FA.CornerAtlas

/-!
# Transport of orientation lines along an atlas identification

For an identification `(g, r, h)` of the atlas `A` on `X` with the atlas `A'` on `X'` in the sense
of `FA.IsRestriction`, we transport the obstruction spaces, the groups, the regular loci and both
orientation lines, and define `pullbackIdentification`.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom pointMap_congr heq_pointMap)

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

attribute [local instance] FA.IndexLabel.group FA.IndexLabel.normed FA.IndexLabel.normedSpace in
theorem label_transport (P Q : FA.IndexLabel) (h : P = Q) :
    ∃ (γ : P.Γ ≃* Q.Γ) (ε : P.E ≃L[ℝ] Q.E), (∀ c, HEq (γ c) c) ∧ (∀ v, HEq (ε v) v) ∧
      ∀ c v, ε (P.ρ c v) = Q.ρ (γ c) (ε v) := by
  subst h
  exact ⟨MulEquiv.refl _, ContinuousLinearEquiv.refl _ _, fun _ => HEq.rfl, fun _ => HEq.rfl,
    fun _ _ => rfl⟩

/-! ### Point homology along homeomorphisms -/

section Point

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism restricted to corresponding subtypes. -/
def subHomeo (e : Y ≃ₜ Z) {p : Y → Prop} {q : Z → Prop} (hpq : ∀ y, p y ↔ q (e y)) :
    {y // p y} ≃ₜ {z // q z} where
  toEquiv := e.toEquiv.subtypeEquiv hpq
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem subHomeo_val (e : Y ≃ₜ Z) {p : Y → Prop} {q : Z → Prop} (hpq : ∀ y, p y ↔ q (e y))
    (y : {y // p y}) : (subHomeo e hpq y).val = e y.val := rfl

theorem mapsTo_homeo (e : Y ≃ₜ Z) (y : Y) (z : Z) (hz : e y = z) :
    Set.MapsTo (⟨e, e.continuous⟩ : C(Y, Z)) {y}ᶜ {z}ᶜ :=
  fun _ hw h => hw (e.injective ((Set.mem_singleton_iff.1 h).trans hz.symm))

variable {R : Type} [CommRing R]

def ptEq (e : Y ≃ₜ Z) (y : Y) (z : Z) (hz : e y = z) {n m : ℕ} (hnm : n = m) :
    HA.pointH R y n ≃ₗ[R] HA.pointH R z m := by
  subst hz hnm
  exact HA.pointHomeomorph R e y n

theorem ptEq_heq (e : Y ≃ₜ Z) (y : Y) (z : Z) (hz : e y = z) {n m : ℕ} (hnm : n = m)
    (a : HA.pointH R y n) :
    HEq (ptEq (R := R) e y z hz hnm a)
      (HA.pointMap R y z n ⟨e, e.continuous⟩ (mapsTo_homeo e y z hz) a) := by
  subst hz hnm
  rfl

/-- Two composites of point maps which agree as maps of spaces. -/
theorem pointMap_square {P Q Q' S : Type} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace Q'] [TopologicalSpace S] (p : P) (q : Q) (q' : Q') (s s' : S)
    (hs : s = s') (n m m' : ℕ) (hm : n = m) (hm' : n = m') (f : C(P, Q)) (f' : C(Q, S))
    (k : C(P, Q')) (k' : C(Q', S)) (hfk : f'.comp f = k'.comp k)
    (h1 : Set.MapsTo f {p}ᶜ {q}ᶜ) (h2 : Set.MapsTo f' {q}ᶜ {s}ᶜ)
    (h3 : Set.MapsTo k {p}ᶜ {q'}ᶜ) (h4 : Set.MapsTo k' {q'}ᶜ {s'}ᶜ)
    (v : HA.pointH R p n) (w : HA.pointH R q m) (w' : HA.pointH R q' m')
    (hw : HEq w (HA.pointMap R p q n f h1 v)) (hw' : HEq w' (HA.pointMap R p q' n k h3 v)) :
    HEq (HA.pointMap R q s m f' h2 w) (HA.pointMap R q' s' m' k' h4 w') := by
  subst hm hm' hs
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq hw'
  apply heq_of_eq
  rw [← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp]
  exact pointMap_congr _ _ _ hfk _ _ _

end Point

/-! ### The atlas identification -/

section Atlas

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)

include hr

theorem R_label (a : κ) : labelAt A'.lab (r a) = labelAt A.lab a := hr.2.1 a

theorem R_act (I : Finset κ) (c : GA.Gamma A.lab I) (c' : GA.Gamma A'.lab (I.image r))
    (hc : ∀ a : ↥I, HEq (c' ⟨r a.1, Finset.mem_image_of_mem r a.2⟩) (c a))
    (y : A.charts.space I) :
    h I (A.charts.act I c y) = A'.charts.act (I.image r) c' (h I y) := hr.2.2.1 I c c' hc y

theorem R_coord (I : Finset κ) (a : ↥I) (y : A.charts.space I) :
    HEq (A'.charts.coord (I.image r) ⟨r a.1, Finset.mem_image_of_mem r a.2⟩ (h I y))
      (A.charts.coord I a y) := hr.2.2.2.1 I a y

theorem R_reg (I : Finset κ) (y : A.charts.space I) :
    y ∈ A.charts.reg I ↔ h I y ∈ A'.charts.reg (I.image r) := hr.2.2.2.2.2.1 I y

theorem R_bd (I : Finset κ) (y : A.charts.space I) :
    y ∈ A.charts.bd I ↔ h I y ∈ A'.charts.bd (I.image r) := hr.2.2.2.2.2.2.1 I y

theorem R_foot (I J : Finset κ) (y : A.charts.space J) (x : A.charts.space I) :
    GA.Foot A.transitions I J y x ↔
      GA.Foot A'.transitions (I.image r) (J.image r) (h J y) (h I x) :=
  hr.2.2.2.2.2.2.2.1 I J y x

theorem R_base (x : X) : HEq (h ∅ (A.base x)) (A'.base (g x)) :=
  hr.2.2.2.2.2.2.2.2.2.2 x (g x) rfl

omit hr in
theorem memI (I : Finset κ) : ∀ a, a ∈ I ↔ r a ∈ I.image r :=
  fun _ => (r.injective.mem_finset_image).symm

/-! #### Labels -/

def gam (a : κ) : A.lab.Γ a ≃* A'.lab.Γ (r a) :=
  Classical.choose (label_transport (labelAt A.lab a) (labelAt A'.lab (r a)) (R_label hr a).symm)

def eps (a : κ) : A.lab.E a ≃L[ℝ] A'.lab.E (r a) :=
  Classical.choose (Classical.choose_spec
    (label_transport (labelAt A.lab a) (labelAt A'.lab (r a)) (R_label hr a).symm))

theorem gam_heq (a : κ) (c : A.lab.Γ a) : HEq (gam hr a c) c :=
  (Classical.choose_spec (Classical.choose_spec
    (label_transport (labelAt A.lab a) (labelAt A'.lab (r a)) (R_label hr a).symm))).1 c

theorem eps_heq (a : κ) (v : A.lab.E a) : HEq (eps hr a v) v :=
  (Classical.choose_spec (Classical.choose_spec
    (label_transport (labelAt A.lab a) (labelAt A'.lab (r a)) (R_label hr a).symm))).2.1 v

theorem eps_rho (a : κ) (c : A.lab.Γ a) (v : A.lab.E a) :
    eps hr a (A.lab.ρ a c v) = A'.lab.ρ (r a) (gam hr a c) (eps hr a v) :=
  (Classical.choose_spec (Classical.choose_spec
    (label_transport (labelAt A.lab a) (labelAt A'.lab (r a)) (R_label hr a).symm))).2.2 c v

/-! #### Index sets -/

variable {S : Finset κ} {T : Finset ι} (hST : ∀ a, a ∈ S ↔ r a ∈ T)

omit hr in
def idx : ↥S ≃ ↥T := Equiv.subtypeEquiv r hST

/-- The identification of obstruction spaces. -/
def phi : GA.E A.lab S ≃ₜ GA.E A'.lab T :=
  (Homeomorph.piCongrRight fun a : S => (eps hr a.1).toHomeomorph).trans
    (Homeomorph.piCongrLeft (Y := fun b : T => A'.lab.E b.1) (idx hST))

theorem phi_apply (w : GA.E A.lab S) (a : S) : phi hr hST w (idx hST a) = eps hr a.1 (w a) :=
  Equiv.piCongrLeft_apply_apply (fun b : T => A'.lab.E b.1) (idx hST)
    (fun a : S => eps hr a.1 (w a)) a

theorem phi_zero : phi hr hST 0 = 0 := by
  funext b
  obtain ⟨a, rfl⟩ := (idx hST).surjective b
  rw [phi_apply]
  exact map_zero (eps hr a.1)

theorem phi_heq (w : GA.E A.lab S) (a : S) :
    HEq (phi hr hST w ⟨r a.1, (hST _).1 a.2⟩) (w a) :=
  (heq_of_eq (phi_apply hr hST w a)).trans (eps_heq hr a.1 (w a))

/-- The identification of the covering groups. -/
def gph (c : GA.Gamma A.lab S) : GA.Gamma A'.lab T :=
  Equiv.piCongrLeft (fun b : T => A'.lab.Γ b.1) (idx hST) (fun a => gam hr a.1 (c a))

theorem gph_apply (c : GA.Gamma A.lab S) (a : S) : gph hr hST c (idx hST a) = gam hr a.1 (c a) :=
  Equiv.piCongrLeft_apply_apply (fun b : T => A'.lab.Γ b.1) (idx hST)
    (fun a : S => gam hr a.1 (c a)) a

theorem gph_heq (c : GA.Gamma A.lab S) (a : S) :
    HEq (gph hr hST c ⟨r a.1, (hST _).1 a.2⟩) (c a) :=
  (heq_of_eq (gph_apply hr hST c a)).trans (gam_heq hr a.1 (c a))

theorem phi_rho (c : GA.Gamma A.lab S) (w : GA.E A.lab S) :
    phi hr hST (GA.rhoI A.lab S c w) =
      GA.rhoI A'.lab T (gph hr hST c) (phi hr hST w) := by
  funext b
  obtain ⟨a, rfl⟩ := (idx hST).surjective b
  rw [phi_apply, GA.rhoI_apply, GA.rhoI_apply]
  unfold GA.obsAction
  rw [gph_apply, phi_apply]
  exact eps_rho hr a.1 (c a) (w a)

include hST in
theorem dim_eq : GA.dimE A.lab S = GA.dimE A'.lab T := by
  unfold GA.dimE
  exact Finset.sum_equiv r hST fun a _ => (eps hr a).toLinearEquiv.finrank_eq

/-! #### Regular loci -/

/-- The identification of regular loci. -/
def chi (I : Finset κ) : A.Regular I ≃ₜ A'.Regular (I.image r) :=
  subHomeo (h I) (fun y => R_reg hr I y)

theorem chi_val (I : Finset κ) (y : A.Regular I) : (chi hr I y).val = h I y.val := rfl

/-- The identification of the boundaries of the regular loci. -/
def beta (I : Finset κ) : GA.BoundaryRegular A I ≃ₜ GA.BoundaryRegular A' (I.image r) :=
  subHomeo (chi hr I) (fun y => R_bd hr I y.val)

theorem regDim_img (hd : d = d') (I : Finset κ) :
    GA.regDim A I = GA.regDim A' (I.image r) := by
  have h1 := dim_eq hr (memI (r := r) I)
  unfold GA.regDim
  rw [← h1]
  exact congrArg (fun k : ℤ => (k + (GA.dimE A.lab I : ℤ)).toNat) hd

theorem chi_act (I : Finset κ) (c : GA.Gamma A.lab I) (y : A.Regular I) :
    chi hr I (A.regularAct I c y) =
      A'.regularAct (I.image r) (gph hr (memI I) c) (chi hr I y) :=
  Subtype.ext (R_act hr I c _ (fun a => gph_heq hr (memI I) c a) y.val)

/-! #### Orientation lines -/

variable {R : Type} [CommRing R]

/-- The identification of obstruction lines. -/
def obsEq : GA.ObsLine A.lab S R ≃ₗ[R] GA.ObsLine A'.lab T R :=
  ptEq (phi hr hST) (0 : GA.E A.lab S) (0 : GA.E A'.lab T) (phi_zero hr hST) (dim_eq hr hST)

theorem obsEq_heq (w : GA.ObsLine A.lab S R) :
    HEq (obsEq hr hST w) (HA.pointMap R (0 : GA.E A.lab S) (0 : GA.E A'.lab T)
      (GA.dimE A.lab S) ⟨phi hr hST, (phi hr hST).continuous⟩
      (mapsTo_homeo _ _ _ (phi_zero hr hST)) w) :=
  ptEq_heq _ _ _ _ _ _

theorem obsEq_action (c : GA.Gamma A.lab S) (w : GA.ObsLine A.lab S R) :
    obsEq hr hST ((GA.obsLineAction A.lab S c).hom w) =
      (GA.obsLineAction A'.lab T (gph hr hST c)).hom (obsEq hr hST w) := by
  apply eq_of_heq
  refine (obsEq_heq hr hST _).trans ?_
  change HEq (HA.pointMap R (0 : GA.E A.lab S) (0 : GA.E A'.lab T) (GA.dimE A.lab S)
      ⟨phi hr hST, (phi hr hST).continuous⟩ (mapsTo_homeo _ _ _ (phi_zero hr hST))
      (HA.pointMap R (0 : GA.E A.lab S) (0 : GA.E A.lab S) (GA.dimE A.lab S)
        (GA.rhoMap A.lab S c) (GA.rhoMap_mapsTo A.lab S c) w))
    (HA.pointMap R (0 : GA.E A'.lab T) (0 : GA.E A'.lab T) (GA.dimE A'.lab T)
      (GA.rhoMap A'.lab T (gph hr hST c)) (GA.rhoMap_mapsTo A'.lab T _) (obsEq hr hST w))
  have h0 : GA.rhoMap A.lab S c (0 : GA.E A.lab S) = 0 := map_zero (GA.rhoI A.lab S c)
  have h0' : GA.rhoMap A'.lab T (gph hr hST c) (0 : GA.E A'.lab T) = 0 :=
    map_zero (GA.rhoI A'.lab T _)
  refine pointMap_square (R := R) (0 : GA.E A.lab S) (0 : GA.E A.lab S) (0 : GA.E A'.lab T)
    (0 : GA.E A'.lab T) (0 : GA.E A'.lab T) rfl (GA.dimE A.lab S) (GA.dimE A.lab S)
    (GA.dimE A'.lab T) rfl (dim_eq hr hST) (GA.rhoMap A.lab S c)
    ⟨phi hr hST, (phi hr hST).continuous⟩ ⟨phi hr hST, (phi hr hST).continuous⟩
    (GA.rhoMap A'.lab T (gph hr hST c))
    (ContinuousMap.ext fun u => phi_rho hr hST c u)
    (HA.Impl.LocalCross.mapsTo_punctured _ (GA.rhoMap_injective A.lab S c) _ _ h0)
    (mapsTo_homeo _ _ _ (phi_zero hr hST)) (mapsTo_homeo _ _ _ (phi_zero hr hST))
    (GA.rhoMap_mapsTo A'.lab T _) w _ _ HEq.rfl (obsEq_heq hr hST w)

variable (hd : d = d')

open Classical in
/-- The identification of the orientation lines of the regular loci. -/
def chartEq (I : Finset κ) (y : A.Regular I) :
    GA.chartLine A I y R ≃ₗ[R] GA.chartLine A' (I.image r) (chi hr I y) R :=
  if hy : y.val ∈ A.charts.bd I then
    ((eqToIso (GA.chartLine_of_bd A I y hy R)).toLinearEquiv.trans
      (ptEq (beta hr I) (⟨y, hy⟩ : GA.BoundaryRegular A I)
        (⟨chi hr I y, (R_bd hr I y.val).1 hy⟩ : GA.BoundaryRegular A' (I.image r)) rfl
        (congrArg (· - 1) (regDim_img hr hd I)))).trans
      (eqToIso (GA.chartLine_of_bd A' (I.image r) (chi hr I y)
        ((R_bd hr I y.val).1 hy) R)).symm.toLinearEquiv
  else
    ((eqToIso (GA.chartLine_of_not_bd A I y hy R)).toLinearEquiv.trans
      (ptEq (chi hr I) y (chi hr I y) rfl (regDim_img hr hd I))).trans
      (eqToIso (GA.chartLine_of_not_bd A' (I.image r) (chi hr I y)
        (mt (R_bd hr I y.val).2 hy) R)).symm.toLinearEquiv

theorem chartEq_heq_bd (I : Finset κ) (y : A.Regular I) (hy : y.val ∈ A.charts.bd I)
    (v : GA.chartLine A I y R) :
    HEq (chartEq hr hd I y v)
      (HA.pointMap R (⟨y, hy⟩ : GA.BoundaryRegular A I)
        (⟨chi hr I y, (R_bd hr I y.val).1 hy⟩ : GA.BoundaryRegular A' (I.image r))
        (GA.regDim A I - 1) ⟨beta hr I, (beta hr I).continuous⟩ (mapsTo_homeo _ _ _ rfl)
        ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom v)) := by
  unfold chartEq
  rw [dif_pos hy]
  exact (heq_eqToHom (GA.chartLine_of_bd A' (I.image r) (chi hr I y)
    ((R_bd hr I y.val).1 hy) R).symm _).trans (ptEq_heq _ _ _ _ _ _)

theorem chartEq_heq_int (I : Finset κ) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (v : GA.chartLine A I y R) :
    HEq (chartEq hr hd I y v)
      (HA.pointMap R y (chi hr I y) (GA.regDim A I) ⟨chi hr I, (chi hr I).continuous⟩
        (mapsTo_homeo _ _ _ rfl) ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom v)) := by
  unfold chartEq
  rw [dif_neg hy]
  exact (heq_eqToHom (GA.chartLine_of_not_bd A' (I.image r) (chi hr I y)
    (mt (R_bd hr I y.val).2 hy) R).symm _).trans (ptEq_heq _ _ _ _ _ _)

theorem chartEq_transport (I : Finset κ) (y : A.Regular I) (c : GA.Gamma A.lab I)
    (v : GA.chartLine A I y R) :
    HEq (chartEq hr hd I (A.regularAct I c y) (GA.chartTransport A R I y c v))
      (GA.chartTransport A' R (I.image r) (chi hr I y) (gph hr (memI I) c)
        (chartEq hr hd I y v)) := by
  by_cases hy : y.val ∈ A.charts.bd I
  · have hy1 : (A.regularAct I c y).val ∈ A.charts.bd I := A.charts.bd_act I c y.val hy
    have hy2 : (chi hr I y).val ∈ A'.charts.bd (I.image r) := (R_bd hr I y.val).1 hy
    have hy3 := A'.charts.bd_act (I.image r) (gph hr (memI I) c) (chi hr I y).val hy2
    rw [GA.chartTransport_of_bd A R I y hy c,
      GA.chartTransport_of_bd A' R (I.image r) (chi hr I y) hy2]
    refine (chartEq_heq_bd hr hd I _ hy1 _).trans ?_
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    rw [show (eqToHom (GA.chartLine_of_bd A I (A.regularAct I c y) hy1 R)).hom
        (((eqToHom (GA.chartLine_of_bd A I (A.regularAct I c y) hy1 R).symm).hom ∘ₗ
          GA.boundaryTransport A R I y hy c ∘ₗ (eqToHom (GA.chartLine_of_bd A I y hy R)).hom) v) =
        GA.boundaryTransport A R I y hy c ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom v)
        from GA.Impl.BoundaryExact.eqToHom_cancel _ _]
    exact pointMap_square (R := R) (⟨y, hy⟩ : GA.BoundaryRegular A I)
      (⟨A.regularAct I c y, hy1⟩ : GA.BoundaryRegular A I)
      (⟨chi hr I y, hy2⟩ : GA.BoundaryRegular A' (I.image r))
      (beta hr I ⟨A.regularAct I c y, hy1⟩)
      (⟨A'.regularAct (I.image r) (gph hr (memI I) c) (chi hr I y), hy3⟩ :
        GA.BoundaryRegular A' (I.image r))
      (Subtype.ext (chi_act hr I c y)) (GA.regDim A I - 1) (GA.regDim A I - 1)
      (GA.regDim A' (I.image r) - 1) rfl (congrArg (· - 1) (regDim_img hr hd I))
      (GA.bdCont A I c) ⟨beta hr I, (beta hr I).continuous⟩
      ⟨beta hr I, (beta hr I).continuous⟩ (GA.bdCont A' (I.image r) (gph hr (memI I) c))
      (ContinuousMap.ext fun u => Subtype.ext (chi_act hr I c u.val))
      (GA.bdCont_mapsTo_any A I y hy c) (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (GA.bdCont_mapsTo_any A' (I.image r) (chi hr I y) hy2 _)
      ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_bd hr hd I y hy v))
  · have hy1 : (A.regularAct I c y).val ∉ A.charts.bd I :=
      (GA.regularAct_mem_bd_iff A I y c).not.mpr hy
    have hy2 : (chi hr I y).val ∉ A'.charts.bd (I.image r) := mt (R_bd hr I y.val).2 hy
    rw [GA.chartTransport_of_not_bd A R I y hy c,
      GA.chartTransport_of_not_bd A' R (I.image r) (chi hr I y) hy2]
    refine (chartEq_heq_int hr hd I _ hy1 _).trans ?_
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    rw [show (eqToHom (GA.chartLine_of_not_bd A I (A.regularAct I c y) hy1 R)).hom
        (((eqToHom (GA.chartLine_of_not_bd A I (A.regularAct I c y) hy1 R).symm).hom ∘ₗ
          GA.interiorTransport A R I y c ∘ₗ (eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom) v) =
        GA.interiorTransport A R I y c ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom v)
        from GA.Impl.BoundaryExact.eqToHom_cancel _ _]
    exact pointMap_square (R := R) y (A.regularAct I c y) (chi hr I y)
      (chi hr I (A.regularAct I c y))
      (A'.regularAct (I.image r) (gph hr (memI I) c) (chi hr I y))
      (chi_act hr I c y) (GA.regDim A I) (GA.regDim A I) (GA.regDim A' (I.image r)) rfl
      (regDim_img hr hd I) (GA.regCont A I c) ⟨chi hr I, (chi hr I).continuous⟩
      ⟨chi hr I, (chi hr I).continuous⟩ (GA.regCont A' (I.image r) (gph hr (memI I) c))
      (ContinuousMap.ext fun u => chi_act hr I c u)
      (GA.regCont_mapsTo_any A I y c) (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (GA.regCont_mapsTo_any A' (I.image r) (chi hr I y) _)
      ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_int hr hd I y hy v))

theorem chartEq_action (I : Finset κ) (y : A.Regular I) (c : GA.Gamma A.lab I)
    (hc : A.charts.act I c y.val = y.val)
    (hc' : A'.charts.act (I.image r) (gph hr (memI I) c) (chi hr I y).val = (chi hr I y).val)
    (v : GA.chartLine A I y R) :
    chartEq hr hd I y ((GA.chartLineAction A I y c hc).hom v) =
      (GA.chartLineAction A' (I.image r) (chi hr I y) (gph hr (memI I) c) hc').hom
        (chartEq hr hd I y v) := by
  apply eq_of_heq
  by_cases hy : y.val ∈ A.charts.bd I
  · have hy2 : (chi hr I y).val ∈ A'.charts.bd (I.image r) := (R_bd hr I y.val).1 hy
    refine (chartEq_heq_bd hr hd I y hy _).trans ?_
    unfold GA.chartLineAction
    rw [dif_pos hy, dif_pos hy2]
    change HEq _ ((eqToHom (GA.chartLine_of_bd A' (I.image r) (chi hr I y) hy2 R).symm).hom
      ((GA.boundaryLineAction A' (I.image r) (chi hr I y) hy2 (gph hr (memI I) c) hc').hom
        ((eqToHom (GA.chartLine_of_bd A' (I.image r) (chi hr I y) hy2 R)).hom
          (chartEq hr hd I y v))))
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    change HEq (HA.pointMap R _ _ _ _ _ ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom
      ((eqToHom (GA.chartLine_of_bd A I y hy R).symm).hom
        ((GA.boundaryLineAction A I y hy c hc).hom
          ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom v))))) _
    rw [GA.Impl.BoundaryExact.eqToHom_cancel]
    exact pointMap_square (R := R) (⟨y, hy⟩ : GA.BoundaryRegular A I)
      (⟨y, hy⟩ : GA.BoundaryRegular A I)
      (⟨chi hr I y, hy2⟩ : GA.BoundaryRegular A' (I.image r))
      (⟨chi hr I y, hy2⟩ : GA.BoundaryRegular A' (I.image r))
      (⟨chi hr I y, hy2⟩ : GA.BoundaryRegular A' (I.image r))
      rfl (GA.regDim A I - 1) (GA.regDim A I - 1)
      (GA.regDim A' (I.image r) - 1) rfl (congrArg (· - 1) (regDim_img hr hd I))
      (GA.bdCont A I c) ⟨beta hr I, (beta hr I).continuous⟩
      ⟨beta hr I, (beta hr I).continuous⟩ (GA.bdCont A' (I.image r) (gph hr (memI I) c))
      (ContinuousMap.ext fun u => Subtype.ext (chi_act hr I c u.val))
      (GA.bdCont_mapsTo A I y hy c hc) (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (GA.bdCont_mapsTo A' (I.image r) (chi hr I y) hy2 _ hc')
      ((eqToHom (GA.chartLine_of_bd A I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_bd hr hd I y hy v))
  · have hy2 : (chi hr I y).val ∉ A'.charts.bd (I.image r) := mt (R_bd hr I y.val).2 hy
    refine (chartEq_heq_int hr hd I y hy _).trans ?_
    unfold GA.chartLineAction
    rw [dif_neg hy, dif_neg hy2]
    change HEq _ ((eqToHom (GA.chartLine_of_not_bd A' (I.image r) (chi hr I y) hy2 R).symm).hom
      ((GA.interiorLineAction A' (I.image r) (chi hr I y) (gph hr (memI I) c) hc').hom
        ((eqToHom (GA.chartLine_of_not_bd A' (I.image r) (chi hr I y) hy2 R)).hom
          (chartEq hr hd I y v))))
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    change HEq (HA.pointMap R _ _ _ _ _ ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
      ((eqToHom (GA.chartLine_of_not_bd A I y hy R).symm).hom
        ((GA.interiorLineAction A I y c hc).hom
          ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom v))))) _
    rw [GA.Impl.BoundaryExact.eqToHom_cancel]
    exact pointMap_square (R := R) y y (chi hr I y) (chi hr I y) (chi hr I y) rfl
      (GA.regDim A I) (GA.regDim A I) (GA.regDim A' (I.image r)) rfl (regDim_img hr hd I)
      (GA.regCont A I c) ⟨chi hr I, (chi hr I).continuous⟩
      ⟨chi hr I, (chi hr I).continuous⟩ (GA.regCont A' (I.image r) (gph hr (memI I) c))
      (ContinuousMap.ext fun u => chi_act hr I c u)
      (GA.regCont_mapsTo A I y c hc) (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (GA.regCont_mapsTo A' (I.image r) (chi hr I y) _ hc')
      ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_int hr hd I y hy v))

/-! #### The pulled back identification -/

theorem footPush (I : Finset κ) (x : X) (y : A.Regular I)
    (hf : GA.Foot A.transitions ∅ I y.val (A.base x)) :
    GA.Foot A'.transitions ∅ (I.image r) (chi hr I y).val (A'.base (g x)) := by
  have key : ∀ {J : Finset ι}, J = ∅ → ∀ (w : A'.charts.space (I.image r))
      (u : A'.charts.space J) (u' : A'.charts.space ∅), HEq u u' →
      GA.Foot A'.transitions J (I.image r) w u →
      GA.Foot A'.transitions ∅ (I.image r) w u' := by
    intro J hJ w u u' hu hF
    subst hJ
    rw [← eq_of_heq hu]
    exact hF
  exact key (Finset.image_empty r) _ _ _ (R_base hr x) ((R_foot hr ∅ I y.val (A.base x)).1 hf)

variable (O : GA.OrientationSystem X' R) (e : GA.OrientationIdentification A' R O)

/-- The identification `e` pulled back along `(g, r, h)`. -/
def pullbackIdentification : GA.OrientationIdentification A R (pullbackOrientation g O) :=
  fun I x y hf => (pullbackFiber g O x).trans
    ((e (I.image r) (g x) (chi hr I y) (footPush hr I x y hf)).trans
      (LinearEquiv.arrowCongr (obsEq hr (memI I)).symm (chartEq hr hd I y).symm))

theorem chartEq_pullbackIdentification (I : Finset κ) (x : X) (y : A.Regular I)
    (hf : GA.Foot A.transitions ∅ I y.val (A.base x)) (v : (pullbackOrientation g O).fiber x)
    (ℓ : GA.ObsLine A.lab I R) :
    chartEq hr hd I y (pullbackIdentification hr hd O e I x y hf v ℓ) =
      e (I.image r) (g x) (chi hr I y) (footPush hr I x y hf) (pullbackFiber g O x v)
        (obsEq hr (memI I) ℓ) := by
  change chartEq hr hd I y ((chartEq hr hd I y).symm
    (e (I.image r) (g x) (chi hr I y) (footPush hr I x y hf) (pullbackFiber g O x v)
      (obsEq hr (memI I) ℓ))) = _
  rw [LinearEquiv.apply_symm_apply]

end Atlas

end ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
