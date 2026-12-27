import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Normal
import ImplicitAtlas.Specs.Full.FA.PullbackIdentification

/-!
# Transport of orientation systems and identifications along homeomorphisms

Local orientability and equivariance, the characterisation of the pulled back identification by
the chart maps, the composition and identity laws, and the assembled statement.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom heq_pointMap pointMap_congr)

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem pullbackFiber_refl {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]
    (O : GA.OrientationSystem Y R) (x : Y)
    (v : (pullbackOrientation (Homeomorph.refl Y) O).fiber x) :
    pullbackFiber (Homeomorph.refl Y) O x v = v := by
  obtain ⟨V, hV, a, rfl⟩ := HA.Impl.AroundKernel.exists_rep
    (F := (pullbackOrientation (Homeomorph.refl Y) O).openModule) (S := {x}) v
  exact pullbackFiber_germ (Homeomorph.refl Y) O x V (Set.singleton_subset_iff.1 hV) a

section Atlas

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')
  {R : Type} [CommRing R]

include hr

theorem act_fixed_push (I : Finset κ) (c : GA.Gamma A.lab I) (y : A.charts.space I)
    (hc : A.charts.act I c y = y) :
    A'.charts.act (I.image r) (gph hr (memI I) c) (h I y) = h I y := by
  have h1 := R_act hr I c (gph hr (memI I) c) (fun a => gph_heq hr (memI I) c a) y
  rw [hc] at h1
  exact h1.symm

include hd in
theorem locallyOrientable_pullback (hlo : GA.LocallyOrientableOver A' R) :
    GA.LocallyOrientableOver A R := by
  intro I x hx c hc f
  have hx' : (chi hr I x).val ∈ GA.extraZero A'.charts ∅ (I.image r) := by
    have h1 := extraZero_natural hr ∅ I x.val hx
    rwa [Finset.image_empty] at h1
  have hc' : A'.charts.act (I.image r) (gph hr (memI I) c) (chi hr I x).val =
      (chi hr I x).val := act_fixed_push hr I c x.val hc
  let f' : GA.ObsLine A'.lab (I.image r) R ⟶ GA.chartLine A' (I.image r) (chi hr I x) R :=
    ModuleCat.ofHom ((chartEq hr hd I x).toLinearMap ∘ₗ f.hom ∘ₗ
      (obsEq (R := R) hr (memI I)).symm.toLinearMap)
  have key := hlo (I.image r) (chi hr I x) hx' (gph hr (memI I) c) hc' f'
  have hf' : ∀ w : GA.ObsLine A.lab I R,
      f'.hom (obsEq hr (memI I) w) = chartEq hr hd I x (f.hom w) := by
    intro w
    change chartEq hr hd I x (f.hom ((obsEq hr (memI I)).symm (obsEq hr (memI I) w))) = _
    rw [LinearEquiv.symm_apply_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have k := congrArg (fun m => m.hom (obsEq (R := R) hr (memI I) w)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
  rw [← obsEq_action hr (memI I) c w, hf', hf'] at k
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  apply (chartEq (R := R) hr hd I x).injective
  rw [chartEq_action hr hd I x c hc hc']
  exact k

variable (O : GA.OrientationSystem X' R) (e : GA.OrientationIdentification A' R O)

omit hr in
theorem identification_congr_point {J : Finset ι} (x : X') (y1 y2 : A'.Regular J) (hy : y1 = y2)
    (p1 : GA.Foot A'.transitions ∅ J y1.val (A'.base x))
    (p2 : GA.Foot A'.transitions ∅ J y2.val (A'.base x)) (v : O.fiber x)
    (w : GA.ObsLine A'.lab J R) :
    HEq (e J x y1 p1 v w) (e J x y2 p2 v w) := by
  subst hy
  rfl

theorem equivariant_pullback (he : GA.EquivariantIdentification A' R O e) :
    GA.EquivariantIdentification A R (pullbackOrientation g O)
      (pullbackIdentification hr hd O e) := by
  constructor
  · intro I x y p c p' v w
    apply (chartEq hr hd I (A.regularAct I c y)).injective
    rw [chartEq_pullbackIdentification, obsEq_action]
    have h1 := chartEq_transport hr hd I y c (pullbackIdentification hr hd O e I x y p v w)
    rw [chartEq_pullbackIdentification] at h1
    have hact := chi_act hr I c y
    have p'' : GA.Foot A'.transitions ∅ (I.image r)
        (A'.regularAct (I.image r) (gph hr (memI I) c) (chi hr I y)).val (A'.base (g x)) := by
      rw [← hact]
      exact footPush hr I x _ p'
    have h2 := he.1 (I.image r) (g x) (chi hr I y) (footPush hr I x y p)
      (gph hr (memI I) c) p'' (pullbackFiber g O x v) (obsEq hr (memI I) w)
    apply eq_of_heq
    refine (identification_congr_point O e (g x) _ _ hact _ p'' _ _).trans ?_
    exact (heq_of_eq h2).trans h1.symm
  · intro I x y p c hc v w
    have hc' : A'.charts.act (I.image r) (gph hr (memI I) c) (chi hr I y).val =
        (chi hr I y).val := act_fixed_push hr I c y.val hc
    apply (chartEq hr hd I y).injective
    rw [chartEq_pullbackIdentification, chartEq_action hr hd I y c hc hc',
      chartEq_pullbackIdentification, obsEq_action]
    exact he.2 (I.image r) (g x) (chi hr I y) (footPush hr I x y p) (gph hr (memI I) c) hc'
      (pullbackFiber g O x v) (obsEq hr (memI I) w)

theorem compatible_pullback (he : GA.CompatibleIdentification A' R O e) :
    GA.CompatibleIdentification A R (pullbackOrientation g O)
      (pullbackIdentification hr hd O e) :=
  ⟨sheaf_pullback hr hd O e he.1, equivariant_pullback hr hd O e he.2.1,
    normalCompatible_pullback hr hd O e he.2.2⟩

end Atlas

/-! ### Characterisation by the chart maps -/

section Char

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')

include hr

theorem obsLineMap_eq (I : Finset κ) (φ : C(GA.E A.lab I, GA.E A'.lab (I.image r)))
    (hφ0 : ∀ w (a : ↥I), HEq (φ w ⟨r a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ) (hE : GA.dimE A.lab I = GA.dimE A'.lab (I.image r))
    (ℓ : GA.ObsLine A.lab I ℤ) :
    (obsLineMap φ hφ hE).hom ℓ = obsEq (R := ℤ) hr (memI I) ℓ := by
  obtain rfl : φ = ⟨phi hr (memI I), (phi hr (memI I)).continuous⟩ := by
    refine ContinuousMap.ext fun w => funext fun b => ?_
    obtain ⟨a, rfl⟩ := (idx (memI (r := r) I)).surjective b
    exact eq_of_heq ((hφ0 w a).trans (phi_heq hr (memI I) w a).symm)
  apply eq_of_heq
  refine HEq.trans ?_ (obsEq_heq hr (memI I) ℓ).symm
  exact heq_eqToHom _ _

include hd in
theorem interiorLineMap_eq (I : Finset κ) (y : A.Regular I) (y' : A'.Regular (I.image r))
    (hy' : y' = chi hr I y) (hb : y.val ∉ A.charts.bd I)
    (hb' : y'.val ∉ A'.charts.bd (I.image r))
    (χ : C(A.Regular I, A'.Regular (I.image r))) (hχ0 : ∀ z, (χ z).val = h I z.val)
    (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ) (hn : GA.regDim A I = GA.regDim A' (I.image r))
    (u : GA.chartLine A I y ℤ) :
    HEq ((interiorLineMap _ _ χ hχ hb hb' hn).hom u) (chartEq (R := ℤ) hr hd I y u) := by
  obtain rfl : χ = ⟨chi hr I, (chi hr I).continuous⟩ :=
    ContinuousMap.ext fun z => Subtype.ext (hχ0 z)
  subst hy'
  refine HEq.trans ?_ (chartEq_heq_int hr hd I y hb u).symm
  exact (heq_eqToHom _ _).trans (heq_eqToHom _ _)

include hd in
theorem boundaryLineMap_eq (I : Finset κ) (y : A.Regular I) (y' : A'.Regular (I.image r))
    (hy' : y' = chi hr I y) (hb : y.val ∈ A.charts.bd I)
    (hb' : y'.val ∈ A'.charts.bd (I.image r))
    (χ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' (I.image r)))
    (hχ0 : ∀ z, (χ z).val.val = h I z.val.val)
    (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular A I)}ᶜ
      {(⟨y', hb'⟩ : GA.BoundaryRegular A' (I.image r))}ᶜ)
    (hn : GA.regDim A I = GA.regDim A' (I.image r)) (u : GA.chartLine A I y ℤ) :
    HEq ((boundaryLineMap _ _ χ hb hb' hχ hn).hom u) (chartEq (R := ℤ) hr hd I y u) := by
  obtain rfl : χ = ⟨beta hr I, (beta hr I).continuous⟩ :=
    ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (hχ0 z))
  subst hy'
  refine HEq.trans ?_ (chartEq_heq_bd hr hd I y hb u).symm
  exact (heq_eqToHom _ _).trans (heq_eqToHom _ _)

end Char

/-! ### Composition -/

section Comp

variable {X'' : Type} [TopologicalSpace X''] [CompactSpace X''] [T2Space X''] {ι : Type}
  [DecidableEq ι] {d'' : ℤ} {A'' : GA.Atlas X'' ι d''} {R : Type} [CommRing R]

theorem identification_congr (O : GA.OrientationSystem X'' R)
    (e : GA.OrientationIdentification A'' R O) {J J' : Finset ι} (hJ : J = J') {x x' : X''}
    (hx : x = x') (y : A''.Regular J) (y' : A''.Regular J') (hy : HEq y y')
    (p : GA.Foot A''.transitions ∅ J y.val (A''.base x))
    (p' : GA.Foot A''.transitions ∅ J' y'.val (A''.base x'))
    (v : O.fiber x) (v' : O.fiber x') (hv : HEq v v') (w : GA.ObsLine A''.lab J R)
    (w' : GA.ObsLine A''.lab J' R) (hw : HEq w w') :
    HEq (e J x y p v w) (e J' x' y' p' v' w') := by
  subst hJ hx
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hw
  rfl

theorem regular_heq {J J' : Finset ι} (hJ : J = J') (y : A''.Regular J) (y' : A''.Regular J')
    (hy : HEq y.val y'.val) : HEq y y' := by
  subst hJ
  exact heq_of_eq (Subtype.ext (eq_of_heq hy))

theorem pointMap_heq_regular {Y : Type} [TopologicalSpace Y] {J J' : Finset ι} (hJ : J = J')
    (y : Y) (z : A''.Regular J) (z' : A''.Regular J') (hz : HEq z.val z'.val) (n : ℕ)
    (f : C(Y, A''.Regular J)) (f' : C(Y, A''.Regular J')) (hf : ∀ u, HEq (f u).val (f' u).val)
    (h1 : Set.MapsTo f {y}ᶜ {z}ᶜ) (h2 : Set.MapsTo f' {y}ᶜ {z'}ᶜ) (a : HA.pointH R y n) :
    HEq (HA.pointMap R y z n f h1 a) (HA.pointMap R y z' n f' h2 a) := by
  subst hJ
  obtain rfl : z = z' := Subtype.ext (eq_of_heq hz)
  obtain rfl : f = f' := ContinuousMap.ext fun u => Subtype.ext (eq_of_heq (hf u))
  rfl

theorem pointMap_heq_boundary {Y : Type} [TopologicalSpace Y] {J J' : Finset ι} (hJ : J = J')
    (y : Y) (z : GA.BoundaryRegular A'' J) (z' : GA.BoundaryRegular A'' J')
    (hz : HEq z.val.val z'.val.val) (n : ℕ)
    (f : C(Y, GA.BoundaryRegular A'' J)) (f' : C(Y, GA.BoundaryRegular A'' J'))
    (hf : ∀ u, HEq (f u).val.val (f' u).val.val)
    (h1 : Set.MapsTo f {y}ᶜ {z}ᶜ) (h2 : Set.MapsTo f' {y}ᶜ {z'}ᶜ) (a : HA.pointH R y n) :
    HEq (HA.pointMap R y z n f h1 a) (HA.pointMap R y z' n f' h2 a) := by
  subst hJ
  obtain rfl : z = z' := Subtype.ext (Subtype.ext (eq_of_heq hz))
  obtain rfl : f = f' := ContinuousMap.ext fun u =>
    Subtype.ext (Subtype.ext (eq_of_heq (hf u)))
  rfl

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {κ μ : Type} [DecidableEq κ] [DecidableEq μ] {d d' : ℤ}
  {A : GA.Atlas X μ d} {A' : GA.Atlas X' κ d'} {g₁ : X' ≃ₜ X''} {r₁ : κ ≃ ι}
  {h₁ : ∀ I : Finset κ, A'.charts.space I ≃ₜ A''.charts.space (I.image r₁)}
  (hr₁ : IsRestriction A'.toPre A''.toPre r₁ (fun x y => y = g₁ x) h₁) (e₁ : d' = d'')
  {g₂ : X ≃ₜ X'} {r₂ : μ ≃ κ}
  {h₂ : ∀ I : Finset μ, A.charts.space I ≃ₜ A'.charts.space (I.image r₂)}
  (hr₂ : IsRestriction A.toPre A'.toPre r₂ (fun x y => y = g₂ x) h₂) (e₂ : d = d')
  {h₃ : ∀ I : Finset μ, A.charts.space I ≃ₜ A''.charts.space (I.image (r₂.trans r₁))}
  (hr₃ : IsRestriction A.toPre A''.toPre (r₂.trans r₁) (fun x y => y = (g₂.trans g₁) x) h₃)
  (hh : ∀ I y, HEq (h₃ I y) (h₁ _ (h₂ I y)))

theorem image_trans (I : Finset μ) : I.image (r₂.trans r₁) = (I.image r₂).image r₁ := by
  rw [Finset.image_image]
  rfl

include hr₁ hr₂ hr₃ hh

theorem obsEq_comp (I : Finset μ) (ℓ : GA.ObsLine A.lab I R) :
    HEq (obsEq hr₃ (memI I) ℓ) (obsEq hr₁ (memI (I.image r₂)) (obsEq hr₂ (memI I) ℓ)) := by
  have key : ∀ (J J' : Finset ι) (hJ : J = J') (f : C(GA.E A.lab I, GA.E A''.lab J))
      (f' : C(GA.E A.lab I, GA.E A''.lab J'))
      (_ : ∀ w (a : ↥J) (b : ↥J'), a.1 = b.1 → HEq (f w a) (f' w b))
      (h1 : Set.MapsTo f {0}ᶜ {0}ᶜ) (h2 : Set.MapsTo f' {0}ᶜ {0}ᶜ) (n : ℕ)
      (a : HA.pointH R (0 : GA.E A.lab I) n),
      HEq (HA.pointMap R (0 : GA.E A.lab I) (0 : GA.E A''.lab J) n f h1 a)
        (HA.pointMap R (0 : GA.E A.lab I) (0 : GA.E A''.lab J') n f' h2 a) := by
    intro J J' hJ f f' hf h1 h2 n a
    subst hJ
    obtain rfl : f = f' := ContinuousMap.ext fun w => funext fun a =>
      eq_of_heq (hf w a a rfl)
    rfl
  let p1 : C(GA.E A'.lab (I.image r₂), GA.E A''.lab ((I.image r₂).image r₁)) :=
    ⟨phi hr₁ (memI (I.image r₂)), (phi hr₁ (memI (I.image r₂))).continuous⟩
  let p2 : C(GA.E A.lab I, GA.E A'.lab (I.image r₂)) :=
    ⟨phi hr₂ (memI I), (phi hr₂ (memI I)).continuous⟩
  have h02 : p2 0 = 0 := phi_zero hr₂ (memI I)
  have h01 : p1 0 = 0 := phi_zero hr₁ (memI (I.image r₂))
  have m2 : Set.MapsTo p2 {0}ᶜ {0}ᶜ := mapsTo_homeo _ _ _ h02
  have m1 : Set.MapsTo p1 {0}ᶜ {0}ᶜ := mapsTo_homeo _ _ _ h01
  have s2 : HEq (obsEq hr₂ (memI I) ℓ) (HA.pointMap R (0 : GA.E A.lab I)
      (0 : GA.E A'.lab (I.image r₂)) (GA.dimE A.lab I) p2 m2 ℓ) := obsEq_heq hr₂ (memI I) ℓ
  have s1 : HEq (obsEq hr₁ (memI (I.image r₂)) (obsEq hr₂ (memI I) ℓ))
      (HA.pointMap R (0 : GA.E A'.lab (I.image r₂))
        (0 : GA.E A''.lab ((I.image r₂).image r₁)) (GA.dimE A.lab I) p1 m1
        (HA.pointMap R (0 : GA.E A.lab I) (0 : GA.E A'.lab (I.image r₂)) (GA.dimE A.lab I)
          p2 m2 ℓ)) :=
    (obsEq_heq hr₁ (memI (I.image r₂)) _).trans
      (heq_pointMap (R := R) rfl rfl p1 _ m1 (dim_eq hr₂ (memI I)).symm s2)
  refine (obsEq_heq hr₃ (memI I) ℓ).trans (HEq.trans ?_ s1.symm)
  rw [← HA.Impl.LocalCross.pointMap_comp]
  refine key _ _ (image_trans (r₁ := r₁) (r₂ := r₂) I) _ _ (fun w a b hab => ?_) _ _ _ _
  obtain ⟨c, rfl⟩ := (idx (memI (r := r₂.trans r₁) I)).surjective a
  have hb : b = idx (memI (r := r₁) (I.image r₂)) (idx (memI (r := r₂) I) c) :=
    Subtype.ext hab.symm
  subst hb
  refine (heq_of_eq (phi_apply hr₃ (memI I) w c)).trans ((eps_heq hr₃ c.1 _).trans ?_)
  exact ((phi_heq hr₁ (memI (I.image r₂)) (p2 w) (idx (memI (r := r₂) I) c)).trans
    (phi_heq hr₂ (memI I) w c)).symm

theorem chartEq_comp (I : Finset μ) (y : A.Regular I) (u : GA.chartLine A I y R) :
    HEq (chartEq hr₃ (e₂.trans e₁) I y u)
      (chartEq hr₁ e₁ (I.image r₂) (chi hr₂ I y) (chartEq hr₂ e₂ I y u)) := by
  have hval : ∀ z : A.Regular I,
      HEq (chi hr₃ I z).val (chi hr₁ (I.image r₂) (chi hr₂ I z)).val := fun z => hh I z.val
  by_cases hy : y.val ∈ A.charts.bd I
  · have hy2 : (chi hr₂ I y).val ∈ A'.charts.bd (I.image r₂) := (R_bd hr₂ I y.val).1 hy
    have hy1 : (chi hr₁ (I.image r₂) (chi hr₂ I y)).val ∈
        A''.charts.bd ((I.image r₂).image r₁) := (R_bd hr₁ _ _).1 hy2
    have s2 := chartEq_heq_bd hr₂ e₂ I y hy u
    have s1 := chartEq_heq_bd hr₁ e₁ (I.image r₂) (chi hr₂ I y) hy2 (chartEq hr₂ e₂ I y u)
    have s4 := (heq_eqToHom (GA.chartLine_of_bd A' (I.image r₂) (chi hr₂ I y) hy2 R)
      (chartEq hr₂ e₂ I y u)).trans s2
    have s5 := heq_pointMap (R := R)
      (x := (⟨chi hr₂ I y, hy2⟩ : GA.BoundaryRegular A' (I.image r₂))) (x' := ⟨chi hr₂ I y, hy2⟩)
      (y := (⟨chi hr₁ (I.image r₂) (chi hr₂ I y), hy1⟩ :
        GA.BoundaryRegular A'' ((I.image r₂).image r₁)))
      (y' := ⟨chi hr₁ (I.image r₂) (chi hr₂ I y), hy1⟩) rfl rfl
      (⟨beta hr₁ (I.image r₂), (beta hr₁ (I.image r₂)).continuous⟩ :
        C(GA.BoundaryRegular A' (I.image r₂), GA.BoundaryRegular A'' ((I.image r₂).image r₁)))
      (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl)
      (congrArg (· - 1) (regDim_img hr₂ e₂ I).symm) s4
    refine (chartEq_heq_bd hr₃ (e₂.trans e₁) I y hy u).trans (HEq.trans ?_ (s1.trans s5).symm)
    rw [← HA.Impl.LocalCross.pointMap_comp]
    exact pointMap_heq_boundary (R := R) (image_trans (r₁ := r₁) (r₂ := r₂) I) _ _ _
      (hval y) _ _ _ (fun z => hval z.val) _ _ _
  · have hy2 : (chi hr₂ I y).val ∉ A'.charts.bd (I.image r₂) := mt (R_bd hr₂ I y.val).2 hy
    have s2 := chartEq_heq_int hr₂ e₂ I y hy u
    have s1 := chartEq_heq_int hr₁ e₁ (I.image r₂) (chi hr₂ I y) hy2 (chartEq hr₂ e₂ I y u)
    have s4 := (heq_eqToHom (GA.chartLine_of_not_bd A' (I.image r₂) (chi hr₂ I y) hy2 R)
      (chartEq hr₂ e₂ I y u)).trans s2
    have s5 := heq_pointMap (R := R) (x := chi hr₂ I y) (x' := chi hr₂ I y)
      (y := chi hr₁ (I.image r₂) (chi hr₂ I y)) (y' := chi hr₁ (I.image r₂) (chi hr₂ I y))
      rfl rfl (⟨chi hr₁ (I.image r₂), (chi hr₁ (I.image r₂)).continuous⟩ :
        C(A'.Regular (I.image r₂), A''.Regular ((I.image r₂).image r₁)))
      (mapsTo_homeo _ _ _ rfl) (mapsTo_homeo _ _ _ rfl) (regDim_img hr₂ e₂ I).symm s4
    refine (chartEq_heq_int hr₃ (e₂.trans e₁) I y hy u).trans (HEq.trans ?_ (s1.trans s5).symm)
    rw [← HA.Impl.LocalCross.pointMap_comp]
    exact pointMap_heq_regular (R := R) (image_trans (r₁ := r₁) (r₂ := r₂) I) _ _ _
      (hval y) _ _ _ hval _ _ _

theorem pullbackIdentification_comp (O : GA.OrientationSystem X'' R)
    (e : GA.OrientationIdentification A'' R O) :
    HEq (pullbackIdentification hr₃ (e₂.trans e₁) O e)
      (pullbackIdentification hr₂ e₂ (pullbackOrientation g₁ O)
        (pullbackIdentification hr₁ e₁ O e)) := by
  refine heq_of_eq ?_
  funext I x y hf
  refine LinearEquiv.ext fun v => LinearMap.ext fun ℓ => ?_
  apply (chartEq hr₃ (e₂.trans e₁) I y).injective
  rw [chartEq_pullbackIdentification]
  apply eq_of_heq
  refine HEq.trans ?_ (chartEq_comp hr₁ e₁ hr₂ e₂ hr₃ hh I y _).symm
  have h2 := chartEq_pullbackIdentification hr₂ e₂ (pullbackOrientation g₁ O)
    (pullbackIdentification hr₁ e₁ O e) I x y hf v ℓ
  have h1 := chartEq_pullbackIdentification hr₁ e₁ O e (I.image r₂) (g₂ x) (chi hr₂ I y)
    (footPush hr₂ I x y hf) (pullbackFiber g₂ (pullbackOrientation g₁ O) x v)
    (obsEq hr₂ (memI I) ℓ)
  refine HEq.trans ?_ (heq_of_eq ((congrArg (chartEq hr₁ e₁ _ _) h2).trans h1)).symm
  have hJ := image_trans (r₁ := r₁) (r₂ := r₂) I
  exact identification_congr O e hJ rfl _ _ (regular_heq hJ _ _ (hh I y.val)) _ _ _ _
    (heq_of_eq (pullbackFiber_trans g₂ g₁ O x v)) _ _ (obsEq_comp hr₁ hr₂ hr₃ hh I ℓ)

end Comp

/-! ### Identity -/

section Ident

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
  [DecidableEq ι] {d : ℤ} {A : GA.Atlas X ι d}
  {h : ∀ I : Finset ι, A.charts.space I ≃ₜ A.charts.space (I.image (Equiv.refl ι))}
  (hr : IsRestriction A.toPre A.toPre (Equiv.refl ι)
    (fun x y => y = (Homeomorph.refl X) x) h)
  (hh : ∀ I y, HEq (h I y) y) {R : Type} [CommRing R]

theorem image_refl (I : Finset ι) : I.image (Equiv.refl ι) = I := Finset.image_id

include hr hh

theorem obsEq_refl (I : Finset ι) (ℓ : GA.ObsLine A.lab I R) :
    HEq (obsEq hr (memI I) ℓ) ℓ := by
  have key : ∀ (J : Finset ι) (hJ : J = I) (f : C(GA.E A.lab I, GA.E A.lab J))
      (_ : ∀ w (a : ↥J) (b : ↥I), a.1 = b.1 → HEq (f w a) (w b))
      (h1 : Set.MapsTo f {0}ᶜ {0}ᶜ) (n : ℕ) (a : HA.pointH R (0 : GA.E A.lab I) n),
      HEq (HA.pointMap R (0 : GA.E A.lab I) (0 : GA.E A.lab J) n f h1 a) a := by
    intro J hJ f hf h1 n a
    subst hJ
    exact heq_of_eq (pointMap_self (R := R) _ _ f
      (ContinuousMap.ext fun w => funext fun a => eq_of_heq (hf w a a rfl)) h1 a)
  refine (obsEq_heq hr (memI I) ℓ).trans (key _ (image_refl I) _ (fun w a b hab => ?_) _ _ _)
  obtain ⟨c, rfl⟩ := (idx (memI (r := Equiv.refl ι) I)).surjective a
  obtain rfl : c = b := Subtype.ext hab
  exact (heq_of_eq (phi_apply hr (memI I) w c)).trans (eps_heq hr c.1 _)

theorem chartEq_refl (I : Finset ι) (y : A.Regular I) (u : GA.chartLine A I y R) :
    HEq (chartEq hr rfl I y u) u := by
  have hval : ∀ z : A.Regular I, HEq (chi hr I z).val z.val := fun z => hh I z.val
  by_cases hy : y.val ∈ A.charts.bd I
  · have key : ∀ (J : Finset ι) (hJ : J = I)
        (β : C(GA.BoundaryRegular A I, GA.BoundaryRegular A J))
        (_ : ∀ z, HEq (β z).val.val z.val.val) (z : GA.BoundaryRegular A I)
        (z' : GA.BoundaryRegular A J) (_ : HEq z'.val.val z.val.val)
        (h1 : Set.MapsTo β {z}ᶜ {z'}ᶜ) (n : ℕ) (a : HA.pointH R z n),
        HEq (HA.pointMap R z z' n β h1 a) a := by
      intro J hJ β hβ z z' hz h1 n a
      subst hJ
      obtain rfl : z' = z := Subtype.ext (Subtype.ext (eq_of_heq hz))
      exact heq_of_eq (pointMap_self (R := R) _ _ β
        (ContinuousMap.ext fun w => Subtype.ext (Subtype.ext (eq_of_heq (hβ w)))) h1 a)
    refine (chartEq_heq_bd hr rfl I y hy u).trans
      ((key _ (image_refl I) _ (fun z => ?_) _ _ ?_ _ _ _).trans (heq_eqToHom _ _))
    · exact hval z.val
    · exact hval y
  · have key : ∀ (J : Finset ι) (hJ : J = I) (χ : C(A.Regular I, A.Regular J))
        (_ : ∀ z, HEq (χ z).val z.val) (z : A.Regular I) (z' : A.Regular J)
        (_ : HEq z'.val z.val) (h1 : Set.MapsTo χ {z}ᶜ {z'}ᶜ) (n : ℕ)
        (a : HA.pointH R z n), HEq (HA.pointMap R z z' n χ h1 a) a := by
      intro J hJ χ hχ z z' hz h1 n a
      subst hJ
      obtain rfl : z' = z := Subtype.ext (eq_of_heq hz)
      exact heq_of_eq (pointMap_self (R := R) _ _ χ
        (ContinuousMap.ext fun w => Subtype.ext (eq_of_heq (hχ w))) h1 a)
    refine (chartEq_heq_int hr rfl I y hy u).trans
      ((key _ (image_refl I) _ (fun z => ?_) _ _ ?_ _ _ _).trans (heq_eqToHom _ _))
    · exact hval z
    · exact hval y

theorem pullbackIdentification_refl (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O) :
    HEq (pullbackIdentification hr rfl O e) e := by
  refine heq_of_eq ?_
  funext I x y hf
  refine LinearEquiv.ext fun v => LinearMap.ext fun ℓ => ?_
  apply (chartEq hr rfl I y).injective
  rw [chartEq_pullbackIdentification]
  apply eq_of_heq
  refine HEq.trans ?_ (chartEq_refl hr hh I y _).symm
  have hJ := image_refl (ι := ι) I
  have hy : HEq (chi hr I y) y := regular_heq hJ _ _ (hh I y.val)
  exact identification_congr O e hJ rfl _ _ hy _ _ _ _
    (heq_of_eq (pullbackFiber_refl O x v)) _ _ (obsEq_refl hr hh I ℓ)

end Ident

end ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

namespace ImplicitAtlas.Full.FA.ResolutionPullback

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

export TransportOrient (pullbackOrientation pullbackFiber)

/-- The identification `e` of `A'` pulled back to `A` along the atlas identification
`(g, r, h)`. -/
def pullbackIdentification {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι]
    [DecidableEq κ] {d d' : ℤ} (A : GA.Atlas X κ d) (A' : GA.Atlas X' ι d') (g : X ≃ₜ X')
    (r : κ ≃ ι) (h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r))
    (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')
    {R : Type} [CommRing R] (O : GA.OrientationSystem X' R)
    (e : GA.OrientationIdentification A' R O) :
    GA.OrientationIdentification A R (pullbackOrientation g O) :=
  TransportOrient.pullbackIdentification hr hd O e

/-- Transport of orientation systems and of identifications along homeomorphisms of atlases. -/
theorem torient_proved :
    (∀ (R : Type) [CommRing R] {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
      (g : X ≃ₜ X') (O : GA.OrientationSystem X' R),
    (pullbackOrientation g O).openModule =
      HA.directOpen (⟨g.symm, g.symm.continuous⟩ : C(X', X)) O.openModule ∧
    ∀ (K : Set X) (s : ∀ x : K, (pullbackOrientation g O).fiber x.1) (K' : Set X')
      (s' : ∀ y : K', O.fiber y.1), K' = g '' K →
      (∀ (x : K) (y : K'), y.1 = g x.1 → HEq (s' y) (pullbackFiber g O x.1 (s x))) →
      (GA.IsSection (pullbackOrientation g O) K s ↔ GA.IsSection O K' s')) ∧
  (∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (O : GA.OrientationSystem X R),
    pullbackOrientation (Homeomorph.refl X) O = O) ∧
  (∀ (R : Type) [CommRing R] (X X' X'' : Type) [TopologicalSpace X] [TopologicalSpace X']
      [TopologicalSpace X''] (g : X ≃ₜ X') (g' : X' ≃ₜ X'') (O : GA.OrientationSystem X'' R),
    pullbackOrientation g (pullbackOrientation g' O) = pullbackOrientation (g.trans g') O ∧
    ∀ x v w, HEq w v → HEq (pullbackFiber (g.trans g') O x w)
      (pullbackFiber g' O (g x) (pullbackFiber g (pullbackOrientation g' O) x v))) ∧
  (∀ {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
      {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
      (A : GA.Atlas X κ d) (A' : GA.Atlas X' ι d') (g : X ≃ₜ X') (r : κ ≃ ι)
      (h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r))
      (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h) (hd : d = d')
      (O : GA.OrientationSystem X' ℤ) (e : GA.OrientationIdentification A' ℤ O),
    (GA.CompatibleIdentification A' ℤ O e →
      GA.CompatibleIdentification A ℤ (pullbackOrientation g O)
        (pullbackIdentification A A' g r h hr hd O e)) ∧
    (GA.LocallyOrientable A' → GA.LocallyOrientable A) ∧
    (∀ (I : Finset κ) (x : X) (y : A.Regular I)
        (hf : GA.Foot A.transitions ∅ I y.val (A.base x))
        (y' : A'.Regular (I.image r))
        (hf' : GA.Foot A'.transitions ∅ (I.image r) y'.val (A'.base (g x)))
        (_ : y'.val = h I y.val)
        (hb : y.val ∉ A.charts.bd I) (hb' : y'.val ∉ A'.charts.bd (I.image r))
        (φ : C(GA.E A.lab I, GA.E A'.lab (I.image r)))
        (_ : ∀ w (a : ↥I), HEq (φ w ⟨r a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
        (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
        (χ : C(A.Regular I, A'.Regular (I.image r)))
        (_ : ∀ z, (χ z).val = h I z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
        (hE : GA.dimE A.lab I = GA.dimE A'.lab (I.image r))
        (hn : GA.regDim A I = GA.regDim A' (I.image r))
        (v : ↥((pullbackOrientation g O).fiber x)) (ℓ : GA.ObsLine A.lab I ℤ),
      (e (I.image r) (g x) y' hf' (pullbackFiber g O x v)) ((obsLineMap φ hφ hE).hom ℓ) =
        (interiorLineMap _ _ χ hχ hb hb' hn).hom
          (((pullbackIdentification A A' g r h hr hd O e) I x y hf v) ℓ)) ∧
    (∀ (I : Finset κ) (x : X) (y : A.Regular I)
        (hf : GA.Foot A.transitions ∅ I y.val (A.base x))
        (y' : A'.Regular (I.image r))
        (hf' : GA.Foot A'.transitions ∅ (I.image r) y'.val (A'.base (g x)))
        (_ : y'.val = h I y.val)
        (hb : y.val ∈ A.charts.bd I) (hb' : y'.val ∈ A'.charts.bd (I.image r))
        (φ : C(GA.E A.lab I, GA.E A'.lab (I.image r)))
        (_ : ∀ w (a : ↥I), HEq (φ w ⟨r a.1, Finset.mem_image_of_mem _ a.2⟩) (w a))
        (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
        (χ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' (I.image r)))
        (_ : ∀ z, (χ z).val.val = h I z.val.val)
        (hχ : Set.MapsTo χ {(⟨y, hb⟩ : GA.BoundaryRegular A I)}ᶜ
          {(⟨y', hb'⟩ : GA.BoundaryRegular A' (I.image r))}ᶜ)
        (hE : GA.dimE A.lab I = GA.dimE A'.lab (I.image r))
        (hn : GA.regDim A I = GA.regDim A' (I.image r))
        (v : ↥((pullbackOrientation g O).fiber x)) (ℓ : GA.ObsLine A.lab I ℤ),
      (e (I.image r) (g x) y' hf' (pullbackFiber g O x v)) ((obsLineMap φ hφ hE).hom ℓ) =
        (boundaryLineMap _ _ χ hb hb' hχ hn).hom
          (((pullbackIdentification A A' g r h hr hd O e) I x y hf v) ℓ))) ∧
  (∀ {X X' X'' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [TopologicalSpace X''] [CompactSpace X'']
      [T2Space X''] {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] {d d' d'' : ℤ}
      (A : GA.Atlas X μ d) (A' : GA.Atlas X' κ d') (A'' : GA.Atlas X'' ι d'')
      (g₁ : X' ≃ₜ X'') (r₁ : κ ≃ ι)
      (h₁ : ∀ I : Finset κ, A'.charts.space I ≃ₜ A''.charts.space (I.image r₁))
      (hr₁ : IsRestriction A'.toPre A''.toPre r₁ (fun x y => y = g₁ x) h₁) (e₁ : d' = d'')
      (g₂ : X ≃ₜ X') (r₂ : μ ≃ κ)
      (h₂ : ∀ I : Finset μ, A.charts.space I ≃ₜ A'.charts.space (I.image r₂))
      (hr₂ : IsRestriction A.toPre A'.toPre r₂ (fun x y => y = g₂ x) h₂) (e₂ : d = d')
      (h₃ : ∀ I : Finset μ, A.charts.space I ≃ₜ A''.charts.space (I.image (r₂.trans r₁)))
      (hr₃ : IsRestriction A.toPre A''.toPre (r₂.trans r₁) (fun x y => y = (g₂.trans g₁) x) h₃),
    (∀ I y, HEq (h₃ I y) (h₁ _ (h₂ I y))) →
    ∀ (O : GA.OrientationSystem X'' ℤ) (e : GA.OrientationIdentification A'' ℤ O),
      HEq (pullbackIdentification A A'' (g₂.trans g₁) (r₂.trans r₁) h₃ hr₃ (e₂.trans e₁) O e)
        (pullbackIdentification A A' g₂ r₂ h₂ hr₂ e₂ (pullbackOrientation g₁ O)
          (pullbackIdentification A' A'' g₁ r₁ h₁ hr₁ e₁ O e))) ∧
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      {d : ℤ} (A : GA.Atlas X ι d)
      (h : ∀ I : Finset ι, A.charts.space I ≃ₜ A.charts.space (I.image (Equiv.refl ι)))
      (hr : IsRestriction A.toPre A.toPre (Equiv.refl ι)
        (fun x y => y = (Homeomorph.refl X) x) h),
    (∀ I y, HEq (h I y) y) →
    ∀ (O : GA.OrientationSystem X ℤ) (e : GA.OrientationIdentification A ℤ O),
      HEq (pullbackIdentification A A (Homeomorph.refl X) (Equiv.refl ι) h hr rfl O e) e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ X X' _ _ _ _ _ _ g O
    exact ⟨rfl, fun K s K' s' hK hs =>
      TransportOrient.isSection_pullback_iff g O K s K' s' hK hs⟩
  · intro R _ X _ O
    exact TransportOrient.pullbackOrientation_refl O
  · intro R _ X X' X'' _ _ _ g g' O
    refine ⟨TransportOrient.pullbackOrientation_trans g g' O, fun x v w hw => ?_⟩
    obtain rfl := eq_of_heq hw
    exact heq_of_eq (TransportOrient.pullbackFiber_trans g g' O x w)
  · intro X X' _ _ _ _ _ _ ι κ _ _ d d' A A' g r h hr hd O e
    refine ⟨fun he => TransportOrient.compatible_pullback hr hd O e he, fun hlo => ?_, ?_, ?_⟩
    · exact (GA.locallyOrientableOver_int_iff A).1
        (TransportOrient.locallyOrientable_pullback hr hd
          ((GA.locallyOrientableOver_int_iff A').2 hlo))
    · intro I x y hf y' hf' hy' hb hb' φ hφ0 hφ χ hχ0 hχ hE hn v ℓ
      have hyy : y' = TransportOrient.chi hr I y := Subtype.ext hy'
      rw [TransportOrient.obsLineMap_eq hr I φ hφ0 hφ hE]
      have h1 := TransportOrient.interiorLineMap_eq hr hd I y y' hyy hb hb' χ hχ0 hχ hn
        (((pullbackIdentification A A' g r h hr hd O e) I x y hf v) ℓ)
      subst hyy
      refine eq_of_heq (HEq.trans (heq_of_eq ?_) h1.symm)
      exact (TransportOrient.chartEq_pullbackIdentification hr hd O e I x y hf v ℓ).symm
    · intro I x y hf y' hf' hy' hb hb' φ hφ0 hφ χ hχ0 hχ hE hn v ℓ
      have hyy : y' = TransportOrient.chi hr I y := Subtype.ext hy'
      rw [TransportOrient.obsLineMap_eq hr I φ hφ0 hφ hE]
      have h1 := TransportOrient.boundaryLineMap_eq hr hd I y y' hyy hb hb' χ hχ0 hχ hn
        (((pullbackIdentification A A' g r h hr hd O e) I x y hf v) ℓ)
      subst hyy
      refine eq_of_heq (HEq.trans (heq_of_eq ?_) h1.symm)
      exact (TransportOrient.chartEq_pullbackIdentification hr hd O e I x y hf v ℓ).symm
  · intro X X' X'' _ _ _ _ _ _ _ _ _ ι κ μ _ _ _ d d' d'' A A' A'' g₁ r₁ h₁ hr₁ e₁ g₂ r₂ h₂
      hr₂ e₂ h₃ hr₃ hh O e
    exact TransportOrient.pullbackIdentification_comp hr₁ e₁ hr₂ e₂ hr₃ hh O e
  · intro X _ _ _ ι _ d A h hr hh O e
    exact TransportOrient.pullbackIdentification_refl hr hh O e

end ImplicitAtlas.Full.FA.ResolutionPullback
