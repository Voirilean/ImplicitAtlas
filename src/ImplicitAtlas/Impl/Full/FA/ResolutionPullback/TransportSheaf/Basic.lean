import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Orientation
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero

/-!
# Pullback of orientation systems along homeomorphisms

For a homeomorphism `g : X ≃ₜ X'` and a rank-one local system `O` on `X'`, the system
`pullbackOrientation g O` has sections over `U` equal to the sections of `O` over `g '' U`
(`HA.directOpen g.symm`). Its stalk at `x` is identified with the stalk of `O` at `g x`, and local
representability of sections is transported in both directions.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata (pbSub pbOfSection pbModule
  pb_rankOne)

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R] {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X'']

/-- The inverse homeomorphism as a continuous map. -/
def hsymm (g : X ≃ₜ X') : C(X', X) := ⟨g.symm, g.symm.continuous⟩

theorem mem_comap_symm (g : X ≃ₜ X') {U : Opens X} {z : X} (hz : z ∈ U) :
    g z ∈ Opens.comap (hsymm g) U := by
  show g.symm (g z) ∈ U
  rw [g.symm_apply_apply]
  exact hz

theorem comap_comap_le (g : X ≃ₜ X') (V : Opens X') :
    Opens.comap (hsymm g) (Opens.comap ⟨g, g.continuous⟩ V) ≤ V := by
  intro y hy
  change g (g.symm y) ∈ V at hy
  rwa [g.apply_symm_apply] at hy

theorem germ_congr_point {Y : Type} [TopologicalSpace Y] (M : HA.OpenModule R Y) (U V : Opens Y)
    {y y' : Y} (e : y = y') (h1 : y ∈ U) (h2 : y ∈ V) (h1' : y' ∈ U) (h2' : y' ∈ V)
    (a : M.obj U) (b : M.obj V) (hab : HA.openGerm M U y h1 a = HA.openGerm M V y h2 b) :
    HA.openGerm M U y' h1' a = HA.openGerm M V y' h2' b := by
  subst e
  exact hab

theorem germ_heq_point {Y : Type} [TopologicalSpace Y] (M : HA.OpenModule R Y) (U : Opens Y)
    {y y' : Y} (e : y = y') (h : y ∈ U) (h' : y' ∈ U) (a : M.obj U) :
    HEq (HA.openGerm M U y h a) (HA.openGerm M U y' h' a) := by
  subst e
  rfl

/-! ### The rank-one condition -/

section Rank

variable (g : X ≃ₜ X') (O : GA.OrientationSystem X' R)

/-- A section of the direct image as a locally represented family of germs along `g`. -/
def toPb (U : Opens X) :
    (HA.directOpen (hsymm g) O.openModule).obj U →ₗ[R] pbSub O g U where
  toFun a := pbOfSection O g g.continuous (Opens.comap (hsymm g) U) a U
    (fun _ hz => mem_comap_symm g hz)
  map_add' a b := Subtype.ext (funext fun z => map_add (HA.openGerm O.openModule
    (Opens.comap (hsymm g) U) (g z.val) (mem_comap_symm g z.property)).hom a b)
  map_smul' r a := Subtype.ext (funext fun z => map_smul (HA.openGerm O.openModule
    (Opens.comap (hsymm g) U) (g z.val) (mem_comap_symm g z.property)).hom r a)

theorem toPb_injective (U : Opens X) : Function.Injective (toPb g O U) := by
  intro a b h
  apply (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf (Opens.comap (hsymm g) U)).1
  apply Subtype.ext
  funext y
  have hz : g.symm y.val ∈ U := y.property
  have h' := congrArg (fun s : pbSub O g U => s.val ⟨g.symm y.val, hz⟩) h
  have hm : g (g.symm y.val) ∈ Opens.comap (hsymm g) U := mem_comap_symm g hz
  exact germ_congr_point O.openModule _ _ (g.apply_symm_apply y.val) hm hm y.property y.property
    a b h'

theorem toPb_surjective (U : Opens X) : Function.Surjective (toPb g O U) := by
  intro s
  choose V a W hW hrep using s.property
  let C : U → Opens X' := fun z => V z ⊓ Opens.comap (hsymm g) (W z ⊓ U)
  have hC : ∀ z, C z ≤ Opens.comap (hsymm g) U := fun z y hy => hy.2.2
  have cover : (⨆ z, C z) = Opens.comap (hsymm g) U := by
    refine le_antisymm (iSup_le hC) ?_
    intro y hy
    refine Opens.mem_iSup.2 ⟨⟨g.symm y, hy⟩, ?_⟩
    obtain ⟨h1, _⟩ := hrep ⟨g.symm y, hy⟩ ⟨g.symm y, hy⟩ (hW ⟨g.symm y, hy⟩)
    refine ⟨?_, hW ⟨g.symm y, hy⟩, hy⟩
    rwa [g.apply_symm_apply] at h1
  let b : ∀ z, O.openModule.obj (C z) := fun z => O.openModule.res (V z) (C z) inf_le_left (a z)
  have hb : ∀ z (w : U) (hy : g w.val ∈ C z),
      HA.openGerm O.openModule (C z) (g w.val) hy (b z) = s.val w := by
    intro z w hy
    have hwW : w.val ∈ W z := by
      have h0 := hy.2.1
      change g.symm (g w.val) ∈ W z at h0
      rwa [g.symm_apply_apply] at h0
    obtain ⟨h1, e1⟩ := hrep z w hwW
    rw [e1]
    exact HA.openGerm_res O.openModule _ _ _ _
  have compat : ∀ z z', O.openModule.res (C z) (C z ⊓ C z') inf_le_left (b z) =
      O.openModule.res (C z') (C z ⊓ C z') inf_le_right (b z') := by
    intro z z'
    apply (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf _).1
    apply Subtype.ext
    funext y
    change HA.openGerm O.openModule (C z ⊓ C z') y.val y.property
        (O.openModule.res (C z) (C z ⊓ C z') inf_le_left (b z)) =
      HA.openGerm O.openModule (C z ⊓ C z') y.val y.property
        (O.openModule.res (C z') (C z ⊓ C z') inf_le_right (b z'))
    have e1 := HA.openGerm_res O.openModule (inf_le_left : C z ⊓ C z' ≤ C z) y.val y.property (b z)
    have e2 := HA.openGerm_res O.openModule (inf_le_right : C z ⊓ C z' ≤ C z') y.val
      y.property (b z')
    refine e1.trans (Eq.trans ?_ e2.symm)
    have hy : g.symm y.val ∈ U := hC z y.property.1
    have hy1 : g (g.symm y.val) ∈ C z := by rw [g.apply_symm_apply]; exact y.property.1
    have hy2 : g (g.symm y.val) ∈ C z' := by rw [g.apply_symm_apply]; exact y.property.2
    exact germ_congr_point O.openModule (C z) (C z') (g.apply_symm_apply y.val) hy1 hy2
      y.property.1 y.property.2 (b z) (b z') ((hb z ⟨_, hy⟩ hy1).trans (hb z' ⟨_, hy⟩ hy2).symm)
  obtain ⟨t, ht, -⟩ := O.sheaf U C b compat
  refine ⟨O.openModule.res (⨆ z, C z) (Opens.comap (hsymm g) U) cover.ge t, ?_⟩
  apply Subtype.ext
  funext w
  have hwm : g w.val ∈ Opens.comap (hsymm g) U := mem_comap_symm g w.property
  change HA.openGerm O.openModule (Opens.comap (hsymm g) U) (g w.val) hwm
      (O.openModule.res (⨆ z, C z) (Opens.comap (hsymm g) U) cover.ge t) = s.val w
  rw [HA.openGerm_res]
  have hw : g w.val ∈ C w := ⟨(hrep w w (hW w)).1, by
    show g.symm (g w.val) ∈ W w ⊓ U
    rw [g.symm_apply_apply]
    exact ⟨hW w, w.property⟩⟩
  rw [← hb w w hw, ← ht w, HA.openGerm_res]

/-- The direct image by `g⁻¹` is the pullback by `g`. -/
def pbIso : (HA.directOpen (hsymm g) O.openModule).diagram ≅ (pbModule O g).diagram :=
  NatIso.ofComponents
    (fun U => (LinearEquiv.ofBijective (toPb g O U.unop)
      ⟨toPb_injective g O U.unop, toPb_surjective g O U.unop⟩).toModuleIso)
    (fun {U V} i => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      funext z
      exact HA.openGerm_res O.openModule _ _ _ _)

theorem pb_rank (x : X) : ∃ (U : Opens X) (_ : x ∈ U),
    Nonempty ((HA.restrictOpen (HA.directOpen (hsymm g) O.openModule) U).diagram ≅
      (HA.constantOpen (X := U) (ModuleCat.of R R)).diagram) := by
  obtain ⟨U, hx, ⟨β⟩⟩ := pb_rankOne O g g.continuous x
  let γ := pbIso g O
  let δ : (HA.restrictOpen (HA.directOpen (hsymm g) O.openModule) U).diagram ≅
      (HA.restrictOpen (pbModule O g) U).diagram :=
    { hom := HA.restrictOpenMap γ.hom U
      inv := HA.restrictOpenMap γ.inv U
      hom_inv_id := by
        rw [← HA.restrictOpenMap_comp, γ.hom_inv_id]
        exact HA.restrictOpenMap_id _ U
      inv_hom_id := by
        rw [← HA.restrictOpenMap_comp, γ.inv_hom_id]
        exact HA.restrictOpenMap_id _ U }
  exact ⟨U, hx, ⟨δ ≪≫ β⟩⟩

end Rank

/-! ### The pulled back orientation system -/

/-- The pullback of an orientation system along a homeomorphism. -/
def pullbackOrientation (g : X ≃ₜ X') (O : GA.OrientationSystem X' R) :
    GA.OrientationSystem X R where
  openModule := HA.directOpen (hsymm g) O.openModule
  sheaf := HA.openSheafCondition_directOpen (hsymm g) O.sheaf
  rankOne := pb_rank g O

theorem pullbackOrientation_openModule (g : X ≃ₜ X') (O : GA.OrientationSystem X' R) :
    (pullbackOrientation g O).openModule = HA.directOpen (hsymm g) O.openModule := rfl

theorem pullbackOrientation_refl (O : GA.OrientationSystem X R) :
    pullbackOrientation (Homeomorph.refl X) O = O := rfl

theorem pullbackOrientation_trans (g : X ≃ₜ X') (g' : X' ≃ₜ X'')
    (O : GA.OrientationSystem X'' R) :
    pullbackOrientation g (pullbackOrientation g' O) = pullbackOrientation (g.trans g') O := rfl

/-! ### The stalk identification -/

section Stalk

variable (g : X ≃ₜ X') (O : GA.OrientationSystem X' R)

def pbFCocone (x : X) :
    Cocone (HA.openAroundDiagram (HA.directOpen (hsymm g) O.openModule) {x}) where
  pt := O.fiber (g x)
  ι :=
    { app := fun U => HA.openGerm O.openModule (Opens.comap (hsymm g) U.unop.val) (g x)
        (mem_comap_symm g (Set.singleton_subset_iff.1 U.unop.property))
      naturality := fun U V i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact HA.openGerm_res O.openModule _ _ _ _ }

def pbF (x : X) : (pullbackOrientation g O).fiber x →ₗ[R] O.fiber (g x) :=
  (colimit.desc _ (pbFCocone g O x)).hom

theorem pbF_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (a : (HA.directOpen (hsymm g) O.openModule).obj U) :
    pbF g O x (HA.openGerm (HA.directOpen (hsymm g) O.openModule) U x hx a) =
      HA.openGerm O.openModule (Opens.comap (hsymm g) U) (g x) (mem_comap_symm g hx) a :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (pbFCocone g O x) (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)) a

def pbBCocone (x : X) : Cocone (HA.openAroundDiagram O.openModule {g x}) where
  pt := (pullbackOrientation g O).fiber x
  ι :=
    { app := fun V => O.openModule.res V.unop.val
          (Opens.comap (hsymm g) (Opens.comap ⟨g, g.continuous⟩ V.unop.val))
          (comap_comap_le g _) ≫
        HA.openGerm (HA.directOpen (hsymm g) O.openModule)
          (Opens.comap ⟨g, g.continuous⟩ V.unop.val) x
          (show g x ∈ V.unop.val from Set.singleton_subset_iff.1 V.unop.property)
      naturality := fun V1 V2 i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        have h21 : V2.unop.val ≤ V1.unop.val := leOfHom i.unop
        have hle : Opens.comap ⟨g, g.continuous⟩ V2.unop.val ≤
            Opens.comap ⟨g, g.continuous⟩ V1.unop.val := fun _ h => h21 h
        have hle' : Opens.comap (hsymm g) (Opens.comap ⟨g, g.continuous⟩ V2.unop.val) ≤
            Opens.comap (hsymm g) (Opens.comap ⟨g, g.continuous⟩ V1.unop.val) :=
          fun _ h => hle h
        have hx2 : x ∈ Opens.comap ⟨g, g.continuous⟩ V2.unop.val :=
          (show g x ∈ V2.unop.val from Set.singleton_subset_iff.1 V2.unop.property)
        have e1 := ConcreteCategory.congr_hom (O.openModule.res_comp _ _ _ h21
          (comap_comap_le g V2.unop.val)) a
        have e2 := ConcreteCategory.congr_hom (O.openModule.res_comp _ _ _
          (comap_comap_le g V1.unop.val) hle') a
        have h3 := HA.openGerm_res (HA.directOpen (hsymm g) O.openModule) hle x hx2
          (O.openModule.res V1.unop.val _ (comap_comap_le g _) a)
        exact (congrArg (HA.openGerm (HA.directOpen (hsymm g) O.openModule) _ x hx2)
          (e1.trans e2.symm)).trans h3 }

def pbB (x : X) : O.fiber (g x) →ₗ[R] (pullbackOrientation g O).fiber x :=
  (colimit.desc _ (pbBCocone g O x)).hom

theorem pbB_germ (x : X) (V : Opens X') (hx : g x ∈ V) (a : O.openModule.obj V) :
    pbB g O x (HA.openGerm O.openModule V (g x) hx a) =
      HA.openGerm (HA.directOpen (hsymm g) O.openModule) (Opens.comap ⟨g, g.continuous⟩ V) x
        hx (O.openModule.res V _ (comap_comap_le g V) a) :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (pbBCocone g O x) (op ⟨V, Set.singleton_subset_iff.mpr hx⟩)) a

/-- The stalk of the pullback at `x` is the stalk at `g x`. -/
def pullbackFiber (x : X) : (pullbackOrientation g O).fiber x ≃ₗ[R] O.fiber (g x) :=
  LinearEquiv.ofLinear (pbF g O x) (pbB g O x)
    (LinearMap.ext fun w => by
      obtain ⟨V, hV, a, rfl⟩ :=
        HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {g x}) w
      have hx : g x ∈ V := Set.singleton_subset_iff.mp hV
      change pbF g O x (pbB g O x (HA.openGerm O.openModule V (g x) hx a)) =
        HA.openGerm O.openModule V (g x) hx a
      rw [pbB_germ, pbF_germ]
      exact HA.openGerm_res O.openModule _ _ _ _)
    (LinearMap.ext fun w => by
      obtain ⟨U, hU, a, rfl⟩ :=
        HA.Impl.AroundKernel.exists_rep (F := HA.directOpen (hsymm g) O.openModule) (S := {x}) w
      have hx : x ∈ U := Set.singleton_subset_iff.mp hU
      change pbB g O x (pbF g O x (HA.openGerm (HA.directOpen (hsymm g) O.openModule) U x hx a)) =
        HA.openGerm (HA.directOpen (hsymm g) O.openModule) U x hx a
      rw [pbF_germ, pbB_germ]
      have hle : Opens.comap ⟨g, g.continuous⟩ (Opens.comap (hsymm g) U) ≤ U := by
        intro y hy
        change g.symm (g y) ∈ U at hy
        rwa [g.symm_apply_apply] at hy
      exact HA.openGerm_res (HA.directOpen (hsymm g) O.openModule) hle x
        (show x ∈ Opens.comap ⟨g, g.continuous⟩ (Opens.comap (hsymm g) U) from
          mem_comap_symm g hx) a)

theorem pullbackFiber_apply (x : X) (w : (pullbackOrientation g O).fiber x) :
    pullbackFiber g O x w = pbF g O x w := rfl

theorem pullbackFiber_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (a : (HA.directOpen (hsymm g) O.openModule).obj U) :
    pullbackFiber g O x (HA.openGerm (HA.directOpen (hsymm g) O.openModule) U x hx a) =
      HA.openGerm O.openModule (Opens.comap (hsymm g) U) (g x) (mem_comap_symm g hx) a :=
  pbF_germ g O x U hx a

end Stalk

theorem pullbackFiber_trans (g : X ≃ₜ X') (g' : X' ≃ₜ X'') (O : GA.OrientationSystem X'' R)
    (x : X) (w : (pullbackOrientation (g.trans g') O).fiber x) :
    pullbackFiber (g.trans g') O x w =
      pullbackFiber g' O (g x) (pullbackFiber g (pullbackOrientation g' O) x w) := by
  obtain ⟨U, hU, a, rfl⟩ := HA.Impl.AroundKernel.exists_rep
    (F := HA.directOpen (hsymm (g.trans g')) O.openModule) (S := {x}) w
  have hx : x ∈ U := Set.singleton_subset_iff.mp hU
  have h1 := pullbackFiber_germ (g.trans g') O x U hx a
  have h2 := pullbackFiber_germ g (pullbackOrientation g' O) x U hx a
  have h3 := pullbackFiber_germ g' O (g x) (Opens.comap (hsymm g) U) (mem_comap_symm g hx) a
  exact h1.trans (h3.symm.trans (congrArg (pullbackFiber g' O (g x)) h2.symm))

/-! ### Sections -/

theorem isSection_pullback_iff (g : X ≃ₜ X') (O : GA.OrientationSystem X' R) (K : Set X)
    (s : ∀ x : K, (pullbackOrientation g O).fiber x.1) (K' : Set X')
    (s' : ∀ y : K', O.fiber y.1) (hK : K' = g '' K)
    (hs : ∀ (x : K) (y : K'), y.1 = g x.1 → HEq (s' y) (pullbackFiber g O x.1 (s x))) :
    GA.IsSection (pullbackOrientation g O) K s ↔ GA.IsSection O K' s' := by
  constructor
  · intro h y'
    have hy' : y'.1 ∈ g '' K := hK ▸ y'.2
    obtain ⟨x, hx, hxy⟩ := hy'
    obtain ⟨V, hV, a, ha⟩ := h ⟨x, hx⟩
    refine ⟨Opens.comap (hsymm g) V, ?_, a, fun z hz => ?_⟩
    · show g.symm y'.1 ∈ V
      rw [← hxy, g.symm_apply_apply]
      exact hV
    · have hz' : z.1 ∈ g '' K := hK ▸ z.2
      obtain ⟨w, hw, hwz⟩ := hz'
      have hwV : w ∈ V := by
        change g.symm z.1 ∈ V at hz
        rwa [← hwz, g.symm_apply_apply] at hz
      have h1 := hs ⟨w, hw⟩ z hwz.symm
      rw [ha ⟨w, hw⟩ hwV] at h1
      exact eq_of_heq (h1.trans ((heq_of_eq (pullbackFiber_germ g O w V hwV a)).trans
        (germ_heq_point O.openModule _ hwz _ _ a)))
  · intro h x
    have hm : ∀ z : K, g z.1 ∈ K' := fun z => hK ▸ Set.mem_image_of_mem g z.2
    obtain ⟨V', hV', a', ha'⟩ := h ⟨g x.1, hm x⟩
    refine ⟨Opens.comap ⟨g, g.continuous⟩ V', hV',
      O.openModule.res V' _ (comap_comap_le g V') a', fun z hz => ?_⟩
    have h1 := eq_of_heq (hs z ⟨g z.1, hm z⟩ rfl)
    rw [ha' ⟨g z.1, hm z⟩ hz] at h1
    apply (pullbackFiber g O z.1).injective
    have h2 := pullbackFiber_germ g O z.1 (Opens.comap ⟨g, g.continuous⟩ V') hz
      (O.openModule.res V' _ (comap_comap_le g V') a')
    exact h1.symm.trans (((HA.openGerm_res O.openModule (comap_comap_le g V') (g z.1)
      (mem_comap_symm g hz) a').symm).trans h2.symm)

theorem isPulledBackSection_pullback (g : X ≃ₜ X') (O : GA.OrientationSystem X' R) {T : Type}
    [TopologicalSpace T] (f : T → X) (s : ∀ t, (pullbackOrientation g O).fiber (f t)) :
    GA.IsPulledBackSection (pullbackOrientation g O) f s ↔
      GA.IsPulledBackSection O (fun t => g (f t)) (fun t => pullbackFiber g O (f t) (s t)) := by
  constructor
  · intro h t
    obtain ⟨W, ht, V, hV, a, ha⟩ := h t
    refine ⟨W, ht, Opens.comap (hsymm g) V, fun u => mem_comap_symm g (hV u), a, fun u => ?_⟩
    change pullbackFiber g O (f u.val) (s u.val) =
      HA.openGerm O.openModule (Opens.comap (hsymm g) V) (g (f u.val))
        (mem_comap_symm g (hV u)) a
    rw [ha u]
    exact pullbackFiber_germ g O (f u.val) V (hV u) a
  · intro h t
    obtain ⟨W, ht, V', hV', a', ha'⟩ := h t
    refine ⟨W, ht, Opens.comap ⟨g, g.continuous⟩ V', hV',
      O.openModule.res V' _ (comap_comap_le g V') a', fun u => ?_⟩
    apply (pullbackFiber g O (f u.val)).injective
    have h2 := pullbackFiber_germ g O (f u.val) (Opens.comap ⟨g, g.continuous⟩ V') (hV' u)
      (O.openModule.res V' _ (comap_comap_le g V') a')
    exact (ha' u).trans (((HA.openGerm_res O.openModule (comap_comap_le g V') (g (f u.val))
      (mem_comap_symm g (hV' u)) a').symm).trans h2.symm)

/-- Transport of a stalk along an equality of points. -/
def fibCast {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y R) {x y : Y} (h : x = y) :
    O.fiber x ≃ₗ[R] O.fiber y := by
  subst h
  exact LinearEquiv.refl _ _

theorem fibCast_heq {Y : Type} [TopologicalSpace Y] (O : GA.OrientationSystem Y R) {x y : Y}
    (h : x = y) (v : O.fiber x) : HEq (fibCast O h v) v := by
  subst h
  rfl

theorem isPulledBackSection_congr {Y T : Type} [TopologicalSpace Y] [TopologicalSpace T]
    (O : GA.OrientationSystem Y R) {f f' : T → Y} (hf : f = f') (s : ∀ t, O.fiber (f t))
    (s' : ∀ t, O.fiber (f' t)) (hs : ∀ t, HEq (s t) (s' t))
    (h : GA.IsPulledBackSection O f s) : GA.IsPulledBackSection O f' s' := by
  subst hf
  have e : s = s' := funext fun t => eq_of_heq (hs t)
  subst e
  exact h

end ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
