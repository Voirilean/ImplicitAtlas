import Mathlib
import ImplicitAtlas.Impl.Full.HA.StalkKernel
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly.Connecting

/-! Pardon A.1, §5.3: every sheaf embeds into the presheaf of all germ families, which gives a
short exact sequence of sheaves with a flabby middle term. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z] (F : HA.OpenModule R Z)

/-- All families of germs. -/
def gC : HA.OpenModule R Z where
  obj U := ModuleCat.of R (∀ x : U, HA.openStalk F x.1)
  res U V h := ModuleCat.ofHom
    { toFun := fun s x => s ⟨x.1, h x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

def gCdisc : Discrete (gC F) where
  M x := HA.openStalk F x
  acg x := inferInstance
  mod x := inferInstance
  ev U := LinearEquiv.refl R (∀ x : U, HA.openStalk F x.1)
  ev_res _ _ _ _ _ := rfl

def gunit : F.Hom (gC F) where
  app U := ModuleCat.ofHom
    { toFun := fun a (x : U.unop) => HA.openGerm F U.unop x.1 x.2 a
      map_add' := fun a b => funext fun x => map_add (HA.openGerm F U.unop x.1 x.2).hom a b
      map_smul' := fun r a => funext fun x => map_smul (HA.openGerm F U.unop x.1 x.2).hom r a }
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext x
    exact HA.openGerm_res F (leOfHom i.unop) x.1 x.2 a

/-- The image of `F` in the germ families, sectionwise. -/
def gimg (U : Opens Z) : Submodule R ((gC F).obj U) :=
  LinearMap.range ((gunit F).app (op U)).hom

theorem gimg_res (U V : Opens Z) (h : V ≤ U) : gimg F U ≤ (gimg F V).comap ((gC F).res U V h).hom := by
  rintro _ ⟨a, rfl⟩
  exact ⟨(F.res U V h).hom a, app_res (gunit F) h a⟩

/-- The presheaf quotient of the germ families by `F`. -/
def gP : HA.OpenModule R Z where
  obj U := ModuleCat.of R ((gC F).obj U ⧸ gimg F U)
  res U V h := ModuleCat.ofHom
    (Submodule.mapQ (gimg F U) (gimg F V) ((gC F).res U V h).hom (gimg_res F U V h))
  res_id U := by
    apply ModuleCat.hom_ext
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact congrArg Submodule.Quotient.mk ((gC F).res_self_apply le_rfl x)
  res_comp U V W h k := by
    apply ModuleCat.hom_ext
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact congrArg Submodule.Quotient.mk ((gC F).res_res_apply h k x)

def gmk : (gC F).Hom (gP F) where
  app U := ModuleCat.ofHom (gimg F U.unop).mkQ
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

def gpi : (gC F).Hom (HA.sheafifyOpen (gP F)) :=
  (gmk F : (gC F).diagram ⟶ (gP F).diagram) ≫ HA.toSheafification (gP F)

variable {F}

theorem gunit_injective (hF : HA.OpenSheafCondition F) (U : Opens Z) :
    Function.Injective ((gunit F).app (op U)).hom := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  have h : ∀ x : U, ∃ (W : Opens Z) (_ : x.1 ∈ W) (hW : W ≤ U), (F.res U W hW).hom a = 0 :=
    fun x => (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff F U x.1 x.2 a).1
      (congrFun ha x)
  choose W hx hW h0 using h
  refine sheaf_sep hF U W hW (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) a 0 fun x => ?_
  rw [h0 x, map_zero]

theorem gunit_exact (hF : HA.OpenSheafCondition F) (U : Opens Z) (s : (gC F).obj U)
    (hs : ((gpi F).app (op U)).hom s = 0) : ∃ a, ((gunit F).app (op U)).hom a = s := by
  have hgerm : ∀ x : U, HA.openGerm (gP F) U x.1 x.2 (Submodule.Quotient.mk s) = 0 := fun x =>
    congrFun (congrArg Subtype.val hs) x
  have h : ∀ x : U, ∃ (W : Opens Z) (_ : x.1 ∈ W) (hW : W ≤ U) (a : F.obj W),
      ((gunit F).app (op W)).hom a = ((gC F).res U W hW).hom s := by
    intro x
    obtain ⟨W, hx, hW, h0⟩ :=
      (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff (gP F) U x.1 x.2 _).1 (hgerm x)
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (gimg F W)).1 h0
    exact ⟨W, hx, hW, a, ha⟩
  choose W hx hW a ha using h
  have compat : ∀ x y : U, (F.res (W x) (W x ⊓ W y) inf_le_left).hom (a x) =
      (F.res (W y) (W x ⊓ W y) inf_le_right).hom (a y) := by
    intro x y
    apply gunit_injective hF
    rw [app_res (gunit F), app_res (gunit F), ha, ha]
    exact ((gC F).res_res_apply _ _ _).trans ((gC F).res_res_apply _ _ _).symm
  obtain ⟨g, hg⟩ := sheaf_glue hF U W hW
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) a compat
  refine ⟨g, funext fun x => ?_⟩
  have e : ((gC F).res U (W x) (hW x)).hom (((gunit F).app (op U)).hom g) =
      ((gC F).res U (W x) (hW x)).hom s := by
    rw [← app_res (gunit F), hg, ha]
  exact congrFun e ⟨x.1, hx x⟩

theorem gpi_surj (U : Opens Z) (q : (HA.sheafifyOpen (gP F)).obj U) (x : Z) (hxU : x ∈ U) :
    ∃ (V : Opens Z) (h : V ≤ U), x ∈ V ∧ ∃ s : (gC F).obj V,
      ((gpi F).app (op V)).hom s = ((HA.sheafifyOpen (gP F)).res U V h).hom q := by
  obtain ⟨V, hx, a, ha⟩ := (q : HA.germSections (gP F) U).2 ⟨x, hxU⟩
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective (gimg F (V ⊓ U))
    (((gP F).res V (V ⊓ U) inf_le_left).hom a)
  refine ⟨V ⊓ U, inf_le_right, ⟨hx, hxU⟩, s, ?_⟩
  refine Subtype.ext (funext fun y => ?_)
  change HA.openGerm (gP F) (V ⊓ U) y.1 y.2 (Submodule.Quotient.mk s) =
    (q : HA.germSections (gP F) U).1 ⟨y.1, y.2.2⟩
  rw [hs, ha ⟨y.1, y.2.2⟩ y.2.1]
  exact HA.openGerm_res (gP F) inf_le_left y.1 y.2 a

/-- The short exact sequence `0 → F → C F → Q → 0`. -/
def godement (F : HA.OpenModule R Z) (hF : HA.OpenSheafCondition F) : Ses R Z where
  F := F
  G := gC F
  Q := HA.sheafifyOpen (gP F)
  i := gunit F
  π := gpi F
  shF := hF
  shQ := HA.openSheafCondition_sheafifyOpen (gP F)
  disc := gCdisc F
  inj U := gunit_injective hF U
  comp U a := by
    refine Subtype.ext (funext fun x => ?_)
    change HA.openGerm (gP F) U x.1 x.2
      (Submodule.Quotient.mk (((gunit F).app (op U)).hom a)) = 0
    have e : (Submodule.Quotient.mk (((gunit F).app (op U)).hom a) :
        (gC F).obj U ⧸ gimg F U) = 0 := (Submodule.Quotient.mk_eq_zero (gimg F U)).2 ⟨a, rfl⟩
    exact (congrArg _ e).trans (map_zero _)
  exact' U s hs := gunit_exact hF U s hs
  surj U q x hx := gpi_surj U q x hx

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

end
