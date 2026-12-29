import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Orientation
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Identify
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Normal
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Sheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ChartTransport

/-!
# Pullback of an orientation system and compatible frames along a boundaryless clopen `Piece`

For a boundaryless, trivial-group atlas `GA.Atlas.ofPre S hS` and an open-closed piece
`A : Union.Piece P S` (with `P.charts.bd = ∅`, `S.charts.bd = ∅`, and `Subsingleton (lab.Γ a)`):

* `pullbackOrientationSystem` pulls back `OC : GA.OrientationSystem Z R` along `A.j : C(X, Z)`
  via `U ↦ OC.openModule.obj (A.j '' U)`.
* `pullbackFrames` pulls back `eC` along `A.reg hP hS I` so that `A.FramesPiece` holds
  by construction.
* `pullback_compatible` proves `GA.CompatibleIdentification (GA.Atlas.ofPre P hP) R OA eA`
  from `GA.CompatibleIdentification (GA.Atlas.ofPre S hS) R OC eC` (only the interior case
  occurs since both atlases are boundaryless, and equivariance is trivial since `Γ` is trivial).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Pullback of an `OrientationSystem` along an open embedding -/

section PullbackSys

variable {R X Z : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Z]
  (j : C(X, Z)) (hj : IsOpenEmbedding j)

/-- Image of an open set under an open embedding. -/
def imgOpen (U : Opens X) : Opens Z :=
  ⟨j '' U.1, hj.isOpenMap U.1 U.2⟩

theorem imgOpen_mono {U V : Opens X} (h : U ≤ V) : imgOpen j hj U ≤ imgOpen j hj V :=
  Set.image_mono h

theorem imgOpen_comap_le (W : Opens Z) : imgOpen j hj (Opens.comap j W) ≤ W :=
  Set.image_preimage_subset j W.1

theorem imgOpen_le_of_le_comap {U : Opens X} {W : Opens Z} (h : U ≤ Opens.comap j W) :
    imgOpen j hj U ≤ W := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

/-- Pullback open module `U ↦ F(j '' U)` along an open embedding `j`. -/
def pullbackOpenModule (F : HA.OpenModule R Z) : HA.OpenModule R X where
  obj U := F.obj (imgOpen j hj U)
  res U V h := F.res (imgOpen j hj U) (imgOpen j hj V) (imgOpen_mono j hj h)
  res_id U := F.res_id (imgOpen j hj U)
  res_comp U V W h1 h2 := F.res_comp (imgOpen j hj U) (imgOpen j hj V) (imgOpen j hj W)
    (imgOpen_mono j hj h1) (imgOpen_mono j hj h2)

theorem pullbackOpenModule_sheaf (F : HA.OpenModule R Z) (hF : HA.OpenSheafCondition F) :
    HA.OpenSheafCondition (pullbackOpenModule j hj F) := by
  intro A U s hs
  have hcov : imgOpen j hj (⨆ a, U a) ≤ ⨆ a, imgOpen j hj (U a) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨a, ⟨x, ha, rfl⟩⟩
  have hinf : ∀ a b, imgOpen j hj (U a ⊓ U b) = imgOpen j hj (U a) ⊓ imgOpen j hj (U b) := by
    intro a b
    ext z
    exact Set.ext_iff.1 (Set.image_inter hj.injective) z
  have hcompat : ∀ a b,
      F.res (imgOpen j hj (U a)) (imgOpen j hj (U a) ⊓ imgOpen j hj (U b)) inf_le_left (s a) =
        F.res (imgOpen j hj (U b)) (imgOpen j hj (U a) ⊓ imgOpen j hj (U b)) inf_le_right (s b) := by
    intro a b
    have h1 := hs a b
    change F.res (imgOpen j hj (U a)) (imgOpen j hj (U a ⊓ U b)) _ (s a) =
      F.res (imgOpen j hj (U b)) (imgOpen j hj (U a ⊓ U b)) _ (s b) at h1
    have eq_ab := hinf a b
    have aux : ∀ (W₁ W₂ : Opens Z) (e : W₁ = W₂) (h1a : W₁ ≤ imgOpen j hj (U a))
        (h1b : W₁ ≤ imgOpen j hj (U b)) (h2a : W₂ ≤ imgOpen j hj (U a))
        (h2b : W₂ ≤ imgOpen j hj (U b)),
        F.res (imgOpen j hj (U a)) W₁ h1a (s a) = F.res (imgOpen j hj (U b)) W₁ h1b (s b) →
        F.res (imgOpen j hj (U a)) W₂ h2a (s a) = F.res (imgOpen j hj (U b)) W₂ h2b (s b) := by
      rintro W₁ _ rfl _ _ _ _ h
      exact h
    exact aux _ _ eq_ab _ _ _ _ h1
  obtain ⟨t, ht⟩ := DR.DualSheaf.sheaf_glue hF (fun a => imgOpen j hj (U a))
    (fun a => imgOpen_mono j hj (le_iSup U a)) hcov s hcompat
  refine ⟨t, ht, fun t' ht' => ?_⟩
  exact DR.DualSheaf.sheaf_sep hF (fun a => imgOpen j hj (U a))
    (fun a => imgOpen_mono j hj (le_iSup U a)) hcov t' t (fun a => (ht' a).trans (ht a).symm)

/-- Restriction morphism `F ⟶ j_* (pullbackOpenModule j hj F)`. -/
def pullbackOpenHom (F : HA.OpenModule R Z) :
    F.Hom (HA.directOpen j (pullbackOpenModule j hj F)) where
  app W := F.res W.unop (imgOpen j hj (Opens.comap j W.unop)) (imgOpen_comap_le j hj W.unop)
  naturality W W' i := by
    change F.res W.unop W'.unop (leOfHom i.unop) ≫ F.res W'.unop _ _ =
      F.res W.unop _ _ ≫ F.res _ _ _
    rw [F.res_comp, F.res_comp]

/-- Stalk map `F_{j x} → (pullbackOpenModule j hj F)_x`. -/
def pullbackStalkMap (F : HA.OpenModule R Z) (x : X) :
    HA.openStalk F (j x) ⟶ HA.openStalk (pullbackOpenModule j hj F) x :=
  colimit.desc (HA.openAroundDiagram F {j x})
    { pt := HA.openStalk (pullbackOpenModule j hj F) x
      ι := {
        app := fun W =>
          (pullbackOpenHom j hj F).app (op W.unop.1) ≫
            HA.openGerm (pullbackOpenModule j hj F) (Opens.comap j W.unop.1) x (W.unop.2 rfl)
        naturality := fun W W' i => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          have h1 := (pullbackOpenHom j hj F).naturality
            (homOfLE (leOfHom i.unop) : W'.unop.1 ⟶ W.unop.1).op
          change ((HA.ModuleDiagram.diagram F).map
                (homOfLE (leOfHom i.unop) : W'.unop.1 ⟶ W.unop.1).op ≫
              (pullbackOpenHom j hj F).app (op W'.unop.1)) ≫
            HA.openGerm (pullbackOpenModule j hj F) (Opens.comap j W'.unop.1) x (W'.unop.2 rfl) = _
          rw [h1, Category.assoc]
          congr 1
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          exact HA.openGerm_res (pullbackOpenModule j hj F)
            (fun _ hy => leOfHom i.unop hy) x (W'.unop.2 rfl) a } }

theorem pullbackStalkMap_openGerm (F : HA.OpenModule R Z) (x : X) (W : Opens Z) (hx : j x ∈ W)
    (a : F.obj W) :
    (pullbackStalkMap j hj F x).hom (HA.openGerm F W (j x) hx a) =
      HA.openGerm (pullbackOpenModule j hj F) (Opens.comap j W) x hx
        (((pullbackOpenHom j hj F).app (op W)).hom a) := by
  have h : colimit.ι (HA.openAroundDiagram F {j x})
        (op (⟨W, Set.singleton_subset_iff.mpr hx⟩ : HA.OpenAround {j x})) ≫
      pullbackStalkMap j hj F x =
      (pullbackOpenHom j hj F).app (op W) ≫
        HA.openGerm (pullbackOpenModule j hj F) (Opens.comap j W) x hx :=
    colimit.ι_desc _ (op (⟨W, Set.singleton_subset_iff.mpr hx⟩ : HA.OpenAround {j x}))
  exact ConcreteCategory.congr_hom h a

/-- Inverse stalk map `(pullbackOpenModule j hj F)_x → F_{j x}`. -/
def pullbackStalkInv (F : HA.OpenModule R Z) (x : X) :
    HA.openStalk (pullbackOpenModule j hj F) x ⟶ HA.openStalk F (j x) :=
  colimit.desc (HA.openAroundDiagram (pullbackOpenModule j hj F) {x})
    { pt := HA.openStalk F (j x)
      ι := {
        app := fun U =>
          HA.openGerm F (imgOpen j hj U.unop.1) (j x) ⟨x, U.unop.2 rfl, rfl⟩
        naturality := fun U U' i => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          exact HA.openGerm_res F (imgOpen_mono j hj (leOfHom i.unop))
            (j x) ⟨x, U'.unop.2 rfl, rfl⟩ a } }

theorem pullbackStalkInv_openGerm (F : HA.OpenModule R Z) (x : X) (U : Opens X) (hx : x ∈ U)
    (a : (pullbackOpenModule j hj F).obj U) :
    (pullbackStalkInv j hj F x).hom (HA.openGerm (pullbackOpenModule j hj F) U x hx a) =
      HA.openGerm F (imgOpen j hj U) (j x) ⟨x, hx, rfl⟩ a := by
  have h : colimit.ι (HA.openAroundDiagram (pullbackOpenModule j hj F) {x})
        (op (⟨U, Set.singleton_subset_iff.mpr hx⟩ : HA.OpenAround {x})) ≫
      pullbackStalkInv j hj F x =
      HA.openGerm F (imgOpen j hj U) (j x) ⟨x, hx, rfl⟩ :=
    colimit.ι_desc _ (op (⟨U, Set.singleton_subset_iff.mpr hx⟩ : HA.OpenAround {x}))
  exact ConcreteCategory.congr_hom h a

/-- Stalk equivalence `F_{j x} ≃ₗ (pullbackOpenModule j hj F)_x`. -/
def pullbackStalkEquiv (F : HA.OpenModule R Z) (x : X) :
    HA.openStalk F (j x) ≃ₗ[R] HA.openStalk (pullbackOpenModule j hj F) x :=
  LinearEquiv.ofLinear (pullbackStalkMap j hj F x).hom (pullbackStalkInv j hj F x).hom
    (by
      apply LinearMap.ext
      intro s
      obtain ⟨U, a, rfl⟩ :=
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ s
      have hx : x ∈ U.1 := U.2 rfl
      change (pullbackStalkMap j hj F x).hom ((pullbackStalkInv j hj F x).hom
        (HA.openGerm (pullbackOpenModule j hj F) U.1 x hx a)) =
        HA.openGerm (pullbackOpenModule j hj F) U.1 x hx a
      rw [pullbackStalkInv_openGerm, pullbackStalkMap_openGerm]
      have hle : Opens.comap j (imgOpen j hj U.1) ≤ U.1 := by
        rintro y ⟨y', hy', e⟩
        exact hj.injective e ▸ hy'
      have hge : U.1 ≤ Opens.comap j (imgOpen j hj U.1) := fun y hy => ⟨y, hy, rfl⟩
      have heq : Opens.comap j (imgOpen j hj U.1) = U.1 := le_antisymm hle hge
      have hres := HA.openGerm_res (pullbackOpenModule j hj F) hge x hx
        (((pullbackOpenHom j hj F).app (op (imgOpen j hj U.1))).hom a)
      rw [← hres]
      congr 1
      have hcomp := (F.res_comp (imgOpen j hj U.1)
        (imgOpen j hj (Opens.comap j (imgOpen j hj U.1))) (imgOpen j hj U.1)
        (imgOpen_comap_le j hj (imgOpen j hj U.1)) (imgOpen_mono j hj hge)).trans
        (F.res_id (imgOpen j hj U.1))
      exact ConcreteCategory.congr_hom hcomp a)
    (by
      apply LinearMap.ext
      intro s
      obtain ⟨W, a, rfl⟩ :=
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Sheaf.exists_rep _ _ s
      have hx : j x ∈ W.1 := W.2 rfl
      change (pullbackStalkInv j hj F x).hom ((pullbackStalkMap j hj F x).hom
        (HA.openGerm F W.1 (j x) hx a)) = HA.openGerm F W.1 (j x) hx a
      rw [pullbackStalkMap_openGerm, pullbackStalkInv_openGerm]
      exact HA.openGerm_res F (imgOpen_comap_le j hj W.1) (j x) ⟨x, hx, rfl⟩ a)

/-- Pullback `GA.OrientationSystem` along an open embedding `j : C(X, Z)`. -/
def pullbackOrientationSystem (OC : GA.OrientationSystem Z R) : GA.OrientationSystem X R where
  openModule := pullbackOpenModule j hj OC.openModule
  sheaf := pullbackOpenModule_sheaf j hj OC.openModule OC.sheaf
  rankOne := by
    intro x
    obtain ⟨W, hxW, σ, hσ⟩ :=
      ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.exists_frame OC (j x)
    let U : Opens X := Opens.comap j W
    have hxU : x ∈ U := hxW
    let σX : (pullbackOpenModule j hj OC.openModule).obj U :=
      ((pullbackOpenHom j hj OC.openModule).app (op W)).hom σ
    refine ⟨U, hxU, Union.rankOne_of_frame (pullbackOpenModule j hj OC.openModule) U σX ?_⟩
    intro y hy
    let Φ := pullbackStalkEquiv j hj OC.openModule y
    have e : (fun r : R => Φ (r • HA.openGerm OC.openModule W (j y) hy σ)) =
        fun r : R => r • HA.openGerm (pullbackOpenModule j hj OC.openModule) U y hy σX := by
      funext r
      rw [map_smul]
      congr 1
      exact pullbackStalkMap_openGerm j hj OC.openModule y W hy σ
    rw [← e]
    exact Φ.bijective.comp (hσ (j y) hy)

theorem pullbackStalkEquiv_openGerm (OC : GA.OrientationSystem Z R) (x : X) (W : Opens Z)
    (hx : j x ∈ W) (a : OC.openModule.obj W) :
    pullbackStalkEquiv j hj OC.openModule x (HA.openGerm OC.openModule W (j x) hx a) =
      HA.openGerm (pullbackOrientationSystem j hj OC).openModule (Opens.comap j W) x hx
        (((pullbackOpenHom j hj OC.openModule).app (op W)).hom a) :=
  pullbackStalkMap_openGerm j hj OC.openModule x W hx a

end PullbackSys

/-! ## Pullback of frames and compatibility along a boundaryless trivial-group `Piece` -/

section PullbackFrames

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (A : Union.Piece P S) {d : ℤ}
  (hP : P.Valid d) (hS : S.Valid d)

private abbrev AP (hP : P.Valid d) := GA.Atlas.ofPre P hP
private abbrev AS (hS : S.Valid d) := GA.Atlas.ofPre S hS

theorem pieceChartPush_bijective (hbdP : ∀ I, P.charts.bd I = ∅)
    (I : Finset ι) (y : (GA.Atlas.ofPre P hP).Regular I) :
    Function.Bijective (VA.chartPush (GA.Atlas.ofPre P hP) (GA.Atlas.ofPre S hS) R I
      (A.reg hP hS I) (A.reg_injective hP hS I) (A.reg_bd hP hS I) rfl y) := by
  have hy : y.val ∉ (GA.Atlas.ofPre P hP).charts.bd I := by
    show y.val ∉ P.charts.bd I
    rw [hbdP I]
    exact Set.not_mem_empty _
  unfold VA.chartPush
  rw [dif_neg hy]
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
  have hbijEq : ∀ {M N : ModuleCat.{0} R} (e : M = N), Function.Bijective (eqToHom e).hom := by
    intro M N e; subst e; exact Function.bijective_id
  refine (((hbijEq _).comp (hbijEq _)).comp ?_).comp (hbijEq _)
  exact HA.Impl.LocalCross.pointMap_bijective (R := R) (A.reg hP hS I)
    (A.reg_openEmbedding hP hS I) y (A.reg hP hS I y) rfl _
    (fun _ hz h => hz (Set.mem_singleton_iff.mpr (A.reg_injective hP hS I
      (Set.mem_singleton_iff.mp h))))

/-- Equivalence of chart lines induced by `A.reg hP hS I`. -/
def pieceKappa (hbdP : ∀ I, P.charts.bd I = ∅) (I : Finset ι)
    (y : (GA.Atlas.ofPre P hP).Regular I) :
    GA.chartLine (GA.Atlas.ofPre P hP) I y R ≃ₗ[R]
      GA.chartLine (GA.Atlas.ofPre S hS) I (A.reg hP hS I y) R :=
  LinearEquiv.ofBijective _ (pieceChartPush_bijective (R := R) A hP hS hbdP I y)

theorem pieceKappa_apply (hbdP : ∀ I, P.charts.bd I = ∅) (I : Finset ι)
    (y : (GA.Atlas.ofPre P hP).Regular I) (a : GA.chartLine (GA.Atlas.ofPre P hP) I y R) :
    pieceKappa (R := R) A hP hS hbdP I y a =
      VA.chartPush (GA.Atlas.ofPre P hP) (GA.Atlas.ofPre S hS) R I
        (A.reg hP hS I) (A.reg_injective hP hS I) (A.reg_bd hP hS I) rfl y a := rfl

theorem pieceKappa_not_bd (hbdP : ∀ I, P.charts.bd I = ∅) (I : Finset ι)
    (y : (GA.Atlas.ofPre P hP).Regular I)
    (hy : y.val ∉ (GA.Atlas.ofPre P hP).charts.bd I)
    (hy' : (A.reg hP hS I y).val ∉ (GA.Atlas.ofPre S hS).charts.bd I)
    (hm : Set.MapsTo (A.reg hP hS I) {y}ᶜ {A.reg hP hS I y}ᶜ)
    (a : GA.chartLine (GA.Atlas.ofPre P hP) I y R) :
    (eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) I (A.reg hP hS I y) hy' R)).hom
        (pieceKappa (R := R) A hP hS hbdP I y a) =
      HA.pointMap R y (A.reg hP hS I y) (GA.regDim (GA.Atlas.ofPre P hP) I) (A.reg hP hS I) hm
        ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I y hy R)).hom a) :=
  A.chartPush_not_bd hP hS R I y hy hy' hm a

/-- Pulled-back frames `eA` on `GA.Atlas.ofPre P hP` from `eC` on `GA.Atlas.ofPre S hS`. -/
def pullbackFrames (hbdP : ∀ I, P.charts.bd I = ∅)
    (OC : GA.OrientationSystem Z R)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC) :
    GA.OrientationIdentification (GA.Atlas.ofPre P hP) R
      (pullbackOrientationSystem A.j A.hj OC) :=
  fun I x y p =>
    (pullbackStalkEquiv A.j A.hj OC.openModule x).symm.trans
      ((eC I (A.j x) (A.reg hP hS I y) (A.reg_foot hP hS I x y p)).trans
        (LinearEquiv.arrowCongr (LinearEquiv.refl R (GA.ObsLine lab I R))
          (pieceKappa (R := R) A hP hS hbdP I y).symm))

theorem pullbackFrames_piece (hbdP : ∀ I, P.charts.bd I = ∅)
    (OC : GA.OrientationSystem Z R)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC) :
    A.FramesPiece hP hS (pullbackOrientationSystem A.j A.hj OC) OC
      (fun x => (pullbackStalkEquiv A.j A.hj OC.openModule x).toLinearMap)
      (pullbackFrames A hP hS hbdP OC eC) eC := by
  intro I x y p p' s w
  change eC I (A.j x) (A.reg hP hS I y) p' s w =
    pieceKappa (R := R) A hP hS hbdP I y
      ((pieceKappa (R := R) A hP hS hbdP I y).symm
        (eC I (A.j x) (A.reg hP hS I y) (A.reg_foot hP hS I x y p)
          ((pullbackStalkEquiv A.j A.hj OC.openModule x).symm
            (pullbackStalkEquiv A.j A.hj OC.openModule x s)) w))
  rw [(pieceKappa (R := R) A hP hS hbdP I y).apply_symm_apply,
    (pullbackStalkEquiv A.j A.hj OC.openModule x).symm_apply_apply]


end PullbackFrames

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
