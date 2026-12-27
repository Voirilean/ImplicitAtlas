import Mathlib
import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly.Glue

/-! Pardon §5.3, Definition 5.3.2: the lowest possibly nonzero relative group of the orientation
local system satisfies the sheaf condition for an arbitrary open cover of a metrizable space. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set Bundle
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

section Id

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

theorem relPull_id_eq {F : HA.OpenModule R X} {A : Opens X}
    (hf : ∀ x ∈ A, ContinuousMap.id X x ∈ A)
    (χ : F.Hom (HA.directOpen (ContinuousMap.id X) F)) (hχ : χ = idCoeff F) (p : ℕ)
    (x : RelCechH F A p) : relPull (ContinuousMap.id X) hf χ p x = x := by
  subst hχ
  refine Euler.relCechH_induction
    (P := fun x => relPull (ContinuousMap.id X) hf (idCoeff F) p x = x) ?_ ?_
    (fun V c hc => ?_) x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · change relPull (ContinuousMap.id X) hf (idCoeff F) p (relClass F A p V c hc) =
      relClass F A p V c hc
    rw [Euler.relPull_relClass]
    exact Euler.relClass_pull_id V _ (PairCover.comapMap (ContinuousMap.id X) hf V) c hc

end Id

variable (R : Type) [CommRing R] (r : ℕ)
variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
variable {Y : Type} [TopologicalSpace Y] (g : C(Y, B))

/-- The restricted orientation system is the orientation system of the restriction. -/
def thetaTo (W : Opens Y) : (resOpen (orientationAlong R r (E := E) g) W).Hom
    (HA.directOpen (ContinuousMap.id ↥W)
      (orientationAlong R r (E := E) (g.comp (opensVal W)))) where
  app U := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun z => σ.1 ⟨z.1.1, val_mem_img z.2⟩, by
        intro e _ z₀ hz₀
        obtain ⟨v, hv⟩ := σ.2 e ⟨z₀.1.1, val_mem_img z₀.2⟩ hz₀
        refine ⟨v, ?_⟩
        have hc : Continuous fun z : (preOpen (ContinuousMap.id ↥W) U.unop) =>
            (⟨z.1.1, val_mem_img z.2⟩ : img W U.unop) :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact hc.continuousAt.eventually hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

def thetaFrom (W : Opens Y) : (orientationAlong R r (E := E) (g.comp (opensVal W))).Hom
    (HA.directOpen (ContinuousMap.id ↥W) (resOpen (orientationAlong R r (E := E) g) W)) where
  app U := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun x => σ.1 ⟨⟨x.1, img_le W _ x.2⟩, (mem_img.1 x.2).2⟩, by
        intro e _ x₀ hx₀
        obtain ⟨v, hv⟩ := σ.2 e ⟨⟨x₀.1, img_le W _ x₀.2⟩, (mem_img.1 x₀.2).2⟩ hx₀
        refine ⟨v, ?_⟩
        have hc : Continuous fun x : img W (preOpen (ContinuousMap.id ↥W) U.unop) =>
            (⟨⟨x.1, img_le W _ x.2⟩, (mem_img.1 x.2).2⟩ : U.unop) :=
          (continuous_subtype_val.subtype_mk _).subtype_mk _
        exact hc.continuousAt.eventually hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

variable (A : Opens Y) (p : ℕ)

def toOriented (W : Opens Y) : HW (orientationAlong R r (E := E) g) A p W →ₗ[R]
    OrientedH R r (E := E) g A p W :=
  relPull (ContinuousMap.id ↥W) (A := preOpen (opensVal W) A) (A' := preOpen (opensVal W) A)
    (fun _ h => h) (thetaTo R r g W) p

def fromOriented (W : Opens Y) : OrientedH R r (E := E) g A p W →ₗ[R]
    HW (orientationAlong R r (E := E) g) A p W :=
  relPull (ContinuousMap.id ↥W) (A := preOpen (opensVal W) A) (A' := preOpen (opensVal W) A)
    (fun _ h => h) (thetaFrom R r g W) p

theorem from_to (W : Opens Y) (x : HW (orientationAlong R r (E := E) g) A p W) :
    fromOriented R r g A p W (toOriented R r g A p W x) = x := by
  have h := Euler.relPull_relPull (ContinuousMap.id ↥W) (A := preOpen (opensVal W) A)
    (A' := preOpen (opensVal W) A) (fun _ h => h) (thetaTo R r g W) (ContinuousMap.id ↥W)
    (A0 := preOpen (opensVal W) A) (fun _ h => h) (thetaFrom R r g W) (fun _ h => h)
    (idCoeff (resOpen (orientationAlong R r (E := E) g) W)) (fun O s => by
      exact Subtype.ext rfl) x
  exact h.trans (relPull_id_eq _ _ rfl p x)

theorem to_from (W : Opens Y) (x : OrientedH R r (E := E) g A p W) :
    toOriented R r g A p W (fromOriented R r g A p W x) = x := by
  have h := Euler.relPull_relPull (ContinuousMap.id ↥W) (A := preOpen (opensVal W) A)
    (A' := preOpen (opensVal W) A) (fun _ h => h) (thetaFrom R r g W) (ContinuousMap.id ↥W)
    (A0 := preOpen (opensVal W) A) (fun _ h => h) (thetaTo R r g W) (fun _ h => h)
    (idCoeff (orientationAlong R r (E := E) (g.comp (opensVal W)))) (fun O s => by
      exact Subtype.ext rfl) x
  exact h.trans (relPull_id_eq _ _ rfl p x)

theorem to_rg (W : Opens Y) (x : RelCechH (orientationAlong R r (E := E) g) A p) :
    toOriented R r g A p W (rg (orientationAlong R r (E := E) g) A p W x) =
      orientedRestrict R r (E := E) g A p W x :=
  Euler.relPull_relPull (opensVal W) (A := preOpen (opensVal W) A) (A' := A) (fun _ h => h)
    (gcoeff (orientationAlong R r (E := E) g) W) (ContinuousMap.id ↥W)
    (A0 := preOpen (opensVal W) A) (fun _ h => h) (thetaTo R r g W) (fun _ h => h)
    (orientationPull R r g (opensVal W)) (fun O s => by exact Subtype.ext rfl) x

/-- Both ways of restricting and identifying. -/
def midCoeff {W' W : Opens Y} (h : W' ≤ W) : (resOpen (orientationAlong R r (E := E) g) W).Hom
    (HA.directOpen (opensIncl W' W h)
      (orientationAlong R r (E := E) (g.comp (opensVal W')))) where
  app U := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun z => σ.1 ⟨z.1.1, mem_img.2 ⟨h z.1.2, z.2⟩⟩, by
        intro e _ z₀ hz₀
        obtain ⟨v, hv⟩ := σ.2 e ⟨z₀.1.1, mem_img.2 ⟨h z₀.1.2, z₀.2⟩⟩ hz₀
        refine ⟨v, ?_⟩
        have hc : Continuous fun z : (preOpen (opensIncl W' W h) U.unop) =>
            (⟨z.1.1, mem_img.2 ⟨h z.1.2, z.2⟩⟩ : img W U.unop) :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        exact hc.continuousAt.eventually hv⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

theorem to_rr {W' W : Opens Y} (h : W' ≤ W)
    (x : HW (orientationAlong R r (E := E) g) A p W) :
    toOriented R r g A p W' (rr (orientationAlong R r (E := E) g) A p h x) =
      orientedRes R r (E := E) g A p h (toOriented R r g A p W x) := by
  have e₁ := Euler.relPull_relPull (opensIncl W' W h) (A := preOpen (opensVal W') A)
    (A' := preOpen (opensVal W) A) (fun _ h => h)
    (wcoeff (orientationAlong R r (E := E) g) h) (ContinuousMap.id ↥W')
    (A0 := preOpen (opensVal W') A) (fun _ h => h) (thetaTo R r g W') (fun _ hx => hx)
    (midCoeff R r g h) (fun O s => by exact Subtype.ext rfl) x
  have e₂ := Euler.relPull_relPull (ContinuousMap.id ↥W) (A := preOpen (opensVal W) A)
    (A' := preOpen (opensVal W) A) (fun _ h => h) (thetaTo R r g W) (opensIncl W' W h)
    (A0 := preOpen (opensVal W') A) (fun _ hx => hx) (resCoeff R r (E := E) g h)
    (fun _ hx => hx) (midCoeff R r g h) (fun O s => by exact Subtype.ext rfl) x
  exact e₁.trans e₂.symm

theorem proved (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E] :
    ThomSheafStatement R r B E := by
  intro Y _ _ g A p κ U hcov hvan s hs
  have hF : HA.OpenSheafCondition (orientationAlong R r (E := E) g) :=
    orientationAlong_isSheaf R r g
  have van : ∀ (W : Opens Y) (i : κ), W ≤ U i → ∀ q, q < p →
      Subsingleton (HW (orientationAlong R r (E := E) g) A q W) := fun W i hW q hq => by
    have := hvan W i hW q hq
    exact Function.Injective.subsingleton (f := toOriented R r g A q W)
      (Function.LeftInverse.injective (from_to R r g A q W))
  have G := glues (A := A) hcov p (orientationAlong R r (E := E) g) hF
    (fun W i hW q _ hq => van W i hW q hq) (fun hp W W' i h hW q => by
      have := van W' i (h.trans hW) 0 hp
      have : Subsingleton (Gam (orientationAlong R r (E := E) g) A W') :=
        (gam_inj A W' hF).subsingleton
      exact ⟨0, Subsingleton.elim _ _⟩)
  have compat : ∀ i j,
      rr (orientationAlong R r (E := E) g) A p (inf_le_left : U i ⊓ U j ≤ U i)
        (fromOriented R r g A p (U i) (s i)) =
      rr (orientationAlong R r (E := E) g) A p (inf_le_right : U i ⊓ U j ≤ U j)
        (fromOriented R r g A p (U j) (s j)) := by
    intro i j
    refine Function.LeftInverse.injective (from_to R r g A p (U i ⊓ U j)) ?_
    rw [to_rr, to_rr, to_from, to_from]
    exact hs i j
  obtain ⟨t, ht, huniq⟩ := G (fun i => fromOriented R r g A p (U i) (s i)) compat
  refine ⟨t, fun i => ?_, fun t' ht' => huniq t' fun i => ?_⟩
  · rw [← to_rg, ht i, to_from]
  · refine Function.LeftInverse.injective (from_to R r g A p (U i)) ?_
    rw [to_rg, ht' i, to_from]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

end
