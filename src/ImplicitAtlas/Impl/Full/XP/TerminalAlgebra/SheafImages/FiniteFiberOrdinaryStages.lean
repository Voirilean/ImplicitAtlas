import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement

/-!
# Representatives and the vanishing criterion in the direct limit over open covers

Pardon, Appendix A.4.1 and A.4.8: in `Ȟ^p(X; F)` every class is represented on a single cover, and
the class of a cocycle vanishes if and only if it becomes a coboundary on some refinement.
-/

open CategoryTheory TopologicalSpace Opposite Filter
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- The summand of the ambient direct sum belonging to one cover. -/
def finiteFiberStageLof (F : OpenModule R X) (p : ℕ) (V : OpenCechCover X) :
    CechCochains F V p →ₗ[R] CechAmbient F p :=
  DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V

/-- Composition of refinements. -/
def stageCompRef {U V W : OpenCechCover X} (f : CoverRefinement U V) (g : CoverRefinement V W) :
    CoverRefinement U W :=
  ⟨fun b => f.toFun (g.toFun b), fun b => (g.le b).trans (f.le _)⟩

theorem stage_cechMap_comp (F : OpenModule R X) {U V W : OpenCechCover X}
    (f : CoverRefinement U V) (g : CoverRefinement V W) (p : ℕ) (z : CechCochains F U p) :
    cechMap (𝟙 F.diagram) g p (cechMap (𝟙 F.diagram) f p z) =
      cechMap (𝟙 F.diagram) (stageCompRef f g) p z := by
  funext t
  exact F.res_res_apply _ _ _

theorem stage_cocycle (F : OpenModule R X) {V W : OpenCechCover X} (r : CoverRefinement V W)
    (p : ℕ) {z : CechCochains F V p} (hz : z ∈ cechCocycles F V p) :
    cechMap (𝟙 F.diagram) r p z ∈ cechCocycles F W p := by
  have h := finiteFiber_cechMap (F := F) (G := F) (𝟙 F.diagram) r p
  refine ⟨h.1 z hz.1, ?_⟩
  have hz2 : ImplicitAtlas.Full.HA.cechD F V p z = 0 := hz.2
  show ImplicitAtlas.Full.HA.cechD F W p (cechMap (𝟙 F.diagram) r p z) = 0
  rw [h.2 z, hz2, map_zero]

theorem stage_coboundary (F : OpenModule R X) {V W : OpenCechCover X} (r : CoverRefinement V W)
    (p : ℕ) {z : CechCochains F V p} (hz : z ∈ cechCoboundaries F V p) :
    cechMap (𝟙 F.diagram) r p z ∈ cechCoboundaries F W p := by
  cases p with
  | zero =>
    have hz' : z ∈ (⊥ : Submodule R (CechCochains F V 0)) := hz
    rw [(Submodule.mem_bot R).1 hz', map_zero]
    exact zero_mem _
  | succ p =>
    obtain ⟨b, hb, rfl⟩ := hz
    have h := finiteFiber_cechMap (F := F) (G := F) (𝟙 F.diagram) r p
    exact ⟨cechMap (𝟙 F.diagram) r p b, h.1 b hb, h.2 b⟩

theorem stage_refine_rel (F : OpenModule R X) (p : ℕ) {V W : OpenCechCover X}
    (r : CoverRefinement V W) {z : CechCochains F V p} (hz : z ∈ cechCocycles F V p) :
    finiteFiberStageLof F p W (cechMap (𝟙 F.diagram) r p z) - finiteFiberStageLof F p V z ∈
      cechRel Set.univ F p :=
  Submodule.mem_sup_right (Submodule.subset_span
    ⟨V, W, Set.mem_univ _, Set.mem_univ _, r, z, hz, rfl⟩)

/-- Every class of the direct limit is represented on a single cover. -/
theorem finiteFiber_open_stage_rep (F : OpenModule R X) (p : ℕ) (a : CechAmbient F p)
    (ha : a ∈ cechZ Set.univ F p) :
    ∃ (V : OpenCechCover X) (z : CechCochains F V p), z ∈ cechCocycles F V p ∧
      a - finiteFiberStageLof F p V z ∈ cechRel Set.univ F p := by
  let S : Submodule R (CechAmbient F p) :=
    { carrier := {a | ∃ (V : OpenCechCover X) (z : CechCochains F V p),
        z ∈ cechCocycles F V p ∧ a - finiteFiberStageLof F p V z ∈ cechRel Set.univ F p}
      zero_mem' := ⟨⟨PUnit, fun _ => ⊤, fun _ => ⟨PUnit.unit, trivial⟩⟩, 0, zero_mem _, by
        rw [map_zero, sub_zero]
        exact zero_mem _⟩
      add_mem' := by
        rintro a b ⟨V, z, hz, ha⟩ ⟨W, w, hw, hb⟩
        obtain ⟨U, ⟨r⟩, ⟨s⟩⟩ := coverDirected X V W
        refine ⟨U, cechMap (𝟙 F.diagram) r p z + cechMap (𝟙 F.diagram) s p w,
          add_mem (stage_cocycle F r p hz) (stage_cocycle F s p hw), ?_⟩
        have key := sub_mem (sub_mem (add_mem ha hb) (stage_refine_rel F p r hz))
          (stage_refine_rel F p s hw)
        refine (congrArg (· ∈ cechRel Set.univ F p) ?_).mp key
        rw [map_add]
        abel
      smul_mem' := by
        rintro c a ⟨V, z, hz, ha⟩
        refine ⟨V, c • z, Submodule.smul_mem _ c hz, ?_⟩
        rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ c ha }
  have le : cechZ Set.univ F p ≤ S := by
    refine iSup₂_le fun V _ => ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨V, z, hz, ?_⟩
    show finiteFiberStageLof F p V z - finiteFiberStageLof F p V z ∈ cechRel Set.univ F p
    rw [sub_self]
    exact zero_mem _
  exact le ha

/-- The members of a finite set of covers, numbered. -/
def stageFamily (T : Finset (OpenCechCover X)) (i : Fin T.card) : OpenCechCover X :=
  (T.equivFin.symm i : OpenCechCover X)

/-- The product of finitely many covers. -/
def stageProdCover (T : Finset (OpenCechCover X)) : OpenCechCover X where
  ι := ∀ i, (stageFamily T i).ι
  set g := ⟨{x | ∀ i, x ∈ (stageFamily T i).set (g i)}, by
    have e : {x | ∀ i, x ∈ (stageFamily T i).set (g i)} =
        ⋂ i, (((stageFamily T i).set (g i) : Opens X) : Set X) := by
      ext x
      simp
    rw [e]
    exact isOpen_iInter_of_finite fun i => ((stageFamily T i).set (g i)).2⟩
  covers x := by
    choose g hg using fun i => (stageFamily T i).covers x
    exact ⟨g, hg⟩

theorem stage_prod_ref_nonempty (T : Finset (OpenCechCover X)) {V : OpenCechCover X}
    (h : V ∈ T) : Nonempty (CoverRefinement V (stageProdCover T)) := by
  obtain ⟨i, hi⟩ : ∃ i, stageFamily T i = V :=
    ⟨T.equivFin ⟨V, h⟩, by simp [stageFamily]⟩
  subst hi
  exact ⟨⟨fun g => g i, fun _ _ hx => hx i⟩⟩

/-- A projection of the product cover onto a factor. -/
def stageProdRef (T : Finset (OpenCechCover X)) {V : OpenCechCover X} (h : V ∈ T) :
    CoverRefinement V (stageProdCover T) :=
  Classical.choice (stage_prod_ref_nonempty T h)

/-- Pull all summands indexed by `T` back to the product cover. -/
def stageProdMap (F : OpenModule R X) (p : ℕ) (T : Finset (OpenCechCover X)) :
    CechAmbient F p →ₗ[R] CechCochains F (stageProdCover T) p :=
  DirectSum.toModule R (OpenCechCover X) (CechCochains F (stageProdCover T) p) fun V =>
    if h : V ∈ T then cechMap (𝟙 F.diagram) (stageProdRef T h) p else 0

theorem stageProdMap_lof (F : OpenModule R X) (p : ℕ) (T : Finset (OpenCechCover X))
    {V : OpenCechCover X} (h : V ∈ T) (z : CechCochains F V p) :
    stageProdMap F p T (finiteFiberStageLof F p V z) =
      cechMap (𝟙 F.diagram) (stageProdRef T h) p z := by
  have e : stageProdMap F p T (finiteFiberStageLof F p V z) =
      (if h : V ∈ T then cechMap (𝟙 F.diagram) (stageProdRef T h) p else 0) z :=
    DirectSum.toModule_lof (R := R) (M := fun V : OpenCechCover X => CechCochains F V p)
      (N := CechCochains F (stageProdCover T) p) V z
  rw [e, dif_pos h]

/-- Elements which become coboundaries on all large enough product covers. -/
def stageNull (F : OpenModule R X) (p : ℕ) : Submodule R (CechAmbient F p) where
  carrier := {a | ∀ᶠ T in atTop, stageProdMap F p T a ∈ cechCoboundaries F (stageProdCover T) p}
  zero_mem' := Eventually.of_forall fun T => by
    rw [map_zero]
    exact zero_mem _
  add_mem' ha hb := by
    filter_upwards [ha, hb] with T h1 h2
    rw [map_add]
    exact add_mem h1 h2
  smul_mem' c a ha := by
    filter_upwards [ha] with T h
    rw [map_smul]
    exact Submodule.smul_mem _ c h

theorem stage_rel_le_null (F : OpenModule R X) (p : ℕ) :
    cechRel Set.univ F p ≤ stageNull F p := by
  refine sup_le (iSup₂_le fun V _ => ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨b, hb, rfl⟩
    show ∀ᶠ T in atTop, stageProdMap F p T (finiteFiberStageLof F p V b) ∈
      cechCoboundaries F (stageProdCover T) p
    filter_upwards [eventually_ge_atTop ({V} : Finset (OpenCechCover X))] with T hT
    have h : V ∈ T := hT (Finset.mem_singleton_self V)
    rw [stageProdMap_lof F p T h]
    exact stage_coboundary F _ p hb
  · rintro _ ⟨V, W, _, _, f, z, hz, rfl⟩
    show ∀ᶠ T in atTop, stageProdMap F p T
      (finiteFiberStageLof F p W (cechMap (𝟙 F.diagram) f p z) - finiteFiberStageLof F p V z) ∈
        cechCoboundaries F (stageProdCover T) p
    filter_upwards [eventually_ge_atTop ({V, W} : Finset (OpenCechCover X))] with T hT
    have hV : V ∈ T := hT (by simp)
    have hW : W ∈ T := hT (by simp)
    rw [map_sub, stageProdMap_lof F p T hW, stageProdMap_lof F p T hV, stage_cechMap_comp]
    exact finiteFiber_refinement_independence F V (stageProdCover T)
      (stageCompRef f (stageProdRef T hW)) (stageProdRef T hV) p z hz

/-- A cocycle on one cover vanishes in the limit iff it is a coboundary on a refinement. -/
theorem finiteFiber_open_stage_zero (F : OpenModule R X) (p : ℕ) (V : OpenCechCover X)
    (z : CechCochains F V p) (hz : z ∈ cechCocycles F V p) :
    finiteFiberStageLof F p V z ∈ cechRel Set.univ F p ↔
      ∃ (W : OpenCechCover X) (r : CoverRefinement V W),
        cechMap (𝟙 F.diagram) r p z ∈ cechCoboundaries F W p := by
  constructor
  · intro h
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (stage_rel_le_null F p h)
    have hV : V ∈ insert V T₀ := Finset.mem_insert_self _ _
    have := hT₀ (insert V T₀) (Finset.subset_insert _ _)
    rw [stageProdMap_lof F p _ hV] at this
    exact ⟨_, stageProdRef _ hV, this⟩
  · rintro ⟨W, r, hr⟩
    have a : finiteFiberStageLof F p W (cechMap (𝟙 F.diagram) r p z) ∈ cechRel Set.univ F p :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem W
        (Submodule.mem_iSup_of_mem (Set.mem_univ W) (Submodule.mem_map_of_mem hr)))
    have b := sub_mem a (stage_refine_rel F p r hz)
    rwa [sub_sub_cancel] at b

end ImplicitAtlas.Full.XP.SheafImages
end
