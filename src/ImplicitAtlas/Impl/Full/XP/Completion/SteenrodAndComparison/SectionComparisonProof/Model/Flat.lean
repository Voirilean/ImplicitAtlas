import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.ConstantModel
import ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.Basic
import ImplicitAtlas.Impl.Full.SA.ChangeTrivializationFix.Basic

/-!
# The local Steenrod model of a dual system with a global generator

Pardon, arXiv:1309.2370v6, §5.4.2 and Def. A.9.11.  Let `S` be a descent datum for `Hom(F, ℚ)`
and `a` a global section of `F` whose germ generates every stalk.  Evaluation on `a` reads the
local models of `S` in `ℚ`.  These coordinates are locally constant on the closed base pieces, so
on the cofinal family of refinements on whose pieces they are constant (`FlatRefines`) the local
system is levelwise isomorphic to the constant-coefficient nerve system.  Together with the
cofinality (A.9.6) this gives the comparison `kappaIso`.
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels
  (unitAdaptation constantLevel constantLevel_lof constantChainMap)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : ImplicitAtlas.Full.HA.CompactModule ℚ X}

/-! ## The generator -/

/-- The germ at `x` of a global section. -/
def germAt (a : F.obj (ImplicitAtlas.Full.VA.fullSupport X)) (x : X) :
    ImplicitAtlas.Full.HA.compactStalk F x :=
  ImplicitAtlas.Full.DR.sectionValue F (ImplicitAtlas.Full.VA.fullSupport X) x (Set.mem_univ x) a

/-- A global section whose germ generates every stalk freely. -/
def IsGenerator (a : F.obj (ImplicitAtlas.Full.VA.fullSupport X)) : Prop :=
  ∀ x : X, Function.Bijective fun c : ℚ => c • germAt a x

theorem evalGen_bijective {V : Type} [AddCommGroup V] [Module ℚ V] (v : V)
    (h : Function.Bijective fun c : ℚ => c • v) :
    Function.Bijective fun f : V →ₗ[ℚ] ℚ => f v := by
  constructor
  · intro f g e
    apply LinearMap.ext
    intro u
    obtain ⟨c, rfl⟩ := h.2 u
    show f (c • v) = g (c • v)
    rw [map_smul, map_smul]
    exact congrArg (c • ·) e
  · intro t
    let E : ℚ ≃ₗ[ℚ] V := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ V v) h
    refine ⟨t • E.symm.toLinearMap, ?_⟩
    have h1 : E.symm v = 1 := by
      apply E.injective
      rw [E.apply_symm_apply]
      show v = (1 : ℚ) • v
      rw [one_smul]
    show t • E.symm v = t
    rw [h1, smul_eq_mul, mul_one]

variable (S : DualSetup F (ModuleCat.of ℚ ℚ))

theorem germPair_bijective (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val) :
    Function.Bijective (germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev b x hx) := by
  have h : IsIso (ImplicitAtlas.Full.HA.aroundStalkMap S.θ.hom {x}) :=
    ⟨ImplicitAtlas.Full.HA.aroundStalkMap S.θ.inv {x},
      by rw [← ImplicitAtlas.Full.HA.aroundStalkMap_comp, S.θ.hom_inv_id,
        ImplicitAtlas.Full.HA.aroundStalkMap_id],
      by rw [← ImplicitAtlas.Full.HA.aroundStalkMap_comp, S.θ.inv_hom_id,
        ImplicitAtlas.Full.HA.aroundStalkMap_id]⟩
  have h1 : Function.Bijective fun m : ↥(S.B.model b) =>
      (ImplicitAtlas.Full.HA.aroundStalkMap S.θ.hom {x}).hom
        (((S.B.chart b).coord x hx).inv.hom m) :=
    (ConcreteCategory.bijective_of_isIso (ImplicitAtlas.Full.HA.aroundStalkMap S.θ.hom {x})).comp
      (ConcreteCategory.bijective_of_isIso ((S.B.chart b).coord x hx).inv)
  exact (S.ev x).bijective.comp h1

variable (a : F.obj (ImplicitAtlas.Full.VA.fullSupport X))

/-- The coordinate of a local model: the dual germ evaluated on the generator. -/
def coeffAt (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val) :
    ↥(S.B.model b) →ₗ[ℚ] ℚ :=
  (LinearMap.applyₗ (R := ℚ) (M₂ := ℚ) (germAt a x)) ∘ₗ
    (germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev b x hx)

theorem coeffAt_apply (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val) (m : ↥(S.B.model b)) :
    coeffAt S a b x hx m =
      germPair F (ModuleCat.of ℚ ℚ) S.B S.θ S.ev b x hx m (germAt a x) := rfl

theorem coeffAt_bijective (hgen : IsGenerator a) (b : ↥S.B.base.parts) (x : X)
    (hx : x ∈ closure b.val) : Function.Bijective (coeffAt S a b x hx) :=
  (evalGen_bijective (germAt a x) (hgen x)).comp (germPair_bijective S b x hx)

theorem coeffAt_change (b b' : ↥S.B.base.parts) (z : X) (hb : z ∈ closure b.val)
    (hb' : z ∈ closure b'.val) (m : ↥(S.B.model b)) :
    coeffAt S a b' z hb' ((S.B.change b b' ⟨z, hb, hb'⟩).hom m) = coeffAt S a b z hb m := by
  have h : ((S.B.chart b').coord z hb').inv ((S.B.change b b' ⟨z, hb, hb'⟩).hom m) =
      ((S.B.chart b).coord z hb).inv m := by
    rw [S.B.change_at b b' z hb hb']
    exact ((S.B.chart b').coord z hb').toLinearEquiv.symm_apply_apply _
  exact congrArg (fun t => S.ev z ((ImplicitAtlas.Full.HA.aroundStalkMap S.θ.hom {z}).hom t)
    (germAt a z)) h

theorem coeffAt_congr {b b' : ↥S.B.base.parts} (e : b = b') (x : X) (hx : x ∈ closure b.val)
    (hx' : x ∈ closure b'.val) :
    coeffAt S a b x hx = (coeffAt S a b' x hx') ∘ₗ (eqToHom (congrArg S.B.model e)).hom := by
  subst e
  rfl

/-! ## Local constancy in the frames -/

theorem coeffAt_eq_of_coord (b : ↥S.B.base.parts) (x y : X) (hx : x ∈ closure b.val)
    (hy : y ∈ closure b.val)
    (h : (S.frames b).fiber x hx (germAt a x) = (S.frames b).fiber y hy (germAt a y)) :
    coeffAt S a b x hx = coeffAt S a b y hy := by
  apply LinearMap.ext
  intro m
  have e := S.adapted b x y hx hy m ((S.frames b).fiber x hx (germAt a x))
  rw [LinearEquiv.symm_apply_apply] at e
  rw [h, LinearEquiv.symm_apply_apply] at e
  exact e

/-- The closed base piece as a compactum. -/
def closureK (b : ↥S.B.base.parts) : KSet X := ⟨closure b.val, isClosed_closure.isCompact⟩

theorem fiber_germAt (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val) :
    (S.frames b).fiber x hx (germAt a x) =
      (S.frames b).coord (closureK S b) subset_rfl
        (F.res (ImplicitAtlas.Full.VA.fullSupport X) (closureK S b) (Set.subset_univ _) a)
        ⟨x, hx⟩ := by
  have h1 := (S.frames b).natural (closureK S b) (ImplicitAtlas.Full.DR.pointK x)
    (Set.singleton_subset_iff.mpr hx) subset_rfl
    (F.res (ImplicitAtlas.Full.VA.fullSupport X) (closureK S b) (Set.subset_univ _) a) ⟨x, rfl⟩
  have h2 : F.res (closureK S b) (ImplicitAtlas.Full.DR.pointK x)
      (Set.singleton_subset_iff.mpr hx)
      (F.res (ImplicitAtlas.Full.VA.fullSupport X) (closureK S b) (Set.subset_univ _) a) =
      germAt a x :=
    ConcreteCategory.congr_hom (F.res_comp (ImplicitAtlas.Full.VA.fullSupport X) (closureK S b)
      (ImplicitAtlas.Full.DR.pointK x) (Set.subset_univ _) (Set.singleton_subset_iff.mpr hx)) a
  rw [h2] at h1
  exact h1

theorem coeffAt_isLocallyConstant (b : ↥S.B.base.parts) :
    IsLocallyConstant (fun x : ↥(closure b.val) => coeffAt S a b x.val x.property) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let c : LocallyConstant ↥(closure b.val) (Fin (S.frames b).rank → ℚ) :=
    (S.frames b).coord (closureK S b) subset_rfl
      (F.res (ImplicitAtlas.Full.VA.fullSupport X) (closureK S b) (Set.subset_univ _) a)
  filter_upwards [c.isLocallyConstant.eventually_eq x] with y hy
  refine coeffAt_eq_of_coord S a b y.val x.val y.property x.property ?_
  rw [fiber_germAt, fiber_germAt]
  exact hy

/-- The level set of a coordinate. -/
def levelSet (b : ↥S.B.base.parts) (w : ↥(S.B.model b) →ₗ[ℚ] ℚ) : Set X :=
  {x | ∃ hx : x ∈ closure b.val, coeffAt S a b x hx = w}

theorem levelSet_closed (b : ↥S.B.base.parts) (w : ↥(S.B.model b) →ₗ[ℚ] ℚ) :
    IsClosed (levelSet S a b w) := by
  have h : levelSet S a b w = Subtype.val ''
      ((fun x : ↥(closure b.val) => coeffAt S a b x.val x.property) ⁻¹' {w}) := by
    ext x
    constructor
    · rintro ⟨hx, e⟩
      exact ⟨⟨x, hx⟩, e, rfl⟩
    · rintro ⟨y, e, rfl⟩
      exact ⟨y.property, e⟩
  rw [h]
  exact isClosed_closure.isClosedMap_subtype_val _
    ((coeffAt_isLocallyConstant S a b).isClopen_fiber w).isClosed

theorem coeffAt_finite (b : ↥S.B.base.parts) :
    (Set.range fun x : ↥(closure b.val) => coeffAt S a b x.val x.property).Finite := by
  haveI : CompactSpace ↥(closure b.val) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  exact (coeffAt_isLocallyConstant S a b).range_finite

/-! ## The flat refinements -/

/-- The coordinates of the generator are constant on every piece of the refinement. -/
def Flat (P : S.B.Refines) : Prop :=
  ∀ (v : ↥P.val.parts) (x y : X) (hx : x ∈ closure v.val) (hy : y ∈ closure v.val),
    coeffAt S a (S.B.key P v) x (S.B.incl P v hx) = coeffAt S a (S.B.key P v) y (S.B.incl P v hy)

theorem key_eq_of_subset (P Q : S.B.Refines) (u : ↥Q.val.parts) (v : ↥P.val.parts)
    (h : u.val ⊆ v.val) (hu : u.val.Nonempty) : S.B.key Q u = S.B.key P v := by
  obtain ⟨x, hx⟩ := hu
  apply Subtype.ext
  by_contra ne
  exact Set.disjoint_left.mp
    (S.B.base.pairwiseDisjoint (S.B.key Q u).2 (S.B.key P v).2 ne)
    (Pieces.subset_coarseOf Q.property u hx)
    (Pieces.subset_coarseOf P.property v (h hx))

variable {S a} in
theorem Flat.mono {P Q : S.B.Refines} (hP : Flat S a P) (h : P.val ≤ Q.val) : Flat S a Q := by
  intro u x y hx hy
  have hu := AdaptedPartition.vertex_nonempty u hx
  obtain ⟨E, hE, hsub⟩ := h u.val u.property
  have ek : S.B.key Q u = S.B.key P ⟨E, hE⟩ := key_eq_of_subset S P Q u ⟨E, hE⟩ hsub hu
  have hx' : x ∈ closure E := closure_mono hsub hx
  have hy' : y ∈ closure E := closure_mono hsub hy
  rw [coeffAt_congr S a ek x _ (S.B.incl P ⟨E, hE⟩ hx'),
    coeffAt_congr S a ek y _ (S.B.incl P ⟨E, hE⟩ hy'), hP ⟨E, hE⟩ x y hx' hy']

open Classical in
/-- Cut every piece along the level sets of the coordinates. -/
def splitParts (P : S.B.Refines) : Finset (Set X) :=
  P.val.parts.attach.biUnion fun v =>
    (coeffAt_finite S a (S.B.key P v)).toFinset.image fun w => v.val ∩ levelSet S a (S.B.key P v) w

theorem mem_splitParts (P : S.B.Refines) (E : Set X) :
    E ∈ splitParts S a P ↔ ∃ v : ↥P.val.parts,
      ∃ w ∈ Set.range (fun x : ↥(closure (S.B.key P v).val) =>
        coeffAt S a (S.B.key P v) x.val x.property),
      v.val ∩ levelSet S a (S.B.key P v) w = E := by
  classical
  unfold splitParts
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
    Set.Finite.mem_toFinset]

def split (P : S.B.Refines) : Pieces X where
  parts := splitParts S a P
  pairwiseDisjoint := by
    intro E hE G hG ne
    obtain ⟨v, w, _, rfl⟩ := (mem_splitParts S a P E).mp hE
    obtain ⟨v', w', _, rfl⟩ := (mem_splitParts S a P G).mp hG
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    by_cases hv : v = v'
    · subst hv
      obtain ⟨_, e⟩ := hx.2
      obtain ⟨_, e'⟩ := hx'.2
      exact ne (by rw [← e, ← e'])
    · exact Set.disjoint_left.mp (P.val.pairwiseDisjoint v.2 v'.2
        (fun e => hv (Subtype.ext e))) hx.1 hx'.1
  covers x := by
    obtain ⟨E, hE, hxE⟩ := P.val.covers x
    have hx : x ∈ closure (S.B.key P ⟨E, hE⟩).val := S.B.incl P ⟨E, hE⟩ (subset_closure hxE)
    exact ⟨_, (mem_splitParts S a P _).mpr ⟨⟨E, hE⟩, _, ⟨⟨x, hx⟩, rfl⟩, rfl⟩, hxE, hx, rfl⟩

theorem le_split (P : S.B.Refines) : P.val ≤ split S a P := by
  intro G hG
  obtain ⟨v, w, _, rfl⟩ := (mem_splitParts S a P G).mp hG
  exact ⟨v.val, v.2, Set.inter_subset_left⟩

/-- The split partition as a refinement of the base. -/
def splitRef (P : S.B.Refines) : S.B.Refines := ⟨split S a P, P.property.trans (le_split S a P)⟩

theorem splitRef_flat (P : S.B.Refines) : Flat S a (splitRef S a P) := by
  intro u x y hx hy
  have hu := AdaptedPartition.vertex_nonempty u hx
  obtain ⟨v, w, _, e⟩ := (mem_splitParts S a P u.val).mp u.2
  have hsub : u.val ⊆ v.val := e ▸ Set.inter_subset_left
  have hlev : closure u.val ⊆ levelSet S a (S.B.key P v) w :=
    closure_minimal (e ▸ Set.inter_subset_right) (levelSet_closed S a _ _)
  have ek : S.B.key (splitRef S a P) u = S.B.key P v :=
    key_eq_of_subset S P (splitRef S a P) u v hsub hu
  obtain ⟨hx', ex⟩ := hlev hx
  obtain ⟨hy', ey⟩ := hlev hy
  rw [coeffAt_congr S a ek x _ hx', coeffAt_congr S a ek y _ hy', ex, ey]

/-- The refinements on which the coordinates are constant. -/
abbrev FlatRefines := {P : S.B.Refines // Flat S a P}

def flatIncl : FlatRefines S a →o S.B.Refines := ⟨Subtype.val, fun _ _ h => h⟩

def flatForget : FlatRefines S a →o Pieces X := ⟨fun P => P.val.val, fun _ _ h => h⟩

theorem flatIncl_cofinal : CofinalIndices (flatIncl S a) := fun Q =>
  ⟨⟨splitRef S a Q, splitRef_flat S a Q⟩, le_split S a Q⟩

theorem flatForget_cofinal : CofinalIndices (flatForget S a) := fun Q => by
  let P : S.B.Refines := ⟨S.B.base.commonRefinement Q, Pieces.le_commonRefinement_left _ _⟩
  exact ⟨⟨splitRef S a P, splitRef_flat S a P⟩,
    (Pieces.le_commonRefinement_right _ _).trans (le_split S a P)⟩

theorem flat_directed : DirectedIndices (FlatRefines S a) :=
  ⟨⟨⟨splitRef S a ⟨S.B.base, le_rfl⟩, splitRef_flat S a _⟩⟩, fun V W =>
    ⟨⟨⟨V.val.val.commonRefinement W.val.val,
      V.val.property.trans (Pieces.le_commonRefinement_left _ _)⟩,
      V.property.mono (Pieces.le_commonRefinement_left _ _)⟩,
      Pieces.le_commonRefinement_left _ _, Pieces.le_commonRefinement_right _ _⟩⟩

theorem pieces_directed : DirectedIndices (Pieces X) :=
  ⟨⟨indiscretePieces X⟩, fun P Q => ⟨P.commonRefinement Q,
    Pieces.le_commonRefinement_left _ _, Pieces.le_commonRefinement_right _ _⟩⟩

/-! ## The levelwise trivialization -/

open Classical in
/-- The coordinate on a piece of a refinement. -/
def valueCoeff (P : S.B.Refines) (v : ↥P.val.parts) : ↥(S.B.model (S.B.key P v)) →ₗ[ℚ] ℚ :=
  if h : v.val.Nonempty then
    coeffAt S a (S.B.key P v) h.choose (S.B.incl P v (subset_closure h.choose_spec))
  else 0

variable {S a} in
theorem valueCoeff_eq {P : S.B.Refines} (hP : Flat S a P) (v : ↥P.val.parts) (x : X)
    (hx : x ∈ closure v.val) :
    valueCoeff S a P v = coeffAt S a (S.B.key P v) x (S.B.incl P v hx) := by
  have h := AdaptedPartition.vertex_nonempty v hx
  unfold valueCoeff
  rw [dif_pos h]
  exact hP v _ x (subset_closure h.choose_spec) hx

theorem valueCoeff_bijective (hgen : IsGenerator a) (P : S.B.Refines) (v : ↥P.val.parts)
    (hv : v.val.Nonempty) : Function.Bijective (valueCoeff S a P v) := by
  unfold valueCoeff
  rw [dif_pos hv]
  exact coeffAt_bijective S a hgen _ _ _

/-- Every partition refines the indiscrete base of the constant system. -/
def constRef {Y : Type} [TopologicalSpace Y] (P : Pieces Y) : (unitAdaptation ℚ Y).Refines :=
  ⟨P, fun _ _ => ⟨Set.univ, Finset.mem_singleton_self _, Set.subset_univ _⟩⟩

theorem const_edge {Y : Type} [TopologicalSpace Y] (P : Pieces Y) (v w : ↥P.parts)
    (h : (closure v.val ∩ closure w.val).Nonempty) :
    ((unitAdaptation ℚ Y).transport (constRef P)).edge v w h = Iso.refl _ :=
  constantAdaptation_edge (ModuleCat.of ℚ ℚ) (constRef P) v w h

/-- The identity coefficients over a map of nerves. -/
def constArrow {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P : Pieces Y} {Q : Pieces Z}
    (b : NerveArrow P Q) :
    TransportMap b ((unitAdaptation ℚ Y).transport (constRef P))
      ((unitAdaptation ℚ Z).transport (constRef Q)) where
  app _ := 𝟙 (ModuleCat.of ℚ ℚ)
  naturality v w g k := by
    rw [const_edge P v w g, const_edge Q _ _ k]
    rfl

theorem constArrow_level {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P : Pieces Y}
    {Q : Pieces Z} (b : NerveArrow P Q) (p : ℕ) :
    (constantLevel ℚ (constRef Q) p).comp (transportPush ℚ (constArrow b) p) =
      (nerveMap ℚ b p).comp (constantLevel ℚ (constRef P) p) := by
  apply DirectSum.linearMap_ext ℚ
  intro T
  apply LinearMap.ext
  intro r
  change constantLevel ℚ (constRef Q) p (transportPush ℚ (constArrow b) p
      (DirectSum.lof ℚ (nerveFaces P p)
        (fun U : nerveFaces P p =>
          ↥(((unitAdaptation ℚ Y).transport (constRef P)).fiber (transportMin U))) T r)) =
    nerveMap ℚ b p (constantLevel ℚ (constRef P) p
      (DirectSum.lof ℚ (nerveFaces P p)
        (fun U : nerveFaces P p =>
          ↥(((unitAdaptation ℚ Y).transport (constRef P)).fiber (transportMin U))) T r))
  erw [constantLevel_lof ℚ (constRef P) p T r]
  by_cases hinj : Set.InjOn b.vertex T.val
  · have hk := transportPush_kept ℚ (constArrow b) p 1 T r hinj
    rw [one_smul, one_mul] at hk
    have hc : transportPushCoefficient ℚ (constArrow b) T hinj r = r := by
      unfold transportPushCoefficient
      rw [LinearMap.comp_apply]
      exact LocalModels.constantEdge ℚ (constRef Q) _ _ _ r
    rw [hk, hc, map_smul]
    erw [constantLevel_lof ℚ (constRef Q) p (b.imageFace T hinj) r]
    rw [nerveMap_kept ℚ _ T r hinj, Finsupp.smul_single, smul_eq_mul, mul_comm]
  · rw [transportPush_collapsed ℚ (constArrow b) p T r hinj, map_zero,
      nerveMap_collapsed ℚ _ T r hinj]

theorem constArrow_comm {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P : Pieces Y}
    {Q : Pieces Z} (b : NerveArrow P Q) :
    transportChainMap ℚ (constArrow b) ≫ constantChainMap ℚ (constRef Q) =
      constantChainMap ℚ (constRef P) ≫ nerveChainMap ℚ b := by
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  match n with
  | .negSucc p =>
    rw [transportChainMap_f ℚ]
    apply ModuleCat.hom_ext
    exact constArrow_level b (p+1)
  | .ofNat 0 =>
    change (transportChainMap ℚ (constArrow b)).f 0 ≫ _ = _
    rw [transportChainMap_f_zero]
    apply ModuleCat.hom_ext
    exact constArrow_level b 0
  | .ofNat (k+1) =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    letI := nerveComplex_positive ℚ (constRef Q).val (Int.ofNat (k+1))
      (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
    exact Subsingleton.elim _ _

/-- The inverse of the constant model in one degree. -/
def constantLevelInv {Y : Type} [TopologicalSpace Y] (C : (unitAdaptation ℚ Y).Refines) (p : ℕ) :
    NerveGroup ℚ C.val p →ₗ[ℚ] transportGroup ℚ ((unitAdaptation ℚ Y).transport C) p :=
  Finsupp.lsum ℚ fun T =>
    (DirectSum.lof ℚ (nerveFaces C.val p)
      (fun U => ↥(((unitAdaptation ℚ Y).transport C).fiber (transportMin U))) T : ℚ →ₗ[ℚ] _)

theorem constantLevel_bijective {Y : Type} [TopologicalSpace Y] (C : (unitAdaptation ℚ Y).Refines)
    (p : ℕ) : Function.Bijective (constantLevel ℚ C p) := by
  have h1 : (constantLevelInv C p).comp (constantLevel ℚ C p) = LinearMap.id := by
    apply DirectSum.linearMap_ext ℚ
    intro T
    apply LinearMap.ext
    intro r
    change constantLevelInv C p (constantLevel ℚ C p
      (DirectSum.lof ℚ (nerveFaces C.val p)
        (fun U : nerveFaces C.val p =>
          ↥(((unitAdaptation ℚ Y).transport C).fiber (transportMin U))) T r)) =
      DirectSum.lof ℚ (nerveFaces C.val p)
        (fun U : nerveFaces C.val p =>
          ↥(((unitAdaptation ℚ Y).transport C).fiber (transportMin U))) T r
    rw [constantLevel_lof]
    exact Finsupp.lsum_single ℚ _ _ _
  have h2 : (constantLevel ℚ C p).comp (constantLevelInv C p) = LinearMap.id := by
    refine Finsupp.lhom_ext fun T r => ?_
    change constantLevel ℚ C p (constantLevelInv C p (Finsupp.single T r)) = Finsupp.single T r
    rw [show constantLevelInv C p (Finsupp.single T r) =
      DirectSum.lof ℚ (nerveFaces C.val p)
        (fun U : nerveFaces C.val p =>
          ↥(((unitAdaptation ℚ Y).transport C).fiber (transportMin U))) T r from
      Finsupp.lsum_single ℚ _ _ _]
    exact constantLevel_lof ℚ C p T r
  exact ⟨Function.LeftInverse.injective (g := constantLevelInv C p)
      (fun x => LinearMap.congr_fun h1 x),
    Function.RightInverse.surjective (g := constantLevelInv C p)
      (fun x => LinearMap.congr_fun h2 x)⟩

theorem constantChainMap_isIso {Y : Type} [TopologicalSpace Y]
    (C : (unitAdaptation ℚ Y).Refines) : IsIso (constantChainMap ℚ C) := by
  have h : ∀ n, IsIso ((constantChainMap ℚ C).f n) := by
    intro n
    match n with
    | .negSucc p =>
      exact (LinearEquiv.toModuleIso (LinearEquiv.ofBijective (constantLevel ℚ C (p+1))
        (constantLevel_bijective C (p+1)))).isIso_hom
    | .ofNat 0 =>
      exact (LinearEquiv.toModuleIso (LinearEquiv.ofBijective (constantLevel ℚ C 0)
        (constantLevel_bijective C 0))).isIso_hom
    | .ofNat (k+1) =>
      letI := nerveComplex_positive ℚ C.val (Int.ofNat (k+1))
        (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
      letI := transportComplex_positive ℚ ((unitAdaptation ℚ Y).transport C) (Int.ofNat (k+1))
        (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
      refine ⟨0, ?_, ?_⟩
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
      · apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact Subsingleton.elim _ _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The coordinates as a transport map to the constant system. -/
def trivMap (P : FlatRefines S a) :
    TransportMap (NerveArrow.identity P.val.val) (S.B.transport P.val)
      ((unitAdaptation ℚ X).transport (constRef P.val.val)) where
  app v := ModuleCat.ofHom (valueCoeff S a P.val v)
  naturality v w g k := by
    rw [const_edge P.val.val _ _ k]
    obtain ⟨z, hv, hw⟩ := g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change valueCoeff S a P.val w ((S.B.change (S.B.key P.val v) (S.B.key P.val w)
      ⟨z, S.B.incl P.val v hv, S.B.incl P.val w hw⟩).hom m) = valueCoeff S a P.val v m
    rw [valueCoeff_eq P.property w z hw, valueCoeff_eq P.property v z hv]
    exact coeffAt_change S a _ _ z _ _ m

variable (hgen : IsGenerator a)

open Classical in
def untrivMap (P : FlatRefines S a) :
    TransportMap (NerveArrow.identity P.val.val)
      ((unitAdaptation ℚ X).transport (constRef P.val.val)) (S.B.transport P.val) where
  app v := if h : v.val.Nonempty then
      ModuleCat.ofHom (LinearEquiv.ofBijective (valueCoeff S a P.val v)
        (valueCoeff_bijective S a hgen P.val v h)).symm.toLinearMap
    else 0
  naturality v w g k := by
    have hv : v.val.Nonempty := AdaptedPartition.vertex_nonempty v g.choose_spec.1
    have hw : w.val.Nonempty := AdaptedPartition.vertex_nonempty w g.choose_spec.2
    have n := (trivMap S a P).naturality v w k g
    have h1 : ∀ u : ↥P.val.val.parts, ∀ hu : u.val.Nonempty,
        (trivMap S a P).app u ≫ ModuleCat.ofHom (LinearEquiv.ofBijective (valueCoeff S a P.val u)
          (valueCoeff_bijective S a hgen P.val u hu)).symm.toLinearMap = 𝟙 _ := by
      intro u hu
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact (LinearEquiv.ofBijective (valueCoeff S a P.val u)
        (valueCoeff_bijective S a hgen P.val u hu)).symm_apply_apply m
    have h2 : ∀ u : ↥P.val.val.parts, ∀ hu : u.val.Nonempty,
        ModuleCat.ofHom (LinearEquiv.ofBijective (valueCoeff S a P.val u)
          (valueCoeff_bijective S a hgen P.val u hu)).symm.toLinearMap ≫ (trivMap S a P).app u =
          𝟙 _ := by
      intro u hu
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact (LinearEquiv.ofBijective (valueCoeff S a P.val u)
        (valueCoeff_bijective S a hgen P.val u hu)).apply_symm_apply m
    dsimp only
    rw [dif_pos hv, dif_pos hw]
    refine Eq.trans ?_ (congrArg (fun t => ModuleCat.ofHom (LinearEquiv.ofBijective
      (valueCoeff S a P.val v) (valueCoeff_bijective S a hgen P.val v hv)).symm.toLinearMap ≫ t)
      (show (trivMap S a P).app v ≫ (((unitAdaptation ℚ X).transport
          (constRef P.val.val)).edge v w k).hom ≫ ModuleCat.ofHom (LinearEquiv.ofBijective
          (valueCoeff S a P.val w) (valueCoeff_bijective S a hgen P.val w hw)).symm.toLinearMap =
          ((S.B.transport P.val).edge v w g).hom by
        rw [← Category.assoc]
        refine (congrArg (fun t => t ≫ _) n.symm).trans ?_
        rw [Category.assoc]
        exact (congrArg _ (h1 w hw)).trans (Category.comp_id _)))
    beta_reduce
    rw [← Category.assoc (ModuleCat.ofHom _) ((trivMap S a P).app v), h2 v hv]
    exact (Category.id_comp _).symm

theorem trivMap_untrivMap (P : FlatRefines S a) (v : ↥P.val.val.parts) (hv : v.val.Nonempty) :
    (trivMap S a P).app v ≫ (untrivMap S a hgen P).app v = 𝟙 _ := by
  unfold untrivMap trivMap
  dsimp only
  rw [dif_pos hv]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact (LinearEquiv.ofBijective (valueCoeff S a P.val v)
    (valueCoeff_bijective S a hgen P.val v hv)).symm_apply_apply m

theorem untrivMap_trivMap (P : FlatRefines S a) (v : ↥P.val.val.parts) (hv : v.val.Nonempty) :
    (untrivMap S a hgen P).app v ≫ (trivMap S a P).app v = 𝟙 _ := by
  unfold untrivMap trivMap
  dsimp only
  rw [dif_pos hv]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  exact (LinearEquiv.ofBijective (valueCoeff S a P.val v)
    (valueCoeff_bijective S a hgen P.val v hv)).apply_symm_apply m

def trivIso (P : FlatRefines S a) :
    transportComplex ℚ (S.B.transport P.val) ≅
      transportComplex ℚ ((unitAdaptation ℚ X).transport (constRef P.val.val)) where
  hom := transportChainMap ℚ (trivMap S a P)
  inv := transportChainMap ℚ (untrivMap S a hgen P)
  hom_inv_id := by
    let w : TransportMap (NerveArrow.identity P.val.val) (S.B.transport P.val)
        (S.B.transport P.val) :=
      { app := fun _ => 𝟙 _
        naturality := fun v w g _ => (Category.comp_id _).trans (Category.id_comp _).symm }
    have e1 : transportChainMap ℚ w = 𝟙 _ := transportChainMap_id_of_identity ℚ w (fun _ => rfl)
    refine Eq.trans (Eq.symm (transportChainMap_comp ℚ _ _ w (fun _ _ => rfl) (fun x hx => ?_))) e1
    rw [eqToHom_refl, Category.comp_id]
    exact (trivMap_untrivMap S a hgen P x hx).symm
  inv_hom_id := by
    let w : TransportMap (NerveArrow.identity P.val.val)
        ((unitAdaptation ℚ X).transport (constRef P.val.val))
        ((unitAdaptation ℚ X).transport (constRef P.val.val)) :=
      { app := fun _ => 𝟙 _
        naturality := fun v w g _ => (Category.comp_id _).trans (Category.id_comp _).symm }
    have e1 : transportChainMap ℚ w = 𝟙 _ := transportChainMap_id_of_identity ℚ w (fun _ => rfl)
    refine Eq.trans (Eq.symm (transportChainMap_comp ℚ _ _ w (fun _ _ => rfl) (fun x hx => ?_))) e1
    rw [eqToHom_refl, Category.comp_id]
    exact (untrivMap_trivMap S a hgen P x hx).symm

/-- On a flat refinement the local system is the constant nerve complex. -/
def levelIso (P : FlatRefines S a) :
    transportComplex ℚ (S.B.transport P.val) ≅ nerveComplex ℚ P.val.val :=
  trivIso S a hgen P ≪≫
    @asIso _ _ _ _ (constantChainMap ℚ (constRef P.val.val)) (constantChainMap_isIso _)

theorem levelIso_hom (P : FlatRefines S a) :
    (levelIso S a hgen P).hom =
      transportChainMap ℚ (trivMap S a P) ≫ constantChainMap ℚ (constRef P.val.val) := rfl

/-- The local system over the flat refinements. -/
abbrev localFlat : InverseComplex ℚ (FlatRefines S a) :=
  (localNerveSystem ℚ S.B).reindex (flatIncl S a)

/-- The constant system over the flat refinements. -/
abbrev nerveFlat : InverseComplex ℚ (FlatRefines S a) :=
  (nerveSystem ℚ X).reindex (flatForget S a)

def levelHom : InverseComplex.Hom (localFlat S a) (nerveFlat S a) where
  app P := (levelIso S a hgen P).hom
  comm {V W} h := by
    have hVW : V.val.val ≤ W.val.val := h
    change transportChainMap ℚ (S.B.step (show V.val ≤ W.val from h)) ≫
        (transportChainMap ℚ (trivMap S a V) ≫ constantChainMap ℚ (constRef V.val.val)) =
      (transportChainMap ℚ (trivMap S a W) ≫ constantChainMap ℚ (constRef W.val.val)) ≫
        nerveChainMap ℚ (NerveArrow.refine hVW)
    have sq : transportChainMap ℚ (S.B.step (show V.val ≤ W.val from h)) ≫
          transportChainMap ℚ (trivMap S a V) =
        transportChainMap ℚ (trivMap S a W) ≫
          transportChainMap ℚ (constArrow (NerveArrow.refine hVW)) := by
      refine ChangeTrivializationFix.chain_square ℚ _ _ _ _ (fun x hx => ?_)
      rw [S.B.step_app _ x hx]
      obtain ⟨z, hz⟩ := hx
      have hz' : z ∈ (Pieces.coarseOf hVW x).val := Pieces.subset_coarseOf hVW x hz
      change _ ≫ ModuleCat.ofHom (valueCoeff S a V.val (Pieces.coarseOf hVW x)) =
        ModuleCat.ofHom (valueCoeff S a W.val x) ≫ 𝟙 (ModuleCat.of ℚ ℚ)
      rw [Category.comp_id, valueCoeff_eq W.property x z (subset_closure hz),
        valueCoeff_eq V.property (Pieces.coarseOf hVW x) z (subset_closure hz')]
      have ek : S.B.key W.val x = S.B.key V.val (Pieces.coarseOf hVW x) :=
        S.B.key_refine (show V.val ≤ W.val from h) x ⟨z, hz⟩
      rw [coeffAt_congr S a ek z _ (S.B.incl V.val _ (subset_closure hz'))]
      rfl
    rw [← Category.assoc, sq, Category.assoc, constArrow_comm, Category.assoc]

def levelInv : InverseComplex.Hom (nerveFlat S a) (localFlat S a) where
  app P := (levelIso S a hgen P).inv
  comm {V W} h := by
    have c := (levelHom S a hgen).comm h
    change (localFlat S a).step h ≫ (levelIso S a hgen V).hom =
      (levelIso S a hgen W).hom ≫ (nerveFlat S a).step h at c
    change (nerveFlat S a).step h ≫ (levelIso S a hgen V).inv =
      (levelIso S a hgen W).inv ≫ (localFlat S a).step h
    rw [Iso.eq_inv_comp, ← Category.assoc, ← c, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem levelMap_isIso : IsIso (derivedLimitMap (levelHom S a hgen)) := by
  have h1 : (levelHom S a hgen).comp (levelInv S a hgen) = InverseComplex.Hom.id _ := by
    apply InverseComplex.Hom.ext
    funext P
    exact (levelIso S a hgen P).hom_inv_id
  have h2 : (levelInv S a hgen).comp (levelHom S a hgen) = InverseComplex.Hom.id _ := by
    apply InverseComplex.Hom.ext
    funext P
    exact (levelIso S a hgen P).inv_hom_id
  exact ⟨derivedLimitMap (levelInv S a hgen),
    by rw [← derivedLimitMap_comp, h1, derivedLimitMap_id],
    by rw [← derivedLimitMap_comp, h2, derivedLimitMap_id]⟩

/-! ## The comparison -/

/-- The local Steenrod complex, read over the flat refinements. -/
def localToFlat : localSteenrod ℚ S.B ⟶ derivedLimit (nerveFlat S a) :=
  limitRestriction (localNerveSystem ℚ S.B) (flatIncl S a) ≫ derivedLimitMap (levelHom S a hgen)

/-- The constant Steenrod complex, restricted to the flat refinements. -/
def constToFlat : derivedLimit (nerveSystem ℚ X) ⟶ derivedLimit (nerveFlat S a) :=
  limitRestriction (nerveSystem ℚ X) (flatForget S a)

theorem localToFlat_quasiIso : QuasiIso (localToFlat S a hgen) := by
  haveI := levelMap_isIso S a hgen
  haveI : QuasiIso (limitRestriction (localNerveSystem ℚ S.B) (flatIncl S a)) :=
    ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.proved ℚ S.B.Refines (FlatRefines S a)
      S.B.directed (flat_directed S a) _ (flatIncl_cofinal S a) _
  unfold localToFlat localSteenrod
  infer_instance

theorem constToFlat_quasiIso : QuasiIso (constToFlat S a) :=
  ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.proved ℚ (Pieces X) (FlatRefines S a)
    pieces_directed (flat_directed S a) _ (flatForget_cofinal S a) _

theorem localToFlat_isIso (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap (localToFlat S a hgen) i) := by
  haveI := localToFlat_quasiIso S a hgen
  infer_instance

theorem constToFlat_isIso (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap (constToFlat S a) i) := by
  haveI := constToFlat_quasiIso S a
  infer_instance

/-- **The comparison** of the local Steenrod theory of `Hom(F, ℚ)`, trivialized by the generator,
with the constant-coefficient Steenrod theory. -/
def kappaIso (k : ℤ) : (localSteenrod ℚ S.B).homology (-k) ≅ SteenrodH ℚ X k :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (localToFlat S a hgen) (-k))
      (localToFlat_isIso S a hgen (-k)) ≪≫
    (@asIso _ _ _ _ (HomologicalComplex.homologyMap (constToFlat S a) (-k))
      (constToFlat_isIso S a (-k))).symm

theorem kappaIso_hom_comp (k : ℤ) :
    (kappaIso S a hgen k).hom ≫ HomologicalComplex.homologyMap (constToFlat S a) (-k) =
      HomologicalComplex.homologyMap (localToFlat S a hgen) (-k) := by
  haveI := constToFlat_isIso S a (-k)
  change (HomologicalComplex.homologyMap (localToFlat S a hgen) (-k) ≫
    inv (HomologicalComplex.homologyMap (constToFlat S a) (-k))) ≫
    HomologicalComplex.homologyMap (constToFlat S a) (-k) = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
end
