import ImplicitAtlas.Specs.Full.VA.RegularPointCount
import ImplicitAtlas.Specs.Full.VA.GlobalObstructionPush
import ImplicitAtlas.Impl.Full.HA.StandardShuffleRegression
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Union

/-!
# Point count for a closed, everywhere regular atlas of dimension zero

Pardon, arXiv:1309.2370v6, Lemma 5.2.6 in virtual dimension zero.

The zeroth virtual cohomology of the whole space is carried by the vertex `∅`
(Proposition 4.3.3), and the vertex is computed by the slice `X_∅^reg × E_A`
(Lemma 4.3.2).  Here `X_∅^reg` is a finite discrete space, so the slice class is
the sum of its parts over the points.  The local value at a point identifies the
part over that point with `r x` times the fundamental class of `E_A`, and the
obstruction projection forgets the point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct Classical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.VA.RegularPointCount

/-! ## Elementwise homology -/

section Elem

variable {R : Type} [CommRing R] {κ : Type} {c : ComplexShape κ}
  {K L M : HomologicalComplex (ModuleCat.{0} R) c}

theorem map_class (f : K ⟶ L) (n : κ) (a : K.cycles n) :
    (HomologicalComplex.homologyMap f n).hom ((K.homologyπ n).hom a) =
      (L.homologyπ n).hom ((HomologicalComplex.cyclesMap f n).hom a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f n) a

theorem iCycles_map (f : K ⟶ L) (n : κ) (a : K.cycles n) :
    (L.iCycles n).hom ((HomologicalComplex.cyclesMap f n).hom a) =
      (f.f n).hom ((K.iCycles n).hom a) :=
  ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f n) a

theorem cycles_ext {n : κ} {a b : K.cycles n}
    (h : (K.iCycles n).hom a = (K.iCycles n).hom b) : a = b :=
  (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance h

theorem class_surj (n : κ) : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem map_comp_apply (f : K ⟶ L) (g : L ⟶ M) (n : κ) (x : K.homology n) :
    (HomologicalComplex.homologyMap g n).hom ((HomologicalComplex.homologyMap f n).hom x) =
      (HomologicalComplex.homologyMap (f ≫ g) n).hom x := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

end Elem

/-! ## Degree casts -/

section Casts

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]

theorem heq_degCast (z : Z) {m n : ℕ} (e : m = n) (a : HA.pointH R z m) :
    HEq (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.degCast R z e a) a := by
  subst e
  exact HEq.rfl

theorem heq_relCast {M N : ModuleCat.{0} R} (e : M = N) (x : M) : HEq (HA.relCast R e x) x := by
  subst e
  exact HEq.rfl

theorem heq_XIso {κ : Type} {c : ComplexShape κ} (K : HomologicalComplex (ModuleCat.{0} R) c)
    {m n : κ} (e : m = n) (x : K.X m) : HEq ((K.XIsoOfEq e).hom x) x := by
  subst e
  exact HEq.rfl

theorem heq_class {C D : Set Z} (e : C = D) {n m : ℕ} (hnm : n = m)
    (a : (HA.singularPair R C).cycles n) (b : (HA.singularPair R D).cycles m)
    (h : HEq (((HA.singularPair R C).iCycles n).hom a) (((HA.singularPair R D).iCycles m).hom b)) :
    HEq (((HA.singularPair R C).homologyπ n).hom a) (((HA.singularPair R D).homologyπ m).hom b) := by
  subst e
  subst hnm
  rw [cycles_ext (eq_of_heq h)]

theorem heq_pairMap {Y : Type} [TopologicalSpace Y] (B : Set Y) {C D : Set Z} (e : C = D)
    (f : C(Y, Z)) (hC : Set.MapsTo f B C) (hD : Set.MapsTo f B D) (m : ℕ)
    (x : (HA.singularPair R B).X m) :
    HEq (((HA.pairMap R B C f hC).f m).hom x) (((HA.pairMap R B D f hD).f m).hom x) := by
  subst e
  exact HEq.rfl

end Casts

/-! ## Simplices -/

section Simplices

variable (R : Type) [CommRing R] {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem sf_single (f : C(Y, Z)) (n : ℕ) (σ : C(HA.stdSimplex n, Y)) (r : R) :
    (((HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of Z) f).f n).hom
        (Finsupp.single σ r : HA.singularChain R Y n) =
      (Finsupp.single (f.comp σ) r : HA.singularChain R Z n) := by
  unfold HA.singularFunctor
  show Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem proj_single (B : Set Y) (C : Set Z) (f : C(Y, Z)) (hf : Set.MapsTo f B C) (n : ℕ)
    (σ : C(HA.stdSimplex n, Y)) (r : R) :
    ((HA.pairMap R B C f hf).f n).hom
        (((HA.singularPairProj R B).f n).hom (Finsupp.single σ r : HA.singularChain R Y n)) =
      ((HA.singularPairProj R C).f n).hom
        (Finsupp.single (f.comp σ) r : HA.singularChain R Z n) := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f n) (HA.pairMap_proj R B C f hf))
    (Finsupp.single σ r : HA.singularChain R Y n)
  simp only [HomologicalComplex.comp_f] at h
  exact h.trans (congrArg (((HA.singularPairProj R C).f n).hom) (sf_single R f n σ r))

theorem chain_ext {n : ℕ} {M : Type} [AddCommGroup M] [Module R M]
    (f g : HA.singularChain R Y n →ₗ[R] M)
    (h : ∀ (σ : C(HA.stdSimplex n, Y)) (r : R), f (Finsupp.single σ r) = g (Finsupp.single σ r)) :
    f = g := by
  apply LinearMap.ext
  intro x
  change (C(HA.stdSimplex n, Y) →₀ R) at x
  induction x using Finsupp.induction_linear with
  | h0 => exact (map_zero f).trans (map_zero g).symm
  | hadd a b ha hb => exact (map_add f a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g a b).symm)
  | hsingle σ r => exact h σ r

end Simplices

/-! ## The part of a chain of `Y × V` over a point of a discrete `Y` -/

section Fibre

variable (R : Type) [CommRing R] {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V]

/-- The simplex lies over `y`. -/
def LiesOver (y : Y) {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj (TopCat.of (Y × V))).obj n) : Prop :=
  ∀ u : SimplexCategory.toTop.obj n.unop,
    ((show C(SimplexCategory.toTop.obj n.unop, Y × V) from σ) u).1 = y

theorem over_map [DiscreteTopology Y] (y : Y) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (σ : (TopCat.toSSet.obj (TopCat.of (Y × V))).obj n) :
    LiesOver y ((TopCat.toSSet.obj (TopCat.of (Y × V))).map f σ) ↔ LiesOver y σ := by
  constructor
  · intro h u
    have hpre : PreconnectedSpace (SimplexCategory.toTop.obj n.unop) :=
      ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.preconnected_simplex
        n.unop.len
    let u0 : SimplexCategory.toTop.obj m.unop :=
      ImplicitAtlas.Full.HA.StandardShuffleRegression.vtx m.unop.len 0
    have h0 := h u0
    refine Eq.trans ?_ h0
    exact hpre.constant (continuous_fst.comp
      (show C(SimplexCategory.toTop.obj n.unop, Y × V) from σ).continuous)
  · intro h u
    exact h _

def fibreNat [DiscreteTopology Y] (y : Y) :
    ((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj
        (TopCat.toSSet.obj (TopCat.of (Y × V))) ⟶
      ((SimplicialObject.whiskering _ _).obj (ModuleCat.free R)).obj
        (TopCat.toSSet.obj (TopCat.of V)) where
  app n := ModuleCat.ofHom (Finsupp.linearCombination R
    (fun σ : (TopCat.toSSet.obj (TopCat.of (Y × V))).obj n =>
      if LiesOver y σ then
        Finsupp.single ((TopCat.toSSet.map (X := TopCat.of (Y × V)) (Y := TopCat.of V)
          (⟨Prod.snd, continuous_snd⟩ : C(Y × V, V))).app n σ) (1 : R)
      else 0))
  naturality n m f := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun σ r => ?_
    let S := TopCat.toSSet.obj (TopCat.of (Y × V))
    let T := TopCat.toSSet.obj (TopCat.of V)
    let p : S ⟶ T := TopCat.toSSet.map (X := TopCat.of (Y × V)) (Y := TopCat.of V)
      (⟨Prod.snd, continuous_snd⟩ : C(Y × V, V))
    change Finsupp.linearCombination R (fun τ : S.obj m =>
        if LiesOver y τ then Finsupp.single (p.app m τ) (1 : R) else 0)
          (Finsupp.lmapDomain R R (S.map f) (Finsupp.single σ r)) =
      Finsupp.lmapDomain R R (T.map f) (Finsupp.linearCombination R (fun τ : S.obj n =>
        if LiesOver y τ then Finsupp.single (p.app n τ) (1 : R) else 0) (Finsupp.single σ r))
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul]
    refine congrArg (fun z => r • z) ?_
    have hp : p.app m (S.map f σ) = T.map f (p.app n σ) :=
      ConcreteCategory.congr_hom (p.naturality f) σ
    by_cases h : LiesOver y σ
    · rw [if_pos ((over_map y f σ).2 h), if_pos h, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, hp]
    · rw [if_neg (fun h' => h ((over_map y f σ).1 h')), if_neg h, map_zero]

/-- Keep the simplices over `y` and forget the point. -/
def fibreQ [DiscreteTopology Y] (y : Y) :
    (HA.singularFunctor R).obj (TopCat.of (Y × V)) ⟶ (HA.singularFunctor R).obj (TopCat.of V) :=
  (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map (fibreNat R y)

/-- `v ↦ (y, v)`. -/
def insC (y : Y) : C(V, Y × V) := ⟨fun v => (y, v), by fun_prop⟩

def sndC : C(Y × V, V) := ⟨Prod.snd, continuous_snd⟩

theorem fibreQ_single_pos [DiscreteTopology Y] (y : Y) (n : ℕ) (σ : C(HA.stdSimplex n, Y × V))
    (r : R) (h : ∀ u, (σ u).1 = y) :
    ((fibreQ R (V := V) y).f n).hom (Finsupp.single σ r : HA.singularChain R (Y × V) n) =
      (Finsupp.single (sndC.comp σ) r : HA.singularChain R V n) := by
  change Finsupp.linearCombination R
    (fun τ : (TopCat.toSSet.obj (TopCat.of (Y × V))).obj (op (SimplexCategory.mk n)) =>
      if LiesOver y τ then
        Finsupp.single ((TopCat.toSSet.map (X := TopCat.of (Y × V)) (Y := TopCat.of V)
          (⟨Prod.snd, continuous_snd⟩ : C(Y × V, V))).app (op (SimplexCategory.mk n)) τ) (1 : R)
      else 0) (Finsupp.single σ r) = _
  rw [Finsupp.linearCombination_single]
  rw [if_pos (show LiesOver y (n := op (SimplexCategory.mk n)) σ from h),
    Finsupp.smul_single_one]
  rfl

theorem fibreQ_single_neg [DiscreteTopology Y] (y : Y) (n : ℕ) (σ : C(HA.stdSimplex n, Y × V))
    (r : R) (h : ¬ ∀ u, (σ u).1 = y) :
    ((fibreQ R (V := V) y).f n).hom (Finsupp.single σ r : HA.singularChain R (Y × V) n) = 0 := by
  change Finsupp.linearCombination R
    (fun τ : (TopCat.toSSet.obj (TopCat.of (Y × V))).obj (op (SimplexCategory.mk n)) =>
      if LiesOver y τ then
        Finsupp.single ((TopCat.toSSet.map (X := TopCat.of (Y × V)) (Y := TopCat.of V)
          (⟨Prod.snd, continuous_snd⟩ : C(Y × V, V))).app (op (SimplexCategory.mk n)) τ) (1 : R)
      else 0) (Finsupp.single σ r) = _
  rw [Finsupp.linearCombination_single]
  rw [if_neg (show ¬ LiesOver y (n := op (SimplexCategory.mk n)) σ from h), smul_zero]

theorem insC_mapsTo (y : Y) (v0 : V) : Set.MapsTo (insC y) ({v0}ᶜ : Set V) {(y, v0)}ᶜ :=
  fun _ h e => h (congrArg Prod.snd e)

/-- The part over `y`, on chains relative to the complement of `(y, v0)`. -/
def fibreRel [DiscreteTopology Y] (y : Y) (v0 : V) :
    HA.singularPair R ({(y, v0)}ᶜ : Set (Y × V)) ⟶ HA.singularPair R ({v0}ᶜ : Set V) :=
  cokernel.desc (HA.subspaceChain R ({(y, v0)}ᶜ : Set (Y × V)))
    (fibreQ R y ≫ HA.singularPairProj R ({v0}ᶜ : Set V)) (by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext ?_
      refine chain_ext R (Y := ↥({(y, v0)}ᶜ : Set (Y × V))) _ _ fun ρ r => ?_
      change ((HA.singularPairProj R ({v0}ᶜ : Set V)).f n).hom (((fibreQ R y).f n).hom
        (((HA.subspaceChain R ({(y, v0)}ᶜ : Set (Y × V))).f n).hom (Finsupp.single ρ r))) = 0
      erw [HA.subspaceChain_apply_single]
      rcases Classical.em (∀ u, (ρ u).1.1 = y) with h | h
      · erw [fibreQ_single_pos R y n
          ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥({(y, v0)}ᶜ : Set (Y × V)), Y × V)).comp ρ) r h]
        refine HA.singularPairProj_single_of_mem R ({v0}ᶜ : Set V) n _ (fun u => ?_) r
        intro hu
        exact (ρ u).2 (Prod.ext (h u) hu)
      · erw [fibreQ_single_neg R y n
          ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥({(y, v0)}ᶜ : Set (Y × V)), Y × V)).comp ρ) r h]
        exact map_zero _)

theorem proj_fibreRel [DiscreteTopology Y] (y : Y) (v0 : V) :
    HA.singularPairProj R ({(y, v0)}ᶜ : Set (Y × V)) ≫ fibreRel R y v0 =
      fibreQ R y ≫ HA.singularPairProj R ({v0}ᶜ : Set V) :=
  cokernel.π_desc _ _ _

theorem ins_fibreQ [DiscreteTopology Y] (y : Y) :
    (HA.singularFunctor R).map (X := TopCat.of V) (Y := TopCat.of (Y × V)) (insC y) ≫
      fibreQ R y = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext ?_
  refine chain_ext R (Y := V) _ _ fun σ r => ?_
  change ((fibreQ R y).f n).hom ((((HA.singularFunctor R).map (X := TopCat.of V)
    (Y := TopCat.of (Y × V)) (insC y)).f n).hom (Finsupp.single σ r)) = Finsupp.single σ r
  erw [sf_single]
  erw [fibreQ_single_pos R y n ((insC y).comp σ) r (fun u => rfl)]
  rfl

theorem ins_fibreRel [DiscreteTopology Y] (y : Y) (v0 : V) :
    HA.pairMap R ({v0}ᶜ : Set V) ({(y, v0)}ᶜ : Set (Y × V)) (insC y) (insC_mapsTo y v0) ≫
      fibreRel R y v0 = 𝟙 _ := by
  rw [← cancel_epi (HA.singularPairProj R ({v0}ᶜ : Set V)), ← Category.assoc, HA.pairMap_proj,
    Category.assoc, proj_fibreRel, ← Category.assoc, ins_fibreQ, Category.id_comp,
    Category.comp_id]

theorem sum_fibreQ [DiscreteTopology Y] [Fintype Y] :
    (HA.singularFunctor R).map (X := TopCat.of (Y × V)) (Y := TopCat.of V) sndC =
      ∑ y : Y, fibreQ R y := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext ?_
  refine chain_ext R (Y := Y × V) _ _ fun σ r => ?_
  have hsum : ((∑ y : Y, fibreQ R (V := V) y).f n).hom (Finsupp.single σ r) =
      ∑ y : Y, ((fibreQ R (V := V) y).f n).hom (Finsupp.single σ r) := by
    have h1 : (∑ y : Y, fibreQ R (V := V) y).f n = ∑ y : Y, (fibreQ R (V := V) y).f n :=
      map_sum (HomologicalComplex.Hom.fAddMonoidHom n) _ _
    rw [h1, ModuleCat.hom_sum]
    exact LinearMap.sum_apply _ _ _
  refine Eq.trans ?_ hsum.symm
  erw [sf_single]
  have hpre : PreconnectedSpace (HA.stdSimplex n) := inferInstance
  let u0 : HA.stdSimplex n := ImplicitAtlas.Full.HA.StandardShuffleRegression.vtx n 0
  have hc : ∀ u, (σ u).1 = (σ u0).1 := fun u =>
    hpre.constant (continuous_fst.comp σ.continuous)
  rw [Finset.sum_eq_single (σ u0).1]
  · erw [fibreQ_single_pos R (σ u0).1 n σ r hc]
  · intro y _ hy
    exact fibreQ_single_neg R y n σ r (fun h => hy ((h u0).symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_fibreRel [DiscreteTopology Y] [Fintype Y] (v0 : V) (S : Set (Y × V))
    (hS : ∀ y, (y, v0) ∈ S) (hsnd : Set.MapsTo (sndC : C(Y × V, V)) Sᶜ ({v0}ᶜ : Set V)) :
    HA.pairMap R Sᶜ ({v0}ᶜ : Set V) sndC hsnd =
      ∑ y : Y, toPoint (R := R) S (y, v0) (hS y) ≫ fibreRel R y v0 := by
  have e : ∀ y : Y, HA.singularPairProj R Sᶜ ≫ (toPoint (R := R) S (y, v0) (hS y) ≫
      fibreRel R y v0) = fibreQ R y ≫ HA.singularPairProj R ({v0}ᶜ : Set V) := by
    intro y
    unfold toPoint
    rw [← Category.assoc, HA.pairMap_proj, Category.assoc, proj_fibreRel]
    have hid : (HA.singularFunctor R).map (X := TopCat.of (Y × V)) (Y := TopCat.of (Y × V))
        (ContinuousMap.id (Y × V)) = 𝟙 _ :=
      (HA.singularFunctor R).map_id (TopCat.of (Y × V))
    rw [hid, Category.id_comp]
  rw [← cancel_epi (HA.singularPairProj R Sᶜ), HA.pairMap_proj, Preadditive.comp_sum]
  simp only [e]
  rw [← Preadditive.sum_comp, ← sum_fibreQ]

/-- The pushforward to the second factor is the sum of the parts over the points. -/
theorem snd_class [DiscreteTopology Y] [Fintype Y] (v0 : V) (S : Set (Y × V))
    (hS : ∀ y, (y, v0) ∈ S) (hsnd : Set.MapsTo (sndC : C(Y × V, V)) Sᶜ ({v0}ᶜ : Set V)) (n : ℕ)
    (a : (HA.singularPair R Sᶜ).homology n) :
    (HomologicalComplex.homologyMap (HA.pairMap R Sᶜ ({v0}ᶜ : Set V) sndC hsnd) n).hom a =
      ∑ y : Y, (HomologicalComplex.homologyMap (fibreRel R y v0) n).hom
        ((HomologicalComplex.homologyMap (toPoint (R := R) S (y, v0) (hS y)) n).hom a) := by
  have h1 : HomologicalComplex.homologyMap (HA.pairMap R Sᶜ ({v0}ᶜ : Set V) sndC hsnd) n =
      ∑ y : Y, HomologicalComplex.homologyMap
        (toPoint (R := R) S (y, v0) (hS y) ≫ fibreRel R y v0) n := by
    rw [sum_fibreRel R v0 S hS hsnd]
    exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map_sum
      _ _
  rw [h1, ModuleCat.hom_sum]
  refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [map_comp_apply]

end Fibre

/-! ## A point class is a left unit -/

section Unit

variable (R : Type) [CommRing R] {M V : Type} [TopologicalSpace M] [TopologicalSpace V]

/-- The vertical lattice path. -/
def vert (n : ℕ) : HA.LatticePath 0 n where
  pos k := (0, ⟨k.val, by have := k.isLt; omega⟩)
  start := rfl
  stop := Prod.ext rfl (Fin.ext (by simp [Fin.last]))
  step _ := Or.inr ⟨rfl, rfl⟩

private theorem rank {p q : ℕ} (π : HA.LatticePath p q) (k : Fin (p + q + 1)) :
    (π.pos k).1.val + (π.pos k).2.val = k.val := by
  have key : ∀ (m : ℕ) (k : Fin (p + q + 1)), k.val = m → (π.pos k).1.val + (π.pos k).2.val = m := by
    intro m
    induction m with
    | zero =>
        intro k hk
        have hk0 : k = 0 := Fin.ext (by simpa using hk)
        rw [hk0]
        simp [π.start]
    | succ m ih =>
        intro k hk
        have hlt : m < p + q := by
          have := k.isLt
          omega
        have hk' : k = (Fin.succ ⟨m, hlt⟩ : Fin (p + q + 1)) := Fin.ext hk
        rw [hk']
        obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := π.step ⟨m, hlt⟩
        · have h := ih (Fin.castSucc ⟨m, hlt⟩) rfl
          rw [h1, h2]
          omega
        · have h := ih (Fin.castSucc ⟨m, hlt⟩) rfl
          rw [h1, h2]
          omega
  exact key k.val k rfl

instance uniqueVert (n : ℕ) : Unique (HA.LatticePath 0 n) where
  default := vert n
  uniq π := by
    have h : π.pos = (vert n).pos := by
      funext k
      refine Prod.ext (Fin.ext (by
        have h3 := (π.pos k).1.isLt
        have h4 := ((vert n).pos k).1.isLt
        omega)) (Fin.ext ?_)
      have h1 := rank π k
      have h2 : (π.pos k).1.val = 0 := by
        have := (π.pos k).1.isLt
        omega
      change (π.pos k).2.val = k.val
      omega
    show π = vert n
    cases π
    unfold vert
    congr

def castS {m n : ℕ} (e : m = n) : C(HA.stdSimplex m, HA.stdSimplex n) := by
  subst e
  exact ContinuousMap.id _

theorem castS_val {m n : ℕ} (e : m = n) (u : HA.stdSimplex m) (j : Fin (n + 1)) :
    (castS e u).val j = u.val (Fin.cast (by change n + 1 = m + 1; omega) j) := by
  subst e
  rfl

theorem shuffle_vert (n : ℕ) (y : M) (σ : C(HA.stdSimplex n, V)) :
    HA.shuffleSimplex (vert n) (ContinuousMap.const (HA.stdSimplex 0) y) σ =
      ((insC y).comp σ).comp (castS (Nat.zero_add n)) := by
  refine ContinuousMap.ext fun u => Prod.ext rfl (congrArg σ (Subtype.ext
    (funext fun (j : Fin (n + 1)) => ?_)))
  rw [castS_val]
  have e0 : n + 1 = 0 + n + 1 := by omega
  show (∑ k : Fin (0 + n + 1), u.val k * (if ((vert n).pos k).2 = j then 1 else 0)) =
    u.val (Fin.cast e0 j)
  rw [Finset.sum_eq_single (Fin.cast e0 j)]
  · rw [if_pos (show ((vert n).pos (Fin.cast e0 j)).2 = j from Fin.ext rfl), mul_one]
  · intro k _ hk
    rw [if_neg (fun h => hk (Fin.ext (by
      have := congrArg Fin.val h
      simpa [vert] using this))), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem proj_castS (C : Set M) {m n : ℕ} (e : m = n) (g : C(HA.stdSimplex n, M)) (r : R) :
    ((HA.singularPairProj R C).f m).hom
        (Finsupp.single (g.comp (castS e)) r : HA.singularChain R M m) =
      ((HA.singularPair R C).XIsoOfEq e.symm).hom
        (((HA.singularPairProj R C).f n).hom (Finsupp.single g r : HA.singularChain R M n)) := by
  subst e
  rfl

/-- Shuffling with the constant `0`-simplex on the left is the insertion. -/
theorem leftShuffle (A : Set M) (B : Set V) (n : ℕ) (y : M)
    (h : Set.MapsTo (insC y) B (HA.relativeShuffleSet A B)) (c : (HA.singularPair R B).X n) :
    HA.relativeShuffle R A B 0 n
        (((HA.singularPairProj R A).f 0).hom
          (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) y) 1 : HA.singularChain R M 0)) c =
      ((HA.singularPair R (HA.relativeShuffleSet A B)).XIsoOfEq (Nat.zero_add n).symm).hom
        (((HA.pairMap R B (HA.relativeShuffleSet A B) (insC y) h).f n).hom c) := by
  obtain ⟨w, rfl⟩ := HA.singularPairProj_surjective R B n c
  change (C(HA.stdSimplex n, V) →₀ R) at w
  induction w using Finsupp.induction_linear with
  | h0 =>
    have h0 : ((HA.singularPairProj R B).f n).hom' (0 : C(HA.stdSimplex n, V) →₀ R) = 0 :=
      map_zero _
    rw [h0]
    simp only [map_zero]
  | hadd a b ha hb =>
    have h0 : ((HA.singularPairProj R B).f n).hom' (a + b : C(HA.stdSimplex n, V) →₀ R) =
        ((HA.singularPairProj R B).f n).hom' (a : C(HA.stdSimplex n, V) →₀ R) +
          ((HA.singularPairProj R B).f n).hom' (b : C(HA.stdSimplex n, V) →₀ R) := map_add _ _ _
    rw [h0]
    simp only [map_add, ha, hb]
  | hsingle σ r =>
    erw [HA.relativeShuffle_apply_single, proj_single]
    rw [Fintype.sum_unique]
    have hd : (default : HA.LatticePath 0 n) = vert n := rfl
    have inv : (vert n).invCount = 0 := by simp [HA.LatticePath.invCount, vert]
    rw [hd, inv, shuffle_vert]
    simp only [Nat.zero_mul, Nat.add_zero, pow_zero, mul_one, one_mul]
    exact proj_castS R _ (Nat.zero_add n) _ r

/-- A point class in degree zero is a left unit for the point cross product. -/
theorem leftUnit (u : HA.RelativeShuffleLeibniz R) (y : M) (v0 : V) (p n : ℕ) (hp : p = 0)
    (z : (HA.singularPair R ({y}ᶜ : Set M)).cycles p)
    (hz : ((HA.singularPair R ({y}ᶜ : Set M)).iCycles p).hom z =
      ((HA.singularPairProj R ({y}ᶜ : Set M)).f p).hom
        (Finsupp.single (ContinuousMap.const (HA.stdSimplex p) y) (1 : R) :
          HA.singularChain R M p))
    (b : (HA.singularPair R ({v0}ᶜ : Set V)).cycles n) :
    HEq (HA.pointCross R u y v0 p n
        (((HA.singularPair R ({y}ᶜ : Set M)).homologyπ p).hom z ⊗ₜ[R]
          ((HA.singularPair R ({v0}ᶜ : Set V)).homologyπ n).hom b))
      ((HomologicalComplex.homologyMap
          (HA.pairMap R ({v0}ᶜ : Set V) ({(y, v0)}ᶜ : Set (M × V)) (insC y) (insC_mapsTo y v0))
          n).hom (((HA.singularPair R ({v0}ᶜ : Set V)).homologyπ n).hom b)) := by
  subst hp
  have hi : Set.MapsTo (insC y) ({v0}ᶜ : Set V)
      (HA.relativeShuffleSet ({y}ᶜ : Set M) ({v0}ᶜ : Set V)) := by
    rw [HA.pointShuffleSet]
    exact insC_mapsTo y v0
  rw [HA.pointCross_rep, map_class]
  refine (heq_relCast _ _).trans ?_
  refine heq_class (HA.pointShuffleSet y v0) (Nat.zero_add n) _ _ ?_
  rw [HA.LocalProduct.shuffleCycle_rep, iCycles_map, hz]
  erw [leftShuffle R _ _ n y hi]
  exact (heq_XIso _ _ _).trans (heq_pairMap _ (HA.pointShuffleSet y v0) _ _ _ _ _)

end Unit

/-! ## The obstruction coordinates -/

section Kappa

variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)

/-- `E_{A ∖ ∅} ≅ E_A`. -/
def kappa : GA.E L (Finset.univ \ ∅) ≃ₜ GA.E L Finset.univ where
  toFun v a := v ⟨a.val, Finset.mem_sdiff.2 ⟨a.property, Finset.not_mem_empty _⟩⟩
  invFun w b := w ⟨b.val, Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

end Kappa

/-! ## The vertex `∅` carries the zeroth cohomology of the whole space -/

section Vertex

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] (A : GA.Atlas X ι 0) (R : Type) [CommRing R]
  (h : GA.UnitsAt A.lab R)

theorem coeff_bij (O : GA.OrientationSystem X R) {B : Set X} (hB : B = ∅) (hsub : (∅ : Set X) ⊆ B)
    (S : Set X) :
    Function.Bijective (HA.aroundStalkMap (coeffInclusion O hsub) S).hom := by
  subst hB
  have e : coeffInclusion O hsub = 𝟙 (vanishingOpen O (∅ : Set X)).diagram := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => rfl
  rw [e, HA.aroundStalkMap_id]
  exact Function.bijective_id

theorem vertex_lift (hreg : A.charts.reg ∅ = Set.univ) (hbd : A.boundary = ∅)
    (hlo : GA.LocallyOrientable A) (u : GA.NormalProductLaws A R) (N : ℕ)
    (hN : (chainIndex (chainShift A)).f N = 0)
    (z : ((virtualRel A R h).obj (fullSupport X)).homology 0) :
    ∃ t : (twistedChains A R ∅ ∅ (fullSupport X)).homology N,
      (relVertexClass A R h ∅ (fullSupport X) N hN).hom t = z := by
  obtain ⟨O, e, he⟩ := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.existsOrientation_of_locallyOrientable
    ι X 0 A R hlo
  obtain ⟨hG, hex⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved X ι 0 A R h O hlo u e he
  obtain ⟨loc, glob, hzr, hglob, -, hvert⟩ := hG hlo he
  have hK : ∀ w ∈ (fullSupport X).1, w ∉ A.boundary := fun w _ => by
    rw [hbd]
    exact Set.not_mem_empty _
  have hreg' : A.regularImage ∅ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    exact ⟨A.base x, by rw [hreg]; trivial, (A.compatible.1 ∅ _ _).2 rfl⟩
  have hout : outsideFoot A ∅ ∅ = ∅ := by
    unfold outsideFoot
    rw [hreg', Set.inter_self, Set.compl_univ]
  have hsub : (∅ : Set X) ⊆ outsideFoot A ∅ ∅ := Set.empty_subset _
  have h1 := coeff_bij R O hout hsub (fullSupport X).1
  have φ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_data A R h
  have hincl := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.incl_bijective
    A R h φ (fullSupport X) hK
  set a := (HomologicalComplex.homologyMap ((virtualIncl A R h).app (fullSupport X)) 0).hom z
    with ha
  obtain ⟨m1, hm1⟩ := h1.2 (zerothMap glob (fullSupport X) a)
  obtain ⟨m, hm⟩ := (hzr ∅ ∅ (Finset.Subset.refl _) (fullSupport X)).2 m1
  have hVm : (HomologicalComplex.homologyMap
      (HA.vertexIncl (absDiagram A R h (fullSupport X)) ∅) 0).hom m = a := by
    refine (hglob.1 (fullSupport X)).1 ?_
    exact (hvert ∅ hsub (fullSupport X) m).trans ((congrArg _ hm).trans hm1)
  have hpartial : Function.Bijective (HomologicalComplex.homologyMap
      ((partialIncl A R ∅ ∅).app (fullSupport X)) 0).hom := by
    have hf : ∀ q, IsIso (((partialIncl A R ∅ ∅).app (fullSupport X)).f q) := by
      intro q
      rw [ConcreteCategory.isIso_iff_bijective]
      have hs := ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.boundaryK_subsingleton A R ∅ ∅
        (fullSupport X) hK (q + 1)
      have happ : ∀ c : ((partialRel A R ∅ ∅).obj (fullSupport X)).X q,
          (((partialIncl A R ∅ ∅).app (fullSupport X)).f q).hom c =
            ((0, c) : ((boundaryK A R ∅ ∅).obj (fullSupport X)).X (q + 1) ×
              ((partialRel A R ∅ ∅).obj (fullSupport X)).X q) :=
        fun c => HA.coneIncl_apply ((boundaryArrow A R ∅ ∅).app (fullSupport X)) q c
      constructor
      · intro a b hab
        exact congrArg (fun z : ((boundaryK A R ∅ ∅).obj (fullSupport X)).X (q + 1) ×
          ((partialRel A R ∅ ∅).obj (fullSupport X)).X q => z.2)
          (((happ a).symm.trans hab).trans (happ b))
      · intro w
        obtain ⟨x, y⟩ := (w : ((boundaryK A R ∅ ∅).obj (fullSupport X)).X (q + 1) ×
          ((partialRel A R ∅ ∅).obj (fullSupport X)).X q)
        refine ⟨y, (happ y).trans ?_⟩
        rw [hs.elim x 0]
    have h2 : IsIso ((partialIncl A R ∅ ∅).app (fullSupport X)) :=
      HomologicalComplex.Hom.isIso_of_components _
    have h3 : IsIso (HomologicalComplex.homologyMap
        ((partialIncl A R ∅ ∅).app (fullSupport X)) 0) := by
      change IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        ((partialIncl A R ∅ ∅).app (fullSupport X)))
      infer_instance
    exact ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap ((partialIncl A R ∅ ∅).app (fullSupport X)) 0)
  obtain ⟨m', hm'⟩ := hpartial.2 m
  have hz : (HomologicalComplex.homologyMap
      (HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅) 0).hom m' = z := by
    refine hincl.1 ?_
    have hnat : HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅ ≫
          (virtualIncl A R h).app (fullSupport X) =
        (partialIncl A R ∅ ∅).app (fullSupport X) ≫
          HA.vertexIncl (absDiagram A R h (fullSupport X)) ∅ :=
      (HA.vertexIncl_naturality (inclDiagramHom A R h (fullSupport X)) ∅).symm
    refine (map_comp_apply _ _ 0 m').trans ?_
    rw [hnat, ← map_comp_apply]
    exact (congrArg _ hm').trans (hVm.trans ha)
  refine ⟨((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso
    (chainIndex (chainShift A)) hN).hom m', ?_⟩
  unfold relVertexClass
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  have hid := Iso.hom_inv_id_apply
    ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN) m'
  exact (congrArg (fun w => (HomologicalComplex.homologyMap
    (HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅) 0).hom w) hid).trans hz

end Vertex

/-! ## The pushforward of a vertex class -/

section Push

theorem component_zero {R : Type} [CommRing R] {C D : ChainComplex (ModuleCat.{0} R) ℕ} (m : ℕ)
    (f : C ⟶ D) (h1 : (chainIndex (0 + (m : ℤ))).f m = 0) (h2 : (chainIndex (m : ℤ)).f m = 0)
    (x : C.X m) :
    (Offset.component 0 (m : ℤ) f 0).hom ((C.extendXIso (chainIndex (0 + (m : ℤ))) h1).inv.hom x) =
      (D.extendXIso (chainIndex (m : ℤ)) h2).inv.hom ((f.f m).hom x) := by
  have key : ∀ (k : ℕ), k = m → ∀ (p1 : (chainIndex (0 + (m : ℤ))).f k = 0 + 0)
      (p2 : (chainIndex (m : ℤ)).f k = 0),
      (D.extendXIso (chainIndex (m : ℤ)) p2).inv.hom ((f.f k).hom
        ((C.extendXIso (chainIndex (0 + (m : ℤ))) p1).hom.hom
          ((C.extendXIso (chainIndex (0 + (m : ℤ))) h1).inv.hom x))) =
      (D.extendXIso (chainIndex (m : ℤ)) h2).inv.hom ((f.f m).hom x) := by
    intro k hk p1 p2
    subst hk
    exact congrArg (fun w => (D.extendXIso (chainIndex (k : ℤ)) p2).inv.hom ((f.f k).hom w))
      (Iso.inv_hom_id_apply (C.extendXIso (chainIndex (0 + (k : ℤ))) h1) x)
  unfold Offset.component
  rw [dif_pos (Int.natCast_nonneg m)]
  exact key _ (by simp) _ _

theorem translated_cycle {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (zz : K.cycles 0) :
    ∃ a : (Offset.translate 0 K).cycles 0,
      ((Offset.translate 0 K).iCycles 0).hom a = (K.iCycles 0).hom zz := by
  let x : (Offset.translate 0 K).X 0 := (K.iCycles 0).hom zz
  have hx : ((Offset.translate 0 K).d 0 1).hom x = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d 0 1) zz
  have hd : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) ≫ (Offset.translate 0 K).d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change ((Offset.translate 0 K).d 0 1).hom ((1 : R) • x) = 0
    rw [one_smul]
    exact hx
  refine ⟨((Offset.translate 0 K).liftCycles _ 1 (by simp) hd).hom (1 : R), ?_⟩
  have h := ConcreteCategory.congr_hom
    ((Offset.translate 0 K).liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)) 1
      (by simp) hd) (1 : R)
  refine h.trans ?_
  change (1 : R) • x = x
  exact one_smul _ _

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] (A : GA.Atlas X ι 0) (R : Type) [CommRing R]
  (h : GA.UnitsAt A.lab R)

theorem push_vertex (N : ℕ) (hNE : N = GA.dimE A.lab Finset.univ)
    (hN : (chainIndex (chainShift A)).f N = 0)
    (hN' : (chainIndex (GA.dimE A.lab Finset.univ : ℤ)).f N = 0)
    (t : (twistedChains A R ∅ ∅ (fullSupport X)).homology N) :
    virtualPushClass A R h ((relVertexClass A R h ∅ (fullSupport X) N hN).hom t) =
      (((vectorChains R A.lab Finset.univ).extendHomologyIso
        (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv).hom
        ((HomologicalComplex.homologyMap (twistedObstruction A R ∅ ∅) N).hom t) := by
  subst hNE
  obtain ⟨b, rfl⟩ := class_surj _ t
  set zz := (HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅)
    0).hom (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom b) with hzz
  have e1 : (relVertexClass A R h ∅ (fullSupport X) (GA.dimE A.lab Finset.univ) hN).hom
        (((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ _).hom b) =
      (((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom zz := by
    have h0 : ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom (((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ _).hom b) =
        (((twistedChains A R ∅ ∅ (fullSupport X)).extend (chainIndex (chainShift A))).homologyπ 0).hom (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom b) := by
      have h1 := ConcreteCategory.congr_hom ((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ_extendHomologyIso_hom (chainIndex (chainShift A)) hN)
        (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom b)
      have h2 := congrArg (fun w => ((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ (GA.dimE A.lab Finset.univ)).hom w)
        (Iso.inv_hom_id_apply ((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN) b)
      exact (congrArg (fun w => ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom w) (h1.trans h2)).symm.trans
        (Iso.hom_inv_id_apply ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN) _)
    unfold relVertexClass
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [h0]
    exact map_class _ _ _
  obtain ⟨a, ha⟩ := translated_cycle ((virtualRel A R h).obj (fullSupport X)) zz
  have e2 : (translateHomologyIso ((virtualRel A R h).obj (fullSupport X)) 0).inv.hom
        ((((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom zz) =
      ((Offset.translate 0 ((virtualRel A R h).obj (fullSupport X))).homologyπ 0).hom a := by
    have h1 := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.translateHomologyIso_cycle
      ((virtualRel A R h).obj (fullSupport X)) 0 a zz (by rw [ha]; rfl)
    exact (congrArg (fun w => (translateHomologyIso ((virtualRel A R h).obj (fullSupport X)) 0).inv.hom w)
      h1).symm.trans (Iso.hom_inv_id_apply
        (translateHomologyIso ((virtualRel A R h).obj (fullSupport X)) 0) _)
  rw [e1]
  unfold virtualPushClass
  rw [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [e2]
  rw [map_class]
  have h3 : ((vectorChains R A.lab Finset.univ).extendHomologyIso (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv.hom
        ((HomologicalComplex.homologyMap (twistedObstruction A R ∅ ∅)
          (GA.dimE A.lab Finset.univ)).hom (((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ _).hom b)) =
      (((vectorChains R A.lab Finset.univ).extend (chainIndex (GA.dimE A.lab Finset.univ : ℤ))).homologyπ 0).hom
        (((vectorChains R A.lab Finset.univ).extendCyclesIso (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv.hom
          ((HomologicalComplex.cyclesMap (twistedObstruction A R ∅ ∅)
            (GA.dimE A.lab Finset.univ)).hom b)) := by
    rw [map_class]
    have h1 := ConcreteCategory.congr_hom
      ((vectorChains R A.lab Finset.univ).homologyπ_extendHomologyIso_hom (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN')
      (((vectorChains R A.lab Finset.univ).extendCyclesIso (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv.hom
        ((HomologicalComplex.cyclesMap (twistedObstruction A R ∅ ∅)
          (GA.dimE A.lab Finset.univ)).hom b))
    have h2 := congrArg (fun w => ((vectorChains R A.lab Finset.univ).homologyπ (GA.dimE A.lab Finset.univ)).hom w)
      (Iso.inv_hom_id_apply ((vectorChains R A.lab Finset.univ).extendCyclesIso (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN')
        ((HomologicalComplex.cyclesMap (twistedObstruction A R ∅ ∅)
          (GA.dimE A.lab Finset.univ)).hom b))
    exact (congrArg (fun w => ((vectorChains R A.lab Finset.univ).extendHomologyIso
      (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv.hom w) (h1.trans h2)).symm.trans
      (Iso.hom_inv_id_apply ((vectorChains R A.lab Finset.univ).extendHomologyIso
        (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN') _)
  refine Eq.trans ?_ h3.symm
  refine congrArg _ (cycles_ext ?_)
  rw [iCycles_map]
  have hia : ((Offset.translate 0 ((virtualRel A R h).obj (fullSupport X))).iCycles 0).hom a =
      (((HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅).f 0).hom
        (((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift A)) hN).inv.hom (((twistedChains A R ∅ ∅ (fullSupport X)).iCycles (GA.dimE A.lab Finset.univ)).hom b))) := by
    rw [ha, hzz]
    erw [iCycles_map]
    have h1 : (((twistedChains A R ∅ ∅ (fullSupport X)).extend (chainIndex (chainShift A))).iCycles 0).hom (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom b) =
        ((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift A)) hN).inv.hom (((twistedChains A R ∅ ∅ (fullSupport X)).iCycles (GA.dimE A.lab Finset.univ)).hom b) :=
      ConcreteCategory.congr_hom ((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso_inv_iCycles (chainIndex (chainShift A)) hN) b
    exact congrArg (fun w => ((HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅).f 0).hom w) h1
  have hwt : transitionWeight A.lab R h ∅ ∅ = 1 := by
    have h1 := weight_empty_mul_card A R h ∅
    have h2 : Nat.card (GA.Gamma A.lab ∅) = 1 := by
      have : Subsingleton (GA.Gamma A.lab ∅) :=
        ⟨fun f g => funext fun a => absurd a.2 (Finset.not_mem_empty _)⟩
      exact Nat.card_of_subsingleton 1
    rwa [h2, Nat.cast_one, mul_one] at h1
  have hv : ∀ y, ((ImplicitAtlas.Full.VA.virtualPush A R h).f 0).hom
        (((HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅).f 0).hom y) =
      ((ImplicitAtlas.Full.VA.partialPush A R ∅ ∅).f 0).hom y := by
    intro y
    have h1 := congrArg (fun m => (m.f 0).hom y) (virtualPush_vertex A R h ∅)
    rw [hwt, one_smul] at h1
    exact h1
  have h4 : (((vectorChains R A.lab Finset.univ).extend (chainIndex (GA.dimE A.lab Finset.univ : ℤ))).iCycles 0).hom
        (((vectorChains R A.lab Finset.univ).extendCyclesIso (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv.hom
          ((HomologicalComplex.cyclesMap (twistedObstruction A R ∅ ∅)
            (GA.dimE A.lab Finset.univ)).hom b)) =
      ((vectorChains R A.lab Finset.univ).extendXIso (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv.hom
        (((vectorChains R A.lab Finset.univ).iCycles (GA.dimE A.lab Finset.univ)).hom
          ((HomologicalComplex.cyclesMap (twistedObstruction A R ∅ ∅)
            (GA.dimE A.lab Finset.univ)).hom b)) :=
    ConcreteCategory.congr_hom
      ((vectorChains R A.lab Finset.univ).extendCyclesIso_inv_iCycles (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN') _
  refine Eq.trans ?_ h4.symm
  rw [iCycles_map, hia]
  refine (hv _).trans ?_
  exact component_zero (GA.dimE A.lab Finset.univ) (twistedObstruction A R ∅ ∅) hN hN' _

theorem trace_value (N : ℕ) (hNE : N = GA.dimE A.lab Finset.univ)
    (hN' : (chainIndex (GA.dimE A.lab Finset.univ : ℤ)).f N = 0)
    (Y : (vectorChains R A.lab Finset.univ).homology N) (s : R)
    (hY : ∀ v : GA.ObsLine A.lab Finset.univ R,
      HEq ((HomologicalComplex.homologyMap (vectorEval R A.lab Finset.univ v) N).hom Y) (s • v))
    (τ : (vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R)
    (hτ : IsObstructionTrace R A.lab τ) (h : GA.UnitsAt A.lab R) :
    τ ((((vectorChains R A.lab Finset.univ).extendHomologyIso
      (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) hN').inv).hom Y) = s := by
  subst hNE
  obtain ⟨hex, hbij, -⟩ := ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass
    R ι A.lab Finset.univ h
  obtain ⟨E, hE, -⟩ := hex
  obtain ⟨c, hc⟩ := (hbij E hE).2 Y
  obtain ⟨f⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R A.lab Finset.univ
  have hcs : c = s := by
    have h1 := eq_of_heq (hY (f 1))
    rw [← hc, vectorClass_smul_eval R A.lab Finset.univ hE] at h1
    rw [← map_smul, ← map_smul] at h1
    have h2 := f.injective h1
    simpa using h2
  rw [← hc, hcs, map_smul, map_smul]
  have h3 := hτ E hE
  unfold vectorTop at h3
  change s • τ (((vectorChains R A.lab Finset.univ).extendHomologyIso
    (chainIndex (GA.dimE A.lab Finset.univ : ℤ)) (vector_top_index A.lab)).inv.hom E) = s
  exact (congrArg (fun w => s • w) h3).trans (mul_one s)

end Push

/-! ## The point count -/

theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d)
      (R : Type) [CommRing R] (h : ImplicitAtlas.Full.GA.UnitsAt A.lab R),
      ImplicitAtlas.Full.VA.RegularPointCountStatement A R h := by
  intro X _ _ _ ι _ _ d A R _ h hd hreg hbd hlo u W int bdv r hW hr z hz τ hτ
  subst hd
  -- the empty chart is finite and discrete
  have hdisc : DiscreteTopology (A.charts.space ∅) := by
    refine singletons_open_iff_discrete.1 fun y => ?_
    have p : GA.Foot A.transitions ∅ ∅ y y := (A.compatible.1 ∅ y y).2 rfl
    have hy : y ∈ A.charts.reg ∅ := by rw [hreg]; trivial
    have h0 : GA.dimE A.lab ∅ = 0 := by simp [GA.dimE]
    rcases (A.lifts ∅ ∅ (Finset.Subset.refl _) y y p hy).2.1 with
      ⟨m, hm, e, hye, -⟩ | ⟨m, hm, -⟩
    · have hm0 : m = 0 := by rw [h0] at hm; omega
      subst hm0
      have hs1 : Subsingleton (VFC.Rn 0) := by
        unfold VFC.Rn
        infer_instance
      have hs2 : Subsingleton (GA.E A.lab (∅ \ ∅)) :=
        ⟨fun f g => funext fun a => absurd (Finset.mem_sdiff.1 a.2).1 (Finset.not_mem_empty _)⟩
      have hsrc : e.source = {y} := by
        refine Set.Subset.antisymm (fun w hw => ?_) (Set.singleton_subset_iff.2 hye)
        exact e.injOn hw hye (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      rw [← hsrc]
      exact e.open_source
    · rw [h0] at hm
      omega
  have hcompact : CompactSpace (A.charts.space ∅) := A.base.compactSpace
  have hfinite : Finite (A.charts.space ∅) := finite_of_compact_of_discrete
  have hdiscY : DiscreteTopology (A.Regular ∅) := inferInstance
  have hfiniteY : Finite (A.Regular ∅) := Subtype.finite
  have hFY : Fintype (A.Regular ∅) := Fintype.ofFinite _
  let eR : X ≃ A.Regular ∅ :=
    { toFun := fun x => ⟨A.base x, by rw [hreg]; trivial⟩
      invFun := fun y => A.base.symm y.val
      left_inv := fun x => A.base.symm_apply_apply x
      right_inv := fun y => Subtype.ext (A.base.apply_symm_apply y.val) }
  have hFX : Fintype X := Fintype.ofEquiv _ eR.symm
  rw [finsum_eq_sum_of_fintype]
  -- degrees
  have hreg0 : GA.regDim A ∅ = 0 := by
    unfold GA.regDim
    simp [GA.dimE]
  have hnE : GA.dimE A.lab (Finset.univ \ ∅) = GA.dimE A.lab Finset.univ := by
    rw [Finset.sdiff_empty]
  have hNn : GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅) =
      GA.dimE A.lab (Finset.univ \ ∅) := by rw [hreg0, Nat.zero_add]
  have hNE : GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅) = GA.dimE A.lab Finset.univ :=
    hNn.trans hnE
  have hN : (chainIndex (chainShift A)).f
      (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)) = 0 := by
    change chainShift A - ((GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅) : ℕ) : ℤ) = 0
    rw [hNE]
    unfold chainShift
    omega
  have hN' : (chainIndex (GA.dimE A.lab Finset.univ : ℤ)).f
      (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)) = 0 := by
    change (GA.dimE A.lab Finset.univ : ℤ) -
      ((GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅) : ℕ) : ℤ) = 0
    rw [hNE]
    omega
  -- the slice class
  obtain ⟨t, ht⟩ := vertex_lift A R h hreg hbd hlo u _ hN
    ((((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom z)
  have hq : QuasiIso (sliceChainMap A R ∅ (fullSupport X)) :=
    (ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved X ι 0 A R h hlo ∅ (fullSupport X)).1
  have hqi : IsIso (HomologicalComplex.homologyMap (sliceChainMap A R ∅ (fullSupport X))
      (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))) := by
    have h1 := hq.quasiIsoAt (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))
    rwa [quasiIsoAt_iff_isIso_homologyMap] at h1
  obtain ⟨cs, hcs⟩ := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (sliceChainMap A R ∅ (fullSupport X))
      (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)))).2 t
  obtain ⟨b, rfl⟩ := class_surj _ cs
  have hzt : (((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom z =
      (relVertexClass A R h ∅ (fullSupport X) _ hN).hom t := ht.symm
  change τ (virtualPushClass A R h
    ((((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom z)) = ∑ x, r x
  rw [hzt, push_vertex A R h _ hNE hN hN' t]
  refine trace_value A R _ hNE hN' _ _ (fun V => ?_) τ hτ h
  -- the point parts
  set κ := kappa A.lab with hκ
  -- every vector of the obstruction line comes from `E_{A∖∅}`
  have hκ0 : κ 0 = 0 := rfl
  have hfwd : Set.MapsTo (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ))
      ({0}ᶜ) ({0}ᶜ) := fun w hw e => hw (κ.injective (e.trans hκ0.symm))
  obtain ⟨v, hv⟩ : ∃ v : GA.ObsLine A.lab (Finset.univ \ ∅) R,
      HEq (HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅)) (0 : GA.E A.lab Finset.univ)
        (GA.dimE A.lab (Finset.univ \ ∅))
        (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ)) hfwd v) V := by
    have hs : Function.Surjective (HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅))
        (0 : GA.E A.lab Finset.univ) (GA.dimE A.lab (Finset.univ \ ∅))
        (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ)) hfwd) :=
      (HA.pointHomeomorph R κ 0 (GA.dimE A.lab (Finset.univ \ ∅))).surjective
    obtain ⟨v, hv⟩ := hs (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.degCast R
      (0 : GA.E A.lab Finset.univ) hnE.symm V)
    exact ⟨v, (heq_of_eq hv).trans (heq_degCast _ _ _)⟩
  set v' := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.degCast R
    (0 : GA.E A.lab (Finset.univ \ ∅)) hNn.symm v with hv'
  have hS : ∀ y : A.Regular ∅, (y, (0 : GA.E A.lab (Finset.univ \ ∅))) ∈
      sliceSupport A ∅ (fullSupport X) := fun y =>
    slice_point_mem A ∅ (fullSupport X) (A.base.symm y.val) (Set.mem_univ _) y
      ((A.compatible.1 ∅ _ _).2 (by rw [A.base.apply_symm_apply]))
  have hsnd : Set.MapsTo (sndC : C(SliceSpace A ∅, GA.E A.lab (Finset.univ \ ∅)))
      (sliceSupport A ∅ (fullSupport X))ᶜ ({0}ᶜ) := by
    intro m hm e
    refine hm ?_
    have : m = (m.1, 0) := Prod.ext rfl e
    rw [this]
    exact hS m.1
  set a := (HomologicalComplex.homologyMap (evalChains A.lab Finset.univ _
      (sliceChainAct A R ∅ (fullSupport X)) V) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
    (((sliceChains A R ∅ (fullSupport X)).homologyπ (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b) with haa
  have hpt : ∀ y : A.Regular ∅,
      (HomologicalComplex.homologyMap (toPoint (R := R) (sliceSupport A ∅ (fullSupport X))
        (y, 0) (hS y)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom a =
      r (A.base.symm y.val) • (HomologicalComplex.homologyMap
        (HA.pairMap R ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ ∅)))
          ({(y, 0)}ᶜ : Set (SliceSpace A ∅)) (insC y) (insC_mapsTo y 0)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom v' := by
    intro y
    set x := A.base.symm y.val with hxdef
    obtain ⟨y1, p, hy, w, c, hw, hc, hint⟩ := hr x
    have hy1 : y1 = y := by
      refine Subtype.ext ?_
      have h1 : A.base x = y.val := A.base.apply_symm_apply _
      have h2 : A.base x = y1.val := by
        have q : GA.Foot A.transitions ∅ ∅ y1.val y1.val := (A.compatible.1 ∅ _ _).2 rfl
        first
          | exact ((A.compatible.1 ∅ _ _).1 p).symm
          | exact (A.compatible.1 ∅ _ _).1 p
      exact h2.symm.trans h1
    subst hy1
    have hSx : sliceSupport A ∅ (pointK x) ⊆ sliceSupport A ∅ (fullSupport X) := by
      intro m hm
      obtain ⟨h1, x', _, q⟩ := hm
      exact ⟨h1, x', Set.mem_univ _, q⟩
    have hsupp : Set.MapsTo (ContinuousMap.id (SliceSpace A ∅))
        (sliceSupport A ∅ (fullSupport X))ᶜ (sliceSupport A ∅ (pointK x))ᶜ :=
      fun m hm h' => hm (hSx h')
    have heqv : ∀ g, sliceChainAct A R ∅ (fullSupport X) g ≫
          HA.pairMap R _ _ (ContinuousMap.id _) hsupp =
        HA.pairMap R _ _ (ContinuousMap.id _) hsupp ≫ sliceChainAct A R ∅ (pointK x) g := by
      intro g
      unfold sliceChainAct
      rw [HA.pairMap_comp, HA.pairMap_comp]
      exact RelativePartial.pairCongr fun _ => rfl
    set ρ := fixedMap R A.lab Finset.univ _ (sliceChainAct A R ∅ (fullSupport X)) _
      (sliceChainAct A R ∅ (pointK x)) (HA.pairMap R _ _ (ContinuousMap.id _) hsupp) heqv with hρ
    have hρsc : ρ ≫ sliceChainMap A R ∅ (pointK x) =
        sliceChainMap A R ∅ (fullSupport X) ≫
          twistedRestrict A R ∅ ∅ (fullSupport X) (pointK x) (Set.subset_univ _) := by
      rw [hρ]
      unfold sliceChainMap twistedRestrict
      rw [fixedMap_comp, fixedMap_comp]
      apply RelativePartial.fixedCongr
      unfold sliceRawMap rawRestrict
      rw [HA.pairMap_comp, HA.pairMap_comp]
      exact RelativePartial.pairCongr fun _ => rfl
    set bx := (HomologicalComplex.cyclesMap ρ (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b with hbx
    -- the cone cycle over `x`
    set zz := (HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅)
      0).hom (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom
        ((HomologicalComplex.cyclesMap (sliceChainMap A R ∅ (fullSupport X)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)) with hzz
    have hzzc : (((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom zz =
        (((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom z := by
      rw [hzt, ← hcs]
      refine Eq.trans ?_ (congrArg (fun w => (relVertexClass A R h ∅ (fullSupport X) _ hN).hom w)
        (map_class _ _ _)).symm
      set b1 := (HomologicalComplex.cyclesMap (sliceChainMap A R ∅ (fullSupport X)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b
        with hb1
      have h0 : ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom
            (((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b1) =
          (((twistedChains A R ∅ ∅ (fullSupport X)).extend (chainIndex (chainShift A))).homologyπ 0).hom
            (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom b1) := by
        have h1 := ConcreteCategory.congr_hom
          ((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ_extendHomologyIso_hom (chainIndex (chainShift A)) hN)
          (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom b1)
        have h2 := congrArg (fun w => ((twistedChains A R ∅ ∅ (fullSupport X)).homologyπ (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom w)
          (Iso.inv_hom_id_apply ((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN) b1)
        exact (congrArg (fun w => ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN).inv.hom w)
          (h1.trans h2)).symm.trans
          (Iso.hom_inv_id_apply ((twistedChains A R ∅ ∅ (fullSupport X)).extendHomologyIso (chainIndex (chainShift A)) hN) _)
      unfold relVertexClass
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      erw [h0]
      exact (map_class _ _ _).symm
    set zx := (HomologicalComplex.cyclesMap
      ((virtualRel A R h).res (fullSupport X) (pointK x) (Set.subset_univ _)) 0).hom zz with hzx
    set Wx := (HomologicalComplex.cyclesMap
      (HA.coneIncl ((virtualBoundaryArrow A R h).app (pointK x))) 0).hom zx with hWx
    have c1 : (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) ∅).f 0).hom
          (((twistedChains A R ∅ ∅ (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R ∅ (pointK x)).f (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
              (((sliceChains A R ∅ (pointK x)).iCycles (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom bx))) := by
      have s1 : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx =
          ((HA.coneIncl ((virtualBoundaryArrow A R h).app (pointK x))).f 0).hom
            ((((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx) := iCycles_map _ _ _
      rw [s1]
      refine (congrArg Prod.snd (HA.coneIncl_apply _ 0 _)).trans ?_
      change (((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx = _
      rw [hzx]
      erw [iCycles_map]
      rw [hzz]
      erw [iCycles_map]
      have s2 : (((twistedChains A R ∅ ∅ (fullSupport X)).extend (chainIndex (chainShift A))).iCycles 0).hom
            (((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso (chainIndex (chainShift A)) hN).inv.hom
              ((HomologicalComplex.cyclesMap (sliceChainMap A R ∅ (fullSupport X)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)) =
          ((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((twistedChains A R ∅ ∅ (fullSupport X)).iCycles (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
              ((HomologicalComplex.cyclesMap (sliceChainMap A R ∅ (fullSupport X)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)) :=
        ConcreteCategory.congr_hom
          ((twistedChains A R ∅ ∅ (fullSupport X)).extendCyclesIso_inv_iCycles (chainIndex (chainShift A)) hN) _
      erw [s2]
      erw [iCycles_map]
      have s3 : HA.vertexIncl (relDiagram A R h (fullSupport X)) ∅ ≫
            (virtualRel A R h).res (fullSupport X) (pointK x) (Set.subset_univ _) =
          ((partialRel A R ∅ ∅).res (fullSupport X) (pointK x) (Set.subset_univ _)) ≫
            HA.vertexIncl (relDiagram A R h (pointK x)) ∅ :=
        (HA.vertexIncl_naturality
          (relDiagramRes A R h (fullSupport X) (pointK x) (Set.subset_univ _)) ∅).symm
      have s4 := congrArg (fun m => (m.f 0).hom
        (((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R ∅ (fullSupport X)).f (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
            (((sliceChains A R ∅ (fullSupport X)).iCycles (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)))) s3
      refine s4.trans ?_
      change ((HA.vertexIncl (relDiagram A R h (pointK x)) ∅).f 0).hom
          ((((partialRel A R ∅ ∅).res (fullSupport X) (pointK x) (Set.subset_univ _)).f 0).hom
            (((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
              (((sliceChainMap A R ∅ (fullSupport X)).f
                  (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
                (((sliceChains A R ∅ (fullSupport X)).iCycles
                  (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)))) = _
      refine congrArg _ ?_
      have s5 : ((partialRel A R ∅ ∅).res (fullSupport X) (pointK x) (Set.subset_univ _)).f 0 =
          ((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift A)) hN).hom ≫
            (twistedRestrict A R ∅ ∅ (fullSupport X) (pointK x) (Set.subset_univ _)).f (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)) ≫
            ((twistedChains A R ∅ ∅ (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv :=
        HomologicalComplex.extendMap_f _ _ hN
      rw [s5]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      refine congrArg _ ?_
      refine (congrArg (fun w => ((twistedRestrict A R ∅ ∅ (fullSupport X) (pointK x)
          (Set.subset_univ _)).f (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom w)
        (Iso.inv_hom_id_apply ((twistedChains A R ∅ ∅ (fullSupport X)).extendXIso
          (chainIndex (chainShift A)) hN) _)).trans ?_
      have s6 := congrArg (fun m => (m.f (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
        (((sliceChains A R ∅ (fullSupport X)).iCycles (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)) hρsc
      refine s6.symm.trans ?_
      rw [hbx]
      erw [iCycles_map]
      rfl
    have c2 : (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx := by
      have hW0 : W = (HomologicalComplex.cyclesMap
          (HA.coneIncl ((virtualBoundaryArrow A R h).app (fullSupport X))) 0).hom z := by
        refine cycles_ext ?_
        refine Eq.trans ?_ (iCycles_map _ _ _).symm
        refine Eq.trans ?_ (HA.coneIncl_apply _ 0 _).symm
        have hsub1 := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.bd_subsingleton
          A R h (fullSupport X) (fun w _ => by rw [hbd]; exact Set.not_mem_empty _) (0 + 1)
        exact Prod.ext (hsub1.elim _ _) (eq_of_heq hz).symm
      have s1 : (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
          (HomologicalComplex.homologyMap
            (HA.coneIncl ((virtualBoundaryArrow A R h).app (fullSupport X))) 0).hom
            ((((virtualRel A R h).obj (fullSupport X)).homologyπ 0).hom zz) := by
        rw [hzzc, map_class, ← hW0]
      rw [s1]
      have s2 : HA.coneIncl ((virtualBoundaryArrow A R h).app (fullSupport X)) ≫
            (HA.kCone (virtualBoundaryArrow A R h)).res (fullSupport X) (pointK x)
              (Set.subset_univ _) =
          (virtualRel A R h).res (fullSupport X) (pointK x) (Set.subset_univ _) ≫
            HA.coneIncl ((virtualBoundaryArrow A R h).app (pointK x)) :=
        ((HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).naturality (fullSupport X)
          (pointK x) (Set.subset_univ _)).symm
      refine (map_comp_apply _ _ 0 _).trans ?_
      rw [s2, ← map_comp_apply]
      erw [map_class, map_class]
      rfl
    -- the local value
    obtain ⟨hw0, zw, rfl, hzw⟩ := hw
    obtain ⟨hc0, zc, rfl, hzc⟩ := hc
    obtain ⟨bv, hbv⟩ := class_surj (K := HA.singularPair R
      ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ ∅)))) _ v
    have hcross : HEq (obsCross A R u ∅
        (((HA.singularPair R ({0}ᶜ : Set (GA.E A.lab ∅))).homologyπ (GA.dimE A.lab ∅)).hom zw) v)
        V := by
      refine HEq.trans ?_ hv
      unfold obsCross
      rw [ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.obsDecomposition_symm_tmul]
      set cj := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.degCast R
        ((0 : GA.E A.lab ∅), (0 : GA.E A.lab (Finset.univ \ ∅)))
        (GA.NormalProduct.sum_dim A.lab (Finset.subset_univ ∅)).symm
        (HA.pointCross R u.leibniz (0 : GA.E A.lab ∅) (0 : GA.E A.lab (Finset.univ \ ∅))
          (GA.dimE A.lab ∅) (GA.dimE A.lab (Finset.univ \ ∅))
          (((HA.singularPair R ({0}ᶜ : Set (GA.E A.lab ∅))).homologyπ (GA.dimE A.lab ∅)).hom zw
            ⊗ₜ[R] v)) with hcj
      have hcj' : HEq cj (HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅))
          ((0 : GA.E A.lab ∅), (0 : GA.E A.lab (Finset.univ \ ∅)))
          (GA.dimE A.lab (Finset.univ \ ∅)) (insC (0 : GA.E A.lab ∅)) (insC_mapsTo _ _) v) := by
        refine (heq_degCast _ _ _).trans ?_
        rw [← hbv]
        exact leftUnit R u.leibniz 0 0 _ _ hw0 zw hzw bv
      have key : ∀ (m : ℕ), GA.dimE A.lab (Finset.univ \ ∅) = m →
          ∀ (x1 : HA.pointH R ((0 : GA.E A.lab ∅), (0 : GA.E A.lab (Finset.univ \ ∅))) m),
          HEq x1 (HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅))
            ((0 : GA.E A.lab ∅), (0 : GA.E A.lab (Finset.univ \ ∅)))
            (GA.dimE A.lab (Finset.univ \ ∅)) (insC (0 : GA.E A.lab ∅)) (insC_mapsTo _ _) v) →
          HEq (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.coordsSymm R A ∅ Finset.univ
              (Finset.subset_univ ∅) m x1)
            (HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅)) (0 : GA.E A.lab Finset.univ)
              (GA.dimE A.lab (Finset.univ \ ∅))
              (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ)) hfwd v) := by
        intro m hm x1 hx1
        subst hm
        rw [eq_of_heq hx1]
        refine heq_of_eq ?_
        unfold ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.coordsSymm HA.pointMap
        rw [map_comp_apply, HA.pairMap_comp]
        congr 4
      exact key _ hnE cj hcj'
    have hcross' : obsCross A R u ∅
        (((HA.singularPair R ({0}ᶜ : Set (GA.E A.lab ∅))).homologyπ (GA.dimE A.lab ∅)).hom zw) v =
          V := eq_of_heq hcross
    set ζ := (HomologicalComplex.cyclesMap (evalChains A.lab Finset.univ _
        (sliceChainAct A R ∅ (pointK x)) V ≫
        toPoint (sliceSupport A ∅ (pointK x)) (y1, 0)
          (slice_point_mem A ∅ (pointK x) x (Set.mem_singleton x) y1 p)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom bx with hζ
    have key := (hW x).1 ∅ y1 p hy hN (((sliceChains A R ∅ (pointK x)).iCycles (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom bx) Wx c1 c2
      _ _ hint v ζ (by
        rw [hcross']
        exact iCycles_map _ _ _)
    have hpa : (HomologicalComplex.homologyMap (toPoint (R := R)
          (sliceSupport A ∅ (fullSupport X)) (y1, 0) (hS y1)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom a =
        ((slicePair A R ∅ y1).homologyπ (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom ζ := by
      have s1 : evalChains A.lab Finset.univ _ (sliceChainAct A R ∅ (fullSupport X)) V ≫
            toPoint (sliceSupport A ∅ (fullSupport X)) (y1, 0) (hS y1) =
          ρ ≫ (evalChains A.lab Finset.univ _ (sliceChainAct A R ∅ (pointK x)) V ≫
            toPoint (sliceSupport A ∅ (pointK x)) (y1, 0)
              (slice_point_mem A ∅ (pointK x) x (Set.mem_singleton x) y1 p)) := by
        rw [hρ, ← Category.assoc,
          ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap,
          Category.assoc]
        congr 1
        unfold toPoint
        rw [HA.pairMap_comp]
        exact RelativePartial.pairCongr fun _ => rfl
      rw [haa, map_comp_apply, s1, ← map_comp_apply]
      erw [map_class, map_class]
      try rfl
    rw [hpa]
    refine key.trans ?_
    rw [← TensorProduct.smul_tmul', map_smul]
    refine congrArg (fun q => r x • q) (eq_of_heq ?_)
    rw [← hbv]
    refine (leftUnit R u.leibniz y1 0 _ _ hc0 zc hzc bv).trans ?_
    have key2 : ∀ (m : ℕ) (e : GA.dimE A.lab (Finset.univ \ ∅) = m)
        (x1 : HA.pointH R (0 : GA.E A.lab (Finset.univ \ ∅)) m), HEq x1 v →
        HEq ((HomologicalComplex.homologyMap (HA.pairMap R ({0}ᶜ :
              Set (GA.E A.lab (Finset.univ \ ∅))) ({(y1, 0)}ᶜ : Set (SliceSpace A ∅)) (insC y1)
              (insC_mapsTo y1 0)) (GA.dimE A.lab (Finset.univ \ ∅))).hom v)
          ((HomologicalComplex.homologyMap (HA.pairMap R ({0}ᶜ :
              Set (GA.E A.lab (Finset.univ \ ∅))) ({(y1, 0)}ᶜ : Set (SliceSpace A ∅)) (insC y1)
              (insC_mapsTo y1 0)) m).hom x1) := by
      intro m e x1 hx1
      subst e
      rw [eq_of_heq hx1]
    rw [hbv]
    exact key2 (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)) hNn.symm v' (heq_degCast _ _ _)
  -- sum the parts
  have hsum : (HomologicalComplex.homologyMap
        (HA.pairMap R (sliceSupport A ∅ (fullSupport X))ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ ∅))) sndC hsnd) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom a =
      (∑ x, r x) • v' := by
    rw [snd_class R (0 : GA.E A.lab (Finset.univ \ ∅)) (sliceSupport A ∅ (fullSupport X)) hS hsnd]
    have h1 : ∀ y : A.Regular ∅, (HomologicalComplex.homologyMap (fibreRel R y
          (0 : GA.E A.lab (Finset.univ \ ∅))) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
          ((HomologicalComplex.homologyMap (toPoint (R := R) (sliceSupport A ∅ (fullSupport X))
            (y, 0) (hS y)) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom a) = r (eR.symm y) • v' := by
      intro y
      rw [hpt y, map_smul, map_comp_apply, ins_fibreRel, HomologicalComplex.homologyMap_id]
      rfl
    rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.sum_smul, Equiv.sum_comp eR.symm r]
  -- push forward
  have hop : (sliceChainMap A R ∅ (fullSupport X) ≫ twistedObstruction A R ∅ ∅) ≫
        vectorEval R A.lab Finset.univ V =
      evalChains A.lab Finset.univ _ (sliceChainAct A R ∅ (fullSupport X)) V ≫
        HA.pairMap R (sliceSupport A ∅ (fullSupport X))ᶜ
          ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ ∅))) sndC hsnd ≫
        HA.pairMap R ({0}ᶜ : Set (GA.E A.lab (Finset.univ \ ∅)))
          ({0}ᶜ : Set (GA.E A.lab Finset.univ))
          (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ)) hfwd := by
    have s1 : vectorEval R A.lab Finset.univ V =
        evalChains A.lab Finset.univ _ (vectorAction R A.lab Finset.univ) V := by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    rw [s1, Category.assoc]
    unfold twistedObstruction
    rw [ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap,
      ← Category.assoc]
    unfold sliceChainMap
    rw [ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap,
      Category.assoc]
    congr 1
    unfold sliceRawMap rawObstruction
    rw [HA.pairMap_comp, HA.pairMap_comp]
    refine RelativePartial.pairCongr fun m => funext fun c => ?_
    show sliceVec A ∅ m.1 m.2 c = κ m.2 c
    unfold sliceVec
    rw [dif_neg (Finset.not_mem_empty _)]
    rfl
  have hfinal : (HomologicalComplex.homologyMap (vectorEval R A.lab Finset.univ V) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
        ((HomologicalComplex.homologyMap (twistedObstruction A R ∅ ∅) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom t) =
      (∑ x, r x) • HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅)) (0 : GA.E A.lab Finset.univ) (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))
        (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ)) hfwd v' := by
    rw [← hcs, map_comp_apply]
    change (HomologicalComplex.homologyMap
          (twistedObstruction A R ∅ ∅ ≫ vectorEval R A.lab Finset.univ V)
          (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
        ((HomologicalComplex.homologyMap (sliceChainMap A R ∅ (fullSupport X))
          (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom
          (((sliceChains A R ∅ (fullSupport X)).homologyπ
            (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅))).hom b)) = _
    rw [map_comp_apply, ← Category.assoc, hop]
    erw [← map_comp_apply, ← map_comp_apply]
    erw [← haa, hsum, map_smul]
    rfl
  rw [hfinal]
  have hlast : ∀ (m : ℕ) (e1 : m = GA.dimE A.lab Finset.univ)
      (x1 : HA.pointH R (0 : GA.E A.lab Finset.univ) m), HEq x1 V →
      HEq ((∑ x, r x) • x1) ((∑ x, r x) • V) := by
    intro m e1 x1 hx1
    subst e1
    rw [eq_of_heq hx1]
  refine hlast (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)) hNE _ ?_
  have key3 : ∀ (m : ℕ) (e1 : GA.dimE A.lab (Finset.univ \ ∅) = m)
      (x1 : HA.pointH R (0 : GA.E A.lab (Finset.univ \ ∅)) m), HEq x1 v →
      HEq (HA.pointMap R (0 : GA.E A.lab (Finset.univ \ ∅)) (0 : GA.E A.lab Finset.univ) m
        (κ : C(GA.E A.lab (Finset.univ \ ∅), GA.E A.lab Finset.univ)) hfwd x1) V := by
    intro m e1 x1 hx1
    subst e1
    rw [eq_of_heq hx1]
    exact hv
  exact key3 (GA.regDim A ∅ + GA.dimE A.lab (Finset.univ \ ∅)) hNn.symm v' (heq_degCast _ _ _)

end ImplicitAtlas.Impl.Full.VA.RegularPointCount
