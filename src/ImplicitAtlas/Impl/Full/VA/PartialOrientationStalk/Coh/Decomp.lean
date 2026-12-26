import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Supported

/-!
# Local classes on a disjoint union of open pieces

A relative class with support in finitely many points of a space covered by disjoint open sets
is the sum of its pieces; each piece computes the local class at its point.  Also basic
functoriality of point homology and of chart transport.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)
open ImplicitAtlas.Impl.Full.XP.Completion.PairVanish (preconnected_pt)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ## Point maps -/

section Points
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem homology_pairMap_comp {A : Set X} {B : Set Y} {C : Set Z} (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f A B) (hg : MapsTo g B C) (n : ℕ) (a : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R B C g hg) n).hom
      ((HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom a) =
    (HomologicalComplex.homologyMap (pairMap R A C (g.comp f) (hg.comp hf)) n).hom a := by
  rw [← HA.pairMap_comp R A B C f g hf hg, HomologicalComplex.homologyMap_comp]
  rfl

theorem homology_pairMap_congr {A : Set X} {B : Set Y} {f g : C(X, Y)} (h : ∀ x, f x = g x)
    (hf : MapsTo f A B) (hg : MapsTo g A B) (n : ℕ) (a : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R A B f hf) n).hom a =
    (HomologicalComplex.homologyMap (pairMap R A B g hg) n).hom a := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

theorem homology_pairMap_id {A : Set X} (f : C(X, X)) (h : ∀ x, f x = x) (hf : MapsTo f A A)
    (n : ℕ) (a : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R A A f hf) n).hom a = a := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext h
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem pointMap_comp (x : X) (y : Y) (z : Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f {x}ᶜ {y}ᶜ) (hg : MapsTo g {y}ᶜ {z}ᶜ) (n : ℕ) (a : pointH R x n) :
    pointMap R y z n g hg (pointMap R x y n f hf a) =
      pointMap R x z n (g.comp f) (hg.comp hf) a :=
  homology_pairMap_comp R f g hf hg n a

theorem pointMap_congr (x : X) (y : Y) {f g : C(X, Y)} (h : ∀ x, f x = g x)
    (hf : MapsTo f {x}ᶜ {y}ᶜ) (hg : MapsTo g {x}ᶜ {y}ᶜ) (n : ℕ) (a : pointH R x n) :
    pointMap R x y n f hf a = pointMap R x y n g hg a :=
  homology_pairMap_congr R h hf hg n a

/-- Change of the base point along an equality. -/
def castPt {x x' : X} (h : x = x') (n : ℕ) : pointH R x n →ₗ[R] pointH R x' n :=
  pointMap R x x' n (ContinuousMap.id X) (fun _ hz e => hz (e.trans h.symm))

theorem castPt_rfl (x : X) (n : ℕ) (a : pointH R x n) : castPt R (rfl : x = x) n a = a :=
  homology_pairMap_id R _ (fun _ => rfl) _ n a

/-- Chart transport after a map into the source of the chart. -/
theorem pointTransport_pointMap [T2Space X] [T2Space Y] (hexc : PointExcision R)
    (e : PartialHomeomorph X Y) (x : X) (hx : x ∈ e.source) {W : Type} [TopologicalSpace W]
    (w : W) (f : C(W, X)) (hfs : ∀ u, f u ∈ e.source) (g : C(W, Y)) (hg : ∀ u, g u = e (f u))
    (hf : MapsTo f {w}ᶜ {x}ᶜ) (hgm : MapsTo g {w}ᶜ {e x}ᶜ) (n : ℕ) (a : pointH R w n) :
    pointTransport R hexc e x hx n (pointMap R w x n f hf a) =
      pointMap R w (e x) n g hgm a := by
  let f' : C(W, e.source) := ⟨fun u => ⟨f u, hfs u⟩, f.continuous.subtype_mk _⟩
  have hf' : MapsTo f' {w}ᶜ {(⟨x, hx⟩ : e.source)}ᶜ := fun u hu h =>
    hf hu (congrArg Subtype.val h)
  have e1 : (LinearEquiv.ofBijective _ (hexc X e.source e.open_source x hx n)).symm
      (pointMap R w x n f hf a) = pointMap R w (⟨x, hx⟩ : e.source) n f' hf' a := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = pointMap R _ x n _ _ (pointMap R w (⟨x, hx⟩ : e.source) n f' hf' a)
    rw [pointMap_comp]
    exact pointMap_congr R _ _ (f := f) (g := ContinuousMap.comp _ f') (fun _ => rfl) _ _ n a
  unfold pointTransport
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e1]
  change pointMap R _ (e x) n _ _ (pointMap R _ _ n _ _
    (pointMap R w (⟨x, hx⟩ : e.source) n f' hf' a)) = _
  rw [pointMap_comp, pointMap_comp]
  refine pointMap_congr R _ _ (fun u => ?_) _ _ n a
  exact (hg u).symm

end Points

/-! ## Restriction of chains to a piece -/

section Pieces
variable {W : Type} [TopologicalSpace W]

open Classical in
/-- Keep the simplices lying in `V`. -/
def restr (V : Set W) (n : ℕ) : singularChain R W n →ₗ[R] singularChain R V n :=
  Finsupp.linearCombination R (fun σ : C(Pt n, W) =>
    if h : ∀ u, σ u ∈ V then
      (single R (⟨fun u => ⟨σ u, h u⟩, σ.continuous.subtype_mk _⟩ : C(Pt n, V)) 1 :
        singularChain R V n)
    else 0)

theorem restr_single_mem {V : Set W} {n : ℕ} (σ : C(Pt n, W)) (h : ∀ u, σ u ∈ V) (a : R) :
    restr R V n (single R σ a) =
      single R (⟨fun u => ⟨σ u, h u⟩, σ.continuous.subtype_mk _⟩ : C(Pt n, V)) a := by
  change Finsupp.linearCombination R _ (Finsupp.single σ a) = _
  rw [Finsupp.linearCombination_single, dif_pos h, SmallChains.single_eq_smul R _ a]

theorem restr_single_not {V : Set W} {n : ℕ} (σ : C(Pt n, W)) (h : ¬ ∀ u, σ u ∈ V) (a : R) :
    restr R V n (single R σ a) = 0 := by
  change Finsupp.linearCombination R _ (Finsupp.single σ a) = _
  rw [Finsupp.linearCombination_single, dif_neg h, smul_zero]

theorem simplex_nonempty (n : ℕ) : Nonempty (Pt n) := by
  induction n with
  | zero =>
    exact ⟨⟨fun _ => 1, by
      show ∑ j : Fin 1, (1 : NNReal) = 1
      rw [Fin.sum_univ_one]⟩⟩
  | succ n ih =>
    obtain ⟨u⟩ := ih
    exact ⟨SmallChains.coface n 0 u⟩

variable {P : Type} (V : P → Set W) (hVo : ∀ p, IsOpen (V p))
  (hVd : ∀ p q w, w ∈ V p → w ∈ V q → p = q) (hVc : ∀ w, ∃ p, w ∈ V p)

include hVo hVd hVc in
theorem simplex_mem (n : ℕ) (σ : C(Pt n, W)) : ∃ p, ∀ u, σ u ∈ V p := by
  haveI := preconnected_pt n
  obtain ⟨u0⟩ := simplex_nonempty n
  obtain ⟨p, hp⟩ := hVc (σ u0)
  have hB : IsOpen (⋃ q, ⋃ _ : q ≠ p, V q) := isOpen_iUnion fun q => isOpen_iUnion fun _ => hVo q
  have hd : Disjoint (V p) (⋃ q, ⋃ _ : q ≠ p, V q) := by
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hw'
    obtain ⟨hne, hwq⟩ := Set.mem_iUnion.1 hq
    exact hne (hVd q p w hwq hw)
  have hc : Set.range σ ⊆ V p ∪ ⋃ q, ⋃ _ : q ≠ p, V q := by
    rintro w ⟨u, rfl⟩
    obtain ⟨q, hq⟩ := hVc (σ u)
    by_cases h : q = p
    · exact Or.inl (h ▸ hq)
    · exact Or.inr (Set.mem_iUnion.2 ⟨q, Set.mem_iUnion.2 ⟨h, hq⟩⟩)
  rcases (isPreconnected_range σ.continuous).subset_or_subset (hVo p) hB hd hc with h | h
  · exact ⟨p, fun u => h ⟨u, rfl⟩⟩
  · exact absurd (h ⟨u0, rfl⟩) (Set.disjoint_left.1 hd hp)

include hVo hVd hVc in
theorem restr_bd (p : P) (n : ℕ) (c : singularChain R W (n + 1)) :
    restr R (V p) n (bd R n c) = bd R n (restr R (V p) (n + 1) c) := by
  refine SmallChains.chain_induction R (n + 1)
    (P := fun c => restr R (V p) n (bd R n c) = bd R n (restr R (V p) (n + 1) c)) ?_ ?_ ?_ c
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro σ a
    obtain ⟨q, hq⟩ := simplex_mem V hVo hVd hVc (n + 1) σ
    have hf : ∀ i u, (σ.comp (SmallChains.coface n i)) u ∈ V q := fun i u => hq _
    by_cases h : ∀ u, σ u ∈ V p
    · have h' : ∀ i u, (σ.comp (SmallChains.coface n i)) u ∈ V p := fun i u => h _
      rw [restr_single_mem R σ h, SmallChains.bd_single', SmallChains.bd_single', map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, restr_single_mem R _ (h' i)]
      rfl
    · rw [restr_single_not R σ h, map_zero, SmallChains.bd_single', map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, restr_single_not R, smul_zero]
      intro h'
      obtain ⟨u0⟩ := simplex_nonempty n
      have := hVd p q _ (h' u0) (hf i u0)
      exact h (this ▸ hq)

/-- Vanishing in the relative chains of `(Y, A)`. -/
abbrev relZero {Y : Type} [TopologicalSpace Y] (A : Set Y) (n : ℕ) (c : singularChain R Y n) :
    Prop :=
  ((singularPairProj R A).f n).hom' c = 0

theorem proj_pairMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (A : Set Y) (B : Set Z)
    (f : C(Y, Z)) (hf : MapsTo f A B) (n : ℕ) (c : singularChain R Y n) :
    ((pairMap R A B f hf).f n).hom (((singularPairProj R A).f n).hom' c) =
      ((singularPairProj R B).f n).hom' (push R n f c) :=
  congrArg (fun g : (singularFunctor R).obj (TopCat.of Y) ⟶ singularPair R B => (g.f n).hom c)
    (pairMap_proj R A B f hf)

theorem proj_d {Y : Type} [TopologicalSpace Y] (A : Set Y) (n j : ℕ) (c : singularChain R Y n) :
    ((singularPair R A).d n j).hom (((singularPairProj R A).f n).hom' c) =
      ((singularPairProj R A).f j).hom'
        ((((singularFunctor R).obj (TopCat.of Y)).d n j).hom c) :=
  ConcreteCategory.congr_hom ((singularPairProj R A).comm n j) c

/-- A chain of a subspace avoiding a set has vanishing restriction relative to it. -/
theorem relZero_restr_push {A : Set W} (V : Set W) (B : Set V)
    (hB : ∀ w : V, w.val ∈ A → w ∈ B) (n : ℕ) (b : singularChain R A n) :
    relZero R B n (restr R V n (push R n ⟨Subtype.val, continuous_subtype_val⟩ b)) := by
  refine SmallChains.chain_induction R n (P := fun b =>
    relZero R B n (restr R V n (push R n ⟨Subtype.val, continuous_subtype_val⟩ b))) ?_ ?_ ?_ b
  · simp only [relZero, map_zero]
  · intro x y hx hy
    simp only [relZero, map_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  · intro σ a
    rw [SmallChains.push_single]
    by_cases h : ∀ u, ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, W)).comp σ) u ∈ V
    · rw [restr_single_mem R _ h]
      exact singularPairProj_single_of_mem R B n _ (fun u => hB _ (σ u).property) a
    · rw [restr_single_not R _ h]
      exact map_zero _

include hVo hVd hVc in
/-- Restricting a relative cycle to a piece gives a relative cycle. -/
theorem restr_cycle {A : Set W} (p : P) (B : Set (V p)) (hB : ∀ w : V p, w.val ∈ A → w ∈ B)
    (n j : ℕ) (c : singularChain R W n)
    (hc : ((singularPair R A).d n j).hom (((singularPairProj R A).f n).hom' c) = 0) :
    ((singularPair R B).d n j).hom
      (((singularPairProj R B).f n).hom' (restr R (V p) n c)) = 0 := by
  by_cases hj : j + 1 = n
  · subst hj
    rw [proj_d] at hc ⊢
    obtain ⟨b, hb⟩ := singularPairProj_ker_le_range R A j _ hc
    change ((singularPairProj R B).f j).hom' (bd R j (restr R (V p) (j + 1) c)) = 0
    rw [← restr_bd R V hVo hVd hVc]
    change relZero R B j (restr R (V p) j (bd R j c))
    have hb' : push R j ⟨Subtype.val, continuous_subtype_val⟩ b = bd R j c := hb
    rw [← hb']
    exact relZero_restr_push R (V p) B hB j b
  · rw [(singularPair R B).shape n j (by simpa using hj)]
    rfl

variable (pt : P → W) (hpt : ∀ p, pt p ∈ V p)

include hVd in
/-- The inclusion of a punctured piece into the space punctured at `Z`. -/
theorem piece_mapsTo (Z : Set P) (p : P) (hp : p ∈ Z) :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(V p, W))
      ({⟨pt p, hpt p⟩}ᶜ : Set (V p)) (pt '' Z)ᶜ := by
  rintro w hw ⟨q, _, hqw⟩
  have e : pt q = w.val := hqw
  have this : q = p := hVd q p (pt q) (hpt q) (e.symm ▸ w.property)
  exact hw (Subtype.ext (show w.val = pt p by rw [← e, this]))

include hVd in
theorem piece_point_mapsTo (p : P) :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(V p, W))
      ({⟨pt p, hpt p⟩}ᶜ : Set (V p)) {pt p}ᶜ :=
  fun _ hw h => hw (Subtype.ext h)

include hVo hVd hVc in
/-- A class supported on the points `pt p`, `p ∈ Z`, is the sum of its local classes. -/
theorem sum_pieces (Z : Finset P) (n : ℕ)
    (w : (singularPair R (pt '' (Z : Set P))ᶜ).homology n)
    (hZ : ∀ p ∈ Z, MapsTo (ContinuousMap.id W) (pt '' (Z : Set P))ᶜ {pt p}ᶜ) :
    ∃ wp : ∀ p, pointH R (⟨pt p, hpt p⟩ : V p) n,
      (∀ (p) (hp : p ∈ Z),
        pointMap R (⟨pt p, hpt p⟩ : V p) (pt p) n ⟨Subtype.val, continuous_subtype_val⟩
            (piece_point_mapsTo V hVd pt hpt p) (wp p) =
          (HomologicalComplex.homologyMap
            (pairMap R _ _ (ContinuousMap.id W) (hZ p hp)) n).hom w) ∧
      w = ∑ p ∈ Z.attach, (HomologicalComplex.homologyMap (pairMap R _ _ _
        (piece_mapsTo V hVd pt hpt (Z : Set P) p.val p.property)) n).hom (wp p.val) := by
  classical
  obtain ⟨z, rfl⟩ :=
    HA.LocalProduct.class_surjective (singularPair R (pt '' (Z : Set P))ᶜ) n w
  obtain ⟨c, hc⟩ := singularPairProj_surjective R (pt '' (Z : Set P))ᶜ n (((singularPair R (pt '' (Z : Set P))ᶜ).iCycles n).hom z)
  have hnext : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => simp
    | succ m => simp
  have hcyc : ((singularPair R (pt '' (Z : Set P))ᶜ).d n (n - 1)).hom (((singularPairProj R (pt '' (Z : Set P))ᶜ).f n).hom' c) = 0 := by
    rw [hc]
    exact ConcreteCategory.congr_hom ((singularPair R (pt '' (Z : Set P))ᶜ).iCycles_d n (n - 1)) z
  have key : ∀ p, ∀ (hp : p ∈ Z), ((singularPair R ({⟨pt p, hpt p⟩}ᶜ : Set (V p))).d n
      (n - 1)).hom (((singularPairProj R _).f n).hom' (restr R (V p) n c)) = 0 := by
    intro p hp
    refine restr_cycle R V hVo hVd hVc p ({⟨pt p, hpt p⟩}ᶜ : Set (V p))
      (fun u hu h => ?_) n (n - 1) c hcyc
    exact hu ⟨p, hp, by rw [show u = ⟨pt p, hpt p⟩ from h]⟩
  let zp : ∀ p, p ∈ Z → (singularPair R ({⟨pt p, hpt p⟩}ᶜ : Set (V p))).cycles n := fun p hp =>
    (HomologicalComplex.cyclesMk (C := ModuleCat R)
      (singularPair R ({⟨pt p, hpt p⟩}ᶜ : Set (V p)))
      (((singularPairProj R _).f n).hom' (restr R (V p) n c)) (n - 1) hnext (key p hp) :)
  have hzp : ∀ p hp, ((singularPair R ({⟨pt p, hpt p⟩}ᶜ : Set (V p))).iCycles n).hom (zp p hp) =
      ((singularPairProj R _).f n).hom' (restr R (V p) n c) := fun p hp =>
    (HomologicalComplex.i_cyclesMk (C := ModuleCat R)
      (singularPair R ({⟨pt p, hpt p⟩}ᶜ : Set (V p)))
      (((singularPairProj R _).f n).hom' (restr R (V p) n c)) (n - 1) hnext (key p hp) :)
  have hmap : ∀ {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {B : Set Y} {B' : Set Y'}
      (f : C(Y, Y')) (hf : MapsTo f B B') (y : (singularPair R B).cycles n),
      (HomologicalComplex.homologyMap (pairMap R B B' f hf) n).hom
        (((singularPair R B).homologyπ n).hom y) =
      ((singularPair R B').homologyπ n).hom
        ((HomologicalComplex.cyclesMap (pairMap R B B' f hf) n).hom y) := by
    intro Y Y' _ _ B B' f hf y
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (pairMap R B B' f hf) n) y
  have hi : ∀ {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {B : Set Y} {B' : Set Y'}
      (f : C(Y, Y')) (hf : MapsTo f B B') (y : (singularPair R B).cycles n),
      ((singularPair R B').iCycles n).hom
        ((HomologicalComplex.cyclesMap (pairMap R B B' f hf) n).hom y) =
      ((pairMap R B B' f hf).f n).hom (((singularPair R B).iCycles n).hom y) := by
    intro Y Y' _ _ B B' f hf y
    exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (pairMap R B B' f hf) n) y
  have inj : ∀ {Y : Type} [TopologicalSpace Y] (B : Set Y),
      Function.Injective ((singularPair R B).iCycles n).hom := fun B =>
    (ModuleCat.mono_iff_injective _).1 inferInstance
  refine ⟨fun p => if hp : p ∈ Z then ((singularPair R _).homologyπ n).hom (zp p hp) else 0,
    fun p hp => ?_, ?_⟩
  · simp only [dif_pos hp]
    change (HomologicalComplex.homologyMap (pairMap R _ _ _
      (piece_point_mapsTo V hVd pt hpt p)) n).hom _ = _
    rw [hmap, hmap]
    refine congrArg _ (inj _ ?_)
    rw [hi, hi, hzp p hp, ← hc, proj_pairMap, proj_pairMap]
    have diff : ∀ c : singularChain R W n,
        relZero R ({pt p}ᶜ : Set W) n
          (push R n ⟨Subtype.val, continuous_subtype_val⟩ (restr R (V p) n c) -
            push R n (ContinuousMap.id W) c) := by
      intro c
      refine SmallChains.chain_induction R n (P := fun c => relZero R ({pt p}ᶜ : Set W) n
        (push R n ⟨Subtype.val, continuous_subtype_val⟩ (restr R (V p) n c) -
          push R n (ContinuousMap.id W) c)) ?_ ?_ ?_ c
      · simp only [relZero, map_zero, sub_zero]
      · intro x y hx hy
        simp only [relZero, map_add, map_sub] at hx hy ⊢
        rw [add_sub_add_comm, hx, hy, add_zero]
      · intro σ a
        by_cases h : ∀ u, σ u ∈ V p
        · rw [restr_single_mem R σ h, SmallChains.push_single, SmallChains.push_single]
          have e1 : (⟨Subtype.val, continuous_subtype_val⟩ : C(V p, W)).comp
              ⟨fun u => ⟨σ u, h u⟩, σ.continuous.subtype_mk _⟩ = (ContinuousMap.id W).comp σ := by
            ext u
            rfl
          rw [e1, sub_self]
          exact map_zero _
        · rw [restr_single_not R σ h, map_zero, zero_sub, SmallChains.push_single]
          obtain ⟨q, hq⟩ := simplex_mem V hVo hVd hVc n σ
          have hqp : q ≠ p := fun e => h (e ▸ hq)
          unfold relZero
          rw [map_neg, neg_eq_zero]
          refine singularPairProj_single_of_mem R _ n _ (fun u => ?_) a
          intro (hu : σ u = pt p)
          exact hqp (hVd q p _ (hq u) (hu ▸ hpt p))
    have := diff c
    unfold relZero at this
    rw [map_sub, sub_eq_zero] at this
    exact this
  · have e : ∀ p : {p // p ∈ Z},
        (HomologicalComplex.homologyMap (pairMap R _ _ _
          (piece_mapsTo V hVd pt hpt (Z : Set P) p.val p.property)) n).hom
          (if hp : p.val ∈ Z then ((singularPair R _).homologyπ n).hom (zp p.val hp) else 0) =
        ((singularPair R (pt '' (Z : Set P))ᶜ).homologyπ n).hom
          ((HomologicalComplex.cyclesMap (pairMap R _ (pt '' (Z : Set P))ᶜ _
            (piece_mapsTo V hVd pt hpt (Z : Set P) p.val p.property)) n).hom
            (zp p.val p.property)) := by
      intro p
      rw [dif_pos p.property, hmap]
    rw [Finset.sum_congr rfl (fun p _ => e p), ← map_sum]
    refine congrArg _ (inj _ ?_)
    rw [map_sum]
    have e2 : ∀ p : {p // p ∈ Z}, ((singularPair R (pt '' (Z : Set P))ᶜ).iCycles n).hom
        ((HomologicalComplex.cyclesMap (pairMap R _ (pt '' (Z : Set P))ᶜ _
          (piece_mapsTo V hVd pt hpt (Z : Set P) p.val p.property)) n).hom
          (zp p.val p.property)) =
        ((singularPairProj R (pt '' (Z : Set P))ᶜ).f n).hom'
          (push R n ⟨Subtype.val, continuous_subtype_val⟩ (restr R (V p.val) n c)) := by
      intro p
      rw [hi, hzp p.val p.property, proj_pairMap]
    rw [Finset.sum_congr rfl (fun p _ => e2 p), ← map_sum, ← hc]
    have diff : ∀ c : singularChain R W n,
        relZero R (pt '' (Z : Set P))ᶜ n
          ((∑ p ∈ Z.attach, push R n ⟨Subtype.val, continuous_subtype_val⟩
            (restr R (V p.val) n c)) - c) := by
      intro c
      refine SmallChains.chain_induction R n (P := fun c => relZero R (pt '' (Z : Set P))ᶜ n
        ((∑ p ∈ Z.attach, push R n ⟨Subtype.val, continuous_subtype_val⟩
          (restr R (V p.val) n c)) - c)) ?_ ?_ ?_ c
      · simp only [relZero, map_zero, Finset.sum_const_zero, sub_zero]
      · intro x y hx hy
        simp only [relZero, map_add, map_sub, Finset.sum_add_distrib] at hx hy ⊢
        rw [add_sub_add_comm, hx, hy, add_zero]
      · intro σ a
        obtain ⟨q, hq⟩ := simplex_mem V hVo hVd hVc n σ
        have hne : ∀ p, p ≠ q → ¬ ∀ u, σ u ∈ V p := by
          intro p hp h
          obtain ⟨u0⟩ := simplex_nonempty n
          exact hp (hVd p q _ (h u0) (hq u0))
        have hz : ∀ p : {p // p ∈ Z}, p.val ≠ q →
            push R n ⟨Subtype.val, continuous_subtype_val⟩
              (restr R (V p.val) n (single R σ a)) = 0 := by
          intro p hp
          rw [restr_single_not R σ (hne _ hp), map_zero]
        by_cases hqZ : q ∈ Z
        · rw [Finset.sum_eq_single (⟨q, hqZ⟩ : {p // p ∈ Z})
            (fun p _ hp => hz p (fun e => hp (Subtype.ext e)))
            (fun h => absurd (Finset.mem_attach _ _) h),
            restr_single_mem R σ hq, SmallChains.push_single]
          have e1 : (⟨Subtype.val, continuous_subtype_val⟩ : C(V q, W)).comp
              ⟨fun u => ⟨σ u, hq u⟩, σ.continuous.subtype_mk _⟩ = σ := by
            ext u
            rfl
          rw [e1, sub_self]
          exact map_zero _
        · rw [Finset.sum_eq_zero (fun p _ => hz p (fun e => hqZ (e ▸ p.property))), zero_sub]
          unfold relZero
          rw [map_neg, neg_eq_zero]
          refine singularPairProj_single_of_mem R _ n _ (fun u => ?_) a
          rintro ⟨p, hpZ, hpu⟩
          have : p = q := hVd p q (pt p) (hpt p) (hpu ▸ hq u)
          exact hqZ (this ▸ hpZ)
    have := diff c
    unfold relZero at this
    rw [map_sub, sub_eq_zero] at this
    exact this.symm

end Pieces

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
