import ImplicitAtlas.Specs.Full.FA.AugCornerStepCornerParts
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

/-!
# Cross-product compatibility for corner excision (`StepCornerExciseStatement`, part 1)

Given a base corner splitting relation `BaseCornerRel SA hv R t s hts I y0 c1 c0` and a local
class `v : ObsLine SA.atlas.lab (Finset.univ \ I) R`, taking the relative shuffle product with a
cycle representative of `v` yields `ProdCornerRel ... (pointCross (c1 ⊗ₜ v)) (pointCross (c0 ⊗ₜ v))`.
-/

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Classical TensorProduct

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts

section CrossHelpers

variable (R : Type) [CommRing R]
variable {U V N : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace N]

private theorem mapGenerator (A : Set U) (C : Set V) (f : C(U, V))
    (hf : Set.MapsTo f A C) (p : ℕ) (σ : C(HA.stdSimplex p, U)) (a : R) :
    ((pairMap R A C f hf).f p).hom
      (((singularPairProj R A).f p).hom' (Finsupp.single σ a)) =
    ((singularPairProj R C).f p).hom' (Finsupp.single (f.comp σ) a) := by
  have hs : (((singularFunctor R).map (X := TopCat.of U) (Y := TopCat.of V) f).f p).hom'
      (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
    unfold singularFunctor
    try simp only [AlternatingFaceMapComplex.map_f]
    show Finsupp.lmapDomain R R _ (Finsupp.single σ a) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [← hs]
  exact congrArg (fun u : (singularFunctor R).obj (TopCat.of U) ⟶ singularPair R C =>
    (u.f p).hom' (Finsupp.single σ a)) (pairMap_proj R A C f hf)

private theorem relativeInduction (A : Set U) (p : ℕ)
    {P : (singularPair R A).X p → Prop}
    (x : (singularPair R A).X p) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (σ : C(HA.stdSimplex p, U)) (r : R),
      P (((singularPairProj R A).f p).hom' (Finsupp.single σ r))) : P x := by
  obtain ⟨w, rfl⟩ := singularPairProj_surjective R A p x
  refine Finsupp.induction_linear (p := fun c : singularChain R U p =>
    P (((singularPairProj R A).f p).hom' c)) w ?_ ?_ hs
  · dsimp only; rwa [map_zero]
  · intro a b h k
    rw [map_add]
    exact ha _ _ h k

private theorem mapShuffle (A : Set U) (B : Set N) (C : Set V) (f : C(U, V))
    (hf : Set.MapsTo f A C) (p q : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) :
    ((pairMap R (relativeShuffleSet A B) (relativeShuffleSet C B)
      (f.prodMap (ContinuousMap.id N))
      (relativeShuffleSet_mapsTo f (ContinuousMap.id N) hf (fun _ h => h))).f (p + q)).hom
        (relativeShuffle R A B p q a b) =
    relativeShuffle R C B p q (((pairMap R A C f hf).f p).hom a) b := by
  induction a using relativeInduction R A p
  · simp
  · rename_i a a' h h'
    simp only [map_add, LinearMap.add_apply, h, h']
  · rename_i σ r
    induction b using relativeInduction R B q
    · simp
    · rename_i b b' h h'
      simp only [map_add, h, h']
    · rename_i τ s
      rw [mapGenerator, relativeShuffle_apply_single, relativeShuffle_apply_single, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mapGenerator]
      rfl

private theorem pairMap_comp_apply {W : Type} [TopologicalSpace W]
    {A : Set U} {B : Set V} {C : Set W}
    (f : C(U, V)) (hf : Set.MapsTo f A B)
    (g : C(V, W)) (hg : Set.MapsTo g B C) (p : ℕ)
    (x : (singularPair R A).X p) :
    ((pairMap R B C g hg).f p).hom (((pairMap R A B f hf).f p).hom x) =
      ((pairMap R A C (g.comp f) (hg.comp hf)).f p).hom x := by
  induction x using relativeInduction R A p
  · simp
  · rename_i a b ha hb
    simp only [map_add, ha, hb]
  · rename_i σ r
    rw [mapGenerator, mapGenerator, mapGenerator]
    rfl

private theorem pairMap_congr_apply {A : Set U} {B : Set V}
    (f g : C(U, V)) (hfg : f = g)
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) (p : ℕ)
    (x : (singularPair R A).X p) :
    ((pairMap R A B f hf).f p).hom x = ((pairMap R A B g hg).f p).hom x := by
  subst hfg
  rfl

private def castX {A A' : Set U} (h : A = A') (p : ℕ) :
    (singularPair R A).X p →ₗ[R] (singularPair R A').X p :=
  (eqToHom (congrArg (fun S => (singularPair R S).X p) h)).hom

private def castCycles {A A' : Set U} (h : A = A') (p : ℕ) :
    (singularPair R A).cycles p →ₗ[R] (singularPair R A').cycles p :=
  (eqToHom (congrArg (fun S => (singularPair R S).cycles p) h)).hom

private theorem castCycles_homologyπ {A A' : Set U} (h : A = A') (p : ℕ)
    (z : (singularPair R A).cycles p) :
    ((singularPair R A').homologyπ p).hom (castCycles R h p z) =
      relCast R (congrArg (fun S => (singularPair R S).homology p) h)
        (((singularPair R A).homologyπ p).hom z) := by
  subst h
  rfl

private theorem castCycles_iCycles {A A' : Set U} (h : A = A') (p : ℕ)
    (z : (singularPair R A).cycles p) :
    ((singularPair R A').iCycles p).hom (castCycles R h p z) =
      castX R h p (((singularPair R A).iCycles p).hom z) := by
  subst h
  rfl

private theorem castX_d {A A' : Set U} (h : A = A') (p q : ℕ)
    (x : (singularPair R A).X p) :
    ((singularPair R A').d p q).hom (castX R h p x) =
      castX R h q (((singularPair R A).d p q).hom x) := by
  subst h
  rfl

private theorem castX_pairMap {A A' : Set U} {C C' : Set V} (hA : A = A') (hC : C = C')
    (f : C(U, V)) (hf : Set.MapsTo f A C) (hf' : Set.MapsTo f A' C') (p : ℕ)
    (x : (singularPair R A).X p) :
    ((pairMap R A' C' f hf').f p).hom (castX R hA p x) =
      castX R hC p (((pairMap R A C f hf).f p).hom x) := by
  subst hA hC
  rfl

private theorem d_relCast_target {K : ChainComplex (ModuleCat.{0} R) ℕ} {p q q' : ℕ}
    (hq : q = q') (x : K.X p) (y : K.X q')
    (h : (K.d p q).hom x = relCast R (congrArg K.X hq.symm) y) :
    (K.d p q').hom x = y := by
  subst hq
  exact h

private theorem relativeShuffle_d_cycle (hL : RelativeShuffleLeibniz R)
    (A : Set U) (B : Set N) (n0 q : ℕ)
    (a : (singularPair R A).X (n0 + 1))
    (w : (singularPair R B).cycles q) :
    ((singularPair R (relativeShuffleSet A B)).d (n0 + 1 + q) (n0 + q)).hom
      (relativeShuffle R A B (n0 + 1) q a (((singularPair R B).iCycles q).hom w)) =
    relativeShuffle R A B n0 q
      (((singularPair R A).d (n0 + 1) n0).hom a)
      (((singularPair R B).iCycles q).hom w) := by
  cases q with
  | zero =>
    have h0 := (hL A B).2.2 n0 a (((singularPair R B).iCycles 0).hom w)
    exact d_relCast_target R (show n0 = n0 + 0 from rfl) _ _ h0
  | succ q' =>
    have hleib := (hL A B).1 n0 q' a (((singularPair R B).iCycles (q' + 1)).hom w)
    have hw0 : ((singularPair R B).d (q' + 1) q').hom'
        (((singularPair R B).iCycles (q' + 1)).hom w) = 0 :=
      congrArg (fun f : (singularPair R B).cycles (q' + 1) ⟶
          (singularPair R B).X q' => f.hom w)
        ((singularPair R B).iCycles_d (q' + 1) q')
    rw [hw0, map_zero, smul_zero, add_zero] at hleib
    exact d_relCast_target R (show n0 + 1 + q' = n0 + (q' + 1) by omega) _ _ hleib

theorem cornerSplitRel_pointCross (hL : RelativeShuffleLeibniz R)
    {Y M0 A : Type} [TopologicalSpace Y] [TopologicalSpace M0] [TopologicalSpace A]
    (y1 : Y) (y0 : M0) (a0 : A) (e0 : N)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (i0 : C(A, M0)) (hi0 : Set.MapsTo i0 ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0))
    (G : Set Y) (n1 n0 q : ℕ)
    (hf0p : Set.MapsTo (f0.prodMap (ContinuousMap.id N))
      ({(y0, e0)}ᶜ : Set (M0 × N)) ({(y1, e0)}ᶜ : Set (Y × N)))
    (hi0p : Set.MapsTo (i0.prodMap (ContinuousMap.id N))
      ({(a0, e0)}ᶜ : Set (A × N)) ({(y0, e0)}ᶜ : Set (M0 × N)))
    (c1 : (singularPair R ({y1}ᶜ : Set Y)).homology n1)
    (c0 : (singularPair R ({a0}ᶜ : Set A)).homology n0)
    (v : pointH R e0 q)
    (hrel : CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1 n0 c1 c0) :
    CornerSplitRel R (y1, e0) (y0, e0) (a0, e0)
      (f0.prodMap (ContinuousMap.id N)) hf0p
      (i0.prodMap (ContinuousMap.id N)) hi0p
      (G ×ˢ (Set.univ : Set N)) (n1 + q) (n0 + q)
      (pointCross R hL y1 e0 n1 q (c1 ⊗ₜ[R] v))
      (pointCross R hL a0 e0 n0 q (c0 ⊗ₜ[R] v)) := by
  obtain ⟨z1, a, b, z0, hz1, hz0, hsum, hdiff⟩ := hrel
  obtain ⟨w, hw⟩ := LocalProduct.class_surjective (singularPair R ({e0}ᶜ : Set N)) q v
  let jG : C(↥G, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let hjG : Set.MapsTo jG (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({y1}ᶜ : Set Y) :=
    fun _ h => h
  let jGp : C(↥(G ×ˢ (Set.univ : Set N)), Y × N) := ⟨Subtype.val, continuous_subtype_val⟩
  let hjGp : Set.MapsTo jGp
      (Subtype.val ⁻¹' ({(y1, e0)}ᶜ : Set (Y × N)) : Set ↥(G ×ˢ (Set.univ : Set N)))
      ({(y1, e0)}ᶜ : Set (Y × N)) :=
    fun _ h => h
  let φG : C(↥G × N, ↥(G ×ˢ (Set.univ : Set N))) :=
    ⟨fun p => ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩,
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).subtype_mk _⟩
  have hφG : Set.MapsTo φG
      (relativeShuffleSet (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({e0}ᶜ : Set N))
      (Subtype.val ⁻¹' ({(y1, e0)}ᶜ : Set (Y × N)) : Set ↥(G ×ˢ (Set.univ : Set N))) := by
    rintro ⟨g, e⟩ hge heq
    have hpair : (g.1, e) = (y1, e0) := Set.mem_singleton_iff.mp heq
    obtain ⟨hg1, he1⟩ := Prod.ext_iff.mp hpair
    rcases hge with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 (Set.mem_singleton_iff.mpr hg1)
    · exact h2 (Set.mem_singleton_iff.mpr he1)
  let hS1 : relativeShuffleSet ({y1}ᶜ : Set Y) ({e0}ᶜ : Set N) = ({(y1, e0)}ᶜ : Set (Y × N)) :=
    pointShuffleSet y1 e0
  let hS0 : relativeShuffleSet ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N) = ({(y0, e0)}ᶜ : Set (M0 × N)) :=
    pointShuffleSet y0 e0
  let hSA : relativeShuffleSet ({a0}ᶜ : Set A) ({e0}ᶜ : Set N) = ({(a0, e0)}ᶜ : Set (A × N)) :=
    pointShuffleSet a0 e0
  let z1_p := castCycles R hS1 (n1 + q) (LocalProduct.shuffleCycle R ({y1}ᶜ : Set Y) ({e0}ᶜ : Set N) n1 q hL z1 w)
  let z0_p := castCycles R hSA (n0 + q) (LocalProduct.shuffleCycle R ({a0}ᶜ : Set A) ({e0}ᶜ : Set N) n0 q hL z0 w)
  let a_p := castX R hS0 (n1 + q)
    (relativeShuffle R ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N) n1 q a (((singularPair R ({e0}ᶜ : Set N)).iCycles q).hom w))
  let b_p := ((pairMap R _ _ φG hφG).f (n1 + q)).hom
    (relativeShuffle R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({e0}ᶜ : Set N) n1 q b
      (((singularPair R ({e0}ᶜ : Set N)).iCycles q).hom w))
  refine ⟨z1_p, a_p, b_p, z0_p, ?_, ?_, ?_, ?_⟩
  · -- homologyπ z1_p = pointCross (c1 ⊗ₜ v)
    rw [← hz1, ← hw, pointCross_rep]
    exact castCycles_homologyπ R hS1 (n1 + q) _
  · -- homologyπ z0_p = pointCross (c0 ⊗ₜ v)
    rw [← hz0, ← hw, pointCross_rep]
    exact castCycles_homologyπ R hSA (n0 + q) _
  · -- iCycles z1_p = pairMap (f0 × id) a_p + pairMap jGp b_p
    rw [castCycles_iCycles, LocalProduct.shuffleCycle_rep, hsum]
    have hadd : relativeShuffle R ({y1}ᶜ : Set Y) ({e0}ᶜ : Set N) n1 q
        (((pairMap R ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y) f0 hf0).f n1).hom a +
         ((pairMap R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({y1}ᶜ : Set Y) jG hjG).f n1).hom b)
        (((singularPair R ({e0}ᶜ : Set N)).iCycles q).hom w) =
      relativeShuffle R ({y1}ᶜ : Set Y) ({e0}ᶜ : Set N) n1 q
        (((pairMap R ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y) f0 hf0).f n1).hom a)
        (((singularPair R ({e0}ᶜ : Set N)).iCycles q).hom w) +
      relativeShuffle R ({y1}ᶜ : Set Y) ({e0}ᶜ : Set N) n1 q
        (((pairMap R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({y1}ᶜ : Set Y) jG hjG).f n1).hom b)
        (((singularPair R ({e0}ᶜ : Set N)).iCycles q).hom w) := by
      simp only [map_add, LinearMap.add_apply]
    rw [hadd, map_add]
    congr 1
    · rw [castX_pairMap R hS0 hS1 (f0.prodMap (ContinuousMap.id N))
        (relativeShuffleSet_mapsTo f0 (ContinuousMap.id N) hf0 (fun _ h => h)) hf0p (n1 + q)]
      congr 1
      exact (mapShuffle R ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N) ({y1}ᶜ : Set Y) f0 hf0 n1 q a _).symm
    · rw [pairMap_comp_apply R φG hφG jGp hjGp (n1 + q)]
      have hcomp : jGp.comp φG = jG.prodMap (ContinuousMap.id N) := by
        ext ⟨g, e⟩ <;> rfl
      rw [pairMap_congr_apply R (jGp.comp φG) (jG.prodMap (ContinuousMap.id N)) hcomp
        (hjGp.comp hφG)
        (by rw [← hS1]; exact relativeShuffleSet_mapsTo jG (ContinuousMap.id N) hjG (fun _ h => h))
        (n1 + q)]
      have hcast : ∀ {D : Set (↥G × N)} {C C' : Set (Y × N)} (hC : C = C')
          (f : C(↥G × N, Y × N)) (hf : Set.MapsTo f D C) (hf' : Set.MapsTo f D C')
          (x : (singularPair R D).X (n1 + q)),
          ((pairMap R D C' f hf').f (n1 + q)).hom x =
            castX R hC (n1 + q) (((pairMap R D C f hf).f (n1 + q)).hom x) := by
        intro D C C' hC; subst hC; intros; rfl
      rw [hcast hS1 (jG.prodMap (ContinuousMap.id N))
        (relativeShuffleSet_mapsTo jG (ContinuousMap.id N) hjG (fun _ h => h)) _ _]
      congr 1
      exact (mapShuffle R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({e0}ᶜ : Set N) ({y1}ᶜ : Set Y)
        jG hjG n1 q b _).symm
  · -- d (n1 + q) (n0 + q) a_p = pairMap (i0 × id) (iCycles z0_p)
    rw [castX_d, castCycles_iCycles, LocalProduct.shuffleCycle_rep,
      castX_pairMap R hSA hS0 (i0.prodMap (ContinuousMap.id N))
        (relativeShuffleSet_mapsTo i0 (ContinuousMap.id N) hi0 (fun _ h => h)) hi0p (n0 + q)]
    congr 1
    rw [mapShuffle R ({a0}ᶜ : Set A) ({e0}ᶜ : Set N) ({y0}ᶜ : Set M0) i0 hi0 n0 q _ _]
    by_cases hstep : n1 = n0 + 1
    · subst hstep
      rw [relativeShuffle_d_cycle R hL ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N) n0 q a w, hdiff]
    · have hsh1 : ¬ (ComplexShape.down ℕ).Rel n1 n0 := by
        simp [ComplexShape.down_Rel]
        omega
      have hsh2 : ¬ (ComplexShape.down ℕ).Rel (n1 + q) (n0 + q) := by
        simp [ComplexShape.down_Rel]
        omega
      have hd1 : ((singularPair R ({y0}ᶜ : Set M0)).d n1 n0).hom a = 0 := by
        rw [(singularPair R ({y0}ᶜ : Set M0)).shape n1 n0 hsh1]; rfl
      have hd2 : ((singularPair R (relativeShuffleSet ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N))).d
          (n1 + q) (n0 + q)).hom
            (relativeShuffle R ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N) n1 q a
              (((singularPair R ({e0}ᶜ : Set N)).iCycles q).hom w)) = 0 := by
        rw [(singularPair R (relativeShuffleSet ({y0}ᶜ : Set M0) ({e0}ᶜ : Set N))).shape
          (n1 + q) (n0 + q) hsh2]; rfl
      rw [hd2, ← hdiff, hd1, map_zero, LinearMap.zero_apply]

theorem baseCornerRel_pointCross
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
    [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
    (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (t s : S) (hts : t < s)
    (I : Finset ι) (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (u1 : GA.NormalProductLaws (closedAtlas SA hv s) R)
    (u0 : GA.NormalProductLaws (closedAtlas SA hv t) R)
    (c1 : GA.boundaryLine (closedAtlas SA hv s) I
      (inclBd SA hv t s hts I y0).val (inclBd SA hv t s hts I y0).property R)
    (c0 : GA.boundaryLine (closedAtlas SA hv t) I y0.val y0.property R)
    (v : GA.ObsLine SA.atlas.lab (Finset.univ \ I) R)
    (hrel : BaseCornerRel SA hv R t s hts I y0 c1 c0) :
    ProdCornerRel SA hv R t s hts I y0
      (HA.pointCross R u1.leibniz (inclBd SA hv t s hts I y0)
        (0 : GA.E SA.atlas.lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv s) I - 1)
        (GA.dimE SA.atlas.lab (Finset.univ \ I)) (c1 ⊗ₜ[R] v))
      (HA.pointCross R u0.leibniz y0
        (0 : GA.E SA.atlas.lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv t) I - 1)
        (GA.dimE SA.atlas.lab (Finset.univ \ I)) (c0 ⊗ₜ[R] v)) := by
  exact cornerSplitRel_pointCross (N := GA.E SA.atlas.lab (Finset.univ \ I)) R u0.leibniz
    (inclBd SA hv t s hts I y0) y0.val y0 (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (faceIncl SA hv t s hts I) _
    ⟨fun x : GA.BoundaryRegular (closedAtlas SA hv t) I => x.val, continuous_subtype_val⟩ _
    (otherFaces SA hv t s hts I)
    (GA.regDim (closedAtlas SA hv s) I - 1)
    (GA.regDim (closedAtlas SA hv t) I - 1)
    (GA.dimE SA.atlas.lab (Finset.univ \ I))
    _ _ c1 c0 v hrel

end CrossHelpers

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise

end
