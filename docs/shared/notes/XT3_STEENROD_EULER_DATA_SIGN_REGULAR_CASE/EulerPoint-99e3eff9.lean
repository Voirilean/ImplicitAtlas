import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

/-- A relative class with empty support vanishes by a refinement to the marked family. -/
theorem rel_zero {X R : Type} [TopologicalSpace X] [CommRing R]
    {F : HA.OpenModule R X} {A : Opens X} (hall : ∀ x : X, x ∈ A)
    {p : ℕ} (a : RelCechH F A p) : a = 0 := by
  obtain ⟨V, c, hc, rfl⟩ := Data.exists_relClass a
  let W : PairCover X A := {
    cover := ⟨↥V.sub, fun i => V.cover.set i.val, fun x => by
      obtain ⟨i, hi, hx⟩ := V.sub_covers x (hall x)
      exact ⟨⟨i, hi⟩, hx⟩⟩
    sub := Set.univ
    sub_le := fun i _ => V.sub_le _ i.property
    sub_covers := fun x hx => by
      obtain ⟨i, hi, h⟩ := V.sub_covers x hx
      exact ⟨⟨i, hi⟩, trivial, h⟩ }
  let m : PairCoverMap (ContinuousMap.id X) V W :=
    ⟨Subtype.val, fun _ _ h => h, fun i _ => i.property⟩
  have hz : m.pull (idCoeff F) p c = 0 :=
    funext fun t => (m.pull_cocycles (idCoeff F) p c hc).2 t (fun _ => trivial)
  rw [← Data.relClass_pull m c hc]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact (congrArg (relIn F A p W) hz).trans (map_zero _)

/-- Empty spaces have no orientation cohomology, including in negative degree. -/
theorem empty_orientation {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [CommRing R] [IsEmpty X] (O : GA.OrientationSystem X R) (D : Set X) (q : ℤ) :
    Subsingleton (HA.compactCechH (VA.orientationComplex O D) q) := by
  have hs := ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf O D
  exact ImplicitAtlas.Full.XP.cech_norm_vanish R X (VA.orientationSections O D)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _ hs)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKThree (VA.vanishingOpen O D))
    (fun x => isEmptyElim x) q

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {ι : Type} (s : VFC.Sec n r E)

/-- Regularity of the section implies regularity of the entire zero-obstruction chart. -/
theorem regular_zero_chart {k : ι → ℕ} (D : Thickening n r E k) (hs : VFC.regular s) :
    thickRegular s D ∅ = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  have hp : p.val.2 = 0 := Subsingleton.elim _ _
  have hx : p.val.1 ∈ VFC.zeros s := by
    apply (thick_empty s D p.val.1).mp
    rw [← hp]
    exact p.property
  let f := fun u : VFC.Rn n =>
    let y := (chartAt (VFC.Rn n) p.val.1).symm u
    (trivializationAt (VFC.Rn r) E p.val.1 (TotalSpace.mk' (VFC.Rn r) y (s y))).2
  let x := chartAt (VFC.Rn n) p.val.1 p.val.1
  let L := ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs k ∅)
  have he (y : B) (e : Obs k ∅) : thickEq s D ∅ y e = s y := by
    rw [Subsingleton.elim e 0, thickEq_zero]
  rw [mem_thickRegular]
  unfold thickVertical
  simp only [he]
  change Function.Surjective (fderiv ℝ (f ∘ L) (x, p.val.2))
  intro w
  obtain ⟨u, hu⟩ := hs _ hx w
  change fderiv ℝ f x u = w at hu
  by_cases hd : DifferentiableAt ℝ f x
  · have h := hd.hasFDerivAt.comp (x, p.val.2) L.hasFDerivAt
    exact ⟨(u, 0), by rw [h.fderiv]; exact hu⟩
  · rw [fderiv_zero_of_not_differentiableAt hd] at hu
    exact ⟨0, (map_zero _).trans hu⟩

variable [T2Space B] [DecidableEq ι] [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)

/-- Pardon, (5.3.2) and Lemma 5.2.6. The empty finite subatlas is covering. -/
theorem empty_covers (hs : VFC.regular s) :
    GA.CoversBy A.toGA (↑(∅ : Finset ι) : Set ι) := by
  have hr : A.toGA.charts.reg ∅ = Set.univ :=
    regular_zero_chart s (toThickening A.datum) hs
  intro x
  refine ⟨∅, by simp, A.toGA.base x, ?_, (A.toGA.compatible.1 ∅ _ _).2 rfl⟩
  rw [hr]
  trivial

theorem zero_functional (R : Type) [CommRing R] (hz : VFC.zeros s = ∅)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R)
    (v : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R) :
    v = 0 := by
  letI : IsEmpty ↥(VFC.zeros s) := ⟨fun x => (show x.val ∈ (∅ : Set B) from hz ▸ x.property).elim⟩
  letI := empty_orientation O A.toGA.boundary ((n : ℤ) - r)
  exact LinearMap.ext fun a => (congrArg v (Subsingleton.elim a 0)).trans (map_zero _)

/-- The whole Euler comparison in the empty case holds for every sign. -/
theorem empty_case (R : Type) [CommRing R] (hz : VFC.zeros s = ∅) (σ : ℤˣ) :
    VirtualEulerStatement R s A σ := by
  intro l O θ e hθ hframe he h v hv
  have hv0 := zero_functional s A R hz O v
  refine ⟨fun _ => hv0, ?_⟩
  intro p hp U hU τ hτ μ hμ ψ hψ Φ hΦ α c hc a a' ha hres
  have hc0 : c = 0 := by
    apply rel_zero
    rintro z ⟨x, _⟩
    exact (show x.val ∈ (∅ : Set B) from hz ▸ x.property).elim
  rw [hv0, hc0, map_zero, map_zero, smul_zero]
  rfl

section CupPull

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relClass)

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A : Opens X} {A' : Opens Y} (f : C(X,Y))

/-- Realize a relative pullback on any compatible pair cover, including one
without duplicated marked indices. -/
theorem pull_on_pair (hf : ∀ x ∈ A, f x ∈ A') (φ : F'.Hom (HA.directOpen f F))
    {p : ℕ} {V : PairCover Y A'} {W : PairCover X A}
    (m : PairCoverMap f V W) (c : HA.CechCochains F' V.cover p) (hc : c ∈ relCocycles F' V p) :
    relPull f hf φ p (relClass F' A' p V c hc) =
      relClass F A p W (m.pull φ p c) (m.pull_cocycles φ p c hc) := by
  classical
  let T := PairCover.comap f hf V
  let g : W.cover.ι → T.cover.ι := fun b => if h : b ∈ W.sub then
    Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ else Sum.inl (m.toFun b)
  let k : PairCoverMap (ContinuousMap.id X) T W := {
    toFun := g
    le := by
      intro b x hx
      change x ∈ T.cover.set (g b)
      by_cases h : b ∈ W.sub
      · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
        exact ⟨m.le b hx, W.sub_le b h hx⟩
      · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
        exact m.le b hx
    maps_sub := by
      intro b h
      rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      exact ⟨_, rfl⟩ }
  let k₀ := PairCover.comapMap f hf V
  have he : (fun b => k₀.toFun (k.toFun b)) = m.toFun := by
    funext b
    change k₀.toFun (g b) = _
    by_cases h : b ∈ W.sub
    · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      rfl
    · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
      rfl
  have hle : ∀ b, W.cover.set b ≤ preOpen f (V.cover.set (k₀.toFun (k.toFun b))) :=
    fun b x hx => k₀.le _ (k.le b hx)
  have hc' : k.pull (idCoeff F) p (k₀.pull φ p c) = m.pull φ p c := by
    refine Eq.trans ?_ (LinearMap.congr_fun (pairPull_index_congr f φ V.cover W.cover
      _ _ hle m.le he p) c)
    funext t
    exact F.res_res_apply _ _ _
  rw [relPull_relClass, ← Data.relClass_pull k]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn F A p W) hc'))

/-- For an exact inverse image of the marked open, keep the old ordered
index set; in particular the two faces are pulled back in the same order. -/
def exactCover (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') : PairCover X A where
  cover := V.cover.comap f
  sub := V.sub
  sub_le i hi x hx := (h x).mpr (V.sub_le i hi hx)
  sub_covers x hx := V.sub_covers (f x) ((h x).mp hx)

theorem cup_pull (h : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F'.Hom (HA.directOpen f F)) (γ : G'.Hom (HA.directOpen f G))
    (η : H'.Hom (HA.directOpen f H))
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (pair' : ∀ U : Opens Y, F'.obj U →ₗ[R] G'.obj U →ₗ[R] H'.obj U)
    (hnat : ∀ (V : Opens Y) (u : F'.obj V) (v : G'.obj V),
      (η.app (op V)).hom (pair' V u v) =
        pair (preOpen f V) ((φ.app (op V)).hom u) ((γ.app (op V)).hom v))
    {p q m : ℕ} {hm : p + q = m} {a : RelCechH F' ⊥ p} {b : RelCechH G' A' q}
    {c : RelCechH H' A' m} (hc : IsCupProduct pair' hm a b c) :
    IsCupProduct pair hm
      (relPull f (A := ⊥) (A' := ⊥) (fun _ h => h) φ p a)
      (relPull f (A := A) (A' := A') (fun x => (h x).mp) γ q b)
      (relPull f (A := A) (A' := A') (fun x => (h x).mp) η m c) := by
  obtain ⟨V, ord, a₀, ha, b₀, hb, c₀, hc₀, rfl, rfl, rfl, he⟩ := hc
  let W := exactCover f V h
  let k : PairCoverMap f V W := ⟨id, fun _ _ hx => hx, fun _ hx => hx⟩
  let k' : PairCoverMap f V.forget W.forget := ⟨id, fun _ _ hx => hx, fun _ hx => hx⟩
  refine ⟨W, ord, _, k'.pull_cocycles φ p a₀ ha, _, k.pull_cocycles γ q b₀ hb,
    _, k.pull_cocycles η m c₀ hc₀, pull_on_pair f _ φ k' a₀ ha,
    pull_on_pair f _ γ k b₀ hb, pull_on_pair f _ η k c₀ hc₀, ?_⟩
  intro t ht
  let P := HA.cechPatch V.cover t
  let Q := HA.cechPatch V.cover (t ∘ frontFace hm)
  let T := HA.cechPatch V.cover (t ∘ backFace hm)
  have hQ : P ≤ Q := fun _ hx i => hx (frontFace hm i)
  have hT : P ≤ T := fun _ hx i => hx (backFace hm i)
  have pull_val {D : HA.OpenModule R X} {D' : HA.OpenModule R Y}
      (δ : D'.Hom (HA.directOpen f D)) {n : ℕ} (d : HA.CechCochains D' V.cover n)
      (s : Fin (n+1) → V.cover.ι) :
      k.pull δ n d s = (δ.app (op (HA.cechPatch V.cover s))).hom (d s) := by
    exact D.res_self_apply _ _
  change k.pull η m c₀ t = pair (preOpen f P)
    ((F.res (preOpen f Q) (preOpen f P) (fun _ hx => hQ hx)).hom
      (k.pull φ p a₀ (t ∘ frontFace hm)))
    ((G.res (preOpen f T) (preOpen f P) (fun _ hx => hT hx)).hom
      (k.pull γ q b₀ (t ∘ backFace hm)))
  rw [pull_val, pull_val, pull_val, he t ht, hnat, coeff_res f φ, coeff_res f γ]

end CupPull

section Support

open ImplicitAtlas.Full.XP.CechOpenBasics

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)

/-- Order the marked vertices of the first support before the other vertices. -/
theorem marked_order {I : Type} (S : Set I) :
    ∃ (_ : LinearOrder I), ∀ i j : I, i ≤ j → j ∈ S → i ∈ S := by
  classical
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let k : I → ℕ := fun i => if i ∈ S then 0 else 1
  let f : I → ℕ ×ₗ I := fun i => toLex (k i, i)
  have hi : Function.Injective f := fun _ _ h => congrArg (fun a => (ofLex a).2) h
  refine ⟨LinearOrder.lift' f hi, ?_⟩
  intro i j hij hj
  have hle : k i ≤ k j := by
    change toLex (k i, i) ≤ toLex (k j, j) at hij
    exact (Prod.Lex.le_iff.mp hij).elim le_of_lt (fun h => le_of_eq h.1)
  by_contra h
  simp only [k, if_neg h, if_pos hj] at hle
  omega

/-- On a simplex in the union of the marked subfamilies, the front face
is marked for the first class or the back face is marked for the second. -/
theorem cup_union_vanish (V : HA.OpenCechCover X) [LinearOrder V.ι]
    {S T : Set V.ι} (hS : ∀ i j : V.ι, i ≤ j → j ∈ S → i ∈ S)
    (a : HA.CechCochains F V p) (b : HA.CechCochains G V q)
    (ha : a ∈ relVanishing F V S p) (hb : b ∈ relVanishing G V T q) :
    Data.cupAlt pair V hm a b ∈ relVanishing H V (S ∪ T) m := by
  intro t ht
  rw [Data.cupAlt_apply]
  split_ifs with hi
  · let z := t ∘ Tuple.sort t
    have hz : Monotone z := Tuple.monotone_sort t
    let k : Fin (m + 1) := ⟨p, by omega⟩
    have h0 : Data.cupRaw pair V hm a b z = 0 := by
      by_cases h : z k ∈ S
      · have h₁ : a (z ∘ frontFace hm) = 0 :=
          ha _ (fun i => hS _ _ (hz (show frontFace hm i ≤ k from
            Fin.le_def.mpr (by simp only [frontFace, k]; omega))) h)
        unfold Data.cupRaw pull
        rw [h₁, map_zero, map_zero, LinearMap.zero_apply]
      · have h₂ : b (z ∘ backFace hm) = 0 := by
          apply hb
          intro i
          have hu : z (backFace hm i) ∈ S ∪ T := ht _
          exact hu.resolve_left fun h' => h (hS _ _ (hz (show k ≤ backFace hm i from
            Fin.le_def.mpr (by simp only [backFace, k]; omega))) h')
        unfold Data.cupRaw pull
        rw [h₂, map_zero, map_zero]
    unfold pull
    rw [h0, map_zero, smul_zero]
  · rfl

/-- A cup representative whose support is contained in the intersection
of the two given supports. Forgetting the first support recovers an ordered
cup product in exactly the sense used by the locked statement. -/
theorem supported_cup {A D : Opens X}
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    (α : RelCechH F A p) (β : RelCechH G D q) :
    ∃ c : RelCechH H (A ⊔ D) m, IsCupProduct pair hm
      (relPull (ContinuousMap.id X) (A := ⊥) (A' := A) (fun _ h => h.elim) (idCoeff F) p α)
      β (relPull (ContinuousMap.id X) (A := D) (A' := A ⊔ D)
        (fun _ h => Or.inr h) (idCoeff H) m c) := by
  obtain ⟨V, a, ha, rfl⟩ := Data.exists_relClass α
  obtain ⟨W, b, hb, rfl⟩ := Data.exists_relClass β
  let P := Data.prodPair V.cover W
  let S : Set P.cover.ι := {i | i.1 ∈ V.sub}
  let Q : PairCover X (A ⊔ D) := {
    cover := P.cover
    sub := S ∪ P.sub
    sub_le := by
      intro i hi x hx
      rcases hi with h | h
      · exact Or.inl (V.sub_le i.1 h hx.1)
      · exact Or.inr (P.sub_le i h hx)
    sub_covers := by
      intro x hx
      rcases hx with h | h
      · obtain ⟨i, hi, hxi⟩ := V.sub_covers x h
        obtain ⟨j, hxj⟩ := W.cover.covers x
        exact ⟨(i, j), Or.inl hi, hxi, hxj⟩
      · obtain ⟨j, hj, hxj⟩ := P.sub_covers x h
        exact ⟨j, Or.inr hj, hxj⟩ }
  let u : PairCoverMap (ContinuousMap.id X) V P.forget := Data.prodPairFst V W
  let v := Data.prodPairSnd V.cover W
  let w : PairCoverMap (ContinuousMap.id X) Q P := ⟨id, fun _ _ h => h, fun _ h => Or.inr h⟩
  let a' := u.pull (idCoeff F) p a
  let b' := v.pull (idCoeff G) q b
  have h₁ := u.pull_cocycles (idCoeff F) p a ha
  have h₂ := v.pull_cocycles (idCoeff G) q b hb
  have hS : a' ∈ relVanishing F P.cover S p := by
    intro t ht
    have hz : a (u.toFun ∘ t) = 0 := ha.2 _ ht
    change (F.res _ _ _).hom (a (u.toFun ∘ t)) = 0
    rw [hz, map_zero]
  obtain ⟨ord, hord⟩ := marked_order S
  let c := Data.cupAlt pair P.cover hm a' b'
  have hc : c ∈ relCocycles H Q m :=
    ⟨⟨Data.cupAlt_mem pair P.cover hm a' b',
      Data.cupAlt_cocycle pair P.cover hm a' b' hpair h₁.1.2 h₂.1.2⟩,
      cup_union_vanish pair hm P.cover (T := P.sub) hord a' b' hS h₂.2⟩
  refine ⟨relClass H _ m Q c hc, P, ord, a', h₁, b', h₂, _, w.pull_cocycles (idCoeff H) m c hc,
    pull_on_pair _ _ _ u a ha, (Data.relClass_pull v b hb).symm, pull_on_pair _ _ _ w c hc, ?_⟩
  intro t ht
  have he : w.pull (idCoeff H) m c t = c t := H.res_self_apply _ _
  exact he.trans (Data.cupAlt_strictMono pair P.cover hm a' b' t ht)

end Support

section Orders

open ImplicitAtlas.Full.XP.CechOpenBasics

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

theorem alt_ext {V : HA.OpenCechCover X} [LinearOrder V.ι]
    {c d : HA.CechCochains H V m} (hc : c ∈ HA.cechAlt H V m)
    (hd : d ∈ HA.cechAlt H V m) (he : ∀ t, StrictMono t → c t = d t) : c = d := by
  funext t
  by_cases ht : Function.Injective t
  · have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have h1 := hc.2 (Tuple.sort t) t
    rw [he _ hs, hd.2] at h1
    have h2 := congrArg (fun y => ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • y) h1
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h2
    exact h2.symm
  · rw [hc.1 t ht, hd.1 t ht]

variable {A : Opens X} (V : PairCover X A)
    (a : HA.CechCochains F V.cover p) (ha : a ∈ relCocycles F V.forget p)
    (b : HA.CechCochains G V.cover q) (hb : b ∈ relCocycles G V q)

include ha hb hpair in
theorem ordered_mem [LinearOrder V.cover.ι] :
    Data.cupAlt pair V.cover hm a b ∈ relCocycles H V m :=
  ⟨⟨Data.cupAlt_mem pair V.cover hm a b, Data.cupAlt_cocycle pair V.cover hm a b
    hpair ha.1.2 hb.1.2⟩, Data.cupAlt_vanishing pair V.cover hm a b V.sub hb.2⟩

def doubleCover : PairCover X A where
  cover := {
    ι := V.cover.ι ⊕ₗ V.cover.ι
    set := fun i => V.cover.set (Sum.elim id id (ofLex i))
    covers := fun x => by
      obtain ⟨i, hi⟩ := V.cover.covers x
      exact ⟨toLex (Sum.inl i), hi⟩ }
  sub := {i | Sum.elim id id (ofLex i) ∈ V.sub}
  sub_le := fun i hi => V.sub_le _ hi
  sub_covers := fun x hx => by
    obtain ⟨i, hi, hix⟩ := V.sub_covers x hx
    exact ⟨toLex (Sum.inl i), hi, hix⟩

def foldCover : PairCoverMap (ContinuousMap.id X) V (doubleCover V) :=
  ⟨fun i => Sum.elim id id (ofLex i), fun _ _ h => h, fun _ h => h⟩

def foldOpen : PairCoverMap (ContinuousMap.id X) V.forget (doubleCover V).forget :=
  ⟨(foldCover V).toFun, fun _ _ h => h, fun _ h => h⟩

theorem sum_orders {I J : Type} (l : LinearOrder I) (r : LinearOrder J) :
    ∃ (o : LinearOrder (I ⊕ₗ J)),
      @StrictMono I (I ⊕ₗ J) l.toPreorder o.toPreorder (fun i : I => toLex (Sum.inl i : I ⊕ J)) ∧
      @StrictMono J (I ⊕ₗ J) r.toPreorder o.toPreorder (fun i : J => toLex (Sum.inr i : I ⊕ J)) := by
  exact ⟨inferInstance, fun _ _ h => Sum.Lex.inl h, fun _ _ h => Sum.Lex.inr h⟩

def copyCover (side : Bool) : PairCoverMap (ContinuousMap.id X) (doubleCover V) V :=
  match side with
  | false => ⟨fun i => toLex (Sum.inl i), fun _ _ h => h, fun _ h => h⟩
  | true => ⟨fun i => toLex (Sum.inr i), fun _ _ h => h, fun _ h => h⟩

include ha hb hpair in
theorem copy_cup [LinearOrder V.cover.ι] [LinearOrder (doubleCover V).cover.ι] (side : Bool)
    (he : StrictMono (copyCover V side).toFun) :
    (copyCover V side).pull (idCoeff H) m
      (Data.cupAlt pair (doubleCover V).cover hm
        ((foldOpen V).pull (idCoeff F) p a) ((foldCover V).pull (idCoeff G) q b)) =
      Data.cupAlt pair V.cover hm a b := by
  have hc := ordered_mem pair hm hpair (doubleCover V) _
    ((foldOpen V).pull_cocycles (idCoeff F) p a ha) _
    ((foldCover V).pull_cocycles (idCoeff G) q b hb)
  refine alt_ext ((copyCover V side).pull_cocycles (idCoeff H) m _ hc).1.1
    (Data.cupAlt_mem pair V.cover hm a b) (fun t ht => ?_)
  rw [Data.cupAlt_strictMono pair V.cover hm a b t ht]
  let k := copyCover V side
  let a' := (foldOpen V).pull (idCoeff F) p a
  let b' := (foldCover V).pull (idCoeff G) q b
  have eq := Data.cupAlt_strictMono pair (doubleCover V).cover hm a' b'
    (k.toFun ∘ t) (he.comp ht)
  change (H.res (HA.cechPatch (doubleCover V).cover (k.toFun ∘ t)) (HA.cechPatch V.cover t) _).hom
    (Data.cupAlt pair (doubleCover V).cover hm a' b' (k.toFun ∘ t)) = _
  rw [eq]
  dsimp only [k, a', b', Data.cupRaw, pull]
  let P := HA.cechPatch V.cover t
  let Q := HA.cechPatch V.cover (t ∘ frontFace hm)
  let W := HA.cechPatch V.cover (t ∘ backFace hm)
  have hQ : P ≤ Q := fun _ hx i => hx (frontFace hm i)
  have hW : P ≤ W := fun _ hx i => hx (backFace hm i)
  cases side <;>
    change (H.res P P le_rfl).hom (pair P
      ((F.res Q P hQ).hom ((F.res Q Q le_rfl).hom (a (t ∘ frontFace hm))))
      ((G.res W P hW).hom ((G.res W W le_rfl).hom (b (t ∘ backFace hm))))) = _ <;>
    rw [H.res_self_apply, F.res_self_apply, G.res_self_apply]

def cupClass (l : LinearOrder V.cover.ι) : RelCechH H A m :=
  relClass H A m V _ (ordered_mem pair hm hpair V a ha b hb)

include ha hb hpair in
theorem cup_order (l r : LinearOrder V.cover.ι) :
    cupClass pair hm hpair V a ha b hb l = cupClass pair hm hpair V a ha b hb r := by
  obtain ⟨o, hl, hr⟩ := sum_orders l r
  letI : LinearOrder (doubleCover V).cover.ι := o
  let c := Data.cupAlt pair (doubleCover V).cover hm
        ((foldOpen V).pull (idCoeff F) p a) ((foldCover V).pull (idCoeff G) q b)
  have hc : c ∈ relCocycles H (doubleCover V) m := ordered_mem pair hm hpair (doubleCover V) _
    ((foldOpen V).pull_cocycles (idCoeff F) p a ha) _
    ((foldCover V).pull_cocycles (idCoeff G) q b hb)
  have e (s : LinearOrder V.cover.ι) (i : Bool) (h : StrictMono (copyCover V i).toFun) :
      cupClass pair hm hpair V a ha b hb s = relClass H A m (doubleCover V) c hc := by
    rw [← Data.relClass_pull (copyCover V i) c hc]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (congrArg (relIn H A m V) (copy_cup pair hm hpair V a ha b hb i h).symm))
  exact (e l false hl).trans (e r true hr).symm

include ha hb in
theorem cupAlt_mono [LinearOrder V.cover.ι] (t : Fin (m+1) → V.cover.ι)
    (ht : Monotone t) :
    Data.cupAlt pair V.cover hm a b t = Data.cupRaw pair V.cover hm a b t := by
  by_cases hi : Function.Injective t
  · exact Data.cupAlt_strictMono pair V.cover hm a b _ (ht.strictMono_of_injective hi)
  rw [Data.cupAlt_apply, if_neg hi]
  unfold Data.cupRaw pull
  by_cases hf : Function.Injective (t ∘ frontFace hm)
  · have hg : ¬ Function.Injective (t ∘ backFace hm) := by
      intro hb'
      apply hi
      apply StrictMono.injective
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      by_cases h : i.val < p
      · have hs := (ht.comp (show Monotone (frontFace hm) from fun _ _ h => h)).strictMono_of_injective hf
        let j : Fin p := ⟨i.val, h⟩
        exact hs (Fin.castSucc_lt_succ j)
      · have hl : Monotone (backFace hm) :=
          fun _ _ h => Nat.add_le_add_left h _
        have hs := (ht.comp hl).strictMono_of_injective hb'
        let j : Fin q := ⟨i.val - p, by omega⟩
        have k := hs (Fin.castSucc_lt_succ j)
        have e₁ : backFace hm j.castSucc = i.castSucc := Fin.ext (by simp [j, backFace]; omega)
        have e₂ : backFace hm j.succ = i.succ := Fin.ext (by simp [j, backFace]; omega)
        simp only [Function.comp_apply, e₁, e₂] at k
        exact k
    rw [hb.1.1.1 _ hg, map_zero, map_zero]
  · rw [ha.1.1.1 _ hf, map_zero, map_zero, LinearMap.zero_apply]

variable {W : PairCover X A} (f : PairCoverMap (ContinuousMap.id X) V W)

def forgetMap : PairCoverMap (ContinuousMap.id X) V.forget W.forget :=
  ⟨f.toFun, f.le, fun _ h => h⟩

include hpair ha hb in
theorem cup_refine_mono [LinearOrder V.cover.ι] [LinearOrder W.cover.ι] (hf : Monotone f.toFun) :
    f.pull (idCoeff H) m (Data.cupAlt pair V.cover hm a b) =
      Data.cupAlt pair W.cover hm ((forgetMap V f).pull (idCoeff F) p a)
        (f.pull (idCoeff G) q b) := by
  refine alt_ext (f.pull_cocycles (idCoeff H) m _ (ordered_mem pair hm hpair V a ha b hb)).1.1
    (Data.cupAlt_mem pair W.cover hm _ _) (fun t ht => ?_)
  rw [Data.cupAlt_strictMono pair W.cover hm _ _ _ ht]
  let P := HA.cechPatch V.cover (f.toFun ∘ t)
  let Q := HA.cechPatch W.cover t
  have h : Q ≤ P := fun _ hx i => f.le _ (hx i)
  change (H.res P Q h).hom (Data.cupAlt pair V.cover hm a b (f.toFun ∘ t)) = _
  rw [cupAlt_mono pair hm V a ha b hb _ (hf.comp ht.monotone)]
  unfold Data.cupRaw pull
  rw [hpair]
  exact congrArg₂ (fun x y => pair Q x y)
    ((F.res_res_apply _ _ _).trans (F.res_res_apply _ _ _).symm)
    ((G.res_res_apply _ _ _).trans (G.res_res_apply _ _ _).symm)

theorem order_refinement {I J : Type} [LinearOrder I] (u : J → I) :
    ∃ (s : LinearOrder J), @Monotone J I s.toPreorder _ u := by
  letI : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let g : J → I ×ₗ J := fun i => toLex (u i, i)
  refine ⟨LinearOrder.lift' g (fun _ _ h => congrArg (fun a => (ofLex a).2) h), ?_⟩
  intro i j h
  change toLex (u i, i) ≤ toLex (u j, j) at h
  exact (Prod.Lex.le_iff.mp h).elim le_of_lt (fun u => le_of_eq u.1)

include hpair ha hb in
theorem cup_refine (l : LinearOrder V.cover.ι) (r : LinearOrder W.cover.ι) :
    cupClass pair hm hpair V a ha b hb l =
      cupClass pair hm hpair W _ ((forgetMap V f).pull_cocycles (idCoeff F) p a ha)
        _ (f.pull_cocycles (idCoeff G) q b hb) r := by
  obtain ⟨s, hf⟩ := order_refinement f.toFun
  rw [cup_order pair hm hpair W _ _ _ _ r s]
  unfold cupClass
  rw [← Data.relClass_pull f]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (relIn H A m W) (cup_refine_mono pair hm hpair V a ha b hb f hf)))

end Orders

section Leibniz

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.XP.CechOpenBasics Data

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (V : HA.OpenCechCover X) {p q m : ℕ} (hm : p + q = m)
    (a : HA.CechCochains F V p) (b : HA.CechCochains G V q) [LinearOrder V.ι]
variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
include hpair

/-- The face split from Data.cupD_strictMono with both coboundary terms
retained. In particular the meeting vertex contributes opposite signs. -/
theorem cup_leibniz (t : Fin (m+2) → V.ι) (ht : StrictMono t) :
    HA.cechD H V m (cupAlt pair V hm a b) t =
      cupAlt pair V (show p+1+q = m+1 by omega) (HA.cechD F V p a) b t +
      ((-1 : ℤ)^p) • cupAlt pair V (show p+(q+1) = m+1 by omega) a (HA.cechD G V q b) t := by
  rw [cupAlt_strictMono pair V _ (HA.cechD F V p a) b t ht,
    cupAlt_strictMono pair V _ a (HA.cechD G V q b) t ht]
  rw [cechD_apply]
  have hface : ∀ i : Fin (m+2), pull H V (cupAlt pair V hm a b) t i.succAbove =
      pair (HA.cechPatch V t) (pull F V a t (i.succAbove ∘ frontFace hm))
        (pull G V b t (i.succAbove ∘ backFace hm)) := by
    intro i
    have hi : StrictMono (t ∘ i.succAbove) := ht.comp (Fin.strictMono_succAbove i)
    have h0 := cupAlt_strictMono pair V hm a b _ hi
    unfold pull
    rw [h0]
    unfold cupRaw pull
    rw [hpair]
    refine congrArg₂ (fun x y => pair (HA.cechPatch V t) x y) ?_ ?_
    · exact F.res_res_apply _ _ _
    · exact G.res_res_apply _ _ _
  simp only [hface]
  subst hm
  have hn : (p+1) + (q+1) = p+q+2 := by omega
  let F' : Fin (p+2) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B'' : Fin (q+2) → Fin (p+q+2) := fun k => ⟨p + k.val, by omega⟩
  let F0 : Fin (p+1) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B' : Fin (q+1) → Fin (p+q+2) := fun k => ⟨p + 1 + k.val, by omega⟩
  have hlast : F' ∘ (Fin.last (p+1)).succAbove = F0 := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove_last, F', F0, Fin.coe_castSucc]
  have hzero : B'' ∘ (0 : Fin (q+2)).succAbove = B' := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.zero_succAbove, B'', B', Fin.val_succ]
    omega
  have da' : ∑ i : Fin (p+1), ((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove) =
      pull F V (HA.cechD F V p a) t F' - ((-1 : ℤ) ^ (p+1)) • pull F V a t F0 := by
    rw [eq_sub_iff_add_eq, res_cechD]
    conv_rhs => rw [Fin.sum_univ_castSucc, hlast]
    simp only [Fin.coe_castSucc, Fin.val_last]
  have db' : ∑ j : Fin (q+1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
      pull G V b t (B'' ∘ j.succ.succAbove) =
      pull G V (HA.cechD G V q b) t B'' - pull G V b t B' := by
    rw [eq_sub_iff_add_eq, res_cechD]
    conv_rhs => rw [Fin.sum_univ_succ, hzero]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    exact add_comm _ _
  rw [← Fin.sum_congr' _ hn, Fin.sum_univ_add]
  have s1 : ∀ i : Fin (p+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace rfl)) =
      (pair (HA.cechPatch V t)).flip (pull G V b t B')
        (((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove)) := by
    intro i
    have hv : ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ) = i.val := rfl
    have e1 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F' ∘ i.castSucc.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F', hv, Fin.coe_castSucc]
    have e2 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B' := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B', hv]
      have := i.isLt
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, LinearMap.flip_apply]
  have s2 : ∀ j : Fin (q+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace rfl)) =
      ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0)
        (((-1 : ℤ) ^ ((j : ℕ) + 1)) • pull G V b t (B'' ∘ j.succ.succAbove)) := by
    intro j
    have hv : ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ) = p + 1 + j.val := rfl
    have e1 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F0 := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F0, hv]
      have := k.isLt
      split_ifs <;> omega
    have e2 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B'' ∘ j.succ.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B'', hv, Fin.val_succ]
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, smul_smul, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl (fun i _ => s1 i), Finset.sum_congr rfl (fun j _ => s2 j),
    ← map_sum, da', ← Finset.smul_sum, ← map_sum, db']
  change _ = pair (HA.cechPatch V t) (pull F V (HA.cechD F V p a) t F') (pull G V b t B') +
    ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0) (pull G V (HA.cechD G V q b) t B'')
  rw [map_sub, map_zsmul, map_sub, smul_sub, pow_succ, mul_neg_one, neg_smul]
  simp only [LinearMap.flip_apply]
  abel

end Leibniz

section CupExact

open ImplicitAtlas.Full.XP.CechOpenBasics Data
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) [LinearOrder V.cover.ι]
    (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G V.cover q)

include hpair in
theorem cup_exact_left (ha : a ∈ relCoboundaries F V.forget p)
    (hb : b ∈ relCocycles G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H V m := by
  cases p with
  | zero =>
    have he : a = 0 := (Submodule.mem_bot R).mp ha
    rw [he, show cupAlt pair V.cover hm (0 : HA.CechCochains F V.cover 0) b = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ p =>
    obtain ⟨u, -, rfl⟩ := ha
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨cupAlt pair V.cover hk u b, ⟨cupAlt_mem _ _ _ _ _, cupAlt_vanishing _ _ _ _ _ _ hb.2⟩, ?_⟩
    refine alt_ext (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)) (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have hb' : HA.cechD G V.cover q b = 0 := hb.1.2
    rw [cup_leibniz pair V.cover hk u b hpair t ht, hb',
      cupAlt_strictMono pair V.cover _ u _ t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, smul_zero, add_zero]
    rfl

include hpair in
theorem cup_exact_right (ha : a ∈ relCocycles F V.forget p)
    (hb : b ∈ relCoboundaries G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H V m := by
  cases q with
  | zero =>
    have he : b = 0 := (Submodule.mem_bot R).mp hb
    rw [he, show cupAlt pair V.cover hm a (0 : HA.CechCochains G V.cover 0) = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ q =>
    obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hb
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨((-1 : ℤ)^p) • cupAlt pair V.cover hk a u,
      Submodule.smul_of_tower_mem _ _ ⟨cupAlt_mem _ _ _ _ _, cupAlt_vanishing _ _ _ _ _ _ hu⟩, ?_⟩
    rw [map_zsmul]
    refine alt_ext (Submodule.smul_of_tower_mem _ _ (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)))
      (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have ha' : HA.cechD F V.cover p a = 0 := ha.1.2
    rw [Pi.smul_apply, cup_leibniz pair V.cover hk a u hpair t ht, ha',
      cupAlt_strictMono pair V.cover _ _ u t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]

end CupExact

section Descent
open scoped Classical DirectSum
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F H : HA.OpenModule R X} {A B : Opens X} {p m : ℕ}

/-- Descend a family of cochain maps along the two kinds of relations in the
relative Čech direct sum: individual coboundaries and cover refinements. -/
theorem descend
    (f : ∀ V : PairCover X A, HA.CechCochains F V.cover p →ₗ[R] RelAmbient H B m)
    (hz : ∀ V a, a ∈ relCocycles F V p → f V a ∈ relZ H B m)
    (hb : ∀ V a, a ∈ relCoboundaries F V p → f V a ∈ relB H B m)
    (hn : ∀ V W (g : PairCoverMap (ContinuousMap.id X) V W) a (ha : a ∈ relCocycles F V p),
      (Submodule.Quotient.mk ⟨f W (g.pull (idCoeff F) p a),
        hz W _ (g.pull_cocycles (idCoeff F) p a ha)⟩ : RelCechH H B m) =
        Submodule.Quotient.mk ⟨f V a, hz V a ha⟩) :
    ∃ L : RelCechH F A p →ₗ[R] RelCechH H B m,
      ∀ V a (ha : a ∈ relCocycles F V p),
        L (relClass F A p V a ha) = Submodule.Quotient.mk ⟨f V a, hz V a ha⟩ := by
  let T : RelAmbient F A p →ₗ[R] RelAmbient H B m :=
    DirectSum.toModule R (PairCover X A) _ f
  have app (V : PairCover X A) (a : HA.CechCochains F V.cover p) :
      T (relIn F A p V a) = f V a := DirectSum.toModule_lof (R := R) _ _
  have h₁ : relZ F A p ≤ (relZ H B m).comap T := by
    refine iSup_le fun V => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_comap, app]
    exact hz V _ hx
  have h₂ : relB F A p ≤ (relB H B m).comap T := by
    refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap, app]
      exact hb V _ hx
    · rintro _ ⟨V, W, g, a, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, app, app]
      exact (Submodule.Quotient.eq ((relB H B m).comap (relZ H B m).subtype)).mp (hn V W g a ha)
  refine ⟨HA.subQuotMap T (fun _ h => h₁ h) (fun _ h => h₂ h), ?_⟩
  intro V a ha
  exact congrArg Submodule.Quotient.mk (Subtype.ext (app V a))

end Descent

section Bilinear

open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

def cupLinear (V : HA.OpenCechCover X) [LinearOrder V.ι] :
    HA.CechCochains F V p →ₗ[R] HA.CechCochains G V q →ₗ[R] HA.CechCochains H V m := by
  refine LinearMap.mk₂ R (fun a b => cupAlt pair V hm a b) ?_ ?_ ?_ ?_
  all_goals
    intros
    funext t
    dsimp only
    rw [cupAlt_apply]
    split_ifs with ht
    · simp only [cupAlt_apply, if_pos ht, cupRaw, pull, Pi.add_apply, Pi.smul_apply, map_add,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_comm (_ : ℤ) (_ : R)]
    · simp [cupAlt, ht]

variable {A : Opens X} (V : PairCover X ⊥) (W : PairCover X A)

def commonCup :
    HA.CechCochains F V.cover p →ₗ[R] HA.CechCochains G W.cover q →ₗ[R] RelAmbient H A m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  let L := cupLinear pair hm P.cover
  let p₁ := (prodPairFst V W).pull (idCoeff F) p
  let p₂ := (prodPairSnd V.cover W).pull (idCoeff G) q
  refine LinearMap.mk₂ R (fun a b => relIn H A m P (L (p₁ a) (p₂ b))) ?_ ?_ ?_ ?_
  all_goals intros; simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply]

variable (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G W.cover q)

include hpair in
theorem common_mem (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q) :
    commonCup pair hm V W a b ∈ relZ H A m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  exact Submodule.mem_iSup_of_mem P ⟨_, ordered_mem pair hm hpair P _
    ((prodPairFst V W).pull_cocycles (idCoeff F) p a ha) _
    ((prodPairSnd V.cover W).pull_cocycles (idCoeff G) q b hb), rfl⟩

def commonClass (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q) : RelCechH H A m :=
  Submodule.Quotient.mk ⟨commonCup pair hm V W a b, common_mem pair hm hpair V W a b ha hb⟩

include hpair in
theorem common_eq (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)
    {D : PairCover X A} (i : PairCoverMap (ContinuousMap.id X) V D.forget)
    (j : PairCoverMap (ContinuousMap.id X) W D) (l : LinearOrder D.cover.ι) :
    commonClass pair hm hpair V W a b ha hb =
      cupClass pair hm hpair D _ (i.pull_cocycles (idCoeff F) p a ha) _
        (j.pull_cocycles (idCoeff G) q b hb) l := by
  let P := prodPair V.cover W
  let k : PairCoverMap (ContinuousMap.id X) P D :=
    ⟨fun d => (i.toFun d, j.toFun d), fun d _ h => ⟨i.le d h, j.le d h⟩, j.maps_sub⟩
  let r : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  let u := prodPairFst V W
  let v := prodPairSnd V.cover W
  refine (cup_refine pair hm hpair P _ (u.pull_cocycles (idCoeff F) p a ha)
    _ (v.pull_cocycles (idCoeff G) q b hb) k r l).trans ?_
  have h₁ : (forgetMap P k).pull (idCoeff F) p (u.pull (idCoeff F) p a) =
      i.pull (idCoeff F) p a := by
    funext t
    exact F.res_res_apply _ _ _
  have h₂ : k.pull (idCoeff G) q (v.pull (idCoeff G) q b) = j.pull (idCoeff G) q b := by
    funext t
    exact G.res_res_apply _ _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m D)
    (congrArg₂ (fun x y => cupAlt pair D.cover hm x y) h₁ h₂)))

include hpair in
theorem common_left (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)
    {V' : PairCover X ⊥} (f : PairCoverMap (ContinuousMap.id X) V V') :
    commonClass pair hm hpair V' W (f.pull (idCoeff F) p a) b
      (f.pull_cocycles (idCoeff F) p a ha) hb = commonClass pair hm hpair V W a b ha hb := by
  let D := prodPair V'.cover W
  let i : PairCoverMap (ContinuousMap.id X) V D.forget :=
    ⟨fun k => f.toFun k.1, fun k _ h => f.le _ h.1, fun _ h => h.elim⟩
  let l : LinearOrder D.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  refine Eq.trans ?_ (common_eq pair hm hpair V W a b ha hb i (prodPairSnd V'.cover W) l).symm
  have e : (prodPairFst V' W).pull (idCoeff F) p (f.pull (idCoeff F) p a) =
      i.pull (idCoeff F) p a := by
    funext t
    exact F.res_res_apply _ _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m D)
    (congrArg (fun x => cupAlt pair D.cover hm x
      ((prodPairSnd V'.cover W).pull (idCoeff G) q b)) e)))

include hpair in
theorem common_right (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)
    {W' : PairCover X A} (f : PairCoverMap (ContinuousMap.id X) W W') :
    commonClass pair hm hpair V W' a (f.pull (idCoeff G) q b)
      ha (f.pull_cocycles (idCoeff G) q b hb) = commonClass pair hm hpair V W a b ha hb := by
  let D := prodPair V.cover W'
  let j : PairCoverMap (ContinuousMap.id X) W D :=
    ⟨fun k => f.toFun k.2, fun k _ h => f.le _ h.2, fun _ h => f.maps_sub _ h⟩
  let l : LinearOrder D.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  refine Eq.trans ?_ (common_eq pair hm hpair V W a b ha hb (prodPairFst V W') j l).symm
  have e : (prodPairSnd V.cover W').pull (idCoeff G) q (f.pull (idCoeff G) q b) =
      j.pull (idCoeff G) q b := by
    funext t
    exact G.res_res_apply _ _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m D)
    (congrArg (fun y => cupAlt pair D.cover hm
      ((prodPairFst V W').pull (idCoeff F) p a) y) e)))

include hpair in
theorem linear_left (hb : b ∈ relCocycles G W q) :
    ∃ L : RelCechH F ⊥ p →ₗ[R] RelCechH H A m,
      ∀ (V : PairCover X ⊥) a (ha : a ∈ relCocycles F V p),
        L (relClass F ⊥ p V a ha) = commonClass pair hm hpair V W a b ha hb := by
  apply descend (fun V => (commonCup pair hm V W).flip b)
    (fun V a ha => common_mem pair hm hpair V W a b ha hb)
  · intro V a ha
    let P := prodPair V.cover W
    letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem P ⟨_, cup_exact_left pair hm hpair P _ _
      ((prodPairFst V W).pull_coboundaries (idCoeff F) p a ha)
      ((prodPairSnd V.cover W).pull_cocycles (idCoeff G) q b hb), rfl⟩)
  · intro V V' f a ha
    exact common_left pair hm hpair V W a b ha hb f

include hpair in
theorem linear_right (ha : a ∈ relCocycles F V p) (A : Opens X) :
    ∃ L : RelCechH G A q →ₗ[R] RelCechH H A m,
      ∀ (W : PairCover X A) b (hb : b ∈ relCocycles G W q),
        L (relClass G A q W b hb) = commonClass pair hm hpair V W a b ha hb := by
  apply descend (fun W => commonCup pair hm V W a)
    (fun W b hb => common_mem pair hm hpair V W a b ha hb)
  · intro W b hb
    let P := prodPair V.cover W
    letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem P ⟨_, cup_exact_right pair hm hpair P _ _
      ((prodPairFst V W).pull_cocycles (idCoeff F) p a ha)
      ((prodPairSnd V.cover W).pull_coboundaries (idCoeff G) q b hb), rfl⟩)
  · intro W W' f b hb
    exact common_right pair hm hpair V W a b ha hb f

include hpair in
theorem common_self (x : HA.CechCochains F W.cover p)
    (hx : x ∈ relCocycles F W.forget p) (hb : b ∈ relCocycles G W q)
    (l : LinearOrder W.cover.ι) :
    commonClass pair hm hpair W.forget W x b hx hb = cupClass pair hm hpair W x hx b hb l := by
  let a := x
  let i : PairCoverMap (ContinuousMap.id X) W.forget W.forget :=
    ⟨id, fun _ _ h => h, fun _ h => h⟩
  let j : PairCoverMap (ContinuousMap.id X) W W :=
    ⟨id, fun _ _ h => h, fun _ h => h⟩
  refine (common_eq pair hm hpair W.forget W a b hx hb i j l).trans ?_
  have e₁ : i.pull (idCoeff F) p a = a := funext fun _ => F.res_self_apply _ _
  have e₂ : j.pull (idCoeff G) q b = b := funext fun _ => G.res_self_apply _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m W)
    (congrArg₂ (fun x y => cupAlt pair W.cover hm x y) e₁ e₂)))

include hpair in
theorem cup_linear (β : RelCechH G A q) :
    ∃ L : RelCechH F ⊥ p →ₗ[R] RelCechH H A m, ∀ α c, IsCupProduct pair hm α β c ↔ L α = c := by
  obtain ⟨W, b, hb, rfl⟩ := exists_relClass β
  obtain ⟨L, hL⟩ := linear_left pair hm hpair W b hb
  have e (α c) (hc : IsCupProduct pair hm α (relClass G A q W b hb) c) : L α = c := by
    obtain ⟨U, ord, x, hx, y, hy, z, hz, rfl, h, rfl, hxy⟩ := hc
    obtain ⟨M, hM⟩ := linear_right pair hm hpair U.forget x hx A
    rw [hL, ← hM, h, hM]
    rw [common_self pair hm hpair U y x hx hy ord]
    have h₀ : cupAlt pair U.cover hm x y = z := by
      refine alt_ext (cupAlt_mem _ _ _ _ _) hz.1.1 ?_
      intro t ht
      rw [cupAlt_strictMono _ _ _ _ _ t ht]
      exact (hxy t ht).symm
    exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m U) h₀))
  refine ⟨L, fun α c => ⟨e α c, ?_⟩⟩
  intro h
  obtain ⟨z, hz⟩ := exists_isCupProduct pair hm hpair α (relClass G A q W b hb)
  exact (show z = c from (e α z hz).symm.trans h) ▸ hz

end Bilinear

section SupportTrace
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (toCompactH_relPull_id)

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

include hpair in
omit [T2Space X] in
/-- A class vanishing near the support of the second factor has zero product,
for every ordered representative allowed by IsCupProduct. -/
theorem disjoint_cup {A D : Opens X} (h : ∀ x, x ∈ A ⊔ D)
    (a : RelCechH F A p) (b : RelCechH G D q) (c : RelCechH H D m)
    (hc : IsCupProduct pair hm (relPull (ContinuousMap.id X) (A := ⊥) (A' := A)
      (fun _ h => h.elim) (idCoeff F) p a) b c) : c = 0 := by
  obtain ⟨L, hL⟩ := cup_linear pair hm hpair b
  obtain ⟨z, hz⟩ := supported_cup pair hm hpair a b
  rw [← (hL _ _).mp hc, (hL _ _).mp hz, rel_zero h z, map_zero]

include hpair in
/-- The product with support K has a lift to every compact support J that is
the intersection of the two supports. Compactification agrees on the nose. -/
theorem shrink_cup {A : Opens X} (J K : KSet X)
    (h : A ⊔ compactCompl K = compactCompl J) (hJK : J.1 ⊆ K.1)
    (a : RelCechH F A p) (b : RelCechH G (compactCompl K) q)
    (c : RelCechH H (compactCompl K) m)
    (hc : IsCupProduct pair hm (relPull (ContinuousMap.id X) (A := ⊥) (A' := A)
      (fun _ h => h.elim) (idCoeff F) p a) b c) :
    ∃ z : RelCechH H (compactCompl J) m,
      c = relPull (ContinuousMap.id X) (A := compactCompl K) (A' := compactCompl J)
        (fun _ h hx => h (hJK hx)) (idCoeff H) m z ∧
        toCompactH H m K c = toCompactH H m J z := by
  obtain ⟨L, hL⟩ := cup_linear pair hm hpair b
  obtain ⟨z, hz⟩ := supported_cup pair hm hpair a b
  have he := ((hL _ _).mp hc).symm.trans ((hL _ _).mp hz)
  have haux (D : Opens X) (e : D = compactCompl J) (z : RelCechH H D m)
      (u : ∀ x ∈ compactCompl K, ContinuousMap.id X x ∈ D)
      (hu : c = relPull (ContinuousMap.id X) u (idCoeff H) m z) :
      ∃ z : RelCechH H (compactCompl J) m,
        c = relPull (ContinuousMap.id X) (A := compactCompl K) (A' := compactCompl J)
          (fun _ h hx => h (hJK hx)) (idCoeff H) m z ∧
          toCompactH H m K c = toCompactH H m J z := by
    subst D
    exact ⟨z, hu, (congrArg (toCompactH H m K) hu).trans (toCompactH_relPull_id hJK u z)⟩
  exact haux _ h z (fun _ h => Or.inr h) he

end SupportTrace

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- A test class supported transversally at a single zero gives a cup class
with singleton support in the ambient space, before taking any trace. -/
theorem euler_point_support {R : Type} [CommRing R] (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (x : ↥(VFC.zeros s))
    (D : Opens U) (hD : ∀ y : ↥(VFC.zeros s), zerosInto s U hU y ∈ D ↔ y ≠ x)
    (τ : ThomGroup R r E) {p : ℕ} (hp : p + r = n)
    (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) D p)
    (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n)
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp
      (relPull (ContinuousMap.id U) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff _) p α) (eulerOn R s τ U hU) c) :
    let J : KSet U := ⟨{zerosInto s U hU x}, isCompact_singleton⟩
    ∃ z : RelCechH (baseOrientation R n (openIncl U)) (compactCompl J) n,
      toCompactH _ n (zerosCompact s U hU) c = toCompactH _ n J z := by
  intro J
  have he : D ⊔ compactCompl (zerosCompact s U hU) = compactCompl J := by
    ext u
    constructor
    · rintro (hu | hu) (h : u = zerosInto s U hU x)
      · subst u
        exact (hD x).mp hu rfl
      · exact hu ⟨x, h.symm⟩
    · intro hu
      by_cases h : u ∈ (zerosCompact s U hU).1
      · obtain ⟨y, rfl⟩ := h
        exact Or.inl ((hD y).mpr (fun hy => hu (congrArg (zerosInto s U hU) hy)))
      · exact Or.inr h
  have hJ : J.1 ⊆ (zerosCompact s U hU).1 := Set.singleton_subset_iff.mpr ⟨x, rfl⟩
  obtain ⟨z, _, hz⟩ := shrink_cup _ hp (fun _ _ _ _ _ => rfl) J _ he hJ α _ c hc
  exact ⟨z, hz⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

