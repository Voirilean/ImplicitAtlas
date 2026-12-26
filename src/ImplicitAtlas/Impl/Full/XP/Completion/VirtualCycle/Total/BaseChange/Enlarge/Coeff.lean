import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Orient
import ImplicitAtlas.Specs.Full.VA.ExteriorDeformationProduct

/-! Change of coefficients commutes with the twisted lattice-path product of (4.2.13): with the
shuffle product of relative chains and with the product of the dual orientation lines. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (rel_push)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
  (genR genT gen_chg lineT lineT_symm_smul)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

theorem algebraMap_shiftSign (n : ℤ) :
    algebraMap R T (HA.shiftSign R n) = HA.shiftSign T n := by
  unfold HA.shiftSign
  split
  · exact map_one _
  · rw [map_neg, map_one]

theorem tensorCoeff_smul {M : Type} [AddCommGroup M] [Module R M] {N : Type} [AddCommGroup N]
    [Module T N] {V : Type} [AddCommGroup V] [Module R V] {V' : Type} [AddCommGroup V']
    [Module T V'] (a : M →+ N) (ha : ∀ (r : R) m, a (r • m) = algebraMap R T r • a m)
    (b : V →+ V') (hb : ∀ (r : R) v, b (r • v) = algebraMap R T r • b v) (r : R)
    (w : M ⊗[R] V) :
    tensorCoeff R T a ha b hb (r • w) = algebraMap R T r • tensorCoeff R T a ha b hb w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul m v =>
    rw [TensorProduct.smul_tmul', tensorCoeff_tmul, tensorCoeff_tmul, ha,
      TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-! ## Relative chains -/

section Chains
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (A : Set Y) (B : Set Z)

theorem relCoeff_relCast {m n : ℕ} (e : m = n) (c : (HA.singularPair R A).X m) :
    relCoeff R T A n (HA.relCast R (congrArg (HA.singularPair R A).X e) c) =
      HA.relCast T (congrArg (HA.singularPair T A).X e) (relCoeff R T A m c) := by
  subst e
  rfl

/-- The shuffle product commutes with change of coefficients. -/
theorem relCoeff_shuffle (p q : ℕ) (a : (HA.singularPair R A).X p)
    (b : (HA.singularPair R B).X q) :
    relCoeff R T (HA.relativeShuffleSet A B) (p+q) (HA.relativeShuffle R A B p q a b) =
      HA.relativeShuffle T A B p q (relCoeff R T A p a) (relCoeff R T B q b) := by
  have key : ∀ (x : SingularIndex Y p →₀ R) (y : SingularIndex Z q →₀ R),
      relCoeff R T (HA.relativeShuffleSet A B) (p+q) (HA.relativeShuffle R A B p q
          (((HA.singularPairProj R A).f p).hom x) (((HA.singularPairProj R B).f q).hom y)) =
        HA.relativeShuffle T A B p q (relCoeff R T A p (((HA.singularPairProj R A).f p).hom x))
          (relCoeff R T B q (((HA.singularPairProj R B).f q).hom y)) := by
    intro x
    induction x using Finsupp.induction_linear with
    | h0 =>
      intro y
      have e : ((HA.singularPairProj R A).f p).hom
          (0 : SingularIndex Y p →₀ R) = 0 := map_zero ((HA.singularPairProj R A).f p).hom
      rw [e]
      simp only [map_zero, LinearMap.zero_apply]
    | hadd x x' hx hx' =>
      intro y
      have e : ((HA.singularPairProj R A).f p).hom (x + x' : SingularIndex Y p →₀ R) =
          ((HA.singularPairProj R A).f p).hom x + ((HA.singularPairProj R A).f p).hom x' :=
        map_add ((HA.singularPairProj R A).f p).hom x x'
      rw [e]
      simp only [map_add, LinearMap.add_apply, hx y, hx' y]
    | hsingle σ r =>
      intro y
      induction y using Finsupp.induction_linear with
      | h0 =>
        have e : ((HA.singularPairProj R B).f q).hom
            (0 : SingularIndex Z q →₀ R) = 0 := map_zero ((HA.singularPairProj R B).f q).hom
        rw [e]
        simp only [map_zero]
      | hadd y y' hy hy' =>
        have e : ((HA.singularPairProj R B).f q).hom (y + y' : SingularIndex Z q →₀ R) =
            ((HA.singularPairProj R B).f q).hom y + ((HA.singularPairProj R B).f q).hom y' :=
          map_add ((HA.singularPairProj R B).f q).hom y y'
        rw [e]
        simp only [map_add, hy, hy']
      | hsingle τ s =>
        change relCoeff R T (HA.relativeShuffleSet A B) (p+q) (HA.relativeShuffle R A B p q
              (relGen R A p σ r) (relGen R B q τ s)) =
          HA.relativeShuffle T A B p q (relCoeff R T A p (relGen R A p σ r))
            (relCoeff R T B q (relGen R B q τ s))
        rw [relCoeff_gen, relCoeff_gen]
        refine (congrArg (relCoeff R T (HA.relativeShuffleSet A B) (p+q))
          (HA.relativeShuffle_apply_single R A B p q σ τ r s)).trans ?_
        refine Eq.trans ?_ (HA.relativeShuffle_apply_single T A B p q σ τ (algebraMap R T r)
          (algebraMap R T s)).symm
        rw [map_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        refine (relCoeff_gen R T (HA.relativeShuffleSet A B) (p+q) (HA.shuffleSimplex π σ τ)
          (r * s * (-1) ^ (p*q + π.invCount))).trans ?_
        rw [map_mul, map_mul, map_pow, map_neg, map_one]
        rfl
  obtain ⟨x, rfl⟩ := pairProj_surjective R A p a
  obtain ⟨y, rfl⟩ := pairProj_surjective R B q b
  exact key x y

theorem tensorCoeff_push (C' : Set Z) (f : C(Y, Z)) (hf : Set.MapsTo f A C') (n : ℕ)
    {V : Type} [AddCommGroup V] [Module R V] {V' : Type} [AddCommGroup V'] [Module T V']
    (b : V →+ V') (hb : ∀ (r : R) v, b (r • v) = algebraMap R T r • b v)
    (w : (HA.singularPair R A).X n ⊗[R] V) :
    tensorCoeff R T (relCoeff R T C' n) (relCoeff_smul R T C' n) b hb
        (TensorProduct.map ((HA.pairMap R A C' f hf).f n).hom LinearMap.id w) =
      TensorProduct.map ((HA.pairMap T A C' f hf).f n).hom LinearMap.id
        (tensorCoeff R T (relCoeff R T A n) (relCoeff_smul R T A n) b hb w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x v =>
    rw [TensorProduct.map_tmul, tensorCoeff_tmul, tensorCoeff_tmul, TensorProduct.map_tmul]
    exact congrArg (fun c => c ⊗ₜ[T] b v) (rel_push R T A C' f hf n x)
  | add x y hx hy => simp only [map_add, hx, hy]

end Chains

/-! ## The product of the dual orientation lines -/

section Product
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)

theorem relCoeff_prodChain (a : (HA.singularPair R ({0}ᶜ : Set E)).X p)
    (b : (HA.singularPair R ({0}ᶜ : Set F)).X q) :
    relCoeff R T ({0}ᶜ : Set G) n (ExteriorDual.prodChain R Φ p q n h a b) =
      ExteriorDual.prodChain T Φ p q n h (relCoeff R T ({0}ᶜ : Set E) p a)
        (relCoeff R T ({0}ᶜ : Set F) q b) := by
  change relCoeff R T ({0}ᶜ : Set G) n
      (HA.relCast R (congrArg (HA.singularPair R ({0}ᶜ : Set G)).X h)
        (((HA.pairMap R _ _ (ExteriorDual.prodMapC Φ) (ExteriorDual.prod_mapsTo Φ)).f (p+q)).hom
          (HA.relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b))) =
    HA.relCast T (congrArg (HA.singularPair T ({0}ᶜ : Set G)).X h)
      (((HA.pairMap T _ _ (ExteriorDual.prodMapC Φ) (ExteriorDual.prod_mapsTo Φ)).f (p+q)).hom
        (HA.relativeShuffle T ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q
          (relCoeff R T ({0}ᶜ : Set E) p a) (relCoeff R T ({0}ᶜ : Set F) q b)))
  rw [relCoeff_relCast R T ({0}ᶜ : Set G) h, ← relCoeff_shuffle]
  exact congrArg _ (rel_push R T _ _ _ _ (p+q) _)

end Product

section Orientation
variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]

/-- Any coefficient changes of the three dual orientation lines commute with their product. -/
theorem dual_adjoin (o1 : OrientationCoeff (L.restrict S) Finset.univ R T)
    (o2 : OrientationCoeff L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R T)
    (o3 : OrientationCoeff L Finset.univ R T)
    (u : Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
    (v : Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) :
    o3.dual (adjoinDual L R S u v) = adjoinDual L T S (o1.dual u) (o2.dual v) := by
  obtain ⟨z1, w1, hz1, hw1, e1⟩ := gen_chg R T (L.restrict S) Finset.univ
  obtain ⟨z2, w2, hz2, hw2, e2⟩ :=
    gen_chg R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
  have h1 : o1.obs (genR R T (L.restrict S) Finset.univ) =
      genT R T (L.restrict S) Finset.univ := by
    rw [← hz1, ← hw1]
    exact o1.obs_class z1 w1 e1
  have h2 : o2.obs (genR R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) =
      genT R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) := by
    rw [← hz2, ← hw2]
    exact o2.obs_class z2 w2 e2
  refine ExteriorDual.prodDual_unique T (adjoinEquiv L S)
    (GA.dimE (L.restrict S) Finset.univ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) (GA.dimE L Finset.univ)
    (adjoin_dimE L S) (finrank_obstruction _ _) (finrank_obstruction _ _)
    (o1.dual u) (o2.dual v) _ (fun x y => ?_)
  obtain ⟨s, hs⟩ : ∃ s : T,
      ((HA.singularPair T ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))).homologyπ
          (GA.dimE (L.restrict S) Finset.univ)).hom x =
        s • genT R T (L.restrict S) Finset.univ :=
    ⟨_, (lineT_symm_smul R T (L.restrict S) Finset.univ _).symm⟩
  obtain ⟨t, ht⟩ : ∃ t : T,
      ((HA.singularPair T ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))).homologyπ
          (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y =
        t • genT R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) :=
    ⟨_, (lineT_symm_smul R T L _ _).symm⟩
  have e3 : ExteriorDual.prodClass T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) x y =
      s • ExteriorDual.prodClass T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) w1 y := by
    have hz := ExteriorDual.prodClass_left_zero T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S)
      (x - s • w1) y (by rw [map_sub, map_smul, hw1, hs, sub_self])
    rwa [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hz
  have e4 : ExteriorDual.prodClass T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) w1 y =
      t • ExteriorDual.prodClass T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) w1 w2 := by
    have hz := ExteriorDual.prodClass_right_zero T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S)
      w1 (y - t • w2) (by rw [map_sub, map_smul, hw2, ht, sub_self])
    rwa [map_sub, map_smul, sub_eq_zero] at hz
  have hP : o3.obs (ExteriorDual.prodClass R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) z1 z2) =
      ExteriorDual.prodClass T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) w1 w2 := by
    refine o3.obs_class
      (ExteriorDual.prodCycle R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) z1 z2)
      (ExteriorDual.prodCycle T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) w1 w2) ?_
    rw [ExteriorDual.prodCycle_rep, ExteriorDual.prodCycle_rep, e1, e2]
    exact (relCoeff_prodChain R T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) _ _).symm
  have hR : adjoinDual L R S u v
        (ExteriorDual.prodClass R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) z1 z2) =
      u (genR R T (L.restrict S) Finset.univ) *
        v (genR R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) := by
    refine (ExteriorDual.prodDual_apply R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S)
      (finrank_obstruction _ _) (finrank_obstruction _ _) u v z1 z2).trans ?_
    rw [hz1, hz2]
    rfl
  have k1 : o1.dual u (genT R T (L.restrict S) Finset.univ) =
      algebraMap R T (u (genR R T (L.restrict S) Finset.univ)) := by
    rw [← h1, o1.dual_obs]
  have k2 : o2.dual v (genT R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) =
      algebraMap R T (v (genR R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) := by
    rw [← h2, o2.dual_obs]
  have K1 : o1.dual u (((HA.singularPair T ({0}ᶜ : Set
            (GA.E (L.restrict S) Finset.univ))).homologyπ
          (GA.dimE (L.restrict S) Finset.univ)).hom x) =
      s * algebraMap R T (u (genR R T (L.restrict S) Finset.univ)) := by
    refine (congrArg (o1.dual u) hs).trans ?_
    rw [map_smul, k1, smul_eq_mul]
  have K2 : o2.dual v (((HA.singularPair T ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))).homologyπ
          (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))).hom y) =
      t * algebraMap R T (v (genR R T L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) := by
    refine (congrArg (o2.dual v) ht).trans ?_
    rw [map_smul, k2, smul_eq_mul]
  have E : ExteriorDual.prodClass T (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) x y =
      s • t • o3.obs
        (ExteriorDual.prodClass R (adjoinEquiv L S) _ _ _ (adjoin_dimE L S) z1 z2) := by
    rw [e3, e4, hP]
  refine (congrArg (o3.dual (adjoinDual L R S u v)) E).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun c d => c * d) K1 K2).symm
  refine (map_smul _ _ _).trans ?_
  refine (congrArg (fun c => s • c) (map_smul (o3.dual (adjoinDual L R S u v)) t _)).trans ?_
  refine (congrArg (fun c => s • t • c) ((o3.dual_obs _ _).trans
    (congrArg (algebraMap R T) hR))).trans ?_
  show s * (t * algebraMap R T (_ * _)) = _
  rw [map_mul]
  ring

/-! ## The twisted product -/

variable {Y : Type} [TopologicalSpace Y] (Z : Set Y)

theorem tensorCoeff_adjoinRaw (o1 : OrientationCoeff (L.restrict S) Finset.univ R T)
    (o2 : OrientationCoeff L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R T)
    (o3 : OrientationCoeff L Finset.univ R T) (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
      Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) :
    tensorCoeff R T (relCoeff R T (HA.relativeShuffleSet Z ({0}ᶜ : Set
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) (p+q))
        (relCoeff_smul R T _ (p+q)) o3.dual o3.dual_smul (adjoinRaw L R S Z p q a b) =
      adjoinRaw L T S Z p q
        (tensorCoeff R T (relCoeff R T Z p) (relCoeff_smul R T Z p) o1.dual o1.dual_smul a)
        (tensorCoeff R T (relCoeff R T ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) q)
          (relCoeff_smul R T _ q) o2.dual o2.dual_smul b) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul x u =>
    induction b using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul y v =>
      rw [adjoinRaw_tmul, tensorCoeff_tmul, tensorCoeff_tmul, tensorCoeff_tmul]
      refine Eq.trans ?_ (adjoinRaw_tmul L T S Z p q _ _ _ _).symm
      exact congrArg₂ (fun c d => c ⊗ₜ[T] d) (relCoeff_shuffle R T Z _ p q x y)
        (dual_adjoin R T L S o1 o2 o3 u v)
    | add b b' hb hb' => simp only [map_add, hb, hb']
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']

theorem tensorCoeff_rawPair {Y' : Type} [TopologicalSpace Y'] (Z' : Set Y')
    (f : C(Y × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y'))
    (hf : Set.MapsTo f (HA.relativeShuffleSet Z
      ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z')
    (o1 : OrientationCoeff (L.restrict S) Finset.univ R T)
    (o2 : OrientationCoeff L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R T)
    (o3 : OrientationCoeff L Finset.univ R T) (m : ℤ) (p q : ℕ)
    (a : (HA.singularPair R Z).X p ⊗[R]
      Module.Dual R (GA.ObsLine (L.restrict S) Finset.univ R))
    (b : (vectorPair R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q ⊗[R]
      Module.Dual R (GA.ObsLine L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) R)) :
    tensorCoeff R T (relCoeff R T Z' (p+q)) (relCoeff_smul R T Z' (p+q)) o3.dual o3.dual_smul
        (HA.shiftSign R m • DeformationProduct.rawPair R L S Z Z' f hf p q a b) =
      HA.shiftSign T m • DeformationProduct.rawPair T L S Z Z' f hf p q
        (tensorCoeff R T (relCoeff R T Z p) (relCoeff_smul R T Z p) o1.dual o1.dual_smul a)
        (tensorCoeff R T (relCoeff R T ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) q)
          (relCoeff_smul R T _ q) o2.dual o2.dual_smul b) := by
  have key : tensorCoeff R T (relCoeff R T Z' (p+q)) (relCoeff_smul R T Z' (p+q)) o3.dual
        o3.dual_smul (DeformationProduct.rawPair R L S Z Z' f hf p q a b) =
      DeformationProduct.rawPair T L S Z Z' f hf p q
        (tensorCoeff R T (relCoeff R T Z p) (relCoeff_smul R T Z p) o1.dual o1.dual_smul a)
        (tensorCoeff R T (relCoeff R T ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) q)
          (relCoeff_smul R T _ q) o2.dual o2.dual_smul b) := by
    refine (tensorCoeff_push R T _ Z' f hf (p+q) o3.dual o3.dual_smul _).trans ?_
    exact congrArg _ (tensorCoeff_adjoinRaw R T L S Z o1 o2 o3 p q a b)
  refine (tensorCoeff_smul R T _ _ _ _ _ _).trans ?_
  rw [algebraMap_shiftSign]
  exact congrArg (fun c => HA.shiftSign T m • c) key

end Orientation

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge
end
