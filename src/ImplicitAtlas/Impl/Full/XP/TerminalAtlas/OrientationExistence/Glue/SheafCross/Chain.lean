import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# Chain level tools for the cross product of relief cycles

* the signed relative shuffle product written on absolute chains, its boundary and naturality;
* the point cross product of classes represented by absolute chains;
* excision for a cone, i.e. for a pair of relative chains `(a, b)` with `∂b = -j_* a`;
* transport of point classes along a partial homeomorphism.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

/-! ## Classes of relative cycles given by absolute chains -/

section Classes

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pairMap_pr (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (c : singularChain R X k) :
    (pairMap R A B f hf).f k (pr R A k c) = pr R B k (push R k f c) :=
  congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f k c)
    (pairMap_proj R A B f hf)

theorem isClassOf_pr (A : Set X) (k : ℕ) (c : singularChain R X k)
    (v : (singularPair R A).homology k) :
    IsClassOf (singularPair R A) k (pr R A k c) v ↔ Rel R A k c ∧ v = cl R A k c := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, (cl_of (R := R) (A := A) (c := c) h).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, cl_of h⟩

theorem supp_univ_mem (n : ℕ) (c : singularChain R X n) : c ∈ supp R (Set.univ : Set X) n :=
  (Finsupp.mem_supported R (c : C(Pt n, X) →₀ R)).mpr fun _ _ => Set.subset_univ _

theorem rel_bd (A : Set X) (k : ℕ) (w : singularChain R X (k+1)) : Rel R A k (bd R k w) := by
  unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
  have e : pr R A k (bd R k w) = (singularPair R A).d (k+1) k (pr R A (k+1) w) :=
    (proj_d R A k w).symm
  rw [e]
  exact ConcreteCategory.congr_hom
    ((singularPair R A).d_comp_d (k+1) k ((ComplexShape.down ℕ).next k)) (pr R A (k+1) w)

theorem rel_sub {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h : Rel R A k c)
    (h' : Rel R A k c') : Rel R A k (c - c') := by
  rw [sub_eq_add_neg, ← neg_one_smul R c']
  exact rel_add h (rel_smul _ h')

theorem cl_sub {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h : Rel R A k c)
    (h' : Rel R A k c') : cl R A k (c - c') = cl R A k c - cl R A k c' := by
  have e : c - c' = c + (-1 : R) • c' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, cl_add h (rel_smul _ h'), cl_smul _ h', neg_one_smul, ← sub_eq_add_neg]

theorem cl_eq_iff {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h : Rel R A k c)
    (h' : Rel R A k c') :
    cl R A k c = cl R A k c' ↔ ∃ w : singularChain R X (k+1), c - c' - bd R k w ∈ supp R A k := by
  rw [← sub_eq_zero, ← cl_sub h h', cl_eq_zero_iff (rel_sub h h')]

theorem rel_of_sub {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h' : Rel R A k c')
    (w : singularChain R X (k+1)) (h : c - c' - bd R k w ∈ supp R A k) : Rel R A k c := by
  have e : c = c' + bd R k w + (c - c' - bd R k w) := by abel
  rw [e]
  exact rel_add (rel_add h' (rel_bd A k w)) (rel_of_supp h)

theorem cl_cast {S T : Set X} (h : S = T) (n : ℕ) (c : singularChain R X n) :
    relCast R (congrArg (fun S => (singularPair R S).homology n) h) (cl R S n c) = cl R T n c := by
  subst h
  rfl

end Classes

/-! ## The signed shuffle product of absolute chains -/

section Shuffle

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The signed shuffle product of absolute chains, in a prescribed total degree. -/
def sh (p q r : ℕ) (h : p + q = r) :
    singularChain R X p →ₗ[R] singularChain R Y q →ₗ[R] singularChain R (X × Y) r := by
  subst h
  exact (-1 : R) ^ (p*q) • shuffleChain R p q

theorem sh_apply (p q : ℕ) (a : singularChain R X p) (b : singularChain R Y q) :
    sh R p q (p+q) rfl a b = (-1 : R) ^ (p*q) • shuffleChain R p q a b := rfl

theorem pr_sh (A : Set X) (B : Set Y) (p q : ℕ) (a : singularChain R X p)
    (b : singularChain R Y q) :
    relativeShuffle R A B p q (pr R A p a) (pr R B q b) =
      pr R (relativeShuffleSet A B) (p+q) (sh R p q (p+q) rfl a b) := by
  have e : relativeShuffleReverse R A B p q (pr R A p a) (pr R B q b) =
      pr R (relativeShuffleSet A B) (p+q) (shuffleChain R p q a b) := by
    show relativeShuffleReverse R A B p q (((singularPairProj R A).f p).hom' a)
        (((singularPairProj R B).f q).hom' b) =
      ((singularPairProj R (relativeShuffleSet A B)).f (p+q)).hom' (shuffleChain R p q a b)
    simp only [relativeShuffleReverse, LinearMap.flip_apply, descendBilinearLi_apply,
      postcomp2_apply]
    rfl
  show (-1 : R) ^ (p*q) • relativeShuffleReverse R A B p q (pr R A p a) (pr R B q b) = _
  rw [e, sh_apply, map_smul]

/-- The same formula transported to the prescribed total degree. -/
theorem pr_sh_cast (C : Set (X × Y)) (p q r : ℕ) (h : p + q = r) (a : singularChain R X p)
    (b : singularChain R Y q)
    (e : (singularPair R C).X (p+q) = (singularPair R C).X r) :
    relCast R e (pr R C (p+q) (sh R p q (p+q) rfl a b)) = pr R C r (sh R p q r h a b) := by
  subst h
  rfl

theorem sh_supp_left (A : Set X) (B : Set Y) (p q r : ℕ) (h : p + q = r) (a : singularChain R X p)
    (b : singularChain R Y q) (ha : a ∈ supp R A p) :
    sh R p q r h a b ∈ supp R (relativeShuffleSet A B) r := by
  subst h
  rw [← pr_eq_zero, ← pr_sh R A B, (pr_eq_zero A p a).mpr ha, map_zero, LinearMap.zero_apply]

theorem sh_supp_right (A : Set X) (B : Set Y) (p q r : ℕ) (h : p + q = r) (a : singularChain R X p)
    (b : singularChain R Y q) (hb : b ∈ supp R B q) :
    sh R p q r h a b ∈ supp R (relativeShuffleSet A B) r := by
  subst h
  rw [← pr_eq_zero, ← pr_sh R A B, (pr_eq_zero B q b).mpr hb, map_zero]

theorem rel_sh (hl : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y) (p q r : ℕ) (h : p + q = r)
    (a : singularChain R X p) (b : singularChain R Y q) (ha : Rel R A p a) (hb : Rel R B q b) :
    Rel R (relativeShuffleSet A B) r (sh R p q r h a b) := by
  subst h
  obtain ⟨za, hza⟩ := lift_cycle (singularPair R A) p (pr R A p a) ha
  obtain ⟨zb, hzb⟩ := lift_cycle (singularPair R B) q (pr R B q b) hb
  have H := LocalProduct.closed R A B p q hl za zb
  have e : LocalProduct.onCycles R A B p q za zb =
      pr R (relativeShuffleSet A B) (p+q) (sh R p q (p+q) rfl a b) := by
    show relativeShuffle R A B p q ((singularPair R A).iCycles p za)
      ((singularPair R B).iCycles q zb) = _
    rw [hza, hzb]
    exact pr_sh R A B p q a b
  unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
  rw [← e]
  exact H

theorem push_sh {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y'] (f : C(X,X'))
    (g : C(Y,Y')) (p q r : ℕ) (h : p + q = r) (a : singularChain R X p)
    (b : singularChain R Y q) :
    push R r (f.prodMap g) (sh R p q r h a b) = sh R p q r h (push R p f a) (push R q g b) := by
  subst h
  show push R (p+q) (f.prodMap g) ((-1 : R) ^ (p*q) • shuffleChain R p q a b) =
    (-1 : R) ^ (p*q) • shuffleChain R p q (push R p f a) (push R q g b)
  rw [map_smul]
  congr 1
  refine chain_induction R p (P := fun a => push R (p+q) (f.prodMap g) (shuffleChain R p q a b) =
    shuffleChain R p q (push R p f a) (push R q g b)) ?_ ?_ ?_ a
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro σ s
    refine chain_induction R q (P := fun b =>
      push R (p+q) (f.prodMap g) (shuffleChain R p q (single R σ s) b) =
        shuffleChain R p q (push R p f (single R σ s)) (push R q g b)) ?_ ?_ ?_ b
    · simp only [map_zero]
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro τ t
      rw [push_single, push_single]
      refine (congrArg (push R (p+q) (f.prodMap g))
        (shuffleChain_apply_single R p q σ τ s t)).trans ?_
      refine Eq.trans ?_ (shuffleChain_apply_single R p q (f.comp σ) (g.comp τ) s t).symm
      refine (map_sum _ _ _).trans ?_
      refine Finset.sum_congr rfl fun π _ => ?_
      exact push_single R (p+q) (f.prodMap g) (shuffleSimplex π σ τ) _

/-- The boundary of a product whose second factor is a relative cycle. -/
theorem sh_bd_left (hl : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y) (n q r : ℕ)
    (h : n + q = r) (h' : n + 1 + q = r + 1) (b : singularChain R X (n+1))
    (e : singularChain R Y q) (he : Rel R B q e) :
    bd R r (sh R (n+1) q (r+1) h' b e) - sh R n q r h (bd R n b) e ∈
      supp R (relativeShuffleSet A B) r := by
  have dB : (singularPair R A).d (n+1) n (pr R A (n+1) b) = pr R A n (bd R n b) :=
    proj_d R A n b
  have dC : ∀ (C : Set (X × Y)) (k : ℕ) (c : singularChain R (X × Y) (k+1)),
      (singularPair R C).d (k+1) k (pr R C (k+1) c) = pr R C k (bd R k c) :=
    fun C k c => proj_d R C k c
  rw [← pr_eq_zero, map_sub, sub_eq_zero, ← dC]
  cases q with
  | zero =>
    have hr : r = n := by omega
    subst hr
    have H := (hl A B).2.2 r (pr R A (r+1) b) (pr R B 0 e)
    have e1 : relativeShuffle R A B (r+1) 0 (pr R A (r+1) b) (pr R B 0 e) =
        pr R (relativeShuffleSet A B) (r+1) (sh R (r+1) 0 (r+1) h' b e) :=
      pr_sh R A B (r+1) 0 b e
    have e2 : relativeShuffle R A B r 0 (((singularPair R A).d (r+1) r).hom'
        (pr R A (r+1) b)) (pr R B 0 e) =
        pr R (relativeShuffleSet A B) r (sh R r 0 r h (bd R r b) e) := by
      rw [show ((singularPair R A).d (r+1) r).hom' (pr R A (r+1) b) = pr R A r (bd R r b) from dB]
      exact pr_sh R A B r 0 (bd R r b) e
    refine (congrArg ((singularPair R (relativeShuffleSet A B)).d (r+1) r).hom' e1).symm.trans
      (H.trans ?_)
    exact e2
  | succ q =>
    have hr : r = n+1+q := by omega
    subst hr
    have H := (hl A B).1 n q (pr R A (n+1) b) (pr R B (q+1) e)
    have de : ((singularPair R B).d (q+1) q).hom' (pr R B (q+1) e) = 0 := by
      have := he
      unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel at this
      rwa [ChainComplex.next_nat_succ] at this
    rw [de, map_zero, smul_zero, add_zero] at H
    have e1 : relativeShuffle R A B (n+1) (q+1) (pr R A (n+1) b) (pr R B (q+1) e) =
        pr R (relativeShuffleSet A B) (n+1+(q+1)) (sh R (n+1) (q+1) (n+1+q+1) h' b e) :=
      pr_sh R A B (n+1) (q+1) b e
    refine (congrArg ((singularPair R (relativeShuffleSet A B)).d (n+1+q+1) (n+1+q)).hom'
      e1).symm.trans (H.trans ?_)
    rw [show ((singularPair R A).d (n+1) n).hom' (pr R A (n+1) b) = pr R A n (bd R n b) from dB,
      pr_sh R A B n (q+1) (bd R n b) e]
    exact pr_sh_cast R (relativeShuffleSet A B) n (q+1) (n+1+q) h (bd R n b) e _

/-- The point cross product of classes represented by absolute chains. -/
theorem pointCross_cl (hl : RelativeShuffleLeibniz R) (x : X) (y : Y) (p q : ℕ)
    (a : singularChain R X p) (b : singularChain R Y q) (ha : Rel R ({x}ᶜ : Set X) p a)
    (hb : Rel R ({y}ᶜ : Set Y) q b) :
    Rel R ({(x,y)}ᶜ : Set (X × Y)) (p+q) (sh R p q (p+q) rfl a b) ∧
      pointCross R hl x y p q (cl R {x}ᶜ p a ⊗ₜ[R] cl R {y}ᶜ q b) =
        cl R ({(x,y)}ᶜ : Set (X × Y)) (p+q) (sh R p q (p+q) rfl a b) := by
  have hs := rel_sh R hl ({x}ᶜ : Set X) ({y}ᶜ : Set Y) p q (p+q) rfl a b ha hb
  have hrel : Rel R ({(x,y)}ᶜ : Set (X × Y)) (p+q) (sh R p q (p+q) rfl a b) :=
    pointShuffleSet x y ▸ hs
  refine ⟨hrel, ?_⟩
  obtain ⟨za, hza⟩ := lift_cycle (singularPair R ({x}ᶜ : Set X)) p (pr R {x}ᶜ p a) ha
  obtain ⟨zb, hzb⟩ := lift_cycle (singularPair R ({y}ᶜ : Set Y)) q (pr R {y}ᶜ q b) hb
  have ea : cl R ({x}ᶜ : Set X) p a = ((singularPair R ({x}ᶜ : Set X)).homologyπ p).hom za := by
    rw [cl_of ha]
    exact chainClass_eq _ _ _ _ za hza
  have eb : cl R ({y}ᶜ : Set Y) q b = ((singularPair R ({y}ᶜ : Set Y)).homologyπ q).hom zb := by
    rw [cl_of hb]
    exact chainClass_eq _ _ _ _ zb hzb
  have es : ((singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))).homologyπ
        (p+q)).hom (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q hl za zb) =
      cl R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (p+q) (sh R p q (p+q) rfl a b) := by
    rw [cl_of hs]
    symm
    refine chainClass_eq _ _ _ _ _ ?_
    refine (LocalProduct.shuffleCycle_rep R {x}ᶜ {y}ᶜ p q hl za zb).trans ?_
    show relativeShuffle R {x}ᶜ {y}ᶜ p q ((singularPair R ({x}ᶜ : Set X)).iCycles p za)
      ((singularPair R ({y}ᶜ : Set Y)).iCycles q zb) = _
    rw [hza, hzb]
    exact pr_sh R {x}ᶜ {y}ᶜ p q a b
  rw [ea, eb, pointCross_rep, es]
  exact cl_cast (pointShuffleSet x y) (p+q) _

end Shuffle

/-! ## Excision for cones -/

section Cone

variable {R : Type} [CommRing R] {P Q : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace Q]

/-- A relative cycle can be moved into an open neighbourhood of the compact set. -/
theorem excision_lift (T : Set P) (hT : IsOpen T) (C : Set P) (hC : IsCompact C) (hCT : C ⊆ T)
    (n : ℕ) (b : singularChain R P n) (hb : Rel R Cᶜ n b) :
    ∃ b' : singularChain R ↥T n, Rel R (incl T ⁻¹' Cᶜ) n b' ∧
      ∀ p ∈ C, Rel R ({p}ᶜ : Set P) n b ∧ Rel R ({p}ᶜ : Set P) n (push R n (incl T) b') ∧
        cl R ({p}ᶜ : Set P) n (push R n (incl T) b') = cl R ({p}ᶜ : Set P) n b := by
  have m2 : Set.MapsTo (incl T) (incl T ⁻¹' Cᶜ) Cᶜ := fun _ h => h
  have b2 := emb_bij (R := R) (incl T) hT.isOpenEmbedding_subtypeVal C hC.isClosed
    (fun x hx => ⟨⟨x, hCT hx⟩, rfl⟩) _ rfl m2 n
  obtain ⟨y, hy⟩ := b2.2 (cl R Cᶜ n b)
  obtain ⟨b', hb', rfl⟩ := cl_surj (incl T ⁻¹' Cᶜ) n y
  have h1 := pm_cl (R := R) (incl T) m2 hb'
  rw [h1.2] at hy
  refine ⟨b', hb', fun p hp => ?_⟩
  have hCp : Cᶜ ⊆ ({p}ᶜ : Set P) := fun x hx h => hx (Set.mem_singleton_iff.mp h ▸ hp)
  refine ⟨rel_mono hCp hb, rel_mono hCp h1.1, ?_⟩
  rw [← rs_cl hCp h1.1, ← rs_cl hCp hb, hy]

/-- Excision for a cone: a pair `(a, b)` with `∂b = -j_* a` relative to the complement of a
compact set `C` can be moved into an open neighbourhood `T` of `C`, without changing the point
classes at the points of `C`. -/
theorem cone_excision (j : C(Q,P)) (T : Set P) (hT : IsOpen T) (C : Set P) (hC : IsCompact C)
    (hCT : C ⊆ T) (jT : C(↥(j ⁻¹' T), ↥T)) (hjT : ∀ v, (jT v).1 = j v.1) (k : ℕ)
    (a : singularChain R Q k) (b : singularChain R P (k+1)) (ha : Rel R (j ⁻¹' C)ᶜ k a)
    (hb : bd R k b + push R k j a ∈ supp R Cᶜ k) :
    ∃ (a' : singularChain R ↥(j ⁻¹' T) k) (b' : singularChain R ↥T (k+1)),
      Rel R (incl (j ⁻¹' T) ⁻¹' (j ⁻¹' C)ᶜ) k a' ∧
      bd R k b' + push R k jT a' ∈ supp R (incl T ⁻¹' Cᶜ) k ∧
      (∀ p (hp : p ∈ C), p ∉ Set.range j →
        Rel R ({p}ᶜ : Set P) (k+1) b ∧ Rel R ({p}ᶜ : Set P) (k+1) (push R (k+1) (incl T) b') ∧
        cl R ({p}ᶜ : Set P) (k+1) (push R (k+1) (incl T) b') = cl R ({p}ᶜ : Set P) (k+1) b ∧
        Rel R ({⟨p, hCT hp⟩}ᶜ : Set ↥T) (k+1) b') ∧
      (∀ x, j x ∈ C →
        Rel R ({x}ᶜ : Set Q) k a ∧ Rel R ({x}ᶜ : Set Q) k (push R k (incl (j ⁻¹' T)) a') ∧
        cl R ({x}ᶜ : Set Q) k (push R k (incl (j ⁻¹' T)) a') = cl R ({x}ᶜ : Set Q) k a) := by
  have hCc : IsClosed C := hC.isClosed
  have hQ : IsClosed (j ⁻¹' C) := hCc.preimage j.continuous
  have hf : IsOpenEmbedding (incl (j ⁻¹' T)) :=
    (hT.preimage j.continuous).isOpenEmbedding_subtypeVal
  have m1 : Set.MapsTo (incl (j ⁻¹' T)) (incl (j ⁻¹' T) ⁻¹' (j ⁻¹' C)ᶜ) (j ⁻¹' C)ᶜ :=
    fun _ h => h
  have b1 := emb_bij (R := R) (incl (j ⁻¹' T)) hf (j ⁻¹' C) hQ
    (fun x hx => ⟨⟨x, hCT hx⟩, rfl⟩) _ rfl m1 k
  obtain ⟨y, hy⟩ := b1.2 (cl R (j ⁻¹' C)ᶜ k a)
  obtain ⟨a0, ha0, rfl⟩ := cl_surj (incl (j ⁻¹' T) ⁻¹' (j ⁻¹' C)ᶜ) k y
  have h1 := pm_cl (R := R) (incl (j ⁻¹' T)) m1 ha0
  rw [h1.2] at hy
  obtain ⟨w, hw⟩ := (cl_eq_iff h1.1 ha).mp hy
  have hjj : push R k j (push R k (incl (j ⁻¹' T)) a0) =
      push R k (incl T) (push R k jT a0) := by
    have ec : j.comp (incl (j ⁻¹' T)) = (incl T).comp jT :=
      ContinuousMap.ext fun v => (hjT v).symm
    rw [← push_comp, ← push_comp, ec]
  have mj : Set.MapsTo j (j ⁻¹' C)ᶜ Cᶜ := fun _ h => h
  have hb1 : bd R k (b - push R (k+1) j w) + push R k (incl T) (push R k jT a0) ∈
      supp R Cᶜ k := by
    have e : bd R k (b - push R (k+1) j w) + push R k (incl T) (push R k jT a0) =
        (bd R k b + push R k j a) +
          push R k j (push R k (incl (j ⁻¹' T)) a0 - a - bd R k w) := by
      rw [← hjj, map_sub, push_bd, map_sub, map_sub]
      abel
    rw [e]
    exact add_mem hb (push_supp j mj hw)
  have m2 : Set.MapsTo (incl T) (incl T ⁻¹' Cᶜ) Cᶜ := fun _ h => h
  have b2 := fun n => emb_bij (R := R) (incl T) hT.isOpenEmbedding_subtypeVal C hCc
    (fun x hx => ⟨⟨x, hCT hx⟩, rfl⟩) _ rfl m2 n
  have mjT : Set.MapsTo jT (incl (j ⁻¹' T) ⁻¹' (j ⁻¹' C)ᶜ) (incl T ⁻¹' Cᶜ) := by
    intro v hv hc
    apply hv
    show j v.1 ∈ C
    rw [← hjT]
    exact hc
  have h2 := pm_cl (R := R) jT mjT ha0
  have h3 := pm_cl (R := R) (incl T) m2 h2.1
  have h4 : cl R Cᶜ k (push R k (incl T) (push R k jT a0)) = 0 := by
    rw [cl_eq_zero_iff h3.1]
    refine ⟨-(b - push R (k+1) j w), ?_⟩
    rw [map_neg, sub_neg_eq_add, add_comm]
    exact hb1
  have h5 : cl R (incl T ⁻¹' Cᶜ) k (push R k jT a0) = 0 := by
    apply (b2 k).1
    rw [h3.2, h4, map_zero]
  obtain ⟨w2, hw2⟩ := (cl_eq_zero_iff h2.1).mp h5
  have hz : Rel R Cᶜ (k+1) (b - push R (k+1) j w + push R (k+1) (incl T) w2) := by
    rw [rel_succ]
    have e : bd R k (b - push R (k+1) j w + push R (k+1) (incl T) w2) =
        (bd R k (b - push R (k+1) j w) + push R k (incl T) (push R k jT a0)) -
          push R k (incl T) (push R k jT a0 - bd R k w2) := by
      rw [map_add, push_bd R k (incl T), map_sub (push R k (incl T))]
      abel
    rw [e]
    exact sub_mem hb1 (push_supp (incl T) m2 hw2)
  obtain ⟨y2, hy2⟩ := (b2 (k+1)).2 (cl R Cᶜ (k+1) (b - push R (k+1) j w + push R (k+1) (incl T) w2))
  obtain ⟨zT, hzT, rfl⟩ := cl_surj (incl T ⁻¹' Cᶜ) (k+1) y2
  have h6 := pm_cl (R := R) (incl T) m2 hzT
  rw [h6.2] at hy2
  have hbzT : bd R k zT ∈ supp R (incl T ⁻¹' Cᶜ) k := (rel_succ _ _ _).mp hzT
  have hcone : bd R k (zT - w2) + push R k jT a0 ∈ supp R (incl T ⁻¹' Cᶜ) k := by
    have e : bd R k (zT - w2) + push R k jT a0 = bd R k zT + (push R k jT a0 - bd R k w2) := by
      rw [map_sub]
      abel
    rw [e]
    exact add_mem hbzT hw2
  refine ⟨a0, zT - w2, ha0, hcone, ?_, ?_⟩
  · intro p hp hpj
    have hCp : Cᶜ ⊆ ({p}ᶜ : Set P) := fun x hx h => hx (Set.mem_singleton_iff.mp h ▸ hp)
    have huniv : ∀ (n : ℕ) (c : singularChain R Q n), push R n j c ∈ supp R ({p}ᶜ : Set P) n :=
      fun n c => push_supp j (A := Set.univ) (B := ({p}ᶜ : Set P))
        (fun x _ h => hpj ⟨x, Set.mem_singleton_iff.mp h⟩)
        (supp_univ_mem n c)
    have hrb : Rel R ({p}ᶜ : Set P) (k+1) b := by
      rw [rel_succ]
      have e : bd R k b = (bd R k b + push R k j a) - push R k j a := by abel
      rw [e]
      exact sub_mem (supp_mono hCp _ hb) (huniv k a)
    obtain ⟨w3, hw3⟩ := (cl_eq_iff h6.1 hz).mp hy2
    have key : push R (k+1) (incl T) (zT - w2) - b - bd R (k+1) w3 ∈
        supp R ({p}ᶜ : Set P) (k+1) := by
      have e : push R (k+1) (incl T) (zT - w2) - b - bd R (k+1) w3 =
          (push R (k+1) (incl T) zT - (b - push R (k+1) j w + push R (k+1) (incl T) w2) -
            bd R (k+1) w3) - push R (k+1) j w := by
        rw [map_sub]
        abel
      rw [e]
      exact sub_mem (supp_mono hCp _ hw3) (huniv (k+1) w)
    have hrb' := rel_of_sub hrb w3 key
    refine ⟨hrb, hrb', (cl_eq_iff hrb' hrb).mpr ⟨w3, key⟩, ?_⟩
    rw [rel_succ]
    have e : bd R k (zT - w2) =
        (bd R k (zT - w2) + push R k jT a0) - push R k jT a0 := by abel
    rw [e]
    have hTp : incl T ⁻¹' Cᶜ ⊆ ({⟨p, hCT hp⟩}ᶜ : Set ↥T) := fun v hv h =>
      hv (by
        rw [Set.mem_singleton_iff.mp h]
        exact hp)
    refine sub_mem (supp_mono hTp _ hcone) (push_supp jT (A := Set.univ) ?_ (supp_univ_mem k a0))
    intro v _ h
    have h' : (jT v).1 = p := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
    exact hpj ⟨v.1, (hjT v).symm.trans h'⟩
  · intro x hx
    have hx' : (j ⁻¹' C)ᶜ ⊆ ({x}ᶜ : Set Q) := fun z hz h =>
      hz (by
        show j z ∈ C
        rw [Set.mem_singleton_iff.mp h]
        exact hx)
    have hra := rel_mono hx' ha
    have key := supp_mono hx' _ hw
    have hra' := rel_of_sub hra w key
    exact ⟨hra, hra', (cl_eq_iff hra' hra).mpr ⟨w, key⟩⟩

end Cone

/-! ## Transport of point classes along a partial homeomorphism -/

section Transport

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y]

/-- The class of an absolute chain as an element of point local homology. Using this name keeps
elaboration cheap when the point lies in a subtype. -/
def ptCl (R : Type) [CommRing R] {Z : Type} [TopologicalSpace Z] (z : Z) (n : ℕ)
    (c : singularChain R Z n) : pointH R z n :=
  cl R ({z}ᶜ : Set Z) n c

theorem pointMap_cl (x : X) (y : Y) (n : ℕ) (f : C(X,Y))
    (hf : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (c : singularChain R X n)
    (hc : Rel R ({x}ᶜ : Set X) n c) :
    pointMap R x y n f hf (ptCl R x n c) = cl R ({y}ᶜ : Set Y) n (push R n f c) :=
  (pm_cl (R := R) f hf hc).2

theorem pointHomeomorph_cl (e : X ≃ₜ Y) (x : X) (n : ℕ) (c : singularChain R X n)
    (hc : Rel R ({x}ᶜ : Set X) n c) :
    pointHomeomorph R e x n (ptCl R x n c) =
      cl R ({e x}ᶜ : Set Y) n (push R n ⟨e, e.continuous⟩ c) := by
  have hf : Set.MapsTo (⟨e, e.continuous⟩ : C(X,Y)) ({x}ᶜ : Set X) ({e x}ᶜ : Set Y) :=
    fun _ h he => h (e.injective he)
  exact (pm_cl (R := R) _ hf hc).2

theorem pointInclusion_cl (U : Set X) (x : X) (hx : x ∈ U) (n : ℕ) (c : singularChain R ↥U n)
    (hc : Rel R ({⟨x, hx⟩}ᶜ : Set ↥U) n c) :
    pointInclusion R U x hx n (ptCl R (⟨x, hx⟩ : ↥U) n c) =
      cl R ({x}ᶜ : Set X) n (push R n (incl U) c) :=
  pointMap_cl (R := R) _ x n (incl U) _ c hc

theorem rel_push_incl (U : Set X) (x : X) (hx : x ∈ U) (n : ℕ) (c : singularChain R ↥U n)
    (hc : Rel R ({⟨x, hx⟩}ᶜ : Set ↥U) n c) :
    Rel R ({x}ᶜ : Set X) n (push R n (incl U) c) := by
  have m : Set.MapsTo (incl U) ({⟨x, hx⟩}ᶜ : Set ↥U) ({x}ᶜ : Set X) :=
    fun v hv he => hv (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp he)))
  exact (pm_cl (R := R) (incl U) m hc).1

theorem pointTransport_eval (hex : PointExcision R) (e : PartialHomeomorph X Y) (x : X)
    (hx : x ∈ e.source) (n : ℕ) (v : pointH R (⟨x, hx⟩ : e.source) n) :
    pointTransport R hex e x hx n (pointInclusion R e.source x hx n v) =
      pointInclusion R e.target (e x) (e.map_source hx) n
        (pointHomeomorph R e.toHomeomorphSourceTarget ⟨x, hx⟩ n v) := by
  unfold pointTransport
  simp only [LinearEquiv.trans_apply]
  have h : (LinearEquiv.ofBijective (pointInclusion R e.source x hx n)
      (hex X e.source e.open_source x hx n)).symm (pointInclusion R e.source x hx n v) = v :=
    (LinearEquiv.ofBijective (pointInclusion R e.source x hx n)
      (hex X e.source e.open_source x hx n)).symm_apply_apply v
  rw [h]
  try rfl

theorem pointTransport_cl (hex : PointExcision R) (e : PartialHomeomorph X Y) (x : X)
    (hx : x ∈ e.source) (n : ℕ) (g : C(↥e.target, X)) (hg : ∀ v : ↥e.target, g v = e.symm v.1)
    (c : singularChain R ↥e.target n)
    (hc : Rel R ({⟨e x, e.map_source hx⟩}ᶜ : Set ↥e.target) n c) :
    Rel R ({x}ᶜ : Set X) n (push R n g c) ∧
      Rel R ({e x}ᶜ : Set Y) n (push R n (incl e.target) c) ∧
      pointTransport R hex e x hx n (cl R ({x}ᶜ : Set X) n (push R n g c)) =
        cl R ({e x}ᶜ : Set Y) n (push R n (incl e.target) c) := by
  let e' : ↥e.source ≃ₜ ↥e.target := e.toHomeomorphSourceTarget
  let hinv : C(↥e.target, ↥e.source) := ⟨e'.symm, e'.symm.continuous⟩
  have m0 : Set.MapsTo hinv ({⟨e x, e.map_source hx⟩}ᶜ : Set ↥e.target)
      ({⟨x, hx⟩}ᶜ : Set ↥e.source) := fun v hv he => hv (by
    have h : v = e' ⟨x, hx⟩ := by
      rw [← Set.mem_singleton_iff.mp he]
      exact (e'.apply_symm_apply v).symm
    exact Set.mem_singleton_iff.mpr h)
  have h1 := pm_cl (R := R) hinv m0 hc
  have h2 := rel_push_incl (R := R) e.source x hx n (push R n hinv c) h1.1
  have eg : g = (incl e.source).comp hinv := ContinuousMap.ext fun v => (hg v).trans rfl
  have eg' : push R n g c = push R n (incl e.source) (push R n hinv c) := by
    rw [eg, push_comp]
  have h3 := rel_push_incl (R := R) e.target (e x) (e.map_source hx) n c hc
  refine ⟨eg' ▸ h2, h3, ?_⟩
  rw [eg', ← pointInclusion_cl (R := R) e.source x hx n _ h1.1, pointTransport_eval,
    ← pointInclusion_cl (R := R) e.target (e x) (e.map_source hx) n c hc]
  refine congrArg (pointInclusion R e.target (e x) (e.map_source hx) n) ?_
  refine (pointHomeomorph_cl (R := R) e' ⟨x, hx⟩ n (push R n hinv c) h1.1).trans ?_
  have eid : (⟨e', e'.continuous⟩ : C(↥e.source, ↥e.target)).comp hinv = ContinuousMap.id _ :=
    ContinuousMap.ext fun v => e'.apply_symm_apply v
  rw [← push_comp, eid, push_id]
  try rfl

end Transport

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

end
