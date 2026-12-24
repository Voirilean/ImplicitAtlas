import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main
import ImplicitAtlas.Specs.Full.GA.OrientationSheafIdentification

/-!
# Chain level tools for the relief stalk computation (Pardon A.6.2–A.6.7)

* classes of relative cycles given by absolute chains;
* excision along an open embedding, for compact (closed) sets;
* a simplex generates the relative homology of the complement of a shrunken simplex.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ReliefStalk

/-! ## Classes in the homology of a chain complex -/

section Class

variable {R : Type} [CommRing R] (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ)

theorem next_eq (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k
  · exact ChainComplex.next_nat_zero
  · exact ChainComplex.next_nat_succ _

theorem chainClass_eq (b : P.X k) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (z : P.cycles k) (hz : P.iCycles k z = b) : chainClass P k b hb = P.homologyπ k z := by
  have hg : ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b) ≫
      P.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    show P.d k ((ComplexShape.down ℕ).next k) (r • b) = 0
    rw [map_smul, hb, smul_zero]
  show P.homologyπ k ((P.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
      ((ComplexShape.down ℕ).next k) rfl hg).hom 1) = P.homologyπ k z
  congr 1
  apply (ModuleCat.mono_iff_injective (P.iCycles k)).mp inferInstance
  refine (ConcreteCategory.congr_hom (P.liftCycles_i
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
    ((ComplexShape.down ℕ).next k) rfl hg) (1 : R)).trans ?_
  show (1 : R) • b = P.iCycles k z
  rw [one_smul, hz]

theorem chainClass_add (b b' : P.X k) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (hb' : P.d k ((ComplexShape.down ℕ).next k) b' = 0)
    (h : P.d k ((ComplexShape.down ℕ).next k) (b + b') = 0) :
    chainClass P k (b + b') h = chainClass P k b hb + chainClass P k b' hb' := by
  obtain ⟨z, hz⟩ := lift_cycle P k b hb
  obtain ⟨z', hz'⟩ := lift_cycle P k b' hb'
  rw [chainClass_eq P k (b + b') h (z + z') (by rw [map_add, hz, hz']),
    chainClass_eq P k b hb z hz, chainClass_eq P k b' hb' z' hz', map_add]

theorem chainClass_smul (r : R) (b : P.X k) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (h : P.d k ((ComplexShape.down ℕ).next k) (r • b) = 0) :
    chainClass P k (r • b) h = r • chainClass P k b hb := by
  obtain ⟨z, hz⟩ := lift_cycle P k b hb
  rw [chainClass_eq P k (r • b) h (r • z) (by rw [map_smul, hz]),
    chainClass_eq P k b hb z hz, map_smul]

theorem chainClass_eq_zero_iff (b : P.X k) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0) :
    chainClass P k b hb = 0 ↔ ∃ w : P.X (k+1), P.d (k+1) k w = b := by
  obtain ⟨z, hz⟩ := lift_cycle P k b hb
  rw [chainClass_eq P k b hb z hz, homologyπ_eq_zero, hz]

theorem chainClass_surj (v : P.homology k) :
    ∃ (b : P.X k) (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0), chainClass P k b hb = v := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ k)).mp inferInstance v
  have hb : P.d k ((ComplexShape.down ℕ).next k) (P.iCycles k z) = 0 :=
    congrArg (fun g : P.cycles k ⟶ P.X _ => g z) (P.iCycles_d k _)
  exact ⟨_, hb, (chainClass_eq P k _ hb z rfl).trans hz⟩

theorem chainClass_map {Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (b : P.X k)
    (hb : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (h : Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0) :
    HomologicalComplex.homologyMap φ k (chainClass P k b hb) = chainClass Q k (φ.f k b) h := by
  obtain ⟨z, hz⟩ := lift_cycle P k b hb
  have iN : Q.iCycles k (HomologicalComplex.cyclesMap φ k z) = φ.f k b := by
    rw [← hz]
    exact congrArg (fun g : P.cycles k ⟶ Q.X k => g z) (HomologicalComplex.cyclesMap_i φ k)
  rw [chainClass_eq P k b hb z hz, chainClass_eq Q k _ h _ iN]
  exact congrArg (fun g : P.cycles k ⟶ Q.homology k => g z)
    (HomologicalComplex.homologyπ_naturality φ k)

end Class

/-! ## Relative cycles represented by absolute chains -/

section Relative

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def pr (A : Set X) (k : ℕ) : singularChain R X k →ₗ[R] (singularPair R A).X k :=
  ((singularPairProj R A).f k).hom

/-- The absolute chain `c` is a cycle of the pair `(X, A)`. -/
def Rel (A : Set X) (k : ℕ) (c : singularChain R X k) : Prop :=
  (singularPair R A).d k ((ComplexShape.down ℕ).next k) (pr R A k c) = 0

open Classical in
/-- The class of a relative cycle (zero on other chains). -/
def cl (A : Set X) (k : ℕ) (c : singularChain R X k) : (singularPair R A).homology k :=
  if h : Rel R A k c then chainClass (singularPair R A) k (pr R A k c) h else 0

variable {R}

theorem cl_of {A : Set X} {k : ℕ} {c : singularChain R X k} (h : Rel R A k c) :
    cl R A k c = chainClass (singularPair R A) k (pr R A k c) h := dif_pos h

theorem pr_eq_zero (A : Set X) (k : ℕ) (c : singularChain R X k) :
    pr R A k c = 0 ↔ c ∈ supp R A k := proj_eq_zero R A k c

theorem pr_surj (A : Set X) (k : ℕ) : Function.Surjective (pr R A k) := proj_surjective R A k

theorem rel_zero (A : Set X) (c : singularChain R X 0) : Rel R A 0 c := by
  unfold Rel
  rw [(singularPair R A).shape _ _ (by simp)]
  rfl

theorem rel_succ (A : Set X) (k : ℕ) (c : singularChain R X (k+1)) :
    Rel R A (k+1) c ↔ bd R k c ∈ supp R A k := by
  unfold Rel
  rw [ChainComplex.next_nat_succ]
  change (singularPair R A).d (k+1) k ((singularPairProj R A).f (k+1) c) = 0 ↔ _
  rw [proj_d, proj_eq_zero]

theorem supp_mono {A B : Set X} (h : A ⊆ B) (k : ℕ) : supp R A k ≤ supp R B k :=
  supp_le_of_single R _ fun _ hσ => single_mem_supp R (hσ.trans h) 1

theorem rel_mono {A B : Set X} (h : A ⊆ B) {k : ℕ} {c : singularChain R X k}
    (hc : Rel R A k c) : Rel R B k c := by
  cases k with
  | zero => exact rel_zero _ _
  | succ k =>
    rw [rel_succ] at hc ⊢
    exact supp_mono h _ hc

theorem rel_add {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h : Rel R A k c)
    (h' : Rel R A k c') : Rel R A k (c + c') := by
  unfold Rel at *
  rw [map_add, map_add, h, h', add_zero]

theorem rel_smul {A : Set X} {k : ℕ} {c : singularChain R X k} (r : R) (h : Rel R A k c) :
    Rel R A k (r • c) := by
  unfold Rel at *
  rw [map_smul, map_smul, h, smul_zero]

theorem cl_add {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h : Rel R A k c)
    (h' : Rel R A k c') : cl R A k (c + c') = cl R A k c + cl R A k c' := by
  have h'' := rel_add h h'
  have e : pr R A k (c + c') = pr R A k c + pr R A k c' := map_add _ _ _
  rw [cl_of h, cl_of h', cl_of h'']
  have key : ∀ (b : (singularPair R A).X k) (_ : b = pr R A k c + pr R A k c')
      (hb : (singularPair R A).d k ((ComplexShape.down ℕ).next k) b = 0),
      chainClass (singularPair R A) k b hb =
        chainClass (singularPair R A) k (pr R A k c) h +
          chainClass (singularPair R A) k (pr R A k c') h' := by
    rintro b rfl hb
    exact chainClass_add _ _ _ _ _ _ _
  exact key _ e _

theorem cl_smul {A : Set X} {k : ℕ} {c : singularChain R X k} (r : R) (h : Rel R A k c) :
    cl R A k (r • c) = r • cl R A k c := by
  have h'' := rel_smul r h
  have e : pr R A k (r • c) = r • pr R A k c := map_smul _ _ _
  rw [cl_of h, cl_of h'']
  have key : ∀ (b : (singularPair R A).X k) (_ : b = r • pr R A k c)
      (hb : (singularPair R A).d k ((ComplexShape.down ℕ).next k) b = 0),
      chainClass (singularPair R A) k b hb = r • chainClass (singularPair R A) k (pr R A k c) h := by
    rintro b rfl hb
    exact chainClass_smul _ _ _ _ _ _
  exact key _ e _

theorem cl_eq_zero_iff {A : Set X} {k : ℕ} {c : singularChain R X k} (h : Rel R A k c) :
    cl R A k c = 0 ↔ ∃ q : singularChain R X (k+1), c - bd R k q ∈ supp R A k := by
  have hd : ∀ q : singularChain R X (k+1),
      (singularPair R A).d (k+1) k (pr R A (k+1) q) = pr R A k (bd R k q) :=
    fun q => proj_d R A k q
  rw [cl_of h, chainClass_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨q, rfl⟩ := pr_surj A (k+1) w
    refine ⟨q, ?_⟩
    rw [← pr_eq_zero, map_sub, ← hd, hw, sub_self]
  · rintro ⟨q, hq⟩
    refine ⟨pr R A (k+1) q, ?_⟩
    rw [hd]
    rw [← pr_eq_zero, map_sub, sub_eq_zero] at hq
    exact hq.symm

theorem rel_of_supp {A : Set X} {k : ℕ} {c : singularChain R X k} (h : c ∈ supp R A k) :
    Rel R A k c := by
  unfold Rel
  rw [(pr_eq_zero A k c).mpr h, map_zero]

theorem cl_surj (A : Set X) (k : ℕ) (v : (singularPair R A).homology k) :
    ∃ c : singularChain R X k, Rel R A k c ∧ cl R A k c = v := by
  obtain ⟨b, hb, he⟩ := chainClass_surj (singularPair R A) k v
  obtain ⟨c, rfl⟩ := pr_surj A k b
  exact ⟨c, hb, (cl_of (R := R) (A := A) (c := c) hb).trans he⟩

/-- The map of relative homology induced by a map of pairs. -/
def pm (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) (k : ℕ) :
    (singularPair R A).homology k →ₗ[R] (singularPair R B).homology k :=
  (HomologicalComplex.homologyMap (pairMap R A B f hf) k).hom

theorem pm_cl {A : Set X} {B : Set Y} (f : C(X,Y)) (hf : Set.MapsTo f A B) {k : ℕ}
    {c : singularChain R X k} (h : Rel R A k c) :
    Rel R B k (push R k f c) ∧ pm A B f hf k (cl R A k c) = cl R B k (push R k f c) := by
  have e : (pairMap R A B f hf).f k (pr R A k c) = pr R B k (push R k f c) :=
    congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f k c)
      (pairMap_proj R A B f hf)
  have hd : (singularPair R B).d k ((ComplexShape.down ℕ).next k)
      ((pairMap R A B f hf).f k (pr R A k c)) = 0 := by
    have := ConcreteCategory.congr_hom
      ((pairMap R A B f hf).comm k ((ComplexShape.down ℕ).next k)) (pr R A k c)
    refine this.trans ?_
    change (pairMap R A B f hf).f _ ((singularPair R A).d k ((ComplexShape.down ℕ).next k)
      (pr R A k c)) = 0
    rw [h, map_zero]
  have hrel : Rel R B k (push R k f c) := by
    unfold Rel
    rw [← e]
    exact hd
  refine ⟨hrel, ?_⟩
  rw [cl_of h, cl_of hrel]
  refine (chainClass_map (singularPair R A) k (pairMap R A B f hf) _ h hd).trans ?_
  have key : ∀ (b b' : (singularPair R B).X k) (_ : b = b')
      (hb : (singularPair R B).d k ((ComplexShape.down ℕ).next k) b = 0)
      (hb' : (singularPair R B).d k ((ComplexShape.down ℕ).next k) b' = 0),
      chainClass (singularPair R B) k b hb = chainClass (singularPair R B) k b' hb' := by
    rintro b _ rfl hb hb'
    rfl
  exact key _ _ e _ _

theorem push_id (k : ℕ) (c : singularChain R X k) : push R k (ContinuousMap.id X) c = c := by
  refine chain_induction R k (P := fun c => push R k (ContinuousMap.id X) c = c) ?_ ?_ ?_ c
  · exact map_zero _
  · intro x y hx hy
    show push R k _ (x + y) = x + y
    rw [map_add, hx, hy]
  · intro σ a
    rw [push_single, ContinuousMap.id_comp]

/-- Restriction of relative homology classes. -/
def rs (A B : Set X) (h : A ⊆ B) (k : ℕ) :
    (singularPair R A).homology k →ₗ[R] (singularPair R B).homology k :=
  pm A B (ContinuousMap.id X) h k

theorem rs_cl {A B : Set X} (h : A ⊆ B) {k : ℕ} {c : singularChain R X k} (hc : Rel R A k c) :
    rs A B h k (cl R A k c) = cl R B k c := by
  have := (pm_cl (R := R) (A := A) (B := B) (ContinuousMap.id X) h hc).2
  rwa [push_id] at this

theorem pm_comp {Z : Type} [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}
    (f : C(X,Y)) (hf : Set.MapsTo f A B) (g : C(Y,Z)) (hg : Set.MapsTo g B C) (k : ℕ)
    (x : (singularPair R A).homology k) :
    pm B C g hg k (pm A B f hf k x) = pm A C (g.comp f) (hg.comp hf) k x := by
  obtain ⟨c, hc, rfl⟩ := cl_surj A k x
  have h1 := pm_cl (R := R) f hf hc
  have h2 := pm_cl (R := R) g hg h1.1
  have h3 := pm_cl (R := R) (g.comp f) (hg.comp hf) hc
  rw [h1.2, h2.2, h3.2, push_comp]

theorem pm_congr {A : Set X} {B : Set Y} (f g : C(X,Y)) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g A B) (e : f = g) (k : ℕ) (x : (singularPair R A).homology k) :
    pm A B f hf k x = pm A B g hg k x := by
  subst e
  rfl

/-! ## Excision along open embeddings -/

def embHomeo {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z] (f : V → Z)
    (hf : IsEmbedding f) : V ≃ₜ Set.range f where
  toEquiv := Equiv.ofInjective f hf.injective
  continuous_toFun := hf.continuous.subtype_mk _
  continuous_invFun := by
    apply hf.continuous_iff.mpr
    have e : f ∘ (Equiv.ofInjective f hf.injective).symm = Subtype.val :=
      funext fun x => Equiv.apply_ofInjective_symm hf.injective x
    change Continuous (f ∘ (Equiv.ofInjective f hf.injective).symm)
    rw [e]
    exact continuous_subtype_val

theorem compactExcision (Z : Type) [TopologicalSpace Z] (U : Set Z) (hU : IsOpen U) (K : Set Z)
    (hK : IsClosed K) (hKU : K ⊆ U) (n : ℕ) (hf : Set.MapsTo
      (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U) (Subtype.val ⁻¹' Kᶜ : Set U) Kᶜ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R (Subtype.val ⁻¹' Kᶜ : Set U) Kᶜ
        (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U) hf) n) := by
  let j : C(↥U, Z) := ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U
  let A : Set Z := Kᶜ
  let A' : Set U := Subtype.val ⁻¹' Kᶜ
  change Function.Bijective (HomologicalComplex.homologyMap (pairMap R A' A j hf) n)
  let 𝒰 : Bool → Set Z := fun k => bif k then U else A
  have hopen : ∀ k, IsOpen (𝒰 k) := by
    intro k
    cases k
    · exact hK.isOpen_compl
    · exact hU
  have hcov : ∀ x : Z, ∃ k, x ∈ 𝒰 k := by
    intro x
    by_cases h : x ∈ K
    · exact ⟨true, hKU h⟩
    · exact ⟨false, h⟩
  let Small (m : ℕ) : Submodule R (singularChain R Z m) :=
    Submodule.span R {y : singularChain R Z m | ∃ σ : C(stdSimplex m, Z),
      (∃ k, Set.range σ ⊆ 𝒰 k) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (m : ℕ) (k : Bool) : supp R (𝒰 k) m ≤ Small m :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨k, hσ⟩, rfl⟩
  have hU' (m : ℕ) (e : singularChain R U m) : push R m j e ∈ Small m :=
    hsmall m true (push_mem_supp R U m e)
  have hdecomp (m : ℕ) (s : singularChain R Z m) (hs : s ∈ Small m) :
      ∃ e : singularChain R U m, ∃ t ∈ supp R A m, s = push R m j e + t := by
    have hle : Small m ≤ LinearMap.range (push R m j) ⊔ supp R A m := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      cases k
      · exact Submodule.mem_sup_right (single_mem_supp R hk 1)
      · exact Submodule.mem_sup_left (supp_le_range R U m (single_mem_supp R hk 1))
    obtain ⟨y, ⟨e, rfl⟩, t, ht, h⟩ := Submodule.mem_sup.mp (hle hs)
    exact ⟨e, t, ht, h.symm⟩
  have hφ (m : ℕ) (e : singularChain R U m) :
      (pairMap R A' A j hf).f m ((singularPairProj R A').f m e) =
        (singularPairProj R A).f m (push R m j e) :=
    congrArg (fun g : (singularFunctor R).obj (TopCat.of ↥U) ⟶ singularPair R A => g.f m e)
      (pairMap_proj R A' A j hf)
  apply homology_bijective
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective R A n y
    cases n with
    | zero =>
      have hc : c ∈ Small 0 := by
        refine chain_induction R 0 (P := fun c => c ∈ Small 0) (zero_mem _)
          (fun x y hx hy => add_mem hx hy) (fun σ r => ?_) c
        rw [single_eq_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        obtain ⟨k, hk⟩ := hcov (σ (Classical.choice (show Nonempty (Pt 0) from
          ⟨⟨fun _ => 1, by
            change (∑ _j : Fin 1, (1 : NNReal)) = 1
            simp⟩⟩)))
        refine ⟨σ, ⟨k, ?_⟩, rfl⟩
        rintro x ⟨t, rfl⟩
        rw [point_zero t]
        exact hk
      obtain ⟨e, t, ht, rfl⟩ := hdecomp 0 c hc
      refine ⟨(singularPairProj R A').f 0 e, ?_, 0, ?_⟩
      · have h0 : (singularPair R A').d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
          (singularPair R A').shape _ _ (by simp)
        rw [h0]
        rfl
      · rw [map_zero, hφ, map_add, (proj_eq_zero R A 0 t).mpr ht, add_zero, sub_self]
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m+1) = m := ChainComplex.next_nat_succ m
      rw [hnext] at hy ⊢
      rw [proj_d, proj_eq_zero] at hy
      obtain ⟨s, hs, b, hc⟩ := smallSimplices_boundary R Z Bool 𝒰 hopen hcov m c
        (hsmall m false hy)
      change c = s + bd R (m+1) b at hc
      obtain ⟨e, t, ht, hs'⟩ := hdecomp (m+1) s hs
      refine ⟨(singularPairProj R A').f (m+1) e, ?_, (singularPairProj R A).f (m+2) b, ?_⟩
      · rw [proj_d, proj_eq_zero]
        apply supp_reflect
        rw [← push_bd]
        have e1 : push R (m+1) j e = c - bd R (m+1) b - t := by
          rw [hc, hs']; abel
        change bd R m (push R (m+1) j e) ∈ supp R A m
        rw [e1, map_sub, map_sub, bd_bd, sub_zero]
        exact sub_mem hy (bd_mem_supp R ht)
      · rw [proj_d, hφ, ← map_sub]
        have e1 : c - push R (m+1) j e = bd R (m+1) b + t := by
          rw [hc, hs']; abel
        rw [e1, map_add, (proj_eq_zero R A (m+1) t).mpr ht, add_zero]
  · intro x _ hw
    obtain ⟨e, rfl⟩ := proj_surjective R A' n x
    obtain ⟨w, hw⟩ := hw
    obtain ⟨b, rfl⟩ := proj_surjective R A (n+1) w
    rw [proj_d, hφ, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hb : bd R n b ∈ Small n := by
      have e1 : bd R n b = push R n j e + (bd R n b - push R n j e) := by abel
      rw [e1]
      exact add_mem (hU' n e) (hsmall n false hw)
    obtain ⟨s, hs, b', hb'⟩ := smallSimplices_boundary R Z Bool 𝒰 hopen hcov n b hb
    change b = s + bd R (n+1) b' at hb'
    obtain ⟨f, r, hr, hs'⟩ := hdecomp (n+1) s hs
    refine ⟨(singularPairProj R A').f (n+1) f, ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero]
    apply supp_reflect
    have e1 : bd R n b = push R n j (bd R n f) + bd R n r := by
      rw [hb', map_add, bd_bd, add_zero, hs', map_add, push_bd]
    have e2 : push R n j (bd R n f - e) = (bd R n b - push R n j e) - bd R n r := by
      rw [map_sub, e1]; abel
    change push R n j (bd R n f - e) ∈ supp R A n
    rw [e2]
    exact sub_mem hw (bd_mem_supp R hr)

theorem homeo_bij (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (h : ∀ x, x ∈ A ↔ e x ∈ B)
    (hf : Set.MapsTo (⟨e, e.continuous⟩ : C(X,Y)) A B) (n : ℕ) :
    Function.Bijective (pm (R := R) A B ⟨e, e.continuous⟩ hf n) := by
  let f : C(X,Y) := ⟨e, e.continuous⟩
  let g : C(Y,X) := ⟨e.symm, e.symm.continuous⟩
  have hg : Set.MapsTo g B A := fun y hy => (h _).mpr (by
    change e (e.symm y) ∈ B
    rwa [e.apply_symm_apply])
  have hgf : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => e.symm_apply_apply x
  have hfg : f.comp g = ContinuousMap.id Y := ContinuousMap.ext fun y => e.apply_symm_apply y
  have h1 : ∀ x, pm (R := R) B A g hg n (pm A B f hf n x) = x := by
    intro x
    obtain ⟨c, hc, rfl⟩ := cl_surj A n x
    have a := pm_cl (R := R) f hf hc
    have b := pm_cl (R := R) g hg a.1
    rw [a.2, b.2, ← push_comp, hgf, push_id]
  have h2 : ∀ y, pm (R := R) A B f hf n (pm B A g hg n y) = y := by
    intro y
    obtain ⟨c, hc, rfl⟩ := cl_surj B n y
    have a := pm_cl (R := R) g hg hc
    have b := pm_cl (R := R) f hf a.1
    rw [a.2, b.2, ← push_comp, hfg, push_id]
  exact ⟨fun x y hxy => by rw [← h1 x, ← h1 y, hxy], fun y => ⟨_, h2 y⟩⟩

theorem emb_bij {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z] (f : C(V,Z))
    (hf : IsOpenEmbedding f) (K : Set Z) (hK : IsClosed K) (hKf : K ⊆ Set.range f) (A : Set V)
    (hA : A = f ⁻¹' Kᶜ) (h : Set.MapsTo f A Kᶜ) (n : ℕ) :
    Function.Bijective (pm (R := R) A Kᶜ f h n) := by
  let e : V ≃ₜ Set.range f := embHomeo f hf.isEmbedding
  let A' : Set (Set.range f) := Subtype.val ⁻¹' Kᶜ
  have h1 : Set.MapsTo (⟨e, e.continuous⟩ : C(V, Set.range f)) A A' := by
    intro x hx
    rw [hA] at hx
    exact hx
  have h2 : Set.MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (Set.range f)) A' Kᶜ :=
    fun _ hy => hy
  have b1 := homeo_bij (R := R) e A A' (fun x => by rw [hA]; exact Iff.rfl) h1 n
  have b2 : Function.Bijective (pm (R := R) A' Kᶜ
      (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (Set.range f)) h2 n) :=
    compactExcision (R := R) Z (Set.range f) hf.isOpen_range K hK hKf n h2
  have key : (pm (R := R) A Kᶜ f h n : _ → _) =
      (pm A' Kᶜ (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl (Set.range f)) h2 n) ∘
        (pm A A' ⟨e, e.continuous⟩ h1 n) := by
    funext x
    rw [Function.comp_apply, pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _
  rw [key]
  exact b2.comp b1

/-- Freeness on a class is preserved and reflected by an injective (here bijective) map. -/
theorem free_iff {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Bijective f) (x : M) :
    Function.Bijective (fun r : R => r • f x) ↔ Function.Bijective (fun r : R => r • x) := by
  have e : (fun r : R => r • f x) = f ∘ (fun r : R => r • x) := by
    funext r
    rw [Function.comp_apply, map_smul]
  rw [e]
  exact Function.Bijective.of_comp_iff' hf _

theorem free_push {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z] (f : C(V,Z))
    (A : Set V) (B : Set Z) (h : Set.MapsTo f A B) (n : ℕ)
    (b : Function.Bijective (pm (R := R) A B f h n)) (c : singularChain R V n)
    (hc : Rel R A n c) :
    Function.Bijective (fun r : R => r • cl R B n (push R n f c)) ↔
      Function.Bijective (fun r : R => r • cl R A n c) := by
  rw [← (pm_cl (R := R) f h hc).2]
  exact free_iff _ b _

/-! ## Supports of chains -/

theorem push_supp (f : C(X,Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B) {n : ℕ}
    {c : singularChain R X n} (hc : c ∈ supp R A n) : push R n f c ∈ supp R B n := by
  have : supp R A n ≤ (supp R B n).comap (push R n f) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    rw [Submodule.mem_comap, push_single]
    refine single_mem_supp R ?_ 1
    rintro _ ⟨u, rfl⟩
    exact h (hσ ⟨u, rfl⟩)
  exact this hc

theorem push_inj (f : C(X,Y)) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (push R n f) := by
  intro a b h
  have hi : Function.Injective (fun σ : C(Pt n, X) => f.comp σ) := by
    intro σ τ e
    exact ContinuousMap.ext fun t => hf (DFunLike.congr_fun e t)
  apply Finsupp.mapDomain_injective hi
  rw [← push_eq_mapDomain, ← push_eq_mapDomain]
  exact h

theorem lift_supp (f : C(X,Y)) (hf : IsEmbedding f) (A : Set X) (n : ℕ)
    (c : singularChain R Y n) (hc : c ∈ supp R (f '' A) n) :
    ∃ c₀ ∈ supp R A n, push R n f c₀ = c := by
  have : supp R (f '' A) n ≤ (supp R A n).map (push R n f) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    have hr : ∀ u, σ u ∈ Set.range f := fun u => Set.image_subset_range f A (hσ ⟨u, rfl⟩)
    let e := embHomeo f hf
    let τ : C(Pt n, X) := ⟨fun u => e.symm ⟨σ u, hr u⟩,
      e.symm.continuous.comp (σ.continuous.subtype_mk _)⟩
    have hfτ : ∀ u, f (τ u) = σ u := fun u =>
      congrArg Subtype.val (e.apply_symm_apply ⟨σ u, hr u⟩)
    refine ⟨single R τ 1, single_mem_supp R ?_ 1, ?_⟩
    · rintro _ ⟨u, rfl⟩
      obtain ⟨x, hx, hxu⟩ := hσ ⟨u, rfl⟩
      have : τ u = x := hf.injective ((hfτ u).trans hxu.symm)
      rw [this]
      exact hx
    · rw [push_single]
      congr 1
      exact ContinuousMap.ext hfτ
  exact Submodule.mem_map.mp (this hc)

instance pt_compact (n : ℕ) : CompactSpace (Pt n) := by
  have h : IsCompact {f : Fin (n+1) → NNReal | ∑ i, f i = 1} := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : NNReal)) (b := 1))
      (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const) ?_
    intro f hf i _
    refine ⟨zero_le _, ?_⟩
    have := Finset.single_le_sum (fun j _ => zero_le (f j)) (Finset.mem_univ i)
    rwa [show ∑ j, f j = 1 from hf] at this
  exact isCompact_iff_compactSpace.mp h

theorem compact_supp {A : Set X} {n : ℕ} {c : singularChain R X n} (hc : c ∈ supp R A n) :
    ∃ C ⊆ A, IsCompact C ∧ c ∈ supp R C n := by
  have h := (Finsupp.mem_supported R (c : C(Pt n, X) →₀ R)).mp hc
  let c' : C(Pt n, X) →₀ R := c
  let g : C(Pt n, X) → Set X := fun σ => Set.range σ
  refine ⟨⋃ σ ∈ c'.support, g σ, ?_, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun σ hσ => h hσ
  · exact c'.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous
  · refine (Finsupp.mem_supported R c').mpr fun σ hσ => ?_
    exact Set.subset_biUnion_of_mem (u := g) hσ

theorem compact_rel {A : Set X} {n : ℕ} {c : singularChain R X n} (hc : Rel R A n c) :
    ∃ C ⊆ A, IsCompact C ∧ Rel R C n c := by
  cases n with
  | zero => exact ⟨∅, Set.empty_subset _, isCompact_empty, rel_zero _ _⟩
  | succ n =>
    rw [rel_succ] at hc
    obtain ⟨C, hC, hCc, h⟩ := compact_supp hc
    exact ⟨C, hC, hCc, (rel_succ _ _ _).mpr h⟩

end Relative

/-! ## Simplices -/

section Simplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n : ℕ} (p : AffineBasis (Fin (n+1)) ℝ E)

theorem coord_cont (i : Fin (n+1)) : Continuous (p.coord i) :=
  (p.coord i).continuous_of_finiteDimensional

theorem coord_affE {m : ℕ} (i : Fin (n+1)) (f : Fin (m+1) → E) (u : Pt m) :
    p.coord i (affE f u) = ∑ j, ((u.val j : NNReal) : ℝ) * p.coord i (f j) := by
  have hu : ∑ j : Fin (m+1), ((u.val j : NNReal) : ℝ) = 1 := by
    have h : ∑ j : Fin (m+1), u.val j = 1 := u.property
    rw [← NNReal.coe_sum, h, NNReal.coe_one]
  have d : ∀ x, p.coord i x = (p.coord i).linear x + p.coord i 0 := fun x =>
    congrFun (p.coord i).decomp x
  have key : ∀ w : Fin (m+1) → ℝ, ∑ j, w j = 1 →
      p.coord i (∑ j, w j • f j) = ∑ j, w j * p.coord i (f j) := by
    intro w hw
    rw [d, map_sum]
    have e : ∀ j, w j * p.coord i (f j) =
        (p.coord i).linear (w j • f j) + w j * p.coord i 0 := by
      intro j
      rw [map_smul, smul_eq_mul, d (f j), mul_add]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  exact key (fun j => ((u.val j : NNReal) : ℝ)) hu

theorem face_coord {m : ℕ} (p : AffineBasis (Fin (m+2)) ℝ E) (i : Fin (m+2)) (u : Pt m) :
    p.coord i (affE (fun j => p (i.succAbove j)) u) = 0 := by
  rw [coord_affE]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [p.coord_apply_ne (Fin.succAbove_ne i j).symm, mul_zero]

theorem simplex_coord_nonneg (u : Pt n) (i : Fin (n+1)) : 0 ≤ p.coord i (affE p u) := by
  rw [coord_affE]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [p.coord_apply]
  split
  · exact zero_le_one
  · exact le_rfl

theorem nonneg_compact : IsCompact {x | ∀ i, 0 ≤ p.coord i x} := by
  have h : {x | ∀ i, 0 ≤ p.coord i x} =
      (fun w : Fin (n+1) → ℝ => ∑ i, w i • p i) '' stdSimplex ℝ (Fin (n+1)) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => p.coord i x, ⟨hx, p.sum_coord_apply_eq_one x⟩,
        p.linear_combination_coord_eq_self x⟩
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩ i
      have e := p.coord_apply_combination_of_mem (Finset.mem_univ i) (w := w) hw1
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1] at e
      change p.coord i (∑ i, w i • p i) = w i at e
      show 0 ≤ p.coord i (∑ i, w i • p i)
      rw [e]
      exact hw0 i
  rw [h]
  exact (isCompact_stdSimplex (Fin (n+1))).image
    (continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const)

theorem shrunk_compact (c : Fin (n+1) → ℝ) (hc : ∀ i, 0 ≤ c i) :
    IsCompact {x | ∀ i, c i ≤ p.coord i x} := by
  refine (nonneg_compact p).of_isClosed_subset ?_ fun x hx i => (hc i).trans (hx i)
  have e : {x | ∀ i, c i ≤ p.coord i x} = ⋂ i, {x | c i ≤ p.coord i x} := by
    ext x
    simp
  rw [e]
  exact isClosed_iInter fun i => isClosed_le continuous_const (coord_cont p i)

theorem simplex_rel (R : Type) [CommRing R] (Y : Set E)
    (hY : ∀ x, (∃ i, p.coord i x = 0) → x ∈ Y) : Rel R Y n (single R (affE p) 1) := by
  cases n with
  | zero => exact rel_zero _ _
  | succ k =>
    rw [rel_succ, bd_single]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1)
    rw [affE_comp_coface]
    rintro _ ⟨u, rfl⟩
    exact hY _ ⟨i, face_coord p i u⟩

/-- The simplex of an affine basis is a free generator of the homology of `E` relative to the
complement of any shrunken simplex. -/
theorem simplex_gen (R : Type) [CommRing R] (c : Fin (n+1) → ℝ) (h0 : ∀ i, 0 < c i)
    (h1 : ∑ i, c i ≤ 1) (Y : Set E) (hY : Y = {x | ∀ i, c i ≤ p.coord i x}ᶜ) :
    Rel R Y n (single R (affE p) 1) ∧
      Function.Bijective (fun r : R => r • cl R Y n (single R (affE p) 1)) := by
  have key : ∃ z : (singularPair R Y).cycles n,
      (singularPair R Y).iCycles n z = ((singularPairProj R Y).f n).hom' (single R (affE p) 1) ∧
      Function.Bijective (fun r : R => r • (singularPair R Y).homologyπ n z) := by
    cases n with
    | zero =>
      have hY0 : Y = ∅ := by
        rw [hY, Set.compl_empty_iff, Set.eq_univ_iff_forall]
        intro x i
        have h := p.sum_coord_apply_eq_one x
        rw [Fin.sum_univ_one] at h
        rw [Fin.sum_univ_one] at h1
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi, h]
        exact h1
      have hsub : Subsingleton E := by
        refine ⟨fun x y => p.ext_elem fun i => ?_⟩
        have hx := p.sum_coord_apply_eq_one x
        have hy := p.sum_coord_apply_eq_one y
        rw [Fin.sum_univ_one] at hx hy
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi, hx, hy]
      refine rel_generator R Y 0 (single R (affE p) 1) trivial ?_ ?_
      · intro d _
        refine ⟨aug R d, 0, 0, zero_mem _, ?_⟩
        rw [map_zero, add_zero, add_zero]
        refine chain_induction R 0 (P := fun d => d = aug R d • single R (affE p) 1) ?_ ?_ ?_ d
        · show (0 : singularChain R E 0) = aug R 0 • single R (affE p) 1
          rw [map_zero, zero_smul]
        · intro x y hx hy
          change x + y = aug R (x + y) • single R (affE p) 1
          rw [map_add, add_smul, ← hx, ← hy]
        · intro τ a
          have : Subsingleton (C(Pt 0, E)) :=
            ⟨fun f g => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
          rw [aug_single, Subsingleton.elim τ (affE p)]
          exact single_eq_smul R _ a
      · intro r t a ha h
        rw [hY0] at ha
        rw [InSet_empty R ha, add_zero] at h
        have h' := congrArg (aug R) h
        rwa [map_smul, aug_single, aug_bd, smul_eq_mul, mul_one] at h'
    | succ k =>
      let U : Fin (k+2) → Set E := fun i => {x | p.coord i x < c i}
      have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_lt (coord_cont p i) continuous_const
      have hUc : ∀ i, Convex ℝ (U i) := fun i => (convex_Iio (c i)).affine_preimage (p.coord i)
      have hUp : ∀ j i, i ≠ j → p j ∈ U i := by
        intro j i hij
        show p.coord i (p j) < c i
        rw [p.coord_apply_ne hij]
        exact h0 i
      have hUint : ⋂ i, U i = ∅ := by
        rw [Set.eq_empty_iff_forall_not_mem]
        intro x hx
        have h := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
          (fun i _ => show p.coord i x < c i from Set.mem_iInter.mp hx i)
        rw [p.sum_coord_apply_eq_one] at h
        exact absurd (h.trans_le h1) (lt_irrefl _)
      have hUun : (⋃ i, U i) = Y := by
        rw [hY]
        ext x
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le, U]
      have G := gen_cover R k U p hUo hUc hUp hUint
      rw [hUun] at G
      obtain ⟨⟨hzm, -⟩, Gs, Gi⟩ := G
      refine rel_generator R Y (k+1) (single R (affE p) 1) hzm ?_ ?_
      · intro d hd
        obtain ⟨r, t, ht, hu⟩ := Gs (bd R k d) hd (isRed_bd R k d)
        have huniv : ∀ m (e : singularChain R E m), e ∈ InSet R (Set.univ : Set E) m := by
          intro m e
          rw [mem_InSet]
          exact fun _ _ => Set.subset_univ _
        obtain ⟨q, -, hq⟩ := acyclic_succ R (p := (0 : E)) (convex_univ.starConvex trivial)
          (c := d - r • single R (affE p) 1 - t) (huniv _ _)
          (by
            rw [map_sub, map_sub, map_smul, hu]
            abel)
        refine ⟨r, q, t, ht, ?_⟩
        rw [hq]
        abel
      · intro r t a ha h
        refine Gi r a ha ?_
        have h' := congrArg (bd R k) h
        rwa [map_smul, map_add, bd_bd, zero_add] at h'
  obtain ⟨z, hz, hb⟩ := key
  have hrel : Rel R Y n (single R (affE p) 1) := by
    unfold Rel
    change (singularPair R Y).d n _ (((singularPairProj R Y).f n).hom' (single R (affE p) 1)) = 0
    rw [← hz]
    exact congrArg (fun g : (singularPair R Y).cycles n ⟶ (singularPair R Y).X _ => g z)
      ((singularPair R Y).iCycles_d n _)
  refine ⟨hrel, ?_⟩
  have e : cl R Y n (single R (affE p) 1) = (singularPair R Y).homologyπ n z := by
    rw [cl_of hrel]
    exact chainClass_eq _ _ _ _ z hz
  rw [e]
  exact hb

theorem simplex_gen_point (R : Type) [CommRing R] (x : E) (hx : ∀ i, 0 < p.coord i x) :
    Rel R ({x}ᶜ : Set E) n (single R (affE p) 1) ∧
      Function.Bijective (fun r : R => r • cl R ({x}ᶜ : Set E) n (single R (affE p) 1)) := by
  refine simplex_gen p R (fun i => p.coord i x) hx (p.sum_coord_apply_eq_one x).le _ ?_
  congr 1
  ext y
  constructor
  · rintro rfl i
    exact le_rfl
  · intro hy
    refine Set.mem_singleton_iff.mpr (p.ext_elem fun i => ?_)
    have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => hy i).mp
      (by rw [p.sum_coord_apply_eq_one, p.sum_coord_apply_eq_one])
    exact (h i (Finset.mem_univ i)).symm

/-- A small affine basis around a point, with that point as barycentre. -/
theorem exists_basis_around (hn : Module.finrank ℝ E = n) (y : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : AffineBasis (Fin (n+1)) ℝ E, (∀ i, p i ∈ Metric.ball y ε) ∧
      ∀ i, p.coord i y = ((n+1 : ℕ) : ℝ)⁻¹ := by
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (V := E) (P := E)
    (ι := Fin (n+1)) (by rw [Fintype.card_fin, hn])
  let w : ℝ := ((n+1 : ℕ) : ℝ)⁻¹
  have hw : ∑ _i : Fin (n+1), w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  let g : E := ∑ i, w • b i
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ * ‖b i - g‖ < ε := by
    let S : ℝ := ∑ i, ‖b i - g‖
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
    refine ⟨ε / (S + 1), div_pos hε (by linarith), fun i => ?_⟩
    have hi : ‖b i - g‖ ≤ S :=
      Finset.single_le_sum (f := fun i => ‖b i - g‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left (by linarith) hε
  let q : Fin (n+1) → E := fun i => y + δ • (b i - g)
  have hq : AffineIndependent ℝ q := by
    let f : E →ᵃ[ℝ] E := (δ • LinearMap.id : E →ₗ[ℝ] E).toAffineMap +
      AffineMap.const ℝ E (y - δ • g)
    have hf : Function.Injective f := by
      intro a a' h
      have h' : δ • a + (y - δ • g) = δ • a' + (y - δ • g) := h
      exact smul_right_injective E hδ.ne' (add_right_cancel h')
    have e : q = f ∘ b := by
      funext i
      show y + δ • (b i - g) = δ • b i + (y - δ • g)
      rw [smul_sub]
      abel
    rw [e]
    exact b.ind.map' f hf
  have hspan : affineSpan ℝ (Set.range q) = ⊤ :=
    hq.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_fin, hn])
  let p : AffineBasis (Fin (n+1)) ℝ E := ⟨q, hq, hspan⟩
  refine ⟨p, fun i => ?_, fun i => ?_⟩
  · show q i ∈ Metric.ball y ε
    rw [Metric.mem_ball, dist_eq_norm]
    have e : q i - y = δ • (b i - g) := add_sub_cancel_left _ _
    rw [e, norm_smul, Real.norm_of_nonneg hδ.le]
    exact hδb i
  · have hy : ∑ i, w • q i = y := by
      simp only [q, smul_add, Finset.sum_add_distrib]
      have h1 : ∑ _i : Fin (n+1), w • y = y := by
        rw [← Finset.sum_smul, hw, one_smul]
      have h2 : ∑ i, w • δ • (b i - g) = 0 := by
        have : ∑ i, w • (b i - g) = 0 := by
          simp only [smul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_smul, hw, one_smul]
          exact sub_self g
        have e : ∀ i, w • δ • (b i - g) = δ • w • (b i - g) := fun i => smul_comm _ _ _
        rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.smul_sum, this, smul_zero]
      rw [h1, h2, add_zero]
    have e := p.coord_apply_combination_of_mem (Finset.mem_univ i) (w := fun _ => w) hw
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw] at e
    change p.coord i (∑ i, w • q i) = w at e
    rwa [hy] at e

end Simplex

end ImplicitAtlas.Full.GA.Impl.ReliefStalk
end
