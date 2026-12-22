/-
FA04 support: the chain maps of virtual cochains induced by an identification of implicit atlases.

Pardon, arXiv:1309.2370v6, §7.3 uses "the atlas `A(σ,p,q)_{≥ t}` on `X(σ,p,q)_{≤ s}`" and the
identifications of Definition 7.2.4 (i)–(iii) as equalities of implicit atlases.  In the FA03
formalization these identifications are homeomorphisms of the thickenings.  Here the induced maps
of the complexes of §4.2 are constructed: from an `AtlasMap` (a bijection of the index sets,
isomorphisms of the groups and obstruction spaces compatible with the representations, and maps of
the thickenings preserving group actions, coordinates, regular loci and footprint maps) one gets
chain maps of the relative partial complexes, of the interval diagrams, of the virtual cochain
homotopy colimits and of the obstruction chains `C_{-•}(E;A)`.
-/
import ImplicitAtlas.Specs.Full.VA.VirtualExtension
import ImplicitAtlas.Specs.Full.VA.VectorFundamental
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Isomorphisms of the labels -/

section Labels

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- A bijection of index sets together with isomorphisms of the covering groups and obstruction
spaces which intertwine the representations. -/
structure LabelIso (L : GA.Labels.{0, 0} ι) (M : GA.Labels.{0, 0} κ) where
  idx : ι ≃ κ
  gam : ∀ a, L.Γ a ≃* M.Γ (idx a)
  obs : ∀ a, L.E a ≃L[ℝ] M.E (idx a)
  obs_act : ∀ (a : ι) (g : L.Γ a) (v : L.E a), M.ρ (idx a) (gam a g) (obs a v) = obs a (L.ρ a g v)

/-- The members of `I` and of `K` correspond along `idx`. -/
def memEquiv (idx : ι ≃ κ) (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K) : I ≃ K :=
  Equiv.subtypeEquiv idx h

omit [DecidableEq ι] [DecidableEq κ] in
theorem memEquiv_val (idx : ι ≃ κ) (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K)
    (a : I) : (memEquiv idx I K h a).val = idx a.val := rfl

/-- An isomorphism between the labels of two finite sets of indices. -/
structure FinIso (L : GA.Labels.{0, 0} ι) (I : Finset ι) (M : GA.Labels.{0, 0} κ)
    (K : Finset κ) where
  idx : I ≃ K
  gam : ∀ a : I, L.Γ a.val ≃* M.Γ (idx a).val
  obs : ∀ a : I, L.E a.val ≃L[ℝ] M.E (idx a).val
  obs_act : ∀ (a : I) (g : L.Γ a.val) (v : L.E a.val),
    M.ρ (idx a).val (gam a g) (obs a v) = obs a (L.ρ a.val g v)

/-- The labels of `I` and `K` identified by an isomorphism of all labels. -/
def LabelIso.fin {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} (φ : LabelIso L M)
    (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ φ.idx a ∈ K) : FinIso L I M K where
  idx := memEquiv φ.idx I K h
  gam a := φ.gam a.val
  obs a := φ.obs a.val
  obs_act a := φ.obs_act a.val

variable {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} {I : Finset ι} {K : Finset κ}
  (ψ : FinIso L I M K)

/-- The induced isomorphism `Γ I ≃ Γ K`. -/
def gamFun (g : GA.Gamma L I) : GA.Gamma M K :=
  Equiv.piCongrLeft (fun b : K => M.Γ b.val) ψ.idx (fun a => ψ.gam a (g a))

theorem gamFun_apply (g : GA.Gamma L I) (a : I) : gamFun ψ g (ψ.idx a) = ψ.gam a (g a) :=
  Equiv.piCongrLeft_apply_apply (fun b : K => M.Γ b.val) ψ.idx (fun a => ψ.gam a (g a)) a

def gamEq : GA.Gamma L I ≃* GA.Gamma M K where
  toEquiv := (Equiv.piCongrRight fun a : I => (ψ.gam a).toEquiv).trans
    (Equiv.piCongrLeft (fun b : K => M.Γ b.val) ψ.idx)
  map_mul' g g' := by
    funext b
    obtain ⟨a, rfl⟩ := ψ.idx.surjective b
    show gamFun ψ (g * g') (ψ.idx a) = gamFun ψ g (ψ.idx a) * gamFun ψ g' (ψ.idx a)
    simp only [gamFun_apply, Pi.mul_apply, map_mul]

theorem gamEq_apply (g : GA.Gamma L I) (a : I) : gamEq ψ g (ψ.idx a) = ψ.gam a (g a) :=
  gamFun_apply ψ g a

/-- The underlying map of `E I ≃ E K`. -/
def obsFun (v : GA.E L I) : GA.E M K :=
  Equiv.piCongrLeft (fun b : K => M.E b.val) ψ.idx (fun a => ψ.obs a (v a))

theorem obsFun_apply (v : GA.E L I) (a : I) : obsFun ψ v (ψ.idx a) = ψ.obs a (v a) :=
  Equiv.piCongrLeft_apply_apply (fun b : K => M.E b.val) ψ.idx (fun a => ψ.obs a (v a)) a

def obsLinear : GA.E L I ≃ₗ[ℝ] GA.E M K where
  toFun := obsFun ψ
  map_add' v w := by
    funext b
    obtain ⟨a, rfl⟩ := ψ.idx.surjective b
    simp only [obsFun_apply, Pi.add_apply, map_add]
  map_smul' c v := by
    funext b
    obtain ⟨a, rfl⟩ := ψ.idx.surjective b
    simp only [obsFun_apply, Pi.smul_apply, map_smul, RingHom.id_apply]
  invFun w a := (ψ.obs a).symm (w (ψ.idx a))
  left_inv v := by
    funext a
    simp only [obsFun_apply, ContinuousLinearEquiv.symm_apply_apply]
  right_inv w := by
    funext b
    obtain ⟨a, rfl⟩ := ψ.idx.surjective b
    simp only [obsFun_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The induced linear homeomorphism `E I ≃ E K`. -/
def obsEq : GA.E L I ≃L[ℝ] GA.E M K := (obsLinear ψ).toContinuousLinearEquiv

theorem obsEq_apply (v : GA.E L I) (a : I) : obsEq ψ v (ψ.idx a) = ψ.obs a (v a) :=
  obsFun_apply ψ v a

theorem obsEq_rho (g : GA.Gamma L I) (v : GA.E L I) :
    GA.rhoI M K (gamEq ψ g) (obsEq ψ v) = obsEq ψ (GA.rhoI L I g v) := by
  funext b
  obtain ⟨a, rfl⟩ := ψ.idx.surjective b
  show M.ρ (ψ.idx a).val (gamEq ψ g (ψ.idx a)) (obsEq ψ v (ψ.idx a)) =
    obsEq ψ (GA.rhoI L I g v) (ψ.idx a)
  rw [gamEq_apply, obsEq_apply, obsEq_apply]
  exact ψ.obs_act a (g a) (v a)

include ψ in
theorem dimE_eq : GA.dimE L I = GA.dimE M K := by
  unfold GA.dimE
  rw [← Finset.sum_coe_sort I (fun a => L.dim a), ← Finset.sum_coe_sort K (fun b => M.dim b)]
  exact Fintype.sum_equiv ψ.idx _ _ fun a => (ψ.obs a).toLinearEquiv.finrank_eq

variable (R : Type) [CommRing R]

/-- A linear homeomorphism induces an isomorphism of the pairs `(V, V ∖ 0)`. -/
def originPairIso {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (ψ : V ≃L[ℝ] W) :
    HA.singularPair R ({0}ᶜ : Set V) ≅ HA.singularPair R ({0}ᶜ : Set W) where
  hom := HA.pairMap R _ _ ⟨ψ, ψ.continuous⟩
    (fun v hv h0 => hv (ψ.map_eq_zero_iff.mp h0))
  inv := HA.pairMap R _ _ ⟨ψ.symm, ψ.symm.continuous⟩
    (fun w hw h0 => hw (ψ.symm.map_eq_zero_iff.mp h0))
  hom_inv_id := by
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R ({0}ᶜ : Set V) (fun _ h => h))
    exact RelativePartial.pairCongr (fun v => ψ.symm_apply_apply v)
  inv_hom_id := by
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R ({0}ᶜ : Set W) (fun _ h => h))
    exact RelativePartial.pairCongr (fun w => ψ.apply_symm_apply w)

theorem homologyMap_degree_eq {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) {m n : ℕ}
    (e : m = n) :
    HomologicalComplex.homologyMap f m ≫ eqToHom (congrArg (fun k => D.homology k) e) =
      eqToHom (congrArg (fun k => C.homology k) e) ≫ HomologicalComplex.homologyMap f n := by
  subst e
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The induced isomorphism of the orientation lines of the obstruction spaces. -/
def obsLineIso : GA.ObsLine L I R ≅ GA.ObsLine M K R :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)
      (GA.dimE L I)).mapIso (originPairIso R (obsEq ψ)) ≪≫
    eqToIso (congrArg (fun k => (HA.singularPair R ({0}ᶜ : Set (GA.E M K))).homology k)
      (dimE_eq ψ))

theorem obsLineIso_equivariant (g : GA.Gamma L I) :
    GA.obsLineAction (R := R) L I g ≫ (obsLineIso ψ R).hom =
      (obsLineIso ψ R).hom ≫ GA.obsLineAction (R := R) M K (gamEq ψ g) := by
  have key : HA.pairMap R ({0}ᶜ : Set (GA.E L I)) ({0}ᶜ : Set (GA.E L I)) (GA.rhoMap L I g)
        (GA.rhoMap_mapsTo L I g) ≫ (originPairIso R (obsEq ψ)).hom =
      (originPairIso R (obsEq ψ)).hom ≫
        HA.pairMap R ({0}ᶜ : Set (GA.E M K)) ({0}ᶜ : Set (GA.E M K))
          (GA.rhoMap M K (gamEq ψ g)) (GA.rhoMap_mapsTo M K _) := by
    dsimp only [originPairIso]
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr (fun v => (obsEq_rho ψ g v).symm)
  have key' := congrArg (fun f => HomologicalComplex.homologyMap f (GA.dimE L I)) key
  simp only [HomologicalComplex.homologyMap_comp] at key'
  unfold GA.obsLineAction obsLineIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  rw [← homologyMap_degree_eq R _ (dimE_eq ψ)]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ _) key').trans (Category.assoc _ _ _))

/-! ### Invariant chains -/

/-- The coefficient map on the dual lines. -/
def dualObsMap : Module.Dual R (GA.ObsLine L I R) →ₗ[R] Module.Dual R (GA.ObsLine M K R) :=
  (obsLineIso ψ R).inv.hom.dualMap

theorem dualObsMap_dualObs (g : GA.Gamma L I) :
    dualObs R M K (gamEq ψ g) ∘ₗ dualObsMap ψ R =
      dualObsMap ψ R ∘ₗ dualObs R L I g := by
  have e := obsLineIso_equivariant ψ R g⁻¹
  rw [map_inv] at e
  have e' : GA.obsLineAction (R := R) M K (gamEq ψ g)⁻¹ ≫ (obsLineIso ψ R).inv =
      (obsLineIso ψ R).inv ≫ GA.obsLineAction (R := R) L I g⁻¹ := by
    rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  exact congrArg f (ConcreteCategory.congr_hom e' x)

variable (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L I → (C ⟶ C))
  (D : ChainComplex (ModuleCat.{0} R) ℕ) (τ : GA.Gamma M K → (D ⟶ D)) (f : C ⟶ D)

/-- The map of the chains tensored with the dual orientation lines in degree `n`. -/
def twistMap (n : ℕ) : C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R) →ₗ[R]
    D.X n ⊗[R] Module.Dual R (GA.ObsLine M K R) :=
  TensorProduct.map (f.f n).hom (dualObsMap ψ R)

theorem twistMap_diagonal (hf : ∀ g, ρ g ≫ f = f ≫ τ (gamEq ψ g)) (g : GA.Gamma L I)
    (n : ℕ) :
    diagonal R M K D τ n (gamEq ψ g) ∘ₗ twistMap ψ R C D f n =
      twistMap ψ R C D f n ∘ₗ diagonal R L I C ρ n g := by
  unfold diagonal twistMap
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  refine congrArg₂ TensorProduct.map ?_ (dualObsMap_dualObs ψ R g)
  exact (congrArg (fun k : C ⟶ D => (k.f n).hom) (hf g)).symm

/-- The induced chain map of invariant twisted chains. -/
def fixedTransport (hf : ∀ g, ρ g ≫ f = f ≫ τ (gamEq ψ g)) :
    fixedChains R L I C ρ ⟶ fixedChains R M K D τ where
  f n :=
    letI : AddCommGroup ↥(fixedPart R L I C ρ n) := Module.addCommMonoidToAddCommGroup R
    letI : AddCommGroup ↥(fixedPart R M K D τ n) := Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom (LinearMap.codRestrict (fixedPart R M K D τ n)
      ((twistMap ψ R C D f n).comp (fixedPart R L I C ρ n).subtype)
      (fun z g' => by
        obtain ⟨g, rfl⟩ := (gamEq ψ).surjective g'
        have e := LinearMap.congr_fun (twistMap_diagonal ψ R C ρ D τ f hf g n) z.val
        refine e.trans ?_
        exact congrArg (twistMap ψ R C D f n) (z.property g)))
  comm' := by
    intro n m _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R M K D τ m
    have key : (TensorProduct.map (D.d n m).hom LinearMap.id).comp (twistMap ψ R C D f n) =
        (twistMap ψ R C D f m).comp (TensorProduct.map (C.d n m).hom LinearMap.id) := by
      unfold twistMap
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
      refine congrArg₂ TensorProduct.map ?_ (by rw [LinearMap.id_comp, LinearMap.comp_id])
      exact congrArg ModuleCat.Hom.hom (f.comm n m)
    exact LinearMap.congr_fun key (fixedVal R L I C ρ n z)

theorem fixedTransport_val (hf : ∀ g, ρ g ≫ f = f ≫ τ (gamEq ψ g)) (n : ℕ)
    (z : (fixedChains R L I C ρ).X n) :
    fixedVal R M K D τ n (((fixedTransport ψ R C ρ D τ f hf).f n).hom z) =
      twistMap ψ R C D f n (fixedVal R L I C ρ n z) := rfl

theorem fixedTransport_natural (C' D' : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ' : GA.Gamma L I → (C' ⟶ C')) (τ' : GA.Gamma M K → (D' ⟶ D'))
    (f' : C' ⟶ D') (hf : ∀ g, ρ g ≫ f = f ≫ τ (gamEq ψ g))
    (hf' : ∀ g, ρ' g ≫ f' = f' ≫ τ' (gamEq ψ g))
    (u : C ⟶ C') (hu : ∀ g, ρ g ≫ u = u ≫ ρ' g) (v : D ⟶ D') (hv : ∀ g, τ g ≫ v = v ≫ τ' g)
    (sq : f ≫ v = u ≫ f') :
    fixedTransport ψ R C ρ D τ f hf ≫ fixedMap R M K D τ D' τ' v hv =
      fixedMap R L I C ρ C' ρ' u hu ≫ fixedTransport ψ R C' ρ' D' τ' f' hf' := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply fixedVal_injective R M K D' τ' n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, fixedMap_val,
    fixedTransport_val, fixedTransport_val, fixedMap_val]
  have key : (TensorProduct.map (v.f n).hom LinearMap.id).comp (twistMap ψ R C D f n) =
      (twistMap ψ R C' D' f' n).comp (TensorProduct.map (u.f n).hom LinearMap.id) := by
    unfold twistMap
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    refine congrArg₂ TensorProduct.map ?_ (by rw [LinearMap.id_comp, LinearMap.comp_id])
    exact congrArg (fun k : C ⟶ D' => (k.f n).hom) sq
  exact LinearMap.congr_fun key (fixedVal R L I C ρ n z)

/-! ### Obstruction chains -/

/-- The induced chain map `C_•(E;A)_I → C_•(E;B)_K`. -/
def vectorChainsTransport : vectorChains R L I ⟶ vectorChains R M K :=
  fixedTransport ψ R _ (vectorAction R L I) _ (vectorAction R M K)
    (originPairIso R (obsEq ψ)).hom (fun g => by
      dsimp only [originPairIso, vectorAction]
      erw [HA.pairMap_comp, HA.pairMap_comp]
      exact RelativePartial.pairCongr (fun v => (obsEq_rho ψ g v).symm))

/-- The induced map in the reverse grading of (4.2.7). -/
def vectorTransport : vectorMinus R L I ⟶ vectorMinus R M K :=
  (HA.regradeFunctor R (GA.dimE L I : ℤ)).map (vectorChainsTransport ψ R) ≫
    eqToHom (congrArg (fun k : ℕ => (HA.regradeFunctor R (k : ℤ)).obj (vectorChains R M K))
      (dimE_eq ψ))

end Labels

/-! ### Maps of implicit atlases -/

section Atlas

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}

/-- A map of implicit atlases over a bijection of the index sets: it preserves the group actions,
the coordinates, the regular loci and the footprint maps. -/
structure AtlasMap (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e) extends LabelIso P.lab Q.lab where
  dim_eq : d = e
  chart : ∀ (I : Finset ι) (K : Finset κ), (∀ a, a ∈ I ↔ idx a ∈ K) →
    C(P.charts.space I, Q.charts.space K)
  chart_act : ∀ (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K)
    (g : GA.Gamma P.lab I) (x : P.charts.space I),
    chart I K h (P.charts.act I g x) = Q.charts.act K (gamEq (toLabelIso.fin I K h) g) (chart I K h x)
  chart_coord : ∀ (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K) (a : I)
    (x : P.charts.space I),
    Q.charts.coord K (memEquiv idx I K h a) (chart I K h x) = obs a.val (P.charts.coord I a x)
  chart_reg : ∀ (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K)
    (x : P.charts.space I), x ∈ P.charts.reg I → chart I K h x ∈ Q.charts.reg K
  chart_foot : ∀ (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K) (J : Finset ι)
    (L : Finset κ) (h' : ∀ a, a ∈ J ↔ idx a ∈ L) (y : P.charts.space J) (x : P.charts.space I),
    GA.Foot P.transitions I J y x →
      GA.Foot Q.transitions K L (chart J L h' y) (chart I K h x)

variable {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)

/-- The labels of `I` and `K` identified by a map of atlases. -/
abbrev AtlasMap.fin (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ φ.idx a ∈ K) :
    FinIso P.lab I Q.lab K := φ.toLabelIso.fin I K h

theorem AtlasMap.mem_univ (a : ι) :
    a ∈ (Finset.univ : Finset ι) ↔ φ.idx a ∈ (Finset.univ : Finset κ) :=
  iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)

theorem AtlasMap.mem_image (I : Finset ι) (a : ι) :
    a ∈ I ↔ φ.idx a ∈ I.map φ.idx.toEmbedding :=
  (Finset.mem_map' φ.idx.toEmbedding).symm

variable (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
  (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)

include hI in
theorem deformTo_mem (p : ↥(deform P I J)) :
    ((obsEq (φ.fin _ _ φ.mem_univ) p.val.1, fun b => p.val.2.1 (φ.idx.symm b),
      φ.chart J L hJ p.val.2.2) :
        GA.E Q.lab Finset.univ × (κ → ℝ) × Q.charts.space L) ∈ deform Q K L := by
  obtain ⟨hIJ, hreg, hpos, h0, hco, y, hy, hf⟩ := p.property
  have hpi : ∀ a, a ∈ positiveIndex p.val.2.1 ↔
      φ.idx a ∈ positiveIndex (fun b => p.val.2.1 (φ.idx.symm b)) := by
    intro a
    simp only [mem_positiveIndex, Equiv.symm_apply_apply]
  refine ⟨?_, φ.chart_reg _ _ hJ _ hreg, fun b => hpos _, ?_, ?_,
    φ.chart _ _ hpi y, φ.chart_reg _ _ hpi y hy, φ.chart_foot _ _ hpi J L hJ _ _ hf⟩
  · intro b hb
    obtain ⟨a, rfl⟩ := φ.idx.surjective b
    exact (hJ a).1 (hIJ ((hI a).2 hb))
  · intro b hb
    obtain ⟨a, rfl⟩ := φ.idx.surjective b
    show p.val.2.1 (φ.idx.symm (φ.idx a)) = 0
    rw [Equiv.symm_apply_apply]
    exact h0 a (fun ha => hb ((hI a).1 ha))
  · intro b
    obtain ⟨a, rfl⟩ := (memEquiv φ.idx J L hJ).surjective b
    show Q.charts.coord L (memEquiv φ.idx J L hJ a) (φ.chart J L hJ p.val.2.2) =
      p.val.2.1 (φ.idx.symm (φ.idx a.val)) •
        obsEq (φ.fin _ _ φ.mem_univ) p.val.1
          ((φ.fin _ _ φ.mem_univ).idx ⟨a.val, Finset.mem_univ _⟩)
    rw [φ.chart_coord, hco a, map_smul, Equiv.symm_apply_apply, obsEq_apply]
    rfl

/-- The induced map of the deformation spaces of Definition 4.2.1. -/
def deformTo : C(↥(deform P I J), ↥(deform Q K L)) where
  toFun p := ⟨_, deformTo_mem φ I J K L hI hJ p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prod_mk
      ((obsEq (φ.fin _ _ φ.mem_univ)).continuous.comp
        (continuous_fst.comp continuous_subtype_val))
      (Continuous.prod_mk (continuous_pi fun b => ?_)
        ((φ.chart J L hJ).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    exact (continuous_apply _).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

theorem deformTo_vec (p : ↥(deform P I J)) :
    (deformTo φ I J K L hI hJ p).val.1 = obsEq (φ.fin _ _ φ.mem_univ) p.val.1 := rfl

theorem deformTo_time (p : ↥(deform P I J)) :
    (deformTo φ I J K L hI hJ p).val.2.1 = fun b => p.val.2.1 (φ.idx.symm b) := rfl

theorem deformTo_foot (p : ↥(deform P I J)) :
    (deformTo φ I J K L hI hJ p).val.2.2 = φ.chart J L hJ p.val.2.2 := rfl

theorem deformTo_mem_supp_iff (p : ↥(deform P I J)) :
    deformTo φ I J K L hI hJ p ∈ supp Q K L (fullSupport Y) ↔
      p ∈ supp P I J (fullSupport X) := by
  have hE : ∀ a, a ∈ (∅ : Finset ι) ↔ φ.idx a ∈ (∅ : Finset κ) := by
    intro a
    simp
  rw [mem_supp, mem_supp, deformTo_vec, deformTo_foot]
  constructor
  · rintro ⟨h0, x, _, hf⟩
    have h0' : p.val.1 = 0 := (obsEq (φ.fin _ _ φ.mem_univ)).map_eq_zero_iff.mp h0
    have hz : p.val.2.2 ∈ GA.extraZero P.charts ∅ J := by
      intro a _
      have hc : Q.charts.coord L (memEquiv φ.idx J L hJ a) (φ.chart J L hJ p.val.2.2) = 0 :=
        GA.Foot.mem_extraZero Q.transitions hf _ (by simp)
      rw [φ.chart_coord] at hc
      exact (φ.obs a.val).map_eq_zero_iff.mp hc
    refine ⟨h0', P.base.symm (P.transitions.psi ∅ J (Finset.empty_subset _)
      ⟨p.val.2.2, hz⟩).val, Set.mem_univ _, Finset.empty_subset _, hz, ?_⟩
    rw [Homeomorph.apply_symm_apply]
  · rintro ⟨h0, x, _, hf⟩
    refine ⟨by rw [h0, map_zero], Q.base.symm (φ.chart ∅ ∅ hE (P.base x)), Set.mem_univ _, ?_⟩
    rw [Homeomorph.apply_symm_apply]
    exact φ.chart_foot ∅ ∅ hE J L hJ _ _ hf

theorem gamEq_gammaRes (g : GA.Gamma P.lab Finset.univ) :
    gamEq (φ.fin J L hJ) (GA.gammaRes P.lab (Finset.subset_univ J) g) =
      GA.gammaRes Q.lab (Finset.subset_univ L)
        (gamEq (φ.fin _ _ φ.mem_univ) g) := by
  funext b
  obtain ⟨a, rfl⟩ := (φ.fin J L hJ).idx.surjective b
  rw [gamEq_apply]
  exact (gamEq_apply (φ.fin _ _ φ.mem_univ) g ⟨a.val, Finset.mem_univ _⟩).symm

theorem deformTo_act (g : GA.Gamma P.lab Finset.univ) (p : ↥(deform P I J)) :
    deformTo φ I J K L hI hJ (deformAct P I J g p) =
      deformAct Q K L (gamEq (φ.fin _ _ φ.mem_univ) g) (deformTo φ I J K L hI hJ p) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
  · exact (obsEq_rho (φ.fin _ _ φ.mem_univ) g p.val.1).symm
  · show φ.chart J L hJ (P.charts.act J (GA.gammaRes P.lab (Finset.subset_univ J) g) p.val.2.2) =
      Q.charts.act L (GA.gammaRes Q.lab (Finset.subset_univ L)
        (gamEq (φ.fin _ _ φ.mem_univ) g)) (φ.chart J L hJ p.val.2.2)
    rw [φ.chart_act J L hJ, gamEq_gammaRes]

theorem deformTo_deformMap {I' J' : Finset ι} {K' L' : Finset κ}
    (hI' : ∀ a, a ∈ I' ↔ φ.idx a ∈ K') (hJ' : ∀ a, a ∈ J' ↔ φ.idx a ∈ L')
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (a' : K ⊆ K') (b' : K' ⊆ L') (c' : L' ⊆ L)
    (p : ↥(deform P I J)) :
    deformTo φ I' J' K' L' hI' hJ' (deformMap P I J a b c p) =
      deformMap Q K L a' b' c' (deformTo φ I J K L hI hJ p) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  have h1 := φ.chart_foot J' L' hJ' J L hJ _ _ (deform_foot_proj P I J a b c p)
  have h2 := deform_foot_proj Q K L a' b' c' (deformTo φ I J K L hI hJ p)
  exact Full.VA.foot_unique Q h1 h2

/-! ### Partial complexes -/

variable (R : Type) [CommRing R]

/-- The map of relative singular chains induced by `deformTo`. -/
def rawTransport : HA.singularPair R (supp P I J (fullSupport X))ᶜ ⟶
    HA.singularPair R (supp Q K L (fullSupport Y))ᶜ :=
  HA.pairMap R _ _ (deformTo φ I J K L hI hJ)
    (fun p hp hq => hp ((deformTo_mem_supp_iff φ I J K L hI hJ p).1 hq))

theorem rawTransport_equivariant (g : GA.Gamma P.lab Finset.univ) :
    deformChainAct P R I J (fullSupport X) g ≫ rawTransport φ I J K L hI hJ R =
      rawTransport φ I J K L hI hJ R ≫
        deformChainAct Q R K L (fullSupport Y) (gamEq (φ.fin _ _ φ.mem_univ) g) := by
  unfold deformChainAct rawTransport
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformTo_act φ I J K L hI hJ g)

/-- The map of invariant twisted chains. -/
def twistedTransport : twistedChains P R I J (fullSupport X) ⟶
    twistedChains Q R K L (fullSupport Y) :=
  fixedTransport (φ.fin _ _ φ.mem_univ) R _
    (deformChainAct P R I J (fullSupport X)) _ (deformChainAct Q R K L (fullSupport Y))
    (rawTransport φ I J K L hI hJ R) (rawTransport_equivariant φ I J K L hI hJ R)

theorem twistedTransport_transfer {I' J' : Finset ι} {K' L' : Finset κ}
    (hI' : ∀ a, a ∈ I' ↔ φ.idx a ∈ K') (hJ' : ∀ a, a ∈ J' ↔ φ.idx a ∈ L')
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (a' : K ⊆ K') (b' : K' ⊆ L') (c' : L' ⊆ L) :
    twistedTransport φ I J K L hI hJ R ≫
        twistedTransfer Q R K L a' b' c' (fullSupport Y) =
      twistedTransfer P R I J a b c (fullSupport X) ≫
        twistedTransport φ I' J' K' L' hI' hJ' R := by
  unfold twistedTransport twistedTransfer
  apply fixedTransport_natural
  unfold rawTransport rawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (fun p => (deformTo_deformMap φ I J K L hI hJ hI' hJ' a b c a' b' c' p).symm)

include φ in
theorem AtlasMap.total_eq : d + (GA.dimE P.lab Finset.univ : ℤ) =
    e + (GA.dimE Q.lab Finset.univ : ℤ) := by
  exact congrArg₂ (· + ·) φ.dim_eq
    (congrArg (fun n : ℕ => (n : ℤ)) (dimE_eq (φ.fin _ _ φ.mem_univ)))

/-- The map of relative partial virtual cochains (4.2.4). -/
def partialTransport : (partialRel P R I J).obj (fullSupport X) ⟶
    (partialRel Q R K L).obj (fullSupport Y) :=
  (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
      (twistedTransport φ I J K L hI hJ R) ≫
    eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
      (twistedChains Q R K L (fullSupport Y))) φ.total_eq)

theorem regradeMap_eqToHom {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) {m n : ℤ}
    (e' : m = n) :
    (HA.regradeFunctor R m).map f ≫
        eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) e') =
      eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj C) e') ≫
        (HA.regradeFunctor R n).map f := by
  subst e'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

theorem partialTransport_transfer {I' J' : Finset ι} {K' L' : Finset κ}
    (hI' : ∀ a, a ∈ I' ↔ φ.idx a ∈ K') (hJ' : ∀ a, a ∈ J' ↔ φ.idx a ∈ L')
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (a' : K ⊆ K') (b' : K' ⊆ L') (c' : L' ⊆ L) :
    partialTransport φ I J K L hI hJ R ≫
        (relTransfer Q R K L a' b' c').app (fullSupport Y) =
      (relTransfer P R I J a b c).app (fullSupport X) ≫
        partialTransport φ I' J' K' L' hI' hJ' R := by
  unfold partialTransport
  rw [relTransfer_app, relTransfer_app, Category.assoc,
    ← regradeMap_eqToHom R _ φ.total_eq.symm.symm]
  have key := congrArg (fun k => (HA.regradeFunctor R
    (d + (GA.dimE P.lab Finset.univ : ℤ))).map k)
    (twistedTransport_transfer φ I J K L hI hJ R hI' hJ' a b c a' b' c')
  simp only [Functor.map_comp] at key
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (fun m => m ≫ _) key

/-! ### Interval diagrams and virtual cochains -/

omit [Fintype ι] [Fintype κ] in
theorem transitionWeight_transport (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (J J' : Finset ι) (L L' : Finset κ) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (hJ' : ∀ a, a ∈ J' ↔ φ.idx a ∈ L') :
    transitionWeight P.lab R hP J J' = transitionWeight Q.lab R hQ L L' := by
  have hd : ∀ a, a ∈ J \ J' ↔ φ.idx a ∈ L \ L' := by
    intro a
    simp only [Finset.mem_sdiff, hJ a, hJ' a]
  have hc : Nat.card (GA.Gamma P.lab (J \ J')) = Nat.card (GA.Gamma Q.lab (L \ L')) :=
    Nat.card_congr (gamEq (φ.fin _ _ hd)).toEquiv
  have h1 := transitionWeight_spec P.lab R hP J J'
  have h2 := transitionWeight_spec Q.lab R hQ L L'
  rw [hc] at h1
  calc transitionWeight P.lab R hP J J'
      = transitionWeight P.lab R hP J J' * ((Nat.card (GA.Gamma Q.lab (L \ L')) : R) *
          transitionWeight Q.lab R hQ L L') := by
        rw [mul_comm (Nat.card (GA.Gamma Q.lab (L \ L')) : R), h2, mul_one]
    _ = transitionWeight Q.lab R hQ L L' := by rw [← mul_assoc, h1, one_mul]

/-- The order embedding of interval posets induced by the bijection of indices. -/
def AtlasMap.intervalEmb : Finset ι ↪o Finset κ := Finset.mapEmbedding φ.idx.toEmbedding

theorem AtlasMap.mem_intervalEmb (I : Finset ι) (a : ι) :
    a ∈ I ↔ φ.idx a ∈ φ.intervalEmb I :=
  φ.mem_image I a

/-- The morphism of interval diagrams (4.2.10). -/
def relDiagramTransport (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    HA.DiagramHom (relDiagram P R hP (fullSupport X))
      (comapDiagram φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ (fullSupport Y))) where
  app I J _ := partialTransport φ I J (φ.intervalEmb I) (φ.intervalEmb J)
    (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R
  naturality {I J I' J'} h i l r := by
    change (transitionWeight P.lab R hP J J' • (relTransfer P R I J l i r).app (fullSupport X)) ≫
        partialTransport φ I' J' _ _ (φ.mem_intervalEmb I') (φ.mem_intervalEmb J') R =
      partialTransport φ I J _ _ (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R ≫
        (transitionWeight Q.lab R hQ (φ.intervalEmb J) (φ.intervalEmb J') •
          (relTransfer Q R (φ.intervalEmb I) (φ.intervalEmb J) (φ.intervalEmb.monotone l)
            (φ.intervalEmb.monotone i) (φ.intervalEmb.monotone r)).app (fullSupport Y))
    rw [Linear.smul_comp, Linear.comp_smul,
      ← transitionWeight_transport φ R hP hQ J J' _ _ (φ.mem_intervalEmb J)
        (φ.mem_intervalEmb J'),
      partialTransport_transfer φ I J _ _ (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R
        (φ.mem_intervalEmb I') (φ.mem_intervalEmb J') l i r]

/-- The induced chain map of the relative virtual cochains `C_vir(X rel ∂; A)`. -/
def virtualTransport (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    (virtualRel P R hP).obj (fullSupport X) ⟶ (virtualRel Q R hQ).obj (fullSupport Y) :=
  HA.totalMap (relDiagramTransport φ R hP hQ) ≫
    reindexTotal φ.intervalEmb φ.intervalEmb.strictMono
      (relDiagram Q R hQ (fullSupport Y))

end Atlas

end ImplicitAtlas.Full.FA.AugmentedFlow
end
