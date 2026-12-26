import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Transport

/-!
# The product orientation as a linear map, and its naturality

`prodOr M M'` is the canonical map `OrMod M ⊗ OrMod M' → OrMod (M × M')`.  It is defined without
any hypothesis: it is `specTensorMap (IsProductOrientation …)` whenever the product orientation of
any two orientations exists and is unique, and `0` otherwise.  Under
`ProductOrientationWellPosed` the first case applies to all PL manifolds with cells
(`prodOr_eq_specTensorMap`).  The guard makes `prodOr` natural for PL isomorphisms of the factors
(`prodOr_transport`) with no premise: without it the value would be an arbitrary choice in the
degenerate case.
-/

open Set Filter Topology
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

/-! ### Products of PL maps -/

/-- Concatenation of coordinates as a linear map. -/
def appendL (a b : ℕ) : (Euc a × Euc b) →ₗ[ℝ] Euc (a + b) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    funext i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  map_smul' c p := by
    funext i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]

theorem append_inj {a b : ℕ} {u u' : Euc a} {v v' : Euc b}
    (h : Fin.append u v = Fin.append u' v') : u = u' ∧ v = v' := by
  constructor
  · funext i
    have h1 := congrFun h (Fin.castAdd b i)
    rwa [Fin.append_left, Fin.append_left] at h1
  · funext i
    have h1 := congrFun h (Fin.natAdd a i)
    rwa [Fin.append_right, Fin.append_right] at h1

/-- The product of two PL maps is PL. -/
theorem IsPLMap.prod {X X' : Type*} {a a' b b' : ℕ} {e : X → Euc a} {f : X → Euc b}
    {e' : X' → Euc a'} {f' : X' → Euc b'} (h : IsPLMap e f) (h' : IsPLMap e' f') :
    IsPLMap (fun p : X × X' => Fin.append (e p.1) (e' p.2))
      (fun p => Fin.append (f p.1) (f' p.2)) := by
  obtain ⟨T, hcov, hT⟩ := h
  obtain ⟨T', hcov', hT'⟩ := h'
  have hhull : ∀ (σ : Finset (Euc a)) (σ' : Finset (Euc a')),
      convexHull ℝ (((σ ×ˢ σ').image (appendL a a') : Finset (Euc (a + a'))) :
          Set (Euc (a + a'))) =
        appendL a a' '' (convexHull ℝ (σ : Set (Euc a)) ×ˢ convexHull ℝ (σ' : Set (Euc a'))) := by
    intro σ σ'
    rw [Finset.coe_image, Finset.coe_product, ← LinearMap.image_convexHull, convexHull_prod]
  refine ⟨(T ×ˢ T').image fun q => (q.1 ×ˢ q.2).image (appendL a a'), ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    have h1 := hcov (mem_range_self p.1)
    have h2 := hcov' (mem_range_self p.2)
    simp only [mem_iUnion] at h1 h2 ⊢
    obtain ⟨σ, hσ, hx⟩ := h1
    obtain ⟨σ', hσ', hx'⟩ := h2
    refine ⟨_, Finset.mem_image.2 ⟨(σ, σ'), Finset.mem_product.2 ⟨hσ, hσ'⟩, rfl⟩, ?_⟩
    rw [hhull]
    exact ⟨(e p.1, e' p.2), ⟨hx, hx'⟩, rfl⟩
  · intro ρ hρ
    obtain ⟨⟨σ, σ'⟩, hq, rfl⟩ := Finset.mem_image.1 hρ
    obtain ⟨hσ, hσ'⟩ := Finset.mem_product.1 hq
    obtain ⟨L, hL⟩ := hT σ hσ
    obtain ⟨L', hL'⟩ := hT' σ' hσ'
    refine ⟨((appendL b b').comp (LinearMap.inl ℝ (Euc b) (Euc b'))).toAffineMap.comp
          (L.comp (LinearMap.funLeft ℝ ℝ (Fin.castAdd a')).toAffineMap) +
        ((appendL b b').comp (LinearMap.inr ℝ (Euc b) (Euc b'))).toAffineMap.comp
          (L'.comp (LinearMap.funLeft ℝ ℝ (Fin.natAdd a)).toAffineMap), fun p hp => ?_⟩
    rw [hhull] at hp
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := hp
    obtain ⟨h1, h2⟩ := append_inj (show Fin.append u v = Fin.append (e p.1) (e' p.2) from huv)
    have hf := hL p.1 (h1 ▸ hu)
    have hf' := hL' p.2 (h2 ▸ hv)
    have c1 : (LinearMap.funLeft ℝ ℝ (Fin.castAdd a')) (Fin.append (e p.1) (e' p.2)) = e p.1 :=
      funext fun i => Fin.append_left _ _ i
    have c2 : (LinearMap.funLeft ℝ ℝ (Fin.natAdd a)) (Fin.append (e p.1) (e' p.2)) = e' p.2 :=
      funext fun i => Fin.append_right _ _ i
    show appendL b b' (f p.1, f' p.2) =
      appendL b b' (L ((LinearMap.funLeft ℝ ℝ (Fin.castAdd a')) (Fin.append (e p.1) (e' p.2))), 0) +
        appendL b b' (0,
          L' ((LinearMap.funLeft ℝ ℝ (Fin.natAdd a)) (Fin.append (e p.1) (e' p.2))))
    rw [c1, c2, ← map_add, Prod.mk_add_mk, add_zero, zero_add, hf, hf']

theorem prod_emb_injective {M M' : PLCellsData} (hM : Function.Injective M.emb)
    (hM' : Function.Injective M'.emb) : Function.Injective (M.prod M').emb := by
  intro p q h
  obtain ⟨h1, h2⟩ := append_inj (show Fin.append (M.emb p.1) (M'.emb p.2) =
    Fin.append (M.emb q.1) (M'.emb q.2) from h)
  exact Prod.ext (hM h1) (hM' h2)

/-- The topology of the product cells is the product topology. -/
theorem prod_topology_eq (M M' : PLCellsData) :
    (M.prod M').topology =
      @instTopologicalSpaceProd M.space M'.space M.topology M'.topology := by
  have happ : TopologicalSpace.induced (fun q : Euc M.amb × Euc M'.amb => Fin.append q.1 q.2)
      inferInstance = (inferInstance : TopologicalSpace (Euc M.amb × Euc M'.amb)) := by
    refine le_antisymm ?_ (continuous_iff_le_induced.1 ?_)
    · have h0 : @Continuous (Euc M.amb × Euc M'.amb) (Euc (M.amb + M'.amb))
          (TopologicalSpace.induced (fun q : Euc M.amb × Euc M'.amb => Fin.append q.1 q.2)
            inferInstance) _ (fun q => Fin.append q.1 q.2) := continuous_induced_dom
      have h : @Continuous (Euc M.amb × Euc M'.amb) (Euc M.amb × Euc M'.amb)
          (TopologicalSpace.induced (fun q : Euc M.amb × Euc M'.amb => Fin.append q.1 q.2)
            inferInstance) _ (fun q =>
              ((fun i => Fin.append q.1 q.2 (Fin.castAdd M'.amb i)),
                (fun i => Fin.append q.1 q.2 (Fin.natAdd M.amb i)))) :=
        letI := TopologicalSpace.induced
          (fun q : Euc M.amb × Euc M'.amb => Fin.append q.1 q.2) inferInstance
        Continuous.prod_mk (continuous_pi fun i => (continuous_apply _).comp h0)
          (continuous_pi fun i => (continuous_apply _).comp h0)
      have hid : (fun q : Euc M.amb × Euc M'.amb =>
          (((fun i => Fin.append q.1 q.2 (Fin.castAdd M'.amb i)),
            (fun i => Fin.append q.1 q.2 (Fin.natAdd M.amb i))) : Euc M.amb × Euc M'.amb)) =
          id := by
        funext q
        exact Prod.ext (funext fun i => Fin.append_left _ _ i)
          (funext fun i => Fin.append_right _ _ i)
      rw [hid] at h
      exact continuous_id_iff_le.1 h
    · refine continuous_pi fun i => ?_
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        exact (continuous_apply i).comp continuous_fst
      | right i =>
        simp only [Fin.append_right]
        exact (continuous_apply i).comp continuous_snd
  show TopologicalSpace.induced
      ((fun q : Euc M.amb × Euc M'.amb => Fin.append q.1 q.2) ∘ Prod.map M.emb M'.emb)
      inferInstance = _
  rw [← induced_compose, happ]
  exact ((IsInducing.prodMap (f := M.emb) (g := M'.emb) ⟨rfl⟩ ⟨rfl⟩).eq_induced).symm

/-- The product of two PL isomorphisms. -/
def prodEquiv {M M' N N' : PLCellsData} (E : PLEquiv M.emb N.emb) (E' : PLEquiv M'.emb N'.emb) :
    PLEquiv (M.prod M').emb (N.prod N').emb where
  toEquiv := Equiv.prodCongr E.toEquiv E'.toEquiv
  pl := IsPLMap.prod E.pl E'.pl
  pl_symm := IsPLMap.prod E.pl_symm E'.pl_symm

/-! ### Functoriality of the transport of orientations -/

section Transport

variable {M M' M'' : PLCellsData}

theorem transport_congr (E E' : PLEquiv M.emb M'.emb) (h : E.toEquiv = E'.toEquiv)
    (hM : Function.Injective M.emb) (hM' : Function.Injective M'.emb) (ε : Orientation M.carrier) :
    transport E hM hM' ε = transport E' hM hM' ε := by
  have : E = E' := by
    obtain ⟨e, _, _⟩ := E
    obtain ⟨e', _, _⟩ := E'
    dsimp only at h
    subst h
    rfl
  rw [this]

theorem transport_self (E : PLEquiv M.emb M.emb) (h : E.toEquiv = Equiv.refl _)
    (hM : Function.Injective M.emb) (ε : Orientation M.carrier) : transport E hM hM ε = ε := by
  refine (transport_unique E hM hM ε ε ?_).symm
  intro c c' hk z U g hz hU hdata hg
  rw [h] at hdata hg
  refine ε.coherent c c' hk (M.emb z) (M.emb '' U) g ⟨z, hz, rfl⟩ ?_
    (image_mem_nhdsWithin hM _ _ hU) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact hdata m hm
  · rintro _ ⟨m, hm, rfl⟩
    exact hg m hm

theorem transport_trans (E : PLEquiv M.emb M'.emb) (F : PLEquiv M'.emb M''.emb)
    (hM : Function.Injective M.emb) (hM' : Function.Injective M'.emb)
    (hM'' : Function.Injective M''.emb) (ε : Orientation M.carrier) :
    transport (plTrans E F) hM hM'' ε = transport F hM' hM'' (transport E hM hM' ε) := by
  refine (transport_unique (plTrans E F) hM hM'' ε _ ?_).symm
  intro c c' h z U g hz hU hdata hg
  refine ε.coherent c (pullChart E hM hM' (pullChart F hM' hM'' c')) h (M.emb z) (M.emb '' U) g
    ⟨z, hz, rfl⟩ ?_ (image_mem_nhdsWithin hM _ _ hU) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨(hdata m hm).1, (emb_mem_pullChart E hM hM' _ m).2
      ((emb_mem_pullChart F hM' hM'' c' _).2 (hdata m hm).2)⟩
  · rintro _ ⟨m, hm, rfl⟩
    have h4 := hg _ hm
    simp only [pullChart_map]
    exact h4

theorem transport_symm_transport (E : PLEquiv M.emb M'.emb) (hM : Function.Injective M.emb)
    (hM' : Function.Injective M'.emb) (ε : Orientation M.carrier) :
    transport (plSymm E) hM' hM (transport E hM hM' ε) = ε := by
  rw [← transport_trans]
  exact transport_self _ (Equiv.self_trans_symm _) hM ε

theorem transport_transport_symm (E : PLEquiv M.emb M'.emb) (hM : Function.Injective M.emb)
    (hM' : Function.Injective M'.emb) (ε : Orientation M'.carrier) :
    transport E hM hM' (transport (plSymm E) hM' hM ε) = ε := by
  rw [← transport_trans]
  exact transport_self _ (Equiv.symm_trans_self _) hM' ε

end Transport

/-! ### Product orientations -/

section Product

variable {M M' N N' : PLCellsData}

theorem isProductOrientation_transport (E : PLEquiv M.emb N.emb) (E' : PLEquiv M'.emb N'.emb)
    (hM : Function.Injective M.emb) (hM' : Function.Injective M'.emb)
    (hN : Function.Injective N.emb) (hN' : Function.Injective N'.emb)
    (ε₁ : Orientation M.carrier) (ε₂ : Orientation M'.carrier)
    (ε : Orientation (M.prod M').carrier) (h : IsProductOrientation ε₁ ε₂ ε) :
    IsProductOrientation (transport E hM hN ε₁) (transport E' hM' hN' ε₂)
      (transport (prodEquiv E E') (prod_emb_injective hM hM') (prod_emb_injective hN hN') ε) := by
  intro c₁ c₂ c hk z U g hz hU hdata hg
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (prodEquiv E E').toEquiv z₀ = z :=
    ⟨(prodEquiv E E').toEquiv.symm z, Equiv.apply_symm_apply _ _⟩
  refine h (pullChart E hM hN c₁) (pullChart E' hM' hN' c₂)
    (pullChart (prodEquiv E E') (prod_emb_injective hM hM') (prod_emb_injective hN hN') c) hk z₀
    ((prodEquiv E E').toEquiv ⁻¹' U) g hz ?_ ?_ ?_
  · simp only [prod_topology_eq] at hU ⊢
    exact ((plHomeo E).continuous.prod_map (plHomeo E').continuous).continuousAt.preimage_mem_nhds
      hU
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hdata _ hx
    exact ⟨(emb_mem_pullChart E hM hN c₁ _).2 h1, (emb_mem_pullChart E' hM' hN' c₂ _).2 h2,
      (emb_mem_pullChart _ _ _ c x).2 h3⟩
  · intro x hx
    refine Eq.trans ?_ (congrArg₂ (· - ·)
      (pullChart_map (prodEquiv E E') (prod_emb_injective hM hM') (prod_emb_injective hN hN') c
        x).symm
      (pullChart_map (prodEquiv E E') (prod_emb_injective hM hM') (prod_emb_injective hN hN') c
        z₀).symm)
    refine Eq.trans ?_ (hg _ hx)
    refine congrArg g ?_
    simp only [pullChart_map]
    rfl

theorem isProductOrientation_neg_left {ε₁ : Orientation M.carrier} {ε₂ : Orientation M'.carrier}
    {ε : Orientation (M.prod M').carrier} (h : IsProductOrientation ε₁ ε₂ ε) :
    IsProductOrientation (-ε₁) ε₂ (-ε) := by
  intro c₁ c₂ c hk z U g hz hU hdata hg
  have h1 := h c₁ c₂ c hk z U g hz hU hdata hg
  simp only [orientation_neg_sign, h1, neg_mul]

theorem isProductOrientation_neg_right {ε₁ : Orientation M.carrier} {ε₂ : Orientation M'.carrier}
    {ε : Orientation (M.prod M').carrier} (h : IsProductOrientation ε₁ ε₂ ε) :
    IsProductOrientation ε₁ (-ε₂) (-ε) := by
  intro c₁ c₂ c hk z U g hz hU hdata hg
  have h1 := h c₁ c₂ c hk z U g hz hU hdata hg
  simp only [orientation_neg_sign, h1, neg_mul, mul_neg]

/-- The product orientation of any two orientations of the factors exists and is unique. -/
def ProductOriented (M M' : PLCellsData) : Prop :=
  ∀ (o₁ : Orientation M.carrier) (o₂ : Orientation M'.carrier),
    ∃! o : Orientation (M.prod M').carrier, IsProductOrientation o₁ o₂ o

/-- **The canonical map of orientation modules of a product.** -/
def prodOr (M M' : PLCellsData) :
    OrMod M.carrier ⊗[ℤ] OrMod M'.carrier →ₗ[ℤ] OrMod (M.prod M').carrier :=
  if ProductOriented M M' then specTensorMap (IsProductOrientation (M := M) (M' := M')) else 0

theorem prodOr_eq_specTensorMap (h : ProductOrientationWellPosed) (hM : M.IsPLCells)
    (hM' : M'.IsPLCells) :
    prodOr M M' = specTensorMap (IsProductOrientation (M := M) (M' := M')) :=
  if_pos (h M M' hM hM')

/-- A linear map out of an orientation module, from an odd map on orientations. -/
def orLiftTo {n : ℕ} {A : Set (Euc n)} {P : Type} [AddCommGroup P] (T : Orientation A → P)
    (hT : ∀ o, T (-o) = -T o) : OrMod A →ₗ[ℤ] P :=
  Submodule.liftQ (orRel A) (Finsupp.linearCombination ℤ T) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, hT]
    exact add_neg_cancel _)

theorem orLiftTo_gen {n : ℕ} {A : Set (Euc n)} {P : Type} [AddCommGroup P] (T : Orientation A → P)
    (hT : ∀ o, T (-o) = -T o) (o : Orientation A) : orLiftTo T hT (OrMod.gen o) = T o := by
  show Finsupp.linearCombination ℤ T (Finsupp.single o 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem orMod_gen_neg {n : ℕ} {A : Set (Euc n)} (o : Orientation A) :
    OrMod.gen (-o) = -OrMod.gen o :=
  eq_neg_of_add_eq_zero_right (OrMod.gen_add_gen_neg o)

theorem prodOr_gen (h : ProductOriented M M') (o₁ : Orientation M.carrier)
    (o₂ : Orientation M'.carrier) (o : Orientation (M.prod M').carrier)
    (ho : IsProductOrientation o₁ o₂ o) :
    prodOr M M' (OrMod.gen o₁ ⊗ₜ OrMod.gen o₂) = OrMod.gen o := by
  have hex : ∃ β : OrMod M.carrier ⊗[ℤ] OrMod M'.carrier →ₗ[ℤ] OrMod (M.prod M').carrier,
      ∀ p₁ p₂ p, IsProductOrientation p₁ p₂ p →
        β (OrMod.gen p₁ ⊗ₜ OrMod.gen p₂) = OrMod.gen p := by
    choose P hP hu using h
    have hr : ∀ p₁ p₂, P p₁ (-p₂) = -P p₁ p₂ := fun p₁ p₂ =>
      (hu p₁ (-p₂) _ (isProductOrientation_neg_right (hP p₁ p₂))).symm
    have hl : ∀ p₁ p₂, P (-p₁) p₂ = -P p₁ p₂ := fun p₁ p₂ =>
      (hu (-p₁) p₂ _ (isProductOrientation_neg_left (hP p₁ p₂))).symm
    let inner : Orientation M.carrier → (OrMod M'.carrier →ₗ[ℤ] OrMod (M.prod M').carrier) :=
      fun p₁ => orLiftTo (fun p₂ => OrMod.gen (P p₁ p₂))
        (fun p₂ => by simp only [hr, orMod_gen_neg])
    have hodd : ∀ p₁, inner (-p₁) = -inner p₁ := fun p₁ => by
      refine orMod_hom_ext _ _ fun p₂ => ?_
      simp only [inner, LinearMap.neg_apply, orLiftTo_gen, hl, orMod_gen_neg]
    refine ⟨TensorProduct.lift (orLiftTo inner hodd), fun p₁ p₂ p hp => ?_⟩
    rw [TensorProduct.lift.tmul, orLiftTo_gen]
    simp only [inner, orLiftTo_gen]
    rw [hu p₁ p₂ p hp]
  unfold prodOr
  rw [if_pos h]
  unfold specTensorMap
  rw [dif_pos hex]
  exact hex.choose_spec o₁ o₂ o ho

theorem productOriented_of_equiv (E : PLEquiv M.emb N.emb) (E' : PLEquiv M'.emb N'.emb)
    (hM : Function.Injective M.emb) (hM' : Function.Injective M'.emb)
    (hN : Function.Injective N.emb) (hN' : Function.Injective N'.emb)
    (h : ProductOriented M M') : ProductOriented N N' := by
  intro o₁ o₂
  obtain ⟨p₁, rfl⟩ : ∃ p, transport E hM hN p = o₁ :=
    ⟨_, transport_transport_symm E hM hN o₁⟩
  obtain ⟨p₂, rfl⟩ : ∃ p, transport E' hM' hN' p = o₂ :=
    ⟨_, transport_transport_symm E' hM' hN' o₂⟩
  obtain ⟨o, ho, hu⟩ := h p₁ p₂
  refine ⟨_, isProductOrientation_transport E E' hM hM' hN hN' _ _ _ ho, fun o' ho' => ?_⟩
  have h1 := isProductOrientation_transport (plSymm E) (plSymm E') hN hN' hM hM' _ _ _ ho'
  rw [transport_symm_transport, transport_symm_transport] at h1
  have h2 := hu _ h1
  have h3 : transport (prodEquiv (plSymm E) (plSymm E')) (prod_emb_injective hN hN')
      (prod_emb_injective hM hM') o' =
      transport (plSymm (prodEquiv E E')) (prod_emb_injective hN hN')
        (prod_emb_injective hM hM') o' :=
    transport_congr _ _ rfl _ _ _
  rw [h3] at h2
  rw [← h2, transport_transport_symm]

/-- **`prodOr` is natural** for PL isomorphisms of the factors. -/
theorem prodOr_transport (E : PLEquiv M.emb N.emb) (E' : PLEquiv M'.emb N'.emb)
    (hM : Function.Injective M.emb) (hM' : Function.Injective M'.emb)
    (hN : Function.Injective N.emb) (hN' : Function.Injective N'.emb) :
    (orLift (transport (prodEquiv E E') (prod_emb_injective hM hM') (prod_emb_injective hN hN'))
        (transport_neg _ _ _)).comp (prodOr M M') =
      (prodOr N N').comp (TensorProduct.map
        (orLift (transport E hM hN) (transport_neg _ _ _))
        (orLift (transport E' hM' hN') (transport_neg _ _ _))) := by
  have hiff : ProductOriented M M' ↔ ProductOriented N N' :=
    ⟨productOriented_of_equiv E E' hM hM' hN hN',
      productOriented_of_equiv (plSymm E) (plSymm E') hN hN' hM hM'⟩
  by_cases h : ProductOriented M M'
  · refine TensorProduct.ext ?_
    refine orMod_hom_ext _ _ fun o₁ => orMod_hom_ext _ _ fun o₂ => ?_
    obtain ⟨o, ho, -⟩ := h o₁ o₂
    show orLift (transport (prodEquiv E E') _ _) (transport_neg _ _ _)
        (prodOr M M' (OrMod.gen o₁ ⊗ₜ OrMod.gen o₂)) =
      prodOr N N' (orLift (transport E hM hN) (transport_neg _ _ _) (OrMod.gen o₁) ⊗ₜ
        orLift (transport E' hM' hN') (transport_neg _ _ _) (OrMod.gen o₂))
    rw [prodOr_gen h _ _ _ ho, orLift_gen, orLift_gen, orLift_gen,
      prodOr_gen (hiff.1 h) _ _ _ (isProductOrientation_transport E E' hM hM' hN hN' _ _ _ ho)]
  · rw [show prodOr M M' = 0 from if_neg h,
      show prodOr N N' = 0 from if_neg (fun h' => h (hiff.2 h')), LinearMap.comp_zero,
      LinearMap.zero_comp]

end Product

end ImplicitAtlas.Full.EQ.MFChainOps

end
