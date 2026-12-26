import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.ManifoldFaces.Basic

/-!
# Transport of orientations along PL isomorphisms (Pardon §8.7.1)

Ball charts are pulled back along a PL isomorphism of the underlying spaces.  This gives

* the transported orientation and, with it, `TransportWellPosed` **unconditionally**;
* the description of `specLinearMap (IsTransportedOrientation _)`, again unconditionally;
* the naturality of the face-orientation relation; the naturality of the map `faceOr` needs in
  addition the existence and uniqueness of induced orientations (`FaceOrientationWellPosed`),
  which is **not** proved here.
-/

open Set Filter Topology

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

/-! ### Pulling back ball charts -/

section Chart

variable {M M' : PLCellsData}

/-- A PL isomorphism of the underlying spaces is a homeomorphism. -/
def plHomeo (E : PLEquiv M.emb M'.emb) : M.space ≃ₜ M'.space where
  toEquiv := E.toEquiv
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    exact IsPLMap.continuous_induced E.pl
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    exact IsPLMap.continuous_induced E.pl_symm

@[simp] theorem plHomeo_apply (E : PLEquiv M.emb M'.emb) (x : M.space) :
    plHomeo E x = E.toEquiv x := rfl

theorem plHomeo_symm_apply (E : PLEquiv M.emb M'.emb) (y : M'.space) :
    (plHomeo E).symm y = E.toEquiv.symm y := rfl

theorem emb_isEmbedding (h : Function.Injective M.emb) : IsEmbedding M.emb :=
  ⟨⟨rfl⟩, h⟩

/-- Neighbourhoods inside the carrier are the images of neighbourhoods in the space. -/
theorem mem_nhdsWithin_carrier (h : Function.Injective M.emb) (x : M.space)
    (S : Set (Euc M.amb)) : S ∈ 𝓝[M.carrier] (M.emb x) ↔ M.emb ⁻¹' S ∈ 𝓝 x := by
  unfold PLCellsData.carrier
  rw [← (emb_isEmbedding h).map_nhds_eq x]
  rfl

theorem image_mem_nhdsWithin (h : Function.Injective M.emb) (x : M.space) (U : Set M.space)
    (hU : U ∈ 𝓝 x) : M.emb '' U ∈ 𝓝[M.carrier] (M.emb x) := by
  rw [mem_nhdsWithin_carrier h, h.preimage_image]
  exact hU

/-- The point of the space over a point of the carrier. -/
def carrierPt (M : PLCellsData) {x : Euc M.amb} (h : x ∈ M.carrier) : M.space :=
  Classical.choose h

theorem emb_carrierPt {x : Euc M.amb} (h : x ∈ M.carrier) : M.emb (carrierPt M h) = x :=
  Classical.choose_spec h

variable (E : PLEquiv M.emb M'.emb) (hM : Function.Injective M.emb)
  (hM' : Function.Injective M'.emb)

/-- The domain of the pulled-back chart. -/
def pullDom (c' : BallChart M'.carrier) : Set (Euc M.amb) :=
  M.emb '' (E.toEquiv ⁻¹' (M'.emb ⁻¹' c'.dom))

include hM in
theorem emb_mem_pullDom (c' : BallChart M'.carrier) (m : M.space) :
    M.emb m ∈ pullDom E c' ↔ M'.emb (E.toEquiv m) ∈ c'.dom :=
  hM.mem_set_image

private def pullFwd (c' : BallChart M'.carrier) (x : pullDom E c') : c'.dom :=
  ⟨M'.emb (E.toEquiv (carrierPt M (image_subset_range _ _ x.2))), by
    obtain ⟨m, hm, he⟩ := x.2
    have h1 : carrierPt M (image_subset_range _ _ x.2) = m := by
      apply hM
      rw [emb_carrierPt, he]
    rw [h1]
    exact hm⟩

private def pullBwd (c' : BallChart M'.carrier) (y : c'.dom) : pullDom E c' :=
  ⟨M.emb (E.toEquiv.symm (carrierPt M' (c'.dom_subset y.2))), by
    refine ⟨_, ?_, rfl⟩
    simp only [mem_preimage, Equiv.apply_symm_apply, emb_carrierPt]
    exact y.2⟩

private def pullDomEquiv (c' : BallChart M'.carrier) :
    PLEquiv (Subtype.val : pullDom E c' → Euc M.amb)
      (Subtype.val : c'.dom → Euc M'.amb) where
  toEquiv :=
    { toFun := pullFwd E hM c'
      invFun := pullBwd E c'
      left_inv := fun x => by
        apply Subtype.ext
        have h1 : M'.emb (carrierPt M' (c'.dom_subset (pullFwd E hM c' x).2)) =
            M'.emb (E.toEquiv (carrierPt M (image_subset_range _ _ x.2))) := by
          rw [emb_carrierPt]
          rfl
        show M.emb (E.toEquiv.symm (carrierPt M' (c'.dom_subset (pullFwd E hM c' x).2))) = x.1
        rw [hM' h1, Equiv.symm_apply_apply, emb_carrierPt]
      right_inv := fun y => by
        apply Subtype.ext
        have h1 : M.emb (carrierPt M (image_subset_range _ _ (pullBwd E c' y).2)) =
            M.emb (E.toEquiv.symm (carrierPt M' (c'.dom_subset y.2))) := by
          rw [emb_carrierPt]
          rfl
        show M'.emb (E.toEquiv (carrierPt M (image_subset_range _ _ (pullBwd E c' y).2))) = y.1
        rw [hM h1, Equiv.apply_symm_apply, emb_carrierPt] }
  pl := by
    have hv : (fun x : pullDom E c' => M.emb (carrierPt M (image_subset_range _ _ x.2))) =
        Subtype.val := by
      funext x
      rw [emb_carrierPt]
    obtain ⟨T, hcov, hT⟩ := E.pl
    refine ⟨T, ?_, fun σ hσ => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hcov (image_subset_range _ _ x.2)
    · obtain ⟨L, hL⟩ := hT σ hσ
      refine ⟨L, fun x hx => ?_⟩
      have h1 := congrFun hv x
      have h2 := hL (carrierPt M (image_subset_range _ _ x.2)) (by rwa [h1])
      rw [h1] at h2
      exact h2
  pl_symm := by
    have hv : (fun y : c'.dom => M'.emb (carrierPt M' (c'.dom_subset y.2))) = Subtype.val := by
      funext y
      rw [emb_carrierPt]
    obtain ⟨T, hcov, hT⟩ := E.pl_symm
    refine ⟨T, ?_, fun σ hσ => ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact hcov (c'.dom_subset y.2)
    · obtain ⟨L, hL⟩ := hT σ hσ
      refine ⟨L, fun y hy => ?_⟩
      have h1 := congrFun hv y
      have h2 := hL (carrierPt M' (c'.dom_subset y.2)) (by rwa [h1])
      rw [h1] at h2
      exact h2

/-- The pull-back of a ball chart along a PL isomorphism. -/
def pullChart (c' : BallChart M'.carrier) : BallChart M.carrier where
  k := c'.k
  dom := pullDom E c'
  dom_subset := image_subset_range _ _
  dom_ball := by
    refine ⟨?_, ⟨plTrans (pullDomEquiv E hM hM' c') c'.toCube⟩⟩
    have h := isCompactPolyhedron_range c'.dom_ball.1
      (f := fun y : c'.dom => ((pullDomEquiv E hM hM' c').toEquiv.symm y).1)
      (pullDomEquiv E hM hM' c').pl_symm
    have hr : range (fun y : c'.dom => ((pullDomEquiv E hM hM' c').toEquiv.symm y).1) =
        pullDom E c' := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ((pullDomEquiv E hM hM' c').toEquiv.symm y).2
      · intro hx
        exact ⟨(pullDomEquiv E hM hM' c').toEquiv ⟨x, hx⟩,
          congrArg Subtype.val ((pullDomEquiv E hM hM' c').toEquiv.symm_apply_apply ⟨x, hx⟩)⟩
    rwa [hr] at h
  exists_nhd := by
    obtain ⟨y, hy, hn⟩ := c'.exists_nhd
    obtain ⟨m', rfl⟩ := hy
    rw [mem_nhdsWithin_carrier hM'] at hn
    refine ⟨M.emb (E.toEquiv.symm m'), mem_range_self _, ?_⟩
    refine image_mem_nhdsWithin hM _ _ ?_
    have hc : Continuous E.toEquiv := (plHomeo E).continuous
    refine hc.continuousAt.preimage_mem_nhds ?_
    rwa [Equiv.apply_symm_apply]
  toCube := plTrans (pullDomEquiv E hM hM' c') c'.toCube

@[simp] theorem pullChart_k (c' : BallChart M'.carrier) : (pullChart E hM hM' c').k = c'.k := rfl

theorem emb_mem_pullChart (c' : BallChart M'.carrier) (m : M.space) :
    M.emb m ∈ (pullChart E hM hM' c').dom ↔ M'.emb (E.toEquiv m) ∈ c'.dom :=
  emb_mem_pullDom E hM c' m

theorem pullChart_map (c' : BallChart M'.carrier) (m : M.space) :
    (pullChart E hM hM' c').map (M.emb m) = c'.map (M'.emb (E.toEquiv m)) := by
  unfold BallChart.map
  by_cases h : M'.emb (E.toEquiv m) ∈ c'.dom
  · have h' : M.emb m ∈ (pullChart E hM hM' c').dom := (emb_mem_pullChart E hM hM' c' m).2 h
    rw [dif_pos h', dif_pos h]
    have he : (pullDomEquiv E hM hM' c').toEquiv ⟨M.emb m, h'⟩ =
        ⟨M'.emb (E.toEquiv m), h⟩ := by
      apply Subtype.ext
      show M'.emb (E.toEquiv (carrierPt M _)) = M'.emb (E.toEquiv m)
      refine congrArg (fun y => M'.emb (E.toEquiv y)) (hM ?_)
      rw [emb_carrierPt]
    exact congrArg (fun z => (c'.toCube.toEquiv z).1) he
  · have h' : M.emb m ∉ (pullChart E hM hM' c').dom :=
      fun hh => h ((emb_mem_pullChart E hM hM' c' m).1 hh)
    rw [dif_neg h', dif_neg h]

/-! ### Transport of orientations -/

theorem orientation_ext {A : Set (Euc M.amb)} {o o' : Orientation A}
    (h : ∀ c, o.sign c = o'.sign c) : o = o' := by
  obtain ⟨s, hs⟩ := o
  obtain ⟨s', hs'⟩ := o'
  have : s = s' := funext h
  subst this
  rfl

@[simp] theorem orientation_neg_sign {N : ℕ} {A : Set (Euc N)} (o : Orientation A)
    (c : BallChart A) : (-o).sign c = -o.sign c := rfl

theorem castVec_rfl {a : ℕ} (h : a = a) (v : Euc a) : castVec h v = v := rfl

/-- The orientation of `M'` carried over from `M` along a PL isomorphism: the sign of a chart is
the sign of its pull-back. -/
def transport (ε : Orientation M.carrier) : Orientation M'.carrier where
  sign c' := ε.sign (pullChart E hM hM' c')
  coherent := by
    intro c c' h z U g hz hU hnhd hg
    have hzc : z ∈ M'.carrier := c.dom_subset (hU hz).1
    obtain ⟨m', rfl⟩ := hzc
    rw [mem_nhdsWithin_carrier hM'] at hnhd
    refine ε.coherent (pullChart E hM hM' c) (pullChart E hM hM' c') h
      (M.emb (E.toEquiv.symm m')) (M.emb '' (E.toEquiv ⁻¹' (M'.emb ⁻¹' U))) g ?_ ?_ ?_ ?_
    · exact ⟨_, by simpa using hz, rfl⟩
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨(emb_mem_pullChart E hM hM' c m).2 (hU hm).1,
        (emb_mem_pullChart E hM hM' c' m).2 (hU hm).2⟩
    · refine image_mem_nhdsWithin hM _ _ ?_
      have hc : Continuous E.toEquiv := (plHomeo E).continuous
      refine hc.continuousAt.preimage_mem_nhds ?_
      rwa [Equiv.apply_symm_apply]
    · rintro _ ⟨m, hm, rfl⟩
      have h1 := hg _ hm
      simp only [pullChart_map, Equiv.apply_symm_apply]
      exact h1

theorem transport_neg (ε : Orientation M.carrier) :
    transport E hM hM' (-ε) = -transport E hM hM' ε :=
  orientation_ext fun _ => rfl

theorem isTransported_transport (ε : Orientation M.carrier) :
    IsTransportedOrientation E.toEquiv ε (transport E hM hM' ε) := by
  intro c c' h z U g hz hU hdata hg
  refine ε.coherent c (pullChart E hM hM' c') h (M.emb z) (M.emb '' U) g ⟨z, hz, rfl⟩ ?_
    (image_mem_nhdsWithin hM _ _ hU) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨(hdata m hm).1, (emb_mem_pullChart E hM hM' c' m).2 (hdata m hm).2⟩
  · rintro _ ⟨m, hm, rfl⟩
    have h1 := hg _ hm
    simp only [pullChart_map]
    exact h1

theorem transport_unique (ε : Orientation M.carrier) (ε' : Orientation M'.carrier)
    (h : IsTransportedOrientation E.toEquiv ε ε') : ε' = transport E hM hM' ε := by
  refine orientation_ext fun c' => ?_
  obtain ⟨y, hy, hn⟩ := (pullChart E hM hM' c').exists_nhd
  obtain ⟨z, rfl⟩ := hy
  rw [mem_nhdsWithin_carrier hM] at hn
  have hmem : ∀ x ∈ M.emb ⁻¹' (pullChart E hM hM' c').dom,
      M.emb x ∈ (pullChart E hM hM' c').dom ∧ M'.emb (E.toEquiv x) ∈ c'.dom :=
    fun x hx => ⟨hx, (emb_mem_pullChart E hM hM' c' x).1 hx⟩
  have hgerm : IsLinearGerm (LinearMap.id : Euc c'.k →ₗ[ℝ] Euc c'.k)
      (fun x => (pullChart E hM hM' c').map (M.emb x))
      (fun x => castVec (rfl : c'.k = c'.k) (c'.map (M'.emb (E.toEquiv x))))
      (M.emb ⁻¹' (pullChart E hM hM' c').dom) z := by
    intro x _
    have e1 := pullChart_map E hM hM' c' x
    have e2 := pullChart_map E hM hM' c' z
    show (pullChart E hM hM' c').map (M.emb x) - (pullChart E hM hM' c').map (M.emb z) =
      c'.map (M'.emb (E.toEquiv x)) - c'.map (M'.emb (E.toEquiv z))
    rw [e1, e2]
  have h1 := h (pullChart E hM hM' c') c' rfl z (M.emb ⁻¹' (pullChart E hM hM' c').dom)
    LinearMap.id (mem_of_mem_nhds hn) hn hmem hgerm
  have h2 : signOf (LinearMap.det (LinearMap.id : Euc c'.k →ₗ[ℝ] Euc c'.k)) = 1 := by
    rw [LinearMap.det_id]
    exact if_pos one_pos
  exact h1.trans (by
    show ε.sign (pullChart E hM hM' c') *
      signOf (LinearMap.det (LinearMap.id : Euc c'.k →ₗ[ℝ] Euc c'.k)) = _
    rw [h2, mul_one]
    rfl)

/-- The induced orientation on a face is natural for PL isomorphisms. -/
theorem isFaceOrientation_transport {N N' : PLCellsData} (E₀ : PLEquiv N.emb N'.emb)
    (hN : Function.Injective N.emb) (hN' : Function.Injective N'.emb)
    (incl : N.space → M.space) (incl' : N'.space → M'.space)
    (hcomm : ∀ x, E.toEquiv (incl x) = incl' (E₀.toEquiv x))
    (ε : Orientation M.carrier) (ε₀ : Orientation N.carrier)
    (h : IsFaceOrientation incl ε ε₀) :
    IsFaceOrientation incl' (transport E hM hM' ε) (transport E₀ hN hN' ε₀) := by
  intro c c' hk j b z U g hz hU hdata hg
  refine h (pullChart E hM hM' c) (pullChart E₀ hN hN' c') hk j b (E₀.toEquiv.symm z)
    (E₀.toEquiv ⁻¹' U) g (by simpa using hz) ?_ ?_ ?_
  · have hc : Continuous E₀.toEquiv := (plHomeo E₀).continuous
    refine hc.continuousAt.preimage_mem_nhds ?_
    rwa [Equiv.apply_symm_apply]
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := hdata _ hx
    refine ⟨(emb_mem_pullChart E₀ hN hN' c' x).2 h1, (emb_mem_pullChart E hM hM' c _).2 ?_, ?_⟩
    · rwa [hcomm]
    · rw [pullChart_map, hcomm]
      exact h3
  · intro x hx
    have h1 := hg _ hx
    simp only [pullChart_map, hcomm, Equiv.apply_symm_apply]
    exact h1

theorem isFaceOrientation_neg {N : PLCellsData} {incl : N.space → M.space}
    {ε : Orientation M.carrier} {ε₀ : Orientation N.carrier}
    (h : IsFaceOrientation incl ε ε₀) : IsFaceOrientation incl (-ε) (-ε₀) := by
  intro c c' hk j b z U g hz hU hdata hg
  have h1 := h c c' hk j b z U g hz hU hdata hg
  simp only [orientation_neg_sign, h1, neg_mul]

end Chart

/-! ### Maps of orientation modules -/

section OrMaps

variable {N N' : ℕ} {A : Set (Euc N)} {B : Set (Euc N')}

theorem orMod_hom_ext {P : Type} [AddCommGroup P] (f g : OrMod A →ₗ[ℤ] P)
    (h : ∀ o, f (OrMod.gen o) = g (OrMod.gen o)) : f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun o n => ?_)
  have hn : (Finsupp.single o n : Orientation A →₀ ℤ) = n • Finsupp.single o 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [LinearMap.comp_apply, hn, map_smul]
  exact congrArg (n • ·) (h o)

/-- The linear map of orientation modules given on generators by an odd map of orientations. -/
def orLift (T : Orientation A → Orientation B) (hT : ∀ o, T (-o) = -T o) :
    OrMod A →ₗ[ℤ] OrMod B :=
  Submodule.liftQ (orRel A) (Finsupp.linearCombination ℤ fun o => OrMod.gen (T o)) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, hT]
    exact OrMod.gen_add_gen_neg _)

theorem orLift_gen (T : Orientation A → Orientation B) (hT : ∀ o, T (-o) = -T o)
    (o : Orientation A) : orLift T hT (OrMod.gen o) = OrMod.gen (T o) := by
  show Finsupp.linearCombination ℤ (fun o => OrMod.gen (T o)) (Finsupp.single o 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- A relation which is the graph of an odd map determines `specLinearMap`. -/
theorem specLinearMap_eq_orLift (R : Orientation A → Orientation B → Prop)
    (T : Orientation A → Orientation B) (hT : ∀ o, T (-o) = -T o)
    (hR : ∀ o, R o (T o)) (huniq : ∀ o o', R o o' → o' = T o) :
    specLinearMap R = orLift T hT := by
  have hex : ∃ β : OrMod A →ₗ[ℤ] OrMod B, ∀ o o', R o o' → β (OrMod.gen o) = OrMod.gen o' :=
    ⟨orLift T hT, fun o o' h => by rw [orLift_gen, huniq o o' h]⟩
  unfold specLinearMap
  rw [dif_pos hex]
  refine orMod_hom_ext _ _ fun o => ?_
  rw [orLift_gen]
  exact hex.choose_spec o (T o) (hR o)

end OrMaps

/-! ### Morphisms of MF-sets -/

section Morphisms

variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}

theorem obj_emb_injective (Y : MFSet I) (i : I) : Function.Injective (Y.toFaceIndex.obj i).emb :=
  (Y.valid.1 i).1

/-- The PL isomorphism of members underlying a valid morphism. -/
def cellEquiv (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (i : I) :
    PLEquiv (Y.toFaceIndex.obj i).emb (Y'.toFaceIndex.obj (φ.toFun i)).emb where
  toEquiv := φ.cellMap i
  pl := (hφ.1 i).1
  pl_symm := (hφ.1 i).2.1

/-- The orientation map of a valid morphism on the member `i`. -/
def pushOr (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (i : I) :
    MFOr Y.toFaceIndex i →ₗ[ℤ] MFOr Y'.toFaceIndex (φ.toFun i) :=
  orLift (transport (cellEquiv φ hφ i) (obj_emb_injective Y i) (obj_emb_injective Y' _))
    (transport_neg _ _ _)

/-- The orientation map used by `augmentedPush` is the transport of orientations. -/
theorem specLinearMap_cellMap (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (i : I) :
    specLinearMap (IsTransportedOrientation (φ.cellMap i)) = pushOr φ hφ i :=
  specLinearMap_eq_orLift _ _ _
    (fun o => isTransported_transport (cellEquiv φ hφ i) _ _ o)
    (fun o o' h => transport_unique (cellEquiv φ hφ i) _ _ o o' h)

/-- **`TransportWellPosed` holds.** -/
theorem transportWellPosed : TransportWellPosed := by
  intro I I' Y Y' φ i ε
  refine ⟨transport (cellEquiv φ.1 φ.2 i) (obj_emb_injective Y i) (obj_emb_injective Y' _) ε,
    isTransported_transport (cellEquiv φ.1 φ.2 i) _ _ ε, fun ε' h => ?_⟩
  exact transport_unique (cellEquiv φ.1 φ.2 i) _ _ ε ε' h

/-- A valid morphism preserves the dimension of the members. -/
theorem topDim_toFun (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (i : I) :
    (Y'.toFaceIndex.obj (φ.toFun i)).topDim = (Y.toFaceIndex.obj i).topDim := by
  have h1 : ∀ s, s ≤ (Y.toFaceIndex.obj i).top := (Y.valid.1 i).2.2.2.1
  have h2 : ∀ s, s ≤ (Y'.toFaceIndex.obj (φ.toFun i)).top := (Y'.valid.1 _).2.2.2.1
  have h3 : (Y'.toFaceIndex.obj (φ.toFun i)).top = φ.stratMap i (Y.toFaceIndex.obj i).top := by
    refine le_antisymm ?_ (h2 _)
    have := (φ.stratMap i).monotone (h1 ((φ.stratMap i).symm (Y'.toFaceIndex.obj (φ.toFun i)).top))
    rwa [OrderIso.apply_symm_apply] at this
  unfold PLCellsData.topDim
  rw [h3]
  exact (hφ.1 i).2.2.2 _

/-- Change the target index of a PL isomorphism along an equality. -/
def plOfEq {a : ℕ} {X : Type} {e : X → Euc a} (Z : FaceIndex I') {j k : I'}
    (E : PLEquiv e (Z.obj j).emb) (h : k = j) : PLEquiv e (Z.obj k).emb := by
  subst h
  exact E

theorem plOfEq_apply {a : ℕ} {X : Type} {e : X → Euc a} (Z : FaceIndex I') {j k : I'}
    (E : PLEquiv e (Z.obj j).emb) (h : k = j) (x : X) :
    (plOfEq Z E h).toEquiv x = cast (congrArg Z.cell h.symm) (E.toEquiv x) := by
  subst h
  rfl

/-- **Naturality of `faceOr`** (conditional on `FaceOrientationWellPosed`): a valid morphism
carries the orientation map of a codimension-one face to that of the image face. -/
theorem faceOr_pushOr (hF : FaceOrientationWellPosed) (φ : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφ : φ.Valid) (i : I) (s : Y.toFaceIndex.face i)
    (hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim)
    (h : Y'.toFaceIndex.child (φ.toFun i) (φ.stratMap i s) =
      φ.toFun (Y.toFaceIndex.child i s))
    (E₀ : PLEquiv (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).emb
      (Y'.toFaceIndex.obj (Y'.toFaceIndex.child (φ.toFun i) (φ.stratMap i s))).emb)
    (hE₀ : ∀ x, φ.cellMap i (Y.toFaceIndex.incl i s x) =
      Y'.toFaceIndex.incl (φ.toFun i) (φ.stratMap i s) (E₀.toEquiv x)) :
    (faceOr Y'.toFaceIndex (φ.toFun i) (φ.stratMap i s)).comp (pushOr φ hφ i) =
      (orLift (transport E₀ (obj_emb_injective Y _) (obj_emb_injective Y' _))
        (transport_neg _ _ _)).comp (faceOr Y.toFaceIndex i s) := by
  have hdim' : (Y'.toFaceIndex.obj (Y'.toFaceIndex.child (φ.toFun i) (φ.stratMap i s))).topDim
      + 1 = (Y'.toFaceIndex.obj (φ.toFun i)).topDim := by
    rw [topDim_toFun φ hφ i, h, topDim_toFun φ hφ (Y.toFaceIndex.child i s)]
    exact hdim
  choose T hT hTu using fun o => hF Y i s hdim o
  choose T' hT' hTu' using fun o => hF Y' (φ.toFun i) (φ.stratMap i s) hdim' o
  have hTn : ∀ o, T (-o) = -T o := fun o =>
    (hTu (-o) _ (isFaceOrientation_neg (hT o))).symm
  have hTn' : ∀ o, T' (-o) = -T' o := fun o =>
    (hTu' (-o) _ (isFaceOrientation_neg (hT' o))).symm
  have e1 : faceOr Y.toFaceIndex i s = orLift T hTn :=
    specLinearMap_eq_orLift _ T hTn hT hTu
  have e2 : faceOr Y'.toFaceIndex (φ.toFun i) (φ.stratMap i s) = orLift T' hTn' :=
    specLinearMap_eq_orLift _ T' hTn' hT' hTu'
  refine orMod_hom_ext _ _ fun o => ?_
  rw [e1, e2]
  simp only [LinearMap.comp_apply, pushOr, orLift_gen]
  refine congrArg OrMod.gen ?_
  exact (hTu' _ _ (isFaceOrientation_transport (cellEquiv φ hφ i) (obj_emb_injective Y i)
    (obj_emb_injective Y' _) E₀ (obj_emb_injective Y _) (obj_emb_injective Y' _)
    (Y.toFaceIndex.incl i s) (Y'.toFaceIndex.incl (φ.toFun i) (φ.stratMap i s))
    hE₀ o (T o) (hT o))).symm

end Morphisms

end ImplicitAtlas.Full.EQ.MFChainOps

end
