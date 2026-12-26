import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Basic

/-!
# Pushforward of augmented chains along morphisms of MF-sets and maps of spaces

The canonical map is the existing `augmentedPush`.  For a valid morphism and a continuous map:

* it is given on every generator by `pushG` and the transport of orientations;
* it is functorial (identity and composition);
* it commutes with the horizontal differential (unconditionally);
* it commutes with the vertical differential **provided `FaceOrientationWellPosed`**;
* it respects the chains supported in subspaces and sub-MF-sets.

The transition maps along increasing deformation parameters (Pardon (6.2.5), (7.3.3)) are the
pushforwards along the inclusions of the deformation spaces.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

/-! ### Identity and composite morphisms -/

section Morphisms

variable {I I' I'' : Type}

theorem isCompactPolyhedron_carrier (Y : MFSet I) (i : I) :
    IsCompactPolyhedron (Y.toFaceIndex.obj i).carrier := by
  have h := (Y.valid.1 i).2.2.2.2 (Y.toFaceIndex.obj i).top
  have htop : (Y.toFaceIndex.obj i).closedFace (Y.toFaceIndex.obj i).top = Set.univ :=
    Set.eq_univ_of_forall fun x => (Y.valid.1 i).2.2.2.1 _
  have h1 := h.2.2.1.1
  rwa [htop, Set.image_univ] at h1

theorem isPLMap_emb (Y : MFSet I) (i : I) :
    IsPLMap (Y.toFaceIndex.obj i).emb (Y.toFaceIndex.obj i).emb := by
  obtain ⟨T, hT⟩ := isCompactPolyhedron_carrier Y i
  refine ⟨T, ?_, fun σ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩
  rw [← hT]
  rfl

/-- The identity is a valid morphism. -/
theorem valid_id (Y : MFSet I) : (FaceIndex.Hom.id Y.toFaceIndex).Valid :=
  ⟨fun i => ⟨isPLMap_emb Y i, isPLMap_emb Y i, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩

private theorem cellMap_cast {J J' : Type} {Z : FaceIndex J} {Z' : FaceIndex J'}
    (ψ : Z.Hom Z') {j k : J} (h : j = k) (y : Z.cell k) :
    ψ.cellMap j (cast (congrArg Z.cell h.symm) y) =
      cast (congrArg (fun m => Z'.cell (ψ.toFun m)) h.symm) (ψ.cellMap k y) := by
  subst h
  rfl

private theorem stratMap_cast {J J' : Type} {Z : FaceIndex J} {Z' : FaceIndex J'}
    (ψ : Z.Hom Z') {j k : J} (h : j = k) (y : Z.face k) :
    ψ.stratMap j (cast (congrArg Z.face h.symm) y) =
      cast (congrArg (fun m => Z'.face (ψ.toFun m)) h.symm) (ψ.stratMap k y) := by
  subst h
  rfl

/-- A composite of valid morphisms is valid. -/
theorem valid_comp {Y : FaceIndex I} {Y' : FaceIndex I'} {Y'' : FaceIndex I''}
    {ψ : Y'.Hom Y''} {φ : Y.Hom Y'} (hψ : ψ.Valid) (hφ : φ.Valid) : (ψ.comp φ).Valid := by
  refine ⟨fun i => ?_, fun i s => ?_⟩
  · obtain ⟨p1, p2, p3, p4⟩ := hφ.1 i
    obtain ⟨q1, q2, q3, q4⟩ := hψ.1 (φ.toFun i)
    refine ⟨IsPLMap.comp (h := φ.cellMap i)
      (g := fun y => (Y''.obj (ψ.toFun (φ.toFun i))).emb (ψ.cellMap (φ.toFun i) y)) p1 q1,
      IsPLMap.comp (h := (ψ.cellMap (φ.toFun i)).symm)
        (g := fun y => (Y.obj i).emb ((φ.cellMap i).symm y)) q2 p2, fun x => ?_, fun s => ?_⟩
    · show (Y''.obj _).strat (ψ.cellMap _ (φ.cellMap i x)) =
        ψ.stratMap _ (φ.stratMap i ((Y.obj i).strat x))
      rw [q3, p3]
    · exact (q4 _).trans (p4 s)
  · obtain ⟨h1, hc1, ht1⟩ := hφ.2 i s
    obtain ⟨h2, hc2, ht2⟩ := hψ.2 (φ.toFun i) (φ.stratMap i s)
    refine ⟨h2.trans (congrArg ψ.toFun h1), fun x => ?_, fun t => ?_⟩
    · show ψ.cellMap (φ.toFun i) (φ.cellMap i (Y.incl i s x)) = _
      rw [hc1, hc2, cellMap_cast ψ h1]
      simp only [cast_cast]
      rfl
    · show ψ.stratMap (φ.toFun i) (φ.stratMap i (Y.parentFace i s t)) = _
      rw [ht1, ht2, stratMap_cast ψ h1]
      simp only [cast_cast]
      rfl

end Morphisms

/-! ### The pushforward on generators -/

section Push

variable {I I' I'' : Type} {Y : MFSet I} {Y' : MFSet I'} {Y'' : MFSet I''}
  {A X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']

/-- The image of a generator under a valid morphism and a continuous map. -/
def pushG (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ : C(X, X''))
    (g : AugmentedGen Y A X) : AugmentedGen Y' A X'' where
  i := φ.toFun g.i
  k := g.k
  f := fun z : Y'.toFaceIndex.cell (φ.toFun g.i) × ((a : A) → mfSimplex (g.k a)) =>
    τ (g.f ((φ.cellMap g.i).symm z.1, z.2))
  cont := τ.continuous.comp (g.cont.comp
    ((((plHomeo (cellEquiv φ hφ g.i)).symm.continuous).comp continuous_fst).prod_mk
      continuous_snd))

theorem degree_pushG (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ : C(X, X''))
    (g : AugmentedGen Y A X) :
    AugmentedGen.degree Y' A (pushG φ hφ τ g) = AugmentedGen.degree Y A g := by
  unfold AugmentedGen.degree augmentedDegree pushG
  dsimp only
  rw [topDim_toFun φ hφ]

/-- **The pushforward on generators.** -/
theorem augmentedPush_augGen (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid)
    (τ : C(X, X'')) (n : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g) :
    augmentedPush Y Y' A X X'' φ τ n (augGen n g x) =
      augGen n (pushG φ hφ τ g) (pushOr φ hφ g.i x) := by
  by_cases h : AugmentedGen.degree Y A g = n
  · have h' : AugmentedGen.degree Y' A (pushG φ hφ τ g) = n := by rw [degree_pushG]; exact h
    rw [augGen_of_degree h, augGen_of_degree h']
    unfold augmentedPush
    rw [DirectSum.toModule_lof]
    unfold augmentedPushGen
    have hc : Continuous (fun z : Y'.toFaceIndex.cell (φ.toFun g.i) ×
          ((a : A) → mfSimplex (g.k a)) => τ (g.f ((φ.cellMap g.i).symm z.1, z.2))) ∧
        (Y'.toFaceIndex.obj (φ.toFun g.i)).topDim = (Y.toFaceIndex.obj g.i).topDim :=
      ⟨(pushG φ hφ τ g).cont, topDim_toFun φ hφ g.i⟩
    rw [dif_pos hc, specLinearMap_cellMap φ hφ]
    rfl
  · have h' : AugmentedGen.degree Y' A (pushG φ hφ τ g) ≠ n := by rw [degree_pushG]; exact h
    rw [augGen_of_ne h, augGen_of_ne h', map_zero]

/-! ### Functoriality -/

theorem pushOr_id (i : I) :
    pushOr (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) i = LinearMap.id := by
  refine orMod_hom_ext _ _ fun o => ?_
  unfold pushOr
  rw [orLift_gen]
  refine congrArg OrMod.gen ?_
  refine (transport_unique (cellEquiv (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) i)
    (obj_emb_injective Y i) (obj_emb_injective Y i) o o ?_).symm
  intro c c' h z U g hz hU hdata hg
  refine o.coherent c c' h ((Y.toFaceIndex.obj i).emb z) ((Y.toFaceIndex.obj i).emb '' U) g
    ⟨z, hz, rfl⟩ ?_ (image_mem_nhdsWithin (obj_emb_injective Y i) _ _ hU) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact hdata m hm
  · rintro _ ⟨m, hm, rfl⟩
    exact hg m hm

theorem augmentedPush_id (n : ℕ) :
    augmentedPush Y Y A X X (FaceIndex.Hom.id Y.toFaceIndex) id n = LinearMap.id := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  have h := augmentedPush_augGen (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
    (ContinuousMap.id X) n g x
  rw [ContinuousMap.coe_id] at h
  rw [h, pushOr_id]
  rfl

theorem pushOr_comp (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid)
    (ψ : Y'.toFaceIndex.Hom Y''.toFaceIndex) (hψ : ψ.Valid) (i : I) :
    pushOr (ψ.comp φ) (valid_comp hψ hφ) i =
      (pushOr ψ hψ (φ.toFun i)).comp (pushOr φ hφ i) := by
  refine orMod_hom_ext _ _ fun o => ?_
  have h2 : ∀ o₀, pushOr φ hφ i (OrMod.gen o₀) = OrMod.gen (transport (cellEquiv φ hφ i)
      (obj_emb_injective Y i) (obj_emb_injective Y' _) o₀) := fun o₀ => orLift_gen _ _ o₀
  have h3 : ∀ o₁, pushOr ψ hψ (φ.toFun i) (OrMod.gen o₁) = OrMod.gen
      (transport (cellEquiv ψ hψ (φ.toFun i)) (obj_emb_injective Y' _)
        (obj_emb_injective Y'' _) o₁) := fun o₁ => orLift_gen _ _ o₁
  refine (orLift_gen _ _ o).trans (Eq.trans ?_
    ((congrArg (pushOr ψ hψ (φ.toFun i)) (h2 o)).trans (h3 _)).symm)
  refine congrArg OrMod.gen ?_
  set E₁ := cellEquiv φ hφ i with hE₁
  set E₂ := cellEquiv ψ hψ (φ.toFun i) with hE₂
  have h1 : Function.Injective (Y.toFaceIndex.obj i).emb := obj_emb_injective Y i
  have h2 : Function.Injective (Y'.toFaceIndex.obj (φ.toFun i)).emb := obj_emb_injective Y' _
  have h3 : Function.Injective (Y''.toFaceIndex.obj (ψ.toFun (φ.toFun i))).emb :=
    obj_emb_injective Y'' _
  refine (transport_unique (cellEquiv (ψ.comp φ) (valid_comp hψ hφ) i) h1 h3 o
    (transport E₂ h2 h3 (transport E₁ h1 h2 o)) ?_).symm
  intro c c' h z U g hz hU hdata hg
  refine o.coherent c (pullChart E₁ h1 h2 (pullChart E₂ h2 h3 c')) h
    ((Y.toFaceIndex.obj i).emb z) ((Y.toFaceIndex.obj i).emb '' U) g ⟨z, hz, rfl⟩ ?_
    (image_mem_nhdsWithin h1 _ _ hU) ?_
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨(hdata m hm).1, (emb_mem_pullChart E₁ h1 h2 _ m).2
      ((emb_mem_pullChart E₂ h2 h3 c' _).2 (hdata m hm).2)⟩
  · rintro _ ⟨m, hm, rfl⟩
    have h4 := hg _ hm
    simp only [pullChart_map]
    exact h4

theorem augmentedPush_comp (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid)
    (ψ : Y'.toFaceIndex.Hom Y''.toFaceIndex) (hψ : ψ.Valid) (τ : C(X, X')) (τ' : C(X', X''))
    (n : ℕ) :
    augmentedPush Y Y'' A X X'' (ψ.comp φ) (τ'.comp τ) n =
      (augmentedPush Y' Y'' A X' X'' ψ τ' n).comp (augmentedPush Y Y' A X X' φ τ n) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, augmentedPush_augGen φ hφ, augmentedPush_augGen ψ hψ,
    augmentedPush_augGen (ψ.comp φ) (valid_comp hψ hφ), pushOr_comp φ hφ ψ hψ]
  rfl

/-! ### Compatibility with the differentials -/

theorem augmentedPush_horizDiff [LinearOrder A] (φ : Y.toFaceIndex.Hom Y'.toFaceIndex)
    (hφ : φ.Valid) (τ : C(X, X'')) (n : ℕ) :
    (augmentedPush Y Y' A X X'' φ τ n).comp (augmentedHorizDiff Y A X n) =
      (augmentedHorizDiff Y' A X'' n).comp (augmentedPush Y Y' A X X'' φ τ (n + 1)) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedPush_augGen φ hφ,
    augmentedHorizDiff_augGen, augmentedHorizDiff_augGen, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show augmentedPush Y Y' A X X'' φ τ n (if ha : 0 < g.k a then _ else 0) =
    if ha : 0 < g.k a then
      hsign Y' (φ.toFun g.i) g.k a j.val •
        augGen n (hface (pushG φ hφ τ g) a ha j) (pushOr φ hφ g.i x)
    else 0
  split_ifs with ha
  · rw [map_smul, augmentedPush_augGen φ hφ]
    have hs : hsign Y g.i g.k a j.val = hsign Y' (φ.toFun g.i) g.k a j.val := by
      unfold hsign
      rw [topDim_toFun φ hφ]
    rw [hs]
    rfl
  · rw [map_zero]

/-- The same chain seen on an equal member. -/
theorem augGen_transport_member {j j' : I'} (h : j = j') {M : PLCellsData}
    (hM : Function.Injective M.emb) (E : PLEquiv M.emb (Y'.toFaceIndex.obj j').emb)
    (n : ℕ) (k : A →₀ ℕ) (f : augmentedSource (Y'.toFaceIndex.cell j) A k → X'')
    (f' : augmentedSource (Y'.toFaceIndex.cell j') A k → X'')
    (hf : ∀ u v, f (u, v) = f' (cast (congrArg Y'.toFaceIndex.cell h) u, v))
    (c : Continuous f) (c' : Continuous f') (y : OrMod M.carrier) :
    augGen n (⟨j, k, f, c⟩ : AugmentedGen Y' A X'')
        (orLift (transport (plOfEq Y'.toFaceIndex E h) hM (obj_emb_injective Y' _))
          (transport_neg _ _ _) y) =
      augGen n (⟨j', k, f', c'⟩ : AugmentedGen Y' A X'')
        (orLift (transport E hM (obj_emb_injective Y' _)) (transport_neg _ _ _) y) := by
  subst h
  have : f = f' := funext fun z => hf z.1 z.2
  subst this
  rfl

/-- The pushforward commutes with the vertical differential, **provided induced face
orientations exist and are unique** (`FaceOrientationWellPosed`). -/
theorem augmentedPush_diff (hF : FaceOrientationWellPosed)
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ : C(X, X'')) (n : ℕ) :
    (augmentedPush Y Y' A X X'' φ τ n).comp (augmentedDiff Y A X n) =
      (augmentedDiff Y' A X'' n).comp (augmentedPush Y Y' A X X'' φ τ (n + 1)) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
  letI := Fintype.ofFinite (Y'.toFaceIndex.face (φ.toFun g.i))
  letI : Fintype (Y'.toFaceIndex.face (pushG φ hφ τ g).i) := this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedPush_augGen φ hφ,
    augmentedDiff_augGen, augmentedDiff_augGen, map_sum]
  refine Fintype.sum_equiv (φ.stratMap g.i).toEquiv _ _ fun s => ?_
  obtain ⟨h, hincl, _⟩ := hφ.2 g.i s
  have hc : Codim1 Y' (φ.toFun g.i) (φ.stratMap g.i s) ↔ Codim1 Y g.i s := by
    unfold Codim1
    rw [h, topDim_toFun φ hφ, topDim_toFun φ hφ]
  show augmentedPush Y Y' A X X'' φ τ n (if Codim1 Y g.i s then _ else 0) =
    if Codim1 Y' (φ.toFun g.i) (φ.stratMap g.i s) then
      augGen n (vface (pushG φ hφ τ g) (φ.stratMap g.i s))
        (faceOr Y'.toFaceIndex (φ.toFun g.i) (φ.stratMap g.i s) (pushOr φ hφ g.i x))
    else 0
  by_cases h1 : Codim1 Y g.i s
  swap
  · rw [if_neg h1, if_neg (fun h2 => h1 (hc.1 h2)), map_zero]
  rw [if_pos h1, if_pos (hc.2 h1), augmentedPush_augGen φ hφ]
  set E := cellEquiv φ hφ (Y.toFaceIndex.child g.i s) with hE
  set E₀ := plOfEq Y'.toFaceIndex E h with hE₀def
  have hE₀ : ∀ x, φ.cellMap g.i (Y.toFaceIndex.incl g.i s x) =
      Y'.toFaceIndex.incl (φ.toFun g.i) (φ.stratMap g.i s) (E₀.toEquiv x) := by
    intro x
    rw [hE₀def, plOfEq_apply]
    exact hincl x
  have hf := LinearMap.congr_fun (faceOr_pushOr hF φ hφ g.i s h1 h E₀ hE₀) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hf
  erw [hf]
  refine (augGen_transport_member h (obj_emb_injective Y _) E n g.k
    (vface (pushG φ hφ τ g) (φ.stratMap g.i s)).f (pushG φ hφ τ (vface g s)).f
    (fun u v => ?_) (vface (pushG φ hφ τ g) (φ.stratMap g.i s)).cont
    (pushG φ hφ τ (vface g s)).cont (faceOr Y.toFaceIndex g.i s x)).symm
  show τ (g.f ((φ.cellMap g.i).symm
      (Y'.toFaceIndex.incl (φ.toFun g.i) (φ.stratMap g.i s) u), v)) =
    τ (g.f (Y.toFaceIndex.incl g.i s ((φ.cellMap (Y.toFaceIndex.child g.i s)).symm
      (cast (congrArg Y'.toFaceIndex.cell h) u)), v))
  have h2 : (φ.cellMap g.i).symm (Y'.toFaceIndex.incl (φ.toFun g.i) (φ.stratMap g.i s) u) =
      Y.toFaceIndex.incl g.i s ((φ.cellMap (Y.toFaceIndex.child g.i s)).symm
        (cast (congrArg Y'.toFaceIndex.cell h) u)) := by
    rw [Equiv.symm_apply_eq, hincl, Equiv.apply_symm_apply, cast_cast, cast_eq]
  rw [h2]

/-! ### Subspaces and sub-MF-sets -/

theorem augmentedPush_mem_subspace (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (τ : X → X'')
    {T : Set X} {T'' : Set X''} (hT : ∀ x ∈ T, τ x ∈ T'') (n : ℕ)
    (c : augmentedChain Y A X n) (hc : c ∈ augmentedSubspaceChains Y A T n) :
    augmentedPush Y Y' A X X'' φ τ n c ∈ augmentedSubspaceChains Y' A T'' n := by
  refine subspaceChains_le_comap (augmentedPush Y Y' A X X'' φ τ n)
    (augmentedSubspaceChains Y' A T'' n) (fun g x hd hg => ?_) hc
  rw [augGen_of_degree hd]
  unfold augmentedPush
  rw [DirectSum.toModule_lof]
  unfold augmentedPushGen
  split_ifs with hcond
  · refine Submodule.subset_span ⟨_, _, ?_, rfl⟩
    rintro _ ⟨z, rfl⟩
    exact hT _ (hg ⟨_, rfl⟩)
  · exact Submodule.zero_mem _

/-- Pushforward preserves the chains carried by a sub-MF-set with values in a subspace (the
denominator of the relative chains (8.7.23)). -/
theorem augmentedPush_mem_supported {J : Type} {Z : MFSet J}
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ : C(X, X''))
    (ψ : Z.toFaceIndex.Hom Y.toFaceIndex) (hψ : ψ.Valid) {T : Set X} {T'' : Set X''}
    (hT : ∀ x ∈ T, τ x ∈ T'') (n : ℕ) (c : augmentedChain Y A X n)
    (hc : c ∈ augmentedSupported Y Z A X T ψ n) :
    augmentedPush Y Y' A X X'' φ τ n c ∈ augmentedSupported Y' Z A X'' T'' (φ.comp ψ) n := by
  obtain ⟨d, rfl⟩ := hc
  let val : C(T, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let val'' : C(T'', X'') := ⟨Subtype.val, continuous_subtype_val⟩
  let τT : C(T, T'') := ⟨fun x => ⟨τ x.1, hT _ x.2⟩,
    (τ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨augmentedPush Z Z A T T'' (FaceIndex.Hom.id Z.toFaceIndex) τT n d, ?_⟩
  have e1 := LinearMap.congr_fun (augmentedPush_comp (A := A) (FaceIndex.Hom.id Z.toFaceIndex)
    (valid_id Z) (φ.comp ψ) (valid_comp hφ hψ) τT val'' n) d
  have e2 := LinearMap.congr_fun (augmentedPush_comp (A := A) ψ hψ φ hφ val τ n) d
  have h1 : (φ.comp ψ).comp (FaceIndex.Hom.id Z.toFaceIndex) = φ.comp ψ := rfl
  have h2 : val''.comp τT = τ.comp val := rfl
  rw [h1, h2] at e1
  exact (e1.symm.trans e2 :)

end Push

end ImplicitAtlas.Full.EQ.MFChainOps

end
