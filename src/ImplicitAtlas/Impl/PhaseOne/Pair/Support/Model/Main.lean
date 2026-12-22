import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Sets
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Cone

/-!
# The cut arrow and the restriction maps of the two-chart cone

Pardon §2.3.5 (p. 24), (2.3.12).  For a compact `K ⊆ X` the arrow `arrowK A K` is the signed
matrix of (2.3.12) between the relative chain complexes cut to the support over `K`
(`setOne`, `setZero` on the left, `setLeft`, `setMid`, `setRight` on the right).  It is the same
matrix as `twoArrow`, with each entry the map induced by the same continuous map between the
larger pairs `(Y, B ∪ Sᶜ)`; the central term keeps the full interval, the cut only concerns the
obstruction-chart point of the overlap.

## Proved here

* `cut_square`: the global arrow and the cut arrow are related by the quotient maps
  `cutSource A K`, `cutTarget A K` of the specification: `pairArrow ≫ cutTarget = cutSource ≫ arrowReg`;
* `res_square`: for `L ⊆ K` the cut arrows are related by the identity maps between the cut pairs;
* functoriality of these restriction maps;
* degreewise surjectivity of the restriction maps.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne.PairModel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- The cut source: the two endpoint fibres of (2.3.12), cut to the support over `K`. -/
abbrev srcK (K : KSet X) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  biprod (relativeChains (setOne A K)) (relativeChains (setZero A K))

/-- The cut target: the three terms on the right of (2.3.12), cut to the support over `K`. -/
abbrev tgtK (K : KSet X) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  biprod (relativeChains (setLeft A K))
    (biprod (relativeChains (setMid A K)) (relativeChains (setRight A K)))

/-- The signed matrix of (2.3.12) between the cut complexes. -/
def arrowK (K : KSet X) : srcK A K ⟶ tgtK A K :=
  biprod.desc
    (biprod.lift (relativeMap _ _ (pairU A) (mapsTo_pairU A K))
      (biprod.lift (-(relativeMap _ _ (atOne (pairCoord A false) (pairCoord A true))
        (mapsTo_atOne A K))) 0))
    (biprod.lift 0
      (biprod.lift (relativeMap _ _ (atZero (pairCoord A false) (pairCoord A true))
        (mapsTo_atZero A K))
        (-(relativeMap _ _ (pairV A) (mapsTo_pairV A K)))))

/-- The cut arrow in the common cochain grading. -/
abbrev arrowReg (K : KSet X) :
    (chainRegrade (pairShift A)).obj (srcK A K) ⟶ (chainRegrade (pairShift A)).obj (tgtK A K) :=
  (chainRegrade (pairShift A)).map (arrowK A K)

theorem cut_square_chain (K : KSet X) :
    twoArrow (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A) (pairU A) (pairV A)
        (pairHU A) (pairHV A) ≫
      biprod.map (cut (baseLeft A) (suppLeft A K))
        (biprod.map (cut (baseMid A) (suppMid A K)) (cut (baseRight A) (suppRight A K))) =
    biprod.map (cut (baseOne A) (suppOne A K)) (cut (baseZero A) (suppZero A K)) ≫
      arrowK A K := by
  unfold twoArrow arrowK oneOuter zeroOuter obsLeg
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
      exact relativeMap_cut_comm _ _ _ _ _ _ _
    · apply biprod.hom_ext
      · simp
        exact relativeMap_cut_comm _ _ _ _ _ _ _
      · simp
  · apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext
      · simp
        exact relativeMap_cut_comm _ _ _ _ _ _ _
      · simp
        exact relativeMap_cut_comm _ _ _ _ _ _ _

/-- The global arrow is carried to the cut arrow by the quotients `cutSource`, `cutTarget`. -/
theorem cut_square (K : KSet X) :
    pairArrow A ≫ cutTarget A K = cutSource A K ≫ arrowReg A K := by
  rw [cutSource_eq, cutTarget_eq]
  have := congrArg (chainRegrade (pairShift A)).map (cut_square_chain A K)
  simpa only [Functor.map_comp] using this

/-! ### Restriction maps -/

/-- Identity map between the cut sources for `L ⊆ K`. -/
def srcRes {K L : KSet X} (h : L.val ⊆ K.val) : srcK A K ⟶ srcK A L :=
  biprod.map (relativeMap _ _ (ContinuousMap.id _) (fun _ hx => setOne_mono A h hx))
    (relativeMap _ _ (ContinuousMap.id _) (fun _ hx => setZero_mono A h hx))

/-- Identity map between the cut targets for `L ⊆ K`. -/
def tgtRes {K L : KSet X} (h : L.val ⊆ K.val) : tgtK A K ⟶ tgtK A L :=
  biprod.map (relativeMap _ _ (ContinuousMap.id _) (fun _ hx => setLeft_mono A h hx))
    (biprod.map (relativeMap _ _ (ContinuousMap.id _) (fun _ hx => setMid_mono A h hx))
      (relativeMap _ _ (ContinuousMap.id _) (fun _ hx => setRight_mono A h hx)))

theorem res_square_chain {K L : KSet X} (h : L.val ⊆ K.val) :
    arrowK A K ≫ tgtRes A h = srcRes A h ≫ arrowK A L := by
  unfold arrowK srcRes tgtRes
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
      exact relativeMap_id_comm _ _ _ _ _ _ _ _ _
    · apply biprod.hom_ext
      · simp
        exact relativeMap_id_comm _ _ _ _ _ _ _ _ _
      · simp
  · apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext
      · simp
        exact relativeMap_id_comm _ _ _ _ _ _ _ _ _
      · simp
        exact relativeMap_id_comm _ _ _ _ _ _ _ _ _

theorem srcRes_refl (K : KSet X) : srcRes A (Set.Subset.refl K.val) = 𝟙 _ := by
  unfold srcRes
  rw [relativeMap_id, relativeMap_id]
  apply biprod.hom_ext <;> simp

theorem tgtRes_refl (K : KSet X) : tgtRes A (Set.Subset.refl K.val) = 𝟙 _ := by
  unfold tgtRes
  rw [relativeMap_id, relativeMap_id, relativeMap_id]
  apply biprod.hom_ext
  · simp
  · apply biprod.hom_ext <;> simp

theorem srcRes_comp {K L M : KSet X} (h : L.val ⊆ K.val) (g : M.val ⊆ L.val) :
    srcRes A h ≫ srcRes A g = srcRes A (g.trans h) := by
  unfold srcRes
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
      exact (relativeMap_comp _ _ _ _ _ _ _).trans (relativeMap_congr _ _ rfl _ _)
    · simp
  · apply biprod.hom_ext
    · simp
    · simp
      exact (relativeMap_comp _ _ _ _ _ _ _).trans (relativeMap_congr _ _ rfl _ _)

theorem tgtRes_comp {K L M : KSet X} (h : L.val ⊆ K.val) (g : M.val ⊆ L.val) :
    tgtRes A h ≫ tgtRes A g = tgtRes A (g.trans h) := by
  unfold tgtRes
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
      exact (relativeMap_comp _ _ _ _ _ _ _).trans (relativeMap_congr _ _ rfl _ _)
    · apply biprod.hom_ext <;> simp
  · apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext' <;> apply biprod.hom_ext
      · simp
        exact (relativeMap_comp _ _ _ _ _ _ _).trans (relativeMap_congr _ _ rfl _ _)
      · simp
      · simp
      · simp
        exact (relativeMap_comp _ _ _ _ _ _ _).trans (relativeMap_congr _ _ rfl _ _)

/-- The regraded identity map between cut sources. -/
abbrev aReg {K L : KSet X} (h : L.val ⊆ K.val) :
    (chainRegrade (pairShift A)).obj (srcK A K) ⟶ (chainRegrade (pairShift A)).obj (srcK A L) :=
  (chainRegrade (pairShift A)).map (srcRes A h)

/-- The regraded identity map between cut targets. -/
abbrev bReg {K L : KSet X} (h : L.val ⊆ K.val) :
    (chainRegrade (pairShift A)).obj (tgtK A K) ⟶ (chainRegrade (pairShift A)).obj (tgtK A L) :=
  (chainRegrade (pairShift A)).map (tgtRes A h)

theorem aReg_refl (K : KSet X) : aReg A (Set.Subset.refl K.val) = 𝟙 _ := by
  unfold aReg
  rw [srcRes_refl, CategoryTheory.Functor.map_id]

theorem bReg_refl (K : KSet X) : bReg A (Set.Subset.refl K.val) = 𝟙 _ := by
  unfold bReg
  rw [tgtRes_refl, CategoryTheory.Functor.map_id]

theorem res_square {K L : KSet X} (h : L.val ⊆ K.val) :
    arrowReg A K ≫ bReg A h = aReg A h ≫ arrowReg A L := by
  rw [← Functor.map_comp, ← Functor.map_comp, res_square_chain]

theorem aReg_comp {K L M : KSet X} (h : L.val ⊆ K.val) (g : M.val ⊆ L.val) :
    aReg A h ≫ aReg A g = aReg A (g.trans h) := by
  rw [← Functor.map_comp, srcRes_comp]

theorem bReg_comp {K L M : KSet X} (h : L.val ⊆ K.val) (g : M.val ⊆ L.val) :
    bReg A h ≫ bReg A g = bReg A (g.trans h) := by
  rw [← Functor.map_comp, tgtRes_comp]

/-- The restriction map of cones for `L ⊆ K`: it is induced by the identity maps between the cut
pairs, on both summands. -/
def resMap {K L : KSet X} (h : L.val ⊆ K.val) :
    CochainComplex.mappingCone (arrowReg A K) ⟶ CochainComplex.mappingCone (arrowReg A L) :=
  coneMap (arrowReg A K) (arrowReg A L) (aReg A h) (bReg A h) (res_square A h)

theorem resMap_refl (K : KSet X) : resMap A (Set.Subset.refl K.val) = 𝟙 _ := by
  unfold resMap
  rw [coneMap_congr _ _ _ _ _ (𝟙 _) (𝟙 _) (by simp) (aReg_refl A K) (bReg_refl A K)]
  exact coneMap_id _

theorem resMap_comp {K L M : KSet X} (h : L.val ⊆ K.val) (g : M.val ⊆ L.val) :
    resMap A h ≫ resMap A g = resMap A (g.trans h) := by
  have h1 := coneMap_comp (arrowReg A K) (arrowReg A L) (arrowReg A M) (aReg A h) (bReg A h)
    (res_square A h) (aReg A g) (bReg A g) (res_square A g)
    (by rw [← Category.assoc, res_square A h, Category.assoc, res_square A g, Category.assoc])
  unfold resMap
  rw [← h1]
  exact coneMap_congr _ _ _ _ _ _ _ _ (aReg_comp A h g) (bReg_comp A h g)

/-! ### Surjectivity -/

theorem epi_regrade_map_f (m : ℤ) {P Q : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : P ⟶ Q)
    (hf : ∀ n, Epi (f.f n)) (q : ℤ) : Epi (((chainRegrade m).map f).f q) := by
  change Epi ((HomologicalComplex.extendMap f (chainIndex m)).f q)
  by_cases hi : ∃ i, (chainIndex m).f i = q
  · obtain ⟨i, hi⟩ := hi
    rw [HomologicalComplex.extendMap_f f (chainIndex m) hi]
    haveI := hf i
    infer_instance
  · exact (HomologicalComplex.isZero_extend_X Q (chainIndex m) q
      (fun i hi' => hi ⟨i, hi'⟩)).epi _

instance epi_srcRes {K L : KSet X} (h : L.val ⊆ K.val) : Epi (srcRes A h) := by
  unfold srcRes
  infer_instance

instance epi_tgtRes {K L : KSet X} (h : L.val ⊆ K.val) : Epi (tgtRes A h) := by
  unfold tgtRes
  infer_instance

theorem surjective_resMap_f {K L : KSet X} (h : L.val ⊆ K.val) (q : ℤ) :
    Function.Surjective ((resMap A h).f q) := by
  refine surjective_coneMap_f _ _ _ _ _ ?_ ?_ q
  · intro i
    haveI := epi_regrade_map_f (pairShift A) (srcRes A h)
      (fun n => inferInstance) i
    exact (ModuleCat.epi_iff_surjective _).1 this
  · intro i
    haveI := epi_regrade_map_f (pairShift A) (tgtRes A h)
      (fun n => inferInstance) i
    exact (ModuleCat.epi_iff_surjective _).1 this

/-! ### Comparison with the global cone -/

/-- The quotient map from the global cone to the cone of the cut arrow. -/
def phiMap (K : KSet X) : atlasTwoCone A ⟶ CochainComplex.mappingCone (arrowReg A K) :=
  coneMap (pairArrow A) (arrowReg A K) (cutSource A K) (cutTarget A K) (cut_square A K)

instance isIso_phiMap_univ : IsIso (phiMap A univK) := by
  haveI := isIso_cutSource_univ A
  haveI := isIso_cutTarget_univ A
  exact isIso_coneMap _ _ _ _ _

theorem cutSource_comp_aReg (K : KSet X) (h : K.val ⊆ univK.val) :
    cutSource A univK ≫ aReg A h = cutSource A K := by
  rw [cutSource_eq, cutSource_eq]
  unfold aReg srcRes
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
      exact cut_comp_id _ _ _ _
    · simp
  · apply biprod.hom_ext
    · simp
    · simp
      exact cut_comp_id _ _ _ _

theorem cutTarget_comp_bReg (K : KSet X) (h : K.val ⊆ univK.val) :
    cutTarget A univK ≫ bReg A h = cutTarget A K := by
  rw [cutTarget_eq, cutTarget_eq]
  unfold bReg tgtRes
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp
      exact cut_comp_id _ _ _ _
    · apply biprod.hom_ext <;> simp
  · apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext' <;> apply biprod.hom_ext
      · simp
        exact cut_comp_id _ _ _ _
      · simp
      · simp
      · simp
        exact cut_comp_id _ _ _ _

/-- The composite of the quotient to the cone of `univ` and the restriction to `K` is the quotient
to the cone of `K`. -/
theorem phiMap_comp_resMap (K : KSet X) :
    phiMap A univK ≫ resMap A (Set.subset_univ K.val) = phiMap A K := by
  have h1 := coneMap_comp (pairArrow A) (arrowReg A univK) (arrowReg A K)
    (cutSource A univK) (cutTarget A univK) (cut_square A univK)
    (aReg A (Set.subset_univ K.val)) (bReg A (Set.subset_univ K.val))
    (res_square A (Set.subset_univ K.val))
    (by rw [← Category.assoc, cut_square A univK, Category.assoc,
      res_square A (Set.subset_univ K.val), Category.assoc])
  unfold phiMap resMap
  rw [← h1]
  exact coneMap_congr _ _ _ _ _ _ _ _ (cutSource_comp_aReg A K _) (cutTarget_comp_bReg A K _)

/-- The `fst` component of the quotient map is `cutSource`. -/
theorem phiMap_fst (K : KSet X) (q : ℤ) :
    (phiMap A K).f q ≫ (CochainComplex.mappingCone.fst (arrowReg A K)).1.v q (q + 1) rfl =
      (CochainComplex.mappingCone.fst (pairArrow A)).1.v q (q + 1) rfl ≫
        (cutSource A K).f (q + 1) := by
  apply CochainComplex.mappingCone.ext_from (pairArrow A) (q + 1) q rfl
  · simp [phiMap]
  · simp [phiMap]

/-- The `snd` component of the quotient map is `cutTarget`. -/
theorem phiMap_snd (K : KSet X) (q : ℤ) :
    (phiMap A K).f q ≫ (CochainComplex.mappingCone.snd (arrowReg A K)).v q q (add_zero q) =
      (CochainComplex.mappingCone.snd (pairArrow A)).v q q (add_zero q) ≫ (cutTarget A K).f q := by
  apply CochainComplex.mappingCone.ext_from (pairArrow A) (q + 1) q rfl
  · simp [phiMap]
  · simp [phiMap]

/-- Kernel of the quotient map to the cone of `K`: both cut components vanish. -/
theorem phiMap_kernel (K : KSet X) (q : ℤ) (z : (atlasTwoCone A).X q) :
    (phiMap A K).f q z = 0 ↔
      (cutSource A K).f (q + 1)
        ((CochainComplex.mappingCone.fst (pairArrow A)).1.v q (q + 1) rfl z) = 0 ∧
      (cutTarget A K).f q
        ((CochainComplex.mappingCone.snd (pairArrow A)).v q q (add_zero q) z) = 0 := by
  have hf : (CochainComplex.mappingCone.fst (arrowReg A K)).1.v q (q + 1) rfl
      ((phiMap A K).f q z) = (cutSource A K).f (q + 1)
        ((CochainComplex.mappingCone.fst (pairArrow A)).1.v q (q + 1) rfl z) :=
    ConcreteCategory.congr_hom (phiMap_fst A K q) z
  have hs : (CochainComplex.mappingCone.snd (arrowReg A K)).v q q (add_zero q)
      ((phiMap A K).f q z) = (cutTarget A K).f q
        ((CochainComplex.mappingCone.snd (pairArrow A)).v q q (add_zero q) z) :=
    ConcreteCategory.congr_hom (phiMap_snd A K q) z
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← hf, h]
      exact map_zero _
    · rw [← hs, h]
      exact map_zero _
  · rintro ⟨h1, h2⟩
    exact cone_eq_zero_of _ q _ (by rw [hf]; exact h1) (by rw [hs]; exact h2)

end ImplicitAtlas.PhaseOne.PairModel
end
