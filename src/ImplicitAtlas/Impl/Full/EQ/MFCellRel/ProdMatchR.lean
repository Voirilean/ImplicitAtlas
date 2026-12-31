import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdMatch

/-! Pardon, arXiv:1309.2370v6, §7.3 (7.3.6)--(7.3.7): a face step on the right factor followed by
a product step agrees with the product step followed by the face step of the product flow space.
This is the mirror of the left-factor matching. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace NewIdx)
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace (timesRight timesLeft)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-- The new indices of an inclusion, unchanged by an identity summand on the left. -/
def newSumRight {α β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (f : α → β) [Fintype ↥(Set.range f)]
    [Fintype ↥(Set.range (Sum.map (id : γ → γ) f))] :
    NewIdx (Set.range f) ≃ NewIdx (Set.range (Sum.map (id : γ → γ) f)) where
  toFun n := ⟨Sum.inr n.1, mem_newSet.2 (by
    rintro ⟨(a | b), h⟩
    · simp only [Sum.map_inl, reduceCtorEq] at h
    · exact mem_newSet.1 n.2 ⟨b, Sum.inr.inj h⟩)⟩
  invFun m :=
    match m with
    | ⟨Sum.inr b, h⟩ => ⟨b, mem_newSet.2 (by
        rintro ⟨a, ha⟩
        exact mem_newSet.1 h ⟨Sum.inr a, congrArg Sum.inr ha⟩)⟩
    | ⟨Sum.inl c, h⟩ =>
        ((mem_newSet (S := Set.range (Sum.map (id : γ → γ) f))).1 h ⟨Sum.inl c, rfl⟩).elim
  left_inv n := rfl
  right_inv m := by
    obtain ⟨c | b, h⟩ := m
    · exact ((mem_newSet (S := Set.range (Sum.map (id : γ → γ) f))).1 h ⟨Sum.inl c, rfl⟩).elim
    · rfl

/-- Images of a product index set, when the two inclusions of the right factor are compatible. -/
theorem productIndex_map_right_heq {α β β' γ γ' : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq β'] (fa : β ↪ β') (j : α ⊕ β' → γ) (hj : Function.Injective j)
    (j' : α ⊕ β → γ') (hj' : Function.Injective j') (fa'' : γ' → γ) (hf : Function.Injective fa'')
    (h : ∀ z, j (Sum.map id fa z) = fa'' (j' z)) (I : Finset α) (J : Finset β) :
    (VA.productIndex I (J.map fa)).map ⟨j, hj⟩ =
      ((VA.productIndex I J).map ⟨j', hj'⟩).map ⟨fa'', hf⟩ := by
  classical
  ext w
  simp only [VA.productIndex, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨j' (Sum.inl a), ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, rfl⟩, (h (Sum.inl a)).symm⟩
    · obtain ⟨b0, hb0, rfl⟩ := hb
      exact ⟨j' (Sum.inr b0), ⟨Sum.inr b0, Or.inr ⟨b0, hb0, rfl⟩, rfl⟩, (h (Sum.inr b0)).symm⟩
  · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
    rcases hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩, h (Sum.inl a)⟩
    · exact ⟨Sum.inr (fa b), Or.inr ⟨fa b, ⟨b, hb, rfl⟩, rfl⟩, h (Sum.inr b)⟩

theorem productIndex_map_right_heq' {α β β' γ γ' : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq β'] (fa : β ↪ β') (j : α ⊕ β' → γ) (hj : Function.Injective j)
    (j' : α ⊕ β → γ') (hj' : Function.Injective j') (fa'' : γ' → γ) (hf : Function.Injective fa'')
    {γ₂ : Type} (j₂ : α ⊕ β' → γ₂) (hj₂ : Function.Injective j₂) (hγ : γ₂ = γ)
    (hj2 : ∀ x, HEq (j₂ x) (j x))
    (h : ∀ z, j (Sum.map id fa z) = fa'' (j' z)) (I : Finset α) (J : Finset β) :
    HEq (((VA.productIndex I J).map ⟨j', hj'⟩).map ⟨fa'', hf⟩)
      ((VA.productIndex I (J.map fa)).map ⟨j₂, hj₂⟩) := by
  subst hγ
  have e : j₂ = j := funext fun x => eq_of_heq (hj2 x)
  subst e
  exact heq_of_eq (productIndex_map_right_heq fa j₂ hj j' hj' fa'' hf h I J).symm

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-! ### A face of the right factor -/

section Right
variable {T X Y Y' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (d : FA.ProdDatum T X Y) (e : FA.FaceDatum Y Y') (d' : FA.ProdDatum T' X Y')
  (e' : FA.FaceDatum T T') (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
  (x x' : (Dg c).X.Strata X) (h : x ≤ x') (y y' : (Dg c).X.Strata Y') (k : y ≤ y')
  (I1 J1 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X x')) (hIJ1 : I1 ≤ J1)
  (I2 J2 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index Y' y')) (hIJ2 : I2 ≤ J2)

/-- Face of the right factor, then the product. -/
noncomputable abbrev lpathR :=
  (timesLeft (A1 := implicitAtlasIndex (Dg c) c.subAtlas.index X)
    (kap c e y y' k I2 J2 hIJ2)
    (VA.supp (closedA c.geom X h) I1 J1 (VA.fullSupport _))ᶜ
    (obsSpace (closedA c.geom X h).lab) (c.Y.mf T') (c.Y.mf T) (mu c e').1 (mu c e').2).comp
  (kapP c d x x' h (FA.faceStratum (W := (Dg c).X) e y) (FA.faceStratum (W := (Dg c).X) e y')
    (faceStratum_mono (Dg c).X e k) I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1
    (Finset.map_subset_map.mpr hIJ2))

include h₁ h₂

theorem pr_stratum (a : (Dg c).X.Strata X) (b : (Dg c).X.Strata Y') :
    FA.prodStratum (Dg c).X d a (FA.faceStratum (W := (Dg c).X) e b) =
      FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' a b) :=
  ResolutionPullback.Atlas.prodStratum_faceStratum_right (Dg c).X d e d' e' h₁ h₂ a b

theorem pr_idx (z : FA.cornerIndex (Dg c) c.subAtlas.index X x' ⊕
    FA.cornerIndex (Dg c) c.subAtlas.index Y' y') :
    HEq (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
        (Sum.map id (FA.faceIdx c.subAtlas.index e y') z))
      (FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' z)) :=
  FM.rightIdx (A := c.subAtlas) d e d' e' h₁ h₂ x' y' z

/-- The indices of the two targets. -/
def prE : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y')) ≃
    FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')) :=
  Equiv.cast (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T)
    (pr_stratum c d e d' e' h₁ h₂ x' y'))

theorem prE_heq (w) : HEq w (prE c d e d' e' h₁ h₂ x' y' w) :=
  (cast_heq _ _).symm

omit h₁ h₂ in
theorem prInj' : Function.Injective
    (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')) :=
  CellSteps.prodIdx_injective (c.productInput d) (le_refl _) (le_refl _)

/-- The matching of the new atomic indices of the two composites. -/
def prSigma :
    NewIdx (Set.range (FA.faceIdx c.subAtlas.index e y')) ⊕
        NewIdx (Set.range (FA.prodIdx c.subAtlas.index d x'
          (FA.faceStratum (W := (Dg c).X) e y'))) ≃
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d' x' y')) ⊕
        NewIdx (Set.range (FA.faceIdx c.subAtlas.index e'
          (FA.prodStratum (Dg c).X d' x' y'))) :=
  (Equiv.sumCongr (newSumRight (γ := FA.cornerIndex (Dg c) c.subAtlas.index X x')
    (FA.faceIdx c.subAtlas.index e y')) (Equiv.refl _)).trans
    (sigmaNew (Sum.map id (FA.faceIdx c.subAtlas.index e y'))
      (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'))
      (FA.prodIdx c.subAtlas.index d' x' y')
      (FA.faceIdx c.subAtlas.index e' (FA.prodStratum (Dg c).X d' x' y'))
      (prInj' c d e x' y') (faceIdx_injective c.geom e' _) (prE c d e d' e' h₁ h₂ x' y')
      (fun z => eq_of_heq ((prE_heq c d e d' e' h₁ h₂ x' y' _).symm.trans
        (pr_idx c d e d' e' h₁ h₂ x' y' z))))

/-- The new indices of the face-first composite, in the target. -/
def prAmbL : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e y')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d x'
        (FA.faceStratum (W := (Dg c).X) e y'))) →
    FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y')) :=
  Sum.elim (fun m => FA.prodIdx c.subAtlas.index d x' _ (Sum.inr m.1)) (fun m => m.1)

theorem prAmbL_eq (m) :
    prAmbL c d e x' y' m =
      amb (Sum.map id (FA.faceIdx c.subAtlas.index e y'))
        (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'))
        (Sum.map (newSumRight (γ := FA.cornerIndex (Dg c) c.subAtlas.index X x')
          (FA.faceIdx c.subAtlas.index e y')) id m) := by
  rcases m with m | m <;> rfl

theorem pr_amb (m) :
    plAmbR c d' e' x' y' (prSigma c d e d' e' h₁ h₂ x' y' m) =
      prE c d e d' e' h₁ h₂ x' y' (prAmbL c d e x' y' m) := by
  rw [prAmbL_eq c d e d' e' h₁ h₂ x' y']
  unfold plAmbR prSigma
  rw [Equiv.trans_apply]
  exact amb_sigmaNew _ _ _ _ _ _ _ _ _

theorem pr_amb_heq (m) :
    HEq (prAmbL c d e x' y' m) (plAmbR c d' e' x' y' (prSigma c d e d' e' h₁ h₂ x' y' m)) := by
  rw [pr_amb c d e d' e' h₁ h₂ x' y']
  exact prE_heq c d e d' e' h₁ h₂ x' y' _

theorem pr_cases
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y')))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')))
    (hw : HEq w w') :
    (∃ z, w = FA.prodIdx c.subAtlas.index d x' _
          (Sum.map id (FA.faceIdx c.subAtlas.index e y') z) ∧
        w' = FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' z)) ∨
      (∃ m, w = prAmbL c d e x' y' m ∧
        w' = plAmbR c d' e' x' y' (prSigma c d e d' e' h₁ h₂ x' y' m)) := by
  by_cases hz : w ∈ Set.range (fun z => FA.prodIdx c.subAtlas.index d x'
      (FA.faceStratum (W := (Dg c).X) e y') (Sum.map id (FA.faceIdx c.subAtlas.index e y') z))
  · obtain ⟨z, rfl⟩ := hz
    exact Or.inl ⟨z, rfl, eq_of_heq (hw.symm.trans (pr_idx c d e d' e' h₁ h₂ x' y' z))⟩
  · obtain ⟨m0, hm0⟩ : w ∈ Set.range (amb (Sum.map id (FA.faceIdx c.subAtlas.index e y'))
        (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'))) :=
      (mem_range_amb _ (prInj' c d e x' y')).2 hz
    have hm : ∃ m, prAmbL c d e x' y' m = w := by
      refine ⟨Sum.map (newSumRight (γ := FA.cornerIndex (Dg c) c.subAtlas.index X x')
        (FA.faceIdx c.subAtlas.index e y')).symm id m0, ?_⟩
      rw [prAmbL_eq c d e d' e' h₁ h₂ x' y']
      refine Eq.trans ?_ hm0
      rcases m0 with a | b
      · simp only [Sum.map_inl, Equiv.apply_symm_apply]
      · rfl
    obtain ⟨m, rfl⟩ := hm
    exact Or.inr ⟨m, rfl, eq_of_heq (hw.symm.trans (pr_amb_heq c d e d' e' h₁ h₂ x' y' m))⟩

/-! #### Seeds and labels -/

omit h₁ h₂ in
theorem pr_seedL (m) :
    (lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m =
      seedS c T (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y'))
        (prAmbL c d e x' y' m) := by
  rcases m with m | m
  · change Seed.ofVector R
        (chainProdIdx (Dg c) c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (toLex (Sum.inr (chainIdx (Dg c) c.subAtlas.index m.1))))
      (FA.labelAt (c.subAtlas.atlas Y (FA.faceStratum (W := (Dg c).X) e y')).atlas.lab m.1)
      (c.geom.seedAt Y (FA.faceStratum (W := (Dg c).X) e y') m.1) = _
    exact ofVector_congr (chainProd_chainIdx_inr c.subAtlas d m.1)
      ((ProdNatural.rightSeeds c.geom d x' _).2.1 m.1).symm
      ((ProdNatural.rightSeeds c.geom d x' _).2.2 m.1).symm
  · rfl

theorem pr_seed (m) :
    (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed
        (prSigma c d e d' e' h₁ h₂ x' y' m) =
      (lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m := by
  rw [pr_seedL, pl_seedR]
  exact (seedS_congr c T (pr_stratum c d e d' e' h₁ h₂ x' y') _ _
    (pr_amb_heq c d e d' e' h₁ h₂ x' y' m)).symm

omit h₁ h₂ in
/-- The labels of the new indices of the face-first composite. -/
def prLabL : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e y')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d x'
        (FA.faceStratum (W := (Dg c).X) e y'))) → FA.IndexLabel :=
  Sum.elim
    (fun m => FA.labelAt
      (c.subAtlas.atlas Y (FA.faceStratum (W := (Dg c).X) e y')).atlas.lab m.1)
    (fun m => FA.labelAt (c.subAtlas.atlas T
      (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y'))).atlas.lab m.1)

omit h₁ h₂ in
theorem prLabL_eq (m) :
    prLabL c d e x' y' m = FA.labelAt (c.subAtlas.atlas T
      (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y'))).atlas.lab
      (prAmbL c d e x' y' m) := by
  rcases m with m | m
  · exact ((ProdNatural.rightSeeds c.geom d x' _).2.1 m.1).symm
  · rfl

theorem pr_label (m) :
    prLabL c d e x' y' m = plLabR c d' e' x' y' (prSigma c d e d' e' h₁ h₂ x' y' m) :=
  (prLabL_eq c d e x' y' m).trans ((lab_congr c T (pr_stratum c d e d' e' h₁ h₂ x' y') _ _
    (pr_amb_heq c d e d' e' h₁ h₂ x' y' m)).trans (plLabR_eq c d' e' x' y' _).symm)

omit h₁ h₂ in
theorem pr_seedL_obs (m) :
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V =
      GA.E (FA.CycleProduct.unitLabels (prLabL c d e x' y' m)) (Finset.univ : Finset Unit) := by
  rcases m with m | m <;> rfl

/-! #### Obstruction coordinates -/

omit h₁ h₂

theorem pr_obsL_inl
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (a : FA.cornerIndex (Dg c) c.subAtlas.index X x') :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (Sum.inl a), Finset.mem_univ _⟩)
      (x0.1 ⟨a, Finset.mem_univ _⟩) :=
  pstep_obs_inl (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
    I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
    (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
    (fun _ => rfl) _ _ _

theorem pr_obsL_inr
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (b : FA.cornerIndex (Dg c) c.subAtlas.index Y' y') :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (Sum.inr (FA.faceIdx c.subAtlas.index e y' b)), Finset.mem_univ _⟩)
      (x0.2 ⟨b, Finset.mem_univ _⟩) := by
  refine (pstep_obs_inr (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
    I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
    (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
    (fun _ => rfl) _ _ _).trans ?_
  exact fstep_obs_old c.geom e k (c.Y.mf Y') (c.Y.mf Y) (mu c e).1 (mu c e).2 I2 J2 hIJ2 _
    (faceIdx_injective c.geom e y') (fun _ => rfl) x0.2 (fun m => v (Sum.inl m)) b

theorem pr_obsL_new
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e y')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d x'
        (FA.faceStratum (W := (Dg c).X) e y'))))
    (f : GA.E (FA.CycleProduct.unitLabels (prLabL c d e x' y' m)) (Finset.univ : Finset Unit))
    (hf : HEq (v m) f) :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨prAmbL c d e x' y' m, Finset.mem_univ _⟩)
      (f ⟨(), Finset.mem_univ _⟩) := by
  rcases m with m | m
  · have e0 := eq_of_heq hf
    subst e0
    refine (pstep_obs_inr (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
      I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
      (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
      (fun _ => rfl) _ _ _).trans ?_
    exact fstep_obs_new c.geom e k (c.Y.mf Y') (c.Y.mf Y) (mu c e).1 (mu c e).2 I2 J2 hIJ2 _
      (faceIdx_injective c.geom e y') (fun _ => rfl) x0.2 (fun m => v (Sum.inl m)) m
  · have e0 := eq_of_heq hf
    subst e0
    exact pstep_obs_new (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
      I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
      (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
      (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

include h₁ h₂

theorem pr_new
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (prSigma c d e d' e' h₁ h₂ x' y' m)) (v m))
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e y')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d x'
        (FA.faceStratum (W := (Dg c).X) e y')))) :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨prAmbL c d e x' y' m, Finset.mem_univ _⟩)
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
        ⟨plAmbR c d' e' x' y' (prSigma c d e d' e' h₁ h₂ x' y' m), Finset.mem_univ _⟩) := by
  refine (pr_obsL_new c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v m
    (cast (pr_seedL_obs c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 m) (v m))
    (cast_heq _ _).symm).trans
    ((unit_heq (pr_label c d e d' e' h₁ h₂ x' y' m) ?_).trans
    (pl_obsR_new c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v'
      (prSigma c d e d' e' h₁ h₂ x' y' m)
      (cast (pl_seedR_obs c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 _) (v' _))
      (cast_heq _ _).symm).symm)
  exact (cast_heq _ _).trans ((hv m).symm.trans (cast_heq _ _).symm)

theorem pr_old
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (z : FA.cornerIndex (Dg c) c.subAtlas.index X x' ⊕
      FA.cornerIndex (Dg c) c.subAtlas.index Y' y') :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (Sum.map id (FA.faceIdx c.subAtlas.index e y') z), Finset.mem_univ _⟩)
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
        ⟨FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' z),
          Finset.mem_univ _⟩) := by
  refine HEq.trans ?_
    (pl_obsR_old c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v' _).symm
  rcases z with a | b
  · refine (pr_obsL_inl c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v a).trans ?_
    exact (pstep_obs_inl (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) x0
      (fun m => v' (Sum.inl m)) a).symm
  · refine (pr_obsL_inr c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v b).trans ?_
    exact (pstep_obs_inr (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) x0
      (fun m => v' (Sum.inl m)) b).symm

theorem pr_val
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (prSigma c d e d' e' h₁ h₂ x' y' m)) (v m))
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d x' (FA.faceStratum (W := (Dg c).X) e y')))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')))
    (hw : HEq w w') :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨w, Finset.mem_univ _⟩)
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
        ⟨w', Finset.mem_univ _⟩) :=
  glue_heq (pr_cases c d e d' e' h₁ h₂ x' y' w w' hw)
    (fun w => (lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
      ⟨w, Finset.mem_univ _⟩)
    (fun w' => (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
      ⟨w', Finset.mem_univ _⟩)
    (fun z => pr_old c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v v' z)
    (fun m => pr_new c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v v' hv m)

theorem pr_obs
    (x0 : (obsSpace (closedA c.geom X h).lab).V × (obsSpace (closedA c.geom Y' k).lab).V)
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (prSigma c d e d' e' h₁ h₂ x' y' m)) (v m)) :
    HEq ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v'))
      ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)) :=
  (obsvec_heq c T
    (prodStratum_mono (Dg c).X d h (faceStratum_mono (Dg c).X e k))
    (faceStratum_mono (Dg c).X e' (prodStratum_mono (Dg c).X d' h k))
    (pr_stratum c d e d' e' h₁ h₂ x' y')
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v))
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v'))
    (pr_val c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v v' hv)).symm

/-! #### Vectors, times and chart points -/

omit h₁ h₂

theorem pr_vecL
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V) :
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.1 =
      (lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv
        ((z.1.val.1, z.2.val.1), v) := by
  refine (pstep_g_vec (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
    I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
    (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
    (fun _ => rfl) _ _).trans ?_
  exact congrArg (fun a => (kapP c d x x' h (FA.faceStratum (W := (Dg c).X) e y)
      (FA.faceStratum (W := (Dg c).X) e y') (faceStratum_mono (Dg c).X e k) I1 J1
      (I2.map (jj c e y')) (J2.map (jj c e y'))
      hIJ1 (Finset.map_subset_map.mpr hIJ2)).obsEquiv ((z.1.val.1, a), fun m => v (Sum.inr m)))
    (fstep_g_vec c.geom e k (c.Y.mf Y') (c.Y.mf Y) (mu c e).1 (mu c e).2 I2 J2 hIJ2 _
      (faceIdx_injective c.geom e y') (fun _ => rfl) z.2 (fun m => v (Sum.inl m)))

theorem pr_timeL_inl
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (a : FA.cornerIndex (Dg c) c.subAtlas.index X x') :
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (Sum.inl a)) = z.1.val.2.1 a :=
  pstep_g_time_inl (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
    I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
    (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
    (fun _ => rfl) _ _ _

theorem pr_timeL_inr
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (b : FA.cornerIndex (Dg c) c.subAtlas.index Y' y') :
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (Sum.inr (FA.faceIdx c.subAtlas.index e y' b))) = z.2.val.2.1 b := by
  refine (pstep_g_time_inr (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
    I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
    (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
    (fun _ => rfl) _ _ _).trans ?_
  exact fstep_g_time_old c.geom e k (c.Y.mf Y') (c.Y.mf Y) (mu c e).1 (mu c e).2 I2 J2 hIJ2 _
    (faceIdx_injective c.geom e y') (fun _ => rfl) z.2 (fun m => v (Sum.inl m)) b

theorem pr_timeL_new
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (m) :
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (prAmbL c d e x' y' m) = 0 := by
  rcases m with m | m
  · refine (pstep_g_time_inr (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
      I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
      (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
      (fun _ => rfl) _ _ _).trans ?_
    exact fstep_g_time_new c.geom e k (c.Y.mf Y') (c.Y.mf Y) (mu c e).1 (mu c e).2 I2 J2 hIJ2 _
      (faceIdx_injective c.geom e y') (fun _ => rfl) z.2 (fun m => v (Sum.inl m)) m
  · exact pstep_g_time_new (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
      I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
      (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
      (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

include h₁ h₂

theorem pr_time_old
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (u : FA.cornerIndex (Dg c) c.subAtlas.index X x' ⊕
      FA.cornerIndex (Dg c) c.subAtlas.index Y' y') :
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y')
          (Sum.map id (FA.faceIdx c.subAtlas.index e y') u)) =
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v')).val.2.1
        (FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' u)) := by
  refine Eq.trans ?_ (pl_timeR_old c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v' _).symm
  rcases u with a | b
  · refine (pr_timeL_inl c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v a).trans ?_
    exact (pstep_g_time_inl (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
      (fun m => v' (Sum.inl m)) a).symm
  · refine (pr_timeL_inr c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v b).trans ?_
    exact (pstep_g_time_inr (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
      (fun m => v' (Sum.inl m)) b).symm

theorem pr_chart
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V) :
    HEq ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.2.val
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v')).val.2.2.val := by
  refine (pstep_g_chart (c.productInput d) h (faceStratum_mono (Dg c).X e k) (c.Y.mf T)
    I1 J1 (I2.map (jj c e y')) (J2.map (jj c e y')) hIJ1 (Finset.map_subset_map.mpr hIJ2) _
    (CellSteps.prodIdx_injective (c.productInput d) h (faceStratum_mono (Dg c).X e k))
    (fun _ => rfl) _ _).trans ?_
  refine (ProdNatural.prod_congr c.geom d rfl
    (show J2.map (jj c e y') = J2.image (FA.faceIdx c.subAtlas.index e y') by
      rw [Finset.map_eq_image]; congr) HEq.rfl
    (fstep_g_chart c.geom e k (c.Y.mf Y') (c.Y.mf Y) (mu c e).1 (mu c e).2 I2 J2 hIJ2 _
      (faceIdx_injective c.geom e y') (fun _ => rfl) z.2 (fun m => v (Sum.inl m)))).trans ?_
  refine (c.geom.ident.prod_face_right d e d' e' h₁ h₂ x' y' J1 J2
    (z.1.val.2.2.val, z.2.val.2.2.val)).trans ?_
  refine HEq.symm ?_
  refine (fstep_g_chart c.geom e' (prodStratum_mono (Dg c).X d' h k) (c.Y.mf T') (c.Y.mf T)
    (mu c e').1 (mu c e').2 _ _ (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) _
    (faceIdx_injective c.geom e' _) (fun _ => rfl) _ _).trans ?_
  refine FaceExtendGeom.face_congr R c.geom e' _ (show
    (VA.productIndex J1 J2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
        CellSteps.prodIdx_injective (c.productInput d') h k⟩ =
      (J1.disjSum J2).image (FA.prodIdx c.subAtlas.index d' x' y') by
    rw [Finset.map_eq_image]
    refine congrArg₂ Finset.image rfl ?_
    ext u
    rcases u with a | b <;> simp [VA.productIndex]) _ _ ?_
  exact pstep_g_chart (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
    (fun m => v' (Sum.inl m))

theorem pr_finset (I : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X x'))
    (K : Finset (FA.cornerIndex (Dg c) c.subAtlas.index Y' y')) :
    HEq (((VA.productIndex I K).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
          CellSteps.prodIdx_injective (c.productInput d') h k⟩).map
        (jj c e' (FA.prodStratum (Dg c).X d' x' y')))
      ((VA.productIndex I (K.map (jj c e y'))).map
        ⟨FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y'),
          CellSteps.prodIdx_injective (c.productInput d) h
            (faceStratum_mono (Dg c).X e k)⟩) :=
  productIndex_map_right_heq' (jj c e y')
    (fun u => prE c d e d' e' h₁ h₂ x' y'
      (FA.prodIdx c.subAtlas.index d x' (FA.faceStratum (W := (Dg c).X) e y') u))
    ((prE c d e d' e' h₁ h₂ x' y').injective.comp (prInj' c d e x' y'))
    (FA.prodIdx c.subAtlas.index d' x' y')
    (CellSteps.prodIdx_injective (c.productInput d') h k)
    (FA.faceIdx c.subAtlas.index e' (FA.prodStratum (Dg c).X d' x' y'))
    (faceIdx_injective c.geom e' _) _ _
    (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (pr_stratum c d e d' e' h₁ h₂ x' y'))
    (fun u => prE_heq c d e d' e' h₁ h₂ x' y' _)
    (fun u => eq_of_heq ((prE_heq c d e d' e' h₁ h₂ x' y' _).symm.trans
      (pr_idx c d e d' e' h₁ h₂ x' y' u)))
    I K

theorem pr_g
    (z : ↥(VA.deform (closedA c.geom X h) I1 J1) × ↥(VA.deform (closedA c.geom Y' k) I2 J2))
    (v : (m : _) → ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (prSigma c d e d' e' h₁ h₂ x' y' m)) (v m)) :
    HEq ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v'))
      ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)) :=
  (deform_heq c.geom T _ _ (pr_stratum c d e d' e' h₁ h₂ x y)
    (pr_stratum c d e d' e' h₁ h₂ x' y')
    (pr_finset c d e d' e' h₁ h₂ x x' h y y' k I1 I2 |>.symm)
    (pr_finset c d e d' e' h₁ h₂ x x' h y y' k J1 J2 |>.symm)
    ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v))
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v'))
    (fun w w' hw =>
      (heq_of_eq (congrFun
        (pr_vecL c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v) _)).trans
        ((pr_val c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2
          (z.1.val.1, z.2.val.1) v v' hv w w' hw).trans
          (heq_of_eq (congrFun
            (pl_vecR c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v') _)).symm))
    (fun w w' hw => eq_of_heq (glue_heq (pr_cases c d e d' e' h₁ h₂ x' y' w w' hw)
      (fun w => ((lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1 w)
      (fun w' => ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v')).val.2.1 w')
      (fun u => heq_of_eq (pr_time_old c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2
        z v v' u))
      (fun m => heq_of_eq ((pr_timeL_new c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2
        z v m).trans (pl_timeR_new c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v'
          (prSigma c d e d' e' h₁ h₂ x' y' m)).symm))))
    (pr_chart c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v v')).symm

theorem pr_hmatching :
    HMatching (lpathR c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2)
      (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2)
      (prSigma c d e d' e' h₁ h₂ x' y') := by
  refine ⟨?_, ?_, pr_seed c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2,
    fun z v v' hv => pr_g c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v v' hv,
    fun z v v' hv => pr_obs c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v v' hv⟩
  · rfl
  · refine Function.Embedding.ext fun a => ?_
    obtain ⟨a | b, rfl⟩ := toLex.surjective a <;> rfl

end Right

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
