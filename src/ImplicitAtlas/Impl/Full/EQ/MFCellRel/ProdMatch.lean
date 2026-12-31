import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdAux
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.FaceFace
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.ProdHEq
import ImplicitAtlas.Impl.Full.EQ.MFCellRel.Mor
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.MixedIndex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Chart

/-! Pardon, arXiv:1309.2370v6, §7.3 (7.3.6)--(7.3.7): a face step on the left factor followed by
a product step agrees with the product step followed by the face step of the product flow space.
The new atomic indices of the two composites are matched through the complement of the old ones,
and the composites agree on seeds, obstruction vectors, times and chart points. -/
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

/-! ### Index bookkeeping for a product with a face on one factor -/

/-- The new indices of an inclusion, unchanged by an identity summand. -/
def newSumLeft {α β γ : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (f : α → β) [Fintype ↥(Set.range f)]
    [Fintype ↥(Set.range (Sum.map f (id : γ → γ)))] :
    NewIdx (Set.range f) ≃ NewIdx (Set.range (Sum.map f (id : γ → γ))) where
  toFun n := ⟨Sum.inl n.1, mem_newSet.2 (by
    rintro ⟨(a | b), h⟩
    · exact mem_newSet.1 n.2 ⟨a, Sum.inl.inj h⟩
    · simp only [Sum.map_inr, reduceCtorEq] at h)⟩
  invFun m :=
    match m with
    | ⟨Sum.inl b, h⟩ => ⟨b, mem_newSet.2 (by
        rintro ⟨a, ha⟩
        exact mem_newSet.1 h ⟨Sum.inl a, congrArg Sum.inl ha⟩)⟩
    | ⟨Sum.inr c, h⟩ =>
        ((mem_newSet (S := Set.range (Sum.map f (id : γ → γ)))).1 h ⟨Sum.inr c, rfl⟩).elim
  left_inv n := rfl
  right_inv m := by
    obtain ⟨b | c, h⟩ := m
    · rfl
    · exact ((mem_newSet (S := Set.range (Sum.map f (id : γ → γ)))).1 h ⟨Sum.inr c, rfl⟩).elim

/-- Images of a product index set, when the two inclusions are compatible. -/
theorem productIndex_map_heq {α α' β γ γ' : Type} [DecidableEq α] [DecidableEq α']
    [DecidableEq β] (fa : α ↪ α') (j : α' ⊕ β → γ) (hj : Function.Injective j)
    (j' : α ⊕ β → γ') (hj' : Function.Injective j') (fa'' : γ' → γ) (hf : Function.Injective fa'')
    (h : ∀ z, j (Sum.map fa id z) = fa'' (j' z)) (I : Finset α) (J : Finset β) :
    (VA.productIndex (I.map fa) J).map ⟨j, hj⟩ =
      ((VA.productIndex I J).map ⟨j', hj'⟩).map ⟨fa'', hf⟩ := by
  classical
  ext w
  simp only [VA.productIndex, Finset.mem_map, Finset.mem_union, Finset.mem_image,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨a0, ha0, rfl⟩ := ha
      exact ⟨j' (Sum.inl a0), ⟨Sum.inl a0, Or.inl ⟨a0, ha0, rfl⟩, rfl⟩, (h (Sum.inl a0)).symm⟩
    · exact ⟨j' (Sum.inr b), ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩, rfl⟩, (h (Sum.inr b)).symm⟩
  · rintro ⟨v, ⟨z, hz, rfl⟩, rfl⟩
    rcases hz with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨Sum.inl (fa a), Or.inl ⟨fa a, ⟨a, ha, rfl⟩, rfl⟩, h (Sum.inl a)⟩
    · exact ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩, h (Sum.inr b)⟩

theorem productIndex_map_heq' {α α' β γ γ' : Type} [DecidableEq α] [DecidableEq α']
    [DecidableEq β] (fa : α ↪ α') (j : α' ⊕ β → γ) (hj : Function.Injective j)
    (j' : α ⊕ β → γ') (hj' : Function.Injective j') (fa'' : γ' → γ) (hf : Function.Injective fa'')
    {γ₂ : Type} (j₂ : α' ⊕ β → γ₂) (hj₂ : Function.Injective j₂) (hγ : γ₂ = γ)
    (hj2 : ∀ x, HEq (j₂ x) (j x))
    (h : ∀ z, j (Sum.map fa id z) = fa'' (j' z)) (I : Finset α) (J : Finset β) :
    HEq (((VA.productIndex I J).map ⟨j', hj'⟩).map ⟨fa'', hf⟩)
      ((VA.productIndex (I.map fa) J).map ⟨j₂, hj₂⟩) := by
  subst hγ
  have e : j₂ = j := funext fun x => eq_of_heq (hj2 x)
  subst e
  exact heq_of_eq (productIndex_map_heq fa j₂ hj j' hj' fa'' hf h I J).symm

theorem chainProd_chainIdx_inl {N : ℕ} {P : FA.Generators.{0, 0} (FA.SemiBase.stdSimplex N)}
    {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P} (Ab : FA.CornerAtlas D)
    {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) {sX : D.X.Strata X} {sY : D.X.Strata Y}
    (w : FA.cornerIndex D Ab.index X sX) :
    chainProdIdx D Ab.index d sX sY (toLex (Sum.inl (chainIdx D Ab.index w))) =
      chainIdx D Ab.index (FA.prodIdx Ab.index d sX sY (Sum.inl w)) := by
  have key : ∀ (t t' : FA.FlowTriple P) (h : t = t') (x : Ab.index t)
      (hx : ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t)
      (hx' : ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t'),
      (⟨⟨t, hx⟩, x⟩ : implicitAtlasIndex D Ab.index T) =
        ⟨⟨t', hx'⟩, cast (congrArg Ab.index h) x⟩ := by
    intro t t' h x hx hx'
    subst h
    rfl
  exact key _ _ (w.1.1.triple_ofLeft d).symm w.2 _ _

theorem chainProd_chainIdx_inr {N : ℕ} {P : FA.Generators.{0, 0} (FA.SemiBase.stdSimplex N)}
    {D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P} (Ab : FA.CornerAtlas D)
    {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) {sX : D.X.Strata X} {sY : D.X.Strata Y}
    (w : FA.cornerIndex D Ab.index Y sY) :
    chainProdIdx D Ab.index d sX sY (toLex (Sum.inr (chainIdx D Ab.index w))) =
      chainIdx D Ab.index (FA.prodIdx Ab.index d sX sY (Sum.inr w)) := by
  have key : ∀ (t t' : FA.FlowTriple P) (h : t = t') (x : Ab.index t)
      (hx : ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t)
      (hx' : ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t'),
      (⟨⟨t, hx⟩, x⟩ : implicitAtlasIndex D Ab.index T) =
        ⟨⟨t', hx'⟩, cast (congrArg Ab.index h) x⟩ := by
    intro t t' h x hx hx'
    subst h
    rfl
  exact key _ _ (w.1.1.triple_ofRight d).symm w.2 _ _

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-- The canonical product step used by `relProdStep`. -/
noncomputable abbrev kapP {T X Y : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y) (sX uX : (Dg c).X.Strata X) (hX : sX ≤ uX)
    (sY uY : (Dg c).X.Strata Y) (hY : sY ≤ uY)
    (U₁ V₁ : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X uX))
    (U₂ V₂ : Finset (FA.cornerIndex (Dg c) c.subAtlas.index Y uY)) (h₁ : U₁ ⊆ V₁)
    (h₂ : U₂ ⊆ V₂) :=
  CellSteps.prodStep (c.productInput d) hX hY (c.Y.mf T) U₁ V₁ U₂ V₂ h₁ h₂ _
    (CellSteps.prodIdx_injective (c.productInput d) hX hY) (fun _ => rfl)

/-! ### A face of the left factor -/

section Left
variable {T X Y X' T' : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (d : FA.ProdDatum T X Y) (e : FA.FaceDatum X X') (d' : FA.ProdDatum T' X' Y)
  (e' : FA.FaceDatum T T') (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
  (x x' : (Dg c).X.Strata X') (h : x ≤ x') (y y' : (Dg c).X.Strata Y) (k : y ≤ y')
  (I1 J1 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X' x')) (hIJ1 : I1 ≤ J1)
  (I2 J2 : Finset (FA.cornerIndex (Dg c) c.subAtlas.index Y y')) (hIJ2 : I2 ≤ J2)

/-- Face of the left factor, then the product. -/
noncomputable abbrev lpath :=
  (timesRight (A2 := implicitAtlasIndex (Dg c) c.subAtlas.index Y)
    (kap c e x x' h I1 J1 hIJ1)
    (VA.supp (closedA c.geom Y k) I2 J2 (VA.fullSupport _))ᶜ
    (obsSpace (closedA c.geom Y k).lab) (c.Y.mf T') (c.Y.mf T) (mu c e').1 (mu c e').2).comp
  (kapP c d (FA.faceStratum (W := (Dg c).X) e x) (FA.faceStratum (W := (Dg c).X) e x')
    (faceStratum_mono (Dg c).X e h) y y' k (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2
    (Finset.map_subset_map.mpr hIJ1) hIJ2)

/-- The product, then the face of the product flow space. -/
noncomputable abbrev rpath :=
  (kapP c d' x x' h y y' k I1 J1 I2 J2 hIJ1 hIJ2).comp
  (kap c e' (FA.prodStratum (Dg c).X d' x y) (FA.prodStratum (Dg c).X d' x' y')
    (prodStratum_mono (Dg c).X d' h k)
    ((VA.productIndex I1 I2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
      CellSteps.prodIdx_injective (c.productInput d') h k⟩)
    ((VA.productIndex J1 J2).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
      CellSteps.prodIdx_injective (c.productInput d') h k⟩)
    (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)))

include h₁ h₂

theorem pl_stratum (a : (Dg c).X.Strata X') (b : (Dg c).X.Strata Y) :
    FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e a) b =
      FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' a b) :=
  ResolutionPullback.Atlas.prodStratum_faceStratum_left (Dg c).X d e d' e' h₁ h₂ a b

theorem pl_idx (z : FA.cornerIndex (Dg c) c.subAtlas.index X' x' ⊕
    FA.cornerIndex (Dg c) c.subAtlas.index Y y') :
    HEq (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
        (Sum.map (FA.faceIdx c.subAtlas.index e x') id z))
      (FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' z)) :=
  FM.leftIdx (A := c.subAtlas) d e d' e' h₁ h₂ x' y' z

/-- The indices of the two targets. -/
def plE : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y') ≃
    FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')) :=
  Equiv.cast (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T)
    (pl_stratum c d e d' e' h₁ h₂ x' y'))

theorem plE_heq (w) : HEq w (plE c d e d' e' h₁ h₂ x' y' w) :=
  (cast_heq _ _).symm

omit h₁ h₂ in
theorem prodInj' : Function.Injective
    (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y') :=
  CellSteps.prodIdx_injective (c.productInput d) (le_refl _) (le_refl _)

/-- The matching of the new atomic indices of the two composites. -/
def plSigma :
    NewIdx (Set.range (FA.faceIdx c.subAtlas.index e x')) ⊕
        NewIdx (Set.range (FA.prodIdx c.subAtlas.index d
          (FA.faceStratum (W := (Dg c).X) e x') y')) ≃
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d' x' y')) ⊕
        NewIdx (Set.range (FA.faceIdx c.subAtlas.index e'
          (FA.prodStratum (Dg c).X d' x' y'))) :=
  (Equiv.sumCongr (newSumLeft (γ := FA.cornerIndex (Dg c) c.subAtlas.index Y y')
    (FA.faceIdx c.subAtlas.index e x')) (Equiv.refl _)).trans
    (sigmaNew (Sum.map (FA.faceIdx c.subAtlas.index e x') id)
      (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y')
      (FA.prodIdx c.subAtlas.index d' x' y')
      (FA.faceIdx c.subAtlas.index e' (FA.prodStratum (Dg c).X d' x' y'))
      (prodInj' c d e x' y') (faceIdx_injective c.geom e' _) (plE c d e d' e' h₁ h₂ x' y')
      (fun z => eq_of_heq ((plE_heq c d e d' e' h₁ h₂ x' y' _).symm.trans
        (pl_idx c d e d' e' h₁ h₂ x' y' z))))

/-- The new indices of the face-first composite, in the target. -/
def plAmbL : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e x')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d
        (FA.faceStratum (W := (Dg c).X) e x') y')) →
    FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y') :=
  Sum.elim (fun m => FA.prodIdx c.subAtlas.index d _ y' (Sum.inl m.1)) (fun m => m.1)

/-- The new indices of the product-first composite, in the target. -/
def plAmbR : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d' x' y')) ⊕
      NewIdx (Set.range (FA.faceIdx c.subAtlas.index e'
        (FA.prodStratum (Dg c).X d' x' y'))) →
    FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')) :=
  amb (FA.prodIdx c.subAtlas.index d' x' y')
    (FA.faceIdx c.subAtlas.index e' (FA.prodStratum (Dg c).X d' x' y'))

theorem plAmbL_eq (m) :
    plAmbL c d e x' y' m =
      amb (Sum.map (FA.faceIdx c.subAtlas.index e x') id)
        (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y')
        (Sum.map (newSumLeft (γ := FA.cornerIndex (Dg c) c.subAtlas.index Y y')
          (FA.faceIdx c.subAtlas.index e x')) id m) := by
  rcases m with m | m <;> rfl

theorem pl_amb (m) :
    plAmbR c d' e' x' y' (plSigma c d e d' e' h₁ h₂ x' y' m) =
      plE c d e d' e' h₁ h₂ x' y' (plAmbL c d e x' y' m) := by
  rw [plAmbL_eq c d e d' e' h₁ h₂ x' y']
  unfold plAmbR plSigma
  rw [Equiv.trans_apply]
  exact amb_sigmaNew _ _ _ _ _ _ _ _ _

theorem pl_amb_heq (m) :
    HEq (plAmbL c d e x' y' m) (plAmbR c d' e' x' y' (plSigma c d e d' e' h₁ h₂ x' y' m)) := by
  rw [pl_amb c d e d' e' h₁ h₂ x' y']
  exact plE_heq c d e d' e' h₁ h₂ x' y' _

theorem pl_cases
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y'))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')))
    (hw : HEq w w') :
    (∃ z, w = FA.prodIdx c.subAtlas.index d _ y'
          (Sum.map (FA.faceIdx c.subAtlas.index e x') id z) ∧
        w' = FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' z)) ∨
      (∃ m, w = plAmbL c d e x' y' m ∧
        w' = plAmbR c d' e' x' y' (plSigma c d e d' e' h₁ h₂ x' y' m)) := by
  by_cases hz : w ∈ Set.range (fun z => FA.prodIdx c.subAtlas.index d
      (FA.faceStratum (W := (Dg c).X) e x') y' (Sum.map (FA.faceIdx c.subAtlas.index e x') id z))
  · obtain ⟨z, rfl⟩ := hz
    exact Or.inl ⟨z, rfl, eq_of_heq (hw.symm.trans (pl_idx c d e d' e' h₁ h₂ x' y' z))⟩
  · obtain ⟨m0, hm0⟩ : w ∈ Set.range (amb (Sum.map (FA.faceIdx c.subAtlas.index e x') id)
        (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y')) :=
      (mem_range_amb _ (prodInj' c d e x' y')).2 hz
    have hm : ∃ m, plAmbL c d e x' y' m = w := by
      refine ⟨Sum.map (newSumLeft (γ := FA.cornerIndex (Dg c) c.subAtlas.index Y y')
        (FA.faceIdx c.subAtlas.index e x')).symm id m0, ?_⟩
      rw [plAmbL_eq c d e d' e' h₁ h₂ x' y']
      refine Eq.trans ?_ hm0
      rcases m0 with a | b
      · simp only [Sum.map_inl, Equiv.apply_symm_apply]
      · rfl
    obtain ⟨m, rfl⟩ := hm
    exact Or.inr ⟨m, rfl, eq_of_heq (hw.symm.trans (pl_amb_heq c d e d' e' h₁ h₂ x' y' m))⟩

/-! #### Seeds and labels -/

omit h₁ h₂ in
theorem pl_seedL (m) :
    (lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m =
      seedS c T (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y')
        (plAmbL c d e x' y' m) := by
  rcases m with m | m
  · change Seed.ofVector R
        (chainProdIdx (Dg c) c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (toLex (Sum.inl (chainIdx (Dg c) c.subAtlas.index m.1))))
      (FA.labelAt (c.subAtlas.atlas X (FA.faceStratum (W := (Dg c).X) e x')).atlas.lab m.1)
      (c.geom.seedAt X (FA.faceStratum (W := (Dg c).X) e x') m.1) = _
    exact ofVector_congr (chainProd_chainIdx_inl c.subAtlas d m.1)
      ((ProdNatural.leftSeeds c.geom d _ y').2.1 m.1).symm
      ((ProdNatural.leftSeeds c.geom d _ y').2.2 m.1).symm
  · rfl

omit h₁ h₂ in
theorem pl_seedR (m) :
    (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m =
      seedS c T (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y'))
        (plAmbR c d' e' x' y' m) := by
  rcases m with m | m
  · change Seed.ofVector R (chainFaceIdx (Dg c) c.subAtlas.index e'
        (chainIdx (Dg c) c.subAtlas.index m.1))
      (FA.labelAt (c.subAtlas.atlas T' (FA.prodStratum (Dg c).X d' x' y')).atlas.lab m.1)
      (c.geom.seedAt T' (FA.prodStratum (Dg c).X d' x' y') m.1) = _
    exact ofVector_congr (chainFace_chainIdx c.subAtlas e' m.1)
      (FaceObs.face_label c.geom e' _ m.1).symm (FaceObs.face_seed c.geom e' _ m.1).symm
  · rfl

theorem pl_seed (m) :
    (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed
        (plSigma c d e d' e' h₁ h₂ x' y' m) =
      (lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m := by
  rw [pl_seedL, pl_seedR]
  exact (seedS_congr c T (pl_stratum c d e d' e' h₁ h₂ x' y') _ _
    (pl_amb_heq c d e d' e' h₁ h₂ x' y' m)).symm

omit h₁ h₂ in
/-- The labels of the new indices of the face-first composite. -/
def plLabL : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e x')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d
        (FA.faceStratum (W := (Dg c).X) e x') y')) → FA.IndexLabel :=
  Sum.elim
    (fun m => FA.labelAt
      (c.subAtlas.atlas X (FA.faceStratum (W := (Dg c).X) e x')).atlas.lab m.1)
    (fun m => FA.labelAt (c.subAtlas.atlas T
      (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y')).atlas.lab m.1)

omit h₁ h₂ in
/-- The labels of the new indices of the product-first composite. -/
def plLabR : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d' x' y')) ⊕
      NewIdx (Set.range (FA.faceIdx c.subAtlas.index e'
        (FA.prodStratum (Dg c).X d' x' y'))) → FA.IndexLabel :=
  Sum.elim
    (fun m => FA.labelAt
      (c.subAtlas.atlas T' (FA.prodStratum (Dg c).X d' x' y')).atlas.lab m.1)
    (fun m => FA.labelAt (c.subAtlas.atlas T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y'))).atlas.lab m.1)

omit h₁ h₂ in
theorem plLabL_eq (m) :
    plLabL c d e x' y' m = FA.labelAt (c.subAtlas.atlas T
      (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y')).atlas.lab
      (plAmbL c d e x' y' m) := by
  rcases m with m | m
  · exact ((ProdNatural.leftSeeds c.geom d _ y').2.1 m.1).symm
  · rfl

omit h₁ h₂ in
theorem plLabR_eq (m) :
    plLabR c d' e' x' y' m = FA.labelAt (c.subAtlas.atlas T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y'))).atlas.lab
      (plAmbR c d' e' x' y' m) := by
  rcases m with m | m
  · exact (FaceObs.face_label c.geom e' _ m.1).symm
  · rfl

theorem pl_label (m) :
    plLabL c d e x' y' m = plLabR c d' e' x' y' (plSigma c d e d' e' h₁ h₂ x' y' m) :=
  (plLabL_eq c d e x' y' m).trans ((lab_congr c T (pl_stratum c d e d' e' h₁ h₂ x' y') _ _
    (pl_amb_heq c d e d' e' h₁ h₂ x' y' m)).trans (plLabR_eq c d' e' x' y' _).symm)

omit h₁ h₂ in
theorem pl_seedL_obs (m) :
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V =
      GA.E (FA.CycleProduct.unitLabels (plLabL c d e x' y' m)) (Finset.univ : Finset Unit) := by
  rcases m with m | m <;> rfl

omit h₁ h₂ in
theorem pl_seedR_obs (m) :
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V =
      GA.E (FA.CycleProduct.unitLabels (plLabR c d' e' x' y' m)) (Finset.univ : Finset Unit) := by
  rcases m with m | m <;> rfl

/-! #### Obstruction coordinates -/

omit h₁ h₂

theorem pl_obsL_inl
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (a : FA.cornerIndex (Dg c) c.subAtlas.index X' x') :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (Sum.inl (FA.faceIdx c.subAtlas.index e x' a)), Finset.mem_univ _⟩)
      (x0.1 ⟨a, Finset.mem_univ _⟩) := by
  refine (pstep_obs_inl (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
    (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
    (fun _ => rfl) _ _ _).trans ?_
  exact fstep_obs_old c.geom e h (c.Y.mf X') (c.Y.mf X) (mu c e).1 (mu c e).2 I1 J1 hIJ1 _
    (faceIdx_injective c.geom e x') (fun _ => rfl) x0.1 (fun m => v (Sum.inl m)) a

theorem pl_obsL_inr
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (b : FA.cornerIndex (Dg c) c.subAtlas.index Y y') :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (Sum.inr b), Finset.mem_univ _⟩)
      (x0.2 ⟨b, Finset.mem_univ _⟩) :=
  pstep_obs_inr (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
    (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
    (fun _ => rfl) _ _ _

theorem pl_obsL_new
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e x')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d
        (FA.faceStratum (W := (Dg c).X) e x') y')))
    (f : GA.E (FA.CycleProduct.unitLabels (plLabL c d e x' y' m)) (Finset.univ : Finset Unit))
    (hf : HEq (v m) f) :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨plAmbL c d e x' y' m, Finset.mem_univ _⟩)
      (f ⟨(), Finset.mem_univ _⟩) := by
  rcases m with m | m
  · have e0 := eq_of_heq hf
    subst e0
    refine (pstep_obs_inl (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
      (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
      (fun _ => rfl) _ _ _).trans ?_
    exact fstep_obs_new c.geom e h (c.Y.mf X') (c.Y.mf X) (mu c e).1 (mu c e).2 I1 J1 hIJ1 _
      (faceIdx_injective c.geom e x') (fun _ => rfl) x0.1 (fun m => v (Sum.inl m)) m
  · have e0 := eq_of_heq hf
    subst e0
    exact pstep_obs_new (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
      (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
      (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

theorem pl_obsR_old
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T' (FA.prodStratum (Dg c).X d' x' y')) :
    HEq ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.faceIdx c.subAtlas.index e' _ w, Finset.mem_univ _⟩)
      ((kapP c d' x x' h y y' k I1 J1 I2 J2 hIJ1 hIJ2).obsEquiv (x0, fun m => v (Sum.inl m))
        ⟨w, Finset.mem_univ _⟩) :=
  fstep_obs_old c.geom e' (prodStratum_mono (Dg c).X d' h k) (c.Y.mf T') (c.Y.mf T)
    (mu c e').1 (mu c e').2 _ _ (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) _
    (faceIdx_injective c.geom e' _) (fun _ => rfl) _ (fun m => v (Sum.inr m)) w

theorem pl_obsR_new
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (m : NewIdx (Set.range (FA.prodIdx c.subAtlas.index d' x' y')) ⊕
      NewIdx (Set.range (FA.faceIdx c.subAtlas.index e'
        (FA.prodStratum (Dg c).X d' x' y'))))
    (f : GA.E (FA.CycleProduct.unitLabels (plLabR c d' e' x' y' m)) (Finset.univ : Finset Unit))
    (hf : HEq (v m) f) :
    HEq ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨plAmbR c d' e' x' y' m, Finset.mem_univ _⟩)
      (f ⟨(), Finset.mem_univ _⟩) := by
  rcases m with m | m
  · have e0 := eq_of_heq hf
    subst e0
    refine (pl_obsR_old c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v m.1).trans ?_
    exact pstep_obs_new (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) x0
      (fun m => v (Sum.inl m)) m
  · have e0 := eq_of_heq hf
    subst e0
    exact fstep_obs_new c.geom e' (prodStratum_mono (Dg c).X d' h k) (c.Y.mf T') (c.Y.mf T)
      (mu c e').1 (mu c e').2 _ _ (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) _
      (faceIdx_injective c.geom e' _) (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

include h₁ h₂

theorem pl_new
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (plSigma c d e d' e' h₁ h₂ x' y' m)) (v m))
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index e x')) ⊕
      NewIdx (Set.range (FA.prodIdx c.subAtlas.index d
        (FA.faceStratum (W := (Dg c).X) e x') y'))) :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨plAmbL c d e x' y' m, Finset.mem_univ _⟩)
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
        ⟨plAmbR c d' e' x' y' (plSigma c d e d' e' h₁ h₂ x' y' m), Finset.mem_univ _⟩) := by
  refine (pl_obsL_new c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v m
    (cast (pl_seedL_obs c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 m) (v m))
    (cast_heq _ _).symm).trans
    ((unit_heq (pl_label c d e d' e' h₁ h₂ x' y' m) ?_).trans
    (pl_obsR_new c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v'
      (plSigma c d e d' e' h₁ h₂ x' y' m)
      (cast (pl_seedR_obs c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 _) (v' _))
      (cast_heq _ _).symm).symm)
  exact (cast_heq _ _).trans ((hv m).symm.trans (cast_heq _ _).symm)

theorem pl_old
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (z : FA.cornerIndex (Dg c) c.subAtlas.index X' x' ⊕
      FA.cornerIndex (Dg c) c.subAtlas.index Y y') :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (Sum.map (FA.faceIdx c.subAtlas.index e x') id z), Finset.mem_univ _⟩)
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
        ⟨FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' z),
          Finset.mem_univ _⟩) := by
  refine HEq.trans ?_
    (pl_obsR_old c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v' _).symm
  rcases z with a | b
  · refine (pl_obsL_inl c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v a).trans ?_
    exact (pstep_obs_inl (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) x0
      (fun m => v' (Sum.inl m)) a).symm
  · refine (pl_obsL_inr c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v b).trans ?_
    exact (pstep_obs_inr (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) x0
      (fun m => v' (Sum.inl m)) b).symm

theorem pl_val
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (plSigma c d e d' e' h₁ h₂ x' y' m)) (v m))
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.prodStratum (Dg c).X d (FA.faceStratum (W := (Dg c).X) e x') y'))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) e' (FA.prodStratum (Dg c).X d' x' y')))
    (hw : HEq w w') :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
        ⟨w, Finset.mem_univ _⟩)
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
        ⟨w', Finset.mem_univ _⟩) :=
  glue_heq (pl_cases c d e d' e' h₁ h₂ x' y' w w' hw)
    (fun w => (lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)
      ⟨w, Finset.mem_univ _⟩)
    (fun w' => (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v')
      ⟨w', Finset.mem_univ _⟩)
    (fun z => pl_old c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v v' z)
    (fun m => pl_new c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v v' hv m)

theorem pl_obs
    (x0 : (obsSpace (closedA c.geom X' h).lab).V × (obsSpace (closedA c.geom Y k).lab).V)
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (plSigma c d e d' e' h₁ h₂ x' y' m)) (v m)) :
    HEq ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v'))
      ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v)) :=
  (obsvec_heq c T
    (prodStratum_mono (Dg c).X d (faceStratum_mono (Dg c).X e h) k)
    (faceStratum_mono (Dg c).X e' (prodStratum_mono (Dg c).X d' h k))
    (pl_stratum c d e d' e' h₁ h₂ x' y')
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v))
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv (x0, v'))
    (pl_val c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 x0 v v' hv)).symm

/-! #### Vectors, times and chart points -/

omit h₁ h₂

theorem pl_vecL
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V) :
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.1 =
      (lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv
        ((z.1.val.1, z.2.val.1), v) := by
  refine (pstep_g_vec (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
    (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
    (fun _ => rfl) _ _).trans ?_
  exact congrArg (fun a => (kapP c d (FA.faceStratum (W := (Dg c).X) e x)
      (FA.faceStratum (W := (Dg c).X) e x') (faceStratum_mono (Dg c).X e h) y y' k
      (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2
      (Finset.map_subset_map.mpr hIJ1) hIJ2).obsEquiv ((a, z.2.val.1), fun m => v (Sum.inr m)))
    (fstep_g_vec c.geom e h (c.Y.mf X') (c.Y.mf X) (mu c e).1 (mu c e).2 I1 J1 hIJ1 _
      (faceIdx_injective c.geom e x') (fun _ => rfl) z.1 (fun m => v (Sum.inl m)))

theorem pl_vecR
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V) :
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.1 =
      (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).obsEquiv
        ((z.1.val.1, z.2.val.1), v) := by
  refine (fstep_g_vec c.geom e' (prodStratum_mono (Dg c).X d' h k) (c.Y.mf T') (c.Y.mf T)
    (mu c e').1 (mu c e').2 _ _ (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) _
    (faceIdx_injective c.geom e' _) (fun _ => rfl) _ _).trans ?_
  exact congrArg (fun y => (kap c e' _ _ (prodStratum_mono (Dg c).X d' h k) _ _
      (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2))).obsEquiv
        (y, fun m => v (Sum.inr m)))
    (pstep_g_vec (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
      (fun m => v (Sum.inl m)))

theorem pl_timeL_inl
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (a : FA.cornerIndex (Dg c) c.subAtlas.index X' x') :
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (Sum.inl (FA.faceIdx c.subAtlas.index e x' a))) = z.1.val.2.1 a := by
  refine (pstep_g_time_inl (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
    (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
    (fun _ => rfl) _ _ _).trans ?_
  exact fstep_g_time_old c.geom e h (c.Y.mf X') (c.Y.mf X) (mu c e).1 (mu c e).2 I1 J1 hIJ1 _
    (faceIdx_injective c.geom e x') (fun _ => rfl) z.1 (fun m => v (Sum.inl m)) a

theorem pl_timeL_inr
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (b : FA.cornerIndex (Dg c) c.subAtlas.index Y y') :
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (Sum.inr b)) = z.2.val.2.1 b :=
  pstep_g_time_inr (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
    (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
    (fun _ => rfl) _ _ _

theorem pl_timeL_new
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (m) :
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (plAmbL c d e x' y' m) = 0 := by
  rcases m with m | m
  · refine (pstep_g_time_inl (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
      (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
      (fun _ => rfl) _ _ _).trans ?_
    exact fstep_g_time_new c.geom e h (c.Y.mf X') (c.Y.mf X) (mu c e).1 (mu c e).2 I1 J1 hIJ1 _
      (faceIdx_injective c.geom e x') (fun _ => rfl) z.1 (fun m => v (Sum.inl m)) m
  · exact pstep_g_time_new (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
      (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
      (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

theorem pl_timeR_old
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T' (FA.prodStratum (Dg c).X d' x' y')) :
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.faceIdx c.subAtlas.index e' _ w) =
      ((kapP c d' x x' h y y' k I1 J1 I2 J2 hIJ1 hIJ2).g (z, fun m => v (Sum.inl m))).val.2.1 w :=
  fstep_g_time_old c.geom e' (prodStratum_mono (Dg c).X d' h k) (c.Y.mf T') (c.Y.mf T)
    (mu c e').1 (mu c e').2 _ _ (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) _
    (faceIdx_injective c.geom e' _) (fun _ => rfl) _ (fun m => v (Sum.inr m)) w

theorem pl_timeR_new
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (m) :
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (plAmbR c d' e' x' y' m) = 0 := by
  rcases m with m | m
  · refine (pl_timeR_old c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v m.1).trans ?_
    exact pstep_g_time_new (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
      (fun m => v (Sum.inl m)) m
  · exact fstep_g_time_new c.geom e' (prodStratum_mono (Dg c).X d' h k) (c.Y.mf T') (c.Y.mf T)
      (mu c e').1 (mu c e').2 _ _ (Finset.map_subset_map.mpr (VA.productIndex_mono hIJ1 hIJ2)) _
      (faceIdx_injective c.geom e' _) (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

include h₁ h₂

theorem pl_time_old
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (u : FA.cornerIndex (Dg c) c.subAtlas.index X' x' ⊕
      FA.cornerIndex (Dg c) c.subAtlas.index Y y') :
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1
        (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y'
          (Sum.map (FA.faceIdx c.subAtlas.index e x') id u)) =
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v')).val.2.1
        (FA.faceIdx c.subAtlas.index e' _ (FA.prodIdx c.subAtlas.index d' x' y' u)) := by
  refine Eq.trans ?_ (pl_timeR_old c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v' _).symm
  rcases u with a | b
  · refine (pl_timeL_inl c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v a).trans ?_
    exact (pstep_g_time_inl (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
      (fun m => v' (Sum.inl m)) a).symm
  · refine (pl_timeL_inr c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v b).trans ?_
    exact (pstep_g_time_inr (c.productInput d') h k (c.Y.mf T') I1 J1 I2 J2 hIJ1 hIJ2 _
      (CellSteps.prodIdx_injective (c.productInput d') h k) (fun _ => rfl) z
      (fun m => v' (Sum.inl m)) b).symm

theorem pl_chart
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V) :
    HEq ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.2.val
      ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v')).val.2.2.val := by
  refine (pstep_g_chart (c.productInput d) (faceStratum_mono (Dg c).X e h) k (c.Y.mf T)
    (I1.map (jj c e x')) (J1.map (jj c e x')) I2 J2 (Finset.map_subset_map.mpr hIJ1) hIJ2 _
    (CellSteps.prodIdx_injective (c.productInput d) (faceStratum_mono (Dg c).X e h) k)
    (fun _ => rfl) _ _).trans ?_
  refine (ProdNatural.prod_congr c.geom d
    (show J1.map (jj c e x') = J1.image (FA.faceIdx c.subAtlas.index e x') by
      rw [Finset.map_eq_image]; congr) rfl
    ((fstep_g_chart c.geom e h (c.Y.mf X') (c.Y.mf X) (mu c e).1 (mu c e).2 I1 J1 hIJ1 _
      (faceIdx_injective c.geom e x') (fun _ => rfl) z.1 (fun m => v (Sum.inl m))))
    HEq.rfl).trans ?_
  refine (c.geom.ident.prod_face_left d e d' e' h₁ h₂ x' y' J1 J2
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

theorem pl_finset (I : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X' x'))
    (K : Finset (FA.cornerIndex (Dg c) c.subAtlas.index Y y')) :
    HEq (((VA.productIndex I K).map ⟨FA.prodIdx c.subAtlas.index d' x' y',
          CellSteps.prodIdx_injective (c.productInput d') h k⟩).map
        (jj c e' (FA.prodStratum (Dg c).X d' x' y')))
      ((VA.productIndex (I.map (jj c e x')) K).map
        ⟨FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y',
          CellSteps.prodIdx_injective (c.productInput d)
            (faceStratum_mono (Dg c).X e h) k⟩) :=
  productIndex_map_heq' (jj c e x')
    (fun u => plE c d e d' e' h₁ h₂ x' y'
      (FA.prodIdx c.subAtlas.index d (FA.faceStratum (W := (Dg c).X) e x') y' u))
    ((plE c d e d' e' h₁ h₂ x' y').injective.comp (prodInj' c d e x' y'))
    (FA.prodIdx c.subAtlas.index d' x' y')
    (CellSteps.prodIdx_injective (c.productInput d') h k)
    (FA.faceIdx c.subAtlas.index e' (FA.prodStratum (Dg c).X d' x' y'))
    (faceIdx_injective c.geom e' _) _ _
    (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (pl_stratum c d e d' e' h₁ h₂ x' y'))
    (fun u => plE_heq c d e d' e' h₁ h₂ x' y' _)
    (fun u => eq_of_heq ((plE_heq c d e d' e' h₁ h₂ x' y' _).symm.trans
      (pl_idx c d e d' e' h₁ h₂ x' y' u)))
    I K

theorem pl_g
    (z : ↥(VA.deform (closedA c.geom X' h) I1 J1) × ↥(VA.deform (closedA c.geom Y k) I2 J2))
    (v : (m : _) → ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (v' : (m : _) → ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).seed m).obs.V)
    (hv : ∀ m, HEq (v' (plSigma c d e d' e' h₁ h₂ x' y' m)) (v m)) :
    HEq ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v'))
      ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)) :=
  (deform_heq c.geom T _ _ (pl_stratum c d e d' e' h₁ h₂ x y)
    (pl_stratum c d e d' e' h₁ h₂ x' y')
    (pl_finset c d e d' e' h₁ h₂ x x' h y y' k I1 I2 |>.symm)
    (pl_finset c d e d' e' h₁ h₂ x x' h y y' k J1 J2 |>.symm)
    ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v))
    ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v'))
    (fun w w' hw =>
      (heq_of_eq (congrFun
        (pl_vecL c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v) _)).trans
        ((pl_val c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2
          (z.1.val.1, z.2.val.1) v v' hv w w' hw).trans
          (heq_of_eq (congrFun
            (pl_vecR c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v') _)).symm))
    (fun w w' hw => eq_of_heq (glue_heq (pl_cases c d e d' e' h₁ h₂ x' y' w w' hw)
      (fun w => ((lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v)).val.2.1 w)
      (fun w' => ((rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2).g (z, v')).val.2.1 w')
      (fun u => heq_of_eq (pl_time_old c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2
        z v v' u))
      (fun m => heq_of_eq ((pl_timeL_new c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2
        z v m).trans (pl_timeR_new c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v'
          (plSigma c d e d' e' h₁ h₂ x' y' m)).symm))))
    (pl_chart c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v v')).symm

theorem pl_hmatching :
    HMatching (lpath c d e e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2)
      (rpath c d' e' x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2)
      (plSigma c d e d' e' h₁ h₂ x' y') := by
  refine ⟨?_, ?_, pl_seed c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2,
    fun z v v' hv => pl_g c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v v' hv,
    fun z v v' hv => pl_obs c d e d' e' h₁ h₂ x x' h y y' k I1 J1 hIJ1 I2 J2 hIJ2 z v v' hv⟩
  · rfl
  · refine Function.Embedding.ext fun a => ?_
    obtain ⟨a | b, rfl⟩ := toLex.surjective a <;> rfl

end Left

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
