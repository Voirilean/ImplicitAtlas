import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Relative

/-!
# Support sets of the cut cone (Pardon §2.3.5, (2.3.12))

For a compact `K ⊆ X` the five terms of (2.3.12) are replaced by their quotients away from the
additional points outside the support over `K`.  The relevant pairs are `(Y, B ∪ Sᶜ)` where `B` is
the set of points with nonzero obstruction vector (the support condition of the uncut term) and
`S` is the set of points lying over `K` (`over`).

## Proved here

* `over_of_leg`: a point of an outer chart lying over `K` and a point of the overlap with that
  image under the outer leg lie over `K` in the overlap (composition axiom of the atlas);
* the four maps `pairU`, `atOne`, `atZero`, `pairV` of the signed arrow map the cut pair of their
  source into the cut pair of their target (`mapsTo_*`);
* for `K = X` the removed set is already contained in the support set: a point with vanishing
  obstruction vector has all coordinates zero, hence lies over a point of `X` (`*_univ`);
  consequently the cuts for `K = X` are isomorphisms (`isIso_cutSource_univ`,
  `isIso_cutTarget_univ`).
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne.PairModel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- The full compact set. -/
abbrev univK : KSet X := ⟨Set.univ, isCompact_univ⟩

theorem over_mono {I : Finset Bool} {K L : KSet X} (h : L.val ⊆ K.val) {y : A.charts.space I}
    (hy : over A I L y) : over A I K y := by
  obtain ⟨x, hx, hf⟩ := hy
  exact ⟨x, h hx, hf⟩

theorem over_univ_of_extraZero {I : Finset Bool} (y : A.charts.space I)
    (hy : y ∈ extraZero A.charts ∅ I) : over A I univK y := by
  have h : (∅ : Finset Bool) ⊆ I := Finset.empty_subset I
  refine ⟨A.base.symm ((A.transitions.psi ∅ I h ⟨y, hy⟩).val), Set.mem_univ _, h, hy, ?_⟩
  exact (A.base.apply_symm_apply _).symm

theorem extraZero_univ (z : A.charts.space Finset.univ) (h0 : pairCoord A false z = 0)
    (h1 : pairCoord A true z = 0) : z ∈ extraZero A.charts ∅ Finset.univ := by
  intro a _
  obtain ⟨i, hi⟩ := a
  cases i
  · exact h0
  · exact h1

theorem extraZero_single (i : Bool) (y : A.charts.space {i}) (h : outerCoord A i y = 0) :
    y ∈ extraZero A.charts ∅ {i} := by
  intro a _
  have : a = ⟨i, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp a.property)
  subst this
  exact h

/-- A point of the overlap whose outer leg lies over `K` lies over `K`. -/
theorem over_of_leg (i : Bool) (K : KSet X) (z : ↥{z | pairCoord A (!i) z = 0})
    (h : over A {i} K (pairLeg A i z)) : over A Finset.univ K z.val := by
  obtain ⟨x, hx, hf⟩ := h
  refine ⟨x, hx, ?_⟩
  exact (A.valid.1.2.1 ∅ {i} Finset.univ (Finset.empty_subset _) (Finset.subset_univ _)
    z.val (A.base x)).2 ⟨pairLeg A i z, pairLeg_foot A i z, hf⟩

/-! ### The support sets -/

/-- Support condition (nonzero obstruction vector) of the five terms of (2.3.12). -/
abbrev baseOne : Set (↥{z | pairCoord A true z = 0} × VFC.Rn (A.charts.dim true)) :=
  {x | obstruction (pairCoord A false) (pairCoord A true)
    (atOne (pairCoord A false) (pairCoord A true) x) ≠ 0}

abbrev baseZero : Set (VFC.Rn (A.charts.dim false) × ↥{z | pairCoord A false z = 0}) :=
  {x | obstruction (pairCoord A false) (pairCoord A true)
    (atZero (pairCoord A false) (pairCoord A true) x) ≠ 0}

abbrev baseLeft : Set (A.charts.space {false} × VFC.Rn (A.charts.dim true)) :=
  {x | pairP A x ≠ 0}

abbrev baseMid : Set ↥(doubleDeformation (pairCoord A false) (pairCoord A true)) :=
  {x | obstruction (pairCoord A false) (pairCoord A true) x ≠ 0}

abbrev baseRight : Set (VFC.Rn (A.charts.dim false) × A.charts.space {true}) :=
  {x | pairQ A x ≠ 0}

/-- The points lying over `K`. -/
abbrev suppOne (K : KSet X) :
    Set (↥{z | pairCoord A true z = 0} × VFC.Rn (A.charts.dim true)) :=
  {x | over A Finset.univ K x.1.val}

abbrev suppZero (K : KSet X) :
    Set (VFC.Rn (A.charts.dim false) × ↥{z | pairCoord A false z = 0}) :=
  {x | over A Finset.univ K x.2.val}

abbrev suppLeft (K : KSet X) : Set (A.charts.space {false} × VFC.Rn (A.charts.dim true)) :=
  {x | over A {false} K x.1}

abbrev suppMid (K : KSet X) :
    Set ↥(doubleDeformation (pairCoord A false) (pairCoord A true)) :=
  {x | over A Finset.univ K x.val.2.2}

abbrev suppRight (K : KSet X) : Set (VFC.Rn (A.charts.dim false) × A.charts.space {true}) :=
  {x | over A {true} K x.2}

/-- The cut pairs `B ∪ Sᶜ`. -/
abbrev setOne (K : KSet X) := baseOne A ∪ (suppOne A K)ᶜ
abbrev setZero (K : KSet X) := baseZero A ∪ (suppZero A K)ᶜ
abbrev setLeft (K : KSet X) := baseLeft A ∪ (suppLeft A K)ᶜ
abbrev setMid (K : KSet X) := baseMid A ∪ (suppMid A K)ᶜ
abbrev setRight (K : KSet X) := baseRight A ∪ (suppRight A K)ᶜ

/-- The cut sources and targets of `cutSource`, `cutTarget` in terms of the named sets. -/
theorem cutSource_eq (K : KSet X) :
    cutSource A K = (chainRegrade (pairShift A)).map (biprod.map
      (cut (baseOne A) (suppOne A K)) (cut (baseZero A) (suppZero A K))) := rfl

theorem cutTarget_eq (K : KSet X) :
    cutTarget A K = (chainRegrade (pairShift A)).map (biprod.map
      (cut (baseLeft A) (suppLeft A K))
      (biprod.map (cut (baseMid A) (suppMid A K)) (cut (baseRight A) (suppRight A K)))) := rfl

/-! ### The signed arrow respects the cuts -/

theorem mapsTo_pairU (K : KSet X) : Set.MapsTo (pairU A) (setOne A K) (setLeft A K) := by
  intro x hx
  rcases hx with hx | hx
  · left
    change pairP A (pairU A x) ≠ 0
    exact fun e => hx ((DFunLike.congr_fun (pairHU A) x).symm.trans e)
  · right
    show ¬ over A {false} K (pairU A x).1
    intro h
    exact hx (over_of_leg A false K x.1 h)

theorem mapsTo_atOne (K : KSet X) :
    Set.MapsTo (atOne (pairCoord A false) (pairCoord A true)) (setOne A K) (setMid A K) := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    exact hx

theorem mapsTo_atZero (K : KSet X) :
    Set.MapsTo (atZero (pairCoord A false) (pairCoord A true)) (setZero A K) (setMid A K) := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · right
    exact hx

theorem mapsTo_pairV (K : KSet X) : Set.MapsTo (pairV A) (setZero A K) (setRight A K) := by
  intro x hx
  rcases hx with hx | hx
  · left
    change pairQ A (pairV A x) ≠ 0
    exact fun e => hx ((DFunLike.congr_fun (pairHV A) x).symm.trans e)
  · right
    show ¬ over A {true} K (pairV A x).2
    intro h
    exact hx (over_of_leg A true K x.2 h)

/-! ### Monotonicity in `K` -/

theorem setOne_mono {K L : KSet X} (h : L.val ⊆ K.val) : setOne A K ⊆ setOne A L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr fun hl => hx (over_mono A h hl)

theorem setZero_mono {K L : KSet X} (h : L.val ⊆ K.val) : setZero A K ⊆ setZero A L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr fun hl => hx (over_mono A h hl)

theorem setLeft_mono {K L : KSet X} (h : L.val ⊆ K.val) : setLeft A K ⊆ setLeft A L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr fun hl => hx (over_mono A h hl)

theorem setMid_mono {K L : KSet X} (h : L.val ⊆ K.val) : setMid A K ⊆ setMid A L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr fun hl => hx (over_mono A h hl)

theorem setRight_mono {K L : KSet X} (h : L.val ⊆ K.val) : setRight A K ⊆ setRight A L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr fun hl => hx (over_mono A h hl)

/-! ### The case `K = X` -/

theorem compl_suppOne_univ : (suppOne A univK)ᶜ ⊆ baseOne A := by
  intro x hx
  by_contra hne
  have h0 : obstruction (pairCoord A false) (pairCoord A true)
      (atOne (pairCoord A false) (pairCoord A true) x) = 0 := not_not.mp hne
  have h1 : pairCoord A false x.1.val = 0 := congrArg Prod.fst h0
  have h2 : pairCoord A true x.1.val = 0 := x.1.property
  exact hx (over_univ_of_extraZero A x.1.val (extraZero_univ A _ h1 h2))

theorem compl_suppZero_univ : (suppZero A univK)ᶜ ⊆ baseZero A := by
  intro x hx
  by_contra hne
  have h0 : obstruction (pairCoord A false) (pairCoord A true)
      (atZero (pairCoord A false) (pairCoord A true) x) = 0 := not_not.mp hne
  have h1 : pairCoord A true x.2.val = 0 := congrArg Prod.snd h0
  have h2 : pairCoord A false x.2.val = 0 := x.2.property
  exact hx (over_univ_of_extraZero A x.2.val (extraZero_univ A _ h2 h1))

theorem compl_suppLeft_univ : (suppLeft A univK)ᶜ ⊆ baseLeft A := by
  intro x hx
  by_contra hne
  have h0 : pairP A x = 0 := not_not.mp hne
  have h1 : outerCoord A false x.1 = 0 := congrArg Prod.fst h0
  exact hx (over_univ_of_extraZero A x.1 (extraZero_single A false x.1 h1))

theorem compl_suppRight_univ : (suppRight A univK)ᶜ ⊆ baseRight A := by
  intro x hx
  by_contra hne
  have h0 : pairQ A x = 0 := not_not.mp hne
  have h1 : outerCoord A true x.2 = 0 := congrArg Prod.snd h0
  exact hx (over_univ_of_extraZero A x.2 (extraZero_single A true x.2 h1))

theorem compl_suppMid_univ : (suppMid A univK)ᶜ ⊆ baseMid A := by
  intro y hy
  by_contra hne
  have h0 : obstruction (pairCoord A false) (pairCoord A true) y = 0 := not_not.mp hne
  have hu : y.val.1.1 = 0 := congrArg Prod.fst h0
  have hv : y.val.1.2 = 0 := congrArg Prod.snd h0
  have h1 : pairCoord A false y.val.2.2 = 0 := by
    rw [y.property.1, hu, smul_zero]
  have h2 : pairCoord A true y.val.2.2 = 0 := by
    rw [y.property.2, hv, smul_zero]
  exact hy (over_univ_of_extraZero A y.val.2.2 (extraZero_univ A _ h1 h2))

instance isIso_biprod_map' {P Q R S : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : P ⟶ R) (g : Q ⟶ S)
    [IsIso f] [IsIso g] : IsIso (biprod.map f g) :=
  (biprod.mapIso (asIso f) (asIso g)).isIso_hom

theorem isIso_cutSource_univ : IsIso (cutSource A univK) := by
  rw [cutSource_eq]
  haveI := isIso_cut _ _ (compl_suppOne_univ A)
  haveI := isIso_cut _ _ (compl_suppZero_univ A)
  infer_instance

theorem isIso_cutTarget_univ : IsIso (cutTarget A univK) := by
  rw [cutTarget_eq]
  haveI := isIso_cut _ _ (compl_suppLeft_univ A)
  haveI := isIso_cut _ _ (compl_suppMid_univ A)
  haveI := isIso_cut _ _ (compl_suppRight_univ A)
  infer_instance

end ImplicitAtlas.PhaseOne.PairModel
end
