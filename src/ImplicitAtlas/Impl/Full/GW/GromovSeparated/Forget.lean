import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Stabilization
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Comparison

/-!
# Forgetful maps between universal curves (Pardon, arXiv:1309.2370, §§9.1–9.2)

For every injection of mark labels into the labels of a stable range there is a continuous
map of universal curves which is, on each fibre, a contraction of the curve with the
restricted marks onto a stable curve.  It is built from the two maps already available:
permuting the marks and forgetting the last mark.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection

namespace ImplicitAtlas.Impl.Full.GW.GromovSeparated

/-- Keep only the marks in the image of `ι`, in the order given by `ι`. -/
@[reducible] def restrictMarks {g m m' : ℕ} (A : MarkedCurve g m') (ι : Fin m ↪ Fin m') :
    MarkedCurve g m :=
  ⟨A.curve, A.mark ∘ ι, ⟨A.legal.1.comp ι.injective, fun i => A.legal.2 (ι i)⟩, A.genus_eq⟩

/-- The identity of the underlying curve as an isomorphism to a curve with equal marks. -/
def identIso {g m : ℕ} {X : MarkedCurve g m} {l : Fin m → X.curve.C}
    (hl : legalMarks X.curve.ν l) (h : ∀ i, X.mark i = l i) :
    MarkedCurve.Iso X ⟨X.curve, l, hl, X.genus_eq⟩ where
  lift := (MarkedCurve.Iso.refl X).lift
  hom := (MarkedCurve.Iso.refl X).hom
  hom_ν := (MarkedCurve.Iso.refl X).hom_ν
  hom_mark := h

/-- Restrict the marks of an isomorphism. -/
def restrictIso {g m m' : ℕ} {A B : MarkedCurve g m'} (e : MarkedCurve.Iso A B)
    (ι : Fin m ↪ Fin m') : MarkedCurve.Iso (restrictMarks A ι) (restrictMarks B ι) where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := e.hom_mark (ι i)

/-- Forgetting marks keeps an elementary contraction elementary. -/
theorem contractsOne_restrict {g m m' : ℕ} {A B : MarkedCurve g m'} {p : A.curve.C → B.curve.C}
    (hp : ContractsOne A B p) (ι : Fin m ↪ Fin m') :
    ContractsOne (restrictMarks A ι) (restrictMarks B ι) p := by
  obtain ⟨hquot, hmarks, K, hK, hrest⟩ := hp
  refine ⟨hquot, fun i => hmarks (ι i), K, ?_, hrest⟩
  have hsub : specialOn (restrictMarks A ι) K ⊆ specialOn A K := by
    rintro x ⟨hx, h | ⟨i, hi⟩⟩
    · exact ⟨hx, Or.inl h⟩
    · exact ⟨hx, Or.inr ⟨ι i, hi⟩⟩
  exact ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩

/-- Forgetting marks keeps a contraction. -/
theorem contraction_restrict {g m m' : ℕ} {A B : MarkedCurve g m'} {p : A.curve.C → B.curve.C}
    (hp : Contraction A B p) (ι : Fin m ↪ Fin m') :
    Contraction (restrictMarks A ι) (restrictMarks B ι) p := by
  induction hp with
  | iso e => exact Contraction.iso (restrictIso e ι)
  | step h1 _ ih => exact Contraction.step (contractsOne_restrict h1 ι) ih

/-- Transport `ContractsOne` along an isomorphism of the source curve. -/
private theorem contractsOne_comp_iso {g n : ℕ} {A A' B : MarkedCurve g n}
    (e : MarkedCurve.Iso A' A) {p : A.curve.C → B.curve.C} (hp : ContractsOne A B p) :
    ContractsOne A' B (p ∘ e.hom) := by
  obtain ⟨hquot, hmarks, K, hK, hfib, f, j, hf, hj, hfj, hjf⟩ := hp
  let K' : ConnectedComponents A'.curve.N :=
    Quotient.liftOn K (fun y => ConnectedComponents.mk (e.lift.symm y))
      (fun y₁ y₂ h => ConnectedComponents.coe_eq_coe'.mpr
        (e.lift.symm.continuous.mapsTo_connectedComponent y₂ (h ▸ mem_connectedComponent)))
  have hE' : ∀ x : A'.curve.N, ConnectedComponents.mk x = K' ↔
      ConnectedComponents.mk (e.lift x) = K := by
    intro x
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    change ConnectedComponents.mk x = ConnectedComponents.mk (e.lift.symm y) ↔
      ConnectedComponents.mk (e.lift x) = ConnectedComponents.mk y
    rw [ConnectedComponents.coe_eq_coe', ConnectedComponents.coe_eq_coe']
    constructor
    · intro h
      have := e.lift.continuous.mapsTo_connectedComponent (e.lift.symm y) h
      rwa [Diffeomorph.apply_symm_apply] at this
    · intro h
      have := e.lift.symm.continuous.mapsTo_connectedComponent y h
      rwa [Diffeomorph.symm_apply_apply] at this
  have hK' : unstableRational A' K' := by
    let φ : ↥(ConnectedComponents.mk ⁻¹' {K'} : Set A'.curve.N) ≃ₜ
        ↥(ConnectedComponents.mk ⁻¹' {K} : Set A.curve.N) :=
      { toFun := fun x => ⟨e.lift x.1, (hE' x.1).mp x.2⟩
        invFun := fun y => ⟨e.lift.symm y.1, (hE' _).mpr (by
          have hy : ConnectedComponents.mk y.1 = K := y.2
          rw [Diffeomorph.apply_symm_apply]; exact hy)⟩
        left_inv := fun x => Subtype.ext (e.lift.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.lift.apply_symm_apply y.1)
        continuous_toFun := (e.lift.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.lift.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hgen : A'.curve.componentGenus K' = A.curve.componentGenus K := by
      unfold NodalCurve.componentGenus
      congr 1
      exact ((VFC.rationalH 1).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) φ)).toLinearEquiv.finrank_eq
    have hsp : specialOn A' K' = e.lift.symm '' specialOn A K := by
      ext x
      constructor
      · rintro ⟨hx, hspec⟩
        refine ⟨e.lift x, ⟨(hE' x).mp hx, ?_⟩, e.lift.symm_apply_apply x⟩
        rcases hspec with ⟨y, hne, hy⟩ | ⟨i, hi⟩
        · exact Or.inl ⟨e.lift y, fun h => hne (e.lift.toEquiv.injective h), by
            rw [← e.hom_ν, ← e.hom_ν, hy]⟩
        · exact Or.inr ⟨i, by rw [← e.hom_ν, ← e.hom_mark, hi]⟩
      · rintro ⟨y, ⟨hy, hspec⟩, rfl⟩
        refine ⟨(hE' _).mpr (by rw [Diffeomorph.apply_symm_apply]; exact hy), ?_⟩
        rcases hspec with ⟨z, hne, hz⟩ | ⟨i, hi⟩
        · refine Or.inl ⟨e.lift.symm z, fun h => hne (e.lift.symm.toEquiv.injective h), ?_⟩
          apply e.hom.injective
          rw [e.hom_ν, e.hom_ν, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply, hz]
        · refine Or.inr ⟨i, ?_⟩
          apply e.hom.injective
          rw [e.hom_ν, Diffeomorph.apply_symm_apply, e.hom_mark, hi]
    refine ⟨hgen.trans hK.1, ?_, ?_⟩
    · rw [hsp]; exact hK.2.1.image _
    · rw [hsp]; exact (Set.ncard_image_le hK.2.1).trans hK.2.2
  refine ⟨hquot.comp e.toHomeomorph.isQuotientMap, fun i => by simp [e.hom_mark, hmarks],
    K', hK', ?_, f ∘ e.lift, e.lift.symm ∘ j, ?_, e.lift.symm.contMDiff.comp hj, ?_, ?_⟩
  · intro x y
    change p (e.hom x) = p (e.hom y) ↔ _
    rw [hfib (e.hom x) (e.hom y), e.hom.apply_eq_iff_eq]
    have himg : ∀ z : A'.curve.C, e.hom z ∈ A.curve.ν '' {w | ConnectedComponents.mk w = K} ↔
        z ∈ A'.curve.ν '' {w | ConnectedComponents.mk w = K'} := fun z => by
      constructor
      · rintro ⟨w, hw, hwz⟩
        refine ⟨e.lift.symm w, (hE' _).mpr (by rw [Diffeomorph.apply_symm_apply]; exact hw),
          e.hom.injective ?_⟩
        rw [e.hom_ν, Diffeomorph.apply_symm_apply, hwz]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.lift w, (hE' w).mp hw, (e.hom_ν w).symm⟩
    rw [himg x, himg y]
  · refine hf.comp e.lift.contMDiff.contMDiffOn fun x hx => ?_
    exact fun h => hx ((hE' x).mpr h)
  · intro y
    refine ⟨fun h => (hfj y).1 (by rw [← Diffeomorph.apply_symm_apply e.lift (j y)]; exact (hE' _).mp h), ?_⟩
    change f (e.lift (e.lift.symm (j y))) = y
    rw [Diffeomorph.apply_symm_apply, (hfj y).2]
  · intro x hx
    have hx' : e.lift x ∉ {w | ConnectedComponents.mk w = K} := fun h => hx ((hE' x).mpr h)
    obtain ⟨h1, h2⟩ := hjf (e.lift x) hx'
    refine ⟨?_, ?_⟩
    · change e.lift.symm (j (f (e.lift x))) = x
      rw [h1, Diffeomorph.symm_apply_apply]
    · change B.curve.ν (f (e.lift x)) = p (e.hom (A'.curve.ν x))
      rw [e.hom_ν, h2]

/-- Precompose a contraction with an isomorphism of the source curve. -/
theorem contraction_comp_iso {g n : ℕ} {A A' B : MarkedCurve g n}
    (e : MarkedCurve.Iso A' A) {p : A.curve.C → B.curve.C} (hp : Contraction A B p) :
    Contraction A' B (p ∘ e.hom) := by
  cases hp with
  | iso e' => exact Contraction.iso (e.trans e')
  | step h1 h2 =>
    change Contraction A' B (_ ∘ (_ ∘ e.hom))
    exact Contraction.step (contractsOne_comp_iso e h1) h2

/-- Contractions compose. -/
theorem contraction_trans {g n : ℕ} {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C}
    (hp : Contraction A B p) : ∀ {D : MarkedCurve g n} {q : B.curve.C → D.curve.C},
      Contraction B D q → Contraction A D (q ∘ p) := by
  induction hp with
  | iso e => intro D q hq; exact contraction_comp_iso e hq
  | step h1 _ ih =>
    intro D q hq
    have h := Contraction.step h1 (ih hq)
    exact h

/-- Every stable `(g, k+1)`-curve in the stable range has a one-step stabilization. -/
theorem exists_stabilization {D : CurveMetrics} {g k : ℕ} (hk : stableRange g k)
    (hlsc : lastSectionComparison D g k) (B : StableMarked g (k+1)) :
    Nonempty (Stabilization (n := k) (r := 1) B.val) := by
  letI := D.curves g (k+1)
  letI := D.points g k
  obtain ⟨e, he⟩ := hlsc
  obtain ⟨z, hz⟩ := Quotient.exists_rep (e (DMcoarsePoint (markedRelation g (k+1)) B))
  obtain ⟨A, sA, hA⟩ := pointedImageSurjective g k hk z
  have heq : e (DMcoarsePoint (markedRelation g (k+1)) A) =
      e (DMcoarsePoint (markedRelation g (k+1)) B) :=
    (he A sA).1.trans (hA.trans hz)
  have hAB : DMcoarsePoint (markedRelation g (k+1)) A = DMcoarsePoint (markedRelation g (k+1)) B :=
    e.injective heq
  obtain ⟨φ⟩ := markedIso_iff_nonemptyIso.mp
    ((DMcoarsePoint_eq (markedRelation g (k+1)) A B).mp hAB)
  exact ⟨{ range_ok := hk
           target := sA.target
           contract := sA.contract ∘ (dropMarkIso φ.symm).hom
           contracts := contraction_comp_iso (dropMarkIso φ.symm) sA.contracts }⟩

/-- `F` is the forgetful map of universal curves which keeps the marks `ι`. -/
def Realizes (D : CurveMetrics) {g m m' : ℕ} (ι : Fin m ↪ Fin m')
    (F : PointedClasses g m' → PointedClasses g m) : Prop :=
  (letI := D.points g m'; letI := D.points g m; Continuous F) ∧
  ∀ C : StableMarked g m', ∃ (T : StableMarked g m) (t : C.val.curve.C → T.val.curve.C),
    Contraction (restrictMarks C.val ι) T.val t ∧ ∀ z, F (intoUniversal C z) = intoUniversal T (t z)

/-- Permutations of the marks act continuously on the universal curve. -/
theorem exists_reorder {D : CurveMetrics}
    (hReorder : ∀ (g n r : ℕ), stableRange g (n+r) → ∀ σ : Equiv.Perm (Fin r),
      ∃ P : PointedClasses g (n+r) → PointedClasses g (n+r),
        (letI := D.points g (n+r); Continuous P) ∧
        ∀ (q : StableMarked g (n+r)) (w : q.val.curve.C),
          P (intoUniversal q w) = intoUniversal (reindexStable q σ) w)
    {g m : ℕ} (hm : stableRange g m) (π : Equiv.Perm (Fin m)) :
    ∃ F : PointedClasses g m → PointedClasses g m, Realizes D π.toEmbedding F := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 0 + r := ⟨m, (Nat.zero_add m).symm⟩
  let c : Fin r ≃ Fin (0+r) := finCongr (Nat.zero_add r).symm
  let σ : Equiv.Perm (Fin r) := ((c.trans π).trans c.symm).symm
  obtain ⟨P, hP, hPeq⟩ := hReorder g 0 r hm σ
  have key : ∀ j : Fin r, auxIndex 0 σ (finSumFinEquiv (Sum.inr j : Fin 0 ⊕ Fin r)) = π (c j) := by
    intro j
    rw [auxIndex_apply]
    apply Fin.ext
    simp [σ, c]
  refine ⟨P, hP, fun C => ⟨reindexStable C σ, fun z => z, ?_, fun z => hPeq C z⟩⟩
  have hmarks : ∀ i, C.val.mark (π i) = C.val.mark (auxIndex 0 σ i) := by
    intro i
    have hi : (finSumFinEquiv (Sum.inr (c.symm i) : Fin 0 ⊕ Fin r)) = i := by
      apply Fin.ext
      simp [c]
    congr 1
    calc π i = π (c (c.symm i)) := by rw [Equiv.apply_symm_apply]
      _ = auxIndex 0 σ (finSumFinEquiv (Sum.inr (c.symm i))) := (key _).symm
      _ = auxIndex 0 σ i := by rw [hi]
  exact Contraction.iso (identIso (X := restrictMarks C.val π.toEmbedding)
    (reindexStable C σ).val.legal hmarks)

/-- For every injection of labels there is a continuous forgetful map of universal curves. -/
theorem exists_forgetful {D : CurveMetrics}
    (hForget : ∀ (g k : ℕ), stableRange g k →
      ∃ G : PointedClasses g (k+1) → PointedClasses g k,
        (letI := D.points g (k+1); letI := D.points g k; Continuous G) ∧
        ∀ (B : StableMarked g (k+1)) (s : Stabilization (n := k) (r := 1) B.val)
          (w : B.val.curve.C), G (intoUniversal B w) = intoUniversal s.target (s.contract w))
    (hReorder : ∀ (g n r : ℕ), stableRange g (n+r) → ∀ σ : Equiv.Perm (Fin r),
      ∃ P : PointedClasses g (n+r) → PointedClasses g (n+r),
        (letI := D.points g (n+r); Continuous P) ∧
        ∀ (q : StableMarked g (n+r)) (w : q.val.curve.C),
          P (intoUniversal q w) = intoUniversal (reindexStable q σ) w)
    (hlsc : ∀ g k, stableRange g k → lastSectionComparison D g k)
    {g m m' : ℕ} (hm : stableRange g m) (ι : Fin m ↪ Fin m') :
    ∃ F : PointedClasses g m' → PointedClasses g m, Realizes D ι F := by
  have hle : m ≤ m' := by simpa using Fintype.card_le_of_embedding ι
  revert ι
  induction m', hle using Nat.le_induction with
  | base =>
    intro ι
    have hbij : Function.Bijective (α := Fin m) (β := Fin m) ι :=
      Finite.injective_iff_bijective.mp ι.injective
    exact exists_reorder hReorder hm (Equiv.ofBijective (α := Fin m) (β := Fin m) ι hbij)
  | succ n hn ih =>
    intro ι
    have hk : stableRange g n := by unfold stableRange at hm ⊢; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin (n+1), ∀ i : Fin m, ι i ≠ j := by
      by_contra h
      push_neg at h
      have := Fintype.card_le_of_surjective (α := Fin m) (β := Fin (n+1)) ι h
      simp only [Fintype.card_fin] at this
      omega
    let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap j (Fin.last (n))
    have hσι : ∀ i : Fin m, σ (ι i) ≠ Fin.last (n) := by
      intro i h
      refine hj i (σ.injective ?_)
      rw [h]
      exact (Equiv.swap_apply_left _ _).symm
    let ι' : Fin m ↪ Fin (n) := ⟨fun i => (σ (ι i)).castPred (hσι i), fun a b h => by
      have h' := congrArg Fin.castSucc h
      simp only [Fin.castSucc_castPred] at h'
      exact ι.injective (σ.injective h')⟩
    let κ : Fin m ↪ Fin (n+1) := ⟨fun i => σ (ι i), fun a b h => ι.injective (σ.injective h)⟩
    obtain ⟨P, hPc, hP⟩ := exists_reorder hReorder (g := g) (m := n+1)
      (by unfold stableRange at hm ⊢; omega) σ
    obtain ⟨G, hGc, hG⟩ := hForget g (n) hk
    obtain ⟨F, hFc, hF⟩ := ih ι'
    refine ⟨fun x => F (G (P x)), ?_, fun C => ?_⟩
    · letI := D.points g (n+1); letI := D.points g (n); letI := D.points g m
      exact hFc.comp (hGc.comp hPc)
    · obtain ⟨T1, t1, h1, heq1⟩ := hP C
      obtain ⟨s⟩ := exists_stabilization hk (hlsc _ _ hk) T1
      obtain ⟨T, t, ht, heq⟩ := hF s.target
      refine ⟨T, fun z => t (s.contract (t1 z)), ?_, fun z => by
        change F (G (P (intoUniversal C z))) = _
        rw [heq1, hG T1 s, heq]⟩
      have hm1 : ∀ i, (restrictMarks C.val ι).mark i =
          (restrictMarks (restrictMarks C.val σ.toEmbedding) κ).mark i := by
        intro i
        change C.val.mark (ι i) = C.val.mark (σ (σ (ι i)))
        simp [σ, Equiv.swap_apply_self]
      have hm2 : ∀ i, (restrictMarks T1.val κ).mark i =
          (restrictMarks (dropAux (n := n) (r := 1) T1.val) ι').mark i := by
        intro i
        change T1.val.mark (σ (ι i)) = T1.val.mark (Fin.castSucc ((σ (ι i)).castPred (hσι i)))
        rw [Fin.castSucc_castPred]
      have e1 := Contraction.iso (identIso (X := restrictMarks C.val ι)
        (restrictMarks (restrictMarks C.val σ.toEmbedding) κ).legal hm1)
      have e2 := Contraction.iso (identIso (X := restrictMarks T1.val κ)
        (restrictMarks (dropAux (n := n) (r := 1) T1.val) ι').legal hm2)
      exact contraction_trans e1 (contraction_trans (contraction_restrict h1 κ)
        (contraction_trans e2 (contraction_trans (contraction_restrict s.contracts ι') ht)))

end ImplicitAtlas.Impl.Full.GW.GromovSeparated
