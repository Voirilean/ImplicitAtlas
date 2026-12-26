import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Basic
import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Diagonal

/-!
# XT3_FLOER_DESCENT: loops of the resolution over degenerate edges (Pardon Prop. 7.7.4)

A loop `k` of the resolution lying over a degenerate edge acts on the Novikov module by a
"unitriangular" matrix: the diagonal coefficients are `1`, and a nonzero off-diagonal coefficient
`c_{pq}` forces a flow from `p` to `q` over the vertex, which strictly increases the action.
Hence the loop is bijective; being homotopy idempotent it is homotopic to the identity.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.DescentAlgebra

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule
open scoped Classical

universe uS uM

/-! ## Unitriangular endomorphisms of Novikov modules -/

section Triangular

variable {Q : Type*} {R : Type*} [CommRing R]

lemma bijective_of_triangular (gr : Q → ℤ) (a : Q → ℝ) (c : Q → Q → R) (r : Q → Q → Prop)
    (h1 : ∀ p, c p p = 1) (h2 : ∀ p q, p ≠ q → c p q ≠ 0 → r p q)
    (h3 : ∀ p q, c p q ≠ 0 → gr q = gr p) (h4 : ∀ p q s, r p q → r q s → r p s)
    (hlt : ∀ p q, r p q → a p < a q) (h5 : ∀ q (M : ℝ), {s | r q s ∧ a s < M}.Finite)
    (φ : novikovSubmodule R gr a → novikovSubmodule R gr a)
    (hφ : ∀ x q, (φ x).1 q = ∑ᶠ p, x.1 p * c p q) : Function.Bijective φ := by
  have hsupp : ∀ (x : novikovSubmodule R gr a) (q : Q),
      (Function.support fun p => x.1 p * c p q).Finite := by
    intro x q
    refine ((Set.finite_singleton q).union (x.2.2 (a q))).subset fun p hp => ?_
    by_cases hpq : p = q
    · exact Or.inl hpq
    · refine Or.inr ⟨fun h => hp (by simp [h]), hlt p q (h2 p q hpq fun h => hp (by simp [h]))⟩
  constructor
  · intro x x' h
    have hd : ∀ q, ∑ᶠ p, (x - x').1 p * c p q = 0 := by
      intro q
      have e : (fun p => (x - x').1 p * c p q) =
          fun p => x.1 p * c p q - x'.1 p * c p q := by
        funext p
        show (x.1 p - x'.1 p) * c p q = _
        rw [sub_mul]
      rw [e, finsum_sub_distrib (hsupp x q) (hsupp x' q), ← hφ x q, ← hφ x' q, h, sub_self]
    have hzero : x - x' = 0 := by
      apply Subtype.ext
      funext q0
      show (x - x').1 q0 = 0
      by_contra hq0
      set d := x - x' with hdd
      have hfin := d.2.2 (a q0 + 1)
      have hne : hfin.toFinset.Nonempty :=
        ⟨q0, hfin.mem_toFinset.mpr ⟨hq0, lt_add_one _⟩⟩
      obtain ⟨q, hq, hmin⟩ := hfin.toFinset.exists_min_image a hne
      rw [Set.Finite.mem_toFinset] at hq
      have hsum : ∑ᶠ p, d.1 p * c p q = d.1 q * c q q := by
        refine finsum_eq_single _ q fun p hpq => ?_
        by_contra hne'
        have hc : c p q ≠ 0 := fun h => hne' (by simp [h])
        have hpne : d.1 p ≠ 0 := fun h => hne' (by simp [h])
        have hap := hlt p q (h2 p q hpq hc)
        have := hmin p (hfin.mem_toFinset.mpr ⟨hpne, hap.trans hq.2⟩)
        exact absurd this (not_le.mpr hap)
      rw [hd q, h1 q, mul_one] at hsum
      exact hq.1 hsum.symm
    exact sub_eq_zero.mp hzero
  · intro y
    let Reach : Set Q := {q | ∃ s, y.1 s ≠ 0 ∧ (q = s ∨ r s q)}
    have hreach_down : ∀ p q, p ∈ Reach → r p q → q ∈ Reach := by
      rintro p q ⟨s, hs, h | h⟩ hpq
      · exact ⟨s, hs, Or.inr (h ▸ hpq)⟩
      · exact ⟨s, hs, Or.inr (h4 _ _ _ h hpq)⟩
    have hpred : ∀ q, {p | p ∈ Reach ∧ r p q}.Finite := by
      intro q
      refine ((y.2.2 (a q)).biUnion (t := fun s => {s} ∪ {p | r s p ∧ a p < a q})
        (fun s _ => (Set.finite_singleton s).union (h5 s (a q)))).subset ?_
      rintro p ⟨⟨s, hs, hsp⟩, hpq⟩
      have hap := hlt p q hpq
      have has : a s ≤ a p := by
        rcases hsp with h | h
        · exact le_of_eq (congrArg a h.symm)
        · exact (hlt s p h).le
      refine Set.mem_biUnion (x := s) ⟨hs, lt_of_le_of_lt has hap⟩ ?_
      rcases hsp with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hap⟩
    let pred : Q → Finset Q := fun q => (hpred q).toFinset
    have hmem : ∀ p q, p ∈ pred q ↔ p ∈ Reach ∧ r p q := fun p q => by
      simp only [pred, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have hcard : ∀ q p, p ∈ pred q → (pred p).card < (pred q).card := by
      intro q p hp
      have hpq := ((hmem p q).mp hp).2
      refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
      · obtain ⟨hsR, hsp⟩ := (hmem s p).mp hs
        exact (hmem s q).mpr ⟨hsR, h4 _ _ _ hsp hpq⟩
      · exact lt_irrefl _ (hlt p p ((hmem p p).mp (hsub hp)).2)
    let step : ∀ q : Q, (∀ p, (pred p).card < (pred q).card → R) → R := fun q ih =>
      if q ∈ Reach then
        y.1 q - ∑ p ∈ (pred q).attach, ih p.1 (hcard q p.1 p.2) * c p.1 q
      else 0
    let x : Q → R :=
      (InvImage.wf (fun q => (pred q).card) Nat.lt_wfRel.wf).fix step
    have hx : ∀ q, x q = if q ∈ Reach then y.1 q - ∑ p ∈ pred q, x p * c p q else 0 := by
      intro q
      have := (InvImage.wf (fun q => (pred q).card) Nat.lt_wfRel.wf).fix_eq step q
      show x q = _
      refine this.trans ?_
      show (if q ∈ Reach then
          y.1 q - ∑ p ∈ (pred q).attach, x p.1 * c p.1 q else 0) = _
      rw [Finset.sum_attach (pred q) (fun p => x p * c p q)]
    have hxR : ∀ q, x q ≠ 0 → q ∈ Reach := by
      intro q hq
      by_contra h
      exact hq (by rw [hx q, if_neg h])
    have hgr : ∀ q, x q ≠ 0 → ∃ s, y.1 s ≠ 0 ∧ gr s = gr q := by
      intro q
      induction q using (InvImage.wf (fun q => (pred q).card) Nat.lt_wfRel.wf).induction with
      | h q ih =>
        intro hq
        by_cases hy : y.1 q ≠ 0
        · exact ⟨q, hy, rfl⟩
        · have hqR := hxR q hq
          rw [hx q, if_pos hqR, not_not.mp hy, zero_sub, neg_ne_zero] at hq
          obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
          have hc : c p q ≠ 0 := fun h => hne (by simp [h])
          have hxp : x p ≠ 0 := fun h => hne (by simp [h])
          obtain ⟨s, hs, hsg⟩ := ih p (hcard q p hp) hxp
          exact ⟨s, hs, hsg.trans (h3 p q hc).symm⟩
    have hxN : x ∈ novikovSeries (R := R) gr a := by
      refine ⟨y.2.1.subset ?_, fun M => ?_⟩
      · rintro n ⟨t, ht, rfl⟩
        obtain ⟨s, hs, h⟩ := hgr t ht
        exact ⟨s, hs, h⟩
      · refine ((y.2.2 M).biUnion (t := fun s => {s} ∪ {p | r s p ∧ a p < M})
          (fun s _ => (Set.finite_singleton s).union (h5 s M))).subset ?_
        rintro t ⟨ht, htM⟩
        obtain ⟨s, hs, hst⟩ := hxR t ht
        have has : a s ≤ a t := by
          rcases hst with h | h
          · exact le_of_eq (congrArg a h.symm)
          · exact (hlt s t h).le
        refine Set.mem_biUnion (x := s) ⟨hs, lt_of_le_of_lt has htM⟩ ?_
        rcases hst with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, htM⟩
    refine ⟨⟨x, hxN⟩, ?_⟩
    apply Subtype.ext
    funext q
    rw [hφ]
    show ∑ᶠ p, x p * c p q = y.1 q
    have hsum : ∑ᶠ p, x p * c p q = x q * c q q + ∑ p ∈ pred q, x p * c p q := by
      have hq_not : q ∉ pred q := fun h => lt_irrefl _ (hlt q q ((hmem q q).mp h).2)
      rw [← Finset.sum_insert (f := fun p => x p * c p q) hq_not]
      refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
      rw [Finset.coe_insert]
      by_cases hpq : p = q
      · exact Or.inl hpq
      · have hxp : x p ≠ 0 := fun h => hp (by simp [h])
        have hc : c p q ≠ 0 := fun h => hp (by simp [h])
        exact Or.inr ((hmem p q).mpr ⟨hxR p hxp, h2 p q hpq hc⟩)
    rw [hsum, h1, mul_one]
    by_cases hq : q ∈ Reach
    · rw [hx q, if_pos hq, sub_add_cancel]
    · have hy : y.1 q = 0 := by
        by_contra h
        exact hq ⟨q, h, Or.inl rfl⟩
      have hs : ∑ p ∈ pred q, x p * c p q = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        obtain ⟨hpR, hpq⟩ := (hmem p q).mp hp
        exact absurd (hreach_down p q hpR hpq) hq
      rw [hx q, if_neg hq, hs, add_zero, hy]

end Triangular

/-! ## Bijective chain maps -/

section Bijective

variable {S : Type uS} [Ring S] {G : GradedRingStr S}

/-- An injective degree-`0` map reflects homogeneity. -/
lemma mem_piece_of_apply_mem {A B : GradedModule.{uS, uM} S G} (f : A.carrier →ₗ[S] B.carrier)
    (hf : GradedModule.IsHomogeneousMap A B 0 f) (hinj : Function.Injective f) {i : ℤ}
    {y : A.carrier} (hy : f y ∈ B.piece i) : y ∈ A.piece i := by
  obtain ⟨z, rfl⟩ := A.isInternal.surjective y
  have hmaps : ∀ j (b : A.piece j), f b ∈ B.piece j := fun j b => by
    have := hf b.2
    rwa [add_zero] at this
  let g : ∀ j, A.piece j →+ B.piece j := fun j =>
    { toFun := fun b => ⟨f b, hmaps j b⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun b b' => Subtype.ext (by simp) }
  let Gm := DFinsupp.mapRange.addMonoidHom g
  have hcomm : ∀ w : DirectSum ℤ (fun j => A.piece j),
      DirectSum.coeAddMonoidHom B.piece (Gm w) =
        f (DirectSum.coeAddMonoidHom A.piece w) := by
    intro w
    induction w using DirectSum.induction_on with
    | H_zero =>
      rw [map_zero (DirectSum.coeAddMonoidHom A.piece), map_zero f]
      exact (congrArg _ (map_zero Gm)).trans (map_zero _)
    | H_basic j b =>
      have e : Gm (DirectSum.of (fun j => A.piece j) j b) =
          DirectSum.of (fun j => B.piece j) j (g j b) :=
        DFinsupp.mapRange_single (hf := fun j => map_zero (g j))
      rw [e, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    | H_plus w w' hw hw' =>
      rw [map_add (DirectSum.coeAddMonoidHom A.piece), map_add f, ← hw, ← hw',
        ← map_add (DirectSum.coeAddMonoidHom B.piece)]
      exact congrArg _ (map_add Gm w w')
  have hz : Gm z = DirectSum.of (fun j => B.piece j) i ⟨_, hy⟩ := by
    apply B.isInternal.injective
    rw [hcomm, DirectSum.coeAddMonoidHom_of]
  have hz0 : ∀ j, j ≠ i → z j = 0 := by
    intro j hj
    have h := congrArg (fun w : DirectSum ℤ (fun j => B.piece j) => w j) hz
    have h' : g j (z j) = 0 := by
      refine (DFinsupp.mapRange_apply (fun i => g i) (fun i => map_zero (g i)) z j).symm.trans
        (h.trans ?_)
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)
    have h'' : f (z j : A.carrier) = 0 := congrArg Subtype.val h'
    exact Subtype.ext (hinj (by rw [h'', ZeroMemClass.coe_zero, map_zero]))
  have hzi : z = DirectSum.of (fun j => A.piece j) i (z i) := by
    refine DFinsupp.ext fun j => ?_
    by_cases hj : j = i
    · rw [hj]
      exact (DirectSum.of_eq_same (β := fun j => A.piece j) i (z i)).symm
    · rw [hz0 j hj]
      exact (DirectSum.of_eq_of_ne (β := fun j => A.piece j) i j (z i) (Ne.symm hj)).symm
  rw [hzi, DirectSum.coeAddMonoidHom_of]
  exact (z i).2

/-- A bijective chain endomorphism is an isomorphism in `H⁰`. -/
def isoOfBijective {A B : DgModule.{uS, uM} S G} (f : ChainMap A B)
    (hf : Function.Bijective f.toHom.toLinearMap) : H0Iso A B :=
  let e := LinearEquiv.ofBijective f.toHom.toLinearMap hf
  have fe : ∀ x, f.toHom.toLinearMap (e.symm x) = x := fun x => e.apply_symm_apply x
  have ef : ∀ x, e.symm (f.toHom.toLinearMap x) = x := fun x => e.symm_apply_apply x
  let inv : ChainMap B A :=
    { toHom :=
        { toLinearMap := e.symm.toLinearMap
          homogeneous := fun {i} {x} hx => by
            rw [add_zero]
            refine mem_piece_of_apply_mem f.toHom.toLinearMap f.toHom.homogeneous hf.1 ?_
            show f.toHom.toLinearMap (e.symm x) ∈ _
            rwa [fe] }
      comm := fun x => by
        show e.symm (B.d.toLinearMap x) = A.d.toLinearMap (e.symm x)
        apply hf.1
        rw [fe, f.comm, fe] }
  { toFun := f
    invFun := inv
    left_inv := by
      have : inv.comp f = ChainMap.id A := ChainMap.ext fun x => ef x
      rw [this]
      exact chainHomotopic_refl _
    right_inv := by
      have : f.comp inv = ChainMap.id B := ChainMap.ext fun x => fe x
      rw [this]
      exact chainHomotopic_refl _ }

lemma isoOfBijective_toFun {A B : DgModule.{uS, uM} S G} (f : ChainMap A B)
    (hf : Function.Bijective f.toHom.toLinearMap) : (isoOfBijective f hf).toFun = f := rfl

end Bijective

/-! ## The coefficients of a loop over a degenerate edge -/

section Coeff

variable {Z : SemiBase} {P : Generators Z}

lemma action_cast {z v : Z.cell 0} (h : z = v) (p : P.gen z) :
    P.action v (cast (congrArg P.gen h) p) = P.action z p := by
  subst h; rfl

lemma total_of_heq {z z' : Z.cell 0} (h : z = z') {x : P.gen z} {y : P.gen z'} (hxy : HEq x y) :
    (⟨z, x⟩ : P.total) = ⟨z', y⟩ := by
  subst h; cases hxy; rfl

lemma grade_cast {z v : Z.cell 0} (h : z = v) (p : P.gen z) :
    P.grade v (cast (congrArg P.gen h) p) = P.grade z p := by
  subst h; rfl

/-- Transport of a presentation of a matrix action along equalities of vertices. -/
lemma bijective_of_coeff {R : Type*} [CommRing R] {M N : Type*} {zV zL v : Z.cell 0}
    (hV : zV = v) (hL : zL = v)
    (eV : M ≃ novikovSubmodule R (P.grade zV) (P.action zV))
    (eL : N ≃ novikovSubmodule R (P.grade zL) (P.action zL))
    (g : M → N) (coeff : P.gen zV → P.gen zL → R)
    (hg : ∀ x q, (eL (g x)).1 q = ∑ᶠ p, (eV x).1 p * coeff p q)
    (r : P.gen v → P.gen v → Prop)
    (h1 : ∀ p : P.gen v,
      coeff (cast (congrArg P.gen hV.symm) p) (cast (congrArg P.gen hL.symm) p) = 1)
    (h2 : ∀ p q : P.gen v, p ≠ q →
      coeff (cast (congrArg P.gen hV.symm) p) (cast (congrArg P.gen hL.symm) q) ≠ 0 → r p q)
    (h3 : ∀ p q : P.gen v,
      coeff (cast (congrArg P.gen hV.symm) p) (cast (congrArg P.gen hL.symm) q) ≠ 0 →
        P.grade v q = P.grade v p)
    (h4 : ∀ p q s, r p q → r q s → r p s)
    (hlt : ∀ p q, r p q → P.action v p < P.action v q)
    (h5 : ∀ q (K : ℝ), {s | r q s ∧ P.action v s < K}.Finite) : Function.Bijective g := by
  subst hV hL
  have key := bijective_of_triangular (R := R) (P.grade zL) (P.action zL) coeff r h1 h2 h3 h4
    hlt h5 (fun x => eL (g (eV.symm x))) (fun x q => by
      rw [hg, eV.apply_symm_apply])
  have e : g = fun m => eL.symm (eL (g (eV.symm (eV m)))) := by
    funext m
    rw [eV.symm_apply_apply, eL.symm_apply_apply]
  rw [e]
  exact eL.symm.bijective.comp (key.comp eV.bijective)

end Coeff

/-- Composition of two flows over a `0`-simplex (the product map (7.1.1)). -/
lemma nonempty_prod_zero {Z : SemiBase} {P : Generators Z} (W : FModule TopCat P) (σ : Z.cell 0)
    (p q s : P.gen (Z.vertexAt σ 0))
    (l1 : P.action _ p < P.action _ q) (l2 : P.action _ q < P.action _ s)
    (x : ↥(W.obj ⟨0, σ, p, q, Or.inr l1⟩)) (y : ↥(W.obj ⟨0, σ, q, s, Or.inr l2⟩)) :
    Nonempty ↥(W.obj ⟨0, σ, p, s, Or.inr (l1.trans l2)⟩) := by
  set t : FlowTriple P := ⟨0, σ, p, s, Or.inr (l1.trans l2)⟩ with ht
  have hl : 0 < (0 : Fin (t.n + 1)).val ∨ P.action _ t.p < P.action _ q := Or.inr l1
  have hr : (0 : Fin (t.n + 1)).val < t.n ∨ P.action _ q < P.action _ t.q := Or.inr l2
  have eL : t.left 0 q hl = ⟨0, σ, p, q, Or.inr l1⟩ := by
    refine FlowTriple.ext_total ?_ ?_ ?_
    · exact face_sigma_of_full (Z := Z) σ (leftPos (0 : Fin 1)).emb (leftPos (0 : Fin 1)).strict
        rfl (fun _ => rfl)
    · exact FlowTriple.left_p_total t 0 q hl
    · exact FlowTriple.left_q_total t 0 q hl
  have eR : t.right 0 q hr = ⟨0, σ, q, s, Or.inr l2⟩ := by
    refine FlowTriple.ext_total ?_ ?_ ?_
    · exact face_sigma_of_full (Z := Z) σ (rightPos (0 : Fin 1)).emb (rightPos (0 : Fin 1)).strict
        rfl (fun i => Nat.zero_add i.val)
    · exact FlowTriple.right_p_total t 0 q hr
    · exact FlowTriple.right_q_total t 0 q hr
  rw [← eL] at x
  rw [← eR] at y
  exact ⟨W.prod t 0 q hl hr ((TopCat.tensorHomeo (W.obj (t.left 0 q hl))
    (W.obj (t.right 0 q hr))).symm (x, y))⟩

section Resolution

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

variable (E) in
/-- A flow over the vertex `v` from `p` to `q`. -/
def Flows (v : X.cell 0) (p q : P.gen v) : Prop :=
  Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
    (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 p q)

/-- The flow triple over the completely degenerate `n`-simplex at `v`. -/
def vertexTriple (v : X.cell 0) (n : ℕ) (p q : P.gen v)
    (h : 0 < n ∨ P.action v p < P.action v q) : FlowTriple P :=
  ⟨n, degenerateSimplex X v n,
    cast (congrArg P.gen (degenerateSimplex_vertex X v n).symm) p,
    cast (congrArg P.gen (degenerateSimplex_lastVertex X v n).symm) q, by
      rcases h with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rw [action_cast (degenerateSimplex_vertex X v n).symm,
          action_cast (degenerateSimplex_lastVertex X v n).symm]
        exact h⟩

lemma degenerateFlowSpace_eq (v : X.cell 0) (n : ℕ) (p q : P.gen v)
    (h : 0 < n ∨ P.action v p < P.action v q) :
    degenerateFlowSpace E (degenerateSimplex X v) (degenerateSimplex_vertex X v)
        (degenerateSimplex_lastVertex X v) n p q =
      ↥(E.toFlowCategoryDiagram.X.obj (vertexTriple v n p q h)) := by
  unfold degenerateFlowSpace FModule.space
  exact dif_pos (vertexTriple v n p q h).allowed

lemma Flows.action_lt {v : X.cell 0} {p q : P.gen v} (h : Flows E v p q) :
    P.action v p < P.action v q := by
  obtain ⟨x⟩ := h
  by_contra hne
  have : ¬ (0 < 0 ∨ P.action _ (cast (congrArg P.gen (degenerateSimplex_vertex X v 0).symm) p) <
      P.action _ (cast (congrArg P.gen (degenerateSimplex_lastVertex X v 0).symm) q)) := by
    rw [action_cast (degenerateSimplex_vertex X v 0).symm,
      action_cast (degenerateSimplex_lastVertex X v 0).symm]
    rintro (h0 | h0)
    · exact absurd h0 (lt_irrefl 0)
    · exact hne h0
  unfold degenerateFlowSpace FModule.space at x
  rw [dif_neg this] at x
  exact x.elim

lemma flows_iff {v : X.cell 0} {p q : P.gen v} (h : P.action v p < P.action v q) :
    Flows E v p q ↔ Nonempty (E.toFlowCategoryDiagram.X.obj (vertexTriple v 0 p q (Or.inr h))) := by
  unfold Flows
  rw [degenerateFlowSpace_eq v 0 p q (Or.inr h)]

lemma Flows.trans {v : X.cell 0} {p q s : P.gen v} (h1 : Flows E v p q) (h2 : Flows E v q s) :
    Flows E v p s := by
  have l1 := h1.action_lt
  have l2 := h2.action_lt
  rw [flows_iff (l1.trans l2)]
  rw [flows_iff l1] at h1
  rw [flows_iff l2] at h2
  have hq : v = X.toSemiBase.vertexAt (degenerateSimplex X v 0 : X.toSemiBase.cell 0) 0 :=
    (degenerateSimplex_vertex X v 0).symm
  have l1' : P.action _ (cast (congrArg P.gen hq) p) < P.action _ (cast (congrArg P.gen hq) q) := by
    rw [action_cast hq, action_cast hq]
    exact l1
  have l2' : P.action _ (cast (congrArg P.gen hq) q) < P.action _ (cast (congrArg P.gen hq) s) := by
    rw [action_cast hq, action_cast hq]
    exact l2
  obtain ⟨x⟩ := h1
  obtain ⟨y⟩ := h2
  exact nonempty_prod_zero (Z := X.toSemiBase) E.toFlowCategoryDiagram.X (degenerateSimplex X v 0)
    (cast (congrArg P.gen hq) p) (cast (congrArg P.gen hq) q) (cast (congrArg P.gen hq) s)
    l1' l2' x y

lemma flows_finite (v : X.cell 0) (q : P.gen v) (M : ℝ) :
    {s | Flows E v q s ∧ P.action v s < M}.Finite := by
  have hfin := (E.toFlowCategoryDiagram.finiteness 0 (degenerateSimplex X v 0)).1
    (cast (congrArg P.gen (degenerateSimplex_vertex X v 0).symm) q) (M - P.action v q)
  refine (hfin.preimage (f := fun s : P.gen v =>
    cast (congrArg P.gen (degenerateSimplex_lastVertex X v 0).symm) s) ?_).subset ?_
  · intro a _ b _ h
    exact (cast_inj _).mp h
  · rintro s ⟨hs, hsM⟩
    refine ⟨hs, ?_⟩
    show P.action _ (cast _ s) < P.action _ (cast _ q) + (M - P.action v q)
    rw [action_cast (degenerateSimplex_lastVertex X v 0).symm,
      action_cast (degenerateSimplex_vertex X v 0).symm]
    linarith

-- `k` is a loop of the resolution over a degenerate edge at `v`.
variable (k : ResolutionData E A ω R 1) (v : X.cell 0)
  (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex X v 1)

include hk in
lemma loop_vertex :
    k.toSemiMap.app 0 ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)) = v := by
  have h := k.toSemiMap.comm (topStdSimplex 1) (fun _ : Fin 1 => 0) (strictMono_fin_one _)
  refine h.trans ?_
  rw [hk]
  exact degenerateSimplex_vertex X v 1

include hk in
lemma loop_lastVertex :
    k.toSemiMap.app 0 ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)) = v := by
  have h := k.toSemiMap.comm (topStdSimplex 1) (fun _ : Fin 1 => Fin.last 1) (strictMono_fin_one _)
  refine h.trans ?_
  rw [hk]
  exact degenerateSimplex_lastVertex X v 1

/-- The coefficient matrix of a loop, indexed by the generators at `v`. -/
def loopCoeff (p q : P.gen v) : R :=
  twistedCoefficientAt k (topStdSimplex 1)
    (cast (congrArg P.gen (loop_vertex k v hk).symm) p)
    (cast (congrArg P.gen (loop_lastVertex k v hk).symm) q)

lemma loopCoeff_eq (p q : P.gen v) :
    loopCoeff k v hk p q = twistedCoefficient k
      ⟨1, topStdSimplex 1, cast (congrArg P.gen (loop_vertex k v hk).symm) p,
        cast (congrArg P.gen (loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ := by
  unfold loopCoeff twistedCoefficientAt
  rw [dif_pos (Or.inl Nat.one_pos)]

lemma loopCoeff_grade (p q : P.gen v) (h : loopCoeff k v hk p q ≠ 0) :
    P.grade v q = P.grade v p := by
  rw [loopCoeff_eq] at h
  set t : FlowTriple (Generators.pullback k.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, cast (congrArg P.gen (loop_vertex k v hk).symm) p,
      cast (congrArg P.gen (loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ with ht
  have hv : t.vdim = 0 := by
    by_contra hne
    apply h
    unfold twistedCoefficient
    rw [dif_neg hne]
  have e : t.vdim = P.grade _ (cast (congrArg P.gen (loop_lastVertex k v hk).symm) q) -
      P.grade _ (cast (congrArg P.gen (loop_vertex k v hk).symm) p) + ((1 : ℕ) : ℤ) - 1 := rfl
  rw [e, grade_cast (loop_lastVertex k v hk).symm, grade_cast (loop_vertex k v hk).symm] at hv
  omega

lemma loopCoeff_flows
    (hdeg : ∀ p q : P.gen v, p ≠ q →
      IsEmpty (degenerateFlowSpace E (degenerateSimplex X v) (degenerateSimplex_vertex X v)
        (degenerateSimplex_lastVertex X v) 0 p q) →
      ∀ i : ℕ, IsEmpty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) i p q))
    (p q : P.gen v) (hpq : p ≠ q) (h : loopCoeff k v hk p q ≠ 0) : Flows E v p q := by
  by_contra hne
  have h1 := hdeg p q hpq (not_nonempty_iff.mp hne) 1
  rw [degenerateFlowSpace_eq v 1 p q (Or.inl Nat.one_pos)] at h1
  apply h
  rw [loopCoeff_eq]
  refine twistedCoefficient_eq_zero_of_isEmpty k _ ?_
  set t : FlowTriple (Generators.pullback k.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, cast (congrArg P.gen (loop_vertex k v hk).symm) p,
      cast (congrArg P.gen (loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ with ht
  have e : t.along k.toSemiMap.toHom = vertexTriple v 1 p q (Or.inl Nat.one_pos) := by
    refine FlowTriple.ext_total ?_ ?_ ?_
    · exact congrArg (Sigma.mk (β := fun n => X.cell n) 1) hk
    · refine total_of_heq (congrArg (fun σ : X.cell 1 => X.toSemiBase.vertex σ) hk) ?_
      exact ((cast_heq _ _).trans (cast_heq _ p)).trans (cast_heq _ p).symm
    · refine total_of_heq (congrArg (fun σ : X.cell 1 => X.toSemiBase.lastVertex σ) hk) ?_
      exact ((cast_heq _ _).trans (cast_heq _ q)).trans (cast_heq _ q).symm
  rw [k.pullback_fmodule]
  show IsEmpty ↥(E.toFlowCategoryDiagram.X.obj (t.along k.toSemiMap.toHom))
  rw [e]
  exact h1

end Resolution

/-! ## Loops over degenerate edges act as the identity in `H⁰` -/

section Main

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

theorem resolution_loop (F : ResolutionFaceData E A ω R)
    (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (resolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    {S : Type} [Ring S] {G : GradedRingStr S}
    (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (Htilde.obj v).carrier ≃ novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (hres : IsResolutionDiagram Htilde carrierEquiv)
    (hdeg : ∀ (v : X.cell 0) (p q : P.gen v), p ≠ q →
      IsEmpty (degenerateFlowSpace E (degenerateSimplex X v) (degenerateSimplex_vertex X v)
        (degenerateSimplex_lastVertex X v) 0 p q) →
      ∀ i : ℕ, IsEmpty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) i p q))
    (hunit : DegenerateDiagonalUnit F) (hlift : boundaryLifting π)
    (k : (resolutionSemiBase F).cell 1) (w : (resolutionSemiBase F).cell 0)
    (p : (resolutionSemiBase F).vertex k = w) (q : (resolutionSemiBase F).lastVertex k = w)
    (hk : ∃ v, π.app 1 k = degLoop X v) :
    ChainHomotopic
      (edgeBetween Htilde.toH0Diagram.obj Htilde.toH0Diagram.edge k p q)
      (ChainMap.id (Htilde.toH0Diagram.obj w)) := by
  obtain ⟨v, hv⟩ := hk
  have hsimp : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex X v 1 :=
    (hπ k).symm.trans hv
  set V := (resolutionSemiBase F).vertex (n := 1) k with hV
  set L := (resolutionSemiBase F).lastVertex (n := 1) k with hL
  have hVz : V.toSemiMap.app 0 (topStdSimplex 0) = v :=
    (F.toSemiMap_face k (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (loop_vertex k v hsimp)
  have hLz : L.toSemiMap.app 0 (topStdSimplex 0) = v :=
    (F.toSemiMap_face k (fun _ => Fin.last 1) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (loop_lastVertex k v hsimp)
  have hbij : Function.Bijective (Htilde.map k).toLinearMap := by
    refine bijective_of_coeff (P := P) (R := R) (v := v) hVz hLz (carrierEquiv V) (carrierEquiv L)
      (Htilde.map k).toLinearMap
      (fun p' q' => twistedCoefficientAt k (topStdSimplex 1)
        (cast (congrArg P.gen
          (F.toSemiMap_face k (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0))) p')
        (cast (congrArg P.gen
          (F.toSemiMap_face k (fun _ => Fin.last 1) (strictMono_fin_one _) (topStdSimplex 0))) q'))
      (fun x q' => hres k x q') (Flows E v) ?_ ?_ ?_ (fun _ _ _ => Flows.trans)
      (fun _ _ => Flows.action_lt) (flows_finite v)
    · intro p'
      simp only [cast_cast]
      have hloop : (resolutionSemiBase F).vertex (n := 1) k =
          (resolutionSemiBase F).lastVertex (n := 1) k := p.trans q.symm
      exact hunit v k hloop hsimp _ _ ((cast_heq _ p').trans (cast_heq _ p').symm)
    · intro p' q' hne h
      simp only [cast_cast] at h
      exact loopCoeff_flows k v hsimp (hdeg v) p' q' hne h
    · intro p' q' h
      simp only [cast_cast] at h
      exact loopCoeff_grade k v hsimp p' q' h
  set K := Htilde.toH0Diagram with hK
  set f := edgeBetween K.obj K.edge k p q with hf
  have hfbij : Function.Bijective f.toHom.toLinearMap := by
    have e : (f.toHom.toLinearMap : (K.obj w).toGradedModule.carrier →
          (K.obj w).toGradedModule.carrier) =
        (fun y => cast (congrArg (fun u => (K.obj u).toGradedModule.carrier) q) y) ∘
          (Htilde.map k).toLinearMap ∘
          (fun x => cast (congrArg (fun u => (K.obj u).toGradedModule.carrier) p.symm) x) := by
      funext x
      rw [hf, edgeBetween_apply]
      rfl
    rw [e]
    exact (Equiv.cast _).bijective.comp (hbij.comp (Equiv.cast _).bijective)
  have hidem : ChainHomotopic (f.comp f) f := by
    have hw : π.app 0 w = v := by
      rw [← p]
      refine (app_vertex π k).trans ?_
      rw [hv]
      exact vertex_degLoop X v
    obtain ⟨σ, -, hfaces⟩ := lift2 hlift (degPoint X v) ![k, k, k] ![w, w, w]
      (fun i => by
        rw [face2_degPoint]
        fin_cases i <;> exact hv)
      (fun i j => by
        fin_cases i <;> fin_cases j <;> first | exact p | exact q)
      (fun j => by
        rw [vertexAt_degPoint]
        fin_cases j <;> exact hw)
    exact triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) p q p q p q
  exact homotopic_id_of_idem (isoOfBijective f hfbij) hidem

end Main

end ImplicitAtlas.Full.FA.DescentAlgebra
end
