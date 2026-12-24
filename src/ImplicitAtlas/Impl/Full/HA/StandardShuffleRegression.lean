import ImplicitAtlas.Impl.Full.VA.ShuffleAlternatingFaces
import ImplicitAtlas.Specs.Full.VA.ExteriorTwistedShuffle

/-! The old unnormalized relative shuffle fails the standard Leibniz law over rational coefficients. The standard corrected product obeys it. -/

open CategoryTheory AlgebraicTopology
open ImplicitAtlas.Full ImplicitAtlas.Full.HA
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.HA.StandardShuffleRegression

def ReverseShuffleLeibniz (R : Type) [CommRing R] : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y),
    (∀ (p q : ℕ) (a : ↑((singularPair R A).X (p + 1))) (b : ↑((singularPair R B).X (q + 1))),
        ((singularPair R (relativeShuffleSet A B)).d (p + 1 + (q + 1)) (p + 1 + q)).hom'
          (relativeShuffleReverse R A B (p + 1) (q + 1) a b)
        = (relCast R (congrArg (singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X
              ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm))
            (relativeShuffleReverse R A B p (q + 1) (((singularPair R A).d (p + 1) p).hom' a) b) :
            ↑((singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (p + 1 + q)))
          + (-1 : R) ^ (p + 1) •
            relativeShuffleReverse R A B (p + 1) q a (((singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (q : ℕ) (a : ↑((singularPair R A).X 0)) (b : ↑((singularPair R B).X (q + 1))),
        ((singularPair R (relativeShuffleSet A B)).d (0 + (q + 1)) (0 + q)).hom'
          (relativeShuffleReverse R A B 0 (q + 1) a b)
        = relativeShuffleReverse R A B 0 q a (((singularPair R B).d (q + 1) q).hom' b))
    ∧ (∀ (p : ℕ) (a : ↑((singularPair R A).X (p + 1))) (b : ↑((singularPair R B).X 0)),
        ((singularPair R (relativeShuffleSet A B)).d (p + 1 + 0) p).hom'
          (relativeShuffleReverse R A B (p + 1) 0 a b)
        = relCast R (congrArg (singularPair R ((A ×ˢ (Set.univ : Set Y)) ∪ ((Set.univ : Set X) ×ˢ B))).X (Nat.add_zero p))
            (relativeShuffleReverse R A B p 0 (((singularPair R A).d (p + 1) p).hom' a) b))


abbrev I : Type := HA.stdSimplex 1

def vtx (n : ℕ) (j : Fin (n+1)) : HA.stdSimplex n :=
  ⟨fun k : Fin (n+1) => if k = j then 1 else 0, by
    show (∑ k : Fin (n+1), (if k = j then (1 : NNReal) else 0)) = 1
    simp⟩

theorem pathBary_vtx {p q r : ℕ} (π : LatticePath p q) (w : Fin (p+q+1) → Fin (r+1))
    (i : Fin (r+1)) (j : Fin (p+q+1)) :
    pathBary π w i (vtx (p+q) j) = if w j = i then 1 else 0 := by
  show (∑ k : Fin (p+q+1), (if k = j then (1 : NNReal) else 0) * (if w k = i then 1 else 0)) = _
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl, one_mul]
  · intro k _ hk
    rw [if_neg hk, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem face_point (i : Fin 2) (p : HA.stdSimplex 0) :
    SimplexCategory.toTop.map (SimplexCategory.δ i) p = vtx 1 (i.succAbove 0) := by
  have hp : p.val (0 : Fin 1) = 1 := by
    have h : (∑ k : Fin 1, p.val k) = 1 := p.2
    simpa using h
  refine Subtype.ext (funext fun j : Fin 2 => ?_)
  rw [ImplicitAtlas.Full.VA.AffineFaces.toTop_val]
  show (∑ k ∈ Finset.univ.filter (fun k : Fin 1 => i.succAbove k = j), p.val k) =
    if j = i.succAbove 0 then 1 else 0
  rw [Finset.sum_filter, Fin.sum_univ_one, hp]
  simp [eq_comm]

def path10 : LatticePath 1 0 where
  pos := ![(0, 0), (1, 0)]
  start := rfl
  stop := rfl
  step := fun k => by
    fin_cases k
    exact Or.inl ⟨rfl, rfl⟩

def path01 : LatticePath 0 1 where
  pos := ![(0, 0), (0, 1)]
  start := rfl
  stop := rfl
  step := fun k => by
    fin_cases k
    exact Or.inr ⟨rfl, rfl⟩

theorem sub10 : Subsingleton (LatticePath 1 0) := ⟨fun a b => by
  have h : a.pos = b.pos := by
    funext k
    have hk : ∀ k : Fin (1+0+1), k = 0 ∨ k = Fin.last (1+0) := by decide
    rcases hk k with rfl | rfl
    · rw [a.start, b.start]
    · rw [a.stop, b.stop]
  cases a; cases b; simp only at h; subst h; rfl⟩

theorem sub01 : Subsingleton (LatticePath 0 1) := ⟨fun a b => by
  have h : a.pos = b.pos := by
    funext k
    have hk : ∀ k : Fin (0+1+1), k = 0 ∨ k = Fin.last (0+1) := by decide
    rcases hk k with rfl | rfl
    · rw [a.start, b.start]
    · rw [a.stop, b.stop]
  cases a; cases b; simp only at h; subst h; rfl⟩

theorem vtx_ne : vtx 1 1 ≠ vtx 1 0 := fun h => by
  have := congrArg (fun z : HA.stdSimplex 1 => z.val (1 : Fin 2)) h
  simp [vtx] at this

abbrev E : Set I := ∅

def σ : C(HA.stdSimplex (0+1), I) := ContinuousMap.id _

def τ (i : Fin 2) : C(HA.stdSimplex 0, I) := σ.comp (SimplexCategory.toTop.map (SimplexCategory.δ i))

def sU (i : Fin 2) : C(HA.stdSimplex (0+1+0), I × I) := shuffleSimplex (p := 0) (q := 1) path01 (τ i) σ

def sW (i : Fin 2) : C(HA.stdSimplex (0+1+0), I × I) := shuffleSimplex (p := 1) (q := 0) path10 σ (τ i)

open Classical in
def χ (s : C(HA.stdSimplex (0+1+0), I × I)) : ℚ := if ∀ u, (s u).2 = vtx 1 0 then 1 else 0

theorem χ_sU (i : Fin 2) : χ (sU i) = 0 := by
  unfold χ
  rw [if_neg]
  intro h
  have h1 : (pathSimplex path01 (vtx (0+1) 1)).2 = vtx 1 0 := h (vtx (0+1) 1)
  have h2 := congrArg (fun z : HA.stdSimplex 1 => z.val (1 : Fin 2)) h1
  have h3 : pathBary path01 (fun k => (path01.pos k).2) (1 : Fin 2) (vtx (0+1) 1) =
      (vtx 1 0).val (1 : Fin 2) := h2
  rw [pathBary_vtx] at h3
  simp [path01, vtx] at h3

theorem χ_sW (i : Fin 2) : χ (sW i) = if i = 1 then 1 else 0 := by
  have hpt : ∀ u, ((sW i) u).2 = vtx 1 (i.succAbove 0) := by
    intro u
    show SimplexCategory.toTop.map (SimplexCategory.δ i) (pathSimplex path10 u).2 = _
    exact face_point i _
  unfold χ
  fin_cases i
  · rw [if_neg, if_neg (by decide)]
    intro h
    have h1 := (hpt (vtx _ 0)).symm.trans (h (vtx _ 0))
    exact vtx_ne h1
  · rw [if_pos, if_pos (by decide)]
    intro u
    exact hpt u

theorem prC_injective (n : ℕ) (x : HA.singularChain ℚ (I × I) n)
    (hx : ((singularPairProj ℚ (relativeShuffleSet E E)).f n).hom' x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := singularPairProj_ker_le_range ℚ (relativeShuffleSet E E) n x hx
  have he : IsEmpty C(HA.stdSimplex n, ↥(relativeShuffleSet E E)) := ⟨fun f => by
    have := (f (vtx n 0)).2
    simp [relativeShuffleSet, E] at this⟩
  have hz : z = 0 := by
    have : Subsingleton (HA.singularChain ℚ ↥(relativeShuffleSet E E) n) :=
      inferInstanceAs (Subsingleton (C(HA.stdSimplex n, ↥(relativeShuffleSet E E)) →₀ ℚ))
    exact Subsingleton.elim _ _
  rw [hz, map_zero]

abbrev prA (n : ℕ) (x : HA.singularChain ℚ I n) : ↑((singularPair ℚ E).X n) :=
  ((singularPairProj ℚ E).f n).hom' x

abbrev prC (n : ℕ) (x : HA.singularChain ℚ (I × I) n) :
    ↑((singularPair ℚ (relativeShuffleSet E E)).X n) :=
  ((singularPairProj ℚ (relativeShuffleSet E E)).f n).hom' x

abbrev a : ↑((singularPair ℚ E).X (0+1)) := prA (0+1) (Finsupp.single σ 1)

theorem da : ((singularPair ℚ E).d (0+1) 0).hom' a =
    prA 0 (Finsupp.single (τ 0) 1) - prA 0 (Finsupp.single (τ 1) 1) := by
  refine (ImplicitAtlas.Full.VA.OnGenerators.pair_d_single ℚ E 0 σ 1).trans ?_
  rw [Fin.sum_univ_two]
  simp [sub_eq_add_neg, τ]

theorem inv01 : path01.invCount = 0 := by
  unfold LatticePath.invCount
  simp [path01]

theorem inv10 : path10.invCount = 0 := by
  unfold LatticePath.invCount
  simp [path10]

theorem relU (i : Fin 2) :
    relativeShuffleReverse ℚ E E 0 (0+1) (prA 0 (Finsupp.single (τ i) 1)) a =
      prC (0+(0+1)) (Finsupp.single (sU i) 1) := by
  haveI := sub01
  refine (relativeShuffleReverse_apply_single ℚ E E 0 (0+1) (τ i) σ 1 1).trans ?_
  rw [Fintype.sum_subsingleton _ path01, inv01, pow_zero, mul_one, mul_one]
  rfl

theorem relW (i : Fin 2) :
    relativeShuffleReverse ℚ E E (0+1) 0 a (prA 0 (Finsupp.single (τ i) 1)) =
      prC (0+1+0) (Finsupp.single (sW i) 1) := by
  haveI := sub10
  refine (relativeShuffleReverse_apply_single ℚ E E (0+1) 0 σ (τ i) 1 1).trans ?_
  rw [Fintype.sum_subsingleton _ path10, inv10, pow_zero, mul_one, mul_one]
  rfl

def cU : C(HA.stdSimplex (0+1+0), I × I) →₀ ℚ := Finsupp.single (sU 0) 1 - Finsupp.single (sU 1) 1

def cW : C(HA.stdSimplex (0+1+0), I × I) →₀ ℚ := Finsupp.single (sW 0) 1 - Finsupp.single (sW 1) 1

theorem not_relativeShuffleLeibniz_rat : ¬ ReverseShuffleLeibniz ℚ := by
  intro h
  have h1 := (h (X := I) (Y := I) E E).1 0 0 a a
  have h2 := ImplicitAtlas.Full.VA.shuffle_positive_generators_reverse_normalized ℚ (X := I) (Y := I) E E 0 0 σ σ 1 1
  simp only [zero_add, mul_one, mul_zero, zero_mul, pow_zero, pow_one, LinearMap.smul_apply,
    one_smul, neg_one_smul, map_neg, LinearMap.neg_apply] at h1 h2
  have hDD := eq_neg_iff_add_eq_zero.mp (h1.trans h2.symm)
  rw [h1] at hDD
  have hU : relCast ℚ (congrArg (singularPair ℚ ((E ×ˢ (Set.univ : Set I)) ∪ ((Set.univ : Set I) ×ˢ E))).X
        ((Nat.add_assoc 0 0 1).symm.trans (Nat.add_right_comm 0 1 0).symm))
      (relativeShuffleReverse ℚ E E 0 (0+1) (((singularPair ℚ E).d (0+1) 0).hom' a) a) =
      prC (0+1+0) cU := by
    change relativeShuffleReverse ℚ E E 0 (0+1) (((singularPair ℚ E).d (0+1) 0).hom' a) a = _
    rw [da, map_sub, LinearMap.sub_apply, relU, relU]
    exact (map_sub ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom'
      (Finsupp.single (sU 0) 1) (Finsupp.single (sU 1) 1)).symm
  have hW : relativeShuffleReverse ℚ E E (0+1) 0 a (((singularPair ℚ E).d (0+1) 0).hom' a) =
      prC (0+1+0) cW := by
    rw [da, map_sub, relW, relW]
    exact (map_sub ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom'
      (Finsupp.single (sW 0) 1) (Finsupp.single (sW 1) 1)).symm
  have e : prC (0+1+0) (cU - cW) = prC (0+1+0) cU + -prC (0+1+0) cW := by
    rw [← sub_eq_add_neg]
    exact map_sub ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom' cU cW
  have key2 : prC (0+1+0) (cU - cW) + prC (0+1+0) (cU - cW) = 0 := by
    rw [e, ← hU, ← hW]
    exact hDD
  have h0 : (cU - cW) + (cU - cW) = 0 :=
    prC_injective (0+1+0) ((cU - cW) + (cU - cW))
      ((map_add ((singularPairProj ℚ (relativeShuffleSet E E)).f (0+1+0)).hom'
        (cU - cW) (cU - cW)).trans key2)
  have h3 := congrArg (fun z : C(HA.stdSimplex (0+1+0), I × I) →₀ ℚ =>
    Finsupp.linearCombination ℚ χ z) h0
  simp [cU, cW, χ_sU, χ_sW, Finsupp.linearCombination_single] at h3


/-- All degrees, including the zero-degree endpoints, now use the genuine oriented product. -/
theorem standard_relative_leibniz (R : Type) [CommRing R] : HA.RelativeShuffleLeibniz R :=
  ImplicitAtlas.Full.VA.adjoin_shuffle_boundary R

/-- The same degree one simplices that refute the old reverse convention satisfy
    the actual positive-degree law under the corrected product. -/
theorem standard_d11 :
    ((singularPair ℚ (relativeShuffleSet E E)).d 2 1).hom' (relativeShuffle ℚ E E 1 1 a a) =
      relativeShuffle ℚ E E 0 1 (((singularPair ℚ E).d 1 0).hom' a) a -
      relativeShuffle ℚ E E 1 0 a (((singularPair ℚ E).d 1 0).hom' a) := by
  simpa [relCast, sub_eq_add_neg] using (standard_relative_leibniz ℚ E E).1 0 0 a a

/-- The previously sign-corrected twisted product is unchanged after moving the
normalization into the public chain product. -/
theorem adjoinRaw_preserved {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (R : Type) [CommRing R] (S : Set ι) [Fintype ↥S]
    {Y : Type} [TopologicalSpace Y] (Z : Set Y) (p q : ℕ) :
    VA.adjoinRaw L R S Z p q = VA.TwistedShuffle.tensorPair
      (((-1 : R) ^ (p*q)) • relativeShuffleReverse R Z
        ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))) p q)
      (VA.adjoinDual L R S) := rfl

end ImplicitAtlas.Full.HA.StandardShuffleRegression
end

