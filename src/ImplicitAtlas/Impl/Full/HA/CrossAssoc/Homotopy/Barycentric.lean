import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Paths

/-!
# The two nested shuffle simplices of one ternary lattice path agree

For a left and a right pair of lattice paths with the same vertex map, the nested shuffle
simplices `(a ⧢ b) ⧢ c` and `a ⧢ (b ⧢ c)` coincide after reassociating the product (Pardon
Rem. 4.2.2 / A.7.2; Mac Lane, *Homology* §VIII.8). Both merge the barycentric coordinates along
the same composite vertex projections: merging twice is merging once along the composite.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

/-- The associativity map `(X × Y) × Z → X × (Y × Z)`. -/
def assocMap (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    C((X × Y) × Z, X × (Y × Z)) :=
  ⟨fun w => (w.1.1, w.1.2, w.2),
    (continuous_fst.comp continuous_fst).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩

/-- Merging barycentric coordinates along `f` and then along `g` is merging along `g ∘ f`. -/
theorem sum_collapse {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (u : α → NNReal) (f : α → β) (g : β → γ) (x : γ) :
    ∑ i : β, (∑ k : α, u k * (if f k = i then 1 else 0)) * (if g i = x then 1 else 0) =
      ∑ k : α, u k * (if g (f k) = x then 1 else 0) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (f k)]
  · rw [if_pos rfl, mul_one]
  · intro i _ hi
    rw [if_neg (Ne.symm hi), mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Evaluating a singular simplex whose degree was transported along an equality. -/
theorem cast_simplex_apply {W : Type} [TopologicalSpace W] {m n : ℕ} (h : m = n)
    (F : C(ImplicitAtlas.Full.HA.stdSimplex m, W)) (u : ImplicitAtlas.Full.HA.stdSimplex n)
    (u' : ImplicitAtlas.Full.HA.stdSimplex m)
    (hu : ∀ k, u'.val k = u.val (Fin.cast (congrArg (· + 1) h) k)) :
    cast (congrArg (fun n => C(ImplicitAtlas.Full.HA.stdSimplex n, W)) h) F u = F u' := by
  subst h
  rw [cast_eq]
  exact congrArg F (Subtype.ext (funext fun k => (hu k).symm))

/-- **The two nested shuffle simplices agree.** -/
theorem simplex_assoc {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p q r : ℕ) (l : LeftPaths p q r) (s : RightPaths p q r)
    (a : C(ImplicitAtlas.Full.HA.stdSimplex p, X))
    (b : C(ImplicitAtlas.Full.HA.stdSimplex q, Y))
    (c : C(ImplicitAtlas.Full.HA.stdSimplex r, Z))
    (hv : ∀ k, leftVertex l k = rightVertex s k) :
    (assocMap X Y Z).comp (shuffleSimplex l.2 (shuffleSimplex l.1 a b) c) =
      cast (congrArg (fun n => C(ImplicitAtlas.Full.HA.stdSimplex n, X × (Y × Z)))
        (Nat.add_assoc p q r).symm)
        (shuffleSimplex s.2 a (shuffleSimplex s.1 b c)) := by
  refine ContinuousMap.ext fun u => ?_
  have hn : p + (q + r) = p + q + r := (Nat.add_assoc p q r).symm
  have hn1 : p + (q + r) + 1 = p + q + r + 1 := congrArg (· + 1) hn
  -- the point `u` with the other parenthesization of its degree
  have hmem : ∑ k : Fin (p + (q + r) + 1), u.val (Fin.cast hn1 k) = 1 := by
    have h : ∑ k : Fin (p + q + r + 1), u.val k = 1 := u.2
    rw [← h]
    exact Equiv.sum_comp (finCongr hn1) (fun k => u.val k)
  obtain ⟨u', hu'⟩ : ∃ u' : ImplicitAtlas.Full.HA.stdSimplex (p + (q + r)),
      ∀ k, u'.val k = u.val (Fin.cast hn1 k) :=
    ⟨⟨fun k => u.val (Fin.cast hn1 k), hmem⟩, fun _ => rfl⟩
  rw [cast_simplex_apply hn _ u u' hu']
  -- reindex the sums over the vertices
  have reindex : ∀ F : Fin (p + (q + r) + 1) → Prop, ∀ [DecidablePred F],
      ∑ k : Fin (p + (q + r) + 1), u'.val k * (if F k then (1 : NNReal) else 0) =
        ∑ k : Fin (p + q + r + 1), u.val k *
          (if F (Fin.cast hn1.symm k) then (1 : NNReal) else 0) := by
    intro F _
    refine Fintype.sum_equiv (finCongr hn1) _ _ fun k => ?_
    rw [hu']
    rfl
  have h1 : ∀ k, (l.1.pos (l.2.pos k).1).1 = (s.2.pos (Fin.cast hn1.symm k)).1 := fun k =>
    congrArg (fun t => t.1) (hv k)
  have h2 : ∀ k, (l.1.pos (l.2.pos k).1).2 =
      (s.1.pos (s.2.pos (Fin.cast hn1.symm k)).2).1 := fun k =>
    congrArg (fun t => t.2.1) (hv k)
  have h3 : ∀ k, (l.2.pos k).2 = (s.1.pos (s.2.pos (Fin.cast hn1.symm k)).2).2 := fun k =>
    congrArg (fun t => t.2.2) (hv k)
  have ea : (pathSimplex l.1 (pathSimplex l.2 u).1).1 = (pathSimplex s.2 u').1 := by
    refine Subtype.ext (funext fun x => ?_)
    show ∑ i, (∑ k, u.val k * (if (l.2.pos k).1 = i then 1 else 0)) *
        (if (l.1.pos i).1 = x then 1 else 0) =
      ∑ k, u'.val k * (if (s.2.pos k).1 = x then 1 else 0)
    rw [sum_collapse u.val (fun k => (l.2.pos k).1) (fun i => (l.1.pos i).1) x,
      ]
    have e := reindex (fun k => (s.2.pos k).1 = x)
    beta_reduce at e
    refine Eq.trans ?_ e.symm
    exact Finset.sum_congr rfl fun k _ => by rw [h1]
  have eb : (pathSimplex l.1 (pathSimplex l.2 u).1).2 =
      (pathSimplex s.1 (pathSimplex s.2 u').2).1 := by
    refine Subtype.ext (funext fun y => ?_)
    show ∑ i, (∑ k, u.val k * (if (l.2.pos k).1 = i then 1 else 0)) *
        (if (l.1.pos i).2 = y then 1 else 0) =
      ∑ j, (∑ k, u'.val k * (if (s.2.pos k).2 = j then 1 else 0)) *
        (if (s.1.pos j).1 = y then 1 else 0)
    rw [sum_collapse u.val (fun k => (l.2.pos k).1) (fun i => (l.1.pos i).2) y,
      sum_collapse u'.val (fun k => (s.2.pos k).2) (fun j => (s.1.pos j).1) y,
      ]
    have e := reindex (fun k => (s.1.pos (s.2.pos k).2).1 = y)
    beta_reduce at e
    refine Eq.trans ?_ e.symm
    exact Finset.sum_congr rfl fun k _ => by rw [h2]
  have ec : (pathSimplex l.2 u).2 = (pathSimplex s.1 (pathSimplex s.2 u').2).2 := by
    refine Subtype.ext (funext fun z => ?_)
    show ∑ k, u.val k * (if (l.2.pos k).2 = z then 1 else 0) =
      ∑ j, (∑ k, u'.val k * (if (s.2.pos k).2 = j then 1 else 0)) *
        (if (s.1.pos j).2 = z then 1 else 0)
    rw [sum_collapse u'.val (fun k => (s.2.pos k).2) (fun j => (s.1.pos j).2) z,
      ]
    have e := reindex (fun k => (s.1.pos (s.2.pos k).2).2 = z)
    beta_reduce at e
    refine Eq.trans ?_ e.symm
    exact Finset.sum_congr rfl fun k _ => by rw [h3]
  change (a (pathSimplex l.1 (pathSimplex l.2 u).1).1,
      b (pathSimplex l.1 (pathSimplex l.2 u).1).2, c (pathSimplex l.2 u).2) =
    (a (pathSimplex s.2 u').1, b (pathSimplex s.1 (pathSimplex s.2 u').2).1,
      c (pathSimplex s.1 (pathSimplex s.2 u').2).2)
  rw [ea, eb, ec]

end ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy

end
