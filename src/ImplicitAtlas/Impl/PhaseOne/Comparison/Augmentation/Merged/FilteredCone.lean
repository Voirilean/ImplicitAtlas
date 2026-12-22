import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Bridge.Homology

/-!
# A filtered-cone criterion for bijectivity on homology

Pardon, arXiv:1309.2370, Proposition A.4.14 (p. 122): the mapping cone of a chain map `f : K ⟶ L`
is acyclic as soon as it carries a finite filtration whose graded pieces are acyclic.  We state
this elementwise: the hypothesis `hgr` is that every cone cocycle supported on filtration level
`≥ k` has a primitive modulo level `≥ k + 1`.  A downward induction on `k` gives a primitive
of every cone cocycle, which is the hypothesis of
`homologyMap_bijective_of_cycle_bounds` (P03A).
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem homologyMap_bijective_of_filtered
    {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : K ⟶ L) (N : ℕ)
    (FK : ℕ → (q : ℤ) → Submodule ℚ (K.X q)) (FL : ℕ → (q : ℤ) → Submodule ℚ (L.X q))
    (h0K : ∀ (q : ℤ) (z : K.X q), z ∈ FK 0 q) (h0L : ∀ (q : ℤ) (x : L.X q), x ∈ FL 0 q)
    (hNK : ∀ (q : ℤ) (z : K.X q), z ∈ FK N q → z = 0)
    (hNL : ∀ (q : ℤ) (x : L.X q), x ∈ FL N q → x = 0)
    (hgr : ∀ k, k < N → ∀ (a : ℤ) (z : K.X (a + 1)) (x : L.X a),
      z ∈ FK k (a + 1) → x ∈ FL k a → K.d (a + 1) (a + 1 + 1) z = 0 →
      L.d a (a + 1) x = f.f (a + 1) z →
      ∃ (y : K.X a) (w : L.X (a - 1)), K.d a (a + 1) y - z ∈ FK (k + 1) (a + 1) ∧
        f.f a y + L.d (a - 1) a w - x ∈ FL (k + 1) a)
    (q : ℤ) : Function.Bijective ((HomologicalComplex.homologyMap f q).hom) := by
  have ddK : ∀ (i j k : ℤ) (y : K.X i), K.d j k (K.d i j y) = 0 := by
    intro i j k y
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    simp
  have ddL : ∀ (i j k : ℤ) (y : L.X i), L.d j k (L.d i j y) = 0 := by
    intro i j k y
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    simp
  have fcomm : ∀ (i j : ℤ) (y : K.X i), L.d i j (f.f i y) = f.f j (K.d i j y) := by
    intro i j y
    rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
  -- the inductive step
  have hstep : ∀ k, k < N →
      (∀ (a : ℤ) (z : K.X (a + 1)) (x : L.X a), z ∈ FK (k + 1) (a + 1) → x ∈ FL (k + 1) a →
        K.d (a + 1) (a + 1 + 1) z = 0 → L.d a (a + 1) x = f.f (a + 1) z →
        ∃ (y : K.X a) (w : L.X (a - 1)), K.d a (a + 1) y = z ∧ f.f a y + L.d (a - 1) a w = x) →
      (∀ (a : ℤ) (z : K.X (a + 1)) (x : L.X a), z ∈ FK k (a + 1) → x ∈ FL k a →
        K.d (a + 1) (a + 1 + 1) z = 0 → L.d a (a + 1) x = f.f (a + 1) z →
        ∃ (y : K.X a) (w : L.X (a - 1)), K.d a (a + 1) y = z ∧ f.f a y + L.d (a - 1) a w = x) := by
    intro k hk hP a z x hz hx hdz hdx
    obtain ⟨y₀, w₀, h1, h2⟩ := hgr k hk a z x hz hx hdz hdx
    have hz' : z - K.d a (a + 1) y₀ ∈ FK (k + 1) (a + 1) := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ h1
    have hx' : x - (f.f a y₀ + L.d (a - 1) a w₀) ∈ FL (k + 1) a := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ h2
    have hdz' : K.d (a + 1) (a + 1 + 1) (z - K.d a (a + 1) y₀) = 0 := by
      rw [map_sub, hdz, ddK, sub_zero]
    have hdx' : L.d a (a + 1) (x - (f.f a y₀ + L.d (a - 1) a w₀)) =
        f.f (a + 1) (z - K.d a (a + 1) y₀) := by
      rw [map_sub, map_add, hdx, ddL, fcomm, add_zero, map_sub]
    obtain ⟨y₁, w₁, h3, h4⟩ := hP a _ _ hz' hx' hdz' hdx'
    refine ⟨y₀ + y₁, w₀ + w₁, ?_, ?_⟩
    · rw [map_add, h3]
      abel
    · rw [map_add, map_add]
      calc f.f a y₀ + f.f a y₁ + (L.d (a - 1) a w₀ + L.d (a - 1) a w₁)
          = (f.f a y₀ + L.d (a - 1) a w₀) + (f.f a y₁ + L.d (a - 1) a w₁) := by abel
        _ = x := by rw [h4]; abel
  -- downward induction
  have hdown : ∀ j, j ≤ N →
      ∀ (a : ℤ) (z : K.X (a + 1)) (x : L.X a), z ∈ FK (N - j) (a + 1) → x ∈ FL (N - j) a →
        K.d (a + 1) (a + 1 + 1) z = 0 → L.d a (a + 1) x = f.f (a + 1) z →
        ∃ (y : K.X a) (w : L.X (a - 1)), K.d a (a + 1) y = z ∧ f.f a y + L.d (a - 1) a w = x := by
    intro j
    induction j with
    | zero =>
      intro _ a z x hz hx _ _
      rw [Nat.sub_zero] at hz hx
      have h1 := hNK _ z hz
      have h2 := hNL _ x hx
      subst h1
      subst h2
      exact ⟨0, 0, by simp, by simp⟩
    | succ j ih =>
      intro hj
      have e : N - (j + 1) + 1 = N - j := by omega
      have h := hstep (N - (j + 1)) (by omega) (by rw [e]; exact ih (by omega))
      exact h
  have hP0 : ∀ (a : ℤ) (z : K.X (a + 1)) (x : L.X a),
      K.d (a + 1) (a + 1 + 1) z = 0 → L.d a (a + 1) x = f.f (a + 1) z →
      ∃ (y : K.X a) (w : L.X (a - 1)), K.d a (a + 1) y = z ∧ f.f a y + L.d (a - 1) a w = x := by
    intro a z x hdz hdx
    have := hdown N le_rfl a z x (by rw [Nat.sub_self]; exact h0K _ z)
      (by rw [Nat.sub_self]; exact h0L _ x) hdz hdx
    exact this
  have hP : ∀ (a b : ℤ), a + 1 = b → ∀ (z : K.X b) (x : L.X a),
      K.d b (b + 1) z = 0 → L.d a b x = f.f b z →
      ∃ (y : K.X a) (w : L.X (a - 1)), K.d a b y = z ∧ f.f a y + L.d (a - 1) a w = x := by
    intro a b hab
    subst hab
    exact hP0 a
  refine homologyMap_bijective_of_cycle_bounds f q ?_ ?_
  · intro z hz hex
    obtain ⟨x, hx⟩ := hex
    obtain ⟨y, w, hy, _⟩ := hP (q - 1) q (by omega) z x hz hx
    exact ⟨y, hy⟩
  · intro x hx
    obtain ⟨y, w, hy, hw⟩ := hP q (q + 1) rfl 0 x (by simp) (by rw [hx, map_zero])
    exact ⟨y, w, by simpa using hy, by rw [add_comm]; exact hw⟩

end ImplicitAtlas.PhaseOne
end
