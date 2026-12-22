import ImplicitAtlas.Specs.Full.FA.FModuleCompose
import ImplicitAtlas.Specs.Full.FA.FModuleStrata

/-! ## Pardon (7.1.3)–(7.1.7), ordered blocks of tensor factors
The input of each smaller instance of (7.1.6) is a consecutive interval.
Each interval, like the whole tensor word, starts with a tensor unit. -/

noncomputable section
namespace ImplicitAtlas.Full.FA
open CategoryTheory MonoidalCategory FlowFactors
universe v u
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
variable {a b : FlowFactors t}

namespace FlowFactors.Coarsens
variable (c : Coarsens a b)

/-- The extra values beyond the last breakpoint are never used. -/
def cut (i : ℕ) : ℕ :=
  if h : i < b.m + 1 then (c.ιa ⟨i,h⟩).val else a.m

theorem cut_at (i : Fin (b.m + 1)) : c.cut i.val = (c.ιa i).val := by
  simp [cut, i.isLt]

theorem cut_zero : c.cut 0 = 0 := by
  simpa [c.ιa_first] using c.cut_at 0

theorem cut_end : c.cut b.m = a.m := by
  simpa [c.ιa_last] using c.cut_at (Fin.last b.m)

theorem cut_lt (i : Fin b.m) : c.cut i.val < c.cut (i.val + 1) := by
  change c.cut i.castSucc.val < c.cut i.succ.val
  rw [cut_at, cut_at]
  exact c.ιa_mono (Fin.castSucc_lt_succ i)

theorem cut_succ_le (i : ℕ) : c.cut i ≤ c.cut (i+1) := by
  by_cases h : i < b.m
  · exact (c.cut_lt ⟨i,h⟩).le
  by_cases h' : i = b.m
  · subst i
    rw [cut_end]
    simp [cut]
  simp [cut, show ¬i < b.m + 1 by omega, show ¬i+1 < b.m + 1 by omega]

def width (i : Fin b.m) : ℕ := c.cut (i.val + 1) - c.cut i.val

def sourceIndex (i : Fin b.m) (k : Fin (c.width i)) : Fin a.m :=
  ⟨c.cut i.val + k.val, by
    have hk := k.isLt
    unfold width at hk
    have he : c.cut (i.val + 1) ≤ a.m := by
      change c.cut i.succ.val ≤ a.m
      rw [cut_at]
      exact Nat.le_of_lt_succ (c.ιa i.succ).isLt
    omega⟩

/-- The interval between two retained breaks. Positions are all in the
source word; the vertex data are compared through the actual embedding ιj,
even when the corresponding faces of the simplex agree. -/
structure Block (i : Fin b.m) where
  word : FlowFactors (b.factor i)
  size : word.m = c.width i
  length : word.ell = (a.a (c.ιa i.succ)).val - (a.a (c.ιa i.castSucc)).val
  vertices : ∀ (k : Fin (word.ell + 1)) (r : Fin (a.ell + 1)),
    r.val = (a.a (c.ιa i.castSucc)).val + k.val →
    (b.a i.castSucc).val + (word.j k).val = (c.ιj r).val
  breaks : ∀ (k : Fin (word.m + 1)) (r : Fin (a.m + 1)), r.val = c.cut i.val + k.val →
    (a.a (c.ιa i.castSucc)).val + (word.a k).val = (a.a r).val
  labels : ∀ (k : Fin (word.m + 1)) (r : Fin (a.m + 1)), r.val = c.cut i.val + k.val →
    (⟨_, word.label k⟩ : P.total) = ⟨_, a.label r⟩
  factors : ∀ k : Fin word.m, word.factor k = a.factor (c.sourceIndex i (k.cast size))

end FlowFactors.Coarsens

namespace TensorBlocks
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def wordPrefix (X : ℕ → C) (n : ℕ) := tensorFam n (fun i => X i.val)

def part (X : ℕ → C) (l n : ℕ) := wordPrefix (fun k => X (l+k)) n

def split (X : ℕ → C) (l : ℕ) : (n : ℕ) →
    wordPrefix X (l+n) ≅ wordPrefix X l ⊗ part X l n
  | 0 => (ρ_ (wordPrefix X l)).symm
  | n+1 => (tensorRight (X (l+n))).mapIso (split X l n) ≪≫
      α_ (wordPrefix X l) (part X l n) (X (l+n))

def parts (X : ℕ → C) (p : ℕ → ℕ) (i : ℕ) := part X (p i) (p (i+1) - p i)

/-- Strip the last interval, reassociating the prefix inductively. -/
def group (X : ℕ → C) (p : ℕ → ℕ) (h : p 0 = 0) (inc : ∀ i, p i ≤ p (i+1)) :
    (n : ℕ) → wordPrefix X (p n) ≅ wordPrefix (parts X p) n
  | 0 => eqToIso (congrArg (wordPrefix X) h)
  | n+1 =>
    eqToIso (congrArg (wordPrefix X) (Nat.add_sub_of_le (inc n)).symm) ≪≫
    split X (p n) (p (n+1) - p n) ≪≫
    (tensorRight (parts X p n)).mapIso (group X p h inc n)

end TensorBlocks

namespace FModule
open TensorBlocks
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

def blockEntry (a : FlowFactors t) (n : ℕ) : C :=
  if h : n < a.m then W.obj (a.factor ⟨n,h⟩) else 𝟙_ C

theorem blockEntry_at (a : FlowFactors t) (i : Fin a.m) :
    W.blockEntry a i.val = W.obj (a.factor i) := by simp [blockEntry, i.isLt]

theorem prefix_end (a : FlowFactors t) :
    wordPrefix (W.blockEntry a) a.m = W.tensorFactors a :=
  congrArg (tensorFam a.m) (funext (W.blockEntry_at a))

def regroup (c : Coarsens a b) : W.tensorFactors a ≅
    wordPrefix (parts (W.blockEntry a) c.cut) b.m :=
  eqToIso ((W.prefix_end a).symm.trans (congrArg _ c.cut_end.symm)) ≪≫
    TensorBlocks.group (W.blockEntry a) c.cut c.cut_zero c.cut_succ_le b.m

theorem block_tensor (c : Coarsens a b) (i : Fin b.m) (B : c.Block i) :
    parts (W.blockEntry a) c.cut i.val = W.tensorFactors B.word := by
  let Y := fun k : Fin (c.width i) => W.blockEntry a (c.sourceIndex i k).val
  change tensorFam (c.width i) Y = _
  refine (tensorFam_cast B.size Y).trans (congrArg (tensorFam B.word.m) ?_)
  funext k
  exact (W.blockEntry_at a (c.sourceIndex i (k.cast B.size))).trans
    (congrArg W.obj (B.factors k).symm)

/-- The map before specializing to the interval decomposition. -/
def byBlocks (c : Coarsens a b) (B : ∀ i, c.Block i) :
    W.tensorFactors a ⟶ W.tensorFactors b :=
  (W.regroup c).hom ≫
    tensorFamMap b.m (X := fun i => parts (W.blockEntry a) c.cut i.val)
      (Y := fun i => W.obj (b.factor i))
      (fun i => eqToHom (W.block_tensor c i (B i)) ≫ W.compose (B i).word)

/-- For (7.1.7) it suffices to check individual operations on the left
of a block map. The induction uses factorizations only in the proof. -/
theorem diagram_laws_of_steps
    (Φ : ∀ {x y : FlowFactors t}, Coarsens x y → (W.tensorFactors x ⟶ W.tensorFactors y))
    (h₀ : ∀ x, Φ (Coarsens.refl x) = 𝟙 _)
    (h₁ : ∀ {x y z : FlowFactors t} (e : Coarsens x y)
      (he : e.IsProd ∨ e.IsFace) (c : Coarsens y z),
      W.elemStep e he ≫ Φ c = Φ (e.trans c)) :
    ∀ {x y : FlowFactors t} (c : Coarsens x y),
      (Φ c ≫ W.compose y = W.compose x) ∧
      (∀ {z : FlowFactors t} (d : Coarsens y z), Φ c ≫ Φ d = Φ (c.trans d)) := by
  suffices ∀ n : ℕ, ∀ {x y : FlowFactors t} (c : Coarsens x y), x.codim ≤ n →
      (Φ c ≫ W.compose y = W.compose x) ∧
      (∀ {z : FlowFactors t} (d : Coarsens y z), Φ c ≫ Φ d = Φ (c.trans d)) from
    fun {x y} c => this x.codim c le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y c hn
    by_cases h : x = y
    · subst y
      rw [c.witness_unique (Coarsens.refl x), h₀]
      refine ⟨Category.id_comp _, ?_⟩
      intro z d
      rw [Category.id_comp, ((Coarsens.refl x).trans d).witness_unique d]
    obtain ⟨u, ⟨e⟩, ⟨f⟩, he⟩ := exists_single_step c h
    have hstep : e.IsProd ∨ e.IsFace := he
    have hu : u.codim < n := Nat.lt_of_succ_le ((e.codim_elementary hstep).le.trans hn)
    obtain ⟨hcomp, hfun⟩ := ih _ hu f le_rfl
    rw [c.witness_unique (e.trans f), ← h₁ e hstep f]
    constructor
    · rw [Category.assoc, hcomp, W.elemStep_compose e hstep]
    · intro z d
      rw [Category.assoc, hfun d, h₁ e hstep,
        (e.trans (f.trans d)).witness_unique ((e.trans f).trans d)]

end FModule
end ImplicitAtlas.Full.FA
end
