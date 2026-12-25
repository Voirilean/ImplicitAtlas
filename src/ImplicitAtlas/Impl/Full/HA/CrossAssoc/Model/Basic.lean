import ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ.Basic

noncomputable section
open CategoryTheory
open scoped NNReal
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push single univ)
open ImplicitAtlas.Full.HA.PointHomology (InSet)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ

namespace ImplicitAtlas.Impl.Full.HA.CrossAssoc.Model

abbrev ModelE (p q r : ℕ) := (Fin (p+1) → ℝ) × (Fin (q+1) → ℝ) × (Fin (r+1) → ℝ)

def modelE_normedAddCommGroup (p q r : ℕ) : NormedAddCommGroup (ModelE p q r) :=
  inferInstance

def modelE_normedSpace (p q r : ℕ) : NormedSpace ℝ (ModelE p q r) :=
  inferInstance

def simplexReal (n : ℕ) : C(Pt n, Fin (n+1) → ℝ) :=
  ⟨fun w i => (w.val i : ℝ), continuous_pi fun i =>
    NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)⟩

def modelIncl (p q r : ℕ) : C((Pt p × Pt q) × Pt r, ModelE p q r) :=
  ⟨fun w => (simplexReal p w.1.1, simplexReal q w.1.2, simplexReal r w.2),
    ((simplexReal p).continuous.comp (continuous_fst.comp continuous_fst)).prod_mk
      (((simplexReal q).continuous.comp (continuous_snd.comp continuous_fst)).prod_mk
        ((simplexReal r).continuous.comp continuous_snd))⟩

def modelInclR (p q r : ℕ) : C(Pt p × (Pt q × Pt r), ModelE p q r) :=
  (simplexReal p).prodMap ((simplexReal q).prodMap (simplexReal r))

def ModelY (p q r : ℕ) : Set (ModelE p q r) :=
  _root_.stdSimplex ℝ (Fin (p+1)) ×ˢ
    (_root_.stdSimplex ℝ (Fin (q+1)) ×ˢ _root_.stdSimplex ℝ (Fin (r+1)))

theorem modelY_convex (p q r : ℕ) : Convex ℝ (ModelY p q r) :=
  (convex_stdSimplex ℝ _).prod ((convex_stdSimplex ℝ _).prod (convex_stdSimplex ℝ _))

theorem simplexReal_mem (n : ℕ) (w : Pt n) :
    simplexReal n w ∈ _root_.stdSimplex ℝ (Fin (n+1)) := by
  change (∀ i, 0 ≤ (w.val i : ℝ)) ∧ ∑ i, (w.val i : ℝ) = 1
  constructor
  · intro i
    exact NNReal.coe_nonneg _
  · rw [← NNReal.coe_sum, w.property, NNReal.coe_one]

theorem modelIncl_mem (p q r : ℕ) (w : (Pt p × Pt q) × Pt r) :
    modelIncl p q r w ∈ ModelY p q r :=
  ⟨simplexReal_mem p w.1.1, simplexReal_mem q w.1.2, simplexReal_mem r w.2⟩

theorem modelInclR_mem (p q r : ℕ) (w : Pt p × (Pt q × Pt r)) :
    modelInclR p q r w ∈ ModelY p q r :=
  ⟨simplexReal_mem p w.1, simplexReal_mem q w.2.1, simplexReal_mem r w.2.2⟩

def modelL (R : Type) [CommRing R] (p q r : ℕ) :
    singularChain R (ModelE p q r) (p+q+r) :=
  push R (p+q+r) (modelIncl p q r)
    (shuffleChain R (p+q) r (shuffleChain R p q (univ R p) (univ R q)) (univ R r))

def modelR (R : Type) [CommRing R] (p q r : ℕ) :
    singularChain R (ModelE p q r) (p+q+r) :=
  cast (congrArg (singularChain R (ModelE p q r)) (Nat.add_assoc p q r).symm)
    (push R (p+(q+r)) (modelInclR p q r)
      (shuffleChain R p (q+r) (univ R p) (shuffleChain R q r (univ R q) (univ R r))))

private theorem full_support (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (n : ℕ) (a : singularChain R X n) : a ∈ supportedOn R Set.univ n := by
  rw [mem_supportedOn]
  intro σ h u
  exact Set.mem_univ _

private theorem cast_supported (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (Y : Set X) {m n : ℕ} (e : m = n) (a : singularChain R X m)
    (ha : a ∈ supportedOn R Y m) :
    cast (congrArg (singularChain R X) e) a ∈ supportedOn R Y n := by
  subst n
  exact ha

theorem modelL_mem (R : Type) [CommRing R] (p q r : ℕ) :
    modelL R p q r ∈ InSet R (ModelY p q r) (p+q+r) := by
  rw [← supportedOn_eq_InSet, modelL]
  exact push_supportedOn R _ (fun w _ => modelIncl_mem p q r w) (full_support R _ _)

theorem modelR_mem (R : Type) [CommRing R] (p q r : ℕ) :
    modelR R p q r ∈ InSet R (ModelY p q r) (p+q+r) := by
  rw [← supportedOn_eq_InSet, modelR]
  refine cast_supported R _ (Nat.add_assoc p q r).symm _ ?_
  exact push_supportedOn R _ (fun w _ => modelInclR_mem p q r w) (full_support R _ _)

end ImplicitAtlas.Impl.Full.HA.CrossAssoc.Model
