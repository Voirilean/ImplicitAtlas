import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.RefineIndep
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedConeSequence.Colimit

/-!
# The directed system of compact Čech cohomology over covers

The finite compact covers of `X`, ordered by refinement, form a directed system.  We identify
`compactCechH F q` with the colimit `(coverSys F q).Colim` of this system, and deduce that
exactness of a pair of maps on every cover passes to exactness on `compactCechH`.
-/

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-! ## The directed set of covers -/

/-- Refinement maps from one cover to another. -/
abbrev Rf (a b : CoverIndex X) : Type := {f : Fin b.1 → Fin a.1 // a.2.Refines b.2 f}

/-- The common refinement by pairwise intersections. -/
def meetCover (a b : CoverIndex X) : CoverIndex X :=
  ⟨a.1 * b.1,
    { piece := fun k =>
        ⟨(a.2.piece (finProdFinEquiv.symm k).1).1 ∩ (b.2.piece (finProdFinEquiv.symm k).2).1,
          (a.2.piece _).2.inter (b.2.piece _).2⟩
      cover := fun x => by
        obtain ⟨i, hi⟩ := a.2.cover x
        obtain ⟨j, hj⟩ := b.2.cover x
        refine ⟨finProdFinEquiv (i, j), ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact ⟨hi, hj⟩ }⟩

theorem meet_dir (a b : CoverIndex X) : ∃ c, Nonempty (Rf a c) ∧ Nonempty (Rf b c) :=
  ⟨meetCover a b, ⟨⟨fun k => (finProdFinEquiv.symm k).1, fun _ _ h => h.1⟩⟩,
    ⟨⟨fun k => (finProdFinEquiv.symm k).2, fun _ _ h => h.2⟩⟩⟩

theorem cover_ne : Nonempty (CoverIndex X) :=
  ⟨⟨1, { piece := fun _ => ⟨Set.univ, isCompact_univ⟩
         cover := fun x => ⟨0, Set.mem_univ x⟩ }⟩⟩

def rfComp {a b c : CoverIndex X} (f : Rf a b) (g : Rf b c) : Rf a c :=
  ⟨f.1 ∘ g.1, fun j => (g.2 j).trans (f.2 (g.1 j))⟩

def rfId (a : CoverIndex X) : Rf a a := ⟨id, fun _ => Set.Subset.refl _⟩

/-! ## Functoriality of the refinement map -/

variable {n m k : ℕ}

theorem cechRefine_comp (C : CompactCover X n) (D : CompactCover X m) (E : CompactCover X k)
    (f : Fin m → Fin n) (g : Fin k → Fin m) (hf : C.Refines D f) (hg : D.Refines E g)
    (hfg : C.Refines E (f ∘ g)) (F : KComplex R X) :
    cechRefine C D f hf F ≫ cechRefine D E g hg F = cechRefine C E (f ∘ g) hfg F := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext p
  have hL : ((cechRefine C D f hf F ≫ cechRefine D E g hg F).f q x) p =
      refineCol D E g hg F p (q - (p : ℤ))
        (refineCol C D f hf F p (q - (p : ℤ)) (x p)) := by
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
    -- the composite is the componentwise composite
    show ((cechRefine D E g hg F).f q ((cechRefine C D f hf F).f q x)) p = _
    rw [cechRefine_f_apply, cechRefine_f_apply]
  rw [hL, refineCol_comp C D E f g hf hg hfg F p (q - (p : ℤ)) (x p)]
  exact (cechRefine_f_apply C E (f ∘ g) hfg F q x p).symm

theorem cechRefine_id (C : CompactCover X n) (h : C.Refines C id) (F : KComplex R X) :
    cechRefine C C id h F = 𝟙 (compactTotal C F) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext p
  rw [cechRefine_f_apply, refineCol_id C h F p (q - (p : ℤ)) (x p)]
  rfl

/-! ## The directed system and its colimit -/

/-- The directed system of compact Čech cohomology groups of `F` in degree `q`. -/
def coverSys (F : KComplex R X) (q : ℤ) :
    Sys R (CoverIndex X) (Rf (X := X)) (fun i => ↥((compactTotal i.2 F).homology q)) where
  T i j f := (HomologicalComplex.homologyMap (cechRefine i.2 j.2 f.1 f.2 F) q).hom
  ne := cover_ne
  dir := meet_dir
  indep := fun i j f g => by
    exact congrArg (fun φ : (compactTotal i.2 F).homology q ⟶
        (compactTotal j.2 F).homology q => ModuleCat.Hom.hom φ)
      (cechRefine_homologyMap_eq i.2 j.2 f.1 g.1 f.2 g.2 F q)
  comp := fun i j l f g => by
    refine ⟨rfComp f g, ?_⟩
    apply LinearMap.ext
    intro x
    change (HomologicalComplex.homologyMap (cechRefine i.2 l.2 (rfComp f g).1 (rfComp f g).2 F) q).hom x =
      (HomologicalComplex.homologyMap (cechRefine j.2 l.2 g.1 g.2 F) q).hom
        ((HomologicalComplex.homologyMap (cechRefine i.2 j.2 f.1 f.2 F) q).hom x)
    rw [show cechRefine i.2 l.2 (rfComp f g).1 (rfComp f g).2 F =
        cechRefine i.2 j.2 f.1 f.2 F ≫ cechRefine j.2 l.2 g.1 g.2 F from
      (cechRefine_comp i.2 j.2 l.2 f.1 g.1 f.2 g.2 (rfComp f g).2 F).symm]
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  idn := fun i => by
    refine ⟨rfId i, ?_⟩
    change (HomologicalComplex.homologyMap (cechRefine i.2 i.2 id (rfId i).2 F) q).hom = LinearMap.id
    rw [cechRefine_id i.2 (rfId i).2 F, HomologicalComplex.homologyMap_id]
    rfl

/-- The inclusion of the summand of a cover in the direct sum, in the form of `coverIn`. -/
theorem coverIn_lof (F : KComplex R X) (q : ℤ) (a : CoverIndex X)
    (x : ((compactTotal a.2 F).homology q : Type)) (d : DecidableEq (CoverIndex X)) :
    coverIn F q a.2 x =
      @DirectSum.lof R _ (CoverIndex X)
        (fun i : CoverIndex X => ((compactTotal i.2 F).homology q : Type)) _ _ d a x := by
  have h : ∀ d' : DecidableEq (CoverIndex X),
      @DirectSum.lof R _ (CoverIndex X)
        (fun i : CoverIndex X => ((compactTotal i.2 F).homology q : Type)) _ _ d' a x =
        @DirectSum.lof R _ (CoverIndex X)
          (fun i : CoverIndex X => ((compactTotal i.2 F).homology q : Type)) _ _ d a x := by
    intro d'
    rw [Subsingleton.elim d' d]
  exact h _

/-- Compact Čech cohomology is the colimit over covers. -/
def eqvH (F : KComplex R X) (q : ℤ) :
    compactCechH F q ≃ₗ[R] (coverSys F q).Colim :=
  Submodule.quotEquivOfEq (R := R) (M := sumCovers F q) (refinementRelations F q)
    (coverSys F q).rel
    (by
      refine congrArg (Submodule.span R) (Set.ext fun v => ?_)
      constructor
      · rintro ⟨k, l, C, D, f, h, x, rfl⟩
        refine ⟨⟨k, C⟩, ⟨l, D⟩, ⟨f, h⟩, x, ?_⟩
        exact congrArg₂ (· - ·) (coverIn_lof F q ⟨k, C⟩ x _) (coverIn_lof F q ⟨l, D⟩ _ _)
      · rintro ⟨i, j, f, x, rfl⟩
        refine ⟨i.1, j.1, i.2, j.2, f.1, f.2, x, ?_⟩
        exact (congrArg₂ (· - ·) (coverIn_lof F q i x _) (coverIn_lof F q j _ _)).symm)

theorem eqvH_symm_ι (F : KComplex R X) (q : ℤ) (a : CoverIndex X)
    (x : ((compactTotal a.2 F).homology q : Type)) :
    (eqvH F q).symm ((coverSys F q).ι a x) =
      (refinementRelations F q).mkQ (coverIn F q a.2 x) :=
  congrArg (refinementRelations F q).mkQ (coverIn_lof F q a x _).symm

/-- Naturality of the identification with the directed colimit. -/
theorem eqvH_coefficient (F G : KComplex R X) (u : KArrow F G) (q : ℤ)
    (z : compactCechH F q) :
    (eqvH G q) (coefficient u q z) =
      (coverSys F q).map (coverSys G q)
        (fun i => (HomologicalComplex.homologyMap (cechCoeffMap i.2 u) q).hom)
        (fun i j f x => CechCoeffAux.homologyMap_coeff_refine u i.2 j.2 f.1 f.2 q x)
        ((eqvH F q) z) := by
  obtain ⟨i, x, hx⟩ := (coverSys F q).exists_rep ((eqvH F q) z)
  have hz : z = (eqvH F q).symm ((coverSys F q).ι i x) := by
    rw [← hx, LinearEquiv.symm_apply_apply]
  have hι : ∀ (H : KComplex R X) (y : ((compactTotal i.2 H).homology q : Type)),
      (eqvH H q) ((refinementRelations H q).mkQ (coverIn H q i.2 y)) =
        (coverSys H q).ι i y := by
    intro H y
    rw [← eqvH_symm_ι H q i y]
    exact LinearEquiv.apply_symm_apply (eqvH H q) _
  rw [hz, eqvH_symm_ι, cechHMap_in]
  rw [hι G, hι F]
  rw [Sys.map_ι]

/-! ## Exactness of directed colimits -/

/-- Pointwise exactness of a pair of natural families passes to their maps on the colimits. -/
theorem exact_map_of_pointwise {I : Type} {Hom : I → I → Type} {V V' V'' : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    [∀ i, AddCommGroup (V'' i)] [∀ i, Module R (V'' i)]
    (S : Sys R I Hom V) (S' : Sys R I Hom V') (S'' : Sys R I Hom V'')
    (φ : ∀ i, V i →ₗ[R] V' i)
    (hφ : ∀ i j f x, S'.T i j f (φ i x) = φ j (S.T i j f x))
    (ψ : ∀ i, V' i →ₗ[R] V'' i)
    (hψ : ∀ i j f x, S''.T i j f (ψ i x) = ψ j (S'.T i j f x))
    (h : ∀ i, Function.Exact (φ i) (ψ i)) :
    Function.Exact (S.map S' φ hφ) (S'.map S'' ψ hψ) := by
  have hker : ∀ i, LinearMap.ker (ψ i) = LinearMap.range (φ i) := fun i => by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact h i y
  have hPker : ∀ i j f x, x ∈ LinearMap.ker (ψ i) → S'.T i j f x ∈ LinearMap.ker (ψ j) := by
    intro i j f x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hψ i j f x, hx, map_zero]
  have hPrange : ∀ i j f x, x ∈ LinearMap.range (φ i) →
      S'.T i j f x ∈ LinearMap.range (φ j) := by
    rintro i j f x ⟨u, rfl⟩
    exact ⟨S.T i j f u, (hφ i j f u).symm⟩
  have hEq : LinearMap.ker (S'.map S'' ψ hψ) = LinearMap.range (S.map S' φ hφ) := by
    apply le_antisymm
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      have hy' : y ∈ S'.sub (fun i => LinearMap.ker (ψ i)) hPker := by
        rw [S'.sub_ker S'' ψ hψ hPker]
        exact hy
      rw [Sys.mem_sub] at hy'
      obtain ⟨i, z, hz, rfl⟩ := hy'
      have hzr : z ∈ LinearMap.range (φ i) := by rw [← hker i]; exact hz
      rw [LinearMap.mem_range] at hzr
      obtain ⟨u, rfl⟩ := hzr
      rw [LinearMap.mem_range]
      exact ⟨S.ι i u, S.map_ι S' φ hφ i u⟩
    · intro y hy
      rw [LinearMap.mem_range] at hy
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨i, u, rfl⟩ := S.exists_rep x
      rw [S.map_ι S' φ hφ]
      have hmem : S'.ι i (φ i u) ∈ S'.sub (fun i => LinearMap.ker (ψ i)) hPker := by
        rw [Sys.mem_sub]
        refine ⟨i, φ i u, ?_, rfl⟩
        rw [LinearMap.mem_ker]
        exact (h i (φ i u)).mpr ⟨u, rfl⟩
      rw [← S'.sub_ker S'' ψ hψ hPker]
      exact hmem
  intro y
  rw [← LinearMap.mem_ker, hEq, LinearMap.mem_range]
  simp only [Set.mem_range]

end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end
