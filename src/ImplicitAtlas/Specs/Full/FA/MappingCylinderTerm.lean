import ImplicitAtlas.Specs.Full.FA.FlowCofibration

/-!
# FA05-CF-B · Pardon (7.4.7) and Definition 7.4.5 (§7.4, pp. 60–61): the mapping cylinder and
the cofibrant replacement `Q_W` of an F-module complex

Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6), §7.4.
This module continues `FlowCofibration` (FA05A) and does not redefine `flowCofibration` or
`cylinderTerm` (`CofibrantFlow`, FA05).

* **The mapping cylinder (7.4.7).**  For `g : K ⟶ L` in `SuperComplex R` the `i`-th term of
  `mappingCylinder g` is `cylTerm K L i = K(i+1) × K(i) × L(i)` and the differential is
  `d(x, a, b) = (-d x, d a - x, d b + g x)` (`cylD`); `cylD_d_d` is proved (it uses that `g` is a
  chain map), `mappingCylinder_X` and `mappingCylinder_term` identify the terms with `cylTerm` and
  `cylinderTerm`.  The chain maps `cylIncl g : K → cyl` (`a ↦ (0, a, 0)`), `cylBase g : L → cyl`
  (`b ↦ (0, 0, b)`) and `cylProj g : cyl → L` (`(x, a, b) ↦ b + g a`) are defined and the
  identities `cylProj_cylIncl`, `cylProj_cylBase` and the termwise surjectivity
  `cylProj_surjective` are proved.  The paper's assertions that `cylProj g` is a
  quasi-isomorphism and that `cylIncl g` is a cofibration, and `cyl` cofibrant, are the
  statements `cylProj_qis_stmt`, `cofibration_cylIncl_stmt`, `cofibrant_mappingCylinder_stmt`
  (proved by later cards).  `cofibrant_cylIncl_stmt` is the version with the hypothesis on `K`
  only that is locked by the target; see its docstring.
* **The cone** (Lemma 7.4.9 uses the surjection `[A → B[-1]] ↠ A`): `coneShift f` with terms
  `A(i+1) × B(i)` and differential `(a, b) ↦ (-d a, f a + d b)`, the shift `shiftUp A = A[1]` and
  the projection `coneProj f : coneShift f ⟶ shiftUp A` (`coneProj_surjective`).
* **Def. 7.4.5.**  The factor order `FModule.factorPrec` (`(σ',p',q') ≺_W (σ,p,q)` iff the
  triple is different from `(σ,p,q)` and is a factor of some element of `S_W(σ,p,q)`; built on
  `FactorOrder` of `FlowIndex`) with the statement `factorPrec_wellFounded_stmt`; the structure
  `FModule.CofibrantReplacement W` (`Q`, `π : Q → W`, the properties (i)–(iii) of the paper and the
  mapping cylinder shape of every value), the existence statement
  `cofibrant_replacement_exists_stmt` and the functoriality statement `lift_stmt`.

Everything that is not a `_stmt` proposition is a definition or is proved.  The hypotheses of the
`_stmt` propositions are those of the paper (`W` cofibrant over `ℤ`, every `S_W(σ,p,q)` finite).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

section Cylinder

variable {R : Type} [CommRing R] {K L : SuperComplex R}

/-- The `i`-th term of the mapping cylinder of `g : K → L` (7.4.7). -/
abbrev cylTerm (K L : SuperComplex R) (i : ℤ) : Type :=
  ↥(K.X (i + 1)) × ↥(K.X i) × ↥(L.X i)

theorem lmap_d_d (K : SuperComplex R) (j : ℤ) (a : K.X j) :
    lmap (K.d (j + 1) (j + 1 + 1)) (lmap (K.d j (j + 1)) a) = 0 := by
  have h : lmap (K.d j (j + 1) ≫ K.d (j + 1) (j + 1 + 1)) a = 0 := by
    rw [K.d_comp_d]; simp [lmap]
  exact h

theorem lmap_comm (g : K ⟶ L) (j : ℤ) (x : K.X j) :
    lmap (L.d j (j + 1)) (lmap (g.f j) x) = lmap (g.f (j + 1)) (lmap (K.d j (j + 1)) x) := by
  have h : lmap (K.d j (j + 1) ≫ g.f (j + 1)) x = lmap (g.f j ≫ L.d j (j + 1)) x := by
    rw [g.comm]
  exact h.symm

def cylD (g : K ⟶ L) (i : ℤ) : cylTerm K L i →ₗ[R] cylTerm K L (i + 1) :=
  LinearMap.prod (-(lmap (K.d (i + 1) (i + 1 + 1)) ∘ₗ LinearMap.fst R _ _))
    (LinearMap.prod
      (lmap (K.d i (i + 1)) ∘ₗ (LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _) - LinearMap.fst R _ _)
      (lmap (L.d i (i + 1)) ∘ₗ (LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _) +
        lmap (g.f (i + 1)) ∘ₗ LinearMap.fst R _ _))

theorem cylD_apply (g : K ⟶ L) (i : ℤ) (x : cylTerm K L i) :
    cylD g i x = (-(lmap (K.d (i + 1) (i + 1 + 1)) x.1),
      lmap (K.d i (i + 1)) x.2.1 - x.1,
      lmap (L.d i (i + 1)) x.2.2 + lmap (g.f (i + 1)) x.1) := rfl

theorem cylD_d_d (g : K ⟶ L) (i : ℤ) (x : cylTerm K L i) :
    cylD g (i + 1) (cylD g i x) = 0 := by
  rw [cylD_apply, cylD_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [lmap_d_d]
  · simp [lmap_d_d]
  · simp [lmap_d_d, lmap_comm]

def mappingCylinder (g : K ⟶ L) : SuperComplex R :=
  CochainComplex.of (fun i => ModuleCat.of R (cylTerm K L i))
    (fun i => ModuleCat.ofHom (cylD g i))
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun x => cylD_d_d g i x))

theorem mappingCylinder_X (g : K ⟶ L) (i : ℤ) : ↥((mappingCylinder g).X i) = cylTerm K L i := rfl

theorem mappingCylinder_d (g : K ⟶ L) (i : ℤ) :
    (mappingCylinder g).d i (i + 1) = ModuleCat.ofHom (cylD g i) := by
  simp [mappingCylinder]

theorem hom_d_d (K : SuperComplex R) (j : ℤ) (a : K.X j) :
    (K.d (j + 1) (j + 1 + 1)).hom ((K.d j (j + 1)).hom a) = 0 := lmap_d_d K j a

theorem hom_comm (g : K ⟶ L) (j : ℤ) (x : K.X j) :
    (L.d j (j + 1)).hom ((g.f j).hom x) = (g.f (j + 1)).hom ((K.d j (j + 1)).hom x) :=
  lmap_comm g j x

/-- The inclusion `a ↦ (0, a, 0)` of `K(i)` in the `i`-th term of the cylinder. -/
def cylInclF (K L : SuperComplex R) (i : ℤ) : ↥(K.X i) →ₗ[R] cylTerm K L i where
  toFun a := (0, a, 0)
  map_add' a b := by simp
  map_smul' c a := by simp

/-- The inclusion `b ↦ (0, 0, b)` of `L(i)` in the `i`-th term of the cylinder. -/
def cylBaseF (K L : SuperComplex R) (i : ℤ) : ↥(L.X i) →ₗ[R] cylTerm K L i where
  toFun b := (0, 0, b)
  map_add' a b := by simp
  map_smul' c a := by simp

/-- The projection `(x, a, b) ↦ b + g a` to `L(i)`. -/
def cylProjF (g : K ⟶ L) (i : ℤ) : cylTerm K L i →ₗ[R] ↥(L.X i) where
  toFun x := x.2.2 + (g.f i).hom x.2.1
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c x := by simp [smul_add]

@[simp] theorem cylInclF_apply (i : ℤ) (a : ↥(K.X i)) : cylInclF K L i a = (0, a, 0) := rfl

@[simp] theorem cylBaseF_apply (i : ℤ) (b : ↥(L.X i)) : cylBaseF K L i b = (0, 0, b) := rfl

@[simp] theorem cylProjF_apply (g : K ⟶ L) (i : ℤ) (x : cylTerm K L i) :
    cylProjF g i x = x.2.2 + (g.f i).hom x.2.1 := rfl

def cylIncl (g : K ⟶ L) : K ⟶ mappingCylinder g where
  f i := ModuleCat.ofHom (cylInclF K L i)
  comm' := by
    rintro i _ rfl
    rw [mappingCylinder_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    show cylD g i (cylInclF K L i a) = cylInclF K L (i + 1) ((K.d i (i + 1)).hom a)
    simp [cylD_apply, lmap]

def cylProj (g : K ⟶ L) : mappingCylinder g ⟶ L where
  f i := ModuleCat.ofHom (cylProjF g i)
  comm' := by
    rintro i _ rfl
    rw [mappingCylinder_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show (L.d i (i + 1)).hom (cylProjF g i x) = cylProjF g (i + 1) (cylD g i x)
    simp [cylD_apply, lmap, hom_comm]

def cylBase (g : K ⟶ L) : L ⟶ mappingCylinder g where
  f i := ModuleCat.ofHom (cylBaseF K L i)
  comm' := by
    rintro i _ rfl
    rw [mappingCylinder_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    show cylD g i (cylBaseF K L i a) = cylBaseF K L (i + 1) ((L.d i (i + 1)).hom a)
    simp [cylD_apply, lmap]

theorem cylProj_cylIncl (g : K ⟶ L) : cylIncl g ≫ cylProj g = g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  show cylProjF g i (cylInclF K L i a) = (g.f i).hom a
  simp

theorem cylProj_cylBase (g : K ⟶ L) : cylBase g ≫ cylProj g = 𝟙 L := by
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  show cylProjF g i (cylBaseF K L i a) = a
  simp

theorem cylProj_surjective (g : K ⟶ L) (i : ℤ) : Function.Surjective (lmap ((cylProj g).f i)) :=
  fun b => ⟨(0, 0, b), by show cylProjF g i (cylBaseF K L i b) = b; simp⟩

/-- (7.4.7), identification with the term `cylinderTerm` of `FA05`: the `i`-th term of the
mapping cylinder is `K(i+1) × K(i) × L(i)`, which is `A(i) × A(i-1) × B(i)` for `A = K(· + 1)`
and `B = L` after the cancellation `(i - 1) + 1 = i`. -/
theorem mappingCylinder_term (g : K ⟶ L) (i : ℤ) :
    ↥((mappingCylinder g).X i) =
      cylinderTerm (fun j => ↥(K.X (j + 1))) (fun j => ↥(L.X j)) i := by
  show (↥(K.X (i + 1)) × ↥(K.X i) × ↥(L.X i)) =
    (↥(K.X (i + 1)) × ↥(K.X (i - 1 + 1)) × ↥(L.X i))
  rw [sub_add_cancel]

/-- Pardon (7.4.7): the projection `mappingCylinder g → L` is a quasi-isomorphism
(statement). -/
def cylProj_qis_stmt (g : K ⟶ L) : Prop :=
  ∀ i : ℤ, IsIso ((Hf R i).map (cylProj g))

/-- The inclusion `K → mappingCylinder g` of the end `K`, as locked by `Targets/FA05B`:
`Cofibrant R K → IsCofibration R (cylIncl g)`.

**Caveat.**  The cokernel of `cylIncl g` in degree `i` is `K(i+1) × L(i)`, so the implication is
*not* valid unless `L` is cofibrant as well (for `K = 0` the map `0 → mappingCylinder 0 ≅ L` is a
cofibration iff `L(i)` is projective).  The statement used in Pardon's proof of Def. 7.4.5 is
`cofibration_cylIncl_stmt` below, which assumes both `K` and `L` cofibrant. -/
def cofibrant_cylIncl_stmt (g : K ⟶ L) : Prop :=
  Cofibrant R K → IsCofibration R (cylIncl g)

/-- Pardon Def. 7.4.5: "since the domain and codomain of this map are both cofibrant ... the top
map is a cofibration": if `K` and `L` are cofibrant, `K → mappingCylinder g` is a cofibration
(statement). -/
def cofibration_cylIncl_stmt (g : K ⟶ L) : Prop :=
  Cofibrant R K → Cofibrant R L → IsCofibration R (cylIncl g)

/-- Pardon Def. 7.4.5: "... and `QW(σ,p,q)` is cofibrant": the mapping cylinder of a map between
cofibrant complexes is cofibrant (statement). -/
def cofibrant_mappingCylinder_stmt (g : K ⟶ L) : Prop :=
  Cofibrant R K → Cofibrant R L → Cofibrant R (mappingCylinder g)

end Cylinder

/-! ### The cone `[A → B[-1]]` (Lemma 7.4.9) -/

section Cone

variable {R : Type} [CommRing R] {A B : SuperComplex R}

/-- The `i`-th term of the cone of `f : A → B`: `A(i+1) × B(i)`.  This is Pardon's
`[A• → B•⁻¹]` (terms `A^j ⊕ B^{j-1}`) shifted by one so that all indices have the form `i + 1`. -/
abbrev coneTerm (A B : SuperComplex R) (i : ℤ) : Type := ↥(A.X (i + 1)) × ↥(B.X i)

/-- The cone differential `(a, b) ↦ (-d a, f a + d b)`. -/
def coneD (f : A ⟶ B) (i : ℤ) : coneTerm A B i →ₗ[R] coneTerm A B (i + 1) where
  toFun x := (-(A.d (i + 1) (i + 1 + 1)).hom x.1,
    (f.f (i + 1)).hom x.1 + (B.d i (i + 1)).hom x.2)
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, map_add, neg_add]
    · simp only [Prod.snd_add, Prod.fst_add, map_add]; abel
  map_smul' c x := by simp [smul_add]

@[simp] theorem coneD_apply (f : A ⟶ B) (i : ℤ) (x : coneTerm A B i) :
    coneD f i x = (-(A.d (i + 1) (i + 1 + 1)).hom x.1,
      (f.f (i + 1)).hom x.1 + (B.d i (i + 1)).hom x.2) := rfl

theorem coneD_d_d (f : A ⟶ B) (i : ℤ) (x : coneTerm A B i) :
    coneD f (i + 1) (coneD f i x) = 0 := by
  rw [coneD_apply, coneD_apply]
  refine Prod.ext ?_ ?_
  · simp [hom_d_d]
  · simp [hom_d_d, hom_comm]

/-- The cone of `f : A → B`, with terms `A(i+1) × B(i)`. -/
def coneShift (f : A ⟶ B) : SuperComplex R :=
  CochainComplex.of (fun i => ModuleCat.of R (coneTerm A B i))
    (fun i => ModuleCat.ofHom (coneD f i))
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun x => coneD_d_d f i x))

theorem coneShift_X (f : A ⟶ B) (i : ℤ) : ↥((coneShift f).X i) = coneTerm A B i := rfl

theorem coneShift_d (f : A ⟶ B) (i : ℤ) :
    (coneShift f).d i (i + 1) = ModuleCat.ofHom (coneD f i) := by
  simp [coneShift]

/-- The shift `A[1]`: terms `A(i+1)`, differential `-d`. -/
def shiftUp (A : SuperComplex R) : SuperComplex R :=
  CochainComplex.of (fun i => A.X (i + 1)) (fun i => -(A.d (i + 1) (i + 1 + 1)))
    (fun i => by simp)

theorem shiftUp_d (A : SuperComplex R) (i : ℤ) :
    (shiftUp A).d i (i + 1) = -(A.d (i + 1) (i + 1 + 1)) := by
  simp [shiftUp]

/-- The projection `cone f → A[1]`, `(a, b) ↦ a`. -/
def coneProj (f : A ⟶ B) : coneShift f ⟶ shiftUp A where
  f i := ModuleCat.ofHom (LinearMap.fst R ↥(A.X (i + 1)) ↥(B.X i))
  comm' := by
    rintro i _ rfl
    rw [coneShift_d, shiftUp_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show (coneD f i x).1 = (-(A.d (i + 1) (i + 1 + 1))).hom x.1
    simp

theorem coneProj_surjective (f : A ⟶ B) (i : ℤ) :
    Function.Surjective (lmap ((coneProj f).f i)) :=
  fun a => ⟨(a, 0), rfl⟩

end Cone

/-! ### Definition 7.4.5: the factor order and the cofibrant replacement `Q_W` -/

section Replacement

variable {Z : SemiBase} {P : Generators Z}

/-- The decompositions of `t` which are elements of `S_W(σ,p,q)`, seen as position-based
`Decomposition`s through `FlowFactors.toDecomposition`. -/
def FModule.strataSet {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)
    (t : FlowTriple P) (d : Decomposition t) : Prop :=
  ∃ s : FModule.Strata W t, s.1.toDecomposition = d

/-- Pardon Def. 7.4.5 (p. 61): the factor order `≺_W`: `(σ',p',q') ≺_W (σ,p,q)` iff
`(σ',p',q') ≠ (σ,p,q)` and `(σ',p',q')` appears as a factor of some element of `S_W(σ,p,q)`. -/
def FModule.factorPrec {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P) :
    FlowTriple P → FlowTriple P → Prop :=
  FactorOrder P W.strataSet

/-- Pardon Def. 7.4.5: "This partial order is well-founded (i.e. there is no strictly decreasing
infinite sequence) since each `S_W(σ,p,q)` is finite" (statement). -/
def FModule.factorPrec_wellFounded_stmt (W : FModule (SuperComplex ℤ) P) : Prop :=
  (∀ t : FlowTriple P, Finite (FModule.Strata W t)) → WellFounded W.factorPrec

/-- **Pardon Def. 7.4.5** (pp. 60–61): a *cofibrant replacement* `Q_W` of the F-module complex `W`:
an F-module `Q` and a map `π : Q → W` of F-modules such that

* `Qcof`: `Q` is cofibrant;
* `supp`: `supp Q = supp W`;
* `surj`, `qis`: `π` is a termwise surjective quasi-isomorphism;
* `cyl`: each `Q(σ,p,q)` is a mapping cylinder (7.4.7) of a map `g : K → W(σ,p,q)` from a cofibrant
  complex `K` (in the paper the colimit of `Q` over the boundary strata, composed with `π`), with
  `π(σ,p,q)` the projection `cylProj g` (up to the identification of `Q(σ,p,q)` with the cylinder).

The identification of `K` with the colimit over `∂S_W(σ,p,q)` of the already constructed
`Q(σ,p,q,s)`, and of the structure maps of `Q` with `cylIncl`, is part of the construction in
the paper and is not recorded among the fields. -/
structure FModule.CofibrantReplacement {R : Type} [CommRing R] (W : FModule (SuperComplex R) P) where
  /-- The F-module `Q_W`. -/
  Q : FModule (SuperComplex R) P
  /-- (i) `Q_W` is cofibrant. -/
  Qcof : Q.IsCofibrant
  /-- (iii) the map of F-modules `Q_W → W`. -/
  π : FModule.Hom Q W
  /-- (iii) `π` is termwise surjective. -/
  surj : ∀ (t : FlowTriple P) (i : ℤ), Function.Surjective (lmap ((π.app t).f i))
  /-- (iii) `π` is a quasi-isomorphism. -/
  qis : ∀ (t : FlowTriple P) (i : ℤ), IsIso ((Hf R i).map (π.app t))
  /-- (ii) `supp Q_W = supp W`. -/
  supp : ∀ t : FlowTriple P, Q.Supp t ↔ W.Supp t
  /-- Each value of `Q_W` is the mapping cylinder of a map from a cofibrant complex, `π` being
  its projection. -/
  cyl : ∀ t : FlowTriple P, ∃ K : SuperComplex R, Cofibrant R K ∧
    ∃ (g : K ⟶ W.obj t) (e : Q.obj t ≅ mappingCylinder g), e.hom ≫ cylProj g = π.app t

/-- **Pardon Def. 7.4.5** (statement): if `W` is a cofibrant F-module complex over `ℤ` such that
every `S_W(σ,p,q)` is finite, then a cofibrant replacement `Q_W` exists. -/
def cofibrant_replacement_exists_stmt (W : FModule (SuperComplex ℤ) P) : Prop :=
  W.IsCofibrant → (∀ t : FlowTriple P, Finite (FModule.Strata W t)) →
    Nonempty (FModule.CofibrantReplacement W)

/-- **Pardon Def. 7.4.5** ("functorially") (statement): a map `φ : W → W'` of F-modules lifts to
a map `Q_W → Q_{W'}` compatible with the projections. -/
def FModule.CofibrantReplacement.lift_stmt {R : Type} [CommRing R]
    {W W' : FModule (SuperComplex R) P} (rW : W.CofibrantReplacement)
    (rW' : W'.CofibrantReplacement) (φ : FModule.Hom W W') : Prop :=
  ∃ Φ : FModule.Hom rW.Q rW'.Q,
    ∀ t : FlowTriple P, (Φ.app t) ≫ (rW'.π.app t) = (rW.π.app t) ≫ (φ.app t)

end Replacement

end ImplicitAtlas.Full.FA
end
