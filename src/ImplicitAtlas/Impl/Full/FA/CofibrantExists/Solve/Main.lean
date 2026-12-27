import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Cyl
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Limit
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Order

/-!
Pardon, Definition 7.4.5 and Lemma 7.4.6: the recursive equations of the cofibrant replacement
have a solution, equivariant for the action of the group of Definition 7.2.1.

The solution is the inverse limit of a tower of F-modules `W ← A₁ ← A₂ ← ⋯`, where the value of
`Aₙ₊₁` at a triple is the mapping cylinder (7.4.7) of the boundary of `Aₙ` over `W`. At each
triple the tower is eventually constant, by induction along the factor order.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists.Solve

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped ZeroObject Classical
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-! ## Words -/

section Words

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem TMor.ext' {τ : Reindex P} {A B : FModule C P} {φ ψ : TMor τ A B}
    (h : ∀ t, φ.app t = ψ.app t) : φ = ψ := by
  obtain ⟨f, _, _⟩ := φ
  obtain ⟨g, _, _⟩ := ψ
  have : f = g := funext h
  subst this
  rfl

/-- The identity map over the identity relabelling. -/
def idTMor (A : FModule C P) : TMor (Reindex.idR P) A A where
  app t := 𝟙 (A.obj t)
  prod {T X Y} d := by
    change _ ≫ 𝟙 _ = (𝟙 (A.obj X) ⊗ 𝟙 (A.obj Y)) ≫ A.toFModuleData.prodMap d
    rw [Category.comp_id, tensor_id, Category.id_comp]
  face {T X} d := by
    change _ ≫ 𝟙 _ = 𝟙 (A.obj X) ≫ A.toFModuleData.faceMap d
    rw [Category.comp_id, Category.id_comp]

theorem word_idR {A B : FModule C P} (φ : TMor (Reindex.idR P) A B) {t : FlowTriple P}
    (u : FlowFactors t) :
    word φ u = (tensorFamMap u.m (X := fun i => A.obj (u.factor i))
      (Y := fun i => B.obj (u.factor i)) (fun i => φ.app (u.factor i)) :
      A.tensorFactors u ⟶ B.tensorFactors u) := by
  refine congrArg (tensorFamMap u.m) (funext fun i => ?_)
  exact Category.comp_id _

theorem word_id (A : FModule C P) {t : FlowTriple P} (u : FlowFactors t) :
    word (idTMor A) u = 𝟙 (A.tensorFactors u) :=
  (word_idR _ u).trans (ImplicitAtlas.Full.FA.tensorFamMap_id _ _)

theorem word_trans {A B D : FModule C P} (φ : TMor (Reindex.idR P) A B)
    (ψ : TMor (Reindex.idR P) B D) (χ : TMor (Reindex.idR P) A D)
    (h : ∀ t, φ.app t ≫ ψ.app t = χ.app t) {t : FlowTriple P} (u : FlowFactors t) :
    (word φ u : A.tensorFactors u ⟶ B.tensorFactors u) ≫
      (word ψ u : B.tensorFactors u ⟶ D.tensorFactors u) =
      (word χ u : A.tensorFactors u ⟶ D.tensorFactors u) := by
  rw [word_idR, word_idR, word_idR]
  refine (ImplicitAtlas.Full.FA.tensorFamMap_comp _ _ _).trans ?_
  exact congrArg (tensorFamMap u.m) (funext fun i => h _)

theorem isIso_tensorFamMap (n : ℕ) {X Y : Fin n → C} (f : ∀ i, X i ⟶ Y i) [∀ i, IsIso (f i)] :
    IsIso (tensorFamMap n f) := by
  refine ⟨tensorFamMap n (fun i => inv (f i)), ?_, ?_⟩
  · rw [ImplicitAtlas.Full.FA.tensorFamMap_comp]
    simp only [IsIso.hom_inv_id, ImplicitAtlas.Full.FA.tensorFamMap_id]
  · rw [ImplicitAtlas.Full.FA.tensorFamMap_comp]
    simp only [IsIso.inv_hom_id, ImplicitAtlas.Full.FA.tensorFamMap_id]

/-- The composite of two maps over relabellings. -/
def TMor.comp' {τ₁ τ₂ : Reindex P} {A B D : FModule C P} (φ : TMor τ₁ A B) (ψ : TMor τ₂ B D) :
    TMor (τ₁.comp τ₂) A D where
  app t := φ.app t ≫ ψ.app (τ₁.tri t)
  prod {T X Y} d := by
    change A.toFModuleData.prodMap d ≫ φ.app T ≫ ψ.app (τ₁.tri T) =
      ((φ.app X ≫ ψ.app (τ₁.tri X)) ⊗ (φ.app Y ≫ ψ.app (τ₁.tri Y))) ≫
        D.toFModuleData.prodMap (τ₂.prodDatum (τ₁.prodDatum d))
    rw [← Category.assoc, φ.prod d, Category.assoc, ψ.prod (τ₁.prodDatum d), ← Category.assoc,
      ← tensor_comp]
  face {T X} d := by
    change A.toFModuleData.faceMap d ≫ φ.app T ≫ ψ.app (τ₁.tri T) =
      (φ.app X ≫ ψ.app (τ₁.tri X)) ≫
        D.toFModuleData.faceMap (τ₂.faceDatum (τ₁.faceDatum d))
    rw [← Category.assoc, φ.face d, Category.assoc, ψ.face (τ₁.faceDatum d), ← Category.assoc]

theorem word_comp {τ₁ τ₂ : Reindex P} {A B D : FModule C P} (φ : TMor τ₁ A B)
    (ψ : TMor τ₂ B D) {t : FlowTriple P} (u : FlowFactors t) :
    word (φ.comp' ψ) u = word φ u ≫ word ψ (τ₁.fac u) := by
  refine Eq.trans ?_ (ImplicitAtlas.Full.FA.tensorFamMap_comp u.m _ _).symm
  refine congrArg (tensorFamMap u.m) (funext fun i => ?_)
  change (φ.app (u.factor i) ≫ ψ.app (τ₁.tri (u.factor i))) ≫ eqToHom _ =
    (φ.app (u.factor i) ≫ eqToHom (congrArg B.obj (τ₁.factor_fac u i).symm)) ≫
      ψ.app ((τ₁.fac u).factor i) ≫
        eqToHom (congrArg D.obj (τ₂.factor_fac (τ₁.fac u) i).symm)
  rw [Category.assoc, Category.assoc, ← Category.assoc (eqToHom _) (ψ.app _),
    app_eqToHom ψ (τ₁.factor_fac u i).symm, Category.assoc, eqToHom_trans]

theorem word_square {τ : Reindex P} {A A' : FModule C P} (φ : TMor τ A A) (φ' : TMor τ A' A')
    (α : TMor (Reindex.idR P) A A')
    (h : ∀ t, φ.app t ≫ α.app (τ.tri t) = α.app t ≫ φ'.app t) {t : FlowTriple P}
    (u : FlowFactors t) :
    word φ u ≫ (word α (τ.fac u) : A.tensorFactors (τ.fac u) ⟶ A'.tensorFactors (τ.fac u)) =
      (word α u : A.tensorFactors u ⟶ A'.tensorFactors u) ≫ word φ' u := by
  have h1 : word φ u ≫ word α (τ.fac u) = word (φ.comp' α) u := (word_comp φ α u).symm
  have h2 : word α u ≫ word φ' u = word (α.comp' φ') u := (word_comp α φ' u).symm
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine congrArg (tensorFamMap u.m) (funext fun i => ?_)
  exact congrArg (fun z => z ≫ eqToHom (congrArg A'.obj (τ.factor_fac u i).symm)) (h _)

/-- A map over the identity relabelling is a map of F-modules. -/
def TMor.toHom {A B : FModule C P} (φ : TMor (Reindex.idR P) A B) : A ⟶ B where
  app t := φ.app t
  comm_prod t k q hl hr := by
    have e := φ.prod (ProdDatum.self t k q hl hr)
    refine Eq.trans ?_ (Eq.trans e.symm ?_)
    · exact congrArg (fun z => _ ≫ z) (B.toFModuleData.prodMap_self t k q hl hr).symm
    · exact congrArg (fun z => z ≫ _) (A.toFModuleData.prodMap_self t k q hl hr)
  comm_face t k h0 hn := by
    have e := φ.face (FaceDatum.self t k h0 hn)
    refine Eq.trans ?_ (Eq.trans e.symm ?_)
    · exact congrArg (fun z => _ ≫ z) (B.toFModuleData.faceMap_self t k h0 hn).symm
    · exact congrArg (fun z => z ≫ _) (A.toFModuleData.faceMap_self t k h0 hn)

/-! ## The composites of the two codimension one choices -/

variable [HasZeroMorphisms C]

omit [HasZeroMorphisms C] in
theorem compose_Pc (B : FModule C P) {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    B.compose (LiftData.Pc d) =
      (kap2 B (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).hom ≫
        B.toFModuleData.prodMap d := by
  obtain ⟨c⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top (LiftData.Pc d))
  have hp : c.IsProd := ⟨by rw [LiftData.Pm]; rfl, (LiftData.Pell d).symm⟩
  rw [← B.elemStep_compose c (Or.inl hp), compose_top_kap,
    shape_prod21 B c hp (Or.inl hp) (LiftData.Pm d) rfl d (FlowFactors.top_factor T _)
      (LiftData.Pf0 d) (LiftData.Pf1 d)]

omit [HasZeroMorphisms C] in
theorem compose_Fc (B : FModule C P) {T X : FlowTriple P} (e : FaceDatum T X) :
    B.compose (LiftData.Fc e) =
      (kap1 B (LiftData.Fc e) (LiftData.Fm e) (LiftData.Ff e)).hom ≫
        B.toFModuleData.faceMap e := by
  obtain ⟨c⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top (LiftData.Fc e))
  have hf : c.IsFace := ⟨by rw [LiftData.Fm]; rfl,
    by rw [LiftData.Fell]; exact (face_dim e).symm⟩
  have hk : ∀ p : c.FacePosition hf, p.datum.k.val = e.k.val := by
    intro p
    have hs : p.slot.val = 0 := by
      have : p.slot.val < 1 := p.slot.isLt
      omega
    rw [datum_of_slot_zero p hs]
    refine gap_eq p ⟨e.k.val, e.k.isLt⟩ (fun y hy => ?_)
    exact sface_j_ne e _ y (hy.trans (Fin.ext rfl))
  rw [← B.elemStep_compose c (Or.inr hf), compose_top_kap,
    shape_face11 B c hf (Or.inr hf) (LiftData.Fm e) rfl e (FlowFactors.top_factor T _)
      (LiftData.Ff e) hk]

omit [HasZeroMorphisms C] in
theorem fac_Pc (τ : Reindex P) {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    τ.fac (LiftData.Pc d) = LiftData.Pc (τ.prodDatum d) := by
  have um : (τ.fac (LiftData.Pc d)).m = 2 := LiftData.Pm d
  refine LiftData.eq_Pc (τ.prodDatum d) (τ.fac (LiftData.Pc d)) um (LiftData.Pell d)
    (LiftData.Pa1 d (by rw [LiftData.Pm]; omega)) ?_
  exact τ.lab_total (LiftData.Pq d (by rw [LiftData.Pm]; omega))

omit [HasZeroMorphisms C] in
theorem fac_Fc (τ : Reindex P) {T X : FlowTriple P} (e : FaceDatum T X) :
    τ.fac (LiftData.Fc e) = LiftData.Fc (τ.faceDatum e) := by
  have um : (τ.fac (LiftData.Fc e)).m = 1 := LiftData.Fm e
  have uell : (τ.fac (LiftData.Fc e)).ell + 1 = (τ.tri T).n := by
    change (LiftData.Fc e).ell + 1 = T.n
    rw [LiftData.Fell]
    exact face_dim e
  exact LiftData.eq_Fc (τ.faceDatum e) (τ.fac (LiftData.Fc e)) um uell
    (fun i => LiftData.Fj e i)

end Words

/-! ## The cylinder over the boundary -/

variable {R : Type} [CommRing R] (W : FModule (SuperComplex R) P)

section Cylinder

variable {A B : FModule (SuperComplex R) P}

/-- The vertical maps of (7.4.7). -/
def vMap (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) (h : W.Supp t) :
    replacementBoundary W A t h ⟶ W.boundaryDiagram t h where
  app s := (word π s.1.1 : A.tensorFactors s.1.1 ⟶ W.tensorFactors s.1.1)
  naturality {s s'} f := by
    have le : s.1 ≤ s'.1 := leOfHom f
    obtain ⟨c⟩ := (Strata.le_iff W s.1 s'.1).mp le
    change factorArrow W A t le ≫ (word π s'.1.1 : A.tensorFactors s'.1.1 ⟶ _) =
      (word π s.1.1 : A.tensorFactors s.1.1 ⟶ _) ≫ Strata.map le
    rw [factorArrow_eq W A t le c, Strata.map_eq le c]
    exact (word_block π c).symm

def diag (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) (h : W.Supp t) :
    colimit (replacementBoundary W A t h) ⟶ W.obj t :=
  replacementDiagonal W A t h (vMap W π t h)

theorem ι_diag (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) (h : W.Supp t)
    (s : Strata.Boundary W t h) :
    colimit.ι (replacementBoundary W A t h) s ≫ diag W π t h =
      (word π s.1.1 : A.tensorFactors s.1.1 ⟶ W.tensorFactors s.1.1) ≫ W.compose s.1.1 := by
  unfold diag replacementDiagonal
  rw [← Category.assoc, ι_colimMap, Category.assoc]
  exact congrArg (fun z => _ ≫ z) (W.ι_boundaryMap t h s)

/-- The value of the next level. -/
def Phi (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) : SuperComplex R :=
  if h : W.Supp t then mappingCylinder (diag W π t h) else 0

def PhiIso (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) (h : W.Supp t) :
    Phi W π t ≅ mappingCylinder (diag W π t h) :=
  eqToIso (dif_pos h)

theorem isZero_Phi (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) (h : ¬W.Supp t) :
    IsZero (Phi W π t) := by
  unfold Phi
  rw [dif_neg h]
  exact isZero_zero _

def phiProj (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) : Phi W π t ⟶ W.obj t :=
  if h : W.Supp t then (PhiIso W π t h).hom ≫ cylProj (diag W π t h) else 0

theorem phiProj_pos (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) (h : W.Supp t) :
    phiProj W π t = (PhiIso W π t h).hom ≫ cylProj (diag W π t h) :=
  dif_pos h

theorem supp_of_factors {t : FlowTriple P} (u : FlowFactors t)
    (hu : ∀ i, W.Supp (u.factor i)) : W.Supp t :=
  (Strata.nonempty_iff W t).mp ⟨⟨u, hu⟩⟩

def bd {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i))
    (h0 : u.codim ≠ 0) (h : W.Supp t) : Strata.Boundary W t h :=
  ⟨⟨u, hu⟩, fun e => h0 (by
    have e' : u = FlowFactors.top t := congrArg Subtype.val e
    rw [e']
    exact FlowFactors.codim_top t)⟩

/-- The attaching maps. -/
def phiJ (π : TMor (Reindex.idR P) A W) {t : FlowTriple P} (u : FlowFactors t)
    (hu : ∀ i, W.Supp (u.factor i)) (h0 : u.codim ≠ 0) : A.tensorFactors u ⟶ Phi W π t :=
  colimit.ι (replacementBoundary W A t (supp_of_factors W u hu))
      (bd W u hu h0 (supp_of_factors W u hu)) ≫
    cylIncl (diag W π t (supp_of_factors W u hu)) ≫
      (PhiIso W π t (supp_of_factors W u hu)).inv

theorem phiJ_eq (π : TMor (Reindex.idR P) A W) {t : FlowTriple P} (u : FlowFactors t)
    (hu : ∀ i, W.Supp (u.factor i)) (h0 : u.codim ≠ 0) (h : W.Supp t) :
    phiJ W π u hu h0 = colimit.ι (replacementBoundary W A t h) (bd W u hu h0 h) ≫
      cylIncl (diag W π t h) ≫ (PhiIso W π t h).inv := rfl

theorem phiJ_block (π : TMor (Reindex.idR P) A W) {t : FlowTriple P} {u v : FlowFactors t}
    (c : Coarsens u v) (hu : ∀ i, W.Supp (u.factor i)) (hv : ∀ i, W.Supp (v.factor i))
    (hu0 : u.codim ≠ 0) (hv0 : v.codim ≠ 0) :
    A.blockArrow c ≫ phiJ W π v hv hv0 = phiJ W π u hu hu0 := by
  have h := supp_of_factors W u hu
  have le : bd W u hu hu0 h ≤ bd W v hv hv0 h := (FlowFactors.le_def _ _).mpr ⟨c⟩
  have w := colimit.w (replacementBoundary W A t h) (homOfLE le)
  have m : (replacementBoundary W A t h).map (homOfLE le) = A.blockArrow c :=
    factorArrow_eq W A t le c
  rw [m] at w
  rw [phiJ_eq W π u hu hu0 h, phiJ_eq W π v hv hv0 h, ← Category.assoc, w]

theorem phiJ_proj (π : TMor (Reindex.idR P) A W) {t : FlowTriple P} (u : FlowFactors t)
    (hu : ∀ i, W.Supp (u.factor i)) (h0 : u.codim ≠ 0) :
    phiJ W π u hu h0 ≫ phiProj W π t =
      (word π u : A.tensorFactors u ⟶ W.tensorFactors u) ≫ W.compose u := by
  have h := supp_of_factors W u hu
  rw [phiProj_pos W π t h]
  unfold phiJ
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cylProj_cylIncl]
  exact ι_diag W π t h (bd W u hu h0 h)

/-! ### Functoriality -/

variable {τ : Reindex P} (hS : ∀ t, W.Supp t → W.Supp (τ.tri t))

def facB (t : FlowTriple P) (h : W.Supp t) (s : Strata.Boundary W t h) :
    Strata.Boundary W (τ.tri t) (hS t h) :=
  ⟨⟨τ.fac s.1.1, fun i => by rw [τ.factor_fac]; exact hS _ (s.1.2 i)⟩, fun e => by
    have e' : τ.fac s.1.1 = FlowFactors.top (τ.tri t) := congrArg Subtype.val e
    have h0 : (τ.fac s.1.1).codim = 0 := by
      rw [e']
      exact FlowFactors.codim_top _
    have h1 : s.1.1.codim = 0 := h0
    exact s.2 (Subtype.ext ((FlowFactors.codim_eq_zero_iff _).mp h1))⟩

/-- The map of boundary colimits induced by a map over a relabelling. -/
def colimW (φ : TMor τ A B) (t : FlowTriple P) (h : W.Supp t) :
    colimit (replacementBoundary W A t h) ⟶
      colimit (replacementBoundary W B (τ.tri t) (hS t h)) :=
  colimit.desc _
    { pt := colimit (replacementBoundary W B (τ.tri t) (hS t h))
      ι :=
        { app := fun s => (word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors (τ.fac s.1.1)) ≫
            colimit.ι (replacementBoundary W B (τ.tri t) (hS t h)) (facB W hS t h s)
          naturality := fun s s' f => by
            have le : s.1 ≤ s'.1 := leOfHom f
            obtain ⟨c⟩ := (Strata.le_iff W s.1 s'.1).mp le
            have le' : facB W hS t h s ≤ facB W hS t h s' :=
              (FlowFactors.le_def _ _).mpr ⟨τ.coar c⟩
            have w := colimit.w (replacementBoundary W B (τ.tri t) (hS t h)) (homOfLE le')
            change factorArrow W B (τ.tri t) le' ≫
              colimit.ι (replacementBoundary W B (τ.tri t) (hS t h)) (facB W hS t h s') =
              colimit.ι (replacementBoundary W B (τ.tri t) (hS t h)) (facB W hS t h s) at w
            rw [factorArrow_eq W B (τ.tri t) le' (τ.coar c)] at w
            change factorArrow W A t le ≫
                ((word φ s'.1.1 : A.tensorFactors s'.1.1 ⟶ B.tensorFactors (τ.fac s'.1.1)) ≫
                  colimit.ι (replacementBoundary W B (τ.tri t) (hS t h)) (facB W hS t h s')) =
              ((word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors (τ.fac s.1.1)) ≫
                colimit.ι (replacementBoundary W B (τ.tri t) (hS t h)) (facB W hS t h s)) ≫ 𝟙 _
            rw [factorArrow_eq W A t le c, Category.comp_id, ← Category.assoc, ← word_block φ c,
              Category.assoc]
            exact congrArg (fun z => _ ≫ z) w } }

theorem ι_colimW (φ : TMor τ A B) (t : FlowTriple P) (h : W.Supp t)
    (s : Strata.Boundary W t h) :
    colimit.ι (replacementBoundary W A t h) s ≫ colimW W hS φ t h =
      (word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors (τ.fac s.1.1)) ≫
        colimit.ι (replacementBoundary W B (τ.tri t) (hS t h)) (facB W hS t h s) :=
  colimit.ι_desc _ s

variable (φ : TMor τ A B) (πA : TMor (Reindex.idR P) A W) (πB : TMor (Reindex.idR P) B W)
  (ψ : TMor τ W W) (hφ : ∀ t, φ.app t ≫ πB.app (τ.tri t) = πA.app t ≫ ψ.app t)

include hφ in
theorem colimW_diag (t : FlowTriple P) (h : W.Supp t) :
    colimW W hS φ t h ≫ diag W πB (τ.tri t) (hS t h) = diag W πA t h ≫ ψ.app t := by
  refine colimit.hom_ext fun s => ?_
  have l : colimit.ι (replacementBoundary W A t h) s ≫ colimW W hS φ t h ≫
      diag W πB (τ.tri t) (hS t h) =
      (word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors (τ.fac s.1.1)) ≫
        (word πB (τ.fac s.1.1) : B.tensorFactors (τ.fac s.1.1) ⟶
          W.tensorFactors (τ.fac s.1.1)) ≫ W.compose (τ.fac s.1.1) := by
    rw [← Category.assoc, ι_colimW, Category.assoc]
    exact congrArg (fun z => _ ≫ z) (ι_diag W πB _ _ (facB W hS t h s))
  have r : colimit.ι (replacementBoundary W A t h) s ≫ diag W πA t h ≫ ψ.app t =
      (word πA s.1.1 : A.tensorFactors s.1.1 ⟶ W.tensorFactors s.1.1) ≫
        W.compose s.1.1 ≫ ψ.app t := by
    rw [← Category.assoc, ι_diag, Category.assoc]
  have sq : (word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors (τ.fac s.1.1)) ≫
      (word πB (τ.fac s.1.1) : B.tensorFactors (τ.fac s.1.1) ⟶ W.tensorFactors (τ.fac s.1.1)) =
      (word πA s.1.1 : A.tensorFactors s.1.1 ⟶ W.tensorFactors s.1.1) ≫ word ψ s.1.1 := by
    have h1 := word_comp φ πB s.1.1
    have h2 := word_comp πA ψ s.1.1
    refine h1.symm.trans (Eq.trans ?_ h2)
    refine congrArg (tensorFamMap s.1.1.m) (funext fun i => ?_)
    exact congrArg (fun z => z ≫ eqToHom (congrArg W.obj (τ.factor_fac s.1.1 i).symm)) (hφ _)
  rw [l, r, ← Category.assoc, sq, Category.assoc, word_compose ψ]

/-- The map of the next level. -/
def phiMap (t : FlowTriple P) : Phi W πA t ⟶ Phi W πB (τ.tri t) :=
  if h : W.Supp t then
    (PhiIso W πA t h).hom ≫
      cylMap (colimW W hS φ t h) (ψ.app t) (colimW_diag W hS φ πA πB ψ hφ t h) ≫
        (PhiIso W πB (τ.tri t) (hS t h)).inv
  else 0

theorem phiMap_pos (t : FlowTriple P) (h : W.Supp t) :
    phiMap W hS φ πA πB ψ hφ t = (PhiIso W πA t h).hom ≫
      cylMap (colimW W hS φ t h) (ψ.app t) (colimW_diag W hS φ πA πB ψ hφ t h) ≫
        (PhiIso W πB (τ.tri t) (hS t h)).inv :=
  dif_pos h

theorem phiJ_phiMap {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i))
    (h0 : u.codim ≠ 0) (hu' : ∀ i, W.Supp ((τ.fac u).factor i)) (h0' : (τ.fac u).codim ≠ 0) :
    phiJ W πA u hu h0 ≫ phiMap W hS φ πA πB ψ hφ t =
      (word φ u : A.tensorFactors u ⟶ B.tensorFactors (τ.fac u)) ≫
        phiJ W πB (τ.fac u) hu' h0' := by
  have h := supp_of_factors W u hu
  rw [phiMap_pos W hS φ πA πB ψ hφ t h]
  unfold phiJ
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (cylIncl _), cylIncl_cylMap, Category.assoc, ← Category.assoc (colimit.ι _ _),
    ι_colimW, Category.assoc]
  rfl

theorem phiMap_proj (t : FlowTriple P) :
    phiMap W hS φ πA πB ψ hφ t ≫ phiProj W πB (τ.tri t) = phiProj W πA t ≫ ψ.app t := by
  by_cases h : W.Supp t
  swap
  · exact (isZero_Phi W πA t h).eq_of_src _ _
  rw [phiMap_pos W hS φ πA πB ψ hφ t h, phiProj_pos W πA t h,
    phiProj_pos W πB (τ.tri t) (hS t h)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cylMap_cylProj]

end Cylinder

/-! ## The levels -/

/-- One level of the tower, with the data needed to build the next one. -/
structure Stage where
  A : FModule (SuperComplex R) P
  π : TMor (Reindex.idR P) A W
  hA0 : ∀ t, ¬W.Supp t → IsZero (A.obj t)
  ρ : ∀ t, Phi W π t ⟶ A.obj t
  J_ρ : ∀ {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i))
    (h0 : u.codim ≠ 0), phiJ W π u hu h0 ≫ ρ t = A.compose u
  ρ_π : ∀ t, ρ t ≫ π.app t = phiProj W π t

theorem isZero_W (t : FlowTriple P) (ht : ¬W.Supp t) : IsZero (W.obj t) := by
  by_contra h
  exact ht (FModule.Supp.nonzero t (fun hi =>
    h ((IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _))))

def stage0 : Stage W where
  A := W
  π := idTMor W
  hA0 t ht := isZero_W W t ht
  ρ t := phiProj W (idTMor W) t
  J_ρ u hu h0 := by
    rw [phiJ_proj, word_id]
    exact Category.id_comp _
  ρ_π t := Category.comp_id _

namespace Stage

variable {W} (S : Stage W)

def liftData : LiftData S.A where
  S := W.Supp
  Sprod d hX hY := FModule.Supp.of_prodDatum W d hX hY
  Sface d hX := FModule.Supp.of_faceDatum W d hX
  X t := Phi W S.π t
  hzero M N h := h.elim (fun h => SuperComplex.isZero_tensor_left R h N)
    (fun h => SuperComplex.isZero_tensor_right R M h)
  hA0 := S.hA0
  ρ := S.ρ
  J u hu h0 := phiJ W S.π u hu h0
  J_block c hu hv hu0 hv0 := phiJ_block W S.π c hu hv hu0 hv0
  J_ρ u hu h0 := S.J_ρ u hu h0

theorem piM_proj {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (S.liftData.piM d : S.A.obj X ⊗ S.A.obj Y ⟶ Phi W S.π T) ≫ phiProj W S.π T =
      (S.π.app X ⊗ S.π.app Y) ≫ W.toFModuleData.prodMap d := by
  by_cases h : W.Supp X ∧ W.Supp Y
  swap
  · exact (S.liftData.hzero _ _ ((not_and_or.mp h).imp (S.hA0 X) (S.hA0 Y))).eq_of_src _ _
  have e : S.liftData.piM d =
      (kap2 S.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).inv ≫
        phiJ W S.π (LiftData.Pc d) (S.liftData.Psupp d h.1 h.2) (LiftData.Pcodim d) :=
    dif_pos h
  have nat : (word S.π (LiftData.Pc d) :
        S.A.tensorFactors (LiftData.Pc d) ⟶ W.tensorFactors (LiftData.Pc d)) ≫
      (kap2 W (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).hom =
      (kap2 S.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).hom ≫
        (S.π.app X ⊗ S.π.app Y) :=
    kap2_natural S.π (LiftData.Pc d) (LiftData.Pm d) (L := X) (R := Y) (LiftData.Pf0 d)
      (LiftData.Pf1 d) (LiftData.Pf0 d) (LiftData.Pf1 d)
  rw [e, Category.assoc, phiJ_proj, compose_Pc W d, ← Category.assoc (word _ _), nat,
    Category.assoc, Iso.inv_hom_id_assoc]

theorem sg_proj {T X : FlowTriple P} (d : FaceDatum T X) :
    (S.liftData.sg d : S.A.obj X ⟶ Phi W S.π T) ≫ phiProj W S.π T =
      S.π.app X ≫ W.toFModuleData.faceMap d := by
  by_cases h : W.Supp X
  swap
  · exact (S.hA0 X h).eq_of_src _ _
  have e : S.liftData.sg d =
      (kap1 S.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).inv ≫
        phiJ W S.π (LiftData.Fc d) (S.liftData.Fsupp d h) (LiftData.Fcodim d) :=
    dif_pos h
  have nat : (word S.π (LiftData.Fc d) :
        S.A.tensorFactors (LiftData.Fc d) ⟶ W.tensorFactors (LiftData.Fc d)) ≫
      (kap1 W (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).hom =
      (kap1 S.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).hom ≫ S.π.app X :=
    kap1_natural S.π (LiftData.Fc d) (LiftData.Fm d) (T := X) (LiftData.Ff d) (LiftData.Ff d)
  rw [e, Category.assoc, phiJ_proj, compose_Fc W d, ← Category.assoc (word _ _), nat,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The projection of the next level. -/
def nextπ : TMor (Reindex.idR P) S.liftData.module W where
  app t := phiProj W S.π t
  prod {T X Y} d := by
    change S.liftData.data.prodMap d ≫ phiProj W S.π T =
      (phiProj W S.π X ⊗ phiProj W S.π Y) ≫ W.toFModuleData.prodMap d
    rw [S.liftData.data_prodMap d, Category.assoc]
    refine (congrArg (fun z => _ ≫ z) (S.piM_proj d)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (fun z => z ≫ _) ?_
    refine (tensor_comp _ _ _ _).symm.trans ?_
    exact congrArg₂ (fun a b => MonoidalCategory.tensorHom a b) (S.ρ_π X) (S.ρ_π Y)
  face {T X} d := by
    change S.liftData.data.faceMap d ≫ phiProj W S.π T =
      phiProj W S.π X ≫ W.toFModuleData.faceMap d
    rw [S.liftData.data_faceMap d, Category.assoc]
    refine (congrArg (fun z => _ ≫ z) (S.sg_proj d)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (fun z => z ≫ _) (S.ρ_π X)

theorem proj_comp_π (t : FlowTriple P) :
    S.liftData.proj.app t ≫ S.π.app t = S.nextπ.app t ≫ (idTMor W).app t :=
  (S.ρ_π t).trans (Category.comp_id _).symm

def nextρ (t : FlowTriple P) : Phi W S.nextπ t ⟶ Phi W S.π t :=
  phiMap W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj S.nextπ S.π (idTMor W)
    S.proj_comp_π t

def next : Stage W where
  A := S.liftData.module
  π := S.nextπ
  hA0 t ht := isZero_Phi W S.π t ht
  ρ t := S.nextρ t
  J_ρ {t} u hu h0 := by
    refine (phiJ_phiMap W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj S.nextπ S.π
      (idTMor W) S.proj_comp_π u hu h0 hu h0).trans ?_
    exact (S.liftData.module_compose u hu h0).symm
  ρ_π t := (phiMap_proj W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj S.nextπ S.π
    (idTMor W) S.proj_comp_π t).trans (Category.comp_id _)

end Stage

def stage : ℕ → Stage W
  | 0 => stage0 W
  | n + 1 => (stage n).next

/-- The bonding maps of the tower. -/
def bond (n : ℕ) : TMor (Reindex.idR P) (stage W (n + 1)).A (stage W n).A :=
  (stage W n).liftData.proj

/-- The solution. -/
def Qm : FModule (SuperComplex R) P := limMod (fun n => (stage W n).A) (bond W)

def qProj (n : ℕ) : TMor (Reindex.idR P) (Qm W) (stage W n).A :=
  limProj (fun n => (stage W n).A) (bond W) n

def qπ : TMor (Reindex.idR P) (Qm W) W := qProj W 0

theorem qProj_w (n : ℕ) (t : FlowTriple P) :
    (qProj W (n + 1)).app t ≫ (bond W n).app t = (qProj W n).app t :=
  tow_w (fun n => (stage W n).A) (bond W) t n

theorem qProj_π (n : ℕ) (t : FlowTriple P) :
    (qProj W n).app t ≫ (stage W n).π.app t = (qπ W).app t := by
  induction n with
  | zero => exact Category.comp_id _
  | succ n ih =>
    have e : (stage W (n + 1)).π.app t = (bond W n).app t ≫ (stage W n).π.app t :=
      ((stage W n).ρ_π t).symm
    rw [e, ← Category.assoc, qProj_w, ih]

/-! ## The tower is eventually constant -/

theorem isIso_word {A B : FModule (SuperComplex R) P} (φ : TMor (Reindex.idR P) A B)
    {t : FlowTriple P} (u : FlowFactors t) (h : ∀ i, IsIso (φ.app (u.factor i))) :
    IsIso (word φ u : A.tensorFactors u ⟶ B.tensorFactors u) := by
  rw [word_idR]
  haveI := h
  exact isIso_tensorFamMap _ _

theorem isIso_colimW {A B : FModule (SuperComplex R) P} (φ : TMor (Reindex.idR P) A B)
    (t : FlowTriple P) (h : W.Supp t)
    (hi : ∀ (s : Strata.Boundary W t h) (i : Fin s.1.1.m), IsIso (φ.app (s.1.1.factor i))) :
    IsIso (colimW W (τ := Reindex.idR P) (fun _ h => h) φ t h) := by
  let α : replacementBoundary W A t h ⟶ replacementBoundary W B t h :=
    { app := fun s => (word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors s.1.1)
      naturality := fun s s' f => by
        have le : s.1 ≤ s'.1 := leOfHom f
        obtain ⟨c⟩ := (Strata.le_iff W s.1 s'.1).mp le
        change factorArrow W A t le ≫
            (word φ s'.1.1 : A.tensorFactors s'.1.1 ⟶ B.tensorFactors s'.1.1) =
          (word φ s.1.1 : A.tensorFactors s.1.1 ⟶ B.tensorFactors s.1.1) ≫ factorArrow W B t le
        rw [factorArrow_eq W A t le c, factorArrow_eq W B t le c]
        exact (word_block φ c).symm }
  have hα : ∀ s, IsIso (α.app s) := fun s => isIso_word φ s.1.1 (hi s)
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  have e : colimW W (τ := Reindex.idR P) (fun _ h => h) φ t h = colim.map α := by
    refine colimit.hom_ext fun s => ?_
    refine (ι_colimW W (τ := Reindex.idR P) (fun _ h => h) φ t h s).trans ?_
    exact (ι_colimMap α s).symm
  rw [e]
  infer_instance

theorem stable (hw : W.ReplacementInput) (t : FlowTriple P) :
    ∃ N, ∀ n, N ≤ n → IsIso ((bond W n).app t) := by
  obtain ⟨wf, earlier⟩ := replacementOrder W hw
  induction t using wf.induction with
  | h t ih =>
    by_cases h : W.Supp t
    swap
    · refine ⟨0, fun n _ => ?_⟩
      have h1 : IsZero ((stage W (n + 1)).A.obj t) := (stage W (n + 1)).hA0 t h
      have h2 : IsZero ((stage W n).A.obj t) := (stage W n).hA0 t h
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩
    classical
    haveI := hw.2 t
    have hf : ∀ x : Σ s : Strata.Boundary W t h, Fin s.1.1.m,
        ∃ N, ∀ n, N ≤ n → IsIso ((bond W n).app (x.1.1.1.factor x.2)) :=
      fun x => ih _ (earlier t h x.1 x.2)
    choose N hN using hf
    haveI := Fintype.ofFinite (Σ s : Strata.Boundary W t h, Fin s.1.1.m)
    refine ⟨Finset.univ.sup N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : ∀ (s : Strata.Boundary W t h) (i : Fin s.1.1.m),
        IsIso ((bond W m).app (s.1.1.factor i)) := fun s i =>
      hN ⟨s, i⟩ m (le_trans (Finset.le_sup (Finset.mem_univ (⟨s, i⟩ :
        Σ s : Strata.Boundary W t h, Fin s.1.1.m))) (by omega))
    haveI := isIso_colimW W (bond W m) t h hm
    have e : (bond W (m + 1)).app t = (PhiIso W (stage W (m + 1)).π t h).hom ≫
        cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h) (bond W m) t h) (𝟙 (W.obj t))
          (colimW_diag W (τ := Reindex.idR P) (fun _ h => h) (bond W m) (stage W (m + 1)).π
            (stage W m).π (idTMor W) (stage W m).proj_comp_π t h) ≫
          (PhiIso W (stage W m).π t h).inv :=
      phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) (bond W m) (stage W (m + 1)).π
        (stage W m).π (idTMor W) (stage W m).proj_comp_π t h
    rw [e]
    haveI := isIso_cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h) (bond W m) t h)
      (𝟙 (W.obj t)) (colimW_diag W (τ := Reindex.idR P) (fun _ h => h) (bond W m)
        (stage W (m + 1)).π (stage W m).π (idTMor W) (stage W m).proj_comp_π t h)
    infer_instance

theorem isIso_qProj (t : FlowTriple P) (N : ℕ) (h : ∀ n, N ≤ n → IsIso ((bond W n).app t)) :
    IsIso ((qProj W N).app t) := by
  refine isIso_limit_π_of_stable (towF (fun n => (stage W n).A) (bond W) t) N (fun n hn => ?_)
  rw [towF_map]
  exact h n hn

/-! ## The equations of Definition 7.4.5 -/

theorem equations (hw : W.ReplacementInput) :
    ReplacementEquations W (Qm W) (qπ W).toHom := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have i : IsIso ((qProj W 0).app u) := isIso_qProj W u 0 (fun n _ => by
      have h1 : IsZero ((stage W (n + 1)).A.obj u) := (stage W (n + 1)).hA0 u hu
      have h2 : IsZero ((stage W n).A.obj u) := (stage W n).hA0 u hu
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩)
    exact IsZero.of_iso (isZero_W W u hu) (@asIso _ _ _ _ ((qProj W 0).app u) i)
  classical
  haveI := hw.2 u
  have hf : ∀ x : Σ s : Strata.Boundary W u hu, Fin s.1.1.m,
      ∃ N, ∀ n, N ≤ n → IsIso ((bond W n).app (x.1.1.1.factor x.2)) := fun x => stable W hw _
  choose N hN using hf
  haveI := Fintype.ofFinite (Σ s : Strata.Boundary W u hu, Fin s.1.1.m)
  obtain ⟨Nu, hNu⟩ := stable W hw u
  obtain ⟨M, hM1, hM2⟩ : ∃ M, Finset.univ.sup N ≤ M ∧ Nu ≤ M :=
    ⟨max (Finset.univ.sup N) Nu, le_max_left _ _, le_max_right _ _⟩
  have hfac : ∀ (s : Strata.Boundary W u hu) (i : Fin s.1.1.m),
      IsIso ((qProj W M).app (s.1.1.factor i)) := fun s i =>
    isIso_qProj W _ M (fun n hn => hN ⟨s, i⟩ n (le_trans (le_trans (Finset.le_sup
      (Finset.mem_univ (⟨s, i⟩ : Σ s : Strata.Boundary W u hu, Fin s.1.1.m))) hM1) hn))
  have htop : IsIso ((qProj W (M + 1)).app u) :=
    isIso_qProj W u (M + 1) (fun n hn => hNu n (by omega))
  have hq : ∀ t, (qProj W M).app t ≫ (stage W M).π.app t = (qπ W).app t ≫ (idTMor W).app t :=
    fun t => (qProj_π W M t).trans (Category.comp_id _).symm
  let f := phiMap W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) (qπ W) (stage W M).π
    (idTMor W) hq u
  have hfi : IsIso f := by
    haveI := isIso_colimW W (qProj W M) u hu hfac
    have e : f = (PhiIso W (qπ W) u hu).hom ≫
        cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) u hu) (𝟙 (W.obj u))
          (colimW_diag W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) (qπ W)
            (stage W M).π (idTMor W) hq u hu) ≫
          (PhiIso W (stage W M).π u hu).inv :=
      phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) (qπ W) (stage W M).π
        (idTMor W) hq u hu
    rw [e]
    haveI := isIso_cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) u hu)
      (𝟙 (W.obj u)) (colimW_diag W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) (qπ W)
        (stage W M).π (idTMor W) hq u hu)
    infer_instance
  let top : (Qm W).obj u ⟶ Phi W (stage W M).π u := (qProj W (M + 1)).app u
  have htop' : IsIso top := htop
  refine ⟨inferInstance, inferInstance, vMap W (qπ W) u hu, fun s => ?_, ?_⟩
  · exact word_idR (qπ W) s.1.1
  let e : (Qm W).obj u ≅ mappingCylinder (diag W (qπ W) u hu) :=
    @asIso _ _ _ _ top htop' ≪≫ (@asIso _ _ _ _ f hfi).symm ≪≫ PhiIso W (qπ W) u hu
  have he : e.hom = top ≫ inv f ≫ (PhiIso W (qπ W) u hu).hom := rfl
  refine ⟨e, ?_, fun s => ?_⟩
  · have p : f ≫ phiProj W (stage W M).π u = phiProj W (qπ W) u :=
      (phiMap_proj W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) (qπ W) (stage W M).π
        (idTMor W) hq u).trans (Category.comp_id _)
    have p' : inv f ≫ phiProj W (qπ W) u = phiProj W (stage W M).π u := by
      rw [IsIso.inv_comp_eq, p]
    change e.hom ≫ cylProj (diag W (qπ W) u hu) = (qπ W).app u
    rw [he, Category.assoc, Category.assoc, ← phiProj_pos W (qπ W) u hu, p']
    exact qProj_π W (M + 1) u
  · have h0 : s.1.1.codim ≠ 0 := fun h0 =>
      s.2 (Subtype.ext ((FlowFactors.codim_eq_zero_iff _).mp h0))
    have c1 : (Qm W).compose s.1.1 ≫ top =
        (word (qProj W M) s.1.1 : (Qm W).tensorFactors s.1.1 ⟶
          (stage W M).A.tensorFactors s.1.1) ≫
          phiJ W (stage W M).π s.1.1 s.1.2 h0 := by
      have w1 : (word (qProj W (M + 1)) s.1.1 : (Qm W).tensorFactors s.1.1 ⟶
            (stage W (M + 1)).A.tensorFactors s.1.1) ≫
          (stage W (M + 1)).A.compose s.1.1 =
          (Qm W).compose s.1.1 ≫ (qProj W (M + 1)).app u :=
        word_compose (qProj W (M + 1)) s.1.1
      have w2 : (stage W (M + 1)).A.compose s.1.1 =
          (word (bond W M) s.1.1 : (stage W (M + 1)).A.tensorFactors s.1.1 ⟶
            (stage W M).A.tensorFactors s.1.1) ≫ phiJ W (stage W M).π s.1.1 s.1.2 h0 :=
        (stage W M).liftData.module_compose s.1.1 s.1.2 h0
      refine w1.symm.trans ?_
      rw [w2, ← Category.assoc]
      refine congrArg (fun z => z ≫ _) ?_
      exact word_trans (qProj W (M + 1)) (bond W M) (qProj W M) (qProj_w W M) s.1.1
    have c2 : phiJ W (qπ W) s.1.1 s.1.2 h0 ≫ f =
        (word (qProj W M) s.1.1 : (Qm W).tensorFactors s.1.1 ⟶
          (stage W M).A.tensorFactors s.1.1) ≫
          phiJ W (stage W M).π s.1.1 s.1.2 h0 :=
      phiJ_phiMap W (τ := Reindex.idR P) (fun _ h => h) (qProj W M) (qπ W) (stage W M).π
        (idTMor W) hq s.1.1 s.1.2 h0 s.1.2 h0
    have c3 : (Qm W).compose s.1.1 ≫ top ≫ inv f = phiJ W (qπ W) s.1.1 s.1.2 h0 := by
      rw [← Category.assoc, IsIso.comp_inv_eq, c1, c2]
    change (Qm W).compose s.1.1 ≫ e.hom =
      colimit.ι (replacementBoundary W (Qm W) u hu) s ≫ cylIncl (diag W (qπ W) u hu)
    rw [he]
    have c4 : (Qm W).compose s.1.1 ≫ top ≫ inv f ≫ (PhiIso W (qπ W) u hu).hom =
        phiJ W (qπ W) s.1.1 s.1.2 h0 ≫ (PhiIso W (qπ W) u hu).hom := by
      rw [← c3]
      simp only [Category.assoc]
    rw [c4]
    unfold phiJ
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl

/-! ## The action -/

section Action

variable {τ : Reindex P} (hS : ∀ t, W.Supp t → W.Supp (τ.tri t)) (ψ : TMor τ W W)

/-- The action on one level. -/
structure Act (S : Stage W) where
  a : TMor τ S.A S.A
  hπ : ∀ t, a.app t ≫ S.π.app (τ.tri t) = S.π.app t ≫ ψ.app t
  hρ : ∀ t, phiMap W hS a S.π S.π ψ hπ t ≫ S.ρ (τ.tri t) = S.ρ t ≫ a.app t

def act0 : Act W hS ψ (stage0 W) where
  a := ψ
  hπ t := by
    change ψ.app t ≫ 𝟙 _ = 𝟙 _ ≫ ψ.app t
    rw [Category.comp_id, Category.id_comp]
  hρ t := phiMap_proj W hS ψ (idTMor W) (idTMor W) ψ _ t

variable {S : Stage W} (x : Act W hS ψ S)

theorem piM_map {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (S.liftData.piM d : S.A.obj X ⊗ S.A.obj Y ⟶ Phi W S.π T) ≫
        phiMap W hS x.a S.π S.π ψ x.hπ T =
      (x.a.app X ⊗ x.a.app Y) ≫ S.liftData.piM (τ.prodDatum d) := by
  by_cases h : W.Supp X ∧ W.Supp Y
  swap
  · exact (S.liftData.hzero _ _ ((not_and_or.mp h).imp (S.hA0 X) (S.hA0 Y))).eq_of_src _ _
  have hX' : W.Supp (τ.tri X) := hS X h.1
  have hY' : W.Supp (τ.tri Y) := hS Y h.2
  have e : S.liftData.piM d =
      (kap2 S.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).inv ≫
        phiJ W S.π (LiftData.Pc d) (S.liftData.Psupp d h.1 h.2) (LiftData.Pcodim d) :=
    dif_pos h
  have e' : S.liftData.piM (τ.prodDatum d) =
      (kap2 S.A (LiftData.Pc (τ.prodDatum d)) (LiftData.Pm _) (LiftData.Pf0 _)
        (LiftData.Pf1 _)).inv ≫
        phiJ W S.π (LiftData.Pc (τ.prodDatum d))
          (S.liftData.Psupp (τ.prodDatum d) hX' hY') (LiftData.Pcodim _) :=
    dif_pos ⟨hX', hY'⟩
  have hm : (τ.fac (LiftData.Pc d)).m = 2 := LiftData.Pm d
  have hL' : (τ.fac (LiftData.Pc d)).factor ⟨0, by omega⟩ = τ.tri X :=
    (τ.factor_fac _ _).trans (congrArg τ.tri (LiftData.Pf0 d))
  have hR' : (τ.fac (LiftData.Pc d)).factor ⟨1, by omega⟩ = τ.tri Y :=
    (τ.factor_fac _ _).trans (congrArg τ.tri (LiftData.Pf1 d))
  have hu' : ∀ i, W.Supp ((τ.fac (LiftData.Pc d)).factor i) := fun i => by
    rw [τ.factor_fac]
    exact hS _ (S.liftData.Psupp d h.1 h.2 i)
  have h0' : (τ.fac (LiftData.Pc d)).codim ≠ 0 := LiftData.Pcodim d
  have nat := kap2_natural x.a (LiftData.Pc d) (LiftData.Pm d) (L := X) (R := Y)
    (LiftData.Pf0 d) (LiftData.Pf1 d) hL' hR'
  have key : ∀ (v : FlowFactors (τ.tri T)) (hv : τ.fac (LiftData.Pc d) = v) (vm : v.m = 2)
      (vX : v.factor ⟨0, by omega⟩ = τ.tri X) (vY : v.factor ⟨1, by omega⟩ = τ.tri Y)
      (vs : ∀ i, W.Supp (v.factor i)) (vc : v.codim ≠ 0),
      (kap2 S.A (τ.fac (LiftData.Pc d)) hm hL' hR').inv ≫
          phiJ W S.π (τ.fac (LiftData.Pc d)) hu' h0' =
        (kap2 S.A v vm vX vY).inv ≫ phiJ W S.π v vs vc := by
    intro v hv vm vX vY vs vc
    subst hv
    rfl
  have k := key _ (fac_Pc τ d) (LiftData.Pm _) (LiftData.Pf0 _) (LiftData.Pf1 _)
    (S.liftData.Psupp (τ.prodDatum d) hX' hY') (LiftData.Pcodim _)
  have nat' : (kap2 S.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).inv ≫
      (word x.a (LiftData.Pc d) : S.A.tensorFactors (LiftData.Pc d) ⟶
        S.A.tensorFactors (τ.fac (LiftData.Pc d))) =
      (x.a.app X ⊗ x.a.app Y) ≫ (kap2 S.A (τ.fac (LiftData.Pc d)) hm hL' hR').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact nat
  rw [e, e', Category.assoc, phiJ_phiMap W hS x.a S.π S.π ψ x.hπ _ _ _ hu' h0',
    ← Category.assoc (kap2 S.A _ _ _ _).inv, nat', Category.assoc, k]

theorem sg_map {T X : FlowTriple P} (d : FaceDatum T X) :
    (S.liftData.sg d : S.A.obj X ⟶ Phi W S.π T) ≫ phiMap W hS x.a S.π S.π ψ x.hπ T =
      x.a.app X ≫ S.liftData.sg (τ.faceDatum d) := by
  by_cases h : W.Supp X
  swap
  · exact (S.hA0 X h).eq_of_src _ _
  have hX' : W.Supp (τ.tri X) := hS X h
  have e : S.liftData.sg d =
      (kap1 S.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).inv ≫
        phiJ W S.π (LiftData.Fc d) (S.liftData.Fsupp d h) (LiftData.Fcodim d) :=
    dif_pos h
  have e' : S.liftData.sg (τ.faceDatum d) =
      (kap1 S.A (LiftData.Fc (τ.faceDatum d)) (LiftData.Fm _) (LiftData.Ff _)).inv ≫
        phiJ W S.π (LiftData.Fc (τ.faceDatum d))
          (S.liftData.Fsupp (τ.faceDatum d) hX') (LiftData.Fcodim _) :=
    dif_pos hX'
  have hm : (τ.fac (LiftData.Fc d)).m = 1 := LiftData.Fm d
  have hL' : (τ.fac (LiftData.Fc d)).factor ⟨0, by omega⟩ = τ.tri X :=
    (τ.factor_fac _ _).trans (congrArg τ.tri (LiftData.Ff d))
  have hu' : ∀ i, W.Supp ((τ.fac (LiftData.Fc d)).factor i) := fun i => by
    rw [τ.factor_fac]
    exact hS _ (S.liftData.Fsupp d h i)
  have h0' : (τ.fac (LiftData.Fc d)).codim ≠ 0 := LiftData.Fcodim d
  have nat := kap1_natural x.a (LiftData.Fc d) (LiftData.Fm d) (T := X) (LiftData.Ff d) hL'
  have key : ∀ (v : FlowFactors (τ.tri T)) (hv : τ.fac (LiftData.Fc d) = v) (vm : v.m = 1)
      (vX : v.factor ⟨0, by omega⟩ = τ.tri X) (vs : ∀ i, W.Supp (v.factor i))
      (vc : v.codim ≠ 0),
      (kap1 S.A (τ.fac (LiftData.Fc d)) hm hL').inv ≫
          phiJ W S.π (τ.fac (LiftData.Fc d)) hu' h0' =
        (kap1 S.A v vm vX).inv ≫ phiJ W S.π v vs vc := by
    intro v hv vm vX vs vc
    subst hv
    rfl
  have k := key _ (fac_Fc τ d) (LiftData.Fm _) (LiftData.Ff _)
    (S.liftData.Fsupp (τ.faceDatum d) hX') (LiftData.Fcodim _)
  have nat' : (kap1 S.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).inv ≫
      (word x.a (LiftData.Fc d) : S.A.tensorFactors (LiftData.Fc d) ⟶
        S.A.tensorFactors (τ.fac (LiftData.Fc d))) =
      x.a.app X ≫ (kap1 S.A (τ.fac (LiftData.Fc d)) hm hL').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact nat
  rw [e, e', Category.assoc, phiJ_phiMap W hS x.a S.π S.π ψ x.hπ _ _ _ hu' h0',
    ← Category.assoc (kap1 S.A _ _ _).inv, nat', Category.assoc, k]

/-- The action on the next level. -/
def nextA : TMor τ S.liftData.module S.liftData.module where
  app t := phiMap W hS x.a S.π S.π ψ x.hπ t
  prod {T X Y} d := by
    change S.liftData.data.prodMap d ≫ phiMap W hS x.a S.π S.π ψ x.hπ T =
      (phiMap W hS x.a S.π S.π ψ x.hπ X ⊗ phiMap W hS x.a S.π S.π ψ x.hπ Y) ≫
        S.liftData.data.prodMap (τ.prodDatum d)
    rw [S.liftData.data_prodMap d, S.liftData.data_prodMap (τ.prodDatum d), Category.assoc]
    refine (congrArg (fun z => _ ≫ z) (piM_map W hS ψ x d)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (fun z => z ≫ _) ?_
    refine (tensor_comp _ _ _ _).symm.trans (Eq.trans ?_ (tensor_comp _ _ _ _))
    exact congrArg₂ (fun a b => MonoidalCategory.tensorHom a b) (x.hρ X).symm (x.hρ Y).symm
  face {T X} d := by
    change S.liftData.data.faceMap d ≫ phiMap W hS x.a S.π S.π ψ x.hπ T =
      phiMap W hS x.a S.π S.π ψ x.hπ X ≫ S.liftData.data.faceMap (τ.faceDatum d)
    rw [S.liftData.data_faceMap d, S.liftData.data_faceMap (τ.faceDatum d), Category.assoc]
    refine (congrArg (fun z => _ ≫ z) (sg_map W hS ψ x d)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun z => z ≫ _) (x.hρ X).symm

theorem nextA_π (t : FlowTriple P) :
    (nextA W hS ψ x).app t ≫ S.next.π.app (τ.tri t) = S.next.π.app t ≫ ψ.app t :=
  phiMap_proj W hS x.a S.π S.π ψ x.hπ t

theorem nextA_ρ (t : FlowTriple P) :
    phiMap W hS (nextA W hS ψ x) S.next.π S.next.π ψ (nextA_π W hS ψ x) t ≫
        S.next.ρ (τ.tri t) = S.next.ρ t ≫ (nextA W hS ψ x).app t := by
  change phiMap W hS (nextA W hS ψ x) S.nextπ S.nextπ ψ (nextA_π W hS ψ x) t ≫
      S.nextρ (τ.tri t) = S.nextρ t ≫ phiMap W hS x.a S.π S.π ψ x.hπ t
  by_cases h : W.Supp t
  swap
  · exact (isZero_Phi W _ t h).eq_of_src _ _
  unfold Stage.nextρ
  rw [phiMap_pos W hS (nextA W hS ψ x) S.nextπ S.nextπ ψ (nextA_π W hS ψ x) t h,
    phiMap_pos W hS x.a S.π S.π ψ x.hπ t h,
    phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj S.nextπ S.π (idTMor W)
      S.proj_comp_π t h,
    phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj S.nextπ S.π (idTMor W)
      S.proj_comp_π (τ.tri t) (hS t h)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  erw [Iso.inv_hom_id_assoc]
  refine congrArg (fun z => _ ≫ z) ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (fun z => z ≫ _) ?_
  have sq : colimW W hS (nextA W hS ψ x) t h ≫
      colimW W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj (τ.tri t) (hS t h) =
      colimW W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj t h ≫
        colimW W hS x.a t h := by
    refine colimit.hom_ext fun s => ?_
    have ws : (word (nextA W hS ψ x) s.1.1 :
          S.liftData.module.tensorFactors s.1.1 ⟶
            S.liftData.module.tensorFactors (τ.fac s.1.1)) ≫
        (word S.liftData.proj (τ.fac s.1.1) :
          S.liftData.module.tensorFactors (τ.fac s.1.1) ⟶ S.A.tensorFactors (τ.fac s.1.1)) =
        (word S.liftData.proj s.1.1 :
          S.liftData.module.tensorFactors s.1.1 ⟶ S.A.tensorFactors s.1.1) ≫
          word x.a s.1.1 :=
      word_square (nextA W hS ψ x) x.a S.liftData.proj (fun t => x.hρ t) s.1.1
    rw [← Category.assoc, ← Category.assoc, ι_colimW, ι_colimW, Category.assoc, Category.assoc]
    refine (congrArg (fun z => _ ≫ z) (ι_colimW W (τ := Reindex.idR P) (fun _ h => h)
      S.liftData.proj _ _ (facB W hS t h s))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (ι_colimW W hS x.a t h s)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun z => z ≫ _) ws
  have hb : ψ.app t ≫ 𝟙 (W.obj (τ.tri t)) = 𝟙 (W.obj t) ≫ ψ.app t := by
    rw [Category.comp_id, Category.id_comp]
  refine (cylMap_comp (g'' := diag W S.π (τ.tri t) (hS t h)) _ _ _ _ _ _
    (by rw [Category.assoc]; erw [colimW_diag W (τ := Reindex.idR P) (fun _ h => h)
          S.liftData.proj S.nextπ S.π (idTMor W) S.proj_comp_π (τ.tri t) (hS t h)]
        rw [← Category.assoc, colimW_diag W hS (nextA W hS ψ x) S.nextπ S.nextπ ψ
          (nextA_π W hS ψ x) t h, Category.assoc])).trans ?_
  refine Eq.trans ?_ (cylMap_comp _ _ _ _ _ _
    (by rw [Category.assoc, colimW_diag W hS x.a S.π S.π ψ x.hπ t h, ← Category.assoc]
        erw [colimW_diag W (τ := Reindex.idR P) (fun _ h => h) S.liftData.proj S.nextπ S.π
          (idTMor W) S.proj_comp_π t h]
        rw [Category.assoc])).symm
  exact cylMap_congr sq hb _ _

def nextAct : Act W hS ψ S.next where
  a := nextA W hS ψ x
  hπ := nextA_π W hS ψ x
  hρ := nextA_ρ W hS ψ x

def act : ∀ n, Act W hS ψ (stage W n)
  | 0 => act0 W hS ψ
  | n + 1 => nextAct W hS ψ (act n)

def actQ : TMor τ (Qm W) (Qm W) :=
  limMap (fun n => (stage W n).A) (bond W) (fun n => (act W hS ψ n).a)
    (fun n t => (act W hS ψ n).hρ t)

theorem actQ_π (n : ℕ) (t : FlowTriple P) :
    (actQ W hS ψ).app t ≫ (qProj W n).app (τ.tri t) =
      (qProj W n).app t ≫ (act W hS ψ n).a.app t :=
  limApp_π (fun n => (stage W n).A) (bond W) (fun n => (act W hS ψ n).a)
    (fun n t => (act W hS ψ n).hρ t) t n

theorem actQ_ext {M : SuperComplex R} {t : FlowTriple P} {f g : M ⟶ (Qm W).obj t}
    (h : ∀ n, f ≫ (qProj W n).app t = g ≫ (qProj W n).app t) : f = g :=
  tow_ext (fun n => (stage W n).A) (bond W) h

end Action

theorem act_id (hS : ∀ t, W.Supp t → W.Supp ((Reindex.idR P).tri t))
    (ψ : TMor (Reindex.idR P) W W) (hψ : ∀ t, ψ.app t = 𝟙 (W.obj t)) (n : ℕ)
    (t : FlowTriple P) : (act W hS ψ n).a.app t = 𝟙 ((stage W n).A.obj t) := by
  induction n generalizing t with
  | zero => exact hψ t
  | succ n ih =>
    change phiMap W hS (act W hS ψ n).a (stage W n).π (stage W n).π ψ (act W hS ψ n).hπ t = 𝟙 _
    by_cases h : W.Supp t
    swap
    · exact (isZero_Phi W _ t h).eq_of_src _ _
    rw [phiMap_pos W hS _ _ _ ψ _ t h]
    have ea : (act W hS ψ n).a = idTMor (stage W n).A := TMor.ext' ih
    have ec : colimW W hS (act W hS ψ n).a t h = 𝟙 _ := by
      refine colimit.hom_ext fun s => ?_
      have w : (word (act W hS ψ n).a s.1.1 : (stage W n).A.tensorFactors s.1.1 ⟶
          (stage W n).A.tensorFactors s.1.1) = 𝟙 _ := by
        rw [ea]
        exact word_id _ _
      refine (ι_colimW W hS _ t h s).trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact (congrArg (fun z => z ≫ _) w).trans (Category.id_comp _)
    have e2 : cylMap (colimW W hS (act W hS ψ n).a t h) (ψ.app t)
        (colimW_diag W hS _ _ _ ψ (act W hS ψ n).hπ t h) = 𝟙 _ :=
      (cylMap_congr ec (hψ t) _ (by rw [Category.id_comp, Category.comp_id]; rfl)).trans
        (cylMap_id _)
    rw [e2]
    exact (congrArg (fun z => _ ≫ z) (Category.id_comp _)).trans (Iso.hom_inv_id _)

theorem act_comp {τ₁ τ₂ : Reindex P} (hS₁ : ∀ t, W.Supp t → W.Supp (τ₁.tri t))
    (hS₂ : ∀ t, W.Supp t → W.Supp (τ₂.tri t))
    (hS₃ : ∀ t, W.Supp t → W.Supp ((τ₁.comp τ₂).tri t)) (ψ₁ : TMor τ₁ W W) (ψ₂ : TMor τ₂ W W)
    (ψ₃ : TMor (τ₁.comp τ₂) W W) (hψ : ∀ t, ψ₃.app t = ψ₁.app t ≫ ψ₂.app (τ₁.tri t)) (n : ℕ)
    (t : FlowTriple P) :
    (act W hS₃ ψ₃ n).a.app t =
      (act W hS₁ ψ₁ n).a.app t ≫ (act W hS₂ ψ₂ n).a.app (τ₁.tri t) := by
  induction n generalizing t with
  | zero => exact hψ t
  | succ n ih =>
    let x₁ := act W hS₁ ψ₁ n
    let x₂ := act W hS₂ ψ₂ n
    let x₃ := act W hS₃ ψ₃ n
    change phiMap W hS₃ x₃.a (stage W n).π (stage W n).π ψ₃ x₃.hπ t =
      phiMap W hS₁ x₁.a (stage W n).π (stage W n).π ψ₁ x₁.hπ t ≫
        phiMap W hS₂ x₂.a (stage W n).π (stage W n).π ψ₂ x₂.hπ (τ₁.tri t)
    by_cases h : W.Supp t
    swap
    · exact (isZero_Phi W _ t h).eq_of_src _ _
    rw [phiMap_pos W hS₃ _ _ _ ψ₃ _ t h, phiMap_pos W hS₁ _ _ _ ψ₁ _ t h,
      phiMap_pos W hS₂ _ _ _ ψ₂ _ (τ₁.tri t) (hS₁ t h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    refine congrArg (fun z => _ ≫ z) ?_
    rw [← Category.assoc]
    refine Eq.trans ?_ (congrArg (fun z => z ≫ _) (cylMap_comp
      (g'' := diag W (stage W n).π (τ₂.tri (τ₁.tri t)) (hS₂ _ (hS₁ t h))) _ _
      (colimW_diag W hS₁ x₁.a _ _ ψ₁ x₁.hπ t h) _ _
      (colimW_diag W hS₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t) (hS₁ t h))
      (by rw [Category.assoc, colimW_diag W hS₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t) (hS₁ t h),
            ← Category.assoc, colimW_diag W hS₁ x₁.a _ _ ψ₁ x₁.hπ t h, Category.assoc]))).symm
    have ea : x₃.a = x₁.a.comp' x₂.a := TMor.ext' ih
    have ec : colimW W hS₃ x₃.a t h =
        colimW W hS₁ x₁.a t h ≫ colimW W hS₂ x₂.a (τ₁.tri t) (hS₁ t h) := by
      refine colimit.hom_ext fun s => ?_
      have w : (word x₃.a s.1.1 : (stage W n).A.tensorFactors s.1.1 ⟶
            (stage W n).A.tensorFactors ((τ₁.comp τ₂).fac s.1.1)) =
          (word x₁.a s.1.1 : (stage W n).A.tensorFactors s.1.1 ⟶
            (stage W n).A.tensorFactors (τ₁.fac s.1.1)) ≫
            (word x₂.a (τ₁.fac s.1.1) : (stage W n).A.tensorFactors (τ₁.fac s.1.1) ⟶
              (stage W n).A.tensorFactors (τ₂.fac (τ₁.fac s.1.1))) := by
        rw [ea]
        exact word_comp _ _ _
      refine (ι_colimW W hS₃ x₃.a t h s).trans ?_
      rw [← Category.assoc, ι_colimW, Category.assoc]
      refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (ι_colimW W hS₂ x₂.a (τ₁.tri t)
        (hS₁ t h) (facB W hS₁ t h s))).symm
      exact (congrArg (fun z => z ≫ _) w).trans (Category.assoc _ _ _)
    refine congrArg (fun z => z ≫
      (PhiIso W (stage W n).π (τ₂.tri (τ₁.tri t)) (hS₂ _ (hS₁ t h))).inv) ?_
    exact cylMap_congr ec (hψ t) _ (by
      have a := colimW_diag W hS₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t) (hS₁ t h)
      have b := colimW_diag W hS₁ x₁.a _ _ ψ₁ x₁.hπ t h
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun z => _ ≫ z) a).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (fun z => z ≫ _) b).trans ?_
      exact Category.assoc _ _ _)

theorem actQ_id (hS : ∀ t, W.Supp t → W.Supp ((Reindex.idR P).tri t))
    (ψ : TMor (Reindex.idR P) W W) (hψ : ∀ t, ψ.app t = 𝟙 (W.obj t)) (t : FlowTriple P) :
    (actQ W hS ψ).app t = 𝟙 ((Qm W).obj t) := by
  refine actQ_ext W fun n => ?_
  refine (actQ_π W hS ψ n t).trans ?_
  rw [act_id W hS ψ hψ n t]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem actQ_comp {τ₁ τ₂ : Reindex P} (hS₁ : ∀ t, W.Supp t → W.Supp (τ₁.tri t))
    (hS₂ : ∀ t, W.Supp t → W.Supp (τ₂.tri t))
    (hS₃ : ∀ t, W.Supp t → W.Supp ((τ₁.comp τ₂).tri t)) (ψ₁ : TMor τ₁ W W) (ψ₂ : TMor τ₂ W W)
    (ψ₃ : TMor (τ₁.comp τ₂) W W) (hψ : ∀ t, ψ₃.app t = ψ₁.app t ≫ ψ₂.app (τ₁.tri t))
    (t : FlowTriple P) :
    (actQ W hS₃ ψ₃).app t = (actQ W hS₁ ψ₁).app t ≫ (actQ W hS₂ ψ₂).app (τ₁.tri t) := by
  refine actQ_ext W fun n => ?_
  refine (actQ_π W hS₃ ψ₃ n t).trans ?_
  rw [act_comp W hS₁ hS₂ hS₃ ψ₁ ψ₂ ψ₃ hψ n t]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (actQ_π W hS₂ ψ₂ n (τ₁.tri t))).symm
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (fun z => z ≫ _) (actQ_π W hS₁ ψ₁ n t).symm

/-! ## The equivariant solution -/

end ImplicitAtlas.Full.FA.CofibrantExists.Solve

namespace ImplicitAtlas.Full.FA.CofibrantExists

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.CofibrantExists.Solve

/-- Definition 7.4.5 and Lemma 7.4.6: an equivariant solution of the replacement equations. -/
theorem exists_equivariant_solution :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (ρ : GeneratorAction Z P H) {R : Type} [CommRing R] (W : FModule (SuperComplex R) P),
      (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (FModule.Strata W t)) →
      ∀ (act : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
        (∀ t, HEq (act 1 t) (𝟙 (W.obj t))) →
        (∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (ρ.triple h t))) →
        (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
          (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
          W.toFModuleData.faceMap d ≫ act g T = act g U ≫ W.toFModuleData.faceMap d') →
        (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
          (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
          d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
          W.toFModuleData.prodMap d ≫ act g T =
            (act g U ⊗ act g V) ≫ W.toFModuleData.prodMap d') →
        ∃ (Q : FModule (SuperComplex R) P) (π : Q ⟶ W)
          (act' : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t)),
          FModule.ReplacementEquations W Q π ∧
          (∀ t, HEq (act' 1 t) (𝟙 (Q.obj t))) ∧
          (∀ g h t, HEq (act' (g * h) t) (act' h t ≫ act' g (ρ.triple h t))) ∧
          (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
            (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
            Q.toFModuleData.faceMap d ≫ act' g T = act' g U ≫ Q.toFModuleData.faceMap d') ∧
          (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
            (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
            d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
            Q.toFModuleData.prodMap d ≫ act' g T =
              (act' g U ⊗ act' g V) ≫ Q.toFModuleData.prodMap d') ∧
          (∀ g t, π.app t ≫ act g t = act' g t ≫ π.app (ρ.triple g t)) := by
  intro Z P H _ ρ R _ W hc hfin act hunit hcoc hface hprod
  let τ : H → Reindex P := fun g =>
    ⟨fun z p => ρ.act z g p, ρ.a g, fun z p => ρ.action_act z g p⟩
  have τ_one : τ 1 = Reindex.idR P := by
    refine Reindex.ext' (funext fun z => funext fun p => ρ.act_one z p) ?_
    have := ρ.a_hom 1 1
    rw [one_mul] at this
    change ρ.a 1 = 0
    linarith
  have τ_mul : ∀ g h, τ (g * h) = (τ h).comp (τ g) := fun g h =>
    Reindex.ext' (funext fun z => funext fun p => ρ.act_mul z g h p) (ρ.a_hom g h)
  have fd : ∀ g {T U : FlowTriple P} (d : FaceDatum T U)
      (d' : FaceDatum ((τ g).tri T) ((τ g).tri U)), d'.k.val = d.k.val →
      d' = (τ g).faceDatum d := by
    intro g T U d d' hk
    obtain ⟨k, h0, hn, e⟩ := d'
    obtain rfl : k = d.k := Fin.ext hk
    rfl
  have pd : ∀ g {T U V : FlowTriple P} (d : ProdDatum T U V)
      (d' : ProdDatum ((τ g).tri T) ((τ g).tri U) ((τ g).tri V)), d'.k.val = d.k.val →
      HEq d'.q (ρ.act _ g d.q) → d' = (τ g).prodDatum d := by
    intro g T U V d d' hk hq
    obtain ⟨k, q, hl, hr, e1, e2⟩ := d'
    obtain rfl : k = d.k := Fin.ext hk
    obtain rfl : q = (τ g).lab _ d.q := eq_of_heq hq
    rfl
  let ψ : ∀ g, TMor (τ g) W W := fun g =>
    { app := fun t => act g t
      prod := fun {T U V} d => hprod g T U V d ((τ g).prodDatum d) rfl HEq.rfl
      face := fun {T U} d => hface g T U d ((τ g).faceDatum d) rfl }
  have hS : ∀ g t, W.Supp t → W.Supp ((τ g).tri t) := by
    intro g t ht
    refine FModule.Supp.minimal W (fun t => W.Supp ((τ g).tri t)) (fun t ht => ?_)
      (fun t k q hl hr a b => FModule.Supp.of_prodDatum W
        ((τ g).prodDatum (ProdDatum.self t k q hl hr)) a b)
      (fun t k h0 hn a => FModule.Supp.of_faceDatum W
        ((τ g).faceDatum (FaceDatum.self t k h0 hn)) a) t ht
    refine FModule.Supp.nonzero _ (fun hi => ht ?_)
    have hz : IsZero (W.obj ((τ g).tri t)) :=
      (IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _)
    have inverse : ∀ (s : FlowTriple P), s = t → ∀ f : W.obj t ⟶ W.obj s,
        HEq f (𝟙 (W.obj t)) → f = 0 → IsZero (W.obj t) := by
      intro s hs f hf h0
      subst hs
      rw [eq_of_heq hf] at h0
      exact (IsZero.iff_id_eq_zero _).mpr h0
    have back : (τ g⁻¹).tri ((τ g).tri t) = t := by
      have e : (τ g).comp (τ g⁻¹) = Reindex.idR P := by
        rw [← τ_mul, inv_mul_cancel, τ_one]
      exact congrArg (fun σ : Reindex P => σ.tri t) e
    have comp : HEq (act g t ≫ act g⁻¹ (ρ.triple g t)) (𝟙 (W.obj t)) := by
      have h1 := hcoc g⁻¹ g t
      rw [inv_mul_cancel] at h1
      exact h1.symm.trans (hunit t)
    have zero : act g t = 0 := hz.eq_of_tgt _ _
    have hzt : IsZero (W.obj t) := inverse _ back _ comp (by rw [zero, zero_comp])
    exact ⟨hzt.isInitial⟩
  have hw : W.ReplacementInput := ⟨hc, hfin⟩
  refine ⟨Qm W, (qπ W).toHom, fun g t => (actQ W (hS g) (ψ g)).app t, equations W hw,
    ?_, ?_, ?_, ?_, ?_⟩
  · have key : ∀ (σ : Reindex P), σ = Reindex.idR P → ∀ (φ : TMor σ W W)
        (hσ : ∀ t, W.Supp t → W.Supp (σ.tri t)), (∀ t, HEq (φ.app t) (𝟙 (W.obj t))) →
        ∀ t, HEq ((actQ W hσ φ).app t) (𝟙 ((Qm W).obj t)) := by
      intro σ e φ hσ hφ t
      subst e
      exact heq_of_eq (actQ_id W hσ φ (fun t => eq_of_heq (hφ t)) t)
    exact key (τ 1) τ_one (ψ 1) (hS 1) hunit
  · intro g h t
    have key : ∀ (σ₁ σ₂ σ₃ : Reindex P), σ₃ = σ₁.comp σ₂ → ∀ (φ₁ : TMor σ₁ W W)
        (φ₂ : TMor σ₂ W W) (φ₃ : TMor σ₃ W W) (h₁ : ∀ t, W.Supp t → W.Supp (σ₁.tri t))
        (h₂ : ∀ t, W.Supp t → W.Supp (σ₂.tri t)) (h₃ : ∀ t, W.Supp t → W.Supp (σ₃.tri t)),
        (∀ t, HEq (φ₃.app t) (φ₁.app t ≫ φ₂.app (σ₁.tri t))) → ∀ t,
        HEq ((actQ W h₃ φ₃).app t)
          ((actQ W h₁ φ₁).app t ≫ (actQ W h₂ φ₂).app (σ₁.tri t)) := by
      intro σ₁ σ₂ σ₃ e φ₁ φ₂ φ₃ h₁ h₂ h₃ hφ t
      subst e
      exact heq_of_eq (actQ_comp W h₁ h₂ h₃ φ₁ φ₂ φ₃ (fun t => eq_of_heq (hφ t)) t)
    exact key (τ h) (τ g) (τ (g * h)) (τ_mul g h) (ψ h) (ψ g) (ψ (g * h)) (hS h) (hS g)
      (hS (g * h)) (fun t => hcoc g h t) t
  · intro g T U d d' hk
    obtain rfl := fd g d d' hk
    exact (actQ W (hS g) (ψ g)).face d
  · intro g T U V d d' hk hq
    obtain rfl := pd g d d' hk hq
    exact (actQ W (hS g) (ψ g)).prod d
  · intro g t
    exact (actQ_π W (hS g) (ψ g) 0 t).symm

end ImplicitAtlas.Full.FA.CofibrantExists
end
