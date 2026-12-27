import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Words
import ImplicitAtlas.Impl.Full.FA.FModuleDef.PullbackFunctoriality
import ImplicitAtlas.Specs.Full.FA.PosetOfStrata

/-!
Pardon §7.1, (7.1.1)-(7.1.6): the elementary operations on tensor words with at most three
factors, written out in terms of the product and face maps.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists.Solve

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors

universe v u

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ## Words of length one, two and three -/

def word1 : ∀ (n : ℕ) (X : Fin n → C) (h : n = 1), tensorFam n X ≅ 𝟙_ C ⊗ X ⟨0, by omega⟩
  | _, _, rfl => Iso.refl _

def word2 : ∀ (n : ℕ) (X : Fin n → C) (h : n = 2),
    tensorFam n X ≅ (𝟙_ C ⊗ X ⟨0, by omega⟩) ⊗ X ⟨1, by omega⟩
  | _, _, rfl => Iso.refl _

def word3 : ∀ (n : ℕ) (X : Fin n → C) (h : n = 3),
    tensorFam n X ≅ ((𝟙_ C ⊗ X ⟨0, by omega⟩) ⊗ X ⟨1, by omega⟩) ⊗ X ⟨2, by omega⟩
  | _, _, rfl => Iso.refl _

theorem word1_natural (n : ℕ) {X Y : Fin n → C} (h : n = 1) (f : ∀ i, X i ⟶ Y i) :
    tensorFamMap n f ≫ (word1 n Y h).hom =
      (word1 n X h).hom ≫ (𝟙 (𝟙_ C) ⊗ f ⟨0, by omega⟩) := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem word2_natural (n : ℕ) {X Y : Fin n → C} (h : n = 2) (f : ∀ i, X i ⟶ Y i) :
    tensorFamMap n f ≫ (word2 n Y h).hom =
      (word2 n X h).hom ≫ ((𝟙 (𝟙_ C) ⊗ f ⟨0, by omega⟩) ⊗ f ⟨1, by omega⟩) := by
  subst h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem word1_cast {n m : ℕ} (e : n = m) (X : Fin m → C) (h : m = 1) :
    eqToHom (tensorFam_cast e X) ≫ (word1 n (fun i => X (i.cast e)) (e.trans h)).hom =
      (word1 m X h).hom := by
  subst e
  exact Category.id_comp _

theorem word2_cast {n m : ℕ} (e : n = m) (X : Fin m → C) (h : m = 2) :
    eqToHom (tensorFam_cast e X) ≫ (word2 n (fun i => X (i.cast e)) (e.trans h)).hom =
      (word2 m X h).hom := by
  subst e
  exact Category.id_comp _

theorem word3_cast {n m : ℕ} (e : n = m) (X : Fin m → C) (h : m = 3) :
    eqToHom (tensorFam_cast e X) ≫ (word3 n (fun i => X (i.cast e)) (e.trans h)).hom =
      (word3 m X h).hom := by
  subst e
  exact Category.id_comp _

theorem word1_square (n : ℕ) {X Y : Fin n → C} (h : n = 1) (f : ∀ i, X i ⟶ Y i) {M N : C}
    (a : M ⟶ N) (eX : X ⟨0, by omega⟩ ≅ M) (eY : Y ⟨0, by omega⟩ ≅ N)
    (H : f ⟨0, by omega⟩ ≫ eY.hom = eX.hom ≫ a) :
    tensorFamMap n f ≫ (word1 n Y h ≪≫ λ_ _ ≪≫ eY).hom =
      (word1 n X h ≪≫ λ_ _ ≪≫ eX).hom ≫ a := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, word1_natural n h f, Category.assoc, id_tensorHom,
    leftUnitor_naturality_assoc, H]

theorem word2_square (n : ℕ) {X Y : Fin n → C} (h : n = 2) (f : ∀ i, X i ⟶ Y i)
    {M0 N0 M1 N1 : C} (a0 : M0 ⟶ N0) (a1 : M1 ⟶ N1)
    (eX0 : X ⟨0, by omega⟩ ≅ M0) (eY0 : Y ⟨0, by omega⟩ ≅ N0)
    (eX1 : X ⟨1, by omega⟩ ≅ M1) (eY1 : Y ⟨1, by omega⟩ ≅ N1)
    (H0 : f ⟨0, by omega⟩ ≫ eY0.hom = eX0.hom ≫ a0)
    (H1 : f ⟨1, by omega⟩ ≫ eY1.hom = eX1.hom ≫ a1) :
    tensorFamMap n f ≫ (word2 n Y h ≪≫ tensorIso (λ_ _ ≪≫ eY0) eY1).hom =
      (word2 n X h ≪≫ tensorIso (λ_ _ ≪≫ eX0) eX1).hom ≫ (a0 ⊗ a1) := by
  simp only [Iso.trans_hom, tensorIso_hom, Category.assoc]
  rw [← Category.assoc, word2_natural n h f, Category.assoc, ← tensor_comp, ← tensor_comp]
  refine congrArg (fun z => (word2 n X h).hom ≫ z) ?_
  rw [id_tensorHom, leftUnitor_naturality_assoc, H0, Category.assoc, H1]

/-! ## Exposing an adjacent pair -/

theorem eqToHom_tensor2 {M0 M1 N0 N1 : C} (e0 : M0 = N0) (e1 : M1 = N1)
    (h : (𝟙_ C ⊗ M0) ⊗ M1 = (𝟙_ C ⊗ N0) ⊗ N1) :
    eqToHom h = (𝟙 (𝟙_ C) ⊗ eqToHom e0) ⊗ eqToHom e1 := by
  subst e0 e1
  simp

theorem pair21 (n : ℕ) (hn : n = 1) (X : Fin (n + 1) → C) (k : Fin n) {Y : Fin n → C}
    (g : ∀ i, pairFam X k i ⟶ Y i)
    (e : X ⟨0, by omega⟩ ⊗ X ⟨1, by omega⟩ = pairFam X k ⟨0, by omega⟩) :
    tensorPair n X k ≫ tensorFamMap n g ≫ (word1 n Y hn).hom =
      (word2 (n + 1) X (by omega)).hom ≫
        (α_ (𝟙_ C) (X ⟨0, by omega⟩) (X ⟨1, by omega⟩)).hom ≫
          (𝟙 (𝟙_ C) ⊗ (eqToHom e ≫ g ⟨0, by omega⟩)) := by
  subst hn
  obtain rfl : k = Fin.last 0 := Subsingleton.elim _ _
  have h1 : tensorPair 1 X (Fin.last 0) =
      (α_ (𝟙_ C) (X 0) (X 1)).hom ≫ eqToHom (pairFam_last 0 X).symm := by
    simp only [tensorPair, Fin.lastCases_last]
    rfl
  have h2 : eqToHom (pairFam_last 0 X).symm = 𝟙 (𝟙_ C) ⊗ eqToHom e :=
    eqToHom_unit_tensor e _
  change tensorPair 1 X (Fin.last 0) ≫ (𝟙 (𝟙_ C) ⊗ g (Fin.last 0)) ≫ 𝟙 _ =
    𝟙 _ ≫ (α_ (𝟙_ C) (X 0) (X 1)).hom ≫ (𝟙 (𝟙_ C) ⊗ (eqToHom e ≫ g (Fin.last 0)))
  refine (congrArg (fun z => z ≫ _) h1).trans ?_
  rw [h2]
  simp only [Category.comp_id, Category.id_comp, Category.assoc]
  refine congrArg (fun z => (α_ (𝟙_ C) (X 0) (X 1)).hom ≫ z) ?_
  exact (tensor_comp _ _ _ _).symm.trans (by rw [Category.id_comp])

theorem pair32_zero (n : ℕ) (hn : n = 2) (X : Fin (n + 1) → C) (k : Fin n) (hk : k.val = 0)
    {Y : Fin n → C} (g : ∀ i, pairFam X k i ⟶ Y i)
    (e0 : X ⟨0, by omega⟩ ⊗ X ⟨1, by omega⟩ = pairFam X k ⟨0, by omega⟩)
    (e1 : X ⟨2, by omega⟩ = pairFam X k ⟨1, by omega⟩) :
    tensorPair n X k ≫ tensorFamMap n g ≫ (word2 n Y hn).hom =
      (word3 (n + 1) X (by omega)).hom ≫
        (((α_ (𝟙_ C) (X ⟨0, by omega⟩) (X ⟨1, by omega⟩)).hom ≫
            (𝟙 (𝟙_ C) ⊗ (eqToHom e0 ≫ g ⟨0, by omega⟩))) ⊗
          (eqToHom e1 ≫ g ⟨1, by omega⟩)) := by
  subst hn
  obtain rfl : k = Fin.castSucc (Fin.last 0) := Fin.ext (by simpa using hk)
  have hT : (𝟙_ C ⊗ (X 0 ⊗ X 1)) ⊗ X 2 =
      tensorFam 2 (pairFam X (Fin.castSucc (Fin.last 0))) := by
    change _ = (𝟙_ C ⊗ pairFam X (Fin.castSucc (Fin.last 0)) ⟨0, by omega⟩) ⊗
      pairFam X (Fin.castSucc (Fin.last 0)) ⟨1, by omega⟩
    rw [← e0, ← e1]
    rfl
  have h1 : tensorPair 2 X (Fin.castSucc (Fin.last 0)) =
      ((α_ (𝟙_ C) (X 0) (X 1)).hom ⊗ 𝟙 (X 2)) ≫ eqToHom hT := by
    have h0 : tensorPair 1 (fun j => X j.castSucc) (Fin.last 0) =
        (α_ (𝟙_ C) (X 0) (X 1)).hom ≫
          eqToHom (pairFam_last 0 (fun j => X j.castSucc)).symm := by
      simp only [tensorPair, Fin.lastCases_last]
      rfl
    have h3 : tensorPair 2 X (Fin.castSucc (Fin.last 0)) =
        (tensorPair 1 (fun j => X j.castSucc) (Fin.last 0) ⊗ 𝟙 (X (Fin.last 2))) ≫
          eqToHom (pairFam_castSucc 1 X (Fin.last 0)).symm := by
      conv_lhs => unfold tensorPair
      exact Fin.lastCases_castSucc _
    rw [h3, h0]
    have h5 : ((α_ (𝟙_ C) (X 0) (X 1)).hom ≫
          eqToHom (pairFam_last 0 (fun j => X j.castSucc)).symm) ⊗ 𝟙 (X (Fin.last 2)) =
        ((α_ (𝟙_ C) (X 0) (X 1)).hom ⊗ 𝟙 (X (Fin.last 2))) ≫
          (eqToHom (pairFam_last 0 (fun j => X j.castSucc)).symm ⊗ 𝟙 (X (Fin.last 2))) := by
      rw [← tensor_comp, Category.comp_id]
    have h4 : eqToHom (pairFam_last 0 (fun j => X j.castSucc)).symm ⊗ 𝟙 (X (Fin.last 2)) =
        eqToHom (congrArg (fun z => tensorObj z (X (Fin.last 2)))
          (pairFam_last 0 (fun j => X j.castSucc)).symm) := by
      rw [tensorHom_id, eqToHom_whiskerRight]
    rw [h5, h4, Category.assoc, eqToHom_trans]
    rfl
  have h2 : eqToHom hT = (𝟙 (𝟙_ C) ⊗ eqToHom e0) ⊗ eqToHom e1 := eqToHom_tensor2 e0 e1 _
  change tensorPair 2 X (Fin.castSucc (Fin.last 0)) ≫
      ((𝟙 (𝟙_ C) ⊗ g (Fin.castSucc (Fin.last 0))) ⊗ g (Fin.last 1)) ≫ 𝟙 _ =
    𝟙 _ ≫ (((α_ (𝟙_ C) (X 0) (X 1)).hom ≫
        (𝟙 (𝟙_ C) ⊗ (eqToHom e0 ≫ g (Fin.castSucc (Fin.last 0))))) ⊗
      (eqToHom e1 ≫ g (Fin.last 1)))
  refine (congrArg (fun z => z ≫ _) h1).trans ?_
  rw [h2]
  simp only [Category.comp_id, Category.id_comp, Category.assoc]
  erw [← tensor_comp, ← tensor_comp]
  simp only [Category.id_comp, Category.comp_id, ← tensor_comp]

theorem pair32_one (n : ℕ) (hn : n = 2) (X : Fin (n + 1) → C) (k : Fin n) (hk : k.val = 1)
    {Y : Fin n → C} (g : ∀ i, pairFam X k i ⟶ Y i)
    (e0 : X ⟨0, by omega⟩ = pairFam X k ⟨0, by omega⟩)
    (e1 : X ⟨1, by omega⟩ ⊗ X ⟨2, by omega⟩ = pairFam X k ⟨1, by omega⟩) :
    tensorPair n X k ≫ tensorFamMap n g ≫ (word2 n Y hn).hom =
      (word3 (n + 1) X (by omega)).hom ≫
        (α_ (𝟙_ C ⊗ X ⟨0, by omega⟩) (X ⟨1, by omega⟩) (X ⟨2, by omega⟩)).hom ≫
          ((𝟙 (𝟙_ C) ⊗ (eqToHom e0 ≫ g ⟨0, by omega⟩)) ⊗
            (eqToHom e1 ≫ g ⟨1, by omega⟩)) := by
  subst hn
  obtain rfl : k = Fin.last 1 := Fin.ext (by simpa using hk)
  have hT : (𝟙_ C ⊗ X 0) ⊗ (X 1 ⊗ X 2) = tensorFam 2 (pairFam X (Fin.last 1)) := by
    change _ = (𝟙_ C ⊗ pairFam X (Fin.last 1) ⟨0, by omega⟩) ⊗
      pairFam X (Fin.last 1) ⟨1, by omega⟩
    rw [← e0, ← e1]
    rfl
  have h1 : tensorPair 2 X (Fin.last 1) =
      (α_ (tensorObj (𝟙_ C) (X 0)) (X 1) (X 2)).hom ≫ eqToHom hT := by
    conv_lhs => unfold tensorPair
    exact Fin.lastCases_last
  have h2 : eqToHom hT = (𝟙 (𝟙_ C) ⊗ eqToHom e0) ⊗ eqToHom e1 := eqToHom_tensor2 e0 e1 _
  change tensorPair 2 X (Fin.last 1) ≫
      ((𝟙 (𝟙_ C) ⊗ g (Fin.castSucc (Fin.last 0))) ⊗ g (Fin.last 1)) ≫ 𝟙 _ =
    𝟙 _ ≫ (α_ (tensorObj (𝟙_ C) (X 0)) (X 1) (X 2)).hom ≫
      ((𝟙 (𝟙_ C) ⊗ (eqToHom e0 ≫ g (Fin.castSucc (Fin.last 0)))) ⊗
        (eqToHom e1 ≫ g (Fin.last 1)))
  refine (congrArg (fun z => z ≫ _) h1).trans ?_
  rw [h2]
  simp only [Category.comp_id, Category.id_comp, Category.assoc]
  refine congrArg (fun z => (α_ (tensorObj (𝟙_ C) (X 0)) (X 1) (X 2)).hom ≫ z) ?_
  erw [← tensor_comp, ← tensor_comp]
  simp only [Category.id_comp]

/-! ## The chosen isomorphisms -/

variable (A : FModule C P) {t : FlowTriple P}

def kap1 (u : FlowFactors t) (h : u.m = 1) {T : FlowTriple P}
    (hT : u.factor ⟨0, by omega⟩ = T) : A.tensorFactors u ≅ A.obj T :=
  word1 u.m (fun i => A.obj (u.factor i)) h ≪≫ λ_ _ ≪≫ eqToIso (congrArg A.obj hT)

def kap2 (u : FlowFactors t) (h : u.m = 2) {L R : FlowTriple P}
    (hL : u.factor ⟨0, by omega⟩ = L) (hR : u.factor ⟨1, by omega⟩ = R) :
    A.tensorFactors u ≅ A.obj L ⊗ A.obj R :=
  word2 u.m (fun i => A.obj (u.factor i)) h ≪≫
    tensorIso (λ_ _ ≪≫ eqToIso (congrArg A.obj hL)) (eqToIso (congrArg A.obj hR))

def kap3 (u : FlowFactors t) (h : u.m = 3) {L M R : FlowTriple P}
    (hL : u.factor ⟨0, by omega⟩ = L) (hM : u.factor ⟨1, by omega⟩ = M)
    (hR : u.factor ⟨2, by omega⟩ = R) :
    A.tensorFactors u ≅ (A.obj L ⊗ A.obj M) ⊗ A.obj R :=
  word3 u.m (fun i => A.obj (u.factor i)) h ≪≫
    tensorIso (tensorIso (λ_ _ ≪≫ eqToIso (congrArg A.obj hL)) (eqToIso (congrArg A.obj hM)))
      (eqToIso (congrArg A.obj hR))

theorem compose_top_kap (t : FlowTriple P) :
    A.compose (FlowFactors.top t) =
      (kap1 A (FlowFactors.top t) rfl (FlowFactors.top_factor t _)).hom := by
  rw [A.compose_top t]
  exact (Category.id_comp _).symm

theorem kap1_natural {τ : Reindex P} {A B : FModule C P} (φ : TMor τ A B) (u : FlowFactors t)
    (h : u.m = 1) {T : FlowTriple P} (hT : u.factor ⟨0, by omega⟩ = T)
    (hT' : (τ.fac u).factor ⟨0, show 0 < u.m by omega⟩ = τ.tri T) :
    word φ u ≫ (kap1 B (τ.fac u) h hT').hom = (kap1 A u h hT).hom ≫ φ.app T := by
  subst hT
  refine word1_square u.m h _ (φ.app _) (eqToIso rfl) (eqToIso (congrArg B.obj hT')) ?_
  simp

theorem kap2_natural {τ : Reindex P} {A B : FModule C P} (φ : TMor τ A B) (u : FlowFactors t)
    (h : u.m = 2) {L R : FlowTriple P} (hL : u.factor ⟨0, by omega⟩ = L)
    (hR : u.factor ⟨1, by omega⟩ = R)
    (hL' : (τ.fac u).factor ⟨0, show 0 < u.m by omega⟩ = τ.tri L)
    (hR' : (τ.fac u).factor ⟨1, show 1 < u.m by omega⟩ = τ.tri R) :
    word φ u ≫ (kap2 B (τ.fac u) h hL' hR').hom =
      (kap2 A u h hL hR).hom ≫ (φ.app L ⊗ φ.app R) := by
  subst hL hR
  refine word2_square u.m h _ (φ.app _) (φ.app _) (eqToIso rfl) (eqToIso (congrArg B.obj hL'))
    (eqToIso rfl) (eqToIso (congrArg B.obj hR')) ?_ ?_
  · simp
  · simp

/-! ## A product decomposition never has a factor equal to the whole -/

theorem datum_ne_left {T X Y : FlowTriple P} (d : ProdDatum T X Y) : T ≠ X := by
  intro h
  subst h
  have hk : d.k.val = T.n := congrArg FlowTriple.n d.left_eq
  have hq : (⟨_, d.q⟩ : P.total) = ⟨_, T.q⟩ := by
    have h1 := FlowTriple.left_q_total T d.k d.q d.hl
    rw [show (⟨_, (T.left d.k d.q d.hl).q⟩ : P.total) = ⟨_, T.q⟩ from
      congrArg (fun s : FlowTriple P => (⟨_, s.q⟩ : P.total)) d.left_eq] at h1
    exact h1.symm
  rcases d.hr with h | h
  · omega
  · have := total_action hq
    dsimp only at this
    linarith

theorem datum_ne_right {T X Y : FlowTriple P} (d : ProdDatum T X Y) : T ≠ Y := by
  intro h
  subst h
  have hn : T.n - d.k.val = T.n := congrArg FlowTriple.n d.right_eq
  have hk : d.k.val = 0 := by
    have := d.k.isLt
    omega
  have hp : (⟨_, d.q⟩ : P.total) = ⟨_, T.p⟩ := by
    have h1 := FlowTriple.right_p_total T d.k d.q d.hr
    rw [show (⟨_, (T.right d.k d.q d.hr).p⟩ : P.total) = ⟨_, T.p⟩ from
      congrArg (fun s : FlowTriple P => (⟨_, s.p⟩ : P.total)) d.right_eq] at h1
    exact h1.symm
  rcases d.hl with h | h
  · omega
  · have := total_action hp
    dsimp only at this
    linarith

/-! ## Product steps -/

theorem assoc_unit (M N : C) :
    (α_ (𝟙_ C) M N).hom ≫ (λ_ (M ⊗ N)).hom = (λ_ M).hom ⊗ 𝟙 N := by
  rw [tensorHom_id]
  monoidal_coherence

theorem prod21_glue {X0 X1 Y0 Y1 Q T : C} (q : X0 ⊗ X1 ⟶ Q) (f : Q ⟶ T) (a : X0 ⟶ Y0)
    (b : X1 ⟶ Y1) (m : Y0 ⊗ Y1 ⟶ T) (H : q ≫ f = (a ⊗ b) ≫ m) :
    ((α_ (𝟙_ C) X0 X1).hom ≫ (𝟙 (𝟙_ C) ⊗ q)) ≫ (λ_ Q).hom ≫ f =
      (((λ_ X0).hom ≫ a) ⊗ b) ≫ m := by
  rw [Category.assoc, id_tensorHom, leftUnitor_naturality_assoc, H, ← Category.assoc,
    ← Category.assoc, assoc_unit, ← tensor_comp, Category.id_comp]

theorem prod32_glue_zero {X0 X1 X2 Y0 Y1 Y2 Q0 Q1 T : C} (q0 : X0 ⊗ X1 ⟶ Q0) (g0 : Q0 ⟶ T)
    (q1 : X2 ⟶ Q1) (g1 : Q1 ⟶ Y2) (a : X0 ⟶ Y0) (b : X1 ⟶ Y1) (c : X2 ⟶ Y2)
    (m : Y0 ⊗ Y1 ⟶ T) (H0 : q0 ≫ g0 = (a ⊗ b) ≫ m) (H1 : q1 ≫ g1 = c) :
    (((α_ (𝟙_ C) X0 X1).hom ≫ (𝟙 (𝟙_ C) ⊗ q0)) ⊗ q1) ≫ (((λ_ Q0).hom ≫ g0) ⊗ g1) =
      ((((λ_ X0).hom ≫ a) ⊗ b) ⊗ c) ≫ (m ⊗ 𝟙 Y2) := by
  rw [← tensor_comp, ← tensor_comp, Category.comp_id, H1, prod21_glue q0 g0 a b m H0]

theorem prod32_glue_one {X0 X1 X2 Y0 Y1 Y2 Q0 Q1 T : C} (q0 : X0 ⟶ Q0) (g0 : Q0 ⟶ Y0)
    (q1 : X1 ⊗ X2 ⟶ Q1) (g1 : Q1 ⟶ T) (a : X0 ⟶ Y0) (b : X1 ⟶ Y1) (c : X2 ⟶ Y2)
    (m : Y1 ⊗ Y2 ⟶ T) (H0 : q0 ≫ g0 = a) (H1 : q1 ≫ g1 = (b ⊗ c) ≫ m) :
    ((α_ (𝟙_ C ⊗ X0) X1 X2).hom ≫ ((𝟙 (𝟙_ C) ⊗ q0) ⊗ q1)) ≫ (((λ_ Q0).hom ≫ g0) ⊗ g1) =
      ((((λ_ X0).hom ≫ a) ⊗ b) ⊗ c) ≫ (α_ Y0 Y1 Y2).hom ≫ (𝟙 Y0 ⊗ m) := by
  rw [Category.assoc, ← tensor_comp, associator_naturality_assoc, ← tensor_comp,
    Category.comp_id, H1, id_tensorHom, leftUnitor_naturality_assoc, H0]

theorem absorb_map {M N K L : C} (e : M = N) (e₂ : N = M) (q : N ⟶ K) (m : M ⟶ K)
    (h : q = eqToHom e₂ ≫ m) (f : K ⟶ L) (g : M ⟶ L) (H : m ≫ f = g) :
    (eqToHom e ≫ q) ≫ f = g := by
  subst h H
  simp

theorem absorb_eqToHom {M N K L : C} (e : M = N) (q : N ⟶ K) (e₂ : N = K) (h : q = eqToHom e₂)
    (f : K = L) (g : M = L) : (eqToHom e ≫ q) ≫ eqToHom f = eqToHom g := by
  subst h
  simp

theorem chain_glue {A0 A1 A2 A3 A4 B D : C} (c : A0 ⟶ A1) (f : A1 ⟶ A2) (g : A2 ⟶ A3)
    (w : A3 ⟶ A4) (h : A4 ⟶ D) (w' : A1 ⟶ B) (S : B ⟶ A4) (wu : A0 ⟶ B) (R : B ⟶ D)
    (key : f ≫ g ≫ w = w' ≫ S) (cast : c ≫ w' = wu) (glue : S ≫ h = R) :
    c ≫ f ≫ g ≫ w ≫ h = wu ≫ R := by
  calc c ≫ f ≫ g ≫ w ≫ h = c ≫ (f ≫ g ≫ w) ≫ h := by simp only [Category.assoc]
    _ = c ≫ (w' ≫ S) ≫ h := by rw [key]
    _ = (c ≫ w') ≫ S ≫ h := by simp only [Category.assoc]
    _ = wu ≫ R := by rw [cast, glue]

theorem shape_prod21 {u v : FlowFactors t} (c : Coarsens u v) (hp : c.IsProd)
    (hc : c.IsProd ∨ c.IsFace) (hu : u.m = 2) (hv : v.m = 1) {T X Y : FlowTriple P}
    (d : ProdDatum T X Y) (hT : v.factor ⟨0, by omega⟩ = T)
    (hX : u.factor ⟨0, by omega⟩ = X) (hY : u.factor ⟨1, by omega⟩ = Y) :
    A.elemStep c hc ≫ (kap1 A v hv hT).hom =
      (kap2 A u hu hX hY).hom ≫ A.toFModuleData.prodMap d := by
  have hv0 : 0 < v.m := by omega
  obtain ⟨slot, skip, before, after, datum, cut, middle⟩ := c.productPosition hp
  obtain rfl : slot = ⟨0, hv0⟩ := Fin.ext (by have := slot.isLt; show slot.val = 0; omega)
  let p : c.ProductPosition hp := ⟨⟨0, hv0⟩, skip, before, after, datum, cut, middle⟩
  rw [A.elemStep_prod hc p]
  have hslot : A.productComponent p ⟨0, hv0⟩ =
      eqToHom (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, hv0⟩) ≫
        A.toFModuleData.prodMap datum :=
    ProdFaceDiamond.prodComp_slot A p
  have key := pair21 v.m hv (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, by omega⟩
    (A.productComponent p) (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, hv0⟩).symm
  unfold FModule.productStep kap1 kap2
  simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Category.assoc]
  refine chain_glue _ _ _ _ _ _ _ _ _ key
    (word2_cast (C := C) hp.1 (fun j => A.obj (u.factor j)) hu) ?_
  refine prod21_glue _ _ _ _ _ ?_
  rw [hslot]
  simp only [Category.assoc, eqToHom_trans_assoc]
  exact (Category.id_comp _).trans
    (FModuleData.prodMap_congr A.toFModuleData hT hX hY datum d).symm

theorem shape_prod32_zero {u v : FlowFactors t} (c : Coarsens u v) (hp : c.IsProd)
    (hc : c.IsProd ∨ c.IsFace) (hu : u.m = 3) (hv : v.m = 2) {T X Y D : FlowTriple P}
    (d : ProdDatum T X Y) (hT : v.factor ⟨0, by omega⟩ = T) (hD : v.factor ⟨1, by omega⟩ = D)
    (hX : u.factor ⟨0, by omega⟩ = X) (hY : u.factor ⟨1, by omega⟩ = Y)
    (hD' : u.factor ⟨2, by omega⟩ = D) :
    A.elemStep c hc ≫ (kap2 A v hv hT hD).hom =
      (kap3 A u hu hX hY hD').hom ≫ (A.toFModuleData.prodMap d ⊗ 𝟙 (A.obj D)) := by
  have hv0 : 0 < v.m := by omega
  obtain ⟨slot, skip, before, after, datum, cut, middle⟩ := c.productPosition hp
  have hs : slot.val = 0 := by
    have h2 := slot.isLt
    by_contra hne
    have h1 : slot.val = 1 := by omega
    have := before ⟨0, by omega⟩ (show (0 : ℕ) < slot.val by omega)
    exact datum_ne_left d (hT.symm.trans (this.trans hX))
  obtain rfl : slot = ⟨0, hv0⟩ := Fin.ext hs
  let p : c.ProductPosition hp := ⟨⟨0, by omega⟩, skip, before, after, datum, cut, middle⟩
  rw [A.elemStep_prod hc p]
  have hslot : A.productComponent p ⟨0, by omega⟩ =
      eqToHom (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, hv0⟩) ≫
        A.toFModuleData.prodMap datum :=
    ProdFaceDiamond.prodComp_slot A p
  have h01 : (⟨0, by omega⟩ : Fin v.m) < ⟨1, by omega⟩ := show (0 : ℕ) < 1 by omega
  have hoff := ProdFaceDiamond.prodComp_gt A p (i := ⟨1, by omega⟩) h01
  have key := pair32_zero v.m hv (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, by omega⟩ rfl
    (A.productComponent p) (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, hv0⟩).symm
    (ProdFaceDiamond.pairFam_gt (fun j => A.obj (u.factor (j.cast hp.1))) h01).symm
  unfold FModule.productStep kap2 kap3
  simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Category.assoc]
  refine chain_glue _ _ _ _ _ _ _ _ _ key
    (word3_cast (C := C) hp.1 (fun j => A.obj (u.factor j)) hu) ?_
  refine prod32_glue_zero _ _ _ _ _ _ _ _ ?_ ?_
  · exact absorb_map _ (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨0, hv0⟩) _ _
      hslot _ _ (FModuleData.prodMap_congr A.toFModuleData hT hX hY datum d).symm
  · exact absorb_eqToHom _ _ _ (hoff.trans (eqToHom_trans _ _)) _ _

theorem shape_prod32_one {u v : FlowFactors t} (c : Coarsens u v) (hp : c.IsProd)
    (hc : c.IsProd ∨ c.IsFace) (hu : u.m = 3) (hv : v.m = 2) {T X Y D : FlowTriple P}
    (d : ProdDatum T Y D) (hX' : v.factor ⟨0, by omega⟩ = X) (hT : v.factor ⟨1, by omega⟩ = T)
    (hX : u.factor ⟨0, by omega⟩ = X) (hY : u.factor ⟨1, by omega⟩ = Y)
    (hD : u.factor ⟨2, by omega⟩ = D) :
    A.elemStep c hc ≫ (kap2 A v hv hX' hT).hom =
      (kap3 A u hu hX hY hD).hom ≫ (α_ (A.obj X) (A.obj Y) (A.obj D)).hom ≫
        (𝟙 (A.obj X) ⊗ A.toFModuleData.prodMap d) := by
  have hv0 : 0 < v.m := by omega
  obtain ⟨slot, skip, before, after, datum, cut, middle⟩ := c.productPosition hp
  have hv1 : 1 < v.m := by omega
  have hs : slot.val = 1 := by
    have h2 := slot.isLt
    by_contra hne
    have h1 : slot.val = 0 := by omega
    have := after ⟨1, by omega⟩ (show slot.val < (1 : ℕ) by omega)
    exact datum_ne_right d (hT.symm.trans (this.trans hD))
  obtain rfl : slot = ⟨1, hv1⟩ := Fin.ext hs
  let p : c.ProductPosition hp := ⟨⟨1, by omega⟩, skip, before, after, datum, cut, middle⟩
  rw [A.elemStep_prod hc p]
  have hslot : A.productComponent p ⟨1, by omega⟩ =
      eqToHom (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨1, hv1⟩) ≫
        A.toFModuleData.prodMap datum :=
    ProdFaceDiamond.prodComp_slot A p
  have h01 : (⟨0, by omega⟩ : Fin v.m) < ⟨1, by omega⟩ := show (0 : ℕ) < 1 by omega
  have hoff := ProdFaceDiamond.prodComp_lt A p (i := ⟨0, by omega⟩) h01
  have key := pair32_one v.m hv (fun j => A.obj (u.factor (j.cast hp.1))) ⟨1, by omega⟩ rfl
    (A.productComponent p) (ProdFaceDiamond.pairFam_lt (fun j => A.obj (u.factor (j.cast hp.1))) h01).symm
    (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨1, hv1⟩).symm
  unfold FModule.productStep kap2 kap3
  simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Category.assoc]
  refine chain_glue _ _ _ _ _ _ _ _ _ key
    (word3_cast (C := C) hp.1 (fun j => A.obj (u.factor j)) hu) ?_
  refine prod32_glue_one _ _ _ _ _ _ _ _ ?_ ?_
  · exact absorb_eqToHom _ _ _ (hoff.trans (eqToHom_trans _ _)) _ _
  · exact absorb_map _ (ProdFaceDiamond.pairFam_eq (fun j => A.obj (u.factor (j.cast hp.1))) ⟨1, hv1⟩) _ _
      hslot _ _ (FModuleData.prodMap_congr A.toFModuleData hT hY hD datum d).symm

/-! ## Face steps -/

theorem face_datum_ne {T X : FlowTriple P} (d : FaceDatum T X) : T ≠ X := by
  intro h
  subst h
  have hn : T.n - 1 = T.n := congrArg FlowTriple.n d.omit_eq
  have h1 := d.h0
  have h2 := d.hn
  omega

theorem gap_eq {a b : FlowFactors t} {c : Coarsens a b} {h : c.IsFace} (p : c.FacePosition h)
    (g : Fin (b.ell + 1)) (hg : ∀ y, a.j y ≠ b.j g) : p.gap = g.val := by
  by_contra hne
  have hb := p.bound
  have hell := h.2
  have hgl := g.isLt
  rcases lt_or_gt_of_ne (Ne.symm hne) with h1 | h1
  · let x : Fin (a.ell + 1) := ⟨g.val, by omega⟩
    have hx : c.ιj x = g := Fin.ext (by rw [p.skip x]; exact if_pos h1)
    exact hg x (by rw [← hx, c.j_comp])
  · let x : Fin (a.ell + 1) := ⟨g.val - 1, by omega⟩
    have hx : c.ιj x = g := Fin.ext (by
      rw [p.skip x, if_neg (show ¬ g.val - 1 < p.gap by omega)]
      show g.val - 1 + 1 = g.val
      omega)
    exact hg x (by rw [← hx, c.j_comp])

theorem shape_face11 {u v : FlowFactors t} (c : Coarsens u v) (hf : c.IsFace)
    (hc : c.IsProd ∨ c.IsFace) (hu : u.m = 1) (hv : v.m = 1) {T X : FlowTriple P}
    (d : FaceDatum T X) (hT : v.factor ⟨0, by omega⟩ = T) (hX : u.factor ⟨0, by omega⟩ = X)
    (hk : ∀ p : c.FacePosition hf, p.datum.k.val = d.k.val) :
    A.elemStep c hc ≫ (kap1 A v hv hT).hom =
      (kap1 A u hu hX).hom ≫ A.toFModuleData.faceMap d := by
  have p := c.facePosition hf
  rw [A.elemStep_face hc p]
  have hs : p.slot = ⟨0, by omega⟩ := Fin.ext (by have := p.slot.isLt; simp; omega)
  have h0 : A.faceComponent p ⟨0, by omega⟩ ≫ eqToHom (congrArg A.obj hT) =
      eqToHom (congrArg A.obj hX) ≫ A.toFModuleData.faceMap d := by
    have key : ∀ (i : Fin v.m) (hi : i = p.slot) (h₁ : v.factor i = T)
        (h₂ : u.factor (i.cast hf.1) = X),
        A.faceComponent p i ≫ eqToHom (congrArg A.obj h₁) =
          eqToHom (congrArg A.obj h₂) ≫ A.toFModuleData.faceMap d := by
      intro i hi h₁ h₂
      subst hi
      rw [ProdFaceDiamond.faceComp_slot A p]
      exact ProdFaceDiamond.faceMap_transport A p.datum d h₁ h₂ (hk p)
    exact key _ hs.symm hT hX
  have sq := word1_square v.m hv (A.faceComponent p) (A.toFModuleData.faceMap d)
    (eqToIso (congrArg A.obj hX)) (eqToIso (congrArg A.obj hT)) h0
  unfold FModule.faceStep kap1
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc] at sq ⊢
  rw [sq, ← Category.assoc, word1_cast (C := C) hf.1 (fun j => A.obj (u.factor j)) hu]
  rfl

theorem shape_face22_left {u v : FlowFactors t} (c : Coarsens u v) (hf : c.IsFace)
    (hc : c.IsProd ∨ c.IsFace) (hu : u.m = 2) (hv : v.m = 2) {T X Y : FlowTriple P}
    (d : FaceDatum T X) (hT : v.factor ⟨0, by omega⟩ = T) (hY' : v.factor ⟨1, by omega⟩ = Y)
    (hX : u.factor ⟨0, by omega⟩ = X) (hY : u.factor ⟨1, by omega⟩ = Y)
    (hk : ∀ p : c.FacePosition hf, p.datum.k.val = d.k.val) :
    A.elemStep c hc ≫ (kap2 A v hv hT hY').hom =
      (kap2 A u hu hX hY).hom ≫ (A.toFModuleData.faceMap d ⊗ 𝟙 (A.obj Y)) := by
  have p := c.facePosition hf
  rw [A.elemStep_face hc p]
  have hs : p.slot = ⟨0, by omega⟩ := by
    have h2 := p.slot.isLt
    refine Fin.ext ?_
    by_contra hne
    have h1 : (⟨0, by omega⟩ : Fin v.m) ≠ p.slot := fun e => hne (by rw [← e])
    have := p.other _ h1
    exact face_datum_ne d (hT.symm.trans (this.trans hX))
  have h0 : A.faceComponent p ⟨0, by omega⟩ ≫ eqToHom (congrArg A.obj hT) =
      eqToHom (congrArg A.obj hX) ≫ A.toFModuleData.faceMap d := by
    have key : ∀ (i : Fin v.m) (hi : i = p.slot) (h₁ : v.factor i = T)
        (h₂ : u.factor (i.cast hf.1) = X),
        A.faceComponent p i ≫ eqToHom (congrArg A.obj h₁) =
          eqToHom (congrArg A.obj h₂) ≫ A.toFModuleData.faceMap d := by
      intro i hi h₁ h₂
      subst hi
      rw [ProdFaceDiamond.faceComp_slot A p]
      exact ProdFaceDiamond.faceMap_transport A p.datum d h₁ h₂ (hk p)
    exact key _ hs.symm hT hX
  have h1 : A.faceComponent p ⟨1, by omega⟩ ≫ eqToHom (congrArg A.obj hY') =
      eqToHom (congrArg A.obj hY) ≫ 𝟙 (A.obj Y) := by
    have hne : (⟨1, by omega⟩ : Fin v.m) ≠ p.slot := by
      rw [hs]
      intro e
      exact absurd (congrArg Fin.val e) (by simp)
    rw [ProdFaceDiamond.faceComp_off A p hne, eqToHom_trans, Category.comp_id]
  have sq := word2_square v.m hv (A.faceComponent p) (A.toFModuleData.faceMap d) (𝟙 (A.obj Y))
    (eqToIso (congrArg A.obj hX)) (eqToIso (congrArg A.obj hT))
    (eqToIso (congrArg A.obj hY)) (eqToIso (congrArg A.obj hY')) h0 h1
  unfold FModule.faceStep kap2
  simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Category.assoc] at sq ⊢
  rw [sq, ← Category.assoc, word2_cast (C := C) hf.1 (fun j => A.obj (u.factor j)) hu]
  rfl

theorem shape_face22_right {u v : FlowFactors t} (c : Coarsens u v) (hf : c.IsFace)
    (hc : c.IsProd ∨ c.IsFace) (hu : u.m = 2) (hv : v.m = 2) {T X Y : FlowTriple P}
    (d : FaceDatum T Y) (hX' : v.factor ⟨0, by omega⟩ = X) (hT : v.factor ⟨1, by omega⟩ = T)
    (hX : u.factor ⟨0, by omega⟩ = X) (hY : u.factor ⟨1, by omega⟩ = Y)
    (hk : ∀ p : c.FacePosition hf, p.datum.k.val = d.k.val) :
    A.elemStep c hc ≫ (kap2 A v hv hX' hT).hom =
      (kap2 A u hu hX hY).hom ≫ (𝟙 (A.obj X) ⊗ A.toFModuleData.faceMap d) := by
  have p := c.facePosition hf
  rw [A.elemStep_face hc p]
  have hs : p.slot = ⟨1, by omega⟩ := by
    have h2 := p.slot.isLt
    refine Fin.ext ?_
    by_contra hne
    have h1 : (⟨1, by omega⟩ : Fin v.m) ≠ p.slot := fun e => hne (by rw [← e])
    have := p.other _ h1
    exact face_datum_ne d (hT.symm.trans (this.trans hY))
  have h1 : A.faceComponent p ⟨1, by omega⟩ ≫ eqToHom (congrArg A.obj hT) =
      eqToHom (congrArg A.obj hY) ≫ A.toFModuleData.faceMap d := by
    have key : ∀ (i : Fin v.m) (hi : i = p.slot) (h₁ : v.factor i = T)
        (h₂ : u.factor (i.cast hf.1) = Y),
        A.faceComponent p i ≫ eqToHom (congrArg A.obj h₁) =
          eqToHom (congrArg A.obj h₂) ≫ A.toFModuleData.faceMap d := by
      intro i hi h₁ h₂
      subst hi
      rw [ProdFaceDiamond.faceComp_slot A p]
      exact ProdFaceDiamond.faceMap_transport A p.datum d h₁ h₂ (hk p)
    exact key _ hs.symm hT hY
  have h0 : A.faceComponent p ⟨0, by omega⟩ ≫ eqToHom (congrArg A.obj hX') =
      eqToHom (congrArg A.obj hX) ≫ 𝟙 (A.obj X) := by
    have hne : (⟨0, by omega⟩ : Fin v.m) ≠ p.slot := by
      rw [hs]
      intro e
      exact absurd (congrArg Fin.val e) (by simp)
    rw [ProdFaceDiamond.faceComp_off A p hne, eqToHom_trans, Category.comp_id]
  have sq := word2_square v.m hv (A.faceComponent p) (𝟙 (A.obj X)) (A.toFModuleData.faceMap d)
    (eqToIso (congrArg A.obj hX)) (eqToIso (congrArg A.obj hX'))
    (eqToIso (congrArg A.obj hY)) (eqToIso (congrArg A.obj hT)) h0 h1
  unfold FModule.faceStep kap2
  simp only [Iso.trans_hom, tensorIso_hom, eqToIso.hom, Category.assoc] at sq ⊢
  rw [sq, ← Category.assoc, word2_cast (C := C) hf.1 (fun j => A.obj (u.factor j)) hu]
  rfl

/-! ## Concatenation and vertex insertion along the data of a product or a face -/

def sprod {T X Y : FlowTriple P} (d : ProdDatum T X Y) (a : FlowFactors X) (b : FlowFactors Y) :
    FlowFactors T :=
  FlowFactors.concat T d.k d.q d.hl d.hr (cast (congrArg FlowFactors d.left_eq.symm) a)
    (cast (congrArg FlowFactors d.right_eq.symm) b)

def sface {T X : FlowTriple P} (e : FaceDatum T X) (a : FlowFactors X) : FlowFactors T :=
  FlowFactors.insertVertex T e.k e.h0 e.hn (cast (congrArg FlowFactors e.omit_eq.symm) a)

section Sprod

variable {T X Y : FlowTriple P} (d : ProdDatum T X Y) (a : FlowFactors X) (b : FlowFactors Y)

theorem sprod_m : (sprod d a b).m = a.m + b.m := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem sprod_ell : (sprod d a b).ell = a.ell + b.ell := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  rfl

theorem sprod_factor_left (i : Fin (sprod d a b).m) (j : Fin a.m) (h : i.val = j.val) :
    (sprod d a b).factor i = a.factor j := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FlowFactors.concat_factor_left T k q hl hr a b i j h

theorem sprod_factor_right (i : Fin (sprod d a b).m) (j : Fin b.m) (h : i.val = a.m + j.val) :
    (sprod d a b).factor i = b.factor j := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FlowFactors.concat_factor_right T k q hl hr a b i j h

theorem sprod_supp (S : FlowTriple P → Prop) (ha : ∀ i, S (a.factor i))
    (hb : ∀ i, S (b.factor i)) : ∀ i, S ((sprod d a b).factor i) := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact (FlowFactors.concat_forall_factor_iff T k q hl hr a b S).2 ⟨ha, hb⟩

theorem sprod_mono {a a' : FlowFactors X} {b b' : FlowFactors Y} (ha : a ≤ a') (hb : b ≤ b') :
    sprod d a b ≤ sprod d a' b' := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact FlowFactors.concat_mono ha hb

end Sprod

section Sface

variable {T X : FlowTriple P} (e : FaceDatum T X) (a : FlowFactors X)

theorem sface_m : (sface e a).m = a.m := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  rfl

theorem sface_ell : (sface e a).ell = a.ell := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  rfl

theorem sface_factor (i : Fin (sface e a).m) (j : Fin a.m) (h : i.val = j.val) :
    (sface e a).factor i = a.factor j := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  obtain rfl : i = j := Fin.ext h
  exact FlowFactors.insertVertex_factor_eq T k h0 hn a i

theorem sface_supp (S : FlowTriple P → Prop) (ha : ∀ i, S (a.factor i)) :
    ∀ i, S ((sface e a).factor i) := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  exact FlowFactors.insertVertex_all T k h0 hn a S ha

theorem sface_mono {a a' : FlowFactors X} (ha : a ≤ a') : sface e a ≤ sface e a' := by
  obtain ⟨k, h0, hn, rfl⟩ := e
  exact FlowFactors.insertVertex_mono ha

end Sface

end ImplicitAtlas.Full.FA.CofibrantExists.Solve
end
