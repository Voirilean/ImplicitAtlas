import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Combinatorics
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Algebra

/-!
Pardon, Lemmas 7.4.3-7.4.4 and Definition 7.4.5 (i)-(iii): every solution of the recursive
replacement equations is a cofibrant replacement, and its boundary colimits are cofibrant.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors

theorem subsingleton_of_zero {R : Type} [CommRing R] (M : ModuleCat.{0} R) (h : IsZero M) :
    Subsingleton M := by
  have e : 𝟙 M = 0 := (IsZero.iff_id_eq_zero M).mp h
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := by
    have := congrArg (fun f : M ⟶ M => f.hom a) e
    simpa using this
  have hb : b = 0 := by
    have := congrArg (fun f : M ⟶ M => f.hom b) e
    simpa using this
  rw [ha, hb]

theorem tensorFamMap_comp : ∀ (n : ℕ) {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    {X Y V : Fin n → C} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ V i),
    tensorFamMap n f ≫ tensorFamMap n g = tensorFamMap n (fun i => f i ≫ g i)
  | 0, _, _, _, _, _, _, _, _ => Category.id_comp _
  | n + 1, C, _, _, _, _, _, f, g => by
    show (tensorFamMap n (fun i => f i.castSucc) ⊗ f (Fin.last n)) ≫
      (tensorFamMap n (fun i => g i.castSucc) ⊗ g (Fin.last n)) =
      tensorFamMap n (fun i => f i.castSucc ≫ g i.castSucc) ⊗
        (f (Fin.last n) ≫ g (Fin.last n))
    rw [← tensor_comp, tensorFamMap_comp n]

theorem tensorFamMap_eqToHom (n : ℕ) {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    {X Y V : Fin n → C} (h : ∀ i, X i = Y i) (g : ∀ i, Y i ⟶ V i)
    (e : tensorFam n X = tensorFam n Y) :
    tensorFamMap n (fun i => eqToHom (h i) ≫ g i) = eqToHom e ≫ tensorFamMap n g := by
  obtain rfl : X = Y := funext h
  simp

theorem tensorFam_one {C : Type 1} [Category.{0} C] [MonoidalCategory C] {m : ℕ} (hm : m = 1)
    (i₀ : Fin m) :
    ∃ κ : ∀ X : Fin m → C, tensorFam m X ≅ X i₀,
      ∀ (X Y : Fin m → C) (f : ∀ i, X i ⟶ Y i),
        tensorFamMap m f ≫ (κ Y).hom = (κ X).hom ≫ f i₀ := by
  subst hm
  obtain rfl : i₀ = 0 := Subsingleton.elim _ _
  refine ⟨fun X => λ_ (X 0), fun X Y f => ?_⟩
  show (𝟙 (𝟙_ C) ⊗ f 0) ≫ (λ_ (Y 0)).hom = (λ_ (X 0)).hom ≫ f 0
  rw [id_tensorHom, leftUnitor_naturality]

theorem tensorFam_two {C : Type 1} [Category.{0} C] [MonoidalCategory C] {m : ℕ} (hm : m = 2)
    (i₀ i₁ : Fin m) (h₀ : i₀.val = 0) (h₁ : i₁.val = 1) :
    ∃ κ : ∀ X : Fin m → C, tensorFam m X ≅ X i₀ ⊗ X i₁,
      ∀ (X Y : Fin m → C) (f : ∀ i, X i ⟶ Y i),
        tensorFamMap m f ≫ (κ Y).hom = (κ X).hom ≫ (f i₀ ⊗ f i₁) := by
  subst hm
  obtain rfl : i₀ = 0 := Fin.ext h₀
  obtain rfl : i₁ = 1 := Fin.ext h₁
  refine ⟨fun X => tensorIso (λ_ (X 0)) (Iso.refl (X 1)), fun X Y f => ?_⟩
  show ((𝟙 (𝟙_ C) ⊗ f 0) ⊗ f 1) ≫ ((λ_ (Y 0)).hom ⊗ 𝟙 (Y 1)) =
    ((λ_ (X 0)).hom ⊗ 𝟙 (X 1)) ≫ (f 0 ⊗ f 1)
  rw [← tensor_comp, ← tensor_comp, Category.comp_id, Category.id_comp, id_tensorHom,
    leftUnitor_naturality]

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]
variable (W Q : FModule (SuperComplex R) P) (π : Q ⟶ W)

/-- The tensor products of `Q` on the strata of `W`. -/
def qFunctor (u : FlowTriple P) : Strata W u ⥤ SuperComplex R where
  obj x := Q.tensorFactors x.1
  map f := factorArrow W Q u (leOfHom f)
  map_id x := (factorArrow_eq W Q u (le_refl x.1) (Coarsens.refl x.1)).trans (Q.blockArrow_id _)
  map_comp {a b c} f g := by
    obtain ⟨d⟩ := (Strata.le_iff W a b).mp (leOfHom f)
    obtain ⟨d'⟩ := (Strata.le_iff W b c).mp (leOfHom g)
    show factorArrow W Q u (leOfHom (f ≫ g)) =
      factorArrow W Q u (leOfHom f) ≫ factorArrow W Q u (leOfHom g)
    rw [factorArrow_eq W Q u (leOfHom (f ≫ g)) (d.trans d'),
      factorArrow_eq W Q u (leOfHom f) d, factorArrow_eq W Q u (leOfHom g) d']
    exact ((Q.blockArrow_laws d).2 d').symm

/-- All latching maps of the strata of `u` have the lifting property, in every degree. -/
def QLatch (u : FlowTriple P) : Prop :=
  ∀ (x : Strata W u) (n : ℤ), Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x

theorem qFunctor_map (u : FlowTriple P) {a b : Strata W u} (h : a ≤ b)
    (d : Coarsens a.1 b.1) : (qFunctor W Q u).map (homOfLE h) = Q.blockArrow d :=
  factorArrow_eq W Q u h d

/-- The trivial decomposition gives back the value of `Q`. -/
def topIso (u : FlowTriple P) : Q.tensorFactors (FlowFactors.top u) ≅ Q.obj u :=
  λ_ _ ≪≫ eqToIso (congrArg Q.obj (FlowFactors.top_factor u (Fin.last 0)))

theorem topIso_hom (u : FlowTriple P) : (topIso Q u).hom = Q.compose (FlowFactors.top u) := by
  rw [Q.compose_top]
  rfl

theorem compose_dsplit (v : FlowTriple P) (hv : W.Supp v) [Finite (Strata W v)]
    (hL : QLatch W Q v) (y : Strata W v) : DSplit (Q.compose y.1) := by
  obtain ⟨d⟩ := (le_def _ _).mp (FlowFactors.le_top y.1)
  rw [← (Q.blockArrow_laws d).1, ← topIso_hom]
  refine DSplit.comp (fun n => ?_) (DSplit.of_iso _)
  obtain ⟨r, hr⟩ := split_of_latch (qFunctor W Q v ⋙ HomologicalComplex.eval _ _ n)
    (Strata.top W v hv) y (Strata.le_top W v hv y) (fun z _ _ => hL z n)
  refine ⟨r, ?_⟩
  have e : (qFunctor W Q v).map (homOfLE (Strata.le_top W v hv y)) = Q.blockArrow d :=
    qFunctor_map W Q v (Strata.le_top W v hv y) d
  rw [← e]
  exact hr

/-! ## The strata below a decomposition -/

section Below

variable {u : FlowTriple P} {c : FlowFactors u}

/-- The chosen coarsening onto `c`. -/
def arrowTo {x : FlowFactors u} (h : x ≤ c) : Coarsens x c :=
  Classical.choice ((le_def _ _).mp h)

theorem supp_word (x : Strata W u) (e : Coarsens x.1 c) (i : Fin c.m)
    (k : Fin (word e i).m) : W.Supp ((word e i).factor k) := by
  change W.Supp ((e.intervalBlock i).word.factor k)
  rw [(e.intervalBlock i).factors k]
  exact x.2 _

/-- The strata of the factors of `c` cut out of a stratum below `c`. -/
def block (x : Strata W u) (h : x.1 ≤ c) (i : Fin c.m) : Strata W (c.factor i) :=
  ⟨word (arrowTo h) i, supp_word W x (arrowTo h) i⟩

theorem supp_of_words {w : FlowFactors u} (e : Coarsens w c)
    (h : ∀ i k, W.Supp ((word e i).factor k)) (r : Fin w.m) : W.Supp (w.factor r) := by
  classical
  have hm := m_pos c
  have hex : ∃ i, r.val < e.cut (i + 1) :=
    ⟨c.m - 1, by rw [show c.m - 1 + 1 = c.m by omega, e.cut_end]; exact r.isLt⟩
  have hi : Nat.find hex < c.m := by
    have := Nat.find_min' hex (show r.val < e.cut (c.m - 1 + 1) by
      rw [show c.m - 1 + 1 = c.m by omega, e.cut_end]; exact r.isLt)
    omega
  have hlow : e.cut (Nat.find hex) ≤ r.val := by
    cases hf : Nat.find hex with
    | zero => rw [e.cut_zero]; exact Nat.zero_le _
    | succ j =>
      have := Nat.find_min hex (show j < Nat.find hex by omega)
      omega
  let i : Fin c.m := ⟨Nat.find hex, hi⟩
  have hup : r.val < e.cut (i.val + 1) := Nat.find_spec hex
  have hw : e.width i = e.cut (i.val + 1) - e.cut i.val := rfl
  have hsize := word_m e i
  let k : Fin (word e i).m := ⟨r.val - e.cut i.val, by
    have : e.cut i.val ≤ r.val := hlow
    omega⟩
  have hk := (e.intervalBlock i).factors k
  have hr : e.sourceIndex i (k.cast (e.intervalBlock i).size) = r := by
    apply Fin.ext
    show e.cut i.val + (r.val - e.cut i.val) = r.val
    have : e.cut i.val ≤ r.val := hlow
    omega
  rw [hr] at hk
  rw [← hk]
  exact h i k

theorem block_mono (x y : Strata W u) (h : x ≤ y) (hy : y.1 ≤ c) (i : Fin c.m) :
    block W x (le_trans (show x.1 ≤ y.1 from h) hy) i ≤ block W y hy i := by
  obtain ⟨d⟩ := (Strata.le_iff W x y).mp h
  have e : arrowTo (le_trans (show x.1 ≤ y.1 from h) hy) = d.trans (arrowTo hy) :=
    Coarsens.witness_unique _ _
  show word (arrowTo _) i ≤ word (arrowTo hy) i
  rw [e]
  exact word_mono d (arrowTo hy) i

theorem block_refl (x y : Strata W u) (hx : x.1 ≤ c) (hy : y.1 ≤ c)
    (h : ∀ i, block W x hx i ≤ block W y hy i) : x ≤ y :=
  le_of_word (arrowTo hx) (arrowTo hy) h

theorem block_surj (hc : Gluable c) (cs : Strata W u) (xs : Strata W u) (hxc : xs.1 ≤ c)
    (a : ∀ i : Fin c.m, Strata W (c.factor i)) (ha : ∀ i, a i ≤ block W xs hxc i) :
    ∃ (y : Strata W u) (hy : y.1 ≤ c), y ≤ xs ∧ ∀ i, block W y hy i = a i := by
  obtain ⟨w, e, hw⟩ := hc (fun i => (a i).1)
  have hsupp : ∀ r, W.Supp (w.factor r) := by
    refine supp_of_words W e (fun i => ?_)
    rw [hw i]
    exact (a i).2
  let y : Strata W u := ⟨w, hsupp⟩
  have hy : y.1 ≤ c := (le_def _ _).mpr ⟨e⟩
  have hblock : ∀ i, block W y hy i = a i := by
    intro i
    apply Subtype.ext
    show word (arrowTo hy) i = (a i).1
    rw [show arrowTo hy = e from Coarsens.witness_unique _ _]
    exact hw i
  refine ⟨y, hy, ?_, hblock⟩
  exact block_refl W y xs hy hxc (fun i => by rw [hblock i]; exact ha i)

/-- `Q` on a stratum below `c` is the tensor product over the factors of `c`. -/
def splitIso (x : Strata W u) (h : x.1 ≤ c) :
    Q.tensorFactors x.1 ≅ tensorFam c.m (fun i => Q.tensorFactors (block W x h i).1) :=
  Q.regroup (arrowTo h) ≪≫ eqToIso (congrArg (tensorFam c.m)
    (funext (fun i => Q.block_tensor (arrowTo h) i ((arrowTo h).intervalBlock i))))

theorem splitIso_compose (x : Strata W u) (h : x.1 ≤ c) :
    Q.blockArrow (arrowTo h) = (splitIso W Q x h).hom ≫
      tensorFamMap c.m (fun i => Q.compose (block W x h i).1) := by
  show (Q.regroup (arrowTo h)).hom ≫ tensorFamMap c.m (fun i =>
      eqToHom (Q.block_tensor (arrowTo h) i ((arrowTo h).intervalBlock i)) ≫
        Q.compose ((arrowTo h).intervalBlock i).word) = _
  rw [splitIso, Iso.trans_hom, Category.assoc, eqToIso.hom]
  congr 1
  exact tensorFamMap_eqToHom c.m
    (fun i => Q.block_tensor (arrowTo h) i ((arrowTo h).intervalBlock i))
    (fun i => Q.compose ((arrowTo h).intervalBlock i).word) _

theorem splitIso_natural (hsplit : ∀ (i : Fin c.m) (y : Strata W (c.factor i)),
      DSplit (Q.compose y.1))
    (x y : Strata W u) (h : x ≤ y) (hy : y.1 ≤ c) :
    (qFunctor W Q u).map (homOfLE h) ≫ (splitIso W Q y hy).hom =
      (splitIso W Q x (le_trans (show x.1 ≤ y.1 from h) hy)).hom ≫
        tensorFamMap c.m (fun i =>
          (qFunctor W Q (c.factor i)).map (homOfLE (block_mono W x y h hy i))) := by
  obtain ⟨d⟩ := (Strata.le_iff W x y).mp h
  have hsplit' : DSplit (tensorFamMap c.m (fun i => Q.compose (block W y hy i).1)) :=
    DSplit.tensorFamMap _ _ (fun i => hsplit i _)
  refine DSplit.cancel hsplit' ?_
  rw [Category.assoc, Category.assoc, ← splitIso_compose, tensorFamMap_comp]
  have e : (fun i => (qFunctor W Q (c.factor i)).map (homOfLE (block_mono W x y h hy i)) ≫
      Q.compose (block W y hy i).1) =
      fun i => Q.compose (block W x (le_trans (show x.1 ≤ y.1 from h) hy) i).1 := by
    funext i
    obtain ⟨d'⟩ := (Strata.le_iff W _ _).mp (block_mono W x y h hy i)
    rw [qFunctor_map W Q (c.factor i) _ d']
    exact (Q.blockArrow_laws d').1
  rw [e, ← splitIso_compose, qFunctor_map W Q u h d, (Q.blockArrow_laws d).2,
    Coarsens.witness_unique (arrowTo (le_trans (show x.1 ≤ y.1 from h) hy))
      (d.trans (arrowTo hy))]

end Below

/-! ## The strata below the top -/

theorem latch_low (u : FlowTriple P) (hu : W.Supp u) (hfin : ∀ v, Finite (Strata W v))
    (ih : ∀ v, W.factorPrec v u → W.Supp v → QLatch W Q v)
    (x : Strata W u) (hx : x ≠ Strata.top W u hu) (n : ℤ) :
    Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x := by
  have hx1 : x.1 ≠ FlowFactors.top u := fun h => hx (Subtype.ext h)
  obtain ⟨c, hxc, hcod, hm, hglue⟩ := exists_stratum x.1 hx1
  have hcsupp : ∀ i, W.Supp (c.factor i) := fun i =>
    (Strata.nonempty_iff W _).mp ⟨block W x hxc i⟩
  let cs : Strata W u := ⟨c, hcsupp⟩
  have hcs : cs ≠ Strata.top W u hu := fun h => hcod (by
    have e : c = FlowFactors.top u := congrArg Subtype.val h
    rw [e]
    exact FlowFactors.codim_top u)
  have hprec : ∀ i, W.factorPrec (c.factor i) u := fun i =>
    ⟨factor_ne_of_boundary W hu ⟨cs, hcs⟩ i, cs.1.toDecomposition, ⟨cs, rfl⟩, i, rfl⟩
  have hL : ∀ i, QLatch W Q (c.factor i) := fun i => ih _ (hprec i) (hcsupp i)
  haveI : ∀ v, Finite (Strata W v) := hfin
  have hsplit : ∀ (i : Fin c.m) (y : Strata W (c.factor i)), DSplit (Q.compose y.1) :=
    fun i y => compose_dsplit W Q (c.factor i) (hcsupp i) (hL i) y
  have hyc : ∀ y : Strata W u, y ≤ x → y.1 ≤ c := fun y hy =>
    le_trans (show y.1 ≤ x.1 from hy) hxc
  rcases hm with hm | hm
  · let i₀ : Fin c.m := ⟨0, by omega⟩
    have hi : ∀ i : Fin c.m, i = i₀ := fun i =>
      Fin.ext (by have := i.isLt; show i.val = 0; omega)
    obtain ⟨κ, hκ⟩ := tensorFam_one (C := SuperComplex R) hm i₀
    refine latch_of_iso (qFunctor W Q u) (qFunctor W Q (c.factor i₀)) x (block W x hxc i₀)
      (fun y hy => block W y (hyc y hy) i₀) rfl
      (fun y z h hz => block_mono W y z h (hyc z hz) i₀)
      (fun y z hy hz h => block_refl W y z (hyc y hy) (hyc z hz) (fun i => by
        rw [hi i]
        exact h))
      (fun a ha => ?_)
      (fun y hy => splitIso W Q y (hyc y hy) ≪≫
        κ (fun i => Q.tensorFactors (block W y (hyc y hy) i).1))
      (fun y z h hz => ?_) n (hL i₀ _ n)
    · let fam : ∀ i : Fin c.m, Strata W (c.factor i) := fun i => (hi i) ▸ a
      have hfam : fam i₀ = a := rfl
      obtain ⟨y, hy, hyx, e⟩ := block_surj W hglue cs x hxc fam (fun i => by
        obtain rfl := hi i
        exact hfam ▸ ha)
      exact ⟨y, hyx, (e i₀).trans hfam⟩
    · show (qFunctor W Q u).map (homOfLE h) ≫ (splitIso W Q z (hyc z hz)).hom ≫ (κ _).hom =
        ((splitIso W Q y (hyc y (h.trans hz))).hom ≫ (κ _).hom) ≫
          (qFunctor W Q (c.factor i₀)).map (homOfLE (block_mono W y z h (hyc z hz) i₀))
      rw [← Category.assoc, splitIso_natural W Q hsplit y z h (hyc z hz)]
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (fun a => (splitIso W Q y (hyc y (h.trans hz))).hom ≫ a) (hκ _ _ _)
  · let i₀ : Fin c.m := ⟨0, by omega⟩
    let i₁ : Fin c.m := ⟨1, by omega⟩
    have h01 : i₁ ≠ i₀ := fun h => by
      have := congrArg Fin.val h
      simp [i₀, i₁] at this
    have hi : ∀ i : Fin c.m, i ≠ i₀ → i = i₁ := fun i h => Fin.ext (by
      have h2 := i.isLt
      have h3 : i.val ≠ 0 := fun e => h (Fin.ext e)
      show i.val = 1
      omega)
    obtain ⟨κ, hκ⟩ := tensorFam_two (C := SuperComplex R) hm i₀ i₁ rfl rfl
    refine latch_of_tensor (qFunctor W Q u) (qFunctor W Q (c.factor i₀))
      (qFunctor W Q (c.factor i₁)) x (block W x hxc i₀) (block W x hxc i₁)
      (fun y hy => block W y (hyc y hy) i₀) (fun y hy => block W y (hyc y hy) i₁) rfl rfl
      (fun y z h hz => block_mono W y z h (hyc z hz) i₀)
      (fun y z h hz => block_mono W y z h (hyc z hz) i₁)
      (fun y z hy hz h₀ h₁ => block_refl W y z (hyc y hy) (hyc z hz) (fun i => by
        by_cases e : i = i₀
        · subst e
          exact h₀
        · obtain rfl := hi i e
          exact h₁))
      (fun a ha b hb => ?_)
      (fun y hy => splitIso W Q y (hyc y hy) ≪≫
        κ (fun i => Q.tensorFactors (block W y (hyc y hy) i).1))
      (fun y z h hz => ?_) (hL i₀ _) (hL i₁ _) n
    · let fam : ∀ i : Fin c.m, Strata W (c.factor i) := fun i =>
        if e : i = i₀ then e ▸ a else (hi i e) ▸ b
      have hfam₀ : fam i₀ = a := by simp only [fam, dif_pos]
      have hfam₁ : fam i₁ = b := by simp only [fam, dif_neg h01]
      obtain ⟨y, hy, hyx, e⟩ := block_surj W hglue cs x hxc fam (fun i => by
        by_cases e : i = i₀
        · subst e
          rw [hfam₀]
          exact ha
        · obtain rfl := hi i e
          rw [hfam₁]
          exact hb)
      exact ⟨y, hyx, (e i₀).trans hfam₀, (e i₁).trans hfam₁⟩
    · show (qFunctor W Q u).map (homOfLE h) ≫ (splitIso W Q z (hyc z hz)).hom ≫ (κ _).hom =
        ((splitIso W Q y (hyc y (h.trans hz))).hom ≫ (κ _).hom) ≫
          ((qFunctor W Q (c.factor i₀)).map (homOfLE (block_mono W y z h (hyc z hz) i₀)) ⊗
            (qFunctor W Q (c.factor i₁)).map (homOfLE (block_mono W y z h (hyc z hz) i₁)))
      rw [← Category.assoc, splitIso_natural W Q hsplit y z h (hyc z hz)]
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (fun a => (splitIso W Q y (hyc y (h.trans hz))).hom ≫ a) (hκ _ _ _)

/-! ## The boundary colimit -/

theorem boundary_lt (u : FlowTriple P) (hu : W.Supp u) (s : Strata.Boundary W u hu) :
    s.1 < Strata.top W u hu :=
  lt_of_le_of_ne (Strata.le_top W u hu s.1) s.2

theorem boundary_colimit_cofibrant (u : FlowTriple P) (hu : W.Supp u) [Finite (Strata W u)]
    (hlow : ∀ x : Strata W u, x ≠ Strata.top W u hu → ∀ n,
      Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x)
    [HasColimit (replacementBoundary W Q u hu)] :
    Cofibrant R (colimit (replacementBoundary W Q u hu)) := by
  intro n
  classical
  let D := replacementBoundary W Q u hu
  have hD := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
    (colimit.isColimit D)
  refine projective_of_latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n)
    {y | y ≠ Strata.top W u hu} ?_ (fun y hy => hlow y hy n) ((colimit D).X n)
    (fun y => if h : y ≠ Strata.top W u hu then (colimit.ι D ⟨y, h⟩).f n else 0) ?_ ?_ ?_
  · intro a b hab ha hb
    apply ha
    exact le_antisymm (Strata.le_top W u hu a) (hb ▸ hab)
  · intro y z h hz
    have hy : y ≠ Strata.top W u hu := fun e =>
      hz (le_antisymm (Strata.le_top W u hu z) (e ▸ h))
    have hz' : z ≠ Strata.top W u hu := hz
    dsimp only
    rw [dif_pos hz', dif_pos hy]
    have e := colimit.w D (homOfLE h : (⟨y, hy⟩ : Strata.Boundary W u hu) ⟶ ⟨z, hz'⟩)
    exact congrArg (fun f => HomologicalComplex.Hom.f f n) e
  · intro M g hg
    refine ⟨hD.desc
      { pt := M
        ι :=
          { app := fun s => g s.1
            naturality := fun a b f => ?_ } }, fun y hy => ?_⟩
    · exact (hg a.1 b.1 (leOfHom f) b.2).trans (Category.comp_id _).symm
    · have hy' : y ≠ Strata.top W u hu := hy
      dsimp only
      rw [dif_pos hy']
      exact hD.fac _ ⟨y, hy'⟩
  · intro M a b h
    refine hD.hom_ext fun s => ?_
    have := h s.1 s.2
    dsimp only at this
    rw [dif_pos s.2] at this
    exact this

/-! ## The top stratum -/

theorem latch_top (u : FlowTriple P) (hu : W.Supp u) [Finite (Strata W u)]
    (hW : W.ReplacementInput) (he : ReplacementEquations W Q π)
    (hlow : ∀ x : Strata W u, x ≠ Strata.top W u hu → ∀ n,
      Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x) (n : ℤ) :
    Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) (Strata.top W u hu) := by
  classical
  obtain ⟨h1, h2, v, _, e, _, hcomp⟩ := he.2 u hu
  haveI := h1
  haveI := h2
  let D := replacementBoundary W Q u hu
  have hD := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
    (colimit.isColimit D)
  have hK : Cofibrant R (colimit D) := boundary_colimit_cofibrant W Q u hu hlow
  have hne : ∀ y : Strata W u, y < Strata.top W u hu → y ≠ Strata.top W u hu :=
    fun y h => ne_of_lt h
  refine latch_of_cylinder (qFunctor W Q u) (Strata.top W u hu)
    (replacementDiagonal W Q u hu v) hK (hW.1 u) (topIso Q u ≪≫ e :)
    (fun y h => (colimit.ι D ⟨y, hne y h⟩ :)) (fun y h => ?_) n ?_ ?_
  · obtain ⟨d⟩ := (le_def _ _).mp (FlowFactors.le_top y.1)
    have hm : (qFunctor W Q u).map (homOfLE h.le) = Q.blockArrow d :=
      qFunctor_map W Q u h.le d
    have hb : Q.blockArrow d ≫ (topIso Q u).hom = Q.compose y.1 := by
      rw [topIso_hom]
      exact (Q.blockArrow_laws d).1
    rw [hm, Iso.trans_hom, ← Category.assoc]
    refine (congrArg (fun f => f ≫ e.hom) hb).trans ?_
    exact hcomp ⟨y, hne y h⟩
  · intro M gy hg
    refine ⟨hD.desc
      { pt := M
        ι :=
          { app := fun s => gy s.1
            naturality := fun a b f => ?_ } }, fun y h => ?_⟩
    · exact (hg a.1 b.1 (leOfHom f) (boundary_lt W u hu b)).trans (Category.comp_id _).symm
    · exact hD.fac _ ⟨y, hne y h⟩
  · intro M a b h
    refine hD.hom_ext fun s => ?_
    exact h s.1 (boundary_lt W u hu s)

theorem qLatch (hW : W.ReplacementInput) (he : ReplacementEquations W Q π) :
    ∀ u, W.Supp u → QLatch W Q u := by
  obtain ⟨wf, _⟩ := replacementOrder W hW
  intro u
  induction u using wf.induction with
  | h u ih =>
    intro hu x n
    haveI := hW.2 u
    have hlow : ∀ x : Strata W u, x ≠ Strata.top W u hu → ∀ n,
        Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x :=
      fun x hx n => latch_low W Q u hu hW.2 ih x hx n
    by_cases hx : x = Strata.top W u hu
    · subst hx
      exact latch_top W Q π u hu hW he hlow n
    · exact hlow x hx n

/-! ## The conclusions -/

theorem value_data (he : ReplacementEquations W Q π) (u : FlowTriple P) (hu : W.Supp u) :
    ∃ (_ : HasColimit (replacementBoundary W Q u hu))
      (g : colimit (replacementBoundary W Q u hu) ⟶ W.obj u)
      (e : Q.obj u ≅ mappingCylinder g), e.hom ≫ cylProj g = π.app u := by
  obtain ⟨h1, h2, v, _, e, hp, _⟩ := he.2 u hu
  haveI := h2
  exact ⟨h1, replacementDiagonal W Q u hu v, e, hp⟩

theorem surj_value (he : ReplacementEquations W Q π) (u : FlowTriple P) (hu : W.Supp u)
    (i : ℤ) : Function.Surjective (lmap ((π.app u).f i)) := by
  obtain ⟨_, g, e, hp⟩ := value_data W Q π he u hu
  intro b
  obtain ⟨a, ha⟩ := cylProj_surjective g i b
  refine ⟨lmap (e.inv.f i) a, ?_⟩
  have h : e.inv ≫ π.app u = cylProj g := by rw [← hp, e.inv_hom_id_assoc]
  have h' := congrArg (fun f : mappingCylinder g ⟶ W.obj u => lmap (f.f i) a) h
  exact h'.trans ha

theorem isZero_of_not_supp (u : FlowTriple P) (hu : ¬W.Supp u) : IsZero (W.obj u) := by
  by_contra h
  exact hu (FModule.Supp.nonzero u (fun hi =>
    h ((IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _))))

theorem supp_eq (he : ReplacementEquations W Q π) (u : FlowTriple P) :
    Q.Supp u ↔ W.Supp u := by
  constructor
  · intro h
    refine FModule.Supp.minimal Q W.Supp (fun t ht => ?_) (fun t k q hl hr a b =>
      FModule.Supp.prod t k q hl hr a b) (fun t k h0 hn a => FModule.Supp.face t k h0 hn a) u h
    by_contra hc
    exact ht ⟨(he.1 t hc).isInitial⟩
  · intro h
    refine FModule.Supp.minimal W Q.Supp (fun t ht => ?_) (fun t k q hl hr a b =>
      FModule.Supp.prod t k q hl hr a b) (fun t k h0 hn a => FModule.Supp.face t k h0 hn a) u h
    refine FModule.Supp.nonzero t (fun hi => ht ?_)
    have htW : W.Supp t := FModule.Supp.nonzero t ht
    have hz : IsZero (W.obj t) := by
      rw [IsZero.iff_id_eq_zero]
      refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
      obtain ⟨a, ha⟩ := surj_value W Q π he t htW i b
      have h0 : a = 0 := by
        have hq : IsZero (Q.obj t) :=
          (IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _)
        have h1 : 𝟙 (Q.obj t) = 0 := (IsZero.iff_id_eq_zero _).mp hq
        have h2 := congrArg (fun f : Q.obj t ⟶ Q.obj t => (f.f i).hom a) h1
        simpa using h2
      show b = 0
      rw [← ha, h0, map_zero]
    exact ⟨hz.isInitial⟩

theorem boundary_isCofibration (hW : W.ReplacementInput) (he : ReplacementEquations W Q π)
    (hL : ∀ u, W.Supp u → QLatch W Q u) (hsupp : ∀ u, Q.Supp u ↔ W.Supp u)
    (t : FlowTriple P) (h : Q.Supp t) [HasColimit (Q.boundaryDiagram t h)] :
    IsCofibration R (Q.boundaryMap t h) := by
  have ht : W.Supp t := (hsupp t).mp h
  haveI := hW.2 t
  intro n
  classical
  have htop : W.Supp t := ht
  refine flowCofibration_of_lifting _ (fun M N p hp g f hgf => ?_)
  let D := Q.boundaryDiagram t h
  have hD := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n) (colimit.isColimit D)
  have htop1 : (Strata.top W t ht).1 = FlowFactors.top t := rfl
  let toQ : ∀ y : Strata W t, y ≠ Strata.top W t ht → Strata.Boundary Q t h := fun y hy =>
    ⟨⟨y.1, fun i => (hsupp _).mpr (y.2 i)⟩, fun e => hy (Subtype.ext
      (show y.1 = FlowFactors.top t from congrArg Subtype.val e))⟩
  let gy : ∀ y : Strata W t,
      (qFunctor W Q t ⋙ HomologicalComplex.eval _ _ n).obj y ⟶ M := fun y =>
    if hy : y ≠ Strata.top W t ht then
      ((colimit.ι D (toQ y hy)).f n ≫ (ModuleCat.ofHom g : (colimit D).X n ⟶ M) :)
    else 0
  have hι : ∀ s : Strata.Boundary Q t h, (colimit.ι D s).f n ≫ (Q.boundaryMap t h).f n =
      (Q.compose s.1.1).f n := fun s => by
    rw [← HomologicalComplex.comp_f, Q.ι_boundaryMap]
  have hgf' : (ModuleCat.ofHom g : (colimit D).X n ⟶ M) ≫ p =
      (Q.boundaryMap t h).f n ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N) :=
    ModuleCat.hom_ext hgf
  have hmap : ∀ (y : Strata W t) (d : Coarsens y.1 (FlowFactors.top t)),
      (Q.blockArrow d).f n ≫ (topIso Q t).hom.f n = (Q.compose y.1).f n := fun y d => by
    rw [topIso_hom, ← HomologicalComplex.comp_f, (Q.blockArrow_laws d).1]
  obtain ⟨k0, k1, k2⟩ := latch_top W Q π t ht hW he
    (fun x _ n => hL t ht x n) n M N p hp gy
    ((topIso Q t).hom.f n ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N)) (by
      intro y z hyz hz
      have hz' : z ≠ Strata.top W t ht := ne_of_lt hz
      have hy' : y ≠ Strata.top W t ht := ne_of_lt (lt_of_le_of_lt hyz hz)
      simp only [gy, dif_pos hz', dif_pos hy']
      have hq : (toQ y hy').1 ≤ (toQ z hz').1 := show y.1 ≤ z.1 from hyz
      obtain ⟨d⟩ := (Strata.le_iff W y z).mp hyz
      have hm : (qFunctor W Q t).map (homOfLE hyz) = Q.blockArrow d :=
        qFunctor_map W Q t hyz d
      have hm' : D.map (homOfLE hq : toQ y hy' ⟶ toQ z hz') = Q.blockArrow d :=
        Strata.map_eq hq d
      have w := colimit.w D (homOfLE hq : toQ y hy' ⟶ toQ z hz')
      rw [hm'] at w
      show (((qFunctor W Q t).map (homOfLE hyz)).f n) ≫ _ = _
      rw [hm]
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun a => HomologicalComplex.Hom.f a n ≫
        (ModuleCat.ofHom g : (colimit D).X n ⟶ M)) w)
    (by
      intro y hy
      have hy' : y ≠ Strata.top W t ht := ne_of_lt hy
      simp only [gy, dif_pos hy']
      obtain ⟨d⟩ := (le_def _ _).mp (FlowFactors.le_top y.1)
      have hm : (qFunctor W Q t).map (homOfLE hy.le) = Q.blockArrow d :=
        qFunctor_map W Q t hy.le d
      show _ = (((qFunctor W Q t).map (homOfLE hy.le)).f n) ≫ _
      rw [hm, Category.assoc, hgf', ← Category.assoc, hι (toQ y hy'), ← Category.assoc]
      exact (congrArg (fun a => a ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N)) (hmap y d)).symm)
  have htinv : (topIso Q t).inv.f n ≫ (topIso Q t).hom.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  let k : (Q.obj t).X n ⟶ M := (topIso Q t).inv.f n ≫ k0
  have hk1 : (Q.boundaryMap t h).f n ≫ k = (ModuleCat.ofHom g : (colimit D).X n ⟶ M) := by
    refine hD.hom_ext fun s => ?_
    have hs : ∀ i, W.Supp (s.1.1.factor i) := fun i => (hsupp _).mp (s.1.2 i)
    let y : Strata W t := ⟨s.1.1, hs⟩
    have hy' : y ≠ Strata.top W t ht := fun e => s.2 (Subtype.ext
      (show s.1.1 = FlowFactors.top t from congrArg Subtype.val e))
    have hy : y < Strata.top W t ht := lt_of_le_of_ne (Strata.le_top W t ht y) hy'
    have hsy : toQ y hy' = s := rfl
    obtain ⟨d⟩ := (le_def _ _).mp (FlowFactors.le_top y.1)
    have hm : (qFunctor W Q t).map (homOfLE hy.le) = Q.blockArrow d :=
      qFunctor_map W Q t hy.le d
    have hk := k1 y hy
    change (((qFunctor W Q t).map (homOfLE hy.le)).f n) ≫ k0 = gy y at hk
    rw [hm] at hk
    simp only [gy, dif_pos hy', hsy] at hk
    show (colimit.ι D s).f n ≫ (Q.boundaryMap t h).f n ≫ k =
      (colimit.ι D s).f n ≫ (ModuleCat.ofHom g : (colimit D).X n ⟶ M)
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hι s]
    refine (congrArg (fun a => a ≫ k) (hmap y d)).symm.trans ?_
    show ((Q.blockArrow d).f n ≫ (topIso Q t).hom.f n) ≫ (topIso Q t).inv.f n ≫ k0 = _
    have hinv : (topIso Q t).hom.f n ≫ (topIso Q t).inv.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    rw [Category.assoc, ← Category.assoc ((topIso Q t).hom.f n), hinv]
    exact (congrArg (fun a => (Q.blockArrow d).f n ≫ a) (Category.id_comp k0)).trans hk
  have hk2 : k ≫ p = (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N) := by
    show ((topIso Q t).inv.f n ≫ k0) ≫ p = _
    rw [Category.assoc, k2, ← Category.assoc, htinv]
    exact Category.id_comp _
  exact ⟨k.hom, congrArg ModuleCat.Hom.hom hk1, congrArg ModuleCat.Hom.hom hk2⟩

theorem replacement_properties (W Q : FModule (SuperComplex R) P) (π : Q ⟶ W) :
    W.ReplacementInput → FModule.ReplacementEquations W Q π →
      FModule.ReplacementProperties W Q π ∧
        ∀ (u : FlowTriple P) (hu : W.Supp u)
          [HasColimit (FModule.replacementBoundary W Q u hu)],
          Cofibrant R (colimit (FModule.replacementBoundary W Q u hu)) := by
  intro hW he
  have hL := qLatch W Q π hW he
  have hK : ∀ (u : FlowTriple P) (hu : W.Supp u)
      [HasColimit (FModule.replacementBoundary W Q u hu)],
      Cofibrant R (colimit (FModule.replacementBoundary W Q u hu)) := by
    intro u hu _
    haveI := hW.2 u
    exact boundary_colimit_cofibrant W Q u hu (fun x _ n => hL u hu x n)
  have hsupp := supp_eq W Q π he
  refine ⟨⟨⟨fun u i => ?_, fun t h _ => ?_⟩, hsupp, fun u i => ?_, fun u i => ?_⟩, hK⟩
  · by_cases hu : W.Supp u
    · obtain ⟨h1, g, e, _⟩ := value_data W Q π he u hu
      haveI := h1
      have hc := projective_cylinder g (hK u hu) (hW.1 u) i
      haveI := hc
      let f : (mappingCylinder g).X i ≃ₗ[R] (Q.obj u).X i :=
        ((HomologicalComplex.eval _ _ i).mapIso e.symm).toLinearEquiv
      exact Module.Projective.of_equiv f
    · have hz : IsZero ((Q.obj u).X i) :=
        (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) i).map_isZero (he.1 u hu)
      haveI := subsingleton_of_zero _ hz
      exact inferInstance
  · exact boundary_isCofibration W Q π hW he hL hsupp t h
  · by_cases hu : W.Supp u
    · exact surj_value W Q π he u hu i
    · have hz : IsZero ((W.obj u).X i) :=
        (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) i).map_isZero
          (isZero_of_not_supp W u hu)
      haveI := subsingleton_of_zero _ hz
      exact fun b => ⟨0, Subsingleton.elim _ _⟩
  · by_cases hu : W.Supp u
    · obtain ⟨_, g, e, hp⟩ := value_data W Q π he u hu
      haveI := cylProj_isIso g i
      rw [← hp, Functor.map_comp]
      infer_instance
    · exact ⟨⟨0, ((Hf R i).map_isZero (he.1 u hu)).eq_of_src _ _,
        ((Hf R i).map_isZero (isZero_of_not_supp W u hu)).eq_of_src _ _⟩⟩

end ImplicitAtlas.Full.FA.CofibrantExists
end
