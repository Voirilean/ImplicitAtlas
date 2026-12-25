import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.SA.FaceCech.TotalMap
import ImplicitAtlas.Impl.Full.DR.LocalDual.Laws

/-!
# Pardon, Lemma A.9.12: the comparison `γ` is a quasi-isomorphism

arXiv:1309.2370v6, pp. 134–135.  Two facts are combined.

* The homotopy colimit of a system over a directed preorder maps quasi-isomorphically to any
  cocone which computes the colimit on cochains: coning off a finite set of chains on an upper
  bound gives the homotopy.
* Every partition cochain with coefficients in `F` takes frame-constant values after a refinement,
  so the sub-presheaf of frame-constant sections has the same colimit over partitions.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum Classical

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.Gamma

set_option maxHeartbeats 1000000

/-- The `γ` conjunct of `SA.LemmaA912Statement`, for every descent datum. -/
def Statement : Prop :=
  ∀ {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : SA.DualSetup F M),
    DR.finiteLocalSheaf F → HA.isQuasiIso (SA.gamma S.B S.frames)

variable {R : Type} [CommRing R]

/-! ## A criterion for quasi-isomorphisms, on elements -/

section Homology
variable {C E : CochainComplex (ModuleCat.{0} R) ℤ}

theorem exists_cycle (i : ℤ) (z : C.X i) (hz : C.d i (i + 1) z = 0) :
    ∃ c : C.cycles i, C.iCycles i c = z := by
  have hz' : (C.sc i).g z = 0 := by
    have e : (ComplexShape.up ℤ).next i = i + 1 := by simp
    show C.d i ((ComplexShape.up ℤ).next i) z = 0
    rw [e]
    exact hz
  refine ⟨(C.sc i).moduleCatCyclesIso.inv ⟨z, hz'⟩, ?_⟩
  exact congrArg (fun f => f ⟨z, hz'⟩) (C.sc i).moduleCatCyclesIso_inv_iCycles

theorem d_iCycles_apply (i j : ℤ) (c : C.cycles i) : C.d i j (C.iCycles i c) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  rfl

theorem homologyπ_eq_zero_iff (i : ℤ) (c : C.cycles i) :
    C.homologyπ i c = 0 ↔ ∃ y : C.X (i - 1), C.d (i - 1) i y = C.iCycles i c := by
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 := by simp
  have hex : (ShortComplex.mk (C.toCycles (i - 1) i) (C.homologyπ i)
      (C.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (i - 1) i hprev)
  have key : ∀ y : C.X (i - 1), C.iCycles i (C.toCycles (i - 1) i y) = C.d (i - 1) i y := by
    intro y
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c h
    exact ⟨y, (key y).symm.trans (congrArg _ hy)⟩
  · rintro ⟨y, hy⟩
    have hc : C.toCycles (i - 1) i y = c :=
      (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance ((key y).trans hy)
    rw [← hc, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    rfl

theorem homologyπ_surjective (i : ℤ) : Function.Surjective (C.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem map_homologyπ (f : C ⟶ E) (i : ℤ) (c : C.cycles i) :
    HomologicalComplex.homologyMap f i (C.homologyπ i c) =
      E.homologyπ i (HomologicalComplex.cyclesMap f i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]
  rfl

theorem iCycles_map (f : C ⟶ E) (i : ℤ) (c : C.cycles i) :
    E.iCycles i (HomologicalComplex.cyclesMap f i c) = f.f i (C.iCycles i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
  rfl

theorem bijective_homologyMap_of (f : C ⟶ E) (n : ℤ)
    (hinj : ∀ a : C.X n, C.d n (n + 1) a = 0 →
      (∃ b : E.X (n - 1), E.d (n - 1) n b = f.f n a) → ∃ a' : C.X (n - 1), C.d (n - 1) n a' = a)
    (hsurj : ∀ z : E.X n, E.d n (n + 1) z = 0 → ∃ w : C.X n, C.d n (n + 1) w = 0 ∧
      ∃ y : E.X (n - 1), z = f.f n w + E.d (n - 1) n y) :
    Function.Bijective (HomologicalComplex.homologyMap f n) := by
  constructor
  · intro a b hab
    obtain ⟨c, rfl⟩ := homologyπ_surjective n a
    obtain ⟨c', rfl⟩ := homologyπ_surjective n b
    have h0 : HomologicalComplex.homologyMap f n (C.homologyπ n (c - c')) = 0 := by
      rw [map_sub, map_sub, hab, sub_self]
    rw [map_homologyπ, homologyπ_eq_zero_iff, iCycles_map] at h0
    have : C.homologyπ n (c - c') = 0 :=
      (homologyπ_eq_zero_iff n _).2 (hinj _ (d_iCycles_apply _ _ _) h0)
    rwa [map_sub, sub_eq_zero] at this
  · intro b
    obtain ⟨c, rfl⟩ := homologyπ_surjective n b
    obtain ⟨w, hw, y, hy⟩ := hsurj _ (d_iCycles_apply n (n + 1) c)
    obtain ⟨c', hc'⟩ := exists_cycle n w hw
    refine ⟨C.homologyπ n c', ?_⟩
    rw [map_homologyπ, eq_comm, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    refine ⟨y, ?_⟩
    rw [map_sub, iCycles_map, hc', hy, add_sub_cancel_left]

/-- The same criterion, with the preceding degree named. -/
theorem bijective_homologyMap_of_pred (f : C ⟶ E) (m n : ℤ) (hm : m + 1 = n)
    (hinj : ∀ a : C.X n, C.d n (n + 1) a = 0 →
      (∃ b : E.X m, E.d m n b = f.f n a) → ∃ a' : C.X m, C.d m n a' = a)
    (hsurj : ∀ z : E.X n, E.d n (n + 1) z = 0 → ∃ w : C.X n, C.d n (n + 1) w = 0 ∧
      ∃ y : E.X m, z = f.f n w + E.d m n y) :
    Function.Bijective (HomologicalComplex.homologyMap f n) := by
  obtain rfl : m = n - 1 := by omega
  exact bijective_homologyMap_of f n hinj hsurj

end Homology

/-! ## The homotopy colimit over a directed preorder -/

section Hocolim
open SA SA.Hocolim
variable {I : Type} [Preorder I] (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- Transport along an equality of degrees. -/
def castX (K : CochainComplex (ModuleCat.{0} R) ℤ) {a b : ℤ} (e : a = b) : K.X a →ₗ[R] K.X b := by
  subst e
  exact LinearMap.id

theorem castX_self (K : CochainComplex (ModuleCat.{0} R) ℤ) {a : ℤ} (e : a = a) (x : K.X a) :
    castX K e x = x := rfl

theorem castX_castX (K : CochainComplex (ModuleCat.{0} R) ℤ) {a b c : ℤ} (e : a = b) (e' : b = c)
    (x : K.X a) : castX K e' (castX K e x) = castX K (e.trans e') x := by
  subst e e'
  rfl

theorem castX_d (K : CochainComplex (ModuleCat.{0} R) ℤ) {a b a' b' : ℤ} (e : a = b) (e' : a' = b')
    (h : a + 1 = a') (x : K.X a) :
    K.d b b' (castX K e x) = castX K e' (K.d a a' x) := by
  subst e e'
  rfl

theorem castX_f {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) {a b : ℤ} (e : a = b)
    (x : K.X a) : f.f b (castX K e x) = castX L e (f.f a x) := by
  subst e
  rfl

theorem map_map {a b c : I} (h : a ≤ b) (k : b ≤ c) (n : ℤ) (x : (D.obj a).X n) :
    (D.map (homOfLE k)).f n ((D.map (homOfLE h)).f n x) =
      (D.map (homOfLE (h.trans k))).f n x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← D.map_comp]
  rfl

theorem map_self {a : I} (h : a ≤ a) (n : ℤ) (x : (D.obj a).X n) :
    (D.map (homOfLE h)).f n x = x := by
  have e : homOfLE h = 𝟙 a := rfl
  rw [e, D.map_id]
  rfl

theorem map_d {a b : I} (h : a ≤ b) (m n : ℤ) (x : (D.obj a).X m) :
    (D.obj b).d m n ((D.map (homOfLE h)).f m x) = (D.map (homOfLE h)).f n ((D.obj a).d m n x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm]

theorem faceTerm_self {p : ℕ} (a : ℤ) (σ : Fin (p + 1) →o I) (h : σ 0 ≤ σ 0)
    (x : (D.obj (σ 0)).X a) : faceTerm D a σ σ h x = inj D p a σ x := by
  unfold faceTerm
  rw [map_self]

theorem internal_faceTerm {p q : ℕ} (a b : ℤ) (σ : Fin (p + 1) →o I) (τ : Fin (q + 1) →o I)
    (h : σ 0 ≤ τ 0) (x : (D.obj (σ 0)).X a) :
    internal D q a b (faceTerm D a σ τ h x) =
      ((-1 : R) ^ q) • faceTerm D b σ τ h ((D.obj (σ 0)).d a b x) := by
  unfold faceTerm
  rw [internal_inj, map_d]

theorem face_faceTerm {p q : ℕ} (a : ℤ) (σ : Fin (p + 1) →o I) (τ : Fin (q + 2) →o I)
    (h : σ 0 ≤ τ 0) (x : (D.obj (σ 0)).X a) :
    face D q a (faceTerm D a σ τ h x) = ∑ i : Fin (q + 2), ((-1 : R) ^ i.val) •
      faceTerm D a σ (chainFace τ i) (h.trans (le_chainFace_zero τ i)) x := by
  unfold faceTerm
  rw [face_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_map]

theorem shift_self (q : ℕ) {a : ℤ} (e : a = a) (y : Column D q a) : shift D q e y = y := rfl

/-- Terms with a differential in the coefficient do not depend on the name of the source
degree. -/
theorem shift_faceTerm_d {p q : ℕ} {a b b' c : ℤ} (e : b = c) (e' : b' = c)
    (σ : Fin (p + 1) →o I) (τ : Fin (q + 1) →o I) (h : σ 0 ≤ τ 0) (x : (D.obj (σ 0)).X a) :
    shift D q e (faceTerm D b σ τ h ((D.obj (σ 0)).d a b x)) =
      shift D q e' (faceTerm D b' σ τ h ((D.obj (σ 0)).d a b' x)) := by
  subst e
  subst e'
  rfl

/-! ### Coning on an upper bound -/

/-- Append an upper bound to a chain. -/
def snocChain {q : ℕ} (σ : Fin (q + 1) →o I) (j : I) (h : σ (Fin.last q) ≤ j) :
    Fin (q + 2) →o I :=
  ⟨Fin.snoc (α := fun _ => I) σ j, Fin.monotone_iff_le_succ.mpr fun i => by
    induction i using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact h
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact σ.monotone (Fin.castSucc_lt_succ i).le⟩

theorem snocChain_castSucc {q : ℕ} (σ : Fin (q + 1) →o I) (j : I) (h : σ (Fin.last q) ≤ j)
    (k : Fin (q + 1)) : snocChain σ j h k.castSucc = σ k :=
  Fin.snoc_castSucc (α := fun _ => I) _ _ _

theorem snocChain_last {q : ℕ} (σ : Fin (q + 1) →o I) (j : I) (h : σ (Fin.last q) ≤ j) :
    snocChain σ j h (Fin.last (q + 1)) = j :=
  Fin.snoc_last (α := fun _ => I) _ _

theorem snocChain_zero {q : ℕ} (σ : Fin (q + 1) →o I) (j : I) (h : σ (Fin.last q) ≤ j) :
    σ 0 ≤ snocChain σ j h 0 := by
  have e : snocChain σ j h 0 = σ 0 := snocChain_castSucc σ j h 0
  exact e.ge

theorem chainFace_snoc_last {q : ℕ} (σ : Fin (q + 1) →o I) (j : I) (h : σ (Fin.last q) ≤ j) :
    chainFace (snocChain σ j h) (Fin.last (q + 1)) = σ := by
  refine OrderHom.ext _ _ (funext fun k => ?_)
  show snocChain σ j h ((Fin.last (q + 1)).succAbove k) = σ k
  rw [Fin.succAbove_last]
  exact snocChain_castSucc σ j h k

theorem chainFace_le {q : ℕ} (σ : Fin (q + 2) →o I) (j : I) (h : σ (Fin.last (q + 1)) ≤ j)
    (i : Fin (q + 2)) : chainFace σ i (Fin.last q) ≤ j :=
  (σ.monotone (Fin.le_last _)).trans h

theorem chainFace_snoc_castSucc {q : ℕ} (σ : Fin (q + 2) →o I) (j : I)
    (h : σ (Fin.last (q + 1)) ≤ j) (i : Fin (q + 2)) :
    chainFace (snocChain σ j h) i.castSucc =
      snocChain (chainFace σ i) j (chainFace_le σ j h i) := by
  refine OrderHom.ext _ _ (funext fun k => ?_)
  show snocChain σ j h (i.castSucc.succAbove k) =
    snocChain (chainFace σ i) j (chainFace_le σ j h i) k
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne, snocChain_last, snocChain_last]
  | cast k =>
    have e : i.castSucc.succAbove k.castSucc = (i.succAbove k).castSucc := by
      simp only [Fin.succAbove, Fin.castSucc_lt_castSucc_iff]
      split_ifs
      · rfl
      · exact Fin.succ_castSucc k
    rw [e, snocChain_castSucc, snocChain_castSucc]
    rfl

/-- The cone on `j`; chains not bounded by `j` are sent to zero. -/
def cone (j : I) (q : ℕ) (n : ℤ) : Column D q n →ₗ[R] Column D (q + 1) n :=
  DirectSum.toModule R _ _ fun σ =>
    if h : σ (Fin.last q) ≤ j then
      inj D (q + 1) n (snocChain σ j h) ∘ₗ
        ((D.map (homOfLE (snocChain_zero σ j h))).f n).hom
    else 0

theorem cone_faceTerm (j : I) {p q : ℕ} (n : ℤ) (σ : Fin (p + 1) →o I) (τ : Fin (q + 1) →o I)
    (h : σ 0 ≤ τ 0) (x : (D.obj (σ 0)).X n) (hτ : τ (Fin.last q) ≤ j) :
    cone D j q n (faceTerm D n σ τ h x) =
      faceTerm D n σ (snocChain τ j hτ) (h.trans (snocChain_zero τ j hτ)) x := by
  unfold faceTerm cone inj
  rw [DirectSum.toModule_lof, dif_pos hτ, LinearMap.comp_apply]
  exact congrArg _ (map_map D h (snocChain_zero τ j hτ) n x)

theorem cone_shift (j : I) (q : ℕ) {a b : ℤ} (e : a = b) (y : Column D q a) :
    cone D j q b (shift D q e y) = shift D (q + 1) e (cone D j q a y) := by
  subst e
  rfl

/-- The homotopy. -/
def htp (j : I) (m : ℤ) : Hocolim.Cochains D (m + 1) →ₗ[R] Hocolim.Cochains D m :=
  DirectSum.toModule R ℕ _ fun q => ((-1 : R) ^ (q + 1)) •
    (tinj D m (q + 1) ∘ₗ shift D (q + 1) (face_degree m q).symm ∘ₗ cone D j q (m + 1 + (q : ℤ)))

theorem htp_tinj (j : I) (m : ℤ) (q : ℕ) (y : Column D q (m + 1 + (q : ℤ))) :
    htp D j m (tinj D (m + 1) q y) = ((-1 : R) ^ (q + 1)) •
      tinj D m (q + 1) (shift D (q + 1) (face_degree m q).symm (cone D j q _ y)) := by
  unfold htp tinj
  rw [DirectSum.toModule_lof]
  rfl

/-- The projection of the chains of length zero to the stage `j`. -/
def augBelow (j : I) (a : ℤ) : Column D 0 a →ₗ[R] (D.obj j).X a :=
  DirectSum.toModule R _ _ fun σ =>
    if h : σ 0 ≤ j then ((D.map (homOfLE h)).f a).hom else 0

theorem augBelow_inj (j : I) (a : ℤ) (σ : Fin (0 + 1) →o I) (x : (D.obj (σ 0)).X a)
    (h : σ 0 ≤ j) : augBelow D j a (inj D 0 a σ x) = (D.map (homOfLE h)).f a x := by
  unfold augBelow inj
  rw [DirectSum.toModule_lof, dif_pos h]

/-- The degreewise augmentation to the stage `j`. -/
def augAt (j : I) (n : ℤ) : Hocolim.Cochains D n →ₗ[R] (D.obj j).X n :=
  DirectSum.toModule R ℕ _ fun q =>
    match q with
    | 0 => castX (D.obj j) (show n + ((0 : ℕ) : ℤ) = n by simp) ∘ₗ augBelow D j _
    | _ + 1 => 0

theorem augAt_zero (j : I) (n : ℤ) (y : Column D 0 (n + ((0 : ℕ) : ℤ))) :
    augAt D j n (tinj D n 0 y) =
      castX (D.obj j) (show n + ((0 : ℕ) : ℤ) = n by simp) (augBelow D j _ y) := by
  unfold augAt tinj
  rw [DirectSum.toModule_lof]
  rfl

theorem augAt_succ (j : I) (n : ℤ) (q : ℕ) (y : Column D (q + 1) (n + ((q + 1 : ℕ) : ℤ))) :
    augAt D j n (tinj D n (q + 1) y) = 0 := by
  unfold augAt tinj
  rw [DirectSum.toModule_lof]
  rfl

/-- The inclusion of the stage `j`. -/
def incl (j : I) (n : ℤ) : (D.obj j).X n →ₗ[R] Hocolim.Cochains D n :=
  tinj D n 0 ∘ₗ inj D 0 (n + ((0 : ℕ) : ℤ)) (OrderHom.const (Fin (0 + 1)) j) ∘ₗ
    castX (D.obj j) (show n = n + ((0 : ℕ) : ℤ) by simp)

theorem incl_apply (j : I) (n : ℤ) (v : (D.obj j).X n) :
    incl D j n v = tinj D n 0 (inj D 0 (n + ((0 : ℕ) : ℤ)) (OrderHom.const (Fin (0 + 1)) j)
      (castX (D.obj j) (show n = n + ((0 : ℕ) : ℤ) by simp) v)) := rfl

theorem hoD_incl (j : I) (n : ℤ) (v : (D.obj j).X n) :
    hoD D n (incl D j n v) = incl D j (n + 1) ((D.obj j).d n (n + 1) v) := by
  rw [incl_apply, incl_apply, hoD_tinj, dOn_zero, internal_inj, pow_zero, one_smul]
  exact congrArg (fun w => tinj D (n + 1) 0 (inj D 0 _ (OrderHom.const (Fin (0 + 1)) j) w))
    (castX_d (D.obj j) _ _ rfl v)

theorem hoD_succ_faceTerm (m : ℤ) {p q : ℕ} {a : ℤ} (e : a = m + ((q + 1 : ℕ) : ℤ))
    (σ : Fin (p + 1) →o I) (τ : Fin (q + 2) →o I) (h : σ 0 ≤ τ 0) (x : (D.obj (σ 0)).X a)
    (e1 : a + 1 = m + 1 + ((q + 1 : ℕ) : ℤ)) (e2 : a = m + 1 + (q : ℤ)) :
    hoD D m (tinj D m (q + 1) (shift D (q + 1) e (faceTerm D a σ τ h x))) =
      ((-1 : R) ^ (q + 1)) • tinj D (m + 1) (q + 1)
          (shift D (q + 1) e1 (faceTerm D (a + 1) σ τ h ((D.obj (σ 0)).d a (a + 1) x))) +
        ∑ i : Fin (q + 2), ((-1 : R) ^ i.val) • tinj D (m + 1) q
          (shift D q e2 (faceTerm D a σ (chainFace τ i) (h.trans (le_chainFace_zero τ i)) x)) := by
  rw [hoD_tinj, dOn_succ, internal_shift D (q + 1) e e1, internal_faceTerm, map_smul, map_smul,
    face_shift, shift_shift, face_faceTerm, map_sum, map_sum]
  simp only [map_smul]

/-- The homotopy identity on one generator. -/
theorem htp_generator (j : I) (m : ℤ) (q : ℕ) (σ : Fin (q + 1) →o I)
    (hσ : σ (Fin.last q) ≤ j) (x : (D.obj (σ 0)).X (m + 1 + (q : ℤ))) :
    hoD D m (htp D j m (tinj D (m + 1) q (inj D q _ σ x))) +
        htp D j (m + 1) (hoD D (m + 1) (tinj D (m + 1) q (inj D q _ σ x))) =
      tinj D (m + 1) q (inj D q _ σ x) -
        incl D j (m + 1) (augAt D j (m + 1) (tinj D (m + 1) q (inj D q _ σ x))) := by
  have hw : inj D q (m + 1 + (q : ℤ)) σ x = faceTerm D (m + 1 + (q : ℤ)) σ σ le_rfl x :=
    (faceTerm_self D _ σ le_rfl x).symm
  cases q with
  | zero =>
    have h0 : σ 0 ≤ j := hσ
    have hA : incl D j (m + 1) (augAt D j (m + 1) (tinj D (m + 1) 0 (inj D 0 _ σ x))) =
        tinj D (m + 1) 0 (faceTerm D _ σ (OrderHom.const (Fin (0 + 1)) j) h0 x) := by
      rw [augAt_zero, augBelow_inj D j _ σ x h0, incl_apply, castX_castX]
      rfl
    rw [hA, htp_tinj, hw, cone_faceTerm D j _ σ σ le_rfl x hσ, map_smul,
      hoD_succ_faceTerm D m (face_degree m 0).symm σ (snocChain σ j hσ) _ x
        (show m + 1 + ((0 : ℕ) : ℤ) + 1 = m + 1 + ((0 + 1 : ℕ) : ℤ) by push_cast; ring)
        rfl,
      hoD_tinj D (m + 1) 0, dOn_zero, internal_faceTerm, map_smul, map_smul, htp_tinj,
      cone_faceTerm D j _ σ σ le_rfl _ hσ, shift_faceTerm_d D (face_degree (m + 1) 0).symm
        (show m + 1 + ((0 : ℕ) : ℤ) + 1 = m + 1 + ((0 + 1 : ℕ) : ℤ) by push_cast; ring)]
    rw [Fin.sum_univ_two]
    have f1 : chainFace (snocChain σ j hσ) 1 = σ := chainFace_snoc_last σ j hσ
    have f0 : chainFace (snocChain σ j hσ) 0 = OrderHom.const (Fin (0 + 1)) j := by
      refine OrderHom.ext _ _ (funext fun k => ?_)
      have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hk
      exact snocChain_last σ j hσ
    rw [faceTerm_congr D _ σ f1 _ le_rfl, faceTerm_congr D _ σ f0 _ h0]
    simp only [shift_self, Fin.val_zero, Fin.val_one, zero_add, pow_zero, pow_one, one_smul]
    module
  | succ p =>
    have hA : augAt D j (m + 1) (tinj D (m + 1) (p + 1) (inj D (p + 1) _ σ x)) = 0 :=
      augAt_succ D j (m + 1) p _
    have ea : m + 1 + ((p + 1 : ℕ) : ℤ) + 1 = m + 1 + ((p + 1 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have ez : hoD D (m + 1) (tinj D (m + 1) (p + 1) (inj D (p + 1) _ σ x)) =
        ((-1 : R) ^ (p + 1)) • tinj D (m + 1 + 1) (p + 1)
            (shift D (p + 1) (show m + 1 + ((p + 1 : ℕ) : ℤ) + 1 =
                m + 1 + 1 + ((p + 1 : ℕ) : ℤ) by ring)
              (faceTerm D _ σ σ le_rfl ((D.obj (σ 0)).d _ _ x))) +
          ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) • tinj D (m + 1 + 1) p
            (shift D p (show m + 1 + ((p + 1 : ℕ) : ℤ) = m + 1 + 1 + (p : ℤ) by
                push_cast; ring)
              (faceTerm D _ σ (chainFace σ i) (le_chainFace_zero σ i) x)) := by
      rw [hw]
      exact hoD_succ_faceTerm D (m + 1) (p := p + 1) (q := p)
        (a := m + 1 + ((p + 1 : ℕ) : ℤ)) rfl σ σ le_rfl x (by ring) (by push_cast; ring)
    have hcone : ∀ i : Fin (p + 2),
        htp D j (m + 1) (tinj D (m + 1 + 1) p
          (shift D p (show m + 1 + ((p + 1 : ℕ) : ℤ) = m + 1 + 1 + (p : ℤ) by push_cast; ring)
            (faceTerm D _ σ (chainFace σ i) (le_chainFace_zero σ i) x))) =
        ((-1 : R) ^ (p + 1)) • tinj D (m + 1) (p + 1)
          (faceTerm D _ σ (snocChain (chainFace σ i) j (chainFace_le σ j hσ i))
            ((le_chainFace_zero σ i).trans (snocChain_zero _ j _)) x) := by
      intro i
      rw [htp_tinj, cone_shift, cone_faceTerm D j _ σ (chainFace σ i) _ x
        (chainFace_le σ j hσ i), shift_shift]
      rfl
    have htop : htp D j (m + 1) (tinj D (m + 1 + 1) (p + 1)
          (shift D (p + 1) (show m + 1 + ((p + 1 : ℕ) : ℤ) + 1 =
              m + 1 + 1 + ((p + 1 : ℕ) : ℤ) by ring)
            (faceTerm D _ σ σ le_rfl ((D.obj (σ 0)).d _ _ x)))) =
        ((-1 : R) ^ (p + 1 + 1)) • tinj D (m + 1) (p + 1 + 1)
          (shift D (p + 1 + 1) ea (faceTerm D _ σ (snocChain σ j hσ) (snocChain_zero σ j hσ)
            ((D.obj (σ 0)).d _ (m + 1 + ((p + 1 : ℕ) : ℤ) + 1) x))) := by
      rw [htp_tinj, cone_shift, cone_faceTerm D j _ σ σ le_rfl _ hσ, shift_shift]
    have eH : htp D j m (tinj D (m + 1) (p + 1) (inj D (p + 1) _ σ x)) =
        ((-1 : R) ^ (p + 1 + 1)) • tinj D m (p + 1 + 1)
          (shift D (p + 1 + 1) (face_degree m (p + 1)).symm
            (faceTerm D _ σ (snocChain σ j hσ) (snocChain_zero σ j hσ) x)) := by
      rw [htp_tinj, hw, cone_faceTerm D j _ σ σ le_rfl x hσ]
    have eD := hoD_succ_faceTerm D m (face_degree m (p + 1)).symm σ (snocChain σ j hσ)
      (snocChain_zero σ j hσ) x ea rfl
    rw [hA, map_zero (incl D j (m + 1)), sub_zero, eH, map_smul, eD, ez, map_add, map_smul, map_sum, htop]
    simp only [map_smul, hcone]
    have flast : chainFace (snocChain σ j hσ) (Fin.last (p + 2)) = σ :=
      chainFace_snoc_last σ j hσ
    have hsum : (∑ i : Fin (p + 1 + 2), ((-1 : R) ^ i.val) • tinj D (m + 1) (p + 1)
          (shift D (p + 1) (show m + 1 + ((p + 1 : ℕ) : ℤ) = m + 1 + ((p + 1 : ℕ) : ℤ) from rfl)
            (faceTerm D _ σ (chainFace (snocChain σ j hσ) i)
              ((snocChain_zero σ j hσ).trans (le_chainFace_zero _ i)) x))) =
        (∑ i : Fin (p + 2), ((-1 : R) ^ i.val) • tinj D (m + 1) (p + 1)
          (faceTerm D _ σ (snocChain (chainFace σ i) j (chainFace_le σ j hσ i))
            ((le_chainFace_zero σ i).trans (snocChain_zero _ j _)) x)) +
        ((-1 : R) ^ (p + 2)) • tinj D (m + 1) (p + 1) (inj D (p + 1) _ σ x) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [shift_self, faceTerm_congr D _ σ (chainFace_snoc_castSucc σ j hσ i) _
          ((le_chainFace_zero σ i).trans (snocChain_zero _ j _))]
        rfl
      · rw [shift_self, faceTerm_congr D _ σ flast _ le_rfl, faceTerm_self]
        rfl
    rw [hsum]
    set s : R := (-1 : R) ^ (p + 1) with hs
    have hs1 : (-1 : R) ^ (p + 1 + 1) = -s := by rw [hs, pow_succ, mul_neg_one]
    have hs2 : (-1 : R) ^ (p + 2) = -s := hs1
    have hss : s * s = 1 := by
      rw [hs, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hsum' : (∑ i : Fin (p + 2), ((-1 : R) ^ i.val) • s • tinj D (m + 1) (p + 1)
          (faceTerm D _ σ (snocChain (chainFace σ i) j (chainFace_le σ j hσ i))
            ((le_chainFace_zero σ i).trans (snocChain_zero _ j _)) x)) =
        s • ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) • tinj D (m + 1) (p + 1)
          (faceTerm D _ σ (snocChain (chainFace σ i) j (chainFace_le σ j hσ i))
            ((le_chainFace_zero σ i).trans (snocChain_zero _ j _)) x) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [hsum', hs1]
    try rw [hs2]
    simp only [smul_add]
    match_scalars <;> first
      | ring1
      | linear_combination hss
      | linear_combination -hss
      | rw [pow_mul', neg_one_sq, one_pow]

/-! ### Bounds for arbitrary cochains -/

theorem Cochains_induction {n : ℤ} {P : Hocolim.Cochains D n → Prop} (z : Hocolim.Cochains D n) (h0 : P 0)
    (hadd : ∀ u v, P u → P v → P (u + v))
    (hgen : ∀ (q : ℕ) (σ : Fin (q + 1) →o I) (x : (D.obj (σ 0)).X (n + (q : ℤ))),
      P (tinj D n q (inj D q _ σ x))) : P z := by
  induction z using DirectSum.induction_on with
  | H_zero => exact h0
  | H_basic q y =>
    rw [← DirectSum.lof_eq_of R]
    show P (tinj D n q y)
    induction y using DirectSum.induction_on with
    | H_zero => rw [map_zero]; exact h0
    | H_basic σ x =>
      rw [← DirectSum.lof_eq_of R]
      exact hgen q σ x
    | H_plus u v hu hv => rw [map_add]; exact hadd _ _ hu hv
  | H_plus u v hu hv => exact hadd _ _ hu hv

variable [IsDirected I (· ≤ ·)] [Nonempty I]

theorem htp_identity (m : ℤ) (z : Hocolim.Cochains D (m + 1)) :
    ∃ j0 : I, ∀ j, j0 ≤ j →
      hoD D m (htp D j m z) + htp D j (m + 1) (hoD D (m + 1) z) =
        z - incl D j (m + 1) (augAt D j (m + 1) z) := by
  refine Cochains_induction D (P := fun z => ∃ j0 : I, ∀ j, j0 ≤ j →
    hoD D m (htp D j m z) + htp D j (m + 1) (hoD D (m + 1) z) =
      z - incl D j (m + 1) (augAt D j (m + 1) z)) z ?_ ?_ ?_
  · refine ⟨Classical.arbitrary I, fun j _ => ?_⟩
    simp only [map_zero, add_zero, sub_zero]
  · rintro u v ⟨j1, h1⟩ ⟨j2, h2⟩
    obtain ⟨k, k1, k2⟩ := directed_of (· ≤ ·) j1 j2
    refine ⟨k, fun j hj => ?_⟩
    have a := h1 j (k1.trans hj)
    have b := h2 j (k2.trans hj)
    simp only [map_add]
    rw [add_add_add_comm, a, b]
    abel
  · intro q σ x
    exact ⟨σ (Fin.last q), fun j hj => htp_generator D j m q σ hj x⟩

theorem aug_eq_augAt (c : Cocone D) (n : ℤ) (z : Hocolim.Cochains D n) :
    ∃ j0 : I, ∀ j, j0 ≤ j → (aug D c).f n z = (c.ι.app j).f n (augAt D j n z) ∧
      ∀ l (h : j ≤ l), augAt D l n z = (D.map (homOfLE h)).f n (augAt D j n z) := by
  refine Cochains_induction D (P := fun z => ∃ j0 : I, ∀ j, j0 ≤ j →
    (aug D c).f n z = (c.ι.app j).f n (augAt D j n z) ∧
      ∀ l (h : j ≤ l), augAt D l n z = (D.map (homOfLE h)).f n (augAt D j n z)) z ?_ ?_ ?_
  · refine ⟨Classical.arbitrary I, fun j _ => ?_⟩
    simp only [map_zero, implies_true, and_self]
  · rintro u v ⟨j1, h1⟩ ⟨j2, h2⟩
    obtain ⟨k, k1, k2⟩ := directed_of (· ≤ ·) j1 j2
    refine ⟨k, fun j hj => ⟨?_, fun l h => ?_⟩⟩
    · rw [map_add, map_add, map_add, (h1 j (k1.trans hj)).1, (h2 j (k2.trans hj)).1]
    · rw [map_add, map_add, map_add, (h1 j (k1.trans hj)).2 l h, (h2 j (k2.trans hj)).2 l h]
  · intro q σ x
    refine ⟨σ (Fin.last q), fun j hj => ?_⟩
    cases q with
    | zero =>
      have h0 : σ 0 ≤ j := hj
      refine ⟨?_, fun l h => ?_⟩
      · rw [aug_tinj, augAt_zero, augBelow_inj D j _ σ x h0]
        have key : ∀ (a : ℤ) (e : a = n) (y : (D.obj (σ 0)).X a),
            augZero D c a n e (inj D 0 a σ y) =
              (c.ι.app j).f n (castX (D.obj j) e ((D.map (homOfLE h0)).f a y)) := by
          intro a e y
          subst e
          rw [augZero_inj, castX_self, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
            c.w (homOfLE h0)]
          rfl
        exact key _ _ x
      · rw [augAt_zero, augAt_zero, augBelow_inj D j _ σ x h0,
          augBelow_inj D l _ σ x (h0.trans h)]
        simp only [castX_f, map_map]
    | succ q =>
      refine ⟨?_, fun l h => ?_⟩
      · rw [aug_tinj, augAt_succ]
        exact (map_zero ((c.ι.app j).f n).hom).symm
      · rw [augAt_succ, augAt_succ]
        exact (map_zero ((D.map (homOfLE h)).f n).hom).symm

theorem aug_incl (c : Cocone D) (j : I) (n : ℤ) (v : (D.obj j).X n) :
    (aug D c).f n (incl D j n v) = (c.ι.app j).f n v := by
  rw [incl_apply, aug_tinj]
  have key : ∀ (a : ℤ) (e : a = n) (e' : n = a),
      augZero D c a n e (inj D 0 a (OrderHom.const (Fin (0 + 1)) j)
        (castX (D.obj j) e' v)) = (c.ι.app j).f n v := by
    intro a e e'
    subst e
    rw [castX_self]
    exact augZero_inj D c a (OrderHom.const (Fin (0 + 1)) j) v
  exact key _ _ _

/-- Over a directed preorder, the augmentation to a cocone which is a colimit on cochains is a
quasi-isomorphism. -/
theorem isQuasiIso_aug (c : Cocone D)
    (hex : ∀ (n : ℤ) (y : c.pt.X n), ∃ (i : I) (x : (D.obj i).X n), y = (c.ι.app i).f n x)
    (hzero : ∀ (n : ℤ) (i : I) (x : (D.obj i).X n), (c.ι.app i).f n x = 0 →
      ∃ (k : I) (h : i ≤ k), (D.map (homOfLE h)).f n x = 0) :
    HA.isQuasiIso (aug D c) := by
  intro q
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = m + 1 := ⟨q - 1, by ring⟩
  have hd : ∀ n : ℤ, (hocolim D).d n (n + 1) = ModuleCat.ofHom (hoD D n) := hocolim_d D
  have comm : ∀ (n n' : ℤ) (z : Hocolim.Cochains D n) (h : n + 1 = n'),
      c.pt.d n (n + 1) ((aug D c).f n z) = (aug D c).f (n + 1) (hoD D n z) := by
    intro n n' z _
    have e := (aug D c).comm n (n + 1)
    rw [hd] at e
    exact congrArg (fun f => f z) e
  have hιd : ∀ (i : I) (n : ℤ) (x : (D.obj i).X n),
      c.pt.d n (n + 1) ((c.ι.app i).f n x) = (c.ι.app i).f (n + 1) ((D.obj i).d n (n + 1) x) := by
    intro i n x
    exact congrArg (fun f => f x) ((c.ι.app i).comm n (n + 1))
  have hιmap : ∀ (i k : I) (h : i ≤ k) (n : ℤ) (x : (D.obj i).X n),
      (c.ι.app k).f n ((D.map (homOfLE h)).f n x) = (c.ι.app i).f n x := by
    intro i k h n x
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, c.w (homOfLE h)]
    rfl
  refine bijective_homologyMap_of_pred (aug D c) m (m + 1) rfl ?_ ?_
  · intro a ha hb
    change Hocolim.Cochains D (m + 1) at a
    have ha' : hoD D (m + 1) a = 0 := by
      rw [hd] at ha
      exact ha
    obtain ⟨b, hb⟩ := hb
    obtain ⟨k, y, rfl⟩ := hex m b
    obtain ⟨j0, H⟩ := htp_identity D m a
    obtain ⟨j1, A⟩ := aug_eq_augAt D c (m + 1) a
    obtain ⟨j2, h01, h12⟩ := directed_of (· ≤ ·) j0 j1
    obtain ⟨j, h2j, hkj⟩ := directed_of (· ≤ ·) j2 k
    have h0j : j0 ≤ j := h01.trans h2j
    have h1j : j1 ≤ j := h12.trans h2j
    have e1 : (c.ι.app j).f (m + 1) (augAt D j (m + 1) a -
        (D.map (homOfLE hkj)).f (m + 1) ((D.obj k).d m (m + 1) y)) = 0 := by
      rw [map_sub, hιmap, ← (A j h1j).1, ← hιd]
      exact sub_eq_zero.mpr hb.symm
    obtain ⟨l, hjl, e2⟩ := hzero _ _ _ e1
    rw [map_sub, sub_eq_zero, map_map] at e2
    have e3 : augAt D l (m + 1) a =
        (D.obj l).d m (m + 1) ((D.map (homOfLE (hkj.trans hjl))).f m y) := by
      rw [(A j h1j).2 l hjl, e2, map_d]
    have e4 := H l (h0j.trans hjl)
    rw [ha', map_zero, add_zero, e3, ← hoD_incl, eq_sub_iff_add_eq, ← map_add] at e4
    refine ⟨htp D l m a + incl D l m ((D.map (homOfLE (hkj.trans hjl))).f m y), ?_⟩
    rw [hd]
    exact e4
  · intro z hz
    obtain ⟨i, x, rfl⟩ := hex (m + 1) z
    rw [hιd] at hz
    obtain ⟨k, hik, e⟩ := hzero _ _ _ hz
    rw [← map_d] at e
    refine ⟨incl D k (m + 1) ((D.map (homOfLE hik)).f (m + 1) x), ?_, 0, ?_⟩
    · rw [hd]
      show hoD D (m + 1) (incl D k (m + 1) ((D.map (homOfLE hik)).f (m + 1) x)) = 0
      rw [hoD_incl, e, map_zero]
    · rw [map_zero, add_zero, aug_incl, hιmap]

end Hocolim

/-! ## Finite partitions -/

/-- The partition into the fibres of a map with finitely many values. -/
def ofMap {X κ : Type} [Fintype κ] (f : X → κ) : SA.Pieces X where
  parts := Finset.univ.image fun k => f ⁻¹' {k}
  pairwiseDisjoint := by
    intro E hE G hG hne
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hG
    refine Set.disjoint_left.mpr fun x hx hy => hne ?_
    have e : k = l := (show f x = k from hx).symm.trans (show f x = l from hy)
    rw [e]
  covers x := ⟨f ⁻¹' {f x}, Finset.mem_image_of_mem (fun k => f ⁻¹' {k}) (Finset.mem_univ _), rfl⟩

instance piecesDirected {X : Type} : IsDirected (SA.Pieces X) (· ≤ ·) :=
  ⟨fun P Q => ⟨P.commonRefinement Q, SA.Pieces.le_commonRefinement_left _ _,
    SA.Pieces.le_commonRefinement_right _ _⟩⟩

instance piecesNonempty {X : Type} : Nonempty (SA.Pieces X) :=
  ⟨ofMap fun _ : X => ()⟩

/-! ## Frame-constant sections after refinement -/

section Frames
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A partition whose pieces each have closure meeting at most one of finitely many disjoint
closed sets. -/
theorem exists_separating {κ : Type} [Fintype κ] (C : κ → Set X)
    (hC : ∀ k, IsClosed (C k)) (hd : ∀ k l, k ≠ l → Disjoint (C k) (C l)) :
    ∃ Q : SA.Pieces X, ∀ t ∈ Q.parts, ∀ x ∈ closure t, ∀ y ∈ closure t, ∀ k l,
      x ∈ C k → y ∈ C l → k = l := by
  have key : ∀ k, ∃ U : Set X, IsOpen U ∧ C k ⊆ U ∧
      closure U ⊆ (⋃ l ∈ {l | l ≠ k}, C l)ᶜ := by
    intro k
    refine normal_exists_closure_subset (hC k) ?_ ?_
    · exact ((Set.toFinite _).isClosed_biUnion fun l _ => hC l).isOpen_compl
    · intro x hx h
      obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (hd l k hl) hxl hx
  choose U hUo hCU hcl using key
  set f : X → Option κ := fun x => if h : ∃ k, x ∈ U k then some h.choose else none with hf
  refine ⟨ofMap f, fun t ht x hx y hy k l hk hl => ?_⟩
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp ht
  cases o with
  | none =>
    have hsub : closure (f ⁻¹' {none}) ⊆ (⋃ i, U i)ᶜ := by
      refine closure_minimal (fun z hz h => ?_) (isOpen_iUnion hUo).isClosed_compl
      have h' : ∃ k, z ∈ U k := Set.mem_iUnion.mp h
      have e : f z = some h'.choose := dif_pos h'
      rw [Set.mem_preimage, e] at hz
      exact Option.some_ne_none _ hz
    exact absurd (Set.mem_iUnion.mpr ⟨k, hCU k hk⟩) (hsub hx)
  | some i =>
    have hsub : closure (f ⁻¹' {some i}) ⊆ closure (U i) := by
      refine closure_mono fun z hz => ?_
      by_cases h : ∃ k, z ∈ U k
      · have e : f z = some h.choose := dif_pos h
        rw [Set.mem_preimage, e, Set.mem_singleton_iff, Option.some_inj] at hz
        exact hz ▸ h.choose_spec
      · have e : f z = none := dif_neg h
        rw [Set.mem_preimage, e] at hz
        exact absurd hz.symm (Option.some_ne_none _)
    have eq_of : ∀ (w : X), w ∈ closure (U i) → ∀ j, w ∈ C j → j = i := by
      intro w hw j hj
      by_contra hne
      exact hcl i hw (Set.mem_iUnion₂.mpr ⟨j, hne, hj⟩)
    exact (eq_of x (hsub hx) k hk).trans (eq_of y (hsub hy) l hl).symm

variable {F : HA.CompactModule R X} {P : SA.Pieces X} (a : DR.Frames F P)

theorem exists_constant_at (v : ↥P.parts) (K : KSet X) (z : F.obj K) :
    ∃ Q : SA.Pieces X, ∀ (L : KSet X) (h : L ≤ K), (∃ t ∈ Q.parts, L.1 ⊆ closure t) →
      ∀ (x y : X) (hx : x ∈ L.1) (hy : y ∈ L.1) (u : x ∈ closure v.val) (w : y ∈ closure v.val),
        (a v).fiber x u (DR.sectionValue F L x hx (F.res K L h z)) =
          (a v).fiber y w (DR.sectionValue F L y hy (F.res K L h z)) := by
  set Kv : KSet X := ⟨K.1 ∩ closure v.val, K.2.inter_right isClosed_closure⟩ with hKv
  have g : Kv.1 ⊆ closure v.val := Set.inter_subset_right
  have hle : Kv ≤ K := show K.1 ∩ closure v.val ⊆ K.1 from Set.inter_subset_left
  set φ := (a v).coord Kv g (F.res K Kv hle z) with hφ
  haveI : CompactSpace ↥Kv.1 := isCompact_iff_compactSpace.mp Kv.2
  have hfin : (Set.range φ).Finite := φ.isLocallyConstant.range_finite
  haveI : Fintype ↥(Set.range φ) := hfin.fintype
  set C : ↥(Set.range φ) → Set X := fun val => Subtype.val '' (φ ⁻¹' {val.val}) with hC
  have hCc : ∀ val, IsClosed (C val) := by
    intro val
    have h1 : IsClosed (φ ⁻¹' {val.val}) := (φ.isLocallyConstant.isClopen_fiber val.val).1
    exact (h1.isCompact.image continuous_subtype_val).isClosed
  have hCd : ∀ k l : ↥(Set.range φ), k ≠ l → Disjoint (C k) (C l) := by
    intro k l hne
    refine Set.disjoint_left.mpr fun x hx hy => hne (Subtype.ext ?_)
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', e⟩ := hy
    have : p' = p := Subtype.ext e
    subst this
    exact (show φ p' = k.val from hp).symm.trans hp'
  obtain ⟨Q, hQ⟩ := exists_separating C hCc hCd
  refine ⟨Q, fun L h ⟨t, ht, hLt⟩ x y hx hy u w => ?_⟩
  have value : ∀ (p : X) (hp : p ∈ L.1) (up : p ∈ closure v.val),
      (a v).fiber p up (DR.sectionValue F L p hp (F.res K L h z)) = φ ⟨p, h hp, up⟩ := by
    intro p hp up
    have e : DR.sectionValue F L p hp (F.res K L h z) =
        DR.sectionValue F Kv p ⟨h hp, up⟩ (F.res K Kv hle z) := by
      rw [DR.Frames.sectionValue_res, DR.Frames.sectionValue_res]
    rw [e]
    exact DR.Frame.fiber_section (a v) Kv g _ p ⟨h hp, up⟩
  rw [value x hx u, value y hy w]
  have e := hQ t ht x (hLt hx) y (hLt hy) ⟨φ ⟨x, h hx, u⟩, _, rfl⟩ ⟨φ ⟨y, h hy, w⟩, _, rfl⟩
    ⟨⟨x, h hx, u⟩, rfl, rfl⟩ ⟨⟨y, h hy, w⟩, rfl, rfl⟩
  exact congrArg Subtype.val e

theorem exists_constant (K : KSet X) (z : F.obj K) :
    ∃ Q : SA.Pieces X, ∀ (L : KSet X) (h : L ≤ K), (∃ t ∈ Q.parts, L.1 ⊆ closure t) →
      F.res K L h z ∈ a.sections L := by
  choose Qv hQv using fun v : ↥P.parts => exists_constant_at a v K z
  obtain ⟨Q, hQ⟩ := Finset.exists_le (Finset.univ.image Qv)
  refine ⟨Q, fun L h ⟨t, ht, hLt⟩ v x y hx hy u w => ?_⟩
  obtain ⟨t', ht', htt'⟩ :=
    hQ (Qv v) (Finset.mem_image_of_mem _ (Finset.mem_univ v)) t ht
  exact hQv v L h ⟨t', ht', hLt.trans (closure_mono htt')⟩ x y hx hy u w

end Frames

/-! ## Comparison of the partition systems -/

section Partition
open SA

theorem eq_zero_of_isZero {A : ModuleCat.{0} R} (h : IsZero A) (x : A) : x = 0 := by
  have e := congrArg (fun f : A ⟶ A => f x) (h.eq_of_src (𝟙 A) 0)
  exact e

theorem single_map_f_injective {A B : ModuleCat.{0} R} (g : A ⟶ B) (hg : Function.Injective g)
    (i : ℤ) : Function.Injective
      (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map g).f i) := by
  by_cases h : i = 0
  · subst h
    rw [HomologicalComplex.single_map_f_self]
    intro x y e
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.comp_apply] at e
    have h1 := (ModuleCat.mono_iff_injective
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv).1 inferInstance e
    exact (ModuleCat.mono_iff_injective
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom).1 inferInstance (hg h1)
  · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i h
    intro x y _
    rw [eq_zero_of_isZero hz x, eq_zero_of_isZero hz y]

theorem totalMap_apply {J : Type} [LinearOrder J] {A B : FaceSystem R J} (u : FaceSystem.Hom A B)
    (q : ℤ) (x : A.Cochains q) (p : ℕ) :
    (u.totalMap q x) p = u.column p (q - (p : ℤ)) (x p) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp only [map_zero, DirectSum.zero_apply]
  | H_basic p' y =>
    rw [← DirectSum.lof_eq_of R, u.totalMap_lof]
    by_cases h : p' = p
    · subst h
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of R, DirectSum.lof_eq_of R, DirectSum.of_eq_of_ne _ _ _ h,
        DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | H_plus x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]

theorem totalMap_injective {J : Type} [LinearOrder J] {A B : FaceSystem R J}
    (u : FaceSystem.Hom A B) (q : ℤ) (h : ∀ S i, Function.Injective ((u.app S).f i)) :
    Function.Injective (u.totalMap q) := by
  intro x y e
  refine DFinsupp.ext fun p => funext fun S => h S.val _ ?_
  have e' := congrArg (fun w : B.Cochains q => (w p) S) e
  simp only [totalMap_apply] at e'
  exact e'

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule R X} (B : AdaptedPartition R X) (a : DR.Frames F B.base)

theorem partMap_injective (Q : Pieces X) (n : ℤ) :
    Function.Injective ((partMap (singleMap a.inclusion) Q).f n) := by
  refine totalMap_injective (faceMap (singleMap a.inclusion) (pieceFace Q) (pieceFace_mono Q)) n
    fun S i => ?_
  exact single_map_f_injective (a.inclusion.app (op (pieceFace Q S)))
    Subtype.val_injective i

/-- A cochain on `P0` which lifts to frame-constant sections after refinement. -/
def Lifts (P0 : Pieces X) (n : ℤ) (c : (partCech (RigidCech.singleK F) P0).X n) : Prop :=
  ∃ (Q : Pieces X) (h : P0 ≤ Q), B.base ≤ Q ∧
    ∃ x : (partCech (RigidCech.singleK a.Fpre) Q).X n,
      (partMap (singleMap a.inclusion) Q).f n x = (partStep (RigidCech.singleK F) h).f n c

theorem partMap_step_apply (Q Q' : Pieces X) (h : Q ≤ Q') (n : ℤ)
    (x : (partCech (RigidCech.singleK a.Fpre) Q).X n) :
    (partStep (RigidCech.singleK F) h).f n ((partMap (singleMap a.inclusion) Q).f n x) =
      (partMap (singleMap a.inclusion) Q').f n ((partStep (RigidCech.singleK a.Fpre) h).f n x) :=
  congrArg (fun f => f.f n x) (partMap_step (singleMap a.inclusion) h)

theorem partStep_step_apply (G : HA.KComplex R X) (P Q T : Pieces X) (h : P ≤ Q) (k : Q ≤ T)
    (n : ℤ) (x : (partCech G P).X n) :
    (partStep G k).f n ((partStep G h).f n x) = (partStep G (h.trans k)).f n x :=
  congrArg (fun f => f.f n x) (partStep_trans G h k)

theorem lifts_add (P0 : Pieces X) (n : ℤ) (c d : (partCech (RigidCech.singleK F) P0).X n)
    (hc : Lifts B a P0 n c) (hd : Lifts B a P0 n d) : Lifts B a P0 n (c + d) := by
  obtain ⟨Q1, h1, hB1, x1, e1⟩ := hc
  obtain ⟨Q2, h2, _, x2, e2⟩ := hd
  obtain ⟨Q, k1, k2⟩ : ∃ Q : Pieces X, Q1 ≤ Q ∧ Q2 ≤ Q :=
    ⟨Pieces.commonRefinement Q1 Q2, Pieces.le_commonRefinement_left _ _,
      Pieces.le_commonRefinement_right _ _⟩
  refine ⟨Q, h1.trans k1, hB1.trans k1,
    (partStep (RigidCech.singleK a.Fpre) k1).f n x1 +
      (partStep (RigidCech.singleK a.Fpre) k2).f n x2, ?_⟩
  rw [map_add, map_add, ← partMap_step_apply, ← partMap_step_apply, e1, e2,
    partStep_step_apply, partStep_step_apply]

/-- A section of the single complex lies in the image of the frame-constant sections as soon as
its value in degree zero is frame-constant. -/
theorem single_lift (K : KSet X) (i : ℤ) (hi : i = 0)
    (v : ((RigidCech.singleK F).obj K).X i)
    (hv : (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (F.obj K) i hi).hom v ∈
      a.sections K) :
    ∃ x : ((RigidCech.singleK a.Fpre).obj K).X i,
      ((singleMap a.inclusion).app K).f i x = v := by
  subst hi
  have e1 : ∀ (A : ModuleCat.{0} R) (y : A),
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv y) = y := by
    intro A y
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  have e2 : ∀ (A : ModuleCat.{0} R)
      (y : ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj A).X 0),
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom y) = y := by
    intro A y
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (a.Fpre.obj K)).inv
    ⟨_, hv⟩, ?_⟩
  change (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
    (a.inclusion.app (op K))).f 0) _ = v
  rw [HomologicalComplex.single_map_f_self, ModuleCat.comp_apply, ModuleCat.comp_apply]
  refine Eq.trans (congrArg (fun w =>
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj K)).inv
      (a.inclusion.app (op K) w)) (e1 _ _)) ?_
  exact e2 _ v

theorem res_single (K L : KSet X) (h : L ≤ K) (i : ℤ) (hi : i = 0)
    (v : ((RigidCech.singleK F).obj K).X i) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (F.obj L) i hi).hom
        (((RigidCech.singleK F).res K L h).f i v) =
      F.res K L h
        ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (F.obj K) i hi).hom v) := by
  subst hi
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj L)).hom
      ((((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map
        (F.res K L h)).f 0) v) = _
  rw [HomologicalComplex.single_map_f_self, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ← ModuleCat.comp_apply _ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (F.obj L)).hom, Iso.inv_hom_id]
  rfl

theorem lifts_column (P0 : Pieces X) (n : ℤ) (p : ℕ)
    (c : (partSys (RigidCech.singleK F) P0).Column p (n - (p : ℤ))) :
    Lifts B a P0 n (DirectSum.lof R ℕ
      (fun p : ℕ => (partSys (RigidCech.singleK F) P0).Column p (n - (p : ℤ))) p c) := by
  by_cases hi : n - (p : ℤ) = 0
  swap
  · have hc : c = 0 := by
      funext S
      have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (F.obj (pieceFace P0 S.val)) (n - (p : ℤ)) hi
      exact eq_zero_of_isZero hz (c S)
    obtain ⟨Q, k1, k2⟩ : ∃ Q : Pieces X, P0 ≤ Q ∧ B.base ≤ Q :=
      ⟨Pieces.commonRefinement P0 B.base, Pieces.le_commonRefinement_left _ _,
        Pieces.le_commonRefinement_right _ _⟩
    refine ⟨Q, k1, k2, 0, ?_⟩
    rw [hc, map_zero, map_zero, map_zero]
  set z : ∀ S : {S : Finset (PieceLabel P0) // S.card = p + 1}, F.obj (pieceFace P0 S.val) :=
    fun S => (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (F.obj (pieceFace P0 S.val)) (n - (p : ℤ)) hi).hom (c S) with hz
  choose QS hQS using fun S => exists_constant a (pieceFace P0 S.val) (z S)
  haveI : Fintype (PieceLabel P0) := Fintype.ofFinite _
  obtain ⟨Q, hQ⟩ := Finset.exists_le
    (insert P0 (insert B.base (Finset.univ.image QS)))
  have h0 : P0 ≤ Q := hQ _ (Finset.mem_insert_self _ _)
  have hB : B.base ≤ Q := hQ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hS : ∀ S, QS S ≤ Q := fun S => hQ _ (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ S))))
  set D := faceDatum (RigidCech.singleK F) (pieceFace P0) (pieceFace_mono P0) (pieceFace Q)
    (pieceFace_mono Q) (PieceLabel.coarse h0) (pieceFace_coarse h0) with hD
  have lift : ∀ T : {T : Finset (PieceLabel Q) // T.card = p + 1},
      ∃ x : ((RigidCech.singleK a.Fpre).obj (pieceFace Q T.val)).X (n - (p : ℤ)),
        ((singleMap a.inclusion).app (pieceFace Q T.val)).f (n - (p : ℤ)) x =
          D.column p (n - (p : ℤ)) c T := by
    intro T
    by_cases e : (T.val.image (PieceLabel.coarse h0)).card = p + 1
    swap
    · refine ⟨0, ?_⟩
      rw [map_zero, PullDatum.column_apply, dif_neg e]
    set S : {S : Finset (PieceLabel P0) // S.card = p + 1} := ⟨_, e⟩ with hSdef
    obtain ⟨t, ht⟩ : T.val.Nonempty := Finset.card_pos.mp (by rw [T.property]; omega)
    have hLt : (pieceFace Q T.val).1 ⊆ closure t.vertex.val := fun x hx =>
      (mem_pieceFace Q T.val x).mp hx t ht
    obtain ⟨t', ht', htt'⟩ := hS S t.vertex.val t.vertex.property
    have hle : pieceFace Q T.val ≤ pieceFace P0 S.val := pieceFace_coarse h0 T.val
    have hmem := hQS S (pieceFace Q T.val) hle ⟨t', ht', hLt.trans (closure_mono htt')⟩
    have hres : (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (F.obj (pieceFace Q T.val)) (n - (p : ℤ)) hi).hom
          (((RigidCech.singleK F).res (pieceFace P0 S.val) (pieceFace Q T.val) hle).f
            (n - (p : ℤ)) (c S)) ∈ a.sections (pieceFace Q T.val) := by
      rw [res_single]
      exact hmem
    obtain ⟨x, hx⟩ := single_lift B a (pieceFace Q T.val) (n - (p : ℤ)) hi _ hres
    refine ⟨pullSign (PieceLabel.coarse h0) T.val • x, ?_⟩
    rw [map_zsmul, hx, PullDatum.column_apply, dif_pos e]
    rfl
  choose x hx using lift
  refine ⟨Q, h0, hB, DirectSum.lof R ℕ
    (fun p : ℕ => (partSys (RigidCech.singleK a.Fpre) Q).Column p (n - (p : ℤ))) p x, ?_⟩
  have e1 : (partMap (singleMap a.inclusion) Q).f n (DirectSum.lof R ℕ
        (fun p : ℕ => (partSys (RigidCech.singleK a.Fpre) Q).Column p (n - (p : ℤ))) p x) =
      DirectSum.lof R ℕ
        (fun p : ℕ => (partSys (RigidCech.singleK F) Q).Column p (n - (p : ℤ))) p
        (D.column p (n - (p : ℤ)) c) := by
    refine (FaceSystem.Hom.total_lof
      (faceMap (singleMap a.inclusion) (pieceFace Q) (pieceFace_mono Q)) n p x).trans ?_
    exact congrArg (DirectSum.lof R ℕ
      (fun p : ℕ => (partSys (RigidCech.singleK F) Q).Column p (n - (p : ℤ))) p) (funext hx)
  exact e1.trans (D.pullback_lof n p c).symm

theorem lifts_all (P0 : Pieces X) (n : ℤ) (c : (partCech (RigidCech.singleK F) P0).X n) :
    Lifts B a P0 n c := by
  change (partSys (RigidCech.singleK F) P0).Cochains n at c
  induction c using DirectSum.induction_on with
  | H_zero =>
    obtain ⟨Q, k1, k2⟩ : ∃ Q : Pieces X, P0 ≤ Q ∧ B.base ≤ Q :=
      ⟨Pieces.commonRefinement P0 B.base, Pieces.le_commonRefinement_left _ _,
        Pieces.le_commonRefinement_right _ _⟩
    refine ⟨Q, k1, k2, 0, ?_⟩
    rw [map_zero]
    exact (map_zero ((partStep (RigidCech.singleK F) k1).f n).hom).symm
  | H_basic p x =>
    rw [← DirectSum.lof_eq_of R]
    exact lifts_column B a P0 n p x
  | H_plus x y hx hy => exact lifts_add B a P0 n _ _ hx hy

/-! ### Elements of the colimit over partitions -/

theorem partColim_exists_rep (G : HA.KComplex R X) (n : ℤ) (y : (partColim G).X n) :
    ∃ (P : Pieces X) (x : (partCech G P).X n), (partIn G P).f n x = y := by
  exact Concrete.isColimit_exists_rep
    (partFunctor G ⋙ HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
    (isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
      (colimit.isColimit (partFunctor G))) y

theorem partColim_eq_zero (G : HA.KComplex R X) (n : ℤ) (P : Pieces X) (x : (partCech G P).X n)
    (hx : (partIn G P).f n x = 0) :
    ∃ (Q : Pieces X) (h : P ≤ Q), (partStep G h).f n x = 0 := by
  have hcol := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R)
    (ComplexShape.up ℤ) n) (colimit.isColimit (partFunctor G))
  have h0 := (map_zero ((partIn G P).f n).hom)
  obtain ⟨Q, f, g, e⟩ := (Concrete.isColimit_rep_eq_iff_exists
    (partFunctor G ⋙ HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
    hcol (i := P) (j := P) x (0 : (partCech G P).X n)).mp (hx.trans h0.symm)
  refine ⟨Q, leOfHom f, ?_⟩
  refine Eq.trans e ?_
  exact map_zero ((partStep G (leOfHom g)).f n).hom

theorem gamma_isQuasiIso : HA.isQuasiIso (gamma B a) := by
  haveI : IsDirected B.Refines (· ≤ ·) := ⟨B.directed.2⟩
  haveI : Nonempty B.Refines := B.directed.1
  refine isQuasiIso_aug (frameSystem B a) (gammaCocone B a) ?_ ?_
  · intro n y
    obtain ⟨P0, c, rfl⟩ := partColim_exists_rep (RigidCech.singleK F) n y
    obtain ⟨Q, h, hB, x, e⟩ := lifts_all B a P0 n c
    refine ⟨⟨Q, hB⟩, x, ?_⟩
    show (partIn (RigidCech.singleK F) P0).f n c =
      (partIn (RigidCech.singleK F) Q).f n ((partMap (singleMap a.inclusion) Q).f n x)
    rw [e]
    exact (congrArg (fun f => f.f n c) (partStep_in (RigidCech.singleK F) h)).symm
  · intro n P x hx
    have hx' : (partIn (RigidCech.singleK F) P.val).f n
        ((partMap (singleMap a.inclusion) P.val).f n x) = 0 := hx
    obtain ⟨Q, h, e⟩ := partColim_eq_zero (RigidCech.singleK F) n P.val _ hx'
    obtain ⟨T, hT⟩ := directed_of (· ≤ ·) P (⟨Q.commonRefinement B.base,
      Pieces.le_commonRefinement_right _ _⟩ : B.Refines)
    have hPT : P.val ≤ T.val := hT.1
    have hQT : Q ≤ T.val := (Pieces.le_commonRefinement_left _ _).trans hT.2
    refine ⟨T, hT.1, ?_⟩
    show (partStep (RigidCech.singleK a.Fpre) hPT).f n x = 0
    apply partMap_injective B a T.val n
    rw [map_zero, ← partMap_step_apply, ← partStep_step_apply _ _ Q _ h hQT, e]
    exact map_zero ((partStep (RigidCech.singleK F) hQT).f n).hom

end Partition

theorem proved : Statement := by
  intro R _ X _ _ _ F M S _
  exact gamma_isQuasiIso S.B S.frames

end ImplicitAtlas.Full.DR.CompactDual.Gamma
