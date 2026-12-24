import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Cech

/-!
# The first page

The term of page one at filtration degree `p` is the Čech cohomology of the module presheaf
`F^p`, and the first differential is induced by the internal differential.
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-! ## The complex concentrated in degree zero -/

def iota0 (A : ModuleCat.{0} R) (i : ℤ) :
    A →ₗ[R] ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).X i :=
  if h : i = 0 then (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).inv.hom
  else 0

def pi0 (A : ModuleCat.{0} R) (i : ℤ) :
    ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).X i →ₗ[R] A :=
  if h : i = 0 then (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i h).hom.hom
  else 0

theorem pi0_iota0 (A : ModuleCat.{0} R) {i : ℤ} (h : i = 0) (a : A) :
    pi0 A i (iota0 A i a) = a := by
  subst h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (0 : ℤ) A 0 rfl).inv_hom_id) a

theorem iota0_pi0 (A : ModuleCat.{0} R) {i : ℤ} (h : i = 0)
    (a : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).X i) :
    iota0 A i (pi0 A i a) = a := by
  subst h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (0 : ℤ) A 0 rfl).hom_inv_id) a

theorem iota0_ne (A : ModuleCat.{0} R) {i : ℤ} (h : i ≠ 0) (a : A) : iota0 A i a = 0 := by
  rw [iota0, dif_neg h]
  rfl

theorem single_sub (A : ModuleCat.{0} R) {i : ℤ} (h : i ≠ 0) :
    Subsingleton (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).X i) := by
  have hz : Limits.IsZero (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).X i) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (0 : ℤ) A i h
  have h0 : ∀ x : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).X i, x = 0 := by
    intro x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hz.eq_of_src (𝟙 _) 0)) x
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

theorem single_d0 (A : ModuleCat.{0} R) (i j : ℤ) :
    ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj A).d i j = 0 :=
  HomologicalComplex.single_obj_d (c := ComplexShape.up ℤ) (j := (0 : ℤ)) A i j

theorem single_map_iota0 {A B : ModuleCat.{0} R} (φ : A ⟶ B) (i : ℤ) (a : A) :
    (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map φ).f i).hom (iota0 A i a) =
      iota0 B i (φ.hom a) := by
  by_cases h : i = 0
  swap
  · rw [iota0_ne A h, iota0_ne B h, map_zero]
  subst h
  have h1 : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map φ).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) A).hom ≫ φ ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) B).inv :=
    HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) (0 : ℤ) φ
  rw [h1]
  have h2 := pi0_iota0 (R := R) A (i := 0) rfl a
  exact congrArg (fun t => iota0 B 0 (φ.hom t)) h2

/-! ## Changing degrees -/

def tr (K : CochainComplex (ModuleCat.{0} R) ℤ) (i j : ℤ) : K.X i →ₗ[R] K.X j :=
  if h : i = j then (K.XIsoOfEq h).hom.hom else 0

theorem tr_self (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (x : K.X i) : tr K i i x = x := by
  rw [tr, dif_pos rfl]
  rfl

theorem tr_ne (K : CochainComplex (ModuleCat.{0} R) ℤ) {i j : ℤ} (h : i ≠ j) (x : K.X i) :
    tr K i j x = 0 := by
  rw [tr, dif_neg h]
  rfl

theorem tr_tr (K : CochainComplex (ModuleCat.{0} R) ℤ) {i j : ℤ} (h : i = j) (x : K.X i) :
    tr K j i (tr K i j x) = x := by
  subst h
  rw [tr_self, tr_self]

theorem tr_nat {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (i j : ℤ) (x : K.X i) :
    (f.f j).hom (tr K i j x) = tr L i j ((f.f i).hom x) := by
  by_cases h : i = j
  · subst h
    rw [tr_self, tr_self]
  · rw [tr_ne K h, tr_ne L h, map_zero]

/-! ## The column of internal degree `p` -/

/-- The complex of K-presheaves given by the `p`-th column, in degree zero. -/
abbrev modC (F : KComplex R X) (p : ℤ) : KComplex R X := moduleKComplex (stupidColumn F p)

def upm (F : KComplex R X) (p i j : ℤ) (U : KSet X) : (F.obj U).X i →ₗ[R] ((modC F p).obj U).X j :=
  (iota0 ((stupidColumn F p).obj U) j).comp (tr (F.obj U) i p)

def dnm (F : KComplex R X) (p j i : ℤ) (U : KSet X) : ((modC F p).obj U).X j →ₗ[R] (F.obj U).X i :=
  (tr (F.obj U) p i).comp (pi0 ((stupidColumn F p).obj U) j)

theorem upm_rs (F : KComplex R X) (p i j : ℤ) (U V : KSet X) (h : V.1 ⊆ U.1) (w : (F.obj U).X i) :
    upm F p i j V (rs F U V h i w) = rs (modC F p) U V h j (upm F p i j U w) := by
  have h1 : rs (modC F p) U V h j (upm F p i j U w) =
      iota0 ((stupidColumn F p).obj V) j (rs F U V h p (tr (F.obj U) i p w)) :=
    single_map_iota0 (A := (stupidColumn F p).obj U) (B := (stupidColumn F p).obj V)
      ((F.res U V h).f p) j (tr (F.obj U) i p w)
  have h2 : rs F U V h p (tr (F.obj U) i p w) = tr (F.obj V) i p (rs F U V h i w) :=
    tr_nat (F.res U V h) i p w
  rw [h1, h2]
  rfl

theorem dnm_rs (F : KComplex R X) (p j i : ℤ) (U V : KSet X) (h : V.1 ⊆ U.1)
    (w : ((modC F p).obj U).X j) :
    dnm F p j i V (rs (modC F p) U V h j w) = rs F U V h i (dnm F p j i U w) := by
  by_cases hj : j = 0
  swap
  · have := single_sub ((stupidColumn F p).obj U) hj
    have h0 : w = 0 := this.elim w 0
    rw [h0, map_zero, map_zero, map_zero, map_zero]
  obtain ⟨a, rfl⟩ : ∃ a, iota0 ((stupidColumn F p).obj U) j a = w :=
    ⟨_, iota0_pi0 _ hj w⟩
  have h1 : rs (modC F p) U V h j (iota0 ((stupidColumn F p).obj U) j a) =
      iota0 ((stupidColumn F p).obj V) j (rs F U V h p a) :=
    single_map_iota0 (A := (stupidColumn F p).obj U) (B := (stupidColumn F p).obj V)
      ((F.res U V h).f p) j a
  rw [h1]
  show tr (F.obj V) p i (pi0 _ j (iota0 _ j _)) = rs F U V h i (tr (F.obj U) p i (pi0 _ j (iota0 _ j a)))
  rw [pi0_iota0 _ hj, pi0_iota0 _ hj]
  exact (tr_nat (F.res U V h) p i a).symm

/-- The coefficient map `F^p → F^{p+1}` at one compact set. -/
def coeffU (F : KComplex R X) (p j : ℤ) (U : KSet X) :
    ((modC F p).obj U).X j →ₗ[R] ((modC F (p + 1)).obj U).X j :=
  (((moduleKArrow (stupidDiff F p)).app U).f j).hom

theorem upm_d (F : KComplex R X) (p : ℤ) {i i' : ℤ} (h : i' = i + 1) (j : ℤ) (U : KSet X)
    (w : (F.obj U).X i) :
    upm F (p + 1) i' j U (((F.obj U).d i i').hom w) = coeffU F p j U (upm F p i j U w) := by
  subst h
  have h1 : coeffU F p j U (upm F p i j U w) =
      iota0 ((stupidColumn F (p + 1)).obj U) j
        (((F.obj U).d p (p + 1)).hom (tr (F.obj U) i p w)) :=
    single_map_iota0 (A := (stupidColumn F p).obj U) (B := (stupidColumn F (p + 1)).obj U)
      ((F.obj U).d p (p + 1)) j (tr (F.obj U) i p w)
  rw [h1]
  show iota0 _ j (tr (F.obj U) (i + 1) (p + 1) (((F.obj U).d i (i + 1)).hom w)) = _
  congr 1
  by_cases e : i = p
  · subst e
    rw [tr_self, tr_self]
  · rw [tr_ne _ e, map_zero, tr_ne _ (by omega : i + 1 ≠ p + 1)]

variable [CompactSpace X] [T2Space X] {n m : ℕ} (C : CompactCover X n) (F : KComplex R X) (p : ℤ)

theorem castL_zero_iff (G : KComplex R X) (c : ℕ) {i j : ℤ} (e : i = j) (x : CechColumn C G c i) :
    castL C G c e x = 0 ↔ x = 0 := by
  subst e
  rfl

theorem natmap_castL_up (c : ℕ) {i i' j j' : ℤ} (e1 : i = i') (e2 : j = j')
    (h : CechColumn C F c i) :
    natmap C F (modC F p) c i' j' (upm F p i' j') (castL C F c e1 h) =
      castL C (modC F p) c e2 (natmap C F (modC F p) c i j (upm F p i j) h) := by
  subst e1 e2
  rfl

theorem natmap_castL_dn (c : ℕ) {i i' j j' : ℤ} (e1 : i = i') (e2 : j = j')
    (h : CechColumn C (modC F p) c i) :
    natmap C (modC F p) F c i' j' (dnm F p i' j') (castL C (modC F p) c e1 h) =
      castL C F c e2 (natmap C (modC F p) F c i j (dnm F p i j) h) := by
  subst e1 e2
  rfl

/-- The part of internal degree `p` of a total cochain, as a cochain of the column. -/
def yOf (a b : ℤ) : CechGraded C F a →ₗ[R] CechGraded C (modC F p) b :=
  LinearMap.pi fun c =>
    (natmap C F (modC F p) c (a - (c : ℤ)) (b - (c : ℤ)) (upm F p _ _)).comp
      (LinearMap.proj (R := R) (φ := fun c : ℕ => CechColumn C F c (a - (c : ℤ))) c)

/-- A cochain of the column, as a total cochain. -/
def dnOf (b a : ℤ) : CechGraded C (modC F p) b →ₗ[R] CechGraded C F a :=
  LinearMap.pi fun c =>
    (natmap C (modC F p) F c (b - (c : ℤ)) (a - (c : ℤ)) (dnm F p _ _)).comp
      (LinearMap.proj (R := R) (φ := fun c : ℕ => CechColumn C (modC F p) c (b - (c : ℤ))) c)

theorem yOf_apply (a b : ℤ) (z : CechGraded C F a) (c : ℕ) :
    yOf C F p a b z c = natmap C F (modC F p) c (a - (c : ℤ)) (b - (c : ℤ)) (upm F p _ _) (z c) :=
  rfl

theorem dnOf_apply (b a : ℤ) (w : CechGraded C (modC F p) b) (c : ℕ) :
    dnOf C F p b a w c =
      natmap C (modC F p) F c (b - (c : ℤ)) (a - (c : ℤ)) (dnm F p _ _) (w c) := rfl

theorem yOf_ne_zero (a b : ℤ) (z : CechGraded C F a) (c : ℕ) (h : b - (c : ℤ) ≠ 0) :
    yOf C F p a b z c = 0 := by
  funext T
  exact iota0_ne _ h _

theorem yOf_of_zero (a b : ℤ) (z : CechGraded C F a) (c : ℕ) (h : z c = 0) :
    yOf C F p a b z c = 0 := by
  rw [yOf_apply, h, map_zero]

theorem dnOf_ne (b a : ℤ) (w : CechGraded C (modC F p) b) (c : ℕ) (h : a - (c : ℤ) ≠ p) :
    dnOf C F p b a w c = 0 := by
  funext T
  exact tr_ne _ h.symm _

theorem col_sub (c : ℕ) {j : ℤ} (h : j ≠ 0) (w : CechColumn C (modC F p) c j) : w = 0 := by
  funext T
  have := single_sub ((stupidColumn F p).obj (C.overlap T.1)) h
  exact this.elim _ _

theorem yOf_dnOf {a b : ℤ} (h : a = p + b) (w : CechGraded C (modC F p) b) :
    yOf C F p a b (dnOf C F p b a w) = w := by
  funext c
  by_cases e : b - (c : ℤ) = 0
  swap
  · rw [yOf_ne_zero C F p _ _ _ _ e, col_sub C F p c e (w c)]
  funext T
  show iota0 _ _ (tr _ _ p (tr _ p _ (pi0 _ _ (w c T)))) = w c T
  rw [tr_tr _ (by omega : p = a - (c : ℤ))]
  exact iota0_pi0 _ e _

theorem dnOf_yOf {a b : ℤ} (z : CechGraded C F a) (c : ℕ) (e : b - (c : ℤ) = 0)
    (h : a - (c : ℤ) = p) : dnOf C F p b a (yOf C F p a b z) c = z c := by
  funext T
  show tr _ p _ (pi0 _ _ (iota0 _ _ (tr _ _ p (z c T)))) = z c T
  rw [pi0_iota0 _ e]
  exact tr_tr _ h _

theorem dcol_modC (c : ℕ) (i j : ℤ) (x : CechColumn C (modC F p) c i) :
    dcol C (modC F p) c i j x = 0 := by
  funext T
  show (((modC F p).obj (C.overlap T.1)).d i j).hom (x T) = 0
  have : ((modC F p).obj (C.overlap T.1)).d i j = 0 := single_d0 _ i j
  rw [this]
  rfl

theorem cechD_modC_zero (b : ℤ) (y : CechGraded C (modC F p) b) :
    cechD C (modC F p) b y 0 = 0 := by
  rw [cechD_zero', dcol_modC]

theorem cechD_modC_succ (b : ℤ) (y : CechGraded C (modC F p) b) (c : ℕ) :
    cechD C (modC F p) b y (c + 1) =
      castL C (modC F p) (c + 1) (show b - (c : ℤ) = b + 1 - ((c + 1 : ℕ) : ℤ) by omega)
        (cechHorizontal C (modC F p) c (b - (c : ℤ)) (y c)) := by
  rw [cechD_succ', dcol_modC, smul_zero, add_zero]

theorem horiz_yOf (a b : ℤ) (z : CechGraded C F a) (c : ℕ) :
    cechHorizontal C (modC F p) c (b - (c : ℤ)) (yOf C F p a b z c) =
      natmap C F (modC F p) (c + 1) (a - (c : ℤ)) (b - (c : ℤ)) (upm F p _ _)
        (cechHorizontal C F c (a - (c : ℤ)) (z c)) :=
  horiz_natmap C F (modC F p) c _ _ _ (fun U V h w => upm_rs F p _ _ U V h w) (z c)

theorem horiz_dnOf (b a : ℤ) (w : CechGraded C (modC F p) b) (c : ℕ) :
    cechHorizontal C F c (a - (c : ℤ)) (dnOf C F p b a w c) =
      natmap C (modC F p) F (c + 1) (b - (c : ℤ)) (a - (c : ℤ)) (dnm F p _ _)
        (cechHorizontal C (modC F p) c (b - (c : ℤ)) (w c)) :=
  horiz_natmap C (modC F p) F c _ _ _ (fun U V h v => dnm_rs F p _ _ U V h v) (w c)

/-- The differential of the column, on the part of internal degree `p`. -/
theorem yOf_d (j b : ℤ) (h : j = p + b) (v : CechGraded C F j) (hv : v ∈ cfil C F p j) :
    yOf C F p (j + 1) (b + 1) (cechD C F j v) = cechD C (modC F p) b (yOf C F p j b v) := by
  funext c
  cases c with
  | zero =>
    rw [cechD_modC_zero]
    by_cases e : b + 1 - ((0 : ℕ) : ℤ) = 0
    · refine yOf_of_zero C F p _ _ _ 0 ?_
      rw [cechD_zero', hv 0 (by omega), map_zero]
    · exact yOf_ne_zero C F p _ _ _ 0 e
  | succ d =>
    rw [cechD_modC_succ, horiz_yOf]
    by_cases e : b - (d : ℤ) = 0
    swap
    · rw [yOf_ne_zero C F p _ _ _ _ (by omega : b + 1 - ((d + 1 : ℕ) : ℤ) ≠ 0)]
      symm
      rw [castL_zero_iff]
      refine col_sub C F p _ e _
    · have h0 : v (d + 1) = 0 := hv (d + 1) (by omega)
      rw [yOf_apply, cechD_succ', h0, map_zero, smul_zero, add_zero]
      exact natmap_castL_up C F p (d + 1) _ _ _

def sg (a : ℤ) : R := ((Int.negOnePow a : ℤ) : R)

theorem sg_add (a b : ℤ) : (sg (a + b) : R) = sg a * sg b := by
  simp [sg, Int.negOnePow_add]

theorem sg_sq (a : ℤ) : (sg a : R) * sg a = 1 := by
  rw [sg, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem sg_natCast (k : ℕ) : (sg (k : ℤ) : R) = (-1) ^ k := by
  have : Int.negOnePow (k : ℤ) = (-1) ^ k := by
    rw [Int.negOnePow, zpow_natCast]
  rw [sg, this]
  simp

theorem sg_smul_sg {M : Type*} [AddCommGroup M] [Module R M] (a : ℤ) (x : M) :
    (sg a : R) • (sg a : R) • x = x := by
  rw [smul_smul, sg_sq, one_smul]

theorem mem_Z_zero (s j : ℤ) (x : (coverFC C F).K.X j) :
    x ∈ (coverFC C F).Z (1 - 1) s j ↔ x ∈ (coverFC C F).Fil s j := by
  rw [FC.mem_Z]
  refine ⟨fun h => h.1, fun h => ⟨h, fun b => ?_⟩⟩
  rw [show s + (1 - 1) = s by ring]
  exact (coverFC C F).dd_mem _ _ _ _ h

/-- The components of a page-one cycle. -/
theorem Z1_data (q a : ℤ) (ha : a = p + q) (z : CechGraded C F a)
    (hz : z ∈ (coverFC C F).Z 1 p a) :
    (∀ c : ℕ, a - (c : ℤ) < p → z c = 0) ∧
      ∀ c : ℕ, cechHorizontal C (modC F p) c (q - (c : ℤ)) (yOf C F p a q z c) = 0 := by
  rw [FC.mem_Z] at hz
  obtain ⟨hF, hd⟩ := hz
  refine ⟨hF, fun c => ?_⟩
  by_cases e : q - (c : ℤ) = 0
  swap
  · rw [yOf_ne_zero C F p _ _ _ _ e, map_zero]
  have h1 : cechD C F a z (c + 1) = 0 := by
    have h2 := hd (a + 1)
    rw [coverFC_dd] at h2
    exact h2 (c + 1) (by omega)
  have h0 : z (c + 1) = 0 := hF (c + 1) (by omega)
  rw [cechD_succ', h0, map_zero, smul_zero, add_zero, castL_zero_iff] at h1
  rw [horiz_yOf, h1, map_zero]

theorem yOf_mem_Cyc (q a : ℤ) (ha : a = p + q) (z : CechGraded C F a)
    (hz : z ∈ (coverFC C F).Z 1 p a) :
    yOf C F p a q z ∈ (coverFC C (modC F p)).Cyc q := by
  rw [FC.mem_Cyc]
  intro b
  by_cases e : q + 1 = b
  swap
  · exact (coverFC C (modC F p)).dd_shape _ _ e _
  subst e
  rw [coverFC_dd]
  funext c
  cases c with
  | zero => exact cechD_modC_zero C F p q _
  | succ c =>
    rw [cechD_modC_succ, (Z1_data C F p q a ha z hz).2 c, map_zero]
    rfl

/-- The part of internal degree `p` of a page-one cycle, with its sign. -/
def Phi0 (q a : ℤ) (ha : a = p + q) :
    (coverFC C F).Z 1 p a →ₗ[R] (coverFC C (modC F p)).Cyc q where
  toFun z := ⟨(sg (p * q) : R) • yOf C F p a q (z.1 : CechGraded C F a),
    Submodule.smul_mem _ _ (yOf_mem_Cyc C F p q a ha _ z.2)⟩
  map_add' x y := by
    apply Subtype.ext
    have h : (sg (p * q) : R) • yOf C F p a q ((x.1 : CechGraded C F a) + (y.1 : CechGraded C F a)) =
        (sg (p * q) : R) • yOf C F p a q (x.1 : CechGraded C F a) +
          (sg (p * q) : R) • yOf C F p a q (y.1 : CechGraded C F a) := by
      rw [map_add, smul_add]
    exact h
  map_smul' r x := by
    apply Subtype.ext
    have h : (sg (p * q) : R) • yOf C F p a q (r • (x.1 : CechGraded C F a)) =
        r • (sg (p * q) : R) • yOf C F p a q (x.1 : CechGraded C F a) := by
      rw [map_smul, smul_comm]
    exact h

/-- The map from page-one cycles to the cohomology of the column. -/
def Phi (q a : ℤ) (ha : a = p + q) :
    (coverFC C F).Z 1 p a →ₗ[R] (coverFC C (modC F p)).K.homology q :=
  ((coverFC C (modC F p)).cls q).comp (Phi0 C F p q a ha)

theorem Phi_apply (q a : ℤ) (ha : a = p + q) (z : (coverFC C F).Z 1 p a) :
    Phi C F p q a ha z = (coverFC C (modC F p)).cls q (Phi0 C F p q a ha z) := rfl

theorem Phi_surjective (q a : ℤ) (ha : a = p + q) : Function.Surjective (Phi C F p q a ha) := by
  intro h
  obtain ⟨w, rfl⟩ := (coverFC C (modC F p)).cls_surjective q h
  let v : CechGraded C (modC F p) q := w.1
  have hw : cechD C (modC F p) q v = 0 := by
    have := (coverFC C (modC F p)).mem_Cyc.1 w.2 (q + 1)
    rwa [coverFC_dd] at this
  have hh : ∀ c : ℕ, cechHorizontal C (modC F p) c (q - (c : ℤ)) (v c) = 0 := by
    intro c
    have := congrFun hw (c + 1)
    rw [cechD_modC_succ] at this
    exact (castL_zero_iff C _ _ _ _).1 this
  let z : CechGraded C F a := (sg (p * q) : R) • dnOf C F p q a v
  have hzF : ∀ c : ℕ, a - (c : ℤ) ≠ p → z c = 0 := by
    intro c hc
    show (sg (p * q) : R) • dnOf C F p q a v c = 0
    rw [dnOf_ne C F p _ _ _ _ hc, smul_zero]
  have hzZ : z ∈ (coverFC C F).Z 1 p a := by
    rw [FC.mem_Z]
    refine ⟨fun c hc => hzF c (by omega), fun b => ?_⟩
    by_cases e : a + 1 = b
    swap
    · rw [(coverFC C F).dd_shape _ _ e]
      exact zero_mem _
    subst e
    rw [coverFC_dd]
    intro c hc
    cases c with
    | zero =>
      rw [cechD_zero', hzF 0 (by omega), map_zero]
    | succ c =>
      have h0 : z (c + 1) = 0 := hzF (c + 1) (by omega)
      rw [cechD_succ', h0, map_zero, smul_zero, add_zero, castL_zero_iff]
      by_cases e : a - (c : ℤ) = p
      swap
      · rw [hzF c e, map_zero]
      show cechHorizontal C F c (a - (c : ℤ)) ((sg (p * q) : R) • dnOf C F p q a v c) = 0
      rw [map_smul, horiz_dnOf, hh c, map_zero, smul_zero]
  refine ⟨⟨z, hzZ⟩, ?_⟩
  rw [Phi_apply]
  refine congrArg ((coverFC C (modC F p)).cls q) (Subtype.ext ?_)
  show (sg (p * q) : R) • yOf C F p a q ((sg (p * q) : R) • dnOf C F p q a v) = v
  rw [map_smul, sg_smul_sg, yOf_dnOf C F p ha]

theorem Phi_eq_zero (q a : ℤ) (ha : a = p + q) (z : (coverFC C F).Z 1 p a) :
    Phi C F p q a ha z = 0 ↔ (z : (coverFC C F).K.X a) ∈ (coverFC C F).B 1 p a := by
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  have hj : j = p + b := by omega
  have hz := Z1_data C F p (b + 1) (j + 1) ha z.1 z.2
  rw [Phi_apply, (coverFC C (modC F p)).cls_eq_zero, FC.mem_B, show b + 1 - 1 = b by ring]
  constructor
  · rintro ⟨u, hu⟩
    let u' : CechGraded C (modC F p) b := u
    have hu' : cechD C (modC F p) b u' =
        (sg (p * (b + 1)) : R) • yOf C F p (j + 1) (b + 1) (z.1 : CechGraded C F (j + 1)) := by
      rw [coverFC_dd] at hu
      exact hu
    let v : CechGraded C F j := (sg (p * (b + 1)) : R) • dnOf C F p b j u'
    have hvF : ∀ c : ℕ, j - (c : ℤ) ≠ p → v c = 0 := by
      intro c hc
      show (sg (p * (b + 1)) : R) • dnOf C F p b j u' c = 0
      rw [dnOf_ne C F p _ _ _ _ hc, smul_zero]
    have hv : v ∈ cfil C F p j := fun c hc => hvF c (by omega)
    let z' : CechGraded C F (j + 1) := z.1
    let w : CechGraded C F (j + 1) := z' - cechD C F j v
    have hw : w ∈ cfil C F (p + 1) (j + 1) := by
      intro c hc
      show (z.1 : CechGraded C F (j + 1)) c - cechD C F j v c = 0
      rw [sub_eq_zero]
      by_cases e : j + 1 - (c : ℤ) = p
      swap
      · rw [hz.1 c (by omega)]
        symm
        cases c with
        | zero => rw [cechD_zero', hvF 0 (by omega), map_zero]
        | succ c =>
          rw [cechD_succ', hvF c (by omega), hvF (c + 1) (by omega)]
          simp
      cases c with
      | zero =>
        have h1 := congrFun hu' 0
        rw [cechD_modC_zero] at h1
        have h2 : yOf C F p (j + 1) (b + 1) (z.1 : CechGraded C F (j + 1)) 0 = 0 := by
          have := congrArg (fun t => (sg (p * (b + 1)) : R) • t) h1.symm
          simpa only [Pi.smul_apply, sg_smul_sg, smul_zero] using this
        have h3 := dnOf_yOf C F p (b := b + 1) (z.1 : CechGraded C F (j + 1)) 0 (by omega) e
        rw [cechD_zero', hvF 0 (by omega), map_zero, ← h3, dnOf_apply, h2, map_zero]
      | succ c =>
        rw [cechD_succ', hvF (c + 1) (by omega), map_zero, smul_zero, add_zero]
        have h1 := congrFun hu' (c + 1)
        rw [cechD_modC_succ] at h1
        have h3 := dnOf_yOf C F p (b := b + 1) (z.1 : CechGraded C F (j + 1)) (c + 1) (by omega) e
        have h4 := congrArg (natmap C (modC F p) F (c + 1) (b + 1 - ((c + 1 : ℕ) : ℤ))
          (j + 1 - ((c + 1 : ℕ) : ℤ)) (dnm F p _ _)) h1
        rw [natmap_castL_dn C F p (c + 1) _
          (show j - (c : ℤ) = j + 1 - ((c + 1 : ℕ) : ℤ) by omega), Pi.smul_apply, map_smul,
          ← dnOf_apply, h3] at h4
        show (z.1 : CechGraded C F (j + 1)) (c + 1) =
          castL C F (c + 1) _ (cechHorizontal C F c (j - (c : ℤ))
            ((sg (p * (b + 1)) : R) • dnOf C F p b j u' c))
        rw [map_smul, horiz_dnOf, map_smul, h4, sg_smul_sg]
    refine ⟨w, (mem_Z_zero C F _ _ _).2 hw, j, rfl, v, (mem_Z_zero C F _ _ _).2 ?_, ?_⟩
    · rw [show p - 1 + 1 = p by ring]
      exact hv
    · rw [coverFC_dd]
      show (z.1 : CechGraded C F (j + 1)) = w + cechD C F j v
      exact (sub_add_cancel _ _).symm
  · rintro ⟨w, hw, j', hj', v, hv, hzv⟩
    obtain rfl : j' = j := by omega
    rw [mem_Z_zero] at hw hv
    rw [show p - 1 + 1 = p by ring] at hv
    rw [coverFC_dd] at hzv
    let w' : CechGraded C F (j' + 1) := w
    let v' : CechGraded C F j' := v
    have hw' : w' ∈ cfil C F (p + 1) (j' + 1) := hw
    have hv' : v' ∈ cfil C F p j' := hv
    have hzv' : (z.1 : CechGraded C F (j' + 1)) = w' + cechD C F j' v' := hzv
    have h0 : yOf C F p (j' + 1) (b + 1) w' = 0 := by
      funext c
      by_cases e : b + 1 - (c : ℤ) = 0
      · exact yOf_of_zero C F p _ _ _ c (hw' c (by omega))
      · exact yOf_ne_zero C F p _ _ _ c e
    let u : CechGraded C (modC F p) b := (sg (p * (b + 1)) : R) • yOf C F p j' b v'
    refine ⟨u, ?_⟩
    rw [coverFC_dd]
    show cechD C (modC F p) b u =
      (sg (p * (b + 1)) : R) • yOf C F p (j' + 1) (b + 1) (z.1 : CechGraded C F (j' + 1))
    simp only [u, map_smul]
    rw [hzv', map_add, h0, zero_add, yOf_d C F p j' b hj v' hv']

/-- The page-one term is the cohomology of the column. -/
def phiE (q a : ℤ) (ha : a = p + q) :
    (coverFC C F).Ek 1 p a ≃ₗ[R] (coverFC C (modC F p)).K.homology q :=
  (Submodule.quotEquivOfEq _ (LinearMap.ker (Phi C F p q a ha)) (by
    ext z
    exact (Phi_eq_zero C F p q a ha z).symm)).trans
    ((Phi C F p q a ha).quotKerEquivOfSurjective (Phi_surjective C F p q a ha))

theorem phiE_cl (q a : ℤ) (ha : a = p + q) (z : (coverFC C F).Z 1 p a) :
    phiE C F p q a ha ((coverFC C F).cl 1 p a z) = Phi C F p q a ha z := rfl

theorem phiE_refine (D : CompactCover X m) (f : Fin m → Fin n) (hf : C.Refines D f) (q a : ℤ)
    (ha : a = p + q) (e : (coverFC C F).Ek 1 p a) :
    (HomologicalComplex.homologyMap (cechRefine C D f hf (modC F p)) q).hom (phiE C F p q a ha e) =
      phiE D F p q a ha ((refMor C D f hf F).mapE 1 p a e) := by
  obtain ⟨z, rfl⟩ := (coverFC C F).cl_surjective 1 p a e
  rw [FC.Mor.mapE_cl, phiE_cl, phiE_cl, Phi_apply, Phi_apply]
  refine ((refMor C D f hf (modC F p)).homologyMap_cls q _).trans ?_
  refine congrArg ((coverFC D (modC F p)).cls q) (Subtype.ext ?_)
  show (cechRefine C D f hf (modC F p)).f q
      ((sg (p * q) : R) • yOf C F p a q (z.1 : CechGraded C F a)) =
    (sg (p * q) : R) • yOf D F p a q ((refMor C D f hf F).app a z.1)
  refine (map_smul ((refMor C D f hf (modC F p)).app q) _ _).trans (congrArg _ ?_)
  funext c
  exact refine_natmap C D f hf F (modC F p) c _ _ _ (fun U V h w => upm_rs F p _ _ U V h w) _

/-- The coefficient map between columns as a filtered chain map. -/
def coeffMor : FC.Mor (coverFC C (modC F p)) (coverFC C (modC F (p + 1))) where
  f := cechCoeffMap C (moduleKArrow (stupidDiff F p))
  fil s q x hx c hc := by
    funext T
    have h0 : (x : CechGraded C (modC F p) q) c T = 0 := by rw [hx c hc]; rfl
    show coeffU F p (q - (c : ℤ)) (C.overlap T.1) ((x : CechGraded C (modC F p) q) c T) = 0
    rw [h0, map_zero]

theorem coeffMor_app (q : ℤ) (x : CechGraded C (modC F p) q) (c : ℕ) :
    ((coeffMor C F p).app q x : CechGraded C (modC F (p + 1)) q) c =
      natmap C (modC F p) (modC F (p + 1)) c (q - (c : ℤ)) (q - (c : ℤ)) (coeffU F p _) (x c) := rfl

/-- The coefficient map on total cochains. -/
def coeffG (q : ℤ) : CechGraded C (modC F p) q →ₗ[R] CechGraded C (modC F (p + 1)) q :=
  (coeffMor C F p).app q

theorem yOf_coeff (a b : ℤ) (ha : a = p + (b + 1)) (z : CechGraded C F a)
    (hz : ∀ c : ℕ, a - (c : ℤ) < p → z c = 0) :
    yOf C F (p + 1) (a + 1) (b + 1) (cechD C F a z) =
      cechD C (modC F (p + 1)) b (yOf C F (p + 1) a b z) +
        (sg (b + 1) : R) • coeffG C F p (b + 1) (yOf C F p a (b + 1) z) := by
  funext c
  show yOf C F (p + 1) (a + 1) (b + 1) (cechD C F a z) c =
    cechD C (modC F (p + 1)) b (yOf C F (p + 1) a b z) c +
      (sg (b + 1) : R) • natmap C (modC F p) (modC F (p + 1)) c (b + 1 - (c : ℤ))
        (b + 1 - (c : ℤ)) (coeffU F p _) (yOf C F p a (b + 1) z c)
  have key : ∀ (c : ℕ),
      (natmap C F (modC F (p + 1)) c (a + 1 - (c : ℤ)) (b + 1 - (c : ℤ)) (upm F (p + 1) _ _))
          (dcol C F c (a - (c : ℤ)) (a + 1 - (c : ℤ)) (z c)) =
        natmap C (modC F p) (modC F (p + 1)) c (b + 1 - (c : ℤ)) (b + 1 - (c : ℤ))
          (coeffU F p _) (yOf C F p a (b + 1) z c) := by
    intro c
    funext T
    exact upm_d F p (by omega) _ _ _
  have hsg : ∀ c : ℕ, b + 1 - (c : ℤ) = 0 → (sg (b + 1) : R) = (-1) ^ c := by
    intro c hc
    rw [show b + 1 = (c : ℤ) by omega, sg_natCast]
  have hzero : ∀ c : ℕ, b + 1 - (c : ℤ) ≠ 0 →
      natmap C (modC F p) (modC F (p + 1)) c (b + 1 - (c : ℤ)) (b + 1 - (c : ℤ))
        (coeffU F p _) (yOf C F p a (b + 1) z c) = 0 := by
    intro c hc
    rw [yOf_ne_zero C F p _ _ _ _ hc, map_zero]
  cases c with
  | zero =>
    rw [cechD_modC_zero, zero_add, yOf_apply, cechD_zero']
    refine (key 0).trans ?_
    by_cases e : b + 1 - ((0 : ℕ) : ℤ) = 0
    · rw [hsg 0 e, pow_zero, one_smul]
    · rw [hzero 0 e, smul_zero]
  | succ d =>
    rw [cechD_modC_succ, horiz_yOf, yOf_apply, cechD_succ', map_add, map_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact natmap_castL_up C F (p + 1) (d + 1) _ _ _
    · rw [key (d + 1)]
      by_cases e : b + 1 - ((d + 1 : ℕ) : ℤ) = 0
      · rw [hsg (d + 1) e]
      · rw [hzero (d + 1) e, smul_zero, smul_zero]

/-- The first differential is induced by the coefficient map. -/
theorem phiE_d (q a a' : ℤ) (ha : a = p + q) (ha' : a' = p + 1 + q) (e : (coverFC C F).Ek 1 p a)
    (hs : p + 1 = p + 1) (hm : a' = a + 1) :
    phiE C F (p + 1) q a' ha' ((coverFC C F).dE 1 p a (p + 1) a' hs hm e) =
      (HomologicalComplex.homologyMap (cechCoeffMap C (moduleKArrow (stupidDiff F p))) q).hom
        (phiE C F p q a ha e) := by
  obtain ⟨z, rfl⟩ := (coverFC C F).cl_surjective 1 p a e
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  subst hm
  rw [FC.dE_cl, phiE_cl, phiE_cl, Phi_apply, Phi_apply]
  refine Eq.trans ?_ ((coeffMor C F p).homologyMap_cls (b + 1) _).symm
  have hz := (Z1_data C F p (b + 1) a ha z.1 z.2).1
  have h := yOf_coeff C F p a b ha z.1 hz
  have hs' : (sg ((p + 1) * (b + 1)) : R) * sg (b + 1) = sg (p * (b + 1)) := by
    rw [show (p + 1) * (b + 1) = p * (b + 1) + (b + 1) by ring, sg_add, mul_assoc, sg_sq, mul_one]
  refine (coverFC C (modC F (p + 1))).cls_eq_of (b + 1) b rfl _ _
    ((sg ((p + 1) * (b + 1)) : R) • yOf C F (p + 1) a b z.1) ?_
  rw [coverFC_dd]
  show cechD C (modC F (p + 1)) b ((sg ((p + 1) * (b + 1)) : R) • yOf C F (p + 1) a b z.1) =
    (sg ((p + 1) * (b + 1)) : R) • yOf C F (p + 1) (a + 1) (b + 1)
        (((coverFC C F).dd a (a + 1)) z.1) -
      coeffG C F p (b + 1) ((sg (p * (b + 1)) : R) • yOf C F p a (b + 1) z.1)
  rw [coverFC_dd, h, map_smul, map_smul, smul_add, smul_smul, hs', add_sub_cancel_right]

end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end
