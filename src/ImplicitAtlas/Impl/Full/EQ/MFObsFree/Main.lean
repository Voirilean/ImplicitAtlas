import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness.Basic

/-! Degreewise freeness of the MF-chain obstruction models (Pardon v6, §8.7.3).

The relative augmented chains modulo the chains missing the origin are free on the pairs
(generator whose image contains the origin, orientation of its member up to sign).  The group
permutes this basis without signs, so the twisted fixed chains are free by the signed
permutation lemma already used for singular chains. -/
open CategoryTheory
open scoped TensorProduct DirectSum
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Full.EQ.MFObsFree

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Orientation modules of the members of an MF-set have no torsion -/

/-- A member of an MF-set has a ball chart. -/
theorem ballChart_nonempty {M : PLCellsData} (hM : M.IsPLCells) :
    Nonempty (BallChart M.carrier) := by
  obtain ⟨_, _, _, htop, h⟩ := hM
  obtain ⟨hconn, _, hman, _⟩ := h M.top
  have hface : M.emb '' M.closedFace M.top = M.carrier := by
    have e : M.closedFace M.top = Set.univ := Set.eq_univ_of_forall fun x => htop (M.strat x)
    exact (congrArg (fun T => M.emb '' T) e).trans Set.image_univ
  rw [hface] at hconn hman
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨B, hBA, hBn, hB⟩ := hman.2 x hx
  obtain ⟨e⟩ := hB.2
  exact ⟨⟨M.dim M.top, B, hBA, hB, ⟨x, hx, hBn⟩, e⟩⟩

/-- An orientation of a member of an MF-set differs from its opposite. -/
theorem orientation_ne_neg {M : PLCellsData} (hM : M.IsPLCells) (o : Orientation M.carrier) :
    o ≠ -o := by
  intro h
  obtain ⟨c⟩ := ballChart_nonempty hM
  have h' : o.sign c = -(o.sign c) := congrArg (fun w : Orientation M.carrier => w.sign c) h
  rcases Int.units_eq_one_or (o.sign c) with e | e <;> rw [e] at h' <;>
    exact absurd h' (by decide)

section Orient

variable {N : ℕ} {A : Set (Euc N)}

theorem orientation_neg_neg (o : Orientation A) : -(-o) = o := by
  have ext : ∀ a b : Orientation A, a.sign = b.sign → a = b := by
    rintro ⟨a, _⟩ ⟨b, _⟩ (rfl : a = b)
    rfl
  exact ext _ _ (funext fun c => neg_neg (o.sign c))

/-- Orientations up to sign. -/
def orSetoid (A : Set (Euc N)) : Setoid (Orientation A) where
  r o o' := o' = o ∨ o' = -o
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        intro x y h
        rcases h with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, orientation_neg_neg])
      trans := by
        intro x y z h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · exact Or.inl (h'.trans h)
        · exact Or.inr (by rw [h', h])
        · exact Or.inr (by rw [h', h])
        · exact Or.inl (by rw [h', h, orientation_neg_neg]) }

abbrev OrClass (A : Set (Euc N)) : Type := Quotient (orSetoid A)

def orClass (o : Orientation A) : OrClass A := Quotient.mk (orSetoid A) o

theorem orClass_neg (o : Orientation A) : orClass (-o) = orClass o :=
  Quotient.sound (show o = -o ∨ o = -(-o) from Or.inr (orientation_neg_neg o).symm)

theorem orClass_out_class (c : OrClass A) : orClass c.out = c := Quotient.out_eq c

theorem orClass_out (o : Orientation A) : (orClass o).out = o ∨ (orClass o).out = -o := by
  have h : o = (orClass o).out ∨ o = -(orClass o).out :=
    Quotient.exact (orClass_out_class (orClass o))
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ((orientation_neg_neg _).symm.trans (congrArg (fun w => -w) h).symm)

/-- The sign of an orientation relative to the chosen representative of its class. -/
def orSign (o : Orientation A) : ℤ := if (orClass o).out = o then 1 else -1

theorem orSign_out (c : OrClass A) : orSign c.out = 1 := by
  unfold orSign
  exact if_pos (congrArg (fun q : OrClass A => q.out) (orClass_out_class c))

theorem orSign_neg (h : ∀ o : Orientation A, o ≠ -o) (o : Orientation A) :
    orSign (-o) = -orSign o := by
  unfold orSign
  rw [orClass_neg]
  rcases orClass_out o with e | e
  · simp [e, h o]
  · simp [e, Ne.symm (h o)]

theorem orGen_neg (o : Orientation A) : OrMod.gen (-o) = -OrMod.gen o := by
  rw [eq_neg_iff_add_eq_zero, add_comm]
  unfold OrMod.gen
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨o, rfl⟩

theorem orGen_sign (o : Orientation A) :
    orSign o • OrMod.gen (orClass o).out = OrMod.gen o := by
  unfold orSign
  split_ifs with h
  · rw [one_smul, h]
  · rcases orClass_out o with e | e
    · exact absurd e h
    · rw [neg_smul, one_smul, e, orGen_neg, neg_neg]

/-- Coordinates of an oriented chain in the basis of classes. -/
def orCoord (h : ∀ o : Orientation A, o ≠ -o) : OrMod A →ₗ[ℤ] (OrClass A →₀ ℤ) :=
  (orRel A).liftQ
    (Finsupp.linearCombination ℤ fun o : Orientation A => Finsupp.single (orClass o) (orSign o))
    (by
      rw [orRel, Submodule.span_le]
      rintro _ ⟨o, rfl⟩
      simp [orClass_neg, orSign_neg h])

theorem orCoord_gen (h : ∀ o : Orientation A, o ≠ -o) (o : Orientation A) :
    orCoord h (OrMod.gen o) = Finsupp.single (orClass o) (orSign o) := by
  change Finsupp.linearCombination ℤ
    (fun o : Orientation A => Finsupp.single (orClass o) (orSign o)) (Finsupp.single o 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

end Orient

/-! ## A basis of the relative augmented chains -/

section Model

variable {I Jdx ι : Type} [DecidableEq ι] {Y : MFSet I} {L : GA.Labels.{0, 0} ι} {U : Finset ι}

abbrev Gen (Y : MFSet I) (Jdx : Type) (L : GA.Labels.{0, 0} ι) (U : Finset ι) (n : ℕ) : Type :=
  AugmentedGenN Y Jdx (GA.E L U) n

abbrev Chains (Y : MFSet I) (Jdx : Type) (L : GA.Labels.{0, 0} ι) (U : Finset ι) (n : ℕ) : Type :=
  augmentedChain Y Jdx (GA.E L U) n

abbrev Supported (Y : MFSet I) (Jdx : Type) (L : GA.Labels.{0, 0} ι) (U : Finset ι) (n : ℕ) :
    Submodule ℤ (Chains Y Jdx L U n) :=
  mfPairSupported Y Jdx ({0}ᶜ : Set (GA.E L U)) n

abbrev lofGen {n : ℕ} (x : Gen Y Jdx L U n) :
    AugmentedOr Y Jdx (GA.E L U) x.1 →ₗ[ℤ] Chains Y Jdx L U n :=
  DirectSum.lof ℤ (Gen Y Jdx L U n) (fun z => AugmentedOr Y Jdx (GA.E L U) z.1) x

/-- Postcomposition of a generator. -/
def move (f : C(GA.E L U, GA.E L U)) {n : ℕ} (x : Gen Y Jdx L U n) : Gen Y Jdx L U n :=
  ⟨⟨x.1.i, x.1.k, fun p => f (x.1.f p), f.continuous.comp x.1.cont⟩, x.2⟩

theorem move_one {n : ℕ} (x : Gen Y Jdx L U n) : move (GA.rhoMap L U 1) x = x :=
  congrArg (fun f => move f x) (GA.rhoMap_one L U)

theorem move_mul (g h : GA.Gamma L U) {n : ℕ} (x : Gen Y Jdx L U n) :
    move (GA.rhoMap L U (g * h)) x = move (GA.rhoMap L U g) (move (GA.rhoMap L U h) x) :=
  congrArg (fun f => move f x) (GA.rhoMap_mul L U g h)

theorem supported_move (g : GA.Gamma L U) {n : ℕ} (x : Gen Y Jdx L U n) :
    Set.range (move (GA.rhoMap L U g) x).1.f ⊆ ({0}ᶜ : Set (GA.E L U)) ↔
      Set.range x.1.f ⊆ ({0}ᶜ : Set (GA.E L U)) := by
  have h0 : GA.rhoMap L U g 0 = 0 := map_zero (GA.rhoI L U g)
  have key : ∀ v, GA.rhoMap L U g v = 0 ↔ v = 0 := fun v =>
    ⟨fun h => GA.rhoMap_injective L U g (h.trans h0.symm),
      fun h => (congrArg (GA.rhoMap L U g) h).trans h0⟩
  constructor
  · rintro h _ ⟨p, rfl⟩ hp
    exact h ⟨p, rfl⟩ ((key _).mpr hp)
  · rintro h _ ⟨p, rfl⟩ hp
    exact h ⟨p, rfl⟩ ((key _).mp hp)

/-- Generators meeting the origin, together with an orientation class of their member. -/
def BasisIdx (Y : MFSet I) (Jdx : Type) (L : GA.Labels.{0, 0} ι) (U : Finset ι) (n : ℕ) : Type :=
  {t : Σ x : Gen Y Jdx L U n, OrClass (Y.obj x.1.i).carrier //
    ¬ Set.range t.1.1.f ⊆ ({0}ᶜ : Set (GA.E L U))}

instance (n : ℕ) : MulAction (GA.Gamma L U) (BasisIdx Y Jdx L U n) where
  smul g t := ⟨⟨move (GA.rhoMap L U g) t.1.1, t.1.2⟩,
    fun h => t.2 ((supported_move g t.1.1).mp h)⟩
  one_smul t := Subtype.ext (Sigma.ext (move_one t.1.1) HEq.rfl)
  mul_smul g h t := Subtype.ext (Sigma.ext (move_mul g h t.1.1) HEq.rfl)

/-- Integral coordinates of an augmented chain modulo the chains missing the origin. -/
def coord (n : ℕ) : Chains Y Jdx L U n →ₗ[ℤ] (BasisIdx Y Jdx L U n →₀ ℤ) :=
  DirectSum.toModule ℤ (Gen Y Jdx L U n) _ fun x : Gen Y Jdx L U n =>
    ((if h : Set.range x.1.f ⊆ ({0}ᶜ : Set (GA.E L U)) then 0
      else (Finsupp.lmapDomain ℤ ℤ fun c => (⟨⟨x, c⟩, h⟩ : BasisIdx Y Jdx L U n)).comp
        (orCoord (orientation_ne_neg (Y.valid.1 x.1.i)))) :
      AugmentedOr Y Jdx (GA.E L U) x.1 →ₗ[ℤ] (BasisIdx Y Jdx L U n →₀ ℤ))

theorem coord_supported {n : ℕ} (x : Gen Y Jdx L U n) (a : AugmentedOr Y Jdx (GA.E L U) x.1)
    (h : Set.range x.1.f ⊆ ({0}ᶜ : Set (GA.E L U))) : coord n (lofGen x a) = 0 := by
  unfold coord lofGen
  rw [DirectSum.toModule_lof, dif_pos h, LinearMap.zero_apply]

theorem coord_gen {n : ℕ} (x : Gen Y Jdx L U n) (o : Orientation (Y.obj x.1.i).carrier)
    (h : ¬ Set.range x.1.f ⊆ ({0}ᶜ : Set (GA.E L U))) :
    coord n (lofGen x (OrMod.gen o)) =
      Finsupp.single (⟨⟨x, orClass o⟩, h⟩ : BasisIdx Y Jdx L U n) (orSign o) := by
  unfold coord lofGen
  rw [DirectSum.toModule_lof, dif_neg h]
  refine (congrArg (Finsupp.lmapDomain ℤ ℤ fun c => (⟨⟨x, c⟩, h⟩ : BasisIdx Y Jdx L U n))
    (orCoord_gen (orientation_ne_neg (Y.valid.1 x.1.i)) o)).trans ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Two maps out of the augmented chains agree if they agree on oriented generators. -/
theorem chains_ext {n : ℕ} {M : Type} [AddCommGroup M] [Module ℤ M]
    {φ ψ : Chains Y Jdx L U n →ₗ[ℤ] M}
    (h : ∀ (x : Gen Y Jdx L U n) (o : Orientation (Y.obj x.1.i).carrier),
      φ (lofGen x (OrMod.gen o)) = ψ (lofGen x (OrMod.gen o))) : φ = ψ := by
  refine DirectSum.linearMap_ext ℤ fun x => ?_
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun o => LinearMap.ext_ring ?_)
  exact h x o

theorem supported_le_ker (n : ℕ) :
    Supported Y Jdx L U n ≤ LinearMap.ker (coord (Y := Y) (Jdx := Jdx) (L := L) (U := U) n) := by
  unfold Supported mfPairSupported
  rw [Submodule.span_le]
  rintro c ⟨x, a, h, rfl⟩
  exact coord_supported x a h

def coordQ (n : ℕ) :
    (Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) →ₗ[ℤ] (BasisIdx Y Jdx L U n →₀ ℤ) :=
  (Supported Y Jdx L U n).liftQ (coord n) (supported_le_ker n)

theorem coordQ_mk {n : ℕ} (y : Chains Y Jdx L U n) :
    coordQ n (Submodule.Quotient.mk y) = coord n y := rfl

/-- The class of the chosen oriented generator of a basis index. -/
def basisCell {n : ℕ} (t : BasisIdx Y Jdx L U n) :
    Chains Y Jdx L U n ⧸ Supported Y Jdx L U n :=
  Submodule.Quotient.mk (lofGen t.1.1 (OrMod.gen t.1.2.out))

def gamma (n : ℕ) :
    (BasisIdx Y Jdx L U n →₀ ℤ) →ₗ[ℤ] (Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) :=
  Finsupp.linearCombination ℤ basisCell

theorem gamma_coordQ {n : ℕ} (q : Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) :
    gamma n (coordQ n q) = q := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have key : (gamma (Y := Y) (Jdx := Jdx) (L := L) (U := U) n).comp (coord n) =
      (Supported Y Jdx L U n).mkQ := by
    refine chains_ext fun x o => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply]
    by_cases h : Set.range x.1.f ⊆ ({0}ᶜ : Set (GA.E L U))
    · rw [coord_supported x _ h, map_zero]
      symm
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨x, OrMod.gen o, h, rfl⟩
    · rw [coord_gen x o h]
      unfold gamma
      rw [Finsupp.linearCombination_single]
      have e := ((lofGen x).map_smul (orSign o) (OrMod.gen (orClass o).out)).symm.trans
        (congrArg (lofGen x) (orGen_sign o))
      exact congrArg Submodule.Quotient.mk e
  exact LinearMap.congr_fun key y

theorem coordQ_basisCell {n : ℕ} (t : BasisIdx Y Jdx L U n) :
    coordQ n (basisCell t) = Finsupp.single t 1 := by
  unfold basisCell
  rw [coordQ_mk, coord_gen t.1.1 _ t.2, orSign_out]
  exact congrArg (fun s : BasisIdx Y Jdx L U n => Finsupp.single s (1 : ℤ))
    (Subtype.ext (Sigma.ext rfl (heq_of_eq (orClass_out_class t.1.2))))

/-! ## Extension of scalars -/

variable (R : Type) [CommRing R]

def castR (n : ℕ) : (BasisIdx Y Jdx L U n →₀ ℤ) →ₗ[ℤ] (BasisIdx Y Jdx L U n →₀ R) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ R)

theorem castR_apply {n : ℕ} (v : BasisIdx Y Jdx L U n →₀ ℤ) (t : BasisIdx Y Jdx L U n) :
    castR R n v t = (v t : R) := by
  simp [castR]

theorem castR_single {n : ℕ} (t : BasisIdx Y Jdx L U n) (m : ℤ) :
    castR R n (Finsupp.single t m) = Finsupp.single t (m : R) := by
  simp [castR]

def toCoord (n : ℕ) :
    TensorProduct ℤ R (Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) →ₗ[R]
      (BasisIdx Y Jdx L U n →₀ R) :=
  LinearMap.liftBaseChange R ((castR R n).comp (coordQ n))

def ofCoord (n : ℕ) :
    (BasisIdx Y Jdx L U n →₀ R) →ₗ[R]
      TensorProduct ℤ R (Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) :=
  Finsupp.linearCombination R fun t => (1 : R) ⊗ₜ[ℤ] basisCell t

theorem toCoord_tmul {n : ℕ} (r : R) (q : Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) :
    toCoord R n (r ⊗ₜ[ℤ] q) = r • castR R n (coordQ n q) := by
  rw [toCoord, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply]

theorem ofCoord_cast {n : ℕ} (v : BasisIdx Y Jdx L U n →₀ ℤ) :
    ofCoord R n (castR R n v) = (1 : R) ⊗ₜ[ℤ] gamma n v := by
  refine Finsupp.induction_linear
    (p := fun w => ofCoord R n (castR R n w) = (1 : R) ⊗ₜ[ℤ] gamma n w) v ?_ ?_ ?_
  · simp only [map_zero, TensorProduct.tmul_zero]
  · intro a b ha hb
    simp only [map_add, TensorProduct.tmul_add, ha, hb]
  · intro t m
    rw [castR_single]
    unfold ofCoord gamma
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    refine (TensorProduct.smul_tmul' _ _ _).trans
      (Eq.trans ?_ (TensorProduct.smul_tmul m (1 : R) _))
    simp only [smul_eq_mul, mul_one, zsmul_eq_mul]

def chainEquiv (n : ℕ) :
    TensorProduct ℤ R (Chains Y Jdx L U n ⧸ Supported Y Jdx L U n) ≃ₗ[R]
      (BasisIdx Y Jdx L U n →₀ R) :=
  LinearEquiv.ofLinear (toCoord R n) (ofCoord R n)
    (by
      refine Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_
      change toCoord R n (ofCoord R n (Finsupp.single t 1)) = Finsupp.single t 1
      unfold ofCoord
      rw [Finsupp.linearCombination_single, one_smul, toCoord_tmul, one_smul,
        coordQ_basisCell, castR_single, Int.cast_one])
    (by
      refine LinearMap.ext fun z => ?_
      change ofCoord R n (toCoord R n z) = z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r q =>
        rw [toCoord_tmul, map_smul, ofCoord_cast, gamma_coordQ, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      | add a b ha hb => rw [map_add, map_add, ha, hb])

/-! ## The group action -/

theorem coord_postcompose (g : GA.Gamma L U) {n : ℕ} (y : Chains Y Jdx L U n)
    (t : BasisIdx Y Jdx L U n) :
    coord n (mfPostcompose Y Jdx (GA.rhoMap L U g) n y) t = coord n y (g⁻¹ • t) := by
  have key : (coord (Y := Y) (Jdx := Jdx) (L := L) (U := U) n).comp
        (mfPostcompose Y Jdx (GA.rhoMap L U g) n) =
      (Finsupp.lmapDomain ℤ ℤ fun s : BasisIdx Y Jdx L U n => g • s).comp (coord n) := by
    refine chains_ext fun x o => ?_
    have hpost : mfPostcompose Y Jdx (GA.rhoMap L U g) n (lofGen x (OrMod.gen o)) =
        lofGen (move (GA.rhoMap L U g) x) (OrMod.gen o) := by
      unfold mfPostcompose
      exact DirectSum.toModule_lof (R := ℤ) _ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hpost]
    by_cases h : Set.range x.1.f ⊆ ({0}ᶜ : Set (GA.E L U))
    · rw [coord_supported x _ h, coord_supported (move (GA.rhoMap L U g) x) (OrMod.gen o)
        ((supported_move g x).mpr h), map_zero]
    · rw [coord_gen x o h, coord_gen (move (GA.rhoMap L U g) x) o
        (fun e => h ((supported_move g x).mp e)), Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
      try rfl
  have h1 := LinearMap.congr_fun key y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply] at h1
  rw [h1]
  have h2 := Finsupp.mapDomain_apply (MulAction.injective g) (coord n y) (g⁻¹ • t)
  rwa [smul_inv_smul] at h2

/-- The raw model has a basis permuted by the group. -/
theorem raw_basis (O : MFObstructionModel Y Jdx R L U) (n : ℕ) :
    ∃ b : O.raw.C.X n ≃ₗ[R] (BasisIdx Y Jdx L U n →₀ R),
      ∀ g x t, b (((O.act g).f n).hom x) t = b x (g⁻¹ • t) := by
  refine ⟨(O.raw.rep n).trans (chainEquiv R n), fun g x t => ?_⟩
  obtain ⟨z, rfl⟩ : ∃ z, (O.raw.rep n).symm z = x :=
    ⟨O.raw.rep n x, (O.raw.rep n).symm_apply_apply x⟩
  change toCoord R n (O.raw.rep n (((O.act g).f n).hom ((O.raw.rep n).symm z))) t =
    toCoord R n (O.raw.rep n ((O.raw.rep n).symm z)) (g⁻¹ • t)
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Finsupp.zero_apply]
  | tmul r q =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h : O.raw.rep n (((O.act g).f n).hom ((O.raw.rep n).symm
          (r ⊗ₜ[ℤ] Submodule.Quotient.mk y))) =
        r ⊗ₜ[ℤ] Submodule.Quotient.mk (mfPostcompose Y Jdx (GA.rhoMap L U g) n y) :=
      O.act_eq g n r y
    rw [h, toCoord_tmul, toCoord_tmul, Finsupp.smul_apply, Finsupp.smul_apply, castR_apply,
      castR_apply, coordQ_mk, coordQ_mk, coord_postcompose]
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

/-- The cochains of an MF obstruction model are free in every degree. -/
theorem obsModel_free {R : Type} [CommRing R] (O : MFObstructionModel Y Jdx R L U)
    (hL : GA.UnitsAt L R) (n : ℤ) : Module.Free R (O.cx.X n) := by
  show Module.Free R (((HA.regradeFunctor R (GA.dimE L U : ℤ)).obj
    (VA.fixedChains R L U O.raw.C O.act)).X n)
  refine regrade_free R _ _ (fun m => ?_) n
  obtain ⟨l⟩ := VA.PartialPurity.obsLine_free L U R
  obtain ⟨χ, hχ, hact⟩ := obs_char R L U
  have hinv : ∀ g, χ g⁻¹ = χ g := by
    intro g
    have h : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases hχ g with e | e <;> rw [e] at h ⊢
    · rwa [one_mul] at h
    · rw [neg_one_mul] at h
      rw [← h, neg_neg]
  have hδ : ∀ g φ, VA.dualObs R L U g φ = χ g • φ := by
    intro g φ
    refine LinearMap.ext fun c => ?_
    change φ ((GA.obsLineAction (R := R) L U g⁻¹).hom c) = χ g * φ c
    rw [hact, hinv, map_smul, smul_eq_mul]
  have hΓ : IsUnit ((Nat.card (GA.Gamma L U) : ℕ) : R) := by
    rw [Nat.card_eq_fintype_card]
    exact GA.label_unitsAtGamma L U R hL
  obtain ⟨b, hb⟩ := raw_basis R O m
  exact fixedTerm_free R (T := BasisIdx Y Jdx L U m) b (fun g => ((O.act g).f m).hom) hb l χ hχ
    (VA.dualObs R L U) hδ hΓ

end Model

end ImplicitAtlas.Full.EQ.MFObsFree
