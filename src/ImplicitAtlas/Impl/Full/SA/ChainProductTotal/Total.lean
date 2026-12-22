import ImplicitAtlas.Impl.Full.SA.ChainProductTotal.Columns

/-!
# Product totalization for an inverse system
Pardon, Definition A.9.5. Each output coordinate only sees its own column and
the preceding one. In particular no boundedness or support assumption is needed.
-/
noncomputable section
namespace ImplicitAtlas.Full.SA.InverseComplex
open CategoryTheory

variable {R I : Type} [CommRing R] [Preorder I] (F : InverseComplex R I)

/-- Reindex the target internal degree by an equality. -/
def hStep (q : ℕ) {i j : ℤ} (e : i = j) : F.Column q i →ₗ[R] F.Column (q+1) j := by
  subst j
  exact F.horizontal q i

theorem hStep_sq (q : ℕ) {i j k : ℤ} (h : i = j) (g : j = k) (x : F.Column q i) :
    F.hStep (q+1) g (F.hStep q h x) = 0 := by
  subst j k
  exact F.horizontal_sq q i x

theorem mixed_hStep (q : ℕ) {i i' j j' : ℤ} (h : i = i') (g : j = j') (x : F.Column q i) :
    F.vertical (q+1) i' j' (F.hStep q h x) + F.hStep q g (F.vertical q i j x) = 0 := by
  subst i' j'
  exact F.mixed q i j x

abbrev Total (n : ℤ) := (q : ℕ) → F.Column q (n - (q : ℤ))

def internal (n : ℤ) : F.Total n →ₗ[R] F.Total (n + 1) where
  toFun x q := F.vertical q _ _ (x q)
  map_add' x y := by funext q; exact map_add _ _ _
  map_smul' c x := by funext q; exact map_smul (F.vertical q (n-q) (n+1-q)) c (x q)

def nerve (n : ℤ) : F.Total n →ₗ[R] F.Total (n + 1) where
  toFun x
    | 0 => 0
    | q+1 => F.hStep q (show n - (q : ℤ) = n + 1 - ((q+1 : ℕ) : ℤ) by omega) (x q)
  map_add' x y := by
    funext q
    cases q with
    | zero => exact (zero_add (0 : F.Column 0 (n+1-(0:ℕ)))).symm
    | succ q => exact map_add _ _ _
  map_smul' c x := by
    funext q
    cases q with
    | zero => exact (show c • (0 : F.Column 0 (n+1-(0:ℕ))) = 0 from smul_zero c).symm
    | succ q => exact map_smul (F.hStep q (show n - (q : ℤ) = n + 1 - ((q+1 : ℕ) : ℤ) by omega)) c (x q)

theorem nerve_zero (n : ℤ) (x : F.Total n) : F.nerve n x 0 = 0 := rfl

theorem nerve_succ (n : ℤ) (x : F.Total n) (q : ℕ) :
    F.nerve n x (q+1) =
      F.hStep q (show n - (q : ℤ) = n + 1 - ((q+1 : ℕ) : ℤ) by omega) (x q) := rfl

theorem internal_apply (n : ℤ) (x : F.Total n) (q : ℕ) :
    F.internal n x q = F.vertical q (n - (q : ℤ)) (n + 1 - (q : ℤ)) (x q) := rfl

theorem nerve_sq (n : ℤ) (x : F.Total n) : F.nerve (n+1) (F.nerve n x) = 0 := by
  funext q
  match q with
  | 0 => rfl
  | 1 => rw [nerve_succ, nerve_zero, map_zero]; rfl
  | q+2 => rw [nerve_succ, nerve_succ, hStep_sq]; rfl

theorem internal_sq (n : ℤ) (x : F.Total n) : F.internal (n+1) (F.internal n x) = 0 := by
  funext q
  rw [internal_apply, internal_apply, vertical_sq]
  rfl

theorem mixed_total (n : ℤ) (x : F.Total n) :
    F.internal (n+1) (F.nerve n x) + F.nerve (n+1) (F.internal n x) = 0 := by
  funext q
  cases q with
  | zero => rw [Pi.add_apply, internal_apply, nerve_zero, nerve_zero, map_zero, add_zero]; rfl
  | succ q =>
    rw [Pi.add_apply, internal_apply, nerve_succ, nerve_succ, internal_apply, mixed_hStep]
    rfl

def totalD (n : ℤ) : F.Total n →ₗ[R] F.Total (n+1) := F.internal n + F.nerve n

theorem totalD_sq (n : ℤ) (x : F.Total n) : F.totalD (n+1) (F.totalD n x) = 0 := by
  simp only [totalD, LinearMap.add_apply, map_add, internal_sq, nerve_sq, zero_add, add_zero]
  exact (add_comm _ _).trans (F.mixed_total n x)

end ImplicitAtlas.Full.SA.InverseComplex
end
