import ImplicitAtlas.Specs.Full.SA.DerivedLimit
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Linear

/-!
Cohomology of the derived limit of an inverse system of finite dimensional complexes over `ℚ`
indexed by a directed preorder is the inverse limit of the cohomologies (Pardon, A.9.2).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

open CategoryTheory ImplicitAtlas.Full.SA ImplicitAtlas.Full.SA.InverseComplex

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {I : Type} [Preorder I] (F : InverseComplex ℚ I)

/-- All degrees of one level at once, so that no casts between degrees are needed. -/
abbrev Gr (P : I) : Type := (i : ℤ) → (F.obj P).X i

def sg (P : I) (i : ℤ) : (F.obj P).X i →ₗ[ℚ] Gr F P :=
  LinearMap.single ℚ (fun i => (F.obj P).X i) i

theorem sg_same (P : I) (i : ℤ) (a : (F.obj P).X i) : sg F P i a i = a :=
  Pi.single_eq_same (f := fun i => (F.obj P).X i) i a

theorem sg_ne (P : I) {i j : ℤ} (h : j ≠ i) (a : (F.obj P).X i) : sg F P i a j = 0 :=
  Pi.single_eq_of_ne (f := fun i => (F.obj P).X i) h a

theorem sg_injective (P : I) (i : ℤ) : Function.Injective (sg F P i) := fun a b h => by
  have e := congrFun h i
  rwa [sg_same, sg_same] at e

theorem sg_homog {P : I} {i j : ℤ} (h : j = i) (a : (F.obj P).X j) :
    sg F P j a = sg F P i (sg F P j a i) := by
  subst h
  rw [sg_same]

theorem homog_of_mem {P : I} {i : ℤ} {v : Gr F P} (h : v ∈ LinearMap.range (sg F P i)) :
    v = sg F P i (v i) := by
  obtain ⟨a, rfl⟩ := h
  rw [sg_same]

theorem sg_mem {P : I} {i j : ℤ} (h : j = i) (a : (F.obj P).X j) :
    sg F P j a ∈ LinearMap.range (sg F P i) := by
  subst h
  exact LinearMap.mem_range_self _ a

def dh (P : I) : Gr F P →ₗ[ℚ] Gr F P where
  toFun v j := ((F.obj P).d (j-1) j).hom (v (j-1))
  map_add' a b := by
    funext j
    exact map_add ((F.obj P).d (j-1) j).hom (a (j-1)) (b (j-1))
  map_smul' c a := by
    funext j
    exact map_smul ((F.obj P).d (j-1) j).hom c (a (j-1))

theorem dh_succ (P : I) (v : Gr F P) (k : ℤ) :
    dh F P v (k+1) = ((F.obj P).d k (k+1)).hom (v k) := by
  have h : ∀ i, i = k → ((F.obj P).d i (k+1)).hom (v i) = ((F.obj P).d k (k+1)).hom (v k) := by
    rintro i rfl
    rfl
  exact h (k+1-1) (by omega)

theorem dh_sg {P : I} {i j : ℤ} (h : i + 1 = j) (a : (F.obj P).X i) :
    dh F P (sg F P i a) = sg F P j (((F.obj P).d i j).hom a) := by
  subst h
  funext l
  obtain ⟨k, rfl⟩ : ∃ k, l = k+1 := ⟨l-1, by omega⟩
  rw [dh_succ]
  by_cases hk : k = i
  · subst hk
    rw [sg_same, sg_same]
  · have h' : k+1 ≠ i+1 := by omega
    rw [sg_ne F P hk, sg_ne F P h', LinearMap.map_zero]

def rh {P Q : I} (h : P ≤ Q) : Gr F Q →ₗ[ℚ] Gr F P where
  toFun v i := ((F.step h).f i).hom (v i)
  map_add' a b := by
    funext i
    exact map_add ((F.step h).f i).hom (a i) (b i)
  map_smul' c a := by
    funext i
    exact map_smul ((F.step h).f i).hom c (a i)

theorem rh_sg {P Q : I} (h : P ≤ Q) (i : ℤ) (a : (F.obj Q).X i) :
    rh F h (sg F Q i a) = sg F P i (((F.step h).f i).hom a) := by
  funext l
  change ((F.step h).f l).hom (sg F Q i a l) = sg F P i (((F.step h).f i).hom a) l
  by_cases hl : l = i
  · subst hl
    rw [sg_same, sg_same]
  · rw [sg_ne F Q hl, sg_ne F P hl, LinearMap.map_zero]

theorem rh_dh {P Q : I} (h : P ≤ Q) (v : Gr F Q) : rh F h (dh F Q v) = dh F P (rh F h v) := by
  funext j
  exact (ConcreteCategory.congr_hom ((F.step h).comm (j-1) j) (v (j-1))).symm

theorem rh_rh {P Q S : I} (h : P ≤ Q) (g : Q ≤ S) (v : Gr F S) :
    rh F h (rh F g v) = rh F (h.trans g) v := by
  funext i
  exact F.step_twice h g i (v i)

theorem rh_refl {P : I} (h : P ≤ P) (v : Gr F P) : rh F h v = v := by
  funext i
  have e : F.step h = 𝟙 _ := F.step_id P
  change ((F.step h).f i).hom (v i) = v i
  rw [e]
  rfl

theorem rh_mem {P Q : I} (h : P ≤ Q) {i : ℤ} {v : Gr F Q} (hv : v ∈ LinearMap.range (sg F Q i)) :
    rh F h v ∈ LinearMap.range (sg F P i) := by
  obtain ⟨a, rfl⟩ := hv
  rw [rh_sg]
  exact LinearMap.mem_range_self _ _

/-! ### The product total complex -/

def hat (n : ℤ) (x : F.Total n) (q : ℕ) (σ : Fin (q+1) →o I) : Gr F (σ 0) :=
  sg F (σ 0) (n - (q : ℤ)) (x q σ)

abbrev Fam : Type := (q : ℕ) → (σ : Fin (q+1) →o I) → Gr F (σ 0)

def nv (z : Fam F) : (q : ℕ) → (σ : Fin (q+1) →o I) → Gr F (σ 0)
  | 0, _ => 0
  | q+1, σ => ∑ k : Fin (q+2), (-1 : ℚ)^k.val • rh F (first_le_face σ k) (z q (faceChain σ k))

def DD (z : Fam F) (q : ℕ) (σ : Fin (q+1) →o I) : Gr F (σ 0) :=
  (-1 : ℚ)^q • dh F (σ 0) (z q σ) + nv F z q σ

theorem DD_zero (z : Fam F) (σ : Fin 1 →o I) : DD F z 0 σ = dh F (σ 0) (z 0 σ) := by
  change (-1 : ℚ)^0 • dh F (σ 0) (z 0 σ) + 0 = _
  rw [pow_zero, one_smul, add_zero]

theorem DD_succ (z : Fam F) (q : ℕ) (σ : Fin (q+2) →o I) :
    DD F z (q+1) σ = (-1 : ℚ)^(q+1) • dh F (σ 0) (z (q+1) σ) +
      ∑ k : Fin (q+2), (-1 : ℚ)^k.val • rh F (first_le_face σ k) (z q (faceChain σ k)) := rfl

theorem hat_totalD (n : ℤ) (x : F.Total n) (q : ℕ) (σ : Fin (q+1) →o I) :
    hat F (n+1) (F.totalD n x) q σ = DD F (hat F n x) q σ := by
  have h1 : sg F (σ 0) (n+1 - (q:ℤ)) (F.internal n x q σ) =
      (-1 : ℚ)^q • dh F (σ 0) (hat F n x q σ) := by
    unfold hat
    rw [dh_sg F (show n - (q:ℤ) + 1 = n+1 - (q:ℤ) by ring), ← map_smul]
    rfl
  have h2 : sg F (σ 0) (n+1 - (q:ℤ)) (F.nerve n x q σ) = nv F (hat F n x) q σ := by
    cases q with
    | zero => exact map_zero (sg F (σ 0) (n+1 - ((0:ℕ):ℤ)))
    | succ q =>
      have key : ∀ (j : ℤ) (e : n - (q:ℤ) = j),
          sg F (σ 0) j (F.hStep q e (x q) σ) = nv F (hat F n x) (q+1) σ := by
        intro j e
        subst e
        change sg F (σ 0) (n - (q:ℤ)) (∑ k : Fin (q+2), (-1 : ℚ)^k.val •
          ((F.step (first_le_face σ k)).f (n - (q:ℤ))).hom (x q (faceChain σ k))) =
          ∑ k : Fin (q+2), (-1 : ℚ)^k.val •
            rh F (first_le_face σ k) (sg F (faceChain σ k 0) (n - (q:ℤ)) (x q (faceChain σ k)))
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, rh_sg]
      exact key _ _
  change sg F (σ 0) (n+1-(q:ℤ)) (F.internal n x q σ + F.nerve n x q σ) = _
  rw [map_add, h1, h2]
  rfl

theorem hat_zero (n : ℤ) (q : ℕ) (σ : Fin (q+1) →o I) : hat F n 0 q σ = 0 :=
  map_zero (sg F (σ 0) (n - (q:ℤ)))

/-- The column zero component of a cochain at one index. -/
def x0L (n : ℤ) (P : I) : F.Total n →ₗ[ℚ] (F.obj P).X n :=
  (LinearMap.proj n : Gr F P →ₗ[ℚ] (F.obj P).X n) ∘ₗ sg F P (n - ((0:ℕ):ℤ)) ∘ₗ
    (LinearMap.proj (OrderHom.const (Fin 1) P) :
      F.Column 0 (n - ((0:ℕ):ℤ)) →ₗ[ℚ] (F.obj P).X (n - ((0:ℕ):ℤ))) ∘ₗ
    (LinearMap.proj 0 : F.Total n →ₗ[ℚ] F.Column 0 (n - ((0:ℕ):ℤ)))

theorem hat_const (n : ℤ) (x : F.Total n) (P : I) :
    (hat F n x 0 (OrderHom.const (Fin 1) P) : Gr F P) = sg F P n (x0L F n P x) :=
  sg_homog F (show n - ((0:ℕ):ℤ) = n by simp) _

theorem cocycle_DD (n : ℤ) (x : F.Total n) (hx : F.totalD n x = 0) (q : ℕ) (σ : Fin (q+1) →o I) :
    DD F (hat F n x) q σ = 0 := by
  rw [← hat_totalD, hx, hat_zero]

theorem x0_closed (n : ℤ) (x : F.Total n) (hx : F.totalD n x = 0) (P : I) :
    ((F.obj P).d n (n+1)).hom (x0L F n P x) = 0 := by
  have h := cocycle_DD F n x hx 0 (OrderHom.const (Fin 1) P)
  rw [DD_zero] at h
  change dh F P (hat F n x 0 (OrderHom.const (Fin 1) P)) = 0 at h
  rw [hat_const, dh_sg F rfl] at h
  exact sg_injective F P (n+1) (h.trans (map_zero _).symm)

theorem rh_hat_congr (n : ℤ) (x : F.Total n) {q : ℕ} {P : I} {τ τ' : Fin (q+1) →o I} (e : τ = τ')
    (h : P ≤ τ 0) (h' : P ≤ τ' 0) :
    rh F h (hat F n x q τ) = rh F h' (hat F n x q τ') := by
  subst e
  rfl

def pairChain {P Q : I} (h : P ≤ Q) : Fin 2 →o I :=
  ⟨![P, Q], fun a b hab => by
    fin_cases a <;> fin_cases b
    · exact le_refl _
    · exact h
    · exact absurd hab (by decide)
    · exact le_refl _⟩

theorem x0_compat (n : ℤ) (x : F.Total n) (hx : F.totalD n x = 0) {P Q : I} (h : P ≤ Q) :
    ∃ w : (F.obj P).X (n-1),
      ((F.step h).f n).hom (x0L F n Q x) - x0L F n P x = ((F.obj P).d (n-1) n).hom w := by
  have h0 := cocycle_DD F n x hx 1 (pairChain h)
  rw [DD_succ] at h0
  have f0 : faceChain (pairChain h) 0 = OrderHom.const (Fin 1) Q := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    rfl
  have f1 : faceChain (pairChain h) 1 = OrderHom.const (Fin 1) P := by
    refine OrderHom.ext _ _ (funext fun i => ?_)
    fin_cases i
    rfl
  have e1 : (rh F (first_le_face (pairChain h) 0) (hat F n x 0 (faceChain (pairChain h) 0)) :
      Gr F P) = sg F P n (((F.step h).f n).hom (x0L F n Q x)) := by
    rw [rh_hat_congr F n x f0 (first_le_face (pairChain h) 0) h, ← rh_sg]
    exact congrArg (rh F h) (hat_const F n x Q)
  have e2 : (rh F (first_le_face (pairChain h) 1) (hat F n x 0 (faceChain (pairChain h) 1)) :
      Gr F P) = sg F P n (x0L F n P x) := by
    rw [rh_hat_congr F n x f1 (first_le_face (pairChain h) 1) (le_refl P)]
    exact (rh_refl F _ _).trans (hat_const F n x P)
  set w : (F.obj P).X (n-1) := (hat F n x 1 (pairChain h) : Gr F P) (n-1) with hw
  have e3 : (hat F n x 1 (pairChain h) : Gr F P) = sg F P (n-1) w :=
    sg_homog F (show n - ((1:ℕ):ℤ) = n-1 by simp) _
  refine ⟨w, sg_injective F P n ?_⟩
  change ((-1 : ℚ)^(0+1) • dh F P (hat F n x 1 (pairChain h)) : Gr F P) +
    (∑ k : Fin 2, ((-1 : ℚ)^k.val •
      (rh F (first_le_face (pairChain h) k) (hat F n x 0 (faceChain (pairChain h) k)) : Gr F P)
        : Gr F P) : Gr F P)
    = (0 : Gr F P) at h0
  rw [Fin.sum_univ_two, e1, e2, e3, dh_sg F (show n-1+1 = n by ring)] at h0
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_zero, pow_one, one_smul, neg_smul] at h0
  rw [map_sub, ← sub_eq_zero, ← h0]
  abel

/-! ### Primitives and lifts on a finite family of chains -/

def snocChain {q : ℕ} (σ : Fin (q+1) →o I) (M : I) (h : ∀ i, σ i ≤ M) : Fin (q+2) →o I :=
  ⟨Fin.snoc (α := fun _ => I) σ M, fun a b hab => by
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_refl _
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact h i
    | cast j =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact σ.monotone (Fin.castSucc_le_castSucc_iff.1 hab)⟩

theorem snocChain_zero {q : ℕ} (σ : Fin (q+1) →o I) (M : I) (h : ∀ i, σ i ≤ M) :
    snocChain σ M h 0 = σ 0 := by
  change Fin.snoc (α := fun _ => I) σ M (Fin.castSucc 0) = σ 0
  rw [Fin.snoc_castSucc]

theorem face_snoc_last {q : ℕ} (σ : Fin (q+1) →o I) (M : I) (h : ∀ i, σ i ≤ M) :
    faceChain (snocChain σ M h) (Fin.last _) = σ := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  change Fin.snoc (α := fun _ => I) σ M ((Fin.last _).succAbove i) = σ i
  rw [Fin.succAbove_last_apply, Fin.snoc_castSucc]

theorem face_snoc_castSucc {q : ℕ} (σ : Fin (q+2) →o I) (M : I) (h : ∀ i, σ i ≤ M)
    (k : Fin (q+2)) :
    faceChain (snocChain σ M h) k.castSucc = snocChain (faceChain σ k) M (fun i => h _) := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  change Fin.snoc (α := fun _ => I) σ M (k.castSucc.succAbove i) =
    Fin.snoc (α := fun _ => I) (faceChain σ k) M i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last k).ne, Fin.snoc_last, Fin.snoc_last]
  | cast j =>
    rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl

theorem face_snoc_zero (σ : Fin 1 →o I) (M : I) (h : ∀ i, σ i ≤ M) :
    faceChain (snocChain σ M h) 0 = OrderHom.const (Fin 1) M := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  fin_cases i
  change Fin.snoc (α := fun _ => I) σ M (Fin.last 1) = M
  rw [Fin.snoc_last]

theorem alt_sum_two {M : Type} [AddCommGroup M] [Module ℚ M] (c : M) :
    ∑ k : Fin 2, (-1 : ℚ)^k.val • c = 0 := by
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    add_neg_cancel]

theorem sign_solve {M : Type} [AddCommGroup M] [Module ℚ M] {s t : ℚ} (ht : t = -s)
    (hs : s * s = 1) (A S H : M) (hc : t • A + (S + t • H) = 0) : s • (t • A) + s • S = H := by
  subst ht
  have h := congrArg (fun v => s • v) hc
  simp only [smul_add, smul_smul, smul_zero, mul_neg, hs, neg_one_smul] at h
  rw [smul_smul, mul_neg, hs, neg_one_smul, ← sub_eq_zero, ← h]
  abel

/-- The explicit primitive on the chains below `M`. -/
def prim (m : ℤ) (x : F.Total (m+1)) (e : ∀ P, (F.obj P).X m) (M : I) (q : ℕ)
    (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M) : Gr F (σ 0) :=
  (-1 : ℚ)^(q+1) • rh F (snocChain_zero σ M h).symm.le (hat F (m+1) x (q+1) (snocChain σ M h)) +
    (if q = 0 then rh F (h 0) (sg F M m (e M)) else 0)

theorem prim_mem (m : ℤ) (x : F.Total (m+1)) (e : ∀ P, (F.obj P).X m) (M : I) (q : ℕ)
    (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M) :
    prim F m x e M q σ h ∈ LinearMap.range (sg F (σ 0) (m - (q:ℤ))) := by
  refine add_mem (Submodule.smul_mem _ _ (rh_mem F _ (sg_mem F (by push_cast; ring) _))) ?_
  split
  · rename_i hq
    refine rh_mem F _ (sg_mem F (by rw [hq]; simp) _)
  · exact zero_mem _

theorem DD_prim (m : ℤ) (x : F.Total (m+1)) (hx : F.totalD (m+1) x = 0) (e : ∀ P, (F.obj P).X m)
    (he : ∀ P, x0L F (m+1) P x = ((F.obj P).d m (m+1)).hom (e P)) (M : I) (w : Fam F)
    (hw : ∀ q (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M), w q σ = prim F m x e M q σ h)
    (q : ℕ) (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M) :
    DD F w q σ = hat F (m+1) x q σ := by
  have le0 : σ 0 ≤ snocChain σ M h 0 := (snocChain_zero σ M h).symm.le
  cases q with
  | zero =>
    rw [DD_zero, hw 0 σ h]
    have hc := congrArg (rh F le0) (cocycle_DD F (m+1) x hx 1 (snocChain σ M h))
    rw [DD_succ, LinearMap.map_zero, map_add, map_sum, Fin.sum_univ_two] at hc
    have e1 : rh F le0 (rh F (first_le_face (snocChain σ M h) 0)
        (hat F (m+1) x 0 (faceChain (snocChain σ M h) 0))) =
        rh F (h 0) (sg F M (m+1) (x0L F (m+1) M x)) := by
      rw [rh_rh, rh_hat_congr F (m+1) x (face_snoc_zero σ M h) _ (h 0)]
      exact congrArg (rh F (h 0)) (hat_const F (m+1) x M)
    have f1 : faceChain (snocChain σ M h) 1 = σ := face_snoc_last σ M h
    have e2 : rh F le0 (rh F (first_le_face (snocChain σ M h) 1)
        (hat F (m+1) x 0 (faceChain (snocChain σ M h) 1))) = hat F (m+1) x 0 σ := by
      rw [rh_rh, rh_hat_congr F (m+1) x f1 _ (le_refl (σ 0))]
      exact rh_refl F _ _
    rw [map_smul, map_smul, map_smul, e1, e2] at hc
    simp only [Fin.val_zero, Fin.val_one, zero_add, pow_zero, pow_one, one_smul, neg_smul] at hc
    have e3 : dh F (σ 0) (prim F m x e M 0 σ h) =
        -(rh F le0 (dh F (snocChain σ M h 0) (hat F (m+1) x 1 (snocChain σ M h)))) +
          rh F (h 0) (sg F M (m+1) (x0L F (m+1) M x)) := by
      change dh F (σ 0) ((-1 : ℚ)^(0+1) • rh F le0 (hat F (m+1) x 1 (snocChain σ M h)) +
        rh F (h 0) (sg F M m (e M))) = _
      rw [map_add, map_smul, ← rh_dh, ← rh_dh, dh_sg F rfl, ← he M]
      simp only [zero_add, pow_one, neg_smul, one_smul]
    rw [e3, ← sub_eq_zero, ← hc]
    abel
  | succ p =>
    rw [DD_succ, hw (p+1) σ h]
    have hc := congrArg (rh F le0) (cocycle_DD F (m+1) x hx (p+2) (snocChain σ M h))
    rw [DD_succ, LinearMap.map_zero, map_add, map_sum, Fin.sum_univ_castSucc] at hc
    set A := rh F le0 (dh F (snocChain σ M h 0) (hat F (m+1) x (p+2) (snocChain σ M h))) with hA
    set T : Fin (p+2) → Gr F (σ 0) := fun k => rh F (first_le_face σ k)
      (rh F (snocChain_zero (faceChain σ k) M (fun i => h _)).symm.le
        (hat F (m+1) x (p+1) (snocChain (faceChain σ k) M (fun i => h _)))) with hT
    have e1 : ∀ k : Fin (p+2), rh F le0 ((-1 : ℚ)^(k.castSucc).val •
        rh F (first_le_face (snocChain σ M h) k.castSucc)
          (hat F (m+1) x (p+1) (faceChain (snocChain σ M h) k.castSucc))) =
        (-1 : ℚ)^k.val • T k := by
      intro k
      have le1 : σ 0 ≤ snocChain (faceChain σ k) M (fun i => h _) 0 :=
        (first_le_face σ k).trans (snocChain_zero (faceChain σ k) M (fun i => h _)).symm.le
      rw [map_smul, rh_rh, Fin.coe_castSucc,
        rh_hat_congr F (m+1) x (face_snoc_castSucc σ M h k) _ le1]
      simp only [hT, rh_rh]
    have e2 : rh F le0 ((-1 : ℚ)^(Fin.last (p+2)).val •
        rh F (first_le_face (snocChain σ M h) (Fin.last (p+2)))
          (hat F (m+1) x (p+1) (faceChain (snocChain σ M h) (Fin.last (p+2))))) =
        (-1 : ℚ)^(p+2) • hat F (m+1) x (p+1) σ := by
      rw [map_smul, rh_rh, Fin.val_last,
        rh_hat_congr F (m+1) x (face_snoc_last σ M h) _ (le_refl (σ 0))]
      exact congrArg _ (rh_refl F _ _)
    rw [Finset.sum_congr rfl fun k _ => e1 k, e2, map_smul, ← hA] at hc
    have e3 : dh F (σ 0) (prim F m x e M (p+1) σ h) = (-1 : ℚ)^(p+2) • A := by
      unfold prim
      rw [if_neg (Nat.succ_ne_zero p), add_zero, map_smul, ← rh_dh]
    have e4 : ∑ k : Fin (p+2), (-1 : ℚ)^k.val •
        rh F (first_le_face σ k) (w p (faceChain σ k)) =
        (-1 : ℚ)^(p+1) • ∑ k : Fin (p+2), (-1 : ℚ)^k.val • T k := by
      have hz : ∑ k : Fin (p+2), (-1 : ℚ)^k.val •
          (if p = 0 then rh F (h 0) (sg F M m (e M)) else 0) = 0 := by
        by_cases hp : p = 0
        · subst hp
          exact alt_sum_two _
        · simp only [if_neg hp, smul_zero, Finset.sum_const_zero]
      have hk : ∀ k : Fin (p+2), (-1 : ℚ)^k.val •
          rh F (first_le_face σ k) (w p (faceChain σ k)) =
          (-1 : ℚ)^(p+1) • ((-1 : ℚ)^k.val • T k) +
            (-1 : ℚ)^k.val • (if p = 0 then rh F (h 0) (sg F M m (e M)) else 0) := by
        intro k
        have e5 : rh F (first_le_face σ k)
            (if p = 0 then rh F (h (k.succAbove 0)) (sg F M m (e M)) else 0) =
            (if p = 0 then rh F (h 0) (sg F M m (e M)) else 0) := by
          by_cases hp : p = 0
          · rw [if_pos hp, if_pos hp]
            exact rh_rh F _ _ _
          · simp only [if_neg hp, LinearMap.map_zero]
        rw [hw p (faceChain σ k) (fun i => h _)]
        change (-1 : ℚ)^k.val • rh F (first_le_face σ k)
          (((-1 : ℚ)^(p+1) • rh F (snocChain_zero (faceChain σ k) M (fun i => h _)).symm.le
              (hat F (m+1) x (p+1) (snocChain (faceChain σ k) M (fun i => h _)))
                : Gr F (faceChain σ k 0)) +
            ((if p = 0 then rh F (h (k.succAbove 0)) (sg F M m (e M)) else 0)
              : Gr F (faceChain σ k 0))) = _
        rw [map_add, map_smul, e5, smul_add, smul_comm]
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, hz, add_zero,
        ← Finset.smul_sum]
    rw [e3, e4]
    have hs : (-1 : ℚ)^(p+2) = -(-1 : ℚ)^(p+1) := by rw [pow_succ]; ring
    have hss : (-1 : ℚ)^(p+1) * (-1 : ℚ)^(p+1) = 1 := by
      rw [← mul_pow]
      norm_num
    exact sign_solve hs hss A _ _ hc

theorem totalD_dep_zero (n : ℤ) (y : F.Total n) (σ : Fin 1 →o I) (h0 : y 0 σ = 0) :
    F.totalD n y 0 σ = 0 := by
  refine sg_injective F (σ 0) (n+1 - ((0:ℕ):ℤ)) ?_
  refine Eq.trans ?_ (map_zero _).symm
  change hat F (n+1) (F.totalD n y) 0 σ = 0
  rw [hat_totalD, DD_zero]
  unfold hat
  rw [h0, LinearMap.map_zero, LinearMap.map_zero]

theorem totalD_dep_succ (n : ℤ) (y : F.Total n) (q : ℕ) (σ : Fin (q+2) →o I)
    (h0 : y (q+1) σ = 0) (h1 : ∀ k, y q (faceChain σ k) = 0) :
    F.totalD n y (q+1) σ = 0 := by
  refine sg_injective F (σ 0) (n+1 - ((q+1:ℕ):ℤ)) ?_
  refine Eq.trans ?_ (map_zero _).symm
  change hat F (n+1) (F.totalD n y) (q+1) σ = 0
  rw [hat_totalD, DD_succ]
  unfold hat
  rw [h0, LinearMap.map_zero, LinearMap.map_zero, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [h1 k, LinearMap.map_zero, LinearMap.map_zero, smul_zero]

/-- Uncurried cochains. -/
def curryL (n : ℤ) :
    (∀ p : Σ q : ℕ, (Fin (q+1) →o I), (F.obj (p.2 0)).X (n - (p.1:ℤ))) →ₗ[ℚ] F.Total n where
  toFun y q σ := y ⟨q, σ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The unknowns seen by the differential at one chain. -/
theorem totalD_dep (n : ℤ) (p : Σ q : ℕ, (Fin (q+1) →o I)) :
    ∃ s : Finset (Σ q : ℕ, (Fin (q+1) →o I)), p ∈ s ∧
      ∀ y : ∀ p : Σ q : ℕ, (Fin (q+1) →o I), (F.obj (p.2 0)).X (n - (p.1:ℤ)),
        (∀ i ∈ s, y i = 0) → F.totalD n (curryL F n y) p.1 p.2 = 0 := by
  classical
  obtain ⟨q, σ⟩ := p
  cases q with
  | zero =>
    exact ⟨{⟨0, σ⟩}, Finset.mem_singleton_self _, fun y hy =>
      totalD_dep_zero F n _ σ (hy _ (Finset.mem_singleton_self _))⟩
  | succ q =>
    refine ⟨insert ⟨q+1, σ⟩ (Finset.univ.image fun k : Fin (q+2) => ⟨q, faceChain σ k⟩),
      Finset.mem_insert_self _ _, fun y hy => ?_⟩
    exact totalD_dep_succ F n _ q σ (hy _ (Finset.mem_insert_self _ _))
      (fun k => hy _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))))

theorem exists_bound [IsDirected I (· ≤ ·)] [Nonempty I]
    (t : Finset (Σ q : ℕ, (Fin (q+1) →o I))) : ∃ M : I, ∀ p ∈ t, ∀ i, p.2 i ≤ M := by
  classical
  obtain ⟨M, hM⟩ := (t.biUnion fun p => Finset.univ.image fun i => p.2 i).exists_le
  exact ⟨M, fun p hp i => hM _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image_of_mem _
    (Finset.mem_univ i)⟩)⟩

variable [IsDirected I (· ≤ ·)] [Nonempty I] [∀ P i, FiniteDimensional ℚ ((F.obj P).X i)]

/-- A cocycle whose column zero components are boundaries is a boundary. -/
theorem exists_primitive (m : ℤ) (x : F.Total (m+1)) (hx : F.totalD (m+1) x = 0)
    (hb : ∀ P, ∃ e : (F.obj P).X m, x0L F (m+1) P x = ((F.obj P).d m (m+1)).hom e) :
    ∃ y : F.Total m, F.totalD m y = x := by
  classical
  choose e he using hb
  have main := exists_solution_of_finite (K := ℚ)
    (ι := Σ q : ℕ, (Fin (q+1) →o I)) (κ := Σ q : ℕ, (Fin (q+1) →o I))
    (V := fun p => (F.obj (p.2 0)).X (m - (p.1:ℤ)))
    (W := fun p => (F.obj (p.2 0)).X (m+1 - (p.1:ℤ)))
    (fun p => (LinearMap.proj p.2 : F.Column p.1 (m+1 - (p.1:ℤ)) →ₗ[ℚ] _) ∘ₗ
      (LinearMap.proj p.1 : F.Total (m+1) →ₗ[ℚ] F.Column p.1 (m+1 - (p.1:ℤ))) ∘ₗ
      F.totalD m ∘ₗ curryL F m)
    (fun p => x p.1 p.2)
    (fun p => by
      obtain ⟨s, -, hs⟩ := totalD_dep F m p
      exact ⟨s, hs⟩)
    (fun t => by
      obtain ⟨M, hM⟩ := exists_bound t
      let y : ∀ p : Σ q : ℕ, (Fin (q+1) →o I), (F.obj (p.2 0)).X (m - (p.1:ℤ)) := fun p =>
        if h : ∀ i, p.2 i ≤ M then prim F m x e M p.1 p.2 h (m - (p.1:ℤ)) else 0
      refine ⟨y, fun p hp => ?_⟩
      have hw : ∀ q (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M),
          hat F m (curryL F m y) q σ = prim F m x e M q σ h := by
        intro q σ h
        have hy : y ⟨q, σ⟩ = prim F m x e M q σ h (m - (q:ℤ)) := dif_pos h
        change sg F (σ 0) (m - (q:ℤ)) (y ⟨q, σ⟩) = _
        rw [hy]
        exact (homog_of_mem F (prim_mem F m x e M q σ h)).symm
      refine sg_injective F (p.2 0) (m+1 - (p.1:ℤ)) ?_
      change hat F (m+1) (F.totalD m (curryL F m y)) p.1 p.2 = hat F (m+1) x p.1 p.2
      rw [hat_totalD]
      exact DD_prim F m x hx e he M _ hw p.1 p.2 (hM p hp))
  obtain ⟨y, hy⟩ := main
  refine ⟨curryL F m y, ?_⟩
  funext q σ
  exact hy ⟨q, σ⟩

/-- Every compatible family of cohomology classes is realised by a cocycle of the derived limit. -/
theorem exists_cocycle (n : ℤ) (r : ∀ P, (F.obj P).X n)
    (hr : ∀ P, ((F.obj P).d n (n+1)).hom (r P) = 0)
    (hc : ∀ P Q (h : P ≤ Q), ∃ w : (F.obj P).X (n-1),
      ((F.step h).f n).hom (r Q) - r P = ((F.obj P).d (n-1) n).hom w) :
    ∃ x : F.Total n, F.totalD n x = 0 ∧
      ∀ P, ∃ w : (F.obj P).X (n-1), x0L F n P x - r P = ((F.obj P).d (n-1) n).hom w := by
  classical
  have main := exists_solution_of_finite (K := ℚ)
    (ι := Σ q : ℕ, (Fin (q+1) →o I)) (κ := Σ q : ℕ, (Fin (q+1) →o I))
    (V := fun p => (F.obj (p.2 0)).X (n - (p.1:ℤ)))
    (W := fun p => (F.obj (p.2 0)).X (n+1 - (p.1:ℤ)) ×
      ((F.obj (p.2 0)).X n ⧸ LinearMap.range ((F.obj (p.2 0)).d (n-1) n).hom))
    (fun p => LinearMap.prod
      ((LinearMap.proj p.2 : F.Column p.1 (n+1 - (p.1:ℤ)) →ₗ[ℚ] _) ∘ₗ
        (LinearMap.proj p.1 : F.Total (n+1) →ₗ[ℚ] F.Column p.1 (n+1 - (p.1:ℤ))) ∘ₗ
        F.totalD n ∘ₗ curryL F n)
      (if p.1 = 0 then (Submodule.mkQ _) ∘ₗ x0L F n (p.2 0) ∘ₗ curryL F n else 0))
    (fun p => (0, if p.1 = 0 then Submodule.mkQ _ (r (p.2 0)) else 0))
    (fun p => by
      obtain ⟨s, hps, hs⟩ := totalD_dep F n p
      obtain ⟨q, σ⟩ := p
      cases q with
      | zero =>
        refine ⟨insert ⟨0, OrderHom.const (Fin 1) (σ 0)⟩ s, fun y hy => ?_⟩
        refine Prod.ext (hs y fun i hi => hy i (Finset.mem_insert_of_mem hi)) ?_
        have h0 : y ⟨0, OrderHom.const (Fin 1) (σ 0)⟩ = 0 := hy _ (Finset.mem_insert_self _ _)
        have h1 : x0L F n (σ 0) (curryL F n y) = 0 := by
          change sg F (σ 0) (n - ((0:ℕ):ℤ)) (y ⟨0, OrderHom.const (Fin 1) (σ 0)⟩) n = 0
          rw [h0, LinearMap.map_zero]
          rfl
        change Submodule.mkQ _ (x0L F n (σ 0) (curryL F n y)) = 0
        rw [h1, LinearMap.map_zero]
      | succ q =>
        exact ⟨s, fun y hy => Prod.ext (hs y hy) rfl⟩)
    (fun t => by
      obtain ⟨M, hM⟩ := exists_bound (t ∪ t.image fun p => ⟨0, OrderHom.const (Fin 1) (p.2 0)⟩)
      let z : (q : ℕ) → (σ : Fin (q+1) →o I) → (∀ i, σ i ≤ M) → Gr F (σ 0) := fun q σ h =>
        if q = 0 then rh F (h 0) (sg F M n (r M)) else 0
      let y : ∀ p : Σ q : ℕ, (Fin (q+1) →o I), (F.obj (p.2 0)).X (n - (p.1:ℤ)) := fun p =>
        if h : ∀ i, p.2 i ≤ M then z p.1 p.2 h (n - (p.1:ℤ)) else 0
      have hz : ∀ q (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M),
          z q σ h ∈ LinearMap.range (sg F (σ 0) (n - (q:ℤ))) := by
        intro q σ h
        simp only [z]
        split
        · rename_i hq
          exact rh_mem F _ (sg_mem F (by rw [hq]; simp) _)
        · exact zero_mem _
      have hw : ∀ q (σ : Fin (q+1) →o I) (h : ∀ i, σ i ≤ M),
          hat F n (curryL F n y) q σ = z q σ h := by
        intro q σ h
        have hy : y ⟨q, σ⟩ = z q σ h (n - (q:ℤ)) := dif_pos h
        change sg F (σ 0) (n - (q:ℤ)) (y ⟨q, σ⟩) = _
        rw [hy]
        exact (homog_of_mem F (hz q σ h)).symm
      have hD : ∀ q (σ : Fin (q+1) →o I), (∀ i, σ i ≤ M) →
          DD F (hat F n (curryL F n y)) q σ = 0 := by
        intro q σ h
        cases q with
        | zero =>
          rw [DD_zero, hw 0 σ h]
          change dh F (σ 0) (rh F (h 0) (sg F M n (r M))) = 0
          rw [← rh_dh, dh_sg F rfl, hr M, LinearMap.map_zero, LinearMap.map_zero]
        | succ q =>
          rw [DD_succ, hw (q+1) σ h]
          have h0 : z (q+1) σ h = 0 := if_neg (Nat.succ_ne_zero q)
          rw [h0, LinearMap.map_zero, smul_zero, zero_add]
          have hk : ∀ k : Fin (q+2), rh F (first_le_face σ k)
              (hat F n (curryL F n y) q (faceChain σ k)) =
              (if q = 0 then rh F (h 0) (sg F M n (r M)) else 0) := by
            intro k
            rw [hw q (faceChain σ k) (fun i => h _)]
            simp only [z]
            split
            · exact rh_rh F _ _ _
            · exact map_zero _
          simp only [hk]
          by_cases hq : q = 0
          · subst hq
            exact alt_sum_two _
          · simp only [if_neg hq, smul_zero, Finset.sum_const_zero]
      refine ⟨y, fun p hp => Prod.ext ?_ ?_⟩
      · refine sg_injective F (p.2 0) (n+1 - (p.1:ℤ)) ?_
        refine Eq.trans ?_ (map_zero _).symm
        change hat F (n+1) (F.totalD n (curryL F n y)) p.1 p.2 = 0
        rw [hat_totalD]
        exact hD p.1 p.2 (hM p (Finset.mem_union_left _ hp))
      · obtain ⟨q, σ⟩ := p
        cases q with
        | zero =>
          change Submodule.mkQ _ (x0L F n (σ 0) (curryL F n y)) = Submodule.mkQ _ (r (σ 0))
          have hP : ∀ i, (OrderHom.const (Fin 1) (σ 0)) i ≤ M :=
            hM ⟨0, OrderHom.const (Fin 1) (σ 0)⟩ (Finset.mem_union_right _
              (Finset.mem_image_of_mem (fun p : Σ q : ℕ, (Fin (q+1) →o I) =>
                (⟨0, OrderHom.const (Fin 1) (p.2 0)⟩ : Σ q : ℕ, (Fin (q+1) →o I))) hp))
          have h1 : x0L F n (σ 0) (curryL F n y) = ((F.step (hP 0)).f n).hom (r M) := by
            refine sg_injective F (σ 0) n ?_
            rw [← hat_const]
            refine (hw 0 (OrderHom.const (Fin 1) (σ 0)) hP).trans ?_
            exact rh_sg F (hP 0) n (r M)
          rw [h1]
          exact (Submodule.Quotient.eq _).2 (by
            obtain ⟨w, hw'⟩ := hc (σ 0) M (hP 0)
            exact ⟨w, hw'.symm⟩)
        | succ q => rfl)
  obtain ⟨y, hy⟩ := main
  refine ⟨curryL F n y, ?_, fun P => ?_⟩
  · funext q σ
    exact congrArg Prod.fst (hy ⟨q, σ⟩)
  · have h := congrArg Prod.snd (hy ⟨0, OrderHom.const (Fin 1) P⟩)
    change Submodule.mkQ _ (x0L F n P (curryL F n y)) = Submodule.mkQ _ (r P) at h
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 h
    exact ⟨w, hw.symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
