import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-!
# Bounded-above free resolutions

A cochain complex of `R`-modules vanishing above degree `N` receives a degreewise surjective
quasi-isomorphism from a complex of free modules vanishing above degree `N`.  The complex is
built by downward recursion: in each degree one takes the free cover of the module of pairs
`(c, q)` with `q` a cycle one degree higher and `d c = π q`.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

noncomputable section
namespace ImplicitAtlas.Full.DR.FreeResolution

variable {R : Type} [CommRing R] (C : Cochains R)

/-- One degree of the resolution: a basis, the augmentation and the cycles. -/
structure Stage (n : ℤ) where
  T : Type
  p : (T →₀ R) →ₗ[R] C.X n
  Z : Submodule R (T →₀ R)

variable {C}

/-- Pairs `(c, q)` with `q` a cycle of the previous stage and `d c = p q`. -/
def pull {n : ℤ} (S : Stage C n) (m : ℤ) : Submodule R (C.X m × (S.T →₀ R)) :=
  LinearMap.eqLocus ((C.d m n).hom.comp (LinearMap.fst R (C.X m) (S.T →₀ R)))
      (S.p.comp (LinearMap.snd R (C.X m) (S.T →₀ R))) ⊓
    S.Z.comap (LinearMap.snd R (C.X m) (S.T →₀ R))

/-- The tautological free cover. -/
def cover {n : ℤ} (S : Stage C n) (m : ℤ) : (pull S m →₀ R) →ₗ[R] C.X m × (S.T →₀ R) :=
  (pull S m).subtype.comp (Finsupp.linearCombination R (id : pull S m → pull S m))

theorem cover_mem {n : ℤ} (S : Stage C n) (m : ℤ) (y : pull S m →₀ R) :
    cover S m y ∈ pull S m :=
  (Finsupp.linearCombination R (id : pull S m → pull S m) y).2

theorem cover_single {n : ℤ} (S : Stage C n) (m : ℤ) (x : pull S m) :
    cover S m (Finsupp.single x 1) = (x : C.X m × (S.T →₀ R)) := by
  simp [cover]

def diff {n : ℤ} (S : Stage C n) (m : ℤ) : (pull S m →₀ R) →ₗ[R] (S.T →₀ R) :=
  (LinearMap.snd R (C.X m) (S.T →₀ R)).comp (cover S m)

def next {n : ℤ} (S : Stage C n) (m : ℤ) : Stage C m where
  T := pull S m
  p := (LinearMap.fst R (C.X m) (S.T →₀ R)).comp (cover S m)
  Z := LinearMap.ker (diff S m)

theorem next_comm {n : ℤ} (S : Stage C n) (m : ℤ) (y : pull S m →₀ R) :
    S.p (diff S m y) = C.d m n ((next S m).p y) :=
  ((cover_mem S m y).1).symm

theorem diff_mem {n : ℤ} (S : Stage C n) (m : ℤ) (y : pull S m →₀ R) : diff S m y ∈ S.Z :=
  (cover_mem S m y).2

theorem next_lift {n : ℤ} (S : Stage C n) (m : ℤ) (c : C.X m) (q : S.T →₀ R)
    (h : C.d m n c = S.p q) (hq : q ∈ S.Z) :
    ∃ y : (next S m).T →₀ R, (next S m).p y = c ∧ diff S m y = q := by
  let x : pull S m := ⟨(c, q), h, hq⟩
  refine ⟨Finsupp.single x (1 : R), ?_, ?_⟩
  · exact congrArg Prod.fst (cover_single S m x)
  · exact congrArg Prod.snd (cover_single S m x)

variable (C) (N : ℤ)

/-- Stage `k` lives in degree `N + 1 - k`; stage zero is the zero module. -/
def stage : (k : ℕ) → Stage C (N + 1 - (k : ℤ))
  | 0 => ⟨Empty, 0, ⊤⟩
  | k + 1 => next (stage k) (N + 1 - ((k + 1 : ℕ) : ℤ))

abbrev M (k : ℕ) : Type := (stage C N k).T →₀ R

def D (k : ℕ) : M C N (k + 1) →ₗ[R] M C N k :=
  diff (stage C N k) (N + 1 - ((k + 1 : ℕ) : ℤ))

instance : Subsingleton (M C N 0) :=
  inferInstanceAs (Subsingleton (Empty →₀ R))

theorem D_comm (k : ℕ) (y : M C N (k + 1)) :
    (stage C N k).p (D C N k y) =
      C.d (N + 1 - ((k + 1 : ℕ) : ℤ)) (N + 1 - (k : ℤ)) ((stage C N (k + 1)).p y) :=
  next_comm (stage C N k) _ y

theorem D_D (k : ℕ) (y : M C N (k + 2)) : D C N k (D C N (k + 1) y) = 0 :=
  diff_mem (stage C N (k + 1)) (N + 1 - ((k + 2 : ℕ) : ℤ)) y

theorem D_lift (k : ℕ) (c : C.X (N + 1 - ((k + 1 : ℕ) : ℤ))) (q : M C N k)
    (h : C.d (N + 1 - ((k + 1 : ℕ) : ℤ)) (N + 1 - (k : ℤ)) c = (stage C N k).p q)
    (hq : q ∈ (stage C N k).Z) :
    ∃ y : M C N (k + 1), (stage C N (k + 1)).p y = c ∧ D C N k y = q :=
  next_lift (stage C N k) _ c q h hq

/-- Cycles lift to cycles. -/
theorem cycle_lift (k : ℕ) (c : C.X (N + 1 - ((k + 1 : ℕ) : ℤ)))
    (hc : C.d (N + 1 - ((k + 1 : ℕ) : ℤ)) (N + 1 - (k : ℤ)) c = 0) :
    ∃ y : M C N (k + 1), (stage C N (k + 1)).p y = c ∧ D C N k y = 0 :=
  D_lift C N k c 0 (hc.trans (map_zero _).symm) (Submodule.zero_mem _)

theorem p_surjective (hC : ∀ i > N, Subsingleton (C.X i)) (k : ℕ) :
    Function.Surjective (stage C N (k + 1)).p := by
  intro c
  have key : ∃ q : M C N k, q ∈ (stage C N k).Z ∧
      C.d (N + 1 - ((k + 1 : ℕ) : ℤ)) (N + 1 - (k : ℤ)) c = (stage C N k).p q := by
    cases k with
    | zero =>
      have := hC (N + 1 - ((0 : ℕ) : ℤ)) (by simp)
      exact ⟨0, Submodule.zero_mem _, Subsingleton.elim _ _⟩
    | succ j =>
      obtain ⟨q, hq, hd⟩ := cycle_lift C N j
        (C.d (N + 1 - ((j + 1 + 1 : ℕ) : ℤ)) (N + 1 - ((j + 1 : ℕ) : ℤ)) c)
        (congrArg (fun f => f.hom c) (C.d_comp_d (N + 1 - ((j + 1 + 1 : ℕ) : ℤ))
          (N + 1 - ((j + 1 : ℕ) : ℤ)) (N + 1 - (j : ℤ))))
      exact ⟨q, hd, hq.symm⟩
  obtain ⟨q, hq, hd⟩ := key
  obtain ⟨y, hy, _⟩ := D_lift C N k c q hd hq
  exact ⟨y, hy⟩

/-! ### The complex indexed by `ℤ` -/

def δ (a b : ℕ) : M C N a →ₗ[R] M C N b :=
  if h : b + 1 = a then by subst h; exact D C N b else 0

theorem δ_succ (b : ℕ) : δ C N (b + 1) b = D C N b := dif_pos rfl

theorem δ_δ (a b c : ℕ) (x : M C N a) : δ C N b c (δ C N a b x) = 0 := by
  by_cases h1 : b + 1 = a
  · by_cases h2 : c + 1 = b
    · subst h2
      subst h1
      rw [δ_succ, δ_succ]
      exact D_D C N c x
    · have : δ C N b c = 0 := dif_neg h2
      rw [this, LinearMap.zero_apply]
  · have : δ C N a b = 0 := dif_neg h1
    rw [this, LinearMap.zero_apply, map_zero]

def ρ (a : ℕ) (n : ℤ) : M C N a →ₗ[R] C.X n :=
  if h : N + 1 - (a : ℤ) = n then by subst h; exact (stage C N a).p else 0

theorem ρ_self (a : ℕ) : ρ C N a (N + 1 - (a : ℤ)) = (stage C N a).p := dif_pos rfl

/-- The stage used in degree `n`. -/
def κ (n : ℤ) : ℕ := (N + 1 - n).toNat

theorem κ_spec (n : ℤ) (h : n ≤ N) :
    κ N n = κ N (n + 1) + 1 ∧ n = N + 1 - (κ N n : ℤ) := by
  unfold κ
  omega

theorem κ_zero (n : ℤ) (h : ¬ n ≤ N) : κ N n = 0 := by
  unfold κ
  omega

def model : Cochains R where
  X n := ModuleCat.of R (M C N (κ N n))
  d i j := if i + 1 = j then ModuleCat.ofHom (δ C N (κ N i) (κ N j)) else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    have h1 : i + 1 = j := hij
    have h2 : j + 1 = k := hjk
    dsimp only
    rw [if_pos h1, if_pos h2]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact δ_δ C N _ _ _ x

theorem model_d (i j : ℤ) (h : i + 1 = j) (x : M C N (κ N i)) :
    (model C N).d i j x = δ C N (κ N i) (κ N j) x := by
  change ((if i + 1 = j then ModuleCat.ofHom (δ C N (κ N i) (κ N j)) else 0 :
    ModuleCat.of R (M C N (κ N i)) ⟶ ModuleCat.of R (M C N (κ N j)))).hom x = _
  rw [if_pos h]
  rfl

theorem comm_aux (hC : ∀ i > N, Subsingleton (C.X i)) (a b : ℕ) (n : ℤ)
    (ha : n ≤ N → a = b + 1 ∧ n = N + 1 - (a : ℤ)) (x : M C N a) :
    ρ C N b (n + 1) (δ C N a b x) = C.d n (n + 1) (ρ C N a n x) := by
  by_cases h : n ≤ N
  · obtain ⟨rfl, hn⟩ := ha h
    subst hn
    have e : N + 1 - ((b + 1 : ℕ) : ℤ) + 1 = N + 1 - (b : ℤ) := by omega
    rw [e, δ_succ, ρ_self, ρ_self]
    exact D_comm C N b x
  · have := hC (n + 1) (by omega)
    exact Subsingleton.elim _ _

def augmentation (hC : ∀ i > N, Subsingleton (C.X i)) : model C N ⟶ C where
  f n := ModuleCat.ofHom (ρ C N (κ N n) n)
  comm' i j hij := by
    have h1 : i + 1 = j := hij
    subst h1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change C.d i (i + 1) (ρ C N (κ N i) i x) =
      ρ C N (κ N (i + 1)) (i + 1) ((model C N).d i (i + 1) x)
    rw [model_d C N i (i + 1) rfl]
    exact (comm_aux C N hC _ _ i (κ_spec N i) x).symm

theorem exact_aux (a b c : ℕ) (n : ℤ)
    (ha : n ≤ N → a = b + 1 ∧ n = N + 1 - (a : ℤ)) (h0 : ¬ n ≤ N → a = 0)
    (hc : n ≤ N → c = a + 1) (x : M C N a) (hx : δ C N a b x = 0)
    (y : C.X (n - 1)) (hy : C.d (n - 1) n y = ρ C N a n x) :
    ∃ z : M C N c, δ C N c a z = x := by
  by_cases h : n ≤ N
  · obtain ⟨rfl, hn⟩ := ha h
    obtain rfl := hc h
    subst hn
    have e : N + 1 - ((b + 1 : ℕ) : ℤ) - 1 = N + 1 - ((b + 1 + 1 : ℕ) : ℤ) := by omega
    revert y
    rw [e]
    intro y hy
    rw [ρ_self] at hy
    rw [δ_succ] at hx
    obtain ⟨z, _, hz⟩ := D_lift C N (b + 1) y x hy hx
    exact ⟨z, by rw [δ_succ]; exact hz⟩
  · obtain rfl := h0 h
    exact ⟨0, Subsingleton.elim _ _⟩

theorem lift_aux (hC : ∀ i > N, Subsingleton (C.X i)) (a b : ℕ) (n : ℤ)
    (ha : n ≤ N → a = b + 1 ∧ n = N + 1 - (a : ℤ)) (c : C.X n) (hc : C.d n (n + 1) c = 0) :
    ∃ x : M C N a, δ C N a b x = 0 ∧ ρ C N a n x = c := by
  by_cases h : n ≤ N
  · obtain ⟨rfl, hn⟩ := ha h
    subst hn
    have e : N + 1 - ((b + 1 : ℕ) : ℤ) + 1 = N + 1 - (b : ℤ) := by omega
    rw [e] at hc
    obtain ⟨x, hx, hd⟩ := cycle_lift C N b c hc
    refine ⟨x, ?_, ?_⟩
    · rw [δ_succ]; exact hd
    · rw [ρ_self]; exact hx
  · have := hC n (by omega)
    exact ⟨0, map_zero _, Subsingleton.elim _ _⟩

theorem surj_aux (hC : ∀ i > N, Subsingleton (C.X i)) (a : ℕ) (n : ℤ)
    (ha : n ≤ N → ∃ b : ℕ, a = b + 1 ∧ n = N + 1 - (a : ℤ)) :
    Function.Surjective (ρ C N a n) := by
  intro c
  by_cases h : n ≤ N
  · obtain ⟨b, rfl, hn⟩ := ha h
    subst hn
    obtain ⟨x, hx⟩ := p_surjective C N hC b c
    exact ⟨x, by rw [ρ_self]; exact hx⟩
  · have := hC n (by omega)
    exact ⟨0, Subsingleton.elim _ _⟩

theorem quasi (hC : ∀ i > N, Subsingleton (C.X i)) : HA.isQuasiIso (augmentation C N hC) := by
  rw [HA.quasi_iff_cycle_criteria]
  constructor
  · intro n a ha hb
    obtain ⟨y, hy⟩ := hb
    rw [model_d C N n (n + 1) rfl] at ha
    have hc : n ≤ N → κ N (n - 1) = κ N n + 1 := by
      unfold κ
      omega
    obtain ⟨z, hz⟩ := exact_aux C N (κ N n) (κ N (n + 1)) (κ N (n - 1)) n
      (κ_spec N n) (κ_zero N n) hc a ha y hy
    refine ⟨z, ?_⟩
    rw [model_d C N (n - 1) n (by omega)]
    exact hz
  · intro n b hb
    obtain ⟨x, hx, hp⟩ := lift_aux C N hC (κ N n) (κ N (n + 1)) n (κ_spec N n) b hb
    refine ⟨x, ?_, 0, ?_⟩
    · rw [model_d C N n (n + 1) rfl]
      exact hx
    · change ρ C N (κ N n) n x + C.d (n - 1) n 0 = b
      rw [map_zero, add_zero]
      exact hp

/-- Bounded-above complexes admit bounded-above, degreewise surjective free resolutions. -/
theorem freeResolution_main (R : Type) [CommRing R] :
    ∀ (C : Cochains R) (N : ℤ), (∀ i > N, Subsingleton ↥(C.X i)) →
      ∃ (Q : Cochains R) (π : Q ⟶ C),
        (∀ i > N, Subsingleton ↥(Q.X i)) ∧ (∀ i, Module.Free R ↥(Q.X i)) ∧
          (∀ i, Function.Surjective (π.f i)) ∧ HA.isQuasiIso π := by
  intro C N hC
  refine ⟨model C N, augmentation C N hC, ?_, ?_, ?_, quasi C N hC⟩
  · intro i hi
    change Subsingleton (M C N (κ N i))
    rw [κ_zero N i (by omega)]
    infer_instance
  · intro i
    exact inferInstanceAs (Module.Free R ((stage C N (κ N i)).T →₀ R))
  · intro i
    refine surj_aux C N hC (κ N i) i (fun h => ?_)
    exact ⟨κ N (i + 1), κ_spec N i h⟩

end ImplicitAtlas.Full.DR.FreeResolution
