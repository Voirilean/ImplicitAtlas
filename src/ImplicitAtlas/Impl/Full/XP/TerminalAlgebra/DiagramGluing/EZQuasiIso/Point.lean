import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZQuasiIso.Toggle

/-!
# The Eilenberg–Zilber map for constant diagrams over a cone

For constant diagrams the restricted Eilenberg–Zilber map is bijective when the first family is a
single point, and it is a quasi-isomorphism when the first family consists of all chains below a
greatest element.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.XP.EZQ

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration ImplicitAtlas.Full.XP.EZ
open scoped Classical DirectSum TensorProduct

variable {R : Type} [CommRing R]

theorem diagram_eq_of {S : Type} [PartialOrder S] [Fintype S] (F G : Diagram R S)
    (h1 : F.obj = G.obj) (h2 : HEq @F.map @G.map) : F = G := by
  cases F
  cases G
  cases h1
  cases h2
  rfl

theorem tensorIn_castX (A B : ComplexOf R) (n x x' y y' : ℤ) (hx : x = x') (hy : y = y')
    (h : x + y = n) (h' : x' + y' = n) (a : A.X x) (b : B.X y) :
    tensorIn A B n x' y' h' (castX A hx a ⊗ₜ[R] castX B hy b) =
      tensorIn A B n x y h (a ⊗ₜ[R] b) := by
  subst hx hy
  rw [castX_self, castX_self]

/-- A linear map out of the total space, given summand by summand. -/
def fromFlags {S : Type} [PartialOrder S] [Fintype S] (K : Diagram R S) (q : ℤ)
    {W : Type} [AddCommGroup W] [Module R W]
    (f : ∀ (p : ℕ) (σ : BarFlag S p), (flagValue K σ).X (q + (p : ℤ)) →ₗ[R] W) :
    flagSum K q →ₗ[R] W :=
  DirectSum.toModule R ℕ W fun p => DirectSum.toModule R (BarFlag S p) W fun σ => f p σ

theorem fromFlags_gen {S : Type} [PartialOrder S] [Fintype S] (K : Diagram R S) (q : ℤ)
    {W : Type} [AddCommGroup W] [Module R W]
    (f : ∀ (p : ℕ) (σ : BarFlag S p), (flagValue K σ).X (q + (p : ℤ)) →ₗ[R] W) (p : ℕ)
    (σ : BarFlag S p) (v : (flagValue K σ).X (q + (p : ℤ))) :
    fromFlags K q f (gen K p q σ v) = f p σ v := by
  unfold fromFlags
  change DirectSum.toModule R ℕ W _ (DirectSum.lof R ℕ (fun r => flagColumn K r (q + (r : ℤ))) p
    (DirectSum.lof R (BarFlag S p) (fun τ => ↥((flagValue K τ).X (q + (p : ℤ)))) σ v)) = _
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]

theorem res_congr_ac {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S)
    {Y Y' : Finset S → Prop} (e : Y = Y') (hY : Cvx Y) (hY' : Cvx Y')
    (h : Ac (resCx F Y' hY')) : Ac (resCx F Y hY) := by
  subst e
  exact h

/-- Chains inside `P`. -/
def Dn {S : Type} [PartialOrder S] [Fintype S] (P : Finset S) (s : Finset S) : Prop :=
  Chn s ∧ s ⊆ P

theorem cvx_Dn {S : Type} [PartialOrder S] [Fintype S] (P : Finset S) : Cvx (Dn P) :=
  fun _ _ _ hst htu hs hu => ⟨hu.1.mono (hs.1.1.mono hst) htu, htu.trans hu.2⟩

section Point

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
  (M N : ComplexOf R)

theorem const_tensor : (Diagram.const (S := S) M).tensor (Diagram.const (S := T) N) =
    Diagram.const (S := S × T) (tensorCx M N) := by
  refine diagram_eq_of _ _ rfl (heq_of_eq ?_)
  funext a b c d h i l r
  exact tensorMap_id M N

/-- The only lattice path with no steps in the first direction. -/
def pi0 (q : ℕ) : LatticePath 0 q where
  pos k := (0, ⟨k.val, by omega⟩)
  start := rfl
  stop := Prod.ext rfl (Fin.ext (by simp))
  step _ := Or.inr ⟨rfl, rfl⟩

theorem eq_pi0 {q : ℕ} (π : LatticePath 0 q) : π = pi0 q := by
  have h : π.pos = (pi0 q).pos := by
    funext k
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have := (π.pos k).1.isLt
      change (π.pos k).1.val = 0
      omega
    · rw [pos_snd_val]
      have := (sv_le π (show k.val ≤ 0 + q by omega)).2.1
      change k.val - sv π k.val = k.val
      omega
  cases π
  change _ = _ at h
  subst h
  rfl

theorem invCount_zero {q : ℕ} (π : LatticePath 0 q) : π.invCount = 0 := by
  unfold LatticePath.invCount
  refine Finset.sum_eq_zero fun k _ => ?_
  have := (π.pos k.castSucc).1.isLt
  split_ifs <;> omega

theorem exchange_sq (a b : Fin 2) : exchangeSign R a b * exchangeSign R a b = 1 := by
  unfold exchangeSign
  split_ifs <;> ring

/-- Generators of the total complex of the tensor product of two constant diagrams. -/
def genT (p : ℕ) (n : ℤ) (ρ : BarFlag (S × T) p) :
    tensorTerm M N (n + (p : ℤ)) →ₗ[R]
      flagSum ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) n :=
  gen ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) p n ρ

theorem genT_congr {p p' : ℕ} (h : p = p') (n : ℤ) (ρ : BarFlag (S × T) p)
    (ρ' : BarFlag (S × T) p') (hρ : ∀ k : Fin (p + 1), ρ' (Fin.cast (by omega) k) = ρ k)
    (x y : ℤ) (h1 : x + y = n + (p : ℤ)) (h2 : x + y = n + (p' : ℤ)) (w : M.X x ⊗[R] N.X y) :
    genT M N p n ρ (tensorIn M N (n + (p : ℤ)) x y h1 w) =
      genT M N p' n ρ' (tensorIn M N (n + (p' : ℤ)) x y h2 w) := by
  subst h
  have : ρ' = ρ := DFunLike.ext _ _ fun k => by simpa using hρ k
  subst this
  rfl

theorem term_const (c d : S × T) (hcd : c ≤ d) (u v : ℤ) (x : M.X u) (y : N.X v) (m : ℕ)
    (ρ : BarFlag (S × T) m) (hl : c ≤ ρ 0) (hr : ρ (Fin.last m) ≤ d) (n : ℤ)
    (h : u + v = n + (m : ℤ)) :
    term (Diagram.const (S := S) M) (Diagram.const (S := T) N) c d hcd u v x y m ρ hl hr n h =
      genT M N m n ρ (tensorIn M N (n + (m : ℤ)) u v h (x ⊗ₜ[R] y)) := by
  have e : (((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)).map hcd
      (ρ.monotone (Fin.zero_le _)) hl hr).f (n + (m : ℤ))
        (tensorIn M N (n + (m : ℤ)) u v h (x ⊗ₜ[R] y)) =
      tensorIn M N (n + (m : ℤ)) u v h (x ⊗ₜ[R] y) :=
    congrArg (fun f : tensorCx M N ⟶ tensorCx M N =>
      f.f (n + (m : ℤ)) (tensorIn M N (n + (m : ℤ)) u v h (x ⊗ₜ[R] y))) (tensorMap_id M N)
  exact congrArg (fun z => genT M N m n ρ z) e

theorem ezBilin_point (m : S) (q : ℕ) (τ : BarFlag T q) (n i j : ℤ) (h : i + j = n)
    (a : M.X (i + ((0 : ℕ) : ℤ))) (b : N.X (j + (q : ℤ))) :
    ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h
        (gen (Diagram.const M) 0 i (vertexFlag m) a) (gen (Diagram.const N) q j τ b) =
      exchangeSign R (parityOf i) (parityOf (q : ℤ)) •
        genT M N (0 + q) n ((pi0 q).flag (vertexFlag m) τ)
          (tensorIn M N (n + ((0 + q : ℕ) : ℤ)) (i + ((0 : ℕ) : ℤ)) (j + (q : ℤ))
            (by push_cast; omega) (a ⊗ₜ[R] b)) := by
  have h' : i + ((0 : ℕ) : ℤ) + (j + (q : ℤ)) = n + ((0 + q : ℕ) : ℤ) := by
    push_cast
    omega
  refine (ez_gen (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h
    (vertexFlag m) τ a b).trans ?_
  refine (ez_term (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h
    (vertexFlag m) τ a b h').trans ?_
  rw [Finset.sum_eq_single (pi0 q)]
  · rw [invCount_zero, pow_zero, mul_one]
    exact congrArg _ (term_const M N _ _ _ _ _ a b _ _ _ _ _ h')
  · exact fun π _ hπ => absurd (eq_pi0 π) hπ
  · exact fun hπ => absurd (Finset.mem_univ _) hπ

/-- The second projections of a chain whose first projections are constant. -/
def sndFlag (m : S) {p : ℕ} (ρ : BarFlag (S × T) p) (h : ∀ k, (ρ k).1 = m) : BarFlag T p :=
  OrderEmbedding.ofStrictMono (fun k => (ρ k).2) fun a b hab => by
    have h1 := ρ.strictMono hab
    exact lt_of_le_of_ne h1.le.2 fun e => h1.ne (Prod.ext ((h a).trans (h b).symm) e)

/-- The inclusion of a summand of the tensor product of the two total complexes. -/
def tin (n i j : ℤ) (h : i + j = n) :
    flagSum (Diagram.const (S := S) M) i ⊗[R] flagSum (Diagram.const (S := T) N) j →ₗ[R]
      tensorTerm (totalDiagram (Diagram.const (S := S) M))
        (totalDiagram (Diagram.const (S := T) N)) n :=
  tensorIn (totalDiagram (Diagram.const (S := S) M))
    (totalDiagram (Diagram.const (S := T) N)) n i j h

/-- The inverse of the Eilenberg–Zilber map on one summand. -/
def Lsum (m : S) (n : ℤ) (p : ℕ) (ρ : BarFlag (S × T) p) :
    tensorTerm M N (n + (p : ℤ)) →ₗ[R]
      tensorTerm (totalDiagram (Diagram.const (S := S) M))
        (totalDiagram (Diagram.const (S := T) N)) n :=
  if h : ∀ k, (ρ k).1 = m then
    DirectSum.toModule R (TensorIdx (n + (p : ℤ))) _ fun ij =>
      exchangeSign R (parityOf ij.1.1) (parityOf (p : ℤ)) •
        (tin M N n ij.1.1 (ij.1.2 - (p : ℤ)) (by have := ij.2; omega)).comp
          (TensorProduct.map
            ((gen (Diagram.const (S := S) M) 0 ij.1.1 (vertexFlag m)).comp
              (castX M (show ij.1.1 = ij.1.1 + ((0 : ℕ) : ℤ) by simp)))
            ((gen (Diagram.const (S := T) N) p (ij.1.2 - (p : ℤ)) (sndFlag m ρ h)).comp
              (castX N (show ij.1.2 = ij.1.2 - (p : ℤ) + (p : ℤ) by omega))))
  else 0

theorem Lsum_in (m : S) (n : ℤ) (p : ℕ) (ρ : BarFlag (S × T) p) (h : ∀ k, (ρ k).1 = m)
    (x y : ℤ) (hxy : x + y = n + (p : ℤ)) (hxy' : x + (y - (p : ℤ)) = n) (a : M.X x)
    (b : N.X y) (ex : x = x + ((0 : ℕ) : ℤ)) (ey : y = y - (p : ℤ) + (p : ℤ)) :
    Lsum M N m n p ρ (tensorIn M N (n + (p : ℤ)) x y hxy (a ⊗ₜ[R] b)) =
      exchangeSign R (parityOf x) (parityOf (p : ℤ)) •
        tin M N n x (y - (p : ℤ)) hxy'
          (gen (Diagram.const (S := S) M) 0 x (vertexFlag m) (castX M ex a) ⊗ₜ[R]
            gen (Diagram.const (S := T) N) p (y - (p : ℤ)) (sndFlag m ρ h) (castX N ey b)) := by
  unfold Lsum
  rw [dif_pos h]
  change DirectSum.toModule R (TensorIdx (n + (p : ℤ))) _ _
    (DirectSum.lof R (TensorIdx (n + (p : ℤ))) (fun ij => M.X ij.1.1 ⊗[R] N.X ij.1.2)
      ⟨(x, y), hxy⟩ (a ⊗ₜ[R] b)) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- The candidate inverse of the Eilenberg–Zilber map over a point. -/
def Lmap (m : S) (n : ℤ) :
    flagSum ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) n →ₗ[R]
      tensorTerm (totalDiagram (Diagram.const (S := S) M))
        (totalDiagram (Diagram.const (S := T) N)) n :=
  fromFlags ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) n
    fun p ρ => Lsum M N m n p ρ

set_option maxHeartbeats 1000000 in
theorem Lmap_gen (m : S) (n : ℤ) (p : ℕ) (ρ : BarFlag (S × T) p)
    (c : tensorTerm M N (n + (p : ℤ))) :
    Lmap M N m n (genT M N p n ρ c) = Lsum M N m n p ρ c := by
  exact fromFlags_gen ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) n
    (fun p ρ => Lsum M N m n p ρ) p ρ c

theorem verts_vertexFlag (m : S) : verts (vertexFlag m) = {m} := by
  ext x
  rw [mem_verts, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, rfl⟩

theorem fst_of_point (m : S) (Q : Finset T) {p : ℕ} (ρ : BarFlag (S × T) p)
    (hρ : pr (Dn {m}) (Dn Q) (verts ρ)) : ∀ k, (ρ k).1 = m := by
  intro k
  have : (ρ k).1 ∈ (verts ρ).image Prod.fst :=
    Finset.mem_image_of_mem _ ((mem_verts ρ _).2 ⟨k, rfl⟩)
  exact Finset.mem_singleton.1 (hρ.2.1.2 this)

theorem ez_L (m : S) (Q : Finset T) (n : ℤ)
    (g : flagSum ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) n) :
    ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n (Lmap M N m n
        (proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
          (pr (Dn {m}) (Dn Q)) n g)) =
      proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n g := by
  have key : (ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n).comp
      ((Lmap M N m n).comp (proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n)) =
      proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n := by
    refine sum_ext _ fun p ρ c => ?_
    simp only [LinearMap.comp_apply]
    rw [proj_gen]
    split_ifs with hρ
    swap
    · simp only [map_zero]
    have h1 := fst_of_point m Q ρ hρ
    have key2 : (ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n).comp
        (Lsum M N m n p ρ) = genT M N p n ρ := by
      refine tensor_ext (A := M) (B := N) fun x y hxy a b => ?_
      have hxy' : x + (y - (p : ℤ)) = n := by omega
      have ex : x = x + ((0 : ℕ) : ℤ) := by simp
      have ey : y = y - (p : ℤ) + (p : ℤ) := by omega
      have e2 : ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n
          (tin M N n x (y - (p : ℤ)) hxy'
            (gen (Diagram.const (S := S) M) 0 x (vertexFlag m) (castX M ex a) ⊗ₜ[R]
              gen (Diagram.const (S := T) N) p (y - (p : ℤ)) (sndFlag m ρ h1) (castX N ey b))) =
          ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n x (y - (p : ℤ)) hxy'
            (gen (Diagram.const (S := S) M) 0 x (vertexFlag m) (castX M ex a))
            (gen (Diagram.const (S := T) N) p (y - (p : ℤ)) (sndFlag m ρ h1) (castX N ey b)) :=
        ez_bil (Diagram.const (S := S) M) (Diagram.const (S := T) N) n x (y - (p : ℤ)) hxy' _ _
      rw [LinearMap.comp_apply, Lsum_in M N m n p ρ h1 x y hxy hxy' a b ex ey, map_smul, e2,
        ezBilin_point, smul_smul, exchange_sq, one_smul]
      have h3 : x + ((0 : ℕ) : ℤ) + (y - (p : ℤ) + (p : ℤ)) = n + (p : ℤ) := by
        push_cast
        omega
      have h4 : x + ((0 : ℕ) : ℤ) + (y - (p : ℤ) + (p : ℤ)) = n + ((0 + p : ℕ) : ℤ) := by
        push_cast
        omega
      refine (genT_congr M N (show 0 + p = p by omega) n _ ρ (fun k => ?_) _ _ h4 h3 _).trans ?_
      · exact Prod.ext (h1 _) rfl
      · exact congrArg _ (tensorIn_castX M N _ x _ y _ ex ey hxy h3 a b)
    change ezMap _ _ n (Lmap M N m n (genT M N p n ρ c)) = genT M N p n ρ c
    rw [Lmap_gen]
    exact LinearMap.congr_fun key2 c
  exact LinearMap.congr_fun key g

theorem tgen_congr (m : S) {n i j i' j' : ℤ} {q q' : ℕ} (h : i + j = n) (h' : i' + j' = n)
    (hi : i' = i) (hj : j' = j) (hq : q' = q) (τ : BarFlag T q) (τ' : BarFlag T q')
    (hτ : ∀ k : Fin (q + 1), τ' (Fin.cast (by omega) k) = τ k)
    (a : M.X (i + ((0 : ℕ) : ℤ))) (b : N.X (j + (q : ℤ)))
    (e1 : i + ((0 : ℕ) : ℤ) = i' + ((0 : ℕ) : ℤ)) (e2 : j + (q : ℤ) = j' + (q' : ℤ)) :
    tin M N n i' j' h' (gen (Diagram.const (S := S) M) 0 i' (vertexFlag m) (castX M e1 a) ⊗ₜ[R]
        gen (Diagram.const (S := T) N) q' j' τ' (castX N e2 b)) =
      tin M N n i j h (gen (Diagram.const (S := S) M) 0 i (vertexFlag m) a ⊗ₜ[R]
        gen (Diagram.const (S := T) N) q j τ b) := by
  subst hi hj hq
  have : τ' = τ := DFunLike.ext _ _ fun k => by simpa using hτ k
  subst this
  rw [castX_self, castX_self]

theorem point_flag (m : S) (p : ℕ) (σ : BarFlag S p) (h : Dn {m} (verts σ)) :
    p = 0 ∧ ∀ k, σ k = m := by
  have h1 := Finset.card_le_card h.2
  rw [card_verts, Finset.card_singleton] at h1
  exact ⟨by omega, fun k => Finset.mem_singleton.1 (h.2 ((mem_verts σ _).2 ⟨k, rfl⟩))⟩

theorem L_ez (m : S) (Q : Finset T) (n i j : ℤ) (h : i + j = n)
    (g1 : flagSum (Diagram.const (S := S) M) i) (g2 : flagSum (Diagram.const (S := T) N) j) :
    Lmap M N m n (ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h
        (proj (Diagram.const (S := S) M) (Dn {m}) i g1)
        (proj (Diagram.const (S := T) N) (Dn Q) j g2)) =
      tin M N n i j h (proj (Diagram.const (S := S) M) (Dn {m}) i g1 ⊗ₜ[R]
        proj (Diagram.const (S := T) N) (Dn Q) j g2) := by
  have key : ((ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h).compr₂
        (Lmap M N m n)).compl₁₂ (proj (Diagram.const (S := S) M) (Dn {m}) i)
          (proj (Diagram.const (S := T) N) (Dn Q) j) =
      ((TensorProduct.mk R _ _).compr₂ (tin M N n i j h)).compl₁₂
        (proj (Diagram.const (S := S) M) (Dn {m}) i)
          (proj (Diagram.const (S := T) N) (Dn Q) j) := by
    refine sum_ext _ fun p σ a => sum_ext _ fun q τ b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, TensorProduct.mk_apply]
    rw [proj_gen, proj_gen]
    by_cases hσ : Dn {m} (verts σ)
    swap
    · rw [if_neg hσ, LinearMap.map_zero₂, map_zero, TensorProduct.zero_tmul, map_zero]
    by_cases hτ : Dn Q (verts τ)
    swap
    · rw [if_neg hτ, TensorProduct.tmul_zero,
        LinearMap.map_zero (ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N)
          n i j h _), map_zero, map_zero]
    rw [if_pos hσ, if_pos hτ]
    obtain ⟨rfl, hm⟩ := point_flag m p σ hσ
    have : σ = vertexFlag m := DFunLike.ext _ _ fun k => hm k
    subst this
    have h0 : ∀ k, ((pi0 q).flag (vertexFlag m) τ k).1 = m := fun _ => rfl
    have h' : i + ((0 : ℕ) : ℤ) + (j + (q : ℤ)) = n + ((0 + q : ℕ) : ℤ) := by
      push_cast
      omega
    have h'' : i + ((0 : ℕ) : ℤ) + (j + (q : ℤ) - ((0 + q : ℕ) : ℤ)) = n := by
      push_cast
      omega
    have ex : i + ((0 : ℕ) : ℤ) = i + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) := by simp
    have ey : j + (q : ℤ) = j + (q : ℤ) - ((0 + q : ℕ) : ℤ) + ((0 + q : ℕ) : ℤ) := by omega
    rw [ezBilin_point, map_smul, Lmap_gen, Lsum_in M N m n (0 + q) _ h0 _ _ h' h'' a b ex ey,
      smul_smul]
    have sgn : exchangeSign R (parityOf i) (parityOf (q : ℤ)) *
        exchangeSign R (parityOf (i + ((0 : ℕ) : ℤ))) (parityOf ((0 + q : ℕ) : ℤ)) = 1 := by
      rw [show i + ((0 : ℕ) : ℤ) = i by simp, show ((0 + q : ℕ) : ℤ) = (q : ℤ) by simp]
      exact exchange_sq _ _
    rw [sgn, one_smul]
    exact tgen_congr M N m (q' := 0 + q) (i' := i + ((0 : ℕ) : ℤ))
      (j' := j + (q : ℤ) - ((0 + q : ℕ) : ℤ)) h h'' (by simp) (by push_cast; omega) (by omega) τ
      (sndFlag m ((pi0 q).flag (vertexFlag m) τ) h0) (fun k => rfl) a b ex ey
  exact LinearMap.congr_fun (LinearMap.congr_fun key g1) g2

theorem proj_L (m : S) (Q : Finset T) (n : ℤ)
    (g : flagSum ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N)) n) :
    tlin (A := totalDiagram (Diagram.const (S := S) M))
        (B := totalDiagram (Diagram.const (S := T) N))
        (A' := totalDiagram (Diagram.const (S := S) M))
        (B' := totalDiagram (Diagram.const (S := T) N))
        (fun i => proj (Diagram.const (S := S) M) (Dn {m}) i)
        (fun j => proj (Diagram.const (S := T) N) (Dn Q) j) n
        (Lmap M N m n (proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
          (pr (Dn {m}) (Dn Q)) n g)) =
      Lmap M N m n (proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n g) := by
  have key : (tlin (A := totalDiagram (Diagram.const (S := S) M))
        (B := totalDiagram (Diagram.const (S := T) N))
        (A' := totalDiagram (Diagram.const (S := S) M))
        (B' := totalDiagram (Diagram.const (S := T) N))
        (fun i => proj (Diagram.const (S := S) M) (Dn {m}) i)
        (fun j => proj (Diagram.const (S := T) N) (Dn Q) j) n).comp
      ((Lmap M N m n).comp (proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n)) =
      (Lmap M N m n).comp (proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n) := by
    refine sum_ext _ fun p ρ c => ?_
    simp only [LinearMap.comp_apply]
    rw [proj_gen]
    split_ifs with hρ
    swap
    · simp only [map_zero]
    have h1 := fst_of_point m Q ρ hρ
    have key2 : (tlin (A := totalDiagram (Diagram.const (S := S) M))
          (B := totalDiagram (Diagram.const (S := T) N))
          (A' := totalDiagram (Diagram.const (S := S) M))
          (B' := totalDiagram (Diagram.const (S := T) N))
          (fun i => proj (Diagram.const (S := S) M) (Dn {m}) i)
          (fun j => proj (Diagram.const (S := T) N) (Dn Q) j) n).comp (Lsum M N m n p ρ) =
        Lsum M N m n p ρ := by
      refine tensor_ext (A := M) (B := N) fun x y hxy a b => ?_
      have hxy' : x + (y - (p : ℤ)) = n := by omega
      have ex : x = x + ((0 : ℕ) : ℤ) := by simp
      have ey : y = y - (p : ℤ) + (p : ℤ) := by omega
      rw [LinearMap.comp_apply, Lsum_in M N m n p ρ h1 x y hxy hxy' a b ex ey, map_smul]
      refine congrArg (fun z => exchangeSign R (parityOf x) (parityOf (p : ℤ)) • z) ?_
      refine (tlin_in (A := totalDiagram (Diagram.const (S := S) M))
        (B := totalDiagram (Diagram.const (S := T) N))
        (A' := totalDiagram (Diagram.const (S := S) M))
        (B' := totalDiagram (Diagram.const (S := T) N)) _ _ n x (y - (p : ℤ)) hxy' _ _).trans ?_
      have hA : Dn {m} (verts (vertexFlag m)) :=
        ⟨chn_verts _, le_of_eq (verts_vertexFlag m)⟩
      have hB : Dn Q (verts (sndFlag m ρ h1)) := by
        refine ⟨chn_verts _, fun z hz => ?_⟩
        obtain ⟨k, rfl⟩ := (mem_verts _ z).1 hz
        refine hρ.2.2.2 (Finset.mem_image.2 ⟨ρ k, (mem_verts ρ _).2 ⟨k, rfl⟩, rfl⟩)
      refine congrArg₂ (fun u v => tin M N n x (y - (p : ℤ)) hxy' (u ⊗ₜ[R] v)) ?_ ?_
      · exact (proj_gen _ _ _ _ _ _).trans (if_pos hA)
      · exact (proj_gen _ _ _ _ _ _).trans (if_pos hB)
    change tlin _ _ n (Lmap M N m n (genT M N p n ρ c)) = Lmap M N m n (genT M N p n ρ c)
    rw [Lmap_gen]
    exact LinearMap.congr_fun key2 c
  exact LinearMap.congr_fun key g

/-- Over a point the Eilenberg–Zilber map is bijective. -/
theorem E_point (m : S) (Q : Finset T) :
    E (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Dn {m}) (Dn Q)
      (cvx_Dn _) (cvx_Dn _) := by
  have L_tval : ∀ (n : ℤ) (z : tensorTerm (resCx (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _))
      (resCx (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _)) n),
      Lmap M N m n (ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n
        (tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n z)) =
      tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n z := by
    intro n z
    have key : (Lmap M N m n).comp ((ezMap (Diagram.const (S := S) M)
          (Diagram.const (S := T) N) n).comp
          (tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n)) =
        tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n := by
      refine tensor_ext fun i j h a b => ?_
      set a' := val (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _) i a with ha'
      set b' := val (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _) j b with hb'
      have e1 : tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n
          (tensorIn (resCx (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _))
            (resCx (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _)) n i j h (a ⊗ₜ[R] b)) =
          tin M N n i j h (a' ⊗ₜ[R] b') := tlin_in _ _ _ _ _ _ _ _
      have e2 : ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n
          (tin M N n i j h (a' ⊗ₜ[R] b')) =
          ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h a' b' :=
        ez_bil _ _ n i j h _ _
      have pa : proj (Diagram.const (S := S) M) (Dn {m}) i a' = a' := proj_val _ (cvx_Dn _) i a
      have pb : proj (Diagram.const (S := T) N) (Dn Q) j b' = b' := proj_val _ (cvx_Dn _) j b
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e1, e2, ← pa, ← pb]
      exact L_ez M N m Q n i j h a' b'
    exact LinearMap.congr_fun key z
  refine cx_of_bij _ fun n => ⟨fun z1 z2 hz => ?_, fun y => ?_⟩
  · have h1 : ∀ z, val _ (pr (Dn {m}) (Dn Q)) (cvx_pr (cvx_Dn _) (cvx_Dn _)) n
        ((ezY (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Dn {m}) (Dn Q)
          (cvx_Dn _) (cvx_Dn _)).f n z) =
        ezMap _ _ n (tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n z) := fun z =>
      val_ezY _ _ _ _ _ _ n z
    have h2 : tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n z1 =
        tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n z2 := by
      rw [← L_tval n z1, ← L_tval n z2, ← h1, ← h1, hz]
    have h3 : ∀ z : tensorTerm (resCx (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _))
        (resCx (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _)) n,
        tlin (A := totalDiagram (Diagram.const (S := S) M))
          (B := totalDiagram (Diagram.const (S := T) N))
          (A' := resCx (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _))
          (B' := resCx (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _))
          (fun i => res (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _) i)
          (fun j => res (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _) j) n
          (tval _ _ (Dn {m}) (Dn Q) (cvx_Dn _) (cvx_Dn _) n z) = z := by
      intro z
      unfold tval
      rw [tlin_tlin]
      exact tlin_id _ _ (fun i a => res_val _ (cvx_Dn _) i a)
        (fun j b => res_val _ (cvx_Dn _) j b) n z
    have h4 := h3 z1
    rw [h2, h3] at h4
    exact h4.symm
  · set g := val _ (pr (Dn {m}) (Dn Q)) (cvx_pr (cvx_Dn _) (cvx_Dn _)) n y with hg
    have pg : proj ((Diagram.const (S := S) M).tensor (Diagram.const (S := T) N))
        (pr (Dn {m}) (Dn Q)) n g = g := proj_val _ _ n y
    refine ⟨tlin (A := totalDiagram (Diagram.const (S := S) M))
        (B := totalDiagram (Diagram.const (S := T) N))
        (A' := resCx (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _))
        (B' := resCx (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _))
        (fun i => res (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _) i)
        (fun j => res (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _) j) n (Lmap M N m n g), ?_⟩
    apply val_inj _ (cvx_pr (cvx_Dn _) (cvx_Dn _))
    refine (val_ezY _ _ _ _ _ _ n _).trans ?_
    have e : tval (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Dn {m}) (Dn Q)
        (cvx_Dn _) (cvx_Dn _) n
          (tlin (A := totalDiagram (Diagram.const (S := S) M))
            (B := totalDiagram (Diagram.const (S := T) N))
            (A' := resCx (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _))
            (B' := resCx (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _))
            (fun i => res (Diagram.const (S := S) M) (Dn {m}) (cvx_Dn _) i)
            (fun j => res (Diagram.const (S := T) N) (Dn Q) (cvx_Dn _) j) n (Lmap M N m n g)) =
        Lmap M N m n g := by
      unfold tval
      rw [tlin_tlin]
      refine (tlin_congr (β' := fun j => proj (Diagram.const (S := T) N) (Dn Q) j)
        (α' := fun i => proj (Diagram.const (S := S) M) (Dn {m}) i)
        (fun i a => val_res _ (cvx_Dn _) i a) (fun j b => val_res _ (cvx_Dn _) j b) n _).trans ?_
      have := proj_L M N m Q n g
      rwa [pg] at this
    refine (congrArg _ e).trans ?_
    have := ez_L M N m Q n g
    rwa [pg] at this

/-- Over a finite poset with a greatest element the Eilenberg–Zilber map of constant diagrams is
a quasi-isomorphism. -/
theorem E_cone (m : S) (P : Finset S) (hm : m ∈ P) (htop : ∀ x ∈ P, x ≤ m) (Q : Finset T) :
    E (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Dn P) (Dn Q)
      (cvx_Dn _) (cvx_Dn _) := by
  let Y' : Finset S → Prop := fun s => Dn P s ∧ s ≠ {m}
  have cY : Cvx Y' := by
    intro s t u hst htu hs hu
    refine ⟨cvx_Dn P s t u hst htu hs.1 hu.1, fun e => hs.2 ?_⟩
    obtain ⟨x, hx⟩ := hs.1.1.1
    have h1 : ∀ y ∈ s, y = m := fun y hy => Finset.mem_singleton.1 (e ▸ hst hy)
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, h1⟩
    exact h1 x hx ▸ hx
  have other : ∀ s, Y' s → ∃ x ∈ s, x ≠ m := by
    intro s hs
    by_contra hc
    push_neg at hc
    obtain ⟨x, hx⟩ := hs.1.1.1
    exact hs.2 (Finset.eq_singleton_iff_unique_mem.2 ⟨hc x hx ▸ hx, hc⟩)
  have d : Dec (Dn {m}) Y' (Dn P) := by
    have single : ∀ s : Finset S, Dn {m} s → s = {m} := by
      intro s hs
      obtain ⟨x, hx⟩ := hs.1.1
      have h1 : ∀ y ∈ s, y = m := fun y hy => Finset.mem_singleton.1 (hs.2 hy)
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨h1 x hx ▸ hx, h1⟩
    refine ⟨fun s => ⟨fun hs => ?_, fun h => ?_⟩, fun s h h' => h'.2 (single s h),
      fun s t hts h ht => ⟨ht.1, hts.trans h.2⟩⟩
    · by_cases e : s = {m}
      · refine Or.inl ⟨hs.1, ?_⟩
        rw [e]
      · exact Or.inr ⟨hs, e⟩
    · rcases h with h | h
      · refine ⟨h.1, h.2.trans ?_⟩
        intro y hy
        rw [Finset.mem_singleton.1 hy]
        exact hm
      · exact h.1
  refine E_midL _ _ (cvx_Dn {m}) cY (cvx_Dn P) (cvx_Dn Q) d (E_point M N m Q) ?_
  refine cx_of_ac _ ?_ ?_
  · refine ac_tensor_toggle M _ (w := m) Y' cY (fun s h => h.1.1) ?_ ?_
    · intro s hs
      obtain ⟨x, hx, hxm⟩ := other s hs
      have hx' : x ∈ s.erase m := Finset.mem_erase.2 ⟨hxm, hx⟩
      have res : (s.erase m).Nonempty ∧ Y' (s.erase m) := by
        refine ⟨⟨x, hx'⟩, ⟨hs.1.1.mono ⟨x, hx'⟩ (Finset.erase_subset _ _),
          (Finset.erase_subset _ _).trans hs.1.2⟩, fun e => ?_⟩
        have : m ∈ s.erase m := by
          rw [e]
          exact Finset.mem_singleton_self _
        exact (Finset.mem_erase.1 this).1 rfl
      convert res
    · intro s hs
      obtain ⟨x, hx, hxm⟩ := other s hs
      have res : Y' (insert m s) := by
        refine ⟨⟨⟨⟨x, Finset.mem_insert_of_mem hx⟩, ?_⟩, Finset.insert_subset hm hs.1.2⟩,
          fun e => hxm ?_⟩
        · rw [Finset.coe_insert]
          exact hs.1.1.2.insert fun y hy _ => Or.inr (htop y (hs.1.2 hy))
        · have : x ∈ insert m s := Finset.mem_insert_of_mem hx
          rw [e] at this
          exact Finset.mem_singleton.1 this
      convert res
  · have e : pr Y' (Dn Q) = Below m (P ×ˢ Q) := by
      funext s
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · refine ⟨h.1, fun x hx => Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
        · exact h.2.1.1.2 (Finset.mem_image.2 ⟨x, hx, rfl⟩)
        · exact h.2.2.2 (Finset.mem_image.2 ⟨x, hx, rfl⟩)
        · obtain ⟨z, hz, hzm⟩ := other _ h.2.1
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          exact ⟨x, hx, hzm⟩
      · obtain ⟨x, hx, hxm⟩ := h.2.2
        have img : Chn (s.image Prod.fst) ∧ Chn (s.image Prod.snd) := by
          refine ⟨⟨⟨x.1, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, fun a ha b hb _ => ?_⟩,
            ⟨⟨x.2, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, fun a ha b hb _ => ?_⟩⟩
          all_goals
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
            by_cases huv : u = v
            · subst huv
              exact Or.inl le_rfl
            rcases h.1.2 hu hv huv with c | c
          exacts [Or.inl c.1, Or.inr c.1, Or.inl c.2, Or.inr c.2]
        refine ⟨h.1, ⟨⟨img.1, fun a ha => ?_⟩, fun e => hxm ?_⟩, img.2, fun a ha => ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
          exact (Finset.mem_product.1 (h.2.1 hu)).1
        · have : x.1 ∈ s.image Prod.fst := Finset.mem_image.2 ⟨x, hx, rfl⟩
          rw [e] at this
          exact Finset.mem_singleton.1 this
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
          exact (Finset.mem_product.1 (h.2.1 hu)).2
    have hW : ∀ x ∈ P ×ˢ Q, x.1 ≤ m ∧ (m, x.2) ∈ P ×ˢ Q := by
      intro x hx
      have h := Finset.mem_product.1 hx
      exact ⟨htop _ h.1, Finset.mem_product.2 ⟨hm, h.2⟩⟩
    have key : Ac (resCx (Diagram.const (S := S × T) (tensorCx M N)) (pr Y' (Dn Q))
        (cvx_pr cY (cvx_Dn Q))) :=
      res_congr_ac _ e _ (cvx_below m _) (ac_below (tensorCx M N) m (P ×ˢ Q) hW (cvx_below m _))
    rw [← const_tensor] at key
    exact key

end Point

end ImplicitAtlas.Full.XP.EZQ
