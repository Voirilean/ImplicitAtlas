import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

/-!
# Subposet inclusion and filtration lemmas for homotopy colimits

Helper definitions and lemmas for `vertexIncl_quasiIso_of_acyclic`:
1. Restriction of a homotopy diagram `F` on `S` to the downward-closed subposet
   `DownSet m = { s : S // s ≤ m }`.
2. Degreewise chain inclusion `totalIncl : totalDiagram (restrictDiagram F m) ⟶ totalDiagram F`
   factoring `vertexIncl F m = vertexIncl (restrictDiagram F m) (downTop m) ≫ totalIncl F m`.
3. Filtration of outside chains (`¬ σ (Fin.last k) ≤ m`) and proof of `totalIncl_quasiIso`
   via `ConeExact` when all outside terms are acyclic.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration
open scoped Classical DirectSum

section Subposet

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- The downward-closed subposet `{ s : S // s ≤ m }`. -/
abbrev DownSet (m : S) : Type := { s : S // s ≤ m }

/-- The order embedding of `DownSet m` into `S`. -/
def downEmb (m : S) : DownSet m ↪o S := OrderEmbedding.subtype (· ≤ m)

/-- The top element of `DownSet m`. -/
def downTop (m : S) : DownSet m := ⟨m, le_rfl⟩

omit [Fintype S] in
theorem downTop_isTop (m : S) : IsTop (downTop m) := fun x => x.2

/-- Restrict a homotopy diagram `F` on `S` to `DownSet m`. -/
def restrictDiagram (F : Diagram R S) (m : S) : Diagram R (DownSet m) where
  obj a b h := F.obj a.1 b.1 h
  map h i l r := F.map h i l r
  map_id h := F.map_id h
  map_comp h i j l r l' r' := F.map_comp h i j l r l' r'

/-- Push forward a strict chain from `DownSet m` to `S`. -/
def pushFlag {m : S} {p : ℕ} (τ : BarFlag (DownSet m) p) : BarFlag S p :=
  τ.trans (downEmb m)

omit [Fintype S] in
theorem pushFlag_injective {m : S} {p : ℕ} :
    Function.Injective (pushFlag (m := m) (p := p)) := by
  intro τ₁ τ₂ h
  refine DFunLike.ext _ _ fun k => Subtype.ext ?_
  exact congrArg (fun f : BarFlag S p => f k) h

omit [Fintype S] in
theorem pushFlag_flagFace {m : S} {p : ℕ} (τ : BarFlag (DownSet m) (p + 1)) (i : Fin (p + 2)) :
    pushFlag (flagFace τ i) = flagFace (pushFlag τ) i :=
  DFunLike.ext _ _ fun _ => rfl

/-- Pull back a strict chain in `S` whose last vertex is `≤ m` into `DownSet m`. -/
def pullFlag {m : S} {p : ℕ} (σ : BarFlag S p) (hσ : σ (Fin.last p) ≤ m) :
    BarFlag (DownSet m) p :=
  OrderEmbedding.ofStrictMono
    (fun k => ⟨σ k, (σ.monotone (Fin.le_last k)).trans hσ⟩)
    (fun _ _ hab => σ.strictMono hab)

omit [Fintype S] in
theorem pushFlag_pullFlag {m : S} {p : ℕ} (σ : BarFlag S p) (hσ : σ (Fin.last p) ≤ m) :
    pushFlag (pullFlag σ hσ) = σ :=
  DFunLike.ext _ _ fun _ => rfl

/-! ## Inclusion of total complexes -/

/-- Columnwise inclusion `flagColumn (restrictDiagram F m) p a →ₗ[R] flagColumn F p a`. -/
def colIncl (F : Diagram R S) (m : S) (p : ℕ) (a : ℤ) :
    flagColumn (restrictDiagram F m) p a →ₗ[R] flagColumn F p a where
  toFun x := ∑ τ : BarFlag (DownSet m) p, flagIn F p a (pushFlag τ) (x τ)
  map_add' x y := by
    simp only [DirectSum.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [DirectSum.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem colIncl_in (F : Diagram R S) (m : S) (p : ℕ) (a : ℤ) (τ : BarFlag (DownSet m) p)
    (x : (flagValue (restrictDiagram F m) τ).X a) :
    colIncl F m p a (flagIn (restrictDiagram F m) p a τ x) = flagIn F p a (pushFlag τ) x := by
  change ∑ τ' : BarFlag (DownSet m) p,
      flagIn F p a (pushFlag τ') (flagIn (restrictDiagram F m) p a τ x τ') =
    flagIn F p a (pushFlag τ) x
  rw [Finset.sum_eq_single τ]
  · rw [flagIn_self]
  · intro τ' _ hne
    rw [flagIn_ne (restrictDiagram F m) p a τ τ' (Ne.symm hne), map_zero]
  · intro h
    exact absurd (Finset.mem_univ τ) h

theorem colIncl_apply_push (F : Diagram R S) (m : S) (p : ℕ) (a : ℤ)
    (x : flagColumn (restrictDiagram F m) p a) (τ : BarFlag (DownSet m) p) :
    colIncl F m p a x (pushFlag τ) = x τ := by
  conv_lhs => rw [← column_sum (restrictDiagram F m) p a x]
  rw [map_sum, ds_sum_apply, Finset.sum_eq_single τ]
  · rw [colIncl_in, flagIn_self]
  · intro τ' _ hne
    rw [colIncl_in]
    exact flagIn_ne F p a (pushFlag τ') (pushFlag τ) (fun h => hne (pushFlag_injective h)) _
  · intro h
    exact absurd (Finset.mem_univ τ) h

theorem colIncl_apply_out (F : Diagram R S) (m : S) (p : ℕ) (a : ℤ)
    (x : flagColumn (restrictDiagram F m) p a) (σ : BarFlag S p) (hσ : ¬ σ (Fin.last p) ≤ m) :
    colIncl F m p a x σ = 0 := by
  conv_lhs => rw [← column_sum (restrictDiagram F m) p a x]
  rw [map_sum, ds_sum_apply]
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [colIncl_in]
  have hne : pushFlag τ ≠ σ := by
    intro h
    have hle : σ (Fin.last p) ≤ m := by
      rw [← h]
      exact (τ (Fin.last p)).2
    exact hσ hle
  exact flagIn_ne F p a (pushFlag τ) σ hne _

theorem colIncl_internal (F : Diagram R S) (m : S) (p : ℕ) (a b : ℤ)
    (x : flagColumn (restrictDiagram F m) p a) :
    flagInternal F p a b (colIncl F m p a x) =
      colIncl F m p b (flagInternal (restrictDiagram F m) p a b x) := by
  conv_lhs => rw [← column_sum (restrictDiagram F m) p a x]
  conv_rhs => rw [← column_sum (restrictDiagram F m) p a x]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [colIncl_in, flagInternal_in, flagInternal_in, colIncl_in]
  rfl

theorem colIncl_horizontal (F : Diagram R S) (m : S) (p : ℕ) (a : ℤ)
    (x : flagColumn (restrictDiagram F m) (p + 1) a) :
    flagHorizontal F p a (colIncl F m (p + 1) a x) =
      colIncl F m p a (flagHorizontal (restrictDiagram F m) p a x) := by
  conv_lhs => rw [← column_sum (restrictDiagram F m) (p + 1) a x]
  conv_rhs => rw [← column_sum (restrictDiagram F m) (p + 1) a x]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [colIncl_in, flagHorizontal_in, flagHorizontal_in, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, colIncl_in]
  congr 1

theorem colIncl_hstep (F : Diagram R S) (m : S) (p : ℕ) {a b : ℤ} (e : a = b)
    (x : flagColumn (restrictDiagram F m) (p + 1) a) :
    flagHStep F p e (colIncl F m (p + 1) a x) =
      colIncl F m p b (flagHStep (restrictDiagram F m) p e x) := by
  subst e
  exact colIncl_horizontal F m p a x

/-- Degreewise inclusion `flagSum (restrictDiagram F m) q →ₗ[R] flagSum F q`. -/
def sumIncl (F : Diagram R S) (m : S) (q : ℤ) :
    flagSum (restrictDiagram F m) q →ₗ[R] flagSum F q :=
  DirectSum.toModule R ℕ (flagSum F q) fun p =>
    (flagSumIn F p q).comp (colIncl F m p (q + (p : ℤ)))

theorem sumIncl_in (F : Diagram R S) (m : S) (q : ℤ) (p : ℕ)
    (y : flagColumn (restrictDiagram F m) p (q + (p : ℤ))) :
    sumIncl F m q (flagSumIn (restrictDiagram F m) p q y) =
      flagSumIn F p q (colIncl F m p (q + (p : ℤ)) y) := by
  simp only [sumIncl, flagSumIn, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem sumIncl_component (F : Diagram R S) (m : S) (q : ℤ)
    (x : flagSum (restrictDiagram F m) q) (k : ℕ) :
    sumIncl F m q x k = colIncl F m k (q + (k : ℤ)) (x k) := by
  let L : flagSum (restrictDiagram F m) q →ₗ[R] flagColumn F k (q + (k : ℤ)) :=
    (DirectSum.component R ℕ (fun r => flagColumn F r (q + (r : ℤ))) k).comp (sumIncl F m q)
  let G : flagSum (restrictDiagram F m) q →ₗ[R] flagColumn F k (q + (k : ℤ)) :=
    (colIncl F m k (q + (k : ℤ))).comp
      (DirectSum.component R ℕ (fun r => flagColumn (restrictDiagram F m) r (q + (r : ℤ))) k)
  have key : L = G := by
    refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_
    change sumIncl F m q (flagSumIn (restrictDiagram F m) n q y) k =
      colIncl F m k (q + (k : ℤ)) ((flagSumIn (restrictDiagram F m) n q y) k)
    rw [sumIncl_in]
    by_cases h : n = k
    · subst h
      rw [total_component, total_component]
    · rw [total_component_ne F q n k h, total_component_ne (restrictDiagram F m) q n k h, map_zero]
  exact LinearMap.congr_fun key x

theorem sumIncl_comm (F : Diagram R S) (m : S) (q : ℤ) (x : flagSum (restrictDiagram F m) q) :
    flagD F q (sumIncl F m q x) = sumIncl F m (q + 1) (flagD (restrictDiagram F m) q x) := by
  have key : (flagD F q).comp (sumIncl F m q) =
      (sumIncl F m (q + 1)).comp (flagD (restrictDiagram F m) q) := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    show flagD F q (sumIncl F m q (flagSumIn (restrictDiagram F m) p q y)) =
      sumIncl F m (q + 1) (flagD (restrictDiagram F m) q (flagSumIn (restrictDiagram F m) p q y))
    cases p with
    | zero =>
      rw [sumIncl_in, flagD_zero_in, flagD_zero_in, sumIncl_in, colIncl_internal]
    | succ p =>
      rw [sumIncl_in, flagD_succ_in, flagD_succ_in, map_add, map_smul, sumIncl_in, sumIncl_in,
        colIncl_hstep F m p (flag_succ_eq q p), colIncl_internal]
  exact LinearMap.congr_fun key x

theorem sumIncl_injective (F : Diagram R S) (m : S) (q : ℤ) :
    Function.Injective (sumIncl F m q) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine total_ext (restrictDiagram F m) q fun k => column_ext (restrictDiagram F m) k _ fun τ => ?_
  have e := congrArg (fun z : flagSum F q => z k (pushFlag τ)) hx
  simp only [DirectSum.zero_apply] at e
  rw [sumIncl_component, colIncl_apply_push] at e
  exact e

/-- The chain map `totalDiagram (restrictDiagram F m) ⟶ totalDiagram F`. -/
def totalIncl (F : Diagram R S) (m : S) : totalDiagram (restrictDiagram F m) ⟶ totalDiagram F where
  f q := ModuleCat.ofHom (sumIncl F m q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [totalDiagram_d, totalDiagram_d]
    exact sumIncl_comm F m i x

theorem vertexIncl_comp_totalIncl (F : Diagram R S) (m : S) :
    vertexIncl (restrictDiagram F m) (downTop m) ≫ totalIncl F m = vertexIncl F m := by
  ext q x
  change sumIncl F m q (vertexInclAux (restrictDiagram F m) (downTop m) q x) =
    vertexInclAux F m q x
  simp only [vertexInclAux, LinearMap.comp_apply]
  rw [sumIncl_in, colIncl_in]
  have hvf : pushFlag (vertexFlag (downTop m)) = vertexFlag m :=
    DFunLike.ext _ _ fun _ => rfl
  refine congrArg (flagSumIn F 0 q) ?_
  have hcast : ∀ (σ₁ σ₂ : BarFlag S 0) (h : σ₁ = σ₂)
      (x₁ : (flagValue F σ₁).X (q + (0 : ℕ)))
      (x₂ : (flagValue F σ₂).X (q + (0 : ℕ))),
      HEq x₁ x₂ → flagIn F 0 (q + (0 : ℕ)) σ₁ x₁ = flagIn F 0 (q + (0 : ℕ)) σ₂ x₂ := by
    rintro σ _ rfl x₁ x₂ hx
    cases eq_of_heq hx
    rfl
  exact hcast _ _ hvf _ _ HEq.rfl

/-! ## Filtration of outside chains -/

/-- Vanishing on all chains of length `≥ n` whose last vertex is not `≤ m`. -/
def OutBelow (F : Diagram R S) (m : S) (n : ℕ) (q : ℤ) (x : flagSum F q) : Prop :=
  ∀ k, n ≤ k → ∀ σ : BarFlag S k, ¬ σ (Fin.last k) ≤ m → x k σ = 0

theorem sumIncl_outBelow (F : Diagram R S) (m : S) (q : ℤ)
    (x : flagSum (restrictDiagram F m) q) : OutBelow F m 0 q (sumIncl F m q x) := by
  intro k _ σ hσ
  rw [sumIncl_component]
  exact colIncl_apply_out F m k _ (x k) σ hσ

theorem mem_range_sumIncl (F : Diagram R S) (m : S) (q : ℤ) (z : flagSum F q)
    (hz : OutBelow F m 0 q z) :
    ∃ a : flagSum (restrictDiagram F m) q, sumIncl F m q a = z := by
  let col : ∀ k : ℕ, flagColumn (restrictDiagram F m) k (q + (k : ℤ)) := fun k =>
    ∑ τ : BarFlag (DownSet m) k, flagIn (restrictDiagram F m) k (q + (k : ℤ)) τ (z k (pushFlag τ))
  let a : flagSum (restrictDiagram F m) q :=
    ∑ k ∈ Finset.range (Fintype.card S), flagSumIn (restrictDiagram F m) k q (col k)
  refine ⟨a, total_ext F q fun k => column_ext F k _ fun σ => ?_⟩
  by_cases hcard : Fintype.card S ≤ k
  · rw [total_high F q (sumIncl F m q a) k hcard, total_high F q z k hcard]
  · have hk : k ∈ Finset.range (Fintype.card S) := Finset.mem_range.2 (Nat.lt_of_not_le hcard)
    have hak : a k = col k := by
      dsimp only [a]
      rw [ds_sum_apply, Finset.sum_eq_single k]
      · exact total_component (restrictDiagram F m) q k (col k)
      · intro j _ hne
        exact total_component_ne (restrictDiagram F m) q j k hne (col j)
      · intro h
        exact absurd hk h
    rw [sumIncl_component, hak]
    by_cases hσ : σ (Fin.last k) ≤ m
    · rw [← pushFlag_pullFlag σ hσ, colIncl_apply_push]
      dsimp only [col]
      rw [ds_sum_apply, Finset.sum_eq_single (pullFlag σ hσ)]
      · rw [flagIn_self]
      · intro τ _ hne
        exact flagIn_ne (restrictDiagram F m) k _ τ (pullFlag σ hσ) hne _
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [colIncl_apply_out F m k _ (col k) σ hσ, hz k (Nat.zero_le k) σ hσ]

/-- Because `DownSet m` is downward-closed, the horizontal differential into an outside chain `σ`
depends only on outside chains in column `n + 1`. -/
theorem flagHStep_out_zero (F : Diagram R S) (m : S) (n : ℕ) (q : ℤ) (x : flagSum F q)
    (hx : OutBelow F m (n + 1) q x) (σ : BarFlag S n) (hσ : ¬ σ (Fin.last n) ≤ m) :
    flagHStep F n (flag_succ_eq q n) (x (n + 1)) σ = 0 := by
  rw [flagHStep_component, flagHorizontal_apply]
  suffices h0 : ∑ ρ : BarFlag S (n + 1), ∑ i : Fin (n + 2),
      ((-1 : R) ^ i.val) •
        flagIn F n (q + ((n + 1 : ℕ) : ℤ)) (flagFace ρ i)
          ((flagFaceMap F ρ i).f (q + ((n + 1 : ℕ) : ℤ)) (x (n + 1) ρ)) σ = 0 by
    rw [h0, castX_zero]
  refine Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases hface : flagFace ρ i = σ
  · have hρ : ¬ ρ (Fin.last (n + 1)) ≤ m := by
      intro hle
      apply hσ
      have h1 : σ (Fin.last n) = ρ (i.succAbove (Fin.last n)) := by
        rw [← hface]
        rfl
      rw [h1]
      exact (ρ.monotone (Fin.le_last _)).trans hle
    rw [hx (n + 1) le_rfl ρ hρ, map_zero, map_zero, DirectSum.zero_apply, smul_zero]
  · rw [flagIn_ne F n _ (flagFace ρ i) σ hface _, smul_zero]

/-- Eliminate all outside components in column `n` by subtracting a coboundary. -/
theorem remove_out_col (F : Diagram R S) (m : S)
    (hacyc : ∀ (a b : S) (h : a ≤ b), ¬ b ≤ m → ∀ q : ℤ, Subsingleton ((F.obj a b h).homology q))
    (n : ℕ) (p : ℤ) (x : flagSum F (p + 1))
    (hx : OutBelow F m (n + 1) (p + 1) x)
    (hdx : OutBelow F m 0 (p + 1 + 1) (flagD F (p + 1) x)) :
    ∃ y : flagSum F p, OutBelow F m n (p + 1) (x - flagD F p y) := by
  have hbound : ∀ σ : BarFlag S n, ¬ σ (Fin.last n) ≤ m →
      ∃ β : (flagValue F σ).X (p + (n : ℤ)),
        (flagValue F σ).d (p + (n : ℤ)) (p + 1 + (n : ℤ)) β = x n σ := by
    intro σ hσ
    have hcyc : (flagValue F σ).d (p + 1 + (n : ℤ)) (p + 1 + 1 + (n : ℤ)) (x n σ) = 0 := by
      have e : flagD F (p + 1) x n σ = 0 := hdx n (Nat.zero_le n) σ hσ
      rw [flagD_component, DirectSum.add_apply, flagHStep_out_zero F m n (p + 1) x hx σ hσ,
        zero_add, DirectSum.smul_apply, flagInternal_apply] at e
      have e2 := congrArg (fun z => ((-1 : R) ^ n) • z) e
      simp only [negOne_smul_smul, smul_zero] at e2
      exact e2
    have hsub : Subsingleton ((flagValue F σ).homology (p + 1 + (n : ℤ))) :=
      hacyc (σ 0) (σ (Fin.last n)) (σ.monotone (Fin.zero_le _)) hσ (p + 1 + (n : ℤ))
    have hcls0 : cls (p + 1 + (n : ℤ)) (p + 1 + 1 + (n : ℤ)) (by omega) (x n σ) hcyc = 0 :=
      Subsingleton.elim _ _
    exact (cls_eq_zero_iff (p + (n : ℤ)) (p + 1 + (n : ℤ)) (p + 1 + 1 + (n : ℤ))
      (by omega) (by omega) (x n σ) hcyc).1 hcls0
  let β : ∀ σ : BarFlag S n, (flagValue F σ).X (p + (n : ℤ)) := fun σ =>
    if hσ : ¬ σ (Fin.last n) ≤ m then (hbound σ hσ).choose else 0
  have hβ : ∀ σ : BarFlag S n, ¬ σ (Fin.last n) ≤ m →
      (flagValue F σ).d (p + (n : ℤ)) (p + 1 + (n : ℤ)) (β σ) = x n σ := by
    intro σ hσ
    dsimp only [β]
    rw [dif_pos hσ]
    exact (hbound σ hσ).choose_spec
  let yc : flagColumn F n (p + (n : ℤ)) :=
    ∑ σ : BarFlag S n, flagIn F n (p + (n : ℤ)) σ (((-1 : R) ^ n) • β σ)
  let y : flagSum F p := flagSumIn F n p yc
  have hy_self : ∀ σ : BarFlag S n, y n σ = ((-1 : R) ^ n) • β σ := by
    intro σ
    dsimp only [y, yc]
    rw [total_component, ds_sum_apply, Finset.sum_eq_single σ]
    · exact flagIn_self F n _ σ _
    · intro τ _ hne
      exact flagIn_ne F n _ τ σ hne _
    · intro h
      exact absurd (Finset.mem_univ σ) h
  have hy_ne : ∀ k, k ≠ n → y k = 0 := fun k hk => total_component_ne F p n k hk.symm yc
  refine ⟨y, fun k hk σ hσ => ?_⟩
  change x k σ - flagD F p y k σ = 0
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [flagD_component, DirectSum.add_apply, hy_ne (n + 1) (Nat.succ_ne_self n), map_zero,
      DirectSum.zero_apply, zero_add, DirectSum.smul_apply, flagInternal_apply, hy_self σ,
      map_smul, negOne_smul_smul, hβ σ hσ, sub_self]
  · rw [flagD_component, hy_ne (k + 1) (by omega), hy_ne k (by omega), map_zero, map_zero,
      smul_zero, add_zero, DirectSum.zero_apply, hx k hlt σ hσ, sub_zero]

theorem totalIncl_quasiIso (F : Diagram R S) (m : S)
    (hacyc : ∀ (a b : S) (h : a ≤ b), ¬ b ≤ m → ∀ q : ℤ, Subsingleton ((F.obj a b h).homology q)) :
    isQuasiIso (totalIncl F m) := by
  apply quasiIso_of_coneExact
  intro p q r s hp hq hr a b _ hab
  subst hp hq hr
  change flagSum F (p + 1) at b
  rw [totalDiagram_d] at hab
  have hab' : sumIncl F m (p + 1 + 1) a = flagD F (p + 1) b := hab
  have hdb : OutBelow F m 0 (p + 1 + 1) (flagD F (p + 1) b) := by
    rw [← hab']
    exact sumIncl_outBelow F m (p + 1 + 1) a
  have step : ∀ (n : ℕ) (x : flagSum F (p + 1)), OutBelow F m n (p + 1) x →
      OutBelow F m 0 (p + 1 + 1) (flagD F (p + 1) x) →
      ∃ y : flagSum F p, OutBelow F m 0 (p + 1) (x - flagD F p y) := by
    intro n
    induction n with
    | zero =>
      intro x hx _
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact hx
    | succ n ih =>
      intro x hx hdx
      obtain ⟨y, hy⟩ := remove_out_col F m hacyc n p x hx hdx
      obtain ⟨w, hw⟩ := ih (x - flagD F p y) hy (by
        rw [map_sub, flagD_sq, sub_zero]
        exact hdx)
      refine ⟨y + w, ?_⟩
      rw [map_add, ← sub_sub]
      exact hw
  have hbig : OutBelow F m (Fintype.card S) (p + 1) b := by
    intro k hk σ _
    rw [total_high F _ b k hk, DirectSum.zero_apply]
  obtain ⟨y, hy⟩ := step (Fintype.card S) b hbig hdb
  set z : flagSum F (p + 1) := b - flagD F p y with hz
  obtain ⟨a', ha'⟩ := mem_range_sumIncl F m (p + 1) z hy
  refine ⟨a', y, ?_, ?_⟩
  · rw [totalDiagram_d]
    apply sumIncl_injective F m (p + 1 + 1)
    change sumIncl F m (p + 1 + 1) (flagD (restrictDiagram F m) (p + 1) a') =
      sumIncl F m (p + 1 + 1) a
    rw [← sumIncl_comm F m (p + 1) a', ha', hz, map_sub, flagD_sq, sub_zero, hab']
  · rw [totalDiagram_d]
    change b = sumIncl F m (p + 1) a' + flagD F p y
    rw [ha', hz, sub_add_cancel]

theorem isQuasiIso_comp {C D E : ComplexOf R} {f : C ⟶ D} {g : D ⟶ E}
    (hf : isQuasiIso f) (hg : isQuasiIso g) : isQuasiIso (f ≫ g) := by
  intro q
  rw [HomologicalComplex.homologyMap_comp]
  exact (hg q).comp (hf q)

end Subposet

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso

end
