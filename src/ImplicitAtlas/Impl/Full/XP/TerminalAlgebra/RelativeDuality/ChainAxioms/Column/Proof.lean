import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Column.Basic
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# Pardon, Appendix A.6.4 · 相对链复形的列零调（九引理的列输入）

`(relColumnSquare R m X W).tot` 是相对奇异链短正合列
`0 → C_•(W) → C_•(X) → C_•(X,W) → 0`（经 `regradeFunctor R m` 重定次）的三列总复形。
本文件证明它零调。理由（Pardon A.6.4："The columns are acyclic (by definition of relative
chains)"）：相对链由定义给出逐次分裂的短正合列，`C_n(X) = C_n(W) ⊕ C'_n(X)`，
于是总复形在次数 `q` 的闭链 `(a, b, c)`（`a ∈ C^{q+2}(W)`、`b ∈ C^{q+1}(X)`、
`c ∈ C^q(X,W)`）有显式原像 `(u + v, b_c, 0)`，其中

* `u` 是 `b` 沿收缩 `r : C_•(X) → C_•(W)` 的原像（`r ∘ ι = id`）；
* `b_c` 是 `c` 沿满射 `π : C_•(X) → C_•(X,W)` 的提升；
* `v` 由 `ker π = im ι` 提供，满足 `ι v = b - ι u + ∂ b_c`。

关键恒等式 `∂^W β = -β ∂^{X,W}`（`β = r ∘ ∂^X ∘ s`）在下面的计算中体现为
`∂^X (ι u) = ι (∂^W u)` 与 `∂^X ∂^X = 0`。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.RelColumnAux

noncomputable section

namespace ImplicitAtlas.Full.HA

namespace RelColumnAux

/-! ## 奇异链的逐次收缩 -/

section Retract

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- 把奇异单形限制到 `W` 上。 -/
def restrictSimplex {n : ℕ} (W : Set X) (σ : C(Pt n, X)) (hσ : Set.range σ ⊆ W) :
    C(Pt n, ↥W) :=
  ⟨fun u => ⟨σ u, hσ ⟨u, rfl⟩⟩, σ.continuous.subtype_mk _⟩

open Classical in
/-- 把链中落在 `W` 内的单形限制回 `W`、其馀系数清零的线性映射。 -/
def relRetract (W : Set X) (n : ℕ) : singularChain R X n →ₗ[R] singularChain R ↥W n :=
  liftAlong R (fun σ : C(Pt n, X) =>
    if hσ : Set.range σ ⊆ W then single R (restrictSimplex W σ hσ) 1 else 0)

theorem relRetract_single (W : Set X) (n : ℕ) (σ : C(Pt n, X)) (hσ : Set.range σ ⊆ W) (s : R) :
    relRetract R W n (single R σ s) = single R (restrictSimplex W σ hσ) s := by
  classical
  show (liftAlong R (fun τ : C(Pt n, X) =>
      if hτ : Set.range τ ⊆ W then single R (restrictSimplex W τ hτ) 1 else 0))
      (Finsupp.single σ s) = single R (restrictSimplex W σ hσ) s
  rw [liftAlong_single, dif_pos hσ]
  exact (single_eq_smul R (restrictSimplex W σ hσ) s).symm

/-- `subspaceChain` 在次数 `n` 就是沿含入的推前。 -/
theorem subspaceChain_hom' (W : Set X) (n : ℕ) :
    ((subspaceChain R W).f n).hom' = push R n (incl W) := rfl

/-- `relRetract` 是 `push R n (incl W)` 的收缩。 -/
theorem relRetract_comp (W : Set X) (n : ℕ) (a : singularChain R ↥W n) :
    relRetract R W n (push R n (incl W) a) = a := by
  refine chain_induction R n (P := fun a => relRetract R W n (push R n (incl W) a) = a) ?_ ?_ ?_ a
  · simp [relRetract]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro σ s
    have hr : Set.range ((incl W).comp σ) ⊆ W := by
      rintro x ⟨u, rfl⟩
      exact (σ u).2
    rw [push_single, relRetract_single R W n _ hr s]
    rfl

end Retract

/-! ## 同构搬移下收缩、满射与核的相容性 -/

section IsoHelpers

variable {R : Type} [CommRing R]

/-- 收缩经同构搬移后仍是收缩。 -/
theorem retract_extendIso {M N M' N' : ModuleCat R}
    (e₁ : M' ≅ N') (e₂ : M ≅ N) (f : N' ⟶ N) (r : ↥(N) →ₗ[R] ↥(N'))
    (hr : ∀ y : ↥(N'), r ((f.hom') y) = y) (y : ↥(M')) :
    (e₁.inv.hom' ∘ₗ r ∘ₗ e₂.hom.hom') ((e₁.hom ≫ f ≫ e₂.inv).hom' y) = y := by
  have s1 : ((e₁.hom ≫ f ≫ e₂.inv).hom' y) = e₂.inv.hom' (f.hom' (e₁.hom.hom' y)) := by
    rw [hom_comp_apply, hom_comp_apply]
  rw [s1, LinearMap.comp_apply, LinearMap.comp_apply, iso_inv_hom_apply, hr,
    iso_hom_inv_apply]

/-- 满射经同构搬移后仍满。 -/
theorem surj_extendIso {M M'' N N'' : ModuleCat R}
    (e : M ≅ N) (e'' : M'' ≅ N'') (f : N ⟶ N'')
    (hsurj : ∀ y : ↥(N''), ∃ x : ↥(N), (f.hom') x = y) (y : ↥(M'')) :
    ∃ x : ↥(M), ((e.hom ≫ f ≫ e''.inv).hom') x = y := by
  obtain ⟨x', hx'⟩ := hsurj ((e''.hom).hom' y)
  refine ⟨(e.inv).hom' x', ?_⟩
  rw [hom_comp_apply, hom_comp_apply, iso_inv_hom_apply, hx']
  exact iso_hom_inv_apply _ _

/-- 核中的元素经同构搬移后仍可提升。 -/
theorem ker_extendIso {M M' M'' N N' N'' : ModuleCat R}
    (e : M ≅ N) (e' : M' ≅ N') (e'' : M'' ≅ N'') (f : N ⟶ N'') (g : N' ⟶ N)
    (hker : ∀ y : ↥(N), (f.hom') y = 0 → ∃ x : ↥(N'), (g.hom') x = y)
    (y : ↥(M)) (hy : ((e.hom ≫ f ≫ e''.inv).hom') y = 0) :
    ∃ x : ↥(M'), ((e'.hom ≫ g ≫ e.inv).hom') x = y := by
  have hy0 : (f.hom') ((e.hom).hom' y) = 0 := by
    have e1 : ((e.hom ≫ f ≫ e''.inv).hom') y =
        (e''.inv).hom' ((f.hom') ((e.hom).hom' y)) := by
      rw [hom_comp_apply, hom_comp_apply]
    rw [e1] at hy
    have e2 := congrArg ((e''.hom).hom') hy
    rw [iso_inv_hom_apply] at e2
    simpa using e2
  obtain ⟨x', hx'⟩ := hker _ hy0
  refine ⟨(e'.inv).hom' x', ?_⟩
  rw [hom_comp_apply, hom_comp_apply, iso_inv_hom_apply, hx']
  exact iso_hom_inv_apply _ _

end IsoHelpers

/-! ## 重定次后的列数据 -/

section Regraded

variable (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] (W : Set X)

/-- 重定次后列映射 `C_•(W) → C_•(X)` 的逐次收缩（次数 `q = m - n`）。 -/
def relColumnRetractAux (q : ℤ) (n : ℕ) (h : (ImplicitAtlas.chainIndex m).f n = q) :
    ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))).X q) →ₗ[R]
      ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))).X q) :=
  (((singularFunctor R).obj (TopCat.of ↥W)).extendXIso (ImplicitAtlas.chainIndex m) h).inv.hom' ∘ₗ
    (relRetract R W n) ∘ₗ
    (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) h).hom.hom'

theorem relColumnRetractAux_comp (q : ℤ) (n : ℕ) (h : (ImplicitAtlas.chainIndex m).f n = q)
    (x : ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))).X q)) :
    relColumnRetractAux R m X W q n h
      ((((regradeFunctor R m).map (subspaceChain R W)).f q).hom' x) = x := by
  have h1 : ((regradeFunctor R m).map (subspaceChain R W)).f q =
      (((singularFunctor R).obj (TopCat.of ↥W)).extendXIso (ImplicitAtlas.chainIndex m) h).hom ≫
        (subspaceChain R W).f n ≫
        (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) h).inv :=
    HomologicalComplex.extendMap_f _ _ h
  rw [h1]
  exact retract_extendIso _ _ _ (relRetract R W n) (fun y => relRetract_comp R W n y) x

/-- 重定次后列映射 `C_•(W) → C_•(X)` 的逐次收缩。 -/
def relColumnRetract (q : ℤ) :
    ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))).X q) →ₗ[R]
      ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))).X q) :=
  if h : q ≤ m then
    relColumnRetractAux R m X W q ((m - q).toNat)
      (by
        show (m : ℤ) - (((m - q).toNat : ℕ) : ℤ) = q
        rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
        omega)
  else 0

theorem relColumnRetract_comp (q : ℤ)
    (x : ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))).X q)) :
    relColumnRetract R m X W q ((((regradeFunctor R m).map (subspaceChain R W)).f q).hom' x) = x := by
  by_cases h : q ≤ m
  · simp only [relColumnRetract, dif_pos h]
    exact relColumnRetractAux_comp R m X W q _ _ x
  · have hq : IsZero (((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))).X q) :=
      regrade_isZero_of_lt R m q _ (lt_of_not_ge h)
    have hx : x = 0 := eq_zero_of_isZero hq x
    subst hx
    simp [relColumnRetract, h]

/-- 重定次后商投影 `C_•(X) → C_•(X,W)` 逐次满。 -/
theorem relColumnProjSurj (q : ℤ)
    (y : ↥(((regradeFunctor R m).obj (singularPair R W)).X q)) :
    ∃ x : ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))).X q),
      (((regradeFunctor R m).map (singularPairProj R W)).f q).hom' x = y := by
  by_cases h : q ≤ m
  · have hn : (ImplicitAtlas.chainIndex m).f ((m - q).toNat) = q := by
      show (m : ℤ) - (((m - q).toNat : ℕ) : ℤ) = q
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
      omega
    have h1 : ((regradeFunctor R m).map (singularPairProj R W)).f q =
        (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) hn).hom ≫
          (singularPairProj R W).f ((m - q).toNat) ≫
          ((singularPair R W).extendXIso (ImplicitAtlas.chainIndex m) hn).inv :=
      HomologicalComplex.extendMap_f _ _ hn
    rw [h1]
    exact surj_extendIso _ _ _ (fun y => proj_surjective R W _ y) y
  · have hq : IsZero (((regradeFunctor R m).obj (singularPair R W)).X q) :=
      regrade_isZero_of_lt R m q _ (lt_of_not_ge h)
    have hy : y = 0 := eq_zero_of_isZero hq y
    subst hy
    exact ⟨0, by simp⟩

/-- 重定次后 `ker π ≤ im ι`。 -/
theorem relColumnProjKer (q : ℤ)
    (y : ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))).X q))
    (hy : (((regradeFunctor R m).map (singularPairProj R W)).f q).hom' y = 0) :
    ∃ x : ↥(((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of ↥W))).X q),
      (((regradeFunctor R m).map (subspaceChain R W)).f q).hom' x = y := by
  by_cases h : q ≤ m
  · have hn : (ImplicitAtlas.chainIndex m).f ((m - q).toNat) = q := by
      show (m : ℤ) - (((m - q).toNat : ℕ) : ℤ) = q
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
      omega
    have h1 : ((regradeFunctor R m).map (singularPairProj R W)).f q =
        (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) hn).hom ≫
          (singularPairProj R W).f ((m - q).toNat) ≫
          ((singularPair R W).extendXIso (ImplicitAtlas.chainIndex m) hn).inv :=
      HomologicalComplex.extendMap_f _ _ hn
    have h2 : ((regradeFunctor R m).map (subspaceChain R W)).f q =
        (((singularFunctor R).obj (TopCat.of ↥W)).extendXIso (ImplicitAtlas.chainIndex m) hn).hom ≫
          (subspaceChain R W).f ((m - q).toNat) ≫
          (((singularFunctor R).obj (TopCat.of X)).extendXIso (ImplicitAtlas.chainIndex m) hn).inv :=
      HomologicalComplex.extendMap_f _ _ hn
    have hker : ∀ (z : ↥(((singularFunctor R).obj (TopCat.of X)).X ((m - q).toNat))),
        ((singularPairProj R W).f ((m - q).toNat)).hom' z = 0 →
        ∃ x : ↥(((singularFunctor R).obj (TopCat.of ↥W)).X ((m - q).toNat)),
          ((subspaceChain R W).f ((m - q).toNat)).hom' x = z := by
      intro z hz
      have hmem : z ∈ supp R W ((m - q).toNat) := (proj_eq_zero R W _ _).mp hz
      obtain ⟨x', hx'⟩ := LinearMap.mem_range.mp (supp_le_range R W _ hmem)
      exact ⟨x', hx'⟩
    rw [h1] at hy
    rw [h2]
    exact ker_extendIso _ _ _ _ _ hker y hy
  · have hq : IsZero (((regradeFunctor R m).obj ((singularFunctor R).obj (TopCat.of X))).X q) :=
      regrade_isZero_of_lt R m q _ (lt_of_not_ge h)
    have hy' : y = 0 := eq_zero_of_isZero hq y
    subst hy'
    exact ⟨0, by simp⟩

end Regraded

/-! ## 三列总复形零调 -/

section Acyclic

variable {R : Type} [CommRing R] {A B C : ComplexOf R}

/-- 核心计算：三列总复形在次数 `k+1` 的闭链给出次数 `k` 的原像。 -/
theorem threeColumnTotal_preimage (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0)
    (r : ∀ k : ℤ, ↥(B.X k) →ₗ[R] ↥(A.X k))
    (hr : ∀ (k : ℤ) (x : ↥(A.X k)), (r k) ((i.f k).hom' x) = x)
    (hsurj : ∀ (k : ℤ) (y : ↥(C.X k)), ∃ x : ↥(B.X k), (p.f k).hom' x = y)
    (hker : ∀ (k : ℤ) (y : ↥(B.X k)), (p.f k).hom' y = 0 → ∃ x : ↥(A.X k), (i.f k).hom' x = y)
    (k : ℤ) (a : ↥(A.X (k + 1 + 1 + 1))) (b : ↥(B.X (k + 1 + 1))) (c : ↥(C.X (k + 1)))
    (h2 : (i.f (k + 1 + 1 + 1)).hom' a = (B.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' b)
    (h3 : (C.d (k + 1) (k + 1 + 1)).hom' c + (p.f (k + 1 + 1)).hom' b = 0) :
    ∃ (a' : ↥(A.X (k + 1 + 1))) (b' : ↥(B.X (k + 1))) (c' : ↥(C.X k)),
      (A.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' a' = a ∧
      (i.f (k + 1 + 1)).hom' a' - (B.d (k + 1) (k + 1 + 1)).hom' b' = b ∧
      (C.d k (k + 1)).hom' c' + (p.f (k + 1)).hom' b' = c := by
  have hipq : ∀ (kk : ℤ) (y : ↥(A.X kk)), (p.f kk).hom' ((i.f kk).hom' y) = 0 :=
    fun kk y => hom_comp_eq_zero hip kk y
  -- `u := r (k+1+1) b`
  set u : ↥(A.X (k + 1 + 1)) := r (k + 1 + 1) b with hu
  have ha : a = r (k + 1 + 1 + 1) ((B.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' b) := by
    rw [← h2, hr (k + 1 + 1 + 1) a]
  -- `z := b - ι u`
  have hz' : (C.d (k + 1) (k + 1 + 1)).hom' c +
      (p.f (k + 1 + 1)).hom' (b - (i.f (k + 1 + 1)).hom' u) = 0 := by
    have e1 : (p.f (k + 1 + 1)).hom' (b - (i.f (k + 1 + 1)).hom' u) =
        (p.f (k + 1 + 1)).hom' b := by
      rw [map_sub, hipq, sub_zero]
    rw [e1]
    exact h3
  obtain ⟨bc, hbc⟩ := hsurj (k + 1) c
  have hpc : (C.d (k + 1) (k + 1 + 1)).hom' c =
      (p.f (k + 1 + 1)).hom' ((B.d (k + 1) (k + 1 + 1)).hom' bc) := by
    rw [← hbc]
    exact congrArg (fun f : B.X (k + 1) ⟶ C.X (k + 1 + 1) => f.hom' bc)
      (p.comm' (k + 1) (k + 1 + 1) (by simp [ComplexShape.up_Rel]))
  have hzero : (p.f (k + 1 + 1)).hom'
      ((b - (i.f (k + 1 + 1)).hom' u) + (B.d (k + 1) (k + 1 + 1)).hom' bc) = 0 := by
    rw [map_add, ← hpc]
    exact Eq.trans (add_comm _ _) hz'
  obtain ⟨v, hv⟩ := hker (k + 1 + 1) _ hzero
  have hchain : (B.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' ((i.f (k + 1 + 1)).hom' u) =
      (i.f (k + 1 + 1 + 1)).hom' ((A.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' u) :=
    congrArg (fun f : A.X (k + 1 + 1) ⟶ B.X (k + 1 + 1 + 1) => f.hom' u)
      (i.comm' (k + 1 + 1) (k + 1 + 1 + 1) (by simp [ComplexShape.up_Rel]))
  have hchainv : (B.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' ((i.f (k + 1 + 1)).hom' v) =
      (i.f (k + 1 + 1 + 1)).hom' ((A.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' v) :=
    congrArg (fun f : A.X (k + 1 + 1) ⟶ B.X (k + 1 + 1 + 1) => f.hom' v)
      (i.comm' (k + 1 + 1) (k + 1 + 1 + 1) (by simp [ComplexShape.up_Rel]))
  have hbd : (B.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' ((B.d (k + 1) (k + 1 + 1)).hom' bc) = 0 :=
    congrArg (fun f : B.X (k + 1) ⟶ B.X (k + 1 + 1 + 1) => f.hom' bc)
      (B.d_comp_d (k + 1) (k + 1 + 1) (k + 1 + 1 + 1))
  have hbdecomp : b = (i.f (k + 1 + 1)).hom' u + (b - (i.f (k + 1 + 1)).hom' u) := by
    abel
  have hz'' : b - (i.f (k + 1 + 1)).hom' u =
      (i.f (k + 1 + 1)).hom' v - (B.d (k + 1) (k + 1 + 1)).hom' bc := by
    rw [hv]
    abel
  have hkey : (B.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' b =
      (i.f (k + 1 + 1 + 1)).hom' ((A.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' u) +
        (i.f (k + 1 + 1 + 1)).hom' ((A.d (k + 1 + 1) (k + 1 + 1 + 1)).hom' v) := by
    rw [hbdecomp, map_add, hchain, hz'', map_sub, hchainv, hbd, sub_zero]
  refine ⟨u + v, bc, 0, ?_, ?_, ?_⟩
  · rw [map_add, ha, hkey, map_add, hr (k + 1 + 1 + 1) _, hr (k + 1 + 1 + 1) _]
  · rw [map_add, hv]
    abel
  · rw [map_zero, zero_add]
    exact hbc

/-- 一般引理：三列 `[A → B → C]` 的总复形零调，只要逐次有 `i` 的线性收缩、`p` 满且 `ker p ≤ im i`。 -/
theorem threeColumnTotal_acyclic (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0)
    (r : ∀ k : ℤ, ↥(B.X k) →ₗ[R] ↥(A.X k))
    (hr : ∀ (k : ℤ) (x : ↥(A.X k)), (r k) ((i.f k).hom' x) = x)
    (hsurj : ∀ (k : ℤ) (y : ↥(C.X k)), ∃ x : ↥(B.X k), (p.f k).hom' x = y)
    (hker : ∀ (k : ℤ) (y : ↥(B.X k)), (p.f k).hom' y = 0 → ∃ x : ↥(A.X k), (i.f k).hom' x = y) :
    Acyclic (threeColumnTotal R i p hip) := by
  intro q z hz
  obtain ⟨a, b, c⟩ := z
  rw [threeColumnTotal_d] at hz
  simp only [threeColumnD_apply] at hz
  have h2 : (i.f (q + 1 + 1)).hom' a - (B.d (q + 1) (q + 1 + 1)).hom' b = 0 := by
    have hh := congrArg (fun t : ↥(A.X (q + 1 + 1 + 1)) × ↥(B.X (q + 1 + 1)) × ↥(C.X (q + 1)) =>
      t.2.1) hz
    simpa using hh
  have h3 : (C.d q (q + 1)).hom' c + (p.f (q + 1)).hom' b = 0 := by
    have hh := congrArg (fun t : ↥(A.X (q + 1 + 1 + 1)) × ↥(B.X (q + 1 + 1)) × ↥(C.X (q + 1)) =>
      t.2.2) hz
    simpa using hh
  have h2' : (i.f (q + 1 + 1)).hom' a = (B.d (q + 1) (q + 1 + 1)).hom' b := sub_eq_zero.mp h2
  have hA : (q + 1 + 1 : ℤ) = q - 1 + 1 + 1 + 1 := by omega
  have hB : (q + 1 : ℤ) = q - 1 + 1 + 1 := by omega
  have hC : (q : ℤ) = q - 1 + 1 := by omega
  have hq : (q - 1) + 1 = q := by omega
  -- 把闭链分量搬到原像所在次数
  have h2cast : (i.f (q - 1 + 1 + 1 + 1)).hom' (castLin A hA a) =
      (B.d (q - 1 + 1 + 1) (q - 1 + 1 + 1 + 1)).hom' (castLin B hB b) := by
    have e1 : (i.f (q - 1 + 1 + 1 + 1)).hom' (castLin A hA a) =
        castLin B hA ((i.f (q + 1 + 1)).hom' a) := castLin_f i hA a
    have e2 : (B.d (q - 1 + 1 + 1) (q - 1 + 1 + 1 + 1)).hom' (castLin B hB b) =
        castLin B hA ((B.d (q + 1) (q + 1 + 1)).hom' b) := by
      have ee := castLin_d B hB b
      exact ee
    rw [e1, e2, h2']
  have h3cast : (C.d (q - 1 + 1) (q - 1 + 1 + 1)).hom' (castLin C hC c) +
      (p.f (q - 1 + 1 + 1)).hom' (castLin B hB b) = 0 := by
    have e1 : (C.d (q - 1 + 1) (q - 1 + 1 + 1)).hom' (castLin C hC c) =
        castLin C hB ((C.d q (q + 1)).hom' c) := by
      have ee := castLin_d C hC c
      exact ee
    have e2 : (p.f (q - 1 + 1 + 1)).hom' (castLin B hB b) =
        castLin C hB ((p.f (q + 1)).hom' b) := castLin_f p hB b
    rw [e1, e2, ← map_add, h3, map_zero]
  obtain ⟨a', b', c', hI, hII, hIII⟩ := threeColumnTotal_preimage i p hip r hr hsurj hker (q - 1)
    (castLin A hA a) (castLin B hB b) (castLin C hC c) h2cast h3cast
  refine ⟨(a', b', c'), ?_⟩
  rw [threeColumnTotal_d_prev, ModuleCat.comp_apply]
  show (castLin (threeColumnTotal R i p hip) hq) ((threeColumnD R i p (q - 1)).hom' (a', b', c')) = (a, b, c)
  rw [threeColumnD_apply, hI, hII, hIII]
  -- 逐分量搬移
  have hstep := @cast_congrArg_prod3 (fun kk => ↥(A.X (kk + 1 + 1)))
    (fun kk => ↥(B.X (kk + 1))) (fun kk => ↥(C.X kk)) _ _ hq
    (castLin A hA a) (castLin B hB b) (castLin C hC c)
  have e1 : (castLin (threeColumnTotal R i p hip) hq)
      (castLin A hA a, castLin B hB b, castLin C hC c) =
      cast (congrArg (fun kk => ↥(A.X (kk + 1 + 1)) × ↥(B.X (kk + 1)) × ↥(C.X kk)) hq)
        (castLin A hA a, castLin B hB b, castLin C hC c) := by
    rw [castLin_apply]
  rw [e1, hstep]
  congr 1
  · rw [castLin_apply]
    exact @cast_congrArg_symm (fun kk => ↥(A.X (kk + 1 + 1))) _ _ hq a
  · congr 1
    · rw [castLin_apply]
      exact @cast_congrArg_symm (fun kk => ↥(B.X (kk + 1))) _ _ hq b
    · rw [castLin_apply]
      exact @cast_congrArg_symm (fun kk => ↥(C.X kk)) _ _ hq c

end Acyclic

end RelColumnAux

/-! ## 主定理 -/

/-- **Pardon A.6.4.** 相对链复形的列零调：对任意 `W ⊆ X`，`(relColumnSquare R m X W).tot` 零调。 -/
theorem rel_column_acyclic (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X]
    (W : Set X) : Acyclic (relColumnSquare R m X W).tot := by
  rw [relColumnSquare_tot]
  exact threeColumnTotal_acyclic _ _ (relColumnSquare_comp R m X W)
    (relColumnRetract R m X W) (relColumnRetract_comp R m X W)
    (relColumnProjSurj R m X W) (relColumnProjKer R m X W)

end ImplicitAtlas.Full.HA
