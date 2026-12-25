import ImplicitAtlas.Impl.Full.HA.CrossAssoc.RawBoundary
import ImplicitAtlas.Impl.Full.HA.PointHomology.Cone

/-!
Eilenberg–Zilber 链层数据（Pardon, Remark 4.2.2；Convention A.0.3；Hatcher §3.B）。

本模块只依赖 `RawBoundary`：
* 定义"支撑在集合内"的链子模 `supportedOn` 与相对闭链子模 `relCycles`；
* 证明边界、推前、洗牌链映射保持支撑，落在子空间上的链在投影下消失；
* 相对闭链可提升为奇异链，且其边界支撑在子空间上；
* 相对链映射与相对洗牌链映射的链层公式（后四条直接复用 `RawBoundary`）。
所有证明均为 Finsupp / 线性代数层面的初等计算。
-/
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains (Pt push bd single)

noncomputable section

namespace ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ

set_option maxHeartbeats 1000000

section Supported

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- 支撑在 `W` 内的 `n`-链：出现的每个奇异单形 `σ : Δ[n] → X` 都满足 `∀ u, σ u ∈ W`。 -/
def supportedOn (W : Set X) (n : ℕ) : Submodule R (singularChain R X n) :=
  (Finsupp.supported R R {σ : C(Pt n, X) | ∀ u, σ u ∈ W} : Submodule R (C(Pt n, X) →₀ R))

theorem mem_supportedOn {W : Set X} {n : ℕ} {c : singularChain R X n} :
    c ∈ supportedOn R W n ↔ ∀ σ ∈ (show C(Pt n, X) →₀ R from c).support, ∀ u, σ u ∈ W :=
  Iff.rfl

theorem single_mem_supportedOn {n : ℕ} {W : Set X} (σ : C(Pt n, X)) (hσ : ∀ u, σ u ∈ W)
    (a : R) : single R σ a ∈ supportedOn R W n :=
  Finsupp.single_mem_supported R a (s := {σ : C(Pt n, X) | ∀ u, σ u ∈ W}) hσ

/-- 支撑子模上的生成元归纳原理：对每个落在 `W` 内的单形验证，再按线性性延拓。 -/
theorem supportedOn_induction {W : Set X} {n : ℕ} {P : singularChain R X n → Prop}
    (hgen : ∀ σ : C(Pt n, X), (∀ u, σ u ∈ W) → P (single R σ 1))
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : R) x, P x → P (r • x))
    {c : singularChain R X n} (hc : c ∈ supportedOn R W n) : P c := by
  change c ∈ (Finsupp.supported R R {σ : C(Pt n, X) | ∀ u, σ u ∈ W} :
    Submodule R (C(Pt n, X) →₀ R)) at hc
  rw [Finsupp.supported_eq_span_single] at hc
  refine Submodule.span_induction (p := fun x _ => P x) ?_ hzero (fun x y _ _ h1 h2 => hadd x y h1 h2)
    (fun r x _ hx => hsmul r x hx) hc
  rintro x ⟨σ, hσ, rfl⟩
  exact hgen σ hσ

/-- `supportedOn` 与 `PointHomology.InSet`（像集包含于 `Y`）是同一个子模。 -/
theorem supportedOn_eq_InSet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : Set E)
    (n : ℕ) : supportedOn R Y n = ImplicitAtlas.Full.HA.PointHomology.InSet R Y n := by
  ext c
  rw [mem_supportedOn, ImplicitAtlas.Full.HA.PointHomology.mem_InSet]
  constructor
  · intro h σ hσ x hx
    obtain ⟨v, rfl⟩ := Set.mem_range.mp hx
    exact h σ hσ v
  · intro h σ hσ u
    exact h σ hσ (Set.mem_range_self u)

end Supported

section Linear

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem push_supportedOn {n : ℕ} (f : C(X, Y)) {W : Set X} {W' : Set Y}
    (h : Set.MapsTo f W W') {c : singularChain R X n} (hc : c ∈ supportedOn R W n) :
    push R n f c ∈ supportedOn R W' n := by
  refine supportedOn_induction R (P := fun c => push R n f c ∈ supportedOn R W' n) ?_ ?_ ?_ ?_ hc
  · intro σ hσ
    rw [SmallChains.push_single]
    exact single_mem_supportedOn R (f.comp σ) (fun u => h (hσ u)) 1
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem bd_supportedOn {W : Set X} {n : ℕ} {c : singularChain R X (n + 1)}
    (hc : c ∈ supportedOn R W (n + 1)) : bd R n c ∈ supportedOn R W n := by
  refine supportedOn_induction R (P := fun c => bd R n c ∈ supportedOn R W n) ?_ ?_ ?_ ?_ hc
  · intro σ hσ
    rw [SmallChains.bd_single']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact single_mem_supportedOn R (σ.comp (SmallChains.coface n i)) (fun u => hσ (SmallChains.coface n i u)) 1
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx

theorem singularPairProj_eq_zero_of_supportedOn {A : Set X} {n : ℕ} {c : singularChain R X n}
    (hc : c ∈ supportedOn R A n) : ((singularPairProj R A).f n).hom' c = 0 := by
  refine supportedOn_induction R (P := fun c => ((singularPairProj R A).f n).hom' c = 0)
    ?_ ?_ ?_ ?_ hc
  · intro σ hσ
    exact singularPairProj_single_of_mem R A n σ hσ 1
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]
  · intro r x hx
    rw [map_smul, hx, smul_zero]

theorem shuffleChain_supportedOn (p q : ℕ) {S : Set X} {T : Set Y} {a : singularChain R X p}
    {b : singularChain R Y q} (ha : a ∈ supportedOn R S p) (hb : b ∈ supportedOn R T q) :
    shuffleChain R p q a b ∈ supportedOn R (S ×ˢ T) (p + q) := by
  refine supportedOn_induction R (P := fun a => ∀ c : singularChain R Y q,
      c ∈ supportedOn R T q → shuffleChain R p q a c ∈ supportedOn R (S ×ˢ T) (p + q))
    ?_ ?_ ?_ ?_ ha b hb
  · intro σ hσ c hc
    refine supportedOn_induction R (P := fun c => shuffleChain R p q (single R σ 1) c ∈
      supportedOn R (S ×ˢ T) (p + q)) ?_ ?_ ?_ ?_ hc
    · intro τ hτ
      change shuffleChain R p q (Finsupp.single σ (1 : R)) (Finsupp.single τ (1 : R)) ∈
        supportedOn R (S ×ˢ T) (p + q)
      rw [shuffleChain_apply_single]
      refine Submodule.sum_mem _ fun π _ => ?_
      exact single_mem_supportedOn R (shuffleSimplex π σ τ)
        (fun u => Set.mem_prod.mpr ⟨hσ (shuffleVertexMap π u).1, hτ (shuffleVertexMap π u).2⟩) _
    · simp
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x hx
      rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  · intro c hc
    simp
  · intro x y hx hy c hc
    rw [map_add]
    exact Submodule.add_mem _ (hx c hc) (hy c hc)
  · intro r x hx c hc
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hx c hc)

/-- 推前保持 `PointHomology.InSet`（`MapsTo` 版本）。 -/
theorem push_mem_InSet {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ} (f : C(E, E')) {Y : Set E} {Y' : Set E'}
    (h : Set.MapsTo f Y Y') {c : singularChain R E n}
    (hc : c ∈ ImplicitAtlas.Full.HA.PointHomology.InSet R Y n) :
    push R n f c ∈ ImplicitAtlas.Full.HA.PointHomology.InSet R Y' n := by
  rw [← supportedOn_eq_InSet R Y n] at hc
  rw [← supportedOn_eq_InSet R Y' n]
  exact push_supportedOn R f h hc

end Linear

section RelCycles

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- 相对闭链：次数 0 取整个链模；次数 `p + 1` 取边界落入投影核中的链。 -/
def relCycles (A : Set X) : (p : ℕ) → Submodule R (singularChain R X p)
  | 0 => ⊤
  | (p + 1) => Submodule.comap (bd R p) (LinearMap.ker ((singularPairProj R A).f p).hom')

theorem subspaceChain_mem_supportedOn (A : Set X) (n : ℕ) (z : singularChain R ↥A n) :
    ((subspaceChain R A).f n).hom' z ∈ supportedOn R A n := by
  refine SmallChains.chain_induction R (X := ↥A) n
    (P := fun z => ((subspaceChain R A).f n).hom' z ∈ supportedOn R A n) ?_ ?_ ?_ z
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro ρ s
    change ((subspaceChain R A).f n).hom' (Finsupp.single ρ s) ∈ supportedOn R A n
    rw [subspaceChain_apply_single]
    exact single_mem_supportedOn R _ (fun u => (ρ u).2) s

theorem bd_mem_supportedOn_of_relCycle {A : Set X} {p : ℕ} {a : singularChain R X (p + 1)}
    (ha : a ∈ relCycles R A (p + 1)) : bd R p a ∈ supportedOn R A p := by
  have h1 : bd R p a ∈ LinearMap.ker ((singularPairProj R A).f p).hom' := by
    simp only [relCycles, Submodule.mem_comap] at ha
    exact ha
  rw [singularPairProj_ker_eq_range] at h1
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp h1
  rw [← hz]
  exact subspaceChain_mem_supportedOn R A p z

/-- 相对闭链（作为 `(singularPair R A).cycles p` 的元素）可提升为奇异链。 -/
theorem relCycle_lift (A : Set X) (p : ℕ) (z : ↥((singularPair R A).cycles p)) :
    ∃ a : singularChain R X p, a ∈ relCycles R A p ∧
      ((singularPairProj R A).f p).hom' a = ((singularPair R A).iCycles p).hom' z := by
  obtain ⟨a, ha⟩ := singularPairProj_surjective R A p (((singularPair R A).iCycles p).hom' z)
  refine ⟨a, ?_, ha⟩
  cases p with
  | zero =>
      exact Submodule.mem_top
  | succ p =>
      have hz0 : ((singularPair R A).d (p + 1) p).hom'
          (((singularPair R A).iCycles (p + 1)).hom' z) = 0 :=
        ConcreteCategory.congr_hom ((singularPair R A).iCycles_d (p + 1) p) z
      simp only [relCycles, Submodule.mem_comap, LinearMap.mem_ker]
      rw [← ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd R A p a, ha]
      exact hz0

end RelCycles

section Maps

variable (R : Type) [CommRing R] {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y']

/-- 相对链映射在链层把投影后的链送到推前沿的投影。 -/
theorem relativeChainMap_proj {A : Set X} {A' : Set X'} (f : C(X, X')) (h : Set.MapsTo f A A')
    (n : ℕ) (x : singularChain R X n) :
    relativeChainMap R A A' f h n (((singularPairProj R A).f n).hom' x)
      = ((singularPairProj R A').f n).hom' (push R n f x) := by
  have hg' : (subspaceChain R A) ≫ (((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X') f)
      ≫ singularPairProj R A') = 0 := by
    have hc : (subspaceChain R A') ≫ (singularPairProj R A') = 0 := cokernel.condition _
    rw [← Category.assoc, subspaceChain_comp R f A A' h, Category.assoc, hc, comp_zero]
  have hh := congrArg
    (fun u : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R A' => (u.f n).hom' x)
    (cokernel.π_desc (subspaceChain R A)
      ((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X') f ≫ singularPairProj R A') hg')
  simp only [HomologicalComplex.comp_f] at hh
  exact hh

/-- 推前与洗牌链映射交换。 -/
theorem shuffleChain_push (f : C(X, X')) (g : C(Y, Y')) (p q : ℕ) (a : singularChain R X p)
    (b : singularChain R Y q) :
    push R (p + q) (f.prodMap g) (shuffleChain R p q a b)
      = shuffleChain R p q (push R p f a) (push R q g b) := by
  refine SmallChains.chain_induction R (X := X) p (P := fun a => ∀ c : singularChain R Y q,
      push R (p + q) (f.prodMap g) (shuffleChain R p q a c)
        = shuffleChain R p q (push R p f a) (push R q g c)) ?_ ?_ ?_ a b
  · intro c
    simp
  · intro x y hx hy c
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro σ r c
    refine SmallChains.chain_induction R (X := Y) q (P := fun c =>
        push R (p + q) (f.prodMap g) (shuffleChain R p q (single R σ r) c)
          = shuffleChain R p q (push R p f (single R σ r)) (push R q g c)) ?_ ?_ ?_ c
    · simp
    · intro τ τ' hτ hτ'
      simp only [map_add, LinearMap.add_apply, hτ, hτ']
    · intro τ s
      rw [SmallChains.push_single, SmallChains.push_single]
      change push R (p + q) (f.prodMap g)
          (shuffleChain R p q (Finsupp.single σ r) (Finsupp.single τ s))
        = shuffleChain R p q (Finsupp.single (f.comp σ) r) (Finsupp.single (g.comp τ) s)
      rw [shuffleChain_apply_single, shuffleChain_apply_single, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      change push R (p + q) (f.prodMap g)
          (single R (shuffleSimplex π σ τ) (r * s * (-1 : R) ^ π.invCount))
        = single R (shuffleSimplex π (f.comp σ) (g.comp τ)) (r * s * (-1 : R) ^ π.invCount)
      rw [SmallChains.push_single]
      refine congrArg (fun ρ : C(Pt (p + q), X' × Y') =>
        single R ρ (r * s * (-1 : R) ^ π.invCount)) ?_
      rfl

/-- 相对洗牌链映射与洗牌链映射的公式（复用 `RawBoundary`）。 -/
theorem relativeShuffle_proj (A : Set X) (B : Set Y) (p q : ℕ) (x : singularChain R X p)
    (y : singularChain R Y q) :
    relativeShuffle R A B p q (((singularPairProj R A).f p).hom' x)
        (((singularPairProj R B).f q).hom' y)
      = (-1 : R) ^ (p * q) • (((singularPairProj R (relativeShuffleSet A B)).f (p + q)).hom'
          (shuffleChain R p q x y)) :=
  ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary.relativeShuffle_proj R A B p q x y

/-- 洗牌链映射的边界公式（复用 `RawBoundary`）。 -/
theorem shuffleChain_bd (p q : ℕ) (a : singularChain R X (p + 1)) (b : singularChain R Y (q + 1)) :
    bd R ((p + 1) + q) (shuffleChain R (p + 1) (q + 1) a b)
      = (-1 : R) ^ (q + 1) • cast (congrArg (singularChain R (X × Y))
          ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p q 1)))
          (shuffleChain R p (q + 1) (bd R p a) b)
        + shuffleChain R (p + 1) q a (bd R q b) :=
  ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary.shuffleChain_bd R p q a b

/-- 洗牌链映射的边界公式，左因子次数为 0（复用 `RawBoundary`）。 -/
theorem shuffleChain_bd_zero_left (q : ℕ) (a : singularChain R X 0) (b : singularChain R Y (q + 1)) :
    bd R (0 + q) (shuffleChain R 0 (q + 1) a b) = shuffleChain R 0 q a (bd R q b) :=
  ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary.shuffleChain_bd_zero_left R q a b

/-- 洗牌链映射的边界公式，右因子次数为 0（复用 `RawBoundary`）。 -/
theorem shuffleChain_bd_zero_right (p : ℕ) (a : singularChain R X (p + 1)) (b : singularChain R Y 0) :
    bd R p (shuffleChain R (p + 1) 0 a b) = shuffleChain R p 0 (bd R p a) b :=
  ImplicitAtlas.Full.HA.Impl.CrossAssoc.RawBoundary.shuffleChain_bd_zero_right R p a b

end Maps

end ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ
