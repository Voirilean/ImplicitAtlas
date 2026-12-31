import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Disk
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.RegularValue
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Marking

/-!
# Existence of a minimal transverse stabilizing divisor (`XT3_GW_REG_SLICE_STAB`)

Proves `ImplicitAtlas.Full.GW.SliceComparisonStages.StabilizerExists` (Pardon Lemma 9.2.8 & B.1.9):
for every finite index set `B : Finset Idx` and every stable thickened map
`a : StableThickened J β (FinFam data B)`, there exists a minimal transverse stabilizing divisor
`Vertical.Stabilizer a.val`.

- When `B.Nonempty`, pick `i₀ ∈ B` and use the thickening divisor `D := (data i₀).D`: transversality
  and stabilization by the `r` intersection points follow directly from `a.val.incident` and
  `a.val.identifies`, and minimization over `ℓ` via `Nat.find` yields a `Vertical.Stabilizer a.val`.
- When `B = ∅`, pass to the `J`-holomorphic stable map `b := emptyToStable a`:
  - If `b.domain` is already Deligne–Mumford stable, take the empty divisor `emptyDivisor` with `ℓ = 0`.
  - Otherwise, construct finitely many distinct regular values of `b.u ∘ ν` avoiding
    `b.u '' specialPoints b.domain` (three per unstable rational component, or one on a
    non-constant component if there are no unstable rational components), separate them by
    pairwise-disjoint open neighborhoods, place an isolated transverse codimension-two disk divisor
    at each via `exists_isolated_disk_at_regular`, take their disjoint union via
    `disjointUnionDivisor`, and minimize `ℓ` via `Nat.find`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Basic

section Helpers

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X]
  {M : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- Given a divisor `D` transverse to `a` and some tuple `y` stabilizing `a` inside `D.interior`,
minimizing the number of stabilizing points via `Nat.find` produces a `Stabilizer a`. -/
private lemma stabilizer_of_exists {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (a : ThickenedMap J β α) (D : IncidenceDivisor V X)
    (htr : TransverseToDivisor D a.domain a.u)
    (hex : ∃ ℓ : ℕ, ∃ y : Fin ℓ → a.domain.curve.C, stabilizes a D ℓ y) :
    Nonempty (Stabilizer a) := by
  classical
  let P : ℕ → Prop := fun m => ∃ z : Fin m → a.domain.curve.C, stabilizes a D m z
  have hP : ∃ m, P m := hex
  let ℓ := Nat.find hP
  obtain ⟨y, hy_hits, hy_leg, hy_st⟩ := Nat.find_spec hP
  exact ⟨{
    D := D
    transverse := htr
    ℓ := ℓ
    y := y
    legal := hy_leg
    hits := hy_hits
    stable := hy_st
    minimal := fun m z hz => Nat.find_min' hP ⟨z, hz⟩
    range_ok := stableRange_of_isStable (addMarks a.domain ℓ y hy_leg) hy_st }⟩

/-- `Fin.append` agrees with `Sum.elim _ _ ∘ finSumFinEquiv.symm`. -/
private lemma fin_append_eq_sum_elim {α : Type*} {n r : ℕ} (f : Fin n → α) (g : Fin r → α) :
    Fin.append f g = Sum.elim f g ∘ finSumFinEquiv.symm := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Deligne–Mumford stability is preserved under `MarkedCurve.Iso`. -/
private lemma isStable_of_markedIso {m : ℕ} {A B : MarkedCurve g m}
    (κ : MarkedCurve.Iso A B) (hB : DM.IsStable (markedRelation g m) B) :
    DM.IsStable (markedRelation g m) A := by
  classical
  haveI : Finite (automorphismGroup (markedRelation g m) B) := hB
  let Φ : automorphismGroup (markedRelation g m) A → automorphismGroup (markedRelation g m) B :=
    fun τ =>
      let ψ : MarkedCurve.Iso A A := Classical.choose (Set.mem_range.mp τ.2.1)
      let μ : MarkedCurve.Iso B B := κ.symm.trans (ψ.trans κ)
      ⟨μ.hom, Set.mem_range.2 ⟨μ, rfl⟩, μ.hom_mark⟩
  have hΦ_inj : Function.Injective Φ := by
    intro τ₁ τ₂ hEq
    have h1 := Classical.choose_spec (Set.mem_range.mp τ₁.2.1)
    have h2 := Classical.choose_spec (Set.mem_range.mp τ₂.2.1)
    apply Subtype.ext
    ext x
    have hval := Equiv.congr_fun (congrArg Subtype.val hEq) (κ.hom x)
    simp only [Φ, MarkedCurve.Iso.trans, MarkedCurve.Iso.symm,
      Equiv.trans_apply, Equiv.symm_apply_apply] at hval
    rw [h1, h2] at hval
    change κ.hom (τ₁.1 (κ.hom.symm (κ.hom x))) = κ.hom (τ₂.1 (κ.hom.symm (κ.hom x))) at hval
    rw [Equiv.symm_apply_apply] at hval
    exact κ.hom.injective hval
  exact Finite.of_injective Φ hΦ_inj

/-- Reindexing the last `r` marks preserves Deligne–Mumford stability. -/
private lemma isStable_reindex {r : ℕ} (B : MarkedCurve g (n + r)) (σ : Equiv.Perm (Fin r))
    (hB : DM.IsStable (markedRelation g (n + r)) B) :
    DM.IsStable (markedRelation g (n + r)) (reindex B σ) := by
  classical
  haveI : Finite (automorphismGroup (markedRelation g (n + r)) B) := hB
  let Φ : automorphismGroup (markedRelation g (n + r)) (reindex B σ) →
      automorphismGroup (markedRelation g (n + r)) B :=
    fun τ =>
      let ψ : MarkedCurve.Iso (reindex B σ) (reindex B σ) :=
        Classical.choose (Set.mem_range.mp τ.2.1)
      let ψ' : MarkedCurve.Iso B B :=
        { lift := ψ.lift
          hom := ψ.hom
          hom_ν := ψ.hom_ν
          hom_mark := fun i => by
            have hi := ψ.hom_mark ((auxIndex n σ).symm i)
            simpa [reindex] using hi }
      ⟨ψ'.hom, Set.mem_range.2 ⟨ψ', rfl⟩, ψ'.hom_mark⟩
  have hΦ_inj : Function.Injective Φ := by
    intro τ₁ τ₂ hEq
    have h1 := Classical.choose_spec (Set.mem_range.mp τ₁.2.1)
    have h2 := Classical.choose_spec (Set.mem_range.mp τ₂.2.1)
    apply Subtype.ext
    have hval := congrArg Subtype.val hEq
    dsimp only [Φ] at hval
    rw [h1, h2] at hval
    exact hval
  exact Finite.of_injective Φ hΦ_inj

/-! ### Case 1: Nonempty index family `B.Nonempty` -/

/-- When the index type `ι` is nonempty, any datum `α i₀` supplies a transverse stabilizing
divisor `D := (α i₀).D`, and minimizing `ℓ` yields a `Stabilizer a.val`. -/
private lemma stabilizer_of_nonempty {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (i₀ : ι) (a : StableThickened J β α) :
    Nonempty (Stabilizer a.val) := by
  let d := α i₀
  have hinc : d.incident a.val.domain a.val.u := a.val.incident i₀
  have htr : TransverseToDivisor d.D a.val.domain a.val.u :=
    ((meetsExactly_iff _ _ _ _).mp hinc).1
  obtain ⟨e, m, σ, κ, _⟩ := a.val.identifies i₀
  let y : Fin d.r → a.val.domain.curve.C := d.extra e
  have hy_hits : ∀ j, a.val.u (y j) ∈ d.D.interior := by
    intro j
    have hcar : a.val.u (y j) ∈ d.D.carrier := (e.symm j).property
    have hnb : a.val.u (y j) ∉ d.D.bdry := by
      intro hmem
      have hemp : y j ∈ a.val.u ⁻¹' d.D.bdry := hmem
      rw [htr.2.1] at hemp
      exact hemp
    exact ⟨hcar, hnb⟩
  have hy_leg : legalMarks a.val.domain.curve.ν
      (Sum.elim a.val.domain.mark y ∘ finSumFinEquiv.symm) := by
    rw [← fin_append_eq_sum_elim]
    exact d.extra_legal hinc e
  have hcurve_eq : addMarks a.val.domain d.r y hy_leg = d.withIntersections hinc e := by
    have hmk : ∀ (A B : MarkedCurve g (n + d.r)), A.curve = B.curve → HEq A.mark B.mark → A = B := by
      intro A B hc hm; cases A; cases B; cases hc; cases hm; rfl
    exact hmk _ _ rfl (heq_of_eq (fin_append_eq_sum_elim a.val.domain.mark y).symm)
  have hst_re : DM.IsStable (markedRelation g (n + d.r)) (reindex (d.family.obj m).val σ) :=
    isStable_reindex (d.family.obj m).val σ (d.family.obj m).property
  have hst : DM.IsStable (markedRelation g (n + d.r)) (addMarks a.val.domain d.r y hy_leg) := by
    rw [hcurve_eq]
    exact isStable_of_markedIso κ hst_re
  exact stabilizer_of_exists a.val d.D htr ⟨d.r, y, hy_hits, hy_leg, hst⟩

/-! ### Case 2: Empty index family `IsEmpty ι` -/

/-- Separating finitely many pairwise-distinct points in a Hausdorff space by pairwise-disjoint
open neighborhoods. -/
private lemma exists_pairwise_disjoint_open_nhds [T2Space X] {k : ℕ}
    (x : Fin k → X) (hx : Function.Injective x) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, x i ∈ U i) ∧
      Pairwise fun i j => Disjoint (U i) (U j) := by
  classical
  have hpair : ∀ i j : Fin k, i ≠ j →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x i ∈ U ∧ x j ∈ V ∧ Disjoint U V :=
    fun i j hij => t2_separation (fun h => hij (hx h))
  choose U_p V_p hUo hVo hxU hxV hdisj using hpair
  let W : Fin k → Set X := fun i =>
    (⋂ (j : Fin k) (hij : i ≠ j), U_p i j hij) ∩
    (⋂ (j : Fin k) (hji : j ≠ i), V_p j i hji)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro i
    exact (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hij => hUo i j hij).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun hji => hVo j i hji)
  · intro i
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter]
      intro j hij
      exact hxU i j hij
    · simp only [Set.mem_iInter]
      intro j hji
      exact hxV j i hji
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    have h1 : p ∈ U_p i j hij := by
      have := hpi.1
      simp only [Set.mem_iInter] at this
      exact this j hij
    have h2 : p ∈ V_p i j hij := by
      have := hpj.2
      simp only [Set.mem_iInter] at this
      exact this i hij
    exact Set.disjoint_left.mp (hdisj i j hij) h1 h2

/-- If a stable map `b : StableMap J β g n` has an unstable domain `¬ DM.IsStable _ b.domain`,
then `b.u ∘ ν` is non-constant on at least one connected component `E b.domain K`. -/
private lemma exists_nonconst_component_of_not_isStable (b : StableMap J β g n)
    (hns : ¬ DM.IsStable (markedRelation g n) b.domain) :
    ∃ K : ConnectedComponents b.domain.curve.N,
      ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
        (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y := by
  letI : T2Space X := M.hausdorff
  by_contra hall
  push_neg at hall
  have hconst_u : ∀ c₁ c₂ : b.domain.curve.C, b.u c₁ = b.u c₂ := by
    intro c₁ c₂
    let S : Set b.domain.curve.C := {c | b.u c = b.u c₁}
    have hu_cont : Continuous b.u :=
      b.domain.curve.isQuotientMap.continuous_iff.mpr b.hol.1.continuous
    have hS_closed : IsClosed S := isClosed_singleton.preimage hu_cont
    have hS_open : IsOpen S := by
      rw [b.domain.curve.isQuotientMap.isOpen_preimage.symm]
      rw [isOpen_iff_forall_mem_open]
      intro z hz
      refine ⟨E b.domain (ConnectedComponents.mk z), ?_, (isClopen_E b.domain _).isOpen, rfl⟩
      intro w hw
      change b.u (b.domain.curve.ν w) = b.u c₁
      have heq := hall (ConnectedComponents.mk z) w hw z rfl
      exact heq.trans hz
    haveI : ConnectedSpace b.domain.curve.C := b.domain.curve.connected
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have hne : S.Nonempty := ⟨c₁, rfl⟩
    have huniv : S = Set.univ := hclopen.eq_univ hne
    have hmem : c₂ ∈ S := huniv ▸ Set.mem_univ c₂
    exact hmem.symm
  apply hns
  have hst_set : {τ : Equiv.Perm b.domain.curve.C | τ ∈ b.domain.curve.analyticAut ∧
      (∀ k, τ (b.domain.mark k) = b.domain.mark k) ∧ ∀ z, b.u (τ z) = b.u z}.Finite :=
    b.stable
  haveI : Finite {τ : Equiv.Perm b.domain.curve.C | τ ∈ b.domain.curve.analyticAut ∧
      (∀ k, τ (b.domain.mark k) = b.domain.mark k) ∧ ∀ z, b.u (τ z) = b.u z} :=
    hst_set.to_subtype
  let Φ : automorphismGroup (markedRelation g n) b.domain →
      {τ : Equiv.Perm b.domain.curve.C | τ ∈ b.domain.curve.analyticAut ∧
        (∀ k, τ (b.domain.mark k) = b.domain.mark k) ∧ ∀ z, b.u (τ z) = b.u z} :=
    fun τ =>
      ⟨τ.1,
        by
          obtain ⟨ψ, hψ⟩ := Set.mem_range.mp τ.2.1
          exact ⟨ψ.lift, fun z => by rw [← hψ]; exact ψ.hom_ν z⟩,
        τ.2.2,
        fun z => hconst_u (τ.1 z) z⟩
  exact Finite.of_injective Φ (fun τ₁ τ₂ h => Subtype.ext (congrArg (fun x => x.1) h))

/-- Given a list of components on each of which `b.u ∘ ν` is non-constant, inductively choose
points `z j ∈ E b.domain (L.get j)` whose images under `b.u ∘ ν` are pairwise distinct regular
values avoiding `b.u '' specialPoints b.domain`. -/
private lemma exists_regular_tuple (b : StableMap J β g n)
    (L : List (ConnectedComponents b.domain.curve.N))
    (hnc : ∀ K ∈ L, ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y) :
    ∃ z : Fin L.length → b.domain.curve.N,
      (∀ j, z j ∈ E b.domain (L.get j)) ∧
      Function.Injective (fun j => (b.u ∘ b.domain.curve.ν) (z j)) ∧
      (∀ j, (b.u ∘ b.domain.curve.ν) (z j) ∉ b.u '' specialPoints b.domain) ∧
      (∀ j w, (b.u ∘ b.domain.curve.ν) w = (b.u ∘ b.domain.curve.ν) (z j) → w ∉ crit b) := by
  induction L with
  | nil =>
    exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | cons K L' ih =>
    have hncK : ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
        (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y :=
      hnc K (List.mem_cons_self K L')
    obtain ⟨z', hz'E, hz'inj, hz'nspec, hz'reg⟩ :=
      ih (fun K' hK' => hnc K' (List.mem_cons_of_mem K hK'))
    have hsp_fin : (b.u '' specialPoints b.domain).Finite :=
      (b.domain.curve.nodes_finite.union (Set.finite_range b.domain.mark)).image b.u
    let F : Set X := (b.u '' specialPoints b.domain) ∪
      Set.range (fun j : Fin L'.length => (b.u ∘ b.domain.curve.ν) (z' j))
    have hF_fin : F.Finite := hsp_fin.union (Set.finite_range _)
    obtain ⟨z₀, hz₀E, hz₀_notF, hz₀_reg⟩ := exists_regular_point_avoiding b K hncK hF_fin
    let z : Fin (L'.length + 1) → b.domain.curve.N := Fin.cons z₀ z'
    refine ⟨z, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact hz₀E
      · exact hz'E j'
    · intro i j hij
      refine Fin.cases (motive := fun i => (b.u ∘ b.domain.curve.ν) (z i) =
          (b.u ∘ b.domain.curve.ν) (z j) → i = j) ?_ (fun i' => ?_) i hij
      · refine Fin.cases (motive := fun j => (b.u ∘ b.domain.curve.ν) (z 0) =
            (b.u ∘ b.domain.curve.ν) (z j) → (0 : Fin (L'.length + 1)) = j) ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro h
          exfalso
          exact hz₀_notF (Or.inr ⟨j', h.symm⟩)
      · refine Fin.cases (motive := fun j => (b.u ∘ b.domain.curve.ν) (z i'.succ) =
            (b.u ∘ b.domain.curve.ν) (z j) → i'.succ = j) ?_ (fun j' => ?_) j
        · intro h
          exfalso
          exact hz₀_notF (Or.inr ⟨i', h⟩)
        · intro h
          exact congrArg Fin.succ (hz'inj h)
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun h => hz₀_notF (Or.inl h)
      · exact hz'nspec j'
    · intro j w hw
      refine Fin.cases (motive := fun j => (b.u ∘ b.domain.curve.ν) w =
          (b.u ∘ b.domain.curve.ν) (z j) → w ∉ crit b) ?_ (fun j' => ?_) j hw
      · exact fun h => hz₀_reg w h
      · exact fun h => hz'reg j' w h

/-- `TransverseToDivisor` is preserved under finite pairwise-disjoint unions of divisors. -/
private lemma transverse_disjointUnionDivisor [T2Space X]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : IsManifold 𝓘(ℝ, V) ∞ X) (hF : FiniteDimensional ℝ V)
    {A : MarkedCurve g n} {u : A.curve.C → X}
    (hsmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (u ∘ A.curve.ν))
    (D : ι → IncidenceDivisor V X)
    (hdisj : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier)
    (htr : ∀ i, TransverseToDivisor (D i) A u) :
    TransverseToDivisor (disjointUnionDivisor hM hF D hdisj) A u := by
  classical
  refine ⟨hsmooth, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_not_mem]
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hmem : z ∈ u ⁻¹' (D i).bdry := hi
    rw [(htr i).2.1] at hmem
    exact hmem
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    have hchoose : (⟨i, hi⟩ : ∃ j, u z ∈ (D j).carrier).choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne)
        (⟨i, hi⟩ : ∃ j, u z ∈ (D j).carrier).choose_spec hi
    have htan : (disjointUnionDivisor hM hF D hdisj).tangent (u z) = (D i).tangent (u z) := by
      change (if h : ∃ j, u z ∈ (D j).carrier then (D h.choose).tangent (u z) else ⊤) =
        (D i).tangent (u z)
      rw [dif_pos ⟨i, hi⟩, hchoose]
    have hti := (htr i).2.2 z hi
    refine ⟨hti.1, ?_⟩
    rw [normalDerivative_surjective_iff] at hti ⊢
    rw [htan]
    exact hti.2

/-- When the index type `ι` is empty, `a` is a `J`-holomorphic stable map `b := emptyToStable a`
and admits a minimal transverse stabilizing divisor. -/
private lemma stabilizer_of_isEmpty {ι : Type} [Fintype ι] [IsEmpty ι]
    {α : ι → ThickeningDatum g n atlas J} (a : StableThickened J β α) :
    Nonempty (Stabilizer a.val) := by
  classical
  letI : T2Space X := M.hausdorff
  letI : IsManifold 𝓘(ℝ, V) ∞ X := M.symp.manifold
  letI : FiniteDimensional ℝ V := M.symp.finite
  let b : StableMap J β g n := emptyToStable a
  have hdom : b.domain = a.val.domain := rfl
  have hu : b.u = a.val.u := rfl
  -- Subcase 2a: `b.domain` is already Deligne–Mumford stable.
  by_cases hst0 : DM.IsStable (markedRelation g n) b.domain
  · let D₀ := emptyDivisor M.symp.manifold M.symp.finite
    have htr₀ : TransverseToDivisor D₀ a.val.domain a.val.u :=
      ⟨b.hol.1, rfl, fun _ hz => hz.elim⟩
    have hmark_eq : (Sum.elim a.val.domain.mark (Fin.elim0 : Fin 0 → a.val.domain.curve.C) ∘
        finSumFinEquiv.symm) = a.val.domain.mark := by
      funext i
      have hi : finSumFinEquiv.symm i = Sum.inl i := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      change Sum.elim a.val.domain.mark Fin.elim0 (finSumFinEquiv.symm i) = a.val.domain.mark i
      rw [hi]; rfl
    have hy_leg : legalMarks a.val.domain.curve.ν
        (Sum.elim a.val.domain.mark (Fin.elim0 : Fin 0 → a.val.domain.curve.C) ∘
          finSumFinEquiv.symm) := by
      rw [hmark_eq]
      exact a.val.domain.legal
    have hcurve_eq : addMarks a.val.domain 0 Fin.elim0 hy_leg = b.domain := by
      have hmk : ∀ (A B : MarkedCurve g n), A.curve = B.curve → HEq A.mark B.mark → A = B := by
        intro A B hc hm; cases A; cases B; cases hc; cases hm; rfl
      exact hmk _ _ rfl (heq_of_eq hmark_eq)
    have hst : DM.IsStable (markedRelation g (n + 0))
        (addMarks a.val.domain 0 Fin.elim0 hy_leg) := by
      rw [hcurve_eq]
      exact hst0
    exact stabilizer_of_exists a.val D₀ htr₀ ⟨0, Fin.elim0, fun j => j.elim0, hy_leg, hst⟩
  -- Subcase 2b: `b.domain` is NOT Deligne–Mumford stable.
  haveI : LocallyConnectedSpace b.domain.curve.N := locallyConnected b.domain
  haveI : Finite (ConnectedComponents b.domain.curve.N) :=
    finite_connectedComponents b.domain.curve.N
  letI : Fintype (ConnectedComponents b.domain.curve.N) := Fintype.ofFinite _
  let S_un : Finset (ConnectedComponents b.domain.curve.N) :=
    Finset.univ.filter fun K => unstableRational b.domain K
  -- Build a nonempty list `L` of components on which `b.u ∘ ν` is non-constant, containing
  -- 3 copies of every unstable rational component.
  have hL_ex : ∃ L : List (ConnectedComponents b.domain.curve.N),
      0 < L.length ∧
      (∀ K ∈ L, ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
        (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y) ∧
      (∀ K, unstableRational b.domain K → 3 ≤ L.count K) := by
    by_cases hne : S_un.Nonempty
    · let L := S_un.toList.flatMap fun K => [K, K, K]
      refine ⟨L, ?_, ?_, ?_⟩
      · obtain ⟨K₀, hK₀⟩ := hne
        have hmem : K₀ ∈ L := List.mem_flatMap.mpr ⟨K₀, Finset.mem_toList.mpr hK₀, by simp⟩
        exact List.length_pos_of_mem hmem
      · intro K hK
        obtain ⟨K', hK'S, hKK'⟩ := List.mem_flatMap.mp hK
        have hEq : K = K' := by simpa using hKK'
        subst hEq
        exact nonconst_on_E b K (Finset.mem_filter.mp (Finset.mem_toList.mp hK'S)).2
      · intro K hK
        have hKS : K ∈ S_un := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩
        have hmem : K ∈ S_un.toList := Finset.mem_toList.mpr hKS
        have hsub : ∀ l : List (ConnectedComponents b.domain.curve.N),
            K ∈ l → 3 ≤ (l.flatMap fun K' => [K', K', K']).count K := by
          intro l hl
          induction l with
          | nil => cases hl
          | cons a t ih =>
            simp only [List.flatMap_cons, List.count_append]
            rcases List.mem_cons.mp hl with rfl | ht
            · simp only [List.count_cons_self, List.count_nil]
              omega
            · have := ih ht; omega
        exact hsub S_un.toList hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨K₀, hnc₀⟩ := exists_nonconst_component_of_not_isStable b hst0
      refine ⟨[K₀], by simp, ?_, ?_⟩
      · intro K hK
        have hEq : K = K₀ := by simpa using hK
        exact hEq ▸ hnc₀
      · intro K hK
        have hmem : K ∈ S_un := Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩
        rw [hne] at hmem
        exact absurd hmem (Finset.not_mem_empty K)
  obtain ⟨L, hL_pos, hL_nc, hL_cnt⟩ := hL_ex
  obtain ⟨z, hzE, hzinj, hz_nspec, hz_reg⟩ := exists_regular_tuple b L hL_nc
  let ℓ := L.length
  let x : Fin ℓ → X := fun j => (b.u ∘ b.domain.curve.ν) (z j)
  obtain ⟨U, hUo, hxU, hUdisj⟩ := exists_pairwise_disjoint_open_nhds x hzinj
  have hD_ex : ∀ j : Fin ℓ, ∃ D : IncidenceDivisor V X,
      x j ∈ D.interior ∧ D.carrier ⊆ U j ∧ TransverseToDivisor D b.domain b.u :=
    fun j => exists_isolated_disk_at_regular b ⟨z j, rfl⟩ (hz_reg j) (hz_nspec j) (hUo j) (hxU j)
  choose D_fam hD_int hD_sub hD_tr using hD_ex
  have hD_disj : Pairwise fun i j : Fin ℓ => Disjoint (D_fam i).carrier (D_fam j).carrier :=
    fun _ _ hij => (hUdisj hij).mono (hD_sub _) (hD_sub _)
  let D := disjointUnionDivisor M.symp.manifold M.symp.finite D_fam hD_disj
  have hD_trans : TransverseToDivisor D a.val.domain a.val.u :=
    transverse_disjointUnionDivisor M.symp.manifold M.symp.finite b.hol.1 D_fam hD_disj hD_tr
  let y : Fin ℓ → a.val.domain.curve.C := fun j => b.domain.curve.ν (z j)
  have hy_hits : ∀ j, a.val.u (y j) ∈ D.interior := by
    intro j
    have hcar : x j ∈ D.carrier := Set.mem_iUnion.mpr ⟨j, (hD_int j).1⟩
    have hnb : x j ∉ D.bdry := by
      intro hmem
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      by_cases hkj : k = j
      · subst hkj; exact (hD_int k).2 hk
      · exact Set.disjoint_left.mp (hD_disj hkj) ((D_fam k).bdry_subset hk) (hD_int j).1
    exact ⟨hcar, hnb⟩
  have hy_nspec : ∀ j, y j ∉ specialPoints b.domain := fun j hsp =>
    hz_nspec j ⟨y j, hsp, rfl⟩
  have hy_inj : Function.Injective y := fun i j hij =>
    hzinj (congrArg b.u hij)
  have hy_leg : legalMarks a.val.domain.curve.ν
      (Sum.elim a.val.domain.mark y ∘ finSumFinEquiv.symm) := by
    rw [← fin_append_eq_sum_elim]
    constructor
    · intro i j
      refine Fin.addCases (m := n) (n := ℓ) ?_ ?_ i <;> intro k <;>
        refine Fin.addCases (m := n) (n := ℓ) ?_ ?_ j <;> intro l <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact fun he => congrArg _ (b.domain.legal.1 he)
      · exact fun he => (hy_nspec l (Or.inr ⟨k, he⟩)).elim
      · exact fun he => (hy_nspec k (Or.inr ⟨l, he.symm⟩)).elim
      · exact fun he => congrArg _ (hy_inj he)
    · intro i
      refine Fin.addCases (m := n) (n := ℓ) ?_ ?_ i <;> intro j
      · rw [Fin.append_left]; exact b.domain.legal.2 j
      · rw [Fin.append_right]; exact fun hn => hy_nspec j (Or.inl hn)
  have hno_un : ∀ K : ConnectedComponents b.domain.curve.N,
      ¬ unstableRational (addMarks b.domain ℓ y hy_leg) K := by
    intro K
    by_cases hK : unstableRational b.domain K
    · intro hK'
      have hcnt : 3 ≤ L.count K := hL_cnt K hK
      let idx : Finset (Fin ℓ) := Finset.univ.filter fun j => L.get j = K
      have hidx_card : idx.card = L.count K := by
        have hgen : ∀ (l : List (ConnectedComponents b.domain.curve.N)),
            (Finset.univ.filter fun j : Fin l.length => l.get j = K).card = l.count K := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            rw [Finset.card_filter]
            change (∑ i : Fin (t.length + 1), if (a :: t).get i = K then 1 else 0) = List.count K (a :: t)
            rw [Fin.sum_univ_succ]
            change (if a = K then 1 else 0) + (∑ i : Fin t.length, if t.get i = K then 1 else 0) = List.count K (a :: t)
            rw [← Finset.card_filter, ih, List.count_cons]
            by_cases ha : a = K
            · subst ha; simp [Nat.add_comm]
            · simp [ha, Ne.symm ha]
        exact hgen L
      have hsub : (z '' (idx : Set (Fin ℓ))) ⊆ specialOn (addMarks b.domain ℓ y hy_leg) K := by
        rintro _ ⟨j, hj, rfl⟩
        have hjK : L.get j = K := (Finset.mem_filter.mp hj).2
        refine ⟨by rw [← hjK]; exact hzE j, Or.inr ⟨finSumFinEquiv (Sum.inr j), ?_⟩⟩
        rw [addMarks_new]
        rfl
      have hz_inj_N : Function.Injective z := fun i j hij =>
        hy_inj (congrArg b.domain.curve.ν hij)
      have hncard_eq : (z '' (idx : Set (Fin ℓ))).ncard = idx.card := by
        rw [Set.ncard_image_of_injective _ hz_inj_N, Set.ncard_coe_Finset]
      have hle := Set.ncard_le_ncard hsub (specialOn_finite (addMarks b.domain ℓ y hy_leg) K)
      rw [hncard_eq, hidx_card] at hle
      have hle2 := hK'.2.2
      omega
    · exact not_unstable_addMarks_of_not_unstable b.domain y hy_leg K hK
  have hst : DM.IsStable (markedRelation g (n + ℓ)) (addMarks a.val.domain ℓ y hy_leg) :=
    stable_of_noUnstable (addMarks b.domain ℓ y hy_leg) (by omega) hno_un
  exact stabilizer_of_exists a.val D hD_trans ⟨ℓ, y, hy_hits, hy_leg, hst⟩

end Helpers

/-- Main theorem (`XT3_GW_REG_SLICE_STAB`, Pardon Lemma 9.2.8 & B.1.9):
every stable thickened map admits a minimal transverse stabilizing divisor. -/
theorem proved : ImplicitAtlas.Full.GW.SliceComparisonStages.StabilizerExists := by
  intro V X _ _ _ _ M atlas J β D g n _ _ Idx _ data B a
  by_cases hB : B.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hB
    exact stabilizer_of_nonempty ⟨i₀, hi₀⟩ a
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    subst hB
    haveI : IsEmpty ↥(∅ : Finset Idx) := ⟨fun x => (Finset.not_mem_empty x.1 x.2).elim⟩
    exact stabilizer_of_isEmpty a

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Basic
