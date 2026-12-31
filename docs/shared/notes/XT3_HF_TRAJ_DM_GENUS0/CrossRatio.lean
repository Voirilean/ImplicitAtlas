import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.Genus0Tree
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Reduction
import ImplicitAtlas.Specs.Full.GW.StableMaps

/-!
# Cross-ratio embeddings of `StableClasses 0 n` and `PointedClasses 0 n`

* `Ψ n : StableClasses 0 n → (Fin 4 ↪ Fin n) → RiemannSphere`
* `Ψpt n : PointedClasses 0 n → ((Fin 4 ↪ Fin n) → RiemannSphere) × ((Fin 3 ↪ Fin n) → RiemannSphere)`
* `Ψ_injective` and `Ψpt_injective` for all `n ≥ 3` (`stableRange 0 n`)
* `Ψ_reorder` (`S_r`-equivariance) and `Ψ_forgetLast` (compatibility with `lastImage` / stabilization)
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0

/-- Ordered triples of distinct marks in `Fin n`. -/
abbrev Inj3 (n : ℕ) := Fin 3 ↪ Fin n

/-- Ordered quadruples of distinct marks in `Fin n`. -/
abbrev Inj4 (n : ℕ) := Fin 4 ↪ Fin n

/-- Forget the 4th entry of a quadruple `Fin 4 ↪ Fin n`. -/
def Inj4.fst3 {n : ℕ} (q : Inj4 n) : Inj3 n :=
  ⟨fun i => q i.castSucc, fun _ _ h => Fin.castSucc_injective 3 (q.injective h)⟩

/-- Extend a triple `t : Inj3 n` with a 4th distinct mark `i ∉ range t`. -/
def Inj3.extend {n : ℕ} (t : Inj3 n) (i : Fin n) (hi : ∀ k : Fin 3, t k ≠ i) : Inj4 n :=
  ⟨fun j => if h : j.val < 3 then t ⟨j.val, h⟩ else i, by
    intro a b hab
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
    · simp only [dif_pos ha, dif_pos hb] at hab
      exact Fin.ext (congrArg (Fin.val (n := 3)) (t.injective hab))
    · simp only [dif_pos ha, dif_neg hb] at hab
      exact absurd hab (hi ⟨a.val, ha⟩)
    · simp only [dif_neg ha, dif_pos hb] at hab
      exact absurd hab.symm (hi ⟨b.val, hb⟩)
    · exact Fin.ext (by omega)⟩

section CrossRatioDefs

variable {n : ℕ}

/-- Median component of three distinct marks on `A : StableMarked 0 n`. -/
def markMedian (A : StableMarked 0 n) (t : Inj3 n) : Comp A :=
  median A (A.val.mark_not_mem_nodes (t 0)) (A.val.mark_not_mem_nodes (t 1))
    (A.val.mark_not_mem_nodes (t 2))
    (A.val.legal.1.ne (t.injective.ne (by decide)))
    (A.val.legal.1.ne (t.injective.ne (by decide)))
    (A.val.legal.1.ne (t.injective.ne (by decide)))

/-- Stabilization map `A.val.curve.C → RiemannSphere` normalized by the triple `t : Inj3 n`. -/
def markStab (A : StableMarked 0 n) (t : Inj3 n) (z : A.val.curve.C) : RiemannSphere :=
  stabMap A (A.val.mark_not_mem_nodes (t 0)) (A.val.mark_not_mem_nodes (t 1))
    (A.val.mark_not_mem_nodes (t 2))
    (A.val.legal.1.ne (t.injective.ne (by decide)))
    (A.val.legal.1.ne (t.injective.ne (by decide)))
    (A.val.legal.1.ne (t.injective.ne (by decide))) z

/-- 4-point cross-ratio of marks on `A : StableMarked 0 n`. -/
def crossRatio (A : StableMarked 0 n) (q : Inj4 n) : RiemannSphere :=
  markStab A q.fst3 (A.val.mark (q 3))

theorem markStab_iso {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val)
    (t : Inj3 n) (z : A.val.curve.C) :
    markStab B t (e.hom z) = markStab A t z := by
  unfold markStab
  have h0 := e.hom_mark (t 0)
  have h1 := e.hom_mark (t 1)
  have h2 := e.hom_mark (t 2)
  have hst := stabMap_iso e (A.val.mark_not_mem_nodes (t 0)) (A.val.mark_not_mem_nodes (t 1))
    (A.val.mark_not_mem_nodes (t 2))
    (A.val.legal.1.ne (t.injective.ne (by decide)))
    (A.val.legal.1.ne (t.injective.ne (by decide)))
    (A.val.legal.1.ne (t.injective.ne (by decide))) z
  convert hst using 1
  simp only [h0, h1, h2]

theorem crossRatio_iso {A B : StableMarked 0 n} (e : MarkedCurve.Iso A.val B.val) (q : Inj4 n) :
    crossRatio B q = crossRatio A q := by
  unfold crossRatio
  rw [← e.hom_mark (q 3), markStab_iso e q.fst3]

/-- Cross-ratio map on coarse isomorphism classes `StableClasses 0 n`. -/
def Ψ (n : ℕ) : StableClasses 0 n → (Inj4 n → RiemannSphere) :=
  Quotient.lift (fun A : StableMarked 0 n => crossRatio A) (by
    intro A B h
    obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp (show MarkedIso (markedRelation 0 n) A.val B.val from h)
    funext q
    exact (crossRatio_iso e q).symm)

@[simp] theorem Ψ_mk (A : StableMarked 0 n) (q : Inj4 n) :
    Ψ n (DMcoarsePoint (markedRelation 0 n) A) q = crossRatio A q := rfl

/-- Cross-ratio map on pointed classes `PointedClasses 0 n`. -/
def Ψpt (n : ℕ) : PointedClasses 0 n → (Inj4 n → RiemannSphere) × (Inj3 n → RiemannSphere) :=
  Quotient.lift (fun z : UniversalCurve (markedRelation 0 n) =>
      (crossRatio z.1, fun t => markStab z.1 t z.2)) (by
    intro z w h
    obtain ⟨f, hf, hmark, hpt⟩ := h
    obtain ⟨e, he⟩ := hf
    have heq : ∀ c, e.hom c = f c := fun c => congrArg (fun g : _ ≃ _ => g c) he
    have hmark' : ∀ i, e.hom (z.1.val.mark i) = w.1.val.mark i := fun i => (heq _).trans (hmark i)
    let e' : MarkedCurve.Iso z.1.val w.1.val := ⟨e.lift, e.hom, e.hom_ν, hmark'⟩
    ext q
    · exact (crossRatio_iso e' q).symm
    · dsimp only
      rw [← hpt, ← heq z.2]
      exact (markStab_iso e' q z.2).symm)

@[simp] theorem Ψpt_mk (A : StableMarked 0 n) (z : A.val.curve.C) :
    Ψpt n (intoUniversal A z) = (crossRatio A, fun t => markStab A t z) := rfl

theorem markStab_mark_eq_of_crossRatio_eq {A B : StableMarked 0 n}
    (h : ∀ q : Inj4 n, crossRatio A q = crossRatio B q) (t : Inj3 n) (i : Fin n) :
    markStab A t (A.val.mark i) = markStab B t (B.val.mark i) := by
  by_cases h0 : i = t 0
  · subst h0; rw [markStab, stabMap_p0, markStab, stabMap_p0]
  by_cases h1 : i = t 1
  · subst h1; rw [markStab, stabMap_p1, markStab, stabMap_p1]
  by_cases h2 : i = t 2
  · subst h2; rw [markStab, stabMap_p2, markStab, stabMap_p2]
  have hi : ∀ k : Fin 3, t k ≠ i := by
    intro k hk; fin_cases k
    · exact h0 hk.symm
    · exact h1 hk.symm
    · exact h2 hk.symm
  let q := t.extend i hi
  have hfst : q.fst3 = t := by
    apply DFunLike.ext; intro k
    change (if h : k.val < 3 then t ⟨k.val, h⟩ else i) = t k
    rw [dif_pos k.isLt]
  have h3 : q 3 = i := by
    change (if h : (3 : Fin 4).val < 3 then t ⟨3, h⟩ else i) = i
    rw [dif_neg (by decide)]
  have hq := h q
  unfold crossRatio at hq
  rwa [hfst, h3] at hq

/-! ### Auxiliary tree lemmas for injectivity -/

/-- Every half-tree `side A a` contains at least TWO distinct marks. -/
theorem exists_two_marks_in_side (A : StableMarked 0 n) {a : A.val.curve.N}
    (ha : a ∈ A.val.curve.branchPoints) :
    ∃ i j : Fin n, i ≠ j ∧
      (dirPt A (ConnectedComponents.mk a) (A.val.mark i)).1 = a ∧
      (dirPt A (ConnectedComponents.mk a) (A.val.mark j)).1 = a := by
  let b := A.val.curve.partner a
  let K := ConnectedComponents.mk b
  have hK_mem : K ∈ side A a ha := partner_mem_side A ha
  obtain ⟨hfin, h3⟩ := three_le_specialOn A K
  obtain ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, h01, h02, h12⟩ := (Set.two_lt_ncard hfin).mp (by omega)
  -- At least two of `s₀, s₁, s₂` are distinct from `b`.
  have htwo : ∃ u v : A.val.curve.N, u ∈ specialOn A.val K ∧ v ∈ specialOn A.val K ∧
      u ≠ v ∧ u ≠ b ∧ v ≠ b := by
    by_cases h0 : s₀ = b
    · exact ⟨s₁, s₂, hs₁, hs₂, h12, fun h => h01 (h0.trans h.symm), fun h => h02 (h0.trans h.symm)⟩
    · by_cases h1 : s₁ = b
      · exact ⟨s₀, s₂, hs₀, hs₂, h02, h0, fun h => h12 (h1.trans h.symm)⟩
      · exact ⟨s₀, s₁, hs₀, hs₁, h01, h0, h1⟩
  obtain ⟨u, v, hu, hv, huv, hub, hvb⟩ := htwo
  -- Helper: from any special point `s ≠ b` on `K`, extract a mark in `side A a` whose `dirPt K` is `s`.
  have pick : ∀ s ∈ specialOn A.val K, s ≠ b →
      ∃ i : Fin n, (dirPt A K (A.val.mark i)).1 = s ∧
        (dirPt A (ConnectedComponents.mk a) (A.val.mark i)).1 = a := by
    rintro s ⟨hsK, hsbr | ⟨i, hi⟩⟩ hsb
    · obtain ⟨i, x, hxν, hxs⟩ := exists_mark_in_side A hsbr
      have hpa := A.val.curve.paired_partner ha
      have hne : A.val.curve.ν s ≠ A.val.curve.ν a := by
        intro heq
        rcases A.val.curve.fibre_le_two a b s hpa.2 heq.symm with h' | h' | h'
        · exact hpa.1 h'
        · rw [← h'] at hsK; exact self_not_mem_side A ha (hsK.symm ▸ hK_mem)
        · exact hsb h'.symm
      have hnot : ConnectedComponents.mk a ∉ side A s hsbr := by
        intro hmem
        exact self_not_mem_side A hsbr (hsK.symm ▸ (side_step A hsbr ha hne.symm).mp hmem)
      have hsub := side_subset_of_not_mem A ha hsbr hne (hsK.symm ▸ hK_mem) hnot
      exact ⟨i, dirPt_eq_of_side A hsbr hsK hxν hxs, dirPt_eq_of_side A ha rfl hxν (hsub hxs)⟩
    · exact ⟨i, by rw [hi, dirPt_ν, dirNorm_of_mem A hsK],
        dirPt_eq_of_side A ha rfl hi.symm (hsK.symm ▸ hK_mem)⟩
  obtain ⟨i, hiK, hia⟩ := pick u hu hub
  obtain ⟨j, hjK, hja⟩ := pick v hv hvb
  exact ⟨i, j, fun h => huv (hiK.symm.trans ((by rw [h] : (dirPt A K (A.val.mark i)).1 = _).trans hjK)),
    hia, hja⟩

/-- A mark `i` lies on component `K` iff no other mark `j ≠ i` shares its direction from `K`. -/
theorem mark_on_comp_iff (A : StableMarked 0 n) (K : Comp A) (i : Fin n) :
    ConnectedComponents.mk (smoothLift A (A.val.mark_not_mem_nodes i)) = K ↔
      ∀ j : Fin n, dirPt A K (A.val.mark j) = dirPt A K (A.val.mark i) → j = i := by
  let x := smoothLift A (A.val.mark_not_mem_nodes i)
  have hxν : A.val.curve.ν x = A.val.mark i := smoothLift_ν A _
  constructor
  · intro hK j hj
    have hdi : (dirPt A K (A.val.mark i)).1 = x := dirPt_eq_of_smooth_mem A _ hK
    let y := smoothLift A (A.val.mark_not_mem_nodes j)
    have hyν : A.val.curve.ν y = A.val.mark j := smoothLift_ν A _
    by_cases hyK : ConnectedComponents.mk y = K
    · have hdj : (dirPt A K (A.val.mark j)).1 = y := dirPt_eq_of_smooth_mem A _ hyK
      have hxy : y = x := hdj.symm.trans ((congrArg Subtype.val hj).trans hdi)
      exact A.val.legal.1 (hyν.symm.trans ((congrArg A.val.curve.ν hxy).trans hxν))
    · rw [← hyν, dirPt_ν] at hj
      obtain ⟨ha, _, _⟩ := dirNorm_of_ne A hyK
      rw [congrArg Subtype.val hj, hdi] at ha
      exact absurd ha (smoothLift_not_branch A _)
  · intro huniq
    by_contra hxK
    obtain ⟨ha, haK, hxa⟩ := dirNorm_of_ne A hxK
    let a := (dirNorm A K x).1
    have hdi : (dirPt A K (A.val.mark i)).1 = a := by rw [← hxν, dirPt_ν]
    obtain ⟨j₁, j₂, hj12, hj1, hj2⟩ := exists_two_marks_in_side A ha
    rw [haK] at hj1 hj2
    have e1 : j₁ = i := huniq j₁ (Subtype.ext (hj1.trans hdi.symm))
    have e2 : j₂ = i := huniq j₂ (Subtype.ext (hj2.trans hdi.symm))
    exact hj12 (e1.trans e2.symm)

/-- Two distinct components `K₁ ≠ K₂` have paired branch points `a ∈ E K₁, b ∈ E K₂` iff the
sets of marks in direction `a` from `K₁` and direction `b` from `K₂` are complementary! -/
theorem paired_iff_mark_complement (A : StableMarked 0 n) {K₁ K₂ : Comp A} (hK : K₁ ≠ K₂)
    (a : ↥(compOpen A K₁)) (b : ↥(compOpen A K₂)) :
    A.val.curve.Paired a.1 b.1 ↔
      ∀ i : Fin n, (dirPt A K₁ (A.val.mark i) = a) ↔ (dirPt A K₂ (A.val.mark i) ≠ b) := by
  constructor
  · intro hp i
    have ha : a.1 ∈ A.val.curve.branchPoints := ⟨b.1, hp⟩
    have hb : b.1 ∈ A.val.curve.branchPoints := ⟨a.1, hp.symm⟩
    have hpa : A.val.curve.partner a.1 = b.1 := A.val.curve.partner_eq hp
    let x := smoothLift A (A.val.mark_not_mem_nodes i)
    have hxν : A.val.curve.ν x = A.val.mark i := smoothLift_ν A _
    have hiff_a : dirPt A K₁ (A.val.mark i) = a ↔ ConnectedComponents.mk x ∈ side A a.1 ha := by
      constructor
      · intro h
        by_cases hxK : ConnectedComponents.mk x = K₁
        · have h1 := dirPt_eq_of_smooth_mem A (A.val.mark_not_mem_nodes i) hxK
          rw [congrArg Subtype.val h] at h1
          exact absurd (h1 ▸ ha) (smoothLift_not_branch A _)
        · rw [← hxν, dirPt_ν] at h
          obtain ⟨hd, _, hxd⟩ := dirNorm_of_ne A hxK
          exact mem_side_of_eq A hd ha (congrArg Subtype.val h) hxd
      · intro hx; exact Subtype.ext (dirPt_eq_of_side A ha a.2 hxν hx)
    have hiff_b : dirPt A K₂ (A.val.mark i) = b ↔ ConnectedComponents.mk x ∈ side A b.1 hb := by
      constructor
      · intro h
        by_cases hxK : ConnectedComponents.mk x = K₂
        · have h1 := dirPt_eq_of_smooth_mem A (A.val.mark_not_mem_nodes i) hxK
          rw [congrArg Subtype.val h] at h1
          exact absurd (h1 ▸ hb) (smoothLift_not_branch A _)
        · rw [← hxν, dirPt_ν] at h
          obtain ⟨hd, _, hxd⟩ := dirNorm_of_ne A hxK
          exact mem_side_of_eq A hd hb (congrArg Subtype.val h) hxd
      · intro hx; exact Subtype.ext (dirPt_eq_of_side A hb b.2 hxν hx)
    rw [hiff_a]
    change ConnectedComponents.mk x ∈ side A a.1 ha ↔ ¬ (dirPt A K₂ (A.val.mark i) = b)
    rw [hiff_b]
    constructor
    · intro h1 h2
      have h2' := mem_side_of_eq A hb
        ⟨a.1, (A.val.curve.paired_partner ha).1.symm, (A.val.curve.paired_partner ha).2.symm⟩ hpa.symm h2
      exact side_disjoint_partner A ha _ ⟨h1, h2'⟩
    · intro hnot
      rcases mem_side_or_partner A ha (ConnectedComponents.mk x) with h1 | h2
      · exact h1
      · exfalso
        exact hnot (mem_side_of_eq A _ hb hpa h2)
  · intro hcomp
    -- Let `d₁` be the direction from `K₁` to `K₂`, and `d₂` be the direction from `K₂` to `K₁`.
    obtain ⟨d₁, hd₁, hd₁K, hK₂d₁⟩ := (existsUnique_dir A K₁ K₂ hK.symm).exists
    obtain ⟨d₂, hd₂, hd₂K, hK₁d₂⟩ := (existsUnique_dir A K₂ K₁ hK).exists
    -- First show `a.1 = d₁` and `b.1 = d₂`: pick a mark `i` with `dirPt K₂ i ≠ b`?
    -- Actually: every mark in `side A d₁`? Wait: if `a.1 ≠ d₁`, pick a mark `i` on `K₂` (or in a
    -- branch of `K₂` other than `d₂`, which exists since `K₂` has ≥ 3 special points!).
    -- Wait: since `K₂` has ≥ 3 special points, there is a special point `s ≠ d₂` on `K₂` AND `s ≠ b.1`!
    obtain ⟨hfin2, h32⟩ := three_le_specialOn A K₂
    obtain ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, h01, h02, h12⟩ := (Set.two_lt_ncard hfin2).mp (by omega)
    have pick2 : ∀ s ∈ specialOn A.val K₂, ∃ i : Fin n, (dirPt A K₂ (A.val.mark i)).1 = s := by
      rintro s ⟨hsK, hsbr | ⟨i, hi⟩⟩
      · obtain ⟨i, x, hxν, hxs⟩ := exists_mark_in_side A hsbr
        exact ⟨i, dirPt_eq_of_side A hsbr hsK hxν hxs⟩
      · exact ⟨i, by rw [hi, dirPt_ν, dirNorm_of_mem A hsK]⟩
    -- Pick a special point `s` on `K₂` distinct from both `d₂` and `b.1`.
    have hex_s2 : ∃ s ∈ specialOn A.val K₂, s ≠ d₂ ∧ s ≠ b.1 := by
      by_cases h0 : s₀ ≠ d₂ ∧ s₀ ≠ b.1
      · exact ⟨s₀, hs₀, h0⟩
      by_cases h1 : s₁ ≠ d₂ ∧ s₁ ≠ b.1
      · exact ⟨s₁, hs₁, h1⟩
      by_cases h2 : s₂ ≠ d₂ ∧ s₂ ≠ b.1
      · exact ⟨s₂, hs₂, h2⟩
      push_neg at h0 h1 h2
      by_cases e0 : s₀ = d₂
      · by_cases e1 : s₁ = d₂
        · exact absurd (e0.trans e1.symm) h01
        · have hb1 := h1 e1
          by_cases e2 : s₂ = d₂
          · exact absurd (e0.trans e2.symm) h02
          · exact absurd (hb1.trans (h2 e2).symm) h12
      · have hb0 := h0 e0
        by_cases e1 : s₁ = d₂
        · by_cases e2 : s₂ = d₂
          · exact absurd (e1.trans e2.symm) h12
          · exact absurd (hb0.trans (h2 e2).symm) h02
        · exact absurd (hb0.trans (h1 e1).symm) h01
    obtain ⟨s, hs, hsd₂, hsb⟩ := hex_s2
    obtain ⟨i, hi⟩ := pick2 s hs
    -- Since `dirPt K₂ (mark i) = s ≠ d₂`, `mark i` lies in `side A d₁`!
    have hid₁ : (dirPt A K₁ (A.val.mark i)).1 = d₁ := by
      let x := smoothLift A (A.val.mark_not_mem_nodes i)
      have hxν : A.val.curve.ν x = A.val.mark i := smoothLift_ν A _
      have hnot_d₂ : ConnectedComponents.mk x ∉ side A d₂ hd₂ := by
        intro hm
        exact hsd₂ (hi.symm.trans (dirPt_eq_of_side A hd₂ hd₂K hxν hm))
      -- Every component outside `side A d₂` lies in `side A d₁`!
      have h_in_d₁ : ConnectedComponents.mk x ∈ side A d₁ hd₁ := by
        by_cases hxd₁ : ConnectedComponents.mk x = K₂
        · exact hxd₁ ▸ hK₂d₁
        · obtain ⟨u, hu, huK₂, hxu⟩ := (existsUnique_dir A K₂ (ConnectedComponents.mk x) hxd₁).exists
          have hu_ne : u ≠ d₂ := fun heq => hnot_d₂ (heq ▸ hxu)
          have hne_u : A.val.curve.ν u ≠ A.val.curve.ν d₁ := by
            intro heq
            have hpd := A.val.curve.paired_partner hd₁
            rcases A.val.curve.fibre_le_two d₁ (A.val.curve.partner d₁) u hpd.2 heq.symm with h' | h' | h'
            · exact hpd.1 h'
            · exact hK (hd₁K.symm.trans ((congrArg ConnectedComponents.mk h').trans huK₂))
            · -- `u = partner d₁`: then `K₁ ∈ side A u`, contradicting `u ≠ d₂`!
              have hK₁u : K₁ ∈ side A u hu := by
                have hpu : A.val.curve.partner u = d₁ := by rw [← h', A.val.curve.partner_partner d₁]
                have := partner_mem_side A hu
                rwa [hpu, hd₁K] at this
              exact hu_ne ((existsUnique_dir A K₂ K₁ hK).unique ⟨hu, huK₂, hK₁u⟩ ⟨hd₂, hd₂K, hK₁d₂⟩)
          have hnot_K₁ : ConnectedComponents.mk d₁ ∉ side A u hu := by
            intro hm
            exact hu_ne ((existsUnique_dir A K₂ K₁ hK).unique ⟨hu, huK₂, hd₁K ▸ hm⟩ ⟨hd₂, hd₂K, hK₁d₂⟩)
          exact side_subset_of_not_mem A hd₁ hu hne_u (huK₂.symm ▸ hK₂d₁) hnot_K₁ hxu
      exact dirPt_eq_of_side A hd₁ hd₁K hxν h_in_d₁
    have ha_eq : a.1 = d₁ := by
      have hi_ne_b : dirPt A K₂ (A.val.mark i) ≠ b := fun h => hsb (hi.symm.trans (congrArg Subtype.val h))
      have hi_eq_a := (hcomp i).mpr hi_ne_b
      exact (congrArg Subtype.val hi_eq_a).symm.trans hid₁
    -- Symmetrically, `b.1 = d₂`!
    obtain ⟨hfin1, h31⟩ := three_le_specialOn A K₁
    obtain ⟨t₀, ht₀, t₁, ht₁, t₂, ht₂, g01, g02, g12⟩ := (Set.two_lt_ncard hfin1).mp (by omega)
    have pick1 : ∀ t ∈ specialOn A.val K₁, ∃ j : Fin n, (dirPt A K₁ (A.val.mark j)).1 = t := by
      rintro t ⟨htK, htbr | ⟨j, hj⟩⟩
      · obtain ⟨j, x, hxν, hxs⟩ := exists_mark_in_side A htbr
        exact ⟨j, dirPt_eq_of_side A htbr htK hxν hxs⟩
      · exact ⟨j, by rw [hj, dirPt_ν, dirNorm_of_mem A htK]⟩
    have hex_t1 : ∃ t ∈ specialOn A.val K₁, t ≠ d₁ ∧ t ≠ a.1 := by
      -- Since `a.1 = d₁`, just pick any of `t₀, t₁` distinct from `d₁`!
      by_cases h0 : t₀ = d₁
      · exact ⟨t₁, ht₁, fun h => g01 (h0.trans h.symm), fun h => g01 (h0.trans (ha_eq.symm.trans h.symm))⟩
      · exact ⟨t₀, ht₀, h0, fun h => h0 (h.trans ha_eq)⟩
    obtain ⟨t, ht, htd₁, hta⟩ := hex_t1
    obtain ⟨j, hj⟩ := pick1 t ht
    have hjd₂ : (dirPt A K₂ (A.val.mark j)).1 = d₂ := by
      let x := smoothLift A (A.val.mark_not_mem_nodes j)
      have hxν : A.val.curve.ν x = A.val.mark j := smoothLift_ν A _
      have hnot_d₁ : ConnectedComponents.mk x ∉ side A d₁ hd₁ := by
        intro hm
        exact htd₁ (hj.symm.trans (dirPt_eq_of_side A hd₁ hd₁K hxν hm))
      have h_in_d₂ : ConnectedComponents.mk x ∈ side A d₂ hd₂ := by
        by_cases hxd₂ : ConnectedComponents.mk x = K₁
        · exact hxd₂ ▸ hK₁d₂
        · obtain ⟨u, hu, huK₁, hxu⟩ := (existsUnique_dir A K₁ (ConnectedComponents.mk x) hxd₂).exists
          have hu_ne : u ≠ d₁ := fun heq => hnot_d₁ (heq ▸ hxu)
          have hne_u : A.val.curve.ν u ≠ A.val.curve.ν d₂ := by
            intro heq
            have hpd := A.val.curve.paired_partner hd₂
            rcases A.val.curve.fibre_le_two d₂ (A.val.curve.partner d₂) u hpd.2 heq.symm with h' | h' | h'
            · exact hpd.1 h'
            · exact hK.symm (hd₂K.symm.trans ((congrArg ConnectedComponents.mk h').trans huK₁))
            · have hK₂u : K₂ ∈ side A u hu := by
                have hpu : A.val.curve.partner u = d₂ := by rw [← h', A.val.curve.partner_partner d₂]
                have := partner_mem_side A hu
                rwa [hpu, hd₂K] at this
              exact hu_ne ((existsUnique_dir A K₁ K₂ hK.symm).unique ⟨hu, huK₁, hK₂u⟩ ⟨hd₁, hd₁K, hK₂d₁⟩)
          have hnot_K₂ : ConnectedComponents.mk d₂ ∉ side A u hu := by
            intro hm
            exact hu_ne ((existsUnique_dir A K₁ K₂ hK.symm).unique ⟨hu, huK₁, hd₂K ▸ hm⟩ ⟨hd₁, hd₁K, hK₂d₁⟩)
          exact side_subset_of_not_mem A hd₂ hu hne_u (huK₁.symm ▸ hK₁d₂) hnot_K₂ hxu
      exact dirPt_eq_of_side A hd₂ hd₂K hxν h_in_d₂
    have hb_eq : b.1 = d₂ := by
      have hj_ne_a : dirPt A K₁ (A.val.mark j) ≠ a := fun h => hta (hj.symm.trans (congrArg Subtype.val h))
      have hj_eq_b : dirPt A K₂ (A.val.mark j) = b := by
        by_contra hnb
        exact hj_ne_a ((hcomp j).mpr hnb)
      exact (congrArg Subtype.val hj_eq_b).symm.trans hjd₂
    -- Finally, `d₁` and `d₂` MUST be paired! Otherwise `K₃ := mk (partner d₁)` is strictly
    -- between `K₁` and `K₂` (`K₃ ≠ K₂`), so `K₃` has a 3rd special point giving a mark in BOTH
    -- `side A d₁` AND `side A d₂`, contradicting `hcomp`!
    rw [ha_eq, hb_eq]
    by_contra hnot_paired
    let K₃ := ConnectedComponents.mk (A.val.curve.partner d₁)
    have hK₃_ne_K₂ : K₃ ≠ K₂ := by
      intro h32'
      apply hnot_paired
      have hpa := A.val.curve.paired_partner hd₁
      have hK₁_mem : K₁ ∈ side A (A.val.curve.partner d₁) ⟨d₁, hpa.1.symm, hpa.2.symm⟩ := by
        have := partner_mem_side A (⟨d₁, hpa.1.symm, hpa.2.symm⟩ : A.val.curve.partner d₁ ∈ A.val.curve.branchPoints)
        rwa [A.val.curve.partner_partner d₁, hd₁K] at this
      have heq := (existsUnique_dir A K₂ K₁ hK).unique
        ⟨⟨d₁, hpa.1.symm, hpa.2.symm⟩, h32', hK₁_mem⟩ ⟨hd₂, hd₂K, hK₁d₂⟩
      exact heq ▸ hpa
    -- `K₃ ∈ side A d₁` and `K₃ ∈ side A d₂`, with `dir K₃ K₁ = partner d₁` and `dir K₃ K₂ = e₃ ≠ partner d₁`.
    obtain ⟨e₃, he₃, he₃K, hK₂e₃⟩ := (existsUnique_dir A K₃ K₂ hK₃_ne_K₂.symm).exists
    have hpd₁ := A.val.curve.paired_partner hd₁
    have hpd₁_br : A.val.curve.partner d₁ ∈ A.val.curve.branchPoints := ⟨d₁, hpd₁.1.symm, hpd₁.2.symm⟩
    obtain ⟨hfin3, h33⟩ := three_le_specialOn A K₃
    obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, f01, f02, f12⟩ := (Set.two_lt_ncard hfin3).mp (by omega)
    have hex_r : ∃ r ∈ specialOn A.val K₃, r ≠ A.val.curve.partner d₁ ∧ r ≠ e₃ := by
      by_cases h0 : r₀ ≠ A.val.curve.partner d₁ ∧ r₀ ≠ e₃
      · exact ⟨r₀, hr₀, h0⟩
      by_cases h1 : r₁ ≠ A.val.curve.partner d₁ ∧ r₁ ≠ e₃
      · exact ⟨r₁, hr₁, h1⟩
      by_cases h2 : r₂ ≠ A.val.curve.partner d₁ ∧ r₂ ≠ e₃
      · exact ⟨r₂, hr₂, h2⟩
      push_neg at h0 h1 h2
      by_cases e0 : r₀ = A.val.curve.partner d₁
      · by_cases e1 : r₁ = A.val.curve.partner d₁
        · exact absurd (e0.trans e1.symm) f01
        · have hb1 := h1 e1
          by_cases e2 : r₂ = A.val.curve.partner d₁
          · exact absurd (e0.trans e2.symm) f02
          · exact absurd (hb1.trans (h2 e2).symm) f12
      · have hb0 := h0 e0
        by_cases e1 : r₁ = A.val.curve.partner d₁
        · by_cases e2 : r₂ = A.val.curve.partner d₁
          · exact absurd (e1.trans e2.symm) f12
          · exact absurd (hb0.trans (h2 e2).symm) f02
        · exact absurd (hb0.trans (h1 e1).symm) f01
    obtain ⟨r, ⟨hrK, hrbr | ⟨m, hm⟩⟩, hrp, hre⟩ := hex_r
    · obtain ⟨m, x, hxν, hxr⟩ := exists_mark_in_side A hrbr
      -- `x` lies in `side A r ⊂ side A d₁` AND in `side A r ⊂ side A d₂`!
      have hne_rd₁ : A.val.curve.ν r ≠ A.val.curve.ν d₁ := by
        intro heq
        rcases A.val.curve.fibre_le_two d₁ (A.val.curve.partner d₁) r hpd₁.2 heq.symm with h' | h' | h'
        · exact hpd₁.1 h'
        · rw [← h'] at hrK; exact self_not_mem_side A hd₁ (hrK.symm ▸ partner_mem_side A hd₁)
        · exact hrp h'.symm
      have hnot_d₁_r : ConnectedComponents.mk d₁ ∉ side A r hrbr := by
        intro hmem
        exact self_not_mem_side A hrbr (hrK.symm ▸ (side_step A hrbr hd₁ hne_rd₁.symm).mp hmem)
      have hmd₁ : ConnectedComponents.mk x ∈ side A d₁ hd₁ :=
        side_subset_of_not_mem A hd₁ hrbr hne_rd₁ (hrK.symm ▸ partner_mem_side A hd₁) hnot_d₁_r hxr
      have hK₃_in_d₂ : K₃ ∈ side A d₂ hd₂ := by
        have hne_d1d2 : A.val.curve.ν d₁ ≠ A.val.curve.ν d₂ := by
          intro heq
          rcases A.val.curve.fibre_le_two d₁ (A.val.curve.partner d₁) d₂ hpd₁.2 heq with h' | h' | h'
          · exact hpd₁.1 h'
          · exact hK (hd₁K.symm.trans ((congrArg ConnectedComponents.mk h').trans hd₂K))
          · exact hK₃_ne_K₂ ((congrArg ConnectedComponents.mk h').trans hd₂K)
        exact (side_step A hd₂ hd₁ hne_d1d2).mp (hd₁K.symm ▸ hK₁d₂)
      have hne_rd₂ : A.val.curve.ν r ≠ A.val.curve.ν d₂ := by
        intro heq
        have hpd₂ := A.val.curve.paired_partner hd₂
        rcases A.val.curve.fibre_le_two d₂ (A.val.curve.partner d₂) r hpd₂.2 heq.symm with h' | h' | h'
        · exact hpd₂.1 h'
        · exact hK₃_ne_K₂ (hrK.symm.trans ((congrArg ConnectedComponents.mk h'.symm).trans hd₂K))
        · have hK₂r : K₂ ∈ side A r hrbr := by
            have hpr : A.val.curve.partner r = d₂ := by rw [← h', A.val.curve.partner_partner d₂]
            have := partner_mem_side A hrbr
            rwa [hpr, hd₂K] at this
          exact hre ((existsUnique_dir A K₃ K₂ hK₃_ne_K₂.symm).unique ⟨hrbr, hrK, hK₂r⟩ ⟨he₃, he₃K, hK₂e₃⟩)
      have hnot_d₂_r : ConnectedComponents.mk d₂ ∉ side A r hrbr := by
        intro hmem
        exact hre ((existsUnique_dir A K₃ K₂ hK₃_ne_K₂.symm).unique
          ⟨hrbr, hrK, hd₂K ▸ hmem⟩ ⟨he₃, he₃K, hK₂e₃⟩)
      have hmd₂ : ConnectedComponents.mk x ∈ side A d₂ hd₂ :=
        side_subset_of_not_mem A hd₂ hrbr hne_rd₂ (hrK.symm ▸ hK₃_in_d₂) hnot_d₂_r hxr
      have hm1 : dirPt A K₁ (A.val.mark m) = a := Subtype.ext ((dirPt_eq_of_side A hd₁ hd₁K hxν hmd₁).trans ha_eq.symm)
      have hm2 : dirPt A K₂ (A.val.mark m) = b := Subtype.ext ((dirPt_eq_of_side A hd₂ hd₂K hxν hmd₂).trans hb_eq.symm)
      exact ((hcomp m).mp hm1) hm2
    · -- `r` is a mark `m` directly on `K₃`!
      have hK₃_in_d₂ : K₃ ∈ side A d₂ hd₂ := by
        have hne_d1d2 : A.val.curve.ν d₁ ≠ A.val.curve.ν d₂ := by
          intro heq
          rcases A.val.curve.fibre_le_two d₁ (A.val.curve.partner d₁) d₂ hpd₁.2 heq with h' | h' | h'
          · exact hpd₁.1 h'
          · exact hK (hd₁K.symm.trans ((congrArg ConnectedComponents.mk h').trans hd₂K))
          · exact hK₃_ne_K₂ ((congrArg ConnectedComponents.mk h').trans hd₂K)
        exact (side_step A hd₂ hd₁ hne_d1d2).mp (hd₁K.symm ▸ hK₁d₂)
      have hm1 : dirPt A K₁ (A.val.mark m) = a :=
        Subtype.ext ((dirPt_eq_of_side A hd₁ hd₁K hm.symm (hrK.symm ▸ partner_mem_side A hd₁)).trans ha_eq.symm)
      have hm2 : dirPt A K₂ (A.val.mark m) = b :=
        Subtype.ext ((dirPt_eq_of_side A hd₂ hd₂K hm.symm (hrK.symm ▸ hK₃_in_d₂)).trans hb_eq.symm)
      exact ((hcomp m).mp hm1) hm2

/-! ### Injectivity of `Ψ` and `Ψpt` -/

/-- Helper to build a triple embedding `Fin 3 ↪ Fin n` from three pairwise distinct indices. -/
def mkInj3 {n : ℕ} {i₀ i₁ i₂ : Fin n} (h01 : i₀ ≠ i₁) (h12 : i₁ ≠ i₂) (h02 : i₀ ≠ i₂) : Inj3 n :=
  ⟨![i₀, i₁, i₂], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · rfl
    · exact absurd hab h12
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
    · rfl⟩

/-- Biholomorphism between equal component opens. -/
private def compCast {A : StableMarked 0 n} {K L : Comp A} (h : K = L) :
    ↥(compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ↥(compOpen A L) where
  toFun u := ⟨u.1, by show u.1 ∈ E A.val L; rw [← h]; exact u.2⟩
  invFun u := ⟨u.1, by show u.1 ∈ E A.val K; rw [h]; exact u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    intro x
    have h1 := (contMDiff_subtype_val (U := compOpen A K) (I := 𝓘(ℂ, ℂ)) (n := ω)) x
    rw [contMDiffAt_iff] at h1 ⊢
    exact ⟨(continuous_subtype_val.subtype_mk _).continuousAt, h1.2⟩
  contMDiff_invFun := by
    intro x
    have h1 := (contMDiff_subtype_val (U := compOpen A L) (I := 𝓘(ℂ, ℂ)) (n := ω)) x
    rw [contMDiffAt_iff] at h1 ⊢
    exact ⟨(continuous_subtype_val.subtype_mk _).continuousAt, h1.2⟩

/-- **Cross-ratio injectivity**: two stable genus-0 `n`-marked curves with the same 4-point
cross-ratios are isomorphic. -/
theorem Ψ_injective (n : ℕ) (_hn : stableRange 0 n) : Function.Injective (Ψ n) := by
  intro x y hxy
  obtain ⟨A, rfl⟩ := Quotient.exists_rep x
  obtain ⟨B, rfl⟩ := Quotient.exists_rep y
  apply (DMcoarsePoint_eq (markedRelation 0 n) A B).mpr
  apply markedIso_iff_nonemptyIso.mpr
  have hcr : ∀ q : Inj4 n, crossRatio A q = crossRatio B q := fun q => congrFun hxy q
  have hms : ∀ (t : Inj3 n) (i : Fin n),
      markStab A t (A.val.mark i) = markStab B t (B.val.mark i) :=
    markStab_mark_eq_of_crossRatio_eq hcr
  -- Key: `markMedian A t₁ = markMedian A t₂` iff `markStab A t₁` separates `t₂ 0, t₂ 1, t₂ 2`.
  have hmed_iff : ∀ (C : StableMarked 0 n) (t₁ t₂ : Inj3 n),
      markMedian C t₁ = markMedian C t₂ ↔
        markStab C t₁ (C.val.mark (t₂ 0)) ≠ markStab C t₁ (C.val.mark (t₂ 1)) ∧
        markStab C t₁ (C.val.mark (t₂ 1)) ≠ markStab C t₁ (C.val.mark (t₂ 2)) ∧
        markStab C t₁ (C.val.mark (t₂ 0)) ≠ markStab C t₁ (C.val.mark (t₂ 2)) := by
    intro C t₁ t₂
    have heq : ∀ i j, markStab C t₁ (C.val.mark i) ≠ markStab C t₁ (C.val.mark j) ↔
        dirPt C (markMedian C t₁) (C.val.mark i) ≠ dirPt C (markMedian C t₁) (C.val.mark j) :=
      fun i j => not_congr (stabMap_eq_iff C _ _ _ _ _ _ _ _)
    rw [heq, heq, heq]
    constructor
    · intro h; rw [h]; exact median_spec C _ _ _ _ _ _
    · intro h; exact median_unique C _ _ _ _ _ _ (markMedian C t₁) h
  have hmed_eq : ∀ t₁ t₂ : Inj3 n, markMedian A t₁ = markMedian A t₂ ↔ markMedian B t₁ = markMedian B t₂ := by
    intro t₁ t₂
    rw [hmed_iff A, hmed_iff B, hms, hms, hms]
  -- Every component is a `markMedian`.
  have hsurj : ∀ (C : StableMarked 0 n) (K : Comp C), ∃ t : Inj3 n, markMedian C t = K := by
    intro C K
    obtain ⟨i₀, i₁, i₂, h01, h12, h02, hd01, hd12, hd02⟩ := exists_marks_median C K
    exact ⟨mkInj3 h01 h12 h02, (median_unique C _ _ _ _ _ _ K ⟨hd01, hd12, hd02⟩).symm⟩
  -- Canonical bijection of components `Fcomp : Comp A ≃ Comp B`.
  let tA : Comp A → Inj3 n := fun K => (hsurj A K).choose
  have htA : ∀ K, markMedian A (tA K) = K := fun K => (hsurj A K).choose_spec
  let tB : Comp B → Inj3 n := fun L => (hsurj B L).choose
  have htB : ∀ L, markMedian B (tB L) = L := fun L => (hsurj B L).choose_spec
  let Fcomp : Comp A ≃ Comp B :=
    { toFun := fun K => markMedian B (tA K)
      invFun := fun L => markMedian A (tB L)
      left_inv := fun K => by
        dsimp only
        conv_rhs => rw [← htA K]
        exact (hmed_eq (tB (markMedian B (tA K))) (tA K)).mpr (htB _)
      right_inv := fun L => by
        dsimp only
        conv_rhs => rw [← htB L]
        exact (hmed_eq (tA (markMedian A (tB L))) (tB L)).mp (htA _) }
  -- On each component `K`, define the biholomorphism `φK : compOpen A K ≃ₘ^ω compOpen B (Fcomp K)`.
  let toSphereA : ∀ K : Comp A, ↥(compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere := fun K =>
    have hm := median_spec A (A.val.mark_not_mem_nodes (tA K 0))
      (A.val.mark_not_mem_nodes (tA K 1)) (A.val.mark_not_mem_nodes (tA K 2))
      (A.val.legal.1.ne ((tA K).injective.ne (by decide)))
      (A.val.legal.1.ne ((tA K).injective.ne (by decide)))
      (A.val.legal.1.ne ((tA K).injective.ne (by decide)))
    let eK := compCast (htA K).symm
    let ψ' := (component_biholo_sphere A (markMedian A (tA K))).some
    (eK.trans ψ').trans (sphereCRDiffeo
      (fun h => hm.1 (ψ'.injective h))
      (fun h => hm.2.1 (ψ'.injective h))
      (fun h => hm.2.2 (ψ'.injective h)))
  have htoSphereA : ∀ (K : Comp A) (x : ↥(compOpen A K)),
      toSphereA K x = markStab A (tA K) (A.val.curve.ν x.1) := by
    intro K x
    change sphereCRDiffeo _ _ _
      ((component_biholo_sphere A (markMedian A (tA K))).some (compCast (htA K).symm x)) =
      markStab A (tA K) (A.val.curve.ν x.1)
    rw [sphereCRDiffeo_apply]
    unfold markStab stabMap
    have hdir : compCast (htA K).symm x = dirPt A (markMedian A (tA K)) (A.val.curve.ν x.1) := by
      have hx : ConnectedComponents.mk x.1 = markMedian A (tA K) := x.2.trans (htA K).symm
      apply Subtype.ext
      change x.1 = (dirPt A (markMedian A (tA K)) (A.val.curve.ν x.1)).1
      rw [dirPt_ν, dirNorm_of_mem A hx]
    rw [hdir]
    rfl
  let toSphereB : ∀ K : Comp A, ↥(compOpen B (Fcomp K)) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere := fun K =>
    have hm := median_spec B (B.val.mark_not_mem_nodes (tA K 0))
      (B.val.mark_not_mem_nodes (tA K 1)) (B.val.mark_not_mem_nodes (tA K 2))
      (B.val.legal.1.ne ((tA K).injective.ne (by decide)))
      (B.val.legal.1.ne ((tA K).injective.ne (by decide)))
      (B.val.legal.1.ne ((tA K).injective.ne (by decide)))
    let ψ' := (component_biholo_sphere B (markMedian B (tA K))).some
    ψ'.trans (sphereCRDiffeo
      (fun h => hm.1 (ψ'.injective h))
      (fun h => hm.2.1 (ψ'.injective h))
      (fun h => hm.2.2 (ψ'.injective h)))
  have htoSphereB : ∀ (K : Comp A) (y : ↥(compOpen B (Fcomp K))),
      toSphereB K y = markStab B (tA K) (B.val.curve.ν y.1) := by
    intro K y
    change sphereCRDiffeo _ _ _
      ((component_biholo_sphere B (markMedian B (tA K))).some y) =
      markStab B (tA K) (B.val.curve.ν y.1)
    rw [sphereCRDiffeo_apply]
    unfold markStab stabMap
    have hdir : y = dirPt B (markMedian B (tA K)) (B.val.curve.ν y.1) := by
      have hy : ConnectedComponents.mk y.1 = markMedian B (tA K) := y.2
      apply Subtype.ext
      rw [dirPt_ν, dirNorm_of_mem B hy]
    conv_lhs => rw [hdir]
    rfl
  let φK : ∀ K : Comp A, ↥(compOpen A K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ↥(compOpen B (Fcomp K)) :=
    fun K => (toSphereA K).trans (toSphereB K).symm
  -- Key property of `φK`: it matches `dirPt` of EVERY mark!
  have hφK_dir : ∀ (K : Comp A) (i : Fin n),
      φK K (dirPt A K (A.val.mark i)) = dirPt B (Fcomp K) (B.val.mark i) := by
    intro K i
    apply (toSphereB K).injective
    change toSphereB K ((toSphereB K).symm (toSphereA K (dirPt A K (A.val.mark i)))) =
      toSphereB K (dirPt B (Fcomp K) (B.val.mark i))
    rw [(toSphereB K).apply_symm_apply, htoSphereA, htoSphereB]
    have hdirA : markStab A (tA K) (A.val.curve.ν (dirPt A K (A.val.mark i)).1) =
        markStab A (tA K) (A.val.mark i) := by
      apply (stabMap_eq_iff A _ _ _ _ _ _ _ _).mpr
      apply Subtype.ext
      rw [dirPt_ν]
      have hmemA : ConnectedComponents.mk (dirPt A K (A.val.mark i)).1 =
          median A (A.val.mark_not_mem_nodes (tA K 0)) (A.val.mark_not_mem_nodes (tA K 1))
            (A.val.mark_not_mem_nodes (tA K 2))
            (A.val.legal.1.ne ((tA K).injective.ne (by decide)))
            (A.val.legal.1.ne ((tA K).injective.ne (by decide)))
            (A.val.legal.1.ne ((tA K).injective.ne (by decide))) :=
        (dirPt A K (A.val.mark i)).2.trans (htA K).symm
      rw [dirNorm_of_mem A hmemA]
      exact (congrArg (fun L => (dirPt A L (A.val.mark i)).1) (htA K)).symm
    have hdirB : markStab B (tA K) (B.val.curve.ν (dirPt B (Fcomp K) (B.val.mark i)).1) =
        markStab B (tA K) (B.val.mark i) := by
      apply (stabMap_eq_iff B _ _ _ _ _ _ _ _).mpr
      apply Subtype.ext
      rw [dirPt_ν]
      have hmemB : ConnectedComponents.mk (dirPt B (Fcomp K) (B.val.mark i)).1 =
          median B (B.val.mark_not_mem_nodes (tA K 0)) (B.val.mark_not_mem_nodes (tA K 1))
            (B.val.mark_not_mem_nodes (tA K 2))
            (B.val.legal.1.ne ((tA K).injective.ne (by decide)))
            (B.val.legal.1.ne ((tA K).injective.ne (by decide)))
            (B.val.legal.1.ne ((tA K).injective.ne (by decide))) :=
        (dirPt B (Fcomp K) (B.val.mark i)).2
      rw [dirNorm_of_mem B hmemB]
      rfl
    rw [hdirA, hdirB, hms]
  -- Glue `{φK}` into `Φ : A.val.curve.N ≃ₘ^ω B.val.curve.N`.
  let fwd : A.val.curve.N → B.val.curve.N := fun x => (φK (ConnectedComponents.mk x) ⟨x, rfl⟩).1
  let bwd : B.val.curve.N → A.val.curve.N := fun y =>
    ((φK (Fcomp.symm (ConnectedComponents.mk y))).symm
      ⟨y, by show ConnectedComponents.mk y = Fcomp (Fcomp.symm _); rw [Fcomp.apply_symm_apply]⟩).1
  have hfwd_comp : ∀ x, ConnectedComponents.mk (fwd x) = Fcomp (ConnectedComponents.mk x) :=
    fun x => (φK (ConnectedComponents.mk x) ⟨x, rfl⟩).2
  have hbwd_comp : ∀ y, ConnectedComponents.mk (bwd y) = Fcomp.symm (ConnectedComponents.mk y) :=
    fun y => ((φK (Fcomp.symm (ConnectedComponents.mk y))).symm _).2
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    let K := ConnectedComponents.mk x
    have h1 : Fcomp.symm (ConnectedComponents.mk (fwd x)) = K := by
      rw [hfwd_comp x, Fcomp.symm_apply_apply]
    change ((φK (Fcomp.symm (ConnectedComponents.mk (fwd x)))).symm _).1 = x
    have h2 : ∀ (K' : Comp A) (h : K' = K) (z : ↥(compOpen B (Fcomp K'))),
        z.1 = (φK K ⟨x, rfl⟩).1 → ((φK K').symm z).1 = x := by
      rintro _ rfl z hz
      have : z = φK K ⟨x, rfl⟩ := Subtype.ext hz
      rw [this, (φK K).symm_apply_apply]
    exact h2 _ h1 _ rfl
  have hright : Function.RightInverse bwd fwd := by
    intro y
    let L := ConnectedComponents.mk y
    let K := Fcomp.symm L
    have h1 : ConnectedComponents.mk (bwd y) = K := hbwd_comp y
    change (φK (ConnectedComponents.mk (bwd y)) ⟨bwd y, rfl⟩).1 = y
    have h2 : ∀ (K' : Comp A) (h : K' = K) (z : ↥(compOpen A K')),
        z.1 = ((φK K).symm ⟨y, by show L = Fcomp K; rw [Fcomp.apply_symm_apply]⟩).1 →
        (φK K' z).1 = y := by
      rintro _ rfl z hz
      have : z = (φK K).symm ⟨y, by show L = Fcomp K; rw [Fcomp.apply_symm_apply]⟩ := Subtype.ext hz
      rw [this, (φK K).apply_symm_apply]
    exact h2 _ h1 _ rfl
  have hfwd_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω fwd := by
    intro x
    haveI := locallyConnected A.val
    let K := ConnectedComponents.mk x
    let g : ↥(compOpen A K) → B.val.curve.N := fun u => (φK K u).1
    have hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g := contMDiff_subtype_val.comp (φK K).contMDiff
    have hsub : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun u : ↥(compOpen A K) => fwd u.1) ⟨x, rfl⟩ := by
      refine (hg ⟨x, rfl⟩).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      change (φK (ConnectedComponents.mk u.1) ⟨u.1, rfl⟩).1 = (φK K u).1
      have h2 : ∀ (K' : Comp A) (h : K' = K) (u' : ↥(compOpen A K')), u'.1 = u.1 →
          (φK K' u').1 = (φK K u).1 := by
        rintro _ rfl u' hu'
        rw [Subtype.ext hu']
      exact h2 (ConnectedComponents.mk u.1) u.2 ⟨u.1, rfl⟩ rfl
    exact contMDiffAt_subtype_iff.mp hsub
  have hbwd_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω bwd := by
    intro y
    haveI := locallyConnected B.val
    let L := ConnectedComponents.mk y
    let K := Fcomp.symm L
    let eL : ↥(compOpen B L) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ↥(compOpen B (Fcomp K)) :=
      compCast (Fcomp.apply_symm_apply L).symm
    let g : ↥(compOpen B L) → A.val.curve.N := fun u => ((φK K).symm (eL u)).1
    have hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g :=
      contMDiff_subtype_val.comp ((φK K).symm.contMDiff.comp eL.contMDiff)
    have hsub : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun u : ↥(compOpen B L) => bwd u.1) ⟨y, rfl⟩ := by
      refine (hg ⟨y, rfl⟩).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      change bwd u.1 = ((φK K).symm (eL u)).1
      have hu : ConnectedComponents.mk u.1 = L := u.2
      have h3 : ∀ (L' : Comp B) (h : L' = L) (u' : ↥(compOpen B L')), u'.1 = u.1 →
          ((φK (Fcomp.symm L')).symm ⟨u'.1, by show ConnectedComponents.mk u'.1 = _; rw [u'.2, Fcomp.apply_symm_apply]⟩).1 =
          ((φK K).symm (eL u)).1 := by
        rintro _ rfl u' hu'
        have : u' = u := Subtype.ext hu'
        subst this
        congr 1
      exact h3 (ConnectedComponents.mk u.1) hu ⟨u.1, rfl⟩ rfl
    exact contMDiffAt_subtype_iff.mp hsub
  let Φ : A.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B.val.curve.N :=
    ⟨⟨fwd, bwd, hleft, hright⟩, hfwd_hol, hbwd_hol⟩
  -- `Φ` preserves `Paired`!
  have hΦ_paired : ∀ a b : A.val.curve.N, A.val.curve.Paired a b ↔ B.val.curve.Paired (Φ a) (Φ b) := by
    intro a b
    let Ka := ConnectedComponents.mk a
    let Kb := ConnectedComponents.mk b
    by_cases hKab : Ka = Kb
    · constructor
      · intro hp; exact absurd hKab (paired_ne_comp A hp)
      · intro hp
        have hF : ConnectedComponents.mk (Φ a) = ConnectedComponents.mk (Φ b) := by
          rw [show Φ a = fwd a from rfl, show Φ b = fwd b from rfl, hfwd_comp, hfwd_comp]
          exact congrArg Fcomp hKab
        exact absurd hF (paired_ne_comp B hp)
    · have hFK : Fcomp Ka ≠ Fcomp Kb := Fcomp.injective.ne hKab
      have h1 := paired_iff_mark_complement A hKab ⟨a, rfl⟩ ⟨b, rfl⟩
      have h2 := paired_iff_mark_complement B hFK ⟨Φ a, hfwd_comp a⟩ ⟨Φ b, hfwd_comp b⟩
      rw [h1, h2]
      refine forall_congr' fun i => ?_
      have ea : dirPt A Ka (A.val.mark i) = ⟨a, rfl⟩ ↔
          dirPt B (Fcomp Ka) (B.val.mark i) = ⟨Φ a, hfwd_comp a⟩ := by
        rw [← hφK_dir Ka i]
        exact (φK Ka).injective.eq_iff.symm
      have eb : dirPt A Kb (A.val.mark i) = ⟨b, rfl⟩ ↔
          dirPt B (Fcomp Kb) (B.val.mark i) = ⟨Φ b, hfwd_comp b⟩ := by
        rw [← hφK_dir Kb i]
        exact (φK Kb).injective.eq_iff.symm
      exact iff_congr ea (not_congr eb)
  -- `Φ` respects `ν`-fibres, so it descends to `hom : A.val.curve.C ≃ B.val.curve.C`.
  have hΦ_ν : ∀ a b : A.val.curve.N, A.val.curve.ν a = A.val.curve.ν b ↔
      B.val.curve.ν (Φ a) = B.val.curve.ν (Φ b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · constructor
      · intro h; exact ((hΦ_paired a b).mp ⟨hab, h⟩).2
      · intro h; exact ((hΦ_paired a b).mpr ⟨Φ.injective.ne hab, h⟩).2
  let hom : A.val.curve.C ≃ B.val.curve.C :=
    quotientComparison A.val.curve.ν (B.val.curve.ν ∘ Φ) A.val.curve.ν_surjective
      (B.val.curve.ν_surjective.comp Φ.surjective) hΦ_ν
  have hhom_ν : ∀ x, hom (A.val.curve.ν x) = B.val.curve.ν (Φ x) :=
    quotientComparison_apply A.val.curve.ν (B.val.curve.ν ∘ Φ) A.val.curve.ν_surjective
      (B.val.curve.ν_surjective.comp Φ.surjective) hΦ_ν
  have hhom_mark : ∀ i : Fin n, hom (A.val.mark i) = B.val.mark i := by
    intro i
    let x := smoothLift A (A.val.mark_not_mem_nodes i)
    let K := ConnectedComponents.mk x
    have hxν : A.val.curve.ν x = A.val.mark i := smoothLift_ν A _
    have honA : ∀ j, dirPt A K (A.val.mark j) = dirPt A K (A.val.mark i) → j = i :=
      (mark_on_comp_iff A K i).mp rfl
    have honB : ∀ j, dirPt B (Fcomp K) (B.val.mark j) = dirPt B (Fcomp K) (B.val.mark i) → j = i := by
      intro j hj
      rw [← hφK_dir K j, ← hφK_dir K i] at hj
      exact honA j ((φK K).injective hj)
    have hK_B := (mark_on_comp_iff B (Fcomp K) i).mpr honB
    have hdirA : dirPt A K (A.val.mark i) = ⟨x, rfl⟩ :=
      Subtype.ext (dirPt_eq_of_smooth_mem A _ rfl)
    have hdirB : dirPt B (Fcomp K) (B.val.mark i) =
        ⟨smoothLift B (B.val.mark_not_mem_nodes i), hK_B⟩ :=
      Subtype.ext (dirPt_eq_of_smooth_mem B _ hK_B)
    have hΦx : Φ x = smoothLift B (B.val.mark_not_mem_nodes i) := by
      have h1 := hφK_dir K i
      rw [hdirA, hdirB] at h1
      exact congrArg Subtype.val h1
    rw [← hxν, hhom_ν, hΦx, smoothLift_ν]
  exact ⟨⟨Φ, hom, hhom_ν, hhom_mark⟩⟩

/-- **Pointed cross-ratio injectivity**: `Ψpt n` is injective for all `n ≥ 3`. -/
theorem Ψpt_injective (n : ℕ) (hn : stableRange 0 n) : Function.Injective (Ψpt n) := by
  intro p q hpq
  obtain ⟨⟨A, x⟩, rfl⟩ := Quotient.exists_rep p
  obtain ⟨⟨B, y⟩, rfl⟩ := Quotient.exists_rep q
  have h1 : Ψ n (DMcoarsePoint (markedRelation 0 n) A) =
      Ψ n (DMcoarsePoint (markedRelation 0 n) B) := congrArg Prod.fst hpq
  have hAB := Ψ_injective n hn h1
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ A B).mp hAB)
  have h2 : ∀ t : Inj3 n, markStab B t (e.hom x) = markStab B t y := fun t => by
    rw [markStab_iso e t x]
    exact congrFun (congrArg Prod.snd hpq) t
  -- Show `e.hom x = y`!
  suffices hxy : e.hom x = y by
    exact Quotient.sound ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, hxy⟩
  by_contra hne
  obtain ⟨u, hu⟩ := B.val.curve.ν_surjective (e.hom x)
  let K := ConnectedComponents.mk u
  have hsep : ∀ L : Comp B, (dirPt B L (e.hom x)).1 = (dirPt B L y).1 := by
    intro L
    obtain ⟨i₀, i₁, i₂, h01, h12, h02, hd01, hd12, hd02⟩ := exists_marks_median B L
    let t := mkInj3 h01 h12 h02
    have hL : markMedian B t = L := (median_unique B _ _ _ _ _ _ L ⟨hd01, hd12, hd02⟩).symm
    have hst := (stabMap_eq_iff B _ _ _ _ _ _ (e.hom x) y).mp (h2 t)
    exact (congrArg (fun M => (dirPt B M (e.hom x)).1) hL).symm.trans
      ((congrArg Subtype.val hst).trans (congrArg (fun M => (dirPt B M y).1) hL))
  -- Case 1: `y` has a lift on `K` too — then `dirPt B K` separates `e.hom x` and `y`!
  obtain ⟨v, hv⟩ := B.val.curve.ν_surjective y
  by_cases hvK : ConnectedComponents.mk v = K
  · have hdir1 : (dirPt B K (e.hom x)).1 = u := by rw [← hu, dirPt_ν, dirNorm_of_mem B rfl]
    have hdir2 : (dirPt B K y).1 = v := by rw [← hv, dirPt_ν, dirNorm_of_mem B hvK]
    have huv : u = v := hdir1.symm.trans ((hsep K).trans hdir2)
    exact hne (hu.symm.trans ((congrArg B.val.curve.ν huv).trans hv))
  · -- `v` is NOT on `K`, so `dirPt B K y` is a branch point `a` on `K` with `mk v ∈ side B a`.
    have hdir1 : (dirPt B K (e.hom x)).1 = u := by rw [← hu, dirPt_ν, dirNorm_of_mem B rfl]
    have hdir2 : (dirPt B K y).1 = (dirNorm B K v).1 := by rw [← hv, dirPt_ν]
    obtain ⟨ha, haK, hva⟩ := dirNorm_of_ne B hvK
    have hu_eq : u = (dirNorm B K v).1 := hdir1.symm.trans ((hsep K).trans hdir2)
    -- Thus `u` is a branch point on `K`, so `u' := partner u` is ALSO a lift of `e.hom x` on `K'`!
    have hubr : u ∈ B.val.curve.branchPoints := hu_eq ▸ ha
    let u' := B.val.curve.partner u
    let K' := ConnectedComponents.mk u'
    have hu'ν : B.val.curve.ν u' = e.hom x := (B.val.curve.ν_partner u).trans hu
    have hdir1' : (dirPt B K' (e.hom x)).1 = u' := by rw [← hu'ν, dirPt_ν, dirNorm_of_mem B rfl]
    by_cases hvK' : ConnectedComponents.mk v = K'
    · have hdir2' : (dirPt B K' y).1 = v := by rw [← hv, dirPt_ν, dirNorm_of_mem B hvK']
      have huv' : u' = v := hdir1'.symm.trans ((hsep K').trans hdir2')
      exact hne (hu'ν.symm.trans ((congrArg B.val.curve.ν huv').trans hv))
    · obtain ⟨hb, _, hvb⟩ := dirNorm_of_ne B hvK'
      have hu'_eq : u' = (dirNorm B K' v).1 := by
        rw [← hdir1', hsep K', ← hv, dirPt_ν]
      have hvb' := mem_side_of_eq B hb
        ⟨u, (B.val.curve.paired_partner hubr).1.symm, (B.val.curve.paired_partner hubr).2.symm⟩
        hu'_eq.symm hvb
      have hva' := mem_side_of_eq B ha hubr hu_eq.symm hva
      exact side_disjoint_partner B hubr _ ⟨hva', hvb'⟩

/-! ### `S_r`-equivariance (`reorderClass`) -/

/-- Reindexing an embedding `Fin 4 ↪ Fin (n + r)` by `σ : Equiv.Perm (Fin r)`. -/
def permEmb {n r : ℕ} (σ : Equiv.Perm (Fin r)) (q : Inj4 (n + r)) : Inj4 (n + r) :=
  q.trans (finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm).trans finSumFinEquiv)).toEmbedding

theorem Ψ_reorder {n r : ℕ} (σ : Equiv.Perm (Fin r)) (x : StableClasses 0 (n + r))
    (q : Inj4 (n + r)) :
    Ψ (n + r) (reorderClass (g := 0) (n := n) σ x) q = Ψ (n + r) x (permEmb σ q) := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep x
  show crossRatio (reindexStable A σ) q = crossRatio A (permEmb σ q)
  unfold crossRatio markStab
  have hmark : ∀ i : Fin (n + r),
      (reindexStable A σ).val.mark i =
        A.val.mark (finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin n)) σ.symm (finSumFinEquiv.symm i))) := by
    intro i
    change (reindex A.val σ).mark i = _
    have := congrFun (reindex_marks A.val σ) (finSumFinEquiv.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this]
    cases finSumFinEquiv.symm i with
    | inl k => rfl
    | inr k => rfl
  have harg : ∀ {p₀ p₁ p₂ z q₀ q₁ q₂ w : A.val.curve.C}
      (hp₀ : p₀ ∉ A.val.curve.nodes) (hp₁ : p₁ ∉ A.val.curve.nodes) (hp₂ : p₂ ∉ A.val.curve.nodes)
      (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h02 : p₀ ≠ p₂)
      (hq₀ : q₀ ∉ A.val.curve.nodes) (hq₁ : q₁ ∉ A.val.curve.nodes) (hq₂ : q₂ ∉ A.val.curve.nodes)
      (g01 : q₀ ≠ q₁) (g12 : q₁ ≠ q₂) (g02 : q₀ ≠ q₂),
      p₀ = q₀ → p₁ = q₁ → p₂ = q₂ → z = w →
      stabMap (reindexStable A σ) hp₀ hp₁ hp₂ h01 h12 h02 z =
        stabMap A hq₀ hq₁ hq₂ g01 g12 g02 w := by
    rintro p₀ p₁ p₂ z _ _ _ _ hp₀ hp₁ hp₂ h01 h12 h02 hq₀ hq₁ hq₂ g01 g12 g02 rfl rfl rfl rfl
    rfl
  exact harg _ _ _ _ _ _ _ _ _ _ _ _ (hmark _) (hmark _) (hmark _) (hmark _)

end CrossRatioDefs

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0
