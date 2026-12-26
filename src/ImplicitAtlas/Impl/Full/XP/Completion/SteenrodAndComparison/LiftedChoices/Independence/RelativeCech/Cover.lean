import ImplicitAtlas.Specs.Full.SA.RigidCover

/-!
# Rigid covers adapted to a closed subspace

A rigid cover can be assembled from finitely many closed pieces inside open sets.
Two constructions use this: covers of `X` whose traces refine a given cover of a
closed subspace `Y`, and a label retraction towards `Y` subordinate to a given
cover of `X`.
-/

noncomputable section
open TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

variable {X : Type} [TopologicalSpace X]

/-- A rigid cover assembled from finitely many closed pieces inside open sets. -/
def ofPieces {κ : Type} [Finite κ] (K N : κ → Set X) (hK : ∀ k, IsClosed (K k))
    (hN : ∀ k, IsOpen (N k)) (hKN : ∀ k, K k ⊆ N k) (c : X → κ) (hc : ∀ t, t ∈ K (c t)) :
    RigidCover X where
  U t := N (c t)
  isOpen t := hN _
  finite_values := (Set.finite_range N).subset (by rintro _ ⟨t, rfl⟩; exact ⟨c t, rfl⟩)
  closedFiber W := by
    have sub : {x | N (c x) = W} ⊆ ⋃ k ∈ {k | N k = W}, K k := by
      intro x hx
      exact Set.mem_biUnion hx (hc x)
    refine (closure_minimal sub
      (Set.Finite.isClosed_biUnion (Set.toFinite _) (fun k _ => hK k))).trans ?_
    exact Set.iUnion₂_subset fun k hk => hk ▸ hKN k

/-- Covers of `X` are cofinal among covers of a closed subspace. -/
theorem exists_common (V' : RigidCover X) {Y : Set X} (hY : IsClosed Y) (W : RigidCover ↥Y) :
    ∃ V : RigidCover X, V' ≤ V ∧ W ≤ rigidPull ⟨Subtype.val, continuous_subtype_val⟩ V := by
  classical
  have : Finite (Set.range V'.U) := V'.finite_values.to_subtype
  have : Finite (Set.range W.U) := W.finite_values.to_subtype
  have ext : ∀ Q : Set.range W.U, ∃ O : Set X, IsOpen O ∧ Subtype.val ⁻¹' O = Q.1 := by
    rintro ⟨_, y, rfl⟩
    exact isOpen_induced_iff.mp (W.isOpen y)
  choose O hO hOQ using ext
  let A : Set.range V'.U → Set X := fun P => closure {x | V'.U x = P.1}
  have hA : ∀ P, A P ⊆ P.1 := fun P => V'.closedFiber P.1
  let B : Set.range W.U → Set X := fun Q => Subtype.val '' closure {y | W.U y = Q.1}
  have hBc : ∀ Q, IsClosed (B Q) := fun Q => hY.isClosedMap_subtype_val _ isClosed_closure
  have hBO : ∀ Q, B Q ⊆ O Q := by
    rintro Q _ ⟨y, hy, rfl⟩
    have h : y ∈ Q.1 := W.closedFiber Q.1 hy
    rw [← hOQ Q] at h
    exact h
  let κ := (Set.range W.U × Set.range V'.U) ⊕ Set.range V'.U
  let K : κ → Set X := Sum.elim (fun k => B k.1 ∩ A k.2) A
  let N : κ → Set X := Sum.elim (fun k => O k.1 ∩ k.2.1) (fun P => P.1)
  have hVo : ∀ P : Set.range V'.U, IsOpen P.1 := by
    rintro ⟨_, x, rfl⟩
    exact V'.isOpen x
  let c : X → κ := fun t =>
    if h : t ∈ Y then Sum.inl (⟨W.U ⟨t, h⟩, _, rfl⟩, ⟨V'.U t, t, rfl⟩)
    else Sum.inr ⟨V'.U t, t, rfl⟩
  have hc : ∀ t, t ∈ K (c t) := by
    intro t
    have hAt : t ∈ A ⟨V'.U t, t, rfl⟩ := subset_closure rfl
    by_cases h : t ∈ Y
    · simp only [c, dif_pos h]
      exact ⟨⟨⟨t, h⟩, subset_closure rfl, rfl⟩, hAt⟩
    · simp only [c, dif_neg h]
      exact hAt
  refine ⟨ofPieces K N ?_ ?_ ?_ c hc, ?_, ?_⟩
  · rintro (k | P)
    · exact (hBc k.1).inter isClosed_closure
    · exact isClosed_closure
  · rintro (k | P)
    · exact (hO k.1).inter (hVo k.2)
    · exact hVo P
  · rintro (k | P)
    · exact Set.inter_subset_inter (hBO k.1) (hA k.2)
    · exact hA P
  · intro t
    change N (c t) ⊆ V'.U t
    by_cases h : t ∈ Y
    · simp only [c, dif_pos h]
      exact Set.inter_subset_right
    · simp only [c, dif_neg h]
      exact subset_rfl
  · intro y x hx
    change x.1 ∈ N (c y.1) at hx
    simp only [c, dif_pos y.2] at hx
    have h : x ∈ Subtype.val ⁻¹' O ⟨W.U y, _, rfl⟩ := hx.1
    rw [hOQ] at h
    exact h

variable [CompactSpace X] [T2Space X]

/-- Finitely many closed sets have open neighbourhoods whose closures have
intersections as small as prescribed. -/
theorem exists_shrink {ι : Type} [Finite ι] (B O : ι → Set X) (hB : ∀ i, IsClosed (B i))
    (hO : ∀ i, IsOpen (O i)) (hBO : ∀ i, B i ⊆ O i) (U : Set ι → Set X)
    (hU : ∀ J, IsOpen (U J)) (hBU : ∀ J, (⋂ i ∈ J, B i) ⊆ U J) :
    ∃ M : ι → Set X, (∀ i, IsOpen (M i)) ∧ (∀ i, B i ⊆ M i) ∧ (∀ i, closure (M i) ⊆ O i) ∧
      ∀ J, (⋂ i ∈ J, closure (M i)) ⊆ U J := by
  have step : ∀ J : Set ι, ∃ M : ι → Set X, (∀ i, IsOpen (M i) ∧ B i ⊆ M i) ∧
      (⋂ i ∈ J, closure (M i)) ⊆ U J := by
    intro J
    let N := {M : ι → Set X // ∀ i, IsOpen (M i) ∧ B i ⊆ M i}
    have : Nonempty N := ⟨⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, Set.subset_univ _⟩⟩⟩
    let Z : N → Set X := fun M => ⋂ i ∈ J, closure (M.1 i)
    have hZ : ∀ M, IsClosed (Z M) := fun M => isClosed_biInter fun _ _ => isClosed_closure
    have hemp : (U J)ᶜ ∩ ⋂ M, Z M = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      rintro x ⟨hxU, hx⟩
      refine hxU (hBU J ?_)
      rw [Set.mem_iInter₂]
      intro i hi
      by_contra hxB
      obtain ⟨W, hW, hBW, hWc⟩ := normal_exists_closure_subset (hB i)
        (isClosed_singleton (x := x)).isOpen_compl (Set.subset_compl_singleton_iff.mpr hxB)
      classical
      have hM : ∀ j, IsOpen (Function.update (fun _ : ι => (Set.univ : Set X)) i W j) ∧
          B j ⊆ Function.update (fun _ : ι => (Set.univ : Set X)) i W j := by
        intro j
        by_cases h : j = i
        · subst h
          rw [Function.update_self]
          exact ⟨hW, hBW⟩
        · rw [Function.update_of_ne h]
          exact ⟨isOpen_univ, Set.subset_univ _⟩
      have h1 := Set.mem_iInter.mp hx ⟨_, hM⟩
      have h2 := Set.mem_iInter₂.mp h1 i hi
      change x ∈ closure (Function.update (fun _ : ι => (Set.univ : Set X)) i W i) at h2
      rw [Function.update_self] at h2
      exact hWc h2 rfl
    have hdir : Directed (· ⊇ ·) Z := by
      intro M M'
      refine ⟨⟨fun i => M.1 i ∩ M'.1 i, fun i => ⟨(M.2 i).1.inter (M'.2 i).1,
        Set.subset_inter (M.2 i).2 (M'.2 i).2⟩⟩, ?_, ?_⟩
      · exact Set.iInter₂_mono fun i _ => closure_mono Set.inter_subset_left
      · exact Set.iInter₂_mono fun i _ => closure_mono Set.inter_subset_right
    obtain ⟨M, hM⟩ := (hU J).isClosed_compl.isCompact.elim_directed_family_closed Z hZ hemp hdir
    exact ⟨M.1, M.2, fun x hx => by_contra fun h =>
      (Set.eq_empty_iff_forall_not_mem.mp hM x) ⟨h, hx⟩⟩
  choose MJ hMJ hsub using step
  have nbhd : ∀ i, ∃ W : Set X, IsOpen W ∧ B i ⊆ W ∧ closure W ⊆ O i := fun i =>
    normal_exists_closure_subset (hB i) (hO i) (hBO i)
  choose M0 hM0 hBM0 hM0O using nbhd
  refine ⟨fun i => M0 i ∩ ⋂ J, MJ J i, fun i => ?_, fun i => ?_, fun i => ?_, fun J => ?_⟩
  · exact (hM0 i).inter (isOpen_iInter_of_finite fun J => (hMJ J i).1)
  · exact Set.subset_inter (hBM0 i) (Set.subset_iInter fun J => (hMJ J i).2)
  · exact (closure_mono Set.inter_subset_left).trans (hM0O i)
  · refine subset_trans (Set.iInter₂_mono fun i _ => closure_mono ?_) (hsub J)
    exact Set.inter_subset_right.trans (Set.iInter_subset _ J)

/-- A retraction of labels towards a closed subspace `Y`, subordinate to `V'`.
The faces of the refined cover that meet `Y` use only labels sent into `Y`, and
those lie in the prescribed neighbourhood of the corresponding face of `Y`. -/
theorem exists_retraction (V' : RigidCover X) {Y : Set X} (hY : IsClosed Y)
    (U : Finset ↥Y → Set X) (hU : ∀ J, IsOpen (U J))
    (hUB : ∀ (J : Finset ↥Y) (x : X), (∀ r ∈ J, x ∈ closure (V'.U r.1 ∩ Y)) → x ∈ U J) :
    ∃ (g : X → X) (V : RigidCover X), (∀ x, V.U x ⊆ V'.U x) ∧ (∀ x, V.U x ⊆ V'.U (g x)) ∧
      (∀ y ∈ Y, g y ∈ Y) ∧
      (∀ S : Finset X, (rigidCompactFace V S ∩ Y).Nonempty → ∀ l ∈ S, g l ∈ Y) ∧
      (∀ S : Finset X, (∀ l ∈ S, g l ∈ Y) → ∀ J : Finset ↥Y,
        (∀ r : ↥Y, r ∈ J ↔ ∃ l ∈ S, g l = r.1) → rigidCompactFace V S ⊆ U J) := by
  classical
  have : Finite (Set.range V'.U) := V'.finite_values.to_subtype
  have : Finite (Set.range fun y : ↥Y => V'.U y.1) :=
    (V'.finite_values.subset (by rintro _ ⟨y, rfl⟩; exact ⟨y.1, rfl⟩)).to_subtype
  let Q := Set.range fun y : ↥Y => V'.U y.1
  have rep_ex : ∀ q : Q, ∃ y : ↥Y, V'.U y.1 = q.1 := fun q => q.2
  choose rep hrep using rep_ex
  have hQo : ∀ q : Q, IsOpen q.1 := fun q => hrep q ▸ V'.isOpen _
  have hVo : ∀ P : Set.range V'.U, IsOpen P.1 := by
    rintro ⟨_, x, rfl⟩
    exact V'.isOpen x
  let B : Q → Set X := fun q => closure {y | y ∈ Y ∧ V'.U y = q.1}
  have hBY : ∀ q, B q ⊆ Y := fun q => closure_minimal (fun _ h => h.1) hY
  have hBq : ∀ q, B q ⊆ q.1 := fun q =>
    (closure_mono fun _ h => h.2).trans (V'.closedFiber q.1)
  have hBcl : ∀ q, B q ⊆ closure (q.1 ∩ Y) := fun q =>
    closure_mono fun y h => ⟨h.2 ▸ V'.mem_U y, h.1⟩
  let J : Set Q → Finset ↥Y := fun 𝒥 => 𝒥.toFinite.toFinset.image rep
  obtain ⟨M, hMo, hBM, hMq, hMU⟩ := exists_shrink B (fun q => q.1) (fun _ => isClosed_closure)
    hQo hBq (fun 𝒥 => U (J 𝒥)) (fun _ => hU _) (by
      intro 𝒥 x hx
      refine hUB _ x fun r hr => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
      rw [hrep]
      exact hBcl q (Set.mem_iInter₂.mp hx q ((Set.Finite.mem_toFinset _).mp hq)))
  have nbhd : ∀ q, ∃ W : Set X, IsOpen W ∧ B q ⊆ W ∧ closure W ⊆ M q := fun q =>
    normal_exists_closure_subset isClosed_closure (hMo q) (hBM q)
  choose W hW hBW hWM using nbhd
  let Z : Set X := (⋃ q, W q)ᶜ
  have hZ : IsClosed Z := (isOpen_iUnion hW).isClosed_compl
  have hYW : ∀ y ∈ Y, y ∈ ⋃ q, W q := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨V'.U y, ⟨y, hy⟩, rfl⟩, hBW _ (subset_closure ?_)⟩
    exact ⟨hy, rfl⟩
  let A : Set.range V'.U → Set X := fun P => closure {x | V'.U x = P.1}
  have hA : ∀ P, A P ⊆ P.1 := fun P => V'.closedFiber P.1
  have far : ∀ P, ∃ N : Set X, IsOpen N ∧ A P ∩ Z ⊆ N ∧ closure N ⊆ P.1 ∩ Yᶜ := fun P =>
    normal_exists_closure_subset (isClosed_closure.inter hZ) ((hVo P).inter hY.isOpen_compl)
      (fun x hx => ⟨hA P hx.1, fun hy => hx.2 (hYW x hy)⟩)
  choose N' hN' hAN' hN'P using far
  let κ := (Q × Set.range V'.U) ⊕ Set.range V'.U
  let K : κ → Set X := Sum.elim (fun k => closure (W k.1) ∩ A k.2) (fun P => A P ∩ Z)
  let N : κ → Set X := Sum.elim (fun k => M k.1 ∩ k.2.1) N'
  let c : X → κ := fun t =>
    if h : t ∈ ⋃ q, W q then Sum.inl ((Set.mem_iUnion.mp h).choose, ⟨V'.U t, t, rfl⟩)
    else Sum.inr ⟨V'.U t, t, rfl⟩
  have hc : ∀ t, t ∈ K (c t) := by
    intro t
    have hAt : t ∈ A ⟨V'.U t, t, rfl⟩ := subset_closure rfl
    by_cases h : t ∈ ⋃ q, W q
    · simp only [c, dif_pos h]
      exact ⟨subset_closure (Set.mem_iUnion.mp h).choose_spec, hAt⟩
    · simp only [c, dif_neg h]
      exact ⟨hAt, h⟩
  let V : RigidCover X := ofPieces K N
    (by
      rintro (k | P)
      · exact isClosed_closure.inter isClosed_closure
      · exact isClosed_closure.inter hZ)
    (by
      rintro (k | P)
      · exact (hMo k.1).inter (hVo k.2)
      · exact hN' P)
    (by
      rintro (k | P)
      · exact Set.inter_subset_inter (hWM k.1) (hA k.2)
      · exact hAN' P)
    c hc
  let g : X → X := fun t => Sum.elim (fun k => (rep k.1).1) (fun _ => t) (c t)
  have near : ∀ t, t ∈ ⋃ q, W q → ∃ q : Q, c t = Sum.inl (q, ⟨V'.U t, t, rfl⟩) ∧
      g t = (rep q).1 := by
    intro t h
    refine ⟨(Set.mem_iUnion.mp h).choose, by simp only [c, dif_pos h], ?_⟩
    simp only [g, c, dif_pos h, Sum.elim_inl]
  have away : ∀ t, t ∉ ⋃ q, W q → c t = Sum.inr ⟨V'.U t, t, rfl⟩ ∧ g t = t := by
    intro t h
    refine ⟨by simp only [c, dif_neg h], ?_⟩
    simp only [g, c, dif_neg h, Sum.elim_inr]
  have hgY : ∀ l, g l ∈ Y → l ∈ ⋃ q, W q := by
    intro l hl
    by_contra h
    rw [(away l h).2] at hl
    exact h (hYW l hl)
  refine ⟨g, V, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change N (c x) ⊆ V'.U x
    by_cases h : x ∈ ⋃ q, W q
    · obtain ⟨q, hq, -⟩ := near x h
      rw [hq]
      exact Set.inter_subset_right
    · rw [(away x h).1]
      exact subset_closure.trans ((hN'P _).trans Set.inter_subset_left)
  · intro x
    change N (c x) ⊆ V'.U (g x)
    by_cases h : x ∈ ⋃ q, W q
    · obtain ⟨q, hq, hg⟩ := near x h
      rw [hq, hg, hrep]
      exact Set.inter_subset_left.trans (subset_closure.trans (hMq q))
    · rw [(away x h).1, (away x h).2]
      exact subset_closure.trans ((hN'P _).trans Set.inter_subset_left)
  · intro y hy
    obtain ⟨q, -, hg⟩ := near y (hYW y hy)
    rw [hg]
    exact (rep q).2
  · rintro S ⟨z, hz, hzY⟩ l hl
    by_cases h : l ∈ ⋃ q, W q
    · obtain ⟨q, -, hg⟩ := near l h
      rw [hg]
      exact (rep q).2
    · have hzl : z ∈ closure (N (c l)) := hz l hl
      rw [(away l h).1] at hzl
      exact absurd hzY (hN'P _ hzl).2
  · intro S hS J' hJ' x hx
    let 𝒥 : Set Q := {q | ∃ l ∈ S, c l = Sum.inl (q, ⟨V'.U l, l, rfl⟩)}
    have hJ : J' = J 𝒥 := by
      ext r
      rw [hJ']
      simp only [J, Finset.mem_image, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨l, hl, hr⟩
        obtain ⟨q, hq, hg⟩ := near l (hgY l (hS l hl))
        exact ⟨q, ⟨l, hl, hq⟩, Subtype.ext (hg.symm.trans hr)⟩
      · rintro ⟨q, ⟨l, hl, hq⟩, rfl⟩
        refine ⟨l, hl, ?_⟩
        simp only [g, hq, Sum.elim_inl]
    rw [hJ]
    refine hMU 𝒥 (Set.mem_iInter₂.mpr ?_)
    rintro q ⟨l, hl, hq⟩
    have hxl : x ∈ closure (N (c l)) := hx l hl
    rw [hq] at hxl
    exact closure_mono Set.inter_subset_left hxl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
