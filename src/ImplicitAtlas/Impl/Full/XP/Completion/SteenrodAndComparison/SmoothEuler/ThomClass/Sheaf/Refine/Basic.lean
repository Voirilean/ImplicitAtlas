import ImplicitAtlas.Specs.Full.SA.ThomLocal

/-! Godement, *Topologie algébrique*, II.5.10, for pair covers of a metrizable space: a cochain
with values in a locally zero presheaf vanishes after a suitable refinement. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
open scoped Classical Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Refine

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- A point-finite open refinement with the same index set, a shrinking of it, and at each point a
neighbourhood contained in every member of the refinement whose shrinking it meets. -/
theorem good_cover {Y : Type} [TopologicalSpace Y] [ParacompactSpace Y] [NormalSpace Y]
    {ι : Type} (U : ι → Set Y) (hU : ∀ a, IsOpen (U a)) (hcov : ⋃ a, U a = univ) :
    ∃ (U' T : ι → Set Y) (G : Y → Set Y), (∀ a, U' a ⊆ U a) ∧ (∀ a, IsOpen (T a)) ∧
      (∀ a, T a ⊆ U' a) ∧ (∀ y, ∃ a, y ∈ T a) ∧ (∀ y, {a | y ∈ U' a}.Finite) ∧
      ∀ y, IsOpen (G y) ∧ y ∈ G y ∧ ∀ a, (G y ∩ T a).Nonempty → G y ⊆ U' a := by
  obtain ⟨U', hU'o, hU'c, hlf, hsub⟩ := precise_refinement U hU hcov
  obtain ⟨T, hTc, hTo, hTcl⟩ := exists_iUnion_eq_closure_subset hU'o hlf.point_finite hU'c
  have hG : ∀ y, ∃ G : Set Y, IsOpen G ∧ y ∈ G ∧ ∀ a, (G ∩ T a).Nonempty → G ⊆ U' a := by
    intro y
    obtain ⟨M, hM, hfin⟩ := hlf y
    obtain ⟨M', hM'sub, hM'o, hyM'⟩ := mem_nhds_iff.1 hM
    set s := hfin.toFinset with hs
    refine ⟨M' ∩ ⋂ a ∈ s, (if y ∈ closure (T a) then U' a else (closure (T a))ᶜ), ?_, ?_, ?_⟩
    · refine hM'o.inter (isOpen_biInter_finset fun a _ => ?_)
      split_ifs
      · exact hU'o a
      · exact isClosed_closure.isOpen_compl
    · refine ⟨hyM', mem_iInter₂.2 fun a _ => ?_⟩
      split_ifs with h
      · exact hTcl a h
      · exact h
    · rintro a ⟨w, hw, hwT⟩ z hz
      have ha : a ∈ s := by
        rw [hs, Finite.mem_toFinset]
        exact ⟨w, hTcl a (subset_closure hwT), hM'sub hw.1⟩
      have hzb := mem_iInter₂.1 hz.2 a ha
      have hwb := mem_iInter₂.1 hw.2 a ha
      split_ifs at hzb hwb with h
      · exact hzb
      · exact absurd (subset_closure hwT) hwb
  choose G hGo hGy hGsub using hG
  refine ⟨U', T, G, hsub, hTo, fun a => subset_closure.trans (hTcl a), fun y => ?_,
    hlf.point_finite, fun y => ⟨hGo y, hGy y, hGsub y⟩⟩
  exact mem_iUnion.1 (hTc.symm ▸ mem_univ y)

theorem proved : ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    (P : HA.OpenModule R X), Subsingleton (P.obj ⊥) →
    (∀ (U : Opens X) (s : P.obj U) (x : X), x ∈ U →
      ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ (P.res U V h).hom s = 0) →
    ∀ (A : Opens X) (p : ℕ) (V : PairCover X A) (c : HA.CechCochains P V.cover p),
      ∃ (W : PairCover X A) (m : PairCoverMap (ContinuousMap.id X) V W),
        m.pull (idCoeff P) p c = 0 := by
  intro R _ X _ _ P hbot hloc A p V c
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hAo : IsOpen (A : Set X) := A.2
  obtain ⟨U', T, G, hU'U, hTo, hTU', hTc, hU'f, hG⟩ :=
    good_cover (fun a => (V.cover.set a : Set X)) (fun a => (V.cover.set a).2)
      (eq_univ_of_forall fun x => mem_iUnion.2 (V.cover.covers x))
  obtain ⟨S', S, H, hS'U, hSo, hSS', hSc, hS'f, hH⟩ :=
    good_cover (Y := (A : Set X)) (ι := V.sub)
      (fun a => Subtype.val ⁻¹' (V.cover.set a.1 : Set X))
      (fun a => (V.cover.set a.1).2.preimage continuous_subtype_val)
      (eq_univ_of_forall fun z => by
        obtain ⟨a, ha, hza⟩ := V.sub_covers z.1 z.2
        exact mem_iUnion.2 ⟨⟨a, ha⟩, hza⟩)
  -- the finitely many original indices which matter at a point
  let F : X → Set V.cover.ι := fun x =>
    {a | x ∈ U' a} ∪ {a | ∃ (h : x ∈ (A : Set X)) (hs : a ∈ V.sub), (⟨x, h⟩ : (A : Set X)) ∈ S' ⟨a, hs⟩}
  have hFf : ∀ x, (F x).Finite := by
    intro x
    refine (hU'f x).union ?_
    by_cases h : x ∈ (A : Set X)
    · refine ((hS'f ⟨x, h⟩).image Subtype.val).subset ?_
      rintro a ⟨_, hs, ha⟩
      exact ⟨⟨a, hs⟩, ha, rfl⟩
    · exact finite_empty.subset fun a ⟨h', _⟩ => absurd h' h
  have hFU : ∀ x a, a ∈ F x → x ∈ V.cover.set a := by
    rintro x a (h | ⟨h, hs, ha⟩)
    · exact hU'U a h
    · exact hS'U ⟨a, hs⟩ ha
  -- a neighbourhood on which all the relevant values of `c` vanish
  have hK : ∀ x, ∃ K : Set X, IsOpen K ∧ x ∈ K ∧ ∀ t : Fin (p + 1) → V.cover.ι,
      (∀ i, t i ∈ F x) → ∃ (O : Opens X) (h : O ≤ HA.cechPatch V.cover t),
        K ⊆ O ∧ (P.res _ O h).hom (c t) = 0 := by
    intro x
    have hfin : {t : Fin (p + 1) → V.cover.ι | ∀ i, t i ∈ F x}.Finite := by
      refine (Set.Finite.pi fun _ : Fin (p + 1) => hFf x).subset fun t ht => ?_
      exact fun i _ => ht i
    have hO : ∀ t : {t : Fin (p + 1) → V.cover.ι | ∀ i, t i ∈ F x},
        ∃ (O : Opens X) (h : O ≤ HA.cechPatch V.cover t.1),
          x ∈ O ∧ (P.res _ O h).hom (c t.1) = 0 :=
      fun t => hloc _ (c t.1) x fun i => hFU x _ (t.2 i)
    choose O hOle hxO hOz using hO
    haveI := hfin.to_subtype
    refine ⟨⋂ t, (O t : Set X), isOpen_iInter_of_finite fun t => (O t).2,
      mem_iInter.2 hxO, fun t ht => ⟨O ⟨t, ht⟩, hOle ⟨t, ht⟩, iInter_subset (fun t => (O t : Set X)) ⟨t, ht⟩, hOz ⟨t, ht⟩⟩⟩
  choose K hKo hxK hKz using hK
  choose k hk using hTc
  choose l hl using hSc
  let N : X ⊕ (A : Set X) → Set X := Sum.elim (fun z => G z ∩ T (k z) ∩ K z)
    (fun z => Subtype.val '' (H z ∩ S (l z)) ∩ G z.1 ∩ K z.1)
  have hNo : ∀ b, IsOpen (N b) := by
    rintro (z | z)
    · exact ((hG z).1.inter (hTo _)).inter (hKo z)
    · exact ((hAo.isOpenMap_subtype_val _ ((hH z).1.inter (hSo _))).inter (hG z.1).1).inter
        (hKo z.1)
  have hNl : ∀ z, z ∈ N (Sum.inl z) := fun z => ⟨⟨(hG z).2.1, hk z⟩, hxK z⟩
  have hNr : ∀ z : (A : Set X), z.1 ∈ N (Sum.inr z) := fun z =>
    ⟨⟨⟨z, ⟨(hH z).2.1, hl z⟩, rfl⟩, (hG z.1).2.1⟩, hxK z.1⟩
  let g : X ⊕ (A : Set X) → V.cover.ι := Sum.elim k (fun z => (l z).1)
  have hNU : ∀ b, N b ⊆ V.cover.set (g b) := by
    rintro (z | z) x hx
    · exact hU'U _ (hTU' _ hx.1.2)
    · obtain ⟨w, hw, rfl⟩ := hx.1.1
      exact hS'U (l z) (hSS' _ hw.2)
  let W : PairCover X A :=
    { cover :=
        { ι := X ⊕ (A : Set X)
          set := fun b => ⟨N b, hNo b⟩
          covers := fun x => ⟨Sum.inl x, hNl x⟩ }
      sub := range Sum.inr
      sub_le := by
        rintro _ ⟨z, rfl⟩ x hx
        obtain ⟨w, _, rfl⟩ := hx.1.1
        exact w.2
      sub_covers := fun x hx => ⟨Sum.inr ⟨x, hx⟩, ⟨_, rfl⟩, hNr ⟨x, hx⟩⟩ }
  let m : PairCoverMap (ContinuousMap.id X) V W :=
    { toFun := g
      le := fun b x hx => hNU b hx
      maps_sub := by
        rintro _ ⟨z, rfl⟩
        exact (l z).2 }
  refine ⟨W, m, funext fun t => ?_⟩
  change (P.res (HA.cechPatch V.cover (g ∘ t)) (HA.cechPatch W.cover t) _).hom (c (g ∘ t)) = 0
  by_cases hne : HA.cechPatch W.cover t = ⊥
  · have : Subsingleton (P.obj (HA.cechPatch W.cover t)) := by
      rw [hne]
      exact hbot
    exact Subsingleton.elim _ _
  obtain ⟨y, hy⟩ : ∃ y, y ∈ HA.cechPatch W.cover t := by
    by_contra h
    exact hne (eq_bot_iff.2 fun y hy => (h ⟨y, hy⟩).elim)
  have hyN : ∀ i, y ∈ N (t i) := fun i => hy i
  -- a base member of the tuple, at whose point all the indices of `g ∘ t` are visible
  have base : ∃ (i₀ : Fin (p + 1)) (x : X), N (t i₀) ⊆ K x ∧ ∀ i, g (t i) ∈ F x := by
    by_cases hA : ∃ (i₀ : Fin (p + 1)) (z : (A : Set X)), t i₀ = Sum.inr z
    · obtain ⟨i₀, z, hz⟩ := hA
      have hy₀ : y ∈ N (Sum.inr z) := hz ▸ hyN i₀
      refine ⟨i₀, z.1, by rw [hz]; exact fun x hx => hx.2, fun i => ?_⟩
      have hyi := hyN i
      rcases hi : t i with z' | z'
      · rw [hi] at hyi
        exact Or.inl ((hG z.1).2.2 _ ⟨y, hy₀.1.2, hyi.1.2⟩ (hG z.1).2.1)
      · rw [hi] at hyi
        obtain ⟨w, hw, hwy⟩ := hy₀.1.1
        obtain ⟨w', hw', hwy'⟩ := hyi.1.1
        obtain rfl : w = w' := Subtype.ext (hwy.trans hwy'.symm)
        exact Or.inr ⟨z.2, (l z').2, (hH z).2.2 _ ⟨w, hw.1, hw'.2⟩ (hH z).2.1⟩
    · have hX : ∀ i, ∃ z : X, t i = Sum.inl z := by
        intro i
        rcases hi : t i with z | z
        · exact ⟨z, rfl⟩
        · exact absurd ⟨i, z, hi⟩ hA
      obtain ⟨z, hz⟩ := hX 0
      have hy₀ : y ∈ N (Sum.inl z) := hz ▸ hyN 0
      refine ⟨0, z, by rw [hz]; exact fun x hx => hx.2, fun i => ?_⟩
      obtain ⟨z', hz'⟩ := hX i
      have hyi := hyN i
      rw [hz'] at hyi ⊢
      exact Or.inl ((hG z).2.2 _ ⟨y, hy₀.1.1, hyi.1.2⟩ (hG z).2.1)
  obtain ⟨i₀, x, hbase, hF⟩ := base
  obtain ⟨O, hO, hKO, hz⟩ := hKz x (g ∘ t) hF
  have hle : HA.cechPatch W.cover t ≤ O := fun w hw => hKO (hbase (hw i₀))
  have h := congrArg (fun s => (P.res O (HA.cechPatch W.cover t) hle).hom s) hz
  simp only [map_zero] at h
  exact (P.res_res_apply hO hle (c (g ∘ t))).symm.trans h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Refine
end
