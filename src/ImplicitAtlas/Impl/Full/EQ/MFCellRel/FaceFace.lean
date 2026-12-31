import ImplicitAtlas.Impl.Full.EQ.MFCellRel.FaceHom

/-! Pardon, arXiv:1309.2370v6, §7.3 (7.3.7): two face steps into codimension two agree.  The new
atomic indices of the two composites are matched through the complement of the old ones, and the
composites agree on seeds, obstruction vectors, times and chart points. -/
noncomputable section
open CategoryTheory MonoidalCategory Set
open scoped TensorProduct Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.MFChainOps.CellSteps (obsSpace NewIdx)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-! ### The new indices of a composite of two inclusions of index sets -/

section NewSum
variable {α β γ β' γ' : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype β'] [DecidableEq β'] [Fintype γ'] [DecidableEq γ']

theorem mem_newSet {S : Set β} [Fintype ↥S] {x : β} :
    x ∈ (Finset.univ \ GA.upSet S Finset.univ : Finset β) ↔ x ∉ S := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact not_congr (GA.mem_upSet.trans ⟨fun h => h.1, fun h => ⟨h, Finset.mem_univ _⟩⟩)

/-- The new indices of `g ∘ f`, as those of `f` followed by those of `g`. -/
def amb (f : α → β) (g : β → γ) [Fintype ↥(Set.range f)] [Fintype ↥(Set.range g)] :
    NewIdx (Set.range f) ⊕ NewIdx (Set.range g) → γ :=
  Sum.elim (fun n => g n.1) (fun n => n.1)

theorem amb_injective (f : α → β) {g : β → γ} (hg : Function.Injective g)
    [Fintype ↥(Set.range f)] [Fintype ↥(Set.range g)] : Function.Injective (amb f g) := by
  refine Function.Injective.sum_elim (hg.comp Subtype.val_injective) Subtype.val_injective ?_
  intro n m h
  exact mem_newSet.1 m.2 ⟨n.1, h⟩

theorem mem_range_amb (f : α → β) {g : β → γ} (hg : Function.Injective g)
    [Fintype ↥(Set.range f)] [Fintype ↥(Set.range g)] {z : γ} :
    z ∈ Set.range (amb f g) ↔ z ∉ Set.range (g ∘ f) := by
  constructor
  · rintro ⟨(n | m), rfl⟩ ⟨x, hx⟩
    · exact mem_newSet.1 n.2 ⟨x, hg hx⟩
    · exact mem_newSet.1 m.2 ⟨f x, hx⟩
  · intro hz
    by_cases h : z ∈ Set.range g
    · obtain ⟨y, rfl⟩ := h
      exact ⟨Sum.inl ⟨y, mem_newSet.2 fun ⟨x, hx⟩ => hz ⟨x, congrArg g hx⟩⟩, rfl⟩
    · exact ⟨Sum.inr ⟨z, mem_newSet.2 h⟩, rfl⟩

/-- Matching of the new indices of two factorizations of the same inclusion. -/
def sigmaNew (f : α → β) (g : β → γ) (f' : α → β') (g' : β' → γ') (hg : Function.Injective g)
    (hg' : Function.Injective g') [Fintype ↥(Set.range f)] [Fintype ↥(Set.range g)]
    [Fintype ↥(Set.range f')] [Fintype ↥(Set.range g')] (e : γ ≃ γ')
    (he : ∀ x, e (g (f x)) = g' (f' x)) :
    NewIdx (Set.range f) ⊕ NewIdx (Set.range g) ≃
      NewIdx (Set.range f') ⊕ NewIdx (Set.range g') :=
  (Equiv.ofInjective _ (amb_injective f hg)).trans
    ((Equiv.subtypeEquiv e fun z => by
        rw [mem_range_amb f hg, mem_range_amb f' hg']
        refine not_congr ⟨?_, ?_⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x, (he x).symm⟩
        · rintro ⟨x, hx⟩
          exact ⟨x, e.injective ((he x).trans hx)⟩).trans
      (Equiv.ofInjective _ (amb_injective f' hg')).symm)

theorem amb_sigmaNew (f : α → β) (g : β → γ) (f' : α → β') (g' : β' → γ')
    (hg : Function.Injective g) (hg' : Function.Injective g') [Fintype ↥(Set.range f)]
    [Fintype ↥(Set.range g)] [Fintype ↥(Set.range f')] [Fintype ↥(Set.range g')] (e : γ ≃ γ')
    (he : ∀ x, e (g (f x)) = g' (f' x)) (n : NewIdx (Set.range f) ⊕ NewIdx (Set.range g)) :
    amb f' g' (sigmaNew f g f' g' hg hg' e he n) = e (amb f g n) :=
  Equiv.apply_ofInjective_symm (amb_injective f' hg') _

end NewSum

/-! ### Two face steps in a row -/

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z P H} {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (c : MFCellPreData E A ω R n)

/-- Case split on a matched pair of indices, kept abstract so that `subst` never sees the
large composite terms. -/
theorem glue_heq.{u₁, u₂, u₃, u₄, v} {α : Type u₁} {α' : Type u₂} {κ : Type u₃} {N : Type u₄}
    {io : κ → α} {io' : κ → α'} {am : N → α} {am' : N → α'} {B : α → Sort v} {B' : α' → Sort v}
    {w : α} {w' : α'}
    (H : (∃ z, w = io z ∧ w' = io' z) ∨ ∃ m, w = am m ∧ w' = am' m)
    (F : ∀ w, B w) (G : ∀ w', B' w')
    (h1 : ∀ z, HEq (F (io z)) (G (io' z))) (h2 : ∀ m, HEq (F (am m)) (G (am' m))) :
    HEq (F w) (G w') := by
  rcases H with ⟨z, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  exacts [h1 z, h2 m]

/-- The inclusion of atomic indices along a face. -/
abbrev jj {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (u : (Dg c).X.Strata X) :
    FA.cornerIndex (Dg c) c.subAtlas.index X u ↪
      FA.cornerIndex (Dg c) c.subAtlas.index T (FA.faceStratum (W := (Dg c).X) d u) :=
  ⟨FA.faceIdx c.subAtlas.index d u, faceIdx_injective c.geom d u⟩

/-- The canonical face step used by `relFaceStep`. -/
noncomputable abbrev kap {T X : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (Dg c).X.Strata X) (h : s ≤ u)
    (I J : Finset (FA.cornerIndex (Dg c) c.subAtlas.index X u)) (hIJ : I ≤ J) :=
  CellSteps.faceStep c.geom d h (c.Y.mf X) (c.Y.mf T) (mu c d).1 (mu c d).2 I J hIJ _
    (faceIdx_injective c.geom d u) (fun _ => rfl)

/-- The composite of the face steps of `p` and then `a`. -/
noncomputable abbrev kap2 {T X V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (a : FA.FaceDatum T X) (p : FA.FaceDatum X V) (s t : (Dg c).X.Strata V) (h : s ≤ t)
    (I J : Finset (FA.cornerIndex (Dg c) c.subAtlas.index V t)) (hIJ : I ≤ J) :=
  (kap c p s t h I J hIJ).comp
    (kap c a _ _ (faceStratum_mono (Dg c).X p h) (I.map (jj c p t)) (J.map (jj c p t))
      (Finset.map_subset_map.mpr hIJ))

/-- The seed of an atomic index of a corner atlas. -/
noncomputable def seedS (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    (u : (Dg c).X.Strata T) (w : FA.cornerIndex (Dg c) c.subAtlas.index T u) :
    Seed R (implicitAtlasIndex (Dg c) c.subAtlas.index T) :=
  Seed.ofVector R (chainIdx (Dg c) c.subAtlas.index w)
    (FA.labelAt (c.subAtlas.atlas T u).atlas.lab w) (c.geom.seedAt T u w)

theorem seedS_congr (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    {u u' : (Dg c).X.Strata T} (hu : u = u')
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T u)
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T u') (hw : HEq w w') :
    seedS c T u w = seedS c T u' w' := by
  subst hu
  cases hw
  rfl

theorem lab_congr (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    {u u' : (Dg c).X.Strata T} (hu : u = u')
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T u)
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T u') (hw : HEq w w') :
    FA.labelAt (c.subAtlas.atlas T u).atlas.lab w =
      FA.labelAt (c.subAtlas.atlas T u').atlas.lab w' := by
  subst hu
  cases hw
  rfl

theorem obsvec_heq (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P))
    {s s' u u' : (Dg c).X.Strata T} (h : s ≤ u) (h' : s' ≤ u') (hu : u = u')
    (f : (obsSpace (closedA c.geom T h).lab).V) (g : (obsSpace (closedA c.geom T h').lab).V)
    (H : ∀ (w : FA.cornerIndex (Dg c) c.subAtlas.index T u)
      (w' : FA.cornerIndex (Dg c) c.subAtlas.index T u'), HEq w w' →
      HEq (f ⟨w, Finset.mem_univ _⟩) (g ⟨w', Finset.mem_univ _⟩)) : HEq f g := by
  subst hu
  refine heq_of_eq (funext fun a => ?_)
  obtain ⟨w, hw⟩ := a
  exact eq_of_heq (H w w HEq.rfl)

section Two
variable {T X V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (a : FA.FaceDatum T X) (p : FA.FaceDatum X V) (s t : (Dg c).X.Strata V) (h : s ≤ t)
  (I J : Finset (FA.cornerIndex (Dg c) c.subAtlas.index V t)) (hIJ : I ≤ J)

/-- The labels of the new indices of the composite. -/
def lab2 : NewIdx (Set.range (FA.faceIdx c.subAtlas.index p t)) ⊕
    NewIdx (Set.range (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t))) →
    FA.IndexLabel :=
  Sum.elim
    (fun m => FA.labelAt (c.subAtlas.atlas X (FA.faceStratum (W := (Dg c).X) p t)).atlas.lab m.1)
    (fun m => FA.labelAt (c.subAtlas.atlas T
      (FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t))).atlas.lab m.1)

theorem lab2_eq (m) :
    lab2 c a p t m = FA.labelAt (c.subAtlas.atlas T
      (FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t))).atlas.lab
      (amb (FA.faceIdx c.subAtlas.index p t)
        (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m) := by
  rcases m with m | m
  · exact (FaceObs.face_label c.geom a _ m.1).symm
  · rfl

theorem kap2_seed (m) :
    (kap2 c a p s t h I J hIJ).seed m =
      seedS c T (FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t))
        (amb (FA.faceIdx c.subAtlas.index p t)
          (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m) := by
  rcases m with m | m
  · change Seed.ofVector R (chainFaceIdx (Dg c) c.subAtlas.index a
        (chainIdx (Dg c) c.subAtlas.index m.1))
      (FA.labelAt (c.subAtlas.atlas X (FA.faceStratum (W := (Dg c).X) p t)).atlas.lab m.1)
      (c.geom.seedAt X (FA.faceStratum (W := (Dg c).X) p t) m.1) = _
    exact ofVector_congr (chainFace_chainIdx c.subAtlas a m.1)
      (FaceObs.face_label c.geom a _ m.1).symm (FaceObs.face_seed c.geom a _ m.1).symm
  · rfl

theorem kap2_obs_old (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (z : FA.cornerIndex (Dg c) c.subAtlas.index V t) :
    HEq ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v)
        ⟨FA.faceIdx c.subAtlas.index a _ (FA.faceIdx c.subAtlas.index p t z),
          Finset.mem_univ _⟩)
      (x0 ⟨z, Finset.mem_univ _⟩) := by
  refine (fstep_obs_old c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
    (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ) _
    (faceIdx_injective c.geom a _) (fun _ => rfl) _ _ _).trans ?_
  exact fstep_obs_old c.geom p h (c.Y.mf V) (c.Y.mf X) (mu c p).1 (mu c p).2 I J hIJ _
    (faceIdx_injective c.geom p t) (fun _ => rfl) x0 (fun m => v (Sum.inl m)) z

theorem kap2_obs_inl (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index p t))) :
    HEq ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v)
        ⟨FA.faceIdx c.subAtlas.index a _ m.1, Finset.mem_univ _⟩)
      (v (Sum.inl m) ⟨(), Finset.mem_univ _⟩) := by
  refine (fstep_obs_old c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
    (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ) _
    (faceIdx_injective c.geom a _) (fun _ => rfl) _ _ _).trans ?_
  exact fstep_obs_new c.geom p h (c.Y.mf V) (c.Y.mf X) (mu c p).1 (mu c p).2 I J hIJ _
    (faceIdx_injective c.geom p t) (fun _ => rfl) x0 (fun m => v (Sum.inl m)) m

theorem kap2_obs_inr (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index a
      (FA.faceStratum (W := (Dg c).X) p t)))) :
    HEq ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v) ⟨m.1, Finset.mem_univ _⟩)
      (v (Sum.inr m) ⟨(), Finset.mem_univ _⟩) :=
  fstep_obs_new c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
    (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ) _
    (faceIdx_injective c.geom a _) (fun _ => rfl) _ (fun m => v (Sum.inr m)) m

theorem kap2_seed_obs (m) :
    ((kap2 c a p s t h I J hIJ).seed m).obs.V =
      GA.E (FA.CycleProduct.unitLabels (lab2 c a p t m)) (Finset.univ : Finset Unit) := by
  rcases m with m | m <;> rfl

theorem kap2_obs_new (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index p t)) ⊕
      NewIdx (Set.range (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t))))
    (f : GA.E (FA.CycleProduct.unitLabels (lab2 c a p t m)) (Finset.univ : Finset Unit))
    (hf : HEq (v m) f) :
    HEq ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v)
        ⟨amb (FA.faceIdx c.subAtlas.index p t)
          (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m,
          Finset.mem_univ _⟩)
      (f ⟨(), Finset.mem_univ _⟩) := by
  rcases m with m | m
  · have e := eq_of_heq hf
    subst e
    exact kap2_obs_inl c a p s t h I J hIJ x0 v m
  · have e := eq_of_heq hf
    subst e
    exact kap2_obs_inr c a p s t h I J hIJ x0 v m

theorem kap2_vec (x : ↥(VA.deform (closedA c.geom V h) I J))
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V) :
    ((kap2 c a p s t h I J hIJ).g (x, v)).val.1 =
      (kap2 c a p s t h I J hIJ).obsEquiv (x.val.1, v) := by
  refine (fstep_g_vec c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
    (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ) _
    (faceIdx_injective c.geom a _) (fun _ => rfl) _ _).trans ?_
  exact congrArg (fun y => (kap c a _ _ (faceStratum_mono (Dg c).X p h) (I.map (jj c p t))
      (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ)).obsEquiv (y, fun m => v (Sum.inr m)))
    (fstep_g_vec c.geom p h (c.Y.mf V) (c.Y.mf X) (mu c p).1 (mu c p).2 I J hIJ _
      (faceIdx_injective c.geom p t) (fun _ => rfl) x (fun m => v (Sum.inl m)))

theorem kap2_time_old (x : ↥(VA.deform (closedA c.geom V h) I J))
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (z : FA.cornerIndex (Dg c) c.subAtlas.index V t) :
    ((kap2 c a p s t h I J hIJ).g (x, v)).val.2.1
        (FA.faceIdx c.subAtlas.index a _ (FA.faceIdx c.subAtlas.index p t z)) = x.val.2.1 z := by
  refine (fstep_g_time_old c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
    (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ) _
    (faceIdx_injective c.geom a _) (fun _ => rfl) _ _ _).trans ?_
  exact fstep_g_time_old c.geom p h (c.Y.mf V) (c.Y.mf X) (mu c p).1 (mu c p).2 I J hIJ _
    (faceIdx_injective c.geom p t) (fun _ => rfl) x (fun m => v (Sum.inl m)) z

theorem kap2_time_new (x : ↥(VA.deform (closedA c.geom V h) I J))
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V) (m) :
    ((kap2 c a p s t h I J hIJ).g (x, v)).val.2.1
        (amb (FA.faceIdx c.subAtlas.index p t)
          (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m) = 0 := by
  rcases m with m | m
  · refine (fstep_g_time_old c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
      (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t))
      (Finset.map_subset_map.mpr hIJ) _ (faceIdx_injective c.geom a _) (fun _ => rfl) _ _ _).trans
      ?_
    exact fstep_g_time_new c.geom p h (c.Y.mf V) (c.Y.mf X) (mu c p).1 (mu c p).2 I J hIJ _
      (faceIdx_injective c.geom p t) (fun _ => rfl) x (fun m => v (Sum.inl m)) m
  · exact fstep_g_time_new c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
      (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t))
      (Finset.map_subset_map.mpr hIJ) _ (faceIdx_injective c.geom a _) (fun _ => rfl) _
      (fun m => v (Sum.inr m)) m

theorem kap2_chart (x : ↥(VA.deform (closedA c.geom V h) I J))
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V) :
    HEq ((kap2 c a p s t h I J hIJ).g (x, v)).val.2.2.val
      (c.geom.ident.face a (FA.faceStratum (W := (Dg c).X) p t)
        (J.image (FA.faceIdx c.subAtlas.index p t))
        (c.geom.ident.face p t J x.val.2.2.val)) := by
  refine (fstep_g_chart c.geom a (faceStratum_mono (Dg c).X p h) (c.Y.mf X) (c.Y.mf T)
    (mu c a).1 (mu c a).2 (I.map (jj c p t)) (J.map (jj c p t)) (Finset.map_subset_map.mpr hIJ) _
    (faceIdx_injective c.geom a _) (fun _ => rfl) _ _).trans ?_
  refine FaceExtendGeom.face_congr R c.geom a _ (by rw [Finset.map_eq_image]; congr) _ _ ?_
  exact fstep_g_chart c.geom p h (c.Y.mf V) (c.Y.mf X) (mu c p).1 (mu c p).2 I J hIJ _
    (faceIdx_injective c.geom p t) (fun _ => rfl) x (fun m => v (Sum.inl m))

end Two

/-! ### The two factorizations of a codimension two face -/

/-- A term of a stratum diagram of the flow space `T`. -/
structure TermIdx (T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)) where
  S : (Dg c).X.Strata T
  Q : (Dg c).X.Strata T
  le : S ≤ Q
  I : Finset (FA.cornerIndex (Dg c) c.subAtlas.index T Q)
  J : Finset (FA.cornerIndex (Dg c) c.subAtlas.index T Q)
  sub : I ≤ J

theorem TermIdx.ext_heq {T : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
    (k k' : TermIdx c T) (hS : k.S = k'.S) (hQ : k.Q = k'.Q) (hI : HEq k.I k'.I)
    (hJ : HEq k.J k'.J) : k = k' := by
  obtain ⟨S, Q, le, I, J, sub⟩ := k
  obtain ⟨S', Q', le', I', J', sub'⟩ := k'
  dsimp only at hS hQ hI hJ
  subst hS hQ
  cases hI
  cases hJ
  rfl

section FaceFace
variable {T X Y V : FA.FlowTriple (FA.Generators.pullback c.toSemiMap.toHom P)}
  (a : FA.FaceDatum T X) (b : FA.FaceDatum T Y) (p : FA.FaceDatum X V) (q : FA.FaceDatum Y V)
  (h₁ : a.k.val < b.k.val) (h₂ : p.k.val = b.k.val - 1) (h₃ : q.k.val = a.k.val)

include h₁ h₂ h₃

theorem ff_stratum (t : (Dg c).X.Strata V) :
    FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t) =
      FA.faceStratum (W := (Dg c).X) b (FA.faceStratum (W := (Dg c).X) q t) :=
  ResolutionPullback.Atlas.faceStratum_faceStratum (Dg c).X a b p q h₁ h₂ h₃ t

theorem ff_idx (t : (Dg c).X.Strata V) (x : FA.cornerIndex (Dg c) c.subAtlas.index V t) :
    HEq (FA.faceIdx c.subAtlas.index a _ (FA.faceIdx c.subAtlas.index p t x))
      (FA.faceIdx c.subAtlas.index b _ (FA.faceIdx c.subAtlas.index q t x)) :=
  FM.ffIdx a b p q h₁ h₂ h₃ t x

/-- The indices of the two targets. -/
def ffE (t : (Dg c).X.Strata V) :
    FA.cornerIndex (Dg c) c.subAtlas.index T
        (FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t)) ≃
      FA.cornerIndex (Dg c) c.subAtlas.index T
        (FA.faceStratum (W := (Dg c).X) b (FA.faceStratum (W := (Dg c).X) q t)) :=
  Equiv.cast (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T)
    (ff_stratum c a b p q h₁ h₂ h₃ t))

theorem ffE_heq (t : (Dg c).X.Strata V) (x) : HEq x (ffE c a b p q h₁ h₂ h₃ t x) :=
  (cast_heq _ _).symm

/-- The matching of the new atomic indices of the two composites. -/
def ffSigma (t : (Dg c).X.Strata V) :
    NewIdx (Set.range (FA.faceIdx c.subAtlas.index p t)) ⊕
        NewIdx (Set.range (FA.faceIdx c.subAtlas.index a
          (FA.faceStratum (W := (Dg c).X) p t))) ≃
      NewIdx (Set.range (FA.faceIdx c.subAtlas.index q t)) ⊕
        NewIdx (Set.range (FA.faceIdx c.subAtlas.index b
          (FA.faceStratum (W := (Dg c).X) q t))) :=
  sigmaNew (FA.faceIdx c.subAtlas.index p t)
    (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t))
    (FA.faceIdx c.subAtlas.index q t)
    (FA.faceIdx c.subAtlas.index b (FA.faceStratum (W := (Dg c).X) q t))
    (faceIdx_injective c.geom a _) (faceIdx_injective c.geom b _) (ffE c a b p q h₁ h₂ h₃ t)
    (fun x => eq_of_heq ((ffE_heq c a b p q h₁ h₂ h₃ t _).symm.trans
      (ff_idx c a b p q h₁ h₂ h₃ t x)))

theorem ff_amb (t : (Dg c).X.Strata V) (m) :
    amb (FA.faceIdx c.subAtlas.index q t)
        (FA.faceIdx c.subAtlas.index b (FA.faceStratum (W := (Dg c).X) q t))
        (ffSigma c a b p q h₁ h₂ h₃ t m) =
      ffE c a b p q h₁ h₂ h₃ t (amb (FA.faceIdx c.subAtlas.index p t)
        (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m) :=
  amb_sigmaNew _ _ _ _ _ _ _ _ _

theorem ff_amb_heq (t : (Dg c).X.Strata V) (m) :
    HEq (amb (FA.faceIdx c.subAtlas.index p t)
        (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m)
      (amb (FA.faceIdx c.subAtlas.index q t)
        (FA.faceIdx c.subAtlas.index b (FA.faceStratum (W := (Dg c).X) q t))
        (ffSigma c a b p q h₁ h₂ h₃ t m)) := by
  rw [ff_amb]
  exact ffE_heq c a b p q h₁ h₂ h₃ t _

theorem ff_cases (t : (Dg c).X.Strata V)
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t)))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) b (FA.faceStratum (W := (Dg c).X) q t)))
    (hw : HEq w w') :
    (∃ z, w = FA.faceIdx c.subAtlas.index a _ (FA.faceIdx c.subAtlas.index p t z) ∧
        w' = FA.faceIdx c.subAtlas.index b _ (FA.faceIdx c.subAtlas.index q t z)) ∨
      (∃ m, w = amb (FA.faceIdx c.subAtlas.index p t)
          (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m ∧
        w' = amb (FA.faceIdx c.subAtlas.index q t)
          (FA.faceIdx c.subAtlas.index b (FA.faceStratum (W := (Dg c).X) q t))
          (ffSigma c a b p q h₁ h₂ h₃ t m)) := by
  by_cases hz : w ∈ Set.range (fun z => FA.faceIdx c.subAtlas.index a _
      (FA.faceIdx c.subAtlas.index p t z))
  · obtain ⟨z, rfl⟩ := hz
    exact Or.inl ⟨z, rfl, eq_of_heq (hw.symm.trans (ff_idx c a b p q h₁ h₂ h₃ t z))⟩
  · obtain ⟨m, rfl⟩ : w ∈ Set.range (amb (FA.faceIdx c.subAtlas.index p t)
        (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t))) :=
      (mem_range_amb _ (faceIdx_injective c.geom a _)).2 hz
    exact Or.inr ⟨m, rfl, eq_of_heq (hw.symm.trans (ff_amb_heq c a b p q h₁ h₂ h₃ t m))⟩

variable (s t : (Dg c).X.Strata V) (h : s ≤ t)
  (I J : Finset (FA.cornerIndex (Dg c) c.subAtlas.index V t)) (hIJ : I ≤ J)

theorem ff_seed (m) :
    (kap2 c b q s t h I J hIJ).seed (ffSigma c a b p q h₁ h₂ h₃ t m) =
      (kap2 c a p s t h I J hIJ).seed m := by
  rw [kap2_seed, kap2_seed]
  exact (seedS_congr c T (ff_stratum c a b p q h₁ h₂ h₃ t) _ _
    (ff_amb_heq c a b p q h₁ h₂ h₃ t m)).symm

theorem ff_label (m) :
    lab2 c a p t m = lab2 c b q t (ffSigma c a b p q h₁ h₂ h₃ t m) :=
  (lab2_eq c a p t m).trans ((lab_congr c T (ff_stratum c a b p q h₁ h₂ h₃ t) _ _
    (ff_amb_heq c a b p q h₁ h₂ h₃ t m)).trans (lab2_eq c b q t _).symm)

theorem ff_new (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (v' : (m : _) → ((kap2 c b q s t h I J hIJ).seed m).obs.V)
    (hv : ∀ m, HEq (v' (ffSigma c a b p q h₁ h₂ h₃ t m)) (v m))
    (m : NewIdx (Set.range (FA.faceIdx c.subAtlas.index p t)) ⊕
      NewIdx (Set.range (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)))) :
    HEq ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v)
        ⟨amb (FA.faceIdx c.subAtlas.index p t)
          (FA.faceIdx c.subAtlas.index a (FA.faceStratum (W := (Dg c).X) p t)) m,
          Finset.mem_univ _⟩)
      ((kap2 c b q s t h I J hIJ).obsEquiv (x0, v')
        ⟨amb (FA.faceIdx c.subAtlas.index q t)
          (FA.faceIdx c.subAtlas.index b (FA.faceStratum (W := (Dg c).X) q t))
          (ffSigma c a b p q h₁ h₂ h₃ t m), Finset.mem_univ _⟩) := by
  refine (kap2_obs_new c a p s t h I J hIJ x0 v m
    (cast (kap2_seed_obs c a p s t h I J hIJ m) (v m)) (cast_heq _ _).symm).trans
    ((unit_heq (ff_label c a b p q h₁ h₂ h₃ t m) ?_).trans
    (kap2_obs_new c b q s t h I J hIJ x0 v' (ffSigma c a b p q h₁ h₂ h₃ t m)
      (cast (kap2_seed_obs c b q s t h I J hIJ _) (v' _)) (cast_heq _ _).symm).symm)
  exact (cast_heq _ _).trans ((hv m).symm.trans (cast_heq _ _).symm)

theorem ff_val (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (v' : (m : _) → ((kap2 c b q s t h I J hIJ).seed m).obs.V)
    (hv : ∀ m, HEq (v' (ffSigma c a b p q h₁ h₂ h₃ t m)) (v m))
    (w : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) a (FA.faceStratum (W := (Dg c).X) p t)))
    (w' : FA.cornerIndex (Dg c) c.subAtlas.index T
      (FA.faceStratum (W := (Dg c).X) b (FA.faceStratum (W := (Dg c).X) q t)))
    (hw : HEq w w') :
    HEq ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v) ⟨w, Finset.mem_univ _⟩)
      ((kap2 c b q s t h I J hIJ).obsEquiv (x0, v') ⟨w', Finset.mem_univ _⟩) :=
  glue_heq (ff_cases c a b p q h₁ h₂ h₃ t w w' hw)
    (fun w => (kap2 c a p s t h I J hIJ).obsEquiv (x0, v) ⟨w, Finset.mem_univ _⟩)
    (fun w' => (kap2 c b q s t h I J hIJ).obsEquiv (x0, v') ⟨w', Finset.mem_univ _⟩)
    (fun z => (kap2_obs_old c a p s t h I J hIJ x0 v z).trans
      (kap2_obs_old c b q s t h I J hIJ x0 v' z).symm)
    (fun m => ff_new c a b p q h₁ h₂ h₃ s t h I J hIJ x0 v v' hv m)

theorem ff_obs (x0 : (obsSpace (closedA c.geom V h).lab).V)
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (v' : (m : _) → ((kap2 c b q s t h I J hIJ).seed m).obs.V)
    (hv : ∀ m, HEq (v' (ffSigma c a b p q h₁ h₂ h₃ t m)) (v m)) :
    HEq ((kap2 c b q s t h I J hIJ).obsEquiv (x0, v'))
      ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v)) :=
  (obsvec_heq c T
    (faceStratum_mono (Dg c).X a (faceStratum_mono (Dg c).X p h))
    (faceStratum_mono (Dg c).X b (faceStratum_mono (Dg c).X q h))
    (ff_stratum c a b p q h₁ h₂ h₃ t)
    ((kap2 c a p s t h I J hIJ).obsEquiv (x0, v))
    ((kap2 c b q s t h I J hIJ).obsEquiv (x0, v'))
    (ff_val c a b p q h₁ h₂ h₃ s t h I J hIJ x0 v v' hv)).symm

theorem ff_g (x : ↥(VA.deform (closedA c.geom V h) I J))
    (v : (m : _) → ((kap2 c a p s t h I J hIJ).seed m).obs.V)
    (v' : (m : _) → ((kap2 c b q s t h I J hIJ).seed m).obs.V)
    (hv : ∀ m, HEq (v' (ffSigma c a b p q h₁ h₂ h₃ t m)) (v m)) :
    HEq ((kap2 c b q s t h I J hIJ).g (x, v')) ((kap2 c a p s t h I J hIJ).g (x, v)) :=
  (deform_heq c.geom T _ _ (ff_stratum c a b p q h₁ h₂ h₃ s)
    (ff_stratum c a b p q h₁ h₂ h₃ t)
    (finset_map_map_heq (jj c p t) (jj c a _) (jj c q t) (jj c b _)
      (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (ff_stratum c a b p q h₁ h₂ h₃ t))
      (ff_idx c a b p q h₁ h₂ h₃ t) I)
    (finset_map_map_heq (jj c p t) (jj c a _) (jj c q t) (jj c b _)
      (congrArg (FA.cornerIndex (Dg c) c.subAtlas.index T) (ff_stratum c a b p q h₁ h₂ h₃ t))
      (ff_idx c a b p q h₁ h₂ h₃ t) J)
    ((kap2 c a p s t h I J hIJ).g (x, v)) ((kap2 c b q s t h I J hIJ).g (x, v'))
    (fun w w' hw =>
      (heq_of_eq (congrFun (kap2_vec c a p s t h I J hIJ x v) _)).trans
        ((ff_val c a b p q h₁ h₂ h₃ s t h I J hIJ x.val.1 v v' hv w w' hw).trans
          (heq_of_eq (congrFun (kap2_vec c b q s t h I J hIJ x v') _)).symm))
    (fun w w' hw => eq_of_heq (glue_heq (ff_cases c a b p q h₁ h₂ h₃ t w w' hw)
      (fun w => ((kap2 c a p s t h I J hIJ).g (x, v)).val.2.1 w)
      (fun w' => ((kap2 c b q s t h I J hIJ).g (x, v')).val.2.1 w')
      (fun z => heq_of_eq ((kap2_time_old c a p s t h I J hIJ x v z).trans
        (kap2_time_old c b q s t h I J hIJ x v' z).symm))
      (fun m => heq_of_eq ((kap2_time_new c a p s t h I J hIJ x v m).trans
        (kap2_time_new c b q s t h I J hIJ x v' (ffSigma c a b p q h₁ h₂ h₃ t m)).symm))))
    ((kap2_chart c a p s t h I J hIJ x v).trans
      (HEq.trans (c.geom.ident.face_face a b p q h₁ h₂ h₃ t J x.val.2.2.val)
        (kap2_chart c b q s t h I J hIJ x v').symm))).symm

theorem ff_hmatching :
    HMatching (kap2 c a p s t h I J hIJ) (kap2 c b q s t h I J hIJ)
      (ffSigma c a b p q h₁ h₂ h₃ t) := by
  refine ⟨?_, ?_, ff_seed c a b p q h₁ h₂ h₃ s t h I J hIJ,
    fun x v v' hv => ff_g c a b p q h₁ h₂ h₃ s t h I J hIJ x v v' hv,
    fun x v v' hv => ff_obs c a b p q h₁ h₂ h₃ s t h I J hIJ x v v' hv⟩
  · exact (faceHom_comp c a b p q h₁ h₂ h₃).symm
  · exact Function.Embedding.ext fun x => rfl

end FaceFace

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
