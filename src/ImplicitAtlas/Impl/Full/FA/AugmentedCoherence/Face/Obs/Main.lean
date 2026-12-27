import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Obs.Main

/-!
The maps of obstruction chains decreasing `u` commute with the face maps (Pardon,
Definition 7.3.3).  Both are exterior products with the fundamental cycle of the obstruction
spaces which are added along an injection of index sets.  This property is closed under
composition and determines the map, and the two composites have the same injection.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FaceObs
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

theorem mem_compl_up {κ : Type} [DecidableEq κ] [Fintype κ] (S : Set κ) [Fintype ↥S] (a : κ) :
    a ∈ (Finset.univ \ GA.upSet S Finset.univ : Finset κ) ↔ a ∉ S := by
  rw [Finset.mem_sdiff, GA.mem_upSet]
  simp only [Finset.mem_univ, true_and, exists_prop, and_true]

/-- Two exterior products with cycles of added obstruction spaces compose to the exterior
product with the cycle of their union. -/
theorem isExt_comp_cycle {κ μ ν : Type} [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
    [DecidableEq ν] [Fintype ν] {L : GA.Labels.{0, 0} κ} {M : GA.Labels.{0, 0} μ}
    {N : GA.Labels.{0, 0} ν}
    (s : (c : μ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0)
    (t : (c : ν) → (vectorMinus R (unitLabels (labelAt N c)) (Finset.univ : Finset Unit)).X 0)
    (J₁ : Finset μ) (J₂ K J : Finset ν) (ψ : FinIso M J₁ N K)
    (hcyc : vt R ψ (cycleProd R M s J₁) = cycleProd R N t K)
    (hU : J = K ∪ J₂) (hd : Disjoint K J₂)
    {f : vectorMinus R L Finset.univ ⟶ vectorMinus R M Finset.univ}
    {g : vectorMinus R M Finset.univ ⟶ vectorMinus R N Finset.univ}
    {Φ₁ : (GA.E L Finset.univ × GA.E M J₁) ≃L[ℝ] GA.E M Finset.univ}
    {Φ₂ : (GA.E M Finset.univ × GA.E N J₂) ≃L[ℝ] GA.E N Finset.univ}
    (E₁ : IsExt R f Φ₁ (GA.dimE M J₁) (finrank_obstruction _ _)
      (topVal R M J₁ (cycleProd R M s J₁)))
    (E₂ : IsExt R g Φ₂ (GA.dimE N J₂) (finrank_obstruction _ _)
      (topVal R N J₂ (cycleProd R N t J₂)))
    (Ψ : (GA.E L Finset.univ × GA.E N J) ≃L[ℝ] GA.E N Finset.univ)
    (hΨ : ∀ e f₁ f₂, Ψ (e, joinEq N K J₂ J hU hd (obsEq ψ f₁, f₂)) = Φ₂ (Φ₁ (e, f₁), f₂)) :
    IsExt R (f ≫ g) Ψ (GA.dimE N J) (finrank_obstruction _ _)
      (topVal R N J (cycleProd R N t J)) := by
  let α : (GA.E M J₁ × GA.E N J₂) ≃L[ℝ] GA.E N J :=
    (prodEq (obsEq ψ) (ContinuousLinearEquiv.refl ℝ (GA.E N J₂))).trans (joinEq N K J₂ J hU hd)
  have hq : Module.finrank ℝ (GA.E M J₁ × GA.E N J₂) = GA.dimE M J₁ + GA.dimE N J₂ := by
    rw [Module.finrank_prod, finrank_obstruction, finrank_obstruction]
  have C := IsExt.comp R E₁ E₂
    ((prodEq (ContinuousLinearEquiv.refl ℝ (GA.E L Finset.univ)) α).trans Ψ)
    (fun e f₁ f₂ => (hΨ e f₁ f₂).symm) hq
  have hq' : Module.finrank ℝ (GA.E N J) = GA.dimE M J₁ + GA.dimE N J₂ := by
    rw [← α.toLinearEquiv.finrank_eq]
    exact hq
  have C' := IsExt.congr R C α Ψ (fun _ _ => rfl) hq'
  have ed : GA.dimE M J₁ + GA.dimE N J₂ = GA.dimE N J := by
    rw [← hq', finrank_obstruction]
  have C'' := IsExt.cast_degree R C' ed
  have hw : castTop R ed (tr R α (GA.dimE M J₁ + GA.dimE N J₂)
      (mul R (ContinuousLinearEquiv.refl ℝ (GA.E M J₁ × GA.E N J₂)) (GA.dimE M J₁)
        (GA.dimE N J₂) (GA.dimE M J₁ + GA.dimE N J₂) rfl (finrank_obstruction _ _)
        (finrank_obstruction _ _) (topVal R M J₁ (cycleProd R M s J₁))
        (topVal R N J₂ (cycleProd R N t J₂)))) =
      topVal R N J (cycleProd R N t J) := by
    have e3 : cycleProd R N t J =
        mulV R N K J₂ J hU hd (vt R ψ (cycleProd R M s J₁)) (cycleProd R N t J₂) := by
      rw [hcyc]
      exact cycleProd_union R N t K J₂ J hU hd
    have e1 : GA.dimE M J₁ = GA.dimE N K := dimE_eq ψ
    have hfin : Module.finrank ℝ (GA.E N K) = GA.dimE M J₁ := by
      rw [finrank_obstruction]
      exact e1.symm
    have key := mul_tr R (ContinuousLinearEquiv.refl ℝ (GA.E M J₁ × GA.E N J₂))
      (joinEq N K J₂ J hU hd) (obsEq ψ) (ContinuousLinearEquiv.refl ℝ (GA.E N J₂)) α
      (fun _ _ => rfl) (GA.dimE M J₁) (GA.dimE N J₂) (GA.dimE M J₁ + GA.dimE N J₂) rfl
      (finrank_obstruction _ _) (finrank_obstruction _ _) hfin (finrank_obstruction _ _)
      (topVal R M J₁ (cycleProd R M s J₁)) (topVal R N J₂ (cycleProd R N t J₂))
    rw [tr_refl R (ContinuousLinearEquiv.refl ℝ (GA.E N J₂)) (fun _ => rfl)] at key
    rw [← key, e3, topVal_mulV, topVal_vt]
    unfold mulTop
    exact (mul_castTop R (joinEq N K J₂ J hU hd) e1 rfl ed rfl
      (dim_join N hU hd) hfin (finrank_obstruction _ _) (finrank_obstruction _ _)
      (finrank_obstruction _ _) _ _).symm
  rw [hw] at C''
  exact C''

/-- `f` multiplies by the fixed cycle of the obstruction spaces not coming along `r`. -/
def IsAdded {κ μ : Type} [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
    (L : GA.Labels.{0, 0} κ) (M : GA.Labels.{0, 0} μ)
    (s : (c : μ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0)
    (r : κ → μ) [Fintype ↥(Set.range r)]
    (f : vectorMinus R L Finset.univ ⟶ vectorMinus R M Finset.univ) : Prop :=
  ∃ Φ : (GA.E L Finset.univ × GA.E M (Finset.univ \ GA.upSet (Set.range r) Finset.univ))
      ≃L[ℝ] GA.E M Finset.univ,
    (∀ e g c, HEq (Φ (e, g) ⟨r c, Finset.mem_univ _⟩) (e ⟨c, Finset.mem_univ _⟩)) ∧
    (∀ e g a (m : a ∈ (Finset.univ \ GA.upSet (Set.range r) Finset.univ : Finset μ)),
      Φ (e, g) ⟨a, Finset.mem_univ _⟩ = g ⟨a, m⟩) ∧
    IsExt R f Φ (GA.dimE M (Finset.univ \ GA.upSet (Set.range r) Finset.univ))
      (finrank_obstruction _ _)
      (topVal R M _ (cycleProd R M s (Finset.univ \ GA.upSet (Set.range r) Finset.univ)))

theorem IsAdded.unique {κ μ : Type} [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
    {L : GA.Labels.{0, 0} κ} {M : GA.Labels.{0, 0} μ}
    {s : (c : μ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0}
    {r : κ → μ} [Fintype ↥(Set.range r)]
    {f f' : vectorMinus R L Finset.univ ⟶ vectorMinus R M Finset.univ}
    (hf : IsAdded R L M s r f) (hf' : IsAdded R L M s r f') : f = f' := by
  obtain ⟨Φ, o, n, E⟩ := hf
  obtain ⟨Φ', o', n', E'⟩ := hf'
  have h : Φ = Φ' := by
    refine ContinuousLinearEquiv.ext (funext fun x => ?_)
    obtain ⟨e, g⟩ := x
    funext a
    obtain ⟨a, ha⟩ := a
    by_cases hr : a ∈ Set.range r
    · obtain ⟨c, rfl⟩ := hr
      exact eq_of_heq ((o e g c).trans (o' e g c).symm)
    · have m := (mem_compl_up (Set.range r) a).2 hr
      exact (n e g a m).trans (n' e g a m).symm
  subst h
  exact IsExt.unique R E E'

theorem IsAdded.comp {κ μ ν : Type} [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
    [DecidableEq ν] [Fintype ν] {L : GA.Labels.{0, 0} κ} {M : GA.Labels.{0, 0} μ}
    {N : GA.Labels.{0, 0} ν}
    {s : (c : μ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0}
    {t : (c : ν) → (vectorMinus R (unitLabels (labelAt N c)) (Finset.univ : Finset Unit)).X 0}
    {r₁ : κ → μ} [Fintype ↥(Set.range r₁)] {r₂ : μ → ν} [Fintype ↥(Set.range r₂)]
    [Fintype ↥(Set.range (r₂ ∘ r₁))] (hr₂ : Function.Injective r₂)
    (hlab : ∀ c, labelAt N (r₂ c) = labelAt M c) (hseed : ∀ c, HEq (t (r₂ c)) (s c))
    {f : vectorMinus R L Finset.univ ⟶ vectorMinus R M Finset.univ}
    {g : vectorMinus R M Finset.univ ⟶ vectorMinus R N Finset.univ}
    (hf : IsAdded R L M s r₁ f) (hg : IsAdded R M N t r₂ g) :
    IsAdded R L N t (r₂ ∘ r₁) (f ≫ g) := by
  obtain ⟨Φ₁, o₁, n₁, E₁⟩ := hf
  obtain ⟨Φ₂, o₂, n₂, E₂⟩ := hg
  have hU : (Finset.univ \ GA.upSet (Set.range (r₂ ∘ r₁)) Finset.univ : Finset ν) =
      (Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ).image r₂ ∪
        (Finset.univ \ GA.upSet (Set.range r₂) Finset.univ) := by
    ext a
    rw [Finset.mem_union, mem_compl_up, mem_compl_up, Finset.mem_image]
    constructor
    · intro ha
      by_cases h2 : a ∈ Set.range r₂
      · obtain ⟨b, rfl⟩ := h2
        refine Or.inl ⟨b, (mem_compl_up _ b).2 ?_, rfl⟩
        rintro ⟨c, rfl⟩
        exact ha ⟨c, rfl⟩
      · exact Or.inr h2
    · rintro (⟨b, hb, rfl⟩ | h2) ⟨c, hc⟩
      · exact (mem_compl_up _ b).1 hb ⟨c, hr₂ hc⟩
      · exact h2 ⟨r₁ c, hc⟩
  have hd : Disjoint ((Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ).image r₂)
      (Finset.univ \ GA.upSet (Set.range r₂) Finset.univ) := by
    refine Finset.disjoint_left.2 fun a ha1 ha2 => ?_
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 ha1
    exact (mem_compl_up _ _).1 ha2 ⟨b, rfl⟩
  have idx : ∃ i : ↥(Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ) ≃
      ↥((Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ).image r₂),
      ∀ a, (i a).val = r₂ a.val :=
    ⟨Equiv.ofBijective (fun a => ⟨r₂ a.val, Finset.mem_image_of_mem _ a.2⟩)
      ⟨fun a b e => Subtype.ext (hr₂ (congrArg Subtype.val e)), fun c => by
        obtain ⟨a, ha, e⟩ := Finset.mem_image.1 c.2
        exact ⟨⟨a, ha⟩, Subtype.ext e⟩⟩, fun _ => rfl⟩
  obtain ⟨i, hi⟩ := idx
  have hl : ∀ a : ↥(Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ),
      labelAt N (i a).val = labelAt M a.val := fun a => by rw [hi]; exact hlab _
  let ψ := finIsoOfLabels (L := M) (M := N) i (fun a => (hl a).symm)
  have hobs : ∀ (a : ↥(Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ))
      (v : M.E a.val), HEq (ψ.obs a v) v := fun a v => heq_indexLabel_iso (hl a).symm v
  have hs : ∀ a : ↥(Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ),
      HEq (t (ψ.idx a).val) (s a.val) := fun a => by
    change HEq (t (i a).val) (s a.val)
    rw [hi]
    exact hseed _
  have hcyc := cycleProd_vt R M s N t _ _ ψ hl hobs hs
  have E := fun Ψ hΨ => isExt_comp_cycle R s t _ _ _ _ ψ hcyc hU hd E₁ E₂ Ψ hΨ
  let α := (prodEq (obsEq ψ) (ContinuousLinearEquiv.refl ℝ
    (GA.E N (Finset.univ \ GA.upSet (Set.range r₂) Finset.univ)))).trans
    (joinEq N _ _ _ hU hd)
  let Φc := (LinearEquiv.prodAssoc ℝ (GA.E L Finset.univ)
      (GA.E M (Finset.univ \ GA.upSet (Set.range r₁) Finset.univ))
      (GA.E N (Finset.univ \ GA.upSet (Set.range r₂) Finset.univ))).symm.toContinuousLinearEquiv.trans
    ((prodEq Φ₁ (ContinuousLinearEquiv.refl ℝ _)).trans Φ₂)
  let Ψ := (prodEq (ContinuousLinearEquiv.refl ℝ (GA.E L Finset.univ)) α.symm).trans Φc
  have hΨ : ∀ e f₁ f₂, Ψ (e, α (f₁, f₂)) = Φ₂ (Φ₁ (e, f₁), f₂) := fun e f₁ f₂ => by
    change Φc (e, α.symm (α (f₁, f₂))) = _
    rw [α.symm_apply_apply]
    rfl
  refine ⟨Ψ, fun e x c => ?_, fun e x a m => ?_, E Ψ hΨ⟩
  · obtain ⟨⟨f₁, f₂⟩, rfl⟩ := α.surjective x
    rw [hΨ]
    exact (o₂ _ f₂ (r₁ c)).trans (o₁ e f₁ c)
  · obtain ⟨⟨f₁, f₂⟩, rfl⟩ := α.surjective x
    rw [hΨ]
    by_cases h2 : a ∈ Set.range r₂
    · obtain ⟨b, rfl⟩ := h2
      have h1 : b ∉ Set.range r₁ := by
        rintro ⟨c, rfl⟩
        exact (mem_compl_up _ _).1 m ⟨c, rfl⟩
      have mb : b ∈ (Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ) :=
        (mem_compl_up _ _).2 h1
      have mK : r₂ b ∈
          (Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ).image r₂ :=
        Finset.mem_image_of_mem _ mb
      have l : α (f₁, f₂) ⟨r₂ b, m⟩ = obsEq ψ f₁ ⟨r₂ b, mK⟩ :=
        joinEq_left N (hU := hU) (hd := hd) (obsEq ψ f₁, f₂) ⟨r₂ b, m⟩ mK
      have e2 : (⟨r₂ b, mK⟩ : ↥((Finset.univ \ GA.upSet (Set.range r₁) Finset.univ :
          Finset μ).image r₂)) = ψ.idx ⟨b, mb⟩ :=
        Subtype.ext (hi ⟨b, mb⟩).symm
      have r : HEq (α (f₁, f₂) ⟨r₂ b, m⟩) (f₁ ⟨b, mb⟩) := by
        have h3 : HEq (obsEq ψ f₁ ⟨r₂ b, mK⟩) (obsEq ψ f₁ (ψ.idx ⟨b, mb⟩)) := by rw [e2]
        rw [l]
        exact h3.trans ((heq_of_eq (obsEq_apply ψ f₁ ⟨b, mb⟩)).trans (hobs ⟨b, mb⟩ _))
      exact eq_of_heq ((o₂ _ f₂ b).trans ((heq_of_eq (n₁ e f₁ b mb)).trans r.symm))
    · have m2 : a ∈ (Finset.univ \ GA.upSet (Set.range r₂) Finset.univ : Finset ν) :=
        (mem_compl_up _ _).2 h2
      have mK : a ∉ (Finset.univ \ GA.upSet (Set.range r₁) Finset.univ : Finset μ).image r₂ :=
        fun h => Finset.disjoint_left.1 hd h m2
      exact (n₂ _ f₂ a m2).trans
        (joinEq_right N (hU := hU) (hd := hd) (obsEq ψ f₁, f₂) ⟨a, m⟩ mK m2).symm

variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] (data : AugmentationData A R)

/-- Restriction of `u` is such a map. -/
theorem isAdded_restr (t : FlowTriple P) {u' u : D.X.Strata t} (h : u' ≤ u) :
    IsAdded R (A.atlas t u).atlas.lab (A.atlas t u').atlas.lab (data.seedAt t u')
      (restrIdx A.index h) (obsMap data t h) :=
  ⟨obsCoords data t h, fun e g c => obsCoords_old data t h e g c,
    fun e g a m => obsCoords_new data t h e g a ((mem_added t h a).1 m) m, isExt_obs data t h⟩

include data in
theorem restr_label (t : FlowTriple P) {u' u : D.X.Strata t} (h : u' ≤ u)
    (c : cornerIndex D A.index t u) :
    labelAt (A.atlas t u').atlas.lab (restrIdx A.index h c) = labelAt (A.atlas t u).atlas.lab c :=
  (data.baseLabel_spec t u' (restrIdx A.index h c)).trans (data.baseLabel_spec t u c).symm

include data in
theorem restr_seed (t : FlowTriple P) {u' u : D.X.Strata t} (h : u' ≤ u)
    (c : cornerIndex D A.index t u) :
    HEq (data.seedAt t u' (restrIdx A.index h c)) (data.seedAt t u c) :=
  (data.seedAt_heq t u' (restrIdx A.index h c)).trans (data.seedAt_heq t u c).symm

theorem base_cast {t t' : FlowTriple P} (h : t = t') (x : A.index t) :
    data.baseLabel t' (cast (congrArg A.index h) x) = data.baseLabel t x ∧
      HEq (data.seed t' (cast (congrArg A.index h) x)).val (data.seed t x).val := by
  subst h
  exact ⟨rfl, HEq.rfl⟩

section Face

variable {T X : FlowTriple P} (d : FaceDatum T X) (u : D.X.Strata X)

include data in
theorem face_label (c : cornerIndex D A.index X u) :
    labelAt (A.atlas T (faceStratum D.X d u)).atlas.lab (faceIdx A.index d u c) =
      labelAt (A.atlas X u).atlas.lab c :=
  (data.baseLabel_spec T (faceStratum D.X d u) (faceIdx A.index d u c)).trans
    ((base_cast data (c.1.1.triple_ofFace d).symm c.2).1.trans (data.baseLabel_spec X u c).symm)

include data in
theorem face_seed (c : cornerIndex D A.index X u) :
    HEq (data.seedAt T (faceStratum D.X d u) (faceIdx A.index d u c)) (data.seedAt X u c) :=
  (data.seedAt_heq T (faceStratum D.X d u) (faceIdx A.index d u c)).trans
    ((base_cast data (c.1.1.triple_ofFace d).symm c.2).2.trans (data.seedAt_heq X u c).symm)

/-- The identification of the labels of `X` with the old labels of the face. -/
def faceIso :
    FinIso (A.atlas X u).atlas.lab Finset.univ
      ((A.atlas T (faceStratum D.X d u)).atlas.lab.restrict (Set.range (faceIdx A.index d u)))
      Finset.univ :=
  (faceRestrMap data d (le_refl u)).toLabelIso.fin Finset.univ Finset.univ (fun _ => by simp)

theorem faceIso_obs (c : (Finset.univ : Finset (cornerIndex D A.index X u)))
    (v : (A.atlas X u).atlas.lab.E c.val) : HEq ((faceIso data d u).obs c v) v := by
  unfold faceIso LabelIso.fin
  dsimp only
  unfold faceRestrMap
  dsimp only [restrictAtlasMap, restrictLabel]
  exact heq_indexLabel_iso (face_label data d u c.val).symm v

def faceCoords :
    (GA.E (A.atlas X u).atlas.lab Finset.univ ×
      GA.E (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ))
      ≃L[ℝ] GA.E (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ :=
  (prodEq (obsEq (faceIso data d u))
      (ContinuousLinearEquiv.refl ℝ (GA.E (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ)))).trans
    (adjoinEquiv (A.atlas T (faceStratum D.X d u)).atlas.lab (Set.range (faceIdx A.index d u)))

theorem faceCoords_old (e : GA.E (A.atlas X u).atlas.lab Finset.univ)
    (g : GA.E (A.atlas T (faceStratum D.X d u)).atlas.lab
      (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ))
    (c : cornerIndex D A.index X u) :
    HEq (faceCoords data d u (e, g) ⟨faceIdx A.index d u c, Finset.mem_univ _⟩)
      (e ⟨c, Finset.mem_univ _⟩) := by
  have h1 : faceCoords data d u (e, g) ⟨faceIdx A.index d u c, Finset.mem_univ _⟩ =
      obsEq (faceIso data d u) e ((faceIso data d u).idx ⟨c, Finset.mem_univ _⟩) :=
    Adjoin.vec_in (Set.range (faceIdx A.index d u)) (A.atlas T (faceStratum D.X d u)).atlas.lab
      (obsEq (faceIso data d u) e) g ⟨faceIdx A.index d u c, Finset.mem_univ _⟩ ⟨c, rfl⟩
  rw [h1, obsEq_apply]
  exact faceIso_obs data d u _ _

theorem faceCoords_new (e : GA.E (A.atlas X u).atlas.lab Finset.univ)
    (g : GA.E (A.atlas T (faceStratum D.X d u)).atlas.lab
      (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ))
    (a : cornerIndex D A.index T (faceStratum D.X d u))
    (m : a ∈ (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ :
      Finset (cornerIndex D A.index T (faceStratum D.X d u)))) :
    faceCoords data d u (e, g) ⟨a, Finset.mem_univ _⟩ = g ⟨a, m⟩ :=
  Adjoin.vec_out (Set.range (faceIdx A.index d u)) (A.atlas T (faceStratum D.X d u)).atlas.lab
    (obsEq (faceIso data d u) e) g ⟨a, Finset.mem_univ _⟩ ((mem_compl_up _ a).1 m)

/-- The face map is the exterior product with the cycle of the new obstruction spaces. -/
theorem isExt_face :
    IsExt R (obsFaceApp data d u) (faceCoords data d u)
      (GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ))
      (finrank_obstruction _ _) (topVal R _ _ (data.faceCycle d u).val) := by
  have e : obsFaceApp data d u =
      vectorTransport (faceIso data d u) R ≫
        tensorCycle _ _ (data.faceCycle d u).val (data.faceCycle d u).closed ≫
        vectorProduct R (A.atlas T (faceStratum D.X d u)).atlas.lab
          (Set.range (faceIdx A.index d u)) := by
    unfold obsFaceApp faceIso AugmentationData.obsFaceSign obsFaceSignValue
    rw [Units.val_one, one_smul]
    rfl
  rw [e]
  exact IsExt.precomp_transport R (faceIso data d u)
    (isExt_product R (A.atlas T (faceStratum D.X d u)).atlas.lab
      (Set.range (faceIdx A.index d u)) (data.faceCycle d u).val (data.faceCycle d u).closed)
    (faceCoords data d u) (fun _ _ => rfl)

theorem isAdded_face :
    IsAdded R (A.atlas X u).atlas.lab (A.atlas T (faceStratum D.X d u)).atlas.lab
      (data.seedAt T (faceStratum D.X d u)) (faceIdx A.index d u) (obsFaceApp data d u) :=
  ⟨faceCoords data d u, fun e g c => faceCoords_old data d u e g c,
    fun e g a m => faceCoords_new data d u e g a m, isExt_face data d u⟩

end Face

end ImplicitAtlas.Full.FA.AugmentedCoherence.FaceObs

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full.FA.AugmentedFlow

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]

/-- The maps of obstruction chains decreasing `u` commute with the face maps. -/
theorem obsFaceNatural (data : AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X) :
    AugmentedFlow.ObsFaceCoherent data d := by
  refine ⟨fun {c b} h => ?_⟩
  have left := FaceObs.IsAdded.comp R (r₂ := faceIdx A.index d c)
    (data.ident.face_isRestriction d c).1 (FaceObs.face_label data d c)
    (FaceObs.face_seed data d c) (FaceObs.isAdded_restr data X h)
    (FaceObs.isAdded_face data d c)
  have right := FaceObs.IsAdded.comp R
    (r₂ := restrIdx A.index (faceStratum_mono D.X d h))
    (restrIdx_injective T (faceStratum_mono D.X d h))
    (FaceObs.restr_label data T (faceStratum_mono D.X d h))
    (FaceObs.restr_seed data T (faceStratum_mono D.X d h))
    (FaceObs.isAdded_face data d b)
    (FaceObs.isAdded_restr data T (faceStratum_mono D.X d h))
  exact FaceObs.IsAdded.unique R left right

end ImplicitAtlas.Full.FA.AugmentedCoherence
