import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Datum

/-!
The pulled back coherent orientation data are pinned by the chart maps of `f*A` (Pardon,
arXiv:1309.2370v6, Definition 7.2.6 and Remark 7.5.4).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Orient

open CategoryTheory TopologicalSpace FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open ImplicitAtlas.Full.FA.ResolutionPullback.CoreData
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient (obsEq phi mapsTo_homeo)

/-! ### Pushing classes forward along homeomorphisms -/

theorem pushesTo_forward {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace U'] [TopologicalSpace V'] (e1 : U ≃ₜ U') (e2 : V ≃ₜ V') (φ : C(U, V))
    (φ' : C(U', V')) (sq : ∀ u, φ' (e1 u) = e2 (φ u)) (u : U) (v : V) (u' : U') (v' : V')
    (hu : e1 u = u') (hv : e2 v = v') (hφ : φ u = v) {n m n' m' : ℕ} (hn : n' = n)
    (hm : m' = m) (hnm : n = m) (a : HA.pointH ℤ u n) (b : HA.pointH ℤ v m)
    (a' : HA.pointH ℤ u' n') (b' : HA.pointH ℤ v' m')
    (ha : HEq a' (HA.pointMap ℤ u u' n ⟨e1, e1.continuous⟩ (mapsTo_homeo e1 u u' hu) a))
    (hb : HEq b' (HA.pointMap ℤ v v' m ⟨e2, e2.continuous⟩ (mapsTo_homeo e2 v v' hv) b))
    (H : PushesTo φ u v a b) : PushesTo φ' u' v' a' b' := by
  intro h'
  subst hu hv hn hm hnm
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  have h : Set.MapsTo φ {u}ᶜ {v}ᶜ := by
    intro x hx hφx
    have h1 : e1 x ∈ ({e1 u} : Set U')ᶜ := fun e => hx (e1.injective e)
    apply h' h1
    rw [sq]
    exact congrArg e2 hφx
  have H1 := H h
  have H2 := eq_of_heq H1
  subst H2
  apply heq_of_eq
  rw [← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp]
  exact ImplicitAtlas.Full.GA.UniversalIdent.pointMap_congr _ _ _
    (ContinuousMap.ext fun x => sq x) _ _ _

/-! ### Dimensions of obstruction spaces -/

attribute [local instance] FA.IndexLabel.group FA.IndexLabel.normed FA.IndexLabel.normedSpace in
theorem finrank_label {p q : FA.IndexLabel} (h : p = q) :
    Module.finrank ℝ p.E = Module.finrank ℝ q.E := by
  subst h
  rfl

theorem dimE_image {ι κ : Type} [DecidableEq κ] (L : GA.Labels.{0, 0} ι)
    (L' : GA.Labels.{0, 0} κ) (r : ι → κ) (hr : Function.Injective r)
    (h : ∀ a, labelAt L' (r a) = labelAt L a) (I : Finset ι) :
    GA.dimE L' (I.image r) = GA.dimE L I := by
  unfold GA.dimE
  rw [Finset.sum_image (fun a _ b _ e => hr e)]
  exact Finset.sum_congr rfl fun a _ => finrank_label (h a)

theorem dimE_prod {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (L : GA.Labels.{0, 0} ι) (L' : GA.Labels.{0, 0} κ) (M : GA.Labels.{0, 0} μ)
    (r : ι ⊕ κ → μ) (hr : Function.Injective r)
    (h1 : ∀ a, labelAt M (r (Sum.inl a)) = labelAt L a)
    (h2 : ∀ b, labelAt M (r (Sum.inr b)) = labelAt L' b) (I : Finset ι) (J : Finset κ) :
    GA.dimE M ((I.disjSum J).image r) = GA.dimE L I + GA.dimE L' J := by
  unfold GA.dimE
  rw [Finset.sum_image (fun a _ b _ e => hr e), Finset.sum_disj_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => finrank_label (h1 a))
    (Finset.sum_congr rfl fun b _ => finrank_label (h2 b))

theorem app_index_heq {ι : Type} {F : ι → Type} {S : Finset ι} (φ : (a : ↥S) → F a.1)
    {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (e : a = b) : HEq (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
  subst e
  rfl

/-! ### Obstruction space identifications under transport -/

theorem obsMatches_transport {κ1 ι1 κ2 ι2 : Type} [DecidableEq κ1] [DecidableEq ι1]
    [DecidableEq κ2] [DecidableEq ι2] (L1 : GA.Labels.{0, 0} κ1) (L1' : GA.Labels.{0, 0} ι1)
    (L2 : GA.Labels.{0, 0} κ2) (L2' : GA.Labels.{0, 0} ι2) (r1 : κ1 ≃ ι1) (r2 : κ2 ≃ ι2)
    (μ : κ1 → κ2) (μ' : ι1 → ι2) (hμ : ∀ a, μ' (r1 a) = r2 (μ a)) (I : Finset κ1)
    (φ : C(GA.E L1 I, GA.E L2 (I.image μ))) (hφ : ObsMatches L1 L2 μ I φ)
    (p1 : GA.E L1 I ≃ₜ GA.E L1' (I.image r1))
    (p2 : GA.E L2 (I.image μ) ≃ₜ GA.E L2' ((I.image r1).image μ'))
    (hp1 : ∀ w (a : ↥I), HEq (p1 w ⟨r1 a.1, Finset.mem_image_of_mem r1 a.2⟩) (w a))
    (hp2 : ∀ w (b : ↥(I.image μ)) (hb : r2 b.1 ∈ (I.image r1).image μ'),
      HEq (p2 w ⟨r2 b.1, hb⟩) (w b))
    (hp1z : p1 0 = 0) (hp2z : p2 0 = 0) (φ' : C(GA.E L1' (I.image r1),
      GA.E L2' ((I.image r1).image μ'))) (hφ' : ∀ w, φ' w = p2 (φ (p1.symm w))) :
    ObsMatches L1' L2' μ' (I.image r1) φ' := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b e
    rw [hφ', hφ'] at e
    exact p1.symm.injective (hφ.1 (p2.injective e))
  · rw [hφ', ← hp1z, p1.symm_apply_apply, hφ.2.1, hp2z]
  · intro w a
    obtain ⟨w0, rfl⟩ := p1.surjective w
    rw [hφ', p1.symm_apply_apply]
    obtain ⟨a0, ha⟩ := a
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have hm : r2 (μ b) ∈ (I.image r1).image μ' := by
      rw [← hμ]
      exact Finset.mem_image_of_mem μ' ha
    refine (app_index_heq (F := L2'.E) (p2 (φ w0)) _ hm (hμ b)).trans ?_
    refine (hp2 (φ w0) ⟨μ b, Finset.mem_image_of_mem μ hb⟩ hm).trans ?_
    exact (hφ.2.2 w0 ⟨b, hb⟩).trans (hp1 w0 ⟨b, hb⟩).symm

theorem obsMatchesProd_transport {κ1 ι1 κ2 ι2 κ3 ι3 : Type} [DecidableEq κ1] [DecidableEq ι1]
    [DecidableEq κ2] [DecidableEq ι2] [DecidableEq κ3] [DecidableEq ι3]
    (L1 : GA.Labels.{0, 0} κ1) (L1' : GA.Labels.{0, 0} ι1) (L2 : GA.Labels.{0, 0} κ2)
    (L2' : GA.Labels.{0, 0} ι2) (L3 : GA.Labels.{0, 0} κ3) (L3' : GA.Labels.{0, 0} ι3)
    (r1 : κ1 ≃ ι1) (r2 : κ2 ≃ ι2) (r3 : κ3 ≃ ι3) (μ : κ1 ⊕ κ2 → κ3) (μ' : ι1 ⊕ ι2 → ι3)
    (hμ : ∀ c, μ' (Sum.map r1 r2 c) = r3 (μ c)) (I : Finset κ1) (J : Finset κ2)
    (φ : C(GA.E L1 I × GA.E L2 J, GA.E L3 ((I.disjSum J).image μ)))
    (hφ : ObsMatchesProd L1 L2 L3 μ I J φ)
    (p1 : GA.E L1 I ≃ₜ GA.E L1' (I.image r1)) (p2 : GA.E L2 J ≃ₜ GA.E L2' (J.image r2))
    (p3 : GA.E L3 ((I.disjSum J).image μ) ≃ₜ
      GA.E L3' (((I.image r1).disjSum (J.image r2)).image μ'))
    (hp1 : ∀ w (a : ↥I), HEq (p1 w ⟨r1 a.1, Finset.mem_image_of_mem r1 a.2⟩) (w a))
    (hp2 : ∀ w (a : ↥J), HEq (p2 w ⟨r2 a.1, Finset.mem_image_of_mem r2 a.2⟩) (w a))
    (hp3 : ∀ w (b : ↥((I.disjSum J).image μ))
      (hb : r3 b.1 ∈ ((I.image r1).disjSum (J.image r2)).image μ'),
      HEq (p3 w ⟨r3 b.1, hb⟩) (w b))
    (hp1z : p1 0 = 0) (hp2z : p2 0 = 0) (hp3z : p3 0 = 0)
    (φ' : C(GA.E L1' (I.image r1) × GA.E L2' (J.image r2),
      GA.E L3' (((I.image r1).disjSum (J.image r2)).image μ')))
    (hφ' : ∀ w, φ' w = p3 (φ (p1.symm w.1, p2.symm w.2))) :
    ObsMatchesProd L1' L2' L3' μ' (I.image r1) (J.image r2) φ' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b e
    rw [hφ', hφ'] at e
    have h := hφ.1 (p3.injective e)
    exact Prod.ext (p1.symm.injective (congrArg Prod.fst h))
      (p2.symm.injective (congrArg Prod.snd h))
  · rw [hφ']
    have h1 : p1.symm (0 : GA.E L1' (I.image r1)) = 0 := by
      rw [← hp1z, p1.symm_apply_apply]
    have h2 : p2.symm (0 : GA.E L2' (J.image r2)) = 0 := by
      rw [← hp2z, p2.symm_apply_apply]
    change p3 (φ (p1.symm 0, p2.symm 0)) = 0
    rw [h1, h2, hφ.2.1, hp3z]
  · rintro ⟨w1, w2⟩ a
    obtain ⟨u1, rfl⟩ := p1.surjective w1
    obtain ⟨u2, rfl⟩ := p2.surjective w2
    rw [hφ', p1.symm_apply_apply, p2.symm_apply_apply]
    obtain ⟨a0, ha⟩ := a
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have hm : r3 (μ (Sum.inl b)) ∈ ((I.image r1).disjSum (J.image r2)).image μ' := by
      rw [← hμ]
      exact Finset.mem_image_of_mem μ' (Finset.inl_mem_disjSum.mpr ha)
    refine (app_index_heq (F := L3'.E) (p3 (φ (u1, u2))) _ hm (hμ (Sum.inl b))).trans ?_
    refine (hp3 (φ (u1, u2)) ⟨μ (Sum.inl b),
      Finset.mem_image_of_mem μ (Finset.inl_mem_disjSum.mpr hb)⟩ hm).trans ?_
    exact (hφ.2.2.1 (u1, u2) ⟨b, hb⟩).trans (hp1 u1 ⟨b, hb⟩).symm
  · rintro ⟨w1, w2⟩ a
    obtain ⟨u1, rfl⟩ := p1.surjective w1
    obtain ⟨u2, rfl⟩ := p2.surjective w2
    rw [hφ', p1.symm_apply_apply, p2.symm_apply_apply]
    obtain ⟨a0, ha⟩ := a
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    have hm : r3 (μ (Sum.inr b)) ∈ ((I.image r1).disjSum (J.image r2)).image μ' := by
      rw [← hμ]
      exact Finset.mem_image_of_mem μ' (Finset.inr_mem_disjSum.mpr ha)
    refine (app_index_heq (F := L3'.E) (p3 (φ (u1, u2))) _ hm (hμ (Sum.inr b))).trans ?_
    refine (hp3 (φ (u1, u2)) ⟨μ (Sum.inr b),
      Finset.mem_image_of_mem μ (Finset.inr_mem_disjSum.mpr hb)⟩ hm).trans ?_
    exact (hφ.2.2.2 (u1, u2) ⟨b, hb⟩).trans (hp2 u2 ⟨b, hb⟩).symm

theorem phi_heq' {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ]
    {d d' : ℤ} {𝔄 : GA.Atlas X κ d} {𝔅 : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
    {h : ∀ I : Finset κ, 𝔄.charts.space I ≃ₜ 𝔅.charts.space (I.image r)}
    (hr : IsRestriction 𝔄.toPre 𝔅.toPre r (fun x y => y = g x) h) {S : Finset κ} {T : Finset ι}
    (hST : ∀ a, a ∈ S ↔ r a ∈ T) (w : GA.E 𝔄.lab S) (b : ↥S) (hb : r b.1 ∈ T) :
    HEq (phi hr hST w ⟨r b.1, hb⟩) (w b) :=
  TransportOrient.phi_heq hr hST w b

/-! ### The pinning -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (c : CoherentOrientationCore A.toCornerAtlas)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

theorem pinned_boundary (hP : c.Pinned A.identification)
    (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).X.Strata t)
    (h : FaceIncidence (D := (diagram E f).toFlowCategoryDiagram) t s' s)
    (x : (diagram E f).X.obj t) (hx : ((diagram E f).stratification t).level x ≤ s')
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (Atlas.index A f) t s))
    (y : (Atlas.chartAtlas A f t s').atlas.Regular
      (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)))
    (foot : GA.Foot (Atlas.chartAtlas A f t s').atlas.transitions ∅
      (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)) y.val
      ((Atlas.chartAtlas A f t s').atlas.base ⟨x, hx⟩))
    (j : C((Atlas.chartAtlas A f t s').atlas.Regular
        (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)),
      GA.BoundaryRegular (Atlas.chartAtlas A f t s).atlas I))
    (hj : Function.Injective j)
    (hjc : ∀ y', (j y').val.val =
      ((Atlas.restrChart A f t s' s h.1 I).symm y'.val).val)
    (foot₂ : GA.Foot (Atlas.chartAtlas A f t s).atlas.transitions ∅ I (j y).val.val
      ((Atlas.chartAtlas A f t s).atlas.base ⟨x, hx.trans h.1⟩))
    (φ : C(GA.E (Atlas.chartAtlas A f t s).atlas.lab I,
      GA.E (Atlas.chartAtlas A f t s').atlas.lab
        (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1))))
    (hφ : ObsMatches (Atlas.chartAtlas A f t s).atlas.lab (Atlas.chartAtlas A f t s').atlas.lab
      (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1) I φ)
    (v : ↥((pO c f t s).fiber ⟨x, hx.trans h.1⟩))
    (w : ↥(GA.ObsLine (Atlas.chartAtlas A f t s).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (Atlas.chartAtlas A f t s').atlas.lab
      (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)) ℤ))
    (hw : PushesTo φ 0 0 (n := GA.dimE (Atlas.chartAtlas A f t s).atlas.lab I)
      (m := GA.dimE (Atlas.chartAtlas A f t s').atlas.lab
        (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)))
      w w') :
    GermBoundary j y
      ((orientationCore c f).isOrientation t s' _ ⟨x, hx⟩ y foot
        ((orientationCore c f).boundaryIso t s s' h x hx v) w')
      ((orientationCore c f).isOrientation t s I ⟨x, hx.trans h.1⟩ (j y).val foot₂ v w) := by
  have hFI := faceIncidence_along f h
  have hmono : kappa E f t s' ≤ kappa E f t s := hFI.1
  have hr1 := Atlas.chartSpace_isRestriction A f t s'
  have hr2 := Atlas.chartSpace_isRestriction A f t s
  have hd1 := Atlas.cornerDim_eq E f t s'
  have hd2 := Atlas.cornerDim_eq E f t s
  have hJE : (I.image (Atlas.idxEquiv A f t s)).image
        (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono) =
      (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)).image
        (Atlas.idxEquiv A f t s') :=
    Atlas.restr_image_eq A f t s' s h.1 I
  let L1 := LineIso.ofRestriction hr1 hd1
    (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1))
    ((I.image (Atlas.idxEquiv A f t s)).image
      (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono)) hJE
  let L2 := LineIso.ofRestriction hr2 hd2 I (I.image (Atlas.idxEquiv A f t s)) rfl
  have hm2 : ∀ a, a ∈ I ↔ Atlas.idxEquiv A f t s a ∈ I.image (Atlas.idxEquiv A f t s) :=
    TransportOrient.memI I
  have hm1 : ∀ a, a ∈ I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram)
        (Atlas.index A f) h.1) ↔
      Atlas.idxEquiv A f t s' a ∈ (I.image (Atlas.idxEquiv A f t s)).image
        (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono) := by
    intro a
    rw [hJE]
    exact TransportOrient.memI _ a
  let jE : C((A.atlas (t.along f) (kappa E f t s')).atlas.Regular
        ((I.image (Atlas.idxEquiv A f t s)).image
          (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono)),
      GA.BoundaryRegular (A.atlas (t.along f) (kappa E f t s)).atlas
        (I.image (Atlas.idxEquiv A f t s))) :=
    ⟨fun z => L2.beta (j (L1.chi.symm z)),
      L2.beta.continuous.comp (j.continuous.comp L1.chi.symm.continuous)⟩
  have sq : ∀ z, jE (L1.chi z) = L2.beta (j z) := fun z => by
    change L2.beta (j (L1.chi.symm (L1.chi z))) = _
    rw [L1.chi.symm_apply_apply]
  have jinj : Function.Injective jE := L2.beta.injective.comp (hj.comp L1.chi.symm.injective)
  have jcompat : ∀ z', (jE z').val.val =
      ((A.identification.restr (t.along f) (kappa E f t s') (kappa E f t s) hmono
        (I.image (Atlas.idxEquiv A f t s))).symm z'.val).val := by
    intro z'
    obtain ⟨z, rfl⟩ := L1.chi.surjective z'
    rw [sq, L2.beta_val]
    set u := Atlas.restrChart A f t s' s h.1 I with hu
    have hlev := (Atlas.restr_level_iff A f t s' s h.1 I (u.symm z.val).1).1 (u.symm z.val).2
    have heq := Atlas.restrChart_heq A f t s' s h.1 I (u.symm z.val)
    rw [← hu, u.apply_symm_apply] at heq
    have e1 : (L1.chi z).val = A.identification.restr (t.along f) (kappa E f t s')
        (kappa E f t s) hmono (I.image (Atlas.idxEquiv A f t s))
        ⟨Atlas.chartSpace A f t s I (u.symm z.val).1, hlev⟩ :=
      eq_of_heq ((LineIso.ofRestriction_chi hr1 hd1 _ _ hJE z).trans heq)
    have e2 : (L2.chi (j z).val).val = Atlas.chartSpace A f t s I (u.symm z.val).1 := by
      refine eq_of_heq ((LineIso.ofRestriction_chi hr2 hd2 I _ rfl (j z).val).trans
        (heq_of_eq ?_))
      rw [hjc z]
    rw [e1, Homeomorph.symm_apply_apply]
    exact e2
  have footE := ofRestriction_foot hr1 hd1 _ _ hJE ⟨x, hx⟩ y foot
  have foot₂E : GA.Foot (A.atlas (t.along f) (kappa E f t s)).atlas.transitions ∅
      (I.image (Atlas.idxEquiv A f t s)) (jE (L1.chi y)).val.val
      ((A.atlas (t.along f) (kappa E f t s)).atlas.base
        (Atlas.cornerHomeo E f t s ⟨x, hx.trans h.1⟩)) := by
    rw [sq, L2.beta_val]
    exact ofRestriction_foot hr2 hd2 I _ rfl ⟨x, hx.trans h.1⟩ (j y).val foot₂
  let p1 := phi hr1 hm1
  let p2 := phi hr2 hm2
  let φE : C(GA.E (A.atlas (t.along f) (kappa E f t s)).atlas.lab
        (I.image (Atlas.idxEquiv A f t s)),
      GA.E (A.atlas (t.along f) (kappa E f t s')).atlas.lab
        ((I.image (Atlas.idxEquiv A f t s)).image
          (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono))) :=
    ⟨fun u => p1 (φ (p2.symm u)), p1.continuous.comp (φ.continuous.comp p2.symm.continuous)⟩
  have hφE : ObsMatches (A.atlas (t.along f) (kappa E f t s)).atlas.lab
      (A.atlas (t.along f) (kappa E f t s')).atlas.lab
      (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono)
      (I.image (Atlas.idxEquiv A f t s)) φE :=
    obsMatches_transport _ _ _ _ (Atlas.idxEquiv A f t s) (Atlas.idxEquiv A f t s')
      (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)
      (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono)
      (fun a => Atlas.cornerIndex_ext _ _ rfl HEq.rfl) I φ hφ p2 p1
      (fun w a => phi_heq' hr2 hm2 w a _) (fun w b hb => phi_heq' hr1 hm1 w b hb)
      (TransportOrient.phi_zero hr2 hm2) (TransportOrient.phi_zero hr1 hm1) φE (fun _ => rfl)
  let vE := pfib c f t s ⟨x, hx.trans h.1⟩ v
  let wE := obsEq (R := ℤ) hr2 hm2 w
  let w'E := obsEq (R := ℤ) hr1 hm1 w'
  have hrestr := Atlas.restrChart_isRestriction A f t s' s h.1
  have hdimE : GA.dimE (Atlas.chartAtlas A f t s').atlas.lab
        (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)) =
      GA.dimE (Atlas.chartAtlas A f t s).atlas.lab I :=
    dimE_image _ _ _ hrestr.1 hrestr.2.1 I
  have hpush : PushesTo φE 0 0 (n := GA.dimE (A.atlas (t.along f) (kappa E f t s)).atlas.lab
        (I.image (Atlas.idxEquiv A f t s)))
      (m := GA.dimE (A.atlas (t.along f) (kappa E f t s')).atlas.lab
        ((I.image (Atlas.idxEquiv A f t s)).image
          (restrIdx (D := E.toFlowCategoryDiagram) A.index hmono))) wE w'E :=
    pushesTo_forward p2 p1 φ φE (fun u => by
        change p1 (φ (p2.symm (p2 u))) = p1 (φ u)
        rw [p2.symm_apply_apply])
      0 0 0 0 (TransportOrient.phi_zero hr2 hm2) (TransportOrient.phi_zero hr1 hm1) hφ.2.1
      (TransportOrient.dim_eq hr2 hm2).symm (TransportOrient.dim_eq hr1 hm1).symm hdimE.symm
      w w' wE w'E (TransportOrient.obsEq_heq hr2 hm2 w) (TransportOrient.obsEq_heq hr1 hm1 w') hw
  have H := hP.boundary_value (t.along f) (kappa E f t s) (kappa E f t s') hFI x
    ((level_le_iff f t s' x).1 hx) (I.image (Atlas.idxEquiv A f t s)) (L1.chi y) footE jE jinj
    jcompat foot₂E φE hφE vE wE w'E hpush
  obtain ⟨hf1, hv1⟩ := LineIso.ofRestriction_ident hr1 hd1 _ _ hJE hm1
    (c.O (t.along f) (kappa E f t s')) (c.isOrientation (t.along f) (kappa E f t s'))
    ⟨x, hx⟩ y foot ((orientationCore c f).boundaryIso t s s' h x hx v) w'
  have hpb : TransportOrient.pullbackFiber (Atlas.cornerHomeo E f t s')
        (c.O (t.along f) (kappa E f t s')) ⟨x, hx⟩
        ((orientationCore c f).boundaryIso t s s' h x hx v) =
      c.boundaryIso (t.along f) (kappa E f t s) (kappa E f t s') hFI x
        ((level_le_iff f t s' x).1 hx) vE :=
    (pfib c f t s' ⟨x, hx⟩).apply_symm_apply _
  obtain ⟨hf2, hv2⟩ := LineIso.ofRestriction_ident hr2 hd2 I _ rfl hm2
    (c.O (t.along f) (kappa E f t s)) (c.isOrientation (t.along f) (kappa E f t s))
    ⟨x, hx.trans h.1⟩ (j y).val foot₂ v w
  have hdeg : GA.regDim (Atlas.chartAtlas A f t s').atlas
        (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)) =
      GA.regDim (Atlas.chartAtlas A f t s).atlas I - 1 := by
    have h1 := regDim_int (Atlas.chartAtlas A f t s').atlas _ y
    have h2 := regDim_int (Atlas.chartAtlas A f t s).atlas I (j y).val
    have h3 : cornerDim (diagram E f).toFlowCategoryDiagram t s' =
        cornerDim (diagram E f).toFlowCategoryDiagram t s - 1 := by
      have := h.2.2
      unfold cornerDim
      omega
    have h4 : ((GA.dimE (Atlas.chartAtlas A f t s').atlas.lab
          (I.image (restrIdx (D := (diagram E f).toFlowCategoryDiagram) (Atlas.index A f) h.1)) :
          ℕ) : ℤ) = (GA.dimE (Atlas.chartAtlas A f t s).atlas.lab I : ℤ) := by
      exact_mod_cast hdimE
    omega
  have hv1' := hv1.trans (congrArg (fun z => c.isOrientation (t.along f) (kappa E f t s') _
    (Atlas.cornerHomeo E f t s' ⟨x, hx⟩) (L1.chi y) hf1 z w'E) hpb)
  refine germBoundary_transport L1 L2 j jE sq hdeg y _ _ _ ?_
    (Eq.mpr (congrArg (fun z => GermBoundary jE (L1.chi y) z _) hv1') H)
  refine HEq.trans ?_ (heq_of_eq hv2).symm
  have hpt : (jE (L1.chi y)).val = L2.chi (j y).val := by
    rw [sq]
    exact L2.beta_val _
  exact TransportOrient.identification_congr _ _ rfl rfl _ _ (heq_of_eq hpt) _ _ _ _ HEq.rfl _ _
    HEq.rfl

end ImplicitAtlas.Full.FA.ResolutionPullback.Orient
end
