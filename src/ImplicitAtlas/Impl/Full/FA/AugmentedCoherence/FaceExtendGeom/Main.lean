import ImplicitAtlas.Specs.Full.FA.FaceExtendCompositeBundle
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset

/-!
Commutation of the face maps with the enlargement maps (Pardon, arXiv:1309.2370v6,
Definition 7.2.4, (7.3.3), (7.3.7)).  Both composites are enlargements along the composite
identification of atlases, with the fundamental cycle of all obstruction spaces added in the two
steps.  The composite identification is the same for both orders by `face_restr`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FaceExtendGeom
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### Index sets -/

theorem mem_upSet_map {κ μ : Type} {S : Set μ} (u : κ ↪ ↥S) (J : Finset κ) (x : μ) :
    x ∈ GA.upSet S (J.map u) ↔ ∃ b ∈ J, (u b).val = x := by
  unfold GA.upSet
  rw [Finset.map_map, Finset.mem_map]
  rfl

theorem map_eq_of_mem {ι κ : Type} (u : ι ≃ κ) (I : Finset ι) (K : Finset κ)
    (h : ∀ a, a ∈ I ↔ u a ∈ K) : I.map u.toEmbedding = K := by
  ext b
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (h a).1 ha
  · intro hb
    exact ⟨u.symm b, (h _).2 (by rwa [u.apply_symm_apply]), u.apply_symm_apply b⟩

theorem mem_compl_up {κ : Type} [DecidableEq κ] [Fintype κ] (S : Set κ) [Fintype ↥S] (a : κ) :
    a ∈ (Finset.univ \ GA.upSet S Finset.univ : Finset κ) ↔ a ∉ S := by
  rw [Finset.mem_sdiff, GA.mem_upSet]
  simp only [Finset.mem_univ, true_and, exists_prop, and_true]

/-! ### The product of the cycles of two steps -/

theorem top_join {κ μ : Type} [DecidableEq κ] [DecidableEq μ]
    (M : GA.Labels.{0, 0} κ) (N : GA.Labels.{0, 0} μ)
    (s : (c : κ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0)
    (t : (c : μ) → (vectorMinus R (unitLabels (labelAt N c)) (Finset.univ : Finset Unit)).X 0)
    (J₁ : Finset κ) (J₂ K J : Finset μ) (ψ : FinIso M J₁ N K)
    (hcyc : vt R ψ (cycleProd R M s J₁) = cycleProd R N t K)
    (hU : J = K ∪ J₂) (hd : Disjoint K J₂)
    (ed : GA.dimE M J₁ + GA.dimE N J₂ = GA.dimE N J) :
    tprod R ((prodEq (obsEq ψ) (ContinuousLinearEquiv.refl ℝ (GA.E N J₂))).trans
          (joinEq N K J₂ J hU hd)) ed ed (finrank_obstruction _ _) (finrank_obstruction _ _)
        (topVal R M J₁ (cycleProd R M s J₁)) (topVal R N J₂ (cycleProd R N t J₂)) =
      topVal R N J (cycleProd R N t J) := by
  set α : (GA.E M J₁ × GA.E N J₂) ≃L[ℝ] GA.E N J :=
    (prodEq (obsEq ψ) (ContinuousLinearEquiv.refl ℝ (GA.E N J₂))).trans (joinEq N K J₂ J hU hd)
    with hα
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
  rw [← hw]
  have gen : ∀ (n : ℕ) (hn : GA.dimE M J₁ + GA.dimE N J₂ = n)
      (h1 : Module.finrank ℝ (GA.E M J₁) = GA.dimE M J₁)
      (h2 : Module.finrank ℝ (GA.E N J₂) = GA.dimE N J₂)
      (x : Top R (GA.E M J₁) (GA.dimE M J₁)) (y : Top R (GA.E N J₂) (GA.dimE N J₂)),
      tprod R α hn hn h1 h2 x y =
        castTop R hn (tr R α (GA.dimE M J₁ + GA.dimE N J₂)
          (mul R (ContinuousLinearEquiv.refl ℝ (GA.E M J₁ × GA.E N J₂)) (GA.dimE M J₁)
            (GA.dimE N J₂) (GA.dimE M J₁ + GA.dimE N J₂) rfl h1 h2 x y)) := by
    intro n hn h1 h2 x y
    subst hn
    have k := tprod_trw R (ContinuousLinearEquiv.refl ℝ (GA.E M J₁ × GA.E N J₂))
      α (ContinuousLinearEquiv.refl ℝ (GA.E M J₁))
      (ContinuousLinearEquiv.refl ℝ (GA.E N J₂)) α (fun _ _ => rfl)
      rfl rfl h1 h2 h1 h2 x y
    rw [trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E M J₁)) (fun _ => rfl),
      trw_refl R (ContinuousLinearEquiv.refl ℝ (GA.E N J₂)) (fun _ => rfl)] at k
    exact k
  exact gen _ ed _ _ _ _

/-! ### Composites of maps onto subatlases -/

section Comp

variable {X Y W : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace W] [CompactSpace W] [T2Space W]
  {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq μ] [Fintype μ] {d e f : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas W μ f}
  {S : Set κ} [Fintype ↥S] {g : GA.RestrictionValid Q S}
  {S' : Set μ} [Fintype ↥S'] {g' : GA.RestrictionValid T S'}
  {S'' : Set μ} [Fintype ↥S''] {g'' : GA.RestrictionValid T S''}
  (φ₁ : AtlasMap P (Q.restrict S g)) (φ₂ : AtlasMap Q (T.restrict S' g'))

theorem upSet_pair (φ : AtlasMap P (T.restrict S'' g''))
    (hidx : ∀ a, (φ.idx a).val = (φ₂.idx (φ₁.idx a).val).val)
    (I : Finset ι) (K : Finset ↥S'') (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (K₁ : Finset ↥S) (h₁ : ∀ a, a ∈ I ↔ φ₁.idx a ∈ K₁)
    (L : Finset ↥S') (h₂ : ∀ b, b ∈ GA.upSet S K₁ ↔ φ₂.idx b ∈ L) :
    GA.upSet S'' K = GA.upSet S' L := by
  ext x
  rw [GA.mem_upSet, GA.mem_upSet]
  constructor
  · rintro ⟨hx, hK⟩
    obtain ⟨a, ha⟩ := φ.idx.surjective ⟨x, hx⟩
    have haI : a ∈ I := (hIK a).2 (ha ▸ hK)
    have e : (φ₂.idx (φ₁.idx a).val).val = x := by
      rw [← hidx a, ha]
    subst e
    exact ⟨(φ₂.idx _).2, (h₂ _).1 (GA.mem_upSet.2 ⟨(φ₁.idx a).2, (h₁ a).1 haI⟩)⟩
  · rintro ⟨hx, hL⟩
    obtain ⟨b, hb⟩ := φ₂.idx.surjective ⟨x, hx⟩
    have hbK : b ∈ GA.upSet S K₁ := (h₂ b).2 (hb ▸ hL)
    obtain ⟨hbS, hbK₁⟩ := GA.mem_upSet.1 hbK
    obtain ⟨a, ha⟩ := φ₁.idx.surjective ⟨b, hbS⟩
    have haI : a ∈ I := (h₁ a).2 (ha ▸ hbK₁)
    have e : (φ.idx a).val = x := by
      rw [hidx a, ha]
      exact congrArg Subtype.val hb
    subst e
    exact ⟨(φ.idx a).2, (hIK a).1 haI⟩

theorem upSet_eq_image (f₀ : ι → κ) (hf : ∀ a, (φ₁.idx a).val = f₀ a)
    (I : Finset ι) (K : Finset ↥S) (h : ∀ a, a ∈ I ↔ φ₁.idx a ∈ K) :
    GA.upSet S K = I.image f₀ := by
  ext x
  rw [GA.mem_upSet, Finset.mem_image]
  constructor
  · rintro ⟨hx, hK⟩
    obtain ⟨a, ha⟩ := φ₁.idx.surjective ⟨x, hx⟩
    refine ⟨a, (h a).2 (ha ▸ hK), ?_⟩
    rw [← hf a, ha]
  · rintro ⟨a, ha, rfl⟩
    rw [← hf a]
    exact ⟨(φ₁.idx a).2, (h a).1 ha⟩

variable (hS : ∀ x : μ, x ∈ S'' ↔ ∃ b ∈ S, (φ₂.idx b).val = x)

/-- The composite of the bijections of indices. -/
def compIdx : ι ≃ ↥S'' :=
  Equiv.ofBijective (fun a => ⟨(φ₂.idx (φ₁.idx a).val).val,
      (hS _).2 ⟨(φ₁.idx a).val, (φ₁.idx a).2, rfl⟩⟩)
    ⟨fun a b h => φ₁.idx.injective (Subtype.ext (φ₂.idx.injective
        (Subtype.ext (show (φ₂.idx (φ₁.idx a).val).val = (φ₂.idx (φ₁.idx b).val).val from
          congrArg (fun z : ↥S'' => z.val) h)))),
      fun x => by
        obtain ⟨b, hb, h⟩ := (hS x.1).1 x.2
        obtain ⟨a, ha⟩ := φ₁.idx.surjective ⟨b, hb⟩
        refine ⟨a, Subtype.ext ?_⟩
        show (φ₂.idx (φ₁.idx a).val).val = x.1
        rw [ha]
        exact h⟩

def compLabel : LabelIso P.lab (T.restrict S'' g'').lab where
  idx := compIdx φ₁ φ₂ hS
  gam a := (φ₁.gam a).trans (φ₂.gam (φ₁.idx a).val)
  obs a := (φ₁.obs a).trans (φ₂.obs (φ₁.idx a).val)
  obs_act a g₀ v := (φ₂.obs_act (φ₁.idx a).val (φ₁.gam a g₀) (φ₁.obs a v)).trans
    (congrArg (φ₂.obs (φ₁.idx a).val) (φ₁.obs_act a g₀ v))

theorem upSet_comp (I : Finset ι) (K : Finset ↥S'')
    (hIK : ∀ a, a ∈ I ↔ compIdx φ₁ φ₂ hS a ∈ K) :
    GA.upSet S' ((GA.upSet S (I.map φ₁.idx.toEmbedding)).map φ₂.idx.toEmbedding) =
      GA.upSet S'' K := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, rfl⟩ := (mem_upSet_map _ _ _).1 hx
    obtain ⟨a, ha, rfl⟩ := (mem_upSet_map _ _ _).1 hb
    exact GA.mem_upSet.2 ⟨(compIdx φ₁ φ₂ hS a).2, (hIK a).1 ha⟩
  · intro hx
    obtain ⟨hx, hK⟩ := GA.mem_upSet.1 hx
    obtain ⟨a, ha⟩ := (compIdx φ₁ φ₂ hS).surjective ⟨x, hx⟩
    refine (mem_upSet_map _ _ _).2 ⟨(φ₁.idx a).val,
      (mem_upSet_map _ _ _).2 ⟨a, (hIK a).2 (ha ▸ hK), rfl⟩, ?_⟩
    exact congrArg Subtype.val ha

/-- The composite of two maps onto subatlases. -/
def compMap : AtlasMap P (T.restrict S'' g'') where
  __ := compLabel (g'' := g'') φ₁ φ₂ hS
  dim_eq := φ₁.dim_eq.trans φ₂.dim_eq
  chart I K hIK :=
    (spaceCast T.charts (upSet_comp φ₁ φ₂ hS I K hIK)).comp
      ((φ₂.chart (GA.upSet S (I.map φ₁.idx.toEmbedding))
          ((GA.upSet S (I.map φ₁.idx.toEmbedding)).map φ₂.idx.toEmbedding)
          (φ₂.mem_image _)).comp
        (φ₁.chart I (I.map φ₁.idx.toEmbedding) (φ₁.mem_image I)))
  chart_act I K hIK g₀ x := by
    refine (congrArg (spaceCast T.charts (upSet_comp φ₁ φ₂ hS I K hIK))
      ((congrArg (φ₂.chart _ _ (φ₂.mem_image _))
        (φ₁.chart_act I _ (φ₁.mem_image I) g₀ x)).trans
          (φ₂.chart_act _ _ (φ₂.mem_image _)
            (GA.gammaUp (gamEq (φ₁.fin I _ (φ₁.mem_image I)) g₀)) _))).trans ?_
    refine (spaceCast_act T.charts _ _ _).trans ?_
    refine congrArg (fun k => T.charts.act (GA.upSet S'' K) k _) ?_
    funext b
    obtain ⟨b, hb⟩ := b
    obtain ⟨hb', hbK⟩ := GA.mem_upSet.1 hb
    obtain ⟨a, ha⟩ := (compIdx φ₁ φ₂ hS).surjective ⟨b, hb'⟩
    have haI : a ∈ I := (hIK a).2 (ha ▸ hbK)
    have eb : (compIdx φ₁ φ₂ hS a).val = b := congrArg Subtype.val ha
    subst eb
    have h1 := gamEq_apply (φ₁.fin I _ (φ₁.mem_image I)) g₀ ⟨a, haI⟩
    have h2 := gamEq_apply (φ₂.fin _ _ (φ₂.mem_image (GA.upSet S (I.map φ₁.idx.toEmbedding))))
      (GA.gammaUp (gamEq (φ₁.fin I _ (φ₁.mem_image I)) g₀))
      ⟨(φ₁.idx a).val, (mem_upSet_map _ _ _).2 ⟨a, haI, rfl⟩⟩
    have h3 := gamEq_apply ((compLabel (g'' := g'') φ₁ φ₂ hS).fin I K hIK) g₀ ⟨a, haI⟩
    refine h2.trans ?_
    refine (congrArg (φ₂.gam (φ₁.idx a).val) h1).trans ?_
    exact h3.symm
  chart_coord I K hIK a x := by
    have mb : (φ₁.idx a.val).val ∈ GA.upSet S (I.map φ₁.idx.toEmbedding) :=
      (mem_upSet_map _ _ _).2 ⟨a.val, a.2, rfl⟩
    have h1 := φ₁.chart_coord I _ (φ₁.mem_image I) a x
    have h2 := φ₂.chart_coord _ _ (φ₂.mem_image (GA.upSet S (I.map φ₁.idx.toEmbedding)))
      ⟨_, mb⟩ (φ₁.chart I _ (φ₁.mem_image I) x)
    refine (spaceCast_coord T.charts (upSet_comp φ₁ φ₂ hS I K hIK)
      (compIdx φ₁ φ₂ hS a.val).val _ _).trans ?_
    refine h2.trans ?_
    exact congrArg (φ₂.obs (φ₁.idx a.val).val) h1
  chart_reg I K hIK x hx :=
    (spaceCast_reg T.charts (upSet_comp φ₁ φ₂ hS I K hIK) _).2
      (φ₂.chart_reg _ _ (φ₂.mem_image _) _ (φ₁.chart_reg _ _ (φ₁.mem_image I) _ hx))
  chart_foot I K hIK J L hJL y x hf := by
    have f₁ := φ₁.chart_foot I _ (φ₁.mem_image I) J _ (φ₁.mem_image J) y x hf
    have f₁' := (GA.foot_restrict_iff Q.transitions _ _ _ _).1 f₁
    have f₂ := φ₂.chart_foot _ _ (φ₂.mem_image _) _ _ (φ₂.mem_image _) _ _ f₁'
    have f₂' := (GA.foot_restrict_iff T.transitions _ _ _ _).1 f₂
    have f₃ := spaceCast_foot T.charts T.transitions (upSet_comp φ₁ φ₂ hS I K hIK)
      (upSet_comp φ₁ φ₂ hS J L hJL) _ _ f₂'
    exact (GA.foot_restrict_iff T.transitions _ _ _ _).2 f₃

theorem chart_heq_congr {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
    (φ : AtlasMap P Q) (I : Finset ι) {K K' : Finset κ} (eK : K = K')
    (h : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (h' : ∀ a, a ∈ I ↔ φ.idx a ∈ K')
    (x : P.charts.space I) : HEq (φ.chart I K h x) (φ.chart I K' h' x) := by
  subst eK
  rfl

theorem spaceCast_heq {ι : Type} {L : GA.Labels.{0, 0} ι} (C : GA.Charts.{0, 0, 0} L)
    {I J : Finset ι} (e₀ : I = J) (x : C.space I) : HEq (spaceCast C e₀ x) x := by
  subst e₀
  rfl

theorem compMap_chart_heq (I : Finset ι) (K : Finset ↥S'')
    (hIK : ∀ a, a ∈ I ↔ compIdx φ₁ φ₂ hS a ∈ K)
    (K₁ : Finset ↥S) (h₁ : ∀ a, a ∈ I ↔ φ₁.idx a ∈ K₁)
    (L : Finset ↥S') (h₂ : ∀ b, b ∈ GA.upSet S K₁ ↔ φ₂.idx b ∈ L) (x : P.charts.space I) :
    HEq ((compMap (g'' := g'') φ₁ φ₂ hS).chart I K hIK x)
      (φ₂.chart (GA.upSet S K₁) L h₂ (φ₁.chart I K₁ h₁ x)) := by
  have e₁ : I.map φ₁.idx.toEmbedding = K₁ := map_eq_of_mem φ₁.idx I K₁ h₁
  subst e₁
  have e₂ : (GA.upSet S (I.map φ₁.idx.toEmbedding)).map φ₂.idx.toEmbedding = L :=
    map_eq_of_mem φ₂.idx _ L h₂
  subst e₂
  exact spaceCast_heq T.charts _ _

/-! ### The two successive enlargements -/

theorem enlΦ_in {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
    {S : Set κ} [Fintype ↥S] {g : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S g))
    (u : GA.E P.lab Finset.univ)
    (w : GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    (a : ι) (c : κ) (hc : (φ.idx a).val = c) :
    HEq (enlΦ φ (u, w) ⟨c, Finset.mem_univ _⟩) (φ.obs a (u ⟨a, Finset.mem_univ _⟩)) := by
  subst hc
  refine heq_of_eq ((Adjoin.vec_in S Q.lab _ _ _ (φ.idx a).2).trans ?_)
  exact obsEq_apply (φ.fin _ _ φ.mem_univ) u ⟨a, Finset.mem_univ _⟩

theorem enlΦ_out {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
    {S : Set κ} [Fintype ↥S] {g : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S g))
    (u : GA.E P.lab Finset.univ)
    (w : GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    (c : κ) (hc : c ∉ S) :
    enlΦ φ (u, w) ⟨c, Finset.mem_univ _⟩ = w ⟨c, Adjoin.outside S hc⟩ :=
  Adjoin.vec_out S Q.lab _ _ _ hc

include hS in
theorem enlMap_pair (φ : AtlasMap P (T.restrict S'' g''))
    (hidx : ∀ a, (φ.idx a).val = (φ₂.idx (φ₁.idx a).val).val)
    (hobs : ∀ a v, HEq (φ.obs a v) (φ₂.obs (φ₁.idx a).val (φ₁.obs a v)))
    (hchart : ∀ (I : Finset ι) (K : Finset ↥S'') (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
      (K₁ : Finset ↥S) (h₁ : ∀ a, a ∈ I ↔ φ₁.idx a ∈ K₁)
      (L : Finset ↥S') (h₂ : ∀ b, b ∈ GA.upSet S K₁ ↔ φ₂.idx b ∈ L) (x : P.charts.space I),
      HEq (φ.chart I K hIK x) (φ₂.chart (GA.upSet S K₁) L h₂ (φ₁.chart I K₁ h₁ x)))
    (s : (c : κ) → (vectorMinus R (unitLabels (labelAt Q.lab c)) (Finset.univ : Finset Unit)).X 0)
    (t : (c : μ) → (vectorMinus R (unitLabels (labelAt T.lab c)) (Finset.univ : Finset Unit)).X 0)
    (hlab : ∀ b, labelAt T.lab (φ₂.idx b).val = labelAt Q.lab b)
    (hobs₂ : ∀ b v, HEq (φ₂.obs b v) v)
    (hseed : ∀ b, HEq (t (φ₂.idx b).val) (s b))
    (I J : Finset ι) (ee : I ⊆ J) (ee' : enlI φ₁ I ⊆ enlI φ₁ J) (m : ℤ)
    (y : ((partialRel P R I J).obj (fullSupport X)).X m) :
    HEq (enlMap R φ₂ (cycleProd R T.lab t (Finset.univ \ GA.upSet S' Finset.univ : Finset μ))
          (enlI φ₁ I) (enlI φ₁ J) ee' m
          (enlMap R φ₁ (cycleProd R Q.lab s (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
            I J ee m y))
      (enlMap R φ (cycleProd R T.lab t (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))
        I J ee m y) := by
  set J₁ : Finset κ := Finset.univ \ GA.upSet S Finset.univ with hJ₁
  set J₂ : Finset μ := Finset.univ \ GA.upSet S' Finset.univ with hJ₂
  set J₃ : Finset μ := Finset.univ \ GA.upSet S'' Finset.univ with hJ₃
  set r : κ → μ := fun b => (φ₂.idx b).val with hr
  have rinj : Function.Injective r := fun a b h => φ₂.idx.injective (Subtype.ext h)
  have m₁ : ∀ c, c ∈ J₁ ↔ c ∉ S := fun c => mem_compl_up S c
  have m₂ : ∀ x, x ∈ J₂ ↔ x ∉ S' := fun c => mem_compl_up S' c
  have m₃ : ∀ x, x ∈ J₃ ↔ x ∉ S'' := fun c => mem_compl_up S'' c
  have hU : J₃ = J₁.image r ∪ J₂ := by
    ext x
    rw [Finset.mem_union, m₃, m₂, Finset.mem_image]
    constructor
    · intro hx
      by_cases h2 : x ∈ S'
      · obtain ⟨b, hb⟩ := φ₂.idx.surjective ⟨x, h2⟩
        have hbx : r b = x := congrArg Subtype.val hb
        refine Or.inl ⟨b, (m₁ b).2 fun hbS => hx ((hS x).2 ⟨b, hbS, hbx⟩), hbx⟩
      · exact Or.inr h2
    · rintro (⟨b, hb, rfl⟩ | h2) hx
      · obtain ⟨b', hb', h'⟩ := (hS _).1 hx
        have : b' = b := rinj h'
        exact (m₁ b).1 hb (this ▸ hb')
      · obtain ⟨b, _, h'⟩ := (hS _).1 hx
        exact h2 (h' ▸ (φ₂.idx b).2)
  have hd : Disjoint (J₁.image r) J₂ := by
    refine Finset.disjoint_left.2 fun a ha1 ha2 => ?_
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 ha1
    exact (m₂ _).1 ha2 (φ₂.idx b).2
  have idx : ∃ i : ↥J₁ ≃ ↥(J₁.image r), ∀ a, (i a).val = r a.val :=
    ⟨Equiv.ofBijective (fun a => ⟨r a.val, Finset.mem_image_of_mem _ a.2⟩)
      ⟨fun a b h => Subtype.ext (rinj (show r a.val = r b.val from
        congrArg (fun z : ↥(J₁.image r) => z.val) h)), fun c => by
        obtain ⟨a, ha, h⟩ := Finset.mem_image.1 c.2
        exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩, fun _ => rfl⟩
  obtain ⟨i, hi⟩ := idx
  have hl : ∀ a : ↥J₁, labelAt T.lab (i a).val = labelAt Q.lab a.val := fun a => by
    rw [hi]
    exact hlab _
  let ψ := finIsoOfLabels (L := Q.lab) (M := T.lab) i (fun a => (hl a).symm)
  have hψ : ∀ (a : ↥J₁) (v : Q.lab.E a.val), HEq (ψ.obs a v) v :=
    fun a v => heq_indexLabel_iso (hl a).symm v
  have hcyc : vt R ψ (cycleProd R Q.lab s J₁) = cycleProd R T.lab t (J₁.image r) := by
    refine cycleProd_vt R Q.lab s T.lab t _ _ ψ hl hψ fun a => ?_
    change HEq (t (i a).val) (s a.val)
    rw [hi]
    exact hseed _
  set Ψ : (GA.E Q.lab J₁ × GA.E T.lab J₂) ≃L[ℝ] GA.E T.lab J₃ :=
    (prodEq (obsEq ψ) (ContinuousLinearEquiv.refl ℝ (GA.E T.lab J₂))).trans
      (joinEq T.lab (J₁.image r) J₂ J₃ hU hd) with hΨ
  have hI : ∀ I : Finset ι, enlI φ₂ (enlI φ₁ I) = enlI φ I := fun I =>
    (upSet_pair φ₁ φ₂ φ hidx I _ (φ.mem_intervalEmb I) _ (φ₁.mem_intervalEmb I) _
      (φ₂.mem_intervalEmb _)).symm
  have hΦ : ∀ (u : GA.E P.lab Finset.univ) (a : GA.E Q.lab J₁) (b : GA.E T.lab J₂),
      enlΦ φ₂ (enlΦ φ₁ (u, a), b) = enlΦ φ (u, Ψ (a, b)) := by
    intro u a b
    funext x
    obtain ⟨x, hx⟩ := x
    by_cases h3 : x ∈ S''
    · obtain ⟨a₀, ha₀⟩ := φ.idx.surjective ⟨x, h3⟩
      have hx0 : (φ.idx a₀).val = x := congrArg Subtype.val ha₀
      have R1 := enlΦ_in φ u (Ψ (a, b)) a₀ x hx0
      have L1 := enlΦ_in φ₂ (enlΦ φ₁ (u, a)) b (φ₁.idx a₀).val x (by rw [← hidx]; exact hx0)
      have L2 := enlΦ_in φ₁ u a a₀ (φ₁.idx a₀).val rfl
      refine eq_of_heq (L1.trans (HEq.trans (heq_of_eq ?_) ((hobs a₀ _).symm.trans R1.symm)))
      exact congrArg (φ₂.obs (φ₁.idx a₀).val) (eq_of_heq L2)
    · have mx : x ∈ J₃ := (m₃ x).2 h3
      refine Eq.trans ?_ (enlΦ_out φ u (Ψ (a, b)) x h3).symm
      by_cases h2 : x ∈ S'
      · obtain ⟨c, hc⟩ : ∃ c, r c = x := by
          obtain ⟨c, hc⟩ := φ₂.idx.surjective ⟨x, h2⟩
          exact ⟨c, congrArg Subtype.val hc⟩
        subst hc
        have hcS : c ∉ S := fun h => h3 ((hS _).2 ⟨c, h, rfl⟩)
        have mc : c ∈ J₁ := (m₁ c).2 hcS
        have mK : r c ∈ J₁.image r := Finset.mem_image_of_mem _ mc
        have L1 := enlΦ_in φ₂ (enlΦ φ₁ (u, a)) b c (r c) rfl
        have L2 : enlΦ φ₁ (u, a) ⟨c, Finset.mem_univ _⟩ = a ⟨c, mc⟩ := enlΦ_out φ₁ u a c hcS
        have R1 : Ψ (a, b) ⟨r c, mx⟩ = obsEq ψ a ⟨r c, mK⟩ :=
          joinEq_left T.lab (hU := hU) (hd := hd) (obsEq ψ a, b) ⟨r c, mx⟩ mK
        have R2 : HEq (obsEq ψ a ⟨r c, mK⟩) (a ⟨c, mc⟩) := by
          have e₀ : (⟨r c, mK⟩ : ↥(J₁.image r)) = ψ.idx ⟨c, mc⟩ := by
            apply Subtype.ext
            exact (hi ⟨c, mc⟩).symm
          have h1 : HEq (obsEq ψ a ⟨r c, mK⟩) (obsEq ψ a (ψ.idx ⟨c, mc⟩)) := by
            rw [e₀]
          refine h1.trans ?_
          rw [obsEq_apply]
          exact hψ _ _
        refine eq_of_heq (L1.trans (HEq.trans ((hobs₂ c _).trans (heq_of_eq L2)) ?_))
        exact R2.symm.trans (heq_of_eq R1.symm)
      · have mxK : x ∉ J₁.image r := fun h => by
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 h
          exact h2 (φ₂.idx c).2
        have mx2 : x ∈ J₂ := (m₂ x).2 h2
        refine (enlΦ_out φ₂ (enlΦ φ₁ (u, a)) b x h2).trans ?_
        exact (joinEq_right T.lab (hU := hU) (hd := hd) (obsEq ψ a, b) ⟨x, mx⟩ mxK mx2).symm
  refine enlMap_comp R φ₁ φ₂ φ _ _ _ hI Ψ
    (fun ed => top_join R Q.lab T.lab s t J₁ J₂ (J₁.image r) J₃ ψ hcyc hU hd ed) hΦ
    (fun I J ee ee' y a b => ?_) I J ee ee' m y
  refine triple_heq T (hI J) (hΦ y.val.1 a b) ?_ ?_
  · funext x
    show Adjoin.times S' (fun c => Adjoin.times S (fun b' => y.val.2.1 (φ₁.idx.symm b'))
        (φ₂.idx.symm c)) x = Adjoin.times S'' (fun b' => y.val.2.1 (φ.idx.symm b')) x
    by_cases h3 : x ∈ S''
    · obtain ⟨a₀, ha₀⟩ := φ.idx.surjective ⟨x, h3⟩
      have hx0 : (φ₂.idx (φ₁.idx a₀).val).val = x := by
        rw [← hidx]
        exact congrArg Subtype.val ha₀
      have h2 : x ∈ S' := hx0 ▸ (φ₂.idx _).2
      rw [Adjoin.times_in _ _ h2, Adjoin.times_in _ _ h3]
      have e₂ : φ₂.idx.symm ⟨x, h2⟩ = (φ₁.idx a₀).val :=
        (Equiv.symm_apply_eq _).2 (Subtype.ext hx0.symm)
      have e₃ : φ.idx.symm ⟨x, h3⟩ = a₀ := (Equiv.symm_apply_eq _).2 ha₀.symm
      rw [e₂, e₃, Adjoin.times_in _ _ (φ₁.idx a₀).2]
      exact congrArg y.val.2.1 (φ₁.idx.symm_apply_apply a₀)
    · rw [Adjoin.times_out S'' _ h3]
      by_cases h2 : x ∈ S'
      · rw [Adjoin.times_in _ _ h2]
        refine Adjoin.times_out S _ fun h => h3 ((hS x).2 ⟨_, h, ?_⟩)
        exact congrArg Subtype.val (φ₂.idx.apply_symm_apply ⟨x, h2⟩)
      · exact Adjoin.times_out S' _ h2
  · exact (hchart J _ (φ.mem_intervalEmb J) _ (φ₁.mem_intervalEmb J) _
      (φ₂.mem_intervalEmb _) y.val.2.2).symm

end Comp

/-! ### The face and restriction identifications -/

section Flow

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R)

theorem restrMap_obs_heq (t : FlowTriple P) {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u)
    (a : cornerIndex D A.index t u) (v : (closedA data t (hs.trans h)).lab.E a) :
    HEq ((restrMap data t hs h).obs a v) v :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso ((data.ident.restr_isRestriction t u' u h).2.1 a).symm))).2.1 v

theorem faceRestrMap_obs_heq {T X : FlowTriple P} (d : FaceDatum T X) {s u : D.X.Strata X}
    (h : s ≤ u) (a : cornerIndex D A.index X u) (v : (closedA data X h).lab.E a) :
    HEq ((faceRestrMap data d h).obs a v) v :=
  (Classical.choose_spec (Classical.choose_spec
    (indexLabel_iso ((data.ident.face_isRestriction d u).2.1 a).symm))).2.1 v

theorem restrMap_chart_heq (t : FlowTriple P) {s u' u : D.X.Strata t} (hs : s ≤ u') (h : u' ≤ u)
    (I : Finset (cornerIndex D A.index t u)) (K)
    (hIK : ∀ a, a ∈ I ↔ (restrMap data t hs h).idx a ∈ K)
    (x : (closedA data t (hs.trans h)).charts.space I)
    (hx : (A.atlas t u).chartLevel I x.val ≤ ⟨u', h⟩) :
    HEq ((restrMap data t hs h).chart I K hIK x).val
      (data.ident.restr t u' u h I ⟨x.val, hx⟩) :=
  spaceCast_heq _ _ _

theorem faceRestrMap_chart_heq {T X : FlowTriple P} (d : FaceDatum T X) {s u : D.X.Strata X}
    (h : s ≤ u) (I : Finset (cornerIndex D A.index X u)) (K)
    (hIK : ∀ a, a ∈ I ↔ (faceRestrMap data d h).idx a ∈ K)
    (x : (closedA data X h).charts.space I) :
    HEq ((faceRestrMap data d h).chart I K hIK x).val (data.ident.face d u I x.val) :=
  spaceCast_heq _ _ _

theorem spaceCast_val (t : FlowTriple P) {s u : D.X.Strata t} (h : s ≤ u)
    {K K' : Finset (cornerIndex D A.index t u)} (e : K = K')
    (z : (closedA data t h).charts.space K) :
    HEq (spaceCast (closedA data t h).charts e z).val z.val := by
  subst e
  rfl

theorem face_congr {T X : FlowTriple P} (d : FaceDatum T X) (u : D.X.Strata X)
    {K K' : Finset (cornerIndex D A.index X u)} (hK : K = K')
    (a : (A.atlas X u).atlas.charts.space K) (b : (A.atlas X u).atlas.charts.space K')
    (hab : HEq a b) : HEq (data.ident.face d u K a) (data.ident.face d u K' b) := by
  subst hK
  obtain rfl := eq_of_heq hab
  rfl

theorem seed_heq {t₁ t₂ : FlowTriple P} (e : t₁ = t₂) (a₁ : A.index t₁) (a₂ : A.index t₂)
    (h : HEq a₁ a₂) : HEq (data.seed t₁ a₁).val (data.seed t₂ a₂).val := by
  subst e
  obtain rfl := eq_of_heq h
  rfl

theorem level_le_iff (t : FlowTriple P) (u : D.X.Strata t) (y : CornerSpace D t u)
    (w : CornerStrata D t u) :
    (A.atlas t u).baseStrata.level y ≤ w ↔ (D.stratification t).level y.val ≤ w.val := by
  rw [A.baseStrata_eq]
  rfl

variable {T X : FlowTriple P} (d : FaceDatum T X) {s u' u : D.X.Strata X} (hs : s ≤ u')
  (h : u' ≤ u)

theorem face_valid :
    GA.RestrictionValid (closedA data T (faceStratum_mono D.X d hs))
      (Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h)) := by
  refine GA.restrictionValid_of_isSubatlas _ fun x => ?_
  set ψ := restrMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h) with hψ
  have hlevel : (A.atlas T (faceStratum D.X d u)).baseStrata.level
      (⟨x.val.val, le_trans x.val.2 (faceStratum_mono D.X d h)⟩ :
        CornerSpace D T (faceStratum D.X d u)) ≤
      ⟨faceStratum D.X d s,
        (faceStratum_mono D.X d hs).trans (faceStratum_mono D.X d h)⟩ :=
    (level_le_iff T (faceStratum D.X d u) _ _).2
      ((level_le_iff T (faceStratum D.X d u') x.val
        ⟨faceStratum D.X d s, faceStratum_mono D.X d hs⟩).1 x.2)
  let x₁ : ↥(closedStratum (A.atlas T (faceStratum D.X d u)).baseStrata
      ⟨faceStratum D.X d s,
        (faceStratum_mono D.X d hs).trans (faceStratum_mono D.X d h)⟩) :=
    ⟨⟨x.val.val, le_trans x.val.2 (faceStratum_mono D.X d h)⟩, hlevel⟩
  obtain ⟨J, hJS, y, hy, hfoot⟩ := GA.isSubatlas_of_restrictionValid _
    (data.faceValid d s u (hs.trans h)) x₁
  have h0 : ∀ a : cornerIndex D A.index T (faceStratum D.X d u),
      a ∈ (∅ : Finset (cornerIndex D A.index T (faceStratum D.X d u))) ↔
        ψ.idx a ∈ (∅ : Finset ↥(Set.range (restrIdx A.index (faceStratum_mono D.X d h)))) :=
    fun a => by simp
  set I' := GA.upSet (Set.range (restrIdx A.index (faceStratum_mono D.X d h)))
    (J.map ψ.idx.toEmbedding) with hI'
  set y' := ψ.chart J (J.map ψ.idx.toEmbedding) (ψ.mem_image J) y with hy'
  refine ⟨I', ?_, y', ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := (mem_upSet_map _ _ _).1 hb
    obtain ⟨c, rfl⟩ := hJS ha
    exact ⟨c, rfl⟩
  · exact ψ.chart_reg _ _ (ψ.mem_image J) y hy
  · have f₁ := ψ.chart_foot ∅ ∅ h0 J _ (ψ.mem_image J) y
      ((closedA data T ((faceStratum_mono D.X d hs).trans (faceStratum_mono D.X d h))).base x₁)
      hfoot
    have f₂ := (GA.foot_restrict_iff
      (closedA data T (faceStratum_mono D.X d hs)).transitions _ _ _ _).1 f₁
    have hbase : HEq (ψ.chart ∅ ∅ h0 ((closedA data T
          ((faceStratum_mono D.X d hs).trans (faceStratum_mono D.X d h))).base x₁)).val
        ((A.atlas T (faceStratum D.X d u')).atlas.base x.val) := by
      have hx' : (A.atlas T (faceStratum D.X d u)).baseStrata.level x₁.val ≤
          ⟨faceStratum D.X d u', faceStratum_mono D.X d h⟩ :=
        (level_le_iff T (faceStratum D.X d u) _ _).2 x.val.2
      have hbase' := (data.ident.restr_isRestriction T (faceStratum D.X d u')
        (faceStratum D.X d u) (faceStratum_mono D.X d h)).2.2.2.2.2.2.2.2.2.2
        ⟨x₁.val, hx'⟩ x.val rfl
      refine (restrMap_chart_heq R data T (faceStratum_mono D.X d hs)
        (faceStratum_mono D.X d h) ∅ ∅ h0 _ ?_).trans hbase'
      exact ((A.atlas T (faceStratum D.X d u)).agree.2.1 x₁.val).symm ▸ hx'
    have key : ∀ (I₀ : Finset (cornerIndex D A.index T (faceStratum D.X d u'))), I₀ = ∅ →
        ∀ b : (closedA data T (faceStratum_mono D.X d hs)).charts.space I₀,
        HEq b.val ((A.atlas T (faceStratum D.X d u')).atlas.base x.val) →
        GA.Foot (closedA data T (faceStratum_mono D.X d hs)).transitions I₀ I' y' b →
        GA.Foot (closedA data T (faceStratum_mono D.X d hs)).transitions ∅ I' y'
          ((closedA data T (faceStratum_mono D.X d hs)).base x) := by
      rintro I₀ rfl b hb hf
      have e : b = (closedA data T (faceStratum_mono D.X d hs)).base x :=
        Subtype.ext (eq_of_heq hb)
      rw [← e]
      exact hf
    exact key _ rfl _ hbase f₂

theorem face_hS :
    ∀ x, x ∈ Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h) ↔
      ∃ b ∈ Set.range (restrIdx A.index h), ((faceRestrMap data d hs).idx b).val = x := by
  intro x
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨restrIdx A.index h c, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨b, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩

end Flow

/-- The two composites of a face map with an enlargement are the enlargement along the composite
identification. -/
theorem faceExtendCompositeBundle :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
      {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
      (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
      {s u' u : D.X.Strata X} (hs : s ≤ u') (h : u' ≤ u),
      AugmentedCoherence.FaceExtendCompositeBundle data d hs h := by
  intro Z P D A _ R _ data T X d s u' u hs h
  have hS := face_hS R data d hs h
  have g_c := face_valid R data d hs h
  refine ⟨g_c, compMap (g'' := g_c) (restrMap data X hs h) (faceRestrMap data d hs) hS,
    fun _ => rfl, ?_, ?_⟩
  · intro I J ee eeL m y
    refine enlMap_pair R (restrMap data X hs h) (faceRestrMap data d hs) hS _
      (fun _ => rfl) (fun _ _ => HEq.rfl) (fun I K hIK K₁ h₁ L h₂ x => ?_)
      (data.seedAt X u') (data.seedAt T (faceStratum D.X d u'))
      (fun b => (data.ident.face_isRestriction d u').2.1 b)
      (fun b v => faceRestrMap_obs_heq R data d hs b v)
      (fun b => ?_) I J ee eeL m y
    · exact compMap_chart_heq _ _ hS I K hIK K₁ h₁ L h₂ x
    · exact (data.seedAt_heq T (faceStratum D.X d u') _).trans
        ((seed_heq R data (b.1.1.triple_ofFace d) _ _ (cast_heq _ _)).trans
          (data.seedAt_heq X u' b).symm)
  · intro I J ee eeR m y
    have hSB : ∀ x, x ∈ Set.range (faceExtendCompositeIdx (D := D) (A := A) d hs h) ↔
        ∃ b ∈ Set.range (faceIdx A.index d u),
          ((restrMap data T (faceStratum_mono D.X d hs)
            (faceStratum_mono D.X d h)).idx b).val = x := by
      intro x
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨faceIdx A.index d u c, ⟨c, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, rfl⟩
    refine enlMap_pair R (faceRestrMap data d (hs.trans h))
      (restrMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h)) hSB _
      (fun _ => rfl) (fun a v => ?_) (fun I K hIK K₁ h₁ L h₂ x => ?_)
      (data.seedAt T (faceStratum D.X d u)) (data.seedAt T (faceStratum D.X d u'))
      (fun b => (data.ident.restr_isRestriction T _ _ (faceStratum_mono D.X d h)).2.1 b)
      (fun b v => restrMap_obs_heq R data T _ _ b v)
      (fun b => (data.seedAt_heq T (faceStratum D.X d u') _).trans
        (data.seedAt_heq T (faceStratum D.X d u) b).symm) I J ee eeR m y
    · exact ((faceRestrMap_obs_heq R data d hs _ _).trans
        (restrMap_obs_heq R data X hs h a v)).trans
          (((restrMap_obs_heq R data T _ _ _ _).trans
            (faceRestrMap_obs_heq R data d (hs.trans h) a v))).symm
    · refine closed_heq R data T (faceStratum_mono D.X d hs)
        (upSet_pair (faceRestrMap data d (hs.trans h))
          (restrMap data T (faceStratum_mono D.X d hs) (faceStratum_mono D.X d h))
          (compMap (g'' := g_c) (restrMap data X hs h) (faceRestrMap data d hs) hS)
          (fun _ => rfl) I K hIK K₁ h₁ L h₂) _ _ ?_
      have hx₁ : (A.atlas X u).chartLevel I x.val ≤ ⟨u', h⟩ :=
        le_trans x.property (show (⟨s, hs.trans h⟩ : {v // v ≤ u}) ≤ ⟨u', h⟩ from hs)
      have hz : (A.atlas T (faceStratum D.X d u)).chartLevel _
          (data.ident.face d u I x.val) ≤
          ⟨faceStratum D.X d u', faceStratum_mono D.X d h⟩ := by
        show ((A.atlas T (faceStratum D.X d u)).chartLevel _
          (data.ident.face d u I x.val)).1 ≤ faceStratum D.X d u'
        rw [data.ident.face_level d u]
        exact faceStratum_mono D.X d hx₁
      have hw : (A.atlas T (faceStratum D.X d u)).chartLevel _
          ((faceRestrMap data d (hs.trans h)).chart I K₁ h₁ x).val ≤
          ⟨faceStratum D.X d u', faceStratum_mono D.X d h⟩ :=
        le_trans ((faceRestrMap data d (hs.trans h)).chart I K₁ h₁ x).property
          (show (⟨faceStratum D.X d s, _⟩ :
              {v // v ≤ faceStratum D.X d u}) ≤ ⟨faceStratum D.X d u', _⟩ from
            faceStratum_mono D.X d hs)
      refine (spaceCast_val R data T _ _ _).trans ?_
      refine (faceRestrMap_chart_heq R data d hs _ _
        ((faceRestrMap data d hs).mem_image _) _).trans ?_
      refine (face_congr R data d u' (enlI_restr R data X hs h I) _ _
        (restrMap_chart_heq R data X hs h I _ ((restrMap data X hs h).mem_image I) x hx₁)).trans
        ?_
      refine (data.ident.face_restr d u' u h I x.val hx₁ hz).trans ?_
      refine HEq.trans (restr_congr R data T (faceStratum_mono D.X d h)
        (upSet_eq_image (faceRestrMap data d (hs.trans h)) (faceIdx A.index d u)
          (fun _ => rfl) I K₁ h₁).symm _ _
        (faceRestrMap_chart_heq R data d (hs.trans h) I K₁ h₁ x).symm hz hw) ?_
      exact (restrMap_chart_heq R data T (faceStratum_mono D.X d hs)
        (faceStratum_mono D.X d h) _ L h₂ _ hw).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence.FaceExtendGeom
end
