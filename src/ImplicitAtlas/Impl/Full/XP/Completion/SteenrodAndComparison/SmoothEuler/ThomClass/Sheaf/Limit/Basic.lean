import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.RefinementIndependence

/-! Pardon §5.3: basic properties of the relative Čech direct limit over pair covers.  Every class
is represented by a cocycle of one pair cover, two refinement maps differ by a relative
coboundary, and a class vanishes exactly when some refinement is a relative coboundary. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Classical DirectSum

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismAlternating
open ImplicitAtlas.Full.HA.FiniteFiberRefinement.RefinementIndependence

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {F : HA.OpenModule R X}
  {A : Opens X} {U V W : PairCover X A} {p : ℕ}

/-- The identity map of a pair cover. -/
def refl (V : PairCover X A) : PairCoverMap (ContinuousMap.id X) V V :=
  ⟨fun a => a, fun _ _ h => h, fun _ h => h⟩

/-- Composition of refinement maps of pair covers. -/
def comp (m : PairCoverMap (ContinuousMap.id X) U V) (n : PairCoverMap (ContinuousMap.id X) V W) :
    PairCoverMap (ContinuousMap.id X) U W :=
  ⟨fun b => m.toFun (n.toFun b), fun b _ h => m.le _ (n.le b h),
    fun b h => m.maps_sub _ (n.maps_sub b h)⟩

theorem pull_comp (m : PairCoverMap (ContinuousMap.id X) U V)
    (n : PairCoverMap (ContinuousMap.id X) V W) (z : HA.CechCochains F U.cover p) :
    (comp m n).pull (idCoeff F) p z = n.pull (idCoeff F) p (m.pull (idCoeff F) p z) := by
  funext t
  exact (F.res_res_apply _ _ _).symm

/-- The common refinement by pairwise intersections. -/
def meet (V W : PairCover X A) : PairCover X A where
  cover :=
    { ι := V.cover.ι × W.cover.ι
      set := fun a => V.cover.set a.1 ⊓ W.cover.set a.2
      covers := fun x => by
        obtain ⟨a, ha⟩ := V.cover.covers x
        obtain ⟨b, hb⟩ := W.cover.covers x
        exact ⟨(a, b), ha, hb⟩ }
  sub := {a | a.1 ∈ V.sub ∧ a.2 ∈ W.sub}
  sub_le := fun a ha _ hx => V.sub_le a.1 ha.1 hx.1
  sub_covers := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := V.sub_covers x hx
    obtain ⟨b, hb, hxb⟩ := W.sub_covers x hx
    exact ⟨(a, b), ⟨ha, hb⟩, hxa, hxb⟩

def fst (V W : PairCover X A) : PairCoverMap (ContinuousMap.id X) V (meet V W) :=
  ⟨fun a => a.1, fun _ _ h => h.1, fun _ h => h.1⟩

def snd (V W : PairCover X A) : PairCoverMap (ContinuousMap.id X) W (meet V W) :=
  ⟨fun a => a.2, fun _ _ h => h.2, fun _ h => h.2⟩

/-- A pair cover with the two members `X` and `A`. -/
def basic (A : Opens X) : PairCover X A where
  cover :=
    { ι := Bool
      set := fun b => cond b A ⊤
      covers := fun x => ⟨false, trivial⟩ }
  sub := {true}
  sub_le := fun b hb => by
    obtain rfl : b = true := hb
    exact le_rfl
  sub_covers := fun x hx => ⟨true, rfl, hx⟩

/-- The prism operator of two maps of pair covers preserves relative vanishing. -/
theorem prism_vanishing [LinearOrder W.cover.ι] (f g : HA.CoverRefinement V.cover W.cover)
    (hf : ∀ b ∈ W.sub, f.toFun b ∈ V.sub) (hg : ∀ b ∈ W.sub, g.toFun b ∈ V.sub) (q : ℕ)
    (z : HA.CechCochains F V.cover (q + 1))
    (hz : z ∈ relVanishing F V.cover V.sub (q + 1)) :
    prismGeneral F f g q z ∈ relVanishing F W.cover W.sub q := by
  intro s hs
  rw [prismGeneral_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs
  swap
  · rfl
  unfold prismOnePoint
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  swap
  · rfl
  refine (congrArg _ ?_).trans (smul_zero _)
  have hF : ∀ b ∈ W.sub, (stepF f g (s k)).toFun b ∈ V.sub := fun b hb => by
    rcases stepF_mem f g (s k) b with e | e
    · rw [e]; exact hf b hb
    · rw [e]; exact hg b hb
  have hG : ∀ b ∈ W.sub, (stepG f g (s k)).toFun b ∈ V.sub := fun b hb => by
    by_cases h : b = s k
    · rw [h, stepG_toFun_self]
      exact hg _ (h ▸ hb)
    · rw [stepG_toFun_off f g (s k) b h]
      exact hF b hb
  have hsub : ∀ i, Fin.insertNth (α := fun _ => V.cover.ι) j.succ
      ((stepG f g (s k)).toFun (s j)) ((stepF f g (s k)).toFun ∘ s) i ∈ V.sub := by
    intro i
    refine Fin.succAboveCases (α := fun i => Fin.insertNth (α := fun _ => V.cover.ι) j.succ
      ((stepG f g (s k)).toFun (s j)) ((stepF f g (s k)).toFun ∘ s) i ∈ V.sub) j.succ ?_
      (fun r => ?_) i
    · simp only [Fin.insertNth_apply_same]
      exact hG _ (hs j)
    · simp only [Fin.insertNth_apply_succAbove, Function.comp_apply]
      exact hF _ (hs r)
  change (F.res (HA.cechPatch V.cover (Fin.insertNth (α := fun _ => V.cover.ι) j.succ
      ((stepG f g (s k)).toFun (s j)) ((stepF f g (s k)).toFun ∘ s)))
      (HA.cechPatch W.cover s) _).hom (z _) = 0
  rw [hz _ hsub, map_zero]

/-- Two maps of pair covers induce the same class: their pullbacks of a relative cocycle differ by
a relative coboundary. -/
theorem pull_sub_pull_mem (m m' : PairCoverMap (ContinuousMap.id X) V W)
    (z : HA.CechCochains F V.cover p) (hz : z ∈ relCocycles F V p) :
    m.pull (idCoeff F) p z - m'.pull (idCoeff F) p z ∈ relCoboundaries F W p := by
  obtain ⟨⟨halt, hd⟩, hvan⟩ := hz
  cases p with
  | zero =>
    refine (Submodule.mem_bot R).2 (sub_eq_zero.2 ?_)
    funext t
    have hd' : HA.cechD F V.cover 0 z = 0 := hd
    let u : Fin 2 → V.cover.ι := ![m.toFun (t 0), m'.toFun (t 0)]
    have hW : HA.cechPatch W.cover t ≤ HA.cechPatch V.cover u := by
      intro x hx i
      have h0 : x ∈ W.cover.set (t 0) := hx 0
      fin_cases i
      · exact m.le _ h0
      · exact m'.le _ h0
    have key := congrArg (fun c => (F.res _ (HA.cechPatch W.cover t) hW).hom (c u)) hd'
    have hdu : HA.cechD F V.cover 0 z u = ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
        (F.res (HA.cechPatch V.cover (u ∘ i.succAbove)) (HA.cechPatch V.cover u)
          (HA.cechPatch_le_comp V.cover u i.succAbove)).hom (z (u ∘ i.succAbove)) := rfl
    simp only [hdu, Fin.sum_univ_two, map_add, map_zsmul, Fin.val_zero, Fin.val_one, pow_zero,
      pow_one, one_smul, neg_smul, Pi.zero_apply, map_zero, map_neg] at key
    rw [add_neg_eq_zero] at key
    have hres : ∀ (e : Fin 1 → V.cover.ι) (i : Fin 2) (h : u ∘ i.succAbove = e)
        (hle : HA.cechPatch W.cover t ≤ HA.cechPatch V.cover e),
        (F.res _ (HA.cechPatch W.cover t) hW).hom
          ((F.res _ (HA.cechPatch V.cover u)
            (HA.cechPatch_le_comp V.cover u i.succAbove)).hom (z (u ∘ i.succAbove))) =
          (F.res _ (HA.cechPatch W.cover t) hle).hom (z e) := by
      rintro e i rfl hle
      exact F.res_res_apply _ _ _
    have h0 : u ∘ (0 : Fin 2).succAbove = m'.toFun ∘ t := by
      funext i
      fin_cases i
      rfl
    have h1 : u ∘ (1 : Fin 2).succAbove = m.toFun ∘ t := by
      funext i
      fin_cases i
      rfl
    have l0 : HA.cechPatch W.cover t ≤ HA.cechPatch V.cover (m'.toFun ∘ t) :=
      fun x hx i => m'.le _ (hx i)
    have l1 : HA.cechPatch W.cover t ≤ HA.cechPatch V.cover (m.toFun ∘ t) :=
      fun x hx i => m.le _ (hx i)
    rw [hres _ 0 h0 l0, hres _ 1 h1 l1] at key
    exact key.symm
  | succ q =>
    letI : LinearOrder W.cover.ι := linearOrderOfSTO WellOrderingRel
    let f : HA.CoverRefinement V.cover W.cover := ⟨m'.toFun, fun b _ h => m'.le b h⟩
    let g : HA.CoverRefinement V.cover W.cover := ⟨m.toFun, fun b _ h => m.le b h⟩
    refine ⟨prismGeneral F f g q z, ⟨prismGeneral_alt F f g q z halt,
      prism_vanishing f g m'.maps_sub m.maps_sub q z hvan⟩, ?_⟩
    exact prismGeneral_d F f g q z ⟨halt, hd⟩

/-- Sum of the pullbacks to `W` of the components indexed by `S`. -/
def total (S : Finset (PairCover X A))
    (m : ∀ U ∈ S, PairCoverMap (ContinuousMap.id X) U W) :
    RelAmbient F A p →ₗ[R] HA.CechCochains F W.cover p :=
  DirectSum.toModule R (PairCover X A) (HA.CechCochains F W.cover p)
    (fun U => if h : U ∈ S then (m U h).pull (idCoeff F) p else 0)

theorem total_relIn (S : Finset (PairCover X A))
    (m : ∀ U ∈ S, PairCoverMap (ContinuousMap.id X) U W) (U : PairCover X A) (h : U ∈ S)
    (c : HA.CechCochains F U.cover p) :
    total S m (relIn F A p U c) = (m U h).pull (idCoeff F) p c := by
  refine (DirectSum.toModule_lof R (M := fun U : PairCover X A => HA.CechCochains F U.cover p)
    U c).trans ?_
  rw [dif_pos h]

/-- The sum of the components indexed by `S`. -/
def supp (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) (S : Finset (PairCover X A)) :
    Submodule R (RelAmbient F A p) :=
  ⨆ U ∈ S, LinearMap.range (relIn F A p U)

theorem relIn_mem_supp {S : Finset (PairCover X A)} (h : U ∈ S)
    (c : HA.CechCochains F U.cover p) : relIn F A p U c ∈ supp F A p S :=
  Submodule.mem_iSup_of_mem U (Submodule.mem_iSup_of_mem h ⟨c, rfl⟩)

theorem supp_mono {S T : Finset (PairCover X A)} (h : S ⊆ T) : supp F A p S ≤ supp F A p T :=
  iSup₂_le fun U hU => le_iSup₂ (f := fun U (_ : U ∈ T) => LinearMap.range (relIn F A p U)) U (h hU)

theorem total_of_subset {S T : Finset (PairCover X A)} (h : S ⊆ T)
    (m : ∀ U ∈ T, PairCoverMap (ContinuousMap.id X) U W) {y : RelAmbient F A p}
    (hy : y ∈ supp F A p S) : total T m y = total S (fun U hU => m U (h hU)) y := by
  have key : supp F A p S ≤ LinearMap.ker (total T m - total S (fun U hU => m U (h hU))) := by
    refine iSup₂_le fun U hU => ?_
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, total_relIn T m U (h hU),
      total_relIn S _ U hU, sub_self]
  exact sub_eq_zero.1 (LinearMap.mem_ker.1 (key hy))

/-- `y` becomes a relative coboundary on every sufficiently fine pair cover. -/
def Bounds (y : RelAmbient F A p) : Prop :=
  ∃ (W₀ : PairCover X A) (S : Finset (PairCover X A)), y ∈ supp F A p S ∧
    (∀ U ∈ S, Nonempty (PairCoverMap (ContinuousMap.id X) U W₀)) ∧
    ∀ (W : PairCover X A) (_ : PairCoverMap (ContinuousMap.id X) W₀ W)
      (m : ∀ U ∈ S, PairCoverMap (ContinuousMap.id X) U W),
      total S m y ∈ relCoboundaries F W p

/-- The elements which become coboundaries form a submodule. -/
def bounds (F : HA.OpenModule R X) (A : Opens X) (p : ℕ) : Submodule R (RelAmbient F A p) where
  carrier := {y | Bounds y}
  zero_mem' := by
    refine ⟨basic A, ∅, zero_mem _, fun U hU => absurd hU (Finset.not_mem_empty U),
      fun W _ m => ?_⟩
    rw [map_zero]
    exact zero_mem _
  add_mem' := by
    rintro y₁ y₂ ⟨W₁, S₁, h₁, n₁, b₁⟩ ⟨W₂, S₂, h₂, n₂, b₂⟩
    refine ⟨meet W₁ W₂, S₁ ∪ S₂, add_mem (supp_mono Finset.subset_union_left h₁)
      (supp_mono Finset.subset_union_right h₂), fun U hU => ?_, fun W n m => ?_⟩
    · rcases Finset.mem_union.1 hU with h | h
      · obtain ⟨k⟩ := n₁ U h
        exact ⟨comp k (fst W₁ W₂)⟩
      · obtain ⟨k⟩ := n₂ U h
        exact ⟨comp k (snd W₁ W₂)⟩
    · rw [map_add, total_of_subset Finset.subset_union_left m h₁,
        total_of_subset Finset.subset_union_right m h₂]
      exact add_mem (b₁ W (comp (fst W₁ W₂) n) _) (b₂ W (comp (snd W₁ W₂) n) _)
  smul_mem' := by
    rintro r y ⟨W₀, S, h, n, b⟩
    refine ⟨W₀, S, Submodule.smul_mem _ r h, n, fun W k m => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ r (b W k m)

theorem relB_le_bounds : relB F A p ≤ bounds F A p := by
  refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨V, {V}, relIn_mem_supp (Finset.mem_singleton_self V) c, fun U hU => ?_,
      fun W _ m => ?_⟩
    · obtain rfl := Finset.mem_singleton.1 hU
      exact ⟨refl U⟩
    · rw [total_relIn {V} m V (Finset.mem_singleton_self V)]
      exact PairCoverMap.pull_coboundaries _ _ p c hc
  · rintro _ ⟨V, W', m', z, hz, rfl⟩
    have hV : V ∈ ({V, W'} : Finset (PairCover X A)) := Finset.mem_insert_self _ _
    have hW' : W' ∈ ({V, W'} : Finset (PairCover X A)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    refine ⟨W', {V, W'}, sub_mem (relIn_mem_supp hW' _) (relIn_mem_supp hV _), fun U hU => ?_,
      fun W _ m => ?_⟩
    · rcases Finset.mem_insert.1 hU with h | h
      · subst h
        exact ⟨m'⟩
      · obtain rfl := Finset.mem_singleton.1 h
        exact ⟨refl U⟩
    · rw [map_sub, total_relIn _ m W' hW', total_relIn _ m V hV, ← pull_comp]
      exact pull_sub_pull_mem _ _ z hz

theorem exists_representative (x : RelCechH F A p) :
    ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p),
      relClass F A p V c hc = x := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have key : ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p),
      c ∈ relCocycles F V p ∧ y - relIn F A p V c ∈ relB F A p := by
    refine Submodule.iSup_induction (fun V => Submodule.map (relIn F A p V) (relCocycles F V p))
      (C := fun y => ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p),
        c ∈ relCocycles F V p ∧ y - relIn F A p V c ∈ relB F A p) hy ?_ ?_ ?_
    · rintro V _ ⟨c, hc, rfl⟩
      exact ⟨V, c, hc, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨basic A, 0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
    · rintro y₁ y₂ ⟨V₁, c₁, hc₁, h₁⟩ ⟨V₂, c₂, hc₂, h₂⟩
      have ref : ∀ (V : PairCover X A) (m : PairCoverMap (ContinuousMap.id X) V (meet V₁ V₂))
          (c : HA.CechCochains F V.cover p), c ∈ relCocycles F V p →
          relIn F A p (meet V₁ V₂) (m.pull (idCoeff F) p c) - relIn F A p V c ∈ relB F A p :=
        fun V m c hc => Submodule.mem_sup_right
          (Submodule.subset_span ⟨V, meet V₁ V₂, m, c, hc, rfl⟩)
      refine ⟨meet V₁ V₂, (fst V₁ V₂).pull (idCoeff F) p c₁ + (snd V₁ V₂).pull (idCoeff F) p c₂,
        add_mem (PairCoverMap.pull_cocycles _ _ p c₁ hc₁)
          (PairCoverMap.pull_cocycles _ _ p c₂ hc₂), ?_⟩
      have h := sub_mem (sub_mem (add_mem h₁ h₂) (ref V₁ (fst V₁ V₂) c₁ hc₁))
        (ref V₂ (snd V₁ V₂) c₂ hc₂)
      rw [map_add]
      convert h using 1
      abel
  obtain ⟨V, c, hc, h⟩ := key
  refine ⟨V, c, hc, (Submodule.Quotient.eq _).2 ?_⟩
  have h' := neg_mem h
  rw [neg_sub] at h'
  exact h'

theorem relClass_eq_zero_iff (V : PairCover X A) (c : HA.CechCochains F V.cover p)
    (hc : c ∈ relCocycles F V p) :
    relClass F A p V c hc = 0 ↔ ∃ (W : PairCover X A)
      (m : PairCoverMap (ContinuousMap.id X) V W),
      m.pull (idCoeff F) p c ∈ relCoboundaries F W p := by
  unfold relClass
  rw [Submodule.Quotient.mk_eq_zero]
  change relIn F A p V c ∈ relB F A p ↔ _
  constructor
  · intro h
    obtain ⟨W₀, S, hS, hn, hb⟩ := relB_le_bounds h
    have hne : ∀ U ∈ insert V S,
        Nonempty (PairCoverMap (ContinuousMap.id X) U (meet W₀ V)) := by
      intro U hU
      rcases Finset.mem_insert.1 hU with rfl | hU
      · exact ⟨snd W₀ U⟩
      · obtain ⟨k⟩ := hn U hU
        exact ⟨comp k (fst W₀ V)⟩
    let m : ∀ U ∈ insert V S, PairCoverMap (ContinuousMap.id X) U (meet W₀ V) :=
      fun U hU => Classical.choice (hne U hU)
    have hV : V ∈ insert V S := Finset.mem_insert_self _ _
    refine ⟨meet W₀ V, m V hV, ?_⟩
    have h1 := hb (meet W₀ V) (fst W₀ V) (fun U hU => m U (Finset.mem_insert_of_mem hU))
    rwa [← total_of_subset (Finset.subset_insert V S) m hS, total_relIn _ m V hV] at h1
  · rintro ⟨W, m, h⟩
    have h1 : relIn F A p W (m.pull (idCoeff F) p c) ∈ relB F A p :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem W ⟨_, h, rfl⟩)
    have h2 : relIn F A p W (m.pull (idCoeff F) p c) - relIn F A p V c ∈ relB F A p :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨V, W, m, c, hc, rfl⟩)
    have h3 := sub_mem h1 h2
    rwa [sub_sub_cancel] at h3

/-- §5.3: representatives, independence of the refinement map, and the criterion for a class to
vanish in the relative Čech direct limit. -/
theorem proved : ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    (F : HA.OpenModule R X) (A : Opens X) (p : ℕ),
    (∀ x : RelCechH F A p, ∃ (V : PairCover X A) (c : HA.CechCochains F V.cover p)
      (hc : c ∈ relCocycles F V p), relClass F A p V c hc = x) ∧
    (∀ (V W : PairCover X A) (m m' : PairCoverMap (ContinuousMap.id X) V W)
      (z : HA.CechCochains F V.cover p), z ∈ relCocycles F V p →
        m.pull (idCoeff F) p z - m'.pull (idCoeff F) p z ∈ relCoboundaries F W p) ∧
    (∀ (V : PairCover X A) (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p),
      relClass F A p V c hc = 0 ↔ ∃ (W : PairCover X A)
        (m : PairCoverMap (ContinuousMap.id X) V W),
        m.pull (idCoeff F) p c ∈ relCoboundaries F W p) := by
  intro R _ X _ F A p
  exact ⟨exists_representative, fun V W m m' z hz => pull_sub_pull_mem m m' z hz,
    relClass_eq_zero_iff⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit
end
