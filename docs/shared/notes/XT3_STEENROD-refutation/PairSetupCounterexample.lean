import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic

/-!
The third conjunct of `DerivedDualityStatement` asserts `PairSetupExistsStatement p S` for an
arbitrary topological space `X`.  It is false without compactness: on a hedgehog whose apex
carries a hyperfilter condition there is a descent datum on `X`, but none on the closed set of
tips, because its compact subsets are finite and therefore do not see the topology at the apex.
Pardon A.9 assumes `X` compact Hausdorff.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA.PairSetupCounterexample

open ImplicitAtlas.Full
open ImplicitAtlas.Full.DR.DualSheaf
open scoped Classical

/-! ### The space -/

/-- Countably many half-open intervals `(0,1]` glued to one apex. -/
def Fan : Type := Option (ℕ × Set.Ioc (0:ℝ) 1)

def apex : Fan := (none : Option (ℕ × Set.Ioc (0:ℝ) 1))

def pt (d : ℕ) (t : Set.Ioc (0:ℝ) 1) : Fan := (some (d, t) : Option (ℕ × Set.Ioc (0:ℝ) 1))

theorem apex_ne_pt (d t) : apex ≠ pt d t := fun h =>
  Option.some_ne_none (d, t) (Eq.symm h)

theorem pt_inj {d e t s} (h : pt d t = pt e s) : d = e ∧ t = s := by
  have := Option.some.inj h
  exact Prod.mk.inj this

theorem eq_apex_or_pt (x : Fan) : x = apex ∨ ∃ d t, x = pt d t := by
  rcases (x : Option (ℕ × Set.Ioc (0:ℝ) 1)) with _ | ⟨d, t⟩
  exacts [Or.inl rfl, Or.inr ⟨d, t, rfl⟩]

def tip : Set.Ioc (0:ℝ) 1 := ⟨1, one_pos, le_rfl⟩

abbrev hf : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

structure IsOpenFan (U : Set Fan) : Prop where
  ray : ∀ d, IsOpen {t : Set.Ioc (0:ℝ) 1 | pt d t ∈ U}
  near : apex ∈ U → ∀ d, ∃ ε : ℝ, 0 < ε ∧ ∀ t : Set.Ioc (0:ℝ) 1, t.1 < ε → pt d t ∈ U
  full : apex ∈ U → {d | ∀ t, pt d t ∈ U} ∈ hf

instance : TopologicalSpace Fan where
  IsOpen := IsOpenFan
  isOpen_univ := ⟨fun d => by simp, fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩,
    fun _ => by simp⟩
  isOpen_inter U V hU hV := ⟨fun d => (hU.ray d).inter (hV.ray d), fun h d => by
      obtain ⟨a, ha, h1⟩ := hU.near h.1 d
      obtain ⟨b, hb, h2⟩ := hV.near h.2 d
      exact ⟨min a b, lt_min ha hb, fun t ht =>
        ⟨h1 t (ht.trans_le (min_le_left _ _)), h2 t (ht.trans_le (min_le_right _ _))⟩⟩,
    fun h => Filter.mem_of_superset (Filter.inter_mem (hU.full h.1) (hV.full h.2))
      (fun d hd t => ⟨hd.1 t, hd.2 t⟩)⟩
  isOpen_sUnion S hS := ⟨fun d => by
      have e : {t : Set.Ioc (0:ℝ) 1 | pt d t ∈ ⋃₀ S} = ⋃ U ∈ S, {t | pt d t ∈ U} := by
        ext t; simp
      rw [e]
      exact isOpen_biUnion fun U hU => (hS U hU).ray d,
    fun h d => by
      obtain ⟨U, hU, h0⟩ := h
      obtain ⟨ε, hε, h1⟩ := (hS U hU).near h0 d
      exact ⟨ε, hε, fun t ht => ⟨U, hU, h1 t ht⟩⟩,
    fun h => by
      obtain ⟨U, hU, h0⟩ := h
      exact Filter.mem_of_superset ((hS U hU).full h0) fun d hd t => ⟨U, hU, hd t⟩⟩

theorem isOpenFan {U : Set Fan} (h : IsOpen U) : IsOpenFan U := h

/-- A relatively open piece of one ray. -/
def raySet (d : ℕ) (W : Set (Set.Ioc (0:ℝ) 1)) : Set Fan := {x | ∃ t ∈ W, x = pt d t}

theorem mem_raySet {d e W t} : pt e t ∈ raySet d W ↔ e = d ∧ t ∈ W := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨rfl, rfl⟩ := pt_inj h
    exact ⟨rfl, hs⟩
  · rintro ⟨rfl, h⟩
    exact ⟨t, h, rfl⟩

theorem isOpen_raySet (d : ℕ) {W : Set (Set.Ioc (0:ℝ) 1)} (hW : IsOpen W) :
    IsOpen (raySet d W) := by
  have hn : apex ∉ raySet d W := fun ⟨t, _, h⟩ => apex_ne_pt d t h
  refine ⟨fun e => ?_, fun h => absurd h hn, fun h => absurd h hn⟩
  by_cases h : e = d
  · have : {t | pt e t ∈ raySet d W} = W := by
      ext t; simp [mem_raySet, h]
    rw [this]; exact hW
  · have : {t | pt e t ∈ raySet d W} = ∅ := by
      ext t; simp [mem_raySet, h]
    rw [this]; exact isOpen_empty

/-- A neighbourhood of the apex: whole rays for `d ∈ A`, a short piece of the others. -/
def star (A : Set ℕ) (δ : ℕ → ℝ) : Set Fan :=
  {x | x = apex ∨ ∃ d t, x = pt d t ∧ (d ∈ A ∨ t.1 < δ d)}

theorem mem_star_apex (A δ) : apex ∈ star A δ := Or.inl rfl

theorem mem_star_pt {A δ d t} : pt d t ∈ star A δ ↔ d ∈ A ∨ t.1 < δ d := by
  constructor
  · rintro (h | ⟨e, s, h, hs⟩)
    · exact absurd h.symm (apex_ne_pt d t)
    · obtain ⟨rfl, rfl⟩ := pt_inj h
      exact hs
  · intro h
    exact Or.inr ⟨d, t, rfl, h⟩

theorem isOpen_lt (c : ℝ) : IsOpen {t : Set.Ioc (0:ℝ) 1 | t.1 < c} :=
  isOpen_Iio.preimage continuous_subtype_val

theorem isOpen_star {A : Set ℕ} {δ : ℕ → ℝ} (hA : A ∈ hf) (hδ : ∀ d, 0 < δ d) :
    IsOpen (star A δ) := by
  refine ⟨fun d => ?_, fun _ d => ⟨δ d, hδ d, fun t ht => mem_star_pt.mpr (Or.inr ht)⟩,
    fun _ => Filter.mem_of_superset hA fun d hd t => mem_star_pt.mpr (Or.inl hd)⟩
  by_cases h : d ∈ A
  · have : {t | pt d t ∈ star A δ} = Set.univ := by
      ext t; simp [mem_star_pt, h]
    rw [this]; exact isOpen_univ
  · have : {t | pt d t ∈ star A δ} = {t : Set.Ioc (0:ℝ) 1 | t.1 < δ d} := by
      ext t; simp [mem_star_pt, h]
    rw [this]; exact isOpen_lt _

theorem compl_singleton_mem (d : ℕ) : {e : ℕ | e ≠ d} ∈ hf :=
  Filter.compl_mem_hyperfilter_of_finite (Set.finite_singleton d)

theorem sep_apex (d t) : ∃ U V : Set Fan, IsOpen U ∧ IsOpen V ∧ apex ∈ U ∧ pt d t ∈ V ∧
    Disjoint U V := by
  refine ⟨star {e | e ≠ d} (fun _ => t.1 / 2), raySet d {s | t.1 / 2 < s.1},
    isOpen_star (compl_singleton_mem d) (fun _ => half_pos t.2.1),
    isOpen_raySet d (isOpen_Ioi.preimage continuous_subtype_val), mem_star_apex _ _,
    mem_raySet.mpr ⟨rfl, half_lt_self t.2.1⟩, Set.disjoint_left.mpr ?_⟩
  rintro x hx ⟨s, hs, rfl⟩
  rcases mem_star_pt.mp hx with h | h
  · exact h rfl
  · exact lt_asymm h hs

instance : T2Space Fan := by
  constructor
  intro x y hxy
  rcases eq_apex_or_pt x with rfl | ⟨d, t, rfl⟩ <;> rcases eq_apex_or_pt y with rfl | ⟨e, s, rfl⟩
  · exact absurd rfl hxy
  · exact sep_apex e s
  · obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := sep_apex d t
    exact ⟨V, U, hV, hU, h2, h1, h3.symm⟩
  · by_cases h : d = e
    · subst h
      have hts : t ≠ s := fun h => hxy (h ▸ rfl)
      obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := t2_separation hts
      refine ⟨raySet d U, raySet d V, isOpen_raySet d hU, isOpen_raySet d hV,
        mem_raySet.mpr ⟨rfl, h1⟩, mem_raySet.mpr ⟨rfl, h2⟩, Set.disjoint_left.mpr ?_⟩
      rintro x ⟨a, ha, rfl⟩ hx
      exact Set.disjoint_left.mp h3 ha (mem_raySet.mp hx).2
    · refine ⟨raySet d Set.univ, raySet e Set.univ, isOpen_raySet d isOpen_univ,
        isOpen_raySet e isOpen_univ, mem_raySet.mpr ⟨rfl, trivial⟩,
        mem_raySet.mpr ⟨rfl, trivial⟩, Set.disjoint_left.mpr ?_⟩
      rintro x ⟨a, _, rfl⟩ hx
      exact h (mem_raySet.mp hx).1

/-! ### Compact arcs detect local constancy on `Fan` -/

def clip (s : ℝ) (h : 0 < s) : Set.Ioc (0:ℝ) 1 := ⟨min s 1, lt_min h one_pos, min_le_right _ _⟩

def arc (d : ℕ) (s : ℝ) : Fan := if h : 0 < s then pt d (clip s h) else apex

theorem arc_pos {d s} (h : 0 < s) : arc d s = pt d (clip s h) := dif_pos h

theorem arc_nonpos {d s} (h : ¬ 0 < s) : arc d s = apex := dif_neg h

theorem arc_val (d) (t : Set.Ioc (0:ℝ) 1) : arc d t.1 = pt d t := by
  rw [arc_pos t.2.1]
  exact congrArg (pt d) (Subtype.ext (min_eq_left t.2.2))

theorem continuous_arc (d : ℕ) : Continuous (arc d) := by
  rw [continuous_def]
  intro U hU
  have hU' := isOpenFan hU
  rw [isOpen_iff_mem_nhds]
  intro s hs
  by_cases h : 0 < s
  · obtain ⟨O, hO, e⟩ := isOpen_induced_iff.mp (hU'.ray d)
    have key : ∀ r (hr : 0 < r), (min r 1 ∈ O ↔ pt d (clip r hr) ∈ U) := fun r hr =>
      Set.ext_iff.mp e (clip r hr)
    have hN : Set.Ioi (0:ℝ) ∩ (fun r => min r 1) ⁻¹' O ∈ nhds s := by
      refine ((isOpen_Ioi.inter (hO.preimage (continuous_id.min continuous_const))).mem_nhds
        ⟨h, (key s h).mpr ?_⟩)
      rw [Set.mem_preimage, arc_pos h] at hs
      exact hs
    refine Filter.mem_of_superset hN fun r hr => ?_
    rw [Set.mem_preimage, arc_pos hr.1]
    exact (key r hr.1).mp hr.2
  · rw [Set.mem_preimage, arc_nonpos h] at hs
    obtain ⟨ε, hε, f⟩ := hU'.near hs d
    have hlt : s < min ε 1 := lt_of_le_of_lt (not_lt.mp h) (lt_min hε one_pos)
    refine Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) fun r hr => ?_
    rw [Set.mem_preimage]
    by_cases hr0 : 0 < r
    · rw [arc_pos hr0]
      refine f _ ?_
      exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hr (min_le_left _ _))
    · rw [arc_nonpos hr0]
      exact hs

theorem lc_of_compacts {M : Type} (U : Opens Fan) (f : U → M)
    (h : ∀ K : Set Fan, IsCompact K → ∀ hK : K ⊆ U.1,
      IsLocallyConstant (fun z : K => f ⟨z.1, hK z.2⟩)) :
    IsLocallyConstant f := by
  have hU := isOpenFan U.2
  have seg : ∀ (d : ℕ) (a b : ℝ) (H : ∀ r ∈ Set.Icc a b, arc d r ∈ U.1) (r s : ℝ)
      (hr : r ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b),
      f ⟨arc d r, H r hr⟩ = f ⟨arc d s, H s hs⟩ := by
    intro d a b H r s hr hs
    have hsub : arc d '' Set.Icc a b ⊆ U.1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact H x hx
    have hlc := h _ (isCompact_Icc.image (continuous_arc d)) hsub
    have : PreconnectedSpace (arc d '' Set.Icc a b) :=
      isPreconnected_iff_preconnectedSpace.mp
        (isPreconnected_Icc.image _ (continuous_arc d).continuousOn)
    exact hlc.apply_eq_of_preconnectedSpace ⟨arc d r, r, hr, rfl⟩ ⟨arc d s, s, hs, rfl⟩
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨x, hx⟩
  rcases eq_apex_or_pt x with rfl | ⟨d, t, rfl⟩
  · choose ε hε hn using hU.near hx
    set A : Set ℕ := {d | ∀ t, pt d t ∈ U.1} with hA
    have hstar : IsOpen (star A ε) := isOpen_star (hU.full hx) hε
    refine ⟨Subtype.val ⁻¹' star A ε, hstar.preimage continuous_subtype_val, mem_star_apex _ _, ?_⟩
    rintro ⟨y, hy⟩ hyW
    rcases eq_apex_or_pt y with rfl | ⟨e, s, rfl⟩
    · rfl
    have hseg : ∀ r ∈ Set.Icc (0:ℝ) s.1, arc e r ∈ U.1 := by
      intro r hr
      by_cases hr0 : 0 < r
      · rw [arc_pos hr0]
        rcases mem_star_pt.mp hyW with hA' | hlt
        · exact hA' _
        · exact hn e _ (lt_of_le_of_lt ((min_le_left _ _).trans hr.2) hlt)
      · rw [arc_nonpos hr0]
        exact hx
    have key := seg e 0 s.1 hseg s.1 0 ⟨s.2.1.le, le_rfl⟩ ⟨le_rfl, s.2.1.le⟩
    have e1 : (⟨arc e s.1, hseg _ ⟨s.2.1.le, le_rfl⟩⟩ : U) = ⟨pt e s, hy⟩ :=
      Subtype.ext (arc_val e s)
    have e2 : (⟨arc e 0, hseg _ ⟨le_rfl, s.2.1.le⟩⟩ : U) = ⟨apex, hx⟩ :=
      Subtype.ext (arc_nonpos (lt_irrefl 0))
    rw [e1, e2] at key
    exact key
  · obtain ⟨O, hO, e⟩ := isOpen_induced_iff.mp (hU.ray d)
    have key : ∀ r : Set.Ioc (0:ℝ) 1, (r.1 ∈ O ↔ pt d r ∈ U.1) := fun r => Set.ext_iff.mp e r
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO t.1 ((key t).mpr hx)
    set a : ℝ := max (t.1 - δ / 2) (t.1 / 2) with ha
    set b : ℝ := min (t.1 + δ / 2) 1 with hb
    have hat : a < t.1 := max_lt (by linarith) (half_lt_self t.2.1)
    have htb : t.1 ≤ b := le_min (by linarith) t.2.2
    have hseg : ∀ r ∈ Set.Icc a b, arc d r ∈ U.1 := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le (half_pos t.2.1) ((le_max_right _ _).trans hr.1)
      have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
      have h1 : t.1 - δ / 2 ≤ r := (le_max_left _ _).trans hr.1
      have h2 : r ≤ t.1 + δ / 2 := hr.2.trans (min_le_left _ _)
      have hrO : r ∈ O := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      have := (key ⟨r, hr0, hr1⟩).mp hrO
      rwa [← arc_val] at this
    refine ⟨Subtype.val ⁻¹' raySet d {s | a < s.1 ∧ s.1 < t.1 + δ / 2},
      (isOpen_raySet d (isOpen_Ioo.preimage continuous_subtype_val)).preimage
        continuous_subtype_val, mem_raySet.mpr ⟨rfl, hat, by linarith⟩, ?_⟩
    rintro ⟨y, hy⟩ ⟨s, hs, hys⟩
    change y = pt d s at hys
    subst hys
    have hsI : s.1 ∈ Set.Icc a b := ⟨hs.1.le, le_min hs.2.le s.2.2⟩
    have k := seg d a b hseg s.1 t.1 hsI ⟨hat.le, htb⟩
    have e1 : (⟨arc d s.1, hseg _ hsI⟩ : U) = ⟨pt d s, hy⟩ := Subtype.ext (arc_val d s)
    have e2 : (⟨arc d t.1, hseg _ ⟨hat.le, htb⟩⟩ : U) = ⟨pt d t, hx⟩ :=
      Subtype.ext (arc_val d t)
    rw [e1, e2] at k
    exact k

/-! ### The sheaf of locally constant functions on compacts -/

abbrev M2 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

theorem lcext {A B : Type} [TopologicalSpace A] {f g : LocallyConstant A B}
    (h : ∀ x, f x = g x) : f = g := LocallyConstant.ext h

theorem two (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

def comapL {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    LocallyConstant B (ZMod 2) →ₗ[ZMod 2] LocallyConstant A (ZMod 2) where
  toFun g := ⟨fun a => g (f a), g.isLocallyConstant.comp_continuous f.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def F : HA.CompactModule (ZMod 2) Fan where
  obj K := ModuleCat.of (ZMod 2) (LocallyConstant ↥K.1 (ZMod 2))
  res K L h := ModuleCat.ofHom (comapL ⟨Set.inclusion h, continuous_inclusion h⟩)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

/-- Sections over an open set from a locally constant function. -/
def mkHom (U : Opens Fan) :
    ModuleCat.of (ZMod 2) (LocallyConstant U (ZMod 2)) ⟶ HA.insideSections F U :=
  limit.lift (HA.compactInsideDiagram F U)
    { pt := ModuleCat.of (ZMod 2) (LocallyConstant U (ZMod 2))
      π :=
        { app := fun K => ModuleCat.ofHom
            (comapL ⟨Set.inclusion K.unop.2, continuous_inclusion K.unop.2⟩)
          naturality := fun _ _ _ => rfl } }

def mk (U : Opens Fan) (f : LocallyConstant U (ZMod 2)) : (HA.alphaToOpen F).obj U :=
  mkHom U f

theorem π_mk (U : Opens Fan) (f : LocallyConstant U (ZMod 2)) (K : KSet Fan) (h : K.1 ⊆ U.1)
    (x : K.1) :
    (show LocallyConstant K.1 (ZMod 2) from HA.insideπ F U K h (mk U f)) x = f ⟨x.1, h x.2⟩ := by
  have e := ConcreteCategory.congr_hom
    (limit.lift_π ({ pt := ModuleCat.of (ZMod 2) (LocallyConstant U (ZMod 2))
                     π := { app := fun K => ModuleCat.ofHom
                              (comapL ⟨Set.inclusion K.unop.2, continuous_inclusion K.unop.2⟩)
                            naturality := fun _ _ _ => rfl } } :
        Cone (HA.compactInsideDiagram F U)) (op ⟨K, h⟩)) f
  exact congrArg (fun g : LocallyConstant K.1 (ZMod 2) => g x) e

def valAt (U : Opens Fan) (t : (HA.alphaToOpen F).obj U) (x : U) : ZMod 2 :=
  (show LocallyConstant (DR.pointK x.1).1 (ZMod 2) from
    HA.insideπ F U (DR.pointK x.1) (Set.singleton_subset_iff.mpr x.2) t) ⟨x.1, rfl⟩

theorem π_apply (U : Opens Fan) (t : (HA.alphaToOpen F).obj U) (K : KSet Fan) (h : K.1 ⊆ U.1)
    (x : K.1) :
    (show LocallyConstant K.1 (ZMod 2) from HA.insideπ F U K h t) x =
      valAt U t ⟨x.1, h x.2⟩ := by
  have e := ConcreteCategory.congr_hom (HA.insideπ_res F U K (DR.pointK x.1) h
    (Set.singleton_subset_iff.mpr x.2)) t
  exact congrArg (fun g : LocallyConstant (DR.pointK x.1).1 (ZMod 2) => g ⟨x.1, rfl⟩) e

theorem valAt_lc (U : Opens Fan) (t : (HA.alphaToOpen F).obj U) :
    IsLocallyConstant (valAt U t) := by
  apply lc_of_compacts
  intro K hK h
  have e : (fun z : K => valAt U t ⟨z.1, h z.2⟩) =
      (show LocallyConstant K (ZMod 2) from HA.insideπ F U ⟨K, hK⟩ h t) := by
    funext z
    exact (π_apply U t ⟨K, hK⟩ h z).symm
  rw [e]
  exact LocallyConstant.isLocallyConstant _

def val (U : Opens Fan) (t : (HA.alphaToOpen F).obj U) : LocallyConstant U (ZMod 2) :=
  ⟨valAt U t, valAt_lc U t⟩

theorem sec_ext (U : Opens Fan) (t t' : (HA.alphaToOpen F).obj U)
    (h : ∀ x, valAt U t x = valAt U t' x) : t = t' := by
  apply Concrete.limit_ext (HA.compactInsideDiagram F U)
  intro j
  apply LocallyConstant.ext
  intro x
  exact (π_apply U t j.unop.1 j.unop.2 x).trans ((h _).trans (π_apply U t' j.unop.1 j.unop.2 x).symm)

theorem valAt_mk (U : Opens Fan) (f : LocallyConstant U (ZMod 2)) (x : U) :
    valAt U (mk U f) x = f x :=
  π_mk U f (DR.pointK x.1) (Set.singleton_subset_iff.mpr x.2) ⟨x.1, rfl⟩

theorem valAt_res {V W : Opens Fan} (h : W ≤ V) (t : (HA.alphaToOpen F).obj V) (x : W) :
    valAt W ((HA.alphaToOpen F).res V W h t) x = valAt V t ⟨x.1, h x.2⟩ := by
  have e := ConcreteCategory.congr_hom (HA.insideRes_π F h (DR.pointK x.1)
    (Set.singleton_subset_iff.mpr x.2)) t
  exact congrArg (fun g : LocallyConstant (DR.pointK x.1).1 (ZMod 2) => g ⟨x.1, rfl⟩) e

theorem shOne : HA.shKOne F :=
  ⟨fun a b => lcext (A := (∅ : Set Fan)) fun x => x.2.elim⟩

theorem shTwo : HA.shKTwo F := by
  intro A B U D hU hD ha hb da db a b hab
  have hagree : ∀ x (hx : x ∈ A.1 ∩ B.1),
      (show LocallyConstant A.1 (ZMod 2) from a) ⟨x, hx.1⟩ =
        (show LocallyConstant B.1 (ZMod 2) from b) ⟨x, hx.2⟩ := by
    intro x hx
    have hxD : x ∈ D.1 := by rw [hD]; exact hx
    exact congrArg (fun g : LocallyConstant D.1 (ZMod 2) => g ⟨x, hxD⟩) hab
  let z : LocallyConstant U.1 (ZMod 2) :=
    LocallyConstant.piecewise' (C₀ := U.1) (C₁ := A.1) (C₂ := B.1) hU.subset
      A.2.isClosed B.2.isClosed a b hagree
  have hzA : ∀ (x : Fan) (hx : x ∈ A.1),
      z ⟨x, ha hx⟩ = (show LocallyConstant A.1 (ZMod 2) from a) ⟨x, hx⟩ := fun x hx =>
    LocallyConstant.piecewise'_apply_left _ _ _ _ _ _ ⟨x, ha hx⟩ hx
  have hzB : ∀ (x : Fan) (hx : x ∈ B.1),
      z ⟨x, hb hx⟩ = (show LocallyConstant B.1 (ZMod 2) from b) ⟨x, hx⟩ := fun x hx =>
    LocallyConstant.piecewise'_apply_right _ _ _ _ _ _ ⟨x, hb hx⟩ hx
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · apply LocallyConstant.ext
    intro x
    exact hzA x.1 x.2
  · apply LocallyConstant.ext
    intro x
    exact hzB x.1 x.2
  · rintro z' ⟨h1, h2⟩
    refine lcext (A := U.1) fun x => ?_
    have hx : x.1 ∈ A.1 ∪ B.1 := hU ▸ x.2
    rcases hx with hx | hx
    · refine Eq.trans ?_ (hzA x.1 hx).symm
      exact congrArg (fun g : LocallyConstant A.1 (ZMod 2) => g ⟨x.1, hx⟩) h1
    · refine Eq.trans ?_ (hzB x.1 hx).symm
      exact congrArg (fun g : LocallyConstant B.1 (ZMod 2) => g ⟨x.1, hx⟩) h2

theorem shThree : HA.shKThree F := by
  intro K
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · change Function.Injective (HA.alphaCounitAt F K).hom
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨U, h, t, rfl⟩ := germ_exists (HA.alphaToOpen F) K.1 z
    have hπ : HA.insideπ F U K h t = 0 :=
      (ConcreteCategory.congr_hom (HA.aroundι_alphaCounitAt F U K h) t).symm.trans hz
    have hzero : ∀ x (hx : x ∈ K.1), valAt U t ⟨x, h hx⟩ = 0 := by
      intro x hx
      rw [← π_apply U t K h ⟨x, hx⟩, hπ]
      rfl
    let V : Opens Fan := ⟨Subtype.val '' (valAt U t ⁻¹' {0}),
      U.2.isOpenMap_subtype_val _ ((valAt_lc U t).isOpen_fiber _)⟩
    have hVU : V ≤ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hKV : K.1 ⊆ V.1 := fun x hx => ⟨⟨x, h hx⟩, hzero x hx, rfl⟩
    have hres : (HA.alphaToOpen F).res U V hVU t = 0 := by
      apply sec_ext
      intro x
      rw [valAt_res]
      obtain ⟨w, hw, hwx⟩ := x.2
      have e : (⟨x.1, hVU x.2⟩ : U) = w := Subtype.ext hwx.symm
      rw [e]
      refine hw.trans ?_
      have e0 := π_apply V 0 (DR.pointK x.1) (Set.singleton_subset_iff.mpr x.2) ⟨x.1, rfl⟩
      rw [map_zero] at e0
      exact e0
    rw [← germι_res (HA.alphaToOpen F) K.1 hVU hKV t, hres, map_zero]
  · intro s
    change LocallyConstant K.1 (ZMod 2) at s
    let A : ZMod 2 → Set Fan := fun v => Subtype.val '' (s ⁻¹' {v})
    have hA : ∀ v, IsCompact (A v) := by
      intro v
      have : CompactSpace K.1 := isCompact_iff_compactSpace.mp K.2
      exact ((s.isLocallyConstant.isClopen_fiber v).isClosed.isCompact).image
        continuous_subtype_val
    have hd : Disjoint (A 0) (A 1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have : y = x := Subtype.ext e
      subst this
      exact zero_ne_one ((show s y = 0 from hx).symm.trans hy)
    obtain ⟨U0, U1, h0, h1, k0, k1, hU⟩ :=
      SeparatedNhds.of_isCompact_isCompact (hA 0) (hA 1) hd
    let W : Opens Fan := ⟨U0 ∪ U1, h0.union h1⟩
    have hf : IsLocallyConstant (fun x : W => if x.1 ∈ U0 then (0 : ZMod 2) else 1) := by
      rw [IsLocallyConstant.iff_exists_open]
      intro x
      rcases x.2 with hx | hx
      · refine ⟨Subtype.val ⁻¹' U0, h0.preimage continuous_subtype_val, hx, fun y hy => ?_⟩
        rw [if_pos (show y.1 ∈ U0 from hy), if_pos hx]
      · refine ⟨Subtype.val ⁻¹' U1, h1.preimage continuous_subtype_val, hx, fun y hy => ?_⟩
        rw [if_neg (Set.disjoint_right.mp hU hy), if_neg (Set.disjoint_right.mp hU hx)]
    have hKW : K.1 ⊆ W.1 := by
      intro x hx
      rcases two (s ⟨x, hx⟩) with e | e
      · exact Or.inl (k0 ⟨⟨x, hx⟩, e, rfl⟩)
      · exact Or.inr (k1 ⟨⟨x, hx⟩, e, rfl⟩)
    refine ⟨HA.aroundι (HA.alphaToOpen F) W K hKW (mk W ⟨_, hf⟩), ?_⟩
    have e := ConcreteCategory.congr_hom (HA.aroundι_alphaCounitAt F W K hKW) (mk W ⟨_, hf⟩)
    refine e.trans ?_
    refine lcext (A := K.1) fun x => ?_
    refine (π_mk W ⟨_, hf⟩ K hKW x).trans ?_
    change (if x.1 ∈ U0 then (0 : ZMod 2) else 1) = s x
    rcases two (s x) with e | e
    · rw [if_pos (k0 ⟨x, e, rfl⟩), e]
    · rw [if_neg (Set.disjoint_right.mp hU (k1 ⟨x, e, rfl⟩)), e]

def one (A : Type) [TopologicalSpace A] :
    LocallyConstant A (ZMod 2) ≃ₗ[ZMod 2] LocallyConstant A (Fin 1 → ZMod 2) where
  toFun f := f.map (fun a _ => a)
  invFun g := g.map (fun v => v 0)
  left_inv f := by ext; rfl
  right_inv g := by
    refine LocallyConstant.ext fun x => funext fun i => ?_
    have : i = 0 := Subsingleton.elim _ _
    subst this
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteLocalSheafF : DR.finiteLocalSheaf F := by
  refine ⟨⟨shOne, shTwo, shThree⟩, fun x => ⟨Set.univ, 1, isOpen_univ, trivial,
    fun K _ => one K.1, fun _ _ _ _ _ _ => rfl⟩⟩

/-! ### The descent datum on `Fan` -/

def homOf (U : Opens Fan) (g : LocallyConstant U (ZMod 2)) :
    (DR.dualOpenM F M2).obj U :=
  (⟨fun V =>
    { toFun := fun s => ofLC M2 V.1
        ⟨fun y => val V.1 s y * g ⟨y.1, V.2 y.2⟩,
          (val V.1 s).isLocallyConstant.mul (g.isLocallyConstant.comp_continuous
            (continuous_inclusion V.2))⟩
      map_add' := fun a b => by
        apply c_ext
        intro y hy
        rw [map_add, cval_ofLC, cval_ofLC, cval_ofLC]
        change valAt V.1 (a + b) ⟨y, hy⟩ * _ = valAt V.1 a ⟨y, hy⟩ * _ + valAt V.1 b ⟨y, hy⟩ * _
        have e : valAt V.1 (a + b) ⟨y, hy⟩ = valAt V.1 a ⟨y, hy⟩ + valAt V.1 b ⟨y, hy⟩ := by
          unfold valAt
          rw [map_add]
          rfl
        rw [e, add_mul]
      map_smul' := fun r a => by
        apply c_ext
        intro y hy
        rw [RingHom.id_apply, map_smul, cval_ofLC, cval_ofLC]
        change valAt V.1 (r • a) ⟨y, hy⟩ * _ = r * (valAt V.1 a ⟨y, hy⟩ * _)
        have e : valAt V.1 (r • a) ⟨y, hy⟩ = r * valAt V.1 a ⟨y, hy⟩ := by
          unfold valAt
          rw [map_smul]
          rfl
        rw [e, mul_assoc] },
    fun V W h a => by
      apply c_ext
      intro y hy
      rw [cval_res]
      change cval M2 W.1 y hy (ofLC M2 W.1 _) = cval M2 V.1 y (h hy) (ofLC M2 V.1 _)
      rw [cval_ofLC, cval_ofLC]
      change valAt W.1 ((HA.alphaToOpen F).res V.1 W.1 h a) ⟨y, hy⟩ * _ = valAt V.1 a ⟨y, h hy⟩ * _
      rw [valAt_res]⟩ : HA.homSections (HA.alphaToOpen F) (HA.constantOpen M2) U)

def unit1 (U : Opens Fan) : (HA.alphaToOpen F).obj U := mk U (LocallyConstant.const U 1)

def gOf (U : Opens Fan) (φ : (DR.dualOpenM F M2).obj U) (y : Fan) (hy : y ∈ U) : ZMod 2 :=
  cval M2 U y hy
    ((show HA.homSections (HA.alphaToOpen F) (HA.constantOpen M2) U from φ).1 ⟨U, le_rfl⟩ (unit1 U))

/-- A homomorphism on `U` is multiplication by the function `gOf`. -/
theorem cval_hom (U : Opens Fan) (φ : (DR.dualOpenM F M2).obj U) (V : {V : Opens Fan // V ≤ U})
    (s : (HA.alphaToOpen F).obj V.1) (y : Fan) (hy : y ∈ V.1) :
    cval M2 V.1 y hy
        ((show HA.homSections (HA.alphaToOpen F) (HA.constantOpen M2) U from φ).1 V s) =
      valAt V.1 s ⟨y, hy⟩ * gOf U φ y (V.2 hy) := by
  set c := valAt V.1 s ⟨y, hy⟩ with hc
  let W : Opens Fan := ⟨Subtype.val '' (valAt V.1 s ⁻¹' {c}),
    V.1.2.isOpenMap_subtype_val _ ((valAt_lc V.1 s).isOpen_fiber _)⟩
  have hWV : W ≤ V.1 := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hWU : W ≤ U := hWV.trans V.2
  have hyW : y ∈ W := ⟨⟨y, hy⟩, rfl, rfl⟩
  have hs : (HA.alphaToOpen F).res V.1 W hWV s =
      c • (HA.alphaToOpen F).res U W hWU (unit1 U) := by
    apply sec_ext
    intro x
    rw [valAt_res]
    have e : valAt W (c • (HA.alphaToOpen F).res U W hWU (unit1 U)) x =
        c * valAt W ((HA.alphaToOpen F).res U W hWU (unit1 U)) x := by
      unfold valAt
      rw [map_smul]
      rfl
    rw [e, valAt_res, unit1, valAt_mk]
    obtain ⟨w, hw, hwx⟩ := x.2
    have e' : (⟨x.1, hWV x.2⟩ : V.1) = w := Subtype.ext hwx.symm
    rw [e']
    exact hw.trans (mul_one c).symm
  set φ' := (show HA.homSections (HA.alphaToOpen F) (HA.constantOpen M2) U from φ) with hφ
  have n1 := φ'.2 V ⟨W, hWU⟩ hWV s
  have n2 := φ'.2 ⟨U, le_rfl⟩ ⟨W, hWU⟩ hWU (unit1 U)
  rw [hs, map_smul, n2] at n1
  have k := congrArg (cval M2 W y hyW) n1
  rw [map_smul, cval_res, cval_res] at k
  exact k.symm

def toLC (U : Opens Fan) (g : SA.ConstantSections.sections M2 U) : LocallyConstant U (ZMod 2) :=
  ⟨g.1, by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨V, hV, f⟩ := g.2 x
    exact ⟨Subtype.val ⁻¹' V.1, V.2.preimage continuous_subtype_val, hV, fun y hy => f y hy⟩⟩

def ofHomS (U : Opens Fan) (φ : (DR.dualOpenM F M2).obj U) : SA.ConstantSections.sections M2 U :=
  ⟨fun y => gOf U φ y.1 y.2, by
    intro x
    have h := cval_locallyConstant M2 U
      ((show HA.homSections (HA.alphaToOpen F) (HA.constantOpen M2) U from φ).1 ⟨U, le_rfl⟩
        (unit1 U))
    obtain ⟨O, hO, hxO, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp h x
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
    exact ⟨⟨O', hO'⟩, hxO, fun y hy => hc y hy⟩⟩

def θe (U : Opens Fan) :
    SA.ConstantSections.sections M2 U ≃ₗ[ZMod 2] (DR.dualOpenM F M2).obj U where
  toFun g := homOf U (toLC U g)
  invFun := ofHomS U
  map_add' a b := by
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    change ofLC M2 V.1 _ = ofLC M2 V.1 _ + ofLC M2 V.1 _
    apply c_ext
    intro y hy
    rw [map_add, cval_ofLC, cval_ofLC, cval_ofLC]
    exact mul_add _ _ _
  map_smul' r a := by
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    change ofLC M2 V.1 _ = r • ofLC M2 V.1 _
    apply c_ext
    intro y hy
    rw [map_smul, cval_ofLC, cval_ofLC]
    exact mul_left_comm _ _ _
  left_inv g := by
    refine Subtype.ext (funext fun y => ?_)
    change cval M2 U y.1 y.2 (ofLC M2 U _) = g.1 y
    rw [cval_ofLC]
    change valAt U (unit1 U) y * g.1 y = g.1 y
    rw [unit1, valAt_mk]
    exact one_mul _
  right_inv φ := by
    refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
    change ofLC M2 V.1 _ = _
    apply c_ext
    intro y hy
    rw [cval_ofLC, cval_hom U φ V s y hy]
    rfl

def θ : (SA.ConstantSections.system M2 Fan).diagram ≅ (DR.dualOpenM F M2).diagram :=
  NatIso.ofComponents (fun U => (θe U.unop).toModuleIso) (fun {U V} i => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
    rfl)

def stalkθ (x : Fan) :
    HA.openStalk (SA.ConstantSections.system M2 Fan) x ≅ HA.openStalk (DR.dualOpenM F M2) x where
  hom := HA.aroundStalkMap (F := SA.ConstantSections.system M2 Fan) (G := DR.dualOpenM F M2)
    θ.hom {x}
  inv := HA.aroundStalkMap (F := DR.dualOpenM F M2) (G := SA.ConstantSections.system M2 Fan)
    θ.inv {x}
  hom_inv_id := by
    refine (HA.aroundStalkMap_comp (F := SA.ConstantSections.system M2 Fan)
      (G := DR.dualOpenM F M2) (H := SA.ConstantSections.system M2 Fan) θ.hom θ.inv {x}).symm.trans ?_
    rw [θ.hom_inv_id]
    exact HA.aroundStalkMap_id _ _
  inv_hom_id := by
    refine (HA.aroundStalkMap_comp (F := DR.dualOpenM F M2)
      (G := SA.ConstantSections.system M2 Fan) (H := DR.dualOpenM F M2) θ.inv θ.hom {x}).symm.trans ?_
    rw [θ.inv_hom_id]
    exact HA.aroundStalkMap_id _ _

def pointHom (x : Fan) :
    ZMod 2 ≃ₗ[ZMod 2] (LocallyConstant ({x} : Set Fan) (ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun m :=
    { toFun := fun c => c ⟨x, rfl⟩ * m
      map_add' := fun a b => add_mul (a ⟨x, rfl⟩) (b ⟨x, rfl⟩) m
      map_smul' := fun r a => mul_assoc r (a ⟨x, rfl⟩) m }
  invFun h := h (LocallyConstant.const _ 1)
  map_add' a b := LinearMap.ext fun c => mul_add _ _ _
  map_smul' r a := LinearMap.ext fun c => mul_left_comm _ _ _
  left_inv m := one_mul m
  right_inv h := by
    apply LinearMap.ext
    intro c
    have e : c = c ⟨x, rfl⟩ • LocallyConstant.const ({x} : Set Fan) (1 : ZMod 2) := by
      apply LocallyConstant.ext
      rintro ⟨y, hy⟩
      have hyx : y = x := hy
      subst hyx
      exact (mul_one _).symm
    change c ⟨x, rfl⟩ * h (LocallyConstant.const _ 1) = h c
    conv_rhs => rw [e]
    rw [map_smul]
    rfl

def ev (x : Fan) :
    HA.compactStalk (DR.localDual F M2) x ≃ₗ[ZMod 2] (HA.compactStalk F x →ₗ[ZMod 2] M2) :=
  ((stalkθ x).symm.toLinearEquiv.trans
    (SA.ConstantSections.stalkIso M2 x).toLinearEquiv).trans (pointHom x)

theorem ev_evaluates (x : Fan) : SA.IsStalkEvaluation F M2 x (ev x) := by
  intro U h φ s
  have hx : x ∈ U := h rfl
  apply const_germ_eq M2 x U h
  rw [cval_toConstant]
  have e1 : (stalkθ x).inv (HA.aroundι (DR.dualOpenM F M2) U (DR.pointK x) h φ) =
      HA.aroundι (SA.ConstantSections.system M2 Fan) U (DR.pointK x) h (θ.inv.app (op U) φ) :=
    ConcreteCategory.congr_hom (HA.aroundStalkMap_ι (F := DR.dualOpenM F M2)
      (G := SA.ConstantSections.system M2 Fan) θ.inv {x} (op ⟨U, h⟩)) φ
  have e2 : (SA.ConstantSections.stalkIso M2 x).hom
      (HA.aroundι (SA.ConstantSections.system M2 Fan) U (DR.pointK x) h (θ.inv.app (op U) φ)) =
      gOf U φ x hx :=
    SA.ConstantSections.value_germ M2 U x hx (ofHomS U φ)
  have e3 : ev x (HA.aroundι (DR.dualOpenM F M2) U (DR.pointK x) h φ) =
      pointHom x (gOf U φ x hx) := by
    change pointHom x ((SA.ConstantSections.stalkIso M2 x).hom
      ((stalkθ x).inv (HA.aroundι (DR.dualOpenM F M2) U (DR.pointK x) h φ))) = _
    rw [e1, e2]
  rw [e3]
  change valAt U s ⟨x, hx⟩ * gOf U φ x hx = _
  exact (cval_hom U φ ⟨U, le_rfl⟩ s x hx).symm

def frame (T : Set Fan) : DR.Frame F T where
  rank := 1
  coord K _ := one K.1
  natural _ _ _ _ _ _ := rfl

def base : SA.Pieces Fan where
  parts := {Set.univ}
  pairwiseDisjoint := by
    intro E hE G hG h
    rw [Finset.mem_singleton] at hE hG
    exact absurd (hE.trans hG.symm) h
  covers x := ⟨Set.univ, Finset.mem_singleton_self _, trivial⟩

def B : SA.AdaptedPartition (ZMod 2) Fan where
  coeff := SA.ConstantSections.constantSheaf M2 Fan
  base := base
  model _ := M2
  chart v := SA.ConstantSections.chart M2 (closure v.val)
  descent _ _ x y _ _ _ _ := by
    change (SA.ConstantSections.stalkIso M2 x).symm ≪≫ SA.ConstantSections.stalkIso M2 x =
      (SA.ConstantSections.stalkIso M2 y).symm ≪≫ SA.ConstantSections.stalkIso M2 y
    rw [Iso.symm_self_id, Iso.symm_self_id]

theorem germPair_eq (v : ↥base.parts) (x : Fan) (hx : x ∈ closure v.val) (m : ZMod 2) :
    SA.germPair F M2 B θ ev v x hx m = pointHom x m := by
  have a1 := ConcreteCategory.congr_hom (stalkθ x).hom_inv_id
    ((SA.ConstantSections.stalkIso M2 x).inv m)
  have a2 := ConcreteCategory.congr_hom (SA.ConstantSections.stalkIso M2 x).inv_hom_id m
  exact congrArg (pointHom x)
    ((congrArg (SA.ConstantSections.stalkIso M2 x).hom a1).trans a2)

def S : SA.DualSetup F M2 where
  B := B
  θ := θ
  ev := ev
  evaluates := ev_evaluates
  frames v := frame (closure v.val)
  descends := by
    intro v w x y hx hy kx ky
    have key : ∀ (T T' : Set Fan) (z : Fan) (hz : z ∈ T) (hz' : z ∈ T'),
        (frame T).change (frame T') z hz hz' = LinearEquiv.refl _ _ := fun T T' z hz hz' =>
      LinearEquiv.symm_trans_self ((frame T).fiber z hz)
    rw [key, key]
  adapted v x y hx hy m w := by
    change SA.germPair F M2 B θ ev v x hx m (((frame (closure v.val)).fiber x hx).symm w) =
      SA.germPair F M2 B θ ev v y hy m (((frame (closure v.val)).fiber y hy).symm w)
    rw [germPair_eq, germPair_eq]
    rfl

/-! ### The closed set of tips -/

def tips : Set Fan := {x | x = apex ∨ ∃ d, x = pt d tip}

theorem isClosed_tips : IsClosed tips := by
  rw [← isOpen_compl_iff]
  have hn : apex ∉ tipsᶜ := fun h => h (Or.inl rfl)
  refine ⟨fun d => ?_, fun h => absurd h hn, fun h => absurd h hn⟩
  have e : {t : Set.Ioc (0:ℝ) 1 | pt d t ∈ tipsᶜ} = {tip}ᶜ := by
    ext t
    constructor
    · intro h ht
      exact h (Or.inr ⟨d, congrArg (pt d) ht⟩)
    · intro h hm
      rcases hm with hm | ⟨e, he⟩
      · exact apex_ne_pt _ _ hm.symm
      · exact h (pt_inj he).2
  rw [e]
  exact isClosed_singleton.isOpen_compl

def pair : DR.ClosedPair F := ⟨tips, isClosed_tips, finiteLocalSheafF⟩

def ap : ↥tips := ⟨apex, Or.inl rfl⟩

def qt (d : ℕ) : ↥tips := ⟨pt d tip, Or.inr ⟨d, rfl⟩⟩

theorem eq_ap_or_qt (y : ↥tips) : y = ap ∨ ∃ d, y = qt d := by
  rcases y.2 with h | ⟨d, h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨d, Subtype.ext h⟩

theorem qt_ne_ap (d) : qt d ≠ ap := fun h =>
  apex_ne_pt d tip (congrArg Subtype.val h).symm

theorem qt_inj {d e} (h : qt d = qt e) : d = e := (pt_inj (congrArg Subtype.val h)).1

theorem isOpen_qt (d : ℕ) : IsOpen ({qt d} : Set ↥tips) := by
  have e : ({qt d} : Set ↥tips) = Subtype.val ⁻¹' raySet d Set.univ := by
    ext y
    constructor
    · rintro rfl
      exact mem_raySet.mpr ⟨rfl, trivial⟩
    · rcases eq_ap_or_qt y with rfl | ⟨e, rfl⟩
      · rintro ⟨t, _, h⟩
        exact absurd h (apex_ne_pt _ _)
      · intro h
        rw [(mem_raySet.mp h).1]
        rfl
  rw [e]
  exact (isOpen_raySet d isOpen_univ).preimage continuous_subtype_val

theorem qt_mem_star {A : Set ℕ} {d : ℕ} : (qt d).1 ∈ star A (fun _ => 1/2) ↔ d ∈ A := by
  refine mem_star_pt.trans ⟨fun h => ?_, Or.inl⟩
  rcases h with h | h
  · exact h
  · exact absurd (show (1:ℝ) < 1/2 from h) (by norm_num)

theorem finite_of_compact {K : Set ↥tips} (hK : IsCompact K) : K.Finite := by
  by_contra hinf
  set S' : Set ℕ := {d | qt d ∈ K} with hS'
  have hS : S'.Infinite := by
    intro hfin
    apply hinf
    refine ((hfin.image qt).insert ap).subset fun y hy => ?_
    rcases eq_ap_or_qt y with rfl | ⟨d, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨d, hy, rfl⟩
  let f := hS.natEmbedding
  let E : Set ℕ := Set.range fun n => (f (2 * n)).1
  let O : Set ℕ := Set.range fun n => (f (2 * n + 1)).1
  have hEO : Disjoint E O := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have := f.injective (Subtype.ext h)
    omega
  obtain ⟨T, hTinf, hTS, hThf⟩ : ∃ T : Set ℕ, T.Infinite ∧ T ⊆ S' ∧ Tᶜ ∈ hf := by
    have hinj : ∀ g : ℕ → ℕ, Function.Injective g → (Set.range fun n => (f (g n)).1).Infinite :=
      fun g hg => Set.infinite_range_of_injective fun a b h => hg (f.injective (Subtype.ext h))
    have hsub : ∀ g : ℕ → ℕ, (Set.range fun n => (f (g n)).1) ⊆ S' := by
      rintro g _ ⟨n, rfl⟩
      exact (f (g n)).2
    by_cases h : E ∈ hf
    · refine ⟨O, hinj _ (fun a b h => by omega), hsub _, ?_⟩
      exact Filter.mem_of_superset h fun d hd ho => Set.disjoint_left.mp hEO hd ho
    · exact ⟨E, hinj _ (fun a b h => by omega), hsub _,
        Ultrafilter.compl_mem_iff_not_mem.mpr h⟩
  let N : Set ↥tips := Subtype.val ⁻¹' star Tᶜ (fun _ => 1/2)
  have hN : IsOpen N :=
    (isOpen_star hThf (fun _ => by norm_num)).preimage continuous_subtype_val
  let cov : Option T → Set ↥tips := fun o => o.elim N fun d => {qt d.1}
  have hcov : K ⊆ ⋃ o, cov o := by
    intro y _
    rcases eq_ap_or_qt y with rfl | ⟨d, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨none, mem_star_apex _ _⟩
    · by_cases hd : d ∈ T
      · exact Set.mem_iUnion.mpr ⟨some ⟨d, hd⟩, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨none, qt_mem_star.mpr hd⟩
  obtain ⟨u, hu⟩ := hK.elim_finite_subcover cov (fun o => by
    cases o with
    | none => exact hN
    | some d => exact isOpen_qt _) hcov
  apply hTinf
  have hfin : {d : T | some d ∈ u}.Finite :=
    u.finite_toSet.preimage (Option.some_injective _).injOn
  refine (hfin.image Subtype.val).subset fun d hd => ?_
  have hmem := hu (hTS hd)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨o, ho, hd'⟩ := hmem
  cases o with
  | none => exact absurd hd (qt_mem_star.mp hd')
  | some e =>
    have : d = e.1 := qt_inj hd'
    exact ⟨e, ho, this.symm⟩

/-! ### No descent datum lives on the tips -/

abbrev G : HA.CompactModule (ZMod 2) ↥tips := pair.source

def vAt (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) (y : ↥tips) (hy : y ∈ V) : ZMod 2 :=
  (show LocallyConstant (Subtype.val '' ({y} : Set ↥tips)) (ZMod 2) from
    HA.insideπ G V (DR.pointK y) (Set.singleton_subset_iff.mpr hy) t)
    ⟨y.1, y, rfl, rfl⟩

theorem vAt_add (V : Opens ↥tips) (s t : (HA.alphaToOpen G).obj V) (y) (hy : y ∈ V) :
    vAt V (s + t) y hy = vAt V s y hy + vAt V t y hy := by
  unfold vAt
  rw [map_add]
  rfl

theorem vAt_smul (V : Opens ↥tips) (r : ZMod 2) (t : (HA.alphaToOpen G).obj V) (y) (hy : y ∈ V) :
    vAt V (r • t) y hy = r * vAt V t y hy := by
  unfold vAt
  rw [map_smul]
  rfl

theorem vAt_res {V W : Opens ↥tips} (h : W ≤ V) (t : (HA.alphaToOpen G).obj V) (y) (hy : y ∈ W) :
    vAt W ((HA.alphaToOpen G).res V W h t) y hy = vAt V t y (h hy) := by
  have e := ConcreteCategory.congr_hom (HA.insideRes_π G h (DR.pointK y)
    (Set.singleton_subset_iff.mpr hy)) t
  exact congrArg (fun g : LocallyConstant (Subtype.val '' ({y} : Set ↥tips)) (ZMod 2) =>
    g ⟨y.1, y, rfl, rfl⟩) e

def level (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) (b : ZMod 2) : Set ℕ :=
  {d | ∃ h : qt d ∈ V, vAt V t (qt d) h = b}

def lim (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) : ZMod 2 :=
  if level V t 1 ∈ hf then 1 else 0

theorem dom_mem (V : Opens ↥tips) (hV : ap ∈ V) : {d | qt d ∈ V} ∈ hf := by
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.mp V.2
  have hap : apex ∈ O := (Set.ext_iff.mp e ap).mpr hV
  refine Filter.mem_of_superset ((isOpenFan hO).full hap) fun d hd => ?_
  exact (Set.ext_iff.mp e (qt d)).mp (hd tip)

theorem lim_eq (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) (b : ZMod 2)
    (h : level V t b ∈ hf) : lim V t = b := by
  have excl : ∀ b b' : ZMod 2, level V t b ∈ hf → level V t b' ∈ hf → b = b' := by
    intro b b' h1 h2
    obtain ⟨d, ⟨_, e1⟩, ⟨_, e2⟩⟩ := Filter.nonempty_of_mem (Filter.inter_mem h1 h2)
    exact e1.symm.trans e2
  unfold lim
  by_cases h1 : level V t 1 ∈ hf
  · rw [if_pos h1]; exact excl _ _ h1 h
  · rw [if_neg h1]
    rcases two b with rfl | rfl
    · rfl
    · exact absurd h h1

theorem lim_mem (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) (hV : ap ∈ V) :
    level V t (lim V t) ∈ hf := by
  unfold lim
  by_cases h1 : level V t 1 ∈ hf
  · rw [if_pos h1]; exact h1
  · rw [if_neg h1]
    refine Filter.mem_of_superset (Filter.inter_mem (dom_mem V hV)
      (Ultrafilter.compl_mem_iff_not_mem.mpr h1)) fun d hd => ⟨hd.1, ?_⟩
    rcases two (vAt V t (qt d) hd.1) with h | h
    · exact h
    · exact absurd ⟨hd.1, h⟩ hd.2

def limFun (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) (y : V) : ZMod 2 :=
  if y.1 = ap then lim V t else vAt V t y.1 y.2

theorem limFun_lc (V : Opens ↥tips) (t : (HA.alphaToOpen G).obj V) :
    IsLocallyConstant (limFun V t) := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨y, hy⟩
  rcases eq_ap_or_qt y with rfl | ⟨d, rfl⟩
  · let N : Set ↥tips := Subtype.val ⁻¹' star (level V t (lim V t)) (fun _ => 1/2)
    have hN : IsOpen N :=
      (isOpen_star (lim_mem V t hy) (fun _ => by norm_num)).preimage continuous_subtype_val
    refine ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val, mem_star_apex _ _, ?_⟩
    rintro ⟨z, hz⟩ hzN
    have e0 : limFun V t ⟨ap, hy⟩ = lim V t := if_pos rfl
    rw [e0]
    rcases eq_ap_or_qt z with rfl | ⟨e, rfl⟩
    · exact if_pos rfl
    · have he : e ∈ level V t (lim V t) := qt_mem_star.mp hzN
      obtain ⟨_, h⟩ := he
      exact (if_neg (qt_ne_ap e)).trans h
  · refine ⟨Subtype.val ⁻¹' {qt d}, (isOpen_qt d).preimage continuous_subtype_val, rfl, ?_⟩
    rintro ⟨z, hz⟩ hzd
    have : z = qt d := hzd
    subst this
    rfl

theorem limFun_add (V) (s t : (HA.alphaToOpen G).obj V) (y : V) :
    limFun V (s + t) y = limFun V s y + limFun V t y := by
  unfold limFun
  split_ifs with h
  · have hV : ap ∈ V := h ▸ y.2
    refine lim_eq V _ _ (Filter.mem_of_superset
      (Filter.inter_mem (lim_mem V s hV) (lim_mem V t hV)) fun d hd => ?_)
    obtain ⟨⟨k, h1⟩, ⟨_, h2⟩⟩ := hd
    exact ⟨k, by rw [vAt_add, h1, h2]⟩
  · exact vAt_add _ _ _ _ _

theorem limFun_smul (V) (r : ZMod 2) (t : (HA.alphaToOpen G).obj V) (y : V) :
    limFun V (r • t) y = r * limFun V t y := by
  unfold limFun
  split_ifs with h
  · have hV : ap ∈ V := h ▸ y.2
    refine lim_eq V _ _ (Filter.mem_of_superset (lim_mem V t hV) fun d hd => ?_)
    obtain ⟨k, h1⟩ := hd
    exact ⟨k, by rw [vAt_smul, h1]⟩
  · exact vAt_smul _ _ _ _ _

theorem limFun_res {V W : Opens ↥tips} (h : W ≤ V) (t : (HA.alphaToOpen G).obj V) (y : W) :
    limFun W ((HA.alphaToOpen G).res V W h t) y = limFun V t ⟨y.1, h y.2⟩ := by
  unfold limFun
  split_ifs with hy
  · have hW : ap ∈ W := hy ▸ y.2
    refine lim_eq W _ _ (Filter.mem_of_superset
      (Filter.inter_mem (lim_mem V t (h hW)) (dom_mem W hW)) fun d hd => ?_)
    obtain ⟨⟨_, h1⟩, k⟩ := hd
    exact ⟨k, by rw [vAt_res, h1]⟩
  · exact vAt_res _ _ _ _

def φ : (DR.dualOpenM G M2).obj ⊤ :=
  (⟨fun V =>
    { toFun := fun t => ofLC M2 V.1 ⟨limFun V.1 t, limFun_lc V.1 t⟩
      map_add' := fun a b => by
        apply c_ext
        intro y hy
        rw [map_add, cval_ofLC, cval_ofLC, cval_ofLC]
        exact limFun_add V.1 a b ⟨y, hy⟩
      map_smul' := fun r a => by
        apply c_ext
        intro y hy
        rw [RingHom.id_apply, map_smul, cval_ofLC, cval_ofLC]
        exact limFun_smul V.1 r a ⟨y, hy⟩ },
    fun V W h a => by
      apply c_ext
      intro y hy
      rw [cval_res]
      change cval M2 W.1 y hy (ofLC M2 W.1 _) = cval M2 V.1 y (h hy) (ofLC M2 V.1 _)
      rw [cval_ofLC, cval_ofLC]
      exact limFun_res h a ⟨y, hy⟩⟩ : HA.homSections (HA.alphaToOpen G) (HA.constantOpen M2) ⊤)

theorem anyLC (f : ↥tips → ZMod 2) (K : KSet ↥tips) : IsLocallyConstant
    (fun z : (Subtype.val '' K.1 : Set Fan) =>
      f ⟨z.1, by obtain ⟨y, _, e⟩ := z.2; exact e ▸ y.2⟩) := by
  have : Finite (Subtype.val '' K.1 : Set Fan) := ((finite_of_compact K.2).image _).to_subtype
  exact IsLocallyConstant.of_discrete _

def anyVal (f : ↥tips → ZMod 2) (K : KSet ↥tips) :
    LocallyConstant (Subtype.val '' K.1 : Set Fan) (ZMod 2) := ⟨_, anyLC f K⟩

def anyCone (f : ↥tips → ZMod 2) : Cone (HA.compactInsideDiagram G ⊤) where
  pt := ModuleCat.of (ZMod 2) (ZMod 2)
  π :=
    { app := fun K => ModuleCat.ofHom
        (LinearMap.toSpanSingleton (ZMod 2) _ (anyVal f K.unop.1))
      naturality := fun _ _ _ => rfl }

/-- Compact subsets of the tips are finite, so every function is a section. -/
def anySec (f : ↥tips → ZMod 2) : (HA.alphaToOpen G).obj ⊤ :=
  limit.lift (HA.compactInsideDiagram G ⊤) (anyCone f) (1 : ZMod 2)

theorem vAt_anySec (f : ↥tips → ZMod 2) (y : ↥tips) : vAt ⊤ (anySec f) y trivial = f y := by
  have e := ConcreteCategory.congr_hom (limit.lift_π (anyCone f)
    (op ⟨DR.pointK y, Set.singleton_subset_iff.mpr trivial⟩)) (1 : ZMod 2)
  refine (congrArg (fun g : LocallyConstant (Subtype.val '' ({y} : Set ↥tips)) (ZMod 2) =>
    g ⟨y.1, y, rfl, rfl⟩) e).trans ?_
  exact one_smul (ZMod 2) (f y)

theorem cval_eq_of_germ (V : Opens ↥tips) (x : ↥tips) (h : ({x} : Set ↥tips) ⊆ V.1)
    (g g' : (HA.constantOpen (X := ↥tips) M2).obj V)
    (e : germι (HA.constantOpen M2) {x} V h g = germι (HA.constantOpen M2) {x} V h g') :
    cval M2 V x (h rfl) g = cval M2 V x (h rfl) g' := by
  have h0 : germι (HA.constantOpen M2) {x} V h (g - g') = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr e
  obtain ⟨W, i, hW, hr⟩ := germ_eq_zero _ _ _ _ _ h0
  have := congrArg (cval M2 W x (hW rfl)) hr
  rw [map_zero, cval_res, map_sub, sub_eq_zero] at this
  exact this

theorem no_dualSetup (D : SA.DualSetup G M2) : False := by
  have h : (DR.pointK ap).1 ⊆ (⊤ : Opens ↥tips).1 := Set.subset_univ _
  set s1 := anySec (fun _ => 1) with h1
  set s2 := anySec (fun y => if y = ap then 1 else 0) with h2
  have same : HA.insideπ G ⊤ (DR.pointK ap) h s1 = HA.insideπ G ⊤ (DR.pointK ap) h s2 := by
    refine lcext (A := (Subtype.val '' ({ap} : Set ↥tips) : Set Fan)) ?_
    rintro ⟨z, y, hy, rfl⟩
    have : y = ap := hy
    subst this
    change vAt ⊤ s1 ap trivial = vAt ⊤ s2 ap trivial
    rw [h1, h2, vAt_anySec, vAt_anySec, if_pos rfl]
  have k1 := D.evaluates ap ⊤ h φ s1
  have k2 := D.evaluates ap ⊤ h φ s2
  rw [same] at k1
  have k := k1.symm.trans k2
  have c := cval_eq_of_germ ⊤ ap h _ _ k
  have v1 : lim ⊤ s1 = 1 := lim_eq _ _ _ (Filter.mem_of_superset Filter.univ_mem fun d _ =>
    ⟨trivial, by rw [h1, vAt_anySec]⟩)
  have v2 : lim ⊤ s2 = 0 := lim_eq _ _ _ (Filter.mem_of_superset Filter.univ_mem fun d _ =>
    ⟨trivial, by rw [h2, vAt_anySec, if_neg (qt_ne_ap d)]⟩)
  change cval M2 ⊤ ap trivial (ofLC M2 ⊤ _) = cval M2 ⊤ ap trivial (ofLC M2 ⊤ _) at c
  rw [cval_ofLC, cval_ofLC] at c
  change (if ap = ap then lim ⊤ s1 else _) = (if ap = ap then lim ⊤ s2 else _) at c
  rw [if_pos rfl, if_pos rfl, v1, v2] at c
  exact one_ne_zero c

theorem not_pairSetupExists : ¬ SA.PairSetupExistsStatement pair S := by
  rintro ⟨T⟩
  exact no_dualSetup T.sub

theorem not_derivedDuality : ¬ SA.DerivedDualityStatement := fun h =>
  not_pairSetupExists (h.2.2.1 (ZMod 2) F M2 pair S).1

theorem not_steenrodAndComparison : ¬ SA.SteenrodAndComparison := fun h =>
  not_derivedDuality h.2.1

#print axioms not_pairSetupExists
#print axioms not_steenrodAndComparison

end ImplicitAtlas.Full.SA.PairSetupCounterexample
end
