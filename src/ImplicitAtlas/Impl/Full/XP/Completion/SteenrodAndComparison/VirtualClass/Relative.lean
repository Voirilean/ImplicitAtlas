import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Refine

/-!
# Relative Čech cochains as the homotopy fibre of the restriction

For the orientation sheaf, cochains with coefficients vanishing on `B` map by a
quasi-isomorphism to the homotopy fibre of the restriction of cochains to `B`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.DR.CompactDual.RelativeDuality

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Relative
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (O : GA.OrientationSystem X R)

theorem empty_sections (L : KSet X) (hL : L.1 = ∅) (a : (VA.orientationSections O ∅).obj L) :
    a = 0 :=
  vanishing_stalk_zero O ∅ L.1 hL.le a

/-- Sections over compacta of `B` extend to nearby compacta of `X`. -/
theorem sections_extend {B : Set X} (hB : IsClosed B) (Λ : Type) [Finite Λ] (K : Λ → KSet X)
    (c : ∀ l, (VA.orientationSections O ∅).obj (capK hB (K l))) :
    ∃ N : X → Set X, (∀ y, IsOpen (N y)) ∧ (∀ y, y ∈ N y) ∧
      ∀ (L : KSet X) (y : X), L.1 ⊆ N y → ∀ l (hL : L.1 ⊆ (K l).1),
        ∃ a : (VA.orientationSections O ∅).obj L,
          (VA.orientationSections O ∅).res L (capK hB L) Set.inter_subset_left a =
            (VA.orientationSections O ∅).res (capK hB (K l)) (capK hB L)
              (Set.inter_subset_inter_left B hL) (c l) := by
  classical
  have rep : ∀ l, ∃ (U : Opens X) (h : (capK hB (K l)).1 ⊆ U.1)
      (t : (VA.vanishingOpen O ∅).obj U),
      DR.DualSheaf.germι (VA.vanishingOpen O ∅) (capK hB (K l)).1 U h t = c l :=
    fun l => DR.DualSheaf.germ_exists _ _ (c l)
  choose U hU t ht using rep
  let V : Λ → X → Set X := fun l y =>
    if y ∈ (K l).1 then (if y ∈ B then (U l : Set X) else Set.univ) else ((K l).1)ᶜ
  have hVo : ∀ l y, IsOpen (V l y) := fun l y => by
    dsimp only [V]
    split
    · split
      · exact (U l).isOpen
      · exact isOpen_univ
    · exact (K l).2.isClosed.isOpen_compl
  have hVy : ∀ l y, y ∈ V l y := fun l y => by
    dsimp only [V]
    split
    · next hK =>
      split
      · next hy => exact hU l ⟨hK, hy⟩
      · exact Set.mem_univ y
    · next hK => exact hK
  let W : X → Set X := fun y => if y ∈ B then Set.univ else Bᶜ
  have hWo : ∀ y, IsOpen (W y) := fun y => by
    dsimp only [W]
    split
    · exact isOpen_univ
    · exact hB.isOpen_compl
  have hWy : ∀ y, y ∈ W y := fun y => by
    dsimp only [W]
    split
    · exact Set.mem_univ y
    · next hy => exact hy
  refine ⟨fun y => (⋂ l, V l y) ∩ W y,
    fun y => (isOpen_iInter_of_finite fun l => hVo l y).inter (hWo y),
    fun y => ⟨Set.mem_iInter.mpr fun l => hVy l y, hWy y⟩, fun L y hLN l hL => ?_⟩
  by_cases hne : (capK hB L).1.Nonempty
  swap
  · refine ⟨0, ?_⟩
    rw [map_zero]
    exact (empty_sections O _ (Set.not_nonempty_iff_eq_empty.mp hne) _).symm
  obtain ⟨x, hxL, hxB⟩ := hne
  have hyB : y ∈ B := by
    by_contra h
    have hx := (hLN hxL).2
    dsimp only [W] at hx
    rw [if_neg h] at hx
    exact hx hxB
  have hyK : y ∈ (K l).1 := by
    by_contra h
    have hx := Set.mem_iInter.mp (hLN hxL).1 l
    dsimp only [V] at hx
    rw [if_neg h] at hx
    exact hx (hL hxL)
  have hLU : L.1 ⊆ (U l : Set X) := fun z hz => by
    have h := Set.mem_iInter.mp (hLN hz).1 l
    dsimp only [V] at h
    rwa [if_pos hyK, if_pos hyB] at h
  refine ⟨DR.DualSheaf.germι (VA.vanishingOpen O ∅) L.1 (U l) hLU (t l), ?_⟩
  change HA.aroundRes (VA.vanishingOpen O ∅) (Set.inter_subset_left : L.1 ∩ B ⊆ L.1)
      (DR.DualSheaf.germι (VA.vanishingOpen O ∅) L.1 (U l) hLU (t l)) =
    HA.aroundRes (VA.vanishingOpen O ∅) (Set.inter_subset_inter_left B hL) (c l)
  rw [← ht l, res_germ]
  exact (res_germ (VA.vanishingOpen O ∅) (Set.inter_subset_inter_left B hL) (U l) (hU l)
    (t l)).symm

variable (p : DR.ClosedPair (VA.orientationSections O ∅)) [CompactSpace ↥p.Y]

/-- Sections vanishing on `p.Y`, viewed among all sections. -/
abbrev relInclusion : (VA.orientationSections O p.Y).Hom (VA.orientationSections O ∅) :=
  HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset p.Y))

abbrev relMap : HA.KArrow (RigidCech.singleK (VA.orientationSections O p.Y))
    (RigidCech.singleK (VA.orientationSections O ∅)) := singleMap (relInclusion O p)

theorem rel_res_zero (K L : KSet X) (h : L ≤ K) (hL : L.1 ⊆ p.Y)
    (a : (VA.orientationSections O p.Y).obj K) :
    (VA.orientationSections O ∅).res K L h ((relInclusion O p).app (op K) a) = 0 := by
  have n : (VA.orientationSections O p.Y).res K L h ≫ (relInclusion O p).app (op L) =
      (relInclusion O p).app (op K) ≫ (VA.orientationSections O ∅).res K L h :=
    (relInclusion O p).naturality (homOfLE h).op
  have e := congrArg (fun f : (VA.orientationSections O p.Y).obj K ⟶
    (VA.orientationSections O ∅).obj L => f a) n
  refine e.symm.trans ?_
  have z : (VA.orientationSections O p.Y).res K L h a = 0 := vanishing_stalk_zero O p.Y L.1 hL _
  change (relInclusion O p).app (op L) ((VA.orientationSections O p.Y).res K L h a) = 0
  rw [z, map_zero]

theorem sg_rel_res_zero (K L : KSet X) (h : L ≤ K) (hL : L.1 ⊆ p.Y) (i : ℤ)
    (x : (sg.obj ((VA.orientationSections O p.Y).obj K)).X i) :
    (sg.map ((VA.orientationSections O ∅).res K L h)).f i
      ((sg.map ((relInclusion O p).app (op K))).f i x) = 0 := by
  rcases sg_rep _ i x with hx | ⟨hi, a, hx⟩
  · rw [hx, map_zero, map_zero]
  · rw [hx]
    erw [sg_map_inv, sg_map_inv, rel_res_zero O p K L h hL, map_zero]

theorem rel_zero (K : KSet X) (i : ℤ)
    (x : ((RigidCech.singleK (VA.orientationSections O p.Y)).obj K).X i) :
    ((capR p.closed (G0 (F := VA.orientationSections O ∅))).app K).f i
      (((relMap O p).app K).f i x) = 0 :=
  sg_rel_res_zero O p K (capK p.closed K) Set.inter_subset_left Set.inter_subset_right i x

theorem rel_exact (K : KSet X) (i : ℤ)
    (y : ((RigidCech.singleK (VA.orientationSections O ∅)).obj K).X i)
    (hy : ((capR p.closed (G0 (F := VA.orientationSections O ∅))).app K).f i y = 0) :
    ∃ x, ((relMap O p).app K).f i x = y :=
  sg_exact ((relInclusion O p).app (op K))
    ((VA.orientationSections O ∅).res K (capK p.closed K) Set.inter_subset_left)
    (fun b hb => inclusion_exact O p.closed K.1 b hb) i y hy

theorem rel_injective (K : KSet X) (i : ℤ) :
    Function.Injective (((relMap O p).app K).f i) :=
  sg_injective _ (inclusion_stalk_injective O _ K.1) i

theorem rel_vanishes :
    kMap (relMap O p) ≫ DR.closedRestriction p = 0 := by
  refine colimit.hom_ext fun V => ?_
  change RigidCech.kCechIn (RigidCech.singleK (VA.orientationSections O p.Y)) V ≫
      kMap (relMap O p) ≫ DR.closedRestriction p =
    RigidCech.kCechIn (RigidCech.singleK (VA.orientationSections O p.Y)) V ≫ 0
  rw [Limits.comp_zero, ← Category.assoc, kCechIn_kMap, Category.assoc, DR.closedRestriction_ι,
    ← Category.assoc]
  have z : (faceMap (relMap O p) (rigidFaces V) (rigidFaces_antitone V)).total ≫
      (DR.traceDatum p V).pullback = 0 := by
    ext n x
    change (DR.traceDatum p V).pullbackMap n
      ((faceMap (relMap O p) (rigidFaces V) (rigidFaces_antitone V)).totalMap n x) = 0
    refine DFinsupp.ext fun q => funext fun T => ?_
    rw [pullbackMap_apply, PullDatum.column_apply]
    split
    swap
    · rfl
    next e =>
    refine (congrArg (fun y => pullSign (rigidIndexMap p.incl) T.val •
      ((DR.traceDatum p V).app T.val).f _ y)
      (faceT_apply (rigidFaces V) (rigidFaces_antitone V) (relMap O p) n x q ⟨_, e⟩)).trans ?_
    change _ • (sg.map ((VA.orientationSections O ∅).res
        (rigidFaces V (T.val.image (rigidIndexMap p.incl)))
        (DR.subspaceMap p.Y (rigidFaces (rigidPull p.incl V) T.val))
        (DR.traceFace p V T.val))).f _
      ((sg.map ((relInclusion O p).app _)).f _ _) = 0
    refine (congrArg (fun y => pullSign (rigidIndexMap p.incl) T.val • y)
      (sg_rel_res_zero O p _ _ (DR.traceFace p V T.val) (by
        rintro _ ⟨y, _, rfl⟩
        exact y.2) _ _)).trans (smul_zero _)
  rw [z, Limits.zero_comp]

theorem rel_thick_vanishes :
    tMap (relMap O p) ≫ DR.CompactDual.RelativeDuality.rhoThick p = 0 := by
  ext n x
  have h : (tr p).f n ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f n
      ((tMap (relMap O p)).f n x)) = 0 := by
    rw [tMap_zero (relMap O p) (capR p.closed _) (rel_zero O p), map_zero]
  rw [rho_tr p]
  exact h

/-- Cochains of the kernel: a cocycle of `capC` killed by `tr` bounds a cochain killed by `tr`. -/
theorem ker_boundary (m : ℤ)
    (z : (thickColim (capC p.closed (G0 (F := VA.orientationSections O ∅)))).X m)
    (hz : (thickColim (capC p.closed (G0 (F := VA.orientationSections O ∅)))).d m (m + 1) z = 0)
    (h : (tr p).f m z = 0) :
    ∃ w, (tr p).f (m - 1) w = 0 ∧
      (thickColim (capC p.closed (G0 (F := VA.orientationSections O ∅)))).d (m - 1) m w = z := by
  obtain ⟨w0, hw0⟩ := tr_boundary p (empty_sections O) m z hz h
  obtain ⟨x, hx, hxd⟩ := tr_lift p (m - 1) ((tr p).f (m - 1) w0)
  have hm : m - 1 + 1 = m := by omega
  have c : (thickColim (G1 p)).d (m - 1) (m - 1 + 1) ((tr p).f (m - 1) w0) = 0 := by
    rw [hm, HA.differential_map_int, hw0, h]
  have c' := hxd c
  rw [hm] at c'
  refine ⟨w0 - x, ?_, ?_⟩
  · rw [map_sub, hx, sub_self]
  · rw [map_sub, hw0, c', sub_zero]

theorem rho_surjective (m : ℤ) (v : (thickColim (G1 p)).X m) :
    ∃ c, (tr p).f m ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f m c) = v := by
  obtain ⟨x, hx, _⟩ := tr_lift p m v
  obtain ⟨c, hc⟩ := capR_surjective p (sections_extend O p.closed) m x
  exact ⟨c, by rw [hc, hx]⟩

/-- A cochain with cocycle restriction and vanishing `ρ` differs from a relative one by a
boundary of a cochain with vanishing `ρ`. -/
theorem rel_correct (m : ℤ)
    (u : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).X m)
    (hu : (thickColim (capC p.closed (G0 (F := VA.orientationSections O ∅)))).d m (m + 1)
      ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f m u) = 0)
    (h : (tr p).f m ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f m u) = 0) :
    ∃ e g, (tr p).f (m - 1)
        ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f (m - 1) e) = 0 ∧
      (tMap (relMap O p)).f m g +
        (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (m - 1) m e = u := by
  obtain ⟨w, hw, hwd⟩ := ker_boundary O p m _ hu h
  obtain ⟨e, he⟩ := capR_surjective p (sections_extend O p.closed) (m - 1) w
  have z : (tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f m
      (u - (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (m - 1) m e) = 0 := by
    rw [map_sub, ← HA.differential_map_int, he, hwd, sub_self]
  obtain ⟨g, hg⟩ := tMap_exact (relMap O p) (capR p.closed _) (rel_exact O p) m _ z
  refine ⟨e, g, by rw [he, hw], ?_⟩
  rw [hg, sub_add_cancel]

theorem rel_thick_quasi :
    HA.isQuasiIso (toFiber (DR.CompactDual.RelativeDuality.rhoThick p) (tMap (relMap O p))
      (rel_thick_vanishes O p)) := by
  have rho : ∀ (m : ℤ) (u : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).X m),
      (DR.CompactDual.RelativeDuality.rhoThick p).f m u =
        (tr p).f m ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f m u) := by
    intro m u
    rw [rho_tr p]
    rfl
  have dι : ∀ (i j : ℤ) (g : (thickColim (RigidCech.singleK (VA.orientationSections O p.Y))).X i),
      (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d i j
          ((tMap (relMap O p)).f i g) =
        (tMap (relMap O p)).f j
          ((thickColim (RigidCech.singleK (VA.orientationSections O p.Y))).d i j g) :=
    fun i j g => HA.differential_map_int _ i j g
  have inj : ∀ m, Function.Injective ((tMap (relMap O p)).f m) :=
    fun m => tMap_injective (relMap O p) (rel_injective O p) m
  apply (HA.quasi_iff_cycle_criteria _).2
  constructor
  · intro n a ha hb
    obtain ⟨b, hb⟩ := hb
    obtain ⟨u, v⟩ := b
    rw [DR.DualTriangle.fiber_d _ (n - 1) n (by omega)] at hb
    have hb1 : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n u =
        (tMap (relMap O p)).f n a := congrArg Prod.fst hb
    have hb2 : (DR.CompactDual.RelativeDuality.rhoThick p).f (n - 1) u -
        (thickColim (G1 p)).d (n - 1 - 1) (n - 1) v = 0 :=
      DR.DualTriangle.move_inj _ _ (congrArg Prod.snd hb)
    obtain ⟨c, hc⟩ := rho_surjective O p (n - 1 - 1) v
    set u' := u - (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d
      (n - 1 - 1) (n - 1) c with hu'
    have h0 : (tr p).f (n - 1)
        ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f (n - 1) u') = 0 := by
      rw [← rho, hu', map_sub, ← HA.differential_map_int, rho (n - 1 - 1) c, hc]
      exact hb2
    have hn : n - 1 + 1 = n := by omega
    have hd : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n u' =
        (tMap (relMap O p)).f n a := by
      rw [hu', map_sub, hb1]
      have z : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n
          ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1 - 1) (n - 1) c)
            = 0 := congrArg (fun f => f c)
        ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d_comp_d
          (n - 1 - 1) (n - 1) n)
      rw [z, sub_zero]
    have h1 : (thickColim (capC p.closed (G0 (F := VA.orientationSections O ∅)))).d (n - 1)
        (n - 1 + 1)
        ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f (n - 1) u') = 0 := by
      rw [hn, HA.differential_map_int, hd]
      exact tMap_zero (relMap O p) (capR p.closed _) (rel_zero O p) n a
    obtain ⟨e, g, _, eg⟩ := rel_correct O p (n - 1) u' h1 h0
    refine ⟨g, inj n ?_⟩
    have k := congrArg ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d
      (n - 1) n) eg
    rw [map_add, dι (n - 1) n g] at k
    have z : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n
        ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1 - 1) (n - 1) e)
          = 0 := congrArg (fun f => f e)
      ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d_comp_d
        (n - 1 - 1) (n - 1) n)
    rw [z, add_zero, hd] at k
    exact k
  · intro n b hb
    obtain ⟨x, y⟩ := b
    rw [DR.DualTriangle.fiber_d _ n (n + 1) rfl] at hb
    have hb1 : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d n (n + 1) x = 0 :=
      congrArg Prod.fst hb
    have hb2 : (DR.CompactDual.RelativeDuality.rhoThick p).f n x -
        (thickColim (G1 p)).d (n - 1) n y = 0 :=
      DR.DualTriangle.move_inj _ _ (congrArg Prod.snd hb)
    obtain ⟨c, hc⟩ := rho_surjective O p (n - 1) y
    set x' := x - (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n c
      with hx'
    have h0 : (tr p).f n
        ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f n x') = 0 := by
      rw [← rho, hx', map_sub, ← HA.differential_map_int, rho (n - 1) c, hc]
      exact hb2
    have hd : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d n (n + 1) x'
        = 0 := by
      rw [hx', map_sub, hb1]
      have z : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d n (n + 1)
          ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n c) = 0 :=
        congrArg (fun f => f c)
          ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d_comp_d
            (n - 1) n (n + 1))
      rw [z, sub_zero]
    have h1 : (thickColim (capC p.closed (G0 (F := VA.orientationSections O ∅)))).d n (n + 1)
        ((tMap (capR p.closed (G0 (F := VA.orientationSections O ∅)))).f n x') = 0 := by
      rw [HA.differential_map_int, hd, map_zero]
    obtain ⟨e, g, he, eg⟩ := rel_correct O p n x' h1 h0
    have hg : (thickColim (RigidCech.singleK (VA.orientationSections O p.Y))).d n (n + 1) g
        = 0 := by
      apply inj (n + 1)
      rw [← dι, map_zero]
      have k := congrArg ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d
        n (n + 1)) eg
      have z : (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d n (n + 1)
          ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n e) = 0 :=
        congrArg (fun f => f e)
          ((thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d_comp_d
            (n - 1) n (n + 1))
      rw [map_add, z, add_zero, hd] at k
      exact k
    refine ⟨g, hg, (c + e, 0), ?_⟩
    rw [DR.DualTriangle.fiber_d _ (n - 1) n (by omega)]
    refine Prod.ext ?_ ?_
    · change (tMap (relMap O p)).f n g +
        (thickColim (RigidCech.singleK (VA.orientationSections O ∅))).d (n - 1) n (c + e) = x
      rw [map_add, add_left_comm, eg, hx', add_sub_cancel]
    · have r : (DR.CompactDual.RelativeDuality.rhoThick p).f (n - 1) (c + e) -
          (thickColim (G1 p)).d (n - 1 - 1) (n - 1) 0 = y := by
        rw [map_zero, sub_zero, map_add, rho (n - 1) c, rho (n - 1) e, he, hc, add_zero]
      change 0 + DR.HomProduct.move (thickColim (G1 p)) _
        ((DR.CompactDual.RelativeDuality.rhoThick p).f (n - 1) (c + e) -
          (thickColim (G1 p)).d (n - 1 - 1) (n - 1) 0) = y
      rw [r, zero_add]
      rfl

theorem rel_quasi :
    HA.isQuasiIso (toFiber (DR.closedRestriction p) (kMap (relMap O p)) (rel_vanishes O p)) := by
  have comm : DR.CompactDual.RelativeDuality.rhoThick p ≫
        SA.alpha (RigidCech.singleK p.source) =
      SA.alpha (RigidCech.singleK (VA.orientationSections O ∅)) ≫ DR.closedRestriction p :=
    rhoThick_alpha p
  have hΨ := DR.DualTriangle.fiberMap_quasi (DR.CompactDual.RelativeDuality.rhoThick p)
    (DR.closedRestriction p) (SA.alpha (RigidCech.singleK (VA.orientationSections O ∅)))
    (SA.alpha (RigidCech.singleK p.source)) comm
    (DR.CompactDual.Alpha.alpha_isQuasiIso _) (DR.CompactDual.Alpha.alpha_isQuasiIso _)
  refine quasi_second (f := SA.alpha (RigidCech.singleK (VA.orientationSections O p.Y)))
    (DR.CompactDual.Alpha.alpha_isQuasiIso _) ?_
  have e : SA.alpha (RigidCech.singleK (VA.orientationSections O p.Y)) ≫
        toFiber (DR.closedRestriction p) (kMap (relMap O p)) (rel_vanishes O p) =
      toFiber (DR.CompactDual.RelativeDuality.rhoThick p) (tMap (relMap O p))
          (rel_thick_vanishes O p) ≫
        DR.fiberMap (DR.CompactDual.RelativeDuality.rhoThick p) (DR.closedRestriction p)
          (SA.alpha (RigidCech.singleK (VA.orientationSections O ∅)))
          (SA.alpha (RigidCech.singleK p.source)) comm := by
    ext n x
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun f : thickColim (RigidCech.singleK (VA.orientationSections O p.Y)) ⟶
        RigidCech.kCech (RigidCech.singleK (VA.orientationSections O ∅)) => f.f n x)
        (tMap_alpha (relMap O p))).symm
    · exact (map_zero ((SA.alpha (RigidCech.singleK p.source)).f (n - 1)).hom).symm
  rw [e]
  exact quasi_comp (rel_thick_quasi O p) hΨ

end Relative

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
