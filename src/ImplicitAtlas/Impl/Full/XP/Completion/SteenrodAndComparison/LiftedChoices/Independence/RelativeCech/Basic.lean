import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Algebra
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Trace
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Cover
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Germs

/-!
# Relative rigid Čech cochains as a homotopy fibre

For a closed subset `Y` of a compact Hausdorff space, rigid Čech cochains of the
sheaf of orientation sections vanishing on `Y` compare quasi-isomorphically with the
homotopy fibre of the closed restriction of all orientation sections.

The restriction need not be surjective cover by cover.  Both lifting properties are
obtained from a label retraction towards `Y` and the associated prism homotopy.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.SA.RigidCech

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

section Compare

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (O : GA.OrientationSystem X R)
  (P : DR.ClosedPair (VA.orientationSections O ∅)) [CompactSpace ↥P.Y]

/-- The coefficient inclusion of sections vanishing on `Y`. -/
abbrev incl : (VA.orientationSections O P.Y).Hom (VA.orientationSections O ∅) :=
  HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset P.Y))

omit [T2Space X] [CompactSpace ↥P.Y] in
theorem incl_app_injective (K : KSet X) : Function.Injective ((incl O P).app (op K)) :=
  vanishing_injective O P.Y K.1

omit [T2Space X] [CompactSpace ↥P.Y] in
theorem incl_app_surjective (K : KSet X) (h : Disjoint K.1 P.Y) :
    Function.Surjective ((incl O P).app (op K)) :=
  vanishing_surjective O P.Y P.closed K.1 h

omit [T2Space X] [CompactSpace ↥P.Y] in
theorem comparison_injective (n : ℤ) :
    Function.Injective ((kMap (singleMap (incl O P))).f n) := by
  rw [injective_iff_map_eq_zero (((kMap (singleMap (incl O P))).f n).hom)]
  intro z hz
  change (kMap (singleMap (incl O P))).f n z = 0 at hz
  rcases lt_or_ge n 0 with hn | hn
  · exact kc_neg _ hn z
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn⟩
  obtain ⟨V, c, rfl⟩ := kc_rep (VA.orientationSections O P.Y) hp z
  rw [kc_push] at hz
  obtain ⟨W, hW, e⟩ := kc_eq_zero _ V hp _ hz
  rw [← rst_push] at e
  have z : rst hW c = 0 := funext fun S => by
    apply incl_app_injective O P (rigidFace W S.val)
    rw [Pi.zero_apply, map_zero]
    exact congrFun e S
  rw [← kc_refine _ hW, z, map_zero]

/-- Representatives whose coboundary on `Y` is the trace of a cochain on `X`. -/
theorem normalize {k : ℕ} {m : ℤ} (hk : (k : ℤ) = m)
    (y : (DR.compactCech P.source).X m)
    (c : (DR.compactCech (VA.orientationSections O ∅)).X (m + 1))
    (h : (DR.compactCech P.source).d m (m + 1) y = (DR.closedRestriction P).f (m + 1) c) :
    ∃ (V : RigidCover X) (x : Coch P.source (rigidPull P.incl V) k)
      (z : Coch (VA.orientationSections O ∅) V (k + 1)),
      y = kc P.source (rigidPull P.incl V) hk x ∧
      c = kc (VA.orientationSections O ∅) V (show ((k + 1 : ℕ) : ℤ) = m + 1 by omega) z ∧
      cbd x = trace P (enumBy (lab P) (lab_injective P)) V z := by
  set E := enumBy (lab P) (lab_injective P) with hE
  have hk1 : ((k + 1 : ℕ) : ℤ) = m + 1 := by omega
  obtain ⟨W, y₀, rfl⟩ := kc_rep P.source hk y
  obtain ⟨V₀, c₀, rfl⟩ := kc_rep (VA.orientationSections O ∅) hk1 c
  rw [kc_d, closedRestriction_kc P E V₀] at h
  obtain ⟨V₁, h01, hW⟩ := exists_common V₀ P.closed W
  have hW' : W ≤ rigidPull P.incl V₁ := hW
  have h1 : kc P.source (rigidPull P.incl V₁) hk1 (cbd (rst hW' y₀)) =
      kc P.source (rigidPull P.incl V₁) hk1 (trace P E V₁ (rst h01 c₀)) := by
    rw [rst_cbd, kc_refine, trace_rst, kc_refine]
    exact h
  obtain ⟨W', hW'', e⟩ := kc_eq _ _ _ h1
  obtain ⟨V₂, h12, hW2⟩ := exists_common V₁ P.closed W'
  have hW2' : W' ≤ rigidPull P.incl V₂ := hW2
  have a1 : W ≤ rigidPull P.incl V₂ := (hW'.trans hW'').trans hW2'
  have e2 := congrArg (rst hW2') e
  have rr : ∀ {A B C : RigidCover ↥P.Y} (f : A ≤ B) (g : B ≤ C) {p : ℕ}
      (a : Coch P.source A p), rst g (rst f a) = rst (f.trans g) a := by
    intro A B C f g p a
    funext S
    exact res_res _ _ _ _ _ _
  have rr' : ∀ {A B C : RigidCover X} (f : A ≤ B) (g : B ≤ C) {p : ℕ}
      (a : Coch (VA.orientationSections O ∅) A p), rst g (rst f a) = rst (f.trans g) a := by
    intro A B C f g p a
    funext S
    exact res_res _ _ _ _ _ _
  refine ⟨V₂, rst a1 y₀, rst (h01.trans h12) c₀, ?_, ?_, ?_⟩
  · exact (kc_refine _ a1 hk y₀).symm
  · exact (kc_refine _ (h01.trans h12) hk1 c₀).symm
  ·     calc cbd (rst a1 y₀) = rst a1 (cbd y₀) := rst_cbd _ _
      _ = rst hW2' (rst hW'' (cbd (rst hW' y₀))) := by rw [rst_cbd, rr, rr]
      _ = rst hW2' (rst hW'' (trace P E V₁ (rst h01 c₀))) := e2
      _ = rst (rigidPull_mono P.incl h12) (trace P E V₁ (rst h01 c₀)) := by rw [rr]
      _ = trace P E V₂ (rst h12 (rst h01 c₀)) := (trace_rst _ _ _ _).symm
      _ = trace P E V₂ (rst (h01.trans h12) c₀) := by rw [rr']

theorem comparison_lift (l m n : ℤ) (hl : l + 1 = m) (hm : m + 1 = n)
    (y : (DR.compactCech P.source).X m)
    (c : (DR.compactCech (VA.orientationSections O ∅)).X n)
    (h : (DR.compactCech P.source).d m n y = (DR.closedRestriction P).f n c) :
    ∃ (c₀ : (DR.compactCech (VA.orientationSections O ∅)).X m)
      (w : (DR.compactCech P.source).X l),
      y = (DR.closedRestriction P).f m c₀ + (DR.compactCech P.source).d l m w := by
  subst hm
  rcases lt_or_ge m 0 with hneg | hneg
  · refine ⟨0, 0, ?_⟩
    rw [map_zero, map_zero, add_zero]
    exact kc_neg _ hneg y
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hneg⟩
  have hk1 : ((k + 1 : ℕ) : ℤ) = m + 1 := by omega
  obtain ⟨V', x, z, rfl, rfl, hxz⟩ := normalize O P hk y c h
  have ext : ∀ J : Finset ↥P.Y, ∃ U : Opens X,
      (∀ a : X, (∀ r ∈ J, a ∈ closure (V'.U r.1 ∩ P.Y)) → a ∈ U) ∧
      ∀ hc : (J : Finset (RigidIndex ↥P.Y)).card = k + 1,
        ∃ (hU : (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V') J)).1 ⊆ U.1)
          (b : (VA.vanishingOpen O ∅).obj U), germ _ U hU b = x ⟨J, hc⟩ := by
    intro J
    by_cases hc : (J : Finset (RigidIndex ↥P.Y)).card = k + 1
    swap
    · exact ⟨⊤, fun _ _ => trivial, fun h => absurd h hc⟩
    obtain ⟨U, hU, b, hb⟩ := germ_exists (VA.vanishingOpen O ∅) (x ⟨J, hc⟩)
    refine ⟨U, fun a ha => hU ?_, fun _ => ⟨hU, b, hb⟩⟩
    obtain ⟨r₀, hr₀⟩ : J.Nonempty := Finset.card_pos.mp (by
      change 0 < (J : Finset (RigidIndex ↥P.Y)).card
      omega)
    have haY : a ∈ P.Y :=
      closure_minimal Set.inter_subset_right P.closed (ha r₀ hr₀)
    refine ⟨⟨a, haY⟩, fun r hr => ?_, rfl⟩
    change (⟨a, haY⟩ : ↥P.Y) ∈ closure (Subtype.val ⁻¹' V'.U r.1)
    rw [closure_subtype, Subtype.image_preimage_val, Set.inter_comm]
    exact ha r hr
  choose U hmem hgerm using ext
  choose hsub b hb using hgerm
  obtain ⟨g₀, V, le₁, le₂, gmaps, near, sub⟩ :=
    exists_retraction V' P.closed (fun J => (U J).1) (fun J => (U J).2) hmem
  let g : RigidIndex X → RigidIndex X := g₀
  have ref : Refines g V' V := ⟨le₁, le₂⟩
  let gY : RigidIndex ↥P.Y → RigidIndex ↥P.Y := fun a => (⟨g a.1, gmaps a.1 a.2⟩ : ↥P.Y)
  have compat : ∀ a, lab P (gY a) = g (lab P a) := fun _ => rfl
  have refY : Refines gY (rigidPull P.incl V') (rigidPull P.incl V) :=
    ⟨fun a => Set.preimage_mono (le₁ _), fun a => Set.preimage_mono (le₂ _)⟩
  set EY := enumBy (lab P) (lab_injective P) with hEY
  set EX := enumBy (id : RigidIndex X → RigidIndex X) Function.injective_id with hEX
  -- the neighbourhood extension of the alternating values of `x`
  let xt : (K : KSet X) → (Fin (k + 1) → RigidIndex ↥P.Y) →
      (VA.orientationSections O ∅).obj K := fun K t => by
    classical
    exact
      (if h : Function.Injective t ∧
          K.1 ⊆ (U (Finset.univ.image t : Finset (RigidIndex ↥P.Y))).1 then
        sgn t • germ (VA.vanishingOpen O ∅) _ h.2
          (b (Finset.univ.image t : Finset (RigidIndex ↥P.Y)) (by
            rw [Finset.card_image_of_injective _ h.1, Finset.card_univ, Fintype.card_fin]))
      else 0)
  let cX : Coch (VA.orientationSections O ∅) V k := fun T => by
    classical
    exact
      (if h : ∀ a ∈ T.val, g a ∈ P.Y then
        xt (rigidFace V T.val) (fun i => (⟨g (EX.e k T i), h _ (EX.mem k T i)⟩ : ↥P.Y))
      else 0)
  have key : trace P EY V cX =
      pullG (F := P.source) EY (rigidPull P.incl V) gY x := by
    funext S
    set e := EY.e k S with he
    set KY := rigidFace (rigidPull P.incl V) S.val with hKY
    set K := DR.subspaceMap P.Y KY with hK
    have einj : Function.Injective e := EY.inj k S
    have ie : Function.Injective (lab P ∘ e) := (lab_injective P).comp einj
    have card : (Finset.univ.image (lab P ∘ e)).card = k + 1 := by
      rw [Finset.card_image_of_injective _ ie, Finset.card_univ, Fintype.card_fin]
    set T : {T : Finset (RigidIndex X) // T.card = k + 1} := ⟨_, card⟩ with hT
    have mono : StrictMono (lab P ∘ e) := enumBy_mono (lab P) (lab_injective P) k S
    have eX : EX.e k T = lab P ∘ e :=
      enumBy_unique _ _ k T (lab P ∘ e)
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) mono
    have ue : Under V K (lab P ∘ e) := under_trace P V S.val e (EY.mem k S)
    have low : K.1 ⊆ (rigidFace V T.val).1 := ue.face
    have nearT : ∀ a ∈ T.val, g a ∈ P.Y := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact (gY (e i)).2
    have tup : (fun i => (⟨g (EX.e k T i), nearT _ (EX.mem k T i)⟩ : ↥P.Y)) = gY ∘ e :=
      funext fun i => Subtype.ext (congrArg g (congrFun eX i))
    have lhs : trace P EY V cX S =
        sgn e • (VA.orientationSections O ∅).res (rigidFace V T.val) K low
          (xt (rigidFace V T.val) (gY ∘ e)) := by
      change sgn e • val cX K (lab P ∘ e) = _
      refine congrArg (sgn e • ·) ?_
      rw [val_eq cX K (lab P ∘ e) ie T rfl low, sgn_strictMono mono, one_smul]
      refine congrArg _ ?_
      refine (dif_pos nearT).trans ?_
      rw [tup]
    have rhs : pullG (F := P.source) EY (rigidPull P.incl V) gY x S =
        sgn e • val (F := P.source) x KY (gY ∘ e) := rfl
    rw [lhs, rhs]
    refine congrArg (sgn e • ·) ?_
    by_cases ginj : Function.Injective (gY ∘ e)
    swap
    · have z : xt (rigidFace V T.val) (gY ∘ e) = 0 := dif_neg (fun h => ginj h.1)
      rw [z, map_zero, val_of_not_injective _ _ _ ginj]
    set J : Finset (RigidIndex ↥P.Y) := Finset.univ.image (gY ∘ e) with hJ
    have hc : J.card = k + 1 := by
      rw [hJ, Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fin]
    have uY : Under (rigidPull P.incl V') KY (gY ∘ e) :=
      refY.under e S.val (EY.mem k S) (gY ∘ e) (fun i => Or.inr ⟨i, rfl⟩)
    have faceU : (rigidFace V T.val).1 ⊆ (U J).1 := by
      refine sub T.val nearT J (fun r => ?_)
      constructor
      · intro hr
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp
          (show (show RigidIndex ↥P.Y from r) ∈ J from hr)
        exact ⟨lab P (e i), show (show RigidIndex X from lab P (e i)) ∈ T.val from
          Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
      · rintro ⟨a, ha, har⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp
          (show (show RigidIndex X from a) ∈ T.val from ha)
        have : (gY ∘ e) i = r := Subtype.ext har
        exact this ▸ Finset.mem_image_of_mem (gY ∘ e) (Finset.mem_univ i)
    have xv : xt (rigidFace V T.val) (gY ∘ e) =
        sgn (gY ∘ e) • germ (VA.vanishingOpen O ∅) (U J) faceU (b J hc) :=
      dif_pos ⟨ginj, faceU⟩
    have big : (DR.subspaceMap P.Y KY).1 ⊆
        (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V') J)).1 := Set.image_mono uY.face
    rw [val_eq (F := P.source) x KY (gY ∘ e) ginj ⟨J, hc⟩ rfl uY.face, xv, map_zsmul]
    refine congrArg (sgn (gY ∘ e) • ·) ?_
    change HA.aroundRes (VA.vanishingOpen O ∅) low (germ _ (U J) faceU (b J hc)) =
      HA.aroundRes (VA.vanishingOpen O ∅) big (x ⟨J, hc⟩)
    rw [← hb J hc, germ_res, germ_res]
  have xrep : kc P.source (rigidPull P.incl V') hk x =
      kc P.source (rigidPull P.incl V) hk
        (rst (show rigidPull P.incl V' ≤ rigidPull P.incl V from refY.le) x) :=
    (kc_refine _ _ hk x).symm
  have crep : ∀ w : Coch (VA.orientationSections O ∅) V k,
      (DR.closedRestriction P).f m (kc (VA.orientationSections O ∅) V hk w) =
        kc P.source (rigidPull P.incl V) hk (trace P EY V w) :=
    fun w => closedRestriction_kc P EY V hk w
  cases k with
  | zero =>
    have H := homotopy_zero (F := P.source) EY refY x
    rw [hxz, hop_trace P V V' g gY compat ref refY z, ← key] at H
    refine ⟨kc (VA.orientationSections O ∅) V hk (cX - hop EX V g z), 0, ?_⟩
    rw [map_zero, add_zero, crep, xrep, trace_sub, H, sub_sub_cancel]
  | succ k' =>
    have hl' : (k' : ℤ) = l := by omega
    subst hl
    have H := homotopy_succ (F := P.source) EY refY x
    rw [hxz, hop_trace P V V' g gY compat ref refY z, ← key] at H
    refine ⟨kc (VA.orientationSections O ∅) V hk (cX - hop EX V g z),
      -kc P.source (rigidPull P.incl V) hl' (hop (F := P.source) EY (rigidPull P.incl V) gY x), ?_⟩
    have dw : (DR.compactCech P.source).d l (l + 1)
        (kc P.source (rigidPull P.incl V) hl'
          (hop (F := P.source) EY (rigidPull P.incl V) gY x)) =
        kc P.source (rigidPull P.incl V) hk
          (cbd (hop (F := P.source) EY (rigidPull P.incl V) gY x)) := kc_d _ _ hl' _
    rw [map_neg, dw, crep, xrep, trace_sub, ← map_neg, ← map_add]
    refine congrArg _ ?_
    rw [eq_sub_iff_add_eq] at H
    rw [← H]
    abel

theorem push_sub {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    {F F' : HA.CompactModule R Z} (u : F.Hom F') {V : RigidCover Z} {p : ℕ}
    (a b : Coch F V p) : push u (a - b) = push u a - push u b := by
  funext S
  exact map_sub (u.app (op (rigidFace V S.val))).hom _ _

theorem comparison_exact (l m n : ℤ) (hl : l + 1 = m) (hm : m + 1 = n)
    (x : (DR.compactCech (VA.orientationSections O ∅)).X m)
    (hx : (DR.closedRestriction P).f m x = 0)
    (a : (kCech (singleK (VA.orientationSections O P.Y))).X n)
    (ha : (DR.compactCech (VA.orientationSections O ∅)).d m n x =
      (kMap (singleMap (incl O P))).f n a) :
    ∃ (f : (kCech (singleK (VA.orientationSections O P.Y))).X m)
      (w : (DR.compactCech (VA.orientationSections O ∅)).X l),
      (DR.closedRestriction P).f l w = 0 ∧
      x = (kMap (singleMap (incl O P))).f m f +
        (DR.compactCech (VA.orientationSections O ∅)).d l m w := by
  subst hm
  rcases lt_or_ge m 0 with hneg | hneg
  · refine ⟨0, 0, map_zero _, ?_⟩
    rw [map_zero, map_zero, add_zero]
    exact kc_neg _ hneg x
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hneg⟩
  have hk1 : ((k + 1 : ℕ) : ℤ) = m + 1 := by omega
  set EY := enumBy (lab P) (lab_injective P) with hEY
  set EX := enumBy (id : RigidIndex X → RigidIndex X) Function.injective_id with hEX
  obtain ⟨V₁, x₁, rfl⟩ := kc_rep (VA.orientationSections O ∅) hk x
  obtain ⟨V₂, a₂, rfl⟩ := kc_rep (VA.orientationSections O P.Y) hk1 a
  -- a common cover on which the two equations hold for cochains
  have normal : ∃ (V' : RigidCover X) (x' : Coch (VA.orientationSections O ∅) V' k)
      (a' : Coch (VA.orientationSections O P.Y) V' (k + 1)),
      kc (VA.orientationSections O ∅) V₁ hk x₁ = kc (VA.orientationSections O ∅) V' hk x' ∧
      kc (VA.orientationSections O P.Y) V₂ hk1 a₂ =
        kc (VA.orientationSections O P.Y) V' hk1 a' ∧
      cbd x' = push (incl O P) a' ∧ trace P EY V' x' = 0 := by
    have h1 := V₁.le_common_left V₂
    have h2 := V₁.le_common_right V₂
    have e1 : kc (VA.orientationSections O ∅) (V₁.common V₂) hk1 (cbd (rst h1 x₁)) =
        kc (VA.orientationSections O ∅) (V₁.common V₂) hk1
          (push (incl O P) (rst h2 a₂)) := by
      rw [← kc_d _ _ hk, kc_refine, ← kc_push, kc_refine]
      exact ha
    obtain ⟨W₁, hW₁, e2⟩ := kc_eq _ _ _ e1
    have e3 : kc P.source (rigidPull P.incl W₁) hk
        (trace P EY W₁ (rst hW₁ (rst h1 x₁))) = 0 := by
      rw [← closedRestriction_kc, kc_refine, kc_refine]
      exact hx
    obtain ⟨W₂, hW₂, e4⟩ := kc_eq_zero _ _ hk _ e3
    obtain ⟨V', hV', hW₃⟩ := exists_common W₁ P.closed W₂
    have hW₃' : W₂ ≤ rigidPull P.incl V' := hW₃
    refine ⟨V', rst hV' (rst hW₁ (rst h1 x₁)), rst hV' (rst hW₁ (rst h2 a₂)), ?_, ?_, ?_, ?_⟩
    · rw [kc_refine, kc_refine, kc_refine]
    · rw [kc_refine, kc_refine, kc_refine]
    · calc cbd (rst hV' (rst hW₁ (rst h1 x₁)))
            = rst hV' (rst hW₁ (cbd (rst h1 x₁))) := by rw [rst_cbd, rst_cbd]
        _ = rst hV' (rst hW₁ (push (incl O P) (rst h2 a₂))) := congrArg (rst hV') e2
        _ = push (incl O P) (rst hV' (rst hW₁ (rst h2 a₂))) := by simp only [rst_push]
    · rw [trace_rst]
      have rr : rst (rigidPull_mono P.incl hV') (trace P EY W₁ (rst hW₁ (rst h1 x₁))) =
          rst hW₃' (rst hW₂ (trace P EY W₁ (rst hW₁ (rst h1 x₁)))) := by
        funext S
        exact (res_res _ _ _ _ _ _).symm
      rw [rr, e4]
      funext S
      exact map_zero _
  obtain ⟨V', x', a', ex, ea, hcbd, htr⟩ := normal
  rw [ex]
  have vanish : ∀ J : Finset ↥P.Y, ∃ U : Opens X,
      (∀ z : X, (∀ r ∈ J, z ∈ closure (V'.U r.1 ∩ P.Y)) → z ∈ U) ∧
      ∀ hc : (J.image (lab P) : Finset (RigidIndex X)).card = k + 1,
        ∀ (K : KSet X) (h : K.1 ⊆ (rigidFace V' (J.image (lab P) : Finset (RigidIndex X))).1), K.1 ⊆ U.1 →
          (VA.orientationSections O ∅).res (rigidFace V' (J.image (lab P) : Finset (RigidIndex X))) K h
            (x' ⟨J.image (lab P), hc⟩) = 0 := by
    intro J
    by_cases hc : (J.image (lab P) : Finset (RigidIndex X)).card = k + 1
    swap
    · exact ⟨⊤, fun _ _ => trivial, fun h => absurd h hc⟩
    have hcJ : (J : Finset (RigidIndex ↥P.Y)).card = k + 1 := by
      rw [← hc]
      exact (Finset.card_image_of_injective _ (lab_injective P)).symm
    set S : {S : Finset (RigidIndex ↥P.Y) // S.card = k + 1} := ⟨J, hcJ⟩ with hS
    set e := EY.e k S with he
    set KY := rigidFace (rigidPull P.incl V') S.val with hKY
    have einj : Function.Injective e := EY.inj k S
    have ie : Function.Injective (lab P ∘ e) := (lab_injective P).comp einj
    have img : Finset.univ.image (lab P ∘ e) = J.image (lab P) := by
      rw [← Finset.image_image]
      exact congrArg (Finset.image (lab P)) (EY.image k S)
    have mono : StrictMono (lab P ∘ e) := enumBy_mono (lab P) (lab_injective P) k S
    have ue : Under V' (DR.subspaceMap P.Y KY) (lab P ∘ e) :=
      under_trace P V' S.val e (EY.mem k S)
    have low : (DR.subspaceMap P.Y KY).1 ⊆ (rigidFace V' (J.image (lab P) : Finset (RigidIndex X))).1 := by
      rw [← img]
      exact ue.face
    have zero : (VA.orientationSections O ∅).res (rigidFace V' (J.image (lab P) : Finset (RigidIndex X)))
        (DR.subspaceMap P.Y KY) low (x' ⟨J.image (lab P), hc⟩) = 0 := by
      have t : sgn e • val x' (DR.subspaceMap P.Y KY) (lab P ∘ e) = 0 := congrFun htr S
      rw [val_eq x' _ (lab P ∘ e) ie ⟨_, hc⟩ img low, sgn_strictMono mono, one_smul] at t
      have t' := congrArg (sgn e • ·) t
      simp only [smul_smul, smul_zero] at t'
      rwa [sgn_mul_self einj, one_smul] at t'
    obtain ⟨U, hU, b, hb⟩ := germ_exists (VA.vanishingOpen O ∅) (x' ⟨J.image (lab P), hc⟩)
    have subU : (DR.subspaceMap P.Y KY).1 ⊆ U.1 := low.trans hU
    have zg : germ (VA.vanishingOpen O ∅) U subU b = 0 := by
      rw [← germ_res (VA.vanishingOpen O ∅) low U hU b, hb]
      exact zero
    obtain ⟨W, hW, hWU, eW⟩ := (germ_eq_zero _ _ _ _).mp zg
    refine ⟨W, fun z hz => hW ?_, fun _ K h hKW => ?_⟩
    · obtain ⟨r₀, hr₀⟩ : J.Nonempty := Finset.card_pos.mp (by
        change 0 < (J : Finset (RigidIndex ↥P.Y)).card
        omega)
      have hzY : z ∈ P.Y := closure_minimal Set.inter_subset_right P.closed (hz r₀ hr₀)
      refine ⟨⟨z, hzY⟩, fun r hr => ?_, rfl⟩
      change (⟨z, hzY⟩ : ↥P.Y) ∈ closure (Subtype.val ⁻¹' V'.U r.1)
      rw [closure_subtype, Subtype.image_preimage_val, Set.inter_comm]
      exact hz r hr
    · change HA.aroundRes (VA.vanishingOpen O ∅) h (x' ⟨J.image (lab P), hc⟩) = 0
      rw [← hb, germ_res, ← germ_restrict (VA.vanishingOpen O ∅) (h.trans hU) hKW hWU b, eW,
        germ_zero]
  choose U hmem hzero using vanish
  obtain ⟨g₀, V, le₁, le₂, gmaps, near, sub⟩ :=
    exists_retraction V' P.closed (fun J => (U J).1) (fun J => (U J).2) hmem
  let g : RigidIndex X → RigidIndex X := g₀
  have ref : Refines g V' V := ⟨le₁, le₂⟩
  let gY : RigidIndex ↥P.Y → RigidIndex ↥P.Y := fun z => (⟨g z.1, gmaps z.1 z.2⟩ : ↥P.Y)
  have compat : ∀ z, lab P (gY z) = g (lab P z) := fun _ => rfl
  have refY : Refines gY (rigidPull P.incl V') (rigidPull P.incl V) :=
    ⟨fun z => Set.preimage_mono (le₁ _), fun z => Set.preimage_mono (le₂ _)⟩
  have lift : ∀ T : {T : Finset (RigidIndex X) // T.card = k + 1},
      ∃ f : (VA.orientationSections O P.Y).obj (rigidFace V T.val),
        (incl O P).app (op (rigidFace V T.val)) f = pullG EX V g x' T := by
    intro T
    by_cases dis : Disjoint (rigidFace V T.val).1 P.Y
    · exact incl_app_surjective O P _ dis _
    refine ⟨0, ?_⟩
    rw [map_zero]
    have nearT : ∀ z ∈ T.val, g z ∈ P.Y :=
      near T.val (Set.not_disjoint_iff_nonempty_inter.mp dis)
    set e := EX.e k T with he
    change 0 = sgn e • val x' (rigidFace V T.val) (g ∘ e)
    by_cases ginj : Function.Injective (g ∘ e)
    swap
    · rw [val_of_not_injective _ _ _ ginj, smul_zero]
    have memT : ∀ i, e i ∈ T.val := fun i => EX.mem k T i
    obtain ⟨J, hJ⟩ : ∃ J : Finset ↥P.Y, ∀ r : ↥P.Y, r ∈ J ↔ ∃ i, g (e i) = r.1 := by
      classical
      refine ⟨Finset.univ.image (fun i => (⟨g (e i), nearT _ (memT i)⟩ : ↥P.Y)), fun r => ?_⟩
      simp [Subtype.ext_iff]
    have imgJ : (J.image (lab P) : Finset (RigidIndex X)) = Finset.univ.image (g ∘ e) := by
      ext z
      constructor
      · intro hz
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨i, hi⟩ := (hJ r).mp hr
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      · intro hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨⟨g (e i), nearT _ (memT i)⟩, (hJ _).mpr ⟨i, rfl⟩, rfl⟩
    have hc : (J.image (lab P) : Finset (RigidIndex X)).card = k + 1 := by
      rw [imgJ, Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fin]
    have uX : Under V' (rigidFace V T.val) (g ∘ e) :=
      ref.under e T.val memT (g ∘ e) (fun i => Or.inr ⟨i, rfl⟩)
    have faceV : (rigidFace V T.val).1 ⊆ (rigidFace V' (J.image (lab P) : Finset (RigidIndex X))).1 := by
      rw [imgJ]
      exact uX.face
    have faceU : (rigidFace V T.val).1 ⊆ (U J).1 := by
      refine sub T.val nearT J (fun r => ?_)
      rw [hJ]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e i, memT i, hi⟩
      · rintro ⟨z, hz, hzr⟩
        have hz' : (show RigidIndex X from z) ∈ Finset.univ.image e := by
          rw [EX.image k T]
          exact hz
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz'
        exact ⟨i, (congrArg g hi).trans hzr⟩
    rw [val_eq x' _ (g ∘ e) ginj ⟨_, hc⟩ imgJ.symm faceV, hzero J hc _ faceV faceU,
      smul_zero, smul_zero]
  choose f hf using lift
  have pf : push (incl O P) (show Coch (VA.orientationSections O P.Y) V k from f) =
      pullG EX V g x' := funext hf
  cases k with
  | zero =>
    have H := homotopy_zero (F := VA.orientationSections O ∅) EX ref x'
    rw [hcbd, hop_push, ← pf] at H
    have e : rst (show V' ≤ V from ref.le) x' = push (incl O P) (f - hop EX V g a') := by
      rw [push_sub, H, sub_sub_cancel]
    refine ⟨kc (VA.orientationSections O P.Y) V hk (f - hop EX V g a'), 0, map_zero _, ?_⟩
    rw [map_zero, add_zero, kc_push, ← e, kc_refine]
  | succ k' =>
    have hl' : (k' : ℤ) = l := by omega
    subst hl
    have H := homotopy_succ (F := VA.orientationSections O ∅) EX ref x'
    rw [hcbd, hop_push, ← pf] at H
    have e : rst (show V' ≤ V from ref.le) x' =
        push (incl O P) (f - hop EX V g a') - cbd (hop EX V g x') := by
      rw [push_sub]
      rw [eq_sub_iff_add_eq] at H
      rw [← H]
      abel
    refine ⟨kc (VA.orientationSections O P.Y) V hk (f - hop EX V g a'),
      -kc (VA.orientationSections O ∅) V hl' (hop EX V g x'), ?_, ?_⟩
    · have zero : hop (F := P.source) EY (rigidPull P.incl V) gY
          (0 : Coch P.source (rigidPull P.incl V') (k' + 1)) = 0 := by
        funext S
        unfold hop
        have v : val (0 : Coch P.source (rigidPull P.incl V') (k' + 1))
            (rigidFace (rigidPull P.incl V) S.val) = fun _ => 0 := by
          funext t
          unfold val
          split_ifs
          · rw [Pi.zero_apply, map_zero, smul_zero]
          · rfl
        rw [v]
        have z := prism_map gY
          (0 : P.source.obj (rigidFace (rigidPull P.incl V) S.val) →+
            P.source.obj (rigidFace (rigidPull P.incl V) S.val))
          (k' + 1) (fun _ => 0) (EY.e k' S)
        simp only [AddMonoidHom.zero_apply] at z
        rw [← z, smul_zero]
        rfl
      have t : trace P EY V (hop EX V g x') = 0 := by
        rw [← hop_trace P V V' g gY compat ref refY x', htr]
        exact zero
      have c := closedRestriction_kc P EY V hl' (hop EX V g x')
      rw [t, map_zero] at c
      rw [map_neg, c, neg_zero]
    · have dw : (DR.compactCech (VA.orientationSections O ∅)).d l (l + 1)
          (kc (VA.orientationSections O ∅) V hl' (hop EX V g x')) =
          kc (VA.orientationSections O ∅) V hk (cbd (hop EX V g x')) := kc_d _ _ hl' _
      rw [map_neg, dw, kc_push, ← sub_eq_add_neg, ← map_sub, ← e, kc_refine]

end Compare

theorem proved :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (O : GA.OrientationSystem X R)
      (p : DR.ClosedPair (VA.orientationSections O ∅)) [CompactSpace ↥p.Y]
      (hv : kMap (singleMap (HA.alphaToCompactMap
          (VA.coeffInclusion O (Set.empty_subset p.Y)))) ≫ DR.closedRestriction p = 0),
      HA.isQuasiIso (toFiber (DR.closedRestriction p)
        (kMap (singleMap (HA.alphaToCompactMap
          (VA.coeffInclusion O (Set.empty_subset p.Y))))) hv) := by
  intro R _ X _ _ _ O p _ hv
  exact toFiber_isQuasiIso _ _ hv (comparison_injective O p) (comparison_lift O p)
    (comparison_exact O p)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
