import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech.Colimit
import ImplicitAtlas.Impl.Full.DR.RelativePairing.Restriction

/-!
# The trace of cochains on a closed subset

The closed restriction on rigid Čech cochains is evaluation of the cochain on the
image labels.  Written through alternating values it commutes with refinement and,
for compatible label maps and enumerations, with the prism homotopy.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.SA.RigidCech

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech

/-! ## The sign of a relabelling -/

section Sign
variable {I J : Type} [LinearOrder I] [LinearOrder J]

theorem sgn_comp_orderEmb (g : I → J) (hg : Function.Injective g) (S : Finset I) {n : ℕ}
    (h : S.card = n) : sgn (g ∘ S.orderEmbOfFin h) = pullSign g S := by
  set s := S.orderEmbOfFin h with hs
  have e : sgn (g ∘ s) = ∏ x : Fin n × Fin n,
      if x.1 < x.2 ∧ g (s x.2) < g (s x.1) then (-1 : ℤ) else 1 := by
    unfold sgn
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · have ne : g (s i) ≠ g (s j) := fun k => hij.ne (s.injective (hg k))
      rw [if_pos hij]
      unfold eps
      simp only [Function.comp]
      rcases lt_or_gt_of_ne ne with k | k
      · rw [if_pos k, if_neg (fun l => k.asymm l.2)]
      · rw [if_neg k.asymm, if_pos k, if_pos ⟨hij, k⟩]
    · rw [if_neg hij, if_neg (fun k => hij k.1)]
  rw [e, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  unfold pullSign inversions
  congr 1
  refine Finset.card_bij (fun x _ => (s x.1, s x.2)) (fun x hx => ?_) (fun x _ y _ hxy => ?_)
    (fun y hy => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨S.orderEmbOfFin_mem h _, S.orderEmbOfFin_mem h _⟩,
      s.strictMono hx.1, hx.2⟩
  · rw [Prod.mk.injEq] at hxy
    exact Prod.ext (s.injective hxy.1) (s.injective hxy.2)
  · simp only [Finset.mem_filter, Finset.mem_product] at hy
    have mem : ∀ a ∈ S, ∃ i, s i = a := fun a ha => by
      have : a ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      exact this
    obtain ⟨i, hi⟩ := mem _ hy.1.1
    obtain ⟨j, hj⟩ := mem _ hy.1.2
    refine ⟨(i, j), ?_, Prod.ext hi hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨s.lt_iff_lt.mp ?_, ?_⟩
    · rw [hi, hj]
      exact hy.2.1
    · rw [hi, hj]
      exact hy.2.2

theorem exists_perm {n : ℕ} (t u : Fin n → I) (ht : Function.Injective t)
    (hu : Function.Injective u) (h : Finset.univ.image u = Finset.univ.image t) :
    ∃ σ : Equiv.Perm (Fin n), u = t ∘ σ := by
  have mem : ∀ i, ∃ j, t j = u i := fun i => by
    have : u i ∈ Finset.univ.image t := h ▸ Finset.mem_image_of_mem u (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
    exact ⟨j, hj⟩
  choose σ hσ using mem
  have inj : Function.Injective σ := fun a b k => hu (by rw [← hσ a, ← hσ b, k])
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj), funext fun i => (hσ i).symm⟩

theorem pullSign_eq (g : I → J) (hg : Function.Injective g) (S : Finset I) {n : ℕ}
    (h : S.card = n) (t : Fin n → I) (ht : Function.Injective t)
    (hS : Finset.univ.image t = S) : pullSign g S = sgn t * sgn (g ∘ t) := by
  set s := S.orderEmbOfFin h with hs
  have hs' : Finset.univ.image s = S := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin S h
  obtain ⟨σ, hσ⟩ := exists_perm s t s.injective ht (hS.trans hs'.symm)
  have key := sgn_comp_perm (s : Fin n → I) (g ∘ s) (fun i j => by
    exact ⟨fun k => congrArg g k, fun k => hg k⟩) s.injective σ
  rw [show (g ∘ (s : Fin n → I)) ∘ σ = g ∘ t by rw [hσ]; rfl, ← hσ,
    sgn_strictMono s.strictMono, one_mul, sgn_comp_orderEmb g hg S h] at key
  exact key.symm

end Sign

/-! ## Linearity -/

section Linear
variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
  {F : HA.CompactModule R Z} {V W : RigidCover Z}

theorem val_sub {p : ℕ} (a b : Coch F V p) (K : KSet Z) (t : Fin (p + 1) → RigidIndex Z) :
    val (a - b) K t = val a K t - val b K t := by
  unfold val
  split_ifs with h
  · rw [Pi.sub_apply, map_sub, smul_sub]
  · rw [sub_zero]

theorem cbd_sub {p : ℕ} (a b : Coch F V p) : cbd (a - b) = cbd a - cbd b := by
  funext S
  unfold cbd
  rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.sub_apply, map_sub, smul_sub]

theorem rst_sub (h : V ≤ W) {p : ℕ} (a b : Coch F V p) : rst h (a - b) = rst h a - rst h b := by
  funext S
  exact map_sub _ _ _

theorem rst_cbd (h : V ≤ W) {p : ℕ} (c : Coch F V p) : cbd (rst h c) = rst h (cbd c) := by
  funext S
  change _ = F.res _ _ _ (cbd c S)
  unfold cbd
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul]
  refine congrArg (_ • ·) ?_
  unfold rst
  rw [res_res, res_res]

theorem rst_push {F' : HA.CompactModule R Z} (u : F.Hom F') (h : V ≤ W) {p : ℕ}
    (c : Coch F V p) : push u (rst h c) = rst h (push u c) := by
  funext S
  exact (res_push u _ _ _ _).symm

theorem kc_eq {p : ℕ} {q : ℤ} (hp : (p : ℤ) = q) (a b : Coch F V p)
    (h : kc F V hp a = kc F V hp b) : ∃ (W : RigidCover Z) (hW : V ≤ W), rst hW a = rst hW b := by
  obtain ⟨W, hW, e⟩ := kc_eq_zero F V hp (a - b) (by rw [map_sub, h, sub_self])
  rw [rst_sub, sub_eq_zero] at e
  exact ⟨W, hW, e⟩

end Linear

/-! ## The trace -/

section Trace
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule R X} (P : DR.ClosedPair F) [CompactSpace ↥P.Y]

/-- The inclusion of labels. -/
abbrev lab : RigidIndex ↥P.Y → RigidIndex X := rigidIndexMap P.incl

omit [CompactSpace X] [T2Space X] [CompactSpace ↥P.Y] in
theorem lab_injective : Function.Injective (lab P) := fun _ _ h => Subtype.ext h

theorem under_trace (V : RigidCover X) (S : Finset (RigidIndex ↥P.Y)) {n : ℕ}
    (t : Fin n → RigidIndex ↥P.Y) (ht : ∀ i, t i ∈ S) :
    Under V (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S)) (lab P ∘ t) := by
  rintro i _ ⟨y, hy, rfl⟩
  exact P.incl.continuous.closure_preimage_subset _ (hy (t i) (ht i))

/-- The restriction of a cochain to the closed subset. -/
def trace (E : Enum (RigidIndex ↥P.Y)) (V : RigidCover X) {p : ℕ} (c : Coch F V p) :
    Coch P.source (rigidPull P.incl V) p := fun S =>
  sgn (E.e p S) • val c (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S.val))
    (lab P ∘ E.e p S)

theorem val_trace (E : Enum (RigidIndex ↥P.Y)) (V : RigidCover X) {p : ℕ} (c : Coch F V p)
    (K : KSet ↥P.Y) (t : Fin (p + 1) → RigidIndex ↥P.Y)
    (hu : Under (rigidPull P.incl V) K t) :
    val (F := P.source) (trace P E V c) K t = val c (DR.subspaceMap P.Y K) (lab P ∘ t) := by
  by_cases ht : Function.Injective t
  swap
  · have nt : ¬Function.Injective (lab P ∘ t) := fun h =>
      ht (fun a b k => h (congrArg (lab P) k))
    rw [val_of_not_injective _ K t ht, val_of_not_injective c _ (lab P ∘ t) nt]
  have hc : (Finset.univ.image t).card = p + 1 := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  set S : {S : Finset (RigidIndex ↥P.Y) // S.card = p + 1} := ⟨_, hc⟩ with hS
  set e := E.e p S with he
  have einj : Function.Injective e := E.inj p S
  have eimg : Finset.univ.image e = Finset.univ.image t := E.image p S
  have sub : K.1 ⊆ (rigidFace (rigidPull P.incl V) S.val).1 := hu.face
  have mono : (DR.subspaceMap P.Y K).1 ⊆
      (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S.val)).1 := Set.image_mono sub
  have memS : ∀ i, e i ∈ S.val := fun i => E.mem p S i
  have tmem : ∀ i, t i ∈ S.val := fun i => Finset.mem_image_of_mem t (Finset.mem_univ i)
  have ue := under_trace P V S.val e memS
  have ut : Under V (DR.subspaceMap P.Y K) (lab P ∘ t) := fun i =>
    mono.trans (under_trace P V S.val t tmem i)
  rw [val_eq (F := P.source) (trace P E V c) K t ht S rfl sub]
  change sgn t • F.res _ (DR.subspaceMap P.Y K) mono
    (sgn e • val c (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S.val)) (lab P ∘ e)) = _
  rw [map_zsmul, val_res c _ (DR.subspaceMap P.Y K) mono (lab P ∘ e) ue]
  have ie : Function.Injective (lab P ∘ e) := (lab_injective P).comp einj
  have it : Function.Injective (lab P ∘ t) := (lab_injective P).comp ht
  have imgs : Finset.univ.image (lab P ∘ e) = Finset.univ.image (lab P ∘ t) := by
    rw [← Finset.image_image, ← Finset.image_image, eimg]
  have card : (Finset.univ.image (lab P ∘ t)).card = p + 1 := by
    rw [Finset.card_image_of_injective _ it, Finset.card_univ, Fintype.card_fin]
  have low : (DR.subspaceMap P.Y K).1 ⊆
      (rigidFace V (⟨_, card⟩ : {S : Finset (RigidIndex X) // S.card = p + 1}).val).1 := ut.face
  rw [val_eq c _ (lab P ∘ e) ie ⟨_, card⟩ imgs low, val_eq c _ (lab P ∘ t) it ⟨_, card⟩ rfl low,
    smul_smul, smul_smul]
  refine congrArg (· • _) ?_
  obtain ⟨σ, hσ⟩ := exists_perm t e ht einj eimg
  have key := sgn_comp_perm t (lab P ∘ t)
    (fun i j => ⟨fun k => congrArg (lab P) k, fun k => lab_injective P k⟩) ht σ
  rw [show (lab P ∘ t) ∘ σ = lab P ∘ e by rw [hσ]; rfl, ← hσ] at key
  calc sgn t * sgn e * sgn (lab P ∘ e) = sgn t * (sgn e * sgn (lab P ∘ e)) := mul_assoc _ _ _
    _ = (sgn t * sgn t) * sgn (lab P ∘ t) := by rw [key, mul_assoc]
    _ = sgn (lab P ∘ t) := by rw [sgn_mul_self ht, one_mul]

theorem trace_sub (E : Enum (RigidIndex ↥P.Y)) (V : RigidCover X) {p : ℕ} (a b : Coch F V p) :
    trace P E V (a - b) = trace P E V a - trace P E V b := by
  funext S
  change sgn (E.e p S) • val (a - b) _ _ = sgn (E.e p S) • val a _ _ - sgn (E.e p S) • val b _ _
  rw [val_sub, smul_sub]

theorem trace_rst (E : Enum (RigidIndex ↥P.Y)) {V W : RigidCover X} (h : V ≤ W) {p : ℕ}
    (c : Coch F V p) :
    trace P E W (rst h c) = rst (rigidPull_mono P.incl h) (trace P E V c) := by
  funext S
  have sub : (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl W) S.val)).1 ⊆
      (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S.val)).1 :=
    Set.image_mono (rigidCompactFace_refine (rigidPull_mono P.incl h) S.val)
  change sgn (E.e p S) • val (rst h c) _ (lab P ∘ E.e p S) =
    F.res _ (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl W) S.val)) sub
      (sgn (E.e p S) • val c (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S.val))
        (lab P ∘ E.e p S))
  rw [map_zsmul, val_res c _ _ sub _ (under_trace P V S.val _ (E.mem p S)),
    val_rst h c _ _ (under_trace P W S.val _ (E.mem p S))]

/-- The pullback along the inclusion of the closed subset is the trace. -/
theorem traceDatum_ee (E : Enum (RigidIndex ↥P.Y)) (V : RigidCover X) {p : ℕ} {q : ℤ}
    (hp : (p : ℤ) = q) (c : Coch F V p) :
    (DR.traceDatum P V).pullback.f q (ee F V hp c) =
      ee P.source (rigidPull P.incl V) hp (trace P E V c) := by
  rw [ee_apply]
  refine (PullDatum.pullback_lof (DR.traceDatum P V) q p _).trans ?_
  rw [ee_apply]
  refine congrArg _ (funext fun S => ?_)
  rw [PullDatum.column_apply]
  have card : (S.val.image (lab P)).card = p + 1 :=
    (Finset.card_image_of_injective _ (lab_injective P)).trans S.property
  rw [dif_pos card]
  have step : ((DR.traceDatum P V).app S.val).f (q - (p : ℤ))
      (sx (F.obj (rigidFace V (S.val.image (lab P) : Finset (RigidIndex X)))) (q - (p : ℤ)) (by omega)
        (c ⟨_, card⟩)) =
      sx (P.source.obj (rigidFace (rigidPull P.incl V) S.val)) (q - (p : ℤ)) (by omega)
        (F.res (rigidFace V (S.val.image (lab P) : Finset (RigidIndex X)))
          (DR.subspaceMap P.Y (rigidFace (rigidPull P.incl V) S.val))
          (DR.traceFace P V S.val) (c ⟨_, card⟩)) :=
    sx_map (F.res _ _ _) _ _ _
  refine (congrArg (pullSign (lab P) S.val • ·) step).trans ?_
  refine (map_zsmul _ _ _).symm.trans (congrArg _ ?_)
  have einj := E.inj p S
  have eimg := E.image p S
  have ie : Function.Injective (lab P ∘ E.e p S) := (lab_injective P).comp einj
  have imgs : Finset.univ.image (lab P ∘ E.e p S) = S.val.image (lab P) := by
    rw [← Finset.image_image, eimg]
  unfold trace
  rw [val_eq c _ (lab P ∘ E.e p S) ie ⟨_, card⟩ imgs (DR.traceFace P V S.val), smul_smul,
    pullSign_eq (lab P) (lab_injective P) S.val S.property (E.e p S) einj eimg]

theorem closedRestriction_kc (E : Enum (RigidIndex ↥P.Y)) (V : RigidCover X) {p : ℕ} {q : ℤ}
    (hp : (p : ℤ) = q) (c : Coch F V p) :
    (DR.closedRestriction P).f q (kc F V hp c) =
      kc P.source (rigidPull P.incl V) hp (trace P E V c) := by
  rw [kc_apply, kc_apply, ← traceDatum_ee P E V hp c]
  exact ConcreteCategory.congr_hom
    (congrArg (fun m => m.f q) (DR.closedRestriction_ι P V)) (ee F V hp c)

/-- The trace commutes with the prism homotopy for compatible label maps. -/
theorem hop_trace (V V' : RigidCover X) (g : RigidIndex X → RigidIndex X)
    (gY : RigidIndex ↥P.Y → RigidIndex ↥P.Y) (hg : ∀ l, lab P (gY l) = g (lab P l))
    (ref : Refines g V' V) (refY : Refines gY (rigidPull P.incl V') (rigidPull P.incl V))
    {p : ℕ} (c : Coch F V' (p + 1)) :
    hop (F := P.source) (enumBy (lab P) (lab_injective P)) (rigidPull P.incl V) gY
        (trace P (enumBy (lab P) (lab_injective P)) V' c) =
      trace P (enumBy (lab P) (lab_injective P)) V
        (hop (enumBy (id : RigidIndex X → RigidIndex X) Function.injective_id) V g c) := by
  set EY := enumBy (lab P) (lab_injective P) with hEY
  set EX := enumBy (id : RigidIndex X → RigidIndex X) Function.injective_id with hEX
  funext S
  set e := EY.e p S with he
  set KY := rigidFace (rigidPull P.incl V) S.val with hKY
  set K := DR.subspaceMap P.Y KY with hK
  have einj : Function.Injective e := EY.inj p S
  have ie : Function.Injective (lab P ∘ e) := (lab_injective P).comp einj
  have card : (Finset.univ.image (lab P ∘ e)).card = p + 1 := by
    rw [Finset.card_image_of_injective _ ie, Finset.card_univ, Fintype.card_fin]
  set T : {T : Finset (RigidIndex X) // T.card = p + 1} := ⟨_, card⟩ with hT
  have mono : StrictMono (lab P ∘ e) := enumBy_mono (lab P) (lab_injective P) p S
  have eX : EX.e p T = lab P ∘ e :=
    enumBy_unique _ _ p T (lab P ∘ e) (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
      mono
  have ue : Under V K (lab P ∘ e) := under_trace P V S.val e (EY.mem p S)
  have low : K.1 ⊆ (rigidFace V T.val).1 := ue.face
  have lhs : hop (F := P.source) EY (rigidPull P.incl V) gY (trace P EY V' c) S =
      sgn e • prism g (p + 1) (val c K) (lab P ∘ e) := by
    change sgn e • prism gY (p + 1) (val (F := P.source) (trace P EY V' c) KY) e = _
    refine congrArg (sgn e • ·) ?_
    rw [← prism_reindex g gY (lab P) hg (p + 1) (val c K) e]
    refine prism_congr gY _ _ _ _ fun v hv => ?_
    exact val_trace P EY V' c KY v (refY.under e S.val (EY.mem p S) v hv)
  have rhs : trace P EY V (hop EX V g c) S =
      sgn e • prism g (p + 1) (val c K) (lab P ∘ e) := by
    change sgn e • val (hop EX V g c) K (lab P ∘ e) = _
    refine congrArg (sgn e • ·) ?_
    rw [val_eq (hop EX V g c) K (lab P ∘ e) ie T rfl low]
    change sgn (lab P ∘ e) • F.res _ K low
      (sgn (EX.e p T) • prism g (p + 1) (val c (rigidFace V T.val)) (EX.e p T)) = _
    rw [eX, sgn_strictMono mono, one_smul, one_smul]
    let φ : F.obj (rigidFace V T.val) →+ F.obj K :=
      (F.res (rigidFace V T.val) K low).hom.toAddMonoidHom
    refine (prism_map g φ _ _ _).trans (prism_congr g _ _ _ _ fun v hv => ?_)
    exact val_res c _ _ low v (ref.under (lab P ∘ e) T.val
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) v hv)
  exact lhs.trans rhs.symm

end Trace

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LiftedChoices.Independence.RelativeCech
