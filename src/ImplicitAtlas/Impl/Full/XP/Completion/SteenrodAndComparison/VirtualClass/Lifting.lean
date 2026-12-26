import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Thick
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedPureComparison.Truncation.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedSelfComparison.Augment

/-!
# The augmentation of a pure K-presheaf into rigid Čech cochains

Purity of the relative virtual cochains, and the quasi-isomorphism
`F(X) → Č•(X; τ_{≥0} F)` through which cochains with values in `H⁰` are lifted to `F(X)`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem quasi_of_bijective {R : Type} [CommRing R] {C D : CochainComplex (ModuleCat.{0} R) ℤ}
    (u : C ⟶ D) (h : ∀ n, Function.Bijective (u.f n)) : HA.isQuasiIso u := by
  apply (HA.quasi_iff_cycle_criteria u).2
  constructor
  · intro n a _ hb
    obtain ⟨b, hb⟩ := hb
    obtain ⟨a', rfl⟩ := (h (n - 1)).2 b
    refine ⟨a', (h n).1 ?_⟩
    rw [← HA.differential_map_int, hb]
  · intro n b hb
    obtain ⟨a, rfl⟩ := (h n).2 b
    refine ⟨a, (h (n + 1)).1 ?_, 0, by rw [map_zero, add_zero]⟩
    rw [← HA.differential_map_int, hb, map_zero]

section Aug
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (G : HA.KComplex R X)

/-- The augmentation into the cochains of one thickening. -/
def augT (a : SA.Thickening X) : G.obj (globalK X) ⟶ thickCech G a :=
  augment (faceSys G (thickFace a) (thickFace_mono a))
    (fun S => G.res (globalK X) (thickFace a S) (Set.subset_univ _))
    (fun _ _ _ => G.res_comp _ _ _ _ _)

theorem augT_step {a b : SA.Thickening X} (h : a ≤ b) : augT G a ≫ thickStep G h = augT G b :=
  augment_pullback _ _ _
    (faceDatum G (thickFace a) (thickFace_mono a) (thickFace b) (thickFace_mono b)
      (PieceLabel.coarse h.choose) (thickFace_coarse h)) _ _ (fun _ => G.res_comp _ _ _ _ _)

theorem augT_in (a b : SA.Thickening X) : augT G a ≫ thickIn G a = augT G b ≫ thickIn G b := by
  obtain ⟨c, ha, hb⟩ := exists_ge_ge a b
  have step : ∀ {a c : SA.Thickening X} (h : a ≤ c),
      augT G a ≫ thickIn G a = augT G c ≫ thickIn G c := by
    intro a c h
    rw [← augT_step G h, Category.assoc,
      show thickStep G h ≫ thickIn G c = thickIn G a from
        colimit.w (thickFunctor G) (homOfLE h)]
  rw [step ha, step hb]

theorem augT_alpha (a : SA.Thickening X) : augT G a ≫ thickIn G a ≫ SA.alpha G = kAug G := by
  rw [thickIn_alpha]
  unfold alphaAt
  rw [← Category.assoc]
  have e : augT G a ≫ (alphaDatum G a (thickCover a) le_rfl).pullback =
      kAugV G (thickCover a) :=
    augment_pullback _ _ _ (alphaDatum G a (thickCover a) le_rfl) _ _
      (fun _ => G.res_comp _ _ _ _ _)
  rw [e, kAugV_in]

theorem relabel {I J : Type} [LinearOrder I] [LinearOrder J]
    (φ : Finset I → KSet X) (hφ : ∀ S T : Finset I, S ⊆ T → (φ T).1 ⊆ (φ S).1)
    (χ : Finset J → KSet X) (hχ : ∀ S T : Finset J, S ⊆ T → (χ T).1 ⊆ (χ S).1)
    (e : I ≃ J) (h1 : ∀ S : Finset I, (φ S).1 ⊆ (χ (S.image e)).1)
    (h2 : ∀ S : Finset J, (χ S).1 ⊆ (φ (S.image e.symm)).1) :
    ∃ P : (faceSys G χ hχ).total ⟶ (faceSys G φ hφ).total, HA.isQuasiIso P ∧
      augment (faceSys G χ hχ) (fun S => G.res (globalK X) (χ S) (Set.subset_univ _))
          (fun _ _ _ => G.res_comp _ _ _ _ _) ≫ P =
        augment (faceSys G φ hφ) (fun S => G.res (globalK X) (φ S) (Set.subset_univ _))
          (fun _ _ _ => G.res_comp _ _ _ _ _) := by
  let P := pb G φ hφ χ hχ e h1
  let Q := pb G χ hχ φ hφ e.symm h2
  have hPQ : P ≫ Q = 𝟙 _ := by
    have hid : ∀ S : Finset J, (χ S).1 ⊆ (χ (S.image (e ∘ e.symm))).1 := by
      intro S
      rw [← Finset.image_image]
      exact (h2 S).trans (h1 _)
    refine (faceDatum_comp G φ hφ χ hχ χ hχ e.symm e (e ∘ e.symm) rfl h2 h1 hid).trans ?_
    exact faceDatum_id G _ _ _ (funext fun v => e.apply_symm_apply v) _
  have hQP : Q ≫ P = 𝟙 _ := by
    have hid : ∀ S : Finset I, (φ S).1 ⊆ (φ (S.image (e.symm ∘ e))).1 := by
      intro S
      rw [← Finset.image_image]
      exact (h1 S).trans (h2 _)
    refine (faceDatum_comp G χ hχ φ hφ φ hφ e e.symm (e.symm ∘ e) rfl h1 h2 hid).trans ?_
    exact faceDatum_id G _ _ _ (funext fun v => e.symm_apply_apply v) _
  refine ⟨P, ?_, augment_pullback _ _ _ (faceDatum G χ hχ φ hφ e h1) _ _
    (fun _ => G.res_comp _ _ _ _ _)⟩
  haveI : IsIso P := ⟨Q, hPQ, hQP⟩
  exact fun q => ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap P q)

theorem augT_quasi (hE : HA.emptyDescent G) (hM : HA.mvDescent G) (a : SA.Thickening X) :
    HA.isQuasiIso (augT G a) := by
  classical
  have : Fintype (PieceLabel a.base) := Fintype.ofFinite _
  set m := Fintype.card (PieceLabel a.base)
  let e : Fin m ≃o PieceLabel a.base := Fintype.orderIsoFinOfCardEq (PieceLabel a.base) rfl
  let C : CompactCover X m :=
    ⟨fun i => thickFace a {e i}, fun x => ⟨e.symm (PieceLabel.of a.base x), by
      refine (mem_thickFace a _ x).mpr fun v hv => ?_
      rw [Finset.mem_singleton.mp hv, e.apply_symm_apply]
      exact subset_closure (a.sub _ (subset_closure (PieceLabel.mem_of a.base x)))⟩⟩
  have hov : ∀ S T : Finset (Fin m), S ⊆ T → (C.overlap T).1 ⊆ (C.overlap S).1 :=
    fun _ _ h => C.overlap_antitone h
  let aug := augment (faceSys G C.overlap hov)
    (fun S => G.res (globalK X) (C.overlap S) (Set.subset_univ _))
    (fun _ _ _ => G.res_comp _ _ _ _ _)
  obtain ⟨P, hP, hfac⟩ := relabel G (thickFace a) (thickFace_mono a) C.overlap hov
    e.symm.toEquiv (fun S x hx i hi => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp
        (show i ∈ S.image e.symm.toEquiv by convert hi)
      refine (mem_thickFace a _ x).mpr fun w hw => ?_
      rw [Finset.mem_singleton.mp hw]
      change x ∈ closure (a.U (e (e.symm v)) : Set X)
      rw [e.apply_symm_apply]
      exact (mem_thickFace a _ x).mp hx v hv) (fun S x hx => by
      refine (mem_thickFace a _ x).mpr fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_thickFace a _ x).mp (hx i hi) _ (Finset.mem_singleton_self _))
  have hor : ∀ (p : ℕ) (i : ℤ) (x : (faceSys G C.overlap hov).Column p i),
      HA.CompactCech.cechHorizontal C G p i x =
        (faceSys G C.overlap hov).horizontal p i x := by
    intro p i x
    funext T
    have key : ∀ (S S' U : Finset (Fin m)), S = S' → ∀ (h : S ⊆ U) (h' : S' ⊆ U)
        (s : S.card = p + 1) (s' : S'.card = p + 1),
        (HA.CompactCech.compactFaceRes C G S U h).f i (x ⟨S, s⟩) =
          ((faceSys G C.overlap hov).map S' U h').f i (x ⟨S', s'⟩) := by
      intro S S' U hS
      subst hS
      intros
      rfl
    rw [FaceSystem.horizontal_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr! 1
    refine key _ _ _ ?_ _ _ _ _
    ext z
    simp only [Finset.mem_erase]
  have coe : ∀ (q : ℤ) (x : (faceSys G C.overlap hov).Cochains q),
      HA.CompactCech.cechD C G q (fun p => x p) =
        fun p => (faceSys G C.overlap hov).cechD q x p := by
    intro q x
    induction x using DirectSum.induction_on with
    | H_zero =>
      have z : (fun p => (0 : (faceSys G C.overlap hov).Cochains q) p) =
          (0 : HA.CompactCech.CechGraded C G q) := rfl
      rw [z, LinearMap.map_zero, LinearMap.map_zero]
      rfl
    | H_plus x y hx hy =>
      have z : (fun p => (x + y) p) = ((fun p => x p : HA.CompactCech.CechGraded C G q) +
          (fun p => y p : HA.CompactCech.CechGraded C G q)) := by
        funext p
        exact DirectSum.add_apply _ _ _
      rw [z, LinearMap.map_add, hx, hy, LinearMap.map_add]
      funext p
      rw [Pi.add_apply, DirectSum.add_apply]
    | H_basic s c =>
      have z : (fun p => (DirectSum.of (fun p => (faceSys G C.overlap hov).Column p
          (q - (p : ℤ))) s c) p) = (Pi.single s c : HA.CompactCech.CechGraded C G q) := by
        funext p
        by_cases h : p = s
        · subst h
          rw [Pi.single_eq_same, DirectSum.of_eq_same]
        · rw [Pi.single_eq_of_ne h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      rw [z, ← DirectSum.lof_eq_of R, (faceSys G C.overlap hov).cechD_lof]
      funext r
      rw [DirectSum.add_apply]
      cases r with
      | zero =>
        rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero s), zero_add]
        funext T
        rw [HA.CompactCech.cechD_zero]
        by_cases h : s = 0
        · subst h
          rw [Pi.single_eq_same, DirectSum.of_eq_same]
          rw [FaceSystem.vertical_apply, pow_zero, one_smul]
          rfl
        · rw [Pi.single_eq_of_ne (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ h]
          exact map_zero _
      | succ r =>
        rw [HA.CompactCech.cechD_succ, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
        have czero : ∀ {i j : ℤ} (h : i = j),
            cast (congrArg (HA.CompactCech.CechColumn C G (r + 1)) h) 0 = 0 := by
          intro i j h
          subst h
          rfl
        congr 1
        · by_cases h : r = s
          · subst h
            rw [Pi.single_eq_same, DirectSum.of_eq_same, FaceSystem.hStep_apply, hor]
          · rw [Pi.single_eq_of_ne h,
              DirectSum.of_eq_of_ne _ _ _ (fun h' => h (Nat.succ_injective h').symm),
              map_zero, czero (by omega)]
        · by_cases h : r + 1 = s
          · subst h
            rw [Pi.single_eq_same, DirectSum.of_eq_same]
            funext T
            rw [FaceSystem.vertical_apply]
            rfl
          · rw [Pi.single_eq_of_ne h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
            funext T
            exact smul_eq_zero_of_right _ (map_zero _)
  let Ψ : (faceSys G C.overlap hov).total ⟶ HA.CompactCech.compactTotal C G :=
    { f := fun q => ModuleCat.ofHom (LinearMap.pi fun p =>
        DirectSum.component R ℕ (fun p => (faceSys G C.overlap hov).Column p (q - (p : ℤ))) p)
      comm' := by
        intro i j h
        rw [ComplexShape.up_Rel] at h
        subst h
        rw [HA.CompactCech.cechTotal_d, FaceSystem.total_d]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact coe i x }
  have hΨ : HA.isQuasiIso Ψ := by
    refine quasi_of_bijective Ψ fun q => ⟨fun x y h => ?_, fun y => ?_⟩
    · exact DFinsupp.ext fun p => congrFun h p
    · let z : (faceSys G C.overlap hov).Cochains q :=
        DFinsupp.mk (Finset.range m) (fun p =>
          (y p.1 : (faceSys G C.overlap hov).Column p.1 (q - (p.1 : ℤ))))
      refine ⟨z, funext fun p => ?_⟩
      change z p = y p
      simp only [z, DFinsupp.mk_apply]
      split
      · rfl
      next h =>
        exact (HA.CompactCech.cechColumn_high C G p _ (by
          rw [Finset.mem_range, not_lt] at h
          exact h) (y p)).symm
  have hcomp : aug ≫ Ψ = HA.CompactCech.cechAugmentation C G := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext p
    change (show (faceSys G C.overlap hov).Cochains q from aug.f q z) p =
      (HA.CompactCech.cechAugmentation C G).f q z p
    have col : ∀ (j : ℤ) (h : q = j),
        augColumn (faceSys G C.overlap hov)
          (fun S => G.res (globalK X) (C.overlap S) (Set.subset_univ _)) q j h z =
        cast (congrArg (HA.CompactCech.CechColumn C G 0) h)
          (show HA.CompactCech.CechColumn C G 0 q from fun T =>
            (G.res (globalK X) (C.overlap T.val) (Set.subset_univ _)).f q z) := by
      intro j h
      subst h
      rfl
    cases p with
    | zero =>
      rw [HA.CompactCech.cechAugmentation_zero]
      change (DirectSum.lof R ℕ (fun p : ℕ => (faceSys G C.overlap hov).Column p (q - (p : ℤ))) 0
        (augColumn (faceSys G C.overlap hov) _ q (q - ((0 : ℕ) : ℤ)) (by omega) z)) 0 = _
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, col]
      rfl
    | succ p =>
      rw [HA.CompactCech.cechAugmentation_succ]
      change (DirectSum.lof R ℕ (fun p : ℕ => (faceSys G C.overlap hov).Column p (q - (p : ℤ))) 0
        (augColumn (faceSys G C.overlap hov) _ q (q - ((0 : ℕ) : ℤ)) (by omega) z)) (p + 1) = 0
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero p).symm]
  have hcech : HA.isQuasiIso (HA.CompactCech.cechAugmentation C G) := fun q =>
    HA.CompactCech.SelfProof.augmentation_bijective G C hE hM q
  have haug : HA.isQuasiIso aug :=
    DR.CompactDual.RelativeDuality.quasi_first hΨ (by rw [hcomp]; exact hcech)
  have e' : augT G a = aug ≫ P := hfac.symm
  rw [e']
  exact DR.CompactDual.RelativeDuality.quasi_comp haug hP

theorem kAug_quasi (hE : HA.emptyDescent G) (hM : HA.mvDescent G) : HA.isQuasiIso (kAug G) := by
  have a0 : SA.Thickening X := Classical.arbitrary _
  have h : HA.isQuasiIso (augT G a0 ≫ thickIn G a0) := by
    apply (HA.quasi_iff_cycle_criteria _).2
    constructor
    · intro n z hz hb
      obtain ⟨w, hw⟩ := hb
      obtain ⟨b, w0, rfl⟩ := tc_rep G (n - 1) w
      obtain ⟨c, h0, hb⟩ := exists_ge_ge a0 b
      have e : (thickIn G c).f n ((augT G c).f n z - (thickCech G c).d (n - 1) n
          ((thickStep G hb).f (n - 1) w0)) = 0 := by
        rw [map_sub, ← HA.differential_map_int, tc_step G hb, hw, sub_eq_zero]
        exact (congrArg (fun f : G.obj (globalK X) ⟶ thickColim G => f.f n z)
          (augT_in G a0 c)).symm
      obtain ⟨c', h', e'⟩ := tc_zero _ _ _ _ e
      rw [map_sub, ← HA.differential_map_int, sub_eq_zero] at e'
      have e'' : (augT G c').f n z = (thickCech G c').d (n - 1) n
          ((thickStep G h').f (n - 1) ((thickStep G hb).f (n - 1) w0)) :=
        (congrArg (fun f : G.obj (globalK X) ⟶ thickCech G c' => f.f n z)
          (augT_step G h')).symm.trans e'
      exact ((HA.quasi_iff_cycle_criteria _).1 (augT_quasi G hE hM c')).1 n z hz ⟨_, e''.symm⟩
    · intro n y hy
      obtain ⟨a, y0, rfl, h0⟩ := tc_cycle G n y hy
      obtain ⟨z, hz, b', hb⟩ :=
        ((HA.quasi_iff_cycle_criteria _).1 (augT_quasi G hE hM a)).2 n y0 h0
      refine ⟨z, hz, (thickIn G a).f (n - 1) b', ?_⟩
      have e : (augT G a0 ≫ thickIn G a0).f n z = (thickIn G a).f n ((augT G a).f n z) :=
        congrArg (fun f : G.obj (globalK X) ⟶ thickColim G => f.f n z) (augT_in G a0 a)
      rw [e, HA.differential_map_int, ← map_add, hb]
  have e : (augT G a0 ≫ thickIn G a0) ≫ SA.alpha G = kAug G := by
    rw [Category.assoc, augT_alpha]
  rw [← e]
  exact DR.CompactDual.RelativeDuality.quasi_comp h (DR.CompactDual.Alpha.alpha_isQuasiIso G)

theorem kAug_natural {F G : HA.KComplex R X} (u : HA.KArrow F G) :
    kAug F ≫ kMap u = u.app (globalK X) ≫ kAug G := by
  change (kAugV F RigidCover.whole ≫ RigidCech.kCechIn F RigidCover.whole) ≫ kMap u =
    u.app (globalK X) ≫ kAugV G RigidCover.whole ≫ RigidCech.kCechIn G RigidCover.whole
  rw [Category.assoc, kCechIn_kMap, ← Category.assoc, ← Category.assoc]
  congr 1
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (faceMap u (rigidFaces RigidCover.whole) (rigidFaces_antitone _)).totalMap q
      (DirectSum.lof R ℕ (fun p : ℕ => (RigidCech.kSystem F RigidCover.whole).Column p
        (q - (p : ℤ))) 0 (augColumn (RigidCech.kSystem F RigidCover.whole)
          (fun S => F.res (globalK X) (rigidFace RigidCover.whole S) (Set.subset_univ _))
          q (q - ((0 : ℕ) : ℤ)) (by omega) z)) =
    DirectSum.lof R ℕ (fun p : ℕ => (RigidCech.kSystem G RigidCover.whole).Column p
      (q - (p : ℤ))) 0 (augColumn (RigidCech.kSystem G RigidCover.whole)
        (fun S => G.res (globalK X) (rigidFace RigidCover.whole S) (Set.subset_univ _))
        q (q - ((0 : ℕ) : ℤ)) (by omega) ((u.app (globalK X)).f q z))
  have col : ∀ (j : ℤ) (h : q = j),
      (faceMap u (rigidFaces RigidCover.whole) (rigidFaces_antitone _)).column 0 j
        (augColumn (RigidCech.kSystem F RigidCover.whole)
          (fun S => F.res (globalK X) (rigidFace RigidCover.whole S) (Set.subset_univ _)) q j h z) =
      augColumn (RigidCech.kSystem G RigidCover.whole)
        (fun S => G.res (globalK X) (rigidFace RigidCover.whole S) (Set.subset_univ _)) q j h
        ((u.app (globalK X)).f q z) := by
    intro j h
    subst h
    funext T
    have n := congrArg (fun f : F.obj (globalK X) ⟶ G.obj (rigidFace RigidCover.whole T.val) =>
      f.f q z) (u.naturality (globalK X) (rigidFace RigidCover.whole T.val) (Set.subset_univ _))
    exact n
  erw [FaceSystem.Hom.totalMap_lof]
  exact congrArg _ (col _ _)

end Aug

/-! ## Purity of the relative virtual cochains -/

section Pure
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
open ImplicitAtlas.Impl.Full.XP.Completion

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

theorem virtualRel_pure (B : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)
    (O : GA.OrientationSystem X R) (hlo : GA.LocallyOrientable B)
    (u : GA.NormalProductLaws B R) (e : GA.OrientationIdentification B R O)
    (he : GA.CompatibleIdentification B R O e) : HA.pureK (virtualRel B R h) := by
  classical
  obtain ⟨θd, hdesc, θ, hdiag, hcont, hcompat⟩ := stalk_data B R h O hlo u e he
  obtain ⟨loc, hzr, hval, hcr⟩ := loc_data B R h O hlo θ hcont hcompat
  have hP := ImplicitAtlas.Impl.Full.VA.PartialPurity.proved X ι d B R h hlo
  have hUc : HA.gluingCover B.regularImage := AbsoluteRelative.regular_cover B
  have hS : ∀ I J x, x ∈ outsideFoot B I J ∪ B.boundary ↔
      x ∈ B.boundary ∨ x ∉ B.regularImage I ∩ B.regularImage J := fun I J x => by
    simp only [outsideFoot, Set.mem_union, Set.mem_compl_iff, or_comm]
  have hF : HA.pureKDiagram (AbsoluteRelative.relK B R h) := fun I J hIJ => (hP I J hIJ).1
  let E := relGluing B R h O hUc loc hzr hcr hS
  obtain ⟨hpure, _⟩ := HA.PureGluingProof.pureGluing R X ι
    B.regularImage hUc (vanishingOpen O B.boundary)
    (AbsoluteRelative.vanishingOpen_sheaf O B.boundary) (AbsoluteRelative.relK B R h)
    (fun a b hab => (hF a b hab).1) hF E
  exact hpure

/-- `F(X) → Č•(X; τ_{≥0}F)` is a quasi-isomorphism for a pure `F`. -/
theorem trunc_aug_quasi {R : Type} [CommRing R] (F : HA.KComplex R X) (hF : HA.pureK F) :
    HA.isQuasiIso (kAug F ≫ kMap (HA.CompactCech.truncArrow F)) := by
  obtain ⟨ht, _, ⟨hE, _, _⟩, _⟩ := ImplicitAtlas.Full.XP.pure_truncation_data R X F hF
  have hM : HA.mvDescent (HA.CompactCech.truncKComplex F) :=
    ((ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).1 (HA.CompactCech.truncArrow F)
      ht).2.1.mp hF.1.2.1
  rw [kAug_natural]
  exact DR.CompactDual.RelativeDuality.quasi_comp (ht (globalK X)) (kAug_quasi _ hE hM)

end Pure

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
