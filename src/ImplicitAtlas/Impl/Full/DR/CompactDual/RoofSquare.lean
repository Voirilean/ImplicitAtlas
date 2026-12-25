import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.DR.CompactDual.DualSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.PairSetup
import ImplicitAtlas.Impl.Full.DR.CompactDual.RelativeDuality
import ImplicitAtlas.Impl.Full.DR.CompactDual.ChainDuality
import ImplicitAtlas.Impl.Full.DR.CompactDual.Resolution
import ImplicitAtlas.Impl.Full.DR.CompactDual.KProjective

/-!
# Pardon, Lemma A.9.12: the comparison roof for a closed pair (CD10)

The strict lift of the restriction of cochains is obtained through the mapping cylinder; the
pushforward of Steenrod chains is then strictly dual to that lift, and the roof is
`(localSteenrod R B, localSteenrod R A)` with the identity on the chain side.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace CochainComplex HomologicalComplex

noncomputable section

namespace ImplicitAtlas.Full.DR.CompactDual.RoofSquare

open ImplicitAtlas.Full ImplicitAtlas.Full.DR ImplicitAtlas.Full.DR.HomProduct

variable {R : Type} [CommRing R]

/-- The roof between the pushforward of Steenrod chains and the dual of a strict projective
lift of the restriction of cochains. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.OnCompacts R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F) [CompactSpace ↥p.Y],
    ∃ (A : SA.AdaptedPartition R X) (B : SA.AdaptedPartition R ↥p.Y)
      (src : A.Refines →o B.Refines) (L : SA.LocalLift R B A p.incl src),
      A.coeff.presheaf = DR.dualOpenM F M ∧ B.coeff.presheaf = DR.dualOpenM p.source M ∧
      DR.traceOnGerms p A B src L ∧
      ∃ (P : DR.ArrowResolution (DR.closedRestriction p)) (V U : DR.Cochains R)
        (k : V ⟶ U) (l : V ⟶ SA.localSteenrod R B)
        (r : V ⟶ DR.derivedDual P.subspace.source M) (a : U ⟶ SA.localSteenrod R A)
        (b : U ⟶ DR.derivedDual P.ambient.source M)
        (h : k ≫ a = l ≫ L.pushforward R) (g : k ≫ b = r ≫ DR.dualArrow P.lift M),
        HA.isQuasiIso l ∧ HA.isQuasiIso r ∧ HA.isQuasiIso a ∧ HA.isQuasiIso b ∧
        HA.isQuasiIso (SA.relativeConeMap R k (L.pushforward R) l a h) ∧
        HA.isQuasiIso (SA.relativeConeMap R k (DR.dualArrow P.lift M) r b g)

/-! ## Quasi-isomorphisms -/

theorem quasi_of_isIso {C D : DR.Cochains R} (f : C ⟶ D) [IsIso f] : HA.isQuasiIso f :=
  fun q => by
    have : IsIso (HomologicalComplex.homologyMap f q) :=
      (inferInstance : IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
        (ComplexShape.up ℤ) q).map f))
    exact (ConcreteCategory.isIso_iff_bijective _).mp this

theorem quasiIso_of_isQuasiIso {C D : DR.Cochains R} {f : C ⟶ D} (hf : HA.isQuasiIso f) :
    QuasiIso f := by
  refine ⟨fun q => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (hf q)

theorem isQuasiIso_of_quasiIso {C D : DR.Cochains R} {f : C ⟶ D} (hf : QuasiIso f) :
    HA.isQuasiIso f := fun q => by
  have : IsIso (HomologicalComplex.homologyMap f q) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

/-- A map of mapping cones induced by two quasi-isomorphisms is a quasi-isomorphism. -/
theorem coneMap_quasi {A B C D : DR.Cochains R} (i : A ⟶ B) (j : C ⟶ D) (a : A ⟶ C)
    (b : B ⟶ D) (h : i ≫ b = a ≫ j) (ha : HA.isQuasiIso a) (hb : HA.isQuasiIso b) :
    HA.isQuasiIso (SA.relativeConeMap R i j a b h) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  have qa : QuasiIso a := quasiIso_of_isQuasiIso ha
  have qb : QuasiIso b := quasiIso_of_isQuasiIso hb
  let φ := (DerivedCategory.Q (C := ModuleCat.{0} R)).mapTriangle.map
    (mappingCone.triangleMap i j a b h)
  have h1 : IsIso φ.hom₁ := by
    change IsIso ((DerivedCategory.Q (C := ModuleCat.{0} R)).map a)
    infer_instance
  have h2 : IsIso φ.hom₂ := by
    change IsIso ((DerivedCategory.Q (C := ModuleCat.{0} R)).map b)
    infer_instance
  have h3 : IsIso φ.hom₃ :=
    Pretriangulated.isIso₃_of_isIso₁₂ φ
    ((DerivedCategory.mem_distTriang_iff _).mpr ⟨_, _, i, ⟨Iso.refl _⟩⟩)
    ((DerivedCategory.mem_distTriang_iff _).mpr ⟨_, _, j, ⟨Iso.refl _⟩⟩) h1 h2
  intro q
  have hQ : IsIso ((DerivedCategory.Q (C := ModuleCat.{0} R)).map
      (SA.relativeConeMap R i j a b h)) := h3
  have h4 : IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{0} R) q).map
      (SA.relativeConeMap R i j a b h)) := by
    rw [Functor.comp_map]
    infer_instance
  have h5 := (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) q)
    (SA.relativeConeMap R i j a b h)).mp h4
  exact (ConcreteCategory.isIso_iff_bijective _).mp h5

/-- The dual of a deformation retraction is a quasi-isomorphism. -/
theorem quasi_dualArrow {P Q : DR.Cochains R} (p : P ⟶ Q) (i : Q ⟶ P) (h1 : i ≫ p = 𝟙 Q)
    (h2 : DR.Homotopic (p ≫ i) (𝟙 P)) (M : ModuleCat.{0} R) :
    HA.isQuasiIso (DR.dualArrow p M) := by
  have hid : DR.dualArrow p M ≫ DR.dualArrow i M = 𝟙 _ := by
    refine (DR.derivedHomMap_comp p (𝟙 _) i (𝟙 _)).trans ?_
    rw [h1, Category.comp_id, DR.derivedHomMap_id]
  have hx : ∀ (n : ℤ) (x : (DR.derivedDual Q M).X n),
      (DR.dualArrow i M).f n ((DR.dualArrow p M).f n x) = x := fun n x =>
    congrArg (fun φ : DR.derivedDual Q M ⟶ DR.derivedDual Q M => φ.f n x) hid
  apply (HA.quasi_iff_cycle_criteria _).2
  constructor
  · intro n a _ ⟨b, hb⟩
    refine ⟨(DR.dualArrow i M).f (n-1) b, ?_⟩
    rw [d_map, hb]
    exact hx n a
  · intro n b hb
    have hk : n - 1 + 1 = n := by omega
    generalize n - 1 = k at hk ⊢
    subst hk
    refine ⟨(DR.dualArrow i M).f (k+1) b, by rw [d_map, hb, map_zero], ?_⟩
    obtain ⟨s, hs⟩ := h2
    have hd0 : ∀ (u v : ℤ) (x : (DR.coefficientZero M).X u),
        (DR.coefficientZero M).d u v x = 0 := fun u v x => by
      rw [show (DR.coefficientZero M).d u v = 0 from HomologicalComplex.single_obj_d _ _ _ _ _]
      rfl
    have hcyc : ∀ (u : ℤ) (y : P.X u), b (u+1) (P.d u (u+1) y) = 0 := by
      intro u y
      have h := congrFun (show DR.HomProduct.delta P (DR.coefficientZero M) (k+1) b = 0 from by
        have := hb
        rw [show (DR.derivedDual P M).d (k+1) (k+1+1) = _ from DR.derivedHom_d _ _ _] at this
        exact this) u
      have h' := LinearMap.congr_fun h y
      rw [DR.HomProduct.delta_apply, hd0, zero_sub, Pi.zero_apply, LinearMap.zero_apply,
        neg_eq_zero] at h'
      have e := congrArg (fun z => HA.shiftSign R (k+1) • z) h'
      simp only [DR.HomProduct.sign_twice, smul_zero] at e
      have e' := congrArg (DR.HomProduct.move (DR.coefficientZero M)
        (show u + (k+1+1) = u+1+(k+1) by omega)) e
      rw [map_zero] at e'
      have m : ∀ {c d : ℤ} (h : c = d) (h₂ : d = c) (z : (DR.coefficientZero M).X c),
          DR.HomProduct.move (DR.coefficientZero M) h₂
            (DR.HomProduct.move (DR.coefficientZero M) h z) = z := by
        intro c d h h₂ z; subst h; rfl
      rwa [m] at e'
    let b' : DR.HomFamily P (DR.coefficientZero M) k := fun j =>
      HA.shiftSign R k • (DR.HomProduct.move (DR.coefficientZero M)
        (show j-1+(k+1) = j+k by omega)).comp ((b (j-1)).comp (s j (j-1)))
    refine ⟨b', ?_⟩
    rw [show (DR.derivedDual P M).d k (k+1) = _ from DR.derivedHom_d _ _ _]
    change (fun j => (DR.dualArrow p M).f (k+1) ((DR.dualArrow i M).f (k+1) b) j) +
      DR.HomProduct.delta P (DR.coefficientZero M) k b' = b
    funext j
    refine LinearMap.ext fun x => ?_
    change b j (i.f j (p.f j x)) + DR.HomProduct.delta P (DR.coefficientZero M) k b' j x = b j x
    have htr : ∀ (a : ℤ) (e : a = j) (c : ℤ) (h₁ : a + (k+1) = c) (h₂ : j + (k+1) = c)
        (y : P.X (j+1)),
        DR.HomProduct.move (DR.coefficientZero M) h₁ (b a (s (j+1) a y)) =
          DR.HomProduct.move (DR.coefficientZero M) h₂ (b j (s (j+1) j y)) := by
      intro a e c h₁ h₂ y
      subst e
      rfl
    have htd : ∀ (a : ℤ) (e : a + 1 = j) (y : P.X a), b j (P.d a j y) = 0 := by
      intro a e y
      subst e
      exact hcyc a y
    have hdelta : DR.HomProduct.delta P (DR.coefficientZero M) k b' j x =
        -(b j (s (j+1) j (P.d j (j+1) x))) := by
      rw [DR.HomProduct.delta_apply, hd0, zero_sub]
      refine congrArg Neg.neg ?_
      change HA.shiftSign R k • DR.HomProduct.move (DR.coefficientZero M) _
        (HA.shiftSign R k • DR.HomProduct.move (DR.coefficientZero M) _
          (b (j+1-1) (s (j+1) (j+1-1) (P.d j (j+1) x)))) = _
      rw [map_smul, DR.HomProduct.sign_twice]
      have mm : ∀ {c d e : ℤ} (h : c = d) (h₂ : d = e) (z : (DR.coefficientZero M).X c),
          DR.HomProduct.move (DR.coefficientZero M) h₂
            (DR.HomProduct.move (DR.coefficientZero M) h z) =
          DR.HomProduct.move (DR.coefficientZero M) (h.trans h₂) z := by
        intro c d e h h₂ z; subst h; rfl
      rw [mm]
      exact htr (j+1-1) (by omega) _ _ rfl _
    have hx' : x = i.f j (p.f j x) -
        (P.d (j-1) j (s j (j-1) x) + s (j+1) j (P.d j (j+1) x)) := by
      have h := hs j x
      change i.f j (p.f j x) - x = _ at h
      rw [← h]
      abel
    conv_rhs => rw [hx']
    rw [map_sub, map_add, htd (j-1) (by omega), zero_add, hdelta, sub_eq_add_neg]

/-! ## The roof -/

/-- The arrow resolution obtained from a homotopy-commutative square of K-projective models,
through the mapping cylinder of the lift. -/
def cylArrow {P Q A B : DR.Cochains R} (r : A ⟶ B) (res : P ⟶ Q) (a : P ⟶ A) (b : Q ⟶ B)
    (hPk : DR.isKProjective P) (hQk : DR.isKProjective Q) (ha : HA.isQuasiIso a)
    (hb : HA.isQuasiIso b) (k : ∀ i j : ℤ, P.X i →ₗ[R] B.X j)
    (hk : ∀ (i : ℤ) (x : P.X i), (res ≫ b - a ≫ r).f i x =
      B.d (i-1) i (k i (i-1) x) + k (i+1) i (P.d i (i+1) x)) :
    DR.ArrowResolution r :=
  have hs : ∀ (i : ℤ) (x : P.X i), (a ≫ r - res ≫ b).f i x =
      B.d (i-1) i ((fun i j => -(k i j)) i (i-1) x) +
        (fun i j => -(k i j)) (i+1) i (P.d i (i+1) x) := by
    intro i x
    have e : (res ≫ b).f i x - (a ≫ r).f i x =
        B.d (i-1) i (k i (i-1) x) + k (i+1) i (P.d i (i+1) x) := hk i x
    change (a ≫ r).f i x - (res ≫ b).f i x =
      B.d (i-1) i (-(k i (i-1) x)) + -(k (i+1) i (P.d i (i+1) x))
    rw [map_neg, ← neg_add, ← e, neg_sub]
  let b' : DR.DualTriangle.cyl P Q ⟶ B :=
    DR.DualTriangle.cylDesc b (a ≫ r - res ≫ b) (fun i j => -(k i j)) hs
  have hb' : DR.DualTriangle.cylInr P Q ≫ b' = b := by
    ext i y
    change b'.f i ((y, 0, 0) : Q.X i × P.X i × P.X (i+1)) = b.f i y
    simp only [b', DR.DualTriangle.cylDesc_apply, map_zero, add_zero]
  have hl : DR.DualTriangle.cylLift res ≫ b' = a ≫ r := by
    ext i x
    change b'.f i ((res.f i x, x, 0) : Q.X i × P.X i × P.X (i+1)) = (a ≫ r).f i x
    simp only [b', DR.DualTriangle.cylDesc_apply, map_zero, add_zero]
    change b.f i (res.f i x) + ((a ≫ r).f i x - b.f i (res.f i x)) = (a ≫ r).f i x
    exact add_sub_cancel _ _
  have hqb : HA.isQuasiIso b' :=
    RelativeDuality.quasi_second DR.DualTriangle.cylInr_quasi (by rw [hb']; exact hb)
  have hCk : DR.isKProjective (DR.DualTriangle.cyl P Q) := DR.DualTriangle.cyl_kProjective hQk
  { ambient := ⟨P, hPk, a, ha⟩
    subspace := ⟨DR.DualTriangle.cyl P Q, hCk, b', hqb⟩
    lift := DR.DualTriangle.cylLift res
    commute := hl
    projective := DR.DualTriangle.fiber_kProjective _ hPk hCk
    quasi := DR.DualTriangle.fiberMap_quasi _ _ _ _ hl ha hqb }

theorem proved : Statement := by
  intro R _ X _ _ _ F M p _
  have hF : DR.finiteLocalSheaf F := p.coeff
  have hFY : DR.finiteLocalSheaf p.source :=
    ⟨DR.DualSheaf.sheaf_on p.coeff p.closed, DR.DualSheaf.finiteLocal_on p.coeff.2 p.Y⟩
  obtain ⟨S, hS, _⟩ := DualSetup.proved R X F M hF
  obtain ⟨T, hT, _⟩ := PairSetup.proved R X F M p S
  obtain ⟨⟨lam, hlam⟩, _, hqa⟩ := Resolution.proved S hF
  obtain ⟨⟨lamY, hlamY⟩, _, hqb⟩ := Resolution.proved T.sub hFY
  obtain ⟨res, h3, hsq, _⟩ := RelativeDuality.proved p S T (ChainDuality.thetaIso S)
    (ChainDuality.thetaIso T.sub) lam lamY
    (ChainDuality.thetaIso_duality S) (ChainDuality.thetaIso_duality T.sub) hlam hlamY
  have h3' : DR.Homotopic (res ≫ (lamY ≫ SA.alpha (SA.RigidCech.singleK p.source)))
      ((lam ≫ SA.alpha (SA.RigidCech.singleK F)) ≫ DR.closedRestriction p) := h3
  obtain ⟨k, hk⟩ := h3'
  let P : DR.ArrowResolution (DR.closedRestriction p) :=
    cylArrow (DR.closedRestriction p) res _ _ (KProjective.dualSetup_isKProjective S)
      (KProjective.dualSetup_isKProjective T.sub) (hqa lam hlam) (hqb lamY hlamY) k hk
  -- the roof
  let pr := DR.DualTriangle.cylProj (SA.complex917 S.B S.frames)
    (SA.complex917 T.sub.B T.sub.frames)
  have hp : DR.DualTriangle.cylLift res ≫ pr = res := by
    ext i x
    rfl
  let r : SA.localSteenrod R T.sub.B ⟶ DR.derivedDual P.subspace.source M :=
    (ChainDuality.thetaIso T.sub).hom ≫ DR.dualArrow pr M
  have hr : HA.isQuasiIso r :=
    RelativeDuality.quasi_comp (quasi_of_isIso (ChainDuality.thetaIso T.sub).hom)
      (quasi_dualArrow pr (DR.DualTriangle.cylInr _ _) DR.DualTriangle.cylInr_proj
        DR.DualTriangle.cylProj_inr M)
  have h : T.lift.pushforward R ≫ 𝟙 (SA.localSteenrod R S.B) =
      𝟙 (SA.localSteenrod R T.sub.B) ≫ T.lift.pushforward R := by
    rw [Category.comp_id, Category.id_comp]
  have g : T.lift.pushforward R ≫ (ChainDuality.thetaIso S).hom = r ≫ DR.dualArrow P.lift M := by
    have e : DR.dualArrow pr M ≫ DR.dualArrow (DR.DualTriangle.cylLift res) M =
        DR.dualArrow res M := by
      refine (DR.derivedHomMap_comp pr (𝟙 _) (DR.DualTriangle.cylLift res) (𝟙 _)).trans ?_
      rw [hp, Category.comp_id]
    exact hsq.trans ((congrArg ((ChainDuality.thetaIso T.sub).hom ≫ ·) e).symm.trans
      (Category.assoc _ _ _).symm)
  refine ⟨S.B, T.sub.B, T.src, T.lift, hS, hT, T.germs, P,
    SA.localSteenrod R T.sub.B, SA.localSteenrod R S.B, T.lift.pushforward R,
    𝟙 _, r, 𝟙 _, (ChainDuality.thetaIso S).hom, h, g, RelativeDuality.quasi_id, hr,
    RelativeDuality.quasi_id, quasi_of_isIso (ChainDuality.thetaIso S).hom, ?_, ?_⟩
  · exact coneMap_quasi _ _ _ _ h RelativeDuality.quasi_id RelativeDuality.quasi_id
  · exact coneMap_quasi _ _ _ _ g hr (quasi_of_isIso (ChainDuality.thetaIso S).hom)

end ImplicitAtlas.Full.DR.CompactDual.RoofSquare

end
