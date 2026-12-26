import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model.Flat

/-!
# Naturality of the comparison along the boundary

The generator restricts to the closed subspace, the pushforward of the pair setup preserves flat
refinements, and the comparison `kappaIso` intertwines the local pushforward with the constant
one (`kappa_push`).  The two index maps over the subspace (the refinement chosen by the lift and
the pulled back partition) are compared on the product with `{0 < 1}`, using cofinality (A.9.6).
-/

noncomputable section

open CategoryTheory TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels
  (unitAdaptation constantLevel constantChainMap)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : ImplicitAtlas.Full.HA.CompactModule ℚ X}
  (p : ImplicitAtlas.Full.DR.ClosedPair F) [CompactSpace ↥p.Y]
  (S : DualSetup F (ModuleCat.of ℚ ℚ))
  (a : F.obj (ImplicitAtlas.Full.VA.fullSupport X))

/-! ## The restricted generator -/

/-- The global section restricted to the subspace. -/
def boundaryGen : p.source.obj (ImplicitAtlas.Full.VA.fullSupport ↥p.Y) :=
  (F.res (ImplicitAtlas.Full.VA.fullSupport X)
    (ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.VA.fullSupport ↥p.Y))
    (Set.subset_univ _)).hom a

/-- The identification of a stalk of `F` with the stalk of its restriction. -/
def restrictStalk (y : ↥p.Y) :
    ImplicitAtlas.Full.HA.compactStalk F y.val →ₗ[ℚ]
      ImplicitAtlas.Full.HA.compactStalk p.source y :=
  (F.res (ImplicitAtlas.Full.DR.pointK y.val)
    (ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.DR.pointK y))
    (show (Subtype.val '' ({y} : Set ↥p.Y)) ⊆ {y.val} from (Set.image_singleton).le)).hom

theorem restrictStalk_bijective (y : ↥p.Y) : Function.Bijective (restrictStalk p y) := by
  let K := ImplicitAtlas.Full.DR.pointK y.val
  let L := ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.DR.pointK y)
  have h1 : L ≤ K := show (Subtype.val '' ({y} : Set ↥p.Y)) ⊆ {y.val} from
    (Set.image_singleton).le
  have h2 : K ≤ L := show ({y.val} : Set X) ⊆ Subtype.val '' ({y} : Set ↥p.Y) from
    (Set.image_singleton).ge
  have e1 : F.res K L h1 ≫ F.res L K h2 = 𝟙 _ := (F.res_comp K L K h1 h2).trans (F.res_id K)
  have e2 : F.res L K h2 ≫ F.res K L h1 = 𝟙 _ := (F.res_comp L K L h2 h1).trans (F.res_id L)
  refine ⟨Function.LeftInverse.injective (g := (F.res L K h2).hom) fun z => ?_,
    Function.RightInverse.surjective (g := (F.res L K h2).hom) fun z => ?_⟩
  · exact ConcreteCategory.congr_hom e1 z
  · exact ConcreteCategory.congr_hom e2 z

theorem germAt_boundary (y : ↥p.Y) :
    germAt (F := p.source) (boundaryGen p a) y = restrictStalk p y (germAt a y.val) := by
  have h1 : ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.DR.pointK y) ≤
      ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.VA.fullSupport ↥p.Y) :=
    (ImplicitAtlas.Full.DR.subspaceMap p.Y).monotone
      (show ({y} : Set ↥p.Y) ⊆ Set.univ from Set.subset_univ _)
  have h2 : (Subtype.val '' ({y} : Set ↥p.Y)) ⊆ {y.val} := (Set.image_singleton).le
  have e1 := ConcreteCategory.congr_hom (F.res_comp (ImplicitAtlas.Full.VA.fullSupport X)
    (ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.VA.fullSupport ↥p.Y))
    (ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.DR.pointK y))
    (Set.subset_univ _) h1) a
  have e2 := ConcreteCategory.congr_hom (F.res_comp (ImplicitAtlas.Full.VA.fullSupport X)
    (ImplicitAtlas.Full.DR.pointK y.val)
    (ImplicitAtlas.Full.DR.subspaceMap p.Y (ImplicitAtlas.Full.DR.pointK y))
    (Set.subset_univ _) h2) a
  exact e1.trans e2.symm

theorem boundaryGen_isGenerator (hgen : IsGenerator a) :
    IsGenerator (F := p.source) (boundaryGen p a) := by
  intro y
  have e : (fun c : ℚ => c • germAt (F := p.source) (boundaryGen p a) y) =
      restrictStalk p y ∘ fun c : ℚ => c • germAt a y.val := by
    funext c
    rw [germAt_boundary]
    exact (map_smul (restrictStalk p y) c (germAt a y.val)).symm
  rw [e]
  exact (restrictStalk_bijective p y).comp (hgen y.val)

/-! ## The pushforward preserves flat refinements -/

variable (T : PairSetup p S)

theorem push_coeff (Q : S.B.Refines) (v : ↥(T.src Q).val.parts) (y : ↥p.Y) (hy : y ∈ v.val)
    (m : ↥(T.sub.B.model (T.sub.B.key (T.src Q) v))) :
    coeffAt S a (S.B.key Q ((T.lift.arrow Q).vertex v)) y.val
        (S.B.incl Q _ (subset_closure (T.lift.over Q v hy))) ((T.lift.push Q).app v m) =
      coeffAt T.sub (boundaryGen p a) (T.sub.B.key (T.src Q) v) y
        (T.sub.B.incl (T.src Q) v (subset_closure hy)) m := by
  have h := T.dual Q v y hy m (germAt a y.val)
  rw [coeffAt_apply, coeffAt_apply, germAt_boundary]
  exact h

theorem src_flat (Q : FlatRefines S a) : Flat T.sub (boundaryGen p a) (T.src Q.val) := by
  intro v x y hx hy
  obtain ⟨z, hz⟩ := AdaptedPartition.vertex_nonempty v hx
  suffices h : ∀ w (hw : w ∈ closure v.val),
      coeffAt T.sub (boundaryGen p a) (T.sub.B.key (T.src Q.val) v) w
          (T.sub.B.incl (T.src Q.val) v hw) =
        coeffAt T.sub (boundaryGen p a) (T.sub.B.key (T.src Q.val) v) z
          (T.sub.B.incl (T.src Q.val) v (subset_closure hz)) by
    rw [h x hx, h y hy]
  intro w hw
  have hsub : v.val ⊆ levelSet T.sub (boundaryGen p a) (T.sub.B.key (T.src Q.val) v)
      (coeffAt T.sub (boundaryGen p a) (T.sub.B.key (T.src Q.val) v) z
        (T.sub.B.incl (T.src Q.val) v (subset_closure hz))) := by
    intro u hu
    refine ⟨T.sub.B.incl (T.src Q.val) v (subset_closure hu), ?_⟩
    apply LinearMap.ext
    intro m
    rw [← push_coeff p S a T Q.val v u hu m, ← push_coeff p S a T Q.val v z hz m]
    exact congrArg (fun f => f ((T.lift.push Q.val).app v m))
      (Q.property ((T.lift.arrow Q.val).vertex v) u.val z.val
        (subset_closure (T.lift.over Q.val v hu)) (subset_closure (T.lift.over Q.val v hz)))
  obtain ⟨_, e⟩ := closure_minimal hsub (levelSet_closed _ _ _ _) hw
  exact e

/-- The index map of the lift, on flat refinements. -/
def srcFlat : FlatRefines S a →o FlatRefines T.sub (boundaryGen p a) :=
  ⟨fun Q => ⟨T.src Q.val, src_flat p S a T Q⟩, fun _ _ h => T.src.mono h⟩

/-! ## Levelwise compatibility -/

variable (hgen : IsGenerator a)

theorem level_push (Q : FlatRefines S a) :
    transportChainMap ℚ (T.lift.push Q.val) ≫ (levelIso S a hgen Q).hom =
      (levelIso T.sub (boundaryGen p a) (boundaryGen_isGenerator p a hgen)
          (srcFlat p S a T Q)).hom ≫ nerveChainMap ℚ (T.lift.arrow Q.val) := by
  rw [levelIso_hom, levelIso_hom]
  have sq : transportChainMap ℚ (T.lift.push Q.val) ≫ transportChainMap ℚ (trivMap S a Q) =
      transportChainMap ℚ (trivMap T.sub (boundaryGen p a) (srcFlat p S a T Q)) ≫
        transportChainMap ℚ (constArrow (T.lift.arrow Q.val)) := by
    let w : TransportMap (T.lift.arrow Q.val) (T.sub.B.transport (T.src Q.val))
        ((unitAdaptation ℚ X).transport (constRef Q.val.val)) :=
      { app := fun v => (T.lift.push Q.val).app v ≫
          (trivMap S a Q).app ((T.lift.arrow Q.val).vertex v)
        naturality := fun v v' g k => by
          have n1 := (T.lift.push Q.val).naturality v v' g k
          have n2 := (trivMap S a Q).naturality _ _ k k
          rw [← Category.assoc, n1, Category.assoc, Category.assoc]
          exact congrArg _ n2 }
    have e1 : transportChainMap ℚ w = transportChainMap ℚ (T.lift.push Q.val) ≫
        transportChainMap ℚ (trivMap S a Q) :=
      transportChainMap_comp ℚ _ _ w (fun _ _ => rfl) (fun x _ => by
        rw [eqToHom_refl, Category.comp_id])
    have e2 : transportChainMap ℚ w =
        transportChainMap ℚ (trivMap T.sub (boundaryGen p a) (srcFlat p S a T Q)) ≫
          transportChainMap ℚ (constArrow (T.lift.arrow Q.val)) := by
      refine transportChainMap_comp ℚ _ _ w (fun _ _ => rfl) (fun v hv => ?_)
      rw [eqToHom_refl, Category.comp_id]
      change (T.lift.push Q.val).app v ≫
          ModuleCat.ofHom (valueCoeff S a Q.val ((T.lift.arrow Q.val).vertex v)) =
        ModuleCat.ofHom (valueCoeff T.sub (boundaryGen p a) (T.src Q.val) v) ≫
          𝟙 (ModuleCat.of ℚ ℚ)
      obtain ⟨z, hz⟩ := hv
      rw [Category.comp_id, valueCoeff_eq Q.property _ z.val (subset_closure (T.lift.over Q.val v hz)),
        valueCoeff_eq (src_flat p S a T Q) v z (subset_closure hz)]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact push_coeff p S a T Q.val v z hz m
    exact e1.symm.trans e2
  rw [← Category.assoc, sq, Category.assoc, constArrow_comm, Category.assoc]

/-! ## Squares of nerve maps -/

theorem nerve_square {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P P' : Pieces Y}
    {Q Q' : Pieces Z} (hP : P ≤ P') (hQ : Q ≤ Q') (b : NerveArrow P Q) (b' : NerveArrow P' Q')
    (f : Y → Z) (hb : ∀ v, Set.MapsTo f v.val (b.vertex v).val)
    (hb' : ∀ v, Set.MapsTo f v.val (b'.vertex v).val) :
    nerveChainMap ℚ (NerveArrow.refine hP) ≫ nerveChainMap ℚ b =
      nerveChainMap ℚ b' ≫ nerveChainMap ℚ (NerveArrow.refine hQ) := by
  rw [← nerveChainMap_comp, ← nerveChainMap_comp]
  apply nerveChainMap_congr
  apply NerveArrow.agree_over _ _ f
  · exact fun w _ hx => hb _ (Pieces.subset_coarseOf hP w hx)
  · exact fun w _ hx => Pieces.subset_coarseOf hQ _ (hb' w hx)

/-- The partitions of the subspace chosen by the lift. -/
def srcPieces : FlatRefines S a →o Pieces ↥p.Y :=
  (flatForget T.sub (boundaryGen p a)).comp (srcFlat p S a T)

/-- The levelwise nerve maps of the lift. -/
def srcArrows : InverseComplex.Hom ((nerveSystem ℚ ↥p.Y).reindex (srcPieces p S a T))
    (nerveFlat S a) where
  app Q := nerveChainMap ℚ (T.lift.arrow Q.val)
  comm {V W} h :=
    nerve_square (show (T.src V.val).val ≤ (T.src W.val).val from T.src.mono h)
      (show V.val.val ≤ W.val.val from h) _ _ p.incl (T.lift.over V.val) (T.lift.over W.val)

theorem push_localToFlat :
    T.lift.pushforward ℚ ≫ localToFlat S a hgen =
      localToFlat T.sub (boundaryGen p a) (boundaryGen_isGenerator p a hgen) ≫
        limitRestriction (nerveFlat T.sub (boundaryGen p a)) (srcFlat p S a T) ≫
        derivedLimitMap (srcArrows p S a T) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext q σ
  exact congrArg (fun m : transportComplex ℚ (T.sub.B.transport (T.src (σ 0).val)) ⟶
      nerveComplex ℚ (σ 0).val.val =>
    m.f (n - q) (x q (T.src.comp ((flatIncl S a).comp σ))))
    (level_push p S a T hgen (σ 0))

/-! ## The two index maps over the subspace -/

theorem srcArrows_homology (i : ℤ) :
    HomologicalComplex.homologyMap (limitRestriction (nerveSystem ℚ ↥p.Y) (srcPieces p S a T) ≫
        derivedLimitMap (srcArrows p S a T)) i =
      HomologicalComplex.homologyMap (steenrodPush ℚ p.incl ≫ constToFlat S a) i := by
  rcases isEmpty_or_nonempty X with hX | hX
  · -- over the empty space every nerve is empty
    congr 1
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext q σ
    have hs : ∀ (P : Pieces X) (m : ℤ), Subsingleton ((nerveComplex ℚ P).X m) := by
      intro P m
      have he : ∀ k, IsEmpty (nerveFaces P k) := fun k => ⟨fun T => hX.elim T.2.2.choose⟩
      match m with
      | .negSucc k =>
        haveI := he (k+1)
        exact inferInstanceAs (Subsingleton (nerveFaces P (k+1) →₀ ℚ))
      | .ofNat 0 =>
        haveI := he 0
        exact inferInstanceAs (Subsingleton (nerveFaces P 0 →₀ ℚ))
      | .ofNat (k+1) =>
        exact nerveComplex_positive ℚ P (Int.ofNat (k+1))
          (show (0 : ℤ) < ((k+1 : ℕ) : ℤ) by omega)
    haveI : Subsingleton (((nerveFlat S a).obj (σ 0)).X (n - q)) := hs (σ 0).val.val (n - q)
    exact Subsingleton.elim _ _
  · let J := FlatRefines S a
    have le_src : ∀ Q : J, Pieces.preimageOrder p.incl (flatForget S a Q) ≤
        srcPieces p S a T Q := by
      intro Q v hv
      rcases v.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · obtain ⟨x0⟩ := hX
        obtain ⟨G, hG, -⟩ := Q.val.val.covers x0
        exact ⟨p.incl ⁻¹' G, (Pieces.mem_comapParts p.incl Q.val.val).mpr ⟨G, hG, rfl⟩,
          Set.empty_subset _⟩
      · exact ⟨p.incl ⁻¹' ((T.lift.arrow Q.val).vertex ⟨v, hv⟩).val,
          (Pieces.mem_comapParts p.incl Q.val.val).mpr
            ⟨_, ((T.lift.arrow Q.val).vertex ⟨v, hv⟩).2, rfl⟩,
          T.lift.over Q.val ⟨v, hv⟩⟩
    let Φ : J × Bool →o Pieces ↥p.Y :=
      ⟨fun z => cond z.2 (srcPieces p S a T z.1)
        (Pieces.preimageOrder p.incl (flatForget S a z.1)), by
        rintro ⟨Q, b⟩ ⟨Q', b'⟩ ⟨h1, h2⟩
        cases b <;> cases b'
        · exact (Pieces.preimageOrder p.incl).mono ((flatForget S a).mono h1)
        · exact ((Pieces.preimageOrder p.incl).mono ((flatForget S a).mono h1)).trans (le_src Q')
        · exact absurd (show true ≤ false from h2) (by decide)
        · exact (srcPieces p S a T).mono h1⟩
    let pr : J × Bool →o J := ⟨Prod.fst, fun _ _ h => h.1⟩
    let ι : Bool → (J →o J × Bool) := fun b => ⟨fun Q => (Q, b), fun _ _ h => ⟨h, le_rfl⟩⟩
    let β : ∀ (Q : J) (b : Bool), NerveArrow (Φ (Q, b)) (flatForget S a Q) := fun Q b =>
      match b with
      | false => NerveArrow.pull p.incl Q.val.val
      | true => T.lift.arrow Q.val
    have hβ : ∀ (Q : J) (b : Bool) v, Set.MapsTo p.incl v.val ((β Q b).vertex v).val := by
      intro Q b
      cases b
      · intro v x hx
        have h : x ∈ p.incl ⁻¹' (Pieces.comapVertex p.incl Q.val.val v).val :=
          (Pieces.preimage_comapVertex p.incl Q.val.val v).symm ▸ hx
        exact h
      · exact T.lift.over Q.val
    let A : InverseComplex.Hom ((nerveSystem ℚ ↥p.Y).reindex Φ) ((nerveFlat S a).reindex pr) :=
      { app := fun z => nerveChainMap ℚ (β z.1 z.2)
        comm := fun {z z'} h =>
          nerve_square (Φ.mono h) (show z.1.val.val ≤ z'.1.val.val from h.1) (β z.1 z.2)
            (β z'.1 z'.2) p.incl (hβ z.1 z.2) (hβ z'.1 z'.2) }
    let g := limitRestriction (nerveSystem ℚ ↥p.Y) Φ ≫ derivedLimitMap A
    let R : Bool → (derivedLimit ((nerveFlat S a).reindex pr) ⟶ derivedLimit (nerveFlat S a)) :=
      fun b => limitRestriction ((nerveFlat S a).reindex pr) (ι b)
    have htrue : limitRestriction (nerveSystem ℚ ↥p.Y) (srcPieces p S a T) ≫
        derivedLimitMap (srcArrows p S a T) = g ≫ R true := by
      apply HomologicalComplex.hom_ext
      intro n
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    have hfalse : steenrodPush ℚ p.incl ≫ constToFlat S a = g ≫ R false := by
      apply HomologicalComplex.hom_ext
      intro n
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    let P := limitRestriction (nerveFlat S a) pr
    have hP : ∀ b, P ≫ R b = 𝟙 _ := by
      intro b
      apply HomologicalComplex.hom_ext
      intro n
      exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
    have dJ : DirectedIndices J := flat_directed S a
    have dJ2 : DirectedIndices (J × Bool) := by
      obtain ⟨⟨Q0⟩, hd⟩ := dJ
      refine ⟨⟨(Q0, true)⟩, fun z z' => ?_⟩
      obtain ⟨Q, h1, h2⟩ := hd z.1 z'.1
      exact ⟨(Q, true), ⟨h1, Bool.le_true _⟩, h2, Bool.le_true _⟩
    haveI : QuasiIso P :=
      ImplicitAtlas.Impl.Full.SA.DerivedLimitCofinality.proved ℚ J (J × Bool) dJ dJ2 pr
        (fun Q => ⟨(Q, false), le_rfl⟩) _
    have hR : HomologicalComplex.homologyMap (R true) i =
        HomologicalComplex.homologyMap (R false) i := by
      refine (cancel_epi (HomologicalComplex.homologyMap P i)).mp ?_
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hP, hP]
    rw [htrue, hfalse, HomologicalComplex.homologyMap_comp g, hR,
      ← HomologicalComplex.homologyMap_comp g]

/-- **Naturality**: the comparison intertwines the local pushforward of the pair with the constant
pushforward of the inclusion. -/
theorem kappa_push (k : ℤ) :
    HomologicalComplex.homologyMap (T.lift.pushforward ℚ) (-k) ≫ (kappaIso S a hgen k).hom =
      (kappaIso T.sub (boundaryGen p a) (boundaryGen_isGenerator p a hgen) k).hom ≫
        HomologicalComplex.homologyMap (steenrodPush ℚ p.incl) (-k) := by
  haveI := constToFlat_quasiIso S a
  refine (cancel_mono (HomologicalComplex.homologyMap (constToFlat S a) (-k))).mp ?_
  rw [Category.assoc, Category.assoc, kappaIso_hom_comp, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, push_localToFlat,
    HomologicalComplex.homologyMap_comp,
    ← kappaIso_hom_comp T.sub (boundaryGen p a) (boundaryGen_isGenerator p a hgen),
    Category.assoc, ← HomologicalComplex.homologyMap_comp]
  have e : constToFlat T.sub (boundaryGen p a) ≫
      limitRestriction (nerveFlat T.sub (boundaryGen p a)) (srcFlat p S a T) ≫
      derivedLimitMap (srcArrows p S a T) =
      limitRestriction (nerveSystem ℚ ↥p.Y) (srcPieces p S a T) ≫
        derivedLimitMap (srcArrows p S a T) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)
  rw [e, srcArrows_homology]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
end
