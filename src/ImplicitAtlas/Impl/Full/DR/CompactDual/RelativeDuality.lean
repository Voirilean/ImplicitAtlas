import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.CompactDual.ChainDuality
import ImplicitAtlas.Impl.Full.DR.CompactDual.Resolution
import ImplicitAtlas.Impl.Full.DR.CompactDual.KProjective
import ImplicitAtlas.Impl.Full.DR.DualTriangle.Proof
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Closed

/-!
# The derived duality of a closed pair (Pardon, Lemma A.9.12 and A.9.11–A.9.12)

For a closed subspace `Y ⊆ X` the lift `res` of the restriction of cochains is the map of
homotopy colimits induced by the signed pullback of the frame Čech complexes along the pieces of
the source refinements.  Duality turns the pushforward of Steenrod chains into the dual of `res`,
`res` lifts the restriction of compact cochains up to homotopy, and the homotopy fibre of `res`
is a K-projective model of the homotopy fibre of the restriction.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.RelativeDuality

open ImplicitAtlas.Full ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R]

/-! ## Homotopy algebra -/

section Algebra

variable {P Q A B : DR.Cochains R}

theorem htp_comp_left {f g : P ⟶ Q} (k : A ⟶ P) (h : DR.Homotopic f g) :
    DR.Homotopic (k ≫ f) (k ≫ g) := by
  unfold DR.Homotopic at h ⊢
  rw [← Preadditive.comp_sub]
  exact DR.nullChain_comp_left k h

theorem htp_comp_right {f g : P ⟶ Q} (h : DR.Homotopic f g) (k : Q ⟶ A) :
    DR.Homotopic (f ≫ k) (g ≫ k) := by
  unfold DR.Homotopic at h ⊢
  rw [← Preadditive.sub_comp]
  exact DR.nullChain_comp_right h k

theorem htp_of_eq {f g : P ⟶ Q} (h : f = g) : DR.Homotopic f g := by
  rw [h]
  exact (DR.homotopySetoid _ _).iseqv.refl _

theorem htp_trans {f g h : P ⟶ Q} (a : DR.Homotopic f g) (b : DR.Homotopic g h) :
    DR.Homotopic f h := (DR.homotopySetoid _ _).iseqv.trans a b

theorem htp_symm {f g : P ⟶ Q} (a : DR.Homotopic f g) : DR.Homotopic g f :=
  (DR.homotopySetoid _ _).iseqv.symm a

theorem quasi_id : HA.isQuasiIso (𝟙 P) := fun q => by
  rw [HomologicalComplex.homologyMap_id]
  exact Function.bijective_id

theorem quasi_comp {f : P ⟶ Q} {g : Q ⟶ A} (hf : HA.isQuasiIso f) (hg : HA.isQuasiIso g) :
    HA.isQuasiIso (f ≫ g) := fun q => by
  rw [HomologicalComplex.homologyMap_comp]
  exact (hg q).comp (hf q)

theorem quasi_first {f : P ⟶ Q} {g : Q ⟶ A} (hg : HA.isQuasiIso g)
    (h : HA.isQuasiIso (f ≫ g)) : HA.isQuasiIso f := fun q => by
  have k := h q
  rw [HomologicalComplex.homologyMap_comp] at k
  exact (Function.Bijective.of_comp_iff' (hg q) _).mp k

theorem quasi_second {f : P ⟶ Q} {g : Q ⟶ A} (hf : HA.isQuasiIso f)
    (h : HA.isQuasiIso (f ≫ g)) : HA.isQuasiIso g := fun q => by
  have k := h q
  rw [HomologicalComplex.homologyMap_comp] at k
  exact (Function.Bijective.of_comp_iff _ (hf q)).mp k

theorem move_move_self (D : DR.Cochains R) {a b : ℤ} (h : a = b) (k : b = a) (x : D.X a) :
    DR.HomProduct.move D k (DR.HomProduct.move D h x) = x := by
  subst h
  rfl

theorem d_of_move (D : DR.Cochains R) {a b : ℤ} (h : a = b) (c : ℤ) (x : D.X a) :
    D.d b c (DR.HomProduct.move D h x) = D.d a c x := by
  subst h
  rfl

theorem move_cyl {a b : ℤ} (h : a = b) (y : Q.X a) (x : P.X a) (z : P.X (a+1)) :
    DR.HomProduct.move (DR.DualTriangle.cyl P Q) h
        ((y, x, z) : Q.X a × P.X a × P.X (a+1)) =
      ((DR.HomProduct.move Q h y, DR.HomProduct.move P h x,
        DR.HomProduct.move P (show a+1 = b+1 by omega) z) : Q.X b × P.X b × P.X (b+1)) := by
  subst h
  rfl

/-- The section `(x, y) ↦ (x, (y, 0, x))` of the projection from the fibre of the cylinder. -/
def sect (res : P ⟶ Q) : DR.relativeFiber res ⟶ DR.relativeFiber (DR.DualTriangle.cylLift res) where
  f i := ModuleCat.ofHom (LinearMap.prod (LinearMap.fst R (P.X i) (Q.X (i-1)))
    (LinearMap.prod (LinearMap.snd R (P.X i) (Q.X (i-1)))
      (LinearMap.prod 0 ((DR.HomProduct.move P (show i = i-1+1 by omega)).comp
        (LinearMap.fst R (P.X i) (Q.X (i-1)))))))
  comm' := by
    intro i j h
    rw [ComplexShape.up_Rel] at h
    subst j
    rw [DR.relativeFiber_d, DR.relativeFiber_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    refine Prod.ext rfl ?_
    have hc := DR.DualTriangle.cyl_d_apply (P := P) (Q := Q) (i-1) i (by omega) y 0
      (DR.HomProduct.move P (show i = i-1+1 by omega) x)
    change DR.HomProduct.move (DR.DualTriangle.cyl P Q) _
        ((DR.DualTriangle.cylLift res).f i x -
          (DR.DualTriangle.cyl P Q).d (i-1) i
            ((y, 0, DR.HomProduct.move P (show i = i-1+1 by omega) x) :
              Q.X (i-1) × P.X (i-1) × P.X (i-1+1))) =
      ((DR.HomProduct.move Q _ (res.f i x - Q.d (i-1) i y), 0,
        DR.HomProduct.move P _ (P.d i (i+1) x)) :
        Q.X (i+1-1) × P.X (i+1-1) × P.X (i+1-1+1))
    rw [hc, map_zero, zero_add, move_move_self, d_of_move]
    have e : (show Q.X i × P.X i × P.X (i+1) from (DR.DualTriangle.cylLift res).f i x) -
        (Q.d (i-1) i y, x, -(P.d i (i+1) x)) =
        (res.f i x - Q.d (i-1) i y, 0, P.d i (i+1) x) := by
      change (res.f i x, x, (0 : P.X (i+1))) - _ = _
      rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, zero_sub, neg_neg]
    refine (congrArg _ e).trans ((move_cyl _ _ _ _).trans ?_)
    rw [map_zero]

/-- A homotopy commutative square with quasi-isomorphisms induces a quasi-isomorphism of the
homotopy fibres, compatible with the projections and the connecting maps. -/
theorem fiber_compare (a : P ⟶ A) (b : Q ⟶ B) (r : A ⟶ B) (res : P ⟶ Q)
    (ha : HA.isQuasiIso a) (hb : HA.isQuasiIso b) (h : DR.Homotopic (res ≫ b) (a ≫ r)) :
    ∃ φ : DR.relativeFiber res ⟶ DR.relativeFiber r,
      HA.isQuasiIso φ ∧
      DR.Homotopic (φ ≫ DR.fiberProj r) (DR.fiberProj res ≫ a) ∧
      DR.Homotopic (DR.fiberConnecting res ≫ φ)
        (HA.shiftMap b (-1) ≫ DR.fiberConnecting r) := by
  obtain ⟨k, hk⟩ := h
  set s : ∀ i j : ℤ, P.X i →ₗ[R] B.X j := fun i j => -(k i j) with hsdef
  have hs : ∀ (i : ℤ) (x : P.X i), (a ≫ r - res ≫ b).f i x =
      B.d (i-1) i (s i (i-1) x) + s (i+1) i (P.d i (i+1) x) := by
    intro i x
    have e : (res ≫ b).f i x - (a ≫ r).f i x =
        B.d (i-1) i (k i (i-1) x) + k (i+1) i (P.d i (i+1) x) := hk i x
    change (a ≫ r).f i x - (res ≫ b).f i x =
      B.d (i-1) i (-(k i (i-1) x)) + -(k (i+1) i (P.d i (i+1) x))
    rw [map_neg, ← neg_add, ← e, neg_sub]
  set b' := DR.DualTriangle.cylDesc b (a ≫ r - res ≫ b) s hs with hb'def
  have hb' : DR.DualTriangle.cylInr P Q ≫ b' = b := by
    ext i y
    change b'.f i ((y, 0, 0) : Q.X i × P.X i × P.X (i+1)) = b.f i y
    rw [hb'def, DR.DualTriangle.cylDesc_apply, map_zero, map_zero, map_zero, add_zero, add_zero]
  have hl : DR.DualTriangle.cylLift res ≫ b' = a ≫ r := by
    ext i x
    change b'.f i ((res.f i x, x, 0) : Q.X i × P.X i × P.X (i+1)) = (a ≫ r).f i x
    rw [hb'def, DR.DualTriangle.cylDesc_apply, map_zero, map_zero, add_zero]
    change b.f i (res.f i x) + ((a ≫ r).f i x - b.f i (res.f i x)) = (a ≫ r).f i x
    exact add_sub_cancel _ _
  have hp : DR.DualTriangle.cylLift res ≫ DR.DualTriangle.cylProj P Q = 𝟙 P ≫ res := by
    rw [Category.id_comp]
    ext i x
    rfl
  have hqb : HA.isQuasiIso b' :=
    quasi_second DR.DualTriangle.cylInr_quasi (by rw [hb']; exact hb)
  have hqp : HA.isQuasiIso (DR.DualTriangle.cylProj P Q) :=
    quasi_second DR.DualTriangle.cylInr_quasi (by
      rw [DR.DualTriangle.cylInr_proj]
      exact quasi_id)
  set χ := DR.fiberMap (DR.DualTriangle.cylLift res) r a b' hl with hχ
  set ψ := DR.fiberMap (DR.DualTriangle.cylLift res) res (𝟙 P)
    (DR.DualTriangle.cylProj P Q) hp with hψ
  have hqχ : HA.isQuasiIso χ := DR.DualTriangle.fiberMap_quasi _ _ _ _ hl ha hqb
  have hqψ : HA.isQuasiIso ψ := DR.DualTriangle.fiberMap_quasi _ _ _ _ hp quasi_id hqp
  have hsψ : sect res ≫ ψ = 𝟙 _ := by
    ext i z
    rfl
  have hqs : HA.isQuasiIso (sect res) := quasi_first hqψ (by rw [hsψ]; exact quasi_id)
  refine ⟨sect res ≫ χ, quasi_comp hqs hqχ, htp_of_eq ?_, htp_of_eq ?_⟩
  · ext i z
    rfl
  · ext i y
    refine Prod.ext (map_zero (a.f i).hom) ?_
    change b'.f (i-1) ((y, 0, DR.HomProduct.move P (show i = i-1+1 by omega) 0) :
      Q.X (i-1) × P.X (i-1) × P.X (i-1+1)) = b.f (i-1) y
    rw [map_zero]
    exact congrArg (fun f : Q ⟶ B => f.f (i-1) y) hb'

end Algebra

/-! ## Coefficient restrictions along a closed subspace -/

section Coefficients

variable {X : Type} [TopologicalSpace X] {Y : Set X}
  {H₁ : HA.CompactModule R X} {H₂ : HA.CompactModule R ↥Y}
  (φ : (H₁.along (DR.subspaceMap Y)).Hom H₂)

/-- The coefficient map from a compact set of `X` to a compact set of `Y` inside it. -/
def coefMap (K : KSet ↥Y) (L : KSet X) (h : DR.subspaceMap Y K ≤ L) : H₁.obj L ⟶ H₂.obj K :=
  H₁.res L (DR.subspaceMap Y K) h ≫ φ.app (Opposite.op K)

theorem res_coefMap (K : KSet ↥Y) (L L' : KSet X) (k : L ≤ L') (h : DR.subspaceMap Y K ≤ L) :
    H₁.res L' L k ≫ coefMap φ K L h = coefMap φ K L' (h.trans k) := by
  unfold coefMap
  rw [← Category.assoc, H₁.res_comp]

theorem coefMap_res (K K' : KSet ↥Y) (L : KSet X) (k : K' ≤ K) (h : DR.subspaceMap Y K ≤ L) :
    coefMap φ K L h ≫ H₂.res K K' k =
      coefMap φ K' L (((DR.subspaceMap Y).monotone k).trans h) := by
  have n : H₁.res (DR.subspaceMap Y K) (DR.subspaceMap Y K') ((DR.subspaceMap Y).monotone k) ≫
      φ.app (Opposite.op K') = φ.app (Opposite.op K) ≫ H₂.res K K' k :=
    φ.naturality (homOfLE k).op
  unfold coefMap
  rw [Category.assoc, ← n, ← Category.assoc, H₁.res_comp]

variable {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]

abbrev zeroC : ModuleCat.{0} R ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0

theorem coef_cast {L₁ L₂ : KSet X} (e : L₁ = L₂) (K : KSet ↥Y) (h₁ : DR.subspaceMap Y K ≤ L₁)
    (h₂ : DR.subspaceMap Y K ≤ L₂) :
    zeroC.map (coefMap φ K L₁ h₁) =
      eqToHom (congrArg (fun M => zeroC.obj (H₁.obj M)) e) ≫
        zeroC.map (coefMap φ K L₂ h₂) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

variable (faceX : Finset J → KSet X)
  (hX : ∀ S T : Finset J, S ⊆ T → (faceX T).1 ⊆ (faceX S).1)
  (faceY : Finset I → KSet ↥Y) (hY : ∀ S T : Finset I, S ⊆ T → (faceY T).1 ⊆ (faceY S).1)

/-- Restriction data along a map of labels, with the coefficient change `φ`. -/
def alongDatum (g : I → J) (h : ∀ S : Finset I, DR.subspaceMap Y (faceY S) ≤ faceX (S.image g)) :
    PullDatum g (faceSys (RigidCech.singleK H₂) faceY hY)
      (faceSys (RigidCech.singleK H₁) faceX hX) where
  app S := zeroC.map (coefMap φ (faceY S) (faceX (S.image g)) (h S))
  naturality S T k := by
    change zeroC.map (H₁.res (faceX (S.image g)) (faceX (T.image g))
          (hX _ _ (Finset.image_subset_image k))) ≫
        zeroC.map (coefMap φ (faceY T) (faceX (T.image g)) (h T)) =
      zeroC.map (coefMap φ (faceY S) (faceX (S.image g)) (h S)) ≫
        zeroC.map (H₂.res (faceY S) (faceY T) (hY S T k))
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg zeroC.map ((res_coefMap φ _ _ _ _ _).trans (coefMap_res φ _ _ _ _ _).symm)

theorem along_congr {g g' : I → J} (e : g = g')
    (h : ∀ S : Finset I, DR.subspaceMap Y (faceY S) ≤ faceX (S.image g))
    (h' : ∀ S : Finset I, DR.subspaceMap Y (faceY S) ≤ faceX (S.image g')) :
    (alongDatum φ faceX hX faceY hY g h).pullback =
      (alongDatum φ faceX hX faceY hY g' h').pullback := by
  subst e
  rfl

/-- Refining on `X` and then restricting. -/
theorem along_after (faceW : Finset L → KSet X)
    (hW : ∀ S T : Finset L, S ⊆ T → (faceW T).1 ⊆ (faceW S).1)
    (b : J → L) (hb : ∀ S : Finset J, (faceX S).1 ⊆ (faceW (S.image b)).1)
    (g : I → J) (h : ∀ S : Finset I, DR.subspaceMap Y (faceY S) ≤ faceX (S.image g))
    (hc : ∀ S : Finset I, DR.subspaceMap Y (faceY S) ≤ faceW (S.image (b ∘ g))) :
    (faceDatum (RigidCech.singleK H₁) faceW hW faceX hX b hb).pullback ≫
        (alongDatum φ faceX hX faceY hY g h).pullback =
      (alongDatum φ faceW hW faceY hY (b ∘ g) hc).pullback := by
  refine PullDatum.pullback_composite (alongDatum φ faceX hX faceY hY g h)
    (faceDatum (RigidCech.singleK H₁) faceW hW faceX hX b hb)
    (alongDatum φ faceW hW faceY hY (b ∘ g) hc) fun S => ?_
  change zeroC.map (H₁.res (faceW ((S.image g).image b)) (faceX (S.image g)) (hb _)) ≫
      zeroC.map (coefMap φ (faceY S) (faceX (S.image g)) (h S)) =
    _ ≫ zeroC.map (coefMap φ (faceY S) (faceW (S.image (b ∘ g))) (hc S))
  rw [← Functor.map_comp, res_coefMap]
  exact coef_cast φ (congrArg faceW Finset.image_image) _ _ _

/-- Restricting and then refining on `Y`. -/
theorem along_before (faceZ : Finset L → KSet ↥Y)
    (hZ : ∀ S T : Finset L, S ⊆ T → (faceZ T).1 ⊆ (faceZ S).1)
    (a : L → I) (ha : ∀ S : Finset L, (faceZ S).1 ⊆ (faceY (S.image a)).1)
    (g : I → J) (h : ∀ S : Finset I, DR.subspaceMap Y (faceY S) ≤ faceX (S.image g))
    (hc : ∀ S : Finset L, DR.subspaceMap Y (faceZ S) ≤ faceX (S.image (g ∘ a))) :
    (alongDatum φ faceX hX faceY hY g h).pullback ≫
        (faceDatum (RigidCech.singleK H₂) faceY hY faceZ hZ a ha).pullback =
      (alongDatum φ faceX hX faceZ hZ (g ∘ a) hc).pullback := by
  refine PullDatum.pullback_composite
    (faceDatum (RigidCech.singleK H₂) faceY hY faceZ hZ a ha)
    (alongDatum φ faceX hX faceY hY g h)
    (alongDatum φ faceX hX faceZ hZ (g ∘ a) hc) fun S => ?_
  change zeroC.map (coefMap φ (faceY (S.image a)) (faceX ((S.image a).image g)) (h _)) ≫
      zeroC.map (H₂.res (faceY (S.image a)) (faceZ S) (ha S)) =
    _ ≫ zeroC.map (coefMap φ (faceZ S) (faceX (S.image (g ∘ a))) (hc S))
  rw [← Functor.map_comp, coefMap_res]
  exact coef_cast φ (congrArg faceX Finset.image_image) _ _ _

end Coefficients

/-! ## The closed pair: restricted partitions -/

section Pair

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule R X} {M : ModuleCat.{0} R}

theorem pullDatum_ext {I J : Type} [LinearOrder I] [LinearOrder J] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} {D D' : PullDatum g A B}
    (h : ∀ S, D.app S = D'.app S) : D = D' := by
  cases D
  cases D'
  congr
  funext S
  exact h S

theorem map_cast {C D : CochainComplex (ModuleCat.{0} R) ℤ} (f : C ⟶ D) {a b : ℤ} (e : a = b)
    (z : C.X a) : f.f b ((C.XIsoOfEq e).hom z) = (D.XIsoOfEq e).hom (f.f a z) := by
  subst e
  rfl

theorem augZero_cast {I : Type} [Preorder I] (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (c : Cocone D) (a b : ℤ) (e : a = b) (σ : Fin (0+1) →o I) (x : (D.obj (σ 0)).X a) :
    Hocolim.augZero D c a b e (Hocolim.inj D 0 a σ x) =
      (c.pt.XIsoOfEq e).hom ((c.ι.app (σ 0)).f a x) := by
  subst e
  rw [Hocolim.augZero_inj]
  rfl

theorem thickIn_step (G : HA.KComplex R X) {a b : SA.Thickening X} (h : a ≤ b) :
    thickStep G h ≫ thickIn G b = thickIn G a :=
  colimit.w (thickFunctor G) (homOfLE h)

theorem alphaAt_finer (G : HA.KComplex R X) (a : SA.Thickening X) (V : RigidCover X)
    (hV : thickCover a ≤ V) :
    alphaAt G a = (alphaDatum G a V hV).pullback ≫ RigidCech.kCechIn G V := by
  have h2 : (alphaDatum G a (thickCover a) le_rfl).pullback ≫ (RigidCech.kRefine G hV).total =
      (alphaDatum G a V hV).pullback := by
    have n := PullDatum.pullback_natural (alphaDatum G a (thickCover a) le_rfl)
      (alphaDatum G a V hV) (RigidCech.kRefine G hV)
      (FaceSystem.Hom.id (faceSys G (thickFace a) (thickFace_mono a))) (fun S => by
        change G.res _ _ _ ≫ G.res _ _ _ = 𝟙 _ ≫ G.res _ _ _
        rw [G.res_comp, Category.id_comp])
    rw [FaceSystem.Hom.total_id, Category.id_comp] at n
    exact n.symm
  unfold alphaAt
  rw [← h2, Category.assoc, RigidCech.kCechIn_refine]

variable (p : DR.ClosedPair F) [CompactSpace ↥p.Y]

def idCoeff : (F.along (DR.subspaceMap p.Y)).Hom p.source :=
  𝟙 (F.along (DR.subspaceMap p.Y)).diagram

theorem closure_maps {v : Set ↥p.Y} {w : Set X} (h : ∀ y ∈ v, y.val ∈ w) :
    ∀ y ∈ closure v, y.val ∈ closure w := fun _ hy =>
  (show Set.MapsTo Subtype.val v w from h).closure continuous_subtype_val hy

def labelRestr (P : Pieces X) (v : PieceLabel (Pieces.restrict p.Y P)) : PieceLabel P :=
  PieceLabel.of P (v.nonempty.choose).val

theorem mem_labelRestr (P : Pieces X) (v : PieceLabel (Pieces.restrict p.Y P)) (y : ↥p.Y)
    (hy : y ∈ v.vertex.val) : y.val ∈ (labelRestr p P v).vertex.val := by
  classical
  obtain ⟨E, hE, e⟩ := Finset.mem_image.mp v.vertex.2
  have hc : v.nonempty.choose ∈ (Subtype.val : ↥p.Y → X) ⁻¹' E := by
    rw [e]
    exact v.nonempty.choose_spec
  have hy' : y ∈ (Subtype.val : ↥p.Y → X) ⁻¹' E := by
    rw [e]
    exact hy
  have h : (⟨⟨E, hE⟩, ⟨_, hc⟩⟩ : PieceLabel P) = labelRestr p P v :=
    PieceLabel.eq_of_mem (x := (v.nonempty.choose).val) hc (PieceLabel.mem_of P _)
  rw [← h]
  exact hy'

theorem restr_face (P : Pieces X) (U : Finset (PieceLabel (Pieces.restrict p.Y P))) :
    DR.subspaceMap p.Y (pieceFace (Pieces.restrict p.Y P) U) ≤
      pieceFace P (U.image (labelRestr p P)) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (mem_pieceFace P _ _).mpr fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact closure_maps p (mem_labelRestr p P v) y ((mem_pieceFace _ _ _).mp hy v hv)

theorem labelRestr_coarse {P Q : Pieces X} (h : P ≤ Q)
    (h' : Pieces.restrict p.Y P ≤ Pieces.restrict p.Y Q) :
    PieceLabel.coarse h ∘ labelRestr p Q = labelRestr p P ∘ PieceLabel.coarse h' := by
  funext w
  obtain ⟨y, hy⟩ := w.nonempty
  exact PieceLabel.eq_of_mem (PieceLabel.subset_coarse h _ (mem_labelRestr p Q w y hy))
    (mem_labelRestr p P _ y (PieceLabel.subset_coarse h' w hy))

def rhoPiece (P : Pieces X) : partCech (RigidCech.singleK F) P ⟶
    partCech (RigidCech.singleK p.source) (Pieces.restrict p.Y P) :=
  (alongDatum (idCoeff p) (pieceFace P) (pieceFace_mono P)
    (pieceFace (Pieces.restrict p.Y P)) (pieceFace_mono _) (labelRestr p P)
    (restr_face p P)).pullback

theorem step_rho {P Q : Pieces X} (h : P ≤ Q) :
    partStep (RigidCech.singleK F) h ≫ rhoPiece p Q =
      rhoPiece p P ≫ partStep (RigidCech.singleK p.source) (Pieces.restrict_mono h p.Y) := by
  have hc : ∀ U : Finset (PieceLabel (Pieces.restrict p.Y Q)),
      DR.subspaceMap p.Y (pieceFace (Pieces.restrict p.Y Q) U) ≤
        pieceFace P (U.image (PieceLabel.coarse h ∘ labelRestr p Q)) := fun U => by
    rw [← Finset.image_image]
    exact (restr_face p Q U).trans (pieceFace_coarse h _)
  have hc' : ∀ U : Finset (PieceLabel (Pieces.restrict p.Y Q)),
      DR.subspaceMap p.Y (pieceFace (Pieces.restrict p.Y Q) U) ≤
        pieceFace P (U.image
          (labelRestr p P ∘ PieceLabel.coarse (Pieces.restrict_mono h p.Y))) := fun U => by
    rw [← labelRestr_coarse p h]
    exact hc U
  refine (along_after (idCoeff p) _ _ _ _ _ _ (PieceLabel.coarse h) (pieceFace_coarse h) _
    (restr_face p Q) hc).trans ?_
  refine (along_congr (idCoeff p) _ _ _ _ (labelRestr_coarse p h _) hc hc').trans ?_
  exact (along_before (idCoeff p) _ _ _ _ _ _ (PieceLabel.coarse _) (pieceFace_coarse _) _
    (restr_face p P) hc').symm

def rhoPart : partColim (RigidCech.singleK F) ⟶ partColim (RigidCech.singleK p.source) :=
  colimit.desc (partFunctor (RigidCech.singleK F))
    { pt := partColim (RigidCech.singleK p.source)
      ι :=
        { app := fun P => rhoPiece p P ≫
            partIn (RigidCech.singleK p.source) (Pieces.restrict p.Y P)
          naturality := fun P Q f => by
            change partStep (RigidCech.singleK F) (leOfHom f) ≫ rhoPiece p Q ≫
                partIn (RigidCech.singleK p.source) (Pieces.restrict p.Y Q) =
              (rhoPiece p P ≫
                partIn (RigidCech.singleK p.source) (Pieces.restrict p.Y P)) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, step_rho, Category.assoc, partStep_in] } }

theorem partIn_rho (P : Pieces X) : partIn (RigidCech.singleK F) P ≫ rhoPart p =
    rhoPiece p P ≫ partIn (RigidCech.singleK p.source) (Pieces.restrict p.Y P) :=
  colimit.ι_desc _ _

/-! ## Restricted thickenings -/

def thickRestr (a : SA.Thickening X) : SA.Thickening ↥p.Y where
  base := Pieces.restrict p.Y a.base
  U v := ⟨Subtype.val ⁻¹' (a.U (labelRestr p a.base v) : Set X),
    (a.U _).isOpen.preimage continuous_subtype_val⟩
  sub v := fun y hy => a.sub _ (closure_maps p (mem_labelRestr p a.base v) y hy)

theorem thickRestr_mono {a b : SA.Thickening X} (h : a ≤ b) : thickRestr p a ≤ thickRestr p b := by
  refine ⟨Pieces.restrict_mono h.choose p.Y, fun w => ?_⟩
  intro y hy
  change y.val ∈ a.U (labelRestr p a.base (PieceLabel.coarse _ w))
  have e := congrFun (labelRestr_coarse p h.choose (Pieces.restrict_mono h.choose p.Y)) w
  rw [Function.comp_apply, Function.comp_apply] at e
  rw [← e]
  exact h.choose_spec _ hy

theorem thickRestr_face (a : SA.Thickening X) (U : Finset (PieceLabel (thickRestr p a).base)) :
    DR.subspaceMap p.Y (thickFace (thickRestr p a) U) ≤
      thickFace a (U.image (labelRestr p a.base)) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (mem_thickFace a _ _).mpr fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact continuous_subtype_val.closure_preimage_subset _ ((mem_thickFace _ _ _).mp hy v hv)

def rhoThickAt (a : SA.Thickening X) : thickCech (RigidCech.singleK F) a ⟶
    thickCech (RigidCech.singleK p.source) (thickRestr p a) :=
  (alongDatum (idCoeff p) (thickFace a) (thickFace_mono a) (thickFace (thickRestr p a))
    (thickFace_mono _) (labelRestr p a.base) (thickRestr_face p a)).pullback

theorem step_rhoThick {a b : SA.Thickening X} (h : a ≤ b) :
    thickStep (RigidCech.singleK F) h ≫ rhoThickAt p b =
      rhoThickAt p a ≫ thickStep (RigidCech.singleK p.source) (thickRestr_mono p h) := by
  have hab : a.base ≤ b.base := h.choose
  have hc : ∀ U : Finset (PieceLabel (thickRestr p b).base),
      DR.subspaceMap p.Y (thickFace (thickRestr p b) U) ≤
        thickFace a (U.image (PieceLabel.coarse h.choose ∘ labelRestr p b.base)) := fun U => by
    rw [← Finset.image_image]
    exact (thickRestr_face p b U).trans (thickFace_coarse h _)
  have hc' : ∀ U : Finset (PieceLabel (thickRestr p b).base),
      DR.subspaceMap p.Y (thickFace (thickRestr p b) U) ≤
        thickFace a (U.image (labelRestr p a.base ∘
          PieceLabel.coarse (thickRestr_mono p h).choose)) := fun U => by
    rw [← labelRestr_coarse p h.choose]
    exact hc U
  refine (along_after (idCoeff p) _ _ _ _ _ _ (PieceLabel.coarse h.choose)
    (thickFace_coarse h) _ (thickRestr_face p b) hc).trans ?_
  refine (along_congr (idCoeff p) _ _ _ _ (labelRestr_coarse p h.choose _) hc hc').trans ?_
  exact (along_before (idCoeff p) _ _ _ _ _ _ (PieceLabel.coarse _)
    (thickFace_coarse (thickRestr_mono p h)) _ (thickRestr_face p a) hc').symm

def rhoThick : thickColim (RigidCech.singleK F) ⟶ thickColim (RigidCech.singleK p.source) :=
  colimit.desc (thickFunctor (RigidCech.singleK F))
    { pt := thickColim (RigidCech.singleK p.source)
      ι :=
        { app := fun a => rhoThickAt p a ≫
            thickIn (RigidCech.singleK p.source) (thickRestr p a)
          naturality := fun a b f => by
            change thickStep (RigidCech.singleK F) (leOfHom f) ≫ rhoThickAt p b ≫
                thickIn (RigidCech.singleK p.source) (thickRestr p b) =
              (rhoThickAt p a ≫
                thickIn (RigidCech.singleK p.source) (thickRestr p a)) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, step_rhoThick, Category.assoc,
              thickIn_step] } }

theorem thickIn_rho (a : SA.Thickening X) : thickIn (RigidCech.singleK F) a ≫ rhoThick p =
    rhoThickAt p a ≫ thickIn (RigidCech.singleK p.source) (thickRestr p a) :=
  colimit.ι_desc _ _

theorem beta_rho : SA.beta (RigidCech.singleK F) ≫ rhoPart p =
    rhoThick p ≫ SA.beta (RigidCech.singleK p.source) := by
  refine colimit.hom_ext fun a => ?_
  change thickIn (RigidCech.singleK F) a ≫ SA.beta (RigidCech.singleK F) ≫ rhoPart p =
    thickIn (RigidCech.singleK F) a ≫ rhoThick p ≫ SA.beta (RigidCech.singleK p.source)
  have hc : ∀ U : Finset (PieceLabel (Pieces.restrict p.Y a.base)),
      DR.subspaceMap p.Y (pieceFace (Pieces.restrict p.Y a.base) U) ≤
        thickFace a (U.image (id ∘ labelRestr p a.base)) := fun U => by
    rw [← Finset.image_image]
    exact (restr_face p a.base U).trans (piece_thick a _)
  have h : (betaDatum (RigidCech.singleK F) a).pullback ≫ rhoPiece p a.base =
      rhoThickAt p a ≫ (betaDatum (RigidCech.singleK p.source) (thickRestr p a)).pullback :=
    (along_after (idCoeff p) _ _ _ _ _ _ id (piece_thick a) _ (restr_face p a.base) hc).trans
      (along_before (idCoeff p) _ _ _ _ _ _ id (piece_thick (thickRestr p a)) _
        (thickRestr_face p a) hc).symm
  have hR : thickIn (RigidCech.singleK F) a ≫ rhoThick p ≫
        SA.beta (RigidCech.singleK p.source) =
      (rhoThickAt p a ≫
          (betaDatum (RigidCech.singleK p.source) (thickRestr p a)).pullback) ≫
        partIn (RigidCech.singleK p.source) (Pieces.restrict p.Y a.base) := by
    rw [← Category.assoc, thickIn_rho, Category.assoc, thickIn_beta, Category.assoc]
    rfl
  refine Eq.trans ?_ hR.symm
  rw [← h, ← Category.assoc, thickIn_beta]
  simp only [Category.assoc, partIn_rho]

theorem rhoThick_alpha : rhoThick p ≫ SA.alpha (RigidCech.singleK p.source) =
    SA.alpha (RigidCech.singleK F) ≫ DR.closedRestriction p := by
  refine colimit.hom_ext fun a => ?_
  change thickIn (RigidCech.singleK F) a ≫ rhoThick p ≫ SA.alpha (RigidCech.singleK p.source) =
    thickIn (RigidCech.singleK F) a ≫ SA.alpha (RigidCech.singleK F) ≫ DR.closedRestriction p
  have hW : thickCover (thickRestr p a) ≤ rigidPull p.incl (thickCover a) := fun x y hy => by
    change y.val ∈ a.U (labelRestr p a.base (PieceLabel.of (thickRestr p a).base x))
    have e : labelRestr p a.base (PieceLabel.of (Pieces.restrict p.Y a.base) x) =
        PieceLabel.of a.base x.val :=
      PieceLabel.eq_of_mem (mem_labelRestr p a.base _ x (PieceLabel.mem_of _ x))
        (PieceLabel.mem_of _ _)
    have e' : labelRestr p a.base (PieceLabel.of (thickRestr p a).base x) =
        PieceLabel.of a.base x.val := e
    rw [e']
    exact hy
  have hc : ∀ U : Finset (RigidIndex ↥p.Y),
      DR.subspaceMap p.Y (rigidFaces (rigidPull p.incl (thickCover a)) U) ≤
        thickFace a (U.image (labelRestr p a.base ∘ rigidPiece (thickRestr p a).base)) :=
    fun U => by
    rw [← Finset.image_image]
    exact ((DR.subspaceMap p.Y).monotone (thick_rigid (thickRestr p a) _ hW U)).trans
      (thickRestr_face p a _)
  have hc' : ∀ U : Finset (RigidIndex ↥p.Y),
      DR.subspaceMap p.Y (rigidFaces (rigidPull p.incl (thickCover a)) U) ≤
        thickFace a (U.image (rigidPiece a.base ∘ rigidIndexMap p.incl)) := fun U => by
    rw [← Finset.image_image]
    exact (DR.traceFace p (thickCover a) U).trans (thick_rigid a (thickCover a) le_rfl _)
  have e : labelRestr p a.base ∘ rigidPiece (thickRestr p a).base =
      rigidPiece a.base ∘ rigidIndexMap p.incl := by
    refine funext fun x => ?_
    change labelRestr p a.base
        (PieceLabel.of (Pieces.restrict p.Y a.base) (show ↥p.Y from x)) =
      PieceLabel.of a.base (show ↥p.Y from x).val
    exact PieceLabel.eq_of_mem (mem_labelRestr p a.base _ _ (PieceLabel.mem_of _ _))
      (PieceLabel.mem_of _ _)
  have htr : (DR.traceDatum p (thickCover a)).pullback =
      (alongDatum (idCoeff p) (rigidFaces (thickCover a)) (rigidFaces_antitone _)
        (rigidFaces (rigidPull p.incl (thickCover a))) (rigidFaces_antitone _)
        (rigidIndexMap p.incl) (DR.traceFace p (thickCover a))).pullback := by
    refine congrArg PullDatum.pullback (pullDatum_ext fun U => ?_)
    change zeroC.map (F.res _ _ _) = zeroC.map (F.res _ _ _ ≫ 𝟙 _)
    rw [Category.comp_id]
  have h : rhoThickAt p a ≫ (alphaDatum (RigidCech.singleK p.source) (thickRestr p a)
        (rigidPull p.incl (thickCover a)) hW).pullback =
      (alphaDatum (RigidCech.singleK F) a (thickCover a) le_rfl).pullback ≫
        (DR.traceDatum p (thickCover a)).pullback := by
    rw [htr]
    refine (along_before (idCoeff p) _ _ _ _ _ _ (rigidPiece (thickRestr p a).base)
      (thick_rigid (thickRestr p a) _ hW) _ (thickRestr_face p a) hc).trans ?_
    refine (along_congr (idCoeff p) _ _ _ _ e hc hc').trans ?_
    exact (along_after (idCoeff p) _ _ _ _ _ _ (rigidPiece a.base)
      (thick_rigid a (thickCover a) le_rfl) _ (DR.traceFace p (thickCover a)) hc').symm
  rw [← Category.assoc, thickIn_rho, Category.assoc, thickIn_alpha, ← Category.assoc,
    thickIn_alpha, alphaAt_finer _ (thickRestr p a) _ hW]
  unfold alphaAt
  rw [Category.assoc, DR.closedRestriction_ι, ← Category.assoc, h, Category.assoc]

/-! ## The lift of the restriction -/

variable (S : SA.DualSetup F M) (T : SA.PairSetup p S)

def labelMap (Q : S.B.Refines) (v : PieceLabel (T.src Q).val) : PieceLabel Q.val :=
  ⟨(T.lift.arrow Q).vertex v.vertex,
    v.nonempty.elim fun y hy => ⟨p.incl y, T.lift.over Q v.vertex hy⟩⟩

theorem mem_labelMap (Q : S.B.Refines) (v : PieceLabel (T.src Q).val) (y : ↥p.Y)
    (hy : y ∈ v.vertex.val) : y.val ∈ (labelMap p S T Q v).vertex.val :=
  T.lift.over Q v.vertex hy

theorem lift_face (Q : S.B.Refines) (U : Finset (PieceLabel (T.src Q).val)) :
    DR.subspaceMap p.Y (pieceFace (T.src Q).val U) ≤
      pieceFace Q.val (U.image (labelMap p S T Q)) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (mem_pieceFace _ _ _).mpr fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact closure_maps p (mem_labelMap p S T Q v) y ((mem_pieceFace _ _ _).mp hy v hv)

theorem restr_src (P : S.B.Refines) : Pieces.restrict p.Y P.val ≤ (T.src P).val := by
  classical
  intro E hE
  refine ⟨_, Finset.mem_image.mpr ⟨((T.lift.arrow P).vertex ⟨E, hE⟩).val,
    ((T.lift.arrow P).vertex ⟨E, hE⟩).2, rfl⟩, ?_⟩
  exact T.lift.over P ⟨E, hE⟩

theorem labelMap_coarse {Q Q' : S.B.Refines} (h : Q.val ≤ Q'.val)
    (h' : (T.src Q).val ≤ (T.src Q').val) :
    PieceLabel.coarse h ∘ labelMap p S T Q' = labelMap p S T Q ∘ PieceLabel.coarse h' := by
  funext w
  obtain ⟨y, hy⟩ := w.nonempty
  exact PieceLabel.eq_of_mem (PieceLabel.subset_coarse h _ (mem_labelMap p S T Q' w y hy))
    (mem_labelMap p S T Q _ y (PieceLabel.subset_coarse h' w hy))

def frameCoeff : (S.frames.Fpre.along (DR.subspaceMap p.Y)).Hom T.sub.frames.Fpre where
  app K := ModuleCat.ofHom
    { toFun := fun z => ⟨z.val, by
        have h := T.restricts K.unop (DR.subspaceMap p.Y K.unop) le_rfl z.val z.property
        rw [F.res_id] at h
        exact h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality K L i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Subtype.ext rfl

def liftAt (Q : S.B.Refines) : partCech (RigidCech.singleK S.frames.Fpre) Q.val ⟶
    partCech (RigidCech.singleK T.sub.frames.Fpre) (T.src Q).val :=
  (alongDatum (frameCoeff p S T) (pieceFace Q.val) (pieceFace_mono _)
    (pieceFace (T.src Q).val) (pieceFace_mono _) (labelMap p S T Q) (lift_face p S T Q)).pullback

theorem step_lift {Q Q' : S.B.Refines} (h : Q ≤ Q') :
    partStep (RigidCech.singleK S.frames.Fpre) (show Q.val ≤ Q'.val from h) ≫ liftAt p S T Q' =
      liftAt p S T Q ≫ partStep (RigidCech.singleK T.sub.frames.Fpre)
        (show (T.src Q).val ≤ (T.src Q').val from T.src.mono h) := by
  have hPQ : Q.val ≤ Q'.val := h
  have hPQ' : (T.src Q).val ≤ (T.src Q').val := T.src.mono h
  have hc : ∀ U : Finset (PieceLabel (T.src Q').val),
      DR.subspaceMap p.Y (pieceFace (T.src Q').val U) ≤
        pieceFace Q.val (U.image (PieceLabel.coarse hPQ ∘ labelMap p S T Q')) := fun U => by
    rw [← Finset.image_image]
    exact (lift_face p S T Q' U).trans (pieceFace_coarse hPQ _)
  have hc' : ∀ U : Finset (PieceLabel (T.src Q').val),
      DR.subspaceMap p.Y (pieceFace (T.src Q').val U) ≤
        pieceFace Q.val (U.image (labelMap p S T Q ∘ PieceLabel.coarse hPQ')) := fun U => by
    rw [← labelMap_coarse p S T hPQ]
    exact hc U
  refine (along_after (frameCoeff p S T) _ _ _ _ _ _ (PieceLabel.coarse hPQ)
    (pieceFace_coarse hPQ) _ (lift_face p S T Q') hc).trans ?_
  refine (along_congr (frameCoeff p S T) _ _ _ _ (labelMap_coarse p S T hPQ hPQ') hc hc').trans ?_
  exact (along_before (frameCoeff p S T) _ _ _ _ _ _ (PieceLabel.coarse hPQ')
    (pieceFace_coarse hPQ') _ (lift_face p S T Q) hc').symm

set_option maxHeartbeats 2000000 in
def liftNat : frameSystem S.B S.frames ⟶
    T.src.monotone.functor ⋙ frameSystem T.sub.B T.sub.frames where
  app Q := liftAt p S T Q
  naturality Q Q' f := by
    have h : Q ≤ Q' := leOfHom f
    change partStep (RigidCech.singleK S.frames.Fpre) (show Q.val ≤ Q'.val from h) ≫
        liftAt p S T Q' =
      liftAt p S T Q ≫ partStep (RigidCech.singleK T.sub.frames.Fpre)
        (show (T.src Q).val ≤ (T.src Q').val from T.src.mono h)
    exact step_lift p S T h

def resLift : SA.complex917 S.B S.frames ⟶ SA.complex917 T.sub.B T.sub.frames :=
  Hocolim.map (D := frameSystem S.B S.frames) (E := frameSystem T.sub.B T.sub.frames) T.src
    (liftNat p S T)

theorem resLift_gen (m : ℤ) (q : ℕ) (σ : Fin (q+1) →o S.B.Refines)
    (v : ((frameSystem S.B S.frames).obj (σ 0)).X (m + (q : ℤ))) :
    (resLift p S T).f m (Hocolim.tinj (frameSystem S.B S.frames) m q
        (Hocolim.inj (frameSystem S.B S.frames) q _ σ v)) =
      Hocolim.tinj (frameSystem T.sub.B T.sub.frames) m q
        (Hocolim.inj (frameSystem T.sub.B T.sub.frames) q _ (T.src.comp σ)
          ((liftAt p S T (σ 0)).f (m + (q : ℤ)) v)) := by
  change Hocolim.mapLinear T.src (liftNat p S T) m (Hocolim.tinj (frameSystem S.B S.frames) m q
    (Hocolim.inj (frameSystem S.B S.frames) q _ σ v)) = _
  rw [Hocolim.mapLinear_tinj, Hocolim.mapColumn_inj]
  rfl

theorem lift_incl (P : S.B.Refines) :
    liftAt p S T P ≫ partMap (singleMap T.sub.frames.inclusion) (T.src P).val =
      partMap (singleMap S.frames.inclusion) P.val ≫ rhoPiece p P.val ≫
        partStep (RigidCech.singleK p.source) (restr_src p S T P) := by
  have hlab : labelRestr p P.val ∘ PieceLabel.coarse (restr_src p S T P) = labelMap p S T P := by
    funext v
    obtain ⟨y, hy⟩ := v.nonempty
    exact PieceLabel.eq_of_mem (mem_labelRestr p _ _ y (PieceLabel.subset_coarse _ v hy))
      (mem_labelMap p S T P v y hy)
  have hc : ∀ U : Finset (PieceLabel (T.src P).val),
      DR.subspaceMap p.Y (pieceFace (T.src P).val U) ≤
        pieceFace P.val (U.image
          (labelRestr p P.val ∘ PieceLabel.coarse (restr_src p S T P))) := fun U => by
    rw [hlab]
    exact lift_face p S T P U
  have hρ : rhoPiece p P.val ≫ partStep (RigidCech.singleK p.source) (restr_src p S T P) =
      (alongDatum (idCoeff p) (pieceFace P.val) (pieceFace_mono _) (pieceFace (T.src P).val)
        (pieceFace_mono _) (labelMap p S T P) (lift_face p S T P)).pullback :=
    (along_before (idCoeff p) _ _ _ _ _ _ (PieceLabel.coarse (restr_src p S T P))
      (pieceFace_coarse _) _ (restr_face p P.val) hc).trans
      (along_congr (idCoeff p) _ _ _ _ hlab hc (lift_face p S T P))
  rw [hρ]
  refine (PullDatum.pullback_natural
    (alongDatum (frameCoeff p S T) (pieceFace P.val) (pieceFace_mono _) (pieceFace (T.src P).val)
      (pieceFace_mono _) (labelMap p S T P) (lift_face p S T P))
    (alongDatum (idCoeff p) (pieceFace P.val) (pieceFace_mono _) (pieceFace (T.src P).val)
      (pieceFace_mono _) (labelMap p S T P) (lift_face p S T P))
    (faceMap (singleMap T.sub.frames.inclusion) (pieceFace (T.src P).val) (pieceFace_mono _))
    (faceMap (singleMap S.frames.inclusion) (pieceFace P.val) (pieceFace_mono _))
    (fun U => ?_)).symm
  change zeroC.map (coefMap (frameCoeff p S T) _ _ _) ≫
      zeroC.map (T.sub.frames.inclusion.app (Opposite.op _)) =
    zeroC.map (S.frames.inclusion.app (Opposite.op _)) ≫ zeroC.map (coefMap (idCoeff p) _ _ _)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem lift_gamma (P : S.B.Refines) :
    liftAt p S T P ≫ (gammaCocone T.sub.B T.sub.frames).ι.app (T.src P) =
      (gammaCocone S.B S.frames).ι.app P ≫ rhoPart p := by
  change liftAt p S T P ≫ partMap (singleMap T.sub.frames.inclusion) (T.src P).val ≫
      partIn (RigidCech.singleK p.source) (T.src P).val =
    (partMap (singleMap S.frames.inclusion) P.val ≫ partIn (RigidCech.singleK F) P.val) ≫
      rhoPart p
  rw [Category.assoc, partIn_rho,
    ← partStep_in (RigidCech.singleK p.source) (restr_src p S T P),
    ← Category.assoc (liftAt p S T P), lift_incl]
  simp only [Category.assoc]

theorem res_gamma : resLift p S T ≫ SA.gamma T.sub.B T.sub.frames =
    SA.gamma S.B S.frames ≫ rhoPart p := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  refine ChainDuality.cochains_ext (frameSystem S.B S.frames) fun q σ v => ?_
  change (Hocolim.aug (frameSystem T.sub.B T.sub.frames)
        (gammaCocone T.sub.B T.sub.frames)).f m ((resLift p S T).f m
        (Hocolim.tinj (frameSystem S.B S.frames) m q
          (Hocolim.inj (frameSystem S.B S.frames) q _ σ v))) =
    (rhoPart p).f m ((Hocolim.aug (frameSystem S.B S.frames) (gammaCocone S.B S.frames)).f m
      (Hocolim.tinj (frameSystem S.B S.frames) m q
        (Hocolim.inj (frameSystem S.B S.frames) q _ σ v)))
  rw [resLift_gen, Hocolim.aug_tinj, Hocolim.aug_tinj]
  cases q with
  | zero =>
    have key := congrArg (fun k => k.f (m + ((0 : ℕ) : ℤ)) v) (lift_gamma p S T (σ 0))
    change Hocolim.augZero (frameSystem T.sub.B T.sub.frames)
          (gammaCocone T.sub.B T.sub.frames) (m + ((0 : ℕ) : ℤ)) m (by simp)
          (Hocolim.inj (frameSystem T.sub.B T.sub.frames) 0 _ (T.src.comp σ)
            ((liftAt p S T (σ 0)).f (m + ((0 : ℕ) : ℤ)) v)) =
      (rhoPart p).f m (Hocolim.augZero (frameSystem S.B S.frames) (gammaCocone S.B S.frames)
          (m + ((0 : ℕ) : ℤ)) m (by simp) (Hocolim.inj (frameSystem S.B S.frames) 0 _ σ v))
    rw [augZero_cast, augZero_cast]
    refine (congrArg _ key).trans ?_
    exact (map_cast (rhoPart p) _ _).symm
  | succ q => exact (map_zero ((rhoPart p).f m).hom).symm

/-! ## The duality square -/

theorem chainRead_lift (Q : S.B.Refines) (m : ℤ) (k : ℕ) (h : m = -(k : ℤ))
    (c : ↥((transportComplex R (T.sub.B.transport (T.src Q))).X m)) :
    ChainDuality.chainRead S Q m k h ((transportChainMap R (T.lift.push Q)).f m c) =
      transportPush R (T.lift.push Q) k (ChainDuality.chainRead T.sub (T.src Q) m k h c) := by
  subst h
  cases k with
  | zero => exact congrArg (fun f => f c) (transportChainMap_degree R (T.lift.push Q) 0)
  | succ k => exact congrArg (fun f => f c) (transportChainMap_f R (T.lift.push Q) k)

def faceRestr (K : KSet ↥p.Y) (L : KSet X) (h : DR.subspaceMap p.Y K ≤ L) :
    ↥(S.frames.sections L) →ₗ[R] ↥(T.sub.frames.sections K) :=
  (coefMap (frameCoeff p S T) K L h).hom

def pullY (Q : S.B.Refines) (k : ℕ) (w : ChainDuality.Faces S Q k) :
    ChainDuality.Faces T.sub (T.src Q) k := fun U =>
  if e : (U.val.image (labelMap p S T Q)).card = k + 1 then
    pullSign (labelMap p S T Q) U.val •
      faceRestr p S T (pieceFace (T.src Q).val U.val)
        (pieceFace Q.val (U.val.image (labelMap p S T Q))) (lift_face p S T Q U.val) (w ⟨_, e⟩)
  else 0

/-- The duality relation of `PairSetup`, propagated from the pieces to their closures. -/
theorem germ_lift (Q : S.B.Refines) (v : ↥(T.src Q).val.parts) (hv : v.val.Nonempty)
    (K : KSet ↥p.Y) (L : KSet X) (h : DR.subspaceMap p.Y K ≤ L) (hK : K.1 ⊆ closure v.val)
    (hL : L.1 ⊆ closure ((T.lift.arrow Q).vertex v).val) (y : ↥p.Y) (hy : y ∈ K.1)
    (hyL : y.val ∈ L.1)
    (m : ↥(T.sub.B.model (T.sub.B.key (T.src Q) v))) (z : ↥(S.frames.sections L))
    (hb : y.val ∈ closure (S.B.key Q ((T.lift.arrow Q).vertex v)).val)
    (hb' : y ∈ closure (T.sub.B.key (T.src Q) v).val) :
    germPair F M S.B S.θ S.ev (S.B.key Q ((T.lift.arrow Q).vertex v)) y.val hb
        ((T.lift.push Q).app v m) (DR.sectionValue F L y.val hyL z.val) =
      germPair p.source M T.sub.B T.sub.θ T.sub.ev (T.sub.B.key (T.src Q) v) y hb' m
        (DR.sectionValue p.source K y hy (faceRestr p S T K L h z).val) := by
  set W : KSet X := ⟨closure ((T.lift.arrow Q).vertex v).val, isClosed_closure.isCompact⟩
    with hWdef
  set V : KSet ↥p.Y := ⟨closure v.val, isClosed_closure.isCompact⟩ with hVdef
  have hWb : W.1 ⊆ closure (S.B.key Q ((T.lift.arrow Q).vertex v)).val := S.B.incl Q _
  have hVb : V.1 ⊆ closure (T.sub.B.key (T.src Q) v).val := T.sub.B.incl (T.src Q) v
  have hVW : DR.subspaceMap p.Y V ≤ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact closure_maps p (fun s hs => T.lift.over Q v hs) t ht
  have hLW : L ≤ W := hL
  have hyW : y.val ∈ W.1 := hL hyL
  obtain ⟨zbar, hzbar⟩ := (ChainDuality.sectionValue_bijective S _ W hWb y.val hyW).surjective
    (DR.sectionValue F L y.val hyL z.val)
  have hzbar' : DR.sectionValue F W y.val hyW zbar.val = DR.sectionValue F L y.val hyL z.val :=
    hzbar
  have hz : S.frames.res W L hLW zbar = z := by
    apply (ChainDuality.sectionValue_bijective S _ L (hL.trans hWb) y.val hyL).injective
    change DR.sectionValue F L y.val hyL (F.res W L hLW zbar.val) =
      DR.sectionValue F L y.val hyL z.val
    rw [DR.Frames.sectionValue_res]
    exact hzbar'
  obtain ⟨t, ht⟩ := hv
  have htV : t ∈ V.1 := subset_closure ht
  have htW : t.val ∈ W.1 := hVW ⟨t, htV, rfl⟩
  have step1 : germPair F M S.B S.θ S.ev (S.B.key Q ((T.lift.arrow Q).vertex v)) y.val hb
        ((T.lift.push Q).app v m) (DR.sectionValue F L y.val hyL z.val) =
      ChainDuality.pairK S _ W hWb y.val hyW ((T.lift.push Q).app v m) zbar := by
    rw [ChainDuality.pairK_apply, hzbar']
  rw [step1, ChainDuality.pairK_indep S _ W hWb y.val t.val hyW htW, ChainDuality.pairK_apply]
  refine (T.dual Q v t ht m (DR.sectionValue F W t.val htW zbar.val)).trans ?_
  have e1 : ∀ h', (F.res (DR.pointK t.val) (DR.subspaceMap p.Y (DR.pointK t)) h').hom
        (DR.sectionValue F W t.val htW zbar.val) =
      DR.sectionValue p.source V t htV (faceRestr p S T V W hVW zbar).val := by
    intro h'
    change (F.res (DR.pointK t.val) (DR.subspaceMap p.Y (DR.pointK t)) h').hom
        ((F.res W (DR.pointK t.val) (Set.singleton_subset_iff.mpr htW)).hom zbar.val) =
      (F.res (DR.subspaceMap p.Y V) (DR.subspaceMap p.Y (DR.pointK t))
        ((DR.subspaceMap p.Y).monotone (show DR.pointK t ≤ V from
          Set.singleton_subset_iff.mpr htV))).hom
        ((F.res W (DR.subspaceMap p.Y V) hVW).hom zbar.val)
    rw [← ModuleCat.comp_apply, F.res_comp, ← ModuleCat.comp_apply, F.res_comp]
  rw [e1]
  change ChainDuality.pairK T.sub _ V hVb t htV m (faceRestr p S T V W hVW zbar) = _
  rw [ChainDuality.pairK_indep T.sub _ V hVb t y htV (hK hy), ChainDuality.pairK_apply]
  refine congrArg _ ?_
  have hKV : K ≤ V := hK
  have e2 : faceRestr p S T K L h z =
      T.sub.frames.res V K hKV (faceRestr p S T V W hVW zbar) := by
    rw [← hz]
    apply Subtype.ext
    change (F.res L (DR.subspaceMap p.Y K) h).hom ((F.res W L hLW).hom zbar.val) =
      (F.res (DR.subspaceMap p.Y V) (DR.subspaceMap p.Y K)
        ((DR.subspaceMap p.Y).monotone hKV)).hom
        ((F.res W (DR.subspaceMap p.Y V) hVW).hom zbar.val)
    rw [← ModuleCat.comp_apply, F.res_comp, ← ModuleCat.comp_apply, F.res_comp]
  rw [e2]
  exact (DR.Frames.sectionValue_res _ _ _ _ y hy).symm

open scoped Classical in
/-- Pushforward of chains along the lift is adjoint to the pullback of frame cochains. -/
theorem pairP_lift (Q : S.B.Refines) (k : ℕ)
    (g : transportGroup R (T.sub.B.transport (T.src Q)) k) (w : ChainDuality.Faces S Q k) :
    ChainDuality.pairP S Q k (transportPush R (T.lift.push Q) k g) w =
      ChainDuality.pairP T.sub (T.src Q) k g (pullY p S T Q k w) := by
  letI := nerveOrder Q.val
  letI := nerveOrder (T.src Q).val
  induction g using DirectSum.induction_on with
  | H_zero => simp only [map_zero, LinearMap.zero_apply]
  | H_plus a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | H_basic U x =>
    rw [← DirectSum.lof_eq_of R, ChainDuality.pairP_lof]
    obtain ⟨y, hy⟩ := ChainDuality.face_point U
    rw [ChainDuality.pairT_apply T.sub (T.src Q) k U x _ y hy]
    set arrow := T.lift.arrow Q with harrow
    have himage : ((ChainDuality.labels U).image (labelMap p S T Q)).image PieceLabel.vertex =
        U.val.image arrow.vertex := by
      rw [← ChainDuality.image_labels U, Finset.image_image, Finset.image_image]
      rfl
    have hcard : ((ChainDuality.labels U).image (labelMap p S T Q)).card =
        (U.val.image arrow.vertex).card := by
      rw [← himage, Finset.card_image_of_injective _ PieceLabel.vertex_injective]
    by_cases hinj : Set.InjOn arrow.vertex U.val
    swap
    · rw [transportPush_collapsed R (T.lift.push Q) k U x hinj, map_zero, LinearMap.zero_apply]
      have hne : ¬ ((ChainDuality.lab U).val.image (labelMap p S T Q)).card = k + 1 := by
        intro e
        change ((ChainDuality.labels U).image (labelMap p S T Q)).card = k + 1 at e
        exact hinj (Finset.card_image_iff.mp ((hcard.symm.trans e).trans U.2.1.symm))
      have h0 : pullY p S T Q k w (ChainDuality.lab U) = 0 := dif_neg hne
      rw [h0]
      simp only [ZeroMemClass.coe_zero, map_zero]
    · rw [transportPush_lof R (T.lift.push Q) k U x hinj, map_smul, LinearMap.smul_apply,
        ChainDuality.pairP_lof]
      set U' := arrow.imageFace U hinj with hU'
      have himg : (ChainDuality.labels U).image (labelMap p S T Q) = ChainDuality.labels U' := by
        apply Finset.image_injective PieceLabel.vertex_injective
        rw [himage, ChainDuality.image_labels]
        exact Finset.ext fun v =>
          ⟨fun hv => ChainDuality.mem_image_iff'.mpr (ChainDuality.mem_image_iff'.mp hv),
            fun hv => ChainDuality.mem_image_iff'.mpr (ChainDuality.mem_image_iff'.mp hv)⟩
      have e : ((ChainDuality.lab U).val.image (labelMap p S T Q)).card = k + 1 := by
        change ((ChainDuality.labels U).image (labelMap p S T Q)).card = k + 1
        rw [himg, ChainDuality.card_labels]
      have hKL : DR.subspaceMap p.Y (pieceFace (T.src Q).val (ChainDuality.lab U).val) ≤
          pieceFace Q.val (ChainDuality.lab U').val := by
        have := lift_face p S T Q (ChainDuality.labels U)
        rwa [himg] at this
      have hyQ : y.val ∈ (pieceFace Q.val (ChainDuality.lab U').val).1 := hKL ⟨y, hy, rfl⟩
      have hsign : pullSign (labelMap p S T Q) (ChainDuality.labels U) =
          pullSign arrow.vertex U.val := by
        unfold pullSign inversions
        congr 1
        refine Finset.card_bij (fun ab _ => (ab.1.vertex, ab.2.vertex)) ?_ ?_ ?_
        · intro ab hab
          rw [Finset.mem_filter, Finset.mem_product] at hab ⊢
          exact ⟨⟨(ChainDuality.mem_labels U _).mp hab.1.1,
            (ChainDuality.mem_labels U _).mp hab.1.2⟩, hab.2⟩
        · intro a _ b _ e'
          rw [Prod.mk.injEq] at e'
          exact Prod.ext (PieceLabel.vertex_injective e'.1) (PieceLabel.vertex_injective e'.2)
        · intro c hc
          rw [Finset.mem_filter, Finset.mem_product] at hc
          refine ⟨(⟨c.1, ChainDuality.vertex_nonempty U _ hc.1.1⟩,
            ⟨c.2, ChainDuality.vertex_nonempty U _ hc.1.2⟩), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(ChainDuality.mem_labels U _).mpr hc.1.1,
            (ChainDuality.mem_labels U _).mpr hc.1.2⟩, hc.2⟩
      have hmin : transportMin U ∈ U.val := transportMin_mem U
      have hne := ChainDuality.vertex_nonempty U _ hmin
      have hK : (pieceFace (T.src Q).val (ChainDuality.lab U).val).1 ⊆
          closure (transportMin U).val := fun t ht =>
        (mem_pieceFace _ _ t).mp ht ⟨transportMin U, hne⟩
          ((ChainDuality.mem_labels U _).mpr hmin)
      have hmin' : arrow.vertex (transportMin U) ∈ U'.val :=
        ChainDuality.mem_image_iff'.mpr ⟨_, hmin, rfl⟩
      have hne' : (arrow.vertex (transportMin U)).val.Nonempty :=
        hne.elim fun t ht => ⟨p.incl t, T.lift.over Q _ ht⟩
      have hL : (pieceFace Q.val (ChainDuality.lab U').val).1 ⊆
          closure (arrow.vertex (transportMin U)).val := fun t ht =>
        (mem_pieceFace _ _ t).mp ht ⟨arrow.vertex (transportMin U), hne'⟩
          ((ChainDuality.mem_labels U' _).mpr hmin')
      have hyk : y.val ∈ closure (S.B.key Q (arrow.vertex (transportMin U))).val :=
        S.B.incl Q _ (hL hyQ)
      have h1 : pullY p S T Q k w (ChainDuality.lab U) = pullSign arrow.vertex U.val •
          faceRestr p S T _ _ hKL (w (ChainDuality.lab U')) := by
        have key : ∀ (V : {V : Finset (PieceLabel Q.val) // V.card = k + 1})
            (_ : V = ChainDuality.lab U')
            (h' : DR.subspaceMap p.Y (pieceFace (T.src Q).val (ChainDuality.lab U).val) ≤
              pieceFace Q.val V.val),
            faceRestr p S T _ _ h' (w V) =
              faceRestr p S T _ _ hKL (w (ChainDuality.lab U')) := by
          intro V hV h'
          subst hV
          rfl
        refine (dif_pos e).trans ?_
        exact congrArg₂ (· • ·) hsign (key ⟨_, e⟩ (Subtype.ext himg) _)
      have h2 : DR.sectionValue p.source _ y hy (pullY p S T Q k w (ChainDuality.lab U)).val =
          pullSign arrow.vertex U.val • DR.sectionValue p.source _ y hy
            (faceRestr p S T _ _ hKL (w (ChainDuality.lab U'))).val := by
        rw [h1]
        change DR.sectionValue p.source _ y hy ((T.sub.frames.sections _).subtype
          (pullSign arrow.vertex U.val • _)) = _
        rw [map_zsmul, map_zsmul]
        rfl
      rw [h2, map_zsmul, ChainDuality.pairT_apply S Q k U' _ w y.val hyQ,
        Int.cast_smul_eq_zsmul R (pullSign arrow.vertex U.val)]
      refine congrArg _ ?_
      refine Eq.trans (LinearMap.congr_fun (show
        germPair F M S.B S.θ S.ev (S.B.key Q (transportMin U')) y.val
            (ChainDuality.face_subset S Q U' hyQ)
            (transportPushCoefficient R (T.lift.push Q) U hinj x) =
          germPair F M S.B S.θ S.ev (S.B.key Q (arrow.vertex (transportMin U))) y.val hyk
            ((T.lift.push Q).app (transportMin U) x) from
        ChainDuality.germ_change S _ _ y.val hyk _ _ _) _) ?_
      exact germ_lift p S T Q (transportMin U) hne _ _ hKL hK hL y hy hyQ x
        (w (ChainDuality.lab U')) hyk _

theorem levelPair_lift (Q : S.B.Refines) (m j : ℤ) (hj : j = -m)
    (c : ↥((transportComplex R (T.sub.B.transport (T.src Q))).X m))
    (v : (partSys (RigidCech.singleK S.frames.Fpre) Q.val).Cochains j) :
    ChainDuality.levelPair S Q m j hj ((transportChainMap R (T.lift.push Q)).f m c) v =
      ChainDuality.levelPair T.sub (T.src Q) m j hj c ((liftAt p S T Q).f j v) := by
  induction v using DirectSum.induction_on with
  | H_zero => simp only [map_zero]
  | H_plus a b ha hb => simp only [map_add, ha, hb]
  | H_basic q y =>
    rw [← DirectSum.lof_eq_of R]
    refine Eq.trans ?_ (congrArg (ChainDuality.levelPair T.sub (T.src Q) m j hj c)
      (PullDatum.pullback_lof _ j q y)).symm
    by_cases hm : m = -(q : ℤ)
    swap
    · rw [ChainDuality.levelPair_neg S Q m j hj _ q hm,
        ChainDuality.levelPair_neg T.sub (T.src Q) m j hj c q hm]
    have hjq : j - (q : ℤ) = 0 := by omega
    rw [ChainDuality.levelPair_pos S Q m j hj _ q hm,
      ChainDuality.levelPair_pos T.sub (T.src Q) m j hj c q hm,
      chainRead_lift p S T Q m q hm, pairP_lift]
    refine congrArg _ ?_
    funext U
    change pullY p S T Q q (ChainDuality.colRead S Q q j (by omega) y) U =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (T.sub.frames.Fpre.obj (pieceFace (T.src Q).val U.val)) (j - (q : ℤ)) hjq).hom
        ((alongDatum (frameCoeff p S T) (pieceFace Q.val) (pieceFace_mono _)
          (pieceFace (T.src Q).val) (pieceFace_mono _) (labelMap p S T Q)
          (lift_face p S T Q)).column q (j - (q : ℤ)) y U)
    rw [PullDatum.column_apply]
    unfold pullY
    by_cases e : (U.val.image (labelMap p S T Q)).card = q + 1
    · rw [dif_pos e, dif_pos e]
      refine Eq.trans ?_ (map_zsmul _ _ _).symm
      exact congrArg _ (ChainDuality.single_read _ _ hjq _).symm
    · rw [dif_neg e, dif_neg e, map_zero]

theorem push_theta (n : ℤ) (x : (localSteenrod R T.sub.B).X n) (i : ℤ)
    (w : (SA.complex917 S.B S.frames).X i) :
    ChainDuality.thetaS S n ((T.lift.pushforward R).f n x) i w =
      ChainDuality.thetaS T.sub n x i ((resLift p S T).f i w) := by
  by_cases hi : i + n = 0
  swap
  · exact (ChainDuality.coefficient_eq_zero M _ hi _).trans
      (ChainDuality.coefficient_eq_zero M _ hi _).symm
  obtain rfl : i = -n := by omega
  have key : ChainDuality.thetaS S n ((T.lift.pushforward R).f n x) (-n) =
      (ChainDuality.thetaS T.sub n x (-n)).comp ((resLift p S T).f (-n)).hom := by
    refine ChainDuality.cochains_ext (frameSystem S.B S.frames) fun q σ v => ?_
    change ChainDuality.thetaS S n ((T.lift.pushforward R).f n x) (-n)
          (Hocolim.tinj (frameSystem S.B S.frames) (-n) q
            (Hocolim.inj (frameSystem S.B S.frames) q _ σ v)) =
      ChainDuality.thetaS T.sub n x (-n) ((resLift p S T).f (-n)
          (Hocolim.tinj (frameSystem S.B S.frames) (-n) q
            (Hocolim.inj (frameSystem S.B S.frames) q _ σ v)))
    rw [resLift_gen, ChainDuality.thetaS_apply, ChainDuality.thetaS_apply,
      ChainDuality.theta_pos S n (-n) hi, ChainDuality.theta_pos T.sub n (-n) hi]
    refine congrArg _ (congrArg _ ?_)
    refine (ChainDuality.evRaw_inj S n (-n) rfl _ q σ v).trans
      (Eq.trans ?_ (ChainDuality.evRaw_inj T.sub n (-n) rfl x q (T.src.comp σ) _).symm)
    exact levelPair_lift p S T (σ 0) (n - q) (-n + q) (by omega) (x q (T.src.comp σ)) v
  exact LinearMap.congr_fun key w

theorem duality_square (Θ : localSteenrod R S.B ≅ DR.derivedDual (complex917 S.B S.frames) M)
    (ΘY : localSteenrod R T.sub.B ≅ DR.derivedDual (complex917 T.sub.B T.sub.frames) M)
    (hΘ : IsChainDuality S Θ.hom) (hΘY : IsChainDuality T.sub ΘY.hom) :
    T.lift.pushforward R ≫ Θ.hom = ΘY.hom ≫ DR.dualArrow (resLift p S T) M := by
  rw [ChainDuality.duality_unique S Θ.hom hΘ, ChainDuality.duality_unique T.sub ΘY.hom hΘY]
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  refine funext fun i => LinearMap.ext fun w => ?_
  exact push_theta p S T n x i w

end Pair

/-! ## Lemma A.9.12 for a closed pair -/

/-- A.9.11–A.9.12 for every closed pair and every choice of descent data. -/
def Statement : Prop :=
  ∀ {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (p : DR.ClosedPair F) [CompactSpace ↥p.Y]
    (S : SA.DualSetup F M) (T : SA.PairSetup p S), SA.RelativeDualityStatement p S T

theorem proved : Statement := by
  intro R _ X _ _ _ F M p _ S T Θ ΘY lam lamY hΘ hΘY hlam hlamY
  have hF : DR.finiteLocalSheaf F := p.coeff
  have hFY : DR.finiteLocalSheaf p.source :=
    ⟨DR.DualSheaf.sheaf_on p.coeff p.closed, DR.DualSheaf.finiteLocal_on p.coeff.2 p.Y⟩
  haveI : IsIso (SA.beta (RigidCech.singleK p.source)) := Resolution.isIso_beta p.source hFY
  have h1 : DR.Homotopic (resLift p S T ≫ lamY ≫ SA.beta (RigidCech.singleK p.source))
      ((lam ≫ rhoThick p) ≫ SA.beta (RigidCech.singleK p.source)) := by
    refine htp_trans (htp_comp_left _ hlamY) ?_
    rw [res_gamma, Category.assoc, ← beta_rho, ← Category.assoc]
    exact htp_comp_right (htp_symm hlam) _
  have h2 : DR.Homotopic (resLift p S T ≫ lamY) (lam ≫ rhoThick p) := by
    have := htp_comp_right h1 (inv (SA.beta (RigidCech.singleK p.source)))
    simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using this
  have h3 : DR.Homotopic (resLift p S T ≫ lamY ≫ SA.alpha (RigidCech.singleK p.source))
      ((lam ≫ SA.alpha (RigidCech.singleK F)) ≫ DR.closedRestriction p) := by
    rw [← Category.assoc, Category.assoc lam, ← rhoThick_alpha, ← Category.assoc lam]
    exact htp_comp_right h2 _
  have ha : HA.isQuasiIso (lam ≫ SA.alpha (RigidCech.singleK F)) :=
    (Resolution.proved S hF).2.2 lam hlam
  have hb : HA.isQuasiIso (lamY ≫ SA.alpha (RigidCech.singleK p.source)) :=
    (Resolution.proved T.sub hFY).2.2 lamY hlamY
  exact ⟨resLift p S T, h3, duality_square p S T Θ ΘY hΘ hΘY,
    DR.DualTriangle.fiber_kProjective _ (KProjective.dualSetup_isKProjective S)
      (KProjective.dualSetup_isKProjective T.sub),
    fiber_compare _ _ _ _ ha hb h3⟩

end ImplicitAtlas.Full.DR.CompactDual.RelativeDuality
end
