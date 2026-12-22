import ImplicitAtlas.Specs.Full.HA.SheafInverseImage

/-! Pardon, Appendix A.1.9, A.3.5(i) and A.6 (pp. 114–119). Local operations on presheaves of
modules over open sets: restriction to an open subspace through `inverseOpen`, constant sheaves,
locally constant modules, the tensor product (the sheafification of the sectionwise tensor product)
and the dual (the internal Hom into the constant sheaf `R`).  Everything is defined for an
arbitrary commutative ring and arbitrary topological spaces; no separation or compactness is
needed for the definitions. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Restriction to an open subspace -/

/-- The inclusion of an open subspace. -/
def openInclusion (U : Opens X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction to an open subspace: the inverse image along the inclusion
(a sheafification of the neighbourhood presheaf, not a mere re-indexing). -/
def restrictOpen (F : OpenModule R X) (U : Opens X) : OpenModule R U :=
  inverseOpen (openInclusion U) F

theorem restrictOpen_obj (F : OpenModule R X) (U : Opens X) (V : Opens U) :
    (restrictOpen F U).obj V =
      ModuleCat.of R (germSections (rawInverseOpen (openInclusion U) F) V) := rfl

/-- Restriction is functorial in morphisms of presheaves. -/
def restrictOpenMap {F G : OpenModule R X} (u : F.Hom G) (U : Opens X) :
    (restrictOpen F U).Hom (restrictOpen G U) :=
  inverseOpenMap (openInclusion U) u

theorem restrictOpenMap_id (F : OpenModule R X) (U : Opens X) :
    restrictOpenMap (𝟙 F.diagram) U = 𝟙 (restrictOpen F U).diagram :=
  inverseOpenMap_id (openInclusion U) F

theorem restrictOpenMap_comp {F G H : OpenModule R X} (u : F.Hom G) (v : G.Hom H)
    (U : Opens X) :
    restrictOpenMap (u ≫ v) U = restrictOpenMap u U ≫ restrictOpenMap v U :=
  inverseOpenMap_comp (openInclusion U) u v

/-- A section over an open `V` of `X` containing an open `W ⊆ U` restricts to a section over `W`
of the restriction `restrictOpen F U`. -/
def restrictOpenSection (F : OpenModule R X) (U : Opens X) (W : Opens U) (V : Opens X)
    (h : Subtype.val '' W.1 ⊆ V.1) : F.obj V ⟶ (restrictOpen F U).obj W :=
  inverseOpenSection (openInclusion U) F W V h

/-- The restriction of sections is natural in the presheaf. -/
theorem restrictOpenSection_naturality {F G : OpenModule R X} (u : F.Hom G) (U : Opens X)
    (W : Opens U) (V : Opens X) (h : Subtype.val '' W.1 ⊆ V.1) :
    restrictOpenSection F U W V h ≫ (restrictOpenMap u U).app (op W) =
      u.app (op V) ≫ restrictOpenSection G U W V h :=
  inverseOpenSection_naturality (openInclusion U) u W V h

/-- The restriction of sections is compatible with the restriction maps in `W`. -/
theorem restrictOpenSection_res (F : OpenModule R X) (U : Opens X) {W W' : Opens U} (i : W' ≤ W)
    (V : Opens X) (h : Subtype.val '' W.1 ⊆ V.1) :
    restrictOpenSection F U W V h ≫ (restrictOpen F U).res W W' i =
      restrictOpenSection F U W' V ((Set.image_mono (show W'.1 ⊆ W.1 from i)).trans h) :=
  inverseOpenSection_res (openInclusion U) F i V h

/-- The restriction of sections is compatible with the restriction maps in `V`. -/
theorem restrictOpenSection_representative (F : OpenModule R X) (U : Opens X) (W : Opens U)
    {V V' : Opens X} (i : V' ≤ V) (h : Subtype.val '' W.1 ⊆ V'.1) :
    F.res V V' i ≫ restrictOpenSection F U W V' h =
      restrictOpenSection F U W V (h.trans (show V'.1 ⊆ V.1 from i)) :=
  inverseOpenSection_representative (openInclusion U) F W i h

/-- Restriction of a presheaf to an open subspace always yields a sheaf. -/
theorem openSheafCondition_restrictOpen (F : OpenModule R X) (U : Opens X) :
    OpenSheafCondition (restrictOpen F U) :=
  openSheafCondition_inverseOpen (openInclusion U) F

/-! ### Constant sheaves and locally constant modules -/

/-- The constant presheaf with value `M` (also on the empty set; it is not a sheaf there). -/
def constantPresheaf (M : ModuleCat.{0} R) : OpenModule R X where
  obj _ := M
  res _ _ _ := 𝟙 M
  res_id _ := rfl
  res_comp _ _ _ _ _ := Category.id_comp _

/-- The constant sheaf with value `M`: the sheafification of the constant presheaf, whose sections
are the locally represented families of germs. -/
def constantOpen (M : ModuleCat.{0} R) : OpenModule R X :=
  sheafifyOpen (constantPresheaf M)

theorem openSheafCondition_constantOpen (M : ModuleCat.{0} R) :
    OpenSheafCondition (constantOpen (X := X) M) :=
  openSheafCondition_sheafifyOpen (constantPresheaf M)

/-- The unit `M ↦ Γ(U, M_X)` of the constant sheaf. -/
def toConstantOpen (M : ModuleCat.{0} R) : (constantPresheaf (X := X) M).Hom (constantOpen M) :=
  toSheafification (constantPresheaf M)

/-- A **locally constant module** (sheaf of locally constant sections): a sheaf `F` such that
every point has an open neighbourhood `U` on which the restriction of `F` is isomorphic, as a
presheaf, to the constant sheaf with value some module `M`.  The module `M` may depend on the
point and is arbitrary: no global triviality and no fixed rank are assumed. -/
def LocallyConstantModule (F : OpenModule R X) : Prop :=
  OpenSheafCondition F ∧ ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (M : ModuleCat.{0} R),
    Nonempty ((restrictOpen F U).diagram ≅ (constantOpen (X := U) M).diagram)

/-- A locally constant module of **finite free rank** `n` (locally isomorphic to `R^n_X`);
this is the condition needed for the dual and double-dual comparisons. The rank may
vary from point to point. -/
def LocallyFiniteFree (F : OpenModule R X) : Prop :=
  OpenSheafCondition F ∧ ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (n : ℕ),
    Nonempty ((restrictOpen F U).diagram ≅
      (constantOpen (X := U) (ModuleCat.of R (Fin n → R))).diagram)

theorem LocallyFiniteFree.locallyConstant {F : OpenModule R X} (h : LocallyFiniteFree F) :
    LocallyConstantModule F :=
  ⟨h.1, fun x => by
    obtain ⟨U, hx, n, hn⟩ := h.2 x
    exact ⟨U, hx, ModuleCat.of R (Fin n → R), hn⟩⟩

/-! ### Tensor product -/

/-- The sectionwise tensor product of two presheaves. -/
def rawTensorOpen (F G : OpenModule R X) : OpenModule R X where
  obj U := ModuleCat.of R (TensorProduct R (F.obj U) (G.obj U))
  res U V h := ModuleCat.ofHom (TensorProduct.map (F.res U V h).hom (G.res U V h).hom)
  res_id U := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    simp [F.res_id, G.res_id]
  res_comp U V W h k := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    have e₁ := ConcreteCategory.congr_hom (F.res_comp U V W h k) a
    have e₂ := ConcreteCategory.congr_hom (G.res_comp U V W h k) b
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      TensorProduct.map_tmul]
    exact congrArg₂ (fun x y => x ⊗ₜ[R] y) e₁ e₂

/-- The tensor product of presheaves: the sheafification of the sectionwise tensor product
(Pardon A.1.9, A.6). -/
def tensorOpen (F G : OpenModule R X) : OpenModule R X :=
  sheafifyOpen (rawTensorOpen F G)

theorem tensorOpen_obj (F G : OpenModule R X) (U : Opens X) :
    (tensorOpen F G).obj U = ModuleCat.of R (germSections (rawTensorOpen F G) U) := rfl

/-- The tensor product is always a sheaf. -/
theorem openSheafCondition_tensorOpen (F G : OpenModule R X) :
    OpenSheafCondition (tensorOpen F G) :=
  openSheafCondition_sheafifyOpen (rawTensorOpen F G)

/-- The unit of the sheafification of the tensor product. -/
def toTensorOpen (F G : OpenModule R X) : (rawTensorOpen F G).Hom (tensorOpen F G) :=
  toSheafification (rawTensorOpen F G)

/-! ### Dual: the internal Hom into the constant sheaf `R` -/

/-- Natural transformations over the open `U` from `F` to `G`: for every open `V ≤ U` an
`R`-linear map `F(V) → G(V)`, compatible with the restriction maps inside `U`. This is the
section module of the internal Hom over `U`. -/
def homSections (F G : OpenModule R X) (U : Opens X) :
    Submodule R (∀ V : {V : Opens X // V ≤ U}, F.obj V.1 →ₗ[R] G.obj V.1) where
  carrier := {φ | ∀ (V W : {V : Opens X // V ≤ U}) (h : W.1 ≤ V.1) (a : F.obj V.1),
    φ W (F.res V.1 W.1 h a) = G.res V.1 W.1 h (φ V a)}
  zero_mem' := by
    intro V W h a
    simp
  add_mem' := by
    intro φ ψ hφ hψ V W h a
    simp [hφ V W h a, hψ V W h a]
  smul_mem' := by
    intro r φ hφ V W h a
    simp [hφ V W h a]

/-- Restriction of natural transformations to a smaller open. -/
def homSectionsRes (F G : OpenModule R X) {U V : Opens X} (h : V ≤ U) :
    homSections F G U →ₗ[R] homSections F G V where
  toFun φ := ⟨fun W => φ.1 ⟨W.1, W.2.trans h⟩, fun W W' h' a =>
    φ.2 ⟨W.1, W.2.trans h⟩ ⟨W'.1, W'.2.trans h⟩ h' a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The internal Hom of presheaves: sections over `U` are the natural transformations
`F|_U → G|_U`; the restriction maps restrict the transformations. -/
def internalHomOpen (F G : OpenModule R X) : OpenModule R X where
  obj U := ModuleCat.of R (homSections F G U)
  res _ _ h := ModuleCat.ofHom (homSectionsRes F G h)
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

theorem internalHomOpen_obj (F G : OpenModule R X) (U : Opens X) :
    (internalHomOpen F G).obj U = ModuleCat.of R (homSections F G U) := rfl

/-- The **dual** `F^∨ = Hom(F, R_X)`, the internal Hom into the constant sheaf with value `R`:
the sections over `U` are the natural transformations of the restrictions to the opens inside `U`,
not the module duals of the sections of `F` over `U`. -/
def dualOpen (F : OpenModule R X) : OpenModule R X :=
  internalHomOpen F (constantOpen (ModuleCat.of R R))

/-! ### Functoriality of the tensor product and of the internal Hom -/

/-- The sectionwise tensor product of two morphisms of presheaves. -/
def rawTensorOpenMap {F F' G G' : OpenModule R X} (u : F.Hom F') (v : G.Hom G') :
    (rawTensorOpen F G).Hom (rawTensorOpen F' G') where
  app U := ModuleCat.ofHom (TensorProduct.map (u.app U).hom (v.app U).hom)
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    have e₁ := ConcreteCategory.congr_hom (u.naturality i) a
    have e₂ := ConcreteCategory.congr_hom (v.naturality i) b
    exact congrArg₂ (fun x y => x ⊗ₜ[R] y) e₁ e₂

/-- The tensor product of morphisms of presheaves, through the sheafification. -/
def tensorOpenMap {F F' G G' : OpenModule R X} (u : F.Hom F') (v : G.Hom G') :
    (tensorOpen F G).Hom (tensorOpen F' G') :=
  sheafifyOpenMap (rawTensorOpenMap u v)

theorem toTensorOpen_naturality {F F' G G' : OpenModule R X} (u : F.Hom F') (v : G.Hom G') :
    toTensorOpen F G ≫ tensorOpenMap u v = rawTensorOpenMap u v ≫ toTensorOpen F' G' :=
  toSheafification_naturality (rawTensorOpenMap u v)

/-- The **unsigned** symmetry `a ⊗ b ↦ b ⊗ a` of the tensor product of ungraded modules.  In the
`ℤ/2`-graded setting of HA01 the exchange carries the Koszul sign `exchangeSign` (see `superFlip`);
that map is different and is not used here: no parity is attached to a presheaf of modules. -/
def rawTensorOpenSwap (F G : OpenModule R X) : (rawTensorOpen F G).Hom (rawTensorOpen G F) where
  app U := ModuleCat.ofHom (TensorProduct.comm R (F.obj U.unop) (G.obj U.unop)).toLinearMap
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    rfl

def tensorOpenSwap (F G : OpenModule R X) : (tensorOpen F G).Hom (tensorOpen G F) :=
  sheafifyOpenMap (rawTensorOpenSwap F G)

/-- Precomposition of natural transformations (contravariance in the source). -/
def internalHomOpenMapLeft {F F' : OpenModule R X} (u : F.Hom F') (G : OpenModule R X) :
    (internalHomOpen F' G).Hom (internalHomOpen F G) where
  app U := ModuleCat.ofHom
    { toFun := fun φ => ⟨fun V => (φ.1 V).comp (u.app (op V.1)).hom, by
        intro V W h a
        have e := ConcreteCategory.congr_hom (u.naturality (homOfLE h).op) a
        have e' : (u.app (op W.1)).hom (F.res V.1 W.1 h a) =
            F'.res V.1 W.1 h ((u.app (op V.1)).hom a) := e
        show φ.1 W ((u.app (op W.1)).hom (F.res V.1 W.1 h a)) =
          G.res V.1 W.1 h (φ.1 V ((u.app (op V.1)).hom a))
        rw [e']
        exact φ.2 V W h _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- Postcomposition of natural transformations (covariance in the target). -/
def internalHomOpenMapRight (F : OpenModule R X) {G G' : OpenModule R X} (v : G.Hom G') :
    (internalHomOpen F G).Hom (internalHomOpen F G') where
  app U := ModuleCat.ofHom
    { toFun := fun φ => ⟨fun V => (v.app (op V.1)).hom.comp (φ.1 V), by
        intro V W h a
        have e : (v.app (op W.1)).hom (G.res V.1 W.1 h (φ.1 V a)) =
            G'.res V.1 W.1 h ((v.app (op V.1)).hom (φ.1 V a)) :=
          ConcreteCategory.congr_hom (v.naturality (homOfLE h).op) (φ.1 V a)
        show (v.app (op W.1)).hom (φ.1 W (F.res V.1 W.1 h a)) =
          G'.res V.1 W.1 h ((v.app (op V.1)).hom (φ.1 V a))
        rw [φ.2 V W h a]
        exact e⟩
      map_add' := fun φ ψ => Subtype.ext
        (funext fun V => LinearMap.ext fun a =>
          (v.app (op V.1)).hom.map_add (φ.1 V a) (ψ.1 V a))
      map_smul' := fun r φ => Subtype.ext
        (funext fun V => LinearMap.comp_smul (v.app (op V.1)).hom r (φ.1 V)) }
  naturality _ _ _ := rfl

/-- The dual is contravariant in the presheaf. -/
def dualOpenMap {F G : OpenModule R X} (u : F.Hom G) : (dualOpen G).Hom (dualOpen F) :=
  internalHomOpenMapLeft u _

/-! ### Evaluation -/

/-- Evaluation at the top open: `φ ↦ (s ↦ φ_U(s))`. -/
def evalHomSections (F G : OpenModule R X) (U : Opens X) :
    homSections F G U →ₗ[R] F.obj U →ₗ[R] G.obj U where
  toFun φ := φ.1 ⟨U, le_rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The evaluation pairing `F^∨(U) ⊗ F(U) → R_X(U)`, `φ ⊗ s ↦ φ_U(s)`, with the HA01 convention
`Hom(A, B) ⊗ A → B`, `f ⊗ a ↦ f(a)`; it is a morphism of presheaves, hence compatible with the
restriction maps (`evalDual_res`). It is defined for every presheaf `F`. -/
def evalDual (F : OpenModule R X) :
    (rawTensorOpen (dualOpen F) F).Hom (constantOpen (ModuleCat.of R R)) where
  app U := ModuleCat.ofHom (TensorProduct.lift (evalHomSections F _ U.unop))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ s
    exact φ.2 ⟨U.unop, le_rfl⟩ ⟨V.unop, leOfHom i.unop⟩ (leOfHom i.unop) s

/-- Evaluation and restriction commute. -/
theorem evalDual_res (F : OpenModule R X) {U V : Opens X} (h : V ≤ U)
    (φ : (dualOpen F).obj U) (s : F.obj U) :
    (evalDual F).app (op V) (((rawTensorOpen (dualOpen F) F).res U V h) (φ ⊗ₜ[R] s)) =
      (constantOpen (ModuleCat.of R R)).res U V h ((evalDual F).app (op U) (φ ⊗ₜ[R] s)) :=
  ConcreteCategory.congr_hom ((evalDual F).naturality (homOfLE h).op) (φ ⊗ₜ[R] s)

/-- The canonical map to the double dual, `s ↦ (φ ↦ φ(s))`, at one open. -/
def biDualHom (F : OpenModule R X) (U : Opens X) :
    F.obj U →ₗ[R] homSections (dualOpen F) (constantOpen (ModuleCat.of R R)) U where
  toFun s := ⟨fun V => (evalHomSections F _ V.1).flip (F.res U V.1 V.2 s), by
    intro V W h φ
    have e1 := φ.2 ⟨V.1, le_rfl⟩ ⟨W.1, h⟩ h (F.res U V.1 V.2 s)
    have e2 : F.res V.1 W.1 h (F.res U V.1 V.2 s) = F.res U W.1 W.2 s :=
      ConcreteCategory.congr_hom (F.res_comp U V.1 W.1 V.2 h) s
    rw [e2] at e1
    exact e1⟩
  map_add' s t := by
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro φ
    exact congrArg (φ.1 ⟨V.1, le_rfl⟩) ((F.res U V.1 V.2).hom.map_add s t) |>.trans
      (map_add (φ.1 ⟨V.1, le_rfl⟩) _ _)
  map_smul' r s := by
    apply Subtype.ext
    funext V
    apply LinearMap.ext
    intro φ
    exact congrArg (φ.1 ⟨V.1, le_rfl⟩) ((F.res U V.1 V.2).hom.map_smul r s) |>.trans
      (map_smul (φ.1 ⟨V.1, le_rfl⟩) _ _)

/-- The canonical morphism `F → F^{∨∨}` of presheaves. -/
def biDualMap (F : OpenModule R X) : F.Hom (dualOpen (dualOpen F)) where
  app U := ModuleCat.ofHom (biDualHom F U.unop)
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext W
    apply LinearMap.ext
    intro φ
    exact congrArg (φ.1 ⟨W.1, le_rfl⟩)
      (ConcreteCategory.congr_hom (F.res_comp U.unop V.unop W.1 (leOfHom i.unop) W.2) s)

/-! ### Comparisons that need local freeness of finite rank (statements, not assumed)

The three statements below are **to be proved**; they are *not* hypotheses of anything above.
They keep their conditions: the tensor product of locally constant modules is locally constant
without a rank condition, but the dual and the double dual are only controlled for locally free
modules of finite rank; for locally constant modules of infinite rank no such claim is made.
There is no sign in any of them: the ungraded tensor product has the unsigned swap
`tensorOpenSwap`, while the Koszul sign of HA01 (`exchangeSign`, `superFlip`) belongs to the
graded modules and is not used here. -/

/-- To be proved: the tensor product of two locally constant modules is locally constant. -/
def TensorLocallyConstant (R X : Type) [CommRing R] [TopologicalSpace X] : Prop :=
  ∀ F G : OpenModule R X, LocallyConstantModule F → LocallyConstantModule G →
    LocallyConstantModule (tensorOpen F G)

/-- To be proved: the dual of a locally free module of finite rank is locally free of finite rank
(the rank may vary from point to point). -/
def DualLocallyFiniteFree (R X : Type) [CommRing R] [TopologicalSpace X] : Prop :=
  ∀ F : OpenModule R X, LocallyFiniteFree F → LocallyFiniteFree (dualOpen F)

/-- To be proved: for a locally free module of finite rank, the canonical map to the double dual
is an isomorphism on all sections. -/
def BiDualIsoOfLocallyFiniteFree (R X : Type) [CommRing R] [TopologicalSpace X] : Prop :=
  ∀ F : OpenModule R X, LocallyFiniteFree F → ∀ U : Opens X, IsIso ((biDualMap F).app (op U))

/-- The three definitions of the tensor product, the restriction and the dual do not depend on
extra data. -/
theorem tensorOpen_def (F G : OpenModule R X) :
    tensorOpen F G = sheafifyOpen (rawTensorOpen F G) := rfl

theorem dualOpen_def (F : OpenModule R X) :
    dualOpen F = internalHomOpen F (constantOpen (ModuleCat.of R R)) := rfl

theorem restrictOpen_def (F : OpenModule R X) (U : Opens X) :
    restrictOpen F U = inverseOpen (openInclusion U) F := rfl

end ImplicitAtlas.Full.HA
end
