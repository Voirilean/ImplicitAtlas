import ImplicitAtlas.Impl.Full.DR.DualSheaf.Basic

/-! Sections of the dual of a finite local compact module are the locally constant
families of linear maps on the fibres. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.DR.DualSheaf
open ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

def lcomap {A B N : Type} [TopologicalSpace A] [TopologicalSpace B] [AddCommGroup N]
    [Module R N] (f : C(A, B)) : LocallyConstant B N →ₗ[R] LocallyConstant A N where
  toFun g := ⟨fun a => g (f a), g.isLocallyConstant.comp_continuous f.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lconst (A N : Type) [TopologicalSpace A] [AddCommGroup N] [Module R N] :
    N →ₗ[R] LocallyConstant A N where
  toFun c := LocallyConstant.const A c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mem_of_image {Y : Type} {S : Set Y} (A : Set S) (z : ↥(Subtype.val '' A)) : z.1 ∈ S := by
  obtain ⟨u, _, e⟩ := z.2
  exact e ▸ u.2

theorem mem_part_of_image {Y : Type} {S : Set Y} (A : Set S) (z : ↥(Subtype.val '' A)) :
    (⟨z.1, mem_of_image A z⟩ : S) ∈ A := by
  obtain ⟨u, hu, e⟩ := z.2
  have e' : (⟨z.1, mem_of_image A z⟩ : S) = u := Subtype.ext e.symm
  rw [e']
  exact hu

/-- Locally constant functions on a part of a subspace and on its image. -/
def lcImage {Y : Type} [TopologicalSpace Y] {S : Set Y} (A : Set S) (N : Type)
    [AddCommGroup N] [Module R N] :
    LocallyConstant ↥(Subtype.val '' A) N ≃ₗ[R] LocallyConstant A N where
  toFun g := lcomap (R := R) (⟨fun a => ⟨a.1.1, a.1, a.2, rfl⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩ :
      C(A, ↥(Subtype.val '' A))) g
  invFun g := lcomap (R := R) (⟨fun z => ⟨⟨z.1, mem_of_image A z⟩, mem_part_of_image A z⟩,
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val
      (fun z => mem_of_image A z)) _⟩ : C(↥(Subtype.val '' A), A)) g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := LocallyConstant.ext fun _ => rfl
  right_inv _ := LocallyConstant.ext fun _ => rfl

theorem isLocallyConstant_pi_finite {A ι N : Type} [TopologicalSpace A] [Finite ι]
    (f : A → ι → N) (h : ∀ i, IsLocallyConstant fun a => f a i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro a
  choose O hO ha hc using fun i => (IsLocallyConstant.iff_exists_open _).mp (h i) a
  exact ⟨⋂ i, O i, isOpen_iInter_of_finite hO, Set.mem_iInter.mpr ha,
    fun b hb => funext fun i => hc i b (Set.mem_iInter.mp hb i)⟩

variable (F : HA.OnCompacts R X)

/-! ### Point values and coordinates of sections over opens -/

def pv (V : Opens X) (y : X) (hy : y ∈ V) : (alphaToOpen F).obj V →ₗ[R] F.obj (pointK y) :=
  (insideπ F V (pointK y) (Set.singleton_subset_iff.mpr hy)).hom

theorem pv_res {V W : Opens X} (h : W ≤ V) (y : X) (hy : y ∈ W) (s : (alphaToOpen F).obj V) :
    pv F W y hy ((alphaToOpen F).res V W h s) = pv F V y (h hy) s :=
  ConcreteCategory.congr_hom (insideRes_π F h (pointK y)
    (Set.singleton_subset_iff.mpr hy)) s

variable {F}

section Frame

variable {S0 : Set X} (a : Frame F S0) (V : Opens X) (hV : V.1 ⊆ S0)

def liftCone : Cone (compactInsideDiagram F V) where
  pt := ModuleCat.of R (LocallyConstant V (Fin a.rank → R))
  π :=
    { app := fun K => ModuleCat.ofHom
        ((a.coord K.unop.1 (K.unop.2.trans hV)).symm.toLinearMap ∘ₗ
          lcomap (R := R) (⟨Set.inclusion K.unop.2, continuous_inclusion K.unop.2⟩ :
            C(↥K.unop.1.1, ↥V.1)))
      naturality := fun K L i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change (a.coord L.unop.1 (L.unop.2.trans hV)).symm
            (lcomap (R := R) (⟨Set.inclusion L.unop.2, continuous_inclusion L.unop.2⟩ :
              C(↥L.unop.1.1, ↥V.1)) f) =
          F.res K.unop.1 L.unop.1 (leOfHom i.unop)
            ((a.coord K.unop.1 (K.unop.2.trans hV)).symm
              (lcomap (R := R) (⟨Set.inclusion K.unop.2, continuous_inclusion K.unop.2⟩ :
                C(↥K.unop.1.1, ↥V.1)) f))
        apply (a.coord L.unop.1 (L.unop.2.trans hV)).injective
        rw [LinearEquiv.apply_symm_apply]
        apply LocallyConstant.ext
        intro y
        rw [a.natural K.unop.1 L.unop.1 (leOfHom i.unop) (K.unop.2.trans hV),
          LinearEquiv.apply_symm_apply]
        rfl }

def liftS : ModuleCat.of R (LocallyConstant V (Fin a.rank → R)) ⟶ insideSections F V :=
  limit.lift (compactInsideDiagram F V) (liftCone a V hV)

theorem liftS_π (K : KSet X) (h : K.1 ⊆ V.1) (f : LocallyConstant V (Fin a.rank → R)) :
    insideπ F V K h (liftS a V hV f) = (a.coord K (h.trans hV)).symm
      (lcomap (R := R) (⟨Set.inclusion h, continuous_inclusion h⟩ : C(↥K.1, ↥V.1)) f) :=
  ConcreteCategory.congr_hom (limit.lift_π (liftCone a V hV) (op ⟨K, h⟩)) f

theorem fiber_pv_lift (y : X) (hy : y ∈ V) (f : LocallyConstant V (Fin a.rank → R)) :
    a.fiber y (hV hy) (pv F V y hy (liftS a V hV f)) = f ⟨y, hy⟩ := by
  have e := liftS_π a V hV (pointK y) (Set.singleton_subset_iff.mpr hy) f
  change pointEval y _ (a.coord (pointK y) (Set.singleton_subset_iff.mpr (hV hy))
    (insideπ F V (pointK y) (Set.singleton_subset_iff.mpr hy) (liftS a V hV f))) = _
  rw [e, LinearEquiv.apply_symm_apply]
  rfl

def coords (s : (alphaToOpen F).obj V) : V → Fin a.rank → R :=
  fun y => a.fiber y.1 (hV y.2) (pv F V y.1 y.2 s)

theorem coords_eq_on (K : KSet X) (h : K.1 ⊆ V.1) (s : (alphaToOpen F).obj V) (y : X)
    (hy : y ∈ K.1) :
    coords a V hV s ⟨y, h hy⟩ = a.coord K (h.trans hV) (insideπ F V K h s) ⟨y, hy⟩ := by
  have e : F.res K (pointK y) (Set.singleton_subset_iff.mpr hy) (insideπ F V K h s) =
      pv F V y (h hy) s :=
    ConcreteCategory.congr_hom (insideπ_res F V K (pointK y) h
      (Set.singleton_subset_iff.mpr hy)) s
  unfold coords
  rw [← e]
  exact Frame.fiber_section a K (h.trans hV) _ y hy

variable [T2Space X] [LocallyCompactSpace X]

theorem coords_lc (s : (alphaToOpen F).obj V) : IsLocallyConstant (coords a V hV s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y
  obtain ⟨K, hK, hyK, hKV⟩ := exists_compact_subset V.2 y.2
  obtain ⟨O, hO, hyO, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (a.coord ⟨K, hK⟩ (hKV.trans hV) (insideπ F V ⟨K, hK⟩ hKV s)).isLocallyConstant
    ⟨y.1, interior_subset hyK⟩
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  refine ⟨Subtype.val ⁻¹' (interior K ∩ O'),
    (isOpen_interior.inter hO').preimage continuous_subtype_val, ⟨hyK, hyO⟩, fun z hz => ?_⟩
  have hzK : z.1 ∈ K := interior_subset hz.1
  have e1 := coords_eq_on a V hV ⟨K, hK⟩ hKV s z.1 hzK
  have e2 := coords_eq_on a V hV ⟨K, hK⟩ hKV s y.1 (interior_subset hyK)
  exact e1.trans ((hc ⟨z.1, hzK⟩ hz.2).trans e2.symm)

theorem liftS_coords (s : (alphaToOpen F).obj V) :
    liftS a V hV ⟨coords a V hV s, coords_lc a V hV s⟩ = s := by
  apply Concrete.limit_ext (compactInsideDiagram F V)
  intro j
  change insideπ F V j.unop.1 j.unop.2 (liftS a V hV ⟨coords a V hV s, coords_lc a V hV s⟩) =
    insideπ F V j.unop.1 j.unop.2 s
  rw [liftS_π]
  apply (a.coord j.unop.1 (j.unop.2.trans hV)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply LocallyConstant.ext
  intro y
  exact coords_eq_on a V hV j.unop.1 j.unop.2 s y.1 y.2

include a hV in
theorem exists_pv (y : X) (hy : y ∈ V) (c : F.obj (pointK y)) :
    ∃ s, pv F V y hy s = c := by
  refine ⟨liftS a V hV (LocallyConstant.const V (a.fiber y (hV hy) c)), ?_⟩
  apply (a.fiber y (hV hy)).injective
  rw [fiber_pv_lift]
  rfl

end Frame

variable (F) in
structure LocalFrame (y : X) where
  S : Opens X
  mem : y ∈ S
  a : Frame F S.1

def localFrame (hF : finiteLocal F) (y : X) : LocalFrame F y :=
  Classical.choice (by
    obtain ⟨U, n, hU, hy, e, he⟩ := hF y
    exact ⟨⟨⟨U, hU⟩, hy, ⟨n, e, he⟩⟩⟩)

variable [T2Space X] [LocallyCompactSpace X] (hF : finiteLocal F)

include hF in
theorem res_eq_of_pv (V : Opens X) (s t : (alphaToOpen F).obj V) (y : X) (hy : y ∈ V)
    (h : pv F V y hy s = pv F V y hy t) :
    ∃ (N : Opens X) (i : N ≤ V) (_ : y ∈ N),
      (alphaToOpen F).res V N i s = (alphaToOpen F).res V N i t := by
  let L := localFrame hF y
  let N : Opens X := V ⊓ L.S
  have hN : N.1 ⊆ L.S.1 := Set.inter_subset_right
  have hyN : y ∈ N := ⟨hy, L.mem⟩
  let s' := (alphaToOpen F).res V N inf_le_left s
  let t' := (alphaToOpen F).res V N inf_le_left t
  have hs := coords_lc L.a N hN s'
  have ht := coords_lc L.a N hN t'
  have e0 : coords L.a N hN s' ⟨y, hyN⟩ = coords L.a N hN t' ⟨y, hyN⟩ := by
    refine congrArg (L.a.fiber y _) ?_
    exact (pv_res F inf_le_left y hyN s).trans (h.trans (pv_res F inf_le_left y hyN t).symm)
  obtain ⟨O, hO, hyO, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp hs ⟨y, hyN⟩
  obtain ⟨O', hO', hyO', hc'⟩ := (IsLocallyConstant.iff_exists_open _).mp ht ⟨y, hyN⟩
  let N' : Opens X := ⟨Subtype.val '' (O ∩ O'), N.2.isOpenMap_subtype_val _ (hO.inter hO')⟩
  have hN' : N' ≤ N := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  refine ⟨N', hN'.trans inf_le_left, ⟨⟨y, hyN⟩, ⟨hyO, hyO'⟩, rfl⟩, ?_⟩
  have key : (alphaToOpen F).res N N' hN' s' = (alphaToOpen F).res N N' hN' t' := by
    have hN'S : N'.1 ⊆ L.S.1 := Set.Subset.trans hN' hN
    have ec : coords L.a N' hN'S ((alphaToOpen F).res N N' hN' s') =
        coords L.a N' hN'S ((alphaToOpen F).res N N' hN' t') := by
      funext z
      obtain ⟨z, w, hw, rfl⟩ := z
      refine congrArg (L.a.fiber w.1 _) ?_
      have es : pv F N w.1 w.2 s' = pv F N w.1 w.2 t' := by
        apply (L.a.fiber w.1 (hN w.2)).injective
        exact (hc w hw.1).trans (e0.trans (hc' w hw.2).symm)
      exact (pv_res F hN' w.1 _ s').trans (es.trans (pv_res F hN' w.1 _ t').symm)
    rw [← liftS_coords L.a N' hN'S ((alphaToOpen F).res N N' hN' s'),
      ← liftS_coords L.a N' hN'S ((alphaToOpen F).res N N' hN' t')]
    exact congrArg _ (LocallyConstant.ext fun z => congrFun ec z)
  have c1 := ConcreteCategory.congr_hom
    ((alphaToOpen F).res_comp V N N' inf_le_left hN') s
  have c2 := ConcreteCategory.congr_hom
    ((alphaToOpen F).res_comp V N N' inf_le_left hN') t
  exact c1.symm.trans (key.trans c2)

include hF in
theorem exists_section (V : Opens X) (y : X) (hy : y ∈ V) (c : F.obj (pointK y)) :
    ∃ (W : Opens X) (_ : W ≤ V) (hy' : y ∈ W) (s : (alphaToOpen F).obj W),
      pv F W y hy' s = c := by
  let L := localFrame hF y
  obtain ⟨s, hs⟩ := exists_pv L.a (V ⊓ L.S) Set.inter_subset_right y ⟨hy, L.mem⟩ c
  exact ⟨V ⊓ L.S, inf_le_left, ⟨hy, L.mem⟩, s, hs⟩

/-! ### The dual and its fibre maps -/

variable (F) (M : ModuleCat.{0} R)

abbrev G : OpenModule R X := dualOpenM F M

variable {F M}

def app {V : Opens X} (φ : (G F M).obj V) (W : Opens X) (hW : W ≤ V) :
    (alphaToOpen F).obj W →ₗ[R] (constantOpen M).obj W :=
  (φ : homSections (alphaToOpen F) (constantOpen M) V).1 ⟨W, hW⟩

theorem app_res {V : Opens X} (φ : (G F M).obj V) (W W' : Opens X) (hW : W ≤ V) (h : W' ≤ W)
    (s : (alphaToOpen F).obj W) :
    app φ W' (h.trans hW) ((alphaToOpen F).res W W' h s) =
      (constantOpen M).res W W' h (app φ W hW s) :=
  (φ : homSections (alphaToOpen F) (constantOpen M) V).2 ⟨W, hW⟩ ⟨W', h.trans hW⟩ h s

def val {V : Opens X} (φ : (G F M).obj V) (W : Opens X) (hW : W ≤ V)
    (s : (alphaToOpen F).obj W) (y : X) (hy : y ∈ W) : M :=
  cval M W y hy (app φ W hW s)

theorem val_res {V : Opens X} (φ : (G F M).obj V) (W W' : Opens X) (hW : W ≤ V) (h : W' ≤ W)
    (s : (alphaToOpen F).obj W) (y : X) (hy : y ∈ W') :
    val φ W' (h.trans hW) ((alphaToOpen F).res W W' h s) y hy = val φ W hW s y (h hy) := by
  unfold val
  rw [app_res, cval_res]

include hF in
theorem val_eq_of_pv {V : Opens X} (φ : (G F M).obj V) {W W' : Opens X} (hW : W ≤ V)
    (hW' : W' ≤ V) (s : (alphaToOpen F).obj W) (s' : (alphaToOpen F).obj W') (y : X)
    (hy : y ∈ W) (hy' : y ∈ W') (h : pv F W y hy s = pv F W' y hy' s') :
    val φ W hW s y hy = val φ W' hW' s' y hy' := by
  have hyI : y ∈ W ⊓ W' := ⟨hy, hy'⟩
  obtain ⟨N, i, hyN, e⟩ := res_eq_of_pv hF (W ⊓ W')
    ((alphaToOpen F).res W (W ⊓ W') inf_le_left s)
    ((alphaToOpen F).res W' (W ⊓ W') inf_le_right s') y hyI (by
      rw [pv_res, pv_res]
      exact h)
  have c1 := ConcreteCategory.congr_hom
    ((alphaToOpen F).res_comp W (W ⊓ W') N inf_le_left i) s
  have c2 := ConcreteCategory.congr_hom
    ((alphaToOpen F).res_comp W' (W ⊓ W') N inf_le_right i) s'
  have e' : (alphaToOpen F).res W N (i.trans inf_le_left) s =
      (alphaToOpen F).res W' N (i.trans inf_le_right) s' :=
    c1.symm.trans (e.trans c2)
  rw [← val_res φ W N hW (i.trans inf_le_left) s y hyN,
    ← val_res φ W' N hW' (i.trans inf_le_right) s' y hyN, e']

/-- The map on the fibre at `y` induced by a section of the dual. -/
def fib {V : Opens X} (φ : (G F M).obj V) (y : X) (hy : y ∈ V) :
    F.obj (pointK y) →ₗ[R] M :=
  let L := localFrame hF y
  (cval M (V ⊓ L.S) y ⟨hy, L.mem⟩) ∘ₗ (app φ (V ⊓ L.S) inf_le_left) ∘ₗ
    (liftS L.a (V ⊓ L.S) Set.inter_subset_right).hom ∘ₗ
    (lconst (R := R) (V ⊓ L.S : Opens X) (Fin L.a.rank → R)) ∘ₗ
    (L.a.fiber y L.mem).toLinearMap

theorem val_eq_fib {V : Opens X} (φ : (G F M).obj V) (W : Opens X) (hW : W ≤ V)
    (s : (alphaToOpen F).obj W) (y : X) (hy : y ∈ W) :
    val φ W hW s y hy = fib hF φ y (hW hy) (pv F W y hy s) := by
  let L := localFrame hF y
  have hyN : y ∈ V ⊓ L.S := ⟨hW hy, L.mem⟩
  change _ = val φ (V ⊓ L.S) inf_le_left (liftS L.a (V ⊓ L.S) Set.inter_subset_right
    (LocallyConstant.const _ (L.a.fiber y L.mem (pv F W y hy s)))) y hyN
  apply val_eq_of_pv hF
  apply (L.a.fiber y L.mem).injective
  exact (fiber_pv_lift L.a (V ⊓ L.S) Set.inter_subset_right y hyN
    (LocallyConstant.const _ (L.a.fiber y L.mem (pv F W y hy s)))).symm

include hF in
theorem hom_ext_fib {V : Opens X} (φ ψ : (G F M).obj V)
    (h : ∀ (y : X) (hy : y ∈ V), fib hF φ y hy = fib hF ψ y hy) : φ = ψ := by
  apply Subtype.ext
  funext W
  obtain ⟨W, hW⟩ := W
  apply LinearMap.ext
  intro s
  apply c_ext
  intro y hy
  change val φ W hW s y hy = val ψ W hW s y hy
  rw [val_eq_fib hF, val_eq_fib hF, h]

theorem fib_res {V V' : Opens X} (h : V' ≤ V) (φ : (G F M).obj V) (y : X) (hy : y ∈ V') :
    fib hF ((G F M).res V V' h φ) y hy = fib hF φ y (h hy) := by
  apply LinearMap.ext
  intro c
  obtain ⟨W, hW, hy', s, rfl⟩ := exists_section hF V' y hy c
  have e1 := val_eq_fib hF ((G F M).res V V' h φ) W hW s y hy'
  have e2 := val_eq_fib hF φ W (hW.trans h) s y hy'
  exact e1.symm.trans e2

theorem fib_add {V : Opens X} (φ ψ : (G F M).obj V) (y : X) (hy : y ∈ V) :
    fib hF (φ + ψ) y hy = fib hF φ y hy + fib hF ψ y hy := by
  apply LinearMap.ext
  intro c
  obtain ⟨W, hW, hy', s, rfl⟩ := exists_section hF V y hy c
  rw [LinearMap.add_apply, ← val_eq_fib hF _ W hW, ← val_eq_fib hF _ W hW,
    ← val_eq_fib hF _ W hW]
  exact map_add (cval M W y hy') _ _

theorem fib_smul {V : Opens X} (r : R) (φ : (G F M).obj V) (y : X) (hy : y ∈ V) :
    fib hF (r • φ) y hy = r • fib hF φ y hy := by
  apply LinearMap.ext
  intro c
  obtain ⟨W, hW, hy', s, rfl⟩ := exists_section hF V y hy c
  rw [LinearMap.smul_apply, ← val_eq_fib hF _ W hW, ← val_eq_fib hF _ W hW]
  exact map_smul (cval M W y hy') r _

theorem fib_zero {V : Opens X} (y : X) (hy : y ∈ V) : fib hF (0 : (G F M).obj V) y hy = 0 := by
  have := fib_smul hF (0 : R) (0 : (G F M).obj V) y hy
  rwa [zero_smul, zero_smul] at this

/-! ### Locally constant families of fibre maps -/

variable (F M) in
def LCfam (V : Opens X) (h : ∀ y, y ∈ V → F.obj (pointK y) →ₗ[R] M) : Prop :=
  ∀ y, y ∈ V → ∃ (S0 : Opens X) (a : Frame F S0.1) (ψ : (Fin a.rank → R) →ₗ[R] M)
    (N : Opens X) (hNV : N ≤ V) (hNS : N ≤ S0), y ∈ N ∧
      ∀ z (hz : z ∈ N), h z (hNV hz) = ψ ∘ₗ (a.fiber z (hNS hz)).toLinearMap

theorem realise_lc {V : Opens X} (h : ∀ y, y ∈ V → F.obj (pointK y) →ₗ[R] M)
    (hh : LCfam F M V h) (W : Opens X) (hW : W ≤ V) (s : (alphaToOpen F).obj W) :
    IsLocallyConstant fun y : W => h y.1 (hW y.2) (pv F W y.1 y.2 s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro y0
  obtain ⟨S0, a, ψ, N, hNV, hNS, hyN, hval⟩ := hh y0.1 (hW y0.2)
  let W' : Opens X := W ⊓ N
  have hW' : W'.1 ⊆ S0.1 := Set.Subset.trans Set.inter_subset_right hNS
  let s' := (alphaToOpen F).res W W' inf_le_left s
  have hlc := coords_lc a W' hW' s'
  obtain ⟨O, hO, hyO, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp hlc ⟨y0.1, y0.2, hyN⟩
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  have key : ∀ (z : W) (hz : z.1 ∈ N), h z.1 (hW z.2) (pv F W z.1 z.2 s) =
      ψ (coords a W' hW' s' ⟨z.1, z.2, hz⟩) := by
    intro z hz
    rw [hval z.1 hz]
    refine congrArg (fun c => ψ (a.fiber z.1 (hNS hz) c)) ?_
    exact (pv_res F inf_le_left z.1 (show z.1 ∈ W' from ⟨z.2, hz⟩) s).symm
  refine ⟨Subtype.val ⁻¹' (O' ∩ N.1), (hO'.inter N.2).preimage continuous_subtype_val,
    ⟨hyO, hyN⟩, fun z hz => ?_⟩
  rw [key z hz.2, key y0 hyN]
  exact congrArg ψ (hc ⟨z.1, z.2, hz.2⟩ hz.1)

/-- A locally constant family of fibre maps is a section of the dual. -/
def realise {V : Opens X} (h : ∀ y, y ∈ V → F.obj (pointK y) →ₗ[R] M)
    (hh : LCfam F M V h) : (G F M).obj V :=
  (⟨fun W =>
      { toFun := fun s => ofLC M W.1 ⟨fun y => h y.1 (W.2 y.2) (pv F W.1 y.1 y.2 s),
          realise_lc h hh W.1 W.2 s⟩
        map_add' := fun s t => by
          apply c_ext
          intro y hy
          rw [map_add, cval_ofLC, cval_ofLC, cval_ofLC]
          change h y _ (pv F W.1 y hy (s + t)) =
            h y _ (pv F W.1 y hy s) + h y _ (pv F W.1 y hy t)
          rw [map_add, map_add]
        map_smul' := fun r s => by
          apply c_ext
          intro y hy
          rw [RingHom.id_apply, map_smul, cval_ofLC, cval_ofLC]
          change h y _ (pv F W.1 y hy (r • s)) = r • h y _ (pv F W.1 y hy s)
          rw [map_smul, map_smul] },
    fun V' W i s => by
      apply c_ext
      intro y hy
      rw [cval_res]
      refine (cval_ofLC M _ _ y hy).trans (Eq.trans ?_ (cval_ofLC M _ _ y (i hy)).symm)
      exact congrArg (h y _) (pv_res F i y hy s)⟩ :
    homSections (alphaToOpen F) (constantOpen M) V)

theorem fib_realise {V : Opens X} (h : ∀ y, y ∈ V → F.obj (pointK y) →ₗ[R] M)
    (hh : LCfam F M V h) (y : X) (hy : y ∈ V) : fib hF (realise h hh) y hy = h y hy := by
  apply LinearMap.ext
  intro c
  obtain ⟨W, hW, hy', s, rfl⟩ := exists_section hF V y hy c
  rw [← val_eq_fib hF (realise h hh) W hW s y hy']
  exact cval_ofLC M W _ y hy'

theorem fib_lc {V : Opens X} (φ : (G F M).obj V) : LCfam F M V (fib hF φ) := by
  intro y hy
  let L := localFrame hF y
  let N : Opens X := V ⊓ L.S
  have hN : N.1 ⊆ L.S.1 := Set.inter_subset_right
  have hyN : y ∈ N := ⟨hy, L.mem⟩
  let g : (Fin L.a.rank → R) →ₗ[R] (constantOpen M).obj N :=
    (app φ N inf_le_left) ∘ₗ (liftS L.a N hN).hom ∘ₗ (lconst (R := R) N (Fin L.a.rank → R))
  choose O hO hyO hc using fun i : Fin L.a.rank => (IsLocallyConstant.iff_exists_open _).mp
    (cval_locallyConstant M N (g (Pi.single i 1))) ⟨y, hyN⟩
  let N' : Opens X := ⟨Subtype.val '' (⋂ i, O i),
    N.2.isOpenMap_subtype_val _ (isOpen_iInter_of_finite hO)⟩
  have hN' : N' ≤ N := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  refine ⟨L.S, L.a, (cval M N y hyN) ∘ₗ g, N', hN'.trans inf_le_left, hN'.trans inf_le_right,
    ⟨⟨y, hyN⟩, Set.mem_iInter.mpr hyO, rfl⟩, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hz
  apply LinearMap.ext
  intro c
  have ep : pv F N w.1 w.2 (liftS L.a N hN (LocallyConstant.const _
      (L.a.fiber w.1 (hN w.2) c))) = c := by
    apply (L.a.fiber w.1 (hN w.2)).injective
    exact fiber_pv_lift L.a N hN w.1 w.2 _
  have e1 := val_eq_fib hF φ N inf_le_left
    (liftS L.a N hN (LocallyConstant.const _ (L.a.fiber w.1 (hN w.2) c))) w.1 w.2
  rw [ep] at e1
  have e2 : (cval M N w.1 w.2) ∘ₗ g = (cval M N y hyN) ∘ₗ g := by
    apply (Pi.basisFun R (Fin L.a.rank)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact hc i w (Set.mem_iInter.mp hw i)
  exact e1.symm.trans (LinearMap.congr_fun e2 (L.a.fiber w.1 (hN w.2) c))

include hF in
theorem dual_sheaf : OpenSheafCondition (G F M) := by
  intro A U s hs
  have compat : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j),
      fib hF (s i) y hi = fib hF (s j) y hj := by
    intro i j y hi hj
    have e := congrArg (fun t => fib hF t y (show y ∈ U i ⊓ U j from ⟨hi, hj⟩)) (hs i j)
    simp only [fib_res] at e
    exact e
  have cover : ∀ y, y ∈ ⨆ a, U a → ∃ a, y ∈ U a := fun y hy => Opens.mem_iSup.mp hy
  let h : ∀ y, y ∈ (⨆ a, U a) → F.obj (pointK y) →ₗ[R] M := fun y hy =>
    fib hF (s (Classical.choose (cover y hy))) y (Classical.choose_spec (cover y hy))
  have hval : ∀ a y (hy : y ∈ U a) (hy' : y ∈ ⨆ a, U a), h y hy' = fib hF (s a) y hy :=
    fun a y hy hy' => compat _ _ _ _ _
  have hh : LCfam F M (⨆ a, U a) h := by
    intro y hy
    obtain ⟨a, ha⟩ := cover y hy
    obtain ⟨S0, b, ψ, N, hNV, hNS, hyN, hv⟩ := fib_lc hF (s a) y ha
    exact ⟨S0, b, ψ, N, hNV.trans (le_iSup U a), hNS, hyN,
      fun z hz => (hval a z (hNV hz) ((le_iSup U a) (hNV hz))).trans (hv z hz)⟩
  refine ⟨realise h hh, fun a => ?_, fun t ht => ?_⟩
  · apply hom_ext_fib hF
    intro y hy
    rw [fib_res, fib_realise]
    exact hval a y hy ((le_iSup U a) hy)
  · apply hom_ext_fib hF
    intro y hy
    obtain ⟨a, ha⟩ := cover y hy
    rw [fib_realise, hval a y ha hy, ← ht a, fib_res]

/-! ### Trivialisation over a frame -/

section Triv

variable {S0 : Set X} (a : Frame F S0) (V : Opens X) (hV : V.1 ⊆ S0)

theorem toCoords_lc (φ : (G F M).obj V) : IsLocallyConstant fun y : V => fun i : Fin a.rank =>
    fib hF φ y.1 y.2 ((a.fiber y.1 (hV y.2)).symm (Pi.single i 1)) := by
  apply isLocallyConstant_pi_finite
  intro i
  let s := liftS a V hV (LocallyConstant.const _ (Pi.single i 1))
  have e : (fun y : V => fib hF φ y.1 y.2 ((a.fiber y.1 (hV y.2)).symm (Pi.single i 1))) =
      fun y : V => cval M V y.1 y.2 (app φ V le_rfl s) := by
    funext y
    have ep : pv F V y.1 y.2 s = (a.fiber y.1 (hV y.2)).symm (Pi.single i 1) := by
      apply (a.fiber y.1 (hV y.2)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact fiber_pv_lift a V hV y.1 y.2 _
    rw [← ep]
    exact (val_eq_fib hF φ V le_rfl s y.1 y.2).symm
  rw [e]
  exact cval_locallyConstant M V _

def pairing (m : Fin a.rank → M) : (Fin a.rank → R) →ₗ[R] M :=
  (Pi.basisFun R (Fin a.rank)).constr R m

theorem pairing_single (m : Fin a.rank → M) (i : Fin a.rank) :
    pairing a m (Pi.single i 1) = m i := by
  unfold pairing
  rw [← Pi.basisFun_apply R]
  exact Basis.constr_basis _ _ _ _

theorem ofCoords_lc (hS : IsOpen S0) (f : LocallyConstant V (Fin a.rank → M)) :
    LCfam F M V (fun y hy => pairing a (f ⟨y, hy⟩) ∘ₗ (a.fiber y (hV hy)).toLinearMap) := by
  intro y hy
  let N : Opens X := ⟨Subtype.val '' (f ⁻¹' {f ⟨y, hy⟩}),
    V.2.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber _)⟩
  have hN : N ≤ V := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  refine ⟨⟨S0, hS⟩, a, pairing a (f ⟨y, hy⟩), N, hN, Set.Subset.trans hN hV,
    ⟨⟨y, hy⟩, rfl, rfl⟩, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hz
  have e : f w = f ⟨y, hy⟩ := hw
  change pairing a (f ⟨w.1, w.2⟩) ∘ₗ _ = _
  rw [show (⟨w.1, w.2⟩ : V) = w from rfl, e]

variable (hS : IsOpen S0)

def ofCoords (f : LocallyConstant V (Fin a.rank → M)) : (G F M).obj V :=
  realise (fun y hy => pairing a (f ⟨y, hy⟩) ∘ₗ (a.fiber y (hV hy)).toLinearMap)
    (ofCoords_lc a V hV hS f)

def trivEquiv : (G F M).obj V ≃ₗ[R] LocallyConstant V (Fin a.rank → M) where
  toFun φ := ⟨_, toCoords_lc hF a V hV φ⟩
  invFun f := ofCoords a V hV hS f
  map_add' φ ψ := by
    apply LocallyConstant.ext
    intro y
    funext i
    exact LinearMap.congr_fun (fib_add hF φ ψ y.1 y.2) _
  map_smul' r φ := by
    apply LocallyConstant.ext
    intro y
    funext i
    exact LinearMap.congr_fun (fib_smul hF r φ y.1 y.2) _
  left_inv φ := by
    apply hom_ext_fib hF
    intro y hy
    unfold ofCoords
    rw [fib_realise]
    have e : pairing a (fun i => fib hF φ y hy ((a.fiber y (hV hy)).symm (Pi.single i 1))) =
        fib hF φ y hy ∘ₗ (a.fiber y (hV hy)).symm.toLinearMap := by
      apply (Pi.basisFun R (Fin a.rank)).ext
      intro i
      rw [Pi.basisFun_apply, pairing_single]
      rfl
    apply LinearMap.ext
    intro c
    refine (LinearMap.congr_fun e (a.fiber y (hV hy) c)).trans ?_
    exact congrArg (fib hF φ y hy) ((a.fiber y (hV hy)).symm_apply_apply c)
  right_inv f := by
    apply LocallyConstant.ext
    intro y
    funext i
    change fib hF (ofCoords a V hV hS f) y.1 y.2
      ((a.fiber y.1 (hV y.2)).symm (Pi.single i 1)) = f y i
    unfold ofCoords
    rw [fib_realise]
    change pairing a (f y) (a.fiber y.1 (hV y.2) ((a.fiber y.1 (hV y.2)).symm (Pi.single i 1))) =
      f y i
    rw [LinearEquiv.apply_symm_apply, pairing_single]

end Triv

end ImplicitAtlas.Full.DR.DualSheaf
end
