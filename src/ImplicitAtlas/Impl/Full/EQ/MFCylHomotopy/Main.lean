import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFSatExtendHom.Main
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Proof
import ImplicitAtlas.Impl.Full.EQ.MFProductOrient.Proof
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Orient.Main
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductOr
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Regression
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.CylinderMF

/-!
# Cylinder homotopy for saturated MF-sets (Pardon §8.7, Lemma 8.7.7)

Given a saturated MF-set `Y` and a homotopy `F : X × I → Z` between `f, g : X → Z`,
we construct the cylinder MF-set `cylMF Y = Y ⊔ (Y × Δ¹)`, extend the identity on `Y`
along the inclusion `Y ↪ cylMF Y` via saturation (`MFSatExtendHom.proved`) to obtain a
retraction `ψ : cylMF Y → Y`, and push the product chains `(-1)^n · [i × Δ¹]` forward
along `ψ` to obtain a chain homotopy `H` between `f_*` and `g_*` on `mfChain Y`.
-/

open Set Filter Topology
open scoped TensorProduct
set_option maxHeartbeats 2000000

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFCylHomotopy

open Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

/-! ### Helper lemmas for `DirectSum`, `IsPLMap`, and `OrMod` -/

private theorem lof_congr {I : Type} (Y : FaceIndex I) {X : Type} [TopologicalSpace X] {n : ℕ}
    {p₁ p₂ : MFGen Y X n} (hp : p₁ = p₂) (ω : MFOr Y p₁.1.1) :
    DirectSum.lof ℤ (MFGen Y X n) (fun r => MFOr Y r.1.1) p₁ ω =
      DirectSum.lof ℤ (MFGen Y X n) (fun r => MFOr Y r.1.1) p₂
        (cast (congrArg (fun r : MFGen Y X n => MFOr Y r.1.1) hp) ω) := by
  subst hp
  rfl

private theorem isCompactPolyhedron_carrier (M : PLCellsData) (hM : M.IsPLCells) :
    IsCompactPolyhedron (Set.range M.emb) := by
  have htop : M.closedFace M.top = Set.univ :=
    Set.eq_univ_iff_forall.2 fun x => hM.2.2.2.1 (M.strat x)
  have hpoly := (hM.2.2.2.2 M.top).2.2.1.1
  simpa [htop, Set.image_univ] using hpoly

private theorem isPLMap_of_affine {X : Type*} {a b : ℕ} {e : X → Euc a}
    (hpoly : IsCompactPolyhedron (Set.range e)) (L : Euc a →ᵃ[ℝ] Euc b) :
    IsPLMap e (fun x => L (e x)) := by
  obtain ⟨T, hcov⟩ := hpoly
  refine ⟨T, ?_, fun σ _ => ⟨L, fun _ _ => rfl⟩⟩
  rw [hcov]

private def plId (M : PLCellsData) (hM : M.IsPLCells) : PLEquiv M.emb M.emb where
  toEquiv := Equiv.refl _
  pl := isPLMap_of_affine (isCompactPolyhedron_carrier M hM) (AffineMap.id ℝ (Euc M.amb))
  pl_symm := isPLMap_of_affine (isCompactPolyhedron_carrier M hM) (AffineMap.id ℝ (Euc M.amb))

private def castOrMod {a b : ℕ} (h : a = b) :
    OrMod (simplexCells a).carrier →ₗ[ℤ] OrMod (simplexCells b).carrier := by
  subst h
  exact LinearMap.id

private theorem castOrMod_gen {a b : ℕ} (h : a = b)
    (o : Orientation (simplexCells a).carrier) :
    castOrMod h (OrMod.gen o) =
      OrMod.gen (cast (congrArg (fun k => Orientation (simplexCells k).carrier) h) o) := by
  subst h
  rfl

private theorem hom_eq_cellMap {I J : Type} {U : FaceIndex I} {V : FaceIndex J}
    {φ₁ φ₂ : U.Hom V} (h : φ₁ = φ₂) (j : I) (x : U.cell j) :
    HEq (φ₁.cellMap j x) (φ₂.cellMap j x) := by
  subst h
  rfl

private theorem hom_eq_stratMap {I J : Type} {U : FaceIndex I} {V : FaceIndex J}
    {φ₁ φ₂ : U.Hom V} (h : φ₁ = φ₂) (j : I) (s : U.face j) :
    HEq (φ₁.stratMap j s) (φ₂.stratMap j s) := by
  subst h
  rfl

private def restrictCont {I : Type} (Y : MFSet I) {X : Type} [TopologicalSpace X]
    (i : I) (s : Y.toFaceIndex.face i) (α : C(Y.toFaceIndex.cell i, X)) :
    C(Y.toFaceIndex.cell (Y.toFaceIndex.child i s), X) :=
  ⟨restrictCell Y.toFaceIndex i s α, α.continuous.comp (incl_continuous Y i s)⟩

private theorem topDim_prod_simplex1 (M : PLCellsData) :
    (M.prod (simplexCells 1)).topDim = M.topDim + 1 := by
  have h1 : (simplexCells 1).dim (simplexCells 1).top = 1 := topDim_simplex1
  change M.dim M.top + (simplexCells 1).dim (simplexCells 1).top = M.dim M.top + 1
  rw [h1]

/-! ### Right unit PL isomorphism `M ≃ M × Δ⁰` and its orientation -/

private def pt0 : (simplexCells 0).space :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩⟩

private theorem pt0_unique (y : (simplexCells 0).space) : y = pt0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  have h := y.2.2
  simp only [Fin.sum_univ_one] at h
  simpa [pt0] using h

private theorem simplex0_carrier_subsingleton :
    ((simplexCells 0).carrier : Set (Euc 1)).Subsingleton := by
  rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
  rw [pt0_unique y₁, pt0_unique y₂]

private def rightUnitEquiv (M : PLCellsData) (hM : M.IsPLCells) :
    PLEquiv M.emb (M.prod (simplexCells 0)).emb := by
  let L : Euc M.amb →ᵃ[ℝ] Euc (M.amb + 1) :=
    { toFun := fun v => Fin.append v (fun _ => 1)
      linear := (appendL M.amb 1).comp (LinearMap.inl ℝ (Euc M.amb) (Euc 1))
      map_vadd' := fun p v => by
        funext k
        induction k using Fin.addCases with
        | left i => simp [appendL, Fin.append_left]
        | right j => simp [appendL, Fin.append_right] }
  have hpolyM : IsCompactPolyhedron (Set.range M.emb) := isCompactPolyhedron_carrier M hM
  have hpl : IsPLMap M.emb (fun x => (M.prod (simplexCells 0)).emb (x, pt0)) := by
    have h1 := isPLMap_of_affine hpolyM L
    simpa [L, PLCellsData.prod, pt0] using h1
  have hpoly_prod : IsCompactPolyhedron (Set.range (M.prod (simplexCells 0)).emb) := by
    have heq : Set.range (M.prod (simplexCells 0)).emb =
        appendL M.amb 1 '' (Set.range M.emb ×ˢ Set.range (simplexCells 0).emb) := by
      ext y
      simp only [Set.mem_range, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨x, p, rfl⟩
        exact ⟨M.emb x, (simplexCells 0).emb p, ⟨⟨x, rfl⟩, ⟨p, rfl⟩⟩, rfl⟩
      · rintro ⟨u, v, ⟨⟨x, rfl⟩, ⟨p, rfl⟩⟩, rfl⟩
        exact ⟨x, p, rfl⟩
    rw [heq]
    exact isCompactPolyhedron_append hpolyM
      (isCompactPolyhedron_carrier (simplexCells 0) (stdSimplexMF.valid.1 0))
  exact
    { toEquiv :=
        { toFun := fun x => (x, pt0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun p => Prod.ext rfl (pt0_unique p.2).symm }
      pl := hpl
      pl_symm := by
        have h1 := isPLMap_of_affine hpoly_prod
          (LinearMap.funLeft ℝ ℝ (Fin.castAdd 1) : Euc (M.amb + 1) →ₗ[ℝ] Euc M.amb).toAffineMap
        have hfun : (fun p : (M.prod (simplexCells 0)).space =>
            (LinearMap.funLeft ℝ ℝ (Fin.castAdd 1)).toAffineMap
              ((M.prod (simplexCells 0)).emb p)) =
            fun p => M.emb p.1 := by
          funext p
          funext i
          exact Fin.append_left _ _ i
        change IsPLMap (M.prod (simplexCells 0)).emb (fun p => M.emb p.1)
        rwa [← hfun] }

private def appendZeroEquiv {a b c : ℕ} (hb : b = 0) (hab : a + b = c) :
    Euc a ≃ₗ[ℝ] Euc c where
  toFun v := castVec hab (Fin.append v (0 : Euc b))
  invFun w := fun i => castVec hab.symm w (Fin.castAdd b i)
  left_inv v := by
    subst hb; subst hab
    funext i
    exact Fin.append_left v (0 : Euc 0) i
  right_inv w := by
    subst hb; subst hab
    funext k
    induction k using Fin.addCases with
    | left i => exact Fin.append_left (fun j => w (Fin.castAdd 0 j)) (0 : Euc 0) i
    | right j => exact Fin.elim0 j
  map_add' u v := by
    subst hb; subst hab
    funext k
    induction k using Fin.addCases with
    | left i =>
      change Fin.append (u + v) (0 : Euc 0) (Fin.castAdd 0 i) =
        Fin.append u (0 : Euc 0) (Fin.castAdd 0 i) + Fin.append v (0 : Euc 0) (Fin.castAdd 0 i)
      rw [Fin.append_left, Fin.append_left, Fin.append_left]
      rfl
    | right j => exact Fin.elim0 j
  map_smul' r v := by
    subst hb; subst hab
    funext k
    induction k using Fin.addCases with
    | left i =>
      change Fin.append (r • v) (0 : Euc 0) (Fin.castAdd 0 i) =
        r * Fin.append v (0 : Euc 0) (Fin.castAdd 0 i)
      rw [Fin.append_left, Fin.append_left]
      rfl
    | right j => exact Fin.elim0 j

private theorem isProductOrientation_right_simplex0 (M : PLCellsData) (hM : M.IsPLCells)
    (ε : Orientation M.carrier) (o₀ : Orientation (simplexCells 0).carrier)
    (ho₀ : ∀ c, o₀.sign c = 1) :
    IsProductOrientation ε o₀
      (transport (rightUnitEquiv M hM) hM.1
        (prod_emb_injective hM.1 (stdSimplexMF.valid.1 0).1) ε) := by
  set E := rightUnitEquiv M hM
  have h0 : Function.Injective (simplexCells 0).emb := (stdSimplexMF.valid.1 0).1
  have hP : Function.Injective (M.prod (simplexCells 0)).emb := prod_emb_injective hM.1 h0
  intro c₁ c₂ c hk z U g hz hU hdata hg
  have hc2 : c₂.k = 0 := chart_dim_zero simplex0_carrier_subsingleton c₂
  have hk' : c₁.k = c.k := by omega
  set c' := pullChart E hM.1 hP c
  have hz' : E.toEquiv z.1 = z := Prod.ext rfl (pt0_unique z.2).symm
  have hV : E.toEquiv ⁻¹' U ∈ 𝓝 z.1 := by
    have htop : (M.prod (simplexCells 0)).topology =
        @instTopologicalSpaceProd _ _ M.topology (simplexCells 0).topology :=
      prod_topology_eq M (simplexCells 0)
    have hopen := @Continuous.isOpen_preimage _ _ M.topology (M.prod (simplexCells 0)).topology
      E.toEquiv (@Homeomorph.continuous _ _ M.topology (M.prod (simplexCells 0)).topology (plHomeo E))
    have hcont : @Continuous M.space (M.space × (simplexCells 0).space)
        M.topology (@instTopologicalSpaceProd _ _ M.topology (simplexCells 0).topology)
        E.toEquiv :=
      @Continuous.mk _ _ M.topology
        (@instTopologicalSpaceProd _ _ M.topology (simplexCells 0).topology)
        E.toEquiv (fun s hs => by rw [← htop] at hs; exact hopen s hs)
    exact hcont.continuousAt.preimage_mem_nhds (by simpa [hz'] using hU)
  let e : Euc c₁.k ≃ₗ[ℝ] Euc c.k := appendZeroEquiv hc2 hk.symm
  let g' : Euc c₁.k →ₗ[ℝ] Euc c₁.k := e.symm.toLinearMap.comp (g.comp e.toLinearMap)
  have hdet : LinearMap.det g' = LinearMap.det g := LinearMap.det_conj g e.symm
  have hcoh := ε.coherent c₁ c' hk' (M.emb z.1) (M.emb '' (E.toEquiv ⁻¹' U)) g'
    ⟨z.1, by simpa [hz'] using hz, rfl⟩
    (by
      rintro _ ⟨m, hm, rfl⟩
      have hd := hdata (E.toEquiv m) hm
      exact ⟨hd.1, (emb_mem_pullChart E hM.1 hP c m).2 hd.2.2⟩)
    (image_mem_nhdsWithin hM.1 z.1 _ hV)
    (by
      rintro _ ⟨m, hm, rfl⟩
      have hgm := hg (E.toEquiv m) hm
      have hdiff_eq :
          castVec hk.symm (Fin.append (c₁.map (M.emb (E.toEquiv m).1))
            (c₂.map ((simplexCells 0).emb (E.toEquiv m).2))) -
          castVec hk.symm (Fin.append (c₁.map (M.emb z.1))
            (c₂.map ((simplexCells 0).emb z.2))) =
          e (c₁.map (M.emb m) - c₁.map (M.emb z.1)) := by
        funext k
        have h1 : ∀ {a b d : ℕ} (hb : b = 0) (hab : a + b = d) (u₁ u₂ : Euc a)
            (v₁ v₂ : Euc b) (k : Fin d),
            castVec hab (Fin.append u₁ v₁) k - castVec hab (Fin.append u₂ v₂) k =
              castVec hab (Fin.append (u₁ - u₂) (0 : Euc b)) k := by
          intro a b d hb hab u₁ u₂ v₁ v₂ k; subst hb; subst hab
          induction k using Fin.addCases with
          | left i =>
            change Fin.append u₁ v₁ (Fin.castAdd 0 i) - Fin.append u₂ v₂ (Fin.castAdd 0 i) =
              Fin.append (u₁ - u₂) (0 : Euc 0) (Fin.castAdd 0 i)
            rw [Fin.append_left, Fin.append_left, Fin.append_left]
            rfl
          | right j => exact Fin.elim0 j
        exact h1 hc2 hk.symm _ _ _ _ k
      dsimp only at hgm
      rw [hdiff_eq] at hgm
      have hmap1 : c'.map (M.emb m) = c.map ((M.prod (simplexCells 0)).emb (E.toEquiv m)) :=
        pullChart_map E hM.1 hP c m
      have hmap2 : c'.map (M.emb z.1) = c.map ((M.prod (simplexCells 0)).emb z) := by
        rw [pullChart_map E hM.1 hP c z.1, hz']
      have hcast : ∀ (w : Euc c.k), e.symm w = castVec hk'.symm w := by
        intro w
        funext i
        have h1 : ∀ {a b d : ℕ} (hb : b = 0) (hab : a + b = d) (had : a = d) (w : Euc d) (i : Fin a),
            castVec hab.symm w (Fin.castAdd b i) = castVec had.symm w i := by
          intro a b d hb hab had w i; subst hb; subst hab; rfl
        exact h1 hc2 hk.symm hk' w i
      change g' (c₁.map (M.emb m) - c₁.map (M.emb z.1)) =
        castVec hk'.symm (c'.map (M.emb m)) - castVec hk'.symm (c'.map (M.emb z.1))
      have hlin : castVec hk'.symm (c'.map (M.emb m)) - castVec hk'.symm (c'.map (M.emb z.1)) =
          castVec hk'.symm (c'.map (M.emb m) - c'.map (M.emb z.1)) := by
        funext i
        have h1 : ∀ {a d : ℕ} (had : a = d) (u v : Euc d) (i : Fin a),
            castVec had.symm u i - castVec had.symm v i = castVec had.symm (u - v) i := by
          intro a d had u v i; subst had; rfl
        exact h1 hk' _ _ i
      rw [hlin, hmap1, hmap2, ← hcast]
      show e.symm (g (e (c₁.map (M.emb m) - c₁.map (M.emb z.1)))) =
        e.symm (c.map ((M.prod (simplexCells 0)).emb (E.toEquiv m)) -
          c.map ((M.prod (simplexCells 0)).emb z))
      exact congrArg e.symm hgm)
  rw [hdet] at hcoh
  show ε.sign c' = ε.sign c₁ * o₀.sign c₂ * signOf (LinearMap.det g)
  rw [ho₀ c₂, mul_one]
  exact hcoh

/-! ### Induced face orientations on the cylinder `Y × Δ¹` -/

section CylFaceOr

variable {I : Type} (Y : MFSet I)

private theorem faceOr_cyl_side (i : I) (s : Y.toFaceIndex.face i)
    (hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim)
    (hchild : (cylMF Y).toFaceIndex.child (.inr i) (s, (simplexCells 1).top) =
      .inr (Y.toFaceIndex.child i s))
    (ω : MFOr Y.toFaceIndex i) (ω₁ : MFOr stdSimplexMF.toFaceIndex 1) :
    faceOr (cylMF Y).toFaceIndex (.inr i) (s, (simplexCells 1).top)
        (prodOr (Y.toFaceIndex.obj i) (simplexCells 1) (ω ⊗ₜ ω₁)) =
      orLift (transport (plOfEq (cylMF Y).toFaceIndex
          (plId ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod (simplexCells 1))
            (isPLCells_prod_mf Y stdSimplexMF (Y.toFaceIndex.child i s) 1))
          hchild)
          (prod_emb_injective (obj_emb_injective Y _) (stdSimplexMF.valid.1 1).1)
          (obj_emb_injective (cylMF Y) _))
        (transport_neg _ _ _)
        (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)) (simplexCells 1)
          (faceOr Y.toFaceIndex i s ω ⊗ₜ ω₁)) := by
  have hWP := MFWellPosed.proved
  have hPO := MFProductOrient.proved
  have h1 : ProductOriented (Y.toFaceIndex.obj i) (simplexCells 1) :=
    hWP.2 _ _ (Y.valid.1 i) (stdSimplexMF.valid.1 1)
  have h2 : ProductOriented (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)) (simplexCells 1) :=
    hWP.2 _ _ (Y.valid.1 _) (stdSimplexMF.valid.1 1)
  have hdim_cyl :
      ((cylMF Y).toFaceIndex.obj ((cylMF Y).toFaceIndex.child (.inr i)
          (s, (simplexCells 1).top))).topDim + 1 =
        ((cylMF Y).toFaceIndex.obj (.inr i)).topDim := by
    rw [hchild]
    change ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod (simplexCells 1)).topDim + 1 =
      ((Y.toFaceIndex.obj i).prod (simplexCells 1)).topDim
    rw [topDim_prod_simplex1, topDim_prod_simplex1]
    omega
  set E_id := plId ((Y.toFaceIndex.obj i).prod (simplexCells 1))
    (isPLCells_prod_mf Y stdSimplexMF i 1)
  set E_ch := plOfEq (cylMF Y).toFaceIndex
    (plId ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod (simplexCells 1))
      (isPLCells_prod_mf Y stdSimplexMF (Y.toFaceIndex.child i s) 1))
    hchild
  have hmain : ∀ (o : Orientation (Y.toFaceIndex.obj i).carrier)
      (o₁ : Orientation (simplexCells 1).carrier),
      faceOr (cylMF Y).toFaceIndex (.inr i) (s, (simplexCells 1).top)
          (prodOr (Y.toFaceIndex.obj i) (simplexCells 1) (OrMod.gen o ⊗ₜ OrMod.gen o₁)) =
        orLift (transport E_ch
            (prod_emb_injective (obj_emb_injective Y _) (stdSimplexMF.valid.1 1).1)
            (obj_emb_injective (cylMF Y) _))
          (transport_neg _ _ _)
          (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)) (simplexCells 1)
            (faceOr Y.toFaceIndex i s (OrMod.gen o) ⊗ₜ OrMod.gen o₁)) := by
    intro o o₁
    obtain ⟨o_s, ho_s, -⟩ := hWP.1 Y i s hdim o
    obtain ⟨op, hop, -⟩ := h1 o o₁
    obtain ⟨op_s, hop_s, -⟩ := h2 o_s o₁
    rw [prodOr_gen h1 o o₁ op hop, faceOr_gen hWP.1 Y i s hdim o o_s ho_s,
      prodOr_gen h2 o_s o₁ op_s hop_s, orLift_gen]
    have hface_prod : IsFaceOrientation (Prod.map (Y.toFaceIndex.incl i s) id) op op_s :=
      hPO.2.1 Y stdSimplexMF i 1 s hdim o o₁ o_s op op_s ho_s hop hop_s
    have hE_comm : ∀ x : ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod (simplexCells 1)).space,
        E_id.toEquiv (Prod.map (Y.toFaceIndex.incl i s) id x) =
        (cylMF Y).toFaceIndex.incl (.inr i) (s, (simplexCells 1).top) (E_ch.toEquiv x) := by
      intro x
      dsimp only [E_id, E_ch, plId]
      rw [plOfEq_apply]
      have htop : isTop1 (simplexCells 1).top = true :=
        (isTop1_eq_true_iff (simplexCells 1).top).2 rfl
      change (Y.toFaceIndex.incl i s x.1, x.2) =
        cylInclBool Y i s (simplexCells 1).top (isTop1 (simplexCells 1).top)
          (cast (congrArg (cylFaceIndex Y).cell hchild.symm) x)
      generalize_proofs hp1
      revert hp1
      rw [htop]
      intro hp1
      rfl
    have htr := isFaceOrientation_transport
      E_id
      (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1)
      (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1)
      E_ch
      (prod_emb_injective (obj_emb_injective Y _) (stdSimplexMF.valid.1 1).1)
      (obj_emb_injective (cylMF Y) _)
      (Prod.map (Y.toFaceIndex.incl i s) id)
      ((cylMF Y).toFaceIndex.incl (.inr i) (s, (simplexCells 1).top))
      hE_comm op op_s hface_prod
    rw [transport_self E_id rfl _ op] at htr
    exact faceOr_gen hWP.1 (cylMF Y) (.inr i) (s, (simplexCells 1).top) hdim_cyl op _ htr
  have hbil :
      ((faceOr (cylMF Y).toFaceIndex (.inr i) (s, (simplexCells 1).top)).comp
          (prodOr (Y.toFaceIndex.obj i) (simplexCells 1))) =
        ((orLift (transport E_ch
            (prod_emb_injective (obj_emb_injective Y _) (stdSimplexMF.valid.1 1).1)
            (obj_emb_injective (cylMF Y) _))
          (transport_neg _ _ _)).comp
          (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)) (simplexCells 1))).comp
          (TensorProduct.map (faceOr Y.toFaceIndex i s) LinearMap.id) := by
    refine TensorProduct.ext ?_
    refine orMod_hom_ext _ _ fun o => orMod_hom_ext _ _ fun o₁ => ?_
    exact hmain o o₁
  exact LinearMap.congr_fun hbil (ω ⊗ₜ ω₁)

private def simplex0Chart : BallChart (simplexCells 0).carrier :=
  ImplicitAtlas.Full.EQ.MFWellPosed.Product.chartAt (stdSimplexMF.valid.1 0) pt0

private def evalSimplex0 : OrMod (simplexCells 0).carrier →ₗ[ℤ] ℤ :=
  orLiftTo (fun o => ((o.sign simplex0Chart : ℤˣ) : ℤ))
    (fun o => by simp only [orientation_neg_sign, Units.val_neg])

private theorem faceOr_cyl_end (i : I) (t : (simplexCells 1).S) (ht : t ≠ (simplexCells 1).top)
    (hcard : t.1.card - 1 = 0)
    (hchild : (cylMF Y).toFaceIndex.child (.inr i) ((Y.toFaceIndex.obj i).top, t) = .inl i)
    (o₀ : Orientation (simplexCells 0).carrier) (ho₀ : ∀ c, o₀.sign c = 1)
    (ω : MFOr Y.toFaceIndex i) (ω₁ : MFOr stdSimplexMF.toFaceIndex 1) :
    faceOr (cylMF Y).toFaceIndex (.inr i) ((Y.toFaceIndex.obj i).top, t)
        (prodOr (Y.toFaceIndex.obj i) (simplexCells 1) (ω ⊗ₜ ω₁)) =
      ((-1 : ℤ) ^ (Y.toFaceIndex.obj i).topDim *
        evalSimplex0 (castOrMod hcard (faceOr stdSimplexMF.toFaceIndex 1 t ω₁))) •
        orLift (transport (plOfEq (cylMF Y).toFaceIndex (plId (Y.toFaceIndex.obj i) (Y.valid.1 i)) hchild)
            (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _))
          (transport_neg _ _ _) ω := by
  have hWP := MFWellPosed.proved
  have hPO := MFProductOrient.proved
  have hdim_t : (stdSimplexMF.toFaceIndex.obj (stdSimplexMF.toFaceIndex.child 1 t)).topDim + 1 =
      (stdSimplexMF.toFaceIndex.obj 1).topDim := by
    change (simplexCells (t.1.card - 1)).topDim + 1 = (simplexCells 1).topDim
    rw [hcard, topDim_simplex1]
    show (Finset.univ : Finset (Fin 1)).card - 1 + 1 = 1
    simp
  have hdim_cyl :
      ((cylMF Y).toFaceIndex.obj ((cylMF Y).toFaceIndex.child (.inr i)
          ((Y.toFaceIndex.obj i).top, t))).topDim + 1 =
        ((cylMF Y).toFaceIndex.obj (.inr i)).topDim := by
    rw [hchild]
    change (Y.toFaceIndex.obj i).topDim + 1 = ((Y.toFaceIndex.obj i).prod (simplexCells 1)).topDim
    rw [topDim_prod_simplex1]
  have h1 : ProductOriented (Y.toFaceIndex.obj i) (simplexCells 1) :=
    hWP.2 _ _ (Y.valid.1 i) (stdSimplexMF.valid.1 1)
  have hYtop : IsMax (Y.toFaceIndex.obj i).top := fun b _ => (Y.valid.1 i).2.2.2.1 b
  obtain ⟨hYchild, hYincl, _⟩ := Y.strict.1 i (Y.toFaceIndex.obj i).top hYtop
  set T_end := plOfEq (cylMF Y).toFaceIndex (plId (Y.toFaceIndex.obj i) (Y.valid.1 i)) hchild
  set E_id := plId ((Y.toFaceIndex.obj i).prod (simplexCells 1))
    (isPLCells_prod_mf Y stdSimplexMF i 1)
  have hmain : ∀ (o : Orientation (Y.toFaceIndex.obj i).carrier)
      (o₁ : Orientation (simplexCells 1).carrier),
      faceOr (cylMF Y).toFaceIndex (.inr i) ((Y.toFaceIndex.obj i).top, t)
          (prodOr (Y.toFaceIndex.obj i) (simplexCells 1) (OrMod.gen o ⊗ₜ OrMod.gen o₁)) =
        ((-1 : ℤ) ^ (Y.toFaceIndex.obj i).topDim *
          evalSimplex0 (castOrMod hcard
            (faceOr stdSimplexMF.toFaceIndex 1 t (OrMod.gen o₁)))) •
          orLift (transport T_end (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _))
            (transport_neg _ _ _) (OrMod.gen o) := by
    intro o o₁
    obtain ⟨o_t, ho_t, -⟩ := hWP.1 stdSimplexMF 1 t hdim_t o₁
    obtain ⟨op, hop, -⟩ := h1 o o₁
    rw [prodOr_gen h1 o o₁ op hop, faceOr_gen hWP.1 stdSimplexMF 1 t hdim_t o₁ o_t ho_t,
      orLift_gen, castOrMod_gen hcard o_t, evalSimplex0, orLiftTo_gen]
    have hright0 : IsProductOrientation o o₀
        (transport (rightUnitEquiv (Y.toFaceIndex.obj i) (Y.valid.1 i))
          (obj_emb_injective Y i)
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 0).1) o) :=
      isProductOrientation_right_simplex0 (Y.toFaceIndex.obj i) (Y.valid.1 i) o o₀ ho₀
    have hface_right : ∀ (k : ℕ) (hk : k = 0)
        (incl_t : (simplexCells k).space → (simplexCells 1).space)
        (ot : Orientation (simplexCells k).carrier)
        (hprod_t : ∀ (p : Orientation ((Y.toFaceIndex.obj i).prod (simplexCells k)).carrier),
          IsProductOrientation o ot p →
          IsFaceOrientation (Prod.map id incl_t) op
            (if Even (Y.toFaceIndex.obj i).topDim then p else -p)),
        ∀ (x0 : (simplexCells k).space),
          incl_t x0 = endPt t →
        faceOr (cylMF Y).toFaceIndex (.inr i) ((Y.toFaceIndex.obj i).top, t) (OrMod.gen op) =
          ((-1 : ℤ) ^ (Y.toFaceIndex.obj i).topDim *
            (((cast (congrArg (fun m => Orientation (simplexCells m).carrier) hk) ot).sign
              simplex0Chart : ℤˣ) : ℤ)) •
            OrMod.gen (transport T_end (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _) o) := by
      intro k hk incl_t ot hprod_t x0 hx0
      subst hk
      set R := rightUnitEquiv (Y.toFaceIndex.obj i) (Y.valid.1 i)
      have hcomm : ∀ x : (Y.toFaceIndex.obj i).space,
          E_id.toEquiv (Prod.map id incl_t (R.toEquiv x)) =
          (cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, t) (T_end.toEquiv x) := by
        intro x
        dsimp only [E_id, T_end, plId]
        rw [plOfEq_apply]
        have hfalse : isTop1 t = false := (isTop1_eq_false_iff t).2 ht
        change (x, incl_t pt0) =
          cylInclBool Y i (Y.toFaceIndex.obj i).top t (isTop1 t)
            (cast (congrArg (cylFaceIndex Y).cell hchild.symm) x)
        have hpt : pt0 = x0 := (pt0_unique x0).symm
        rw [hpt, hx0]
        generalize_proofs hp1
        revert hp1
        rw [hfalse]
        intro hp1
        change (x, endPt t) =
          (Y.toFaceIndex.incl i (Y.toFaceIndex.obj i).top
            (cast (congrArg Y.toFaceIndex.cell hYchild.symm) x), endPt t)
        rw [hYincl]
        have hcast_inv : ∀ {a b : I} (h : a = b) (x : Y.toFaceIndex.cell b),
            cast (congrArg Y.toFaceIndex.cell h) (cast (congrArg Y.toFaceIndex.cell h.symm) x) = x := by
          intro a b h x; subst h; rfl
        exact Prod.ext (hcast_inv hYchild x).symm rfl
      have hcomm' : ∀ p : ((Y.toFaceIndex.obj i).prod (simplexCells 0)).space,
          E_id.toEquiv (Prod.map id incl_t p) =
          (cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, t)
            ((plTrans (plSymm R) T_end).toEquiv p) := by
        intro p
        have hp : p = R.toEquiv p.1 := Prod.ext rfl (pt0_unique p.2)
        conv_lhs => rw [hp]
        conv_rhs => rw [hp]
        have h1 := hcomm p.1
        simpa [plTrans, plSymm] using h1
      have htr_simp : transport (plTrans (plSymm R) T_end)
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 0).1)
          (obj_emb_injective (cylMF Y) _)
          (transport R (obj_emb_injective Y i)
            (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 0).1) o) =
          transport T_end (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _) o := by
        rw [transport_trans, transport_symm_transport]
      rcases Int.units_eq_one_or (ot.sign simplex0Chart) with hpos | hneg
      · have hot_eq : ot = o₀ := orientation_ext fun c => by
          rw [sign_const simplex0_carrier_subsingleton ot simplex0Chart c, hpos, ho₀ c]
        rw [hot_eq] at hprod_t
        have hf0 := hprod_t _ hright0
        have htr := isFaceOrientation_transport
          E_id
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1)
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1)
          (plTrans (plSymm R) T_end)
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 0).1)
          (obj_emb_injective (cylMF Y) _)
          (Prod.map id incl_t)
          ((cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, t))
          hcomm' op _ hf0
        rw [transport_self E_id rfl _ op] at htr
        rw [faceOr_gen hWP.1 (cylMF Y) (.inr i) ((Y.toFaceIndex.obj i).top, t) hdim_cyl op _ htr]
        simp only [cast_eq, hpos, Units.val_one, mul_one]
        rcases Nat.even_or_odd (Y.toFaceIndex.obj i).topDim with hev | hodd
        · rw [if_pos hev, hev.neg_one_pow, one_smul, htr_simp]
        · rw [if_neg (Nat.not_even_iff_odd.2 hodd), hodd.neg_one_pow, neg_one_smul,
            transport_neg, htr_simp, orMod_gen_neg]
      · have hot_eq : ot = -o₀ := orientation_ext fun c => by
          rw [sign_const simplex0_carrier_subsingleton ot simplex0Chart c, hneg,
            orientation_neg_sign, ho₀ c]
        rw [hot_eq] at hprod_t
        have hf0 := hprod_t _ (isProductOrientation_neg_right hright0)
        have htr := isFaceOrientation_transport
          E_id
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1)
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 1).1)
          (plTrans (plSymm R) T_end)
          (prod_emb_injective (obj_emb_injective Y i) (stdSimplexMF.valid.1 0).1)
          (obj_emb_injective (cylMF Y) _)
          (Prod.map id incl_t)
          ((cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, t))
          hcomm' op _ hf0
        rw [transport_self E_id rfl _ op] at htr
        rw [faceOr_gen hWP.1 (cylMF Y) (.inr i) ((Y.toFaceIndex.obj i).top, t) hdim_cyl op _ htr]
        simp only [cast_eq, hneg, Units.val_neg, Units.val_one, mul_neg, mul_one]
        rcases Nat.even_or_odd (Y.toFaceIndex.obj i).topDim with hev | hodd
        · rw [if_pos hev, hev.neg_one_pow, neg_one_smul, transport_neg, htr_simp, orMod_gen_neg]
        · rw [if_neg (Nat.not_even_iff_odd.2 hodd), hodd.neg_one_pow, neg_neg, one_smul,
            transport_neg, transport_neg, orMod_gen_neg, orMod_gen_neg, neg_neg, htr_simp]
    refine hface_right (t.1.card - 1) hcard (stdSimplexMF.toFaceIndex.incl 1 t) o_t
      (fun p hp => hPO.2.2 Y stdSimplexMF i 1 t hdim_t o o₁ o_t op p ho_t hop hp)
      (cast (congrArg (fun k => (simplexCells k).space) hcard.symm) pt0) ?_
    have hmem_t : stdSimplexMF.toFaceIndex.incl 1 t
        (cast (congrArg (fun k => (simplexCells k).space) hcard.symm) pt0) ∈
        (simplexCells 1).closedFace t := by
      have hinc := (stdSimplexMF.valid.2 1 t).2.1
      change _ ∈ (stdSimplexMF.toFaceIndex.obj 1).closedFace t
      rw [← hinc]
      exact mem_range_self _
    rw [closedFace_ne_top ht] at hmem_t
    exact mem_singleton_iff.1 hmem_t
  let rhs_bil : MFOr Y.toFaceIndex i →ₗ[ℤ] MFOr stdSimplexMF.toFaceIndex 1 →ₗ[ℤ]
      MFOr (cylMF Y).toFaceIndex ((cylMF Y).toFaceIndex.child (.inr i) ((Y.toFaceIndex.obj i).top, t)) :=
    { toFun := fun u =>
        { toFun := fun v =>
            ((-1 : ℤ) ^ (Y.toFaceIndex.obj i).topDim *
              evalSimplex0 (castOrMod hcard (faceOr stdSimplexMF.toFaceIndex 1 t v))) •
              orLift (transport T_end (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _))
                (transport_neg _ _ _) u
          map_add' := fun v₁ v₂ => by
            simp only [map_add, mul_add, add_smul]
          map_smul' := fun c v => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            rw [← mul_smul]
            congr 1; ring }
      map_add' := fun u₁ u₂ => by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
      map_smul' := fun c u => by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply]
        rw [smul_comm] }
  have hbil :
      (faceOr (cylMF Y).toFaceIndex (.inr i) ((Y.toFaceIndex.obj i).top, t)).comp
          (prodOr (Y.toFaceIndex.obj i) (simplexCells 1)) =
        TensorProduct.lift rhs_bil := by
    refine TensorProduct.ext ?_
    refine orMod_hom_ext _ _ fun o => orMod_hom_ext _ _ fun o₁ => ?_
    simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, rhs_bil, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact hmain o o₁
  have happ := LinearMap.congr_fun hbil (ω ⊗ₜ ω₁)
  simpa [rhs_bil] using happ

end CylFaceOr

/-! ### Retraction properties on the `.inl` summand -/

private theorem cellMap_inl_eq_cast {I : Type} (Y : MFSet I)
    (ψ : (cylMF Y).toFaceIndex.Hom Y.toFaceIndex)
    (hψu : FaceIndex.Hom.comp ψ (cylInlHom Y) = FaceIndex.Hom.id Y.toFaceIndex)
    (j : I) :
    ∃ hfun : ψ.toFun (.inl j) = j,
      (∀ x : Y.toFaceIndex.cell j,
        ψ.cellMap (.inl j) x = cast (congrArg Y.toFaceIndex.cell hfun.symm) x) ∧
      (∀ s : Y.toFaceIndex.face j,
        ψ.stratMap (.inl j) s = cast (congrArg Y.toFaceIndex.face hfun.symm) s) := by
  have htoFun : ψ.toFun ∘ Sum.inl = id := congrArg FaceIndex.Hom.toFun hψu
  have hfun : ψ.toFun (.inl j) = j := congrFun htoFun j
  refine ⟨hfun, ?_, ?_⟩
  · intro x
    have h1 : HEq (ψ.cellMap (.inl j) x) x := by
      simpa [FaceIndex.Hom.comp, FaceIndex.Hom.id, cylInlHom] using hom_eq_cellMap hψu j x
    exact eq_of_heq (h1.trans (cast_heq (congrArg Y.toFaceIndex.cell hfun.symm) x).symm)
  · intro s
    have h1 : HEq (ψ.stratMap (.inl j) s) s := by
      simpa [FaceIndex.Hom.comp, FaceIndex.Hom.id, cylInlHom] using hom_eq_stratMap hψu j s
    exact eq_of_heq (h1.trans (cast_heq (congrArg Y.toFaceIndex.face hfun.symm) s).symm)

/-! ### Main theorem: Pardon §8.7, Lemma 8.7.7 -/

theorem proved :
    ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
        (f g : C(X, Z)) (F : C(X × unitInterval, Z)),
        (∀ x, F (x, 0) = f x) → (∀ x, F (x, 1) = g x) →
        let post := fun (a : C(X, Z)) (n : ℕ) =>
          show mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex Z n from
          DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (mfChain Y.toFaceIndex Z n)
            (fun p => DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n)
              (fun r => MFOr Y.toFaceIndex r.1.1) ⟨⟨p.1.1, a.comp p.1.2⟩, p.2⟩)
        ∃ H : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex Z (n + 1),
          (mfDiff Y.toFaceIndex Z 0).comp (H 0) = post g 0 - post f 0 ∧
          ∀ n, (mfDiff Y.toFaceIndex Z (n + 1)).comp (H (n + 1)) +
            (H n).comp (mfDiff Y.toFaceIndex X n) = post g (n + 1) - post f (n + 1) := by
  intro I Y hsat X Z _ _ f g F hF0 hF1
  dsimp only
  letI : ∀ j : I, Fintype (Y.toFaceIndex.face j) := fun j =>
    letI : Finite (Y.toFaceIndex.face j) := (Y.valid.1 j).2.1
    Fintype.ofFinite (Y.toFaceIndex.face j)
  set post : C(X, Z) → (n : ℕ) → mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex Z n :=
    fun a n =>
      DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (mfChain Y.toFaceIndex Z n)
        (fun p => DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n)
          (fun r => MFOr Y.toFaceIndex r.1.1) ⟨⟨p.1.1, a.comp p.1.2⟩, p.2⟩)
  -- Step 1: Retract `cylMF Y → Y` extending `id : Y → Y` via saturation
  obtain ⟨ψ, hψ, hψu⟩ := MFSatExtendHom.proved Y (cylMF Y) Y hsat
    (cylInlHom Y) (FaceIndex.Hom.id Y.toFaceIndex)
    (cylInlHom_valid Y) (cylInlHom_injective Y) (valid_id Y)
  -- Step 2: Standard orientation on `stdSimplexMF`
  obtain ⟨orient, ⟨o₀, ho₀, hor0⟩, hor_face⟩ :=
    MFSimplex.Orient.simplexStandardOrient stdSimplexMF.valid stdSimplexMF.strict
  have hWP := MFWellPosed.proved
  -- Helper: dimension of `ψ.toFun (.inr i)` is `topDim i + 1`
  have hdim_inr : ∀ i : I,
      (Y.toFaceIndex.obj (ψ.toFun (.inr i))).topDim = (Y.toFaceIndex.obj i).topDim + 1 := by
    intro i
    rw [topDim_toFun ψ hψ (.inr i)]
    exact topDim_prod_simplex1 (Y.toFaceIndex.obj i)
  -- Helper: continuous map `cylMap α : Y.cell (ψ.toFun (.inr i)) → Z`
  let cylMap : ∀ {i : I} (α : C(Y.toFaceIndex.cell i, X)),
      C(Y.toFaceIndex.cell (ψ.toFun (.inr i)), Z) := fun {i} α =>
    let hsymm : @Continuous (Y.toFaceIndex.cell (ψ.toFun (.inr i)))
        (Y.toFaceIndex.cell i × (simplexCells 1).space)
        (Y.toFaceIndex.obj (ψ.toFun (.inr i))).topology
        (@instTopologicalSpaceProd _ _ (Y.toFaceIndex.obj i).topology (simplexCells 1).topology)
        (ψ.cellMap (.inr i)).symm := by
      have htop : ((cylMF Y).toFaceIndex.obj (.inr i)).topology =
          @instTopologicalSpaceProd _ _ (Y.toFaceIndex.obj i).topology (simplexCells 1).topology :=
        prod_topology_eq (Y.toFaceIndex.obj i) (simplexCells 1)
      have h1 := (plHomeo (cellEquiv ψ hψ (.inr i))).symm.continuous
      exact ⟨fun U hU => h1.isOpen_preimage U (by rwa [htop])⟩
    let hprod : @Continuous (Y.toFaceIndex.cell i × (simplexCells 1).space) (X × unitInterval)
        (@instTopologicalSpaceProd _ _ (Y.toFaceIndex.obj i).topology (simplexCells 1).topology) _
        (fun p => (α p.1, tMap p.2)) :=
      (α.continuous.comp continuous_fst).prod_mk (tMap.continuous.comp continuous_snd)
    ⟨fun y => F (α ((ψ.cellMap (.inr i)).symm y).1, tMap ((ψ.cellMap (.inr i)).symm y).2),
      F.continuous.comp (hprod.comp hsymm)⟩
  -- Step 3: Define the chain homotopy `H n`
  let H : ∀ n, mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain Y.toFaceIndex Z (n + 1) := fun n =>
    DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (mfChain Y.toFaceIndex Z (n + 1))
      (fun p =>
        let q : MFGen Y.toFaceIndex Z (n + 1) :=
          ⟨⟨ψ.toFun (.inr p.1.1), cylMap p.1.2⟩, by rw [hdim_inr, p.2]⟩
        ((-1 : ℤ) ^ n) •
          ((DirectSum.lof ℤ (MFGen Y.toFaceIndex Z (n + 1))
              (fun r => MFOr Y.toFaceIndex r.1.1) q).comp
            ((pushOr ψ hψ (.inr p.1.1)).comp
              ((prodOr (Y.toFaceIndex.obj p.1.1) (simplexCells 1)).comp
                (TensorProduct.mk ℤ (MFOr Y.toFaceIndex p.1.1)
                  (MFOr stdSimplexMF.toFaceIndex 1) |>.flip (orient 1))))))
  have H_lof : ∀ (n : ℕ) (p : MFGen Y.toFaceIndex X n) (ω : MFOr Y.toFaceIndex p.1.1),
      H n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun r => MFOr Y.toFaceIndex r.1.1) p ω) =
        ((-1 : ℤ) ^ n) •
          DirectSum.lof ℤ (MFGen Y.toFaceIndex Z (n + 1)) (fun r => MFOr Y.toFaceIndex r.1.1)
            ⟨⟨ψ.toFun (.inr p.1.1), cylMap p.1.2⟩, by rw [hdim_inr, p.2]⟩
            (pushOr ψ hψ (.inr p.1.1)
              (prodOr (Y.toFaceIndex.obj p.1.1) (simplexCells 1) (ω ⊗ₜ orient 1))) := by
    intro n p ω
    dsimp only [H]
    rw [DirectSum.toModule_lof]
    rfl
  -- Step 4: Core boundary computation for any generator `p = ⟨⟨i, α⟩, hp⟩` and `ω`
  have hdiff_H : ∀ (n : ℕ) (p : MFGen Y.toFaceIndex X n) (ω : MFOr Y.toFaceIndex p.1.1),
      mfDiff Y.toFaceIndex Z n (H n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
          (fun r => MFOr Y.toFaceIndex r.1.1) p ω)) =
        post g n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
          (fun r => MFOr Y.toFaceIndex r.1.1) p ω) -
        post f n (DirectSum.lof ℤ (MFGen Y.toFaceIndex X n)
          (fun r => MFOr Y.toFaceIndex r.1.1) p ω) +
        ((-1 : ℤ) ^ n) •
          ∑ s : Y.toFaceIndex.face p.1.1,
            if hs : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 = n then
              let q_s : MFGen Y.toFaceIndex Z n :=
                ⟨⟨ψ.toFun (.inr (Y.toFaceIndex.child p.1.1 s)),
                  cylMap (restrictCont Y p.1.1 s p.1.2)⟩,
                  by rw [hdim_inr]; exact hs⟩
              DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1) q_s
                (pushOr ψ hψ (.inr (Y.toFaceIndex.child p.1.1 s))
                  (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)) (simplexCells 1)
                    (faceOr Y.toFaceIndex p.1.1 s ω ⊗ₜ orient 1)))
            else 0 := by
    intro n p ω
    rcases p with ⟨⟨i, α⟩, hi⟩
    rw [H_lof]
    dsimp only [post]
    simp only [DirectSum.toModule_lof, map_smul]
    set q : MFGen Y.toFaceIndex Z (n + 1) :=
      ⟨⟨ψ.toFun (.inr i), cylMap α⟩, by rw [hdim_inr, hi]⟩
    set ω_cyl := prodOr (Y.toFaceIndex.obj i) (simplexCells 1) (ω ⊗ₜ orient 1)
    have hmf : mfDiff Y.toFaceIndex Z n
        (DirectSum.lof ℤ (MFGen Y.toFaceIndex Z (n + 1)) (fun r => MFOr Y.toFaceIndex r.1.1) q
          (pushOr ψ hψ (.inr i) ω_cyl)) =
        ∑ r : Y.toFaceIndex.face (ψ.toFun (.inr i)),
          if hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i)) r)).topDim = n then
            DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
              ⟨⟨Y.toFaceIndex.child (ψ.toFun (.inr i)) r,
                restrictCont Y (ψ.toFun (.inr i)) r (cylMap α)⟩, hdim⟩
              (faceOr Y.toFaceIndex (ψ.toFun (.inr i)) r (pushOr ψ hψ (.inr i) ω_cyl))
          else 0 := by
      simp only [mfDiff, DirectSum.toModule_lof, mfDiffGen]
      rw [finsum_eq_sum_of_fintype, LinearMap.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hcont : Continuous (restrictCell Y.toFaceIndex (ψ.toFun (.inr i)) r (cylMap α)) :=
        (cylMap α).continuous.comp (incl_continuous Y (ψ.toFun (.inr i)) r)
      have hiff : ((Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i)) r)).topDim + 1 =
          (Y.toFaceIndex.obj (ψ.toFun (.inr i))).topDim ∧
          Continuous (restrictCell Y.toFaceIndex (ψ.toFun (.inr i)) r (cylMap α))) ↔
          (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i)) r)).topDim = n := by
        rw [hdim_inr, hi]
        exact ⟨fun h => Nat.succ.inj h.1, fun h => ⟨congrArg (· + 1) h, hcont⟩⟩
      by_cases hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i)) r)).topDim = n
      · rw [dif_pos (hiff.2 hdim), dif_pos hdim]
        rfl
      · rw [dif_neg (mt hiff.1 hdim), dif_neg hdim, LinearMap.zero_apply]
    change ((-1 : ℤ) ^ n) • mfDiff Y.toFaceIndex Z n
        (DirectSum.lof ℤ (MFGen Y.toFaceIndex Z (n + 1)) (fun r => MFOr Y.toFaceIndex r.1.1) q
          (pushOr ψ hψ (.inr i) ω_cyl)) = _
    rw [hmf]
    -- Reindex the sum along `ψ.stratMap (.inr i)`
    letI : Fintype (simplexCells 1).S := @Fintype.ofFinite _ (stdSimplexMF.valid.1 1).2.1
    letI : Fintype ((cylMF Y).toFaceIndex.face (.inr i)) := instFintypeProd _ _
    rw [← Equiv.sum_comp (ψ.stratMap (.inr i)).toEquiv]
    change ((-1 : ℤ) ^ n) • ∑ p : Y.toFaceIndex.face i × (simplexCells 1).S, _ = _
    rw [Fintype.sum_prod_type_right]
    have huniv1 : (Finset.univ : Finset (simplexCells 1).S) =
        {(simplexCells 1).top, face1_0, face1_1} := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases ht : t = (simplexCells 1).top
      · exact Or.inl ht
      · exact Or.inr (ne_top_cases t ht).symm
    have hne_top_0 : (simplexCells 1).top ≠ face1_0 := by
      intro h
      have h0 : (0 : Fin 2) ∈ face1_0.1 := h ▸ Finset.mem_univ 0
      simp [face1_0] at h0
    have hne_top_1 : (simplexCells 1).top ≠ face1_1 := by
      intro h
      have h1 : (1 : Fin 2) ∈ face1_1.1 := h ▸ Finset.mem_univ 1
      simp [face1_1] at h1
    have hne_0_1 : face1_0 ≠ face1_1 := by
      intro h
      have h1 : (1 : Fin 2) ∈ face1_1.1 := h ▸ (by simp [face1_0] : (1 : Fin 2) ∈ face1_0.1)
      simp [face1_1] at h1
    rw [huniv1, Finset.sum_insert (by simp [hne_top_0, hne_top_1]),
      Finset.sum_insert (by simp [hne_0_1]), Finset.sum_singleton]
    -- Helper: evaluate a single term `(s, t)` where `t ≠ top`
    have hend_term : ∀ (t : (simplexCells 1).S) (ht : t ≠ (simplexCells 1).top)
        (hcard : t.1.card - 1 = 0),
        (∑ s : Y.toFaceIndex.face i,
          if hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
              (ψ.stratMap (.inr i) (s, t)))).topDim = n then
            DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
              ⟨⟨Y.toFaceIndex.child (ψ.toFun (.inr i)) (ψ.stratMap (.inr i) (s, t)),
                restrictCont Y (ψ.toFun (.inr i)) (ψ.stratMap (.inr i) (s, t))
                  (cylMap α)⟩, hdim⟩
              (faceOr Y.toFaceIndex (ψ.toFun (.inr i)) (ψ.stratMap (.inr i) (s, t))
                (pushOr ψ hψ (.inr i) ω_cyl))
          else 0) =
        ((-1 : ℤ) ^ n *
          evalSimplex0 (castOrMod hcard (faceOr stdSimplexMF.toFaceIndex 1 t (orient 1)))) •
          DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
            ⟨⟨i, ⟨fun x => F (α x, tMap (endPt t)),
              F.continuous.comp (α.continuous.prod_mk continuous_const)⟩⟩, hi⟩ ω := by
      intro t ht hcard
      rw [Finset.sum_eq_single (Y.toFaceIndex.obj i).top]
      · have hchild_cyl : (cylMF Y).toFaceIndex.child (.inr i) ((Y.toFaceIndex.obj i).top, t) =
            .inl i := by
          have hfalse : isTop1 t = false := (isTop1_eq_false_iff t).2 ht
          have hYtop : IsMax (Y.toFaceIndex.obj i).top := fun b _ => (Y.valid.1 i).2.2.2.1 b
          obtain ⟨hYc, _, _⟩ := Y.strict.1 i (Y.toFaceIndex.obj i).top hYtop
          change cylChildBool Y i (Y.toFaceIndex.obj i).top (isTop1 t) = .inl i
          rw [hfalse]
          exact congrArg Sum.inl hYc
        obtain ⟨hψ_child, hψ_incl, _⟩ := hψ.2 (.inr i) ((Y.toFaceIndex.obj i).top, t)
        obtain ⟨hψ_inl, hψ_cm_inl, _⟩ := cellMap_inl_eq_cast Y ψ hψu i
        have hchild_eq : Y.toFaceIndex.child (ψ.toFun (.inr i))
            (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t)) = i := by
          rw [hψ_child, hchild_cyl, hψ_inl]
        have hdim_top : (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
            (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t)))).topDim = n := by
          rw [hchild_eq, hi]
        rw [dif_pos hdim_top]
        set E₀ : PLEquiv
            ((cylMF Y).toFaceIndex.obj ((cylMF Y).toFaceIndex.child (.inr i)
              ((Y.toFaceIndex.obj i).top, t))).emb
            (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
              (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t)))).emb :=
          plOfEq Y.toFaceIndex (cellEquiv ψ hψ _) hψ_child
        have hE₀ : ∀ x, ψ.cellMap (.inr i)
            ((cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, t) x) =
            Y.toFaceIndex.incl (ψ.toFun (.inr i))
              (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t)) (E₀.toEquiv x) := by
          intro x
          rw [plOfEq_apply]
          exact hψ_incl x
        have hdim_cyl :
            ((cylMF Y).toFaceIndex.obj ((cylMF Y).toFaceIndex.child (.inr i)
                ((Y.toFaceIndex.obj i).top, t))).topDim + 1 =
              ((cylMF Y).toFaceIndex.obj (.inr i)).topDim := by
          rw [hchild_cyl]
          change (Y.toFaceIndex.obj i).topDim + 1 =
            ((Y.toFaceIndex.obj i).prod (simplexCells 1)).topDim
          rw [topDim_prod_simplex1]
        have hnat := LinearMap.congr_fun
          (faceOr_pushOr hWP.1 ψ hψ (.inr i) ((Y.toFaceIndex.obj i).top, t)
            hdim_cyl hψ_child E₀ hE₀) ω_cyl
        simp only [LinearMap.comp_apply] at hnat
        rw [hnat, faceOr_cyl_end Y i t ht hcard hchild_cyl o₀ ho₀ ω (orient 1), hi,
          map_smul, map_smul]
        congr 1
        set target_p : MFGen Y.toFaceIndex Z n :=
          ⟨⟨i, ⟨fun x => F (α x, tMap (endPt t)),
            F.continuous.comp (α.continuous.prod_mk continuous_const)⟩⟩, hi⟩
        have hgen_eq :
            (⟨⟨Y.toFaceIndex.child (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t)),
              restrictCont Y (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t)) (cylMap α)⟩,
              hdim_top⟩ : MFGen Y.toFaceIndex Z n) = target_p := by
          apply Subtype.ext
          dsimp only [target_p]
          refine Sigma.ext hchild_eq ?_
          have hheq : ∀ {j k : I} (hj : j = k)
              (β : C(Y.toFaceIndex.cell j, Z)) (γ : C(Y.toFaceIndex.cell k, Z)),
              (∀ x : Y.toFaceIndex.cell k,
                β (cast (congrArg Y.toFaceIndex.cell hj.symm) x) = γ x) →
              HEq β γ := by
            intro j k hj β γ h; subst hj; exact heq_of_eq (ContinuousMap.ext h)
          refine hheq hchild_eq _ _ fun x => ?_
          change F (α ((ψ.cellMap (.inr i)).symm
              (Y.toFaceIndex.incl (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t))
                (cast (congrArg Y.toFaceIndex.cell hchild_eq.symm) x))).1,
            tMap ((ψ.cellMap (.inr i)).symm
              (Y.toFaceIndex.incl (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) ((Y.toFaceIndex.obj i).top, t))
                (cast (congrArg Y.toFaceIndex.cell hchild_eq.symm) x))).2) =
            F (α x, tMap (endPt t))
          set x_cyl : (cylMF Y).toFaceIndex.cell
              ((cylMF Y).toFaceIndex.child (.inr i) ((Y.toFaceIndex.obj i).top, t)) :=
            cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x
          have hE₀_x : E₀.toEquiv x_cyl =
              cast (congrArg Y.toFaceIndex.cell hchild_eq.symm) x := by
            rw [plOfEq_apply]
            have hx_heq : HEq (ψ.cellMap _ x_cyl) x := by
              have hcm_eq : HEq (ψ.cellMap ((cylMF Y).toFaceIndex.child (.inr i)
                  ((Y.toFaceIndex.obj i).top, t)) x_cyl)
                (ψ.cellMap (.inl i) x) := by
                have hcm : ∀ {a b : I ⊕ I} (hab : a = b) (u : (cylMF Y).toFaceIndex.cell a)
                    (v : (cylMF Y).toFaceIndex.cell b), HEq u v →
                    HEq (ψ.cellMap a u) (ψ.cellMap b v) := by
                  intro a b hab u v huv; subst hab; cases eq_of_heq huv; exact HEq.rfl
                exact hcm hchild_cyl x_cyl x (cast_heq _ x)
              refine hcm_eq.trans ?_
              rw [hψ_cm_inl x]
              exact cast_heq _ x
            exact eq_of_heq ((cast_heq _ _).trans (hx_heq.trans (cast_heq _ x).symm))
          rw [← hE₀_x, ← hE₀ x_cyl, Equiv.symm_apply_apply]
          have hincl_cyl :
              (cylMF Y).toFaceIndex.incl (.inr i) ((Y.toFaceIndex.obj i).top, t) x_cyl =
                (x, endPt t) := by
            have hfalse : isTop1 t = false := (isTop1_eq_false_iff t).2 ht
            have hYtop : IsMax (Y.toFaceIndex.obj i).top := fun b _ => (Y.valid.1 i).2.2.2.1 b
            obtain ⟨hYc, hYi, _⟩ := Y.strict.1 i (Y.toFaceIndex.obj i).top hYtop
            have hincl_b : ∀ (b : Bool) (hb : b = false)
                (hp : (cylMF Y).toFaceIndex.cell (.inl i) =
                  (cylObj Y (cylChildBool Y i (Y.toFaceIndex.obj i).top b)).space),
                cylInclBool Y i (Y.toFaceIndex.obj i).top t b (cast hp x) = (x, endPt t) := by
              intro b hb hp; subst hb
              change (Y.toFaceIndex.incl i (Y.toFaceIndex.obj i).top
                (cast (congrArg Y.toFaceIndex.cell hYc.symm) x), endPt t) = (x, endPt t)
              rw [hYi]
              have hcast_inv : ∀ {a b : I} (h : a = b) (x : Y.toFaceIndex.cell b),
                  cast (congrArg Y.toFaceIndex.cell h)
                    (cast (congrArg Y.toFaceIndex.cell h.symm) x) = x := by
                intro a b h x; subst h; rfl
              exact Prod.ext (hcast_inv hYc x) rfl
            exact hincl_b (isTop1 t) hfalse _
          rw [hincl_cyl]
        rw [lof_congr Y.toFaceIndex hgen_eq]
        congr 1
        have htr_id : ∀ (o : Orientation (Y.toFaceIndex.obj i).carrier),
            cast (congrArg (fun k => MFOr Y.toFaceIndex k) hchild_eq)
              (orLift (transport E₀ (obj_emb_injective (cylMF Y) _) (obj_emb_injective Y _))
                (transport_neg _ _ _)
                (orLift (transport (plOfEq (cylMF Y).toFaceIndex
                    (plId (Y.toFaceIndex.obj i) (Y.valid.1 i)) hchild_cyl)
                    (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _))
                  (transport_neg _ _ _) (OrMod.gen o))) =
            OrMod.gen o := by
          intro o
          rw [orLift_gen, orLift_gen, ← transport_trans]
          have hcast_or : ∀ {j : I} (hj : j = i)
              (o' : Orientation (Y.toFaceIndex.obj j).carrier),
              cast (congrArg (fun k => MFOr Y.toFaceIndex k) hj) (OrMod.gen o') =
                OrMod.gen (transport (plOfEq Y.toFaceIndex (plId (Y.toFaceIndex.obj j) (Y.valid.1 j))
                  hj.symm) (obj_emb_injective Y j) (obj_emb_injective Y i) o') := by
            intro j hj o'; subst hj
            exact congrArg OrMod.gen (transport_self _ rfl _ o').symm
          rw [hcast_or hchild_eq, ← transport_trans]
          refine congrArg OrMod.gen (transport_self _ ?_ (obj_emb_injective Y i) o)
          ext x
          change (plOfEq Y.toFaceIndex (plId _ _) hchild_eq.symm).toEquiv
            (E₀.toEquiv ((plOfEq (cylMF Y).toFaceIndex (plId _ _) hchild_cyl).toEquiv x)) = x
          rw [plOfEq_apply, plOfEq_apply, plOfEq_apply]
          have hx_heq : HEq (ψ.cellMap _
              (cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x)) x := by
            have h1 : HEq (cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x) x :=
              cast_heq _ x
            have hcm_eq : HEq (ψ.cellMap ((cylMF Y).toFaceIndex.child (.inr i)
                ((Y.toFaceIndex.obj i).top, t))
                (cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x))
              (ψ.cellMap (.inl i) x) := by
              generalize_proofs hp1 at h1 ⊢
              revert hp1 h1
              rw [hchild_cyl]
              intro hp1 h1
              rw [eq_of_heq h1]
            refine hcm_eq.trans ?_
            rw [hψ_cm_inl x]
            exact cast_heq _ x
          exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans hx_heq))
        have hlin2 : ∀ {j : I} (hj : j = i)
            (L : MFOr Y.toFaceIndex i →ₗ[ℤ] MFOr Y.toFaceIndex j)
            (hL : ∀ o, cast (congrArg (fun k => MFOr Y.toFaceIndex k) hj) (L (OrMod.gen o)) =
              OrMod.gen o)
            (u : MFOr Y.toFaceIndex i),
            cast (congrArg (fun k => MFOr Y.toFaceIndex k) hj) (L u) = u := by
          intro j hj L hL u
          subst hj
          exact LinearMap.congr_fun (orMod_hom_ext L LinearMap.id hL) u
        exact hlin2 hchild_eq
          ((orLift (transport E₀ (obj_emb_injective (cylMF Y) _) (obj_emb_injective Y _))
              (transport_neg _ _ _)).comp
            (orLift (transport (plOfEq (cylMF Y).toFaceIndex
                (plId ((cylMF Y).toFaceIndex.obj (.inl i)) ((cylMF Y).valid.1 (.inl i))) hchild_cyl)
                (obj_emb_injective Y i) (obj_emb_injective (cylMF Y) _))
              (transport_neg _ _ _)))
          htr_id ω
      · intro s _ hs
        rw [dif_neg]
        intro hdim_eq
        obtain ⟨hψ_child, _, _⟩ := hψ.2 (.inr i) (s, t)
        have hfalse : isTop1 t = false := (isTop1_eq_false_iff t).2 ht
        have hchild_s : (cylMF Y).toFaceIndex.child (.inr i) (s, t) =
            .inl (Y.toFaceIndex.child i s) := by
          change cylChildBool Y i s (isTop1 t) = .inl (Y.toFaceIndex.child i s)
          rw [hfalse]; rfl
        rw [hψ_child, topDim_toFun ψ hψ, hchild_s] at hdim_eq
        change (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim = n at hdim_eq
        have hdim_s : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim =
            (Y.toFaceIndex.obj i).dim s := topDim_child Y i s
        have hle := MFProductOrient.dim_le_and_eq (Y.valid.1 i) s
        exact hs (hle.2 (by rw [← hdim_s, hdim_eq, hi]))
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcard0 : face1_0.1.card - 1 = 0 := by decide
    have hcard1 : face1_1.1.card - 1 = 0 := by decide
    have h0 := hend_term face1_0 hne_top_0.symm hcard0
    have h1 := hend_term face1_1 hne_top_1.symm hcard1
    have hev0 : evalSimplex0 (castOrMod hcard0
        (faceOr stdSimplexMF.toFaceIndex 1 face1_0 (orient 1))) = 1 := by
      have hf := hor_face 0 face1_0 0 (by ext x; fin_cases x <;> simp [face1_0])
      change evalSimplex0 (castOrMod hcard0
        (faceOr simplexFaceIndex (0 + 1) face1_0 (orient (0 + 1)))) = 1
      rw [hf, map_smul]
      have hcast0 : ∀ (m : ℕ) (hm : m = 0), castOrMod hm (orient m) = orient 0 := by
        intro m hm; subst hm; rfl
      erw [hcast0 _ hcard0]
      simp only [Fin.val_zero, pow_zero, one_smul, hor0, evalSimplex0, orLiftTo_gen, ho₀,
        Units.val_one]
    have hev1 : evalSimplex0 (castOrMod hcard1
        (faceOr stdSimplexMF.toFaceIndex 1 face1_1 (orient 1))) = -1 := by
      have hf := hor_face 0 face1_1 1 (by ext x; fin_cases x <;> simp [face1_1])
      change evalSimplex0 (castOrMod hcard1
        (faceOr simplexFaceIndex (0 + 1) face1_1 (orient (0 + 1)))) = -1
      rw [hf, map_smul]
      have hcast1 : ∀ (m : ℕ) (hm : m = 0), castOrMod hm (orient m) = orient 0 := by
        intro m hm; subst hm; rfl
      erw [hcast1 _ hcard1]
      simp only [Fin.val_one, pow_one, neg_one_smul, map_neg, hor0, evalSimplex0, orLiftTo_gen, ho₀,
        Units.val_one]
    rw [hev0, mul_one] at h0
    rw [hev1, mul_neg, mul_one] at h1
    have hmap0 : (⟨fun x => F (α x, tMap (endPt face1_0)),
        F.continuous.comp (α.continuous.prod_mk continuous_const)⟩ :
        C(Y.toFaceIndex.cell i, Z)) = g.comp α := by
      ext x
      have hend : endPt face1_0 = v1 := rfl
      rw [hend, tMap_v1]
      exact hF1 (α x)
    have hmap1 : (⟨fun x => F (α x, tMap (endPt face1_1)),
        F.continuous.comp (α.continuous.prod_mk continuous_const)⟩ :
        C(Y.toFaceIndex.cell i, Z)) = f.comp α := by
      ext x
      have hend : endPt face1_1 = v0 := rfl
      rw [hend, tMap_v0]
      exact hF0 (α x)
    rw [hmap0] at h0
    rw [hmap1] at h1
    -- Evaluate the side sum (`t = top`)
    have hside :
        (∑ s : Y.toFaceIndex.face i,
          if hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
              (ψ.stratMap (.inr i) (s, (simplexCells 1).top)))).topDim = n then
            DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
              ⟨⟨Y.toFaceIndex.child (ψ.toFun (.inr i))
                  (ψ.stratMap (.inr i) (s, (simplexCells 1).top)),
                restrictCont Y (ψ.toFun (.inr i))
                  (ψ.stratMap (.inr i) (s, (simplexCells 1).top)) (cylMap α)⟩, hdim⟩
              (faceOr Y.toFaceIndex (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) (s, (simplexCells 1).top))
                (pushOr ψ hψ (.inr i) ω_cyl))
          else 0) =
        ∑ s : Y.toFaceIndex.face i,
          if hs : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = n then
            let q_s : MFGen Y.toFaceIndex Z n :=
              ⟨⟨ψ.toFun (.inr (Y.toFaceIndex.child i s)),
                cylMap (restrictCont Y i s α)⟩,
                by rw [hdim_inr]; exact hs⟩
            DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1) q_s
              (pushOr ψ hψ (.inr (Y.toFaceIndex.child i s))
                (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)) (simplexCells 1)
                  (faceOr Y.toFaceIndex i s ω ⊗ₜ orient 1)))
          else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have htop1 : isTop1 (simplexCells 1).top = true :=
        (isTop1_eq_true_iff (simplexCells 1).top).2 rfl
      have hchild_cyl : (cylMF Y).toFaceIndex.child (.inr i) (s, (simplexCells 1).top) =
          .inr (Y.toFaceIndex.child i s) := by
        change cylChildBool Y i s (isTop1 (simplexCells 1).top) = .inr (Y.toFaceIndex.child i s)
        rw [htop1]; rfl
      obtain ⟨hψ_child, hψ_incl, _⟩ := hψ.2 (.inr i) (s, (simplexCells 1).top)
      have hchild_eq : Y.toFaceIndex.child (ψ.toFun (.inr i))
          (ψ.stratMap (.inr i) (s, (simplexCells 1).top)) =
          ψ.toFun (.inr (Y.toFaceIndex.child i s)) := by
        rw [hψ_child, hchild_cyl]
      have hdim_iff :
          (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
            (ψ.stratMap (.inr i) (s, (simplexCells 1).top)))).topDim = n ↔
          (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = n := by
        rw [hchild_eq, hdim_inr]
      by_cases hs : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 = n
      · have hdim_lhs : (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
            (ψ.stratMap (.inr i) (s, (simplexCells 1).top)))).topDim = n := hdim_iff.2 hs
        rw [dif_pos hdim_lhs, dif_pos hs]
        set E₀ : PLEquiv
            ((cylMF Y).toFaceIndex.obj ((cylMF Y).toFaceIndex.child (.inr i)
              (s, (simplexCells 1).top))).emb
            (Y.toFaceIndex.obj (Y.toFaceIndex.child (ψ.toFun (.inr i))
              (ψ.stratMap (.inr i) (s, (simplexCells 1).top)))).emb :=
          plOfEq Y.toFaceIndex (cellEquiv ψ hψ _) hψ_child
        have hE₀ : ∀ x, ψ.cellMap (.inr i)
            ((cylMF Y).toFaceIndex.incl (.inr i) (s, (simplexCells 1).top) x) =
            Y.toFaceIndex.incl (ψ.toFun (.inr i))
              (ψ.stratMap (.inr i) (s, (simplexCells 1).top)) (E₀.toEquiv x) := by
          intro x
          rw [plOfEq_apply]
          exact hψ_incl x
        have hdim_s : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
            (Y.toFaceIndex.obj i).topDim := hs.trans hi.symm
        have hdim_cyl :
            ((cylMF Y).toFaceIndex.obj ((cylMF Y).toFaceIndex.child (.inr i)
                (s, (simplexCells 1).top))).topDim + 1 =
              ((cylMF Y).toFaceIndex.obj (.inr i)).topDim := by
          rw [hchild_cyl]
          change ((Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).prod (simplexCells 1)).topDim + 1 =
            ((Y.toFaceIndex.obj i).prod (simplexCells 1)).topDim
          rw [topDim_prod_simplex1, topDim_prod_simplex1]
          omega
        have hnat := LinearMap.congr_fun
          (faceOr_pushOr hWP.1 ψ hψ (.inr i) (s, (simplexCells 1).top)
            hdim_cyl hψ_child E₀ hE₀) ω_cyl
        simp only [LinearMap.comp_apply] at hnat
        rw [hnat, faceOr_cyl_side Y i s hdim_s hchild_cyl ω (orient 1)]
        set q_s : MFGen Y.toFaceIndex Z n :=
          ⟨⟨ψ.toFun (.inr (Y.toFaceIndex.child i s)),
            cylMap (restrictCont Y i s α)⟩,
            by rw [hdim_inr]; exact hs⟩
        have hgen_eq :
            (⟨⟨Y.toFaceIndex.child (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) (s, (simplexCells 1).top)),
              restrictCont Y (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) (s, (simplexCells 1).top)) (cylMap α)⟩,
              hdim_lhs⟩ : MFGen Y.toFaceIndex Z n) = q_s := by
          apply Subtype.ext
          dsimp only [q_s]
          refine Sigma.ext hchild_eq ?_
          have hheq : ∀ {j k : I} (hj : j = k)
              (β : C(Y.toFaceIndex.cell j, Z)) (γ : C(Y.toFaceIndex.cell k, Z)),
              (∀ y : Y.toFaceIndex.cell k,
                β (cast (congrArg Y.toFaceIndex.cell hj.symm) y) = γ y) →
              HEq β γ := by
            intro j k hj β γ h; subst hj; exact heq_of_eq (ContinuousMap.ext h)
          refine hheq hchild_eq _ _ fun y => ?_
          set x : (cylMF Y).toFaceIndex.cell (.inr (Y.toFaceIndex.child i s)) :=
            (ψ.cellMap (.inr (Y.toFaceIndex.child i s))).symm y
          set x_cyl : (cylMF Y).toFaceIndex.cell
              ((cylMF Y).toFaceIndex.child (.inr i) (s, (simplexCells 1).top)) :=
            cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x
          have hE₀_x : E₀.toEquiv x_cyl =
              cast (congrArg Y.toFaceIndex.cell hchild_eq.symm) y := by
            rw [plOfEq_apply]
            have hx_heq : HEq (ψ.cellMap _ x_cyl) y := by
              have hcm_eq : HEq (ψ.cellMap ((cylMF Y).toFaceIndex.child (.inr i)
                  (s, (simplexCells 1).top)) x_cyl)
                (ψ.cellMap (.inr (Y.toFaceIndex.child i s)) x) := by
                have hcm : ∀ {a b : I ⊕ I} (hab : a = b) (u : (cylMF Y).toFaceIndex.cell a)
                    (v : (cylMF Y).toFaceIndex.cell b), HEq u v →
                    HEq (ψ.cellMap a u) (ψ.cellMap b v) := by
                  intro a b hab u v huv; subst hab; cases eq_of_heq huv; exact HEq.rfl
                exact hcm hchild_cyl x_cyl x (cast_heq _ x)
              refine hcm_eq.trans ?_
              simp only [x, Equiv.apply_symm_apply, HEq.rfl]
            exact eq_of_heq ((cast_heq _ _).trans (hx_heq.trans (cast_heq _ y).symm))
          change F (α ((ψ.cellMap (.inr i)).symm
              (Y.toFaceIndex.incl (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) (s, (simplexCells 1).top))
                (cast (congrArg Y.toFaceIndex.cell hchild_eq.symm) y))).1,
            tMap ((ψ.cellMap (.inr i)).symm
              (Y.toFaceIndex.incl (ψ.toFun (.inr i))
                (ψ.stratMap (.inr i) (s, (simplexCells 1).top))
                (cast (congrArg Y.toFaceIndex.cell hchild_eq.symm) y))).2) =
            F (α (Y.toFaceIndex.incl i s x.1), tMap x.2)
          rw [← hE₀_x, ← hE₀ x_cyl, Equiv.symm_apply_apply]
          have hincl_cyl :
              (cylMF Y).toFaceIndex.incl (.inr i) (s, (simplexCells 1).top) x_cyl =
                (Y.toFaceIndex.incl i s x.1, x.2) := by
            have hincl_b : ∀ (b : Bool) (hb : b = true)
                (hp : (cylMF Y).toFaceIndex.cell (.inr (Y.toFaceIndex.child i s)) =
                  (cylObj Y (cylChildBool Y i s b)).space),
                cylInclBool Y i s (simplexCells 1).top b (cast hp x) =
                  (Y.toFaceIndex.incl i s x.1, x.2) := by
              intro b hb hp; subst hb; simp only [cast_eq]; rfl
            exact hincl_b (isTop1 (simplexCells 1).top) htop1 _
          rw [hincl_cyl]
        rw [lof_congr Y.toFaceIndex hgen_eq]
        congr 1
        have hlin2 : ∀ {j k : I} (hj : j = k)
            (L₁ : MFOr (cylMF Y).toFaceIndex (.inr (Y.toFaceIndex.child i s)) →ₗ[ℤ]
              MFOr Y.toFaceIndex j)
            (L₂ : MFOr (cylMF Y).toFaceIndex (.inr (Y.toFaceIndex.child i s)) →ₗ[ℤ]
              MFOr Y.toFaceIndex k)
            (hL : ∀ o, cast (congrArg (fun m => MFOr Y.toFaceIndex m) hj) (L₁ (OrMod.gen o)) =
              L₂ (OrMod.gen o))
            (u : MFOr (cylMF Y).toFaceIndex (.inr (Y.toFaceIndex.child i s))),
            cast (congrArg (fun m => MFOr Y.toFaceIndex m) hj) (L₁ u) = L₂ u := by
          intro j k hj L₁ L₂ hL u
          subst hj
          exact LinearMap.congr_fun (orMod_hom_ext L₁ L₂ hL) u
        refine hlin2 hchild_eq
          ((orLift (transport E₀ (obj_emb_injective (cylMF Y) _) (obj_emb_injective Y _))
              (transport_neg _ _ _)).comp
            (orLift (transport (plOfEq (cylMF Y).toFaceIndex
                (plId ((cylMF Y).toFaceIndex.obj (.inr (Y.toFaceIndex.child i s)))
                  ((cylMF Y).valid.1 (.inr (Y.toFaceIndex.child i s))))
                hchild_cyl)
                (prod_emb_injective (obj_emb_injective Y _) (stdSimplexMF.valid.1 1).1)
                (obj_emb_injective (cylMF Y) _))
              (transport_neg _ _ _)))
          (pushOr ψ hψ (.inr (Y.toFaceIndex.child i s)))
          (fun o => ?_) _
        simp only [LinearMap.comp_apply, pushOr, orLift_gen]
        rw [← transport_trans]
        have hcast_or : ∀ {j k : I} (hj : j = k)
            (o' : Orientation (Y.toFaceIndex.obj j).carrier),
            cast (congrArg (fun m => MFOr Y.toFaceIndex m) hj) (OrMod.gen o') =
              OrMod.gen (transport (plOfEq Y.toFaceIndex (plId (Y.toFaceIndex.obj j) (Y.valid.1 j))
                hj.symm) (obj_emb_injective Y j) (obj_emb_injective Y k) o') := by
          intro j k hj o'; subst hj
          exact congrArg OrMod.gen (transport_self _ rfl _ o').symm
        rw [hcast_or hchild_eq, ← transport_trans]
        refine congrArg OrMod.gen (transport_congr _ _ ?_ _ _ o)
        ext x
        change (plOfEq Y.toFaceIndex (plId _ _) hchild_eq.symm).toEquiv
          (E₀.toEquiv ((plOfEq (cylMF Y).toFaceIndex (plId _ _) hchild_cyl).toEquiv x)) =
          ψ.cellMap (.inr (Y.toFaceIndex.child i s)) x
        rw [plOfEq_apply, plOfEq_apply, plOfEq_apply]
        have h1 : HEq (cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x) x :=
          cast_heq _ x
        have hcm_eq : HEq (ψ.cellMap ((cylMF Y).toFaceIndex.child (.inr i)
            (s, (simplexCells 1).top))
            (cast (congrArg (cylMF Y).toFaceIndex.cell hchild_cyl.symm) x))
          (ψ.cellMap (.inr (Y.toFaceIndex.child i s)) x) := by
          generalize_proofs hp1 at h1 ⊢
          revert hp1 h1
          rw [hchild_cyl]
          intro hp1 h1
          rw [eq_of_heq h1]
        exact eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans hcm_eq))
      · rw [dif_neg (mt hdim_iff.1 hs), dif_neg hs]
    erw [hside, h0, h1]
    rw [smul_add, smul_add]
    have hsq : ((-1 : ℤ) ^ n) • (((-1 : ℤ) ^ n) •
        DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
          ⟨⟨i, g.comp α⟩, hi⟩ ω) =
        DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
          ⟨⟨i, g.comp α⟩, hi⟩ ω := by
      rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    have hsq_neg : ((-1 : ℤ) ^ n) • ((-((-1 : ℤ) ^ n)) •
        DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
          ⟨⟨i, f.comp α⟩, hi⟩ ω) =
        -DirectSum.lof ℤ (MFGen Y.toFaceIndex Z n) (fun r => MFOr Y.toFaceIndex r.1.1)
          ⟨⟨i, f.comp α⟩, hi⟩ ω := by
      rw [smul_smul, mul_neg, ← mul_pow, neg_mul_neg, one_mul, one_pow, neg_one_smul]
    rw [hsq, hsq_neg]
    abel
  -- Step 5: Assemble the two chain homotopy identities
  refine ⟨H, ?_, ?_⟩
  · -- `n = 0`: side sum vanishes because `topDim + 1 = 0` is impossible
    refine DirectSum.linearMap_ext _ fun p => LinearMap.ext fun ω => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply]
    rw [hdiff_H 0 p ω]
    have hzero : (∑ s : Y.toFaceIndex.face p.1.1,
        if hs : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 = 0 then
          let q_s : MFGen Y.toFaceIndex Z 0 :=
            ⟨⟨ψ.toFun (.inr (Y.toFaceIndex.child p.1.1 s)),
              cylMap (restrictCont Y p.1.1 s p.1.2)⟩,
              by rw [hdim_inr]; exact hs⟩
          DirectSum.lof ℤ (MFGen Y.toFaceIndex Z 0) (fun r => MFOr Y.toFaceIndex r.1.1) q_s
            (pushOr ψ hψ (.inr (Y.toFaceIndex.child p.1.1 s))
              (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)) (simplexCells 1)
                (faceOr Y.toFaceIndex p.1.1 s ω ⊗ₜ orient 1)))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [dif_neg (Nat.succ_ne_zero _)]
    rw [hzero, smul_zero, add_zero]
  · -- `n + 1`: side sum cancels `H n (mfDiff X n)`
    intro n
    refine DirectSum.linearMap_ext _ fun p => LinearMap.ext fun ω => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply]
    rw [hdiff_H (n + 1) p ω]
    have hHdiff : H n (mfDiff Y.toFaceIndex X n
        (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (n + 1)) (fun r => MFOr Y.toFaceIndex r.1.1) p ω)) =
        ((-1 : ℤ) ^ n) •
          ∑ s : Y.toFaceIndex.face p.1.1,
            if hs : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 = n + 1 then
              let q_s : MFGen Y.toFaceIndex Z (n + 1) :=
                ⟨⟨ψ.toFun (.inr (Y.toFaceIndex.child p.1.1 s)),
                  cylMap (restrictCont Y p.1.1 s p.1.2)⟩,
                  by rw [hdim_inr]; exact hs⟩
              DirectSum.lof ℤ (MFGen Y.toFaceIndex Z (n + 1)) (fun r => MFOr Y.toFaceIndex r.1.1)
                q_s
                (pushOr ψ hψ (.inr (Y.toFaceIndex.child p.1.1 s))
                  (prodOr (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)) (simplexCells 1)
                    (faceOr Y.toFaceIndex p.1.1 s ω ⊗ₜ orient 1)))
            else 0 := by
      simp only [mfDiff, DirectSum.toModule_lof, mfDiffGen]
      rw [finsum_eq_sum_of_fintype, LinearMap.coeFn_sum, Finset.sum_apply, map_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcont : Continuous (restrictCell Y.toFaceIndex p.1.1 s p.1.2) :=
        p.1.2.continuous.comp (incl_continuous Y p.1.1 s)
      have hiff : ((Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 =
          (Y.toFaceIndex.obj p.1.1).topDim ∧
          Continuous (restrictCell Y.toFaceIndex p.1.1 s p.1.2)) ↔
          (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 = n + 1 := by
        rw [p.2]
        exact ⟨fun h => h.1, fun h => ⟨h, hcont⟩⟩
      by_cases hs : (Y.toFaceIndex.obj (Y.toFaceIndex.child p.1.1 s)).topDim + 1 = n + 1
      · rw [dif_pos (hiff.2 hs), dif_pos hs, LinearMap.comp_apply, H_lof]
        rfl
      · rw [dif_neg (mt hiff.1 hs), dif_neg hs, LinearMap.zero_apply, map_zero, smul_zero]
    rw [hHdiff, add_assoc, ← add_smul]
    have hcancel : (-1 : ℤ) ^ (n + 1) + (-1 : ℤ) ^ n = 0 := by
      rw [pow_succ]; ring
    rw [hcancel, zero_smul, add_zero]

end ImplicitAtlas.Full.EQ.MFCylHomotopy

end
