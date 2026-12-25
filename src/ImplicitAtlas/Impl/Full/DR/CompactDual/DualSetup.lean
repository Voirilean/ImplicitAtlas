import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Proof
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Proof

/-!
Pardon, Lemma A.9.12 (pp. 133–135), the coefficient part of Definition A.9.11: a descent datum
on the literal sheaf `Hom(F,M)`.  The pieces and the frames of `F` are those of the framed
partition, the local models are the duals `M^rank` of the frames, and the coordinates are read
through the evaluation identification of the stalks of `Hom(F,M)`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.DualSetup

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- `S` has, at each of its points, relative compact neighbourhoods inside any open
neighbourhood.  Closed and open subsets of a compact Hausdorff space have this property. -/
def CompactNhds (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ N : Set X, IsOpen N → x ∈ N →
    ∃ K W : Set X, IsCompact K ∧ IsOpen W ∧ x ∈ W ∧ K ⊆ S ∧ K ⊆ N ∧ S ∩ W ⊆ K

variable [CompactSpace X] [T2Space X]

theorem compactNhds_isClosed {S : Set X} (hS : IsClosed S) : CompactNhds S := by
  intro x _ N hN hxN
  obtain ⟨C, hC, hxC, hCN⟩ := exists_compact_subset hN hxN
  exact ⟨C ∩ S, interior C, hC.inter_right hS, isOpen_interior, hxC, Set.inter_subset_right,
    Set.inter_subset_left.trans hCN, fun y hy => ⟨interior_subset hy.2, hy.1⟩⟩

theorem compactNhds_isOpen {S : Set X} (hS : IsOpen S) : CompactNhds S := by
  intro x hx N hN hxN
  obtain ⟨C, hC, hxC, hCN⟩ :=
    exists_compact_subset (hN.inter hS) (show x ∈ N ∩ S from ⟨hxN, hx⟩)
  exact ⟨C, interior C, hC, isOpen_interior, hxC, hCN.trans Set.inter_subset_right,
    hCN.trans Set.inter_subset_left, fun y hy => interior_subset hy.2⟩

variable {F : HA.OnCompacts R X} {S T : Set X}

/-- Changes of frames are constant near every point of the overlap. -/
theorem change_eventually_const (hS : CompactNhds S) (a : DR.Frame F S) (b : DR.Frame F T)
    (x : X) (hx : x ∈ S) (N : Set X) (hN : IsOpen N) (hxN : x ∈ N) (hNT : N ⊆ T) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ ∀ y (hy : y ∈ S) (_ : y ∈ W) (hyN : y ∈ N),
      a.change b y hy (hNT hyN) = a.change b x hx (hNT hxN) := by
  obtain ⟨K, W0, hK, hW0, hxW0, hKS, hKN, hSW⟩ := hS x hx N hN hxN
  have hxK : x ∈ K := hSW ⟨hx, hxW0⟩
  have hlc := DR.Frame.isLocallyConstant_change a b ⟨K, hK⟩ hKS (hKN.trans hNT)
  obtain ⟨V, hV, hxV, hc⟩ := (IsLocallyConstant.iff_exists_open _).mp hlc ⟨x, hxK⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hV
  refine ⟨O ∩ W0 ∩ N, (hO.inter hW0).inter hN, ⟨⟨hxV, hxW0⟩, hxN⟩, Set.inter_subset_right, ?_⟩
  intro y hy hyW _
  exact hc ⟨y, hSW ⟨hy, hyW.1.2⟩⟩ hyW.1.1

variable (hF : DR.finiteLocal F) (M : ModuleCat.{0} R)

/-- The evaluation identification of the stalk of `Hom(F,M)` with the dual of the stalk. -/
def stalkEv (x : X) :
    HA.compactStalk (DR.localDual F M) x ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M) :=
  LinearEquiv.ofBijective (DualSheaf.stalkMap hF M x).hom (DualSheaf.stalkMap_bijective hF M x)

theorem stalkEv_evaluates (x : X) : SA.IsStalkEvaluation F M x (stalkEv hF M x) := by
  intro U h φ s
  have hx : x ∈ U := h rfl
  apply DualSheaf.const_germ_eq M x U h
  rw [DualSheaf.cval_toConstant]
  have e1 : stalkEv hF M x (HA.aroundι (DR.dualOpenM F M) U (DR.pointK x) h φ) =
      DualSheaf.fib hF φ x hx :=
    DualSheaf.stalkMap_germ hF M x U h φ
  refine (LinearMap.congr_fun e1 _).trans ?_
  exact (DualSheaf.val_eq_fib hF φ U le_rfl s x hx).symm

theorem stalkEv_germ (x : X) (V : Opens X) (hx : x ∈ V) (φ : (DR.dualOpenM F M).obj V) :
    stalkEv hF M x (SA.nerveGerm (DR.dualOpenM F M) V x hx φ) = DualSheaf.fib hF φ x hx :=
  DualSheaf.stalkMap_germ hF M x V (Set.singleton_subset_iff.mpr hx) φ

/-- The coordinates of a germ of `Hom(F,M)` in the dual of a frame of `F`. -/
def dcoord (a : DR.Frame F S) (x : X) (hx : x ∈ S) :
    HA.openStalk (DR.dualOpenM F M) x ≃ₗ[R] (Fin a.rank → M) :=
  ((stalkEv hF M x).trans ((a.fiber x hx).arrowCongr (LinearEquiv.refl R M))).trans
    (LinearEquiv.piRing R M (Fin a.rank) R)

theorem dcoord_germ (a : DR.Frame F S) (x : X) (hx : x ∈ S) (V : Opens X) (hxV : x ∈ V)
    (φ : (DR.dualOpenM F M).obj V) (i : Fin a.rank) :
    dcoord hF M a x hx (SA.nerveGerm (DR.dualOpenM F M) V x hxV φ) i =
      DualSheaf.fib hF φ x hxV ((a.fiber x hx).symm (Pi.single i 1)) := by
  change stalkEv hF M x (SA.nerveGerm (DR.dualOpenM F M) V x hxV φ)
    ((a.fiber x hx).symm (Pi.single i 1)) = _
  rw [stalkEv_germ]
  rfl

theorem stalkEv_dcoord_symm (a : DR.Frame F S) (x : X) (hx : x ∈ S) (m : Fin a.rank → M)
    (v : HA.compactStalk F x) :
    stalkEv hF M x ((dcoord hF M a x hx).symm m) v = ∑ i, a.fiber x hx v i • m i := by
  change stalkEv hF M x ((stalkEv hF M x).symm
    (((a.fiber x hx).arrowCongr (LinearEquiv.refl R M)).symm
      ((LinearEquiv.piRing R M (Fin a.rank) R).symm m))) v = _
  rw [LinearEquiv.apply_symm_apply]
  change (LinearEquiv.piRing R M (Fin a.rank) R).symm m (a.fiber x hx v) = _
  rw [LinearEquiv.piRing_symm_apply]

/-- A frame of `F` on `S` gives a stalk chart of `Hom(F,M)` on `S` with model `M^rank`. -/
def chart (hS : CompactNhds S) (a : DR.Frame F S) :
    SA.StalkChart (DR.dualOpenM F M) S (ModuleCat.of R (Fin a.rank → M)) where
  coord x hx := (dcoord hF M a x hx).toModuleIso
  locally U s x hx hxU := by
    obtain ⟨S0, a', ψ, N, hNU, hNS, hxN, hv⟩ := DualSheaf.fib_lc hF s x hxU
    obtain ⟨W, hW, hxW, hWN, hc⟩ :=
      change_eventually_const hS a a' x hx N.1 N.2 hxN hNS
    refine ⟨⟨W, hW⟩, hxW, fun y hy hyU hyW => ?_⟩
    change dcoord hF M a y hy (SA.nerveGerm (DR.dualOpenM F M) U y hyU s) =
      dcoord hF M a x hx (SA.nerveGerm (DR.dualOpenM F M) U x hxU s)
    funext i
    rw [dcoord_germ, dcoord_germ, hv y (hWN hyW), hv x hxN]
    exact congrArg ψ (LinearEquiv.congr_fun (hc y hy hyW (hWN hyW)) (Pi.single i 1))
  realized m x hx := by
    let L := DualSheaf.localFrame hF x
    let m' : Fin a.rank → M := m
    let ψ : (Fin L.a.rank → R) →ₗ[R] M :=
      (LinearEquiv.piRing R M (Fin a.rank) R).symm m' ∘ₗ (L.a.change a x L.mem hx).toLinearMap
    let h : ∀ z, z ∈ L.S → F.obj (DR.pointK z) →ₗ[R] M := fun z hz =>
      ψ ∘ₗ (L.a.fiber z hz).toLinearMap
    have hh : DualSheaf.LCfam F M L.S h := fun z hz =>
      ⟨L.S, L.a, ψ, L.S, le_rfl, le_rfl, hz, fun w hw => rfl⟩
    obtain ⟨W, hW, hxW, hWL, hc⟩ :=
      change_eventually_const hS a L.a x hx L.S.1 L.S.2 L.mem subset_rfl
    refine ⟨⟨W, hW⟩, hxW,
      (DR.dualOpenM F M).res L.S ⟨W, hW⟩ hWL (DualSheaf.realise h hh), fun y hy hyW => ?_⟩
    change dcoord hF M a y hy (SA.nerveGerm (DR.dualOpenM F M) ⟨W, hW⟩ y hyW
      ((DR.dualOpenM F M).res L.S ⟨W, hW⟩ hWL (DualSheaf.realise h hh))) = m'
    funext i
    rw [dcoord_germ, DualSheaf.fib_res, DualSheaf.fib_realise]
    have e1 : L.a.fiber y (hWL hyW) ((a.fiber y hy).symm (Pi.single i 1)) =
        L.a.fiber x L.mem ((a.fiber x hx).symm (Pi.single i 1)) :=
      LinearEquiv.congr_fun (hc y hy hyW (hWL hyW)) (Pi.single i 1)
    change (LinearEquiv.piRing R M (Fin a.rank) R).symm m' (a.fiber x hx ((L.a.fiber x L.mem).symm
      (L.a.fiber y (hWL hyW) ((a.fiber y hy).symm (Pi.single i 1))))) = m' i
    rw [e1, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
    exact congrFun ((LinearEquiv.piRing R M (Fin a.rank) R).apply_symm_apply m') i

/-- The coefficient system whose presheaf is literally `Hom(F,M)`. -/
def coeff : SA.LocalModuleSheaf R X where
  presheaf := DR.dualOpenM F M
  sheaf := DualSheaf.dual_sheaf hF
  trivial x :=
    let L := DualSheaf.localFrame hF x
    ⟨L.S, L.mem, _, ⟨chart hF M (compactNhds_isOpen L.S.2) L.a⟩⟩

/-- The adapted partition of `Hom(F,M)` on a framed partition with descending frames. -/
def partition (P : SA.Pieces X) (a : DR.Frames F P) (ha : a.descends) :
    SA.AdaptedPartition R X where
  coeff := coeff hF M
  base := P
  model v := ModuleCat.of R (Fin (a v).rank → M)
  chart v := chart hF M (compactNhds_isClosed isClosed_closure) (a v)
  descent v w x y hx hy kx ky := by
    apply Iso.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    change dcoord hF M (a w) x hy ((dcoord hF M (a v) x hx).symm m) =
      dcoord hF M (a w) y ky ((dcoord hF M (a v) y kx).symm m)
    funext j
    change stalkEv hF M x ((dcoord hF M (a v) x hx).symm m)
        (((a w).fiber x hy).symm (Pi.single j 1)) =
      stalkEv hF M y ((dcoord hF M (a v) y kx).symm m)
        (((a w).fiber y ky).symm (Pi.single j 1))
    have e : (a v).fiber x hx (((a w).fiber x hy).symm (Pi.single j 1)) =
        (a v).fiber y kx (((a w).fiber y ky).symm (Pi.single j 1)) :=
      LinearEquiv.congr_fun (ha w v x y hy ky hx kx) (Pi.single j 1)
    rw [stalkEv_dcoord_symm, stalkEv_dcoord_symm, e]

/-- The descent datum of Definition A.9.11 on `Hom(F,M)` over a framed partition. -/
def setup (P : SA.Pieces X) (a : DR.Frames F P) (ha : a.descends) : SA.DualSetup F M where
  B := partition hF M P a ha
  θ := Iso.refl _
  ev := stalkEv hF M
  evaluates := stalkEv_evaluates hF M
  frames := a
  descends := ha
  adapted v x y hx hy m w := by
    have key : ∀ (z : X) (hz : z ∈ closure v.val),
        SA.germPair F M (partition hF M P a ha) (Iso.refl _) (stalkEv hF M) v z hz m
          (((a v).fiber z hz).symm w) = ∑ i, w i • (show Fin (a v).rank → M from m) i := by
      intro z hz
      change stalkEv hF M z (HA.aroundStalkMap (𝟙 (DR.dualOpenM F M).diagram) {z}
        ((dcoord hF M (a v) z hz).symm m)) (((a v).fiber z hz).symm w) = _
      rw [HA.aroundStalkMap_id]
      change stalkEv hF M z ((dcoord hF M (a v) z hz).symm m) (((a v).fiber z hz).symm w) = _
      rw [stalkEv_dcoord_symm, LinearEquiv.apply_symm_apply]
    exact (key x hx).trans (key y hy).symm

/-- CD01: on a compact Hausdorff space, a finite locally compact-module sheaf `F` and a module
`M` admit a descent datum (partition, closed frames, descent, stalk evaluation, adaptedness)
whose coefficient presheaf is literally `Hom(F,M)`, with `θ` the identity comparison. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.CompactModule R X) (M : ModuleCat.{0} R), DR.finiteLocalSheaf F →
    ∃ (D : SA.DualSetup F M) (h : D.B.coeff.presheaf = DR.dualOpenM F M),
      D.θ = eqToIso (congrArg HA.ModuleDiagram.diagram h)

theorem proved : Statement := by
  intro R _ X _ _ _ F M hF
  obtain ⟨P, a, ha⟩ := DR.frameExistence_proof (F := F) hF
  exact ⟨setup hF.2 M P a ha, rfl, rfl⟩

/-- The existence statement of the derived-virtual-class specification. -/
theorem exists_dualSetup (F : HA.CompactModule R X) (M : ModuleCat.{0} R) :
    SA.DualSetupExistsStatement F M := fun hF => by
  obtain ⟨D, _, _⟩ := proved R X F M hF
  exact ⟨D⟩

end ImplicitAtlas.Full.DR.CompactDual.DualSetup
end
