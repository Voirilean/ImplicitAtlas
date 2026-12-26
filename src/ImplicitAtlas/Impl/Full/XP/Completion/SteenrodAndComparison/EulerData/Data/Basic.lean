import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main

/-!
# Existence of the Euler data of Proposition 5.3.4

The comparison map of coefficients, cup products, the open/compact Čech comparison and the
extension of every Čech class of `X = s⁻¹(0)` to an open neighbourhood.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.XP.CechOpenBasics
open scoped Manifold ContDiff Topology DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Shrinking neighbourhoods of finitely many compact sets -/

theorem exists_shrink {M : Type} [TopologicalSpace M] [MetrizableSpace M] {J T : Type}
    [Finite T] (C : J → Set M) (hC : ∀ j, IsCompact (C j)) (S : T → Finset J)
    (hS : ∀ τ, (S τ).Nonempty) (N : T → Set M) (hN : ∀ τ, IsOpen (N τ))
    (h : ∀ τ x, (∀ j ∈ S τ, x ∈ C j) → x ∈ N τ) :
    ∃ G : J → Set M, (∀ j, IsOpen (G j)) ∧ (∀ j, C j ⊆ G j) ∧
      ∀ τ x, (∀ j ∈ S τ, x ∈ G j) → x ∈ N τ := by
  letI := TopologicalSpace.metrizableSpaceMetric M
  have one : ∀ τ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x, (∀ j ∈ S τ, x ∈ Metric.thickening δ (C j)) → x ∈ N τ := by
    intro τ
    by_contra hcon
    have hseq : ∀ k : ℕ, ∃ x, (∀ j ∈ S τ, x ∈ Metric.thickening (1/((k:ℝ)+1)) (C j)) ∧
        x ∉ N τ := by
      intro k
      by_contra hk
      apply hcon
      refine ⟨1/((k:ℝ)+1), by positivity, fun x hx => ?_⟩
      by_contra hxN
      exact hk ⟨x, hx, hxN⟩
    choose x hx hxN using hseq
    obtain ⟨j₀, hj₀⟩ := hS τ
    have hc : ∀ k, ∃ c ∈ C j₀, dist (x k) c < 1/((k:ℝ)+1) :=
      fun k => Metric.mem_thickening_iff.mp (hx k j₀ hj₀)
    choose c hcC hcd using hc
    obtain ⟨a, _, φ, hφ, hlim⟩ := (hC j₀).tendsto_subseq hcC
    have h0 : Filter.Tendsto (fun k => 1/(((φ k):ℝ)+1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hxa : Filter.Tendsto (fun k => x (φ k)) Filter.atTop (𝓝 a) := by
      refine hlim.congr_dist ?_
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h0
      show dist (c (φ k)) (x (φ k)) ≤ 1/(((φ k):ℝ)+1)
      rw [dist_comm]
      exact (hcd (φ k)).le
    have haC : ∀ j ∈ S τ, a ∈ C j := by
      intro j hj
      have hne : (C j).Nonempty := by
        obtain ⟨c', hc', _⟩ := Metric.mem_thickening_iff.mp (hx 0 j hj)
        exact ⟨c', hc'⟩
      rw [(hC j).isClosed.mem_iff_infDist_zero hne]
      have h1 : Filter.Tendsto (fun k => Metric.infDist (x (φ k)) (C j)) Filter.atTop
          (𝓝 (Metric.infDist a (C j))) :=
        ((Metric.continuous_infDist_pt (C j)).tendsto a).comp hxa
      have h2 : Filter.Tendsto (fun k => Metric.infDist (x (φ k)) (C j)) Filter.atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => Metric.infDist_nonneg) (fun k => ?_) h0
        obtain ⟨c', hc', hd⟩ := Metric.mem_thickening_iff.mp (hx (φ k) j hj)
        exact (Metric.infDist_le_dist_of_mem hc').trans hd.le
      exact tendsto_nhds_unique h1 h2
    have haN := h τ a haC
    obtain ⟨k, hk⟩ := (hxa.eventually ((hN τ).mem_nhds haN)).exists
    exact hxN (φ k) hk
  choose δ hδ hδN using one
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨fun j => Metric.thickening 1 (C j), fun _ => Metric.isOpen_thickening,
      fun j => Metric.self_subset_thickening one_pos _, fun τ => isEmptyElim τ⟩
  · obtain ⟨τ₀, hτ₀⟩ := Finite.exists_min δ
    exact ⟨fun j => Metric.thickening (δ τ₀) (C j), fun _ => Metric.isOpen_thickening,
      fun j => Metric.self_subset_thickening (hδ τ₀) _,
      fun τ x hx => hδN τ x (fun j hj => Metric.thickening_mono (hτ₀ τ) _ (hx j hj))⟩

/-! ## Representatives in open Čech cohomology -/

section Open
variable {R X : Type} [CommRing R] [TopologicalSpace X] {F : HA.OpenModule R X} {p : ℕ}

theorem exists_openClass (y : HA.openCechH F p) :
    ∃ (V : HA.OpenCechCover X) (z : HA.CechCochains F V p) (hz : z ∈ HA.cechCocycles F V p),
      y = HA.CompactCech.openClass F V p z hz := by
  let M : Submodule R (HA.CechAmbient F p) :=
    { carrier := {x | ∃ (V : HA.OpenCechCover X) (z : HA.CechCochains F V p),
        z ∈ HA.cechCocycles F V p ∧ x - incl F p V z ∈ HA.cechRel Set.univ F p}
      zero_mem' := ⟨⟨Unit, fun _ => ⊤, fun _ => ⟨(), trivial⟩⟩, 0, zero_mem _, by
        rw [map_zero, sub_zero]; exact zero_mem _⟩
      add_mem' := by
        rintro x y ⟨V, z, hz, hx⟩ ⟨W, w, hw, hy⟩
        refine ⟨prodCover V W, HA.cechMap (𝟙 F.diagram) (prodFst V W) p z +
          HA.cechMap (𝟙 F.diagram) (prodSnd V W) p w,
          add_mem (map_cocycle _ _ hz) (map_cocycle _ _ hw), ?_⟩
        have h1 := mem_rel_refine F p (𝒞 := Set.univ) (Set.mem_univ V)
          (Set.mem_univ (prodCover V W)) (prodFst V W) hz
        have h2 := mem_rel_refine F p (𝒞 := Set.univ) (Set.mem_univ W)
          (Set.mem_univ (prodCover V W)) (prodSnd V W) hw
        have h := sub_mem (sub_mem (add_mem hx hy) h1) h2
        rw [map_add]
        convert h using 1
        abel
      smul_mem' := by
        rintro a x ⟨V, z, hz, hx⟩
        refine ⟨V, a • z, Submodule.smul_mem _ a hz, ?_⟩
        rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ a hx }
  have hM : HA.cechZ Set.univ F p ≤ M := by
    refine cechZ_le F p M fun V _ z hz => ⟨V, z, hz, ?_⟩
    rw [sub_self]; exact zero_mem _
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨V, z, hz, h⟩ := hM hx
  exact ⟨V, z, hz, (Submodule.Quotient.eq _).mpr h⟩

theorem openClass_refine {V W : HA.OpenCechCover X} (f : HA.CoverRefinement V W)
    (z : HA.CechCochains F V p) (hz : z ∈ HA.cechCocycles F V p)
    (hz' : HA.cechMap (𝟙 F.diagram) f p z ∈ HA.cechCocycles F W p) :
    HA.CompactCech.openClass F W p (HA.cechMap (𝟙 F.diagram) f p z) hz' =
      HA.CompactCech.openClass F V p z hz := by
  refine (Submodule.Quotient.eq _).mpr ?_
  exact mem_rel_refine F p (𝒞 := Set.univ) (Set.mem_univ V) (Set.mem_univ W) f hz

theorem toOpenCechH_relClass (A : Opens X) (V : PairCover X A)
    (c : HA.CechCochains F V.cover p) (hc : c ∈ relCocycles F V p) :
    toOpenCechH F A p (relClass F A p V c hc) =
      HA.CompactCech.openClass F V.cover p c hc.1 := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact toOpenAmbient_in F A p V c

theorem relPull_relClass {Y : Type} [TopologicalSpace Y] {G : HA.OpenModule R Y}
    (f : C(X, Y)) {A : Opens X} {A' : Opens Y} (hf : ∀ x ∈ A, f x ∈ A')
    (φ : G.Hom (HA.directOpen f F)) (V : PairCover Y A') (c : HA.CechCochains G V.cover p)
    (hc : c ∈ relCocycles G V p) :
    relPull f hf φ p (relClass G A' p V c hc) =
      relClass F A p (PairCover.comap f hf V) ((PairCover.comapMap f hf V).pull φ p c)
        ((PairCover.comapMap f hf V).pull_cocycles φ p c hc) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact relPullAmbient_in f hf φ p V c

end Open

/-! ## The Euler data -/

section Euler
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)

theorem exists_comparisonHom (hθ : IsStalkComparison R s O θ) (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) :
    ∃ ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) O.openModule), IsComparisonHom R s O θ U hU ψ := by
  let g : ∀ (V : Opens U) (σ : homFamilies R n r (E := E) (openIncl U) V),
      HA.GermFamily O.openModule (preOpen (zerosInto s U hU) V) := fun V σ z =>
    (θ z.1).symm (σ.1 ⟨zerosInto s U hU z.1, z.2⟩)
  have rep : ∀ V σ, HA.LocallyRepresented O.openModule (preOpen (zerosInto s U hU) V)
      (g V σ) := by
    intro V σ z₀
    let V' : Opens B := ⟨Subtype.val '' (V : Set U), U.2.isOpenMap_subtype_val _ V.2⟩
    have hsub : ∀ b ∈ V', b ∈ U := by
      rintro _ ⟨u, _, rfl⟩
      exact u.2
    have hmem : ∀ b (hb : b ∈ V'), (⟨b, hsub b hb⟩ : U) ∈ V := by
      rintro _ ⟨u, hu, rfl⟩
      exact hu
    let φ : C(V', V) := ⟨fun b => ⟨⟨b.1, hsub b.1 b.2⟩, hmem b.1 b.2⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    have hσ' : IsHomFamily R n r (E := E) (ContinuousMap.id B) V' (fun b => σ.1 (φ b)) := by
      intro e _ e' _ b₀ h h'
      obtain ⟨f, hf⟩ := σ.2 e e' (φ b₀) h h'
      exact ⟨f, φ.continuous.continuousAt.eventually hf⟩
    have hz₀ : z₀.1.1 ∈ V' := ⟨_, z₀.2, rfl⟩
    obtain ⟨W, hWV, hzW, a, ha⟩ := hθ V' ⟨_, hσ'⟩ z₀.1 hz₀
    refine ⟨preOpen (zerosIncl s) W, hzW, a, fun y hy => ?_⟩
    show (θ y.1).symm (σ.1 ⟨zerosInto s U hU y.1, y.2⟩) = _
    rw [LinearEquiv.symm_apply_eq]
    exact (ha y.1 hy).symm
  let G : ∀ V : Opens U, homFamilies R n r (E := E) (openIncl U) V →ₗ[R]
      HA.germSections O.openModule (preOpen (zerosInto s U hU) V) := fun V =>
    { toFun := fun σ => ⟨g V σ, rep V σ⟩
      map_add' := fun σ τ => Subtype.ext (funext fun z => map_add (θ z.1).symm _ _)
      map_smul' := fun a σ => Subtype.ext (funext fun z => map_smul (θ z.1).symm _ _) }
  let bij := fun V : Opens U => LinearEquiv.ofBijective
    (HA.germFamilyMap O.openModule (preOpen (zerosInto s U hU) V))
    (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf _)
  have germ_eq : ∀ (V : Opens U) (σ : homFamilies R n r (E := E) (openIncl U) V)
      (z : ↥(VFC.zeros s)) (hz : zerosInto s U hU z ∈ V),
      HA.openGerm O.openModule (preOpen (zerosInto s U hU) V) z hz ((bij V).symm (G V σ)) =
        (θ z).symm (σ.1 ⟨zerosInto s U hU z, hz⟩) := by
    intro V σ z hz
    have h := (bij V).apply_symm_apply (G V σ)
    exact congrFun (congrArg Subtype.val h) ⟨z, hz⟩
  refine ⟨{ app := fun V => ModuleCat.ofHom ((bij V.unop).symm.toLinearMap ∘ₗ G V.unop)
            naturality := ?_ }, ?_⟩
  · intro V W i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro σ
    apply (bij W.unop).injective
    apply Subtype.ext
    funext z
    have h1 := germ_eq W.unop
      (((homOrientation R n r (E := E) (openIncl U)).res V.unop W.unop (leOfHom i.unop)).hom σ)
      z.1 z.2
    have h2 := germ_eq V.unop σ z.1 (leOfHom i.unop z.2)
    have hle : preOpen (zerosInto s U hU) W.unop ≤ preOpen (zerosInto s U hU) V.unop :=
      fun _ hx => leOfHom i.unop hx
    have h3 := HA.openGerm_res O.openModule hle z.1 z.2 ((bij V.unop).symm (G V.unop σ))
    exact (congrArg (HA.openGerm O.openModule (preOpen (zerosInto s U hU) W.unop) z.1 z.2)
      rfl).trans (h1.trans (h2.symm.trans h3.symm))
  · intro V σ z hz
    exact (congrArg (θ z) (germ_eq V σ z hz)).trans ((θ z).apply_symm_apply _)

/-- A section of `o_X` near a point of `X` is, near that point, the restriction of a section of
`Hom(o_E, o_B)` on an open subset of `B`. -/
theorem local_ext (hθ : IsStalkComparison R s O θ) (x : ↥(VFC.zeros s))
    (V₀ : Opens ↥(VFC.zeros s)) (hx : x ∈ V₀) (a : O.openModule.obj V₀) :
    ∃ (W : Opens B) (_ : x.val ∈ W)
      (β : homFamilies R n r (E := E) (ContinuousMap.id B) W),
      ∀ (y : ↥(VFC.zeros s)) (hy : y.val ∈ W), ∃ hy' : y ∈ V₀,
        θ y (HA.openGerm O.openModule V₀ y hy' a) = β.1 ⟨y.val, hy⟩ := by
  obtain ⟨W₀, hx₀, β₀, hβ₀⟩ := exists_homFamily (B := B) (E := E) R r n x.val
    (θ x (HA.openGerm O.openModule V₀ x hx a))
  obtain ⟨W₁, hW, hx₁, a₁, ha₁⟩ := hθ W₀ β₀ x hx₀
  have e : HA.openGerm O.openModule (preOpen (zerosIncl s) W₁) x hx₁ a₁ =
      HA.openGerm O.openModule V₀ x hx a :=
    (θ x).injective ((ha₁ x hx₁).trans hβ₀)
  let P := preOpen (zerosIncl s) W₁ ⊓ V₀
  have hP1 : P ≤ preOpen (zerosIncl s) W₁ := inf_le_left
  have hP2 : P ≤ V₀ := inf_le_right
  have hdiff : HA.openGerm O.openModule P x ⟨hx₁, hx⟩
      ((O.openModule.res _ P hP1).hom a₁ - (O.openModule.res _ P hP2).hom a) = 0 := by
    rw [map_sub, HA.openGerm_res, HA.openGerm_res, e, sub_self]
  obtain ⟨N, hxN, hNP, h0⟩ :=
    (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule P x ⟨hx₁, hx⟩ _).mp hdiff
  obtain ⟨M, hM, hMN⟩ := isOpen_induced_iff.mp N.2
  have hres : (O.openModule.res _ N (hNP.trans hP1)).hom a₁ =
      (O.openModule.res _ N (hNP.trans hP2)).hom a := by
    rw [map_sub, sub_eq_zero] at h0
    rw [← O.openModule.res_res_apply hP1 hNP, ← O.openModule.res_res_apply hP2 hNP]
    exact h0
  have hle : W₁ ⊓ ⟨M, hM⟩ ≤ W₀ := inf_le_left.trans hW
  have hxM : x.val ∈ M := (Set.ext_iff.mp hMN x).mpr hxN
  refine ⟨W₁ ⊓ ⟨M, hM⟩, ⟨hx₁, hxM⟩,
    ((homOrientation R n r (E := E) (ContinuousMap.id B)).res W₀ _ hle).hom β₀, fun y hy => ?_⟩
  have hyN : y ∈ N := (Set.ext_iff.mp hMN y).mp hy.2
  have hy' : y ∈ V₀ := (hNP.trans hP2) hyN
  refine ⟨hy', ?_⟩
  have g1 : HA.openGerm O.openModule V₀ y hy' a =
      HA.openGerm O.openModule (preOpen (zerosIncl s) W₁) y hy.1 a₁ := by
    rw [← HA.openGerm_res O.openModule (hNP.trans hP2) y hyN a, ← hres,
      HA.openGerm_res]
  rw [g1]
  exact ha₁ y hy.1

theorem exists_extension [MetrizableSpace B] (hθ : IsStalkComparison R s O θ) (p : ℕ)
    (V : HA.OpenCechCover ↥(VFC.zeros s)) [Finite V.ι]
    (z : HA.CechCochains O.openModule V p) (hz : z ∈ HA.cechCocycles O.openModule V p) :
    ∃ (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U), ∀ ψ,
      IsComparisonHom R s O θ U hU ψ →
      ∃ α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p,
        toOpenCechH O.openModule ⊥ p (relPull (zerosInto s U hU) (A := ⊥) (A' := ⊥)
          (fun _ h => h) ψ p α) = HA.CompactCech.openClass O.openModule V p z hz := by
  -- shrink the cover of `X`
  obtain ⟨v, hv, hvo, hvcl⟩ := exists_iUnion_eq_closure_subset
    (u := fun i => (V.set i : Set ↥(VFC.zeros s))) (fun i => (V.set i).2)
    (fun _ => Set.toFinite _) (by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := V.covers x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hix : ∀ x : ↥(VFC.zeros s), ∃ i, x ∈ v i := fun x =>
    Set.mem_iUnion.mp (hv ▸ Set.mem_univ x)
  choose ix hix using hix
  -- local extensions of the values of `z`
  have loc : ∀ (x : ↥(VFC.zeros s)) (t : Fin (p+1) → V.ι),
      ∃ (W : Opens B) (_ : x.val ∈ W)
        (β : homFamilies R n r (E := E) (ContinuousMap.id B) W),
        x ∈ HA.cechPatch V t → ∀ (y : ↥(VFC.zeros s)) (hy : y.val ∈ W),
          ∃ hy' : y ∈ HA.cechPatch V t,
            θ y (HA.openGerm O.openModule (HA.cechPatch V t) y hy' (z t)) = β.1 ⟨y.val, hy⟩ := by
    intro x t
    by_cases hx : x ∈ HA.cechPatch V t
    · obtain ⟨W, hW, β, hβ⟩ := local_ext R s O θ hθ x _ hx (z t)
      exact ⟨W, hW, β, fun _ => hβ⟩
    · exact ⟨⊤, trivial, 0, fun h => absurd h hx⟩
  choose Wx hWx β hβ using loc
  -- compact neighbourhoods adapted to the shrunk cover
  let Ox : ↥(VFC.zeros s) → Set ↥(VFC.zeros s) := fun x =>
    (⋂ t : Fin (p+1) → V.ι, Subtype.val ⁻¹' (Wx x t : Set B)) ∩ v (ix x) ∩
      ⋂ i : V.ι, (if x ∈ closure (v i) then (V.set i : Set ↥(VFC.zeros s))
        else (closure (v i))ᶜ)
  have hOo : ∀ x, IsOpen (Ox x) := by
    intro x
    refine ((isOpen_iInter_of_finite fun t => ?_).inter (hvo _)).inter
      (isOpen_iInter_of_finite fun i => ?_)
    · exact (Wx x t).2.preimage continuous_subtype_val
    · split_ifs
      · exact (V.set i).2
      · exact isClosed_closure.isOpen_compl
  have hOx : ∀ x, x ∈ Ox x := by
    intro x
    refine ⟨⟨Set.mem_iInter.mpr fun t => hWx x t, hix x⟩, Set.mem_iInter.mpr fun i => ?_⟩
    split_ifs with h
    · exact hvcl i h
    · exact h
  have hK : ∀ x, ∃ K : Set ↥(VFC.zeros s), IsCompact K ∧ x ∈ interior K ∧ K ⊆ Ox x :=
    fun x => exists_compact_subset (hOo x) (hOx x)
  choose K hKc hxK hKO using hK
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxK x⟩)
  let i : F → V.ι := fun j => ix j.1
  let C : F → Set B := fun j => Subtype.val '' K j.1
  have hCc : ∀ j, IsCompact (C j) := fun j => (hKc j.1).image continuous_subtype_val
  have hCK : ∀ j (y : ↥(VFC.zeros s)), y.val ∈ C j → y ∈ K j.1 := by
    rintro j y ⟨y', hy', e⟩
    rwa [Subtype.ext e] at hy'
  -- common domains and the chosen extensions
  let D : ∀ {m : ℕ}, (Fin m → F) → Opens B := fun t =>
    ⟨⋂ a, ⋂ σ : Fin (p+1) → V.ι, (Wx (t a).1 σ : Set B),
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => (Wx _ _).2⟩
  have hD : ∀ {m : ℕ} (t : Fin m → F) (b : B), b ∈ D t → ∀ a σ, b ∈ Wx (t a).1 σ :=
    fun t b hb a σ => Set.mem_iInter.mp (Set.mem_iInter.mp hb a) σ
  let βt : (t : Fin (p+1) → F) → (b : B) →
      (vectorOrientation R r (E b) →ₗ[R] vectorOrientation R n (TangentFibre n B b)) :=
    fun t b => if h : b ∈ Wx (t 0).1 (i ∘ t) then (β (t 0).1 (i ∘ t)).1 ⟨b, h⟩ else 0
  have hβD : ∀ {m : ℕ} (t : Fin m → F) (t' : Fin (p+1) → F) (a : Fin m), t' 0 = t a →
      ∃ ξ : homFamilies R n r (E := E) (ContinuousMap.id B) (D t),
        ∀ (b : B) (hb : b ∈ D t), ξ.1 ⟨b, hb⟩ = βt t' b := by
    intro m t t' a h
    have hle : D t ≤ Wx (t' 0).1 (i ∘ t') := by
      intro b hb
      rw [h]
      exact hD t b hb a _
    refine ⟨((homOrientation R n r (E := E) (ContinuousMap.id B)).res _ (D t) hle).hom
      (β (t' 0).1 (i ∘ t')), fun b hb => ?_⟩
    have hb' : b ∈ Wx (t' 0).1 (i ∘ t') := hle hb
    show _ = βt t' b
    simp only [βt, dif_pos hb']
    rfl
  let Cne : ∀ {m : ℕ}, (Fin m → F) → Prop := fun t => ∃ b, ∀ a, b ∈ C (t a)
  have hCX : ∀ {m : ℕ} (t : Fin (m+1) → F) (b : B), (∀ a, b ∈ C (t a)) →
      ∃ y : ↥(VFC.zeros s), y.val = b ∧ ∀ a, y ∈ K (t a).1 := by
    intro m t b hb
    obtain ⟨y, _, e⟩ := hb 0
    exact ⟨y, e, fun a => hCK _ _ (e.symm ▸ hb a)⟩
  have hfirst : ∀ (t : Fin (p+1) → F), Cne t → (t 0).1 ∈ HA.cechPatch V (i ∘ t) := by
    rintro t ⟨b, hb⟩ a
    obtain ⟨y, _, hy⟩ := hCX t b hb
    have h1 : y ∈ closure (v (i (t a))) := subset_closure (hKO _ (hy a)).1.2
    have h2 := Set.mem_iInter.mp (hKO _ (hy 0)).2 (i (t a))
    split_ifs at h2 with h
    · exact hvcl _ h
    · exact absurd h1 h2
  have hCD : ∀ {m : ℕ} (t : Fin (m+1) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ D t := by
    intro m t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    exact Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun σ =>
      Set.mem_iInter.mp (hKO _ (hy a)).1.1 σ
  have hval : ∀ (t : Fin (p+1) → F), Cne t → ∀ (y : ↥(VFC.zeros s))
      (_ : y.val ∈ Wx (t 0).1 (i ∘ t)), ∃ hy : y ∈ HA.cechPatch V (i ∘ t),
        βt t y.val = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hy
          (z (i ∘ t))) := by
    intro t ht y hy
    obtain ⟨hy', h⟩ := hβ (t 0).1 (i ∘ t) (hfirst t ht) y hy
    refine ⟨hy', ?_⟩
    simp only [βt, dif_pos hy]
    exact h.symm
  have hpatch : ∀ {m : ℕ} (t : Fin m → F) (y : ↥(VFC.zeros s)), (∀ a, y ∈ K (t a).1) →
      y ∈ HA.cechPatch V (i ∘ t) :=
    fun t y hy a => hvcl _ (subset_closure (hKO _ (hy a)).1.2)
  -- the conditions to be propagated from the compacta to neighbourhoods
  let A : (Fin (p+1) → F) → Set B := fun t => if Cne t then
    {b | b ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
      βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b) ∧
      (¬ Function.Injective t → βt t b = 0)} else ∅
  let Z : (Fin (p+2) → F) → Set B := fun t => if Cne t then
    {b | b ∈ D t ∧ ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • βt (t ∘ k.succAbove) b = 0} else ∅
  have hAo : ∀ t, IsOpen (A t) := by
    intro t
    by_cases ht : Cne t
    swap
    · simp only [A, if_neg ht]; exact isOpen_empty
    simp only [A, if_pos ht]
    obtain ⟨ξ₀, h₀⟩ := hβD t t 0 rfl
    have h1 : ∀ σ : Equiv.Perm (Fin (p+1)), IsOpen {b : B | b ∈ D t ∧
        βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b} := by
      intro σ
      obtain ⟨ξ, h⟩ := hβD t (t ∘ σ) (σ 0) rfl
      have e : {b : B | b ∈ D t ∧
          βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b} =
          {b : B | ∃ hb : b ∈ D t,
            (ξ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀).1 ⟨b, hb⟩ = 0} := by
        ext b
        have key : ∀ hb : b ∈ D t,
            (ξ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀).1 ⟨b, hb⟩ =
              βt (t ∘ σ) b - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b := by
          intro hb
          show ξ.1 ⟨b, hb⟩ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀.1 ⟨b, hb⟩ = _
          rw [h b hb, h₀ b hb]
        constructor
        · rintro ⟨hb, he⟩
          exact ⟨hb, by rw [key hb, he, sub_self]⟩
        · rintro ⟨hb, he⟩
          rw [key hb, sub_eq_zero] at he
          exact ⟨hb, he⟩
      rw [e]
      exact isOpen_zeros R r n (D t) _
    have h2 : IsOpen {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} := by
      by_cases hi : Function.Injective t
      · have e : {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} =
            (D t : Set B) := by
          ext b
          exact ⟨fun hb => hb.1, fun hb => ⟨hb, fun h => absurd hi h⟩⟩
        rw [e]
        exact (D t).2
      · have e : {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} =
            {b : B | ∃ hb : b ∈ D t, ξ₀.1 ⟨b, hb⟩ = 0} := by
          ext b
          constructor
          · rintro ⟨hb, he⟩
            exact ⟨hb, (h₀ b hb).trans (he hi)⟩
          · rintro ⟨hb, he⟩
            exact ⟨hb, fun _ => (h₀ b hb).symm.trans he⟩
        rw [e]
        exact isOpen_zeros R r n (D t) _
    have e : {b : B | b ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
        βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b) ∧
        (¬ Function.Injective t → βt t b = 0)} =
        (⋂ σ : Equiv.Perm (Fin (p+1)), {b : B | b ∈ D t ∧
          βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b}) ∩
        {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} := by
      ext b
      constructor
      · rintro ⟨hb, hs, hi⟩
        exact ⟨Set.mem_iInter.mpr fun σ => ⟨hb, hs σ⟩, hb, hi⟩
      · rintro ⟨hs, hb, hi⟩
        exact ⟨hb, fun σ => (Set.mem_iInter.mp hs σ).2, hi⟩
    rw [e]
    exact (isOpen_iInter_of_finite h1).inter h2
  have hZo : ∀ t, IsOpen (Z t) := by
    intro t
    by_cases ht : Cne t
    swap
    · simp only [Z, if_neg ht]; exact isOpen_empty
    simp only [Z, if_pos ht]
    have h := fun k : Fin (p+2) => hβD t (t ∘ k.succAbove) (k.succAbove 0) rfl
    choose ξ hξ using h
    have key : ∀ (b : B) (hb : b ∈ D t),
        (∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • ξ k).1 ⟨b, hb⟩ =
          ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • βt (t ∘ k.succAbove) b := by
      intro b hb
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      show ((-1 : ℤ) ^ (k : ℕ)) • (ξ k).1 ⟨b, hb⟩ = _
      rw [hξ k b hb]
    have e : {b : B | b ∈ D t ∧
        ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • βt (t ∘ k.succAbove) b = 0} =
        {b : B | ∃ hb : b ∈ D t,
          (∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • ξ k).1 ⟨b, hb⟩ = 0} := by
      ext b
      constructor
      · rintro ⟨hb, he⟩
        exact ⟨hb, (key b hb).trans he⟩
      · rintro ⟨hb, he⟩
        exact ⟨hb, (key b hb).symm.trans he⟩
    rw [e]
    exact isOpen_zeros R r n (D t) _
  have hCA : ∀ (t : Fin (p+1) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ A t := by
    intro t b hb
    have ht : Cne t := ⟨b, hb⟩
    have hbD := hCD t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    have hyp := hpatch t y hy
    have hv0 : βt t y.val = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp
        (z (i ∘ t))) := (hval t ht y (hD t _ hbD 0 _)).choose_spec
    simp only [A, if_pos ht]
    refine ⟨hbD, fun σ => ?_, fun hni => ?_⟩
    · have htσ : Cne (t ∘ σ) := ⟨y.val, fun a => hb (σ a)⟩
      have hyσ := hpatch (t ∘ σ) y (fun a => hy (σ a))
      have hv1 : βt (t ∘ σ) y.val = θ y (HA.openGerm O.openModule
          (HA.cechPatch V (i ∘ (t ∘ σ))) y hyσ (z (i ∘ (t ∘ σ)))) :=
        (hval (t ∘ σ) htσ y (hD t _ hbD (σ 0) _)).choose_spec
      have hz2 : (O.openModule.res (HA.cechPatch V ((i ∘ t) ∘ σ)) (HA.cechPatch V (i ∘ t))
          (HA.cechPatch_le_comp V (i ∘ t) σ)).hom (z ((i ∘ t) ∘ σ)) =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • z (i ∘ t) := hz.1.2 σ (i ∘ t)
      have hz3 := congrArg (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp) hz2
      rw [HA.openGerm_res, map_zsmul] at hz3
      rw [hv1, hv0, ← map_zsmul]
      exact congrArg (θ y) hz3
    · have hni' : ¬ Function.Injective (i ∘ t) := fun h => hni h.of_comp
      rw [hv0, hz.1.1 _ hni', map_zero, map_zero]
  have hCZ : ∀ (t : Fin (p+2) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ Z t := by
    intro t b hb
    have ht : Cne t := ⟨b, hb⟩
    have hbD := hCD t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    have hyp := hpatch t y hy
    simp only [Z, if_pos ht]
    refine ⟨hbD, ?_⟩
    have hterm : ∀ k : Fin (p+2), βt (t ∘ k.succAbove) y.val =
        θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp
          (pull O.openModule V z (i ∘ t) k.succAbove)) := by
      intro k
      have htk : Cne (t ∘ k.succAbove) := ⟨y.val, fun a => hb _⟩
      obtain ⟨hy', h⟩ := hval (t ∘ k.succAbove) htk y (hD t _ hbD (k.succAbove 0) _)
      rw [h]
      refine congrArg (θ y) ?_
      exact (HA.openGerm_res O.openModule (HA.cechPatch_le_comp V (i ∘ t) k.succAbove) y
        hyp _).symm
    have hd : HA.cechD O.openModule V p z = 0 := hz.2
    have hd' : ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) •
        pull O.openModule V z (i ∘ t) k.succAbove = 0 := by
      rw [← cechD_apply, hd]
      rfl
    calc ∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) • βt (t ∘ k.succAbove) y.val
        = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp
            (∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) •
              pull O.openModule V z (i ∘ t) k.succAbove)) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_zsmul, map_zsmul, hterm k]
      _ = 0 := by rw [hd', map_zero, map_zero]
  -- shrink
  let T := F ⊕ (Fin (p+1) → F) ⊕ (Fin (p+2) → F)
  let S : T → Finset F := Sum.elim (fun j => {j})
    (Sum.elim (fun t => Finset.univ.image t) (fun t => Finset.univ.image t))
  have hS : ∀ τ, (S τ).Nonempty := by
    rintro (j | t | t)
    · exact Finset.singleton_nonempty j
    · exact Finset.univ_nonempty.image t
    · exact Finset.univ_nonempty.image t
  let N : T → Set B := Sum.elim (fun j => ⋂ σ : Fin (p+1) → V.ι, (Wx j.1 σ : Set B))
    (Sum.elim A Z)
  have hN : ∀ τ, IsOpen (N τ) := by
    rintro (j | t | t)
    · exact isOpen_iInter_of_finite fun σ => (Wx _ _).2
    · exact hAo t
    · exact hZo t
  have himage : ∀ {m : ℕ} (t : Fin m → F) (P : F → Prop),
      (∀ j ∈ Finset.univ.image t, P j) → ∀ a, P (t a) :=
    fun t P h a => h _ (Finset.mem_image_of_mem t (Finset.mem_univ a))
  have hcond : ∀ τ x, (∀ j ∈ S τ, x ∈ C j) → x ∈ N τ := by
    rintro (j | t | t) x hx
    · obtain ⟨y, hy, rfl⟩ := hx j (Finset.mem_singleton_self j)
      exact Set.mem_iInter.mpr fun σ => Set.mem_iInter.mp (hKO _ hy).1.1 σ
    · exact hCA t x (himage t (fun j => x ∈ C j) hx)
    · exact hCZ t x (himage t (fun j => x ∈ C j) hx)
  obtain ⟨G, hGo, hCG, hG⟩ := exists_shrink C hCc S hS N hN hcond
  let U : Opens B := ⟨⋃ j, G j, isOpen_iUnion hGo⟩
  have hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U := by
    intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hCG _ ⟨x, interior_subset hxy, rfl⟩⟩
  refine ⟨U, hU, fun ψ hψ => ?_⟩
  -- the cochain on `U`
  let Pa : PairCover U (⊥ : Opens U) :=
    { cover := ⟨F, fun j => ⟨Subtype.val ⁻¹' G j, (hGo j).preimage continuous_subtype_val⟩,
        fun u => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp u.2
          exact ⟨j, hj⟩⟩
      sub := ∅
      sub_le := fun _ h => h.elim
      sub_covers := fun _ h => h.elim }
  have hA : ∀ (t : Fin (p+1) → F) (u : U), u ∈ HA.cechPatch Pa.cover t →
      Cne t ∧ u.1 ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
        βt (t ∘ σ) u.1 = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t u.1) ∧
        (¬ Function.Injective t → βt t u.1 = 0) := by
    intro t u hu
    have h : u.1 ∈ A t := hG (Sum.inr (Sum.inl t)) u.1 (fun j hj => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
      exact hu a)
    by_cases ht : Cne t
    · simp only [A, if_pos ht] at h
      exact ⟨ht, h⟩
    · simp only [A, if_neg ht] at h
      exact h.elim
  have hαfam : ∀ t : Fin (p+1) → F, IsHomFamily R n r (E := E) (openIncl U)
      (HA.cechPatch Pa.cover t) (fun u => βt t u.1.1) := by
    intro t e _ e' _ u₀ h h'
    have hW : ∀ u : HA.cechPatch Pa.cover t, u.1.1 ∈ Wx (t 0).1 (i ∘ t) :=
      fun u => hD t _ (hA t u.1 u.2).2.1 0 _
    obtain ⟨f, hf⟩ := (β (t 0).1 (i ∘ t)).2 e e' ⟨u₀.1.1, hW u₀⟩ h h'
    let φ : C(HA.cechPatch Pa.cover t, Wx (t 0).1 (i ∘ t)) :=
      ⟨fun u => ⟨u.1.1, hW u⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hf' : ∀ᶠ w in 𝓝 (φ u₀), ∀ (h : w.1 ∈ e.baseSet) (h' : w.1 ∈ e'.baseSet)
        (c : vectorOrientation R r (E w.1)),
        (fibreTransport R n e' w.1 h').hom ((β (t 0).1 (i ∘ t)).1 w c) =
          f ((fibreTransport R r e w.1 h).hom c) := hf
    refine ⟨f, ?_⟩
    filter_upwards [φ.continuous.continuousAt.eventually hf'] with u hu h h' c
    have e1 : βt t u.1.1 = (β (t 0).1 (i ∘ t)).1 (φ u) := by
      simp only [βt, dif_pos (hW u)]
      rfl
    refine Eq.trans ?_ (hu h h' c)
    exact congrArg (fun m => (fibreTransport R n e' u.1.1 h').hom (m c)) e1
  let α : HA.CechCochains (homOrientation R n r (E := E) (openIncl U)) Pa.cover p :=
    fun t => ⟨fun u => βt t u.1.1, hαfam t⟩
  have hα : α ∈ relCocycles (homOrientation R n r (E := E) (openIncl U)) Pa p := by
    refine ⟨⟨⟨fun t ht => ?_, fun σ t => ?_⟩, ?_⟩, fun t ht => (ht 0).elim⟩
    · refine Subtype.ext (funext fun u => ?_)
      exact (hA t u.1 u.2).2.2.2 ht
    · refine Subtype.ext (funext fun u => ?_)
      exact (hA t u.1 u.2).2.2.1 σ
    · show HA.cechD (homOrientation R n r (E := E) (openIncl U)) Pa.cover p α = 0
      funext t
      refine Subtype.ext (funext fun u => ?_)
      have h : u.1.1 ∈ Z t := hG (Sum.inr (Sum.inr t)) u.1.1 (fun j hj => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        exact u.2 a)
      by_cases ht : Cne t
      swap
      · simp only [Z, if_neg ht] at h
        exact h.elim
      simp only [Z, if_pos ht] at h
      show (∑ k : Fin (p+2), ((-1 : ℤ) ^ (k : ℕ)) •
        pull (homOrientation R n r (E := E) (openIncl U)) Pa.cover α t k.succAbove).1 u = 0
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h.2
      rfl
  refine ⟨relClass _ ⊥ p Pa α hα, ?_⟩
  rw [relPull_relClass, toOpenCechH_relClass]
  -- compare with the class of `z`
  let W' := (PairCover.comap (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) Pa).cover
  have hpt : ∀ (j : F) (y : ↥(VFC.zeros s)), y.val ∈ G j →
      ∀ σ : Fin (p+1) → V.ι, y.val ∈ Wx j.1 σ := by
    intro j y hy σ
    have h : y.val ∈ N (Sum.inl j) := hG (Sum.inl j) y.val (fun j' hj' => by
      rw [Finset.mem_singleton.mp hj']
      exact hy)
    exact Set.mem_iInter.mp h σ
  let f : HA.CoverRefinement V W' :=
    { toFun := Sum.elim i (fun a => (a.2 : False).elim)
      le := by
        rintro (j | a)
        swap
        · exact (a.2 : False).elim
        intro y hy
        have hy' : y.val ∈ G j := hy
        have hj : j.1 ∈ HA.cechPatch V (fun _ : Fin (p+1) => i j) :=
          fun _ => hvcl _ (subset_closure (hix j.1))
        obtain ⟨h, _⟩ := hβ j.1 (fun _ => i j) hj y (hpt j y hy' _)
        exact h 0 }
  have hz' := map_cocycle (𝟙 O.openModule.diagram) f hz
  refine Eq.trans ?_ (openClass_refine f z hz hz')
  have hcochain : (PairCover.comapMap (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h)
      Pa).pull ψ p α = HA.cechMap (𝟙 O.openModule.diagram) f p z := by
    funext t
    have ht : ∃ t' : Fin (p+1) → F, t = fun a => Sum.inl (t' a) := by
      have h : ∀ a, ∃ j : F, t a = Sum.inl j := by
        intro a
        rcases t a with j | e
        · exact ⟨j, rfl⟩
        · exact (e.2 : False).elim
      choose t' ht' using h
      exact ⟨t', funext ht'⟩
    obtain ⟨t', rfl⟩ := ht
    refine (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf _).injective
      (Subtype.ext (funext fun y => ?_))
    have hyG : ∀ a, y.1.val ∈ G (t' a) := fun a => y.2 a
    have huU : y.1.val ∈ U := hU y.1
    have hu : (⟨y.1.val, huU⟩ : U) ∈ HA.cechPatch Pa.cover t' := hyG
    have hne := (hA t' _ hu).1
    obtain ⟨hyp, h⟩ := hval t' hne y.1 (hpt (t' 0) y.1 (hyG 0) _)
    have h1 := hψ (HA.cechPatch Pa.cover t') (α t') y.1 hu
    have h2 : HA.openGerm O.openModule
        (preOpen (zerosInto s U hU) (HA.cechPatch Pa.cover t')) y.1 hu
        ((ψ.app (op (HA.cechPatch Pa.cover t'))).hom (α t')) =
        HA.openGerm O.openModule (HA.cechPatch V (i ∘ t')) y.1 hyp (z (i ∘ t')) :=
      (θ y.1).injective (h1.trans h)
    show HA.openGerm O.openModule (HA.cechPatch W' (fun a => Sum.inl (t' a))) y.1 y.2 _ =
      HA.openGerm O.openModule (HA.cechPatch W' (fun a => Sum.inl (t' a))) y.1 y.2 _
    refine (HA.openGerm_res O.openModule _ y.1 y.2 _).trans
      (h2.trans (HA.openGerm_res O.openModule _ y.1 y.2 _).symm)
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact congrArg (incl O.openModule p W') hcochain

end Euler

/-- The data quantified over in Proposition 5.3.4 exist. -/
theorem proved :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι),
      ∀ [MetrizableSpace B], VirtualEulerDataStatement R s A := by
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A _ O θ hθ p _
  refine ⟨fun U hU => ⟨exists_comparisonHom R s O θ hθ U hU, fun τ α hp' => ?_⟩, ?_, ?_⟩
  · exact exists_isCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp'
      (fun _ _ _ _ _ => rfl) α (eulerOn R s τ U hU)
  · obtain ⟨Φ, hΦ, _⟩ := (ImplicitAtlas.Full.XP.cech_alpha_comparison R
      ↥(VFC.zeros s)).2 O.openModule O.sheaf p
    exact ⟨Φ, hΦ.1⟩
  · intro Φ hΦ a
    obtain ⟨Φ₀, ⟨hΦ₀, hbij⟩, _⟩ := (ImplicitAtlas.Full.XP.cech_alpha_comparison R
      ↥(VFC.zeros s)).2 O.openModule O.sheaf p
    have heq : Φ = Φ₀ := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨V, z, hz, rfl⟩ := exists_openClass y
      obtain ⟨m, C, g, hg⟩ := ImplicitAtlas.Full.XP.CechAlpha.exists_data V
      have hc := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R)
        (X := ↥(VFC.zeros s)) O.openModule V p z hz C g hg
      rw [hΦ V z hz C g hg hc, hΦ₀ V z hz C g hg hc]
    obtain ⟨y, hy⟩ := hbij.2 (HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (VA.vanishingIncl O A.toGA.boundary))) (p : ℤ) a)
    obtain ⟨V, z, hz, rfl⟩ := exists_openClass y
    obtain ⟨W, ⟨f⟩, hW⟩ := exists_finite V
    have hz' := map_cocycle (𝟙 O.openModule.diagram) f hz
    obtain ⟨U, hU, h⟩ := exists_extension R s O θ hθ p W _ hz'
    refine ⟨U, hU, fun ψ hψ => ?_⟩
    obtain ⟨α, hα⟩ := h ψ hψ
    refine ⟨α, ?_⟩
    unfold IsRestriction
    rw [heq, hα, openClass_refine f z hz]
    exact hy.symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data

end
