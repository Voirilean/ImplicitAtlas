import ImplicitAtlas.Impl.Full.GW.OrbitChart.LocalAction
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separated

/-!
# Invariant orbit neighborhood on a versal curve patch

Using germ uniqueness (`localIso_eventuallyEq`), `T2Space P.B`, and `Separation.isom_closed`,
we construct an open `AuxAut (P.obj b₀)`-invariant neighborhood `U ∋ b₀` inside a single
coordinate chart of `P.B` on which the chosen local steps form a genuine group action,
agree with the stabilizer `Stab_{P.G}(b₀)`, separate non-stabilizer `P.G`-translates, and
separate auxiliary permutations not realised on the central fibre.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.OrbitChart

variable {g n r : ℕ}

/-- A `Γ`-invariant open neighborhood `U ∋ b₀` inside a single coordinate chart of `P.B`
on which the chosen local steps form a genuine `AuxAut (P.obj b₀)`-action with full faithfulness. -/
structure OrbitData (P : CurvePatch g (n + r)) (b₀ : P.B) where
  loc : ∀ γ : AuxAut (P.obj b₀), LocalStep P b₀ γ
  U : Set P.B
  isOpen_U : IsOpen U
  mem_U : b₀ ∈ U
  sub_chart : U ⊆ (chartAt (BaseModel g (n + r)) b₀).source
  sub_source : ∀ γ, U ⊆ (loc γ).f.source
  mapsTo_base : ∀ γ, Set.MapsTo (loc γ).f U U
  one_base : ∀ b ∈ U, (loc 1).f b = b
  one_total : ∀ z ∈ P.F.proj ⁻¹' U, (loc 1).u z = z
  mul_base : ∀ γ₁ γ₂, ∀ b ∈ U, (loc γ₁).f ((loc γ₂).f b) = (loc (γ₁ * γ₂)).f b
  mul_total : ∀ γ₁ γ₂, ∀ z ∈ P.F.proj ⁻¹' U, (loc γ₁).u ((loc γ₂).u z) = (loc (γ₁ * γ₂)).u z
  group_agree : ∀ (g : P.G), g • b₀ = b₀ →
    ∃ γ : AuxAut (P.obj b₀), γ.perm = 1 ∧
      (∀ b ∈ U, (loc γ).f b = g • b) ∧ (∀ z ∈ P.F.proj ⁻¹' U, (loc γ).u z = g • z)
  group_disjoint : ∀ g : P.G, g • b₀ ≠ b₀ → ∀ b ∈ U, g • b ∉ U
  perm_sep : ∀ σ : Equiv.Perm (Fin r), P.base b₀ ≠ (reindexPatch P σ).base b₀ →
    ∀ a ∈ U, ∀ b ∈ U, P.base a ≠ (reindexPatch P σ).base b

/-- Compose two `AuxiliaryIso`s along `reindex`. -/
private def compAuxIso {A B C : StableMarked g (n + r)} {σ₁ σ₂ : Equiv.Perm (Fin r)}
    (i₂ : AuxiliaryIso (n := n) A B σ₂) (i₁ : AuxiliaryIso (n := n) B C σ₁) :
    AuxiliaryIso (n := n) A C (σ₂ * σ₁) where
  lift := i₂.lift.trans i₁.lift
  hom := i₂.hom.trans i₁.hom
  hom_ν a := by
    change i₁.hom (i₂.hom (A.val.curve.ν a)) = C.val.curve.ν (i₁.lift (i₂.lift a))
    rw [i₂.hom_ν]
    exact i₁.hom_ν (i₂.lift a)
  hom_mark j := by
    show i₁.hom (i₂.hom (A.val.mark j)) = C.val.mark (auxIndex n (σ₂ * σ₁) j)
    rw [i₂.hom_mark j]
    show i₁.hom (B.val.mark (auxIndex n σ₂ j)) = _
    rw [i₁.hom_mark (auxIndex n σ₂ j)]
    show C.val.mark (auxIndex n σ₁ (auxIndex n σ₂ j)) = C.val.mark (auxIndex n (σ₂ * σ₁) j)
    rw [auxIndex_mul]
    rfl

/-- Convert an ordered `MarkedCurve.Iso` into an `AuxiliaryIso` with permutation `1`. -/
def orderedToAuxIso {A B : StableMarked g (n + r)}
    (e : MarkedCurve.Iso A.val B.val) : AuxiliaryIso (n := n) A B 1 where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := by
    show e.hom (A.val.mark i) = B.val.mark (auxIndex n (1 : Equiv.Perm (Fin r)) i)
    rw [auxIndex_one]
    exact e.hom_mark i

private def isoCastRight {P : CurvePatch g (n + r)} {b₀ b₁ b₂ : P.B} (h : b₁ = b₂)
    (e : MarkedCurve.Iso (P.obj b₀).val (P.obj b₁).val) :
    MarkedCurve.Iso (P.obj b₀).val (P.obj b₂).val :=
  h ▸ e

private lemma realise_isoCastRight {P : CurvePatch g (n + r)} {b₀ b₁ b₂ : P.B} (h : b₁ = b₂)
    (e : MarkedCurve.Iso (P.obj b₀).val (P.obj b₁).val) (x : (P.obj b₀).val.curve.C) :
    (P.realise b₂ ((isoCastRight h e).hom x)).val = (P.realise b₁ (e.hom x)).val := by
  subst h
  rfl

/-- Existence of `OrbitData P b₀` for any versal patch `P` in the stable range. -/
theorem exists_orbitData (hg : stableRange g (n + r)) (P : CurvePatch g (n + r))
    (hP : VersalPatch P) (b₀ : P.B) : Nonempty (OrbitData P b₀) := by
  letI : T2Space P.B := P.geom.base_hausdorff
  letI : Fintype P.G := Fintype.ofFinite P.G
  letI : Fintype (AuxAut (P.obj b₀)) := Fintype.ofFinite (AuxAut (P.obj b₀))
  let loc : ∀ γ : AuxAut (P.obj b₀), LocalStep P b₀ γ := chooseLocalStep P hP b₀
  -- 1. Germ equality for γ = 1 vs identity.
  have h1 : ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ (loc 1).f.source ∧
      (∀ b ∈ V, (loc 1).f b = b) ∧ (∀ z ∈ P.F.proj ⁻¹' V, (loc 1).u z = z) := by
    refine localIso_eventuallyEq P 1 b₀ (loc 1).f.open_source (loc 1).mem_source
      (loc 1).map_base rfl ?_ continuous_id.continuousOn (loc 1).fibre_iso ?_ (loc 1).central
    · rw [← (loc 1).u_source]; exact (loc 1).u.continuousOn
    · intro a _
      exact ⟨orderedToAuxIso (MarkedCurve.Iso.refl (P.obj a).val), fun _ => rfl⟩
  -- 2. Germ equality for (loc γ₁) ∘ (loc γ₂) vs (loc (γ₁ * γ₂)).
  have hmul : ∀ γ₁ γ₂ : AuxAut (P.obj b₀),
      ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧
        V ⊆ ((loc γ₂).f.source ∩ (loc γ₂).f ⁻¹' (loc γ₁).f.source) ∩ (loc (γ₁ * γ₂)).f.source ∧
        (∀ b ∈ V, (loc γ₁).f ((loc γ₂).f b) = (loc (γ₁ * γ₂)).f b) ∧
        (∀ z ∈ P.F.proj ⁻¹' V, (loc γ₁).u ((loc γ₂).u z) = (loc (γ₁ * γ₂)).u z) := by
    intro γ₁ γ₂
    let S := ((loc γ₂).f.source ∩ (loc γ₂).f ⁻¹' (loc γ₁).f.source) ∩ (loc (γ₁ * γ₂)).f.source
    have hS : IsOpen S :=
      ((loc γ₂).f.continuousOn.isOpen_inter_preimage (loc γ₂).f.open_source
        (loc γ₁).f.open_source).inter (loc (γ₁ * γ₂)).f.open_source
    have hb₀S : b₀ ∈ S :=
      ⟨⟨(loc γ₂).mem_source, by rw [Set.mem_preimage, (loc γ₂).map_base]; exact (loc γ₁).mem_source⟩,
        (loc (γ₁ * γ₂)).mem_source⟩
    have hu_comp : ContinuousOn ((loc γ₁).u ∘ (loc γ₂).u) (P.F.proj ⁻¹' S) := by
      refine (loc γ₁).u.continuousOn.comp ((loc γ₂).u.continuousOn.mono ?_) ?_
      · intro z hz
        rw [(loc γ₂).u_source]
        exact hz.1.1
      · intro z hz
        have hz2 : z ∈ (loc γ₂).u.source := by rw [(loc γ₂).u_source]; exact hz.1.1
        rw [(loc γ₁).u_source, Set.mem_preimage, (loc γ₂).proj_u hz2]
        exact hz.1.2
    have hu_prod : ContinuousOn (loc (γ₁ * γ₂)).u (P.F.proj ⁻¹' S) := by
      refine (loc (γ₁ * γ₂)).u.continuousOn.mono fun z hz => ?_
      rw [(loc (γ₁ * γ₂)).u_source]
      exact hz.2
    refine localIso_eventuallyEq P (γ₁ * γ₂).perm b₀ hS hb₀S
      (by simp [(loc γ₂).map_base, (loc γ₁).map_base]) (loc (γ₁ * γ₂)).map_base
      hu_comp hu_prod ?_ (fun a ha => (loc (γ₁ * γ₂)).fibre_iso a ha.2) ?_
    · intro a ha
      obtain ⟨i₂, hi₂⟩ := (loc γ₂).fibre_iso a ha.1.1
      obtain ⟨i₁, hi₁⟩ := (loc γ₁).fibre_iso ((loc γ₂).f a) ha.1.2
      refine ⟨compAuxIso i₂ i₁, fun x => ?_⟩
      change (loc γ₁).u ((loc γ₂).u (P.realise a x).val) = _
      rw [hi₂ x, hi₁ (i₂.hom x)]
      rfl
    · intro x
      change (loc γ₁).u ((loc γ₂).u (P.realise b₀ x).val) = _
      rw [(loc γ₂).central x, (loc γ₁).central (γ₂.hom x), (loc (γ₁ * γ₂)).central x]
      rfl
  -- 3. Germ equality for stabilizer elements g ∈ P.G with g • b₀ = b₀.
  have hstab : ∀ (g : P.G) (hg : g • b₀ = b₀),
      ∃ (γ : AuxAut (P.obj b₀)) (V : Set P.B),
        γ.perm = 1 ∧ IsOpen V ∧ b₀ ∈ V ∧
        (∀ b ∈ V, (loc γ).f b = g • b) ∧ (∀ z ∈ P.F.proj ⁻¹' V, (loc γ).u z = g • z) := by
    intro g hg
    let e0 : MarkedCurve.Iso (P.obj b₀).val (P.obj b₀).val := isoCastRight hg (P.lift g b₀)
    let γ : AuxAut (P.obj b₀) := AuxAut.ofIso 1 (orderedToAuxIso e0)
    have hcentral_g : ∀ x, (loc γ).u (P.realise b₀ x).val = g • (P.realise b₀ x).val := by
      intro x
      rw [(loc γ).central x, P.transport g b₀ x]
      exact realise_isoCastRight hg (P.lift g b₀) x
    have hV := localIso_eventuallyEq P 1 b₀ (loc γ).f.open_source (loc γ).mem_source
      (loc γ).map_base hg (by rw [← (loc γ).u_source]; exact (loc γ).u.continuousOn)
      (P.actT g).continuous.continuousOn (loc γ).fibre_iso
      (fun a _ => ⟨orderedToAuxIso (P.lift g a), fun x => P.transport g a x⟩) hcentral_g
    obtain ⟨V, hVopen, hb₀V, -, hfb, huz⟩ := hV
    exact ⟨γ, V, rfl, hVopen, hb₀V, hfb, huz⟩
  -- 4. Separation for non-stabilizer elements g ∈ P.G with g • b₀ ≠ b₀.
  have hdisj : ∀ (g : P.G), g • b₀ ≠ b₀ →
      ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧ ∀ b ∈ V, g • b ∉ V := by
    intro g hg
    obtain ⟨W₁, W₂, hW₁, hW₂, hmem₁, hmem₂, hd⟩ := t2_separation hg.symm
    let V := W₁ ∩ (fun b : P.B => g • b) ⁻¹' W₂
    refine ⟨V, hW₁.inter (hW₂.preimage (P.actB g).continuous), ⟨hmem₁, hmem₂⟩, fun b hb hgb => ?_⟩
    exact Set.disjoint_left.mp hd hgb.1 hb.2
  -- 5. Separation for auxiliary permutations not realised at b₀.
  have hperm : ∀ (σ : Equiv.Perm (Fin r)), P.base b₀ ≠ (reindexPatch P σ).base b₀ →
      ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V, P.base a ≠ (reindexPatch P σ).base b := by
    intro σ hσ
    have hclosed := Separation.isom_closed hg P (reindexPatch P σ) hP.1
      (holomorphic_reindexPatch P hP.1 σ)
    have hopen : IsOpen ({x : P.B × P.B | P.base x.1 = (reindexPatch P σ).base x.2}ᶜ) :=
      hclosed.isOpen_compl
    have hmem : (b₀, b₀) ∈ ({x : P.B × P.B | P.base x.1 = (reindexPatch P σ).base x.2}ᶜ) := hσ
    obtain ⟨W₁, W₂, hW₁, hW₂, hb₁, hb₂, hsub⟩ := isOpen_prod_iff.mp hopen b₀ b₀ hmem
    refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hb₁, hb₂⟩, fun a ha b hb =>
      hsub (show (a, b) ∈ W₁ ×ˢ W₂ from ⟨ha.1, hb.2⟩)⟩
  -- 6. Build the 7 open neighborhoods cleanly and intersect them into U₀.
  obtain ⟨V1, hV1_open, hbV1, -, hV1_b, hV1_z⟩ := h1
  let U1 : Set P.B := (chartAt (BaseModel g (n + r)) b₀).source
  have hU1_open : IsOpen U1 := (chartAt (BaseModel g (n + r)) b₀).open_source
  have hbU1 : b₀ ∈ U1 := mem_chart_source _ b₀
  let U2 : Set P.B := ⋂ γ : AuxAut (P.obj b₀), (loc γ).f.source
  have hU2_open : IsOpen U2 := isOpen_iInter_of_finite fun γ => (loc γ).f.open_source
  have hbU2 : b₀ ∈ U2 := Set.mem_iInter.mpr fun γ => (loc γ).mem_source
  let U3 : Set P.B := ⋂ p : AuxAut (P.obj b₀) × AuxAut (P.obj b₀), (hmul p.1 p.2).choose
  have hU3_open : IsOpen U3 := isOpen_iInter_of_finite fun p => (hmul p.1 p.2).choose_spec.1
  have hbU3 : b₀ ∈ U3 := Set.mem_iInter.mpr fun p => (hmul p.1 p.2).choose_spec.2.1
  let U4 : Set P.B := ⋂ g : {g : P.G // g • b₀ = b₀}, (hstab g.1 g.2).choose_spec.choose
  have hU4_open : IsOpen U4 :=
    isOpen_iInter_of_finite fun g => (hstab g.1 g.2).choose_spec.choose_spec.2.1
  have hbU4 : b₀ ∈ U4 :=
    Set.mem_iInter.mpr fun g => (hstab g.1 g.2).choose_spec.choose_spec.2.2.1
  let U5 : Set P.B := ⋂ g : {g : P.G // g • b₀ ≠ b₀}, (hdisj g.1 g.2).choose
  have hU5_open : IsOpen U5 := isOpen_iInter_of_finite fun g => (hdisj g.1 g.2).choose_spec.1
  have hbU5 : b₀ ∈ U5 := Set.mem_iInter.mpr fun g => (hdisj g.1 g.2).choose_spec.2.1
  let U6 : Set P.B :=
    ⋂ σ : {σ : Equiv.Perm (Fin r) // P.base b₀ ≠ (reindexPatch P σ).base b₀},
      (hperm σ.1 σ.2).choose
  have hU6_open : IsOpen U6 := isOpen_iInter_of_finite fun σ => (hperm σ.1 σ.2).choose_spec.1
  have hbU6 : b₀ ∈ U6 := Set.mem_iInter.mpr fun σ => (hperm σ.1 σ.2).choose_spec.2.1
  let U₀ : Set P.B := U1 ∩ U2 ∩ V1 ∩ U3 ∩ U4 ∩ U5 ∩ U6
  have hU₀_open : IsOpen U₀ :=
    (((((hU1_open.inter hU2_open).inter hV1_open).inter hU3_open).inter hU4_open).inter
      hU5_open).inter hU6_open
  have hb₀U₀ : b₀ ∈ U₀ := ⟨⟨⟨⟨⟨⟨hbU1, hbU2⟩, hbV1⟩, hbU3⟩, hbU4⟩, hbU5⟩, hbU6⟩
  -- 7. Shrink to a strictly Γ-invariant open subset U ⊆ U₀.
  let U : Set P.B := U₀ ∩ ⋂ γ : AuxAut (P.obj b₀), ((loc γ).f.source ∩ (loc γ).f ⁻¹' U₀)
  have hU_open : IsOpen U :=
    hU₀_open.inter (isOpen_iInter_of_finite fun γ =>
      (loc γ).f.continuousOn.isOpen_inter_preimage (loc γ).f.open_source hU₀_open)
  have hb₀U : b₀ ∈ U :=
    ⟨hb₀U₀, Set.mem_iInter.mpr fun γ =>
      ⟨(loc γ).mem_source, by rw [Set.mem_preimage, (loc γ).map_base]; exact hb₀U₀⟩⟩
  have hU_sub : U ⊆ U₀ := Set.inter_subset_left
  have hU_mul : ∀ γ₁ γ₂, ∀ b ∈ U₀, (loc γ₁).f ((loc γ₂).f b) = (loc (γ₁ * γ₂)).f b := by
    intro γ₁ γ₂ b hb
    exact (hmul γ₁ γ₂).choose_spec.2.2.2.1 b (Set.mem_iInter.mp hb.1.1.1.2 (γ₁, γ₂))
  refine ⟨{
    loc := loc
    U := U
    isOpen_U := hU_open
    mem_U := hb₀U
    sub_chart := fun b hb => (hU_sub hb).1.1.1.1.1.1
    sub_source := fun γ b hb => Set.mem_iInter.mp (hU_sub hb).1.1.1.1.1.2 γ
    mapsTo_base := fun γ b hb => by
      have hγb : (loc γ).f b ∈ U₀ := (Set.mem_iInter.mp hb.2 γ).2
      refine ⟨hγb, Set.mem_iInter.mpr fun δ => ?_⟩
      refine ⟨Set.mem_iInter.mp hγb.1.1.1.1.1.2 δ, ?_⟩
      rw [Set.mem_preimage, hU_mul δ γ b (hU_sub hb)]
      exact (Set.mem_iInter.mp hb.2 (δ * γ)).2
    one_base := fun b hb => hV1_b b (hU_sub hb).1.1.1.1.2
    one_total := fun z hz => hV1_z z (hU_sub hz).1.1.1.1.2
    mul_base := fun γ₁ γ₂ b hb => hU_mul γ₁ γ₂ b (hU_sub hb)
    mul_total := fun γ₁ γ₂ z hz =>
      (hmul γ₁ γ₂).choose_spec.2.2.2.2 z (Set.mem_iInter.mp (hU_sub hz).1.1.1.2 (γ₁, γ₂))
    group_agree := fun g hg => by
      refine ⟨(hstab g hg).choose, (hstab g hg).choose_spec.choose_spec.1, ?_, ?_⟩
      · intro b hb
        exact (hstab g hg).choose_spec.choose_spec.2.2.2.1 b
          (Set.mem_iInter.mp (hU_sub hb).1.1.2 ⟨g, hg⟩)
      · intro z hz
        exact (hstab g hg).choose_spec.choose_spec.2.2.2.2 z
          (Set.mem_iInter.mp (hU_sub hz).1.1.2 ⟨g, hg⟩)
    group_disjoint := fun g hg b hb hgb =>
      (hdisj g hg).choose_spec.2.2 b
        (Set.mem_iInter.mp (hU_sub hb).1.2 ⟨g, hg⟩)
        (Set.mem_iInter.mp (hU_sub hgb).1.2 ⟨g, hg⟩)
    perm_sep := fun σ hσ a ha b hb =>
      (hperm σ hσ).choose_spec.2.2 a
        (Set.mem_iInter.mp (hU_sub ha).2 ⟨σ, hσ⟩)
        b (Set.mem_iInter.mp (hU_sub hb).2 ⟨σ, hσ⟩) }⟩

end ImplicitAtlas.Impl.Full.GW.OrbitChart
