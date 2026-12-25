import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZQuasiIso.Base

/-!
Pardon, Appendix A.7, footnote 46: the Eilenberg–Zilber arrow
`hocolim F ⊗ hocolim G ⟶ hocolim (F ⊗ G)` is a quasi-isomorphism, for all homotopy diagrams over
finite posets and every commutative coefficient ring.

The total complex is restricted to convex families of chains.  The claim is reduced along split
short exact sequences: first to the chains with fixed endpoints (where the diagram is constant),
then to all chains inside a finite subposet, and finally to a point, using an acyclicity criterion
for families of chains which are stable under toggling a vertex.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.XP.EZQ

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration ImplicitAtlas.Full.XP.EZ
open scoped Classical DirectSum TensorProduct

variable {R : Type} [CommRing R]

/-! ## Chains and their vertex sets -/

section Chains

variable {S : Type} [PartialOrder S] [Fintype S]

def verts {p : ℕ} (σ : BarFlag S p) : Finset S := Finset.univ.image σ

theorem mem_verts {p : ℕ} (σ : BarFlag S p) (x : S) : x ∈ verts σ ↔ ∃ k, σ k = x := by
  simp [verts]

theorem verts_face {p : ℕ} (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) :
    verts (flagFace σ i) = (verts σ).erase (σ i) := by
  ext x
  rw [Finset.mem_erase, mem_verts, mem_verts]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne i k (σ.injective h), i.succAbove k, rfl⟩
  · rintro ⟨hx, k, rfl⟩
    have hk : k ≠ i := fun h => hx (h ▸ rfl)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
    exact ⟨j, congrArg σ hj⟩

theorem card_verts {p : ℕ} (σ : BarFlag S p) : (verts σ).card = p + 1 := by
  rw [verts, Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]

theorem flag_eq_of_verts {p : ℕ} (σ τ : BarFlag S p) (h : verts σ = verts τ) : σ = τ := by
  have key : ∀ n (k : Fin (p + 1)), k.val = n → σ k = τ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      obtain ⟨m, hm⟩ := (mem_verts τ (σ k)).1 (h ▸ (mem_verts σ _).2 ⟨k, rfl⟩)
      obtain ⟨l, hl⟩ := (mem_verts σ (τ k)).1 (h.symm ▸ (mem_verts τ _).2 ⟨k, rfl⟩)
      have hkm : k ≤ m := by
        by_contra hc
        have hc' : m < k := lt_of_not_ge hc
        have e := ih m.val (hk ▸ hc') m rfl
        exact hc'.ne (σ.injective (e.trans hm))
      have hkl : k ≤ l := by
        by_contra hc
        have hc' : l < k := lt_of_not_ge hc
        have e := ih l.val (hk ▸ hc') l rfl
        exact hc'.ne (τ.injective (e.symm.trans hl))
      exact le_antisymm (hl ▸ σ.monotone hkl) (hm ▸ τ.monotone hkm)
  exact DFunLike.ext _ _ fun k => key k.val k rfl

/-- A nonempty totally ordered set of vertices. -/
def Chn (s : Finset S) : Prop := s.Nonempty ∧ IsChain (· ≤ ·) (s : Set S)

theorem chn_verts {p : ℕ} (σ : BarFlag S p) : Chn (verts σ) := by
  refine ⟨⟨σ 0, (mem_verts σ _).2 ⟨0, rfl⟩⟩, fun x hx y hy _ => ?_⟩
  obtain ⟨i, rfl⟩ := (mem_verts σ x).1 hx
  obtain ⟨j, rfl⟩ := (mem_verts σ y).1 hy
  rcases le_total i j with h | h
  · exact Or.inl (σ.monotone h)
  · exact Or.inr (σ.monotone h)

theorem Chn.mono {s t : Finset S} (h : Chn t) (hs : s.Nonempty) (hst : s ⊆ t) : Chn s :=
  ⟨hs, h.2.mono (Finset.coe_subset.2 hst)⟩

theorem exists_flag {s : Finset S} (h : Chn s) :
    ∃ (p : ℕ) (σ : BarFlag S p), verts σ = s := by
  letI : LinearOrder s :=
    { (inferInstance : PartialOrder s) with
      le_total := fun a b => h.2.total a.2 b.2
      decidableLE := Classical.decRel _ }
  have hc : s.card = s.card - 1 + 1 := by
    have := Finset.card_pos.2 h.1
    omega
  have hu : (Finset.univ : Finset s).card = s.card - 1 + 1 := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact hc
  let e := (Finset.univ : Finset s).orderEmbOfFin hu
  refine ⟨s.card - 1, e.trans (OrderEmbedding.subtype _), ?_⟩
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · obtain ⟨k, rfl⟩ := (mem_verts _ x).1 hx
    exact (e k).2
  · rw [card_verts]
    exact hc.le

theorem Chn.ends {s : Finset S} (h : Chn s) :
    ∃ lo ∈ s, ∃ hi ∈ s, ∀ x ∈ s, lo ≤ x ∧ x ≤ hi := by
  obtain ⟨p, σ, rfl⟩ := exists_flag h
  refine ⟨σ 0, (mem_verts σ _).2 ⟨0, rfl⟩, σ (Fin.last p), (mem_verts σ _).2 ⟨_, rfl⟩,
    fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := (mem_verts σ x).1 hx
  exact ⟨σ.monotone (Fin.zero_le _), σ.monotone (Fin.le_last _)⟩

/-- A family of chains closed under taking intermediate chains. -/
def Cvx (Y : Finset S → Prop) : Prop :=
  ∀ s t u : Finset S, s ⊆ t → t ⊆ u → Y s → Y u → Y t

/-- `Y` is the disjoint union of the family `Y₁`, closed under faces in `Y`, and `Y₂`. -/
structure Dec (Y₁ Y₂ Y : Finset S → Prop) : Prop where
  iff : ∀ s, Y s ↔ Y₁ s ∨ Y₂ s
  disj : ∀ s, Y₁ s → Y₂ s → False
  down : ∀ s t, t ⊆ s → Y₁ s → Y t → Y₁ t

end Chains

/-! ## The total complex restricted to a family of chains -/

section Restrict

variable {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S)

def gen (p : ℕ) (q : ℤ) (σ : BarFlag S p) :
    (flagValue F σ).X (q + (p : ℤ)) →ₗ[R] flagSum F q :=
  (flagSumIn F p q).comp (flagIn F p (q + (p : ℤ)) σ)

theorem sum_ext {q : ℤ} {W : Type} [AddCommGroup W] [Module R W] {f g : flagSum F q →ₗ[R] W}
    (h : ∀ (p : ℕ) (σ : BarFlag S p) (v : (flagValue F σ).X (q + (p : ℤ))),
      f (gen F p q σ v) = g (gen F p q σ v)) : f = g :=
  DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ => LinearMap.ext fun v =>
    h p σ v

def proj (Y : Finset S → Prop) (q : ℤ) : flagSum F q →ₗ[R] flagSum F q :=
  DirectSum.toModule R ℕ (flagSum F q) fun p =>
    DirectSum.toModule R (BarFlag S p) (flagSum F q) fun σ =>
      if Y (verts σ) then gen F p q σ else 0

theorem proj_gen (Y : Finset S → Prop) (p : ℕ) (q : ℤ) (σ : BarFlag S p)
    (v : (flagValue F σ).X (q + (p : ℤ))) :
    proj F Y q (gen F p q σ v) = if Y (verts σ) then gen F p q σ v else 0 := by
  change proj F Y q (DirectSum.lof R ℕ (fun r => flagColumn F r (q + (r : ℤ))) p
    (DirectSum.lof R (BarFlag S p) (fun τ => ↥((flagValue F τ).X (q + (p : ℤ)))) σ v)) = _
  unfold proj
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  split_ifs <;> rfl

theorem proj_false (q : ℤ) (x : flagSum F q) : proj F (fun _ => False) q x = 0 := by
  have key : proj F (fun _ => False) q = 0 :=
    sum_ext F fun p σ v => by rw [proj_gen, if_neg not_false, LinearMap.zero_apply]
  exact LinearMap.congr_fun key x

theorem proj_eq_zero {Y : Finset S → Prop} (h : ∀ p (σ : BarFlag S p), ¬ Y (verts σ)) (q : ℤ)
    (x : flagSum F q) : proj F Y q x = 0 := by
  have key : proj F Y q = 0 :=
    sum_ext F fun p σ v => by rw [proj_gen, if_neg (h p σ), LinearMap.zero_apply]
  exact LinearMap.congr_fun key x

theorem proj_true {Y : Finset S → Prop} (h : ∀ p (σ : BarFlag S p), Y (verts σ)) (q : ℤ)
    (x : flagSum F q) : proj F Y q x = x := by
  have key : proj F Y q = LinearMap.id :=
    sum_ext F fun p σ v => by rw [proj_gen, if_pos (h p σ), LinearMap.id_apply]
  exact LinearMap.congr_fun key x

theorem proj_proj (Y Y' : Finset S → Prop) (q : ℤ) (x : flagSum F q) :
    proj F Y q (proj F Y' q x) = proj F (fun s => Y s ∧ Y' s) q x := by
  have key : (proj F Y q).comp (proj F Y' q) = proj F (fun s => Y s ∧ Y' s) q :=
    sum_ext F fun p σ v => by
      rw [LinearMap.comp_apply, proj_gen, proj_gen]
      by_cases h' : Y' (verts σ)
      · rw [if_pos h', proj_gen]
        by_cases hy : Y (verts σ)
        · rw [if_pos hy, if_pos (show Y (verts σ) ∧ Y' (verts σ) from ⟨hy, h'⟩)]
        · rw [if_neg hy, if_neg (show ¬ (Y (verts σ) ∧ Y' (verts σ)) from fun h => hy h.1)]
      · rw [if_neg h', map_zero,
          if_neg (show ¬ (Y (verts σ) ∧ Y' (verts σ)) from fun h => h' h.2)]
  exact LinearMap.congr_fun key x

theorem proj_sub {Y Y' : Finset S → Prop} (h : ∀ s, Y' s → Y s) (q : ℤ) (x : flagSum F q) :
    proj F Y q (proj F Y' q x) = proj F Y' q x := by
  rw [proj_proj]
  have e : (fun s => Y s ∧ Y' s) = Y' :=
    funext fun s => propext ⟨fun a => a.2, fun a => ⟨h s a, a⟩⟩
  rw [e]

theorem proj_sub' {Y Y' : Finset S → Prop} (h : ∀ s, Y' s → Y s) (q : ℤ) (x : flagSum F q) :
    proj F Y' q (proj F Y q x) = proj F Y' q x := by
  rw [proj_proj]
  have e : (fun s => Y' s ∧ Y s) = Y' :=
    funext fun s => propext ⟨fun a => a.1, fun a => ⟨a, h s a⟩⟩
  rw [e]

theorem proj_idem (Y : Finset S → Prop) (q : ℤ) (x : flagSum F q) :
    proj F Y q (proj F Y q x) = proj F Y q x := proj_sub F (fun _ h => h) q x

theorem proj_dec {Y₁ Y₂ Y : Finset S → Prop} (d : Dec Y₁ Y₂ Y) (q : ℤ) (x : flagSum F q) :
    proj F Y₁ q x + proj F Y₂ q x = proj F Y q x := by
  have key : proj F Y₁ q + proj F Y₂ q = proj F Y q :=
    sum_ext F fun p σ v => by
      rw [LinearMap.add_apply, proj_gen, proj_gen, proj_gen]
      by_cases h1 : Y₁ (verts σ)
      · rw [if_pos h1, if_neg (fun h2 => d.disj _ h1 h2), add_zero,
          if_pos ((d.iff _).2 (Or.inl h1))]
      · by_cases h2 : Y₂ (verts σ)
        · rw [if_neg h1, if_pos h2, zero_add, if_pos ((d.iff _).2 (Or.inr h2))]
        · rw [if_neg h1, if_neg h2, add_zero, if_neg (fun h => ((d.iff _).1 h).elim h1 h2)]
  exact LinearMap.congr_fun key x

theorem proj_add_not (Y : Finset S → Prop) (q : ℤ) (x : flagSum F q) :
    proj F Y q x + proj F (fun s => ¬ Y s) q x = x := by
  have key : proj F Y q + proj F (fun s => ¬ Y s) q = LinearMap.id :=
    sum_ext F fun p σ v => by
      rw [LinearMap.add_apply, proj_gen, proj_gen, LinearMap.id_apply]
      by_cases h : Y (verts σ)
      · rw [if_pos h, if_neg (not_not_intro h), add_zero]
      · rw [if_neg h, if_pos h, zero_add]
  exact LinearMap.congr_fun key x

/-- Every term of the differential of a generator lives on a face of the chain. -/
theorem D_vanish {W : Type} [AddCommGroup W] [Module R W] {q : ℤ}
    (L : flagSum F (q + 1) →ₗ[R] W) (p : ℕ) (σ : BarFlag S p)
    (v : (flagValue F σ).X (q + (p : ℤ)))
    (hL : ∀ (m : ℕ) (τ : BarFlag S m) (w : (flagValue F τ).X (q + 1 + (m : ℤ))),
      verts τ ⊆ verts σ → L (gen F m (q + 1) τ w) = 0) :
    L (flagD F q (gen F p q σ v)) = 0 := by
  change L (flagD F q (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ v))) = 0
  rw [D_gen F q p σ v, map_add, map_smul]
  have h2 : L (flagSumIn F p (q + 1) (flagIn F p (q + 1 + (p : ℤ)) σ
      ((flagValue F σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ)) v))) = 0 :=
    hL p σ _ (Finset.Subset.refl _)
  rw [h2, smul_zero, add_zero]
  cases p with
  | zero => simp only [dHor, map_zero]
  | succ p =>
    simp only [dHor, map_sum, map_smul]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h3 : ∀ w, L (gen F p (q + 1) (flagFace σ a) w) = 0 := fun w =>
      hL p _ w (by rw [verts_face]; exact Finset.erase_subset _ _)
    exact (congrArg (fun z => ((-1 : R) ^ a.val) • z) (h3 _)).trans (smul_zero _)

theorem proj_D_congr {Z Z' : Finset S → Prop} {q : ℤ} (p : ℕ) (σ : BarFlag S p)
    (v : (flagValue F σ).X (q + (p : ℤ))) (h : ∀ t, t ⊆ verts σ → (Z t ↔ Z' t)) :
    proj F Z (q + 1) (flagD F q (gen F p q σ v)) =
      proj F Z' (q + 1) (flagD F q (gen F p q σ v)) := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply]
  refine D_vanish F (proj F Z (q + 1) - proj F Z' (q + 1)) p σ v fun m τ w hτ => ?_
  rw [LinearMap.sub_apply, proj_gen, proj_gen, sub_eq_zero]
  exact if_congr (h _ hτ) rfl rfl

theorem dd_zero {Y : Finset S → Prop} (hY : Cvx Y) (q : ℤ) (x : flagSum F q) :
    proj F Y (q + 1 + 1) (flagD F (q + 1) (proj F Y (q + 1) (flagD F q (proj F Y q x)))) = 0 := by
  have key : (proj F Y (q + 1 + 1)).comp ((flagD F (q + 1)).comp ((proj F Y (q + 1)).comp
      ((flagD F q).comp (proj F Y q)))) = 0 := by
    refine sum_ext F fun p σ v => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [proj_gen]
    split_ifs with hσ
    swap
    · simp only [map_zero]
    have hnot : ((proj F Y (q + 1 + 1)).comp ((flagD F (q + 1)).comp
        (proj F (fun s => ¬ Y s) (q + 1)))) (flagD F q (gen F p q σ v)) = 0 := by
      refine D_vanish F _ p σ v fun m τ w hτ => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, proj_gen]
      by_cases h : Y (verts τ)
      · rw [if_neg (show ¬ ¬ Y (verts τ) from not_not_intro h)]
        simp only [map_zero]
      · rw [if_pos (show ¬ Y (verts τ) from h), proj_D_congr F (Z := Y) (Z' := fun _ => False) m τ w
          (fun t ht => ⟨fun h' => h (hY t _ _ ht hτ h' hσ), False.elim⟩), proj_false]
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnot
    have hfull : proj F Y (q + 1 + 1) (flagD F (q + 1) (flagD F q (gen F p q σ v))) = 0 := by
      rw [flagD_sq, map_zero]
    have hsplit := proj_add_not F Y (q + 1) (flagD F q (gen F p q σ v))
    have e := congrArg (fun z => proj F Y (q + 1 + 1) (flagD F (q + 1) z)) hsplit
    simp only [map_add] at e
    rw [hnot, add_zero, hfull] at e
    exact e
  exact LinearMap.congr_fun key x

def RSub (Y : Finset S → Prop) (q : ℤ) : Submodule R (flagSum F q) := LinearMap.range (proj F Y q)

theorem proj_mem (Y : Finset S → Prop) (q : ℤ) (x : flagSum F q) : proj F Y q x ∈ RSub F Y q :=
  LinearMap.mem_range_self _ x

theorem sub_fix {Y : Finset S → Prop} {q : ℤ} (x : RSub F Y q) : proj F Y q x.1 = x.1 := by
  obtain ⟨y, hy⟩ := x.2
  rw [← hy, proj_idem]

def resD (Y : Finset S → Prop) (q : ℤ) : RSub F Y q →ₗ[R] RSub F Y (q + 1) :=
  LinearMap.codRestrict (RSub F Y (q + 1))
    ((proj F Y (q + 1)).comp ((flagD F q).comp (RSub F Y q).subtype))
    (fun _ => proj_mem F Y (q + 1) _)

theorem resD_resD {Y : Finset S → Prop} (hY : Cvx Y) (q : ℤ) :
    (resD F Y (q + 1)).comp (resD F Y q) = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h := dd_zero F hY q x.1
  rw [sub_fix F x] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The total complex restricted to a convex family of chains. -/
def resCx (Y : Finset S → Prop) (hY : Cvx Y) : ComplexOf R :=
  CochainComplex.of (fun q => ModuleCat.of R (RSub F Y q)) (fun q => ModuleCat.ofHom (resD F Y q))
    (fun q => ModuleCat.hom_ext (resD_resD F hY q))

def val (Y : Finset S → Prop) (hY : Cvx Y) (q : ℤ) : (resCx F Y hY).X q →ₗ[R] flagSum F q :=
  (RSub F Y q).subtype

def res (Y : Finset S → Prop) (hY : Cvx Y) (q : ℤ) : flagSum F q →ₗ[R] (resCx F Y hY).X q :=
  LinearMap.codRestrict (RSub F Y q) (proj F Y q) (proj_mem F Y q)

variable {Y : Finset S → Prop} (hY : Cvx Y)

theorem val_res (q : ℤ) (x : flagSum F q) : val F Y hY q (res F Y hY q x) = proj F Y q x := rfl

theorem proj_val (q : ℤ) (x : (resCx F Y hY).X q) :
    proj F Y q (val F Y hY q x) = val F Y hY q x := sub_fix F x

theorem val_inj (q : ℤ) : Function.Injective (val F Y hY q) := Subtype.val_injective

theorem res_val (q : ℤ) (x : (resCx F Y hY).X q) : res F Y hY q (val F Y hY q x) = x :=
  val_inj F hY q (by rw [val_res, proj_val])

theorem resCx_d (q : ℤ) : (resCx F Y hY).d q (q + 1) = ModuleCat.ofHom (resD F Y q) :=
  CochainComplex.of_d _ _ _ q

theorem val_d (q : ℤ) (x : (resCx F Y hY).X q) :
    val F Y hY (q + 1) ((resCx F Y hY).d q (q + 1) x) =
      proj F Y (q + 1) (flagD F q (val F Y hY q x)) := by
  rw [resCx_d]
  rfl

theorem resCx_subsingleton (h : ∀ p (σ : BarFlag S p), ¬ Y (verts σ)) (q : ℤ) :
    Subsingleton ((resCx F Y hY).X q) :=
  ⟨fun a b => val_inj F hY q (by
    rw [← proj_val F hY q a, ← proj_val F hY q b, proj_eq_zero F h, proj_eq_zero F h])⟩

attribute [irreducible] RSub proj resCx val res
attribute [local irreducible] flagD

/-! ### Splitting a family of chains -/

section Dec

variable {Y₁ Y₂ : Finset S → Prop} (h₁ : Cvx Y₁) (h₂ : Cvx Y₂) (d : Dec Y₁ Y₂ Y)

def incl : resCx F Y₁ h₁ ⟶ resCx F Y hY where
  f q := ModuleCat.ofHom ((res F Y hY q).comp (val F Y₁ h₁ q))
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (resCx F Y hY).d i (i + 1) (res F Y hY i (val F Y₁ h₁ i x)) =
      res F Y hY (i + 1) (val F Y₁ h₁ (i + 1) ((resCx F Y₁ h₁).d i (i + 1) x))
    apply val_inj F hY
    have sub : ∀ s, Y₁ s → Y s := fun s h => (d.iff s).2 (Or.inl h)
    have key : ∀ g : flagSum F i,
        proj F Y (i + 1) (flagD F i (proj F Y₁ i g)) =
          proj F Y₁ (i + 1) (flagD F i (proj F Y₁ i g)) := by
      intro g
      have k : (proj F Y (i + 1)).comp ((flagD F i).comp (proj F Y₁ i)) =
          (proj F Y₁ (i + 1)).comp ((flagD F i).comp (proj F Y₁ i)) := by
        refine sum_ext F fun p σ v => ?_
        simp only [LinearMap.comp_apply]
        rw [proj_gen]
        split_ifs with hσ
        · exact proj_D_congr F p σ v fun t ht => ⟨fun h => d.down _ t ht hσ h, sub t⟩
        · simp only [map_zero]
      exact LinearMap.congr_fun k g
    have hx : proj F Y₁ i (val F Y₁ h₁ i x) = val F Y₁ h₁ i x := proj_val F h₁ i x
    have hx2 : proj F Y i (val F Y₁ h₁ i x) = val F Y₁ h₁ i x := by
      rw [← hx]
      exact proj_sub F sub _ _
    rw [val_d, val_res, val_res, val_d, hx2, proj_sub F sub]
    have := key (val F Y₁ h₁ i x)
    rwa [hx] at this

theorem val_incl (q : ℤ) (x : (resCx F Y₁ h₁).X q) :
    val F Y hY q ((incl F hY h₁ d).f q x) = val F Y₁ h₁ q x := by
  change val F Y hY q (res F Y hY q (val F Y₁ h₁ q x)) = _
  rw [val_res, ← proj_val F h₁ q x]
  exact proj_sub F (fun s h => (d.iff s).2 (Or.inl h)) q _

def quot : resCx F Y hY ⟶ resCx F Y₂ h₂ where
  f q := ModuleCat.ofHom ((res F Y₂ h₂ q).comp (val F Y hY q))
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (resCx F Y₂ h₂).d i (i + 1) (res F Y₂ h₂ i (val F Y hY i x)) =
      res F Y₂ h₂ (i + 1) (val F Y hY (i + 1) ((resCx F Y hY).d i (i + 1) x))
    apply val_inj F h₂
    have sub : ∀ s, Y₂ s → Y s := fun s h => (d.iff s).2 (Or.inr h)
    have key : ∀ g : flagSum F i,
        proj F Y₂ (i + 1) (flagD F i (proj F Y₂ i (proj F Y i g))) =
          proj F Y₂ (i + 1) (flagD F i (proj F Y i g)) := by
      intro g
      have k : (proj F Y₂ (i + 1)).comp ((flagD F i).comp ((proj F Y₂ i).comp (proj F Y i))) =
          (proj F Y₂ (i + 1)).comp ((flagD F i).comp (proj F Y i)) := by
        refine sum_ext F fun p σ v => ?_
        simp only [LinearMap.comp_apply]
        rw [proj_gen]
        split_ifs with hσ
        swap
        · simp only [map_zero]
        rw [proj_gen]
        split_ifs with hσ2
        · rfl
        have h1 : Y₁ (verts σ) := ((d.iff _).1 hσ).resolve_right hσ2
        rw [proj_D_congr F (Z := Y₂) (Z' := fun _ => False) p σ v (fun t ht =>
          ⟨fun h => d.disj t (d.down _ t ht h1 (sub t h)) h, False.elim⟩), proj_false]
        simp only [map_zero]
      exact LinearMap.congr_fun k g
    rw [val_d, val_res, val_res, val_d, proj_sub' F sub]
    have := key (val F Y hY i x)
    rwa [proj_val F hY] at this

theorem val_quot (q : ℤ) (x : (resCx F Y hY).X q) :
    val F Y₂ h₂ q ((quot F hY h₂ d).f q x) = proj F Y₂ q (val F Y hY q x) :=
  val_res F h₂ q (val F Y hY q x)

def splitRes : Split (incl F hY h₁ d) (quot F hY h₂ d) where
  r q := (res F Y₁ h₁ q).comp (val F Y hY q)
  s q := (res F Y hY q).comp (val F Y₂ h₂ q)
  ri q x := by
    change res F Y₁ h₁ q (val F Y hY q ((incl F hY h₁ d).f q x)) = x
    rw [val_incl, res_val]
  ps q x := by
    change (quot F hY h₂ d).f q (res F Y hY q (val F Y₂ h₂ q x)) = x
    apply val_inj F h₂
    rw [val_quot, val_res, proj_sub' F (fun s h => (d.iff s).2 (Or.inr h)), proj_val]
  pi q x := by
    apply val_inj F h₂
    rw [val_quot, val_incl, map_zero, ← proj_val F h₁ q x, proj_proj]
    exact proj_eq_zero F (fun p σ h => d.disj _ h.2 h.1) q _
  sum q x := by
    change (incl F hY h₁ d).f q (res F Y₁ h₁ q (val F Y hY q x)) +
      res F Y hY q (val F Y₂ h₂ q ((quot F hY h₂ d).f q x)) = x
    apply val_inj F hY
    rw [map_add, val_incl, val_res, val_res, val_quot,
      proj_sub F (fun s h => (d.iff s).2 (Or.inr h)), proj_dec F d, proj_val]

end Dec

end Restrict

/-! ## The restricted Eilenberg–Zilber map -/

section EZMap

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

/-- Chains of `S × T` with prescribed families of projections. -/
def pr (Y : Finset S → Prop) (Z : Finset T → Prop) (s : Finset (S × T)) : Prop :=
  Chn s ∧ Y (s.image Prod.fst) ∧ Z (s.image Prod.snd)

theorem cvx_pr {Y : Finset S → Prop} {Z : Finset T → Prop} (hY : Cvx Y) (hZ : Cvx Z) :
    Cvx (pr Y Z) := by
  intro s t u hst htu hs hu
  refine ⟨hu.1.mono (hs.1.1.mono hst) htu, ?_, ?_⟩
  · exact hY _ _ _ (Finset.image_subset_image hst) (Finset.image_subset_image htu) hs.2.1 hu.2.1
  · exact hZ _ _ _ (Finset.image_subset_image hst) (Finset.image_subset_image htu) hs.2.2 hu.2.2

theorem dec_prL {Y₁ Y₂ Y : Finset S → Prop} (d : Dec Y₁ Y₂ Y) (Z : Finset T → Prop) :
    Dec (pr Y₁ Z) (pr Y₂ Z) (pr Y Z) where
  iff s := by
    unfold pr
    rw [d.iff]
    tauto
  disj s h h' := d.disj _ h.2.1 h'.2.1
  down s t hts h h' :=
    ⟨h'.1, d.down _ _ (Finset.image_subset_image hts) h.2.1 h'.2.1, h'.2.2⟩

theorem dec_prR {Z₁ Z₂ Z : Finset T → Prop} (d : Dec Z₁ Z₂ Z) (Y : Finset S → Prop) :
    Dec (pr Y Z₁) (pr Y Z₂) (pr Y Z) where
  iff s := by
    unfold pr
    rw [d.iff]
    tauto
  disj s h h' := d.disj _ h.2.2 h'.2.2
  down s t hts h h' :=
    ⟨h'.1, h'.2.1, d.down _ _ (Finset.image_subset_image hts) h.2.2 h'.2.2⟩

theorem surj_of_steps (s : ℕ → ℕ) (N : ℕ) (h0 : s 0 = 0)
    (hs : ∀ k < N, s (k + 1) ≤ s k + 1) : ∀ n ≤ N, ∀ a ≤ s n, ∃ k ≤ n, s k = a := by
  intro n
  induction n with
  | zero =>
    intro _ a ha
    exact ⟨0, le_rfl, by omega⟩
  | succ n ih =>
    intro hn a ha
    by_cases h : a ≤ s n
    · obtain ⟨k, hk, e⟩ := ih (by omega) a h
      exact ⟨k, by omega, e⟩
    · have := hs n (by omega)
      exact ⟨n + 1, le_rfl, by omega⟩

variable {p q : ℕ}

theorem path_fst (π : LatticePath p q) (a : Fin (p + 1)) : ∃ k, (π.pos k).1 = a := by
  obtain ⟨k, hk, e⟩ := surj_of_steps (sv π) (p + q) (sv_zero π)
    (fun k hk => by rcases sv_step π k hk with h | h <;> omega) (p + q) le_rfl a.val
    (by rw [sv_last]; omega)
  refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
  rw [pos_fst_val]
  exact e

theorem path_snd (π : LatticePath p q) (a : Fin (q + 1)) : ∃ k, (π.pos k).2 = a := by
  obtain ⟨k, hk, e⟩ := surj_of_steps (fun k => k - sv π k) (p + q)
    (by show 0 - sv π 0 = 0; omega)
    (fun k hk => by
      show k + 1 - sv π (k + 1) ≤ k - sv π k + 1
      have h1 := sv_le π (show k ≤ p + q by omega)
      rcases sv_step π k hk with h | h <;> omega)
    (p + q) le_rfl a.val (by
      show a.val ≤ p + q - sv π (p + q)
      rw [sv_last]
      omega)
  refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
  rw [pos_snd_val]
  exact e

theorem verts_fst (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q) :
    (verts (π.flag σ τ)).image Prod.fst = verts σ := by
  ext x
  simp only [Finset.mem_image, mem_verts]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := path_fst π a
    exact ⟨_, ⟨k, rfl⟩, congrArg σ hk⟩

theorem verts_snd (π : LatticePath p q) (σ : BarFlag S p) (τ : BarFlag T q) :
    (verts (π.flag σ τ)).image Prod.snd = verts τ := by
  ext x
  simp only [Finset.mem_image, mem_verts]
  constructor
  · rintro ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨k, hk⟩ := path_snd π a
    exact ⟨_, ⟨k, rfl⟩, congrArg τ hk⟩

variable (F : Diagram R S) (G : Diagram R T) (Y : Finset S → Prop) (Z : Finset T → Prop)

theorem proj_ezBilin (n i j : ℤ) (h : i + j = n) (a : flagSum F i) (b : flagSum G j) :
    proj (F.tensor G) (pr Y Z) n (ezBilin F G n i j h a b) =
      ezBilin F G n i j h (proj F Y i a) (proj G Z j b) := by
  have key : (ezBilin F G n i j h).compr₂ (proj (F.tensor G) (pr Y Z) n) =
      (ezBilin F G n i j h).compl₁₂ (proj F Y i) (proj G Z j) := by
    refine sum_ext F fun p σ x => sum_ext G fun q τ y => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, proj_gen, proj_gen]
    have h' : i + (p : ℤ) + (j + (q : ℤ)) = n + ((p + q : ℕ) : ℤ) := by
      push_cast
      omega
    have e : ezBilin F G n i j h (gen F p i σ x) (gen G q j τ y) =
        ∑ π : LatticePath p q,
          (exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
            term F G (σ 0, τ 0) (σ (Fin.last p), τ (Fin.last q)) (ends_le σ τ)
              (i + (p : ℤ)) (j + (q : ℤ)) x y (p + q) (π.flag σ τ) (flag_lo π σ τ)
              (flag_hi π σ τ) n h' := by
      refine (ez_gen F G n i j h σ τ x y).trans ?_
      exact ez_term F G n i j h σ τ x y h'
    have hterm : ∀ π : LatticePath p q,
        proj (F.tensor G) (pr Y Z) n (term F G (σ 0, τ 0) (σ (Fin.last p), τ (Fin.last q))
          (ends_le σ τ) (i + (p : ℤ)) (j + (q : ℤ)) x y (p + q) (π.flag σ τ) (flag_lo π σ τ)
          (flag_hi π σ τ) n h') =
        if (Y (verts σ) ∧ Z (verts τ)) then
          term F G (σ 0, τ 0) (σ (Fin.last p), τ (Fin.last q)) (ends_le σ τ)
            (i + (p : ℤ)) (j + (q : ℤ)) x y (p + q) (π.flag σ τ) (flag_lo π σ τ)
            (flag_hi π σ τ) n h'
        else 0 := by
      intro π
      refine (proj_gen (F.tensor G) (pr Y Z) (p + q) n (π.flag σ τ) _).trans (if_congr ?_ rfl rfl)
      unfold pr
      rw [verts_fst, verts_snd]
      exact and_iff_right (chn_verts _)
    rw [e, map_sum]
    by_cases hY : Y (verts σ)
    swap
    · rw [if_neg hY, LinearMap.map_zero (ezBilin F G n i j h), LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [map_smul, hterm, if_neg (fun h => hY h.1), smul_zero]
    by_cases hZ : Z (verts τ)
    swap
    · rw [if_neg hZ]
      rw [LinearMap.map_zero (ezBilin F G n i j h _)]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [map_smul, hterm, if_neg (fun h => hZ h.2), smul_zero]
    rw [if_pos hY, if_pos hZ, e]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_smul, hterm, if_pos ⟨hY, hZ⟩]
  exact LinearMap.congr_fun (LinearMap.congr_fun key a) b

theorem proj_ez (n : ℤ) (z : tensorTerm (totalDiagram F) (totalDiagram G) n) :
    proj (F.tensor G) (pr Y Z) n (ezMap F G n z) =
      ezMap F G n (tlin (A := totalDiagram F) (B := totalDiagram G) (A' := totalDiagram F)
        (B' := totalDiagram G) (fun i => proj F Y i) (fun j => proj G Z j) n z) := by
  have key : (proj (F.tensor G) (pr Y Z) n).comp (ezMap F G n) =
      (ezMap F G n).comp (tlin (A := totalDiagram F) (B := totalDiagram G)
        (A' := totalDiagram F) (B' := totalDiagram G) (fun i => proj F Y i)
        (fun j => proj G Z j) n) := by
    refine tensor_ext fun i j h a b => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tlin_in, ez_bil, ez_bil]
    exact proj_ezBilin F G Y Z n i j h a b
  exact LinearMap.congr_fun key z

variable (hY : Cvx Y) (hZ : Cvx Z)

/-- The inclusion of the tensor product of the restricted complexes. -/
def tval (n : ℤ) : tensorTerm (resCx F Y hY) (resCx G Z hZ) n →ₗ[R]
    tensorTerm (totalDiagram F) (totalDiagram G) n :=
  tlin (A := resCx F Y hY) (B := resCx G Z hZ) (A' := totalDiagram F) (B' := totalDiagram G)
    (fun i => val F Y hY i) (fun j => val G Z hZ j) n

theorem proj_ez_tval (n : ℤ) (z : tensorTerm (resCx F Y hY) (resCx G Z hZ) n) :
    proj (F.tensor G) (pr Y Z) n (ezMap F G n (tval F G Y Z hY hZ n z)) =
      ezMap F G n (tval F G Y Z hY hZ n z) := by
  rw [proj_ez]
  refine congrArg (ezMap F G n) ?_
  unfold tval
  rw [tlin_tlin]
  exact tlin_congr (fun i a => proj_val F hY i a) (fun j b => proj_val G hZ j b) n z

theorem tval_d (n : ℤ) (z : tensorTerm (resCx F Y hY) (resCx G Z hZ) n) :
    tlin (A := totalDiagram F) (B := totalDiagram G) (A' := totalDiagram F)
        (B' := totalDiagram G) (fun i => proj F Y i) (fun j => proj G Z j) (n + 1)
        (tensorD (totalDiagram F) (totalDiagram G) n (tval F G Y Z hY hZ n z)) =
      tval F G Y Z hY hZ (n + 1) (tensorD (resCx F Y hY) (resCx G Z hZ) n z) := by
  have key : (tlin (A := totalDiagram F) (B := totalDiagram G) (A' := totalDiagram F)
        (B' := totalDiagram G) (fun i => proj F Y i) (fun j => proj G Z j) (n + 1)).comp
        ((tensorD (totalDiagram F) (totalDiagram G) n).comp (tval F G Y Z hY hZ n)) =
      (tval F G Y Z hY hZ (n + 1)).comp (tensorD (resCx F Y hY) (resCx G Z hZ) n) := by
    refine tensor_ext fun i j h a b => ?_
    have dF : (totalDiagram F).d i (i + 1) (val F Y hY i a) = flagD F i (val F Y hY i a) := by
      rw [totalDiagram_d]
      rfl
    have dG : (totalDiagram G).d j (j + 1) (val G Z hZ j b) = flagD G j (val G Z hZ j b) := by
      rw [totalDiagram_d]
      rfl
    have e1 : tval F G Y Z hY hZ n (tensorIn (resCx F Y hY) (resCx G Z hZ) n i j h (a ⊗ₜ[R] b)) =
        tensorIn (totalDiagram F) (totalDiagram G) n i j h
          (val F Y hY i a ⊗ₜ[R] val G Z hZ j b) := tlin_in _ _ _ _ _ _ _ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, e1, tensorD_in,
      tensorD_in, map_add, map_add, map_smul, map_smul]
    unfold tval
    rw [tlin_in, tlin_in, tlin_in, tlin_in]
    refine congrArg₂ (· + ·) ?_ (congrArg (fun w => shiftSign R i • w) ?_)
    · refine congrArg (tensorIn (totalDiagram F) (totalDiagram G) (n + 1) (i + 1) j _) ?_
      exact congrArg₂ (fun x y => x ⊗ₜ[R] y)
        ((congrArg (proj F Y (i + 1)) dF).trans (val_d F hY i a).symm) (proj_val G hZ j b)
    · refine congrArg (tensorIn (totalDiagram F) (totalDiagram G) (n + 1) i (j + 1) _) ?_
      exact congrArg₂ (fun x y => x ⊗ₜ[R] y) (proj_val F hY i a)
        ((congrArg (proj G Z (j + 1)) dG).trans (val_d G hZ j b).symm)
  exact LinearMap.congr_fun key z

set_option maxHeartbeats 1000000 in
/-- The Eilenberg–Zilber map between the restricted complexes. -/
def ezY : tensorCx (resCx F Y hY) (resCx G Z hZ) ⟶
    resCx (F.tensor G) (pr Y Z) (cvx_pr hY hZ) where
  f n := ModuleCat.ofHom ((res (F.tensor G) (pr Y Z) (cvx_pr hY hZ) n).comp
    ((ezMap F G n).comp (tval F G Y Z hY hZ n)))
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [tensorCx_d]
    change (resCx (F.tensor G) (pr Y Z) (cvx_pr hY hZ)).d i (i + 1)
        (res (F.tensor G) (pr Y Z) (cvx_pr hY hZ) i (ezMap F G i (tval F G Y Z hY hZ i z))) =
      res (F.tensor G) (pr Y Z) (cvx_pr hY hZ) (i + 1)
        (ezMap F G (i + 1) (tval F G Y Z hY hZ (i + 1)
          (tensorD (resCx F Y hY) (resCx G Z hZ) i z)))
    apply val_inj (F.tensor G) (cvx_pr hY hZ)
    rw [val_d, val_res, val_res, proj_ez_tval, proj_ez_tval,
      diagram_ez_commutes_proved R S T F G i (tval F G Y Z hY hZ i z), proj_ez, tval_d]

theorem val_ezY (n : ℤ) (z : tensorTerm (resCx F Y hY) (resCx G Z hZ) n) :
    val (F.tensor G) (pr Y Z) (cvx_pr hY hZ) n ((ezY F G Y Z hY hZ).f n z) =
      ezMap F G n (tval F G Y Z hY hZ n z) :=
  (val_res _ _ _ _).trans (proj_ez_tval F G Y Z hY hZ n z)

/-- The Eilenberg–Zilber map is a quasi-isomorphism on these families of chains. -/
def E : Prop := CX (ezY F G Y Z hY hZ)

end EZMap

/-! ## Reductions along split sequences -/

section Reduce

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
  (F : Diagram R S) (G : Diagram R T)

section Left

variable {Y₁ Y₂ Y : Finset S → Prop} {Z : Finset T → Prop} (h₁ : Cvx Y₁) (h₂ : Cvx Y₂)
  (hY : Cvx Y) (hZ : Cvx Z) (d : Dec Y₁ Y₂ Y)

include d

theorem ezY_inclL (n : ℤ) (x : (tensorCx (resCx F Y₁ h₁) (resCx G Z hZ)).X n) :
    (ezY F G Y Z hY hZ).f n ((tensorMap (incl F hY h₁ d) (𝟙 _)).f n x) =
      (incl (F.tensor G) (cvx_pr hY hZ) (cvx_pr h₁ hZ) (dec_prL d Z)).f n
        ((ezY F G Y₁ Z h₁ hZ).f n x) := by
  apply val_inj (F.tensor G) (cvx_pr hY hZ)
  refine (val_ezY F G Y Z hY hZ n _).trans ?_
  refine Eq.trans ?_ ((val_incl (F.tensor G) (cvx_pr hY hZ) (cvx_pr h₁ hZ) (dec_prL d Z) n _).trans
    (val_ezY F G Y₁ Z h₁ hZ n x)).symm
  refine congrArg (ezMap F G n) ?_
  rw [tmap_eq]
  unfold tval
  rw [tlin_tlin]
  exact tlin_congr (fun i a => val_incl F hY h₁ d i a) (fun _ _ => rfl) n x

theorem ezY_quotL (n : ℤ) (x : (tensorCx (resCx F Y hY) (resCx G Z hZ)).X n) :
    (ezY F G Y₂ Z h₂ hZ).f n ((tensorMap (quot F hY h₂ d) (𝟙 _)).f n x) =
      (quot (F.tensor G) (cvx_pr hY hZ) (cvx_pr h₂ hZ) (dec_prL d Z)).f n
        ((ezY F G Y Z hY hZ).f n x) := by
  apply val_inj (F.tensor G) (cvx_pr h₂ hZ)
  refine (val_ezY F G Y₂ Z h₂ hZ n _).trans ?_
  refine Eq.trans ?_ ((val_quot (F.tensor G) (cvx_pr hY hZ) (cvx_pr h₂ hZ) (dec_prL d Z) n _).trans
    (congrArg (proj (F.tensor G) (pr Y₂ Z) n) (val_ezY F G Y Z hY hZ n x))).symm
  refine Eq.trans ?_ (proj_ez F G Y₂ Z n _).symm
  refine congrArg (ezMap F G n) ?_
  rw [tmap_eq]
  unfold tval
  rw [tlin_tlin, tlin_tlin]
  exact tlin_congr (fun i a => val_quot F hY h₂ d i a)
    (fun j b => (proj_val G hZ j b).symm) n x

theorem E_midL (a : E F G Y₁ Z h₁ hZ) (b : E F G Y₂ Z h₂ hZ) : E F G Y Z hY hZ :=
  cx_middle ((splitRes F hY h₁ h₂ d).tensor _)
    (splitRes (F.tensor G) (cvx_pr hY hZ) (cvx_pr h₁ hZ) (cvx_pr h₂ hZ) (dec_prL d Z))
    (ezY_inclL F G h₁ hY hZ d) (ezY_quotL F G h₂ hY hZ d) a b

theorem E_quotL (a : E F G Y₁ Z h₁ hZ) (b : E F G Y Z hY hZ) : E F G Y₂ Z h₂ hZ :=
  cx_right ((splitRes F hY h₁ h₂ d).tensor _)
    (splitRes (F.tensor G) (cvx_pr hY hZ) (cvx_pr h₁ hZ) (cvx_pr h₂ hZ) (dec_prL d Z))
    (ezY_inclL F G h₁ hY hZ d) (ezY_quotL F G h₂ hY hZ d) a b

end Left

section Right

variable {Z₁ Z₂ Z : Finset T → Prop} {Y : Finset S → Prop} (h₁ : Cvx Z₁) (h₂ : Cvx Z₂)
  (hZ : Cvx Z) (hY : Cvx Y) (d : Dec Z₁ Z₂ Z)

include d

theorem ezY_inclR (n : ℤ) (x : (tensorCx (resCx F Y hY) (resCx G Z₁ h₁)).X n) :
    (ezY F G Y Z hY hZ).f n ((tensorMap (𝟙 _) (incl G hZ h₁ d)).f n x) =
      (incl (F.tensor G) (cvx_pr hY hZ) (cvx_pr hY h₁) (dec_prR d Y)).f n
        ((ezY F G Y Z₁ hY h₁).f n x) := by
  apply val_inj (F.tensor G) (cvx_pr hY hZ)
  refine (val_ezY F G Y Z hY hZ n _).trans ?_
  refine Eq.trans ?_ ((val_incl (F.tensor G) (cvx_pr hY hZ) (cvx_pr hY h₁) (dec_prR d Y) n _).trans
    (val_ezY F G Y Z₁ hY h₁ n x)).symm
  refine congrArg (ezMap F G n) ?_
  rw [tmap_eq]
  unfold tval
  rw [tlin_tlin]
  exact tlin_congr (fun _ _ => rfl) (fun j b => val_incl G hZ h₁ d j b) n x

theorem ezY_quotR (n : ℤ) (x : (tensorCx (resCx F Y hY) (resCx G Z hZ)).X n) :
    (ezY F G Y Z₂ hY h₂).f n ((tensorMap (𝟙 _) (quot G hZ h₂ d)).f n x) =
      (quot (F.tensor G) (cvx_pr hY hZ) (cvx_pr hY h₂) (dec_prR d Y)).f n
        ((ezY F G Y Z hY hZ).f n x) := by
  apply val_inj (F.tensor G) (cvx_pr hY h₂)
  refine (val_ezY F G Y Z₂ hY h₂ n _).trans ?_
  refine Eq.trans ?_ ((val_quot (F.tensor G) (cvx_pr hY hZ) (cvx_pr hY h₂) (dec_prR d Y) n _).trans
    (congrArg (proj (F.tensor G) (pr Y Z₂) n) (val_ezY F G Y Z hY hZ n x))).symm
  refine Eq.trans ?_ (proj_ez F G Y Z₂ n _).symm
  refine congrArg (ezMap F G n) ?_
  rw [tmap_eq]
  unfold tval
  rw [tlin_tlin, tlin_tlin]
  exact tlin_congr (fun i a => (proj_val F hY i a).symm)
    (fun j b => val_quot G hZ h₂ d j b) n x

theorem E_midR (a : E F G Y Z₁ hY h₁) (b : E F G Y Z₂ hY h₂) : E F G Y Z hY hZ :=
  cx_middle ((splitRes G hZ h₁ h₂ d).tensorRight _)
    (splitRes (F.tensor G) (cvx_pr hY hZ) (cvx_pr hY h₁) (cvx_pr hY h₂) (dec_prR d Y))
    (ezY_inclR F G h₁ hZ hY d) (ezY_quotR F G h₂ hZ hY d) a b

theorem E_quotR (a : E F G Y Z₁ hY h₁) (b : E F G Y Z hY hZ) : E F G Y Z₂ hY h₂ :=
  cx_right ((splitRes G hZ h₁ h₂ d).tensorRight _)
    (splitRes (F.tensor G) (cvx_pr hY hZ) (cvx_pr hY h₁) (cvx_pr hY h₂) (dec_prR d Y))
    (ezY_inclR F G h₁ hZ hY d) (ezY_quotR F G h₂ hZ hY d) a b

end Right

end Reduce

end ImplicitAtlas.Full.XP.EZQ
