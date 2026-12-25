import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZQuasiIso.Point

/-!
# Diagram Eilenberg–Zilber quasi-isomorphism

Pardon, arXiv:1309.2370v6, Appendix A.7, footnote 46: the Eilenberg–Zilber arrow
`hocolim F ⊗ hocolim G ⟶ hocolim (F ⊗ G)` is a quasi-isomorphism, for all homotopy diagrams over
finite posets and every commutative coefficient ring.

The argument runs as follows.  The restricted map is a quasi-isomorphism on all chains inside
finite subsets (induction on the size, removing a maximal element), hence on chains containing
prescribed vertices; for chains with fixed endpoints the diagrams may be replaced by constant ones;
finally the families of chains are assembled interval by interval.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Full.XP.EZQ

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration ImplicitAtlas.Full.XP.EZ
open scoped Classical DirectSum TensorProduct

variable {R : Type} [CommRing R]

/-! ## Transport along degreewise bijections -/

theorem cx_transfer {A0 A B0 B : ComplexOf R} (f0 : A0 ⟶ B0) (f : A ⟶ B) (α : A0 ⟶ A)
    (β : B0 ⟶ B) (hα : ∀ n, Function.Bijective (α.f n)) (hβ : ∀ n, Function.Bijective (β.f n))
    (hc : ∀ n x, f.f n (α.f n x) = β.f n (f0.f n x)) (h : CX f0) : CX f := by
  intro n a b ha hab
  obtain ⟨a0, rfl⟩ := (hα _).2 a
  obtain ⟨b0, rfl⟩ := (hβ _).2 b
  have h1 : A0.d (n + 1 + 1) (n + 1 + 1 + 1) a0 = 0 := by
    apply (hα _).1
    rw [← dapp, ha, map_zero]
  have h2 : f0.f (n + 1 + 1) a0 = B0.d (n + 1) (n + 1 + 1) b0 := by
    apply (hβ _).1
    rw [← hc, hab, dapp]
  obtain ⟨a', b', g1, g2⟩ := h n a0 b0 h1 h2
  refine ⟨α.f _ a', β.f _ b', ?_, ?_⟩
  · rw [dapp, g1]
  · rw [g2, map_add, ← hc, ← dapp]

theorem tmap_bij {A A' B B' : ComplexOf R} (f : A ⟶ A') (g : B ⟶ B')
    (hf : ∀ n, Function.Bijective (f.f n)) (hg : ∀ n, Function.Bijective (g.f n)) (n : ℤ) :
    Function.Bijective ((tensorMap f g).f n) := by
  let ef : ∀ i, A.X i ≃ₗ[R] A'.X i := fun i => LinearEquiv.ofBijective (f.f i).hom (hf i)
  let eg : ∀ j, B.X j ≃ₗ[R] B'.X j := fun j => LinearEquiv.ofBijective (g.f j).hom (hg j)
  have h1 : ∀ x : tensorTerm A B n, tlin (fun i => (ef i).symm.toLinearMap)
      (fun j => (eg j).symm.toLinearMap) n (tlin (fun i => (f.f i).hom) (fun j => (g.f j).hom) n x)
      = x := by
    intro x
    rw [tlin_tlin]
    exact tlin_id _ _ (fun i a => (ef i).symm_apply_apply a)
      (fun j b => (eg j).symm_apply_apply b) n x
  have h2 : ∀ y : tensorTerm A' B' n, tlin (fun i => (f.f i).hom) (fun j => (g.f j).hom) n
      (tlin (fun i => (ef i).symm.toLinearMap) (fun j => (eg j).symm.toLinearMap) n y) = y := by
    intro y
    rw [tlin_tlin]
    exact tlin_id _ _ (fun i a => (ef i).apply_symm_apply a)
      (fun j b => (eg j).apply_symm_apply b) n y
  refine ⟨fun x y h => ?_, fun y => ⟨tlin (fun i => (ef i).symm.toLinearMap)
    (fun j => (eg j).symm.toLinearMap) n y, ?_⟩⟩
  · rw [tmap_eq, tmap_eq] at h
    rw [← h1 x, ← h1 y, h]
  · exact (tmap_eq f g n _).trans (h2 y)

section Transfer

variable {S : Type} [PartialOrder S] [Fintype S] (K K' : Diagram R S) (Y : Finset S → Prop)
  (e : ∀ (p : ℕ) (σ : BarFlag S p), flagValue K σ ⟶ flagValue K' σ)

/-- The map of total spaces induced by maps of the values on the chains of `Y`. -/
def phi (q : ℤ) : flagSum K q →ₗ[R] flagSum K' q :=
  fromFlags K q fun p σ =>
    if Y (verts σ) then (gen K' p q σ).comp ((e p σ).f (q + (p : ℤ))).hom else 0

theorem phi_gen (p : ℕ) (q : ℤ) (σ : BarFlag S p) (v : (flagValue K σ).X (q + (p : ℤ))) :
    phi K K' Y e q (gen K p q σ v) =
      if Y (verts σ) then gen K' p q σ ((e p σ).f (q + (p : ℤ)) v) else 0 := by
  unfold phi
  rw [fromFlags_gen]
  split_ifs <;> rfl

theorem proj_phi (q : ℤ) (g : flagSum K q) :
    proj K' Y q (phi K K' Y e q g) = phi K K' Y e q g := by
  have key : (proj K' Y q).comp (phi K K' Y e q) = phi K K' Y e q :=
    sum_ext K fun p σ v => by
      rw [LinearMap.comp_apply, phi_gen]
      split_ifs with h
      · rw [proj_gen, if_pos h]
      · rw [map_zero]
  exact LinearMap.congr_fun key g

theorem phi_proj (q : ℤ) (g : flagSum K q) :
    phi K K' Y e q (proj K Y q g) = phi K K' Y e q g := by
  have key : (phi K K' Y e q).comp (proj K Y q) = phi K K' Y e q :=
    sum_ext K fun p σ v => by
      rw [LinearMap.comp_apply, proj_gen]
      split_ifs with h
      · rfl
      · rw [map_zero, phi_gen, if_neg h]
  exact LinearMap.congr_fun key g

variable (he : ∀ (p : ℕ) (σ : BarFlag S (p + 1)) (i : Fin (p + 2)), Y (verts σ) →
  Y (verts (flagFace σ i)) →
    flagFaceMap K σ i ≫ e p (flagFace σ i) = e (p + 1) σ ≫ flagFaceMap K' σ i)

include he in
theorem phi_D (q : ℤ) (g : flagSum K q) :
    proj K' Y (q + 1) (flagD K' q (phi K K' Y e q (proj K Y q g))) =
      proj K' Y (q + 1) (phi K K' Y e (q + 1) (flagD K q (proj K Y q g))) := by
  have key : (proj K' Y (q + 1)).comp ((flagD K' q).comp ((phi K K' Y e q).comp (proj K Y q))) =
      (proj K' Y (q + 1)).comp ((phi K K' Y e (q + 1)).comp ((flagD K q).comp (proj K Y q))) := by
    refine sum_ext K fun p σ v => ?_
    simp only [LinearMap.comp_apply]
    rw [proj_gen]
    split_ifs with hσ
    swap
    · simp only [map_zero]
    rw [phi_gen, if_pos hσ]
    have D1 : flagD K q (gen K p q σ v) = dHor K q p σ v + (-1 : R) ^ p •
        gen K p (q + 1) σ ((flagValue K σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ)) v) :=
      D_gen K q p σ v
    have D2 : flagD K' q (gen K' p q σ ((e p σ).f (q + (p : ℤ)) v)) =
        dHor K' q p σ ((e p σ).f (q + (p : ℤ)) v) + (-1 : R) ^ p •
          gen K' p (q + 1) σ ((flagValue K' σ).d (q + (p : ℤ)) (q + 1 + (p : ℤ))
            ((e p σ).f (q + (p : ℤ)) v)) :=
      D_gen K' q p σ _
    rw [D1, D2, map_add, map_add, map_add, map_smul, map_smul, map_smul, phi_gen, if_pos hσ,
      dapp (e p σ)]
    refine congrArg₂ (· + ·) ?_ rfl
    cases p with
    | zero => simp only [dHor, map_zero]
    | succ p =>
      simp only [dHor, map_sum, map_smul]
      refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
      change proj K' Y (q + 1) (gen K' p (q + 1) (flagFace σ a)
            (castX (flagValue K' (flagFace σ a)) (flag_succ_eq q p)
              ((flagFaceMap K' σ a).f (q + ((p + 1 : ℕ) : ℤ))
                ((e (p + 1) σ).f (q + ((p + 1 : ℕ) : ℤ)) v)))) =
          proj K' Y (q + 1) (phi K K' Y e (q + 1) (gen K p (q + 1) (flagFace σ a)
            (castX (flagValue K (flagFace σ a)) (flag_succ_eq q p)
              ((flagFaceMap K σ a).f (q + ((p + 1 : ℕ) : ℤ)) v))))
      rw [phi_gen]
      by_cases hf : Y (verts (flagFace σ a))
      swap
      · rw [if_neg hf, map_zero, proj_gen, if_neg hf]
      rw [if_pos hf]
      refine congrArg (fun z => proj K' Y (q + 1) (gen K' p (q + 1) (flagFace σ a) z)) ?_
      have c : (e p (flagFace σ a)).f (q + ((p + 1 : ℕ) : ℤ))
            ((flagFaceMap K σ a).f (q + ((p + 1 : ℕ) : ℤ)) v) =
          (flagFaceMap K' σ a).f (q + ((p + 1 : ℕ) : ℤ))
            ((e (p + 1) σ).f (q + ((p + 1 : ℕ) : ℤ)) v) :=
        congrArg (fun f : flagValue K σ ⟶ flagValue K' (flagFace σ a) =>
          f.f (q + ((p + 1 : ℕ) : ℤ)) v) (he p σ a hσ hf)
      rw [← c]
      exact castX_hom (e p (flagFace σ a)) (flag_succ_eq q p) _
  exact LinearMap.congr_fun key g

/-- The chain map of restricted complexes induced by maps of the values. -/
def restrictMap (hY : Cvx Y) (he : ∀ (p : ℕ) (σ : BarFlag S (p + 1)) (i : Fin (p + 2)),
    Y (verts σ) → Y (verts (flagFace σ i)) →
      flagFaceMap K σ i ≫ e p (flagFace σ i) = e (p + 1) σ ≫ flagFaceMap K' σ i) :
    resCx K Y hY ⟶ resCx K' Y hY where
  f q := ModuleCat.ofHom ((res K' Y hY q).comp ((phi K K' Y e q).comp (val K Y hY q)))
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (resCx K' Y hY).d i (i + 1) (res K' Y hY i (phi K K' Y e i (val K Y hY i x))) =
      res K' Y hY (i + 1) (phi K K' Y e (i + 1)
        (val K Y hY (i + 1) ((resCx K Y hY).d i (i + 1) x)))
    apply val_inj K' hY
    have h := phi_D K K' Y e he i (val K Y hY i x)
    rw [proj_val K hY] at h
    rw [val_d, val_res, val_res, val_d, proj_phi, phi_proj]
    exact h

theorem val_restrictMap (hY : Cvx Y) (q : ℤ) (x : (resCx K Y hY).X q) :
    val K' Y hY q ((restrictMap K K' Y e hY he).f q x) = phi K K' Y e q (val K Y hY q x) := by
  change val K' Y hY q (res K' Y hY q (phi K K' Y e q (val K Y hY q x))) = _
  rw [val_res, proj_phi]

theorem restrictMap_bij (hY : Cvx Y)
    (hb : ∀ (p : ℕ) (σ : BarFlag S p), Y (verts σ) → ∀ n, Function.Bijective ((e p σ).f n))
    (q : ℤ) : Function.Bijective ((restrictMap K K' Y e hY he).f q) := by
  let psi : flagSum K' q →ₗ[R] flagSum K q :=
    fromFlags K' q fun p σ =>
      if h : Y (verts σ) then
        (gen K p q σ).comp
          (LinearEquiv.ofBijective ((e p σ).f (q + (p : ℤ))).hom (hb p σ h _)).symm.toLinearMap
      else 0
  have psi_gen : ∀ (p : ℕ) (σ : BarFlag S p) (h : Y (verts σ))
      (w : (flagValue K' σ).X (q + (p : ℤ))),
      psi (gen K' p q σ w) = gen K p q σ
        ((LinearEquiv.ofBijective ((e p σ).f (q + (p : ℤ))).hom (hb p σ h _)).symm w) := by
    intro p σ h w
    refine (fromFlags_gen K' q _ p σ w).trans ?_
    rw [dif_pos h]
    rfl
  have psi_zero : ∀ (p : ℕ) (σ : BarFlag S p), ¬ Y (verts σ) →
      ∀ w : (flagValue K' σ).X (q + (p : ℤ)), psi (gen K' p q σ w) = 0 := by
    intro p σ h w
    refine (fromFlags_gen K' q _ p σ w).trans ?_
    rw [dif_neg h]
    rfl
  have psi_phi : ∀ g, psi (phi K K' Y e q g) = proj K Y q g := by
    intro g
    have key : psi.comp (phi K K' Y e q) = proj K Y q :=
      sum_ext K fun p σ v => by
        rw [LinearMap.comp_apply, phi_gen, proj_gen]
        split_ifs with h
        · refine (psi_gen p σ h _).trans (congrArg _ ?_)
          exact (LinearEquiv.ofBijective ((e p σ).f (q + (p : ℤ))).hom
            (hb p σ h _)).symm_apply_apply v
        · rw [map_zero]
    exact LinearMap.congr_fun key g
  have phi_psi : ∀ g, phi K K' Y e q (psi g) = proj K' Y q g := by
    intro g
    have key : (phi K K' Y e q).comp psi = proj K' Y q :=
      sum_ext K' fun p σ w => by
        rw [LinearMap.comp_apply, proj_gen]
        split_ifs with h
        · rw [psi_gen p σ h, phi_gen, if_pos h]
          refine congrArg _ ?_
          exact (LinearEquiv.ofBijective ((e p σ).f (q + (p : ℤ))).hom
            (hb p σ h _)).apply_symm_apply w
        · rw [psi_zero p σ h, map_zero]
    exact LinearMap.congr_fun key g
  refine ⟨fun x y h => ?_, fun y => ⟨res K Y hY q (psi (val K' Y hY q y)), ?_⟩⟩
  · apply val_inj K hY
    have h1 := congrArg (val K' Y hY q) h
    rw [val_restrictMap, val_restrictMap] at h1
    have h2 := congrArg psi h1
    rwa [psi_phi, psi_phi, proj_val, proj_val] at h2
  · apply val_inj K' hY
    rw [val_restrictMap, val_res, phi_proj, phi_psi, proj_val]

end Transfer

/-! ## Constant diagrams -/

section Induct

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

theorem ac_tensor_of_subsingleton_right (C D : ComplexOf R) (h : ∀ n, Subsingleton (D.X n)) :
    Ac (tensorCx C D) := by
  intro n z _
  refine ⟨0, ?_⟩
  rw [map_zero]
  have key : (LinearMap.id : tensorTerm C D (n + 1) →ₗ[R] tensorTerm C D (n + 1)) = 0 :=
    tensor_ext fun i j hij a b => by
      have : b = 0 := Subsingleton.elim (h := h j) b 0
      rw [this, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  exact (LinearMap.congr_fun key z).symm

theorem E_empty (F : Diagram R S) (G : Diagram R T) (Y : Finset S → Prop) (Z : Finset T → Prop)
    (hY : Cvx Y) (hZ : Cvx Z) (h0 : ∀ s, ¬ Y s) : E F G Y Z hY hZ :=
  cx_of_ac _ (ac_tensor_of_subsingleton _ _ (resCx_subsingleton F hY fun _ _ => h0 _))
    (ac_of_subsingleton _ (resCx_subsingleton _ (cvx_pr hY hZ) fun _ _ h => h0 _ h.2.1))

theorem E_empty_right (F : Diagram R S) (G : Diagram R T) (Y : Finset S → Prop)
    (Z : Finset T → Prop) (hY : Cvx Y) (hZ : Cvx Z) (h0 : ∀ s, ¬ Z s) : E F G Y Z hY hZ :=
  cx_of_ac _ (ac_tensor_of_subsingleton_right _ _ (resCx_subsingleton G hZ fun _ _ => h0 _))
    (ac_of_subsingleton _ (resCx_subsingleton _ (cvx_pr hY hZ) fun _ _ h => h0 _ h.2.2))

theorem E_congr (F : Diagram R S) (G : Diagram R T) {Y Y' : Finset S → Prop}
    {Z Z' : Finset T → Prop} (eY : Y = Y') (eZ : Z = Z') (hY : Cvx Y) (hZ : Cvx Z)
    (hY' : Cvx Y') (hZ' : Cvx Z') (h : E F G Y' Z' hY' hZ') : E F G Y Z hY hZ := by
  subst eY eZ
  exact h

/-- Chains inside `P` through all vertices of `A`. -/
def Zn {S : Type} [PartialOrder S] [Fintype S] (P A : Finset S) (s : Finset S) : Prop :=
  Chn s ∧ s ⊆ P ∧ A ⊆ s

theorem cvx_Zn {S : Type} [PartialOrder S] [Fintype S] (P A : Finset S) : Cvx (Zn P A) :=
  fun _ _ _ hst htu hs hu =>
    ⟨hu.1.mono (hs.1.1.mono hst) htu, htu.trans hu.2.1, hs.2.2.trans hst⟩

theorem Zn_empty {S : Type} [PartialOrder S] [Fintype S] (P : Finset S) : Zn P ∅ = Dn P :=
  funext fun _ => propext
    ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finset.empty_subset _⟩⟩

theorem dec_Zn {S : Type} [PartialOrder S] [Fintype S] (P A : Finset S) (a : S) :
    Dec (Zn (P.erase a) A) (Zn P (insert a A)) (Zn P A) := by
  refine ⟨fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s h h' => ?_, fun s t hts h ht => ?_⟩
  · by_cases ha : a ∈ s
    · exact Or.inr ⟨h.1, h.2.1, Finset.insert_subset ha h.2.2⟩
    · refine Or.inl ⟨h.1, fun x hx => Finset.mem_erase.2 ⟨?_, h.2.1 hx⟩, h.2.2⟩
      rintro rfl
      exact ha hx
  · rcases h with h | h
    · exact ⟨h.1, h.2.1.trans (Finset.erase_subset _ _), h.2.2⟩
    · exact ⟨h.1, h.2.1, (Finset.subset_insert _ _).trans h.2.2⟩
  · exact (Finset.mem_erase.1 (h.2.1 (h'.2.2 (Finset.mem_insert_self _ _)))).1 rfl
  · exact ⟨ht.1, hts.trans h.2.1, ht.2.2⟩

theorem E_const (M N : ComplexOf R) (P : Finset S) (Q : Finset T) :
    E (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Dn P) (Dn Q)
      (cvx_Dn _) (cvx_Dn _) := by
  suffices key : ∀ (n : ℕ) (P : Finset S), P.card = n →
      E (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Dn P) (Dn Q)
        (cvx_Dn _) (cvx_Dn _) from key _ P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn
    by_cases hP : P = ∅
    · refine E_empty _ _ _ _ _ _ fun s h => ?_
      obtain ⟨x, hx⟩ := h.1.1
      have := h.2 hx
      rw [hP] at this
      exact Finset.not_mem_empty _ this
    obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal P (Finset.nonempty_iff_ne_empty.2 hP)
    obtain ⟨Pm, hPm⟩ : ∃ Pm : Finset S, ∀ x, x ∈ Pm ↔ x ∈ P ∧ x ≤ m :=
      ⟨P.filter (· ≤ m), fun x => by simp only [Finset.mem_filter]⟩
    have mPm : m ∈ Pm := (hPm m).2 ⟨hm, le_rfl⟩
    have top : ∀ x ∈ Pm, x ≤ m := fun x hx => ((hPm x).1 hx).2
    have cone := E_cone M N m Pm mPm top Q
    have lt1 : (Pm.erase m).card < n := by
      rw [← hn]
      refine lt_of_lt_of_le (Finset.card_erase_lt_of_mem mPm) (Finset.card_le_card ?_)
      exact fun x hx => ((hPm x).1 hx).1
    have lt2 : (P.erase m).card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hm
    let Zm : Finset S → Prop := fun s => Dn P s ∧ m ∈ s
    have cZ : Cvx Zm := fun s t u hst htu hs hu =>
      ⟨cvx_Dn P s t u hst htu hs.1 hu.1, hst hs.2⟩
    have mem_Pm : ∀ s, Dn P s → m ∈ s → s ⊆ Pm := by
      intro s hs hms x hx
      refine (hPm x).2 ⟨hs.2 hx, ?_⟩
      by_cases h : x = m
      · exact h.le
      rcases hs.1.2 hx hms h with c | c
      · exact c
      · by_contra hc
        exact hmax x (hs.2 hx) (lt_of_le_not_le c hc)
    have PmP : Pm ⊆ P := fun x hx => ((hPm x).1 hx).1
    have split : ∀ U : Finset S, U ⊆ P → Pm ⊆ U → Dec (Dn (U.erase m)) Zm (Dn U) := by
      intro U UP PU
      refine ⟨fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s h h' => ?_, fun s t hts h ht => ?_⟩
      · by_cases hms : m ∈ s
        · exact Or.inr ⟨⟨h.1, h.2.trans UP⟩, hms⟩
        · refine Or.inl ⟨h.1, fun x hx => Finset.mem_erase.2 ⟨?_, h.2 hx⟩⟩
          rintro rfl
          exact hms hx
      · rcases h with h | h
        · exact ⟨h.1, h.2.trans (Finset.erase_subset _ _)⟩
        · exact ⟨h.1.1, (mem_Pm s h.1 h.2).trans PU⟩
      · exact (Finset.mem_erase.1 (h.2 h'.2)).1 rfl
      · exact ⟨ht.1, hts.trans h.2⟩
    have EZ : E (Diagram.const (S := S) M) (Diagram.const (S := T) N) Zm (Dn Q) cZ (cvx_Dn _) :=
      E_quotL _ _ (cvx_Dn (Pm.erase m)) cZ (cvx_Dn Pm) (cvx_Dn Q)
        (split Pm PmP (Finset.Subset.refl _)) (ih _ lt1 _ rfl) cone
    exact E_midL _ _ (cvx_Dn (P.erase m)) cZ (cvx_Dn P) (cvx_Dn Q)
      (split P (Finset.Subset.refl _) PmP) (ih _ lt2 _ rfl) EZ

theorem E_const_left (M N : ComplexOf R) (Q : Finset T) (A : Finset S) :
    ∀ P : Finset S, E (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Zn P A) (Dn Q)
      (cvx_Zn _ _) (cvx_Dn _) := by
  induction A using Finset.induction with
  | empty =>
    intro P
    exact E_congr _ _ (Zn_empty P) rfl _ _ (cvx_Dn _) (cvx_Dn _) (E_const M N P Q)
  | @insert a A _ ih =>
    intro P
    exact E_quotL _ _ (cvx_Zn _ _) (cvx_Zn _ _) (cvx_Zn P A) (cvx_Dn Q) (dec_Zn P A a)
      (ih (P.erase a)) (ih P)

theorem E_const_box (M N : ComplexOf R) (P A : Finset S) (B : Finset T) :
    ∀ Q : Finset T, E (Diagram.const (S := S) M) (Diagram.const (S := T) N) (Zn P A) (Zn Q B)
      (cvx_Zn _ _) (cvx_Zn _ _) := by
  induction B using Finset.induction with
  | empty =>
    intro Q
    exact E_congr _ _ rfl (Zn_empty Q) _ _ (cvx_Zn _ _) (cvx_Dn _) (E_const_left M N Q A P)
  | @insert b B _ ih =>
    intro Q
    exact E_quotR _ _ (cvx_Zn _ _) (cvx_Zn _ _) (cvx_Zn Q B) (cvx_Zn P A) (dec_Zn Q B b)
      (ih (Q.erase b)) (ih Q)

/-! ## Chains with fixed endpoints -/

/-- The elements of the interval `[a, b]`. -/
def itv {S : Type} [PartialOrder S] [Fintype S] (a b : S) : Finset S :=
  Finset.univ.filter fun x => a ≤ x ∧ x ≤ b

theorem mem_itv {S : Type} [PartialOrder S] [Fintype S] {a b x : S} :
    x ∈ itv a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [itv, Finset.mem_filter, Finset.mem_univ, true_and]

theorem ends_of_Zn {S : Type} [PartialOrder S] [Fintype S] {a b : S} {p : ℕ} (σ : BarFlag S p)
    (h : Zn (itv a b) {a, b} (verts σ)) : σ 0 = a ∧ σ (Fin.last p) = b := by
  have ha : a ∈ verts σ := h.2.2 (Finset.mem_insert_self _ _)
  have hb : b ∈ verts σ := h.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨k, hk⟩ := (mem_verts σ a).1 ha
  obtain ⟨l, hl⟩ := (mem_verts σ b).1 hb
  have h0 := mem_itv.1 (h.2.1 ((mem_verts σ _).2 ⟨0, rfl⟩))
  have h1 := mem_itv.1 (h.2.1 ((mem_verts σ _).2 ⟨Fin.last p, rfl⟩))
  exact ⟨le_antisymm (hk ▸ σ.monotone (Fin.zero_le _)) h0.1,
    le_antisymm h1.2 (hl ▸ σ.monotone (Fin.le_last _))⟩

theorem map_bij {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S) {a b c d : S}
    (hab : a ≤ b) (hcd : c ≤ d) (l : a ≤ c) (r : d ≤ b) (hc : c = a) (hd : d = b) (n : ℤ) :
    Function.Bijective ((F.map hab hcd l r).f n) := by
  subst hc hd
  rw [F.map_id]
  exact Function.bijective_id

/-- The structure maps from the value on `[a, b]`. -/
def fromInterval (F : Diagram R S) {a b : S} (hab : a ≤ b) (p : ℕ) (σ : BarFlag S p) :
    flagValue (Diagram.const (F.obj a b hab)) σ ⟶ flagValue F σ :=
  if h : a ≤ σ 0 ∧ σ (Fin.last p) ≤ b then
    F.map hab (σ.monotone (Fin.zero_le _)) h.1 h.2
  else 0

/-- The structure maps of the tensor diagram from the value on a product of intervals. -/
def fromBox (F : Diagram R S) (G : Diagram R T) {a b : S} (hab : a ≤ b) {c d : T} (hcd : c ≤ d)
    (p : ℕ) (σ : BarFlag (S × T) p) :
    flagValue ((Diagram.const (F.obj a b hab)).tensor (Diagram.const (G.obj c d hcd))) σ ⟶
      flagValue (F.tensor G) σ :=
  if h : (a ≤ (σ 0).1 ∧ (σ (Fin.last p)).1 ≤ b) ∧
      (c ≤ (σ 0).2 ∧ (σ (Fin.last p)).2 ≤ d) then
    tensorMap (F.map hab (σ.monotone (Fin.zero_le _)).1 h.1.1 h.1.2)
      (G.map hcd (σ.monotone (Fin.zero_le _)).2 h.2.1 h.2.2)
  else 0

theorem fromInterval_face (F : Diagram R S) {a b : S} (hab : a ≤ b) (p : ℕ)
    (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) (h : Zn (itv a b) {a, b} (verts σ))
    (h' : Zn (itv a b) {a, b} (verts (flagFace σ i))) :
    flagFaceMap (Diagram.const (F.obj a b hab)) σ i ≫ fromInterval F hab p (flagFace σ i) =
      fromInterval F hab (p + 1) σ ≫ flagFaceMap F σ i := by
  have hs := ends_of_Zn σ h
  have hf := ends_of_Zn (flagFace σ i) h'
  have b1 : a ≤ σ 0 ∧ σ (Fin.last (p + 1)) ≤ b := ⟨hs.1.ge, hs.2.le⟩
  have b2 : a ≤ flagFace σ i 0 ∧ flagFace σ i (Fin.last p) ≤ b := ⟨hf.1.ge, hf.2.le⟩
  unfold fromInterval
  rw [dif_pos b1, dif_pos b2]
  refine (Category.id_comp _).trans ?_
  exact (F.map_comp _ _ _ _ _ _ _).symm

theorem fromBox_ends {a b : S} {c d : T} {p : ℕ} (σ : BarFlag (S × T) p)
    (h : pr (Zn (itv a b) {a, b}) (Zn (itv c d) {c, d}) (verts σ)) :
    ((σ 0).1 = a ∧ (σ (Fin.last p)).1 = b) ∧ ((σ 0).2 = c ∧ (σ (Fin.last p)).2 = d) := by
  have mem : ∀ k, σ k ∈ verts σ := fun k => (mem_verts σ _).2 ⟨k, rfl⟩
  refine ⟨?_, ?_⟩
  · have ha : a ∈ (verts σ).image Prod.fst := h.2.1.2.2 (Finset.mem_insert_self _ _)
    have hb : b ∈ (verts σ).image Prod.fst :=
      h.2.1.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 hb
    obtain ⟨k, rfl⟩ := (mem_verts σ x).1 hx
    obtain ⟨l, rfl⟩ := (mem_verts σ y).1 hy
    have h0 := mem_itv.1 (h.2.1.2.1 (Finset.mem_image.2 ⟨_, mem 0, rfl⟩))
    have h1 := mem_itv.1 (h.2.1.2.1 (Finset.mem_image.2 ⟨_, mem (Fin.last p), rfl⟩))
    exact ⟨le_antisymm (hxa ▸ (σ.monotone (Fin.zero_le _)).1) h0.1,
      le_antisymm h1.2 (hyb ▸ (σ.monotone (Fin.le_last _)).1)⟩
  · have ha : c ∈ (verts σ).image Prod.snd := h.2.2.2.2 (Finset.mem_insert_self _ _)
    have hb : d ∈ (verts σ).image Prod.snd :=
      h.2.2.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 hb
    obtain ⟨k, rfl⟩ := (mem_verts σ x).1 hx
    obtain ⟨l, rfl⟩ := (mem_verts σ y).1 hy
    have h0 := mem_itv.1 (h.2.2.2.1 (Finset.mem_image.2 ⟨_, mem 0, rfl⟩))
    have h1 := mem_itv.1 (h.2.2.2.1 (Finset.mem_image.2 ⟨_, mem (Fin.last p), rfl⟩))
    exact ⟨le_antisymm (hxa ▸ (σ.monotone (Fin.zero_le _)).2) h0.1,
      le_antisymm h1.2 (hyb ▸ (σ.monotone (Fin.le_last _)).2)⟩

theorem fromBox_face (F : Diagram R S) (G : Diagram R T) {a b : S} (hab : a ≤ b) {c d : T}
    (hcd : c ≤ d) (p : ℕ) (σ : BarFlag (S × T) (p + 1)) (i : Fin (p + 2))
    (h : pr (Zn (itv a b) {a, b}) (Zn (itv c d) {c, d}) (verts σ))
    (h' : pr (Zn (itv a b) {a, b}) (Zn (itv c d) {c, d}) (verts (flagFace σ i))) :
    flagFaceMap ((Diagram.const (F.obj a b hab)).tensor (Diagram.const (G.obj c d hcd))) σ i ≫
        fromBox F G hab hcd p (flagFace σ i) =
      fromBox F G hab hcd (p + 1) σ ≫ flagFaceMap (F.tensor G) σ i := by
  have hs := fromBox_ends σ h
  have hf := fromBox_ends (flagFace σ i) h'
  have b1 : (a ≤ (σ 0).1 ∧ (σ (Fin.last (p + 1))).1 ≤ b) ∧
      (c ≤ (σ 0).2 ∧ (σ (Fin.last (p + 1))).2 ≤ d) :=
    ⟨⟨hs.1.1.ge, hs.1.2.le⟩, ⟨hs.2.1.ge, hs.2.2.le⟩⟩
  have b2 : (a ≤ (flagFace σ i 0).1 ∧ (flagFace σ i (Fin.last p)).1 ≤ b) ∧
      (c ≤ (flagFace σ i 0).2 ∧ (flagFace σ i (Fin.last p)).2 ≤ d) :=
    ⟨⟨hf.1.1.ge, hf.1.2.le⟩, ⟨hf.2.1.ge, hf.2.2.le⟩⟩
  have c1 : flagFaceMap ((Diagram.const (F.obj a b hab)).tensor
      (Diagram.const (G.obj c d hcd))) σ i = 𝟙 _ :=
    tensorMap_id (F.obj a b hab) (G.obj c d hcd)
  unfold fromBox
  rw [dif_pos b1, dif_pos b2, c1]
  refine (Category.id_comp _).trans ?_
  refine Eq.trans ?_ (tensorMap_comp _ _ _ _)
  rw [F.map_comp, G.map_comp]

theorem fromBox_bij (F : Diagram R S) (G : Diagram R T) {a b : S} (hab : a ≤ b) {c d : T}
    (hcd : c ≤ d) (p : ℕ) (σ : BarFlag (S × T) p)
    (h : pr (Zn (itv a b) {a, b}) (Zn (itv c d) {c, d}) (verts σ)) (n : ℤ) :
    Function.Bijective ((fromBox F G hab hcd p σ).f n) := by
  have hs := fromBox_ends σ h
  have b1 : (a ≤ (σ 0).1 ∧ (σ (Fin.last p)).1 ≤ b) ∧
      (c ≤ (σ 0).2 ∧ (σ (Fin.last p)).2 ≤ d) :=
    ⟨⟨hs.1.1.ge, hs.1.2.le⟩, ⟨hs.2.1.ge, hs.2.2.le⟩⟩
  unfold fromBox
  rw [dif_pos b1]
  exact tmap_bij _ _ (fun m => map_bij F _ _ _ _ hs.1.1 hs.1.2 m)
    (fun m => map_bij G _ _ _ _ hs.2.1 hs.2.2 m) n

/-- On chains with fixed endpoints the Eilenberg–Zilber map is a quasi-isomorphism. -/
theorem E_box (F : Diagram R S) (G : Diagram R T) {a b : S} (hab : a ≤ b) {c d : T}
    (hcd : c ≤ d) :
    E F G (Zn (itv a b) {a, b}) (Zn (itv c d) {c, d}) (cvx_Zn _ _) (cvx_Zn _ _) := by
  set YS : Finset S → Prop := Zn (itv a b) {a, b} with hYS
  set ZT : Finset T → Prop := Zn (itv c d) {c, d} with hZT
  have cY : Cvx YS := cvx_Zn _ _
  have cZ : Cvx ZT := cvx_Zn _ _
  set M := F.obj a b hab with hM
  set N := G.obj c d hcd with hN
  have eF : ∀ (p : ℕ) (σ : BarFlag S (p + 1)) (i : Fin (p + 2)), YS (verts σ) →
      YS (verts (flagFace σ i)) →
        flagFaceMap (Diagram.const M) σ i ≫ fromInterval F hab p (flagFace σ i) =
          fromInterval F hab (p + 1) σ ≫ flagFaceMap F σ i :=
    fun p σ i h h' => fromInterval_face F hab p σ i h h'
  have eG : ∀ (p : ℕ) (σ : BarFlag T (p + 1)) (i : Fin (p + 2)), ZT (verts σ) →
      ZT (verts (flagFace σ i)) →
        flagFaceMap (Diagram.const N) σ i ≫ fromInterval G hcd p (flagFace σ i) =
          fromInterval G hcd (p + 1) σ ≫ flagFaceMap G σ i :=
    fun p σ i h h' => fromInterval_face G hcd p σ i h h'
  have eB : ∀ (p : ℕ) (σ : BarFlag (S × T) (p + 1)) (i : Fin (p + 2)), pr YS ZT (verts σ) →
      pr YS ZT (verts (flagFace σ i)) →
        flagFaceMap ((Diagram.const M).tensor (Diagram.const N)) σ i ≫
            fromBox F G hab hcd p (flagFace σ i) =
          fromBox F G hab hcd (p + 1) σ ≫ flagFaceMap (F.tensor G) σ i :=
    fun p σ i h h' => fromBox_face F G hab hcd p σ i h h'
  have bF : ∀ (p : ℕ) (σ : BarFlag S p), YS (verts σ) → ∀ n,
      Function.Bijective ((fromInterval F hab p σ).f n) := by
    intro p σ h n
    have hs := ends_of_Zn σ h
    have b1 : a ≤ σ 0 ∧ σ (Fin.last p) ≤ b := ⟨hs.1.ge, hs.2.le⟩
    unfold fromInterval
    rw [dif_pos b1]
    exact map_bij F _ _ _ _ hs.1 hs.2 n
  have bG : ∀ (p : ℕ) (σ : BarFlag T p), ZT (verts σ) → ∀ n,
      Function.Bijective ((fromInterval G hcd p σ).f n) := by
    intro p σ h n
    have hs := ends_of_Zn σ h
    have b1 : c ≤ σ 0 ∧ σ (Fin.last p) ≤ d := ⟨hs.1.ge, hs.2.le⟩
    unfold fromInterval
    rw [dif_pos b1]
    exact map_bij G _ _ _ _ hs.1 hs.2 n
  set αF := restrictMap (Diagram.const M) F YS (fromInterval F hab) cY eF with hαF
  set αG := restrictMap (Diagram.const N) G ZT (fromInterval G hcd) cZ eG with hαG
  set β := restrictMap ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
    (fromBox F G hab hcd) (cvx_pr cY cZ) eB with hβ
  have compat : ∀ (n i j : ℤ) (h : i + j = n)
      (g1 : flagSum (Diagram.const (S := S) M) i) (g2 : flagSum (Diagram.const (S := T) N) j),
      ezBilin F G n i j h
          (phi (Diagram.const M) F YS (fromInterval F hab) i (proj (Diagram.const M) YS i g1))
          (phi (Diagram.const N) G ZT (fromInterval G hcd) j (proj (Diagram.const N) ZT j g2)) =
        phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
          (fromBox F G hab hcd) n
          (ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h
            (proj (Diagram.const M) YS i g1) (proj (Diagram.const N) ZT j g2)) := by
    intro n i j h g1 g2
    have key : (ezBilin F G n i j h).compl₁₂
          ((phi (Diagram.const M) F YS (fromInterval F hab) i).comp
            (proj (Diagram.const M) YS i))
          ((phi (Diagram.const N) G ZT (fromInterval G hcd) j).comp
            (proj (Diagram.const N) ZT j)) =
        ((ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h).compr₂
          (phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
            (fromBox F G hab hcd) n)).compl₁₂ (proj (Diagram.const M) YS i)
              (proj (Diagram.const N) ZT j) := by
      refine sum_ext _ fun p σ v => sum_ext _ fun q τ w => ?_
      simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply]
      rw [proj_gen, proj_gen]
      by_cases hσ : YS (verts σ)
      swap
      · rw [if_neg hσ]
        rw [map_zero (phi (Diagram.const M) F YS (fromInterval F hab) i),
          LinearMap.map_zero (ezBilin F G n i j h), LinearMap.zero_apply,
          LinearMap.map_zero (ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N)
            n i j h), LinearMap.zero_apply,
          map_zero (phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
            (fromBox F G hab hcd) n)]
      by_cases hτ : ZT (verts τ)
      swap
      · rw [if_neg hτ]
        rw [map_zero (phi (Diagram.const N) G ZT (fromInterval G hcd) j),
          LinearMap.map_zero (ezBilin F G n i j h _),
          LinearMap.map_zero (ezBilin (Diagram.const (S := S) M) (Diagram.const (S := T) N)
            n i j h _),
          map_zero (phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
            (fromBox F G hab hcd) n)]
      rw [if_pos hσ, if_pos hτ, phi_gen, phi_gen, if_pos hσ, if_pos hτ]
      have h' : i + (p : ℤ) + (j + (q : ℤ)) = n + ((p + q : ℕ) : ℤ) := by
        push_cast
        omega
      have e1 := (ez_gen F G n i j h σ τ
        ((fromInterval F hab p σ).f (i + (p : ℤ)) v)
        ((fromInterval G hcd q τ).f (j + (q : ℤ)) w)).trans
        (ez_term F G n i j h σ τ _ _ h')
      have e2 := (ez_gen (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h σ τ v
        w).trans (ez_term (Diagram.const (S := S) M) (Diagram.const (S := T) N) n i j h σ τ v w h')
      refine e1.trans (Eq.trans ?_ (congrArg (phi ((Diagram.const M).tensor (Diagram.const N))
        (F.tensor G) (pr YS ZT) (fromBox F G hab hcd) n) e2).symm)
      rw [map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [map_smul]
      refine congrArg _ ?_
      have hρ : pr YS ZT (verts (π.flag σ τ)) := by
        refine ⟨chn_verts _, ?_, ?_⟩
        · rw [verts_fst]
          exact hσ
        · rw [verts_snd]
          exact hτ
      have hs := ends_of_Zn σ hσ
      have ht := ends_of_Zn τ hτ
      have hb := fromBox_ends (π.flag σ τ) hρ
      have b1 : a ≤ σ 0 ∧ σ (Fin.last p) ≤ b := ⟨hs.1.ge, hs.2.le⟩
      have b2 : c ≤ τ 0 ∧ τ (Fin.last q) ≤ d := ⟨ht.1.ge, ht.2.le⟩
      have b3 : (a ≤ (π.flag σ τ 0).1 ∧ (π.flag σ τ (Fin.last (p + q))).1 ≤ b) ∧
          (c ≤ (π.flag σ τ 0).2 ∧ (π.flag σ τ (Fin.last (p + q))).2 ≤ d) :=
        ⟨⟨hb.1.1.ge, hb.1.2.le⟩, ⟨hb.2.1.ge, hb.2.2.le⟩⟩
      have tc : term (Diagram.const (S := S) M) (Diagram.const (S := T) N) (σ 0, τ 0)
          (σ (Fin.last p), τ (Fin.last q)) (ends_le σ τ) (i + (p : ℤ)) (j + (q : ℤ)) v w (p + q)
          (π.flag σ τ) (flag_lo π σ τ) (flag_hi π σ τ) n h' =
          genT M N (p + q) n (π.flag σ τ)
            (tensorIn M N (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) h' (v ⊗ₜ[R] w)) :=
        term_const M N _ _ _ _ _ v w _ _ _ _ _ h'
      rw [tc]
      refine Eq.trans ?_ ((phi_gen ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G)
        (pr YS ZT) (fromBox F G hab hcd) (p + q) n (π.flag σ τ) _).trans (if_pos hρ)).symm
      refine congrArg (fun z => gen (F.tensor G) (p + q) n (π.flag σ τ) z) ?_
      have eb : (fromBox F G hab hcd (p + q) (π.flag σ τ)).f (n + ((p + q : ℕ) : ℤ))
          (tensorIn M N (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) h' (v ⊗ₜ[R] w)) =
          tensorIn (F.obj (π.flag σ τ 0).1 (π.flag σ τ (Fin.last (p + q))).1
              ((π.flag σ τ).monotone (Fin.zero_le _)).1)
            (G.obj (π.flag σ τ 0).2 (π.flag σ τ (Fin.last (p + q))).2
              ((π.flag σ τ).monotone (Fin.zero_le _)).2)
            (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) h'
            ((F.map hab ((π.flag σ τ).monotone (Fin.zero_le _)).1 b3.1.1 b3.1.2).f
                (i + (p : ℤ)) v ⊗ₜ[R]
              (G.map hcd ((π.flag σ τ).monotone (Fin.zero_le _)).2 b3.2.1 b3.2.2).f
                (j + (q : ℤ)) w) := by
        unfold fromBox
        rw [dif_pos b3]
        exact tensorMapAux_in _ _ _ _ _ _ _ _
      refine Eq.trans ?_ eb.symm
      refine (tensorMapAux_in _ _ _ _ _ _ _ _).trans ?_
      refine congrArg₂ (fun x y => tensorIn _ _ (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ))
        (j + (q : ℤ)) h' (x ⊗ₜ[R] y)) ?_ ?_
      · unfold fromInterval
        rw [dif_pos b1]
        exact congrArg (fun f : M ⟶ F.obj (π.flag σ τ 0).1 (π.flag σ τ (Fin.last (p + q))).1
            ((π.flag σ τ).monotone (Fin.zero_le _)).1 => f.f (i + (p : ℤ)) v)
          (F.map_comp _ _ _ _ _ _ _)
      · unfold fromInterval
        rw [dif_pos b2]
        exact congrArg (fun f : N ⟶ G.obj (π.flag σ τ 0).2 (π.flag σ τ (Fin.last (p + q))).2
            ((π.flag σ τ).monotone (Fin.zero_le _)).2 => f.f (j + (q : ℤ)) w)
          (G.map_comp _ _ _ _ _ _ _)
    exact LinearMap.congr_fun (LinearMap.congr_fun key g1) g2
  have full : ∀ (n : ℤ) (z : tensorTerm (resCx (Diagram.const (S := S) M) YS cY)
        (resCx (Diagram.const (S := T) N) ZT cZ) n),
      ezMap F G n (tlin (A := totalDiagram (Diagram.const (S := S) M))
          (B := totalDiagram (Diagram.const (S := T) N)) (A' := totalDiagram F)
          (B' := totalDiagram G) (fun i => phi (Diagram.const M) F YS (fromInterval F hab) i)
          (fun j => phi (Diagram.const N) G ZT (fromInterval G hcd) j) n
          (tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n z)) =
        phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
          (fromBox F G hab hcd) n (ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n
            (tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n z)) := by
    intro n z
    have key : (ezMap F G n).comp ((tlin (A := totalDiagram (Diagram.const (S := S) M))
          (B := totalDiagram (Diagram.const (S := T) N)) (A' := totalDiagram F)
          (B' := totalDiagram G) (fun i => phi (Diagram.const M) F YS (fromInterval F hab) i)
          (fun j => phi (Diagram.const N) G ZT (fromInterval G hcd) j) n).comp
          (tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n)) =
        (phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
          (fromBox F G hab hcd) n).comp
          ((ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n).comp
            (tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n)) := by
      refine tensor_ext fun i j h x y => ?_
      set a' := val (Diagram.const (S := S) M) YS cY i x with ha'
      set b' := val (Diagram.const (S := T) N) ZT cZ j y with hb'
      have pa : proj (Diagram.const (S := S) M) YS i a' = a' := proj_val _ cY i x
      have pb : proj (Diagram.const (S := T) N) ZT j b' = b' := proj_val _ cZ j y
      have e1 : tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n
          (tensorIn (resCx (Diagram.const (S := S) M) YS cY)
            (resCx (Diagram.const (S := T) N) ZT cZ) n i j h (x ⊗ₜ[R] y)) =
          tensorIn (totalDiagram (Diagram.const (S := S) M))
            (totalDiagram (Diagram.const (S := T) N)) n i j h (a' ⊗ₜ[R] b') :=
        tlin_in _ _ _ _ _ _ _ _
      simp only [LinearMap.comp_apply]
      rw [e1]
      have e2 : tlin (A := totalDiagram (Diagram.const (S := S) M))
            (B := totalDiagram (Diagram.const (S := T) N)) (A' := totalDiagram F)
            (B' := totalDiagram G) (fun i => phi (Diagram.const M) F YS (fromInterval F hab) i)
            (fun j => phi (Diagram.const N) G ZT (fromInterval G hcd) j) n
            (tensorIn (totalDiagram (Diagram.const (S := S) M))
              (totalDiagram (Diagram.const (S := T) N)) n i j h (a' ⊗ₜ[R] b')) =
          tensorIn (totalDiagram F) (totalDiagram G) n i j h
            (phi (Diagram.const M) F YS (fromInterval F hab) i a' ⊗ₜ[R]
              phi (Diagram.const N) G ZT (fromInterval G hcd) j b') :=
        tlin_in _ _ _ _ _ _ _ _
      rw [e2, ez_bil]
      refine Eq.trans ?_ (congrArg _ (ez_bil (Diagram.const (S := S) M)
        (Diagram.const (S := T) N) n i j h a' b')).symm
      have := compat n i j h a' b'
      rwa [pa, pb] at this
    exact LinearMap.congr_fun key z
  refine cx_transfer (ezY (Diagram.const M) (Diagram.const N) YS ZT cY cZ)
    (ezY F G YS ZT cY cZ) (tensorMap αF αG) β
    (tmap_bij _ _ (restrictMap_bij _ _ _ _ eF cY bF) (restrictMap_bij _ _ _ _ eG cZ bG))
    (restrictMap_bij _ _ _ _ eB (cvx_pr cY cZ)
      (fun p σ h n => fromBox_bij F G hab hcd p σ h n)) (fun n z => ?_)
    (E_const_box M N (itv a b) {a, b} {c, d} (itv c d))
  apply val_inj (F.tensor G) (cvx_pr cY cZ)
  refine (val_ezY F G YS ZT cY cZ n _).trans ?_
  have v1 : val (F.tensor G) (pr YS ZT) (cvx_pr cY cZ) n (β.f n
      ((ezY (Diagram.const M) (Diagram.const N) YS ZT cY cZ).f n z)) =
      phi ((Diagram.const M).tensor (Diagram.const N)) (F.tensor G) (pr YS ZT)
        (fromBox F G hab hcd) n (ezMap (Diagram.const (S := S) M) (Diagram.const (S := T) N) n
          (tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n z)) := by
    refine (val_restrictMap _ _ _ _ eB (cvx_pr cY cZ) n _).trans (congrArg _ ?_)
    exact val_ezY _ _ _ _ cY cZ n z
  have v2 : tval F G YS ZT cY cZ n ((tensorMap αF αG).f n z) =
      tlin (A := totalDiagram (Diagram.const (S := S) M))
        (B := totalDiagram (Diagram.const (S := T) N)) (A' := totalDiagram F)
        (B' := totalDiagram G) (fun i => phi (Diagram.const M) F YS (fromInterval F hab) i)
        (fun j => phi (Diagram.const N) G ZT (fromInterval G hcd) j) n
        (tval (Diagram.const M) (Diagram.const N) YS ZT cY cZ n z) := by
    rw [tmap_eq]
    unfold tval
    rw [tlin_tlin, tlin_tlin]
    exact tlin_congr (fun i x => val_restrictMap _ _ _ _ eF cY i x)
      (fun j y => val_restrictMap _ _ _ _ eG cZ j y) n z
  rw [v1, v2]
  exact full n z

/-! ## Assembling the intervals -/

/-- Chains whose endpoints form one of the intervals in `I`. -/
def YI {S : Type} [PartialOrder S] [Fintype S] (I : Finset (S × S)) (s : Finset S) : Prop :=
  ∃ i ∈ I, Zn (itv i.1 i.2) {i.1, i.2} s

/-- A set of intervals closed under taking subintervals. -/
def Closed {S : Type} [PartialOrder S] (I : Finset (S × S)) : Prop :=
  ∀ i ∈ I, i.1 ≤ i.2 ∧ ∀ k : S × S, i.1 ≤ k.1 → k.1 ≤ k.2 → k.2 ≤ i.2 → k ∈ I

theorem cvx_YI {S : Type} [PartialOrder S] [Fintype S] {I : Finset (S × S)} (hI : Closed I) :
    Cvx (YI I) := by
  intro s t u hst htu hs hu
  obtain ⟨_, _, hs⟩ := hs
  obtain ⟨j, hj, hu⟩ := hu
  have ct : Chn t := hu.1.mono (hs.1.1.mono hst) htu
  obtain ⟨lo, hlo, hi, hhi, ends⟩ := ct.ends
  have h1 := mem_itv.1 (hu.2.1 (htu hlo))
  have h2 := mem_itv.1 (hu.2.1 (htu hhi))
  refine ⟨(lo, hi), (hI j hj).2 (lo, hi) h1.1 (ends hi hhi).1 h2.2, ct,
    fun x hx => mem_itv.2 (ends x hx), ?_⟩
  exact Finset.insert_subset hlo (Finset.singleton_subset_iff.2 hhi)

theorem interval_max {S : Type} [PartialOrder S] [Fintype S] {I : Finset (S × S)} (hI : Closed I)
    {i : S × S} (hi : i ∈ I) (hmax : ∀ l ∈ I, (itv l.1 l.2).card ≤ (itv i.1 i.2).card)
    (l : S × S) (hl : l ∈ I) (h1 : l.1 ≤ i.1) (h2 : i.2 ≤ l.2) : l = i := by
  have sub : itv i.1 i.2 ⊆ itv l.1 l.2 := fun x hx =>
    mem_itv.2 ⟨h1.trans (mem_itv.1 hx).1, (mem_itv.1 hx).2.trans h2⟩
  have eq := Finset.eq_of_subset_of_card_le sub (hmax l hl)
  have m1 : l.1 ∈ itv i.1 i.2 := by
    rw [eq]
    exact mem_itv.2 ⟨le_rfl, (hI l hl).1⟩
  have m2 : l.2 ∈ itv i.1 i.2 := by
    rw [eq]
    exact mem_itv.2 ⟨(hI l hl).1, le_rfl⟩
  exact Prod.ext (le_antisymm h1 (mem_itv.1 m1).1) (le_antisymm (mem_itv.1 m2).2 h2)

theorem interval_split {S : Type} [PartialOrder S] [Fintype S] {I : Finset (S × S)}
    (hI : Closed I) (hne : I.Nonempty) :
    ∃ i ∈ I, Closed (I.erase i) ∧
      Dec (YI (I.erase i)) (Zn (itv i.1 i.2) {i.1, i.2}) (YI I) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image I (fun i => (itv i.1 i.2).card) hne
  have big := interval_max hI hi hmax
  have closed : Closed (I.erase i) := by
    intro l hl'
    obtain ⟨hli, hlI⟩ := Finset.mem_erase.1 hl'
    refine ⟨(hI l hlI).1, fun k k1 k2 k3 =>
      Finset.mem_erase.2 ⟨fun e => ?_, (hI l hlI).2 k k1 k2 k3⟩⟩
    exact hli (big l hlI (e ▸ k1) (e ▸ k3))
  have ends : ∀ (s : Finset S) (k : S × S), Zn (itv k.1 k.2) {k.1, k.2} s →
      k.1 ∈ s ∧ k.2 ∈ s := fun s k h =>
    ⟨h.2.2 (Finset.mem_insert_self _ _),
      h.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have covers : ∀ (s t : Finset S) (l : S × S), l ∈ I → Zn (itv l.1 l.2) {l.1, l.2} s →
      t ⊆ s → Zn (itv i.1 i.2) {i.1, i.2} t → l = i := by
    intro s t l hl hs hts ht
    have h1 := mem_itv.1 (hs.2.1 (hts (ends t i ht).1))
    have h2 := mem_itv.1 (hs.2.1 (hts (ends t i ht).2))
    exact big l hl h1.1 h2.2
  refine ⟨i, hi, closed, fun s => ⟨fun h => ?_, fun h => ?_⟩, fun s h h' => ?_,
    fun s t hts h ht => ?_⟩
  · obtain ⟨l, hl, hs⟩ := h
    by_cases e : l = i
    · exact Or.inr (e ▸ hs)
    · exact Or.inl ⟨l, Finset.mem_erase.2 ⟨e, hl⟩, hs⟩
  · rcases h with ⟨l, hl, hs⟩ | hs
    · exact ⟨l, (Finset.mem_erase.1 hl).2, hs⟩
    · exact ⟨i, hi, hs⟩
  · obtain ⟨l, hl', hs⟩ := h
    obtain ⟨hli, hlI⟩ := Finset.mem_erase.1 hl'
    exact hli (covers s s l hlI hs (Finset.Subset.refl _) h')
  · obtain ⟨l, hl', hs⟩ := h
    obtain ⟨hli, hlI⟩ := Finset.mem_erase.1 hl'
    obtain ⟨k, hk, ht⟩ := ht
    refine ⟨k, Finset.mem_erase.2 ⟨fun e => ?_, hk⟩, ht⟩
    exact hli (covers s t l hlI hs hts (e ▸ ht))

theorem E_left (F : Diagram R S) (G : Diagram R T) (Z : Finset T → Prop) (hZ : Cvx Z)
    (hE : ∀ a b : S, a ≤ b → E F G (Zn (itv a b) {a, b}) Z (cvx_Zn _ _) hZ)
    (I : Finset (S × S)) (hI : Closed I) : E F G (YI I) Z (cvx_YI hI) hZ := by
  suffices key : ∀ (n : ℕ) (I : Finset (S × S)), I.card = n → ∀ hI : Closed I,
      E F G (YI I) Z (cvx_YI hI) hZ from key _ I rfl hI
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I hn hI
    by_cases hI0 : I = ∅
    · refine E_empty _ _ _ _ _ _ fun s h => ?_
      obtain ⟨i, hi, _⟩ := h
      rw [hI0] at hi
      exact Finset.not_mem_empty _ hi
    obtain ⟨i, hi, closed, d⟩ := interval_split hI (Finset.nonempty_iff_ne_empty.2 hI0)
    have lt : (I.erase i).card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hi
    exact E_midL F G (cvx_YI closed) (cvx_Zn _ _) (cvx_YI hI) hZ d (ih _ lt _ rfl closed)
      (hE _ _ (hI i hi).1)

theorem E_right (F : Diagram R S) (G : Diagram R T) (Y : Finset S → Prop) (hY : Cvx Y)
    (hE : ∀ c d : T, c ≤ d → E F G Y (Zn (itv c d) {c, d}) hY (cvx_Zn _ _))
    (J : Finset (T × T)) (hJ : Closed J) : E F G Y (YI J) hY (cvx_YI hJ) := by
  suffices key : ∀ (n : ℕ) (J : Finset (T × T)), J.card = n → ∀ hJ : Closed J,
      E F G Y (YI J) hY (cvx_YI hJ) from key _ J rfl hJ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro J hn hJ
    by_cases hJ0 : J = ∅
    · refine E_empty_right _ _ _ _ _ _ fun s h => ?_
      obtain ⟨i, hi, _⟩ := h
      rw [hJ0] at hi
      exact Finset.not_mem_empty _ hi
    obtain ⟨j, hj, closed, d⟩ := interval_split hJ (Finset.nonempty_iff_ne_empty.2 hJ0)
    have lt : (J.erase j).card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hj
    exact E_midR F G (cvx_YI closed) (cvx_Zn _ _) (cvx_YI hJ) hY d (ih _ lt _ rfl closed)
      (hE _ _ (hJ j hj).1)

/-- The restricted complex on all chains is the whole total complex. -/
def fullVal {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S) (Y : Finset S → Prop)
    (hY : Cvx Y) (h : ∀ (p : ℕ) (σ : BarFlag S p), Y (verts σ)) :
    resCx F Y hY ⟶ totalDiagram F where
  f q := ModuleCat.ofHom (val F Y hY q)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (totalDiagram F).d i (i + 1) (val F Y hY i x) =
      val F Y hY (i + 1) ((resCx F Y hY).d i (i + 1) x)
    rw [val_d, totalDiagram_d, proj_true F h]
    rfl

theorem fullVal_bij {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S)
    (Y : Finset S → Prop) (hY : Cvx Y) (h : ∀ (p : ℕ) (σ : BarFlag S p), Y (verts σ)) (q : ℤ) :
    Function.Bijective ((fullVal F Y hY h).f q) := by
  refine ⟨fun x y e => val_inj F hY q e, fun y => ⟨res F Y hY q y, ?_⟩⟩
  change val F Y hY q (res F Y hY q y) = y
  rw [val_res, proj_true F h]

theorem chn_image {A B : Type} [PartialOrder A] [Fintype A] [PartialOrder B] [Fintype B]
    (f : A → B) (hf : Monotone f) (s : Finset A) (h : Chn s) : Chn (s.image f) := by
  obtain ⟨x, hx⟩ := h.1
  refine ⟨⟨f x, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩, fun a ha b hb _ => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
  by_cases huv : u = v
  · subst huv
    exact Or.inl le_rfl
  rcases h.2 hu hv huv with c | c
  exacts [Or.inl (hf c), Or.inr (hf c)]

theorem ezArrow_cx (F : Diagram R S) (G : Diagram R T) (hc : EZCommutes F G) :
    CX (ezArrow hc) := by
  set I : Finset (S × S) := Finset.univ.filter fun i => i.1 ≤ i.2 with hIdef
  set J : Finset (T × T) := Finset.univ.filter fun i => i.1 ≤ i.2 with hJdef
  have memI : ∀ k : S × S, k ∈ I ↔ k.1 ≤ k.2 := fun k => by
    simp only [hIdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have memJ : ∀ k : T × T, k ∈ J ↔ k.1 ≤ k.2 := fun k => by
    simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hI : Closed I := fun i hi => ⟨(memI i).1 hi, fun k _ hk _ => (memI k).2 hk⟩
  have hJ : Closed J := fun i hi => ⟨(memJ i).1 hi, fun k _ hk _ => (memJ k).2 hk⟩
  have fullI : ∀ s : Finset S, Chn s → YI I s := by
    intro s hs
    obtain ⟨lo, hlo, hi, hhi, ends⟩ := hs.ends
    exact ⟨(lo, hi), (memI _).2 (ends hi hhi).1, hs, fun x hx => mem_itv.2 (ends x hx),
      Finset.insert_subset hlo (Finset.singleton_subset_iff.2 hhi)⟩
  have fullJ : ∀ s : Finset T, Chn s → YI J s := by
    intro s hs
    obtain ⟨lo, hlo, hi, hhi, ends⟩ := hs.ends
    exact ⟨(lo, hi), (memJ _).2 (ends hi hhi).1, hs, fun x hx => mem_itv.2 (ends x hx),
      Finset.insert_subset hlo (Finset.singleton_subset_iff.2 hhi)⟩
  have all : E F G (YI I) (YI J) (cvx_YI hI) (cvx_YI hJ) :=
    E_right F G (YI I) (cvx_YI hI)
      (fun c d hcd => E_left F G _ (cvx_Zn _ _) (fun a b hab => E_box F G hab hcd) I hI) J hJ
  have aS : ∀ (p : ℕ) (σ : BarFlag S p), YI I (verts σ) := fun _ σ => fullI _ (chn_verts σ)
  have aT : ∀ (p : ℕ) (σ : BarFlag T p), YI J (verts σ) := fun _ σ => fullJ _ (chn_verts σ)
  have aB : ∀ (p : ℕ) (σ : BarFlag (S × T) p), pr (YI I) (YI J) (verts σ) := fun _ σ =>
    ⟨chn_verts σ, fullI _ (chn_image _ monotone_fst _ (chn_verts σ)),
      fullJ _ (chn_image _ monotone_snd _ (chn_verts σ))⟩
  refine cx_transfer (ezY F G (YI I) (YI J) (cvx_YI hI) (cvx_YI hJ)) (ezArrow hc)
    (tensorMap (fullVal F (YI I) (cvx_YI hI) aS) (fullVal G (YI J) (cvx_YI hJ) aT))
    (fullVal (F.tensor G) (pr (YI I) (YI J)) (cvx_pr (cvx_YI hI) (cvx_YI hJ)) aB)
    (tmap_bij _ _ (fullVal_bij _ _ _ _) (fullVal_bij _ _ _ _)) (fullVal_bij _ _ _ _)
    (fun n z => ?_) all
  change ezMap F G n ((tensorMap (fullVal F (YI I) (cvx_YI hI) aS)
      (fullVal G (YI J) (cvx_YI hJ) aT)).f n z) =
    val (F.tensor G) (pr (YI I) (YI J)) (cvx_pr (cvx_YI hI) (cvx_YI hJ)) n
      ((ezY F G (YI I) (YI J) (cvx_YI hI) (cvx_YI hJ)).f n z)
  rw [val_ezY, tmap_eq]
  rfl

end Induct

end ImplicitAtlas.Full.XP.EZQ

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA

/-- The diagram Eilenberg–Zilber arrow is a quasi-isomorphism for all homotopy diagrams over finite
posets and every commutative coefficient ring. -/
theorem diagram_ez_quasiiso_proved :
    ∀ (R : Type) [CommRing R] (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T]
      [Fintype T], EZQuasiIsoStatement R S T := by
  intro R _ S T _ _ _ _ F G
  exact ⟨diagram_ez_commutes_proved R S T F G,
    EZQ.quasiIso_of_cx (EZQ.ezArrow_cx F G (diagram_ez_commutes_proved R S T F G))⟩

end ImplicitAtlas.Full.XP
