import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Basic

/-!
The cross product of a relief cycle with a normal chain, with its point values at
**all** interior points of the new chart (not only on the zero slice).  The argument is the one
of `SheafCross.exists_cross_cycle` (Pardon, arXiv:1309.2370v6, Def. 4.1.3, A.6, Remark 4.2.2).
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Full.GA.Impl.BoundaryExact
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3200000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

theorem eqToHom_hh {R : Type} [CommRing R] {L L' : ModuleCat.{0} R} (h : L = L') (v : L') :
    (eqToHom h).hom ((eqToHom h.symm).hom v) = v := by
  subst h
  rfl

theorem castPt_castPt {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] (y : Y) {m n : ℕ}
    (h : m = n) (h' : n = m) (v : pointH R y m) : castPt R y h' (castPt R y h v) = v := by
  subst h
  rfl

theorem cross_value (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R) {U V : Type}
    [TopologicalSpace U] [TopologicalSpace V] (q : U) (t : V) {p p' m n : ℕ} (hp : p = p')
    (hpm : p' + m = n) (hn : n = p + m) (α : pointH R q p) (a : singularChain R U p')
    (ha : RelC R ({q}ᶜ : Set U) p' a) (hα : castPt R q hp α = cl R ({q}ᶜ : Set U) p' a)
    (e : singularChain R V m) (he : RelC R ({t}ᶜ : Set V) m e) :
    cl R ({(q, t)}ᶜ : Set (U × V)) n (sh R p' m n hpm a e) =
      castPt R (q, t) hn.symm (pointCross R l q t p m (α ⊗ₜ[R] cl R ({t}ᶜ) m e)) := by
  subst hp
  subst hpm
  have hα' : α = cl R ({q}ᶜ : Set U) p a := hα
  rw [hα']
  exact (pointCross_cl R l q t p m a e ha he).2.symm

theorem cross_value_cast (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R) {U V : Type}
    [TopologicalSpace U] [TopologicalSpace V] (q : U) (t : V) {p p' m n n' : ℕ} (hp : p = p')
    (hpm : p' + m = n) (hnn : n = n') (hn : n' = p + m) (α : pointH R q p)
    (a : singularChain R U p')
    (ha : RelC R ({q}ᶜ : Set U) p' a) (hα : castPt R q hp α = cl R ({q}ᶜ : Set U) p' a)
    (e : singularChain R V m) (he : RelC R ({t}ᶜ : Set V) m e) :
    castPt R (q, t) hnn (cl R ({(q, t)}ᶜ : Set (U × V)) n (sh R p' m n hpm a e)) =
      castPt R (q, t) hn.symm (pointCross R l q t p m (α ⊗ₜ[R] cl R ({t}ᶜ) m e)) := by
  subst hnn
  exact cross_value R l q t hp hpm hn α a ha hα e he

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]

theorem cross_cycle_all (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y0 : A.Regular I) (z0 : A.Regular J) (c : NormalModel A I J y0 z0)
    (K : ImplicitAtlas.KSet (A.Regular I))
    (D : Set (E A.lab (J \ I))) (hDc : IsCompact D) (h0D : (0 : E A.lab (J \ I)) ∈ interior D)
    (e : singularChain R (E A.lab (J \ I)) (dimE A.lab (J \ I)))
    (heD : RelC R Dᶜ (dimE A.lab (J \ I)) e)
    (K1 : Set (A.Regular I)) (hK1c : IsCompact K1) (hyK1 : y0 ∈ interior K1) (hK1K : K1 ⊆ K.1)
    (hKD : K1 ×ˢ D ⊆ c.chart.target) :
    ∃ K' : ImplicitAtlas.KSet (A.Regular J), z0 ∈ interior K'.1 ∧
      (∀ w ∈ K'.1, w ∈ c.chart.source ∧ (c.chart w).1 ∈ K.1 ∧ (c.chart w).2 ∈ D) ∧
      ∀ cyc : ReliefCycle A I R K, ∃ cyc' : ReliefCycle A J R K',
        (∀ (y : A.Regular I) (w : A.Regular J)
          (p : ImplicitAtlas.Full.GA.Foot A.transitions I J w.val y.val)
          (c' : NormalModel A I J y w),
          c'.chart = c.chart → ∀ (hw : w ∈ K'.1) (hy : y ∈ K.1)
            (a : chartLine A I y R), cyc.Represents y hy a →
              cyc'.Represents w hw
                ((chartDecomposition A R u I J h y w p c').symm (a ⊗ₜ[R]
                  (cl R ({(0 : E A.lab (J \ I))}ᶜ) (dimE A.lab (J \ I)) e :
                    ObsLine A.lab (J \ I) R)))) ∧
        (∀ (w : A.Regular J) (hw : w ∈ K'.1) (hs : w ∈ c.chart.source)
          (bw : w.val ∉ A.charts.bd J) (hqK : (c.chart w).1 ∈ K.1)
          (bq : (c.chart w).1.val ∉ A.charts.bd I)
          (α : pointH R (c.chart w).1 (regDim A I)),
          cyc.Represents (c.chart w).1 hqK
              ((eqToHom (chartLine_of_not_bd A I (c.chart w).1 bq R).symm).hom α) →
            ∃ V : pointH R w (regDim A J),
              cyc'.Represents w hw ((eqToHom (chartLine_of_not_bd A J w bw R).symm).hom V) ∧
              ∀ hn : regDim A J = regDim A I + dimE A.lab (J \ I),
                pointTransport R u.excision c.chart w hs (regDim A J) V =
                  castPt R (c.chart w) hn.symm
                    (pointCross R u.leibniz (c.chart w).1 (c.chart w).2 (regDim A I)
                      (dimE A.lab (J \ I))
                      (α ⊗ₜ[R] cl R ({(c.chart w).2}ᶜ) (dimE A.lab (J \ I)) e))) := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : Set (A.Regular I × E A.lab (J \ I)), C = K1 ×ˢ D := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hC]
    exact hK1c.prod hDc
  have hCT : C ⊆ c.chart.target := by
    rw [hC]
    exact hKD
  have hK'c : IsCompact (c.chart.symm '' C) :=
    hCc.image_of_continuousOn (c.chart.continuousOn_symm.mono hCT)
  have hnotK' : ∀ t ∈ c.chart.target, t ∉ C → c.chart.symm t ∉ c.chart.symm '' C := by
    rintro t ht htC ⟨s, hs, hst⟩
    exact htC (c.chart.symm.injOn (hCT hs) ht hst ▸ hs)
  refine ⟨⟨c.chart.symm '' C, hK'c⟩, ?_, ?_, ?_⟩
  · have ho : IsOpen (c.chart.source ∩ c.chart ⁻¹' (interior K1 ×ˢ interior D)) :=
      c.chart.isOpen_inter_preimage (isOpen_interior.prod isOpen_interior)
    refine interior_maximal ?_ ho ⟨c.atSource, by
      rw [Set.mem_preimage, c.atPoint]; exact ⟨hyK1, h0D⟩⟩
    rintro w ⟨hw, hwt⟩
    refine ⟨c.chart w, ?_, c.chart.left_inv hw⟩
    rw [hC]
    exact ⟨interior_subset hwt.1, interior_subset hwt.2⟩
  · rintro w ⟨t, ht, rfl⟩
    refine ⟨c.chart.map_target (hCT ht), ?_⟩
    rw [c.chart.right_inv (hCT ht)]
    rw [hC] at ht
    exact ⟨hK1K ht.1, ht.2⟩
  intro cyc
  have heq0 : RelC R ({(0 : E A.lab (J \ I))}ᶜ) (dimE A.lab (J \ I)) e :=
    rel_mono (Set.compl_subset_compl.mpr
      (Set.singleton_subset_iff.mpr (interior_subset h0D))) heD
  obtain ⟨ω0, hω0⟩ : ∃ ω0 : ObsLine A.lab (J \ I) R,
      ω0 = cl R ({0}ᶜ : Set (E A.lab (J \ I))) (dimE A.lab (J \ I)) e := ⟨_, rfl⟩
  have hce : (cl R ({(0 : E A.lab (J \ I))}ᶜ) (dimE A.lab (J \ I)) e :
      ObsLine A.lab (J \ I) R) = ω0 := hω0.symm
  rw [hce]
  have hn : regDim A J = regDim A I + dimE A.lab (J \ I) := regDim_split A I J h y0
  -- the chart maps
  obtain ⟨g, hg⟩ : ∃ g : C(↥c.chart.target, A.Regular J),
      ∀ v : ↥c.chart.target, g v = c.chart.symm v.1 :=
    ⟨⟨fun v => c.chart.symm v.1, c.chart.continuousOn_symm.comp_continuous
      continuous_subtype_val (fun v => v.2)⟩, fun _ => rfl⟩
  have mg : Set.MapsTo g (incl c.chart.target ⁻¹' Cᶜ) (c.chart.symm '' C)ᶜ := by
    intro v hv
    rw [hg]
    exact hnotK' v.1 v.2 hv
  have htC : ∀ w ∈ c.chart.symm '' C, c.chart w ∈ C := by
    rintro w ⟨t, ht, rfl⟩
    rw [c.chart.right_inv (hCT ht)]
    exact ht
  have hgen1 : RelC R ({0}ᶜ : Set (E A.lab (J \ I))) (dimE A.lab (J \ I)) e :=
    rel_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (interior_subset h0D))) heD
  rcases Nat.eq_zero_or_pos (regDim A I) with h0 | hpos
  · -- dimension zero: there is no boundary
    have hnb : ∀ y : A.Regular I, y.val ∉ A.charts.bd I := by
      intro y hy
      have hd := (A.regular_dimension I y.val y.property).2 hy
      unfold regDim at h0
      omega
    obtain ⟨bI, hint⟩ := relief_data_zero A R I K (regDim A I) h0 cyc.chain
    have hq : 0 + dimE A.lab (J \ I) = regDim A J := by omega
    obtain ⟨bP, hbP⟩ : ∃ bP : singularChain R (A.Regular I × E A.lab (J \ I)) (regDim A J),
        bP = sh R 0 (dimE A.lab (J \ I)) (regDim A J) hq bI e := ⟨_, rfl⟩
    have hrP : RelC R Cᶜ (regDim A J) bP := by
      rw [hbP, hC, ← shuffleSet_compl]
      exact rel_sh R u.leibniz _ _ _ _ _ hq bI e (rel_zero _ _) heD
    obtain ⟨bT, hbT, hpt⟩ := excision_lift c.chart.target c.chart.open_target C hCc hCT
      (regDim A J) bP hrP
    have h6 := pm_cl (R := R) g mg hbT
    obtain ⟨bdc, ch, hbdc, hbe, hQ⟩ := relief_build_closed A R J ⟨c.chart.symm '' C, hK'c⟩
      (regDim A J) (push R (regDim A J) g bT) h6.1
    refine ⟨⟨bdc, ch, hbdc, hbe⟩, fun y w p c' hc hw hy a ha => ?_,
      fun w hw hs bw hqK bq α hα => ?_⟩
    swap
    · have htw : c.chart w ∈ C := htC w hw
      unfold ReliefCycle.Represents at hα
      rw [dif_neg bq, eqToHom_hh] at hα
      have hpoint := hint (c.chart w).1 hqK _ hα
      have hp := hpt (c.chart w) htw
      have hrT := rel_point_of_compl (R := R) c.chart.target C (c.chart w)
        (c.chart.map_source hs) htw (regDim A J) bT hbT
      have h1 := pointTransport_cl (R := R) u.excision c.chart w hs (regDim A J) g hg bT hrT
      have hte : RelC R ({(c.chart w).2}ᶜ) (dimE A.lab (J \ I)) e := by
        have h2 : (c.chart w).2 ∈ D := by
          rw [hC] at htw
          exact htw.2
        exact rel_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr h2)) heD
      refine ⟨cl R ({w}ᶜ) (regDim A J) (push R (regDim A J) g bT), ?_, fun hn' => ?_⟩
      · unfold ReliefCycle.Represents
        rw [dif_neg bw, eqToHom_hh]
        exact hQ w hw _ h1.1 rfl
      · rw [h1.2.2]
        have hcl : cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I))) (regDim A J)
            (push R (regDim A J) (incl c.chart.target) bT) =
            cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I))) (regDim A J)
              (sh R 0 (dimE A.lab (J \ I)) (regDim A J) hq bI e) := by
          rw [← hbP]
          exact hp.2.2
        rw [hcl]
        exact cross_value R u.leibniz (c.chart w).1 (c.chart w).2 h0 hq hn' α bI
          hpoint.1 hpoint.2 e hte
    obtain ⟨proj', chart', atS', atP', nor', sl', bnd'⟩ := c'
    change chart' = c.chart at hc
    subst hc
    have hyb : y.val ∉ A.charts.bd I := hnb y
    have hwb : w.val ∉ A.charts.bd J := fun hwb => hyb (by
      have := (bnd' w atS').mp hwb
      rwa [atP'] at this)
    unfold ReliefCycle.Represents at ha ⊢
    rw [dif_neg hyb] at ha
    rw [dif_neg hwb]
    have hpoint := hint y hy _ ha
    have htw : c.chart w ∈ C := htC w hw
    have hp := hpt (c.chart w) htw
    have hrT := rel_point_of_compl (R := R) c.chart.target C (c.chart w)
      (c.chart.map_source atS') htw (regDim A J) bT hbT
    have hcl : cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I))) (regDim A J)
        (push R (regDim A J) (incl c.chart.target) bT) =
        cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I))) (regDim A J)
          (sh R 0 (dimE A.lab (J \ I)) (regDim A J) hq bI e) := by
      rw [← hbP]
      exact hp.2.2
    have Vd := decomposition_value u.excision u.leibniz c.chart w atS' y
      (0 : E A.lab (J \ I)) atP' (regDim A J) (regDim A I) (dimE A.lab (J \ I)) (regDim A J) 0 hn
      (u.interior I J h y w p ⟨proj', c.chart, atS', atP', nor', sl', bnd'⟩ hyb) rfl h0 _ bI
      hpoint.2 hpoint.1 e hgen1 hq g hg bT hrT hcl
    rw [chartDecomposition_symm_interior A R u I J h y w p
      ⟨proj', c.chart, atS', atP', nor', sl', bnd'⟩ hyb hwb hn a ω0, eqToHom_cancel, hω0]
    exact hQ w hw _ Vd.1 Vd.2
  · obtain ⟨k, hk⟩ : ∃ k, regDim A I = k+1 := ⟨regDim A I - 1, by omega⟩
    obtain ⟨aI, bI, haI, hbI, hint, hbdry⟩ := relief_data A R I K (regDim A I) k hk cyc.bdChain
      cyc.chain cyc.bd_closed cyc.boundary_eq
    have hJ : regDim A J = k + dimE A.lab (J \ I) + 1 := by omega
    have hq1 : k + 1 + dimE A.lab (J \ I) = k + dimE A.lab (J \ I) + 1 := by omega
    obtain ⟨j, hj⟩ : ∃ j : C(BoundaryRegular A I × E A.lab (J \ I),
        A.Regular I × E A.lab (J \ I)),
        j = ContinuousMap.prodMap ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.id _) :=
      ⟨_, rfl⟩
    have hjv : ∀ v : BoundaryRegular A I × E A.lab (J \ I), j v = (v.1.val, v.2) := by
      intro v
      rw [hj]
      rfl
    obtain ⟨jT, hjT⟩ : ∃ jT : C(↥(j ⁻¹' c.chart.target), ↥c.chart.target),
        ∀ v, (jT v).1 = j v.1 :=
      ⟨⟨fun v => ⟨j v.1, v.2⟩, (j.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun _ => rfl⟩
    obtain ⟨aP, haP⟩ : ∃ aP : singularChain R (BoundaryRegular A I × E A.lab (J \ I))
        (k + dimE A.lab (J \ I)),
        aP = sh R k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl aI e := ⟨_, rfl⟩
    obtain ⟨bP, hbP⟩ : ∃ bP : singularChain R (A.Regular I × E A.lab (J \ I))
        (k + dimE A.lab (J \ I) + 1),
        bP = sh R (k+1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I) + 1) hq1 bI e := ⟨_, rfl⟩
    have hraP : RelC R (j ⁻¹' C)ᶜ (k + dimE A.lab (J \ I)) aP := by
      have h1 : RelC R ((Subtype.val : BoundaryRegular A I → A.Regular I) ⁻¹' K1)ᶜ k aI :=
        rel_mono (Set.compl_subset_compl.mpr (Set.preimage_mono hK1K)) haI
      have h2 := rel_sh R u.leibniz _ Dᶜ k (dimE A.lab (J \ I)) _ rfl aI e h1 heD
      rw [← haP, shuffleSet_compl] at h2
      refine rel_mono (Set.compl_subset_compl.mpr ?_) h2
      intro v hv
      rw [Set.mem_preimage, hjv, hC] at hv
      exact hv
    have hbcP : bd R (k + dimE A.lab (J \ I)) bP + push R (k + dimE A.lab (J \ I)) j aP ∈
        supp R Cᶜ (k + dimE A.lab (J \ I)) := by
      have h1 := sh_bd_left R u.leibniz K1ᶜ Dᶜ k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I))
        rfl hq1 bI e heD
      have h2 : push R (k + dimE A.lab (J \ I)) j aP =
          sh R k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl
            (push R k ⟨Subtype.val, continuous_subtype_val⟩ aI) e := by
        rw [haP, hj, push_sh, push_id]
      have h3 : bd R k bI + push R k ⟨Subtype.val, continuous_subtype_val⟩ aI ∈
          supp R K1ᶜ k :=
        supp_mono (Set.compl_subset_compl.mpr hK1K) _ hbI
      have h4 := sh_supp_left R K1ᶜ Dᶜ k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl _ e h3
      rw [map_add, LinearMap.add_apply] at h4
      have h5 := add_mem h1 h4
      rw [shuffleSet_compl, ← hC, ← hbP, ← h2] at h5
      have e5 : ∀ x y z : singularChain R (A.Regular I × E A.lab (J \ I))
          (k + dimE A.lab (J \ I)), x - y + (y + z) = x + z := fun x y z => by abel
      rwa [e5] at h5
    obtain ⟨aT, bT, haT, hcone, hpint, hpbd⟩ := cone_excision j c.chart.target
      c.chart.open_target C hCc hCT jT hjT (k + dimE A.lab (J \ I)) aP bP hraP hbcP
    -- push to the chart `J`
    have hjmem : ∀ v : ↥(j ⁻¹' c.chart.target), (v.1.1.val, v.1.2) ∈ c.chart.target := by
      intro v
      have h1 : j v.1 ∈ c.chart.target := v.2
      rwa [hjv] at h1
    obtain ⟨gd, hgd⟩ : ∃ gd : C(↥(j ⁻¹' c.chart.target), BoundaryRegular A J),
        ∀ v, (gd v).1 = c.chart.symm (v.1.1.val, v.1.2) :=
      ⟨⟨fun v => (c.edgeHomeomorph.symm ⟨v.1, hjmem v⟩).val,
        continuous_subtype_val.comp (c.edgeHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))⟩, fun _ => rfl⟩
    have mgd : Set.MapsTo gd (incl (j ⁻¹' c.chart.target) ⁻¹' (j ⁻¹' C)ᶜ)
        ((Subtype.val : BoundaryRegular A J → A.Regular J) ⁻¹' (c.chart.symm '' C))ᶜ := by
      intro v hv hmem
      have h1 : (gd v).1 ∈ c.chart.symm '' C := hmem
      rw [hgd] at h1
      refine hnotK' _ (hjmem v) (fun h2 => hv ?_) h1
      show j v.1 ∈ C
      rw [hjv]
      exact h2
    have hraW := pm_cl (R := R) gd mgd haT
    have hbW : bd R (k + dimE A.lab (J \ I)) (push R (k + dimE A.lab (J \ I) + 1) g bT) +
        push R (k + dimE A.lab (J \ I)) ⟨Subtype.val, continuous_subtype_val⟩
          (push R (k + dimE A.lab (J \ I)) gd aT) ∈
        supp R (c.chart.symm '' C)ᶜ (k + dimE A.lab (J \ I)) := by
      have ec : (⟨Subtype.val, continuous_subtype_val⟩ :
          C(BoundaryRegular A J, A.Regular J)).comp gd = g.comp jT := by
        refine ContinuousMap.ext fun v => ?_
        show (gd v).1 = g (jT v)
        rw [hgd, hg, hjT, hjv]
      have e1 : push R (k + dimE A.lab (J \ I)) ⟨Subtype.val, continuous_subtype_val⟩
          (push R (k + dimE A.lab (J \ I)) gd aT) =
          push R (k + dimE A.lab (J \ I)) g (push R (k + dimE A.lab (J \ I)) jT aT) := by
        rw [← push_comp, ← push_comp, ec]
      rw [push_bd, e1, ← map_add]
      exact push_supp g mg hcone
    obtain ⟨bdc, ch, hbdc, hbe, hQint, hQbd⟩ := relief_build A R J ⟨c.chart.symm '' C, hK'c⟩
      (regDim A J) (k + dimE A.lab (J \ I)) hJ (push R (k + dimE A.lab (J \ I)) gd aT)
      (push R (k + dimE A.lab (J \ I) + 1) g bT) hraW.1 hbW
    refine ⟨⟨bdc, ch, hbdc, hbe⟩, fun y w p c' hc hw hy a ha => ?_,
      fun w hw hs bw hqK bq α hα => ?_⟩
    swap
    · have htw : c.chart w ∈ C := htC w hw
      unfold ReliefCycle.Represents at hα
      rw [dif_neg bq, eqToHom_hh] at hα
      have hpoint := hint (c.chart w).1 hqK _ hα
      have htj : c.chart w ∉ Set.range j := by
        rintro ⟨x, hx⟩
        rw [hjv] at hx
        have h1 : x.1.val = (c.chart w).1 := congrArg Prod.fst hx
        exact bq (h1 ▸ x.1.2)
      have hp := hpint (c.chart w) htw htj
      have h1 := pointTransport_cl (R := R) u.excision c.chart w hs
        (k + dimE A.lab (J \ I) + 1) g hg bT hp.2.2.2
      have hte : RelC R ({(c.chart w).2}ᶜ) (dimE A.lab (J \ I)) e := by
        have h2 : (c.chart w).2 ∈ D := by
          rw [hC] at htw
          exact htw.2
        exact rel_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr h2)) heD
      refine ⟨castPt R w hJ.symm (cl R ({w}ᶜ) (k + dimE A.lab (J \ I) + 1)
        (push R (k + dimE A.lab (J \ I) + 1) g bT)), ?_, fun hn' => ?_⟩
      · unfold ReliefCycle.Represents
        rw [dif_neg bw, eqToHom_hh]
        refine hQint w hw _ h1.1 ?_
        rw [castPt_castPt]
      · rw [pointTransport_castPt R u.excision c.chart w hs hJ.symm, h1.2.2]
        have hcl : cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I)))
            (k + dimE A.lab (J \ I) + 1)
            (push R (k + dimE A.lab (J \ I) + 1) (incl c.chart.target) bT) =
            cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I)))
              (k + dimE A.lab (J \ I) + 1)
              (sh R (k+1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I) + 1) hq1 bI e) := by
          rw [← hbP]
          exact hp.2.2.1
        rw [hcl]
        exact cross_value_cast R u.leibniz (c.chart w).1 (c.chart w).2 hk hq1 hJ.symm hn' α bI
          hpoint.1 hpoint.2 e hte
    obtain ⟨proj', chart', atS', atP', nor', sl', bnd'⟩ := c'
    change chart' = c.chart at hc
    subst hc
    obtain ⟨c', hc'⟩ : ∃ c' : NormalModel A I J y w,
        c' = ⟨proj', c.chart, atS', atP', nor', sl', bnd'⟩ := ⟨_, rfl⟩
    have hc'chart : c'.chart = c.chart := by rw [hc']
    rw [← hc']
    have htw : c.chart w ∈ C := htC w hw
    have htwy : c.chart w = (y, 0) := atP'
    unfold ReliefCycle.Represents at ha ⊢
    by_cases hyb : y.val ∈ A.charts.bd I
    · have hwb : w.val ∈ A.charts.bd J := (bnd' w atS').mpr (by rw [atP']; exact hyb)
      rw [dif_pos hyb] at ha
      rw [dif_pos hwb]
      have hpoint := hbdry y hyb hy _ ha
      have hsrc : w ∈ c'.chart.source := c'.atSource
      have he' : (⟨w, hwb⟩ : BoundaryRegular A J) ∈ (c'.edgeAt hwb).source :=
        (c'.edgeAtSource hwb ⟨w, hwb⟩).mpr hsrc
      have heqv : (((c'.edgeAt hwb) ⟨w, hwb⟩).1.val, ((c'.edgeAt hwb) ⟨w, hwb⟩).2) =
          c.chart w := by
        rw [← hc'chart]
        exact c'.edgeAtEq hwb ⟨w, hwb⟩ he'
      have heq : (c'.edgeAt hwb) ⟨w, hwb⟩ = ((⟨y, hyb⟩ : BoundaryRegular A I), 0) := by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (heqv.trans htwy)
        exact Prod.ext (Subtype.ext h1) h2
      have hn' : regDim A J - 1 = (regDim A I - 1) + dimE A.lab (J \ I) :=
        regDim_split_boundary A I J h y hyb
      have htgt : (c'.edgeAt hwb).target = j ⁻¹' c.chart.target := by
        ext v
        rw [Set.mem_preimage, hjv, ← hc'chart]
        exact c'.edgeAtTarget hwb v
      -- transport the boundary chain to the target of the edge chart
      obtain ⟨gd', hgd'⟩ : ∃ gd' : C(↥(c'.edgeAt hwb).target, ↥(j ⁻¹' c.chart.target)),
          ∀ v, (gd' v).1 = v.1 :=
        ⟨⟨fun v => ⟨v.1, htgt ▸ v.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩
      obtain ⟨gd'', hgd''⟩ : ∃ gd'' : C(↥(j ⁻¹' c.chart.target), ↥(c'.edgeAt hwb).target),
          ∀ v, (gd'' v).1 = v.1 :=
        ⟨⟨fun v => ⟨v.1, htgt.symm ▸ v.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩
      have hgsymm : ∀ t : ↥(c'.edgeAt hwb).target,
          (gd.comp gd') t = (c'.edgeAt hwb).symm t.1 := by
        intro t
        have hs : gd (gd' t) ∈ (c'.edgeAt hwb).source := by
          refine (c'.edgeAtSource hwb _).mpr ?_
          rw [hc'chart, hgd, hgd']
          have h1 := hjmem (gd' t)
          rw [hgd'] at h1
          exact c.chart.map_target h1
        have ht : (c'.edgeAt hwb) (gd (gd' t)) = t.1 := by
          have h1 := c'.edgeAtEq hwb _ hs
          have h2 : c'.chart (gd (gd' t)).1 = (t.1.1.val, t.1.2) := by
            rw [hc'chart, hgd, hgd']
            have h3 := hjmem (gd' t)
            rw [hgd'] at h3
            exact c.chart.right_inv h3
          obtain ⟨e1, e2⟩ := Prod.mk.inj (h1.trans h2)
          exact Prod.ext (Subtype.ext e1) e2
        show gd (gd' t) = _
        rw [← ht, (c'.edgeAt hwb).left_inv hs]
      have hxC : j ((c'.edgeAt hwb) ⟨w, hwb⟩) ∈ C := by
        rw [hjv, heqv]
        exact htw
      have hp := hpbd _ hxC
      have haT' := pm_cl (R := R) gd'' (A := incl (j ⁻¹' c.chart.target) ⁻¹' (j ⁻¹' C)ᶜ)
        (B := ({⟨(c'.edgeAt hwb) ⟨w, hwb⟩, (c'.edgeAt hwb).map_source he'⟩}ᶜ :
          Set ↥(c'.edgeAt hwb).target)) (fun v hv hvx => hv (by
          have h1 : v.1 = (c'.edgeAt hwb) ⟨w, hwb⟩ :=
            (hgd'' v).symm.trans (congrArg Subtype.val (Set.mem_singleton_iff.mp hvx))
          show j v.1 ∈ C
          rw [h1]
          exact hxC)) haT
      have eincl : push R (k + dimE A.lab (J \ I)) (incl (c'.edgeAt hwb).target)
          (push R (k + dimE A.lab (J \ I)) gd'' aT) =
          push R (k + dimE A.lab (J \ I)) (incl (j ⁻¹' c.chart.target)) aT := by
        rw [← push_comp]
        have ec : (incl (c'.edgeAt hwb).target).comp gd'' = incl (j ⁻¹' c.chart.target) :=
          ContinuousMap.ext fun v => hgd'' v
        rw [ec]
      have egd : push R (k + dimE A.lab (J \ I)) (gd.comp gd')
          (push R (k + dimE A.lab (J \ I)) gd'' aT) =
          push R (k + dimE A.lab (J \ I)) gd aT := by
        rw [← push_comp]
        have ec : (gd.comp gd').comp gd'' = gd := by
          refine ContinuousMap.ext fun v => ?_
          show gd (gd' (gd'' v)) = gd v
          have h1 : gd' (gd'' v) = v := Subtype.ext ((hgd' _).trans (hgd'' _))
          rw [h1]
        rw [ec]
      have hcl : cl R ({(c'.edgeAt hwb) ⟨w, hwb⟩}ᶜ :
          Set (BoundaryRegular A I × E A.lab (J \ I))) (k + dimE A.lab (J \ I))
          (push R (k + dimE A.lab (J \ I)) (incl (c'.edgeAt hwb).target)
            (push R (k + dimE A.lab (J \ I)) gd'' aT)) =
          cl R ({(c'.edgeAt hwb) ⟨w, hwb⟩}ᶜ : Set (BoundaryRegular A I × E A.lab (J \ I)))
            (k + dimE A.lab (J \ I))
            (sh R k (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) rfl aI e) := by
        rw [eincl, ← haP]
        exact hp.2.2
      have Vd := decomposition_value u.excision u.leibniz (c'.edgeAt hwb) ⟨w, hwb⟩ he'
        (⟨y, hyb⟩ : BoundaryRegular A I) (0 : E A.lab (J \ I)) heq (regDim A J - 1)
        (regDim A I - 1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I)) k hn'
        (u.boundary I J h y w p c' hyb) (by omega) (by omega) _ aI hpoint.2 hpoint.1 e hgen1
        rfl (gd.comp gd') hgsymm _ haT'.1 hcl
      rw [egd] at Vd
      rw [chartDecomposition_symm_boundary A R u I J h y w p c' hyb hwb he' heq hn' a ω0,
        eqToHom_cancel, hω0]
      exact hQbd w hwb hw _ Vd.1 Vd.2
    · have hwb : w.val ∉ A.charts.bd J := fun hwb => hyb (by
        have := (bnd' w atS').mp hwb
        rwa [atP'] at this)
      rw [dif_neg hyb] at ha
      rw [dif_neg hwb]
      have hpoint := hint y hy _ ha
      have htj : c.chart w ∉ Set.range j := by
        rintro ⟨x, hx⟩
        rw [hjv, htwy] at hx
        have h1 : x.1.val = y := congrArg Prod.fst hx
        exact hyb (h1 ▸ x.1.2)
      have hp := hpint (c.chart w) htw htj
      have hcl : cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I)))
          (k + dimE A.lab (J \ I) + 1)
          (push R (k + dimE A.lab (J \ I) + 1) (incl c.chart.target) bT) =
          cl R ({c.chart w}ᶜ : Set (A.Regular I × E A.lab (J \ I)))
            (k + dimE A.lab (J \ I) + 1)
            (sh R (k+1) (dimE A.lab (J \ I)) (k + dimE A.lab (J \ I) + 1) hq1 bI e) := by
        rw [← hbP]
        exact hp.2.2.1
      have Vd := decomposition_value u.excision u.leibniz c.chart w atS' y
        (0 : E A.lab (J \ I)) htwy (regDim A J) (regDim A I) (dimE A.lab (J \ I))
        (k + dimE A.lab (J \ I) + 1) (k+1) hn (u.interior I J h y w p c' hyb) hJ hk _ bI
        hpoint.2 hpoint.1 e hgen1 hq1 g hg bT hp.2.2.2 hcl
      have Dc := chartDecomposition_symm_interior A R u I J h y w p c' hyb hwb hn a ω0
      subst hc'
      rw [Dc, eqToHom_cancel, hω0]
      exact hQint w hw _ Vd.1 Vd.2

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

end
