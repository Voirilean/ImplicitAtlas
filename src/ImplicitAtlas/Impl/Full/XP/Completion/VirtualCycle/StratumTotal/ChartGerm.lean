import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Germ

/-!
# Germs of the stabilizer action on the chart of an atlas, and the codimension-zero comparison
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
  ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι)

/-- Inside any neighbourhood there is one whose interior is connected. -/
theorem conn_nbhd (x : A.Regular I) (N : Opens (A.Regular I)) (hx : x ∈ N) :
    ∃ W : Opens (A.Regular I), x ∈ W ∧ W ≤ N ∧
      _root_.IsPreconnected ((W : Set (A.Regular I)) \ bdSet A I) := by
  by_cases hb : x.val ∈ A.charts.bd I
  · obtain ⟨m, -, χ, hxχ, hχ⟩ := half_chart A I x hb
    have h0 : (χ x).1.1 = 0 := (hχ x hxχ).1 hb
    have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (N : Set (A.Regular I))) :=
      χ.isOpen_inter_preimage_symm N.2
    have hmem : χ x ∈ χ.target ∩ χ.symm ⁻¹' (N : Set (A.Regular I)) := by
      refine ⟨χ.map_source hxχ, ?_⟩
      show χ.symm (χ x) ∈ N
      rw [χ.left_inv hxχ]
      exact hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (χ x) hmem
    have hsrc : x ∈ χ.source ∩ χ ⁻¹' Metric.ball (χ x) ε := ⟨hxχ, Metric.mem_ball_self hε⟩
    refine ⟨⟨χ.source ∩ χ ⁻¹' Metric.ball (χ x) ε,
      χ.isOpen_inter_preimage Metric.isOpen_ball⟩, hsrc, ?_, ?_⟩
    · intro w hw
      have h1 := (hball hw.2).2
      have h2 : χ.symm (χ w) ∈ N := h1
      rwa [χ.left_inv hw.1] at h2
    · let P : Set (Half m) := Metric.ball (χ x) ε ∩ {p | 0 < p.1.1}
      have hP : _root_.IsPreconnected P := by
        let J : Set (Set.Ici (0 : ℝ)) := Set.projIci 0 '' Set.Ioo 0 ε
        have hJ : _root_.IsPreconnected J :=
          isPreconnected_Ioo.image _
            (((continuous_const.max continuous_id).subtype_mk _).continuousOn)
        have e : P = J ×ˢ Metric.ball (χ x).2 ε := by
          ext p
          change (dist p (χ x) < ε ∧ 0 < p.1.1) ↔ (p.1 ∈ J ∧ dist p.2 (χ x).2 < ε)
          rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, h0, Real.dist_eq, sub_zero]
          constructor
          · rintro ⟨⟨a, b⟩, c⟩
            refine ⟨⟨p.1.1, ⟨c, (le_abs_self _).trans_lt a⟩, ?_⟩, b⟩
            exact Set.projIci_of_mem p.1.2
          · rintro ⟨⟨t, ht, e⟩, b⟩
            have ht' : p.1.1 = t := by
              rw [← e, Set.coe_projIci, max_eq_right ht.1.le]
            refine ⟨⟨?_, b⟩, ?_⟩
            · rw [ht', abs_of_pos ht.1]
              exact ht.2
            · rw [ht']
              exact ht.1
        rw [e]
        exact hJ.prod (convex_ball _ _).isPreconnected
      have himg : (χ.source ∩ χ ⁻¹' Metric.ball (χ x) ε) \ bdSet A I = χ.symm '' P := by
        ext w
        constructor
        · rintro ⟨⟨hws, hwb⟩, hwbd⟩
          refine ⟨χ w, ⟨hwb, ?_⟩, χ.left_inv hws⟩
          exact lt_of_le_of_ne (χ w).1.2 (fun e => hwbd ((hχ w hws).2 e.symm))
        · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
          have hpt : p ∈ χ.target := (hball hp).1
          refine ⟨⟨χ.map_target hpt, ?_⟩, fun hbd => ?_⟩
          · show χ (χ.symm p) ∈ Metric.ball (χ x) ε
            rw [χ.right_inv hpt]
            exact hp
          · have := (hχ _ (χ.map_target hpt)).1 hbd
            rw [χ.right_inv hpt] at this
            exact hp0.ne' this
      change _root_.IsPreconnected ((χ.source ∩ χ ⁻¹' Metric.ball (χ x) ε) \ bdSet A I)
      rw [himg]
      exact hP.image _ (χ.continuousOn_symm.mono fun p hp => (hball hp.1).1)
  · obtain ⟨e, he⟩ := GA.Impl.LineRank.interior_chart A I x hb
    have hB : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' ((N : Set (A.Regular I)) ∩ (bdSet A I)ᶜ)) :=
      e.isOpen_inter_preimage_symm (N.2.inter hB.isOpen_compl)
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' ((N : Set (A.Regular I)) ∩ (bdSet A I)ᶜ) := by
      refine ⟨e.map_source he, ?_⟩
      show e.symm (e x) ∈ (N : Set (A.Regular I)) ∩ (bdSet A I)ᶜ
      rw [e.left_inv he]
      exact ⟨hx, hb⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (e x) hmem
    have hsrc : x ∈ e.source ∩ e ⁻¹' Metric.ball (e x) ε := ⟨he, Metric.mem_ball_self hε⟩
    have hsub : ∀ w ∈ e.source ∩ e ⁻¹' Metric.ball (e x) ε, w ∈ N ∧ w ∉ bdSet A I := by
      intro w hw
      have h2 : e.symm (e w) ∈ (N : Set (A.Regular I)) ∩ (bdSet A I)ᶜ := (hball hw.2).2
      rw [e.left_inv hw.1] at h2
      exact h2
    refine ⟨⟨e.source ∩ e ⁻¹' Metric.ball (e x) ε, e.isOpen_inter_preimage Metric.isOpen_ball⟩,
      hsrc, fun w hw => (hsub w hw).1, ?_⟩
    have himg : (e.source ∩ e ⁻¹' Metric.ball (e x) ε) \ bdSet A I =
        e.symm '' Metric.ball (e x) ε := by
      ext w
      constructor
      · rintro ⟨⟨hws, hwb⟩, -⟩
        exact ⟨e w, hwb, e.left_inv hws⟩
      · rintro ⟨p, hp, rfl⟩
        have hpt : p ∈ e.target := (hball hp).1
        have hmem' : e.symm p ∈ e.source ∩ e ⁻¹' Metric.ball (e x) ε := by
          refine ⟨e.map_target hpt, ?_⟩
          show e (e.symm p) ∈ Metric.ball (e x) ε
          rw [e.right_inv hpt]
          exact hp
        exact ⟨hmem', (hsub _ hmem').2⟩
    change _root_.IsPreconnected ((e.source ∩ e ⁻¹' Metric.ball (e x) ε) \ bdSet A I)
    rw [himg]
    exact (convex_ball _ _).isPreconnected.image _
      (e.continuousOn_symm.mono fun p hp => (hball hp).1)

/-- The interior of the chart is dense. -/
theorem dense_interior (x : A.Regular I) (V : Opens (A.Regular I)) (hx : x ∈ V) :
    ∃ y ∈ V, y ∉ bdSet A I := by
  by_cases hb : x.val ∈ A.charts.bd I
  swap
  · exact ⟨x, hx, hb⟩
  obtain ⟨m, -, χ, hxχ, hχ⟩ := half_chart A I x hb
  have h0 : (χ x).1.1 = 0 := (hχ x hxχ).1 hb
  have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (V : Set (A.Regular I))) :=
    χ.isOpen_inter_preimage_symm V.2
  have hmem : χ x ∈ χ.target ∩ χ.symm ⁻¹' (V : Set (A.Regular I)) := by
    refine ⟨χ.map_source hxχ, ?_⟩
    show χ.symm (χ x) ∈ V
    rw [χ.left_inv hxχ]
    exact hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (χ x) hmem
  have h2 : (0 : ℝ) ≤ ε / 2 := by positivity
  let p : Half m := (⟨ε / 2, h2⟩, (χ x).2)
  have hp : p ∈ Metric.ball (χ x) ε := by
    show dist p (χ x) < ε
    rw [Prod.dist_eq, max_lt_iff, Subtype.dist_eq, h0, Real.dist_eq, sub_zero, dist_self]
    refine ⟨?_, hε⟩
    show |ε / 2| < ε
    rw [abs_of_nonneg h2]
    linarith
  have hpt : p ∈ χ.target := (hball hp).1
  refine ⟨χ.symm p, (hball hp).2, fun hbd => ?_⟩
  have := (hχ _ (χ.map_target hpt)).1 hbd
  rw [χ.right_inv hpt] at this
  change ε / 2 = 0 at this
  linarith

variable (R : Type) [CommRing R]

/-- Good neighbourhoods of interior points. -/
theorem good_interior (y : A.Regular I) (hy : y ∉ bdSet A I) (N : Opens (A.Regular I))
    (hyN : y ∈ N) :
    ∃ W : Opens (A.Regular I), W ≤ N ∧ y ∈ W ∧ Good (R := R) (B := bdSet A I) (regDim A I) W ∧
      (∀ z ∈ W, z ∉ bdSet A I) := by
  have hB : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  obtain ⟨e, he⟩ := GA.Impl.LineRank.interior_chart A I y hy
  obtain ⟨W, K, hyW, hWK, hKN, -, hKB, hW⟩ := interior_nbhd R hB (regDim A I) e y he hy N hyN
  exact ⟨W, fun z hz => hKN (hWK hz), hyW, hW, fun z hz => hKB z (hWK hz)⟩

/-- Every endomorphism of an orientation line of a chart is a scalar. -/
theorem exists_scalar (x : A.Regular I) (f : chartLine A I x R ⟶ chartLine A I x R) :
    ∃ c : R, f = c • 𝟙 _ := by
  obtain ⟨e⟩ := (GA.Impl.LineRank.lineRanks ι X d A R).2.1 I x
  refine ⟨e.symm (f.hom (e 1)), ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨r, rfl⟩ := e.surjective v
  have hr : e r = r • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  change f.hom (e r) = e.symm (f.hom (e 1)) • e r
  rw [hr, map_smul, smul_comm, ← map_smul e (e.symm (f.hom (e 1))), smul_eq_mul, mul_one,
    e.apply_symm_apply]

theorem scalar_of_conj {M N : ModuleCat.{0} R} (e : M = N) (f : N ⟶ N) (c : R)
    (h : eqToHom e ≫ f ≫ eqToHom e.symm = c • 𝟙 M) : f = c • 𝟙 N := by
  subst e
  simpa using h

/-- **The germ of a stabilizer element** at a point of the chart. -/
theorem chart_germ (x : A.Regular I) (g : Gamma A.lab I) (h : A.charts.act I g x.val = x.val)
    (c : R) (hc : chartLineAction (R := R) A I x g h = c • 𝟙 (chartLine A I x R)) (N : Opens (A.Regular I)) (hx : x ∈ N) :
    Nonempty (Germ R (bdSet A I) (regDim A I) (regCont A I g) c x N) := by
  classical
  let φ : C(A.Regular I, A.Regular I) := regCont A I g
  let ψ : C(A.Regular I, A.Regular I) := regCont A I g⁻¹
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by
    have := congrArg (fun f : C(A.Regular I, A.Regular I) => f y) (regCont_mul A I g⁻¹ g)
    rw [inv_mul_cancel, regCont_one] at this
    exact this.symm
  have hφx : φ x = x := Subtype.ext h
  have hψx : ψ x = x := by
    have := hψφ x
    rwa [hφx] at this
  have hB : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  have hmaps : ∀ U : Set (A.Regular I), Set.MapsTo φ Uᶜ (ψ ⁻¹' U)ᶜ := by
    intro U y hy hmem
    have : ψ (φ y) ∈ U := hmem
    rw [hψφ] at this
    exact hy this
  by_cases hb : x.val ∈ A.charts.bd I
  · obtain ⟨m, hm, χ, hxχ, hχ⟩ := half_chart A I x hb
    let z : ↥(bdSet A I) := ⟨x, hb⟩
    have datum : ∀ (N₀ : Opens (A.Regular I)), x ∈ N₀ →
        Nonempty (Datum R (bdSet A I) (regDim A I) N₀ z) := by
      intro N₀ hN₀
      rw [hm]
      exact exists_datum R hB m χ hχ z hxχ N₀ hN₀
    obtain ⟨D⟩ := datum N hx
    have hxNg : x ∈ D.Ng := D.hKNg (D.hWK D.hzW)
    let U : Opens (A.Regular I) := ⟨ψ ⁻¹' (D.Ng : Set (A.Regular I)), D.Ng.2.preimage ψ.continuous⟩
    have hxU : x ∈ U := show ψ x ∈ D.Ng by rw [hψx]; exact hxNg
    obtain ⟨D'⟩ := datum (D.Ng ⊓ U ⊓ D.W ⊓ N) ⟨⟨⟨hxNg, hxU⟩, D.hzW⟩, hx⟩
    have hKNg : D'.K ⊆ (D.Ng : Set (A.Regular I)) := fun y hy => (D'.hKN hy).1.1.1
    have hKU : D'.K ⊆ (U : Set (A.Regular I)) := fun y hy => (D'.hKN hy).1.1.2
    have hKW : D'.K ⊆ (D.W : Set (A.Regular I)) := fun y hy => (D'.hKN hy).1.2
    have hWK' : (D'.W : Set (A.Regular I)) ⊆ D'.K := D'.hWK
    -- the pushed relative cycle
    let φB : C(↥(bdSet A I), ↥(bdSet A I)) := bdCont A I g
    have hjB : (jB (bdSet A I)).comp φB = φ.comp (jB (bdSet A I)) := rfl
    have dpush : Data (regDim A I) (U : Set (A.Regular I))
        (push R (regDim A I - 1) φB D.a) (push R (regDim A I) φ D.b) := by
      refine ⟨?_, ?_⟩
      · refine (pm_cl (R := R) (A := Subtype.val ⁻¹' (D.Ng : Set (A.Regular I))ᶜ)
          (B := Subtype.val ⁻¹' (U : Set (A.Regular I))ᶜ) φB (fun w hw => ?_) D.data.1).1
        exact hmaps _ hw
      · rw [dd_push, ← push_comp, hjB, push_comp, ← map_add]
        exact push_supp (R := R) φ (A := (D.Ng : Set (A.Regular I))ᶜ)
          (B := (U : Set (A.Regular I))ᶜ) (hmaps _) D.data.2
    obtain ⟨r, hrI, hrB⟩ := D'.main (U : Set (A.Regular I)) _ _ dpush hKU
    obtain ⟨s, hsI, hsB⟩ := D'.main (D.Ng : Set (A.Regular I)) D.a D.b D.data hKNg
    obtain ⟨y₀, hy₀, hy₀B⟩ := D'.hne
    obtain ⟨t, ht⟩ := (D.genI y₀ (hKW (hWK' hy₀)) hy₀B).surjective
      (cl R ({y₀}ᶜ : Set (A.Regular I)) (regDim A I) D'.b)
    have hts : t * s = 1 := by
      refine (D'.genI y₀ hy₀ hy₀B).injective ?_
      change (t * s) • cl R ({y₀}ᶜ : Set (A.Regular I)) (regDim A I) D'.b =
        (1 : R) • cl R ({y₀}ᶜ : Set (A.Regular I)) (regDim A I) D'.b
      rw [mul_smul, ← hsI y₀ (hWK' hy₀) hy₀B, one_smul]
      exact ht
    have invI : ∀ y ∈ D'.K, y ∉ bdSet A I → cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) D'.b =
        t • cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) D.b := by
      intro y hy hyB
      rw [hsI y hy hyB, smul_smul, hts, one_smul]
    have invB : ∀ w : ↥(bdSet A I), w.1 ∈ D'.K →
        cl R ({w}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D'.a =
          t • cl R ({w}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D.a := by
      intro w hw
      rw [hsB w hw, smul_smul, hts, one_smul]
    have actI : ∀ y ∈ D'.K, y ∉ bdSet A I →
        cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) (push R (regDim A I) φ D.b) =
          (r * t) • cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) D.b := by
      intro y hy hyB
      rw [hrI y hy hyB, invI y hy hyB, smul_smul]
    have hzK : z.1 ∈ D'.K := hWK' D'.hzW
    have hct : c = r * t := by
      have hbd : boundaryLineAction A I x hb g h =
          c • 𝟙 (boundaryLine A I x hb R) := by
        unfold chartLineAction at hc
        rw [dif_pos hb] at hc
        exact scalar_of_conj R (chartLine_of_bd A I x hb R) _ c hc
      have hm' : Set.MapsTo φB ({z}ᶜ : Set ↥(bdSet A I)) ({z}ᶜ : Set ↥(bdSet A I)) :=
        bdCont_mapsTo A I x hb g h
      have h1 : pm (R := R) ({z}ᶜ : Set ↥(bdSet A I)) ({z}ᶜ : Set ↥(bdSet A I)) φB hm'
          (regDim A I - 1) (cl R ({z}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D.a) =
          c • cl R ({z}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D.a :=
        ConcreteCategory.congr_hom hbd (cl R ({z}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D.a)
      have h2 : pm (R := R) ({z}ᶜ : Set ↥(bdSet A I)) ({z}ᶜ : Set ↥(bdSet A I)) φB hm'
          (regDim A I - 1) (cl R ({z}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D.a) =
          (r * t) • cl R ({z}ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) D.a := by
        rw [(pm_cl (R := R) φB hm' (data_relB D.data z hxNg)).2, hrB z hzK, invB z hzK, smul_smul]
      exact (D.genB z D.hzW).injective (h1.symm.trans h2)
    obtain ⟨W, hxW, hWle, hWc⟩ := conn_nbhd A I x (D'.W ⊓ N) ⟨D'.hzW, hx⟩
    have hWD' : ∀ y ∈ W, y ∈ D'.K := fun y hy => hWK' (hWle hy).1
    refine ⟨{ W := W, mem := hxW, le := fun y hy => (hWle hy).2, conn := hWc,
              a := D.a, b := D.b
              data := data_mono (fun y hy => hKNg (hWD' y hy)) D.data
              gen := fun y hy hyB => D.genI y (hKW (hWD' y hy)) hyB
              act := ?_ }⟩
    intro y w hy hyB hw hyw hmp
    have hwB : w ∉ bdSet A I := fun hwb => by
      refine hyB (?_ : y.val ∈ A.charts.bd I)
      have h1 : (ψ w).val ∈ A.charts.bd I := A.charts.bd_act I g⁻¹ w.val hwb
      rwa [← hyw, hψφ] at h1
    refine (pm_cl (R := R) φ hmp (data_relI D.data y (hKNg (hWD' y hy)) hyB)).2.trans ?_
    rw [hct]
    exact actI w (hWD' w hw) hwB
  · have hint : interiorLineAction A I x g h = c • 𝟙 (interiorLine A I x R) := by
      unfold chartLineAction at hc
      rw [dif_neg hb] at hc
      exact scalar_of_conj R (chartLine_of_not_bd A I x hb R) _ c hc
    obtain ⟨e, he⟩ := GA.Impl.LineRank.interior_chart A I x hb
    obtain ⟨eR⟩ := GA.Impl.LineRank.line_of_chart R (regDim A I) e x he
    let v : (singularPair R ({x}ᶜ : Set (A.Regular I))).homology (regDim A I) := eR 1
    have vgen : Function.Bijective (fun r : R => r • v) := by
      have : (fun r : R => r • v) = eR := by
        funext r
        show r • eR 1 = eR r
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [this]
      exact eR.bijective
    obtain ⟨b, hbrel, hbv⟩ := cl_surj ({x}ᶜ : Set (A.Regular I)) (regDim A I) v
    obtain ⟨C, hC, hCc, hbC⟩ := compact_supp ((rel_iff_dd (regDim A I) _ b).1 hbrel)
    let N' : Opens (A.Regular I) := ⟨Cᶜ ∩ (bdSet A I)ᶜ ∩ (N : Set (A.Regular I)),
      (hCc.isClosed.isOpen_compl.inter hB.isOpen_compl).inter N.2⟩
    have hxN' : x ∈ N' := ⟨⟨fun hxC => hC hxC rfl, hb⟩, hx⟩
    have d0 : Data (regDim A I) (N' : Set (A.Regular I))
        (0 : singularChain R ↥(bdSet A I) (regDim A I - 1)) b := by
      refine ⟨?_, ?_⟩
      · unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
        rw [map_zero, map_zero]
      · rw [map_zero, add_zero]
        exact supp_mono (A := C) (B := (N' : Set (A.Regular I))ᶜ) (fun y hy hyN => hyN.1.1 hy) _ hbC
    let U : Opens (A.Regular I) := ⟨ψ ⁻¹' (N' : Set (A.Regular I)), N'.2.preimage ψ.continuous⟩
    have hxU : x ∈ U := show ψ x ∈ N' by rw [hψx]; exact hxN'
    have d1 : Data (regDim A I) (U : Set (A.Regular I))
        (0 : singularChain R ↥(bdSet A I) (regDim A I - 1)) (push R (regDim A I) φ b) := by
      refine ⟨?_, ?_⟩
      · unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
        rw [map_zero, map_zero]
      · rw [map_zero, add_zero, dd_push]
        refine push_supp (R := R) φ (A := (N' : Set (A.Regular I))ᶜ)
          (B := (U : Set (A.Regular I))ᶜ) (hmaps _) ?_
        have := d0.2
        rwa [map_zero, add_zero] at this
    obtain ⟨W₂, hW₂N, hxW₂, hW₂, hW₂B⟩ :=
      good_interior A I R x hb (N' ⊓ U) ⟨hxN', hxU⟩
    obtain ⟨s, hs⟩ := exists_data_sec hB N' d0
    obtain ⟨s', hs'⟩ := exists_data_sec hB U d1
    let t := (oSheaf R (bdSet A I) (regDim A I)).res N' W₂ (fun y hy => (hW₂N hy).1) s
    let t' := (oSheaf R (bdSet A I) (regDim A I)).res U W₂ (fun y hy => (hW₂N hy).2) s'
    have ht : ∀ (y : {y : A.Regular I // y ∉ bdSet A I}) (hy : y.1 ∈ W₂),
        ev (regDim A I) W₂ y hy t = cl R ({y.1}ᶜ : Set (A.Regular I)) (regDim A I) b :=
      fun y hy => by
        rw [ev_res]
        exact hs y _
    have ht' : ∀ (y : {y : A.Regular I // y ∉ bdSet A I}) (hy : y.1 ∈ W₂),
        ev (regDim A I) W₂ y hy t' =
          cl R ({y.1}ᶜ : Set (A.Regular I)) (regDim A I) (push R (regDim A I) φ b) :=
      fun y hy => by
        rw [ev_res]
        exact hs' y _
    let xi : {y : A.Regular I // y ∉ bdSet A I} := ⟨x, hb⟩
    have hmx : Set.MapsTo φ ({x}ᶜ : Set (A.Regular I)) ({x}ᶜ : Set (A.Regular I)) :=
      regCont_mapsTo A I x g h
    have hsec : t' = c • t := by
      refine (hW₂ xi hxW₂).injective ?_
      rw [ht', map_smul, ht]
      change cl R ({x}ᶜ : Set (A.Regular I)) (regDim A I) (push R (regDim A I) φ b) =
        c • cl R ({x}ᶜ : Set (A.Regular I)) (regDim A I) b
      rw [← (pm_cl (R := R) φ hmx hbrel).2, hbv]
      exact ConcreteCategory.congr_hom hint v
    have actI : ∀ y ∈ W₂, cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) (push R (regDim A I) φ b) =
        c • cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) b := by
      intro y hy
      rw [← ht' ⟨y, hW₂B y hy⟩ hy, hsec, map_smul, ht]
    have gen : ∀ y ∈ W₂, Function.Bijective
        (fun r : R => r • cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) b) := by
      intro y hy
      let yi : {y : A.Regular I // y ∉ bdSet A I} := ⟨y, hW₂B y hy⟩
      have tgen : Function.Bijective (fun r : R => r • t) := by
        have e1 : (fun r : R => r • v) = (ev (regDim A I) W₂ xi hxW₂) ∘ (fun r : R => r • t) := by
          funext r
          rw [Function.comp_apply, map_smul, ht]
          exact (congrArg (fun w => r • w) hbv).symm
        rw [e1] at vgen
        exact (Function.Bijective.of_comp_iff' (hW₂ xi hxW₂) _).1 vgen
      have e2 : (fun r : R => r • cl R ({y}ᶜ : Set (A.Regular I)) (regDim A I) b) =
          (ev (regDim A I) W₂ yi hy) ∘ (fun r : R => r • t) := by
        funext r
        rw [Function.comp_apply, map_smul, ht]
      rw [e2]
      exact (hW₂ yi hy).comp tgen
    obtain ⟨W, hxW, hWle, hWc⟩ := conn_nbhd A I x (W₂ ⊓ N) ⟨hxW₂, hx⟩
    refine ⟨{ W := W, mem := hxW, le := fun y hy => (hWle hy).2, conn := hWc,
              a := 0, b := b
              data := data_mono (fun y hy => (hW₂N (hWle hy).1).1) d0
              gen := fun y hy _ => gen y (hWle hy).1
              act := ?_ }⟩
    intro y w hy hyB hw _ hmp
    refine (pm_cl (R := R) φ hmp
      (data_relI d0 y (hW₂N (hWle hy).1).1 hyB)).2.trans ?_
    exact actI w (hWle hw).1

/-- **Codimension-zero comparison**: a stabilizer element acts by the same scalar on the
orientation lines of a chart and of a codimension-zero subchart. -/
theorem char_codim0 {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d' : ℤ}
    (B : GA.Atlas Y ι d') (hdim : regDim B I = regDim A I) (j : C(B.Regular I, A.Regular I))
    (hj : Function.Injective j)
    (hjo : IsOpenEmbedding (fun y : ↥(bdSet B I)ᶜ => j y.1))
    (hjB : ∀ y, y ∉ bdSet B I → j y ∉ bdSet A I)
    (gB : Gamma B.lab I) (gA : Gamma A.lab I)
    (hcomm : ∀ y, j (regCont B I gB y) = regCont A I gA (j y))
    (x : B.Regular I) (hxB : B.charts.act I gB x.val = x.val)
    (hxA : A.charts.act I gA (j x).val = (j x).val) (c : R)
    (hcA : chartLineAction (R := R) A I (j x) gA hxA = c • 𝟙 (chartLine A I (j x) R)) :
    chartLineAction (R := R) B I x gB hxB = c • 𝟙 (chartLine B I x R) := by
  obtain ⟨cB, hcB⟩ := exists_scalar B I R x (chartLineAction (R := R) B I x gB hxB)
  have hBB : IsClosed (bdSet B I) := (B.charts.bd_closed I).preimage continuous_subtype_val
  have hBA : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  obtain ⟨GA⟩ := chart_germ A I R (j x) gA hxA c hcA ⊤ trivial
  have GB : ∀ N : Opens (B.Regular I), x ∈ N →
      Nonempty (Germ R (bdSet B I) (regDim A I) (regCont B I gB) cB x N) := by
    intro N hN
    rw [← hdim]
    exact chart_germ B I R x gB hxB cB hcB N hN
  have key : c = cB :=
    germ_compare R (bdSet B I) (bdSet A I) hBB hBA (regDim A I) j hj hjo hjB
      (regCont B I gB) (regCont A I gA) hcomm (regCont_injective B I gB)
      (regCont_injective A I gA)
      (fun y hy hmem => hy (by
        have h1 : (regCont B I gB⁻¹ (regCont B I gB y)).val ∈ B.charts.bd I :=
          B.charts.bd_act I gB⁻¹ _ hmem
        have h2 : regCont B I gB⁻¹ (regCont B I gB y) = y := by
          have := congrArg (fun f : C(B.Regular I, B.Regular I) => f y)
            (regCont_mul B I gB⁻¹ gB)
          rw [inv_mul_cancel, regCont_one] at this
          exact this.symm
        rwa [h2] at h1))
      x (Subtype.ext hxB) (fun V hV => dense_interior B I x V hV) cB c GA GB
      (fun y hy N hyN => good_interior A I R y hy N hyN)
  rw [key]
  exact hcB

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
