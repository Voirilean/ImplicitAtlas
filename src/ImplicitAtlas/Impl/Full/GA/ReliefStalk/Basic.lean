import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Model
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic

/-!
# The stalk identification by relief cycles (Pardon, A.6.2–A.6.5, A.6.7)

The stalks of `o_{X^reg} = j_* o_{X^reg ∖ ∂X}` are the lines of the chart, and its sections are
computed by relief cycles.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ReliefStalk

theorem eqToHom_cancel (R : Type) [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) (h' : N = M)
    (x : N) : (eqToHom h).hom ((eqToHom h').hom x) = x := by
  subst h
  rfl

theorem pairMap_pr (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (c : singularChain R X k) :
    (pairMap R A B f hf).f k (pr R A k c) = pr R B k (push R k f c) :=
  congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f k c)
    (pairMap_proj R A B f hf)

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι)

/-- The half space chart of the regular locus at a boundary point. -/
theorem half_chart (x : A.Regular I) (hx : x.val ∈ A.charts.bd I) :
    ∃ m : ℕ, regDim A I = m + 1 ∧ ∃ χ : PartialHomeomorph (A.Regular I) (Half m),
      x ∈ χ.source ∧ ∀ w ∈ χ.source, (w ∈ bdSet A I ↔ (χ w).1.1 = 0) := by
  classical
  rcases LineRank.projection A I x with ⟨_, _, e, hxe, h⟩ | ⟨m, hm, e, hxe, _, h⟩
  · exact absurd hx (h _ hxe).2
  have hm' : regDim A I = m + 1 := by
    unfold regDim
    omega
  refine ⟨m, hm', ?_⟩
  let g : Half m → (Set.Ici (0 : ℝ) × VFC.Rn m) × E A.lab (I \ I) := fun w => (w, 0)
  have hg : Continuous g := continuous_id.prod_mk continuous_const
  have key : ∀ v : A.Regular I, v.val ∈ e.source → g (e v.val).1 = e v.val :=
    fun v _ => Prod.ext rfl (LineRank.added_unique A I _ _)
  let inv : Half m → A.Regular I := fun w =>
    if h : e.symm (g w) ∈ A.charts.reg I then ⟨e.symm (g w), h⟩ else x
  let T : Set (Half m) := g ⁻¹' (e.target ∩ e.symm ⁻¹' A.charts.reg I)
  have inv_val : ∀ w ∈ T, (inv w).val = e.symm (g w) := by
    intro w hw
    have h1 : e.symm (g w) ∈ A.charts.reg I := hw.2
    simp only [inv, dif_pos h1]
  have back : ∀ v : A.Regular I, v.val ∈ e.source → e.symm (g (e v.val).1) = v.val := by
    intro v hv
    rw [key v hv, e.left_inv hv]
  have toT : ∀ v : A.Regular I, v.val ∈ e.source → (e v.val).1 ∈ T := by
    intro v hv
    refine ⟨?_, ?_⟩
    · show g (e v.val).1 ∈ e.target
      rw [key v hv]
      exact e.map_source hv
    · show e.symm (g (e v.val).1) ∈ A.charts.reg I
      rw [back v hv]
      exact v.2
  let χ : PartialHomeomorph (A.Regular I) (Half m) :=
    { toFun := fun v => (e v.val).1
      invFun := inv
      source := Subtype.val ⁻¹' e.source
      target := T
      map_source' := fun v hv => toT v hv
      map_target' := fun w hw => by
        show (inv w).val ∈ e.source
        rw [inv_val w hw]
        exact e.map_target hw.1
      left_inv' := fun v hv => by
        apply Subtype.ext
        rw [inv_val _ (toT v hv)]
        exact back v hv
      right_inv' := fun w hw => by
        show (e (inv w).val).1 = w
        have h1 : g w ∈ e.target := hw.1
        rw [inv_val w hw, e.right_inv h1]
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := (e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (A.reg_open I)).preimage hg
      continuousOn_toFun := continuous_fst.comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn (Set.mapsTo_preimage _ _))
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        refine continuous_induced_rng.mpr ?_
        have e1 : (Subtype.val ∘ T.restrict inv) = fun w : T => e.symm (g w.1) :=
          funext fun w => inv_val w.1 w.2
        rw [e1]
        exact e.continuousOn_symm.comp_continuous (hg.comp continuous_subtype_val)
          fun w => w.2.1 }
  exact ⟨χ, hxe, fun w hw => (h _ hw).2⟩

variable (R : Type) [CommRing R]

/-- The relief cycle of a relative cycle of the cone, given by absolute chains. -/
def mkCycle (K : KSet (A.Regular I)) (a : singularChain R ↥(bdSet A I) (regDim A I - 1))
    (b : singularChain R (A.Regular I) (regDim A I))
    (h : Data (regDim A I) K.1 a b) : ReliefCycle A I R K where
  bdChain := pr R (reliefBdSet A I K)ᶜ (regDim A I - 1) a
  chain := pr R K.1ᶜ (regDim A I) b
  bd_closed := h.1
  boundary_eq := by
    have e1 : (singularPair R K.1ᶜ).d (regDim A I) (regDim A I - 1) (pr R K.1ᶜ (regDim A I) b) =
        pr R K.1ᶜ (regDim A I - 1) (dd (regDim A I) b) :=
      ConcreteCategory.congr_hom
        ((singularPairProj R K.1ᶜ).comm (regDim A I) (regDim A I - 1)) b
    have e2 := pairMap_pr R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy)
      (regDim A I - 1) a
    rw [e1, e2, eq_neg_iff_add_eq_zero, ← map_add, pr_eq_zero]
    exact h.2

/-- A relative cycle represents the value whose boundary and interior parts it computes. -/
theorem represents (K : KSet (A.Regular I)) (a : singularChain R ↥(bdSet A I) (regDim A I - 1))
    (b : singularChain R (A.Regular I) (regDim A I)) (h : Data (regDim A I) K.1 a b)
    (z : A.Regular I) (hz : z ∈ K.1) (v : chartLine A I z R)
    (hbd : ∀ hb : z.val ∈ A.charts.bd I, (eqToHom (chartLine_of_bd A I z hb R)).hom v =
      cl R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a)
    (hint : ∀ hb : z.val ∉ A.charts.bd I, (eqToHom (chartLine_of_not_bd A I z hb R)).hom v =
      cl R ({z}ᶜ : Set (A.Regular I)) (regDim A I) b) :
    (mkCycle A I R K a b h).Represents z hz v := by
  unfold ReliefCycle.Represents
  split_ifs with hb
  · have r : Rel R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a :=
      data_relB h ⟨z, hb⟩ hz
    have e : (mkCycle A I R K a b h).pointBdChain z hb hz =
        pr R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a := by
      refine (pairMap_pr R (reliefBdSet A I K)ᶜ ({⟨z, hb⟩} : Set (BoundaryRegular A I))ᶜ
        (bdSetIdent A I) (mapsTo_bd_singleton z hb hz) (regDim A I - 1) a).trans ?_
      exact congrArg (pr R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1))
        (push_id (R := R) (X := BoundaryRegular A I) (regDim A I - 1) a)
    rw [e]
    exact ⟨r, (hbd hb).trans (cl_of r)⟩
  · have r : Rel R ({z}ᶜ : Set (A.Regular I)) (regDim A I) b := data_relI h z hz hb
    have e : (mkCycle A I R K a b h).pointChain z hz =
        pr R ({z}ᶜ : Set (A.Regular I)) (regDim A I) b := by
      refine (pairMap_pr R K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id (A.Regular I))
        (mapsTo_compl_singleton z hz) (regDim A I) b).trans ?_
      exact congrArg (pr R ({z}ᶜ : Set (A.Regular I)) (regDim A I))
        (push_id (R := R) (regDim A I) b)
    rw [e]
    exact ⟨r, (hint hb).trans (cl_of r)⟩

/-- **Pardon, A.6.2–A.6.5**: the stalks of `o_{X^reg}` are the lines of the chart and its sections
are computed by relief cycles. -/
theorem stalkByRelief (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R] :
    ∀ I : Finset ι, StalkIdentificationByRelief A I R := by
  intro I
  have hB : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  have datum : ∀ (z : ↥(bdSet A I)) (N₀ : Opens (A.Regular I)), z.1 ∈ N₀ →
      Nonempty (Datum R (bdSet A I) (regDim A I) N₀ z) := by
    intro z N₀ hz
    obtain ⟨m, hm, χ, hzχ, hχ⟩ := half_chart A I z.1 z.2
    rw [hm]
    exact exists_datum R hB m χ hχ z hzχ N₀ hz
  have nbhd : ∀ x : A.Regular I, x.val ∉ A.charts.bd I → ∀ N : Opens (A.Regular I), x ∈ N →
      ∃ (W : Opens (A.Regular I)) (K : Set (A.Regular I)), x ∈ W ∧ (W : Set (A.Regular I)) ⊆ K ∧
        K ⊆ (N : Set (A.Regular I)) ∧ IsCompact K ∧ (∀ y ∈ K, y ∉ bdSet A I) ∧
        Good (R := R) (B := bdSet A I) (regDim A I) W := by
    intro x hx N hxN
    obtain ⟨e, he⟩ := LineRank.interior_chart A I x hx
    exact interior_nbhd R hB (regDim A I) e x he hx N hxN
  have stalk : ∀ x : A.Regular I,
      ∃ φ : HA.openStalk (regularOrientation A I R) x ≅ chartLine A I x R,
        (∀ (hb : x.val ∈ A.charts.bd I) (N : Opens (A.Regular I)) (hz : x ∈ N)
          (a' : singularChain R ↥(bdSet A I) (regDim A I - 1))
          (b' : singularChain R (A.Regular I) (regDim A I)),
          Data (regDim A I) (N : Set (A.Regular I)) a' b' →
          ∀ s : (oSheaf R (bdSet A I) (regDim A I)).obj N,
          (∀ (y : {y : A.Regular I // y ∉ bdSet A I}) (hy : y.1 ∈ N),
            ev (regDim A I) N y hy s = cl R ({y.1}ᶜ : Set (A.Regular I)) (regDim A I) b') →
          (eqToHom (chartLine_of_bd A I x hb R)).hom
              (φ.hom.hom (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) N x hz s)) =
            cl R ({⟨x, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a') ∧
        (∀ (hb : x.val ∉ A.charts.bd I) (N : Opens (A.Regular I)) (hz : x ∈ N)
          (s : (oSheaf R (bdSet A I) (regDim A I)).obj N),
          (eqToHom (chartLine_of_not_bd A I x hb R)).hom
              (φ.hom.hom (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) N x hz s)) =
            ev (regDim A I) N ⟨x, hb⟩ hz s) := by
    intro x
    by_cases hx : x.val ∈ A.charts.bd I
    · let z : ↥(bdSet A I) := ⟨x, hx⟩
      obtain ⟨Φ, hΦ⟩ := exists_bdStalk (R := R) (n := regDim A I) hB z (datum z)
      let φ₀ : HA.openStalk (regularOrientation A I R) x ≅ boundaryLine A I x hx R :=
        Φ.toModuleIso
      refine ⟨φ₀ ≪≫ eqToIso (chartLine_of_bd A I x hx R).symm,
        fun hb N hz a' b' h s hs => ?_, fun hb => absurd hx hb⟩
      exact (eqToHom_cancel R (chartLine_of_bd A I x hb R) (chartLine_of_bd A I x hx R).symm
        (Φ (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) N x hz s))).trans (hΦ N hz a' b' h s hs)
    · let y : {y : A.Regular I // y ∉ bdSet A I} := ⟨x, hx⟩
      have bij : Function.Bijective (evStalk (R := R) (B := bdSet A I) (regDim A I) y) := by
        refine evStalk_bij (R := R) (B := bdSet A I) (regDim A I) y fun N hN => ?_
        obtain ⟨W, K, hxW, hWK, hKN, _, _, hW⟩ := nbhd x hx N hN
        exact ⟨W, fun w hw => hKN (hWK hw), hxW, hW⟩
      let φ₀ : HA.openStalk (regularOrientation A I R) x ≅ interiorLine A I x R :=
        (LinearEquiv.ofBijective _ bij).toModuleIso
      refine ⟨φ₀ ≪≫ eqToIso (chartLine_of_not_bd A I x hx R).symm,
        fun hb => absurd hb hx, fun hb N hz s => ?_⟩
      exact (eqToHom_cancel R (chartLine_of_not_bd A I x hb R) (chartLine_of_not_bd A I x hx R).symm
        (evStalk (regDim A I) y (HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) N x hz s))).trans
        (evStalk_germ (regDim A I) y N hz s)
  choose Φ hΦb hΦi using stalk
  refine ⟨Φ, ?_, ?_⟩
  · intro U a z₀ hz₀
    by_cases hb : z₀.val ∈ A.charts.bd I
    · obtain ⟨D⟩ := datum ⟨z₀, hb⟩ U hz₀
      have hDU : D.W ≤ U := fun x hx => D.hKN (D.hWK hx)
      have hWNg : D.W ≤ D.Ng := fun x hx => D.hKNg (D.hWK hx)
      obtain ⟨sg, hsg⟩ := exists_data_sec hB D.Ng D.data
      let s₀ := (oSheaf R (bdSet A I) (regDim A I)).res D.Ng D.W hWNg sg
      have hs₀ : ∀ (y : {y : A.Regular I // y ∉ bdSet A I}) (hy : y.1 ∈ D.W),
          ev (regDim A I) D.W y hy s₀ =
            cl R ({y.1}ᶜ : Set (A.Regular I)) (regDim A I) D.b := fun y hy => by
        rw [ev_res]
        exact hsg y (hWNg hy)
      let aW := (oSheaf R (bdSet A I) (regDim A I)).res U D.W hDU a
      obtain ⟨y, hyW, hyB⟩ := D.hne
      obtain ⟨r, hr⟩ := (D.genI y hyW hyB).surjective (ev (regDim A I) D.W ⟨y, hyB⟩ hyW aW)
      have haW : aW = r • s₀ := by
        refine (D.good ⟨y, hyB⟩ hyW).injective ?_
        rw [map_smul, hs₀]
        exact hr.symm
      obtain ⟨D'⟩ := datum ⟨z₀, hb⟩ D.W D.hzW
      have hK' : D'.K ⊆ (D.W : Set (A.Regular I)) := D'.hKN
      have dW : Data (regDim A I) (D.W : Set (A.Regular I)) (r • D.a) (r • D.b) :=
        data_mono (fun x hx => hWNg hx) (data_smul r D.data)
      refine ⟨⟨D'.K, D'.hK⟩, interior_maximal D'.hWK D'.W.2 D'.hzW, fun x hx => hDU (hK' hx),
        mkCycle A I R ⟨D'.K, D'.hK⟩ (r • D.a) (r • D.b) (data_mono hK' dW), fun z hz => ?_⟩
      have hzW : z ∈ D.W := hK' hz
      have hg : HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) U z (hDU hzW) a =
          HA.openGerm (oSheaf R (bdSet A I) (regDim A I)) D.W z hzW (r • s₀) := by
        rw [← haW]
        exact (HA.openGerm_res (oSheaf R (bdSet A I) (regDim A I)) hDU z hzW a).symm
      refine represents A I R _ _ _ _ z hz _ (fun hbz => ?_) (fun hbz => ?_)
      · refine (congrArg (fun w => (eqToHom (chartLine_of_bd A I z hbz R)).hom
          ((Φ z).hom.hom w)) hg).trans ?_
        refine hΦb z hbz D.W hzW (r • D.a) (r • D.b) dW (r • s₀) fun y hy => ?_
        rw [map_smul, hs₀, cl_smul r (data_relI D.data y.1 (hWNg hy) y.2)]
      · refine (congrArg (fun w => (eqToHom (chartLine_of_not_bd A I z hbz R)).hom
          ((Φ z).hom.hom w)) hg).trans ((hΦi z hbz D.W hzW (r • s₀)).trans ?_)
        rw [map_smul, hs₀ ⟨z, hbz⟩ hzW, cl_smul r (data_relI D.data z (hWNg hzW) hbz)]
    · obtain ⟨W, K, hzW, hWK, hKU, hK, hKB, _⟩ := nbhd z₀ hb U hz₀
      have hrange : K ⊆ Set.range (jInt (bdSet A I)) := fun y hy => ⟨⟨y, hKB y hy⟩, rfl⟩
      let L : KSet {y : A.Regular I // y ∉ bdSet A I} :=
        ⟨jInt (bdSet A I) ⁻¹' K,
          (jInt_openEmbedding hB).isEmbedding.isInducing.isCompact_preimage' hK hrange⟩
      have hLU : L.1 ⊆ (preU (bdSet A I) U).1 := Set.preimage_mono hKU
      have himg : jInt (bdSet A I) '' L.1 = K := Set.image_preimage_eq_of_subset hrange
      obtain ⟨b₀, hb₀, hcl⟩ := cl_surj (jInt (bdSet A I) '' L.1)ᶜ (regDim A I)
        (val (R := R) (B := bdSet A I) (regDim A I) U L hLU a)
      have h0 : Data (regDim A I) K (0 : singularChain R ↥(bdSet A I) (regDim A I - 1)) b₀ := by
        refine ⟨?_, ?_⟩
        · unfold Rel
          rw [map_zero, map_zero]
        · rw [map_zero, add_zero, ← rel_iff_dd]
          exact rel_mono (by rw [himg]) hb₀
      refine ⟨⟨K, hK⟩, interior_maximal hWK W.2 hzW, hKU, mkCycle A I R ⟨K, hK⟩ 0 b₀ h0,
        fun z hz => ?_⟩
      refine represents A I R _ _ _ _ z hz _ (fun hbz => absurd hbz (hKB z hz)) (fun hbz => ?_)
      refine (hΦi z hbz U (hKU hz) a).trans ?_
      have hzL : (⟨z, hbz⟩ : {y : A.Regular I // y ∉ bdSet A I}) ∈ L.1 := hz
      rw [ev_val (regDim A I) U ⟨z, hbz⟩ (hKU hz) L hLU hzL, ← hcl]
      exact rs_cl _ hb₀
  · intro K c
    obtain ⟨bdC, chn, hclosed, hbdry⟩ := c
    obtain ⟨a₀, rfl⟩ := pr_surj (R := R) (reliefBdSet A I K)ᶜ (regDim A I - 1) bdC
    obtain ⟨b₀, rfl⟩ := pr_surj (R := R) (K.1ᶜ : Set (A.Regular I)) (regDim A I) chn
    have h2 : dd (regDim A I) b₀ + push R (regDim A I - 1) (jB (bdSet A I)) a₀ ∈
        supp R (K.1ᶜ : Set (A.Regular I)) (regDim A I - 1) := by
      have e1 : (singularPair R K.1ᶜ).d (regDim A I) (regDim A I - 1)
          (pr R K.1ᶜ (regDim A I) b₀) = pr R K.1ᶜ (regDim A I - 1) (dd (regDim A I) b₀) :=
        ConcreteCategory.congr_hom
          ((singularPairProj R K.1ᶜ).comm (regDim A I) (regDim A I - 1)) b₀
      have e2 := pairMap_pr R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy)
        (regDim A I - 1) a₀
      rw [e1, e2, eq_neg_iff_add_eq_zero, ← map_add, pr_eq_zero] at hbdry
      exact hbdry
    have h1 : Rel R (Subtype.val ⁻¹' K.1ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) a₀ := hclosed
    obtain ⟨C₁, hC₁, hC₁c, h1C⟩ := compact_rel h1
    obtain ⟨C₂, hC₂, hC₂c, h2C⟩ := compact_supp h2
    let N : Opens (A.Regular I) := ⟨(Subtype.val '' C₁ ∪ C₂)ᶜ,
      ((hC₁c.image continuous_subtype_val).union hC₂c).isClosed.isOpen_compl⟩
    have hKN : K.1 ⊆ (N : Set (A.Regular I)) := by
      intro x hx hmem
      rcases hmem with ⟨w, hw, rfl⟩ | hmem
      · exact hC₁ hw hx
      · exact hC₂ hmem hx
    have dN : Data (regDim A I) (N : Set (A.Regular I)) a₀ b₀ := by
      have hc : (N : Set (A.Regular I))ᶜ = Subtype.val '' C₁ ∪ C₂ := compl_compl _
      refine ⟨rel_mono (fun w hw => ?_) h1C, supp_mono (fun x hx => ?_) _ h2C⟩
      · show w.1 ∈ (N : Set (A.Regular I))ᶜ
        rw [hc]
        exact Or.inl ⟨w, hw, rfl⟩
      · rw [hc]
        exact Or.inr hx
    obtain ⟨s, hs⟩ := exists_data_sec hB N dN
    refine ⟨N, hKN, s, fun z hz => ?_⟩
    exact represents A I R K a₀ b₀ ⟨h1, h2⟩ z hz _
      (fun hbz => hΦb z hbz N (hKN hz) a₀ b₀ dN s hs)
      (fun hbz => (hΦi z hbz N (hKN hz) s).trans (hs ⟨z, hbz⟩ (hKN hz)))

end ImplicitAtlas.Full.GA.Impl.ReliefStalk
end
