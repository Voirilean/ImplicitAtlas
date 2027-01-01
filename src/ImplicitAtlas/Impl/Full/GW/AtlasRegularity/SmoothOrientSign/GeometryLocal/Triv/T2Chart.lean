import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Points.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Restriction.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift.HolomorphicDrop

/-!
# Hausdorff smooth versal curve charts

Refines `KSChart.exists_chart` and `HolomorphicDrop.drop_locally_hol` in the smooth case by
retaining the `T2Space` property of the Schiffer family total space `B × N` through open
restrictions.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

private def curvePatchFromFull' {g n : ℕ} (Pc : FullPatchCore g n) : CurvePatch g n :=
  let C := Pc.toPatchCore
  let F := C.toCurveFamilyData
  { B := F.B
    T := F.T
    F := F.F
    geom := F.geom
    hol := F.hol
    proper := F.proper
    sections := F.sections
    obj := F.obj
    realise := F.realise
    mark := F.mark
    norm := F.norm
    descent := F.descent
    G := C.G
    grp := C.grp
    fin := C.fin
    baseAction := C.baseAction
    totalAction := C.totalAction
    actB := C.actB
    actT := C.actT
    equivariant := C.equivariant
    lift := C.lift
    transport := C.transport
    full := Pc.full }

private lemma t2Space_restrictData {g n : ℕ} (F : CurveFamilyData g n) [T2Space F.T]
    (U : Set F.B) (hU : IsOpen U) : T2Space (restrictData F U hU).T := by
  change T2Space {t : F.T // F.F.proj t ∈ U}
  infer_instance

private lemma t2Space_of_eq {g n : ℕ} {F₁ F₂ : CurveFamilyData g n}
    (h : F₁ = F₂) (hT : T2Space F₂.T) : T2Space F₁.T := by
  subst h
  exact hT

private theorem existsSchifferAtlas_t2
    (g n : ℕ) (hg : stableRange g n) (A : StableMarked g n) (hA : A.val.curve.nodes = ∅)
    (p : Fin (3 * g + n - 3) → A.val.curve.N) (hp : Function.Injective p)
    (hmark : ∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) :
    ∃ (F : CurveFamilyData g n) (b : F.B) (e : MarkedCurve.Iso (F.obj b).val A.val),
      T2Space F.T ∧ (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) ∧
      Nonempty (SchifferAtlas A p F b e) := by
  have hνinj : Function.Injective A.val.curve.ν := fun a b h => by
    by_contra hne
    have : A.val.curve.ν a ∈ A.val.curve.nodes := ⟨a, b, hne, rfl, h.symm⟩
    rw [hA] at this
    exact this
  let eν : A.val.curve.N ≃ A.val.curve.C :=
    Equiv.ofBijective A.val.curve.ν ⟨hνinj, A.val.curve.ν_surjective⟩
  have hinv : Continuous eν.symm := by
    refine A.val.curve.isQuotientMap.continuous_iff.2 ?_
    have e : eν.symm ∘ A.val.curve.ν = id := funext eν.symm_apply_apply
    rw [e]
    exact continuous_id
  haveI : ConnectedSpace A.val.curve.C := A.val.curve.connected
  haveI : ConnectedSpace A.val.curve.N :=
    eν.symm.surjective.connectedSpace hinv
  let q : Fin n → A.val.curve.N := fun j => eν.symm (A.val.mark j)
  have hq : ∀ j, A.val.curve.ν (q j) = A.val.mark j := fun j => eν.apply_symm_apply _
  have hqi : Function.Injective q := fun i j h => A.val.legal.1 (by rw [← hq i, ← hq j, h])
  obtain ⟨S, hSp, hSQ⟩ := exists_setup p hp (range q) (finite_range q) (fun i ⟨j, hj⟩ =>
    hmark i j (by rw [← hj, hq]))
  subst hSp
  have hqO : ∀ j, q j ∈ S.O := fun j => hSQ (mem_range_self j)
  have hgen : ((Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 : ℕ) : ℤ) = g :=
    (genus_smooth A.val.curve hA).symm.trans A.val.genus_eq
  have hst : 2 < 2 * (Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2) + n := by
    have e : Module.finrank ℚ (VFC.HQ 1 A.val.curve.N) / 2 = g := by exact_mod_cast hgen
    rw [e]
    exact hg
  let F : CurveFamilyData g n := Setup.data q hqO hqi hgen hst
  let e : MarkedCurve.Iso (F.obj S.centre).val A.val :=
    { lift := S.centreDiffeo
      hom := eν
      hom_ν := fun _ => rfl
      hom_mark := hq }
  have hT2 : T2Space F.T := by
    change T2Space (S.B × A.val.curve.N)
    infer_instance
  refine ⟨F, S.centre, e, hT2, fun x => S.curve_nodes x, ⟨?_⟩⟩
  exact
    { outerDomain := S.O
      innerDomain := S.D
      outer_open := S.O_open
      inner_open := fun i => by
        have e : S.D i = (S.uc i).source ∩ S.uc i ⁻¹' Metric.ball 0 S.ρ := by
          ext y
          simp only [Setup.D, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
          rfl
        rw [e]
        exact (S.uc i).isOpen_inter_preimage Metric.isOpen_ball
      center_mem := fun i => ⟨mem_chart_source ℂ _, by
        rw [S.uc_apply, sub_self, norm_zero]
        exact S.pos⟩
      center_not_outer := fun i h => h (mem_iUnion.2 ⟨i, S.mem_K_iff.2 ⟨mem_chart_source ℂ _, by
        rw [S.uc_apply, sub_self, norm_zero]
        linarith [S.pos]⟩⟩)
      inner_pairwise := fun i j hij => disjoint_left.2 fun y hi hj => hij (S.D_disjoint hi hj)
      inner_chart_source := fun _ _ h => h.1
      cover := fun x => by
        by_cases h : x ∈ S.O
        · exact Or.inl h
        · obtain ⟨i, hi⟩ := S.mem_K_of_not_mem_O h
          exact Or.inr ⟨i, S.K_sub_D i hi⟩
      marked_outer := fun x j h => by
        have e : x = q j := hνinj (h.trans (hq j).symm)
        rw [e]
        exact hqO j
      outerOpen := show Set (Tot S) from {c : S.B × A.val.curve.N | c.2 ∈ S.O}
      innerOpen := fun i => show Set (Tot S) from {c : S.B × A.val.curve.N | c.2 ∈ S.D i}
      outerOpen_open := show IsOpen {c : S.B × A.val.curve.N | c.2 ∈ S.O} from
        S.O_open.preimage continuous_snd
      innerOpen_open := fun i => show IsOpen {c : S.B × A.val.curve.N | c.2 ∈ S.D i} by
        have e : S.D i = (S.uc i).source ∩ S.uc i ⁻¹' Metric.ball 0 S.ρ := by
          ext y
          simp only [Setup.D, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball_zero_iff]
          rfl
        have ho : IsOpen (S.D i) := by
          rw [e]
          exact (S.uc i).isOpen_inter_preimage Metric.isOpen_ball
        exact ho.preimage continuous_snd
      outerMap := fun c => (show S.B × A.val.curve.N from c).2
      innerMap := fun i c => W S.a ((show S.B × A.val.curve.N from c).1.1 i)
        (S.uc i (show S.B × A.val.curve.N from c).2)
      outer_hol := by
        intro c hc
        refine ContMDiffAt.contMDiffWithinAt ?_
        set y : A.val.curve.N := (show S.B × A.val.curve.N from c).2 with hy
        have hys : c ∈ (S.Th (.inl y)).source :=
          (S.mem_Th_source _ (show S.B × A.val.curve.N from c).1 y).2
            ⟨mem_chart_source ℂ y, hc⟩
        have e : (fun c : Tot S => (show S.B × A.val.curve.N from c).2) =ᶠ[𝓝 c]
            fun c' => (chartAt ℂ y).symm ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c')).2 := by
          filter_upwards [(S.Th (.inl y)).open_source.mem_nhds hys] with c' hc'
          have h' := (S.mem_Th_source (.inl y) (show S.B × A.val.curve.N from c').1
            (show S.B × A.val.curve.N from c').2).1 hc'
          have e' : S.Th (.inl y) c' = Setup.L (3 * g + n - 3)
              ((show S.B × A.val.curve.N from c').1.1,
                chartAt ℂ y (show S.B × A.val.curve.N from c').2) :=
            S.Th_apply (.inl y) (show S.B × A.val.curve.N from c').1
              (show S.B × A.val.curve.N from c').2
          rw [e', ContinuousLinearEquiv.symm_apply_apply]
          exact ((chartAt ℂ y).left_inv h'.1).symm
        refine ContMDiffAt.congr_of_eventuallyEq ?_ e
        have h1 : ContDiff ℂ ω (fun z : Fin (3 * g + n - 3 + 1) → ℂ =>
            ((Setup.L (3 * g + n - 3)).symm z).2) := Setup.contDiff_Lsymm.snd
        have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
            (fun c' : Tot S => ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c')).2) c :=
          h1.contMDiff.contMDiffAt.comp c (S.Th_contMDiffAt _ hys)
        have e' : ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c)).2 = chartAt ℂ y y := by
          have e'' : S.Th (.inl y) c = Setup.L (3 * g + n - 3)
              ((show S.B × A.val.curve.N from c).1.1, chartAt ℂ y y) :=
            S.Th_apply (.inl y) (show S.B × A.val.curve.N from c).1 y
          rw [e'', ContinuousLinearEquiv.symm_apply_apply]
        have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ y).symm
            ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c)).2 := by
          rw [e']
          exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := y)).contMDiffAt
            ((chartAt ℂ y).open_target.mem_nhds
              ((chartAt ℂ y).map_source (mem_chart_source ℂ y)))
        exact ContMDiffAt.comp (g := (chartAt ℂ y).symm)
          (f := fun c' : Tot S => ((Setup.L (3 * g + n - 3)).symm (S.Th (.inl y) c')).2) c h3 h2
      inner_hol := fun i c hc => by
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hys : c ∈ (S.Th (.inr i)).source :=
          (S.mem_Th_source _ (show S.B × A.val.curve.N from c).1
            (show S.B × A.val.curve.N from c).2).2 hc
        have e : (fun c : Tot S => W S.a ((show S.B × A.val.curve.N from c).1.1 i)
              (S.uc i (show S.B × A.val.curve.N from c).2)) =
            fun c' => ((Setup.L (3 * g + n - 3)).symm (S.Th (.inr i) c')).2 := by
          funext c'
          have e' : S.Th (.inr i) c' = Setup.L (3 * g + n - 3)
              ((show S.B × A.val.curve.N from c').1.1, W S.a
                ((show S.B × A.val.curve.N from c').1.1 i)
                (S.uc i (show S.B × A.val.curve.N from c').2)) :=
            S.Th_apply (.inr i) (show S.B × A.val.curve.N from c').1
              (show S.B × A.val.curve.N from c').2
          rw [e', ContinuousLinearEquiv.symm_apply_apply]
        show ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω
          (fun c : Tot S => W S.a ((show S.B × A.val.curve.N from c).1.1 i)
            (S.uc i (show S.B × A.val.curve.N from c).2)) c
        rw [e]
        have h1 : ContDiff ℂ ω (fun z : Fin (3 * g + n - 3 + 1) → ℂ =>
            ((Setup.L (3 * g + n - 3)).symm z).2) := Setup.contDiff_Lsymm.snd
        exact h1.contMDiff.contMDiffAt.comp c (S.Th_contMDiffAt _ hys)
      outer_central := fun x hx => ⟨hx, rfl⟩
      inner_central := fun i x hx => ⟨hx, S.psi_zero_apply i x⟩
      paramOpen := univ
      param_open := isOpen_univ
      param_mem := mem_univ _
      parameter := fun s => (show S.B from s).1
      param_hol := (contMDiff_subtype_val (I := 𝓘(ℂ, BaseModel g n))).contMDiffOn
      param_zero := rfl
      param_deriv := mfderiv_opens_val S.B S.centre
      overlap_chart := fun _ _ _ h => h.1
      overlap_nonzero := fun i y ho hi => by
        set c : S.B × A.val.curve.N := y with hc
        exact norm_pos_iff.1 (S.a_pos.trans (S.large (c.1.2 i) (S.outer_norm ho hi.1)
          (W_spec S.a_pos (S.small (c.1.2 i)) _)))
      transition := fun i y ho hi => by
        set c : S.B × A.val.curve.N := y with hc
        have h := W_spec S.a_pos (S.small (c.1.2 i)) (S.uc i c.2)
        have hw := S.large (c.1.2 i) (S.outer_norm ho hi.1) h
        rw [kap_eq_inv hw.le, ← div_eq_mul_inv] at h
        exact (S.uc_apply i c.2).symm.trans h.symm
      marks_fixed := fun _ => Eventually.of_forall fun _ => rfl }

/-- Smooth versal curve chart with Hausdorff total space. -/
theorem exists_smooth_versal_t2 (g n : ℕ) (hg : stableRange g n)
    (A : StableMarked g n) (hnodes : A.val.curve.nodes = ∅) :
    ∃ (P : CurvePatch g n) (hp : VersalPatch P) (b : P.B),
      T2Space P.T ∧ KSInjective (P.toData hp.1) b ∧ Nonempty (MarkedCurve.Iso (P.obj b).val A.val) := by
  obtain ⟨p, hp, hmark, hind⟩ := chooseMarkedSchifferPoints g n hg A hnodes
  obtain ⟨F₀, b₀, e₀, hT2₀, hsmooth₀, ⟨S₀⟩⟩ := existsSchifferAtlas_t2 g n hg A hnodes p hp hmark
  have hKS₀ : KSInjective F₀ b₀ := by
    intro v ξ h1 h2 h3 h4
    obtain ⟨η, hreg, hprincipal⟩ := extractSchifferLift g n A p F₀ b₀ e₀ S₀ v ξ h1 h2 h3 h4
    exact hind v η hreg hprincipal
  obtain ⟨U, hU, hbU, hKSU⟩ := ksInjectiveOpen g n hg F₀ hsmooth₀ b₀ hKS₀
  let F : CurveFamilyData g n := restrictData F₀ U hU
  haveI : T2Space F₀.T := hT2₀
  haveI hT2F : T2Space F.T := t2Space_restrictData F₀ U hU
  let b : F.B := ⟨b₀, hbU⟩
  have hF : ∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅ :=
    fun x => ⟨restrict_KSInjective F₀ U hU x (hKSU x.1 x.2), hsmooth₀ x.1⟩
  have hUNIV := Smooth.Universality.exists_unique_classification
  obtain ⟨V, hV, hbV, Pc, hPcData, hA, hcentral⟩ :=
    Smooth.Assembly.CompleteGroupAction.patchCore_of_univ_full_centre g n hg A hnodes F b hF ⟨e₀⟩ hUNIV
  haveI hT2Pc : T2Space Pc.toCurveFamilyData.T :=
    t2Space_of_eq hPcData (t2Space_restrictData F V hV)
  have hPc : ∀ x : Pc.toCurveFamilyData.B,
      KSInjective Pc.toCurveFamilyData x ∧ (Pc.toCurveFamilyData.obj x).val.curve.nodes = ∅ := by
    rw [hPcData]
    exact fun x => ⟨restrict_KSInjective F V hV x (hF x.1).1, (hF x.1).2⟩
  obtain ⟨W, hW, hbW, hinv, hfull⟩ :=
    Smooth.Assembly.Fullness.full_near_centre g n hg Pc.toCurveFamilyData Pc.centre hPc hUNIV
      Pc.G Pc.actB Pc.actT Pc.equivariant Pc.fix_centre Pc.lift Pc.transport Pc.faithful hcentral
  obtain ⟨Pc', hPc'Data, hPc'G, y, ⟨ey⟩⟩ :=
    fullPatchCore_of_full_on_open g n Pc W hW hbW hinv hfull
  have hT2Pc' : T2Space Pc'.toPatchCore.toCurveFamilyData.T :=
    t2Space_of_eq hPc'Data (t2Space_restrictData Pc.toCurveFamilyData W hW)
  have hPc' : ∀ x : Pc'.toPatchCore.toCurveFamilyData.B,
      KSInjective Pc'.toPatchCore.toCurveFamilyData x ∧
      (Pc'.toPatchCore.toCurveFamilyData.obj x).val.curve.nodes = ∅ := by
    rw [hPc'Data]
    exact fun x => ⟨restrict_KSInjective Pc.toCurveFamilyData W hW x (hPc x.1).1, (hPc x.1).2⟩
  let P : CurvePatch g n := curvePatchFromFull' Pc'
  have hP : WT.HolomorphicPatch P := Pc'.toPatchCore.toCurveFamilyData.holNorm
  have hVersal : VersalPatch P := by
    apply Compat.Basic.versalPatch_of_classification g n P hP
    intro Q z c e
    exact (hUNIV g n hg Pc'.toPatchCore.toCurveFamilyData z (hPc' z).2 (hPc' z).1 Q c e).1
  obtain ⟨eA⟩ := hA
  exact ⟨P, hVersal, y, hT2Pc', (hPc' y).1, ⟨ey.trans eA⟩⟩

/-- Drop auxiliary markings locally holomorphically into a smooth versal chart with `T2Space P.T`. -/
theorem drop_locally_hol_smooth_t2 {g n k m : ℕ} (h : m = n + k) (hg : stableRange g n)
    (Q : CurveFamilyData g m) (c : Q.B)
    (hnodes : (Q.obj c).val.curve.nodes = ∅)
    (hs : IsStable (markedRelation g n)
      (dropAux (n := n) (r := k) (Move.castCurve (Q.obj c).val h))) :
    ∃ (P : CurvePatch g n), VersalPatch P ∧ T2Space P.T ∧
      ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T),
        IsOpen S ∧ c ∈ S ∧
        ContMDiffOn 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, BaseModel g n) ω f S ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g n) ω u (Q.F.proj ⁻¹' S) ∧
        ∀ y ∈ S, ∃ i : MarkedCurve.Iso
            (dropAux (n := n) (r := k) (Move.castCurve (Q.obj y).val h)) (P.obj (f y)).val,
          ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  let A := Move.castCurve (Q.obj c).val h
  have hAnodes : (dropAux (n := n) (r := k) A).curve.nodes = ∅ := hnodes
  obtain ⟨P, hP, a, hT2, hk, ⟨i⟩⟩ := exists_smooth_versal_t2 g n hg ⟨dropAux A, hs⟩ hAnodes
  obtain ⟨G, b, e, d, q, hG, hd, hq, hr⟩ :=
    HighOrder.Lift.enlarge_hol (P.toData hP.1) hg a A i.symm hk
  obtain ⟨S, f, u, ho, hc, hf, hu, he⟩ :=
    HighOrder.Lift.classify_as_hol h (by unfold stableRange at *; omega) G b hG Q c e
  refine ⟨P, hP, hT2, S, d ∘ f, q ∘ u, ho, hc,
    (hd.contMDiffOn (s := univ)).comp hf (fun _ _ => mem_univ _),
    (hq.contMDiffOn (s := univ)).comp hu (fun _ _ => mem_univ _), ?_⟩
  intro y hy
  obtain ⟨p, hp⟩ := he y hy
  obtain ⟨r, hrr⟩ := hr (f y)
  exact ⟨(Move.restrictIso (n := n) (k := k) p).trans r,
    fun x => (congrArg q (hp x)).trans (hrr (p.hom x))⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv
end
