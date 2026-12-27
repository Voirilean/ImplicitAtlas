import ImplicitAtlas.Impl.Full.GW.TamePath.Chart
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import ImplicitAtlas.Specs.Full.GW.TameGeometry

/-!
Pardon §9.1, Lemma 9.3.2: any two tame almost complex structures on a closed symplectic
manifold are joined by a smooth path of tame almost complex structures.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.TamePath.Smooth

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Impl.Full.GW.TamePath.Fiber
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X]

theorem tameJ_ext {M : ImplicitAtlas.Full.GW.ClosedSymplectic E X}
    {J K : ImplicitAtlas.Full.GW.TameJ M} (h : ∀ x, J.ac.endo x = K.ac.endo x) : J = K := by
  obtain ⟨⟨m, f, e, s, sm⟩, h1, h2⟩ := J
  obtain ⟨⟨m', f', e', s', sm'⟩, h1', h2'⟩ := K
  have : e = e' := funext h
  subst this
  rfl

theorem proved (M : ImplicitAtlas.Full.GW.ClosedSymplectic E X) :
    ImplicitAtlas.Full.GW.TamePathStatement (M := M) := by
  intro J₀ J₁
  haveI := M.symp.finite
  haveI := M.symp.manifold
  let A : X → (E →L[ℝ] E) := fun x => J₀.ac.endo x
  let B : X → (E →L[ℝ] E) := fun x => J₁.ac.endo x
  let Om : X → (E →ₗ[ℝ] E →ₗ[ℝ] ℝ) := fun x => M.symp.omega x
  have hA2 : ∀ x (v : E), A x (A x v) = -v := fun x v => J₀.ac.sq x v
  have hB2 : ∀ x (v : E), B x (B x v) = -v := fun x v => J₁.ac.sq x v
  have htA : ∀ x (v : E), v ≠ 0 → 0 < Om x v (A x v) := fun x v hv => J₀.tame x v hv
  have htB : ∀ x (v : E), v ≠ 0 → 0 < Om x v (B x v) := fun x v hv => J₁.tame x v hv
  have hadd : ∀ x, IsUnit (A x + B x) := fun x => isUnit_add (Om x) (htA x) (htB x)
  have hone : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • S (A x) (B x)) := fun x t ht =>
    isUnit_one_add (Om x) (hA2 x) (hB2 x) (htA x) (htB x) ht
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨q.2.1, Jt (A q.2.1) (B q.2.1) q.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (Icc 0 1 ×ˢ univ) := by
    intro p hp
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, p.2.1 = x₀ := ⟨_, rfl⟩
    let φ := extChartAt 𝓘(ℝ, E) x₀
    let Dψ : E → (E →L[ℝ] E) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y
    have hT : ∀ y ∈ φ.target, ∃ T : E ≃L[ℝ] E,
        (T : E →L[ℝ] E) = Dψ y ∧ (T.symm : E →L[ℝ] E) = chartD x₀ (φ.symm y) := by
      intro y hy
      have h1 : (chartD x₀ (φ.symm y)).comp (Dψ y) = ContinuousLinearMap.id ℝ E := by
        have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
          (I := 𝓘(ℝ, E)) (x := x₀) hy
        rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
        exact h
      have h2 : (Dψ y).comp (chartD x₀ (φ.symm y)) = ContinuousLinearMap.id ℝ E := by
        have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
          (I := 𝓘(ℝ, E)) (x := x₀) hy
        rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
        exact h
      exact ⟨ContinuousLinearEquiv.equivOfInverse (Dψ y) (chartD x₀ (φ.symm y))
        (fun c => DFunLike.congr_fun h1 c) (fun c => DFunLike.congr_fun h2 c), rfl, rfl⟩
    have hconj : ∀ (P : X → (E →L[ℝ] E)) (y : E) (T : E ≃L[ℝ] E),
        (T : E →L[ℝ] E) = Dψ y → (T.symm : E →L[ℝ] E) = chartD x₀ (φ.symm y) →
        chartRep (E := E) (X := X) P x₀ y =
          (T.symm : E →L[ℝ] E) ∘L P (φ.symm y) ∘L (T : E →L[ℝ] E) := by
      intro P y T e1 e2
      rw [e1, e2]
      rfl
    let At : E → (E →L[ℝ] E) := chartRep (E := E) (X := X) A x₀
    let Bt : E → (E →L[ℝ] E) := chartRep (E := E) (X := X) B x₀
    have hAt : ContDiffOn ℝ ∞ At φ.target := contDiffOn_chartRep A J₀.smooth x₀
    have hBt : ContDiffOn ℝ ∞ Bt φ.target := contDiffOn_chartRep B J₁.smooth x₀
    have hfib : ∀ y ∈ φ.target, IsUnit (At y + Bt y) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • S (At y) (Bt y)) := by
      intro y hy
      obtain ⟨T, e1, e2⟩ := hT y hy
      have eA : At y = (T.symm : E →L[ℝ] E) ∘L A (φ.symm y) ∘L (T : E →L[ℝ] E) :=
        hconj A y T e1 e2
      have eB : Bt y = (T.symm : E →L[ℝ] E) ∘L B (φ.symm y) ∘L (T : E →L[ℝ] E) :=
        hconj B y T e1 e2
      let Om' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
        (Om (φ.symm y)).compl₁₂ (T : E →L[ℝ] E).toLinearMap (T : E →L[ℝ] E).toLinearMap
      have key : ∀ (P : E →L[ℝ] E), (∀ v, P (P v) = -v) →
          (∀ v, v ≠ 0 → 0 < Om (φ.symm y) v (P v)) →
          (∀ v, ((T.symm : E →L[ℝ] E) ∘L P ∘L (T : E →L[ℝ] E))
              (((T.symm : E →L[ℝ] E) ∘L P ∘L (T : E →L[ℝ] E)) v) = -v) ∧
          (∀ v, v ≠ 0 → 0 < Om' v (((T.symm : E →L[ℝ] E) ∘L P ∘L (T : E →L[ℝ] E)) v)) := by
        intro P hP htP
        refine ⟨fun v => ?_, fun v hv => ?_⟩
        · show T.symm (P (T (T.symm (P (T v))))) = -v
          rw [T.apply_symm_apply, hP, map_neg, T.symm_apply_apply]
        · show 0 < Om (φ.symm y) (T v) (T (T.symm (P (T v))))
          rw [T.apply_symm_apply]
          refine htP _ (fun h => hv ?_)
          have := congrArg T.symm h
          rwa [T.symm_apply_apply, map_zero] at this
      obtain ⟨a2, at'⟩ := key _ (hA2 _) (htA _)
      obtain ⟨b2, bt'⟩ := key _ (hB2 _) (htB _)
      rw [eA, eB]
      exact ⟨isUnit_add Om' at' bt', fun t ht => isUnit_one_add Om' a2 b2 at' bt' ht⟩
    have hG := ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_Jt_apply hAt hBt
      (fun y hy => (hfib y hy).1) (fun t ht y hy => (hfib y hy).2 t ht)
    let N : Set (ℝ × TangentBundle 𝓘(ℝ, E) X) := {q | q.2.1 ∈ (chartAt E x₀).source}
    have hNo : IsOpen N := (chartAt E x₀).open_source.preimage
      ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_snd)
    have hpN : p ∈ N := by
      show p.2.1 ∈ (chartAt E x₀).source
      rw [hx₀]
      exact mem_chart_source E _
    refine (contMDiffWithinAt_inter (hNo.mem_nhds hpN)).mp ?_
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨((Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, E))).comp p
      contMDiffAt_snd).contMDiffWithinAt, ?_⟩
    change ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.2.1
          (⟨q.2.1, Jt (A q.2.1) (B q.2.1) q.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)).2)
      (Icc 0 1 ×ˢ univ ∩ N) p
    rw [hx₀]
    have htriv : ∀ (x : X), x ∈ (chartAt E x₀).source → ∀ c : E,
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
          (⟨x, c⟩ : TangentBundle 𝓘(ℝ, E) X)).2 = chartD x₀ x c := by
      intro x hx c
      have h1 := TangentBundle.trivializationAt_continuousLinearMapAt
        (I := 𝓘(ℝ, E)) (b₀ := x₀) (b := x) hx
      have h2 : chartD x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x
          (extChartAt 𝓘(ℝ, E) x₀)) (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
        (mdifferentiableAt_extChartAt hx).mfderiv
      rw [h2, TangentBundle.trivializationAt_apply]
      congr 1
    have hw : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
        (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X =>
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q.2).2) p := by
      have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
          (id : TangentBundle 𝓘(ℝ, E) X → TangentBundle 𝓘(ℝ, E) X) p.2 := contMDiffAt_id
      rw [Bundle.contMDiffAt_totalSpace] at h1
      have h2 := h1.2
      change ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p.2.1 v).2) p.2 at h2
      rw [hx₀] at h2
      exact h2.comp p contMDiffAt_snd
    have hy : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
        (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => φ q.2.1) p := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ p.2.1 := by
        rw [hx₀]
        exact contMDiffAt_extChartAt
      exact h1.comp p ((Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, E))).comp p contMDiffAt_snd)
    have ht : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => q.1) p := contMDiffAt_fst
    have hinner := (ht.prod_mk_space (hy.prod_mk_space hw)).contMDiffWithinAt
      (s := Icc 0 1 ×ˢ univ ∩ N)
    have hmaps : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) X)) ∩ N,
        (q.1, φ q.2.1, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q.2).2) ∈
          Icc (0 : ℝ) 1 ×ˢ φ.target ×ˢ (univ : Set E) := by
      intro q hq
      refine ⟨hq.1.1, φ.map_source ?_, mem_univ _⟩
      rw [show φ.source = (chartAt E x₀).source from extChartAt_source _ _]
      exact hq.2
    have hpmem : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) X)) ∩ N := ⟨hp, hpN⟩
    have hcomp := ((hG _ (hmaps p hpmem)).contMDiffWithinAt).comp p hinner hmaps
    have heq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, E) X)) ∩ N,
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
          (⟨q.2.1, Jt (A q.2.1) (B q.2.1) q.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)).2 =
        Jt (At (φ q.2.1)) (Bt (φ q.2.1)) q.1
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q.2).2 := by
      intro q hq
      have hx : q.2.1 ∈ (chartAt E x₀).source := hq.2
      have hxs : q.2.1 ∈ φ.source := by
        rw [show φ.source = (chartAt E x₀).source from extChartAt_source _ _]
        exact hx
      have hyt : φ q.2.1 ∈ φ.target := φ.map_source hxs
      have hback : φ.symm (φ q.2.1) = q.2.1 := φ.left_inv hxs
      obtain ⟨T, e1, e2⟩ := hT _ hyt
      have hv : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ q.2).2 =
          chartD x₀ q.2.1 (show E from q.2.2) := htriv q.2.1 hx q.2.2
      have h3 := chartRep_apply (E := E) (X := X) (fun x => Jt (E := E) (A x) (B x) q.1) x₀ hxs q.2.2
      have h4 : chartRep (E := E) (X := X) (fun x => Jt (E := E) (A x) (B x) q.1) x₀ (φ q.2.1) =
          Jt (At (φ q.2.1)) (Bt (φ q.2.1)) q.1 := by
        have eA : At (φ q.2.1) =
            (T.symm : E →L[ℝ] E) ∘L A (φ.symm (φ q.2.1)) ∘L (T : E →L[ℝ] E) :=
          hconj A _ T e1 e2
        have eB : Bt (φ q.2.1) =
            (T.symm : E →L[ℝ] E) ∘L B (φ.symm (φ q.2.1)) ∘L (T : E →L[ℝ] E) :=
          hconj B _ T e1 e2
        rw [eA, eB, Jt_conj]
        exact hconj (fun x => Jt (E := E) (A x) (B x) q.1) _ T e1 e2
      rw [htriv q.2.1 hx, hv, ← h4]
      exact h3
    exact hcomp.congr heq (heq p hpmem)
  have hsm : ∀ t : Icc (0 : ℝ) 1, ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, Jt (A v.1) (B v.1) t.val v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := fun t =>
    hF.comp_contMDiff (contMDiff_const.prod_mk contMDiff_id) (fun v => ⟨t.2, mem_univ _⟩)
  let J : Icc (0 : ℝ) 1 → ImplicitAtlas.Full.GW.TameJ M := fun t =>
    { ac :=
        { manifold := M.symp.manifold
          finite := M.symp.finite
          endo := fun x => Jt (E := E) (A x) (B x) t.val
          sq := fun x v => Jt_sq (E := E) (A x) (B x) (hA2 x) t.val (hone x t.val t.2) v
          smooth := fun Y hY => (hsm t).comp hY }
      smooth := hsm t
      tame := fun x v hv => Jt_tame (Om x) (hA2 x) (hB2 x) (htA x) (htB x) t.2 hv }
  refine ⟨{ value := J, smooth := ⟨_, hF, fun t x v => rfl⟩ }, ?_, ?_⟩
  · exact tameJ_ext (fun x => ContinuousLinearMap.ext (fun v => Jt_zero (A x) (B x) v))
  · exact tameJ_ext (fun x => Jt_one (A x) (B x) (hA2 x) (hB2 x) (hadd x))

end ImplicitAtlas.Impl.Full.GW.TamePath.Smooth
end
