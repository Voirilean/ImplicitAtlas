import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance

/-!
# Pardon, Lemma 10.5.5

A closed subset with a cornered manifold structure of the same dimension and the same corner
depth is open. Near a point, the interior of a box chart is connected. The points of `K` there
are closed, and open by invariance of domain. So `K` contains the interior, hence the box.
-/

noncomputable section
open Set Metric Filter
open scoped NNReal Topology

namespace ImplicitAtlas.Impl.Full.MC.SameDimensionOpen

open ImplicitAtlas.Full.MC

variable {m : ℕ}

/-- The interior of the orthant. -/
def orthantInterior (m : ℕ) : Set (Fin m → ℝ≥0) := {w | ∀ i, 0 < w i}

theorem isOpen_orthantInterior : IsOpen (orthantInterior m) := by
  have : orthantInterior m = ⋂ i, {w | 0 < w i} := by
    ext w
    simp [orthantInterior]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem depth_eq_zero_iff {Y : Type} [TopologicalSpace Y] (c : CornersChart Y m) (y : Y) :
    c.depth y = 0 ↔ c.e y ∈ orthantInterior m := by
  rw [CornersChart.depth, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_not_mem]
  exact forall_congr' fun i => pos_iff_ne_zero.symm

theorem mem_closure_inter_orthantInterior {O : Set (Fin m → ℝ≥0)} (hO : IsOpen O) {w}
    (hw : w ∈ O) : w ∈ closure (O ∩ orthantInterior m) := by
  have htend : Tendsto (fun s : ℝ≥0 => fun i => w i + s) (𝓝[>] 0) (𝓝 w) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : Continuous fun s : ℝ≥0 => fun i => w i + s := by fun_prop
    have h0 := hc.tendsto 0
    simp only [add_zero] at h0
    exact h0
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [htend (hO.mem_nhds hw), self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs, fun i => add_pos_of_nonneg_of_pos (zero_le _) hs0⟩

theorem proved : ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ) (A : TopologicalManifoldWithCorners Y m)
    (K : Set Y) (B : TopologicalManifoldWithCorners ↥K m), SameDimensionOpenStatement Y m A K B := by
  intro Y _ m A K B hK hdepth
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨c, hc, hyc⟩ := A.covers y
  obtain ⟨d, hd, hyd⟩ := B.covers ⟨y, hy⟩
  obtain ⟨O, hO, hOd⟩ := isOpen_induced_iff.1 d.e.open_source
  have hyO : y ∈ O := by
    have : (⟨y, hy⟩ : K) ∈ Subtype.val ⁻¹' O := by rw [hOd]; exact hyd
    exact this
  have hT : IsOpen (c.e.target ∩ c.e.symm ⁻¹' O) := c.e.isOpen_inter_preimage_symm hO
  have hw₀T : c.e y ∈ c.e.target ∩ c.e.symm ⁻¹' O :=
    ⟨c.e.map_source hyc, by rw [mem_preimage, c.e.left_inv hyc]; exact hyO⟩
  obtain ⟨ε, hε, hV⟩ := Metric.isOpen_iff.1 hT _ hw₀T
  set V := ball (c.e y) ε with hVdef
  have hVo : IsOpen V := isOpen_ball
  set V' := V ∩ orthantInterior m with hV'
  have hV'o : IsOpen V' := hVo.inter isOpen_orthantInterior
  have hV'conn : IsPreconnected V' := by
    have e : V' = univ.pi fun i => ball (c.e y i) ε ∩ Ioi 0 := by
      rw [hV', hVdef, ball_pi (c.e y) hε]
      ext w
      simp only [mem_inter_iff, mem_univ_pi, mem_Ioi, orthantInterior, mem_setOf_eq, forall_and]
    rw [e]
    refine isPreconnected_univ_pi fun i => ?_
    refine Set.OrdConnected.isPreconnected (Set.OrdConnected.inter ?_ ordConnected_Ioi)
    exact (convex_ball ((c.e y i : ℝ≥0) : ℝ) ε).ordConnected.preimage_mono NNReal.coe_mono
  have claim : ∀ w ∈ V', c.e.symm w ∈ K → w ∈ interior (V' ∩ c.e.symm ⁻¹' K) := by
    intro w hw hwK
    have hwT := hV hw.1
    have hzc : c.e.symm w ∈ c.e.source := c.e.map_target hwT.1
    have hcz : c.e (c.e.symm w) = w := c.e.right_inv hwT.1
    have hzd : (⟨c.e.symm w, hwK⟩ : K) ∈ d.e.source := by
      rw [← hOd]
      exact hwT.2
    have h0 : c.depth (c.e.symm w) = 0 :=
      (depth_eq_zero_iff c _).2 (by rw [hcz]; exact hw.2)
    have hu : d.e ⟨c.e.symm w, hwK⟩ ∈ orthantInterior m :=
      (depth_eq_zero_iff d _).1 ((hdepth ⟨c.e.symm w, hwK⟩ c hc hzc d hd hzd).symm.trans h0)
    set u := d.e ⟨c.e.symm w, hwK⟩ with hudef
    have hdu : d.e.symm u = ⟨c.e.symm w, hwK⟩ := d.e.left_inv hzd
    set W : Set (Fin m → ℝ≥0) :=
      d.e.target ∩ d.e.symm ⁻¹' (Subtype.val ⁻¹' (c.e.source ∩ c.e ⁻¹' V')) ∩ orthantInterior m
      with hWdef
    have hWo : IsOpen W := (d.e.isOpen_inter_preimage_symm
      ((c.e.isOpen_inter_preimage hV'o).preimage continuous_subtype_val)).inter
      isOpen_orthantInterior
    have huW : u ∈ W := by
      refine ⟨⟨d.e.map_source hzd, ?_⟩, hu⟩
      show (d.e.symm u : Y) ∈ c.e.source ∩ c.e ⁻¹' V'
      rw [hdu]
      exact ⟨hzc, by rw [mem_preimage, hcz]; exact hw⟩
    set t : (Fin m → ℝ) → (Fin m → ℝ≥0) := fun x j => (x j).toNNReal with ht
    have htc : Continuous t := continuous_pi fun j => continuous_real_toNNReal.comp
      (continuous_apply j)
    set g : (Fin m → ℝ) → (Fin m → ℝ) := fun x i => (c.e (d.e.symm (t x) : Y) i : ℝ) with hg
    set W' : Set (Fin m → ℝ) := t ⁻¹' W ∩ {x | ∀ j, 0 < x j} with hW'
    have hpos : IsOpen {x : Fin m → ℝ | ∀ j, 0 < x j} := by
      have : {x : Fin m → ℝ | ∀ j, 0 < x j} = ⋂ j, {x | 0 < x j} := by
        ext x
        simp
      rw [this]
      exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
    have hW'o : IsOpen W' := (hWo.preimage htc).inter hpos
    have hgc : ContinuousOn g W' := by
      have h1 : ContinuousOn (fun x => (d.e.symm (t x) : Y)) W' :=
        continuous_subtype_val.comp_continuousOn
          (d.e.continuousOn_symm.comp htc.continuousOn fun x hx => hx.1.1.1)
      have h2 : ContinuousOn (fun x => c.e (d.e.symm (t x) : Y)) W' :=
        c.e.continuousOn.comp h1 fun x hx => hx.1.1.2.1
      exact continuousOn_pi.2 fun i => NNReal.continuous_coe.comp_continuousOn
        ((continuous_apply i).comp_continuousOn h2)
    have hgi : InjOn g W' := by
      intro x hx x' hx' hxx
      have h1 : c.e (d.e.symm (t x) : Y) = c.e (d.e.symm (t x') : Y) :=
        funext fun i => NNReal.coe_injective (congrFun hxx i)
      have h2 := c.e.injOn hx.1.1.2.1 hx'.1.1.2.1 h1
      have h3 : d.e.symm (t x) = d.e.symm (t x') := Subtype.ext h2
      have h4 := d.e.symm.injOn hx.1.1.1 hx'.1.1.1 h3
      funext j
      exact (Real.toNNReal_eq_toNNReal_iff (hx.2 j).le (hx'.2 j).le).1 (congrFun h4 j)
    have himg := isOpen_image_of_injOn hW'o g hgc hgi
    set N : Set (Fin m → ℝ≥0) := (fun w' i => (w' i : ℝ)) ⁻¹' (g '' W') with hN
    have hNo : IsOpen N := himg.preimage
      (continuous_pi fun i => NNReal.continuous_coe.comp (continuous_apply i))
    have hwN : w ∈ N := by
      have htu : t (fun j => (u j : ℝ)) = u := funext fun j => Real.toNNReal_coe
      refine ⟨fun j => (u j : ℝ), ⟨?_, fun j => NNReal.coe_pos.2 (hu j)⟩, ?_⟩
      · show t (fun j => (u j : ℝ)) ∈ W
        rw [htu]
        exact huW
      · funext i
        show (c.e (d.e.symm (t fun j => (u j : ℝ)) : Y) i : ℝ) = (w i : ℝ)
        rw [htu, hdu]
        show (c.e (c.e.symm w) i : ℝ) = (w i : ℝ)
        rw [hcz]
    have hNsub : N ⊆ V' ∩ c.e.symm ⁻¹' K := by
      rintro w' ⟨x, hx, hxw⟩
      have e : c.e (d.e.symm (t x) : Y) = w' :=
        funext fun i => NNReal.coe_injective (congrFun hxw i)
      refine ⟨e ▸ hx.1.1.2.2, ?_⟩
      show c.e.symm w' ∈ K
      rw [← e, c.e.left_inv hx.1.1.2.1]
      exact (d.e.symm (t x)).2
    exact interior_maximal hNsub hNo hwN
  have hne : (V' ∩ c.e.symm ⁻¹' K).Nonempty := by
    set G : Set (Fin m → ℝ≥0) :=
      d.e.target ∩ d.e.symm ⁻¹' (Subtype.val ⁻¹' (c.e.source ∩ c.e ⁻¹' V)) with hGdef
    have hG : IsOpen G := d.e.isOpen_inter_preimage_symm
      ((c.e.isOpen_inter_preimage hVo).preimage continuous_subtype_val)
    have hu₀ : d.e ⟨y, hy⟩ ∈ G := by
      refine ⟨d.e.map_source hyd, ?_⟩
      show (d.e.symm (d.e ⟨y, hy⟩) : Y) ∈ c.e.source ∩ c.e ⁻¹' V
      rw [d.e.left_inv hyd]
      exact ⟨hyc, mem_ball_self hε⟩
    obtain ⟨u, huG, huP⟩ := closure_nonempty_iff.1
      ⟨_, mem_closure_inter_orthantInterior hG hu₀⟩
    have hzd : d.e.symm u ∈ d.e.source := d.e.map_target huG.1
    have hzc : (d.e.symm u : Y) ∈ c.e.source := huG.2.1
    have h0 : d.depth (d.e.symm u) = 0 :=
      (depth_eq_zero_iff d _).2 (by rw [d.e.right_inv huG.1]; exact huP)
    have hcz : c.e (d.e.symm u : Y) ∈ orthantInterior m :=
      (depth_eq_zero_iff c _).1 ((hdepth (d.e.symm u) c hc hzc d hd hzd).trans h0)
    refine ⟨c.e (d.e.symm u : Y), ⟨huG.2.2, hcz⟩, ?_⟩
    show c.e.symm (c.e (d.e.symm u : Y)) ∈ K
    rw [c.e.left_inv hzc]
    exact (d.e.symm u).2
  have hall : ∀ w ∈ V', c.e.symm w ∈ K := by
    intro w hw
    by_contra hwK
    have hU2 : IsOpen (V ∩ c.e.symm ⁻¹' Kᶜ) :=
      (c.e.continuousOn_symm.mono fun v hv => (hV hv).1).isOpen_inter_preimage hVo hK.isOpen_compl
    have hcov : V' ⊆ interior (V' ∩ c.e.symm ⁻¹' K) ∪ (V ∩ c.e.symm ⁻¹' Kᶜ) := by
      intro p hp
      by_cases h : c.e.symm p ∈ K
      · exact Or.inl (claim p hp h)
      · exact Or.inr ⟨hp.1, h⟩
    have h1 : (V' ∩ interior (V' ∩ c.e.symm ⁻¹' K)).Nonempty := by
      obtain ⟨w1, hw1, hw1K⟩ := hne
      exact ⟨w1, hw1, claim w1 hw1 hw1K⟩
    obtain ⟨p, _, hp1, hp2⟩ := hV'conn _ _ isOpen_interior hU2 hcov h1 ⟨w, hw, hw.1, hwK⟩
    exact hp2.2 (interior_subset hp1).2
  refine mem_of_superset ((c.e.isOpen_inter_preimage hVo).mem_nhds
    ⟨hyc, mem_ball_self hε⟩) ?_
  rintro p ⟨hpc, hpV⟩
  have hcl : c.e p ∈ closure V' := mem_closure_inter_orthantInterior hVo hpV
  have hpT := (hV hpV).1
  have hcont : ContinuousWithinAt c.e.symm V' (c.e p) :=
    (c.e.continuousAt_symm hpT).continuousWithinAt
  have := hcont.mem_closure (t := K) hcl (fun w hw => hall w hw)
  rwa [c.e.left_inv hpc, hK.closure_eq] at this

end ImplicitAtlas.Impl.Full.MC.SameDimensionOpen
end
