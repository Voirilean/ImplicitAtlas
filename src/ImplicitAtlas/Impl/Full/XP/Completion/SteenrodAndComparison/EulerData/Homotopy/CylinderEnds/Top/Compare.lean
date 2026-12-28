import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare.Aux

/-!
# Comparing the two canonical frames near an end of the cylinder

Proves `ImplicitAtlas.Specs.Full.SA.CylinderTopComparison.CompareFrames`: the interior frame
`(o × [ℝ]) × w` and the boundary frame `o × w` are related by a homotopy of chart maps avoiding
the base point, associativity and graded commutativity of the point cross product, and the
one-dimensional degree of the time coordinate.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare

/-- The boundary frame obtained from the interior frame (`CompareFrames`). -/
theorem compareFrames : ImplicitAtlas.Specs.Full.SA.CylinderTopComparison.CompareFrames := by
  intro R _ l V N E _ _ _ _ _ _ _ r m n d hdeg hdim v₀ μ hμ0 hμ1 G hG εo α o w Mbd hm₀ χ' hχ'
    Mint hz χint hχint D hd₀ g hg ct hct H H0 H1 Hne β aint hι hβ hιi haint hk hint
  set sg := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
    R ct with hsg
  set X := HA.pointMap R (⟨_, hm₀⟩ : Mbd) ((0 : VFC.Rn n), (0 : E)) (r + m) χ' hχ' β with hX
  set Y := HA.pointCross R l (0 : VFC.Rn n) (0 : E) n d (o ⊗ₜ[R] w) with hY
  let d₀ : D := ⟨_, hd₀⟩
  let z₀ : Mint := ⟨_, hz⟩
  set γ := cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R) with hγ
  -- the product class on `D`
  let ιD : C(D, (VFC.Rn r × V) × unitInterval) :=
    ⟨fun p => (p.val.1.val, p.val.2),
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
        (continuous_snd.comp continuous_subtype_val)⟩
  have hjoe : Topology.IsOpenEmbedding (fun p : D => p.val) := D.isOpen.isOpenEmbedding_subtypeVal
  have hvoe : Topology.IsOpenEmbedding (Prod.map (Subtype.val : Mbd → VFC.Rn r × V)
      (id : unitInterval → unitInterval)) :=
    Mbd.isOpen.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  have hιDoe : Topology.IsOpenEmbedding ιD := hvoe.comp hjoe
  have hιD : Set.MapsTo ιD {d₀}ᶜ {(((0 : VFC.Rn r), v₀), μ)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured ιD hιDoe.injective d₀ _ rfl
  set c₀ := HA.pointCross R l ((0 : VFC.Rn r), v₀) μ (r + m) 1
    (HA.pointCross R l (0 : VFC.Rn r) v₀ r m (εo ⊗ₜ[R] α) ⊗ₜ[R] γ) with hc₀
  obtain ⟨c, hc⟩ := (HA.Impl.LocalCross.pointMap_bijective R ιD hιDoe d₀ (((0 : VFC.Rn r), v₀), μ) rfl (r + m + 1)
    hιD).2 c₀
  -- the interior class is the image of the product class
  have hgm : Set.MapsTo g {d₀}ᶜ {z₀}ᶜ := by
    intro p hp h
    apply hp
    have h' : (g p).val = ((0 : VFC.Rn r), G (v₀, μ)) := congrArg Subtype.val h
    rw [hg] at h'
    have h1 : p.val.1.val.1 = 0 := (Prod.mk.inj h').1
    have h2 : (p.val.1.val.2, p.val.2) = (v₀, μ) := by
      by_contra hne
      exact hG hne (Prod.mk.inj h').2
    have h3 : p.val.1.val = ((0 : VFC.Rn r), v₀) := Prod.ext h1 (Prod.mk.inj h2).1
    exact Subtype.ext (Prod.ext (Subtype.ext h3) (Prod.mk.inj h2).2)
  let assoc : C((VFC.Rn r × V) × unitInterval, VFC.Rn r × (V × unitInterval)) :=
    ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.assocMap _ _ _
  let idG : C(VFC.Rn r × (V × unitInterval), VFC.Rn r × N) :=
    ContinuousMap.prodMap (ContinuousMap.id _) G
  have hassoc : Set.MapsTo assoc {(((0 : VFC.Rn r), v₀), μ)}ᶜ {((0 : VFC.Rn r), (v₀, μ))}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured assoc (fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun w => w.2.1) h
      have h3 := congrArg (fun w => w.2.2) h
      exact Prod.ext (Prod.ext h1 h2) h3) _ _ rfl
  have hidv : Set.MapsTo (ContinuousMap.id (VFC.Rn r)) {0}ᶜ {0}ᶜ := Set.mapsTo_id _
  have hidG : Set.MapsTo idG {((0 : VFC.Rn r), (v₀, μ))}ᶜ {((0 : VFC.Rn r), G (v₀, μ))}ᶜ := by
    intro p hp h
    apply hp
    have h1 : p.1 = 0 := (Prod.mk.inj h).1
    have h2 : p.2 = (v₀, μ) := by
      by_contra hne
      exact hG hne (Prod.mk.inj h).2
    exact Prod.ext h1 h2
  have hstar : HA.pointMap R z₀ ((0 : VFC.Rn r), G (v₀, μ)) (r + m + 1)
        ⟨Subtype.val, continuous_subtype_val⟩ hιi (HA.pointMap R d₀ z₀ (r + m + 1) g hgm c) =
      HA.pointCross R l (0 : VFC.Rn r) (G (v₀, μ)) r (m + 1) (εo ⊗ₜ[R]
        HA.pointMap R (v₀, μ) (G (v₀, μ)) (m + 1) G hG
          (HA.pointCross R l v₀ μ m 1 (α ⊗ₜ[R] γ))) := by
    have e : (⟨Subtype.val, continuous_subtype_val⟩ : C(Mint, VFC.Rn r × N)).comp g =
        idG.comp (assoc.comp ιD) := ContinuousMap.ext fun p => hg p
    rw [← HA.Impl.LocalCross.pointMap_comp R d₀ z₀ _ (r + m + 1) g _ hgm hιi,
      pointMap_congr R d₀ _ (r + m + 1) e _ (hidG.comp (hassoc.comp hιD)),
      HA.Impl.LocalCross.pointMap_comp R d₀ _ _ (r + m + 1) (assoc.comp ιD) idG (hassoc.comp hιD) hidG,
      HA.Impl.LocalCross.pointMap_comp R d₀ _ _ (r + m + 1) ιD assoc hιD hassoc, hc, hc₀]
    have a1 := HA.Impl.PointCrossAssoc.pointCross_assoc R l (0 : VFC.Rn r) v₀ μ r m 1 εo α γ assoc
      (fun _ => rfl) hassoc
    rw [a1]
    have hn := HA.Impl.LocalCross.pointCross_natural R l (0 : VFC.Rn r) (v₀, μ) (0 : VFC.Rn r)
      (G (v₀, μ)) (ContinuousMap.id _) G hidv hG hidG r (m + 1) εo
      (HA.pointCross R l v₀ μ m 1 (α ⊗ₜ[R] γ))
    rw [pointMap_idm] at hn
    exact hn
  have haint' : aint = (-1 : R) ^ m • HA.pointMap R d₀ z₀ (r + m + 1) g hgm c := by
    refine (HA.Impl.LocalCross.pointMap_bijective R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Mint, VFC.Rn r × N))
      Mint.isOpen.isOpenEmbedding_subtypeVal z₀ ((0 : VFC.Rn r), G (v₀, μ)) rfl (r + (m + 1)) hιi).1 ?_
    refine haint.trans ?_
    rw [map_smul]
    erw [hstar]
    rw [TensorProduct.tmul_smul, map_smul]
  -- the homotopy
  let Φ0 : C(D, (VFC.Rn n × VFC.Rn 1) × E) :=
    ⟨fun p => H (p, 0), H.continuous.comp (continuous_id.prod_mk continuous_const)⟩
  have hΦ0 : Set.MapsTo Φ0 {d₀}ᶜ {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E))}ᶜ :=
    fun p hp => Hne p 0 hp
  have hhtp : HA.pointMap R d₀ (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + m + 1) Φ0 hΦ0 c =
      HA.pointMap R z₀ (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + m + 1) χint hχint
        (HA.pointMap R d₀ z₀ (r + m + 1) g hgm c) := by
    rw [← HA.Impl.LocalCross.pointMap_comp R d₀ z₀ _ (r + m + 1) g χint hgm hχint]
    exact congrArg (fun f => f c) (HA.Impl.PointHomotopy.pointMap_eq_of_homotopy R d₀ _ (r + m + 1) H
      Φ0 (χint.comp g) (fun _ => rfl) (fun p => (H1 p).symm) (fun p t hp => Hne p t hp) hΦ0
      (hχint.comp hgm))
  -- the product form of the boundary side
  let j : C(D, Mbd × unitInterval) := ⟨fun p => p.val, continuous_subtype_val⟩
  have hj : Set.MapsTo j {d₀}ᶜ {((⟨_, hm₀⟩ : Mbd), μ)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured j Subtype.val_injective d₀ _ rfl
  let k : C(Mbd × unitInterval, (VFC.Rn r × V) × unitInterval) :=
    ContinuousMap.prodMap ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.id _)
  have hidI : Set.MapsTo (ContinuousMap.id unitInterval) {μ}ᶜ {μ}ᶜ := Set.mapsTo_id _
  have hkMap : Set.MapsTo k {((⟨_, hm₀⟩ : Mbd), μ)}ᶜ {(((0 : VFC.Rn r), v₀), μ)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured k hvoe.injective _ _ rfl
  have hjc : HA.pointMap R d₀ ((⟨_, hm₀⟩ : Mbd), μ) (r + m + 1) j hj c =
      HA.pointCross R l (⟨_, hm₀⟩ : Mbd) μ (r + m) 1 (β ⊗ₜ[R] γ) := by
    refine (HA.Impl.LocalCross.pointMap_bijective R k hvoe ((⟨_, hm₀⟩ : Mbd), μ)
      (((0 : VFC.Rn r), v₀), μ) rfl (r + m + 1) hkMap).1 ?_
    have e : k.comp j = ιD := ContinuousMap.ext fun _ => rfl
    rw [← HA.Impl.LocalCross.pointMap_comp R d₀ _ _ (r + m + 1) j k hj hkMap,
      pointMap_congr R d₀ _ (r + m + 1) e _ hιD, hc, hc₀]
    have hn := HA.Impl.LocalCross.pointCross_natural R l (⟨_, hm₀⟩ : Mbd) μ ((0 : VFC.Rn r), v₀) μ
      ⟨Subtype.val, continuous_subtype_val⟩ (ContinuousMap.id _) hι hidI hkMap (r + m) 1 β γ
    rw [pointMap_idm, hβ] at hn
    exact hn.symm
  let χt : C(Mbd × unitInterval, (VFC.Rn n × E) × VFC.Rn 1) := ContinuousMap.prodMap χ' (ts ct μ)
  have hts : Set.MapsTo (ts ct μ) {μ}ᶜ {0}ᶜ := by
    intro x hx
    refine single_ne_zero' (mul_ne_zero hct ?_)
    exact sub_ne_zero.2 (fun e => hx (Subtype.ext e))
  have hχt : Set.MapsTo χt {((⟨_, hm₀⟩ : Mbd), μ)}ᶜ {(((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1))}ᶜ := by
    intro p hp h
    apply hp
    have h1 : χ' p.1 = ((0 : VFC.Rn n), (0 : E)) := (Prod.mk.inj h).1
    have h2 : ts ct μ p.2 = 0 := (Prod.mk.inj h).2
    have e1 : p.1 = ⟨_, hm₀⟩ := by
      by_contra hne
      exact hχ' hne h1
    have e2 : p.2 = μ := by
      by_contra hne
      exact hts hne h2
    exact Prod.ext e1 e2
  have hρ : Set.MapsTo (rho (VFC.Rn n) E (VFC.Rn 1))
      {(((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1))}ᶜ
      {(((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E))}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured (rho (VFC.Rn n) E (VFC.Rn 1)) (fun a b h => by
      have h1 := congrArg (fun w => w.1.1) h
      have h2 := congrArg (fun w => w.2) h
      have h3 := congrArg (fun w => w.1.2) h
      exact Prod.ext (Prod.ext h1 h2) h3) _ _ rfl
  have hprod : HA.pointMap R d₀ (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + m + 1) Φ0 hΦ0 c =
      sg • HA.pointMap R (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1)) _ (r + m + 1)
        (rho (VFC.Rn n) E (VFC.Rn 1)) hρ
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (r + m) 1 (X ⊗ₜ[R] gen1 R)) := by
    have e : Φ0 = (rho (VFC.Rn n) E (VFC.Rn 1)).comp (χt.comp j) :=
      ContinuousMap.ext fun p => H0 p
    rw [pointMap_congr R d₀ _ (r + m + 1) e _ (hρ.comp (hχt.comp hj)),
      HA.Impl.LocalCross.pointMap_comp R d₀ _ _ (r + m + 1) (χt.comp j) _ (hχt.comp hj) hρ,
      HA.Impl.LocalCross.pointMap_comp R d₀ _ _ (r + m + 1) j χt hj hχt, hjc]
    have hn := HA.Impl.LocalCross.pointCross_natural R l (⟨_, hm₀⟩ : Mbd) μ
      ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) χ' (ts ct μ) hχ' hts hχt (r + m) 1 β γ
    rw [show HA.pointMap R ((⟨_, hm₀⟩ : Mbd), μ) (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1)) (r + m + 1)
        χt hχt (HA.pointCross R l (⟨_, hm₀⟩ : Mbd) μ (r + m) 1 (β ⊗ₜ[R] γ)) = _ from hn,
      hγ, time_class R ct hct μ hμ0 hμ1 hts, ← hsg, ← hX, TensorProduct.tmul_smul, map_smul,
      map_smul]
  -- assembling
  have hXY : X = rc R _ hdeg.symm (rc R _ hdeg X) := by
    rw [rc_rc]
    rfl
  set X₀ := rc R _ hdeg X with hX₀
  have hk' : n + d + 1 = r + m + 1 := by omega
  have hsw : HA.pointMap R (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1)) _ (r + m + 1)
        (rho (VFC.Rn n) E (VFC.Rn 1)) hρ
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (r + m) 1 (X ⊗ₜ[R] gen1 R)) =
      rc R _ hk' (HA.pointMap R (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1)) _ (n + d + 1)
        (rho (VFC.Rn n) E (VFC.Rn 1)) hρ
        (HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (n + d) 1 (X₀ ⊗ₜ[R] gen1 R))) := by
    rw [← pointMap_rc, hXY, cross_rc_left]
  have hre := cross_reorder R l (0 : VFC.Rn n) (0 : E) (0 : VFC.Rn 1) n d o w (gen1 R) hρ
  rw [← hY] at hre
  have main : (-1 : R) ^ d • HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (n + d) 1
        (Y ⊗ₜ[R] gen1 R) =
      ((-1 : R) ^ m * sg) • HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (n + d) 1
        (X₀ ⊗ₜ[R] gen1 R) := by
    have hbij := HA.Impl.LocalCross.pointMap_bijective R (rho (VFC.Rn n) E (VFC.Rn 1))
      (by
        let h : (VFC.Rn n × E) × VFC.Rn 1 ≃ₜ (VFC.Rn n × VFC.Rn 1) × E :=
          { toFun := fun z => ((z.1.1, z.2), z.1.2)
            invFun := fun z => ((z.1.1, z.2), z.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (rho (VFC.Rn n) E (VFC.Rn 1)).continuous
            continuous_invFun := (rho (VFC.Rn n) (VFC.Rn 1) E).continuous }
        exact h.isOpenEmbedding)
      (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1)) (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) rfl
      (n + d + 1) hρ
    refine hbij.1 (rc_injective R _ hk' ?_)
    have h1 : HA.pointMap R z₀ (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + m + 1) χint hχint aint =
        ((-1 : R) ^ m * sg) • rc R _ hk' (HA.pointMap R (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1)) _
          (n + d + 1) (rho (VFC.Rn n) E (VFC.Rn 1)) hρ
          (HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (n + d) 1
            (X₀ ⊗ₜ[R] gen1 R))) := by
      rw [haint']
      refine (map_smul _ _ _).trans ?_
      erw [← hhtp, hprod, hsw, smul_smul]
    have h2 : HA.pointMap R z₀ (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (r + m + 1) χint hχint aint =
        rc R _ hk' (HA.pointMap R (((0 : VFC.Rn n), (0 : E)), (0 : VFC.Rn 1))
          (((0 : VFC.Rn n), (0 : VFC.Rn 1)), (0 : E)) (n + d + 1)
          (rho (VFC.Rn n) E (VFC.Rn 1)) hρ ((-1 : R) ^ d •
          HA.pointCross R l ((0 : VFC.Rn n), (0 : E)) (0 : VFC.Rn 1) (n + d) 1
            (Y ⊗ₜ[R] gen1 R))) := by
      refine hint.trans ?_
      rw [map_smul, hre, smul_smul]
      have hsq : (-1 : R) ^ d * (-1 : R) ^ d = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hsq, one_smul, rc_rc]
      all_goals rfl
    rw [← h2, h1, map_smul, map_smul]
  have hinj := cross_gen_injective R l ((0 : VFC.Rn n), (0 : E)) (n + d)
    ((ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := VFC.Rn n × E)
      (F := EuclideanSpace ℝ (Fin (n + d))) (by
        rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
          hdim])).toHomeomorph.toPartialHomeomorph) trivial
  have key : (-1 : R) ^ d • Y = ((-1 : R) ^ m * sg) • X₀ := by
    apply hinj
    show HA.pointCross R l _ _ (n + d) 1 (((-1 : R) ^ d • Y) ⊗ₜ[R] gen1 R) =
      HA.pointCross R l _ _ (n + d) 1 ((((-1 : R) ^ m * sg) • X₀) ⊗ₜ[R] gen1 R)
    rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact main
  have hsg2 : sg * sg = 1 := by
    rw [hsg]
    unfold ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.sgn
    split_ifs <;> ring
  have hm2 : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hX₀eq : X₀ = ((-1 : R) ^ (m + d) * sg) • Y := by
    have h := congrArg (fun t => ((-1 : R) ^ m * sg) • t) key
    simp only [smul_smul] at h
    rw [show (-1 : R) ^ m * sg * ((-1 : R) ^ m * sg) = 1 by
      linear_combination (sg * sg) * hm2 + hsg2, one_smul] at h
    rw [← h, show (-1 : R) ^ (m + d) * sg = (-1 : R) ^ m * sg * (-1 : R) ^ d by rw [pow_add]; ring]
  rw [hXY, hX₀eq, map_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Compare
end
