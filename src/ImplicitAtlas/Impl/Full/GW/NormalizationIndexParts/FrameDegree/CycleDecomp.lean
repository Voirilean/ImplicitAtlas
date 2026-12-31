import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.Winding
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Comparison
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic

/-!
# Fundamental cycle decomposition around a finite set of points

Using `compactExcision`, `anRelEquivHa`, and `ClassCollapseSurfaceLocal.Basic.proved`,
any fundamental 2-cycle `z` on a compact Riemann surface `S` is homologous (modulo
chains supported off a finite set `P`) to the sum of explicit small positive affine
triangles `σ p` centered at each `p ∈ P` inside prescribed neighborhoods `U p`.
-/

noncomputable section

open scoped Classical Manifold Topology
open Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Full.GW.Chern
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree

private theorem preconnected_pt2 : PreconnectedSpace (Pt 2) := by
  have hconv : Convex ℝ (_root_.stdSimplex ℝ (Fin 3)) := convex_stdSimplex ℝ (Fin 3)
  have hne : (_root_.stdSimplex ℝ (Fin 3)).Nonempty :=
    ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  have hconn : IsPreconnected (Set.univ : Set (_root_.stdSimplex ℝ (Fin 3))) :=
    preconnectedSpace_iff_univ.mp
      (isConnected_iff_connectedSpace.mp (hconv.isConnected hne)).toPreconnectedSpace
  have himg : Set.range (WT.simplexMap 2) = Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨simplexMapInv 2 x, DFunLike.congr_fun (simplexMap_comp_inv 2) x⟩
  rw [preconnectedSpace_iff_univ, ← himg, ← Set.image_univ]
  exact hconn.image _ (WT.simplexMap 2).continuous.continuousOn

private theorem push_bd_comm {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (n : ℕ) (c : singularChain ℤ Y (n + 1)) :
    push ℤ n f (bd ℤ n c) = bd ℤ n (push ℤ (n + 1) f c) := by
  have h1 := anToHaChain_boundaryPos n (haToAnChain (n + 1) c)
  have h2 := anToHaChain_boundaryPos n (AN.SingHom.pushChain f (n + 1) (haToAnChain (n + 1) c))
  have h3 : AN.SingHom.boundaryPos n (AN.SingHom.pushChain f (n + 1) (haToAnChain (n + 1) c)) =
      AN.SingHom.pushChain f n (AN.SingHom.boundaryPos n (haToAnChain (n + 1) c)) :=
    AN.SingHom.boundary_pushChain f (n + 1) (haToAnChain (n + 1) c)
  have h4 := anToHaChain_push f (n + 1) (haToAnChain (n + 1) c)
  have h5 := anToHaChain_push f n (AN.SingHom.boundaryPos n (haToAnChain (n + 1) c))
  rw [anToHa_haToAn] at h1 h4
  rw [← h4] at h2
  rw [h1, h5, h2, h3]

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

private def restrictChain {Y : Type} [TopologicalSpace Y] (W V : Set Y) (n : ℕ) :
    singularChain ℤ ↥W n →ₗ[ℤ] singularChain ℤ ↥V n :=
  Finsupp.lift (singularChain ℤ ↥V n) ℤ (C(Pt n, ↥W)) fun ρ =>
    if h : ∀ x : Pt n, (ρ x).1 ∈ V then
      single ℤ ⟨fun x => ⟨(ρ x).1, h x⟩,
        (continuous_subtype_val.comp ρ.continuous).subtype_mk h⟩ (1 : ℤ)
    else 0

private theorem restrictChain_single {Y : Type} [TopologicalSpace Y] (W V : Set Y) (n : ℕ)
    (ρ : C(Pt n, ↥W)) :
    restrictChain W V n (single ℤ ρ 1) =
      if h : ∀ x : Pt n, (ρ x).1 ∈ V then
        single ℤ ⟨fun x => ⟨(ρ x).1, h x⟩,
          (continuous_subtype_val.comp ρ.continuous).subtype_mk h⟩ (1 : ℤ)
      else 0 := by
  show Finsupp.sum (Finsupp.single ρ (1 : ℤ)) _ = _
  rw [Finsupp.sum_single_index (by simp)]
  exact one_smul ℤ (_ : singularChain ℤ ↥V n)

/-- Decompose a fundamental 2-cycle `z` on a compact Riemann surface `S` into explicit
small positive triangles around a finite set `P`, up to a boundary and a chain supported
off `P`. -/
theorem fundamental_cycle_decomp (S : AN.NormalizingSurface)
    (P : Finset S.carrier)
    (U : ∀ p : P, Set S.carrier)
    (hU_open : ∀ p : P, IsOpen (U p))
    (hU_mem : ∀ p : P, p.1 ∈ U p)
    (z : AN.SingHom.Chain 2 S.carrier)
    (hz : z ∈ AN.SingHom.relCycles (∅ : Set S.carrier) 2)
    (hfund : AN.IsFundamentalClass S (AN.SingHom.relClass z hz)) :
    ∃ (r : P → ℝ) (_ : ∀ p, 0 < r p)
      (σ : P → AN.SingHom.Simplex 2 S.carrier)
      (τ : AN.SingHom.Chain 3 S.carrier)
      (α : AN.SingHom.Chain 2 S.carrier),
      (∀ p, Set.range (σ p) ⊆ U p) ∧
      (∀ p q, σ p q = (chartAt ℂ p.1).symm
        (AN.triangleMap (triA (chartAt ℂ p.1 p.1) (r p))
          (triB (chartAt ℂ p.1 p.1) (r p))
          (triC (chartAt ℂ p.1 p.1) (r p)) q)) ∧
      (∀ p q, AN.triangleMap (triA (chartAt ℂ p.1 p.1) (r p))
          (triB (chartAt ℂ p.1 p.1) (r p))
          (triC (chartAt ℂ p.1 p.1) (r p)) q ∈ (chartAt ℂ p.1).target) ∧
      (∀ p i t, σ p (AN.SingHom.faceMap 1 i t) ≠ p.1) ∧
      α ∈ AN.SingHom.relChains ((P : Set S.carrier)ᶜ) 2 ∧
      z = (∑ p : P, Finsupp.single (σ p) (1 : ℤ)) + AN.SingHom.boundary 3 τ + α := by
  letI : T2Space S.carrier := S.hausdorff
  letI : PreconnectedSpace (Pt 2) := preconnected_pt2
  -- Step 1: Pairwise disjoint open neighborhoods `V p ⊆ U p`
  have hV_ex : ∃ V : P → Set S.carrier,
      (∀ p : P, IsOpen (V p)) ∧
      (∀ p : P, p.1 ∈ V p) ∧
      (∀ p : P, V p ⊆ U p) ∧
      (∀ p q : P, p ≠ q → Disjoint (V p) (V q)) := by
    have hsep : ∀ (p q : P), p ≠ q →
        ∃ A B : Set S.carrier, IsOpen A ∧ IsOpen B ∧ p.1 ∈ A ∧ q.1 ∈ B ∧ Disjoint A B :=
      fun p q h => t2_separation (Subtype.coe_ne_coe.mpr h)
    let sepA : ∀ (p q : P), p ≠ q → Set S.carrier := fun p q h => (hsep p q h).choose
    let sepB : ∀ (p q : P), p ≠ q → Set S.carrier := fun p q h => (hsep p q h).choose_spec.choose
    have hsep_spec : ∀ (p q : P) (h : p ≠ q),
        IsOpen (sepA p q h) ∧ IsOpen (sepB p q h) ∧ p.1 ∈ sepA p q h ∧ q.1 ∈ sepB p q h ∧
          Disjoint (sepA p q h) (sepB p q h) :=
      fun p q h => (hsep p q h).choose_spec.choose_spec
    let V0 : P → Set S.carrier := fun p =>
      U p ∩ (⋂ (q : P) (h : p ≠ q), sepA p q h) ∩ (⋂ (q : P) (h : q ≠ p), sepB q p h)
    refine ⟨V0, ?_, ?_, ?_, ?_⟩
    · intro p
      exact ((hU_open p).inter (isOpen_iInter_of_finite fun q =>
        isOpen_iInter_of_finite fun h => (hsep_spec p q h).1)).inter
        (isOpen_iInter_of_finite fun q =>
          isOpen_iInter_of_finite fun h => (hsep_spec q p h).2.1)
    · intro p
      exact ⟨⟨hU_mem p, Set.mem_iInter₂.mpr fun q h => (hsep_spec p q h).2.2.1⟩,
        Set.mem_iInter₂.mpr fun q h => (hsep_spec q p h).2.2.2.1⟩
    · exact fun p _ hx => hx.1.1
    · intro p q h
      refine Set.disjoint_left.mpr fun x hxp hxq => ?_
      have h1 : x ∈ sepA p q h := Set.mem_iInter₂.mp hxp.1.2 q h
      have h2 : x ∈ sepB p q h := Set.mem_iInter₂.mp hxq.2 p h
      exact Set.disjoint_left.mp (hsep_spec p q h).2.2.2.2 h1 h2
  obtain ⟨V, hV_open, hV_mem, hV_sub, hV_disj⟩ := hV_ex
  -- Step 2: Explicit small positive triangles `σ p` inside `V p`
  have hr_ex : ∀ p : P, ∃ r : ℝ, 0 < r ∧
      Metric.ball (chartAt ℂ p.1 p.1) (2 * r) ⊆
        (chartAt ℂ p.1).target ∩ (chartAt ℂ p.1).symm ⁻¹' V p := by
    intro p
    have ho : IsOpen ((chartAt ℂ p.1).target ∩ (chartAt ℂ p.1).symm ⁻¹' V p) :=
      (chartAt ℂ p.1).isOpen_inter_preimage_symm (hV_open p)
    have hmem : chartAt ℂ p.1 p.1 ∈ (chartAt ℂ p.1).target ∩ (chartAt ℂ p.1).symm ⁻¹' V p :=
      ⟨mem_chart_target ℂ p.1, by
        simp only [Set.mem_preimage, (chartAt ℂ p.1).left_inv (mem_chart_source ℂ p.1)]
        exact hV_mem p⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho _ hmem
    refine ⟨δ / 2, by linarith, ?_⟩
    simpa [show 2 * (δ / 2) = δ by ring] using hball
  choose r hr hr_ball using hr_ex
  have htar : ∀ (p : P) (q : stdSimplex ℝ (Fin 3)),
      AN.triangleMap (triA (chartAt ℂ p.1 p.1) (r p))
        (triB (chartAt ℂ p.1 p.1) (r p))
        (triC (chartAt ℂ p.1 p.1) (r p)) q ∈ (chartAt ℂ p.1).target :=
    fun p q => (hr_ball p (triangleMap_tri_mem_ball _ (hr p) q)).1
  have hmemV : ∀ (p : P) (q : stdSimplex ℝ (Fin 3)),
      (chartAt ℂ p.1).symm (AN.triangleMap (triA (chartAt ℂ p.1 p.1) (r p))
        (triB (chartAt ℂ p.1 p.1) (r p))
        (triC (chartAt ℂ p.1 p.1) (r p)) q) ∈ V p :=
    fun p q => (hr_ball p (triangleMap_tri_mem_ball _ (hr p) q)).2
  let σ : P → AN.SingHom.Simplex 2 S.carrier := fun p =>
    ⟨fun q => (chartAt ℂ p.1).symm (AN.triangleMap (triA (chartAt ℂ p.1 p.1) (r p))
        (triB (chartAt ℂ p.1 p.1) (r p))
        (triC (chartAt ℂ p.1 p.1) (r p)) q),
      (chartAt ℂ p.1).continuousOn_symm.comp_continuous (continuous_triangleMap _ _ _) (htar p)⟩
  have hσ_ne : ∀ (p : P) (i : Fin 3) (t : Delta 1), σ p (AN.SingHom.faceMap 1 i t) ≠ p.1 := by
    intro p i t heq
    have hface0 : (AN.SingHom.faceMap 1 i t).1 i = 0 := by
      simp [AN.SingHom.faceMap]
    have hne := triangle_ne (isPositiveTriangle_tri (chartAt ℂ p.1 p.1) (hr p))
      (mem_interior_tri (chartAt ℂ p.1 p.1) (hr p)) (AN.SingHom.faceMap 1 i t) i hface0
    have h2 := congrArg (chartAt ℂ p.1) heq
    dsimp only [σ, ContinuousMap.coe_mk] at h2
    rw [(chartAt ℂ p.1).right_inv (htar p _)] at h2
    exact hne h2
  have hσ_cyc : ∀ p : P,
      Finsupp.single (σ p) (1 : ℤ) ∈ AN.SingHom.relCycles ({p.1}ᶜ : Set S.carrier) 2 := by
    intro p
    show AN.SingHom.boundaryPos 1 (Finsupp.single (σ p) 1) ∈ AN.SingHom.relChains ({p.1}ᶜ) 1
    rw [AN.SingHom.boundaryPos_single]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine (Finsupp.mem_supported ℤ _).mpr fun e he => ?_
    have he' : e = (σ p).comp (AN.SingHom.faceMap 1 i) :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset he)
    subst he'
    rintro _ ⟨t, rfl⟩
    exact hσ_ne p i t
  have hσ_class : ∀ p : P,
      AN.SingHom.relClass (Finsupp.single (σ p) 1) (hσ_cyc p) =
        AN.SingHom.relClass z (relCycles_mono (Set.empty_subset _) 2 hz) := by
    intro p
    have h1 : AN.SingHom.relClass (Finsupp.single (σ p) 1) (hσ_cyc p) ∈
        AN.localOrientationClasses S p.1 :=
      ⟨σ p, triA (chartAt ℂ p.1 p.1) (r p), triB (chartAt ℂ p.1 p.1) (r p),
        triC (chartAt ℂ p.1 p.1) (r p), hσ_cyc p,
        isPositiveTriangle_tri _ (hr p), mem_interior_tri _ (hr p), htar p, fun _ => rfl, rfl⟩
    have h2 := hfund p.1
    rw [AN.SingHom.absToRel_class _ 2 hz (relCycles_mono (Set.empty_subset _) 2 hz)] at h2
    exact ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic.proved
      S p.1 h1 h2
  -- Step 3: Excision on `W = ⋃ p : P, V p` around the finite closed set `(P : Set S.carrier)`
  let Pset : Set S.carrier := (P : Set S.carrier)
  have hP_closed : IsClosed Pset := P.finite_toSet.isClosed
  let W : Set S.carrier := ⋃ p : P, V p
  have hW_open : IsOpen W := isOpen_iUnion hV_open
  have hPW : Pset ⊆ W := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem ⟨x, hx⟩⟩
  have hmapW : Set.MapsTo (incl W) (Subtype.val ⁻¹' Psetᶜ : Set W) Psetᶜ := fun _ hu => hu
  have hexcW := compactExcision (R := ℤ) S.carrier W hW_open Pset hP_closed hPW 2 hmapW
  have hzP : z ∈ AN.SingHom.relCycles Psetᶜ 2 := relCycles_mono (Set.empty_subset _) 2 hz
  obtain ⟨vW, hvW⟩ := hexcW.2 (anRelEquivHa 1 Psetᶜ (AN.SingHom.relClass z hzP))
  obtain ⟨bW, hbW_rel, rfl⟩ := cl_surj (R := ℤ) (Subtype.val ⁻¹' Psetᶜ : Set W) 2 vW
  have hpmW := pm_cl (R := ℤ) (incl W) hmapW hbW_rel
  have hbW_eq : cl ℤ Psetᶜ 2 (push ℤ 2 (incl W) bW) = cl ℤ Psetᶜ 2 (anToHaChain 2 z) := by
    rw [← hpmW.2]
    exact hvW
  -- Step 4: Split `bW` across the pairwise disjoint open sets `V p`
  have hsim_owner : ∀ ρ : C(Pt 2, ↥W), ∃! p : P, ∀ x : Pt 2, (ρ x).1 ∈ V p := by
    intro ρ
    let x₀ : Pt 2 := WT.simplexMap 2 ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (ρ x₀).2
    refine ⟨p, ?_, fun q hq => ?_⟩
    · have hclopen : IsClopen {x : Pt 2 | (ρ x).1 ∈ V p} := by
        refine ⟨?_, (hV_open p).preimage (continuous_subtype_val.comp ρ.continuous)⟩
        rw [← isOpen_compl_iff]
        have heq : ({x : Pt 2 | (ρ x).1 ∈ V p} : Set (Pt 2))ᶜ =
            ⋃ (q : P) (_ : q ≠ p), {x : Pt 2 | (ρ x).1 ∈ V q} := by
          ext x
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion]
          constructor
          · intro hx
            obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (ρ x).2
            exact ⟨q, fun hqp => hx (hqp ▸ hq), hq⟩
          · rintro ⟨q, hqp, hxq⟩ hxp
            exact Set.disjoint_left.mp (hV_disj p q hqp.symm) hxp hxq
        rw [heq]
        exact isOpen_iUnion fun q => isOpen_iUnion fun _ =>
          (hV_open q).preimage (continuous_subtype_val.comp ρ.continuous)
      have huniv := hclopen.eq_univ ⟨x₀, hp⟩
      intro x
      change x ∈ {y : Pt 2 | (ρ y).1 ∈ V p}
      rw [huniv]
      trivial
    · by_contra hqp
      exact Set.disjoint_left.mp (hV_disj p q (Ne.symm hqp)) hp (hq x₀)
  let projV : ∀ p : P, singularChain ℤ ↥W 2 →ₗ[ℤ] singularChain ℤ ↥(V p) 2 := fun p =>
    restrictChain W (V p) 2
  have hprojV_single : ∀ (p : P) (ρ : C(Pt 2, ↥W)),
      projV p (single ℤ ρ 1) =
        if h : ∀ x : Pt 2, (ρ x).1 ∈ V p then
          single ℤ ⟨fun x => ⟨(ρ x).1, h x⟩,
            (continuous_subtype_val.comp ρ.continuous).subtype_mk h⟩ (1 : ℤ)
        else 0 := fun p ρ => restrictChain_single W (V p) 2 ρ
  have hprojV_sum : ∀ c : singularChain ℤ ↥W 2,
      ∑ p : P, push ℤ 2 (incl (V p)) (projV p c) = push ℤ 2 (incl W) c := by
    intro c
    refine chain_induction ℤ 2
      (P := fun c => ∑ p : P, push ℤ 2 (incl (V p)) (projV p c) = push ℤ 2 (incl W) c)
      (by simp)
      (fun a b ha hb => by simp only [map_add, Finset.sum_add_distrib, ha, hb])
      (fun ρ m => ?_) c
    dsimp only
    obtain ⟨p₀, hp₀, hp₀_uniq⟩ := hsim_owner ρ
    rw [Finset.sum_eq_single p₀]
    · rw [single_eq_smul, map_smul, map_smul, map_smul, hprojV_single, dif_pos hp₀,
        push_single, push_single]
      congr 2
    · intro q _ hqp
      have hnot : ¬ ∀ x : Pt 2, (ρ x).1 ∈ V q := fun hq => hqp (hp₀_uniq q hq)
      rw [single_eq_smul, map_smul, map_smul, hprojV_single, dif_neg hnot, map_zero, smul_zero]
    · intro h
      exact (h (Finset.mem_univ p₀)).elim
  -- Each `projV p bW` is a relative 2-cycle of `(V p, Subtype.val ⁻¹' {p.1}ᶜ)`
  have hpush_mapsTo : ∀ {Y : Type} [TopologicalSpace Y] {A : Set Y} {B : Set S.carrier}
      (f : C(Y, S.carrier)) (hf : Set.MapsTo f A B) (k : ℕ) (c : singularChain ℤ Y k),
      c ∈ supp ℤ A k → push ℤ k f c ∈ supp ℤ B k := by
    intro Y _ A B f hf k c hc
    refine (Finsupp.mem_supported ℤ _).mpr fun σ hσ => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
    have hρA := (Finsupp.mem_supported ℤ _).mp hc hρ
    rintro _ ⟨t, rfl⟩
    exact hf (hρA ⟨t, rfl⟩)
  let projV1 : ∀ p : P, singularChain ℤ (↥W) 1 →ₗ[ℤ] singularChain ℤ (↥(V p)) 1 := fun p =>
    restrictChain W (V p) 1
  have hprojV1_single : ∀ (p : P) (e : C(Pt 1, ↥W)),
      projV1 p (single ℤ e 1) =
        if h : ∀ x : Pt 1, (e x).1 ∈ V p then
          single ℤ ⟨fun x => ⟨(e x).1, h x⟩, (continuous_subtype_val.comp e.continuous).subtype_mk _⟩ (1 : ℤ)
        else 0 := fun p e => restrictChain_single W (V p) 1 e
  have hprojV_bd : ∀ (p : P) (c : singularChain ℤ (↥W) 2),
      bd ℤ 1 (projV p c) = projV1 p (bd ℤ 1 c) := by
    intro p c
    refine chain_induction ℤ 2
      (P := fun c => bd ℤ 1 (projV p c) = projV1 p (bd ℤ 1 c))
      (by simp)
      (fun a b ha hb => by simp only [map_add, ha, hb])
      (fun ρ m => ?_) c
    dsimp only
    rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
    congr 1
    by_cases hρ : ∀ x : Pt 2, (ρ x).1 ∈ V p
    · rw [hprojV_single, dif_pos hρ, bd_single', bd_single', map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      congr 1
      have hi : ∀ x : Pt 1, ((ρ.comp (coface 1 i)) x).1 ∈ V p := fun x => hρ (coface 1 i x)
      rw [hprojV1_single, dif_pos hi]
      congr 1
    · obtain ⟨p₀, hp₀, hp₀_uniq⟩ := hsim_owner ρ
      have hpp₀ : p ≠ p₀ := fun h => hρ (h ▸ hp₀)
      rw [hprojV_single, dif_neg hρ, map_zero, bd_single', map_sum]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      have hni : ¬ ∀ x : Pt 1, ((ρ.comp (coface 1 i)) x).1 ∈ V p := by
        intro hi
        let t₀ : Pt 1 := WT.simplexMap 1 ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
        exact Set.disjoint_left.mp (hV_disj p p₀ hpp₀) (hi t₀) (hp₀ (coface 1 i t₀))
      rw [hprojV1_single, dif_neg hni, smul_zero]
  have hprojV_rel : ∀ p : P,
      GA.Impl.ReliefStalk.Rel ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2 (projV p bW) := by
    intro p
    unfold GA.Impl.ReliefStalk.Rel pr
    rw [ChainComplex.next_nat_succ 1]
    change (singularPair ℤ _).d 2 1 ((singularPairProj ℤ _).f 2 (projV p bW)) = 0
    rw [proj_d, proj_eq_zero, hprojV_bd p bW]
    have hbdW_supp : bd ℤ 1 bW ∈ supp ℤ (Subtype.val ⁻¹' Psetᶜ : Set W) 1 := by
      unfold GA.Impl.ReliefStalk.Rel pr at hbW_rel
      rw [ChainComplex.next_nat_succ 1] at hbW_rel
      change (singularPair ℤ _).d 2 1 ((singularPairProj ℤ _).f 2 bW) = 0 at hbW_rel
      rwa [proj_d, proj_eq_zero] at hbW_rel
    have hle : supp ℤ (Subtype.val ⁻¹' Psetᶜ : Set W) 1 ≤
        (supp ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 1).comap (projV1 p) := by
      unfold supp
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      show projV1 p (single ℤ e 1) ∈ supp ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 1
      rw [hprojV1_single]
      split_ifs with h
      · refine single_mem_supp ℤ ?_ 1
        rintro _ ⟨t, rfl⟩
        exact fun hEq => he ⟨t, rfl⟩ (hEq ▸ p.2)
      · exact Submodule.zero_mem _
    exact hle hbdW_supp
  -- Step 5: For each `p : P`, compare `projV p bW` with `σ p` inside `V p` via excision
  let σV : ∀ p : P, C(Pt 2, ↥(V p)) := fun p =>
    ⟨fun x => ⟨anToHaSimplex 2 (σ p) x, hmemV p (simplexMapInv 2 x)⟩,
      (anToHaSimplex 2 (σ p)).continuous.subtype_mk _⟩
  have hσV_push : ∀ p : P,
      push ℤ 2 (incl (V p)) (single ℤ (σV p) (1 : ℤ)) =
        anToHaChain 2 (Finsupp.single (σ p) (1 : ℤ)) := fun p => by
    rw [push_single, anToHaChain_single]
    congr 1
  have hσV_rel : ∀ p : P,
      GA.Impl.ReliefStalk.Rel ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2 (single ℤ (σV p) (1 : ℤ)) := by
    intro p
    unfold GA.Impl.ReliefStalk.Rel pr
    rw [ChainComplex.next_nat_succ 1]
    change (singularPair ℤ _).d 2 1 ((singularPairProj ℤ _).f 2 (single ℤ (σV p) 1)) = 0
    rw [proj_d, proj_eq_zero]
    rw [bd_single']
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Submodule.smul_mem _ _ (single_mem_supp ℤ ?_ 1)
    rintro _ ⟨t, rfl⟩
    change σ p (simplexMapInv 2 (coface 1 i t)) ≠ p.1
    rw [simplexMapInv_coface]
    exact hσ_ne p i (simplexMapInv 1 t)
  have hlocal_eq : ∀ p : P,
      ∃ (τp : singularChain ℤ ↥(V p) 3),
        projV p bW - single ℤ (σV p) 1 - bd ℤ 2 τp ∈
          supp ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2 := by
    intro p
    have hmapVp : Set.MapsTo (incl (V p))
        (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) ({p.1}ᶜ : Set S.carrier) :=
      fun _ hu => hu
    have hexcVp := compactExcision (R := ℤ) S.carrier (V p) (hV_open p) {p.1}
      isClosed_singleton (Set.singleton_subset_iff.mpr (hV_mem p)) 2 hmapVp
    have hpm1 := pm_cl (R := ℤ) (incl (V p)) hmapVp (hprojV_rel p)
    have hpm2 := pm_cl (R := ℤ) (incl (V p)) hmapVp (hσV_rel p)
    have heq_amb : cl ℤ ({p.1}ᶜ : Set S.carrier) 2 (push ℤ 2 (incl (V p)) (projV p bW)) =
        cl ℤ ({p.1}ᶜ : Set S.carrier) 2 (push ℤ 2 (incl (V p)) (single ℤ (σV p) 1)) := by
      -- First show `push (incl (V p)) (projV p bW)` has the same class as `push (incl W) bW` in `H₂(S, {p}ᶜ)`
      have hsub_p : Psetᶜ ⊆ ({p.1}ᶜ : Set S.carrier) :=
        Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr p.2)
      have hrest_supp : push ℤ 2 (incl W) bW - push ℤ 2 (incl (V p)) (projV p bW) ∈
          supp ℤ ({p.1}ᶜ : Set S.carrier) 2 := by
        rw [← hprojV_sum bW]
        have hdiff : (∑ q : P, push ℤ 2 (incl (V q)) (projV q bW)) -
            push ℤ 2 (incl (V p)) (projV p bW) =
            ∑ q ∈ Finset.univ.erase p, push ℤ 2 (incl (V q)) (projV q bW) := by
          rw [sub_eq_iff_eq_add, Finset.sum_erase_add _ _ (Finset.mem_univ p)]
        rw [hdiff]
        refine Submodule.sum_mem _ fun q hq => ?_
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hVq_sub : V q ⊆ ({p.1}ᶜ : Set S.carrier) := fun x hxq hxp =>
          Set.disjoint_left.mp (hV_disj p q hqp.symm) (hxp ▸ hV_mem p) hxq
        exact supp_mono hVq_sub 2 (push_mem_supp ℤ (V q) 2 _)
      have hrelW_p : GA.Impl.ReliefStalk.Rel ℤ ({p.1}ᶜ : Set S.carrier) 2 (push ℤ 2 (incl W) bW) := by
        unfold GA.Impl.ReliefStalk.Rel pr
        rw [ChainComplex.next_nat_succ 1]
        change (singularPair ℤ _).d 2 1 ((singularPairProj ℤ _).f 2 (push ℤ 2 (incl W) bW)) = 0
        rw [proj_d, proj_eq_zero]
        have h1 : bd ℤ 1 (push ℤ 2 (incl W) bW) ∈ supp ℤ Psetᶜ 1 := by
          have h2 := hpmW.1
          unfold GA.Impl.ReliefStalk.Rel pr at h2
          rw [ChainComplex.next_nat_succ 1] at h2
          change (singularPair ℤ _).d 2 1 ((singularPairProj ℤ _).f 2 _) = 0 at h2
          rwa [proj_d, proj_eq_zero] at h2
        exact supp_mono hsub_p 1 h1
      have hcl_sub : cl ℤ ({p.1}ᶜ : Set S.carrier) 2 (push ℤ 2 (incl W) bW) =
          cl ℤ ({p.1}ᶜ : Set S.carrier) 2 (push ℤ 2 (incl (V p)) (projV p bW)) := by
        have hrel_diff : GA.Impl.ReliefStalk.Rel ℤ ({p.1}ᶜ : Set S.carrier) 2
            (push ℤ 2 (incl W) bW - push ℤ 2 (incl (V p)) (projV p bW)) := by
          rw [sub_eq_add_neg, ← neg_one_smul ℤ]
          exact rel_add hrelW_p (rel_smul (-1 : ℤ) hpm1.1)
        have hzero : cl ℤ ({p.1}ᶜ : Set S.carrier) 2
            (push ℤ 2 (incl W) bW - push ℤ 2 (incl (V p)) (projV p bW)) = 0 := by
          rw [cl_eq_zero_iff hrel_diff]
          exact ⟨0, by simpa [map_zero, sub_zero] using hrest_supp⟩
        rw [sub_eq_add_neg, ← neg_one_smul ℤ, cl_add hrelW_p (rel_smul (-1 : ℤ) hpm1.1),
          cl_smul (-1 : ℤ) hpm1.1, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hzero
        exact hzero
      rw [← hcl_sub]
      have h1 : cl ℤ ({p.1}ᶜ : Set S.carrier) 2 (push ℤ 2 (incl W) bW) =
          rs Psetᶜ ({p.1}ᶜ) hsub_p 2 (cl ℤ Psetᶜ 2 (push ℤ 2 (incl W) bW)) :=
        (rs_cl hsub_p hpmW.1).symm
      rw [h1, hbW_eq, rs_cl hsub_p (anCycle_to_haRel 1 Psetᶜ hzP), hσV_push]
      have h2 := congrArg (anRelEquivHa 1 ({p.1}ᶜ : Set S.carrier)) (hσ_class p)
      exact h2.symm
    have hcl_V_eq : cl ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2 (projV p bW) =
        cl ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2 (single ℤ (σV p) 1) :=
      hexcVp.1 (by change pm _ _ (incl (V p)) hmapVp 2 _ = pm _ _ (incl (V p)) hmapVp 2 _
                   rw [hpm1.2, hpm2.2]; exact heq_amb)
    have hzero : cl ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2
        (projV p bW - single ℤ (σV p) 1) = 0 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℤ, cl_add (hprojV_rel p) (rel_smul (-1) (hσV_rel p)),
        cl_smul (-1) (hσV_rel p), neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
      exact hcl_V_eq
    have hrel_diff : GA.Impl.ReliefStalk.Rel ℤ (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) 2
        (projV p bW - single ℤ (σV p) 1) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℤ]
      exact rel_add (hprojV_rel p) (rel_smul (-1) (hσV_rel p))
    exact (cl_eq_zero_iff hrel_diff).mp hzero
  choose τp hτp using hlocal_eq
  -- Step 6: Global boundary difference between `anToHaChain 2 z` and `push ℤ 2 (incl W) bW`
  have hrel_glob : GA.Impl.ReliefStalk.Rel ℤ Psetᶜ 2 (anToHaChain 2 z - push ℤ 2 (incl W) bW) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℤ]
    exact rel_add (anCycle_to_haRel 1 Psetᶜ hzP) (rel_smul (-1) hpmW.1)
  have hglob_zero : cl ℤ Psetᶜ 2 (anToHaChain 2 z - push ℤ 2 (incl W) bW) = 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℤ, cl_add (anCycle_to_haRel 1 Psetᶜ hzP) (rel_smul (-1) hpmW.1),
      cl_smul (-1) hpmW.1, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]
    exact hbW_eq.symm
  obtain ⟨τ₀, hτ₀⟩ := (cl_eq_zero_iff hrel_glob).mp hglob_zero
  -- Step 7: Assemble the final decomposition and transport back via `haToAnChain`
  let βp : P → singularChain ℤ S.carrier 2 := fun p =>
    push ℤ 2 (incl (V p)) (projV p bW - single ℤ (σV p) 1 - bd ℤ 2 (τp p))
  have hβp_supp : ∀ p : P, βp p ∈ supp ℤ Psetᶜ 2 := by
    intro p
    have hmap_p : Set.MapsTo (incl (V p))
        (Subtype.val ⁻¹' ({p.1}ᶜ : Set S.carrier) : Set (V p)) Psetᶜ := by
      intro u hu hmemP
      have hq : u.1 ∈ V p := u.2
      have hqp : (⟨u.1, hmemP⟩ : P) ≠ p := fun h => hu (congrArg Subtype.val h)
      exact Set.disjoint_left.mp (hV_disj p ⟨u.1, hmemP⟩ hqp.symm) hq (hV_mem ⟨u.1, hmemP⟩)
    exact hpush_mapsTo (incl (V p)) hmap_p 2 _ (hτp p)
  let τ_ha : singularChain ℤ S.carrier 3 :=
    τ₀ + ∑ p : P, push ℤ 3 (incl (V p)) (τp p)
  let α_ha : singularChain ℤ S.carrier 2 :=
    (anToHaChain 2 z - push ℤ 2 (incl W) bW - bd ℤ 2 τ₀) + ∑ p : P, βp p
  have hα_ha_supp : α_ha ∈ supp ℤ Psetᶜ 2 :=
    Submodule.add_mem _ hτ₀ (Submodule.sum_mem _ fun p _ => hβp_supp p)
  have hdecomp_ha : anToHaChain 2 z =
      (∑ p : P, anToHaChain 2 (Finsupp.single (σ p) 1)) + bd ℤ 2 τ_ha + α_ha := by
    have hsum_eq : push ℤ 2 (incl W) bW =
        (∑ p : P, anToHaChain 2 (Finsupp.single (σ p) 1)) +
        bd ℤ 2 (∑ p : P, push ℤ 3 (incl (V p)) (τp p)) + ∑ p : P, βp p := by
      rw [← hprojV_sum bW, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [βp]
      rw [← push_bd_comm (incl (V p)) 2 (τp p), map_sub, map_sub, hσV_push p]
      abel
    have halg : ∀ (a b c d e f : singularChain ℤ S.carrier 2),
        b = c + d + e → a = c + (f + d) + (a - b - f + e) := by
      intro a b c d e f h
      rw [h]
      abel
    exact halg (anToHaChain 2 z) (push ℤ 2 (incl W) bW)
      (∑ p : P, anToHaChain 2 (Finsupp.single (σ p) 1))
      (bd ℤ 2 (∑ p : P, push ℤ 3 (incl (V p)) (τp p)))
      (∑ p : P, βp p) (bd ℤ 2 τ₀) hsum_eq |> fun h => by
        dsimp only [τ_ha, α_ha]; rwa [map_add]
  refine ⟨r, hr, σ, haToAnChain 3 τ_ha, haToAnChain 2 α_ha,
    fun p => by rintro _ ⟨q, rfl⟩; exact hV_sub p (hmemV p q),
    fun _ _ => rfl, htar, hσ_ne,
    haToAnChain_mem_relChains Psetᶜ 2 hα_ha_supp, ?_⟩
  have hfinal := congrArg (haToAnChain 2) hdecomp_ha
  rw [haToAn_anToHa, map_add, map_add, map_sum, ← haToAnChain_bd] at hfinal
  rw [Finset.sum_congr rfl fun p _ => haToAn_anToHa 2 (Finsupp.single (σ p) (1 : ℤ))] at hfinal
  exact hfinal

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree
end
