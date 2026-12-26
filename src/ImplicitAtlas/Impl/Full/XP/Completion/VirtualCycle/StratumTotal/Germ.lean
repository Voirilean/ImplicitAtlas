import Mathlib
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic

/-!
# Orientation germs and their comparison

A germ at `x` of a homeomorphism of a manifold with boundary `(M, B)` consists of one relative cycle
which generates the local homology at every interior point near `x`, together with the scalar by
which the homeomorphism acts on these generators.  Two such germs related by an open embedding of
the interiors have the same scalar.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

variable (R : Type) [CommRing R]

theorem dd_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X, Y))
    (b : singularChain R X n) : dd n (push R n f b) = push R (n-1) f (dd n b) :=
  ConcreteCategory.congr_hom
    (((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f).comm n (n-1)) b

section Germ
variable {M : Type} [TopologicalSpace M] [T2Space M] (B : Set M) (n : ℕ)

/-- One relative cycle generating the orientation near `x`, and the scalar of `φ` on it. -/
structure Germ (φ : C(M, M)) (c : R) (x : M) (N : Opens M) where
  W : Opens M
  mem : x ∈ W
  le : W ≤ N
  conn : IsPreconnected ((W : Set M) \ B)
  a : singularChain R ↥B (n-1)
  b : singularChain R M n
  data : Data n (W : Set M) a b
  gen : ∀ y : M, y ∈ W → y ∉ B →
    Function.Bijective (fun r : R => r • cl R ({y}ᶜ : Set M) n b)
  act : ∀ y w : M, y ∈ W → y ∉ B → w ∈ W → φ y = w →
    ∀ h : Set.MapsTo φ ({y}ᶜ : Set M) ({w}ᶜ : Set M),
      pm (R := R) ({y}ᶜ : Set M) ({w}ᶜ : Set M) φ h n (cl R ({y}ᶜ : Set M) n b) =
        c • cl R ({w}ᶜ : Set M) n b

theorem mapsTo_compl_of_injective {X Y : Type} (f : X → Y) (hf : Function.Injective f) (x : X) :
    Set.MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) := fun _ hy h => hy (hf h)

end Germ

/-- Excision: an injective map which is an open embedding on the interior induces an isomorphism of
local homology at every interior point. -/
theorem pm_point_bij {MB MA : Type} [TopologicalSpace MB] [TopologicalSpace MA] [T1Space MB]
    [T1Space MA] (BB : Set MB) (hBB : IsClosed BB) (n : ℕ) (ι : C(MB, MA))
    (hι : Function.Injective ι) (hιo : IsOpenEmbedding (fun y : ↥BBᶜ => ι y.1)) (y : MB)
    (hy : y ∉ BB) (h : Set.MapsTo ι ({y}ᶜ : Set MB) ({ι y}ᶜ : Set MA)) :
    Function.Bijective (pm (R := R) ({y}ᶜ : Set MB) ({ι y}ᶜ : Set MA) ι h n) := by
  let v : C(↥BBᶜ, MB) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(↥BBᶜ, MA) := ι.comp v
  have hv : IsOpenEmbedding v := hBB.isOpen_compl.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding f := hιo
  let S : Set ↥BBᶜ := v ⁻¹' ({y}ᶜ : Set MB)
  have hS : S = f ⁻¹' ({ι y}ᶜ : Set MA) := by
    ext z
    change z.1 ≠ y ↔ ι z.1 ≠ ι y
    exact hι.ne_iff.symm
  have h1 : Set.MapsTo v S ({y}ᶜ : Set MB) := fun _ hz => hz
  have h2 : Set.MapsTo f S ({ι y}ᶜ : Set MA) := fun z hz => h hz
  have b1 : Function.Bijective (pm (R := R) S ({y}ᶜ : Set MB) v h1 n) :=
    emb_bij (R := R) v hv {y} isClosed_singleton
      (by rintro _ rfl; exact ⟨⟨_, hy⟩, rfl⟩) S rfl h1 n
  have b2 : Function.Bijective (pm (R := R) S ({ι y}ᶜ : Set MA) f h2 n) :=
    emb_bij (R := R) f hf {ι y} isClosed_singleton
      (by rintro _ rfl; exact ⟨⟨y, hy⟩, rfl⟩) S hS h2 n
  have key : ∀ z, pm (R := R) ({y}ᶜ : Set MB) ({ι y}ᶜ : Set MA) ι h n
      (pm (R := R) S ({y}ᶜ : Set MB) v h1 n z) = pm (R := R) S ({ι y}ᶜ : Set MA) f h2 n z := by
    intro z
    rw [pm_comp]
  constructor
  · intro u u' e
    obtain ⟨z, rfl⟩ := b1.surjective u
    obtain ⟨z', rfl⟩ := b1.surjective u'
    rw [key, key] at e
    rw [b2.injective e]
  · intro w
    obtain ⟨z, rfl⟩ := b2.surjective w
    exact ⟨_, key z⟩

/-- **Comparison of germs**: the scalar of a homeomorphism does not depend on the manifold with
boundary in whose interior the point has a neighbourhood. -/
theorem germ_compare {MB MA : Type} [TopologicalSpace MB] [TopologicalSpace MA] [T2Space MB]
    [T2Space MA] (BB : Set MB) (BA : Set MA) (hBB : IsClosed BB) (hBA : IsClosed BA) (n : ℕ)
    (ι : C(MB, MA)) (hι : Function.Injective ι)
    (hιo : IsOpenEmbedding (fun y : ↥BBᶜ => ι y.1))
    (hιB : ∀ y, y ∉ BB → ι y ∉ BA)
    (φB : C(MB, MB)) (φA : C(MA, MA)) (hcomm : ∀ y, ι (φB y) = φA (ι y))
    (hφB : Function.Injective φB) (hφA : Function.Injective φA)
    (hφBB : ∀ y, y ∉ BB → φB y ∉ BB)
    (x : MB) (hfix : φB x = x)
    (dense : ∀ V : Opens MB, x ∈ V → ∃ y ∈ V, y ∉ BB)
    (cB cA : R) (GA : Germ R BA n φA cA (ι x) ⊤)
    (GB : ∀ N : Opens MB, x ∈ N → Nonempty (Germ R BB n φB cB x N))
    (goodA : ∀ y : MA, y ∉ BA → ∀ N : Opens MA, y ∈ N →
      ∃ W : Opens MA, W ≤ N ∧ y ∈ W ∧ Good (R := R) (B := BA) n W ∧ (∀ z ∈ W, z ∉ BA)) :
    cA = cB := by
  classical
  let NB : Opens MB := ⟨ι ⁻¹' (GA.W : Set MA), GA.W.2.preimage ι.continuous⟩
  obtain ⟨G⟩ := GB NB GA.mem
  have hGA : ∀ y : MB, y ∈ G.W → ι y ∈ GA.W := fun y hy => G.le hy
  let S : Set MB := (G.W : Set MB) \ BB
  have hmaps : ∀ y : MB, Set.MapsTo ι ({y}ᶜ : Set MB) ({ι y}ᶜ : Set MA) := fun y =>
    mapsTo_compl_of_injective ι hι y
  let e : ∀ y : MB, (singularPair R ({y}ᶜ : Set MB)).homology n →ₗ[R]
      (singularPair R ({ι y}ᶜ : Set MA)).homology n :=
    fun y => pm (R := R) ({y}ᶜ : Set MB) ({ι y}ᶜ : Set MA) ι (hmaps y) n
  let γB : ∀ y : MB, (singularPair R ({y}ᶜ : Set MB)).homology n :=
    fun y => cl R ({y}ᶜ : Set MB) n G.b
  let γA : ∀ z : MA, (singularPair R ({z}ᶜ : Set MA)).homology n :=
    fun z => cl R ({z}ᶜ : Set MA) n GA.b
  have genA : ∀ y : MB, y ∈ S → Function.Bijective (fun r : R => r • γA (ι y)) := fun y hy =>
    GA.gen (ι y) (hGA y hy.1) (hιB y hy.2)
  have exu : ∀ y : S, ∃ u : R, u • γA (ι y.1) = e y.1 (γB y.1) := fun y =>
    (genA y.1 y.2).surjective _
  choose u hu using exu
  have uunit : ∀ y : S, IsUnit (u y) := by
    intro y
    have hbij : Function.Bijective (e y.1) :=
      pm_point_bij R BB hBB n ι hι hιo y.1 y.2.2 (hmaps y.1)
    obtain ⟨z, hz⟩ := hbij.surjective (γA (ι y.1))
    obtain ⟨t, ht⟩ := (G.gen y.1 y.2.1 y.2.2).surjective z
    have ht' : t • γB y.1 = z := ht
    have h1 : (t * u y) • γA (ι y.1) = (1 : R) • γA (ι y.1) := by
      rw [mul_smul, hu y, ← map_smul, ht', hz, one_smul]
    have h2 : t * u y = 1 := (genA y.1 y.2).injective h1
    exact isUnit_of_mul_eq_one (u y) t (by rwa [mul_comm])
  -- the sections of the orientation sheaf near an interior point of `MA`
  have hloc : IsLocallyConstant u := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun y₀ => ?_
    have hrelB : ∀ y : MB, y ∈ G.W → y ∉ BB → ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({y}ᶜ : Set MB) n G.b :=
      fun y hy hyB => data_relI G.data y hy hyB
    let V : Opens MA := ⟨ι '' S, by
      have : ι '' S = (fun y : ↥BBᶜ => ι y.1) '' (Subtype.val ⁻¹' (G.W : Set MB)) := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy.2⟩, hy.1, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.1, ⟨hy, y.2⟩, rfl⟩
      rw [this]
      exact hιo.isOpenMap _ (G.W.2.preimage continuous_subtype_val)⟩
    let N' : Opens MA := V ⊓ GA.W
    have hmem : ι y₀.1 ∈ N' := ⟨⟨y₀.1, y₀.2, rfl⟩, hGA _ y₀.2.1⟩
    have hddB : dd n G.b ∈ supp R (Sᶜ) (n-1) := by
      have h1 : dd n G.b + push R (n-1) (jB BB) G.a ∈ supp R Sᶜ (n-1) :=
        supp_mono (A := (G.W : Set MB)ᶜ) (B := Sᶜ) (fun z hz hzS => hz hzS.1) _ G.data.2
      have h2 : push R (n-1) (jB BB) G.a ∈ supp R Sᶜ (n-1) :=
        push_jB_supp (B := BB) Sᶜ (fun z hz (hzS : z ∈ S) => hzS.2 hz) _ G.a
      have h3 := Submodule.sub_mem _ h1 h2
      rwa [add_sub_cancel_right] at h3
    have d0 : Data n (V : Set MA) (0 : singularChain R ↥BA (n-1)) (push R n ι G.b) := by
      refine ⟨?_, ?_⟩
      · unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
        rw [map_zero, map_zero]
      · rw [map_zero, add_zero, dd_push]
        refine push_supp (R := R) ι (A := Sᶜ) (B := (V : Set MA)ᶜ) (fun z hz => ?_) hddB
        rintro ⟨y, hy, he⟩
        exact hz (hι he ▸ hy)
    have dN : Data n (N' : Set MA) (0 : singularChain R ↥BA (n-1)) (push R n ι G.b) :=
      data_mono (fun z hz => hz.1) d0
    have dA : Data n (N' : Set MA) GA.a GA.b := data_mono (fun z hz => hz.2) GA.data
    obtain ⟨W, hWN, hyW, hW, hWB⟩ := goodA (ι y₀.1) (hιB _ y₀.2.2) N' hmem
    obtain ⟨s', hs'⟩ := exists_data_sec hBA N' dN
    obtain ⟨sA, hsA⟩ := exists_data_sec hBA N' dA
    let t' := (oSheaf R BA n).res N' W hWN s'
    let tA := (oSheaf R BA n).res N' W hWN sA
    have ht' : ∀ (z : {z : MA // z ∉ BA}) (hz : z.1 ∈ W),
        ev n W z hz t' = cl R ({z.1}ᶜ : Set MA) n (push R n ι G.b) := fun z hz => by
      rw [ev_res]
      exact hs' z (hWN hz)
    have htA : ∀ (z : {z : MA // z ∉ BA}) (hz : z.1 ∈ W), ev n W z hz tA = γA z.1 :=
      fun z hz => by
        rw [ev_res]
        exact hsA z (hWN hz)
    have hpush : ∀ y : MB, y ∈ S → e y (γB y) = cl R ({ι y}ᶜ : Set MA) n (push R n ι G.b) :=
      fun y hy => (pm_cl (R := R) ι (hmaps y) (hrelB y hy.1 hy.2)).2
    have hsec : t' = u y₀ • tA := by
      refine (hW ⟨ι y₀.1, hιB _ y₀.2.2⟩ hyW).injective ?_
      rw [ht', map_smul, htA, ← hpush y₀.1 y₀.2]
      exact (hu y₀).symm
    have hval : ∀ (y : S), ι y.1 ∈ W → u y = u y₀ := by
      intro y hy
      have h1 : e y.1 (γB y.1) = u y₀ • γA (ι y.1) := by
        rw [hpush y.1 y.2, ← ht' ⟨ι y.1, hιB _ y.2.2⟩ hy, hsec, map_smul, htA]
      exact (genA y.1 y.2).injective ((hu y).trans h1)
    refine ⟨{y : S | ι y.1 ∈ W}, W.2.preimage (ι.continuous.comp continuous_subtype_val), hyW,
      fun y hy => hval y hy⟩
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace G.conn
  have hconst : ∀ y y' : S, u y = u y' := fun y y' => hloc.apply_eq_of_preconnectedSpace y y'
  -- the action
  obtain ⟨y₁, hy₁, hy₁B⟩ := dense (G.W ⊓ ⟨φB ⁻¹' (G.W : Set MB), G.W.2.preimage φB.continuous⟩)
    ⟨G.mem, show φB x ∈ G.W by rw [hfix]; exact G.mem⟩
  let y₂ := φB y₁
  have hy₂B : y₂ ∉ BB := hφBB _ hy₁B
  have p₁ : S := ⟨y₁, hy₁.1, hy₁B⟩
  have hmB : Set.MapsTo φB ({y₁}ᶜ : Set MB) ({y₂}ᶜ : Set MB) :=
    mapsTo_compl_of_injective φB hφB y₁
  have actB := G.act y₁ y₂ hy₁.1 hy₁B hy₁.2 rfl hmB
  have hw : φA (ι y₁) = ι y₂ := (hcomm y₁).symm
  have hmA : Set.MapsTo φA ({ι y₁}ᶜ : Set MA) ({ι y₂}ᶜ : Set MA) := by
    rw [← hw]
    exact mapsTo_compl_of_injective φA hφA _
  have actA := GA.act (ι y₁) (ι y₂) (hGA _ hy₁.1) (hιB _ hy₁B) (hGA _ hy₁.2) hw hmA
  have nat : ∀ z, e y₂ (pm (R := R) ({y₁}ᶜ : Set MB) ({y₂}ᶜ : Set MB) φB hmB n z) =
      pm (R := R) ({ι y₁}ᶜ : Set MA) ({ι y₂}ᶜ : Set MA) φA hmA n (e y₁ z) := by
    intro z
    change pm (R := R) _ _ ι (hmaps y₂) n (pm (R := R) _ _ φB hmB n z) =
      pm (R := R) _ _ φA hmA n (pm (R := R) _ _ ι (hmaps y₁) n z)
    rw [pm_comp, pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext hcomm) _ _
  have h := nat (γB y₁)
  rw [show pm (R := R) ({y₁}ᶜ : Set MB) ({y₂}ᶜ : Set MB) φB hmB n (γB y₁) = cB • γB y₂ from
    actB, map_smul] at h
  have e₂ : e y₂ (γB y₂) = u ⟨y₂, hy₁.2, hy₂B⟩ • γA (ι y₂) := (hu ⟨y₂, hy₁.2, hy₂B⟩).symm
  have e₁ : e y₁ (γB y₁) = u ⟨y₁, hy₁.1, hy₁B⟩ • γA (ι y₁) := (hu ⟨y₁, hy₁.1, hy₁B⟩).symm
  rw [e₂, e₁, map_smul,
    show pm (R := R) ({ι y₁}ᶜ : Set MA) ({ι y₂}ᶜ : Set MA) φA hmA n (γA (ι y₁)) =
      cA • γA (ι y₂) from actA,
    hconst ⟨y₂, hy₁.2, hy₂B⟩ ⟨y₁, hy₁.1, hy₁B⟩, smul_smul, smul_smul] at h
  have h' := (genA y₂ ⟨hy₁.2, hy₂B⟩).injective h
  have hu1 := uunit ⟨y₁, hy₁.1, hy₁B⟩
  rw [mul_comm (u ⟨y₁, hy₁.1, hy₁B⟩)] at h'
  exact (hu1.mul_left_inj.1 h').symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
