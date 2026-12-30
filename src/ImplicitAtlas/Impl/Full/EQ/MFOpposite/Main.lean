import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Side

/-!
# Opposite orientations from two successive face identifications

Pardon §8.7.1, Definitions 8.7.2–8.7.3 and footnote 27.  For any chart of
the common face, choose a simultaneous affine patch of the two lower maps.
The two one-sided parameters over that patch glue to a single PL map into
the boundary of a parent chart. Its conical sign is constant, whereas the
two transverse coordinates have opposite directions.
-/
noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

/-- The local comparison for arbitrary identifications over the same bottom cell. -/
theorem compare_flags {M B N R : PLCellsData} (hM : M.IsPLCells) (hB : B.IsPLCells)
    (hN : N.IsPLCells) (hR : R.IsPLCells)
    {s r : M.S} (hne : s ≠ r) {t : N.S} {v : R.S}
    (i : N.space → M.space) (k : R.space → M.space) (j : B.space → M.space)
    (a : B.space → N.space) (b : B.space → R.space)
    {σ : N.S → M.S} {τ : R.S → M.S} {μ : B.S → N.S} {ν : B.S → R.S}
    (hi : IsFaceIdentification M N s i σ) (hk : IsFaceIdentification M R r k τ)
    (ha : IsFaceIdentification N B t a μ) (hb : IsFaceIdentification R B v b ν)
    (haj : ∀ x, i (a x) = j x) (hbj : ∀ x, k (b x) = j x)
    (hd : B.topDim + 2 = M.topDim)
    (hdi : N.topDim + 1 = M.topDim) (hdk : R.topDim + 1 = M.topDim)
    {o : Orientation M.carrier} {os : Orientation N.carrier} {or' : Orientation R.carrier}
    {p q : Orientation B.carrier}
    (hos : IsFaceOrientation i o os) (hor : IsFaceOrientation k o or')
    (hp : IsFaceOrientation a os p) (hq : IsFaceOrientation b or' q) : q = -p := by
  let S := makeSetup hN hB ha (by omega)
  let T := makeSetup hR hB hb (by omega)
  refine orientation_ext fun c' => ?_
  obtain ⟨G,-,hm⟩ := nice_germ S c' (isOpen_openCube _) ⟨_,half_mem_openCube _⟩ Subset.rfl
  obtain ⟨H,hHG,hm'⟩ := nice_germ T c' G.isOpen G.nonempty G.sub
  obtain ⟨y,hy⟩ := H.nonempty
  have hy' : y ∈ G.W := hHG hy
  obtain ⟨x,hx⟩ := S.ci_mem_carrier c' (G.sub_cube hy')
  let c := chartAt hM (j x)
  have hc : c.k = B.topDim + 2 := (chart_k hM c).trans hd.symm
  have hdom : c.dom ∈ 𝓝[M.carrier] (liftFace M B j (ci c' (S.kM' c') y)) := by
    rw [← hx]
    change c.dom ∈ 𝓝[M.carrier] (liftFace M B j (B.emb x))
    rw [lift_emb hB j]
    exact (mem_nhdsWithin_carrier hM _ _).2
      (mem_interior_iff_mem_nhds.1 (mem_interior_chartAt hM _))
  obtain ⟨f,V,hV,hf⟩ := realise G true hy' (hm _ hy') hM hi hdi j haj c hc hdom hos hp
  obtain ⟨g,U,hU,hg⟩ := realise H false hy (hm' _ hy) hM hk hdk j hbj c hc hdom hor hq
  have h := glue_equal (n := B.topDim) hne hV hU hf hg
  change signOf (δ true) * p.sign c' = signOf (δ false) * q.sign c' at h
  have h1 : signOf (δ true) = 1 := by norm_num [signOf,δ]
  have h2 : signOf (δ false) = -1 := by norm_num [signOf,δ]
  rw [h1,h2,one_mul,neg_one_mul] at h
  change q.sign c' = -(p.sign c')
  rw [h,neg_neg]

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof

namespace ImplicitAtlas.Full.EQ.MFSquare
open OppositeProof

/-- Two distinct parent facets give opposite orientations on the same identified face. -/
theorem opposite : Opposite := by
  intro I Y i u s r hne _ _ hd hs hr t v a b ha hb haj hbj o os or' p q hos hor hp hq
  obtain ⟨μ,ha⟩ := ha
  obtain ⟨ν,hb⟩ := hb
  have hu := top_dim (Y.valid.1 (Y.child i u)) (Y.valid.2 i u)
  exact compare_flags (Y.valid.1 i) (Y.valid.1 (Y.child i u))
    (Y.valid.1 (Y.child i s)) (Y.valid.1 (Y.child i r)) hne
    (Y.incl i s) (Y.incl i r) (Y.incl i u) a b (Y.valid.2 i s) (Y.valid.2 i r)
    ha hb haj hbj ((congrArg (· + 2) hu).trans hd) hs hr hos hor hp hq

end ImplicitAtlas.Full.EQ.MFSquare
end
