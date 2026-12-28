# src/ImplicitAtlas/Impl/Full/FA/AugBoundaryCorner/Product/Tail.lean (lines 1-276/276, 17306B, sha256=0f8d87f8b2971f418b9ec6122237300cf5d19ec5a9e4701414ada4636168e37f, owned)
1: import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Assembly
2: 
3: /-!
4: # Reading the value of an exterior product from its representative
5: -/
6: 
7: noncomputable section
8: 
9: open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
10: open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
11: open ImplicitAtlas.Full.FA.AugmentedFlow
12: open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
13: open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
14: open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
15: open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
16: open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
17: open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
18: open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique chg_smul)
19: open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
20: open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
21: open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
22: open scoped TensorProduct Classical
23: 
24: set_option synthInstance.maxHeartbeats 1000000
25: set_option maxHeartbeats 8000000
26: 
27: namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product
28: 
29: variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
30:   [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
31:   {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq μ]
32:   {d e d' : ℤ}
33: 
34: /-- A restriction identity of complexes, evaluated on a degree zero tensor. Stated for arbitrary
35: complexes so that no atlas construction is unfolded. -/
36: theorem tensor_restrict_apply {R : Type} [CommRing R] {A A' B B' C D : HA.ComplexOf R}
37:     (f : A ⟶ A') (g : B ⟶ B') (φ : HA.tensorCx A' B' ⟶ C) (ψ : HA.tensorCx A B ⟶ D)
38:     (ρ : D ⟶ C) (h : HA.tensorMap f g ≫ φ = ψ ≫ ρ) (a : A.X 0) (b : B.X 0) :
39:     (φ.f 0).hom (HA.tensorIn A' B' 0 0 0 (add_zero 0) ((f.f 0).hom a ⊗ₜ[R] (g.f 0).hom b)) =
40:       (ρ.f 0).hom ((ψ.f 0).hom (HA.tensorIn A B 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) := by
41:   have key := congrArg (fun m => (m.f 0).hom (HA.tensorIn A B 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) h
42:   refine Eq.trans ?_ key
43:   exact (congrArg (φ.f 0).hom (HA.tensorMapAux_in f g 0 0 0 (add_zero 0) a b)).symm
44: 
45: /-- A restriction identity of K-complexes at degree zero: changing the ambient set along an
46: equality. Stated for an abstract `KComplex` so that no atlas construction is unfolded. -/
47: theorem kres_eq {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]
48:     (F : HA.KComplex R Z) {N N' M : KSet Z} (hN : N = N')
49:     (hMN : M.1 ⊆ N.1) (hMN' : M.1 ⊆ N'.1) (z : (F.obj N).X 0) :
50:     (((F.res N M hMN).f 0).hom z) =
51:       (((F.res N' M hMN').f 0).hom (((eqToHom (congrArg F.obj hN)).f 0).hom z)) := by
52:   subst hN
53:   rfl
54: 
55: /-- The end of the argument for arbitrary atlases: the representative of the product class reads
56: the value. -/
57: theorem prod_tail (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
58:     (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
59:     (hP : GA.UnitsAt P.lab R) (T : RelativeExteriorProduct A B P hA hB hP)
60:     (uP : GA.NormalProductLaws P R) (xA : X) (xB : Y)
61:     (yA : ((virtualRel A R hA).obj (fullSupport X)).X 0)
62:     (yB : ((virtualRel B R hB).obj (fullSupport Y)).X 0)
63:     (zA : ((virtualRel A R hA).obj (pointK xA)).cycles 0)
64:     (zB : ((virtualRel B R hB).obj (pointK xB)).cycles 0)
65:     (hzA : (((virtualRel A R hA).res (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
66:       (((virtualRel A R hA).obj (pointK xA)).iCycles 0).hom zA)
67:     (hzB : (((virtualRel B R hB).res (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
68:       (((virtualRel B R hB).obj (pointK xB)).iCycles 0).hom zB)
69:     (IA : Finset ι) (IB : Finset κ)
70:     (zcA : ((partialRel A R IA IA).obj (pointK xA)).cycles 0)
71:     (zcB : ((partialRel B R IB IB).obj (pointK xB)).cycles 0)
72:     (hzAc : (((virtualRel A R hA).obj (pointK xA)).homologyπ 0).hom zA =
73:       (((virtualRel A R hA).obj (pointK xA)).homologyπ 0).hom
74:         ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram A R hA (pointK xA)) IA) 0).hom
75:           zcA))
76:     (hzBc : (((virtualRel B R hB).obj (pointK xB)).homologyπ 0).hom zB =
77:       (((virtualRel B R hB).obj (pointK xB)).homologyπ 0).hom
78:         ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram B R hB (pointK xB)) IB) 0).hom
79:           zcB))
80:     (y0 : P.Regular (productIndex IA IB))
81:     (pP : GA.Foot P.transitions ∅ (productIndex IA IB) y0.val (P.base (xA, xB)))
82:     (hy0 : y0.val ∉ P.charts.bd (productIndex IA IB))
83:     (hxM : (xA, xB) ∈ (productSupport (pointK xA) (pointK xB)).1) (n : ℕ)
84:     (hn : GA.regDim P (productIndex IA IB) +
85:       GA.dimE P.lab (Finset.univ \ productIndex IA IB) = n)
86:     (hNP : (chainIndex (chainShift P)).f n = 0)
87:     (bP : (sliceChains P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB))).X n)
88:     (hbPe : ((T.partialProduct IA IA IB IB (pointK xA) (pointK xB)).f 0).hom
89:         (HA.tensorIn ((partialRel A R IA IA).obj (pointK xA))
90:           ((partialRel B R IB IB).obj (pointK xB)) 0 0 0 (add_zero 0)
91:           ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA ⊗ₜ[R]
92:             (((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB)) =
93:       (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
94:           (productSupport (pointK xA) (pointK xB))).extendXIso (chainIndex (chainShift P)) hNP).inv.hom
95:         (((sliceChainMap P R (productIndex IA IB)
96:           (productSupport (pointK xA) (pointK xB))).f _).hom bP)))
97:     (wP : GA.ObsLine P.lab (productIndex IA IB) R) (hwP : Function.Surjective (fun r : R => r • wP))
98:     (vP0 : GA.ObsLine P.lab (Finset.univ \ productIndex IA IB) R)
99:     (hvP0 : Function.Surjective (fun r : R => r • vP0))
100:     (ζP : (slicePair P R (productIndex IA IB) y0).cycles n)
101:     (hζP : ((slicePair P R (productIndex IA IB) y0).iCycles n).hom ζP =
102:       ((evalChains P.lab Finset.univ _
103:           (sliceChainAct P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
104:           (obsCross P R uP (productIndex IA IB) wP vP0) ≫
105:         toPoint (sliceSupport P (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
106:           (y0, 0) (slice_point_mem P (productIndex IA IB)
107:             (productSupport (pointK xA) (pointK xB)) (xA, xB) hxM y0 pP)).f n).hom bP)
108:     (cP : GA.interiorLine P (productIndex IA IB) y0 R)
109:     (hcP : ((slicePair P R (productIndex IA IB) y0).homologyπ n).hom ζP =
110:       crossN R uP.leibniz y0 (0 : GA.E P.lab (Finset.univ \ productIndex IA IB))
111:         (GA.regDim P (productIndex IA IB))
112:         (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) n hn cP vP0)
113:     (pA : GA.Atlas Z μ d') (f : ι ⊕ κ → μ) (g : X × Y ≃ₜ Z)
114:     (hc : ∀ I : Finset (ι ⊕ κ), P.charts.space I ≃ₜ pA.charts.space (I.image f))
115:     (hr : IsRestriction P.toPre pA.toPre f (fun x z => z = g x) hc) (hdim : d + e = d')
116:     (O : GA.OrientationSystem Z ℤ) (oe : GA.OrientationIdentification pA ℤ O)
117:     (he : GA.CompatibleIdentification pA ℤ O oe) (hlo : GA.LocallyOrientable pA)
118:     (m : ∀ I : Finset (ι ⊕ κ), C(P.charts.space I, pA.charts.space (I.image f)))
119:     (hm : ∀ I y, m I y = hc I y) (v : O.fiber (g (xA, xB)))
120:     (hRef : RefValue P R pA O oe f m (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] v) (productIndex IA IB) y0 hy0
121:       wP cP) (k : ℤ) :
122:     HasRefValueAt P R hP uP pA O oe f m (xA, xB) (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • v))
123:       (k • ((eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f 0).hom
124:         (((T.rel (fullSupport _) (fullSupport _)).f 0).hom
125:           (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X))
126:             ((virtualRel B R hB).obj (fullSupport Y)) 0 0 0 (add_zero 0) (yA ⊗ₜ[R] yB)))) := by
127:   have hps : productSupport (pointK xA) (pointK xB) = pointK (xA, xB) := by
128:     apply Subtype.ext
129:     change ({xA} : Set _) ×ˢ ({xB} : Set _) = {(xA, xB)}
130:     exact Set.singleton_prod_singleton
131:   let zxA := (HomologicalComplex.cyclesMap
132:     (HA.vertexIncl (relDiagram A R hA (pointK xA)) IA) 0).hom zcA
133:   let zxB := (HomologicalComplex.cyclesMap
134:     (HA.vertexIncl (relDiagram B R hB (pointK xB)) IB) 0).hom zcB
135:   have hzxAi : (((virtualRel A R hA).obj (pointK xA)).iCycles 0).hom zxA =
136:       ((HA.vertexIncl (relDiagram A R hA (pointK xA)) IA).f 0).hom
137:         ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA) :=
138:     ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.iCycles_map _ 0 zcA
139:   have hzxBi : (((virtualRel B R hB).obj (pointK xB)).iCycles 0).hom zxB =
140:       ((HA.vertexIncl (relDiagram B R hB (pointK xB)) IB).f 0).hom
141:         ((((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB) :=
142:     ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.iCycles_map _ 0 zcB
143:   have hzxPc := tensor_cycle ((virtualRel A R hA).obj (pointK xA))
144:     ((virtualRel B R hB).obj (pointK xB))
145:     ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB)))
146:     (T.rel (pointK xA) (pointK xB)) _ _
147:     (ConcreteCategory.congr_hom (((virtualRel A R hA).obj (pointK xA)).iCycles_d 0 1) zxA)
148:     (ConcreteCategory.congr_hom (((virtualRel B R hB).obj (pointK xB)).iCycles_d 0 1) zxB)
149:   have hzAc' := tensor_cycle ((virtualRel A R hA).obj (pointK xA))
150:     ((virtualRel B R hB).obj (pointK xB))
151:     ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB)))
152:     (T.rel (pointK xA) (pointK xB)) _ _
153:     (ConcreteCategory.congr_hom (((virtualRel A R hA).obj (pointK xA)).iCycles_d 0 1) zA)
154:     (ConcreteCategory.congr_hom (((virtualRel B R hB).obj (pointK xB)).iCycles_d 0 1) zB)
155:   let zxP := HomologicalComplex.cyclesMk (C := ModuleCat R)
156:     ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
157:     (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzxPc
158:   let zPa := HomologicalComplex.cyclesMk (C := ModuleCat R)
159:     ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
160:     (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzAc'
161:   have hzxPi := HomologicalComplex.i_cyclesMk (C := ModuleCat R)
162:     ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
163:     (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzxPc
164:   have hzPai := HomologicalComplex.i_cyclesMk (C := ModuleCat R)
165:     ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))) _ 1
166:     (show (ComplexShape.up ℤ).next (0 : ℤ) = 1 by simp) hzAc'
167:   have hclsM : (((virtualRel P R hP).obj
168:         (productSupport (pointK xA) (pointK xB))).homologyπ 0).hom zPa =
169:       (((virtualRel P R hP).obj
170:         (productSupport (pointK xA) (pointK xB))).homologyπ 0).hom zxP :=
171:     tensor_class ((virtualRel A R hA).obj (pointK xA))
172:       ((virtualRel B R hB).obj (pointK xB))
173:       ((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB)))
174:       (T.rel (pointK xA) (pointK xB)) zA zxA zB zxB hzAc hzBc zPa zxP hzPai hzxPi
175:   have hzx : (((virtualRel P R hP).obj (productSupport (pointK xA) (pointK xB))).iCycles 0).hom
176:       zxP = ((HA.vertexIncl (relDiagram P R hP (productSupport (pointK xA) (pointK xB)))
177:           (productIndex IA IB)).f 0).hom
178:         (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
179:             (productSupport (pointK xA) (pointK xB))).extendXIso (chainIndex (chainShift P))
180:               hNP).inv.hom
181:           (((sliceChainMap P R (productIndex IA IB)
182:             (productSupport (pointK xA) (pointK xB))).f _).hom bP)) := by
183:     refine Eq.trans hzxPi ?_
184:     refine Eq.trans (congrArg₂ (fun a b => ((T.rel (pointK xA) (pointK xB)).f 0).hom
185:         (HA.tensorIn ((virtualRel A R hA).obj (pointK xA))
186:           ((virtualRel B R hB).obj (pointK xB)) 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))) hzxAi hzxBi) ?_
187:     refine Eq.trans (rel_vertex T IA IB (pointK xA) (pointK xB) _ _) ?_
188:     exact congrArg ((HA.vertexIncl (relDiagram P R hP (productSupport (pointK xA) (pointK xB)))
189:       (productIndex IA IB)).f 0).hom hbPe
190:   have hresf : ∀ (N : KSet (X × Y)) (hN : N = fullSupport _) (M : KSet (X × Y))
191:       (hMN : M.1 ⊆ N.1) (z : ((virtualRel P R hP).obj N).X 0),
192:       (((virtualRel P R hP).res N M hMN).f 0).hom z =
193:         (((virtualRel P R hP).res (fullSupport _) M (Set.subset_univ _)).f 0).hom
194:           (((eqToHom (congrArg (virtualRel P R hP).obj hN)).f 0).hom z) := by
195:     intro N hN M hMN z
196:     exact kres_eq (virtualRel P R hP) hN hMN (Set.subset_univ _) z
197:   have hrr := tensor_restrict_apply
198:     ((virtualRel A R hA).res (fullSupport X) (pointK xA) (Set.subset_univ _))
199:     ((virtualRel B R hB).res (fullSupport Y) (pointK xB) (Set.subset_univ _))
200:     (T.rel (pointK xA) (pointK xB)) (T.rel (fullSupport X) (fullSupport Y)) _
201:     (T.rel_restrict (show (pointK xA).1 ⊆ (fullSupport X).1 from Set.subset_univ _)
202:       (show (pointK xB).1 ⊆ (fullSupport Y).1 from Set.subset_univ _)) yA yB
203:   have hzPa := hzPai.trans ((congrArg₂ (fun a b => ((T.rel (pointK xA) (pointK xB)).f 0).hom
204:         (HA.tensorIn ((virtualRel A R hA).obj (pointK xA))
205:           ((virtualRel B R hB).obj (pointK xB)) 0 0 0 (add_zero 0) (a ⊗ₜ[R] b)))
206:       hzA.symm hzB.symm).trans (hrr.trans (hresf _ productSupport_fullSupport _
207:         (productSupport_mono (Set.subset_univ _) (Set.subset_univ _)) _)))
208:   obtain ⟨b', zx', zPa', hzx1, hzPa', hclsx, hζ'⟩ := transport_rep P R hP uP _ (xA, xB) hps
209:     (productIndex IA IB) y0 pP hxM _ hNP bP zxP hzx zPa hclsM _ hzPa wP vP0 ζP hζP
210:   have hloP := locallyOrientable_ref P pA f g hc hr hdim hlo
211:   obtain ⟨O', e', he'⟩ :=
212:     ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists _ _ _ P R
213:       hP hloP
214:   obtain ⟨-, hexa⟩ := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _
215:     P R hP O' hloP uP e' he'
216:   obtain ⟨ja, hja, -⟩ := hexa
217:   have φc := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_data P R hP
218:   let v' : (pullbackOrientation g O).fiber (xA, xB) :=
219:     (pullbackFiber g O (xA, xB)).symm (k • v)
220:   have hv' : pullbackFiber g O (xA, xB) v' = k • v :=
221:     (pullbackFiber g O (xA, xB)).apply_symm_apply (k • v)
222:   let θ0 : O'.fiber (xA, xB) :=
223:     thetaX P R
224:       (pullbackOrientation g O)
225:       (ec P pA f g hc hr hdim O oe) O' e' (xA, xB)
226:       ((1 : R) ⊗ₜ[ℤ] v')
227:   have hRV : RefValue P R pA O oe f m (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • v))
228:       (productIndex IA IB) y0 hy0 wP ((k : R) • cP) := by
229:     have h := refValue_zsmul P R pA O oe f m (g (xA, xB)) _ (productIndex IA IB) y0 hy0 wP cP k hRef
230:     rw [← TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul R k cP] at h
231:     exact h
232:   have hread : ∀ (I : Finset _) (y : P.Regular I)
233:       (p : GA.Foot P.transitions ∅ I y.val (P.base (xA, xB))) (hy : y.val ∉ P.charts.bd I)
234:       (w : GA.ObsLine P.lab I R) (r : GA.interiorLine P I y R),
235:       RefValue P R pA O oe f m (g (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • v)) I y hy w r →
236:       (eqToHom (GA.chartLine_of_not_bd P I y hy R)).hom (e' I (xA, xB) y p θ0 w) = r :=
237:     fun I y p hy w r h =>
238:       refValue_read P pA f g hc hr hdim O oe he R O' e' he' m hm
239:         (xA, xB) I y p hy v' 1 ((1 : R) ⊗ₜ[ℤ] (k • v)) (by rw [hv']) w r h
240:   have hzxk : (((virtualRel P R hP).obj (pointK (xA, xB))).iCycles 0).hom (k • zx') =
241:       ((HA.vertexIncl (relDiagram P R hP (pointK (xA, xB))) (productIndex IA IB)).f 0).hom
242:         (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
243:             (pointK (xA, xB))).extendXIso (chainIndex (chainShift P)) hNP).inv.hom
244:           (((sliceChainMap P R (productIndex IA IB) (pointK (xA, xB))).f _).hom (k • b'))) := by
245:     simp only [map_zsmul, hzx1]
246:   have hζk : ((slicePair P R (productIndex IA IB) y0).iCycles _).hom (k • ζP) =
247:       ((evalChains P.lab Finset.univ _
248:           (sliceChainAct P R (productIndex IA IB) (pointK (xA, xB)))
249:           (obsCross P R uP (productIndex IA IB) wP vP0) ≫
250:         toPoint (sliceSupport P (productIndex IA IB) (pointK (xA, xB))) (y0, 0)
251:           (slice_point_mem P (productIndex IA IB) (pointK (xA, xB)) (xA, xB)
252:             (Set.mem_singleton _) y0 pP)).f _).hom (k • b') := by
253:     simp only [map_zsmul, hζ']
254:   have hck : ((slicePair P R (productIndex IA IB) y0).homologyπ _).hom (k • ζP) =
255:       crossN R uP.leibniz y0 (0 : GA.E P.lab (Finset.univ \ productIndex IA IB))
256:         (GA.regDim P (productIndex IA IB))
257:         (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) _ hn ((k : R) • cP) vP0 := by
258:     rw [map_zsmul, ← Int.cast_smul_eq_zsmul R, hcP, crossN_smul_left]
259:   have hpv : pointValue P R hP φc O' ja (xA, xB) (k • zx') = θ0 :=
260:     pointValue_of_rep P R hP φc O' uP e' ja hja (xA, xB) (productIndex IA IB) y0 pP hy0 _ hn
261:       hNP (k • b') (k • zx') hzxk wP hwP vP0 hvP0 (k • ζP) hζk ((k : R) • cP) hck θ0
262:       (hread _ _ _ _ _ _ hRV)
263:   refine ⟨k • zPa', ?_, ?_⟩
264:   · simp only [map_zsmul, hzPa']
265:   · refine rel_value_of_pointValue P R hP φc O' uP e' ja hja (xA, xB) (k • zPa') θ0 ?_ _ hread
266:     have hk : (((virtualRel P R hP).obj (pointK (xA, xB))).homologyπ 0).hom (k • zPa') =
267:         (((virtualRel P R hP).obj (pointK (xA, xB))).homologyπ 0).hom (k • zx') := by
268:       simp only [map_zsmul, hclsx]
269:     refine Eq.trans ?_ hpv
270:     unfold pointValue
271:     rw [hk]
272: 
273: end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product
274: 
275: end
276: 
