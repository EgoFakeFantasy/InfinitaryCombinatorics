import InfinitaryCombinatorics.PCF.Sh805.CutFibres
import InfinitaryCombinatorics.PCF.Sh805.HatWindows
import InfinitaryCombinatorics.PCF.Sh805.PrefixReadings

/-!
# The nested trace alternative and its genuine readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section NestedTerminalTrace

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

structure NestedTrace (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (d : ℕ) : Prop extends TracePlateau k μ G E d where
  countable : ∀ i ∈ E, Order.cof (Iio i) = ℵ₀
  nested : ∀ i ∈ E, ∀ j ∈ E, j < i → (j,0) ∈ G (horizontalRow k 0 i)

theorem CutRowData.omission_front (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (q : TracePlateau k μ G E d) :
    ∃ D : Set (Point δ), IsClub D ∧
      ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → i ∉ lateFront k E →
        ∀ j ∈ E ∩ D, j < i → (j,0) ∈ G (horizontalRow k 0 i) := by
  obtain ⟨D,hD,hw⟩ := row_anchor_club hd h.uncountable h.large h.system q.stationary q.rows
  refine ⟨D,hD,fun i hi hω hn j hj hji => ?_⟩
  by_contra ho
  obtain ⟨a,ha,w⟩ := q.common_floor h hd hω ho (hw _ hi _ hj hji) hji
  obtain ⟨U,hu,hc⟩ := w.cross h
  exact hn (lateFront.mem_iff.mpr ⟨U,a,hu,hω,w.values h q ha Subset.rfl hu (hc i w)⟩)

end NestedTerminalTrace

section ColorNestedTrace

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

theorem FiniteRowClub.nested_of_color (hf : FiniteRowClub k μ)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hn : ¬ CutSelfReturn (allLateCuts k) hd hu)
    (hS : PcfProject.Stationary S) (hs : ∀ i ∈ S, Order.cof (Iio i) = ℵ₀) :
    ∃ E ⊆ S, ∃ d, NestedTrace k μ G E d := by
  classical
  let _ := point_nonempty hd
  have hn' := mt (cutSelfReturn_iff (allLateCuts.ultra (k := k)) hd hu).mpr hn
  unfold CutColorEdge at hn'
  obtain ⟨M,hl⟩ := not_forall.mp hn'
  obtain ⟨hM,hcol'⟩ := not_forall.mp hl
  let _ : Fintype M := hM
  obtain ⟨f,hc'⟩ := not_forall.mp hcol'
  obtain ⟨D,hD⟩ := not_forall.mp hc'
  obtain ⟨hD,hcol⟩ := Classical.not_imp.mp hD
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hm : #M < Order.cof (Point δ) :=
    (mk_lt_aleph0_iff.mpr inferInstance).trans (hu.trans_eq hco.symm)
  obtain ⟨l,T,hT,ht,hc⟩ := exists_stationary_eqOn_const_of_small_codomain hcf
    (Cardinal.lift_lt.mpr hm) f (stationary_inter_isClub hcf hS hD)
  obtain ⟨A,hA,d,q⟩ := hf.trace_plateau hd hu h.large h.strict h.continuous h.vertical h.system ht
  have hsA : A ⊆ S := hA.trans (hT.trans inter_subset_left)
  obtain ⟨D',hd',h'⟩ := h.omission_front hd q
  refine ⟨A ∩ D',inter_subset_left.trans hsA,d,q.restrict
    (stationary_inter_isClub hcf q.stationary hd') inter_subset_left,
    fun _ hi => hs _ (hsA hi.1),fun i hi => h' i hi.2 (hs _ (hsA hi.1)) ?_⟩
  rintro ⟨U,hU,hUA⟩
  refine hcol ⟨⟨(i,U),hU⟩,(hT (hA hi.1)).2,U.eventually_mono hUA fun j hj => ?_⟩
  exact ⟨(hT (hA hj)).2,(show f j = l from hc (hA hj)).trans (hc (hA hi.1)).symm⟩

end ColorNestedTrace

section NestedTraceMaximum

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

theorem NestedTrace.capture (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (u : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    ∀ j ∈ E, j < i → (j,0) ∈ G τ := by
  intro j hj hji
  by_contra hn
  apply u.ultra.1.not_eventually_false
  apply U.eventually_mono (U.eventually_and (U.eventually_and u.sites
    (u.finalSeg j hji)) (h.row_hat u.ultra ht))
  intro l hl
  exact hn (h.system.transitive _ _ hl.2 (w.nested l hl.1.1.1 j hj hl.1.2))

theorem NestedTrace.maximum (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (u : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    PrefixTop k E i τ :=
  u.prefix_top h.aleph h.size h.system ht (w.capture h u ht)

theorem NestedTrace.nominal (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hi : i ∈ E) (u : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    τ = horizontalRow k 0 i := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) u.strict_limit)
  exact le_antisymm (terminal_le_of_mem h.aleph h.size h.system u.ultra ht
    (U.eventually_mono u.sites fun _ hj => w.nested _ hi _ hj.1 hj.2))
    (w.toTracePlateau.lower h.singular h.uncountable h.large h.below h.strict
      h.continuous h.system hl u ht)

end NestedTraceMaximum

section NestedTraceColumn

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

structure TraceColumn (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (V : Point δ → Ideal (Point δ)) (p : Point δ → Cardinal.{u}) : Prop where
  ultra : ∀ j, (V j).IsUltrafilterDual
  reads : ∀ j, HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length (p j))
  regular : ∀ j, (p j).IsRegular
  width : ∀ j, #(Point δ) < p j
  active : ∀ j ∈ StrictLimitPoints E, CutLaw E j (V j)

theorem NestedTrace.column (w : NestedTrace k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) :
    ∃ V p, TraceColumn k E V p := by
  classical
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨l,_,hl⟩ := w.stationary _ (strictLimitPoints_isClub hco (stationary_isCofinal w.stationary))
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  have hex (j : Point δ) : ∃ U : Ideal (Point δ),
      U.IsUltrafilterDual ∧ (j ∈ StrictLimitPoints E → CutLaw E j U) := by
    by_cases hj : j ∈ StrictLimitPoints E
    · obtain ⟨U,hU⟩ := prefix_cut_exists hj
      exact ⟨U,hU.ultra,fun _ => hU⟩
    exact ⟨W,hW.ultra,fun hj' => (hj hj').elim⟩
  choose V hv ha using hex
  choose p hp ht using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h.aleph (t,0)) (hv j)
  refine ⟨V,p,hv,ht,hp,?_,ha⟩
  intro j
  have hu := terminal_tcf_possible h.aleph h.size (hv j) (ht j)
  obtain ⟨⟨t,n⟩,hl⟩ := hu.lower (rowArray_regular h.aleph)
  exact ((h.size t).trans (base_lt_horizontalRow k n t)).trans_le hl

end NestedTraceColumn

section NestedTraceReadings

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.read (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C) (u : CutLaw E i U) :
    HasTrueCofinality (frame (horizontalRow k 0) U) (length (p i)) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular h.aleph (j,0)) u.ultra
  have he : τ = p i := (w.maximum h u ht).unique
    (w.maximum h (z.active i u.strict_limit) (z.reads i))
  exact he ▸ ht

theorem TraceColumn.own (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ E) (hl : i ∈ StrictLimitPoints E) :
    p i = horizontalRow k 0 i :=
  w.nominal h hi (z.active i hl) (z.reads i)

theorem TraceColumn.join (z : TraceColumn k E V₁ p)
    (u : CutLaw (StrictLimitPoints E) i U) : CutLaw E i (U.fubini V₁) := by
  refine ⟨u.ultra.fubini V₁ z.ultra,(Ideal.fubini_eventually_iff _ _ _).mpr ?_,?_⟩
  · apply U.eventually_mono u.sites
    intro j hj
    exact (V₁ j).eventually_mono (z.active j hj.1).sites
      fun l ht => ⟨ht.1,(show l < j from ht.2).trans (show j < i from hj.2)⟩
  intro l hl
  apply (Ideal.fubini_eventually_iff _ _ _).mpr
  exact U.eventually_mono (U.eventually_and u.sites (u.finalSeg _ hl))
    fun j hj => (z.active j hj.1.1).finalSeg _ hj.2

end NestedTraceReadings

end InfinitaryCombinatorics.PCF
