import InfinitaryCombinatorics.PCF.Sh805.NestedColumns

/-!
# The two incompatible columns produced in the residual case

Each column retains its own source and all its actual prefix laws.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section NestedTraceIterate

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.iterate (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (u : CutLaw (StrictLimitPoints E) i U) :
    HasTrueCofinality (frame p U) (length (p i)) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed z.regular u.ultra
  have hf := fubini_tcf (a := horizontalRow k 0)
    (fun j => rowArray_regular h.aleph (j,0))
    (fun j => (h.size j).trans (base_lt_horizontalRow k 0 j))
    V₁ z.ultra z.reads u.ultra ht
  have he := unique_tcf _ hf (z.read w h (z.join u))
  exact he ▸ ht

end NestedTraceIterate

section NestedTraceSeparation

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.equal_at (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (y : TraceColumn k T V₂ q) (r : NestedTrace k μ G T b)
    (hi : i ∈ StrictLimitPoints
      {j ∈ StrictLimitPoints E ∩ StrictLimitPoints T | p j = q j}) : p i = q i := by
  obtain ⟨U,u⟩ := prefix_cut_exists hi
  have he := z.iterate w h (u.enlarge (fun _ hj => hj.1.1))
  have ht := y.iterate r h (u.enlarge (fun _ hj => hj.1.2))
  have eq := tcf_of_eventual_eq z.regular y.regular u.ultra.1 (z.regular i)
    (U.eventually_mono u.sites fun _ hj => hj.1.2) he
  exact unique_tcf _ eq ht

theorem TraceColumn.high (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ lateFront k E) : omegaStep (omegaStep (k i)) < p i := by
  obtain ⟨U,a,u,_,τ,ht,hh,_⟩ := lateFront.mem_iff.mp hi
  exact hh.trans_eq (unique_tcf _ ht (z.read w h u))

theorem TraceColumn.separated (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (y : TraceColumn k T V₂ q) (r : NestedTrace k μ G T b)
    (hd : δ.IsRegular) (ht : T ⊆ lateFront k E) :
    ∃ l, ∀ i ≥ l, i ∈ StrictLimitPoints E → i ∈ StrictLimitPoints T → p i ≠ q i := by
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  by_contra! hn
  have hcf : IsCofinal {j ∈ StrictLimitPoints E ∩ StrictLimitPoints T | p j = q j} := by
    intro l
    obtain ⟨i,hi,he,ht',h'⟩ := hn l
    exact ⟨i,⟨⟨he,ht'⟩,h'⟩,hi⟩
  obtain ⟨i,hi,hl⟩ := r.stationary _ (strictLimitPoints_isClub hco hcf)
  have hT : i ∈ StrictLimitPoints T := by
    refine ⟨hl.1,fun l hli => ?_⟩
    obtain ⟨j,hj,h1,h2⟩ := hl.2 _ hli
    obtain ⟨s,hs,h3,h4⟩ := hj.1.2.2 _ h1
    exact ⟨s,hs,h3,h4.trans h2⟩
  have e := (z.equal_at w h y r hl).trans (y.own r h hi hT)
  have hle : p i ≤ omegaStep (omegaStep (k i)) :=
    e.trans_le (Order.succ_le_of_lt (lt_omegaStep _))
  exact (z.high w h (ht hi)).not_ge hle

end NestedTraceSeparation

section NestedTraceCrossing

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.off_front (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) :
    ∃ D : Set (Point δ), IsClub D ∧
      ∀ i ∈ D, Order.cof (Iio i) = ℵ₀ → p i ≠ horizontalRow k 0 i →
        i ∈ lateFront k E := by
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨D,hD,ho⟩ := h.omission_front hd w.toTracePlateau
  have hF := strictLimitPoints_isClub hco
    (stationary_isCofinal (stationary_inter_isClub hco w.stationary hD))
  refine ⟨_,hD.inter hco hF,fun i hi hω hne => ?_⟩
  by_contra hn
  obtain ⟨U,u⟩ := prefix_cut_exists hi.2
  have he : CutLaw E i U := u.enlarge inter_subset_left
  have ht := z.read w h he
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) he.strict_limit)
  exact hne (le_antisymm (terminal_le_of_mem h.aleph h.size h.system he.ultra ht
    (U.eventually_mono u.sites fun _ hj => ho i hi.1 hω hn _ hj.1 hj.2))
    (w.toTracePlateau.lower h.singular h.uncountable h.large h.below h.strict
      h.continuous h.system hl he ht))

end NestedTraceCrossing

section TerminalColumnPair

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

structure TerminalColumnPair (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E T D : Set (Point δ)) (d b : ℕ)
    (p q : Point δ → Cardinal.{u}) : Prop where
  left : NestedTrace k μ G E d
  right : NestedTrace k μ G T b
  left_read : ∃ V, TraceColumn k E V p
  right_read : ∃ V, TraceColumn k T V q
  club : IsClub D
  limits : D ⊆ StrictLimitPoints E ∩ StrictLimitPoints T
  apart : ∀ i ∈ D, p i ≠ q i
  forward : T ∩ D ⊆ lateFront k E
  backward : E ∩ D ⊆ lateFront k T

theorem NestedTrace.pair (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (ht : T ⊆ lateFront k E) :
    ∃ D p q, TerminalColumnPair k μ G E T D d b p q := by
  let _ := point_nonempty hd
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  obtain ⟨V,p,z⟩ := w.column h hd
  obtain ⟨W,q,y⟩ := r.column h hd
  obtain ⟨l,hl⟩ := z.separated w h y r hd ht
  obtain ⟨F,hF,hf⟩ := y.off_front r h hd
  have ha := strictLimitPoints_isClub hco (stationary_isCofinal w.stationary)
  have hb := strictLimitPoints_isClub hco (stationary_isCofinal r.stationary)
  have hD := (ha.inter hco hb).inter hco ((PcfProject.isClub_Ici l).inter hco hF)
  refine ⟨_,p,q,w,r,⟨V,z⟩,⟨W,y⟩,hD,inter_subset_left,
    fun _ hi => hl _ hi.2.1 hi.1.1 hi.1.2,fun _ hi => ht hi.1,?_⟩
  intro i hi
  apply hf _ hi.2.2.2 (w.countable _ hi.1)
  exact fun e => hl i hi.2.2.1 hi.2.1.1 hi.2.1.2
    ((z.own w h hi.1 hi.2.1.1).trans e.symm)

end TerminalColumnPair

section ColumnPairAlternative

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem FiniteRowClub.front_any (hf : FiniteRowClub k μ)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    PcfProject.Stationary (lateFront k S) := by
  obtain ⟨_,_,_,_,_,hE,_,_,_,z⟩ := hf.reservoir h.singular hd h.uncountable h.large
    h.below h.strict h.continuous he h.vertical hbad hS
  exact stationary_mono (lateFront.mono hE) z.late

theorem lateFront.countable (hi : i ∈ lateFront k S) : Order.cof (Iio i) = ℵ₀ := by
  obtain ⟨_,_,_,hω,_⟩ := lateFront.mem_iff.mp hi
  exact hω

theorem FiniteRowClub.pair_inside (hf : FiniteRowClub k μ)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hbad : ¬ OmegaOneClub k μ)
    (hn : ¬ CutSelfReturn (allLateCuts k) hd hu)
    (hS : PcfProject.Stationary S) (hs : ∀ i ∈ S, Order.cof (Iio i) = ℵ₀) :
    ∃ E ⊆ S, ∃ T D d b p q, T ⊆ lateFront k E ∧ TerminalColumnPair k μ G E T D d b p q := by
  obtain ⟨E,hE,d,w⟩ := hf.nested_of_color h hd hu hn hS hs
  obtain ⟨T,hT,b,r⟩ := hf.nested_of_color h hd hu hn
    (hf.front_any h hd he hbad w.stationary) (fun _ hi => lateFront.countable hi)
  obtain ⟨D,p,q,z⟩ := w.pair r h hd hT
  exact ⟨E,hE,T,D,d,b,p,q,hT,z⟩

theorem FiniteRowClub.pair_alternatives (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) :
    CutSelfReturn (allLateCuts k) hd hu ∨
      ∃ C G E T D d b p q, CutRowData k μ G C ∧ TerminalColumnPair k μ G E T D d b p q := by
  classical
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let _ := point_nonempty hd
  obtain ⟨C,_,G,_,_,_,h,_,_,z⟩ := hf.reservoir hm hd hu hk hb hg hc he hw hbad
    (univ_stationary (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu))
  obtain ⟨E,_,T,D,d,b,p,q,_,v⟩ := hf.pair_inside h hd hu he hbad hn z.late
    (fun _ hi => lateFront.countable hi)
  exact ⟨C,G,E,T,D,d,b,p,q,h,v⟩

end ColumnPairAlternative

end InfinitaryCombinatorics.PCF
