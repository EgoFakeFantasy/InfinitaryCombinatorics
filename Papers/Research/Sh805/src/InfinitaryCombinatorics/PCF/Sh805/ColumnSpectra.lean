import InfinitaryCombinatorics.PCF.Sh805.ColumnFloors

/-!
# Disjointness of the two terminal spectra below the ambient cardinal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section TailImage

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem AtTail.onSupport (h : AtTail a C i ν) : OnSupport a C ν := by
  obtain ⟨V,hv,ht⟩ := h
  exact ⟨V,hv.ultra,fun hh => (hv.ultra.small_iff_not_eventually _).mp hh
    (V.eventually_mono hv.sites fun _ hi => hi.1),ht⟩

end TailImage

section RelativeFirstCut

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem OnSupport.relative_first_cut (ht : OnSupport A S τ)
    (h : CutRowData k μ G C)
    (hr : ∀ j, (A j).IsRegular) (hm : ∀ j ∈ S, k j ≤ A j) (hl : τ < μ)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    (∃ i ∈ S, A i = τ) ∨ ∃ i ∈ StrictLimitPoints S, AtTail A S i τ := by
  classical
  let B (j) := if j ∈ S then A j else horizontalRow k 0 j
  have eq (j) (hj : j ∈ S) : B j = A j := by simp [B, hj]
  have hr' (j) : (B j).IsRegular := by
    by_cases hs : j ∈ S
    · exact (eq j hs).symm ▸ hr j
    rw [show B j = horizontalRow k 0 j from by simp [B, hs]]
    exact rowArray_regular h.aleph (j,0)
  have hm' (j) : k j ≤ B j := by
    by_cases hs : j ∈ S
    · rw [eq _ hs]
      exact hm j hs
    rw [show B j = horizontalRow k 0 j from by simp [B, hs]]
    exact (base_lt_horizontalRow _ _ _).le
  have hb : OnSupport B S τ := by
    obtain ⟨V,hv,hs,hv'⟩ := ht
    exact ⟨V,hv,hs,tcf_of_eventual_eq hr hr' hv.1 (true_length_regular hr hv.1 hv')
      (V.eventually_mono ((hv.small_or_compl_small _).resolve_left hs)
        fun j hj => (eq j hj).symm) hv'⟩
  rcases hb.first_cut hl hr' hm' h.strict.monotone h.continuous he with
      ⟨i,hi,hv⟩|⟨i,hi,_,⟨U,hu,hs,hτ⟩,hmin⟩
  · exact .inl ⟨i,hi,(eq _ hi).symm.trans hv⟩
  have hE := (hu.small_or_compl_small _).resolve_left hs
  refine .inr ⟨i,hi,U,⟨hu,hE,?_⟩,tcf_of_eventual_eq hr' hr hu.1 (true_length_regular hr' hu.1 hτ)
    (U.eventually_mono hE fun _ hj => eq _ hj.1) hτ⟩
  intro j hj
  apply (hu.eventually_or_eventually_not (fun t => j < t)).resolve_right
  intro h'
  exact hmin j hj ⟨U,hu,fun hno => (hu.small_iff_not_eventually _).mp hno
    (U.eventually_mono (U.eventually_and hE h') fun _ h' => ⟨h'.1.1,le_of_not_gt h'.2⟩),hτ⟩

end RelativeFirstCut

section ColumnRelativeSpectrum

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.lower (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints E) : horizontalRow k 0 i ≤ p i :=
  w.toTracePlateau.lower h.singular h.uncountable h.large h.below h.strict
    h.continuous h.system (isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hi)) (z.active i hi) (z.reads i)

theorem TraceColumn.spectrum (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hs : S ⊆ StrictLimitPoints E) (hl : τ < μ) :
    OnSupport p S τ ↔ ∃ i ∈ S ∪ StrictLimitPoints S, p i = τ := by
  constructor
  · intro ht
    rcases ht.relative_first_cut h z.regular (fun j hj =>
      ((base_lt_horizontalRow k 0 j).trans_le (z.lower w h (hs hj))).le) hl he with
        ⟨i,hi,ht'⟩|⟨i,hi,U,u,ht'⟩
    · exact ⟨i,.inl hi,ht'⟩
    exact ⟨i,.inr hi,unique_tcf _ (z.iterate w h (u.enlarge hs)) ht'⟩
  rintro ⟨i,hi|hi,rfl⟩
  · exact subset_pcfClosure z.regular S hi
  obtain ⟨U,u⟩ := prefix_cut_exists hi
  exact AtTail.onSupport ⟨U,u,z.iterate w h (u.enlarge hs)⟩

end ColumnRelativeSpectrum

section ColumnPairSpacing

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.spacing (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints E) (hj : j ∈ StrictLimitPoints E) (hij : i < j) :
    p i < k j := by
  obtain ⟨t,ht,hit,htj⟩ := hj.2 i hij
  have u := z.active i hi
  have hu := terminal_le_of_mem h.aleph h.size h.system u.ultra (z.reads i)
    ((V₁ i).eventually_mono u.sites fun l hl =>
      w.nested t ht l hl.1 ((show l < i from hl.2).trans hit))
  obtain ⟨s,hs,hts,hsj⟩ := hj.2 t htj
  have hv := omegaStep_le (h.strict hts) (w.singular s hs)
  have hj' := h.continuous.singular h.strict
    (isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ _) hj))
    h.uncountable (h.large j)
  exact hu.trans_lt (hj'.isSuccLimit.succ_lt (hv.trans_lt (h.strict hsj)))

theorem TerminalColumnPair.cross_ne (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ D) (hj : j ∈ D) : p i ≠ q j := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  rcases lt_trichotomy i j with hc|rfl|hc
  · exact ((x.spacing z.left h (z.limits hi).1 (z.limits hj).1 hc).trans
      ((base_lt_horizontalRow k 0 j).trans_le (y.lower z.right h (z.limits hj).2))).ne
  · exact z.apart _ hi
  exact ((y.spacing z.right h (z.limits hj).2 (z.limits hi).2 hc).trans
    ((base_lt_horizontalRow k 0 i).trans_le (x.lower z.left h (z.limits hi).1))).ne'

end ColumnPairSpacing

section ColumnPairDisjoint

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.disjoint (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ)
    (ht : OnSupport p D τ) : ¬ OnSupport q D τ := by
  intro hu
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have hs : D ∪ StrictLimitPoints D ⊆ D :=
    union_subset Subset.rfl (strictLimitPoints_subset_of_dirSupClosed z.club.dirSupClosed)
  obtain ⟨i,hi,hp⟩ := (x.spectrum z.left h he (z.limits.trans inter_subset_left) hl).mp ht
  obtain ⟨j,hj,hq⟩ := (y.spectrum z.right h he (z.limits.trans inter_subset_right) hl).mp hu
  exact z.cross_ne h (hs hi) (hs hj) (hp.trans hq.symm)

end ColumnPairDisjoint

end InfinitaryCombinatorics.PCF
