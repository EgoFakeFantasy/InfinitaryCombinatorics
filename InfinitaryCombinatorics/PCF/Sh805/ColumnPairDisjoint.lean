import InfinitaryCombinatorics.PCF.Sh805.AddressReversal
import InfinitaryCombinatorics.PCF.Sh805.MenuGaps
import InfinitaryCombinatorics.PCF.Sh805.ScheduleSupply

/-!
# A genuine later-address reversal in one positive row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

theorem DelayedReading.smaller {r : ℕ} (h : DelayedReading k W s i U n r ν) :
    finStep (k i) (r+1) < ν :=
  (finStep_lt_omegaStep _ _).trans ((lt_finStep_succ _ n).trans_le h.large)

theorem DelayedReading.larger_factors {r : ℕ} (h : DelayedReading k W s i U n r ν) :
    U.Eventually fun j => finStep (k j) (n+1) < k (s n j) :=
  U.eventually_mono h.addresses fun _ hj => (finStep_lt_omegaStep _ _).trans_le hj.2.2.1

end InfinitaryCombinatorics.PCF

/-!
# Rereading a prefix column on any common accumulation set leaves its cut value unchanged
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.bounded (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hS : S ⊆ StrictLimitPoints E) (hl : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame p (cutWindow (S ∩ Iio i) i hl.1)) (length (p i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions z.regular z.width (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact z.iterate w h ((cutWindow.law hZ hz Subset.rfl).1.enlarge hS)

theorem TraceColumn.actual_bounded (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hS : S ⊆ E) (hl : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame (horizontalRow k 0) (cutWindow (S ∩ Iio i) i hl.1))
      (length (p i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => rowArray_regular h.aleph (j,0))
    (fun j => (h.size j).trans (base_lt_horizontalRow k 0 j)) (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact z.read w h ((cutWindow.law hZ hz Subset.rfl).1.enlarge hS)

end InfinitaryCombinatorics.PCF

/-!
# The first original address after an entire omega block, without replacing the receiver
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem firstBlockExit_exists
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hi : omegaStep (k i) < μ) :
    ∃ j, FirstBlockExit k i j := by
  let S := {t | omegaStep (k i) ≤ k t}
  obtain ⟨t,ht⟩ := he _ hi
  have hn : S.Nonempty := ⟨t,ht.le⟩
  exact ⟨wellFounded_lt.min S hn,wellFounded_lt.min_mem S hn,
    fun _ hl => wellFounded_lt.min_le (show _ ∈ S from hl)⟩

end InfinitaryCombinatorics.PCF

/-!
# All countable common cuts retain an ordinary-width representation on the original trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.exit_pp (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ lateFront k E) (he : FirstBlockExit k i j) :
    horizontalRow k 0 j ≤ pseudopower (k i) := by
  obtain ⟨U,a,u,hω,_⟩ := lateFront.mem_iff.mp hi
  exact (z.exit_floor w h hi he).trans (z.certificate w h u.strict_limit hω).2.2.1

end InfinitaryCombinatorics.PCF

/-!
# True readings of both original and iterated columns on a fixed cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.reverse (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ T ∩ D) (u : CutLaw (E ∩ D) i U) :
    U.Eventually (fun j => p j = horizontalRow k 0 j ∧ omegaStep (omegaStep (k j)) < q j) ∧
      q i = horizontalRow k 0 i ∧ omegaStep (omegaStep (k i)) < p i ∧
      HasTrueCofinality (frame (horizontalRow k 0) U) (length (p i)) ∧
      HasTrueCofinality (frame p U) (length (p i)) ∧
      HasTrueCofinality (frame q U) (length (q i)) := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have he := z.exact h hi
  refine ⟨U.eventually_mono u.sites (fun _ hj => ?_),he.1,he.2.1,
    x.read z.left h (u.enlarge inter_subset_left),x.iterate z.left h
    (u.enlarge (fun _ hj => (z.limits hj.2).1)),
    y.iterate z.right h (u.enlarge (fun _ hj => (z.limits hj.2).2))⟩
  have he' := z.swap.exact h hj.1
  exact ⟨he'.1,he'.2.1⟩

end InfinitaryCombinatorics.PCF

/-!
# The reversal holds modulo bounded on every later chosen cofinal subfamily
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem TerminalColumnPair.bounded (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ T ∩ D)
    (hs : S ⊆ E ∩ D) (hl : i ∈ StrictLimitPoints S) :
    (∀ j ∈ S, p j = horizontalRow k 0 j ∧ omegaStep (omegaStep (k j)) < q j) ∧
      q i = horizontalRow k 0 i ∧ omegaStep (omegaStep (k i)) < p i ∧
      HasTrueCofinality (frame (horizontalRow k 0) (cutWindow (S ∩ Iio i) i hl.1)) (length (p i)) ∧
      HasTrueCofinality (frame p (cutWindow (S ∩ Iio i) i hl.1)) (length (p i)) ∧
      HasTrueCofinality (frame q (cutWindow (S ∩ Iio i) i hl.1)) (length (q i)) := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have he := z.exact h hi
  refine ⟨fun _ hj => ?_,he.1,he.2.1,
    x.actual_bounded z.left h (hs.trans inter_subset_left) hl,
    x.bounded z.left h (fun _ hj => (z.limits (hs hj).2).1) hl,
    y.bounded z.right h (fun _ hj => (z.limits (hs hj).2).2) hl⟩
  have he' := z.swap.exact h (hs hj)
  exact ⟨he'.1,he'.2.1⟩

theorem TerminalColumnPair.many (z : TerminalColumnPair k μ G E T D d b p q)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hs : PcfProject.Stationary S) :
    PcfProject.Stationary ((T ∩ D) ∩ StrictLimitPoints S) := by
  letI := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  exact stationary_inter_isClub hco (stationary_inter_isClub hco z.right.stationary z.club)
    (strictLimitPoints_isClub hco (stationary_isCofinal hs))

end InfinitaryCombinatorics.PCF

/-!
# A whole mixed prefix is bounded by every later terminal of its own chain
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.below (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hi : i ∈ StrictLimitPoints E) : p i < μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨s,his⟩ := exists_gt i
  obtain ⟨t,ht,hst⟩ := stationary_isCofinal w.stationary s
  have u := z.active i hi
  have ha := terminal_le_of_mem h.aleph h.size h.system u.ultra (z.reads i)
    ((V₁ i).eventually_mono u.sites fun j hj =>
      w.nested t ht j hj.1 ((show j < i from hj.2).trans (his.trans_le hst)))
  exact ha.trans_lt (w.toTracePlateau.small_entry h hd (t,0))

end InfinitaryCombinatorics.PCF

/-!
# Moving from a true fixed-row support to the actual terminal-and-late-height menu
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem CutRowData.menu_terminal (h : CutRowData k μ G C)
    (ht : OnSupport (horizontalRow k 0) S τ) (a : ℕ) :
    OnSupport (rowArray k) (columnMenu S a) τ := by
  obtain ⟨U,hu,hs,ht'⟩ := ht
  exact terminal_tcf_support h.aleph h.size hu ht'
    (U.eventually_mono ((hu.small_or_compl_small _).resolve_left hs)
      (fun _ hj => ⟨hj,Or.inl rfl⟩))

end InfinitaryCombinatorics.PCF

/-!
# Every on-carrier reading below the summit enters a later hat of its own side
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem MissesColumn.pure_disjoint (v : MissesColumn k G S T a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : NestedTrace k μ G E d) (r : NestedTrace k μ G T b) (hs : S ⊆ E)
    (hn : a ≤ n) (hl : τ < μ) (ht : OnSupport (horizontalRow k (n+1)) S τ) :
    ¬ OnSupport (rowArray k) (columnMenu T b) τ := by
  obtain ⟨i,hi⟩ := w.rows n τ hl (ht.mono hs)
  exact v.carrier_disjoint h hd he r (h.menu_row hn ht) ⟨(i,n+1),hi⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact spectrum below the top: the column on the trace and its accumulation points
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.actual_spectrum (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hs : S ⊆ E ∩ StrictLimitPoints E) :
    OnSupport (horizontalRow k 0) S τ ↔ OnSupport p S τ := by
  have hr (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular h.aleph (j,0)
  have eq (U : Ideal (Point δ)) (hU : U.IsUltrafilterDual) (hS : ¬ U.Small (· ∈ S)) :
      U.Eventually (fun j => p j = horizontalRow k 0 j) :=
    U.eventually_mono ((hU.small_or_compl_small _).resolve_left hS)
      (fun _ hj => z.own w h (hs hj).1 (hs hj).2)
  constructor
  · rintro ⟨V,hV,hS,hv⟩
    exact ⟨V,hV,hS,tcf_of_eventual_eq hr z.regular hV.1 (true_length_regular hr hV.1 hv)
      (V.eventually_mono (eq V hV hS) fun _ h' => h'.symm) hv⟩
  rintro ⟨V,hV,hS,hv⟩
  exact ⟨V,hV,hS,tcf_of_eventual_eq z.regular hr hV.1 (true_length_regular z.regular hV.1 hv)
    (eq V hV hS) hv⟩

end InfinitaryCombinatorics.PCF

/-!
# Disjoint entire sub-summit spectra, including completed values outside the original carrier
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.actual_disjoint (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ i, ξ < k i) (hl : τ < μ)
    (ht : OnSupport (horizontalRow k 0) (E ∩ D) τ) :
    ¬ OnSupport (horizontalRow k 0) (T ∩ D) τ := by
  intro hu
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  exact z.disjoint h he hl
    (((x.actual_spectrum (S := E ∩ D) z.left h (fun _ hj => ⟨hj.1,(z.limits hj.2).1⟩)).mp ht).mono
      inter_subset_right)
    (((y.actual_spectrum (S := T ∩ D) z.right h (fun _ hj => ⟨hj.1,(z.limits hj.2).2⟩)).mp hu).mono
      inter_subset_right)

end InfinitaryCombinatorics.PCF
