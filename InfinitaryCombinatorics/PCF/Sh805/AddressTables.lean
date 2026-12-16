import InfinitaryCombinatorics.PCF.RowCut
import InfinitaryCombinatorics.PCF.Sh805.ColumnFloors

/-!
# Simultaneous closure of a fixed address table

The table is fixed first. Closure is only asserted for its actual
addresses.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section LateCutKernel

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

structure LateCutKernel (k : Point δ → Cardinal.{u}) (E T : Set (Point δ))
    (a : ℕ) (W : Point δ → Ideal (Point δ)) : Prop where
  ultra : ∀ j, (W j).IsUltrafilterDual
  actual : ∀ j ∈ T, W j ∈ HighContact k E a j

theorem lateFront.kernel (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : T ⊆ lateFront k E) (ht : PcfProject.Stationary T) :
    ∃ S ⊆ T, PcfProject.Stationary S ∧ ∃ a W, LateCutKernel k E S a W := by
  classical
  obtain ⟨a,S,hS,hst,hf⟩ := station_constant_nat hd hu ht
    (fun j a => ∃ U, U ∈ HighContact k E a j) (fun j hj => by
      obtain ⟨U,a,hU⟩ := lateFront.mem_iff.mp (hs hj)
      exact ⟨a,U,hU⟩)
  obtain ⟨j,hj⟩ := stationary_nonempty hst
  obtain ⟨V,hV⟩ := hf j hj
  have h (i : Point δ) : ∃ U : Ideal (Point δ),
      U.IsUltrafilterDual ∧ (i ∈ S → U ∈ HighContact k E a i) := by
    by_cases hi : i ∈ S
    · obtain ⟨U,hU⟩ := hf i hi
      exact ⟨U,hU.1.ultra,fun _ => hU⟩
    exact ⟨V,hV.1.ultra,fun hh => (hi hh).elim⟩
  choose W hw hw' using h
  exact ⟨S,hS,hst,a,W,hw,hw'⟩

end LateCutKernel

section LateCutFlatten

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

theorem LateCutKernel.sum (v : LateCutKernel k E T a W) (w : CutLaw T i U) :
    CutLaw E i (U.fubini W) := by
  refine ⟨w.ultra.fubini W v.ultra,(Ideal.fubini_eventually_iff _ _ _).mpr ?_,?_⟩
  · apply U.eventually_mono w.sites
    intro j hj
    exact (W j).eventually_mono (v.actual j hj.1).1.sites
      fun z ht => ⟨ht.1,(show z < j from ht.2).trans (show j < i from hj.2)⟩
  intro l hl
  apply (Ideal.fubini_eventually_iff _ _ _).mpr
  exact U.eventually_mono (U.eventually_and w.sites (w.finalSeg _ hl))
    fun j hj => (v.actual j hj.1.1).1.finalSeg _ hj.2

theorem CutRowData.short_unbounded (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular)
    (w : CutLaw E i U) (hi : Order.cof (Iio i) = ℵ₀)
    (hn : i ∉ lateFront k E) (m : ℕ) :
    ∃ n ≥ m, ∃ r ≥ n, HasTrueCofinality (frame (horizontalRow k (n+1)) U)
      (length (finStep (k i) (r+1))) := by
  by_contra hno
  apply hn
  apply lateFront.mem_iff.mpr
  refine ⟨U,max d (m+1),w,hi,(h.full_iff q hd (le_max_left _ _)
    (Nat.zero_lt_succ m |>.trans_le (le_max_right _ _)) w).mpr ?_⟩
  intro n hle
  have hm : m < n := (le_max_right _ _).trans hle
  obtain ⟨ν,_,ht⟩ := (h.reading (n+1)).realize w.ultra
  apply (h.jump_hat_iff q hd w (Nat.zero_lt_of_lt hm) ht).mp
  by_contra! hl
  obtain ⟨r,hr,rfl⟩ := h.short_level q hd w ht hl
  exact hno ⟨n,hm.le,r,hr,ht⟩

end LateCutFlatten

section OriginalAddressTable

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

def ActualAddressTable (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (T : Set (Point δ))
    (W : Point δ → Ideal (Point δ)) (s : ℕ → Point δ → Point δ) : Prop :=
  ∀ n j, j ∈ T → ∀ γ < μ, HasTrueCofinality (frame (horizontalRow k (n+1)) (W j))
    (length γ) → finStep (k (s n j)) (n+1) = γ

theorem LateCutKernel.table (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d) :
    ∃ s, ActualAddressTable k μ T W s := by
  classical
  have aux (n : ℕ) (j : Point δ) : ∃ t : Point δ, j ∈ T → ∀ γ < μ,
      HasTrueCofinality (frame (horizontalRow k (n+1)) (W j)) (length γ) →
      finStep (k t) (n+1) = γ := by
    obtain ⟨γ,_,ht⟩ := (h.reading (n+1)).realize (v.ultra j)
    by_cases hb : j ∈ T ∧ γ < μ
    · have hn : ¬(W j).Small (· ∈ E) := fun hh =>
        ((v.ultra j).small_iff_not_eventually _).mp hh
        ((W j).eventually_mono (v.actual j hb.1).1.sites fun _ hj => hj.1)
      obtain ⟨t,he⟩ := q.rows n γ hb.2 ⟨W j,v.ultra j,hn,ht⟩
      exact ⟨t,fun _ _ _ hv => he.trans (unique_tcf _ ht hv)⟩
    refine ⟨j,fun hj ν hν hv => (hb ⟨hj,?_⟩).elim⟩
    exact (unique_tcf _ ht hv).trans_lt hν
  choose s hs using aux
  exact ⟨s,hs⟩

end OriginalAddressTable

section OriginalAddressClosure

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}

def ClosedAddresses (s : ℕ → Point δ → Point δ) (i : Point δ) : Prop :=
  ∀ n j, j < i → s n j < i

theorem closedAddresses_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (s : ℕ → Point δ → Point δ) : ∃ D, IsClub D ∧ ∀ i ∈ D, ClosedAddresses s i := by
  choose D hD hs using fun n => club_closed_below hd hu (s n)
  exact ⟨⋂ n, D n,cut_countable_club hd hu hD,
    fun i hi n => hs n i (Set.mem_iInter.mp hi n)⟩

theorem LateCutKernel.address_gap (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (t : ActualAddressTable k μ T W s)
    (hj : j ∈ T) (hn : a ≤ n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) (W j)) (length ν))
    (hb : ν < μ) :
    j < s n j ∧ omegaStep (k j) ≤ k (s n j) := by
  obtain ⟨_,_,_,_,_,hh⟩ := v.actual j hj
  obtain ⟨γ,_,hv,hg⟩ := hh n hn
  have he : γ = ν := unique_tcf _ hv ht
  have hs : omegaStep (k j) ≤ k (s n j) :=
    (finStep_strictMono_base (n+1)).le_iff_le.mp
      (hg.trans_eq (he.trans (t n j hj ν hb ht).symm))
  exact ⟨h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hs),hs⟩

end OriginalAddressClosure

end InfinitaryCombinatorics.PCF
