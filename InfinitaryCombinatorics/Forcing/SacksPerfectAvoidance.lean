import InfinitaryCombinatorics.Forcing.SacksCantorGuard

/-!
# Uniform avoidance on a compact Cantor image

Pointwise bounded visits need not themselves be uniformly bounded on
a compact set. In addition to excluding the infinite-visit set, remove
the boundaries of every open tail event *before* using compactness.
-/

namespace InfinitaryCombinatorics.Forcing.Sacks

open Set SetIdeal Cardinal Invariants Invariants.Cichon TopologicalSpace

def tailVisits (W : Set (List Bool)) (m : ℕ) := {x : Space | ∃ n ≥ m, PiNat.res x n ∈ W}

theorem tailVisits_open (W : Set (List Bool)) (m : ℕ) : IsOpen (tailVisits W m) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨n,l,h⟩
  refine Filter.mem_of_superset
    ((PiNat.isOpen_cylinder _ x n).mem_nhds (PiNat.self_mem_cylinder x n)) ?_
  intro y hy
  rw [PiNat.cylinder_eq_res] at hy
  exact ⟨n,l,(show PiNat.res y n = PiNat.res x n from hy).symm ▸ h⟩

theorem trace_bad_small {W : Set (List Bool)} (small : trace.Small (· ∈ W)) :
    IsMeagre (⋂ m, closure (tailVisits W m)) := by
  letI : Countable (visits W) := (trace_small.mp small).to_subtype
  have meagre : IsMeagre (visits W) := by
    apply IsMeagre.mono _ (isMeagre_iUnion fun u : visits W =>
      show IsMeagre ({u.val} : Set Space) from category_admissible.2 u.val)
    exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,rfl⟩
  let D := fun m => tailVisits W m ∪ (closure (tailVisits W m))ᶜ
  have bd (m) : IsMeagre (D m)ᶜ := by
    have op : IsOpen (D m) := (tailVisits_open _ _).union isClosed_closure.isOpen_compl
    have de : Dense (D m) := by
      intro x
      by_cases h : x ∈ closure (tailVisits W m)
      · exact closure_mono subset_union_left h
      exact subset_closure (.inr h)
    apply IsNowhereDense.isMeagre
    exact (isClosed_isNowhereDense_iff_compl.mpr (by rw [compl_compl]; exact ⟨op,de⟩)).2
  apply IsMeagre.mono _ (meagre.union (isMeagre_iUnion bd))
  intro x hx
  apply or_iff_not_imp_right.mpr
  intro h m
  have hD : x ∈ D m := by_contra fun e => h (mem_iUnion.mpr ⟨m,e⟩)
  exact hD.resolve_right fun g => g (mem_iInter.mp hx m)

theorem uniform_tail {K : Set Space} (compact : IsCompact K) (W : Set (List Bool))
    (avoid : ∀ x ∈ K, x ∉ ⋂ m, closure (tailVisits W m)) :
    ∃ N : ℕ, ∀ x ∈ K, ∀ n ≥ N, PiNat.res x n ∉ W := by
  let U := fun m => (closure (tailVisits W m))ᶜ
  have cover : K ⊆ ⋃ m, U m := by
    intro x hx
    by_contra bad
    exact avoid x hx (mem_iInter.mpr fun m => by_contra fun h => bad (mem_iUnion.mpr ⟨m,h⟩))
  obtain ⟨F,hF⟩ := compact.elim_finite_subcover U (fun _ => isClosed_closure.isOpen_compl) cover
  obtain ⟨N,hN⟩ := F.finite_toSet.bddAbove
  refine ⟨N,fun x hx n l m => ?_⟩
  obtain ⟨b,f,hb⟩ := mem_iUnion₂.mp (hF hx)
  exact hb (subset_closure (show x ∈ tailVisits W b from ⟨n,(hN f).trans l,m⟩))

/-- A single continuous injection and a possibly different cutoff
for each old set. No regularity of the continuum is required. -/
theorem perfect_tail_avoidance {ι : Type} [Nonempty ι] (W : ι → Set (List Bool))
    (small : ∀ i, trace.Small (· ∈ W i)) (size : #ι < covering category) :
    ∃ g : Space → Space, Function.Injective g ∧ Continuous g ∧
      ∀ i, ∃ N : ℕ, ∀ x : Space, ∀ n ≥ N, PiNat.res (g x) n ∉ W i := by
  obtain ⟨y,inj,out⟩ := cube_outside (fun i => ⋂ m, closure (tailVisits (W i) m))
    (fun i => trace_bad_small (small i)) size
  refine ⟨cube y,inj,cube_continuous y,fun i => ?_⟩
  obtain ⟨N,h⟩ := uniform_tail (isCompact_range (cube_continuous y)) (W i) (by
    rintro _ ⟨x,rfl⟩
    exact out i x)
  exact ⟨N,fun x => h _ (mem_range_self x)⟩

end InfinitaryCombinatorics.Forcing.Sacks
