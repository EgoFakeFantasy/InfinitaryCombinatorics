import InfinitaryCombinatorics.MAD.BlockExtension

/-!
# Greedy trace selection

Given an arbitrary ordered list of traces, a free ultrafilter can be chosen
so that a trace belongs to it as soon as that trace meets all the earlier
accepted finite tests infinitely. No regularity of the order type is used.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter

/-- Select traces in their original order, then extend all the selections
at once. No maximality or disjointness assumptions are needed. -/
theorem greedy_ultrafilter {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (T : ι → Set ℕ) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop ∧
      ∀ i, (∀ F ⊆ Iio i, F.Finite → (∀ j ∈ F, T j ∈ p) →
        {n ∈ T i | ∀ j ∈ F, n ∈ T j}.Infinite) → T i ∈ p := by
  classical
  let keep (i : ι) (v : ∀ j, j < i → Prop) :=
    ∀ F ⊆ Iio i, F.Finite → (∀ j ∈ F, ∀ hj : j < i, v j hj) →
      {n ∈ T i | ∀ j ∈ F, n ∈ T j}.Infinite
  let selected : ι → Prop := wellFounded_lt.fix keep
  have eq (i : ι) : selected i ↔ keep i (fun j _ => selected j) :=
    (WellFounded.fix_eq wellFounded_lt keep i).to_iff
  have h : R0.Centered (T '' {i | selected i}) := by
    intro E sub hf he
    choose g hg heq using fun t : E => sub t.property
    letI := hf.fintype
    have ne : (range g).Nonempty := by
      obtain ⟨t,ht⟩ := he
      exact ⟨_,mem_range_self ⟨t,ht⟩⟩
    obtain ⟨i,hi,hmax⟩ := (finite_range g).exists_maximalFor id _ ne
    have all : ∀ j ∈ range g, selected j := by rintro _ ⟨t,rfl⟩; exact hg t
    have small : range g \ {i} ⊆ Iio i := by
      rintro j ⟨hj,hn⟩
      exact lt_of_not_ge fun le => hn (le_antisymm (hmax hj le) le)
    have large := (eq i).mp (all i hi) _ small ((finite_range g).diff)
      (fun j hj _ => all _ hj.1)
    apply large.mono
    rintro n ⟨hn,hh⟩
    apply mem_iInter₂.mpr
    intro t ht
    let x : E := ⟨t,ht⟩
    have mem : n ∈ T (g x) := by
      by_cases he' : g x = i
      · exact he'.symm ▸ hn
      · exact hh _ ⟨mem_range_self x,he'⟩
    have et : T (g x) = t := heq x
    exact et ▸ mem
  obtain ⟨p,hp,hs⟩ := centered_free_extension h
  have accepted (i) (hi : selected i) := hs _ (mem_image_of_mem T (show i ∈ {j | selected j} from hi))
  refine ⟨p,hp,fun i h' => accepted i ((eq i).2 ?_)⟩
  exact fun F sub hf sel => h' _ sub hf fun j hj => accepted j (sel j hj (sub hj))

end InfinitaryCombinatorics.MADTheory
