import InfinitaryCombinatorics.Forcing.UltraNames
import InfinitaryCombinatorics.Forcing.GroundValues
import InfinitaryCombinatorics.Filters.UltrafilterNumber

/-! In the two-element Boolean algebra of propositions the Boolean
base predicate is equivalent to the library definition using ideals. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open SetIdeal

theorem prop_check (s : Set ℕ) : checkSubset Prop s = s.Mem := by
  funext n
  by_cases h : n ∈ s
  · exact propext ⟨fun _ => h,fun _ => by simp [checkSubset,h]⟩
  exact propext ⟨by simp [checkSubset,h],fun e => (h e).elim⟩

theorem prop_infinite {s : Set ℕ} : InfiniteName (B := Prop) s.Mem ↔ s.Infinite := by
  simpa only [prop_check] using (infinite_check (B := Prop) (s := s))

theorem prop_subset (a s : Set ℕ) : subsetValue (B := Prop) a.Mem s.Mem ↔ a ⊆ s := by
  have h := le_subsetValue (a := a.Mem) (s := s.Mem) (p := (⊤ : Prop))
  simp only [top_inf_eq] at h
  exact ⟨fun e => fun ⦃n⦄ => h.mp (fun _ => e) n,fun l => h.mpr (fun _ hx => l hx) trivial⟩

/-- View a set family as a family of two-valued subset names. -/
def propFamily (F : Set (Set ℕ)) : Set (ℕ → Prop) := {p | {n | p n} ∈ F}

theorem prop_ultra (F : Set (Set ℕ)) : UltraBase (B := Prop) (propFamily F) ↔ UltrafilterBase F := by
  have dec : (∀ s, (⨆ a ∈ propFamily F, subsetValue (B := Prop) a s ⊔ subsetValue a sᶜ) = ⊤) ↔
      ∀ s : Set ℕ, ∃ a ∈ F, a ⊆ s ∨ a ⊆ sᶜ := by
    have supOr (p q : Prop) : p ⊔ q = (p ∨ q) := rfl
    simp only [iSup_Prop_eq,supOr,Prop.top_eq_true,eq_iff_iff,iff_true,exists_prop]
    constructor
    · intro h s
      obtain ⟨a,ha,sub⟩ := h s.Mem
      exact ⟨{n | a n},ha,sub.imp (prop_subset _ s).mp (prop_subset _ sᶜ).mp⟩
    · intro h s
      obtain ⟨a,ha,sub⟩ := h {n | s n}
      exact ⟨a.Mem,ha,sub.imp (prop_subset a _).mpr (prop_subset a _).mpr⟩
  constructor
  · rintro ⟨⟨ne,inf,dir⟩,hdec⟩
    have choose := dec.mp hdec
    let D : Filter ℕ := {
      sets := {s | ∃ a ∈ F, a ⊆ s}
      univ_sets := by obtain ⟨a,ha⟩ := ne; exact ⟨{n | a n},ha,subset_univ _⟩
      sets_of_superset := by
        rintro _ _ ⟨a,ha,sub⟩ l
        exact ⟨a,ha,sub.trans l⟩
      inter_sets := by
        rintro _ _ ⟨a,ha,l⟩ ⟨b,hb,r⟩
        obtain ⟨x,hx,xa,xb⟩ := dir a.Mem ha b.Mem hb
        exact ⟨{n | x n},hx,subset_inter (fun _ h => l (xa _ h)) (fun _ h => r (xb _ h))⟩ }
    have proper : (ofFilter D).IsProper := by
      rw [← dual_neBot_iff,dual_ofFilter,Filter.neBot_iff,ne_eq,← Filter.empty_mem_iff_bot]
      rintro ⟨a,ha,l⟩
      exact (prop_infinite.mp (inf a.Mem ha)) (finite_empty.subset l)
    have ultra : (ofFilter D).IsUltrafilterDual := by
      refine ⟨proper,fun s => ?_⟩
      obtain ⟨a,ha,l|l⟩ := choose {n | s n}
      · exact Or.inr ⟨a,ha,fun _ hx h => h (l hx)⟩
      exact Or.inl ⟨a,ha,l⟩
    have single (n : ℕ) : (ofFilter D).Small (· ∈ ({n} : Set ℕ)) := by
      obtain ⟨a,ha,l|l⟩ := choose {n}
      · exact ((prop_infinite.mp (inf a.Mem ha)) ((finite_singleton n).subset l)).elim
      exact ⟨a,ha,l⟩
    refine ⟨ofFilter D,⟨proper,single⟩,ultra,?_⟩
    rw [dual_ofFilter]
    exact ⟨fun a ha => ⟨a,ha,Subset.rfl⟩,fun _ h => h⟩
  rintro ⟨J,hj,hu,mem,base⟩
  obtain ⟨a,ha,_⟩ := base _ (Filter.univ_mem (f := dual J))
  refine ⟨⟨⟨a.Mem,ha⟩,fun x hx => (prop_infinite (s := {n | x n})).mpr (hj.free _ (mem _ hx)),?_⟩,dec.mpr ?_⟩
  · intro x hx y hy
    obtain ⟨b,hb,l⟩ := base _ (Filter.inter_mem (mem {n | x n} hx) (mem {n | y n} hy))
    exact ⟨b.Mem,hb,fun _ h => (l h).1,fun _ h => (l h).2⟩
  intro s
  rcases hu.eventually_or_eventually_not s.Mem with h | h
  · obtain ⟨x,hx,l⟩ := base s h
    exact ⟨x,hx,Or.inl l⟩
  obtain ⟨x,hx,l⟩ := base sᶜ h
  exact ⟨x,hx,Or.inr l⟩

end InfinitaryCombinatorics.Forcing
