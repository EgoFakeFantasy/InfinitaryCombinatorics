import InfinitaryCombinatorics.PCF.CutPanelTail

/-!
# One simultaneous ultrafilter from the finite tests; no countable intersection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}
def cutPanelIdeal (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a : ℕ) (T : Set (Point δ)) (i : Point δ) (hi : ∃ l, l < i) : Ideal (Point δ) where
  Small A := ∃ b, ∃ l < i, ∀ j ∈ T, j ∈ cutPanel E H a b i → l < j → ¬ A j
  empty_small := ⟨0,hi.choose,hi.choose_spec,fun _ _ _ _ hh => hh⟩
  subset_small := by
    rintro _ _ ⟨b,l,hl,h⟩ hs
    exact ⟨b,l,hl,fun j hj hp ht hh => h j hj hp ht (hs j hh)⟩
  union_small := by
    rintro _ _ ⟨b,l,hl,h⟩ ⟨c,t,ht,h'⟩
    refine ⟨max b c,max l t,max_lt hl ht,?_⟩
    rintro j hj hp he (hA|hB)
    · exact h _ hj (cutPanel_mono (le_max_left _ _) hp) ((le_max_left _ _).trans_lt he) hA
    exact h' _ hj (cutPanel_mono (le_max_right _ _) hp) ((le_max_right _ _).trans_lt he) hB

theorem panelSites_iff :
    (∀ b, i ∈ panelSites E H a b T) ↔
      ∃ U, CutLaw E i U ∧ U.Eventually T ∧ ∀ n ≥ a, U.Eventually (H i n) := by
  refine ⟨?_,fun ⟨_,w,ht,h⟩ b => w.panel_site ht h b⟩
  intro h
  have hi := (h 0).1
  let L := cutPanelIdeal E H a T i hi
  have hl : L.IsProper := by
    rintro ⟨b,l,hl,hn⟩
    obtain ⟨j,hj,hp,he⟩ := (h b).2 l hl
    exact hn j hj hp he trivial
  obtain ⟨U,hU,hu⟩ := exists_ultrafilterDual_ideal_extending _ hl
  refine ⟨U,⟨hU,hu _ ⟨0,hi.choose,hi.choose_spec,fun _ _ hj _ hn => hn ⟨hj.1,hj.2.1⟩⟩,
    fun t ht => hu _ ⟨0,t,ht,fun _ _ _ he hn => hn he⟩⟩,
    hu _ ⟨0,hi.choose,hi.choose_spec,fun _ hj _ _ hn => hn hj⟩,?_⟩
  exact fun n hn => hu _ ⟨n,hi.choose,hi.choose_spec,fun _ _ hj _ hh => hh (hj.2.2 _ hn le_rfl)⟩

end InfinitaryCombinatorics.PCF
