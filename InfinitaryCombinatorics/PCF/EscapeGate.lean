import InfinitaryCombinatorics.PCF.WidthReadout

/-!
# Ownerwise tail gates on inner laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {Z : Set X}

/-- On each fibre intersect the available tests with the height cap
and the filter of height tails. Improper fibres are allowed here. -/
def escapeGate (L : Ideal X) (g : X → ℕ) (Z : Set X) : Ideal X where
  Small A := ∃ m, L.Eventually fun x => m < g x → x ∈ Z → ¬ A x
  empty_small := ⟨0,L.eventually_of_forall fun _ _ _ h => h⟩
  subset_small := by
    intro A B h h'
    obtain ⟨m,hm⟩ := h
    exact ⟨m,L.eventually_mono hm fun x hx ha hb hc => hx ha hb (h' x hc)⟩
  union_small := by
    intro A B ha hb
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    exact ⟨max m n,L.eventually_mono (L.eventually_and hm hn) fun _ h hx hz h' =>
      h'.elim (h.1 ((le_max_left _ _).trans_lt hx) hz)
        (h.2 ((le_max_right _ _).trans_lt hx) hz)⟩

theorem escapeGate_le (L : Ideal X) (g : X → ℕ) (Z : Set X) :
    L.Le (escapeGate L g Z) := by
  intro A ha
  exact ⟨0,L.subset_small ha fun _ h => not_not.mp fun hn => h fun _ _ => hn⟩

theorem escapeGate_in (L : Ideal X) (g : X → ℕ) (Z : Set X) :
    (escapeGate L g Z).Eventually Z :=
  ⟨0,L.eventually_of_forall fun _ _ hz hn => hn hz⟩

theorem escapeGate_diverges (L : Ideal X) (g : X → ℕ) (Z : Set X) :
    HeightDiverges (escapeGate L g Z) g :=
  fun n => ⟨n,L.eventually_of_forall fun _ h _ hn => hn h⟩

end InfinitaryCombinatorics.PCF
