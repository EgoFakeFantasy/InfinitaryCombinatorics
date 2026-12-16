import InfinitaryCombinatorics.PCF.MenuSchedules

/-!
# Select genuine ultra lifts once, before selecting a height ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem SlotMenu.laws (u : SlotMenu G μ E a) (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ W : ULift.{u} ℕ → Ideal (CutFiber P), ∀ s, (W s).IsUltrafilterDual ∧
      (cutFiberIdeal P hd hu).Le (W s) ∧
      ((W s).fubini CutFiber.law).Eventually (u.sites s.down) := by
  have test (s : ULift.{u} ℕ) :
      ∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ (cutFiberIdeal P hd hu).Le K ∧
        (K.fubini CutFiber.law).Eventually (u.sites s.down) := by
    obtain ⟨J,hJ,hl,_,he⟩ := w.trace_lift hd hu (u.part s.down) (u.live s.down)
    obtain ⟨Q,hQ,hq⟩ := exists_ultrafilterDual_ideal_extending J hJ
    have ht : (J.fubini CutFiber.law).Eventually (u.sites s.down) := by
      rw [he]
      exact ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
    exact ⟨Q,hQ,Ideal.le_trans hl hq,fubini_above hq CutFiber.law _ ht⟩
  choose W hW using test
  exact ⟨W,hW⟩

end InfinitaryCombinatorics.PCF
