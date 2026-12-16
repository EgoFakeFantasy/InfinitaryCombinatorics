import InfinitaryCombinatorics.PCF.MenuSliceLift

/-!
# Choose both schedules and the actual slices simultaneously before taking sums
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

structure SlotRealization (u₀ : SlotMenu G μ E a) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (f : Point δ → ℕ) (m : CutFiber P → ℕ) (W : ULift.{u} ℕ → Ideal (CutFiber P)) : Prop where
  source : ∀ j, a ≤ f j
  left : ∀ x, a ≤ m x
  graph : ∀ j b, j ∈ u₀.sites b → f j = u₀.row b
  schedule : ∀ x b, x.law.Eventually (u₀.sites b) → m x = u₀.row b
  ultra : ∀ s, (W s).IsUltrafilterDual
  base : ∀ s, (cutFiberIdeal P hd hu).Le (W s)
  trace : ∀ s, ((W s).fubini CutFiber.law).Eventually (u₀.sites s.down)

theorem SlotMenu.realize (z₀ : SlotMenu G μ E a) (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ f m, ∃ W : ULift.{u} ℕ → Ideal (CutFiber P), SlotRealization z₀ hd hu f m W := by
  obtain ⟨f,m,hf,hm,hg,hx⟩ := z₀.aligned w
  obtain ⟨W,hW⟩ := z₀.laws w hd hu
  exact ⟨f,m,W,hf,hm,hg,hx,fun s => (hW s).1,fun s => (hW s).2.1,fun s => (hW s).2.2⟩

noncomputable section

def slotValue (z₀ : SlotMenu G μ E a) (s : ULift.{u} ℕ) : Cardinal.{u} :=
  finStep μ (z₀.rank s.down + 1)

end

theorem slotValue.regular (z₀ : SlotMenu G μ E a) (hm : μ.IsSingular)
    (s : ULift.{u} ℕ) : (slotValue z₀ s).IsRegular :=
  finStep_regular hm.aleph0_le _

end InfinitaryCombinatorics.PCF
