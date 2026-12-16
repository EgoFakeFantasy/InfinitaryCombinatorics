import InfinitaryCombinatorics.PCF.MovingSlotCeiling

/-!
# The full moving spectrum has at most one nonfinite return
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

theorem AboveGlobalOmega.exact_spectrum (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (q : TracePlateau k μ G E d)
    (t : AddressTable k μ D p) (hD : IsClub D) (m : CutFiber P → ℕ) (τ : Cardinal.{u}) :
    let K₀ := cutFiberIdeal P hd hu
    let A := hitHeights k μ K₀ m
    τ ∈ ReadingSet (addressValue k μ) (K₀.pushforward fun x => p x (m x)) ↔
      (∃ r ∈ A, topHeight μ r = τ) ∨
      (τ = Order.succ (omegaStep μ) ∧ ∀ n : ℕ, ∃ r ∈ A, n ≤ r.down) := by
  dsimp only
  constructor
  · intro ht
    rcases topHeight.classify h.singular.aleph0_le
        ((t.mixed hD w h hd hc m τ).1.mp ht) with hh|⟨hh,_⟩
    · exact Or.inl hh
    exact Or.inr ⟨le_antisymm (p₀.address_ceiling h hc w q t hD m ht)
      (Order.succ_le_iff.mpr hh),(t.escape hD w h hd hc m).mp ⟨τ,hh,ht⟩⟩
  rintro (⟨r,hr,rfl⟩|⟨rfl,hr⟩)
  · exact (t.mixed hD w h hd hc m _).1.mpr
      ⟨_,Ideal.excludePoint_isUltrafilterDual r,fun h' => h' hr,
        principal_tcf (topHeight μ) (fun z => finStep_regular h.singular.aleph0_le z.down) r⟩
  obtain ⟨ν,hν,hv⟩ := (t.escape hD w h hd hc m).mpr hr
  have he := le_antisymm (p₀.address_ceiling h hc w q t hD m hv)
    (Order.succ_le_iff.mpr hν)
  exact he ▸ hv

end InfinitaryCombinatorics.PCF
