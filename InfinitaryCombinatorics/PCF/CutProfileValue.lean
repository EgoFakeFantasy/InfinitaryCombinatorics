import InfinitaryCombinatorics.PCF.CutLengthFloor

/-!
# Canonical cofinality profiles off the singular exceptional set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

noncomputable section

/-- Only points with finite endpoint cofinality receive a default. -/
def cutValue (g : X → Ordinal.{u}) (x : X) : Ordinal.{u} :=
  if ℵ₀ ≤ (g x).cof then g x else (ℵ₀ : Cardinal.{u}).ord

def endpointCofs (g : X → Ordinal.{u}) (x : X) : Cardinal.{u} :=
  (cutValue g x).cof

end

theorem endpointCofs_actual {x : X} (hx : ℵ₀ ≤ (g x).cof) :
    endpointCofs g x = (g x).cof := by
  rw [endpointCofs,cutValue,if_pos hx]

theorem endpointCofs_regular (g : X → Ordinal.{u}) (x : X) :
    (endpointCofs g x).IsRegular := by
  refine ⟨?_,(Ordinal.cof_ord_cof _).ge⟩
  rw [endpointCofs,cutValue]
  split
  · assumption
  · exact isRegular_aleph0.cof_ord.ge

theorem sectionOrd_cof (z : Section a) (i : I) :
    (sectionOrd z i).cof = Order.cof (Iio (z i)) := by
  rw [Order.cof_Iio]
  rfl

end InfinitaryCombinatorics.PCF
