import Formalizations.CHBracket.SacksExtension
import Formalizations.CHBracket.SacksOrder
import Formalizations.CHBracket.DenseLink

/-!
# Equivalence with the Sacks step

The splitting construction gives density among all perfect-tree
names. The resulting Boolean isomorphism fixes the algebra from
before the Sacks real.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

open Trees
variable [WellFoundedLT Λ] [OrderBot Λ] (h : NextCut i t)

include h in
theorem sacks_dense (r : Step (Plan D (↑i : WithTop Λ))) :
    ∃ p : Half D i t, sacksName p ≤ r := by
  obtain ⟨q,⟨R⟩⟩ := read_splits (through D i) r
  exact ⟨extend q R.fibre h.lt,(extend_name q R.fibre h.lt).le.trans
    (Fibre.realizes (through D i) R)⟩

include h in
theorem sacks_link : DenseLink (sacksName (D := D) (i := i) (t := t)) where
  mono := sacks_mono
  dense := sacks_dense h
  reflects := sacks_reflects h

def sacksIso : Completion (Step (Plan D (↑i : WithTop Λ))) ≃o Completion (Half D i t) :=
  (sacks_link (D := D) h).iso

theorem sacks_cones (a : Half D i t) :
    sacksIso h (cone (sacksName a)) = cone a := (sacks_link h).iso_cone _

include h in
theorem before_proj : IsProjection (fun p : Half D i t => p.val.cut i) :=
  Step.projection.comp (sacks_link h).projection

theorem sacks_commutes (u : Completion (Plan D (↑i : WithTop Λ))) :
    sacksIso h (Step.projection.embed u) = (before_proj h).embed u := by
  apply completion_ext
  intro p
  change cone p ≤ (sacks_link h).projection.embed _ ↔ _
  rw [IsProjection.cone_embed,IsProjection.cone_embed,IsProjection.cone_embed]
  rfl

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
