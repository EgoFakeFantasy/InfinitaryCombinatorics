import Formalizations.CHBracket.CollapseOrder
import Formalizations.CHBracket.DenseLink

/-!
# Equivalence of the final quotient with the partial function forcing

Arbitrary names for countable partial maps are allowed. A refinement
reads the domain and all its values, then attaches the resulting
payments. The equivalence fixes the complete algebra at the
intermediate cut.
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

variable (h : NextCut i t)

theorem attach_back (a : Half D i t) (w : Payment (D := D) i) (x : A Λ) :
    (segment D h.lt).back (erase_le_attach h.lt a w) x = x := by
  rw [back_eq]
  exact a.val.chart.inj (apply_pull _ x)

variable [WellFoundedLT Λ] [OrderBot Λ]

theorem collapse_dense (r : CollapseStep (Half D i t) OmegaOne (D i)) :
    ∃ p : Plan D t, collapseName h.lt p ≤ r := by
  let G := segment D h.lt
  obtain ⟨q,l,S,small,none⟩ := G.ground_domain r
  obtain ⟨u,k,F,read⟩ := G.ground_values r small q
  let w : Payment (D := D) i :=
    ⟨S,small,F,fun ν x y e => (read ν).2.1 _ _ (fun j hj => e _ (h.last _ hj)),
      fun ν => (read ν).1⟩
  let p := attach h.lt u w
  have pu : erase i p ≤ u := erase_le_attach h.lt u w
  refine ⟨p,pu.trans (k.trans l),fun ν d => ?_⟩
  change cone (erase i p) ⊓ r.value ν d ≤ quotePay h.lt p ν d
  by_cases inside : ν ∈ S
  · apply G.avoid_or
    intro x
    by_cases e : F ν x = d
    · refine .inl ((read_quote h.lt le_rfl x ν d).mpr ⟨.inr ⟨ν,inside,rfl⟩,?_⟩)
      rw [Segment.back_id]
      exact (attach_pay h.lt u w inside x).trans e
    right
    have m : F ν (G.back pu x) ≠ d := by
      rw [show G.back pu x = x from attach_back h u w x]
      exact e
    exact ((read ν).2.2 inside _ d m).down (l := pu)
  exact (inf_le_inf_right _ (cone_mono (pu.trans k))).trans ((none _ inside d).le.trans bot_le)

theorem collapse_link : DenseLink (collapseName (D := D) h.lt) where
  mono := collapse_mono _
  dense := collapse_dense h
  reflects e := cone_mono (collapse_le _ e)

def collapseIso :
    Completion (CollapseStep (Half D i t) OmegaOne (D i)) ≃o Completion (Plan D t) :=
  (collapse_link (D := D) h).iso

theorem collapse_cones (p : Plan D t) :
    collapseIso h (cone (collapseName h.lt p)) = cone p := (collapse_link h).iso_cone _

theorem collapse_commutes (b : Completion (Half D i t)) :
    collapseIso h (CollapseStep.projection.embed b) = (erase_proj h.lt).embed b := by
  apply completion_ext
  intro p
  change cone p ≤ (collapse_link h).projection.embed _ ↔ _
  rw [IsProjection.cone_embed,IsProjection.cone_embed,IsProjection.cone_embed]
  rfl

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
