import InfinitaryCombinatorics.Constructible.InnerCardinals

/-! # The universal square sentence in L, with native quantifiers

The parameter comparisons concern constructible injections, and the
whole sequence of clubs has one constructible graph. There is no
agreement assumption between the two successor operations. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

open YesMetaZFC.Model.SmallGraph

namespace Universe
variable {θ α β : Ordinal.{u}} {κ : Cardinal.{u}}

/-- The actual length θ is an ordinal of the ambient universe. -/
def SquareInL (α θ : Ordinal.{u}) : Prop :=
  ∃ C : θ.ToType → Set θ.ToType, L_d (M := V) (sequence C) ∧ ShortClubs α C

theorem relativized_iff (s : Sentence) :
    V.{u}.SatisfiesSentence (Thinning.inL s) ↔ L.{u}.SatisfiesSentence s := by
  let K := ZF.models_kpi_l zf.{u}
  rw [Structure.satisfiesSentence_iff,Structure.satisfiesSentence_iff]
  constructor
  · intro h f
    apply (l_rel_sat_l K s.1 ⟨Fin.elim0,f⟩).mpr
    exact (Formula.closed_env_l (l_rel_m s.1) (l_rel_closed_l _ s.2)
      (funext fun i => Fin.elim0 i)).mp (h (fun x => (f x).val))
  intro h g
  let f := fun _ : FreeVarId => Classical.choice L.{u}.nonempty
  have t := (l_rel_sat_l K s.1 ⟨Fin.elim0,f⟩).mp (h f)
  exact (Formula.closed_env_l (l_rel_m s.1) (l_rel_closed_l _ s.2)
    (funext fun i => Fin.elim0 i)).mp t

theorem statement_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL Square.statement) ↔
      ∀ α θ : Ordinal.{u}, InfiniteCardinalInL α → SuccessorInL α θ → SquareInL α θ := by
  rw [relativized_iff,Square.statement_iff innerZF]
  constructor
  · intro h a t ha ht
    exact (inner_holds_iff _ _).mp (h _ _ _ inner.omega
      ((infinite_iff _).mpr ha) ((successor_iff _ _).mpr ht))
  intro h w k t hw hk ht
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨a,rfl⟩ := inner_ordinals hk.1.1
  obtain ⟨b,rfl⟩ := inner_ordinals ht.1
  exact (inner_holds_iff a b).mpr (h a b ((infinite_iff _).mp hk) ((successor_iff _ _).mp ht))

/-- Consume the actual object derivation by soundness. -/
theorem square_in_L (ha : InfiniteCardinalInL α) (ht : SuccessorInL α θ) :
    SquareInL α θ :=
  statement_in_L_iff.mp (FirstOrderSemantics.sound_l zf Square.square_in_L_derives) α θ ha ht

theorem square_at_cardinal (hk : ℵ₀ ≤ κ) :
    ∃ θ : Ordinal.{u}, θ ≤ (Order.succ κ).ord ∧ SuccessorInL κ.ord θ ∧
      SquareInL κ.ord θ := by
  obtain ⟨t,b,h⟩ := successor_in_L κ
  exact ⟨t,b,h,square_in_L (.of_cardinal hk) h⟩

theorem jensenSquare_of_successor (hk : ℵ₀ ≤ κ)
    (ht : SuccessorInL κ.ord (Order.succ κ).ord) : JensenSquare κ := by
  obtain ⟨C,_,t⟩ := square_in_L (.of_cardinal hk) ht
  exact ⟨C,t⟩

end Universe

end InfinitaryCombinatorics.Constructible
