import InfinitaryCombinatorics.Constructible.MorassTwoCriterion

/-! # Reduction at the exact relativized proof target

The proof equivalence below quantifies over the same original Project
derivations. Soundness in one direction and completeness in the other
use *every* small model, with no external standardness assumptions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


private theorem rel_iff (Z : M.Models ZF) (s : Sentence) :
    M.SatisfiesSentence (inL s) ↔ (l_model_l (ZF.models_kpi_l Z)).SatisfiesSentence s := by
  let K := ZF.models_kpi_l Z
  rw [Structure.satisfiesSentence_iff,Structure.satisfiesSentence_iff]
  constructor
  · intro h f
    apply (l_rel_sat_l K s.1 ⟨Fin.elim0,f⟩).mpr
    exact (Formula.closed_env_l (l_rel_m s.1) (l_rel_closed_l _ s.2)
      (funext fun i => Fin.elim0 i)).mp (h (fun x => (f x).val))
  intro h g
  let f := fun _ : FreeVarId => Classical.choice (l_model_l K).nonempty
  have t := (l_rel_sat_l K s.1 ⟨Fin.elim0,f⟩).mp (h f)
  exact (Formula.closed_env_l (l_rel_m s.1) (l_rel_closed_l _ s.2)
    (funext fun i => Fin.elim0 i)).mp t

theoremₛ bounded_in_L_iff (Z : M.Models ZF) :
    M.SatisfiesSentence (inL boundedStatement) ↔ M.SatisfiesSentence (inL statement) := by
  rw [rel_iff Z,rel_iff Z]
  have h := l_model_zfl_l Z
  exact bounded_iff_statement (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ bounded_in_L_derives_iff :
    Derives ZF (inL boundedStatement) ↔ Derives ZF (inL statement) :=
  ⟨fun d => of_models .extensionality fun _ h =>
    (bounded_in_L_iff h).mp (FirstOrderSemantics.sound_l h d),
   fun d => of_models .extensionality fun _ h =>
    (bounded_in_L_iff h).mpr (FirstOrderSemantics.sound_l h d)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {H θ : Ordinal.{u}} {D : M.Domain}
variable {E : Ordinals.{u,v} M}


namespace Universe
variable {κ : Cardinal.{u}}

/-- Read the completed system back out of L. The same D and all
proper cells of U are retained as witnesses. -/
theorem complete_proper_in_L (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    (s : SuccessorInL κ.ord (Order.succ κ).ord)
    (t : SuccessorInL (Order.succ κ).ord (Order.succ (Order.succ κ)).ord)
    {D U V : L.{u}.Domain}
    (d : Simplified_d (pairs innerZF) (inner.val (Order.succ κ).ord)
      (inner.val (Order.succ (Order.succ κ)).ord) D)
    (low : Jensen.MorassTwo.Low_d (inner.val κ.ord) D)
    (p : Proper_d (pairs innerZF) D U V (inner.val κ.ord) (inner.val (Order.succ κ).ord)) :
    ∃ T F, Append_d U (inner.val κ.ord) T (inner.val (Order.succ κ).ord) F ∧
      System_d (pairs innerZF) (inner.val κ.ord) (inner.val (Order.succ κ).ord)
        (inner.val (Order.succ (Order.succ κ)).ord) D T ∧
      ∃ C : Chart inner D (Order.succ (Order.succ κ).ord) (Order.succ (Order.succ κ)).ord,
        ∃ h : C.Laws, ∃ S : Stages (C.native h) (Order.succ κ.ord).ToType,
          S.Simplified κ ∧ C.ReadsFamily h T S.θ S.F := by
  obtain ⟨_,q,u⟩ := d.1
  obtain ⟨T,F,a,b⟩ := p.fill (RegularInL.of_cardinal unc reg).base
    ((successor_iff _ _).mpr s) q u
  exact ⟨T,F,a,⟨d,low,b⟩,simplified_two_of_successors unc reg s t ⟨d,low,b⟩⟩

end Universe
end InfinitaryCombinatorics.Constructible
