import Formalizations.CHBracket.GradedReduction

/-!
# A single name for the last coordinates of a ground sequence

The sequence and all its values are internal objects. This permits
using fusion and countable closure over nonstandard natural numbers.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z
variable {Q₀ T₀ F₀ : (Ext).Domain}

structure BelowRows (w F y : S.Domain) : Prop where
  fn : S.IsSetFunctionFromTo (pairing J₀.z) F w D
  desc : ∀ i j p q, S.mem i j → Entry_d S i p F → Entry_d S j q F → Entry_d S q p V
  pre : S.mem y B
  below : ∀ i p x s, Entry_d S i p F → J₀.Cell x s p → Entry_d S y x R

theorem names (fn : S.IsSetFunctionFromTo I F w D) :
    ∃ G, S.IsSetFunctionFromTo I G w J₀.W ∧
      ∀ i s, Entry_d S i s G ↔ ∃ p x, Entry_d S i p F ∧ J₀.Cell x s p := by
  have z := baseZF
  let W := J₀.W
  let t := J₀.t
  obtainₛ G, g, d := ⟪i ∈ w ↦ s ∈ W | ∃ p, ∃ x ∈ B, entry_sat_l(i,p,F) ∧
    row_append_sat_l(γ,t,x,s,p)⟫ using I
  case total =>
    intro i hi
    obtain ⟨p,hp,e⟩ := fn.2.2 _ hi
    obtain ⟨x,s,f⟩ := J₀.read hp
    exact ⟨s,p,x,f.pre,e,f.app⟩
  case bound =>
    rintro i s _ ⟨p,x,hx,e,f⟩
    exact (show J₀.Cell x s p from ⟨hx,fn.output_mem_of_pairMember e,f⟩).info.1
  case unique =>
    rintro i _ s u ⟨p,x,hx,e,f⟩ ⟨q,y,hy,a,b⟩
    obtain rfl := fn.1.2 _ _ _ e a
    have h := fn.output_mem_of_pairMember e
    exact ((show J₀.Cell x s p from ⟨hx,h,f⟩).unique ⟨hy,h,b⟩).2
  refine ⟨G,g,fun i s => (d _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,p,x,hx,e,f⟩
    exact ⟨p,x,e,hx,fn.output_mem_of_pairMember e,f⟩
  rintro ⟨p,x,e,f⟩
  exact ⟨fn.input_mem_of_pairMember e,p,x,f.pre,e,f.app⟩

structure Read (F : S.Domain) (gen : Generic_d S B R B U₀) (F₀ : (Ext).Domain) : Prop where
  pairs : ∀ p, (Ext).mem p F₀ → ∃ x y, KPair_d Ext p x y
  eval : ∀ a b, Entry_d Ext a b F₀ ↔
    ∃ i p x s, Entry_d S i p F ∧ J₀.Cell x s p ∧ J₀.lift gen i = a ∧ Qval_d S B R B U₀ s b

theorem name_of_rows (fn : S.IsSetFunctionFromTo I F w D) :
    ∃ t, Name_d S B t ∧ ∀ U, ∀ gen : Generic_d S B R B U, ∀ F₀,
      Qval_d S B R B U t F₀ → J₀.Read F gen F₀ := by
  obtain ⟨G,g,d⟩ := J₀.names fn
  obtain ⟨t,n⟩ := nseq_exists_l S baseZF J₀.start.base g (fun i s e =>
    ⟨J₀.W,g.output_mem_of_pairMember e,J₀.two.closed⟩)
  refine ⟨t,n.1,?_⟩
  intro U gen F₀ v
  obtain ⟨r,b⟩ := nseq_value_l J₀.start.order baseZF gen J₀.start.base n v
    (J₀.lift gen) (fun _ _ => J₀.checked gen)
  refine ⟨r,fun a c => (b _ _).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,s,e,h,w⟩
    obtain ⟨p,x,k,l⟩ := (d _ _).mp e
    exact ⟨i,p,x,s,k,l,h,w⟩
  rintro ⟨i,p,x,s,k,l,h,w⟩
  exact ⟨i,s,(d _ _).mpr ⟨p,x,k,l⟩,h,w⟩

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
