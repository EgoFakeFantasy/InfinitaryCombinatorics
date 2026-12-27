import Formalizations.CHBracket.FusionChanges

/-!
# A common countable bound for changes of a sequence

Both the sequence of supports and its union are sets of the ground model.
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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}

set_predicate Footprint_d / footprintRows_m (k B R L G n T) in S :=
  ⟪∀ i, i ∈ T ↔ i ∈ k ∧ ∃ p ∈ B, rd_entry0_sat_l(n,p,G) ∧ Change_d(k,B,R,L,p,i)⟫

include Z in
theoremₛ union_changes (hw : S.IsOmega w) (counted : Counted_d (S := S) k w B R L)
    (seq : Fn0_d w B G) :
    ∃ K, S.CardinalLessOrEqual pairs K w ∧ ∀ n p, Rd_entry_d n p G →
      ∀ i, S.mem i k → Change_d (S := S) k B R L p i → S.mem i K := by
  have fn := fn0_function_l kp seq
  obtainₛ X, pow := ⟪𝒫(k)⟫
  obtainₛ J, u, edge := ⟪n ∈ w ↦ T ∈ X | footprintRows_sat_l(k,B,R,L,G,n,T)⟫ using pairs
  case total =>
    intro n _
    obtainₛ T, l := ⟪i ∈ k | ∃ p ∈ B, rd_entry0_sat_l(n,p,G) ∧ changeRow_sat_l(k,B,R,L,p,i)⟫
    exact ⟨T,l⟩
  case unique =>
    intro n _ x y a b
    exact Z.1.eq_of_same_members x y (fun i => (a i).trans (b i).symm)
  case bound =>
    intro n T _ t
    exact (pow _).mpr fun i h => ((t _).mp h).1
  obtain ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf pairs u.1 u.2.1
  obtain ⟨K,un⟩ := KP.exists_union kp A
  have id : S.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ e => e)
  refine ⟨K,ZFC.countable_union_l pairs Z hw
    (small_range Z (hw.isOrdinal kp) id u.1 u.2.1 ran) un ?_,?_⟩
  · intro T m
    obtain ⟨n,e⟩ := (ran _).mp m
    obtain ⟨hn,l⟩ := (edge _ _).mp e
    obtain ⟨p,hp,v⟩ := fn.2.2 _ hn
    obtain ⟨f,num,cov⟩ := counted _ hp
    have a := fn0_function_l kp num
    obtain ⟨Y,r⟩ := ZF.exists_range_of_setFunction zf pairs a.1 a.2.1
    refine supp_size_subset_l pairs zf (k := true) (ω := w) (D := Y)
      (small_range Z (hw.isOrdinal kp) id a.1 a.2.1 r) ?_
    intro i hi
    obtain ⟨ik,q,_,v',off⟩ := (l _).mp hi
    obtain rfl := fn.1.2 _ _ _ v v'
    obtain ⟨s,_,h⟩ := cov _ ik off
    exact (r _).mpr ⟨s,h⟩
  · intro n p e i ik off
    obtain ⟨T,_,a⟩ := u.2.2 _ (fn.input_mem_of_pairMember e)
    exact (un _).mpr ⟨T,(ran _).mpr ⟨n,a⟩,(((edge _ _).mp a).2 _).mpr
      ⟨ik,p,fn.output_mem_of_pairMember e,e,off⟩⟩

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
