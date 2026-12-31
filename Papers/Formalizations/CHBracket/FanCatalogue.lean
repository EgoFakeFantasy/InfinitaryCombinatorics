import Formalizations.CHBracket.FanSplit
import SlalomSize
import MadBlockImage
import Formalizations.CHBracket.RowCardinality

/-!
# A countable catalogue of tests and all its infinite subfamilies

It is enough to record the set of different tests used by a target.
The witness constructed below uses different lengths, in increasing order.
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
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}

structure Catalogue (I : kpair_convention_l.Interpretation S) (w B T K c L : S.Domain) : Prop where
  digits : Two_d S B
  space : Fseq_space_d I w B T
  codes : ∀ E, S.mem E K ↔ S.MemberSubset E T ∧ Finite_d I w E
  number : S.IsSetInjectionFromTo I c K w
  targets : ∀ V, S.mem V L ↔ S.MemberSubset V K ∧ ¬ Finite_d I w V

include Z

theoremₛ catalogue (hw : S.IsOmega w) :
    ∃ B T K c L, Catalogue pairs w B T K c L := by
  obtain ⟨T,⟨B,t,_⟩,_⟩ := BinaryTree.full Z hw
  have size := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
    ((hw.isOrdinal kp).transitive.memberSubset (two_nat Z hw t.1))) t.2.1
  have ow := ZF.omega_cardinal_l pairs zf hw
  obtain ⟨K,l,c,i⟩ := ZF.finite_family_space_l pairs zf hw
    ⟨ow,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩ size
  obtainₛ A, s := ⟪𝒫(K)⟫
  obtainₛ L, r := ⟪V ∈ A | ¬ finite_sat_l(w,V)⟫ using pairs
  exact ⟨B,T,K,c,L,t.1,t.2.1,l,i,fun V => (r V).trans (and_congr (s V) Iff.rfl)⟩

theoremₛ Catalogue.small (hw : S.mem w κ) (r : Catalogue pairs w B T K c L) :
    SmallSet_d pairs κ K :=
  ⟨w,hw,c,r.number⟩

theoremₛ layer_finite (hw : S.IsOmega w) (r : Catalogue pairs w B T K c L)
    (hn : S.mem n w) (e : Layer_d pairs T n E) : S.mem E K :=
  (r.codes E).mpr ⟨fun _ l => ((e _).mp l).1,
    finite_level Z hw r.space r.digits hn (fun _ => (e _).mp)⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
