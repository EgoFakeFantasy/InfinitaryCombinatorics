import Formalizations.UniversalNull.MoveTags
import Formalizations.UniversalNull.TupleOccurrences
import Formalizations.UniversalNull.TensorBook

/-! Invariance under the diagonal action on all inputs. The preimage
of the common clopen and each of the unary tests are taken separately. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (index : TapeIndex_d M w E J)
    (op : UnaryAction_d pairs w P f l) (one : Twin_d pairs w P l r)
    (tensor : Tensor_d pairs w P E J l h) (many : Twin_d pairs w P h v)

include hw py index op one tensor many in
theoremₛ move_tuple_tags (pq : Reindexed_d M w P f p q) (cl : Clopen_d M w P U)
    (pre : Pre_d M P h U Y) :
    TupleTags_d pairs w P E J L p U a ↔ TupleTags_d pairs w P E J L q Y a := by
  constructor
  · intro tags c hc t ct
    obtain_dep ⟨A,ca,tag,sub⟩ := tags c hc t ct
    obtain_dep ⟨B,back⟩ := pre_exists Z P l A
    refine ⟨B,pre_clopen Z one.1 one.2.2.2.1 ca back,
      (move_tags Z hw py op one pq ca back).mp tag,?_⟩
    intro u hu x hx tx
    obtain_dep ⟨_,s,hs,us⟩ := (pre u).mp hu
    obtain_dep ⟨y,hy,ty⟩ := read_track Z py index c s
    exact (read_pre Z one.1 back (tensor.2 u s us c hc x hx y hy tx ty)).mpr (sub s hs y hy ty)
  intro tags c hc t ct
  obtain_dep ⟨B,cb,tag,sub⟩ := tags c hc t ct
  obtain_dep ⟨A,back⟩ := pre_exists Z P r B
  have ca := pre_clopen Z one.2.1 one.2.2.2.2 cb back
  refine ⟨A,ca,(move_tags Z hw py op one pq ca (twin_pre Z (swap_twin Z one) cb.1 back)).mpr tag,?_⟩
  intro u hu x hx tx
  obtain_dep ⟨_,s,hs,us⟩ := (twin_pre Z many cl.1 pre u).mp hu
  obtain_dep ⟨y,hy,ty⟩ := read_track Z py index c s
  have yx := tensor.2 s u ((many.2.2.1 s u).mpr us) c hc y hy x hx ty tx
  exact (read_pre Z one.2.1 back ((one.2.2.1 y x).mp yx)).mpr (sub s hs y hy ty)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
