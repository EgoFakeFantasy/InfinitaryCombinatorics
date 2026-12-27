import Formalizations.CHBracket.PoolDemands

/-!
# The reflection step of the vertex recursion from open columns

A single ground large set deals with all conflicting pairs of marks.
All remaining requirements are positive clauses at the same vertex.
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
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X
open Object Last
variable {M γ₀ δ₀ ν₀ ν₁ x₀ x₁ B₀ B₁ : S.Domain}
open Cuts Cuts.Reading Cuts.Reflection Palette
variable {Z₀ Z₁ C₀ C₁ F₀ F₁ G₀ G₁ Y₀ Y₁ U₀ U₁ e α₀ ξ₀ x' y' : S.Domain}

include Z

theoremₛ bounded_rows (hw : S.IsOmega w) (hx : S.IsHartogsNumber pairs X w)
    (reg : S.IsRegularCardinal pairs κ) (xk : S.mem X κ)
    (se : S.MemberSubset E κ) (sm : card E w) :
    ∃ N U, S.mem N κ ∧ S.MemberSubset U N ∧ Rows X E U := by
  have inf := (first Z hw hx).1
  have xx : card X X := ZF.exists_inclusionInjection zf pairs (fun _ i => i)
  obtain ⟨Y,y⟩ := KP.exists_unionOfTwo kp X E
  obtain ⟨U,t,v⟩ := insert_small Z hw inf
    (ZF.infinite_union_two_l pairs zf hw inf xx (le_comp zf sm inf.2) y) X
  have u : Rows X E U := fun i => (v _).trans (or_comm.trans (or_congr Iff.rfl (y i)))
  obtain ⟨N,n,l⟩ := regular_cut Z reg xk (X := U) (by
    intro i m
    rcases (u _).mp m with rfl | a | b
    · exact xk
    · exact reg.1.1.transitive _ xk _ a
    exact se _ b) t
  exact ⟨N,U,n,l,u⟩

structure ReflectionData (I : kpair_convention_l.Interpretation S)
    (w X κ D B V Z₀ J d C c : S.Domain) : Prop where
  hw : S.IsOmega w
  hx : S.IsHartogsNumber I X w
  reg : S.IsRegularCardinal I κ
  xk : S.mem X κ
  large : LargeSets_d I κ X D
  pos : Poset_d (S := S) B V
  colour : Colours κ B V d C
  sep : Separates_d (S := S) κ D B V Z₀ J
  open_tests : Reflect_d I κ d c D B V J Z₀ C

theoremₛ reflect (data : ReflectionData pairs w X κ D B V Z₀ J d C c)
    (lab : Labels X κ K B V Z₀ J O H F G f g)
    (se : S.MemberSubset E κ) (eh : S.MemberSubset E H) (sm : card E w)
    (m : S.mem W D) (h : S.mem t B) (v : S.mem r X)
    (state : InOpen_d (S := S) B V Z₀ r t)
    (rest : Restriction X K B V Z₀ F G r Y)
    (pre : Preliminary_d (S := S) X B V Z₀ O t)
    (ans : ∀ i, S.mem i E → Respond_d (S := S) X κ B V Z₀ d C K f g F G a b i t) :
    ∃ j, S.mem j W ∧ S.mem j H ∧ Fits_d (S := S) K f g j Y ∧
      ∀ i, S.mem i E → Compatible_d pairs K f g c a b i j := by
  obtain ⟨N,U,n,sub,rows⟩ := bounded_rows Z data.hw data.hx data.reg data.xk se sm
  obtain ⟨T,opt⟩ := clauses Z N d X E K f g F G O a b r
  obtain ⟨W',w',l,e⟩ := coherent Z data.hw data.hx data.reg data.xk data.large data.sep m
  obtain ⟨j,z,t'⟩ := data.open_tests _ n _ _ sub _ w' _ h
    (demands data.pos data.colour data.xk rows sub opt h v state pre ans)
  obtain ⟨high,ok⟩ := e _ z
  exact ⟨j,l _ z,decode Z data.reg.1.1 data.xk lab eh rows sub opt t'
    ((data.large.1 _ w').1 _ z) high ok rest⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
