import Formalizations.CHBracket.FanGrowth
import Formalizations.CHBracket.RelativeBound

/-!
# Comparing the sizes of successive levels above each node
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

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Layer_d / layer_m (p n E) in S using I :=
  ⟪∀ t, t ∈ E ↔ t ∈ p ∧ Formula.satisfies_isSequenceOfLength_iff(t,n)⟫

set_predicate Heavy_d / heavy_m (E s D) in S using I :=
  ⟪∀ H, (∀ t, t ∈ H ↔ t ∈ E ∧ s ⊆ t) → ¬ Formula.satisfies_cardinalLessOrEqual_iff(H,D)⟫

set_predicate Full_d / full_m (p n m D) in S using I :=
  ⟪∃ E, Layer_d(p,m,E) ∧ ∀ s ∈ p, Formula.satisfies_isSequenceOfLength_iff(s,n) →
    Heavy_d(E,s,D)⟫
end

include Z

theoremₛ layer (p n : S.Domain) : ∃ E, Layer_d pairs p n E := by
  obtainₛ E, l := ⟪s ∈ p | Formula.satisfies_isSequenceOfLength_iff(s,n)⟫ using pairs
  exact ⟨E,l⟩

theoremₛ size_mono (hw : S.IsOmega w) (h : perf)
    (first : ∀ t, S.mem t E → S.mem t p ∧ S.IsSequenceOfLength pairs t n)
    (after : S.MemberSubset F p)
    (grow : ∀ t, S.mem t E → ∃ x, S.mem x F ∧ S.MemberSubset t x) :
    S.CardinalLessOrEqual pairs E F := by
  let ρ := Definable.nilEnv E
  let φ : BinarySchema 0 := { code := closedₛ Formula.subset (.bound 1) .newest }
  have read x y : φ.denote ρ x y ↔ S.MemberSubset x y :=
    readₛ Formula.satisfies_subset_iff ((ρ.push x).push y) (.bound 1) .newest
  obtain ⟨f,a,b⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := E) (Y := F) (by
    intro t q
    obtain ⟨x,v,k⟩ := grow t q
    exact ⟨x,v,(read _ _).mpr k⟩)
  refine ⟨f,a,?_⟩
  intro s t x g l
  obtain ⟨hs,ls⟩ := first _ (a.input_mem_of_pairMember g)
  obtain ⟨ht,lt⟩ := first _ (a.input_mem_of_pairMember l)
  exact unique Z hw h hs ht ls lt (after _ (a.output_mem_of_pairMember g))
    ((read _ _).mp (b _ _ g)) ((read _ _).mp (b _ _ l))

theoremₛ full_mono (hw : S.IsOmega w) (h : perf) (hm : S.mem m w)
    (lm : S.MemberSubset l m) (d : S.CardinalLessOrEqual pairs D K)
    (u : Full_d pairs p n l K) : Full_d pairs p n m D := by
  obtain ⟨X,r,y⟩ := u
  obtain ⟨E,e⟩ := layer Z p m
  refine ⟨E,e,fun s i a H t b => ?_⟩
  obtainₛ F, f := ⟪z ∈ X | s ⊆ z⟫
  apply y s i a F f
  refine le_comp zf (size_mono Z hw h (n := l)
    (fun _ k => (r _).mp ((f _).mp k).1)
    (fun _ k => ((e _).mp ((t _).mp k).1).1) ?_) (le_comp zf b d)
  intro x k
  obtain ⟨v,j⟩ := (f x).mp k
  obtain ⟨u',z⟩ := (r x).mp v
  obtain ⟨w',m',s',l'⟩ := upward Z hw h u' z hm lm
  exact ⟨w',(t _).mpr ⟨(e _).mpr ⟨m',s'⟩,Miller.go j l'⟩,l'⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
