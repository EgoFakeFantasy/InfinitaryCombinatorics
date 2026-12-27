import Formalizations.CHBracket.GradeMasks

/-!
# Induction by deleting a prescribed element of an internal finite set

The set of counterexamples must be supplied inside the model. This
allows each step to choose the element to remove, even for a nonstandard
finite bound.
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

include Z

theoremₛ no_deletion_chain (hw : S.IsOmega w) (u : S.mem A X) (fin : Finite_d pairs w A)
    (step : ∀ T, S.mem T X → Finite_d pairs w T → ∃ t U, S.mem t T ∧ S.mem U X ∧
      ∀ z, S.mem z U ↔ S.mem z T ∧ z ≠ t) : False := by
  obtainₛ L,l := ⟪n ∈ w | ∃ T ∈ X, Formula.satisfies_cardinalLessOrEqual_iff(T,n)⟫ using pairs
  obtain ⟨n,hn,b⟩ := fin
  obtain ⟨i,v,least⟩ := (hw.isOrdinal kp).wellOrder.least L (fun _ m => ((l _).mp m).1)
    ⟨n,(l _).mpr ⟨hn,A,u,b⟩⟩
  obtain ⟨hi,T,hT,a⟩ := (l _).mp v
  obtain ⟨t,U,ht,k,r⟩ := step T hT ⟨i,hi,a⟩
  have ne : ∃ x, S.mem x i := by
    obtain ⟨_,f⟩ := a
    obtain ⟨x,h,_⟩ := f.1.2.2 _ ht
    exact ⟨x,h⟩
  obtain ⟨j,hj,sc⟩ := hw.exists_predecessor_of_mem_of_nonempty zf hi ne
  have m := (l _).mpr ⟨hj,U,k,ZF.delete_bound_l pairs zf sc a ht r⟩
  rcases least _ m with e|e
  · exact KP.mem_irrefl_d kp j ((e _).mp sc.predecessor_mem)
  exact KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem hi).transitive _
    sc.predecessor_mem _ e)

theoremₛ finite_column (fin : Finite_d pairs w A) (c : ∀ y, S.mem y X → Rd_entry_d i y A) :
    Finite_d pairs w X := by
  obtainₛ F,f,e := ⟪y ∈ X ↦ z ∈ A | z ∈ A ∧ kpair0_sat_l(z,i,y)⟫ using pairs
  case total =>
    intro y h
    obtain ⟨z,t,u⟩ := c y h
    exact ⟨z,u,t⟩
  case unique => exact fun _ _ _ _ a b => kpair_unique_l S Z.1 a.2 b.2
  obtain ⟨n,hn,_,v⟩ := fin
  refine ⟨n,hn,ZF.exists_compositionInjection zf pairs (first := F) ⟨f,?_⟩ v⟩
  intro a b z h k
  exact (kpair_injective_l S ((e _ _).mp h).2.2 ((e _ _).mp k).2.2).2

omit Z

theorem Remove_d.sub (h : Remove_d (S := S) A C i n) : S.MemberSubset C A := by
  obtain ⟨_,_,_,s,_⟩ := h
  exact s

theorem Remove_d.erase (h : Remove_d (S := S) A C i n) :
    ∃ z, S.mem z A ∧ ∀ y, S.mem y C ↔ S.mem y A ∧ y ≠ z := by
  obtain ⟨z,m,_,s,k,t⟩ := h
  refine ⟨z,m,fun y => ⟨fun l => ⟨s _ l,fun eq => k (eq ▸ l)⟩,?_⟩⟩
  exact fun ⟨l,e⟩ => (t _ l).resolve_right e

theorem Remove_d.retain (h : Remove_d (S := S) A C i n) (v : Rd_entry_d j m A)
    (d : j = i → m ≠ n) : Rd_entry_d j m C := by
  obtain ⟨z,_,t,_,_,g⟩ := h
  obtain ⟨y,f,m⟩ := v
  refine ⟨y,f,(g _ m).resolve_right ?_⟩
  rintro rfl
  obtain ⟨a,b⟩ := kpair_injective_l S f t
  exact d a b

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
