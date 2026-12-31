import Formalizations.CHBracket.AlternatingRule

/-!
# Spacing the tests by the least closed set of heights

Start at zero and use the output height of one block as the input
height of the next. Minimality gives the gap property even at
nonstandard natural numbers.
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

set_predicate Next_d / next_m (o g V) in S :=
  ⟪o ∈ V ∧ ∀ n ∈ V, ∀ m, rd_entry0_sat_l(n,m,g) → m ∈ V⟫

set_predicate Before_d / before_m (g V n) in S :=
  ⟪∀ i ∈ V, i ∈ n → ∀ j, rd_entry0_sat_l(i,j,g) → j ⊆ n⟫

structure Orbit (w g V : S.Domain) : Prop where
  sub : S.MemberSubset V w
  start : ∃ o, S.mem o V ∧ ∀ x, ¬ S.mem x o
  step : ∀ n, S.mem n V → ∀ m, Rd_entry_d n m g → S.mem m V
  prior : ∀ n, S.mem n V → Before_d (S := S) g V n

include Z

theoremₛ least {o} (fn : S.IsSetFunctionFromTo pairs g w w) (m : S.mem o w) :
    ∃ V, S.MemberSubset V w ∧ Next_d (S := S) o g V ∧
      ∀ X, Next_d (S := S) o g X → S.MemberSubset V X := by
  obtainₛ V, h := ⟪n ∈ w | ∀ X, next_sat_l(o,g,X) → n ∈ X⟫
  refine ⟨V,fun _ b => ((h _).mp b).1,⟨(h o).mpr ⟨m,fun _ r => r.1⟩,?_⟩,?_⟩
  · intro n a u b
    exact (h _).mpr ⟨fn.output_mem_of_pairMember b,
      fun X r => r.2 _ (((h n).mp a).2 _ r) u b⟩
  exact fun X s n a => ((h _).mp a).2 X s

theoremₛ orbit (hw : S.IsOmega w) (fn : S.IsSetFunctionFromTo pairs g w w)
    (lt : ∀ n m, Rd_entry_d n m g → S.mem n m) : ∃ V, Orbit w g V := by
  obtain ⟨o,u,a⟩ := hw.1.1
  obtain ⟨V,s,h,l⟩ := least Z fn a
  have ord := hw.isOrdinal kp
  obtainₛ U, b := ⟪n ∈ V | before_sat_l(g,V,n)⟫
  suffices S.MemberSubset V U from ⟨V,s,⟨o,h.1,u⟩,h.2,fun _ r => ((b _).mp (this _ r)).2⟩
  refine l _ ⟨(b o).mpr ⟨h.1,fun i _ d => (u _ d).elim⟩,?_⟩
  intro n r m t
  obtain ⟨v,prev⟩ := (b n).mp r
  have nm := lt _ _ t
  have hm := h.2 _ v _ t
  have om := ord.mem (s m hm)
  have on' := ord.mem (s n v)
  have gap : ∀ i, S.mem i V → S.mem i m → i = n ∨ S.mem i n := by
    obtainₛ Y, y := ⟪i ∈ V | ¬ i ∈ m ∨ i = n ∨ i ∈ n⟫
    have mem : S.MemberSubset V Y := by
      apply l
      constructor
      · apply (y o).mpr
        rcases KP.ordinal_trichotomy_l kp (ord.mem a) on' with k|k|k
        · exact ⟨h.1,.inr (.inl k)⟩
        · exact ⟨h.1,.inr (.inr k)⟩
        exact (u _ k).elim
      intro i z j d
      obtain ⟨i',e⟩ := (y i).mp z
      refine (y _).mpr ⟨h.2 _ i' _ d,?_⟩
      rcases e with e|rfl|e
      · exact .inl (fun f => e (om.transitive _ f _ (lt _ _ d)))
      · obtain rfl := fn.1.2 _ _ _ t d
        exact .inl (KP.mem_irrefl_d kp _)
      have sub := prev i i' e j d
      rcases KP.ordinal_trichotomy_l kp (ord.mem (s _ (h.2 _ i' _ d))) on' with f|f|f
      · exact .inr (.inl f)
      · exact .inr (.inr f)
      exact (KP.mem_irrefl_d kp _ (sub _ f)).elim
    exact fun _ a t => (((y _).mp (mem _ a)).2).resolve_left (not_not.mpr t)
  refine (b _).mpr ⟨hm,fun i i' im j d => ?_⟩
  rcases gap _ i' im with rfl|e
  · obtain rfl := fn.1.2 _ _ _ t d
    exact fun _ m => m
  exact Miller.go (prev _ i' e j d) (om.transitive.memberSubset nm)

theoremₛ Orbit.infinite (hw : S.IsOmega w) (r : Orbit w g V)
    (fn : S.IsSetFunctionFromTo pairs g w w)
    (lt : ∀ n m, Rd_entry_d n m g → S.mem n m) : ¬ Finite_d pairs w V := by
  intro f
  obtain ⟨o,v,_⟩ := r.start
  obtain ⟨m,a,b⟩ := ZF.finite_max_l pairs zf hw (hw.isOrdinal kp) f r.sub ⟨o,v⟩
  obtain ⟨n,i,e⟩ := fn.2.2 _ (r.sub _ a)
  have j := lt m n e
  rcases b _ (r.step m a n e) with p|p
  · exact KP.mem_irrefl_d kp n (((hw.isOrdinal kp).mem i).transitive _ j _ p)
  exact KP.mem_irrefl_d kp m (p ▸ j)

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
