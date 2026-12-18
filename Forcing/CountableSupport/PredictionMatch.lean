import PredictionTransfer

/-! Matching a real is escape from its coordinatewise complements of singletons. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
section
variable (M : Structure.{u})

set_predicate Except_d / exceptOne_m (w x y) in M :=
  ⟪∀ t, t ∈ y ↔ t ∈ w ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(t,x)⟫

set_predicate Choices_d / choices_m (w A n b) in M :=
  ⟪b ⊆ w ∧ (∃ x ∈ b, x ∈ w) ∧ ∀ d ∈ w, ∀ y,
    Bounding.mark_sat_l(A,d,n,y) ↔ ∃ x ∈ b, Except_d(w,x,y)⟫

set_predicate MatchAll_d / matchAll_m (w A) in M :=
  ⟪∀ n ∈ w, Choices_d(w,A,n,w)⟫

set_predicate MatchBelow_d / matchBelow_m (w A a) in M :=
  ⟪∀ n ∈ w, ∀ b, entry_sat_l(n,b,a) → Choices_d(w,A,n,b)⟫
end

include Z in
theoremₛ except_one (w x : M.Domain) : ∃ y, Except_d M w x y := by
  obtainₛ y,read := ⟪t ∈ w | t ≠ x⟫
  exact ⟨y,read⟩

include Z in
theoremₛ choices (w a : M.Domain) :
    ∃ A, ∀ n, M.mem n w → ∀ b, M.MemberSubset b w → (∃ x, M.mem x b) →
      (∀ c, ent n c a ↔ c = b) → Choices_d M w A n b := by
  obtainₛ N,prod' := ⟪w × w⟫ using pairs
  obtainₛ Y,pow := ⟪𝒫(w)⟫
  obtainₛ U,un := ⟪N ∪ Y⟫
  obtainₛ A,_r,table := ⟪v, y ∈ U | ∃ d n c, kpair_sat_l(v,d,n) ∧
    entry_sat_l(n,c,a) ∧ ∃ x ∈ c, Except_d(w,x,y)⟫ using pairs
  refine ⟨A,fun n hn b sub ⟨x,hx⟩ atn => ⟨sub,⟨x,hx,sub x hx⟩,?_⟩⟩
  intro d hd y
  constructor
  · rintro ⟨v,p,e⟩
    obtain_dep ⟨_,_,j,i,c,q,ic,rest⟩ := (table v y).mp e
    obtain ⟨rfl,rfl⟩ := pairs.injective p q
    exact (atn c).mp ic ▸ rest
  rintro ⟨t,ht,ex⟩
  obtain_dep ⟨v,p⟩ := pairs.total d n
  exact ⟨v,p,(table v y).mpr ⟨(un v).mpr (.inl ((prod' v).mpr ⟨d,hd,n,hn,p⟩)),
    (un y).mpr (.inr ((pow y).mpr (fun i hi => ((ex i).mp hi).1))),
    d,n,b,p,(atn b).mpr rfl,t,ht,ex⟩⟩

include Z in
theoremₛ all_matches (hw : M.IsOmega w) : ∃ A, MatchAll_d M w A := by
  obtainₛ U,un := ⟪succₛ(w)⟫
  obtainₛ a,fn,read := ⟪n ∈ w ↦ t ∈ U | t = w⟫ using pairs
  case bound => exact fun _ _ _ eq => eq.symm ▸ un.predecessor_mem
  obtain_dep ⟨A,law⟩ := choices Z w a
  obtain_dep ⟨x,_,hx⟩ := hw.1.1
  exact ⟨A,fun n hn => law n hn w (fun _ h => h) ⟨x,hx⟩
    (fun c => (read n c).trans ⟨And.right,fun h => ⟨hn,h⟩⟩)⟩

theoremₛ bounded_matches (hw : M.IsOmega w) (pos : Narrow.Positive_d pairs w a) :
    ∃ A, MatchBelow_d M w A a := by
  obtain_dep ⟨A,law⟩ := choices Z w a
  refine ⟨A,fun n hn b nb => law n hn b
    (fun t ht => (hw.isOrdinal kp).transitive b (pos.1.output_mem_of_pairMember nb) t ht)
    (pos.2 n b nb) (fun c => ⟨fun nc => pos.1.1.2 n c b nc nb,fun h => h.symm ▸ nb⟩)⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
