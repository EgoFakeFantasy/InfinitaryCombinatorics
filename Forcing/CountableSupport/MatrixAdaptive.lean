import MatrixSchedule
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! Use internal transfinite dependent choice on names. The chosen iterands need not be uniquely specified or drawn from a fixed ground set. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {test : M.Domain → M.Domain → Prop}

theoremₛ pick_at (s₀ : Schedule pairs w b α S test) (hi : M.mem i α) :
    ∃ A T t, Pick_d M S i A T t := by
  obtain_dep ⟨x,ix⟩ := (s₀.seq.2.2 i).mp hi
  obtain_dep ⟨_,_,⟨_,_,_,A,T,t,_,_,⟨v,key,tag⟩,_⟩,_⟩ := s₀.trace i hi x ix
  exact ⟨A,T,t,x,v,ix,key,tag⟩

theoremₛ adaptive (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b) (oγ : ord γ)
    {n} (φ : BinarySchema n) (η₀ : Env M n)
    (read : ∀ S x, φ.denote η₀ S x ↔ test S x)
    (valid : ∀ S x, test S x → Decision_d pairs w b S x)
    (step : ∀ i, M.mem i γ → ∀ S, Schedule pairs w b i S test →
      ∀ j F G D V, M.SuccessorOf j i → Run pairs w b j S F G →
        ent i D F → ent i V G → AllCCC_d pairs w F G → ∃ x, test S x) :
    ∃ S, Schedule pairs w b γ S test := by
  have hist {i S} (seq : M.IsRecursiveSequence pairs (φ.denote η₀) S i) :
      Schedule pairs w b i S test := by
    apply schedule Z _ valid
    refine ⟨seq.1,fun l hl x lx => ?_⟩
    obtain_dep ⟨U,cut,ok⟩ := seq.2 l hl x lx
    exact ⟨U,cut,(read U x).mp ok⟩
  obtain_dep ⟨S,run⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw oγ φ η₀ (by
    intro i S hi seq
    have s₀ := hist seq
    obtain_dep ⟨D,V,j,F,G,sj,it,hd,hv⟩ := final_rows Z hw empty s₀.plan (oγ.mem hi)
    obtain_dep ⟨x,ok⟩ := step i hi S s₀ j F G D V sj it hd hv
      (Schedule.executes Z hw s₀ it).2.2
    exact ⟨x,(read S x).mpr ok⟩)
  exact ⟨S,hist run⟩

theoremₛ actual_step (hw : M.IsOmega w) (s₀ : Schedule pairs w b α S test)
    (it : Run pairs w b δ S F G) (hi : M.mem i α) (succ : M.SuccessorOf j i)
    (hd : ent i D F) (hv : ent i V G) (hb : ent j B F) (hr : ent j R G) :
    ∃ U x A T t, M.IsRestrictionOf pairs U S i ∧ ent i x S ∧ Triple_d M x A T t ∧
      test U x ∧ Named_d M D V b A T t ∧ Row_next_d M i D V b A T t B R := by
  obtain_dep ⟨A,T,t,pick⟩ := pick_at Z s₀ hi
  obtain ⟨_,_,U,x,cut,ix,key,ok⟩ := scheduled Z hw s₀ it hd hv pick
  exact ⟨U,x,A,T,t,cut,ix,key,ok,(Schedule.executes Z hw s₀ it).1 i j
    ((it.1.conditions.2.2 j).mpr ⟨B,hb⟩) succ D V B R A T t hd hv hb hr pick⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
