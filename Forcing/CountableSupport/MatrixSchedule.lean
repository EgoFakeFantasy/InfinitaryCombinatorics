import MatrixDecisions

/-! An adaptive schedule executes each of its choices and forces ccc at all stages. -/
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

/-- All evaluated decisions, including choices made at or just
after a limit. The predicate may mention the whole past of the plan. -/
structure Schedule (I₀ : kpair_convention_l.Interpretation M)
    (w b α S : M.Domain) (test : M.Domain → M.Domain → Prop) : Prop where
  seq : M.IsSequenceOfLength I₀ S α
  plan : Plan_d M S
  trace : ∀ i, M.mem i α → ∀ x, ent i x S → ∃ U,
    M.IsRestrictionOf I₀ U S i ∧ Decision_d I₀ w b U x ∧ test U x

variable {test : M.Domain → M.Domain → Prop}

theoremₛ schedule (run : M.IsRecursiveSequence pairs test S α)
    (valid : ∀ U x, test U x → Decision_d pairs w b U x) :
    Schedule pairs w b α S test := by
  have line i (hi : M.mem i α) x (ix : ent i x S) :
      ∃ U, M.IsRestrictionOf pairs U S i ∧ Decision_d pairs w b U x ∧ test U x := by
    obtain_dep ⟨U,cut,ok⟩ := run.2 i hi x ix
    exact ⟨U,cut,valid U x ok,ok⟩
  refine ⟨run.1,⟨?_,run.1.2.1.2⟩,line⟩
  intro v hv
  obtain_dep ⟨i,x,key⟩ := run.1.2.1.1 v hv
  have ix : ent i x S := ⟨v,key,hv⟩
  obtain_dep ⟨U,_,⟨_,_,_,A,T,t,_,_,⟨y,xa,yt⟩,_⟩,_⟩ :=
    line i ((run.1.2.2 i).mpr ⟨x,ix⟩) x ix
  exact ⟨i,x,A,y,T,t,key,xa,yt⟩

variable (hw : M.IsOmega w) (s₀ : Schedule pairs w b α S test)
    (it : Run pairs w b δ S F G)
include hw s₀ it

theoremₛ scheduled (hd : ent i D F) (hv : ent i V G) (pick : Pick_d M S i A T t) :
    Named_d M D V b A T t ∧ Forces_d M D V D chainBody (ord_env_l M A T) b ∧
      ∃ U x, M.IsRestrictionOf pairs U S i ∧ ent i x S ∧ Triple_d M x A T t ∧ test U x := by
  obtain_dep ⟨x,v,ix,tag,key⟩ := pick
  have hi := (s₀.seq.2.2 i).mpr ⟨x,ix⟩
  obtain_dep ⟨U,cut,dec,ok⟩ := s₀.trace i hi x ix
  have triple' : Triple_d M x A T t := ⟨v,tag,key⟩
  obtain ⟨named,ccc⟩ := actual_decision Z hw s₀.plan it hd hv
    (fun l hl => (s₀.seq.2.2 l).mp (s₀.seq.1.transitive i hi l hl)) cut dec triple'
  exact ⟨named,ccc,U,x,cut,ix,triple',ok⟩

theoremₛ Schedule.executes : Loaded_d M δ b S F G ∧ Chain_d M δ b S F G ∧ AllCCC_d pairs w F G := by
  have cc : Chain_d M δ b S F G := fun _ _ _ _ _ _ _ _ _ hb hr pick =>
    (scheduled Z hw s₀ it hb hr pick).2.1
  exact ⟨loaded Z hw s₀.plan it (fun _ _ _ _ _ _ _ _ _ hb hr pick =>
    (scheduled Z hw s₀ it hb hr pick).1),cc,chain Z hw s₀.plan it cc⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
