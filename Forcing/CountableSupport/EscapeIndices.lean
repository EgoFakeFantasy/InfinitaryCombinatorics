import EscapeDigit

/-! A countable choice of distinct petals with the same root colours has a cluster point. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Escape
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
theoremₛ many (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (co : Often_d M κ B) (fr : fin w R) :
    ∃ X l, M.MemberSubset X B ∧ (∀ i, M.mem i X → ¬ M.mem i R) ∧
      M.IsSetInjectionFromTo pairs l w X := by
  obtainₛ X,cut := ⟪i ∈ B | i ∉ R⟫
  have sub : M.MemberSubset X B := fun i hi => ((cut i).mp hi).1
  suffices card w X by
    obtain_dep ⟨l,j⟩ := this
    exact ⟨X,l,sub,fun i hi => ((cut i).mp hi).2,j⟩
  obtain_dep ⟨ν,size⟩ := ZFC.cardinal_rep_l pairs Z X
  obtain_dep ⟨g,inj⟩ := size.2
  have no (sx : card X w) : False := by
    obtainₛ C,cap := ⟪i ∈ R | i ∈ κ⟫
    have sc := subset_size Z (fun i hi => ((cap i).mp hi).1)
      (ZF.finite_countable_l pairs zf hw fr)
    obtain_dep ⟨a,ha,low⟩ := regular_cut Z target.1 target.2
      (fun i hi => co.1 i (sub i hi)) sx
    obtain_dep ⟨b,hb,small'⟩ := regular_cut Z target.1 target.2
      (fun i hi => ((cap i).mp hi).2) sc
    obtain_dep ⟨i,hi,ai,bi⟩ := high Z target.1 co ha hb
    have oi := target.1.1.1.mem (co.1 i hi)
    by_cases h : M.mem i R
    · exact KP.mem_irrefl_d kp i (oi.transitive b bi i (small' i ((cap i).mpr ⟨h,co.1 i hi⟩)))
    exact KP.mem_irrefl_d kp i (oi.transitive a ai i (low i ((cut i).mpr ⟨hi,h⟩)))
  rcases KP.ordinal_trichotomy_l kp (hw.isOrdinal kp) size.1.1 with eq | lt | gt
  · exact eq.symm ▸ (show card ν X from ⟨g,inj.1⟩)
  · exact subset_size Z (size.1.1.transitive.memberSubset lt) ⟨g,inj.1⟩
  obtain_dep ⟨h,hh⟩ := size.2.symm zf pairs
  exact (no (compose_size Z ⟨h,hh.1⟩ (ZF.exists_inclusionInjection zf pairs
    ((hw.isOrdinal kp).transitive.memberSubset gt)))).elim

theoremₛ omega_often (hw : M.IsOmega w) : Often_d M w w := by
  refine ⟨fun _ h => h,fun i hi => ?_⟩
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 i hi
  exact ⟨j,hj,s.predecessor_mem⟩

theoremₛ on_sequence (hw : M.IsOmega w)
    (rows : FiniteRows_d pairs w U T) (col : Colored_d M δ Y U T Q)
    (family : Family_d pairs w δ Y H) (lim : Limits_d pairs w D V U H T Q)
    (fn : func J w U) (fr : fin w R) (fg : func g R Y)
    (root : ∀ k p, ent k p J → ∀ x, M.mem x R → ent p x T)
    (apart : ∀ k p l q, ent k p J → ent l q J → k ≠ l → ∀ x, ent p x T → ent q x T → M.mem x R)
    (shared : ∀ k p, ent k p J → OnRoot_d M R Q p g) :
    Cluster_d M w D V J := by
  obtain_dep ⟨S,A,finite,paint,read⟩ := Guardrail.indexed Z fn rows col
  have d : Delta_d pairs w w w S w R := by
    refine ⟨fun _ h => h,omega_often hw,fr,?_,?_⟩
    · intro k hk x hx
      obtain_dep ⟨p,_,kp'⟩ := fn.2.2 k hk
      exact ((read k p kp').1 x).mpr (root k p kp' x hx)
    intro k hk l hl ne x kx lx
    obtain_dep ⟨p,_,kp'⟩ := fn.2.2 k hk
    obtain_dep ⟨q,_,lq⟩ := fn.2.2 l hl
    exact apart k p l q kp' lq ne x (((read k p kp').1 x).mp kx) (((read l q lq).1 x).mp lx)
  have on' k (hk : M.mem k w) : OnRoot_d M R A k g := by
    intro x hx
    obtain_dep ⟨p,_,kp'⟩ := fn.2.2 k hk
    obtain_dep ⟨y,xy,ok⟩ := shared k p kp' x hx
    exact ⟨y,xy,((read k p kp').2 x (root k p kp' x hx) y).2 (fg.output_mem_of_pairMember xy) ok⟩
  obtain_dep ⟨h,hh,fit⟩ := follow Z hw ⟨ZF.omega_cardinal_l pairs zf hw,reflexive_size Z w⟩
    finite paint family d fg on' (fun _ h => h) (reflexive_size Z w)
  refine lim h hh J R fn fr ⟨fun k _ => root k,?_⟩ ?_
  · intro x out
    by_cases hit : ∃ k p, ent k p J ∧ ent p x T
    · obtain_dep ⟨k,p,kp',px⟩ := hit
      refine ⟨k,fn.input_mem_of_pairMember kp',fun l _ kl q lq qx => ?_⟩
      exact out (apart k p l q kp' lq (fun e => KP.mem_irrefl_d (ZF.modelsKP zf) k (e.symm ▸ kl)) x px qx)
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,ho,fun k _ _ p kp' px => hit ⟨k,p,kp',px⟩⟩
  intro k hk p kp' x px
  obtain_dep ⟨y,xy,ok⟩ := fit k hk x (((read k p kp').1 x).mpr px)
  exact ⟨y,xy,((read k p kp').2 x px y).1 ok⟩

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
