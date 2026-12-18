import EDMerge

/-! Uniform amalgamation around one arbitrary condition uses the longer of its stem and the common stem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
theoremₛ amalgamate (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
    (paint : Paint_d pairs μ P Y A) (ed : Ed_d M D P Q) (y : M.Domain) :
    Amalgam_d pairs w P Q A y := by
  intro x hx L sub tiny all
  by_cases ne : ∃ p, M.mem p L
  · obtain_dep ⟨p,hp⟩ := ne
    obtain_dep ⟨s,v,c,m,tag,_,yt⟩ := paint.2 p y (all p hp).1
    obtain_dep ⟨_,_,_,_,tg,⟨l,hl,sl⟩,hc,_⟩ := unpack Z ps (sub p hp)
    obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag tg
    obtain_dep ⟨r,u,d,_,tx,⟨n,hn,rn⟩,hd,_⟩ := unpack Z ps hx
    obtainₛ F,ins := ⟪L ∪ {x}⟫
    have fp : M.MemberSubset F P := by
      intro z hz
      rcases (ins z).mp hz with h | rfl
      · exact sub z h
      exact hx
    have ff := ZF.finite_insert_l pairs zf hw tiny ins
    suffices ∃ a, M.mem a P ∧ ∀ z, M.mem z F → ent a z Q by
      obtain_dep ⟨a,ha,low⟩ := this
      exact ⟨a,ha,low x ((ins x).mpr (.inr rfl)),fun z hz => low z ((ins z).mpr (.inl hz))⟩
    have ord' := hw.isOrdinal kp
    by_cases le : M.MemberSubset l n
    · apply merge Z hw ps ed ⟨n,hn,rn⟩ hd fp ff
      intro z hz
      rcases (ins z).mp hz with h | rfl
      · obtain_dep ⟨_,tz,_⟩ := recover Z paint (all z h).1 yt
        exact fits Z ps ed tx tz rn sl le (all z h).2
      exact own D tx
    have ge : M.MemberSubset n l := by
      rcases KP.ordinal_trichotomy_l kp (ord'.mem hl) (ord'.mem hn) with eq | lt | gt
      · exact fun i hi => eq.symm ▸ hi
      · exact (le ((ord'.mem hn).transitive.memberSubset lt)).elim
      exact (ord'.mem hl).transitive.memberSubset gt
    apply merge Z hw ps ed ⟨l,hl,sl⟩ hc fp ff
    intro z hz
    rcases (ins z).mp hz with h | rfl
    · obtain_dep ⟨_,tz,_⟩ := recover Z paint (all z h).1 yt
      exact own D tz
    obtain_dep ⟨a,ha,ax,ap⟩ := (all p hp).2
    exact fits Z ps ed tag tx sl rn ge ⟨a,ha,ap,ax⟩
  exact ⟨x,hx,(pre ed).1 x hx,fun z hz => (ne ⟨z,hz⟩).elim⟩

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
