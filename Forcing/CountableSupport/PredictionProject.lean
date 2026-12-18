import PredictionAntichain

/-! Project all attachments together when a small family of guards is predense in the full order. -/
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
def Early (M : Structure.{u}) (w κ b t P L D V A f d k B R : M.Domain) : Prop :=
  ∀ n, M.mem n w → M.mem k n → ∀ p, M.mem p B → ∃ q, M.mem q B ∧
    Entry_d M q p R ∧ Move_d M w κ b t P L D V A f d n q

theoremₛ early (O : order D V D) (sub : Complete_d M B R D V)
    (incl : M.MemberSubset S B)
    (pick : ∀ n, M.mem n w → M.mem k n → ∀ p, M.mem p D →
      ∃ q, M.mem q S ∧ cmp D V D p q ∧ Move_d M w κ b t P L D V A f d n q) :
    Early M w κ b t P L D V A f d k B R := by
  intro n hn kn p hp
  obtain_dep ⟨q,hq,pq,m⟩ := pick n hn kn p (sub.1 _ hp)
  have qb := incl _ hq
  obtain_dep ⟨r,rp,rq⟩ := (sub.2.2.1 _ hp _ qb).mp pq
  exact ⟨r,rp.1,rp.2.2,move_down O (sub.1 _ qb) (sub.1 _ rp.1)
    ((sub.2.1 _ rp.1 _ qb).mpr rq) m⟩

theoremₛ restrict_flood (link : Row_link_d pairs α B R D V) (bad : Flood_d M κ D f) :
    ∃ g, Flood_d M κ B g ∧ ∀ i p, ent i p g →
      ∃ q, M.mem q D ∧ ent i q f ∧ M.IsRestrictionOf pairs p q α := by
  obtainₛ X,un := ⟪κ ∪ B⟫
  obtainₛ g,_g,edge := ⟪i, p ∈ X | ∃ q ∈ D, entry_sat_l(i,q,f) ∧
    Formula.satisfies_isRestriction_iff(p,q,α)⟫ using pairs
  refine ⟨g,?_,fun i p ip => ((edge i p).mp ip).2.2⟩
  intro a ha
  obtain_dep ⟨i,hi,ai,q,hq,iq⟩ := bad a ha
  obtain_dep ⟨p,hp,res⟩ := link.restrict q hq
  exact ⟨i,hi,ai,p,hp,(edge i p).mpr ⟨(un _).mpr (.inl hi),(un _).mpr (.inr hp),q,hq,iq,res⟩⟩

theoremₛ project (O : order D V D) (link : Row_link_d pairs α B R D V)
    (bad : Flood_d M κ D f) (short : Early M w κ b t P L D V A f d k B R) :
    ∃ g, Flood_d M κ B g ∧ Controls_d M w κ b t P L B R A g d k := by
  obtain_dep ⟨g,hg,back⟩ := restrict_flood Z link bad
  refine ⟨g,hg,fun n hn kn p hp => ?_⟩
  obtain_dep ⟨q,hq,qp,y,my,ok⟩ := short n hn kn p hp
  refine ⟨q,hq,qp,y,my,fun i hi u hu iu r hr rq ru x hx say => ?_⟩
  obtain_dep ⟨v,hv,iv,rest⟩ := back i u iu
  obtain_dep ⟨s,sp⟩ := row_splice_exists_l M zf α r v
  obtain ⟨hs,sv,sr⟩ := link.splice v u r s hv rest hr ru sp
  exact ok i hi v hv iv s hs (O.trans _ _ _ hs (link.mem _ hr) (link.mem _ hq) sr
    ((link.order _ _ hr hq).mpr rq)) sv x hx
    (says_down O (link.mem _ hr) hs sr (says_lift (of_link Z link) hr say))

include Z in
theoremₛ above (lim : M.IsLimitOrdinal γ) (a : M.mem α γ) (c : M.mem β γ) :
    ∃ i, M.mem i γ ∧ M.mem α i ∧ M.mem β i := by
  rcases KP.ordinal_trichotomy_l kp (lim.1.mem a) (lim.1.mem c) with e | ac | ca
  · obtain_dep ⟨i,hi,ai⟩ := lim.2.2 α a
    exact ⟨i,hi,ai,e ▸ ai⟩
  · obtain_dep ⟨i,hi,bi⟩ := lim.2.2 β c
    exact ⟨i,hi,(lim.1.mem hi).transitive β bi α ac,bi⟩
  obtain_dep ⟨i,hi,ai⟩ := lim.2.2 α a
  exact ⟨i,hi,ai,(lim.1.mem hi).transitive α ai β ca⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
