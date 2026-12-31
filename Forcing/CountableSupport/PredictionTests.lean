import EscapeDigit

/-! A uniform finite-support test for eventual difference, bounded matches and localization. No closure of the choices under new countable sequences is required. -/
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
section
variable (M : Structure.{u})

/-- At level d, an opponent specifies a set of forbidden values
for each input n. A legal set must leave an available digit. -/
set_predicate Alphabet_d / alphabet_m (w A) in M :=
  ⟪∀ d ∈ w, ∀ n ∈ w, (∃ y, Bounding.mark_sat_l(A,d,n,y)) ∧
    ∀ y, Bounding.mark_sat_l(A,d,n,y) → ∃ x ∈ w, x ∉ y⟫

/-- A relation from a cofinal set of indices to conditions.
It can have many attachments at a single index. -/
set_predicate Flood_d / flood_m (κ D f) in M :=
  ⟪∀ a ∈ κ, ∃ i ∈ κ, a ∈ i ∧ ∃ p ∈ D, entry_sat_l(i,p,f)⟫

set_predicate Shields_d / shields_m (w κ b t P L D V f n y q) in M :=
  ⟪∀ i ∈ κ, ∀ p ∈ D, entry_sat_l(i,p,f) →
    ∀ r ∈ D, entry_sat_l(r,q,V) → entry_sat_l(r,p,V) →
      ∀ x ∈ w, Says_d(b,t,P,L,D,V,i,n,x,r) → x ∈ y⟫

set_predicate Move_d / move_m (w κ b t P L D V A f d n q) in M :=
  ⟪∃ y, Bounding.mark_sat_l(A,d,n,y) ∧ Shields_d(w,κ,b,t,P,L,D,V,f,n,y,q)⟫

set_predicate Controls_d / controls_m (w κ b t P L D V A f d k) in M :=
  ⟪∀ n ∈ w, k ∈ n → ∀ r ∈ D, ∃ q ∈ D,
    entry_sat_l(q,r,V) ∧ Move_d(w,κ,b,t,P,L,D,V,A,f,d,n,q)⟫

/-- This is a ground statement about all dense tables of legal
responses. In the extension it supplies one tail per opponent. -/
set_predicate Resists_d / resists_m (w κ b t P L D V A) in M :=
  ⟪∀ d ∈ w, ∀ k ∈ w, ∀ f, Flood_d(κ,D,f) → ¬ Controls_d(w,κ,b,t,P,L,D,V,A,f,d,k)⟫
end

theoremₛ says_down (O : order D V D) (hp : M.mem p D) (hq : M.mem q D)
    (qp : ent q p V) (say : says b t P L D V i n x p) : says b t P L D V i n x q := by
  obtain_dep ⟨z,hz,word',u,hu,tag,pu⟩ := say
  exact ⟨z,hz,word',u,hu,tag,O.trans _ _ _ hq hp hu qp pu⟩

theoremₛ says_lift (sub : Complete_d M B R D V) (hp : M.mem p B)
    (say : says b t P L B R i n x p) : says b t P L D V i n x p := by
  obtain_dep ⟨z,hz,word',u,hu,tag,pu⟩ := say
  exact ⟨z,hz,word',u,sub.1 _ hu,tag,(sub.2.1 _ hp _ hu).mpr pu⟩

theoremₛ move_down (O : order D V D) (hp : M.mem p D) (hq : M.mem q D)
    (qp : ent q p V) (hit : Move_d M w κ b t P L D V A f d n p) :
    Move_d M w κ b t P L D V A f d n q := by
  obtain_dep ⟨y,my,ok⟩ := hit
  exact ⟨y,my,fun i hi a ha ia r hr rq =>
    ok i hi a ha ia r hr (O.trans _ _ _ hr hq hp rq qp)⟩

/-- When enough attachments already lie in the prefix, project
each response separately and leave its parameter set untouched. -/
theoremₛ restrict_controls (O : order D V D) (link : Row_link_d pairs α B R D V)
    (control : Controls_d M w κ b t P L D V A f d k) :
    Controls_d M w κ b t P L B R A f d k := by
  intro n hn kn p hp
  obtain_dep ⟨q,hq,qp,y,my,ok⟩ := control n hn kn p (link.mem _ hp)
  obtain_dep ⟨a,ha,rest⟩ := link.restrict q hq
  have self : M.IsRestrictionOf pairs p p α :=
    ⟨(link.rows _ hp).graph,fun l s => ⟨fun e => ⟨(link.rows _ hp).domain l s e,e⟩,And.right⟩⟩
  refine ⟨a,ha,link.mono _ _ _ _ hq (link.mem _ hp) rest self qp,y,my,?_⟩
  intro i hi u hu iu r hr ra ru x hx say
  obtain_dep ⟨s,sp⟩ := row_splice_exists_l M zf α r q
  obtain ⟨hs,sq,sr⟩ := link.splice q a r s hq rest hr ra sp
  exact ok i hi u (link.mem _ hu) iu s hs sq
    (O.trans _ _ _ hs (link.mem _ hr) (link.mem _ hu) sr ((link.order _ _ hr hu).mpr ru))
    x hx (says_down O (link.mem _ hr) hs sr (says_lift (of_link Z link) hr say))

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
