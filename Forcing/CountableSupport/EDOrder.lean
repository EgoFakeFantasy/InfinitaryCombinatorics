import EDAbsolute

/-! The order remembers indices by inclusion. New digits avoid precisely the promises made by the weaker condition. -/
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
section
variable (M : Structure.{u})
set_predicate Graph_d / graph_m (p n y) in M :=
  ⟪∃ s v c, Matrix.triple_sat_l(p,s,v,c) ∧ entry_sat_l(n,y,s)⟫

set_predicate Avoid_d / avoid_m (D p n y) in M :=
  ⟪∀ j g, Uses_d(p,j) → entry_sat_l(j,g,D) → ¬ entry_sat_l(n,y,g)⟫

set_predicate Below_d / below_m (D x p) in M :=
  ⟪(∀ n y, Graph_d(p,n,y) → Graph_d(x,n,y)) ∧
    (∀ j, Uses_d(p,j) → Uses_d(x,j)) ∧
    ∀ n y, Graph_d(x,n,y) → Graph_d(p,n,y) ∨ Avoid_d(D,p,n,y)⟫

set_predicate Ed_d / ed_m (D P Q) in M :=
  ⟪(∀ u ∈ Q, ∃ p q, kpair_sat_l(u,p,q)) ∧
    ∀ x p, entry_sat_l(x,p,Q) ↔ x ∈ P ∧ p ∈ P ∧ Below_d(D,x,p)⟫
end

theoremₛ graph_iff (tag : key p s v c) : Graph_d M p n y ↔ ent n y s := by
  constructor
  · rintro ⟨r,u,d,tag',ny⟩
    obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag tag'
    exact ny
  exact fun ny => ⟨s,v,c,tag,ny⟩

include Z in
theoremₛ make_order (D P : M.Domain) : ∃ Q, Ed_d M D P Q := by
  obtainₛ Q,rel,law := ⟪x, p ∈ P | Below_d(D,x,p)⟫ using pairs
  exact ⟨Q,rel.1,law⟩

theoremₛ pre (ed : Ed_d M D P Q) : Preord_d M P Q := by
  constructor
  · exact fun x hx => (ed.2 x x).mpr ⟨hx,hx,(fun _ _ h => h),
      (fun _ h => h),fun _ _ h => Or.inl h⟩
  intro x p q hx _ hq xp pq
  have a := ((ed.2 x p).mp xp).2.2
  have d := ((ed.2 p q).mp pq).2.2
  refine (ed.2 x q).mpr ⟨hx,hq,(fun i y h => a.1 i y (d.1 i y h)),
    (fun j h => a.2.1 j (d.2.1 j h)),?_⟩
  intro n y ny
  rcases a.2.2 n y ny with py | ok
  · exact d.2.2 n y py
  exact .inr fun j g jg => ok j g (d.2.1 j jg)

theoremₛ root (hw : M.IsOmega w) (big : M.MemberSubset w θ)
    (ps : Stock_d pairs w μ θ P Y) (empty : ∀ x, ¬ M.mem x b)
    (tag : key o b b b) : M.mem o P := by
  obtain_dep ⟨e,he,ew⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members e b (fun x =>
    ⟨fun h => (he x h).elim, fun h => (empty x h).elim⟩)
  subst e
  have emp (X : M.Domain) : func b b X :=
    ⟨⟨fun x hx => (empty x hx).elim,fun _ _ _ ⟨x,_,hx⟩ => (empty x hx).elim⟩,
      fun i => ⟨fun h => (empty i h).elim,fun ⟨_,x,_,hx⟩ => (empty x hx).elim⟩,fun x hx => (empty x hx).elim⟩
  exact pack Z ps tag ⟨b,ew,emp w⟩ (big b ew) ew (emp μ)

theoremₛ top (ed : Ed_d M D P Q) (ho : M.mem o P) (empty : ∀ x, ¬ M.mem x b)
    (tag : key o b b b) : Top_d (M := M) P Q o := by
  have no (j) : ¬ Uses_d M o j := by
    rintro ⟨i,ij⟩
    obtain ⟨v,_,hv⟩ := (position_iff tag).mp ij
    exact empty v hv
  refine ⟨ho,fun x hx => (ed.2 x o).mpr ⟨hx,ho,?_,fun j hj => (no j hj).elim,
    fun _ _ _ => .inr fun j _ hj => (no j hj).elim⟩⟩
  intro n y ny
  obtain ⟨v,_,hv⟩ := (graph_iff tag).mp ny
  exact (empty v hv).elim

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
