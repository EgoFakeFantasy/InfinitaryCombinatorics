import Formalizations.CHBracket.PackingFinite

/-!
# Synchronizing all children over a single earlier condition

A row of A consists of the permitted completions at a node. A
restriction of the earlier part of a child can be made without losing
its membership in that row. Only the earlier part is synchronized.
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
namespace Packing
open Transfer
variable {k B R L N E I D W A H Y X U V Z₀ F G C K J O T Q P M
  p q r s x y z i j a b c t u v n m f g h l e α β γ δ : S.Domain}
variable (π : Filtration S)

set_predicate Possible_d / packPossible_m (k B R L A Y i x a) in S :=
  ⟪∃ q ∈ Y, rd_entry0_sat_l(x,q,A) ∧ restrict_sat_l(k,B,R,L,i,q,a)⟫

set_predicate Built_d / packBuilt_m (k B R L I D A Y F x) in S :=
  ⟪∀ i s U, stamp_sat_l(I,D,F,x,i,s,U) →
    ∀ p ∈ U, level_sat_l(k,B,L,i,p) → rd_entry0_sat_l(p,s,R) →
      ∃ q ∈ Y, rd_entry0_sat_l(x,q,A) ∧ rd_entry0_sat_l(q,p,R)⟫

abbrev Possible (A Y i x a) := Possible_d (S := S) π.k π.B π.R π.L A Y i x a
abbrev Built (I D A Y F x) := Built_d (S := S) π.k π.B π.R π.L I D A Y F x

/-- The two operations used at a nonterminal node. The first one
changes the common prefix of one completed child. The second combines
arbitrary child completions whose prefixes already agree. -/
structure Grafts (N E I D A : S.Domain) : Prop where
  leaf : ∀ x s, S.mem x N → Rd_entry_d x π.k I → Rd_entry_d x s D →
    ∀ p, π.Has p → π.Le p s → Rd_entry_d x p A
  lower : ∀ x y i q a b, S.mem x N → S.mem y N → Rd_entry_d x y E → Rd_entry_d x i I →
    π.Has q → Rd_entry_d y q A → π.Cut i q a → π.Level i b → π.Le b a →
      ∃ r, π.Has r ∧ Rd_entry_d y r A ∧ π.Cut i r b ∧ π.Le r q
  join : ∀ x i s p, S.mem x N → Rd_entry_d x i I → S.mem i π.k → Rd_entry_d x s D →
    π.Level i p → π.Le p s → ∀ T, S.MemberSubset T π.B →
      (∀ y, S.mem y N → Rd_entry_d x y E → Possible π A T i y p) →
      ∃ r, π.Has r ∧ Rd_entry_d x r A ∧ π.Cut i r p ∧
        ∀ q, π.Has q → π.Le q r → ∃ v, π.Has v ∧ π.Le v q ∧
          ∃ t, S.mem t T ∧ π.Le v t

theorem synchronize (hw : S.IsOmega w) (fin : Finite_d (pairing π.z) w N)
    (graft : Grafts π N E I D A) (op : Open_d (S := S) π.B π.R Y)
    (m : S.mem x N) (e : Rd_entry_d x i I) (v : π.Valid i) (l : π.Level i p)
    (dense : ∀ y, S.mem y N → Rd_entry_d x y E → ∀ b, π.Level i b → π.Le b p →
      ∃ q, S.mem q Y ∧ Rd_entry_d y q A ∧ π.Le q b) :
    ∃ a, π.Level i a ∧ π.Le a p ∧
      ∀ y, S.mem y N → Rd_entry_d x y E → Possible π A Y i y a := by
  have z := ZFC.models_zf_l π.z
  have base := ZF.modelsKP z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ V, b := ⟪a ∈ B | level_sat_l(k,B,L,i,a)⟫
  obtainₛ H, h := ⟪y ∈ N | rd_entry0_sat_l(x,y,E)⟫
  obtain ⟨P,d⟩ := KP.kprod_exists_l base H V
  obtainₛ J, f := ⟪u ∈ P | ∃ y a, kpair0_sat_l(u,y,a) ∧ packPossible_sat_l(k,B,R,L,A,Y,i,y,a)⟫
  have r := cut_table base (R := Possible π A Y i) d f
  have t := ZF.finite_subset_l (pairing π.z) z fin
    (show S.MemberSubset H N from fun _ n => ((h _).mp n).1)
  have s : S.MemberSubset V B := fun _ n => ((b _).mp n).1
  obtain ⟨a,u,k',g⟩ := common π.z hw t π.laws.1 s ((b _).mpr ⟨l.1,l⟩) (J := J) (by
    intro y n a c r'
    obtain ⟨j,h'⟩ := (h _).mp n
    have i' := ((b _).mp c).2
    obtain ⟨q,y',l',q'⟩ := dense _ j h' a i' r'
    obtain ⟨z',o⟩ := π.cut v (op.1 _ y')
    have inV := (b _).mpr ⟨o.1.1,o.1⟩
    exact ⟨_,inV,o.2.2 _ i'.1 i' q',(r.2 _ _).mpr ⟨n,inV,q,y',l',o⟩⟩) (by
    intro y n a b' _ m' l' f'
    obtain ⟨j,h'⟩ := (h _).mp n
    obtain ⟨_,_,q,u,y',o⟩ := (r.2 _ _).mp f'
    obtain ⟨z',k',v',w',u'⟩ := graft.lower x y i q a b' m j h' e (op.1 _ u) y' o
      ((b _).mp m').2 l'
    exact (r.2 _ _).mpr ⟨n,m',z',op.2.1 _ u _ k' u',v',w'⟩)
  exact ⟨a,((b _).mp u).2,k',fun y j e' => ((r.2 _ _).mp (g y ((h y).mpr ⟨j,e'⟩))).2.2⟩

end Packing
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
