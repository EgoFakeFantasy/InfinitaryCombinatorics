import Formalizations.CHBracket.RowCardinality
import BasisUnion

/-!
# Small sets of representatives of the preorder

One representative from every class of mutually stronger conditions
suffices. This also handles the collapse to 1, where two compatible
conditions need not be comparable and separativity would fail.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Reps_d / reps_m (κ B R E) in S using I :=
  ⟪E ⊆ B ∧ smallSet_sat_l(κ,E) ∧
    ∀ p ∈ B, ∃ q ∈ E, entry_sat_l(p,q,R) ∧ entry_sat_l(q,p,R)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Few_d / few_m (κ B R) in S using I :=
  ⟪∃ E, reps_sat_l(κ,B,R,E)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate FewAt_d / fewAt_m (κ F G i) in S using I :=
  ⟪∀ B R, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) → few_sat_l(κ,B,R)⟫

include Z

theoremₛ Reps_d.basis {E} (h : Reps_d pairs κ B R E) :
    ∃ μ, S.mem μ κ ∧ Basis_d pairs B R μ E := by
  obtain ⟨a,s,u⟩ := h.2.1
  refine ⟨a,s,h.1,u,fun p hp => ?_⟩
  obtain ⟨q,m,_,t⟩ := h.2.2 p hp
  have k := h.1 q m
  exact ⟨q,⟨k,fun e => KP.mem_irrefl_d kp B (e ▸ k),t⟩,m⟩

theoremₛ representatives {n} (o : S.IsOrdinal κ) (size : SmallSet_d pairs κ X)
    (φ : BinarySchema n) (ρ : Env S n) (P : S.Domain → S.Domain → Prop)
    (read : ∀ t p, φ.denote ρ t p ↔ P t p)
    (codes : ∀ p, S.mem p B → ∃ t, S.mem t X ∧ P t p)
    (agree : ∀ p q t, S.mem p B → S.mem q B → P t p → P t q → Entry_d S p q R) :
    Few_d pairs κ B R := by
  obtain ⟨W,un⟩ := KP.exists_unionOfTwo kp X B
  obtain ⟨A,_,rel⟩ := ZF.exists_setRelationOn_of_denote zf pairs φ ρ W
  obtainₛ Y, sub := ⟪t ∈ X | ∃ p ∈ B, entry_sat_l(t,p,A)⟫
  obtain ⟨G,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := Y) (Y := B) (by
    intro t ht
    obtain ⟨_,p,hp,u⟩ := (sub t).mp ht
    exact ⟨p,hp,((rel t p).mp u).2.2⟩)
  obtain ⟨E,r⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sm := SmallSet_d.subset Z size (show S.MemberSubset Y X from fun _ h => ((sub _).mp h).1)
  refine ⟨E,?_,SmallSet_d.image Z o sm fn.1 fn.2.1 r,fun p hp => ?_⟩
  · intro q hq
    obtain ⟨_,u⟩ := (r q).mp hq
    exact fn.output_mem_of_pairMember u
  obtain ⟨t,ht,h⟩ := codes p hp
  have tp := (rel t p).mpr ⟨(un t).mpr (.inl ht),(un p).mpr (.inr hp),(read _ _).mpr h⟩
  obtain ⟨q,hq,tq⟩ := fn.2.2 t ((sub t).mpr ⟨ht,p,hp,tp⟩)
  have g := (read t q).mp (law t q tq)
  exact ⟨q,(r q).mpr ⟨t,tq⟩,agree p q t hp hq h g,agree q p t hq hp g h⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
