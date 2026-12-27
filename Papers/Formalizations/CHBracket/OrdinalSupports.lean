import Formalizations.CHBracket.OrdinalProjections

/-!
# Countable support on the quotient

At a nonempty stage, every code has a sequence in the stage whose
strict bounds are earlier stages containing the code. A padding point
also handles the empty support.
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

variable {κ X Y A B R Q : S.Domain}
variable {D V E F G H L i j p q r a b : S.Domain}
variable {w : S.Domain}

namespace Cuts

set_predicate Bound_d / bound_m (w i f a) in S :=
  ⟪∀ n ∈ w, ∀ t ∈ i, rd_entry0_sat_l(n,t,f) → t ∈ a⟫

set_predicate Tall_d / tall_m (w k) in S :=
  ⟪∀ f, fn0_sat_l(w,k,f) → ∃ a ∈ k, Bound_d(w,k,f,a)⟫

set_predicate Support_d / support_m (w k B L) in S :=
  ⟪∀ i ∈ k, ∀ z ∈ i, ∀ p ∈ B, rd_entry0_sat_l(i,p,L) →
    ∃ f, fn0_sat_l(w,i,f) ∧ ∀ a ∈ i, Bound_d(w,i,f,a) → rd_entry0_sat_l(a,p,L)⟫

theorem bound_delta {n} (w i f a : Term n) : (bound_m w i f a).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.mem ..)

include Z

theoremₛ tall (lt : Inaccessible_d pairs κ) (wk : S.mem w κ) : Tall_d (S := S) w κ := by
  intro f e
  have fn := fn0_function_l kp e
  obtain ⟨Y,g⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have sub : S.MemberSubset Y κ := by
    intro y m
    obtain ⟨_,t⟩ := (g y).mp m
    exact fn.output_mem_of_pairMember t
  obtain ⟨id,h⟩ := ZF.exists_identityBijection zf pairs w
  obtain ⟨a,u,t⟩ := regular_cut Z lt.2.1 wk sub
    (small_range Z (lt.2.1.1.1.mem wk) ⟨id,h.1⟩ fn.1 fn.2.1 g)
  exact ⟨a,u,fun n _ y _ m => t _ ((g y).mpr ⟨n,m⟩)⟩

theoremₛ pad (u : S.mem a i) (sub : S.MemberSubset X i) (b : S.CardinalLessOrEqual pairs X w) :
    ∃ f, Fn0_d w i f ∧ ∀ y, S.mem y X → ∃ n, S.mem n w ∧ Rd_entry_d n y f := by
  obtain ⟨g,h,j⟩ := b
  obtain ⟨Y,e⟩ := ZF.exists_range_of_setFunction zf pairs h.1 h.2.1
  obtainₛ f,fn,t := ⟪n ∈ w ↦ y ∈ i | entry_sat_l(y,n,g) ∨ (n ∉ Y ∧ y = a)⟫ using pairs
  case total =>
    intro n _
    by_cases m : S.mem n Y
    · obtain ⟨x,d⟩ := (e n).mp m
      exact ⟨x,.inl d⟩
    exact ⟨a,.inr ⟨m,rfl⟩⟩
  case unique =>
    rintro n _ x y (s|⟨s,rfl⟩) (r|⟨r,rfl⟩)
    · exact j _ _ _ s r
    · exact (r ((e _).mpr ⟨_,s⟩)).elim
    · exact (s ((e _).mpr ⟨_,r⟩)).elim
    rfl
  case bound =>
    rintro n x _ (l|⟨_,rfl⟩)
    · exact sub _ ((h.2.1 _).mpr ⟨_,l⟩)
    exact u
  refine ⟨f,fn0_of_function_l kp fn,fun y m => ?_⟩
  obtain ⟨n,a',l⟩ := h.2.2 _ m
  exact ⟨n,a',(t _ _).mpr ⟨a',.inl l⟩⟩

end Cuts

open Cuts
namespace Run
variable (P : Run S κ) (h : P.Row κ D V)
    (C : Presentation (pairing P.z) κ D V P.F B R L F)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
include C h

theorem supports : Support_d (S := S) P.ω κ B L := by
  intro i ik z zi a _ l
  obtain ⟨X,Y,t⟩ := P.initial h ik
  obtain ⟨p,hp,u⟩ := P.from_level C t l
  obtain ⟨T,dom,sm⟩ := P.it.2.1 i X t.1 p hp
  have row := (P.stable t).1.rows p hp
  have s : S.MemberSubset T i := by
    intro x hx
    obtain ⟨y,d⟩ := (dom x).mp hx
    exact row.domain _ _ d
  obtain ⟨f,fn,g⟩ := Cuts.pad P.z zi s sm
  refine ⟨f,fn,fun j ji b => ?_⟩
  obtain ⟨Q,H,r⟩ := P.initial h (P.ordinal.transitive _ ik _ ji)
  have link := P.linked r t ((P.ordinal.mem ik).transitive.memberSubset ji)
  obtain ⟨q,m,d⟩ := link.restrict _ hp
  have self : S.IsRestrictionOf I p p j := by
    refine ⟨row.graph,fun x y => ⟨fun xy => ⟨?_,xy⟩,And.right⟩⟩
    obtain ⟨n,wn,v⟩ := g x ((dom _).mpr ⟨_,xy⟩)
    exact b _ wn _ (row.domain _ _ xy) v
  exact P.on_level C (P.ordinal.transitive _ ik _ ji) r (d.eq P.z.1 self ▸ m) u

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
