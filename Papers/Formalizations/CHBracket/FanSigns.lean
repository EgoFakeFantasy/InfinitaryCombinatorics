import Formalizations.CHBracket.FanDiverge
import Formalizations.CHBracket.FanSchedule

/-!
# Correct answers along every accepted prefix

The set H of positive tests may be new. The schedule was fixed before
it was supplied.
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
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Valid_d / valid_m (p g F V H x) in S using I :=
  ⟪∀ i ∈ V, ∀ j C, rd_entry0_sat_l(i,j,g) → rd_entry0_sat_l(i,C,F) →
    ∀ s ∈ p, Formula.satisfies_isSequenceOfLength_iff(s,j) → s ⊆ x → (s ∈ C ↔ C ∈ H)⟫

set_predicate Kept_d / kept_m (p g F V H x) in S using I :=
  ⟪∃ n ∈ V, ∃ y ∈ p, Formula.satisfies_isSequenceOfLength_iff(y,n) ∧
    Valid_d(p,g,F,V,H,y) ∧ x ⊆ y⟫

end

local_alias "plan" => Schedule pairs w p g F V U
local_alias "valid" => Valid_d pairs p g F V H

include Z

theoremₛ Schedule.root (hw : S.IsOmega w) (v : perf) (d : plan) (H : S.Domain) :
    ∃ o, S.mem o p ∧ (∀ x, ¬ S.mem x o) ∧ Kept_d pairs p g F V H o := by
  obtain ⟨o,e,u⟩ := d.orbit.start
  obtain ⟨z,f,t⟩ := v.2.2.2.1
  obtain rfl := Z.1.eq_of_same_members z o (fun x => ⟨fun m => (t x m).elim,
    fun m => (u x m).elim⟩)
  have l := BinaryTree.length Z hw (d.orbit.sub _ e)
    (YesMetaZFC.SetTheory.Descriptive.ds_empty_fun_l pairs (X := B) t)
  refine ⟨_,f,t,_,e,_,f,l,?_,fun _ h => h⟩
  intro n _ m _ w _ y _ ly sub
  exact (t n (shorter Z ly l sub n (d.lt _ _ w))).elim

theoremₛ Schedule.prolong (hw : S.IsOmega w) (v : perf) (d : plan)
    (r : S.mem n V) (a : Rd_entry_d n m g) (b : Rd_entry_d n C F)
    (x' : S.mem x p) (lx : S.IsSequenceOfLength pairs x n) (u : valid x)
    (y' : S.mem y p) (ly : S.IsSequenceOfLength pairs y m)
    (xy : S.MemberSubset x y) (answer : S.mem y C ↔ S.mem C H) : valid y := by
  intro i hi j D c e s hs ls sy
  have sub := v.2.2.1.1
  have o := hw.isOrdinal kp
  rcases KP.ordinal_trichotomy_l kp (o.mem (d.orbit.sub _ hi)) lx.1 with rfl|w|w
  · obtain rfl := d.jump _ _ _ a c
    obtain rfl := d.test _ _ _ b e
    obtain rfl := same_height Z hw v.2.1 (sub _ hs) (sub _ y') ls ly sy
    exact answer
  · exact u i hi j D c e s hs ls (initial Z hw v.2.1 (sub _ hs) (sub _ x') ls lx
      (d.orbit.prior _ r i hi w j c)
      (BinaryTree.comparable Z hw v.2.1 (sub _ hs) (sub _ x') (sub _ y') sy xy))
  have im := shorter Z ls ly sy i (d.lt _ _ c)
  exact (KP.mem_irrefl_d kp i (d.orbit.prior _ hi n r w m a i im)).elim

theoremₛ Schedule.double (hw : S.IsOmega w) (v : perf) (d : plan)
    (r : S.mem n V) (a : Rd_entry_d n m g) (b : Rd_entry_d n C F)
    (x' : S.mem x p) (lx : S.IsSequenceOfLength pairs x n) (u : valid x) :
    ∃ y z, S.mem y p ∧ S.mem z p ∧ S.IsSequenceOfLength pairs y m ∧
      S.IsSequenceOfLength pairs z m ∧ S.MemberSubset x y ∧ S.MemberSubset x z ∧
      y ≠ z ∧ valid y ∧ valid z := by
  obtain ⟨E,l,h⟩ := d.split _ _ _ a b
  obtain ⟨pos,neg⟩ := h x x' lx
  have get : ∃ y z, S.mem y E ∧ S.mem z E ∧ S.MemberSubset x y ∧ S.MemberSubset x z ∧ y ≠ z ∧
      (S.mem y C ↔ S.mem C H) ∧ (S.mem z C ↔ S.mem C H) := by
    by_cases i : S.mem C H
    · obtain ⟨y,hy,z,hz,xy,xz,ne,s,t⟩ := pos
      exact ⟨y,z,hy,hz,xy,xz,ne,iff_of_true s i,iff_of_true t i⟩
    obtain ⟨y,hy,z,hz,xy,xz,ne,s,t⟩ := neg
    exact ⟨y,z,hy,hz,xy,xz,ne,iff_of_false s i,iff_of_false t i⟩
  obtain ⟨y,z,hy,hz,xy,xz,ne,s,t⟩ := get
  obtain ⟨j,ly⟩ := (l _).mp hy
  obtain ⟨k,lz⟩ := (l _).mp hz
  exact ⟨y,z,j,k,ly,lz,xy,xz,ne,
    Schedule.prolong Z hw v d r a b x' lx u j ly xy s,
    Schedule.prolong Z hw v d r a b x' lx u k lz xz t⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
