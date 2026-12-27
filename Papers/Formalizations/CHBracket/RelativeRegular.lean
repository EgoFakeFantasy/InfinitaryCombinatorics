import Formalizations.CHBracket.RelativeMeet

/-!
# Regularity in the ambient structure

Intersect complements of singletons to obtain the tail at each ordinal.
The intersection of the tails along a short cofinal map would be empty.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Source
variable (W : Source (S := S) κ)

theorem tail {a} (m : S.mem a κ) :
    ∃ A, S.mem A W.D ∧ ∀ x, S.mem x A ↔ S.mem x κ ∧ ¬ S.mem x a := by
  have Z := W.zf
  let I := kp_pair_l W.kp
  let L := W.D
  obtainₛ f, ff, spec := ⟪i ∈ a ↦ r ∈ L | ∀ x, x ∈ r ↔ x ∈ κ ∧ x ≠ i⟫ using I
  case unique =>
    intro i hi r s h k
    exact Z.1.eq_of_same_members _ _ fun x => (h x).trans (k x).symm
  case bound =>
    intro i r hi h
    obtain ⟨s,u,v⟩ := W.omit_point (W.ord.transitive _ m _ hi)
    have eq := Z.1.eq_of_same_members r s (fun x => (h x).trans (v x).symm)
    exact eq.symm ▸ u
  case total =>
    intro i hi
    obtain ⟨s,_,r⟩ := W.omit_point (W.ord.transitive _ m _ hi)
    exact ⟨s,r⟩
  obtain ⟨C,k,t⟩ := W.meet m (fn0_of_function_l W.kp ff)
  refine ⟨C,k,fun x => (t x).trans (and_congr_right fun b => ?_)⟩
  constructor
  · intro h hx
    obtain ⟨r,_,u⟩ := ff.2.2 _ hx
    exact (((((spec _ _).mp u).2 x).mp (h x hx r u)).2) rfl
  intro h i hi r e
  exact (((spec _ _).mp e).2 x).mpr ⟨b,fun q => h (q ▸ hi)⟩

theorem bounds {a f} (m : S.mem a κ) (g : Fn0_d a κ f) :
    ∃ C, S.mem C W.D ∧ ∀ x, S.mem x C → ∀ i y, Rd_entry_d i y f → ¬ S.mem x y := by
  have Z := W.zf
  let I := kp_pair_l W.kp
  let L := W.D
  obtainₛ t, tt, spec := ⟪i ∈ a ↦ r ∈ L |
    ∀ x, x ∈ r ↔ x ∈ κ ∧ ¬ ∃ y, Rd_entry_d(i,y,f) ∧ x ∈ y⟫ using I
  case unique =>
    intro i hi r s h k
    exact Z.1.eq_of_same_members _ _ fun x => (h x).trans (k x).symm
  case bound =>
    intro i r hi h
    obtain ⟨y,hy,e⟩ := g.2.1 i hi
    obtain ⟨s,u,v⟩ := W.tail hy
    have eq : r = s := by
      apply Z.1.eq_of_same_members
      intro x
      rw [h x,v x]
      refine and_congr_right fun _ => not_congr ⟨?_,fun j => ⟨_,e,j⟩⟩
      rintro ⟨w,t,b⟩
      exact g.2.2 i hi w (g.bound_l t).2 y hy t e ▸ b
    exact eq.symm ▸ u
  case total =>
    intro i hi
    obtainₛ r, hr := ⟪x ∈ κ | ¬ ∃ y, Rd_entry_d(i,y,f) ∧ x ∈ y⟫
    exact ⟨r,hr⟩
  obtain ⟨C,k,b⟩ := W.meet m (fn0_of_function_l W.kp tt)
  refine ⟨_,k,fun x hx i y e j => ?_⟩
  have mi := (g.bound_l e).1
  obtain ⟨r,_,u⟩ := tt.2.2 _ mi
  have c := ((b x).mp hx).2 i mi r u
  exact ((((spec _ _).mp u).2 x).mp c).2 ⟨_,e,j⟩

theorem regular : S.IsRegularCardinal (kp_pair_l W.kp) κ := by
  have l := limit W.zf W.start
  refine ⟨W.card,l.hasCofinalOrdinalSequence_self W.zf _,?_⟩
  rintro a ⟨f,h⟩
  rcases KP.ordinal_trichotomy_l W.kp W.ord h.isIncreasing.1.1.1 with e|e|e
  · exact .inl e
  · exact .inr e
  obtain ⟨C,m,k⟩ := W.bounds e (fn0_of_function_l W.kp h.isSetFunctionFromTo)
  obtain ⟨x,t⟩ := W.positive m
  obtain ⟨r,u,v⟩ := h.isLimit.2.2
  obtain ⟨y,n,j⟩ := (v x).mp ((W.internal _ m).2 x t)
  obtain ⟨i,b⟩ := (u _).mp n
  exact False.elim (k x t i y b j)

end Source
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
