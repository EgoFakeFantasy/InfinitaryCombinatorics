import MorassTwoClockReflection
import MorassTwoClockTrace

/-! # Cofinalities and continuity of the reflected endpoints

At any limit time j every index from the j-th plan row occurred
earlier. The corresponding endpoint therefore has a permanent
gap and an internal sequence of canonical cuts at this very level.
No regularity or uncountable cofinality of j is required.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate EndpointProfiles_d / morassTwoEndpointProfiles_m (C κ F ξ d q p S) in M using I :=
  ⟪EndpointTable_d(C,κ,F,ξ,q,p,S) ∧
    (∀ j b s f, rd_entry0_sat_l(j,b,p) → rd_entry0_sat_l(j,s,S) →
      Stem_d(F,κ,ξ,d,b,f) → HitsMarks_d(s,f)) ∧
    (∀ i j a b r s m n, rd_entry0_sat_l(i,a,p) → rd_entry0_sat_l(j,b,p) →
      rd_entry0_sat_l(i,r,S) → rd_entry0_sat_l(j,s,S) → Map_d(C,i,j,m) →
      StemLeg_d(F,κ,ξ,d,a,b,n) → EndpointSquare_d(m,r,s,n)) ∧
    ∀ j b s δ, rd_entry0_sat_l(j,b,p) → rd_entry0_sat_l(j,s,S) →
      Formula.satisfies_isLimitOrdinal_iff(j) → Formula.satisfies_isCofinality_iff(δ,j) →
      LongMarks_d(δ,F,b,s)⟫

end

namespace ClockEndpoints
variable (w₀ : ClockEndpoints Z κ θ γ Γ C F N ξ d g q p)
include w₀

theoremₛ long_marks (h : EndpointRow_d C κ F ξ q p j s)
    (jb : Rd_entry_d j b p) (lim : M.IsLimitOrdinal j)
    (cf : M.IsCofinality (pairs Z) δ j) : LongMarks_d (pairs Z) δ F b s := by
  have st := w₀.ctx.st
  have n := w₀.ctx.ξn
  have bn := st.down n (w₀.clock.1.fn.bound_l jb).2
  have cover := w₀.clock.coverage w₀.ctx.long.1.1 w₀.leg (stem_family st n w₀.leg)
  have lb := (cover _ _ (.inl jb) lim).1
  have ok := w₀.plan.2.2.1.1.mem w₀.plan.1.predecessor_mem
  have cb := w₀.clock.section_cf Z ok jb lim lb cf
  obtain ⟨b',_,_,_,e,_,v,u⟩ := h
  have eq : b' = b := w₀.clock.1.eq e jb
  subst b'
  have gaps : PermanentMarks_d F b s := by
    intro i x ix
    obtain ⟨_,_,il,ly,edge⟩ := u.2 _ _ ix
    exact w₀.clock.permanent w₀.ctx w₀.plan jb lim lb ⟨_,_,v,il⟩ ly edge
  refine ⟨lb,cb,gaps,?_⟩
  intro i x ix
  obtain ⟨_,_,_,_,edge⟩ := u.2 _ _ ix
  exact (gaps _ _ ix).profile st bn lb (st.pts n edge).1 cb

theoremₛ profiles (tab : EndpointTable_d C κ F ξ q p S) (hits : HitsMarks_d q d) :
    EndpointProfiles_d (pairs Z) C κ F ξ d q p S := by
  refine ⟨tab,?_,?_,fun _ _ _ _ jb e => w₀.long_marks ((tab.2 _ _).mp e) jb⟩
  · intro j b s f jb js v
    obtain ⟨_,h,all⟩ := w₀.row (w₀.clock.1.fn.bound_l jb).1
    obtain rfl := w₀.unique h ((tab.2 _ _).mp js)
    exact all _ _ jb v
  intro i j a b r s m n ia jb ir js leg step
  obtain ⟨_,_,_,_,e,ci,f',u⟩ := (tab.2 _ _).mp ir
  obtain ⟨_,_,_,_,h,_,g',v⟩ := (tab.2 _ _).mp js
  obtain rfl := w₀.clock.1.eq e ia
  obtain rfl := w₀.clock.1.eq h jb
  have last := w₀.plan.1.predecessor_mem
  obtain ⟨_,ck⟩ := w₀.plan.2.2.2
  exact u.between v w₀.ctx w₀.leg hits (w₀.plan.2.2.1.arrow last ci ck f')
    (w₀.plan.2.2.1.product last leg g' f') (w₀.clock.1.fn.bound_l jb).2 step

end ClockEndpoints

end InfinitaryCombinatorics.Jensen.MorassTwo
