import MorassLocationClub
import MorassInjectionTable

/-! # Generating a first loss location over a smaller ordinal

An earlier carrier already knows injections for every proper
initial segment. Including that carrier and its table forces a
closed set containing all of κ to meet β in an initial segment.
Once this segment contains the loss threshold it must exhaust β.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in

set_predicate EarlierTable_d / earlierTable_m (A κ β U V J) in M using I :=
  ⟪V ∈ U ∧ Formula.satisfies_subset_iff(β,V) ∧ J ∈ V ∧ InjectionTable_d(κ,β,J) ∧
    ∃ N D R F, Level_d(A,V,N,D,R,F)⟫

theoremₛ EarlierTable_d.initial (tab : EarlierTable_d (pairs Z) A κ β U V J)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (o : M.IsOrdinal β) (kb : M.mem κ β)
    (xu : M.MemberSubset X U) (cl : Shut_d B X)
    (kx : M.MemberSubset κ X) (vx : M.mem V X) (jx : M.mem J X) :
    ∃ δ, M.IsOrdinal δ ∧ ∀ x, M.mem x δ ↔ M.mem x β ∧ M.mem x X := by
  obtain ⟨vu,bv,jv,table,N,D,R,F,g⟩ := tab
  have good := arc.good g
  have read := (arc.read.mp g).2.2.2.2.reads arc.hw good.tr good.well
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  have yv : M.MemberSubset Y V := fun _ m => ((cut _).mp m).2
  have closed := (arc.down g l vu xu cl vx).2.inter good.top.shut cut
  obtain ⟨δ,d⟩ := slice_ex Z β X
  have tr : M.TransitiveSet δ := by
    intro t td a at'
    obtain ⟨tb,tx⟩ := (d t).mp td
    obtain ⟨y,yk,inv⟩ := table.recover good.tr read yv closed
      ((cut _).mpr ⟨jx,jv⟩) tb ((cut _).mpr ⟨tx,bv _ tb⟩) at'
    have my := (cut _).mpr ⟨kx _ yk,bv _ (o.transitive _ kb _ yk)⟩
    exact (d _).mpr ⟨o.transitive _ tb _ at',
      ((cut _).mp (inv Y (sub_id _) yv closed my)).1⟩
  exact ⟨δ,KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
    (fun t m => o.mem ((d _).mp m).1),d⟩

theoremₛ EarlierTable_d.generates (tab : EarlierTable_d (pairs Z) A κ β U V J)
    (arc : Archive Z ω T A) (loc : Location_d (pairs Z) ω A β U L B W E s)
    (lim : M.IsLimitOrdinal β) (kb : M.mem κ β) :
    ∃ q, Generates_d (pairs Z) ω U B s κ q := by
  obtain ⟨p,b,std,c⟩ := loc.select arc.hierarchy lim
  obtainₛ r, ins := ⟪p ∪ {b}⟫
  obtainₛ a, add := ⟪r ∪ {V}⟫
  obtainₛ q, join := ⟪a ∪ {J}⟫
  have fr := ZF.finite_insert_l (pairs Z) Z arc.hw c.fp ins
  have fa := ZF.finite_insert_l (pairs Z) Z arc.hw fr add
  have ju := (arc.good loc.1).tr _ tab.1 _ tab.2.2.1
  have qu : M.MemberSubset q U := by
    intro t m
    rcases (join _).mp m with k|rfl
    · rcases (add _).mp k with l|rfl
      · exact ((ins _).mp l).elim (c.pu t) (fun e => e.symm ▸ c.bu _ c.th.1.1)
      exact tab.1
    exact ju
  have cover : Contains_d B s κ q q U :=
    ⟨sub_comp (lim.1.transitive _ kb) c.bu,qu,qu,c.base.shut,c.top.shut⟩
  refine ⟨q,ZF.finite_insert_l (pairs Z) Z arc.hw fa join,sub_id _,cover,?_⟩
  intro Y hy
  obtain ⟨X,xu,xy,h⟩ := cover.inter Z hy
  have ax : M.MemberSubset a X := fun t m => h.2.1 _ ((join _).mpr (.inl m))
  have rx : M.MemberSubset r X := fun t m => ax _ ((add _).mpr (.inl m))
  have px : M.MemberSubset p X := fun t m => rx _ ((ins _).mpr (.inl m))
  obtain ⟨δ,o,read⟩ := tab.initial arc loc.1 lim.1 kb xu h.2.2.2.1 h.1
    (ax _ ((add _).mpr (.inr rfl))) (h.2.1 _ ((join _).mpr (.inr rfl)))
  have bx : M.MemberSubset β X := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o lim.1 with rfl|db|bd
    · exact fun t m => ((read _).mp m).2
    · have bd := (read _).mpr ⟨c.th.1.1,rx _ ((ins _).mpr (.inr rfl))⟩
      exact (c.th.1.2 δ db (o.transitive _ bd)
        ⟨X,⟨fun t m => ((read _).mp m).2,px,px,h.2.2.2⟩,
          fun t m n => (read _).mpr ⟨m,n⟩⟩).elim
    exact fun t m => ((read _).mp (o.transitive _ bd _ m)).2
  exact sub_comp (std.1.2.2.2 X ⟨bx,px,px,h.2.2.2⟩) xy

end InfinitaryCombinatorics.Jensen.Morass
