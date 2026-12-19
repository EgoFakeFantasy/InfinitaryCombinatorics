import MorassIsolated

/-! # A local test for gaps at the old comparisons

Measure gaps using positions in the later ordinary row, without
quantifying over any paths at the new limit. The next comparison
turns each bound by a lower position into a bound by a marked path.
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

set_predicate MarkBound_d / markBound_m (S j z l w) in M :=
  ⟪∃ v ∈ z, ∃ c, Located_d(S,j,v,l,c) ∧ (Same_d(w,c) ∨ w ∈ c)⟫

set_predicate GapLift_d / gapLift_m (D S k a j z l b) in M :=
  ⟪∃ f, Map_d(D,k,l,f) ∧ rd_entry0_sat_l(a,b,f) ∧
    ∀ t ∈ a, ∀ v, rd_entry0_sat_l(t,v,f) → ∀ w ∈ v,
      (∃ s, rd_entry0_sat_l(s,w,f)) ∨ MarkBound_d(S,j,z,l,w)⟫

set_predicate ComparisonGaps_d / comparisonGaps_m (G D h S) in M :=
  ⟪∀ i ∈ h, ∀ j ∈ h, i ∈ j → ∀ x z k a l b,
    Incoming_d(G,i,x,j,z) →
    Located_d(S,i,x,k,a) → Located_d(S,j,z,l,b) →
      GapLift_d(D,S,k,a,j,z,l,b)⟫

namespace ThreadLine
variable (line : ThreadLine Z G D h S u Q)
include line

theoremₛ covered (law : NodeLaws_d G h)
    (yu : M.mem y u) (q₀ : Thread_d G D h S y q)
    (jh : M.mem j h) (m : Recorded_d G j h g) (zy : Rd_entry_d z y g)
    (d : Located_d S j z l b) (e : MarkBound_d S j z l w) :
    Covered_d D Q q l w := by
  obtain ⟨v,vz,c,r,le⟩ := e
  obtain ⟨t,ty,vt⟩ := (law.1 _ jh _ _ _ m zy _ vz).1
  obtain ⟨p,mp,p₀⟩ := line.get (line.nodes.1.transitive _ yu _ ty)
  have s := line.prep.ray line.toStage (line.nodes.2.2 _ yu).1 p₀ q₀ jh m zy vz vt r d
  exact ⟨p,mp,c,b,s,le⟩

theoremₛ recurrent (law : NodeLaws_d G h) (gaps : ComparisonGaps_d G D h S)
    (yu : M.mem y u) (q₀ : Thread_d G D h S y q)
    (ih : M.mem i h) (e : Incoming_d G i x h y)
    (v : Located_d S i x k a) :
    Recurrent_d D h Q q k a := by
  refine ⟨q₀.2 _ _ ⟨i,ih,x,e,v⟩,?_⟩
  intro t th
  have c := (line.nodes.2.2 _ yu).1
  have kh := (line.prep.1.place ih v).1
  have high : ∃ l b, M.mem k l ∧ M.mem t l ∧ Visit_d G h S y l b := by
    rcases line.ord.compare_eq_l Z.1 kh th with rfl|kt|tk
    · obtain ⟨l,b,kl,d⟩ := line.prep.later c line.ord kh
      exact ⟨l,b,kl,kl,d⟩
    · obtain ⟨l,b,tl,d⟩ := line.prep.later c line.ord th
      exact ⟨l,b,line.earlier (line.prep.bounds d).1 tl kt,tl,d⟩
    obtain ⟨l,b,kl,d⟩ := line.prep.later c line.ord kh
    exact ⟨l,b,kl,line.earlier (line.prep.bounds d).1 kl tk,d⟩
  obtain ⟨l,b,kl,tl,j,jh,z,⟨g,n,zy⟩,r⟩ := high
  have ij := (line.prep.1.rows ih jh v r).1.mpr kl
  obtain ⟨f,m,xy⟩ := e
  obtain ⟨p,a₀,xz,_⟩ := line.prep.2.1 _ ih _ jh ij _ _ _ _ _ m n xy zy
  obtain ⟨s,ms,ab,check⟩ := gaps _ ih _ jh ij _ _ _ _ _ _ ⟨p,a₀,xz⟩ v r
  refine ⟨l,(line.prep.1.place jh r).1,tl,b,s,q₀.2 _ _ ⟨j,jh,z,⟨g,n,zy⟩,r⟩,ms,ab,?_⟩
  intro d da c dc w wc
  exact (check d da c dc w wc).imp id (line.covered law yu q₀ jh n zy r)

theoremₛ jumps (law : NodeLaws_d G h) (sites : SplitSites_d G D h S)
    (gaps : ComparisonGaps_d G D h S) : RecurrentJumps_d D h Q := by
  intro q mq t th
  obtain ⟨y,yu,q₀⟩ := line.read mq
  obtain ⟨i,ih,ti,x,e,iso⟩ := (line.nodes.2.2 _ yu).1.isolated Z law line.ord th
  obtain ⟨k,a,v⟩ := line.prep.2.2.2 _ ih _ _ e
  have kh := (line.prep.1.place ih v).1
  obtain ⟨r,s,ir,B,_,_,_,d,_⟩ := sites _ ih _ _ _ v iso
  have ik := line.earlier kh s.predecessor_mem ir
  exact ⟨k,kh,line.earlier kh ik ti,r,a,B,s,d,line.recurrent law gaps yu q₀ ih e v⟩

theoremₛ pauses (law : NodeLaws_d G h) (sites : SplitSites_d G D h S)
    (inc : Inclusions_d D h) (mq : M.mem q Q) : Pauses_d D h q := by
  intro t th
  obtain ⟨y,yu,q₀⟩ := line.read mq
  obtain ⟨i,ih,ti,x,e,iso⟩ := (line.nodes.2.2 _ yu).1.isolated Z law line.ord th
  obtain ⟨k,a,v⟩ := line.prep.2.2.2 _ ih _ _ e
  have ka := q₀.2 _ _ ⟨i,ih,x,e,v⟩
  exact ⟨i,ih,ti,(sites _ ih _ _ _ v iso).pause line.toStage inc q₀.1 ka⟩

end ThreadLine

end InfinitaryCombinatorics.Jensen.Morass
