import MorassTwoMatchStep
import MorassTwoCofinalMarks

/-! # Schedules compatible with an ordinary projection

A plan supplies a cut at each successor. It may request any entrance
there. The old preferred-entry rule chooses a legal request if present
and otherwise uses the inclusion at that same cut. No direct-union
requirement is imposed at a limit.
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


set_predicate SplitPlan_d / morassTwoSplitPlan_m (κ V P) in M :=
  ⟪∀ H ∈ κ, ∀ j, Formula.satisfies_isSuccessor_iff(H,j) →
    ∀ a A, Cell_d(V,j,a,A) → HasCut_d(P,j,a) ∧
      ∀ c t, Cell_d(P,j,c,t) → SplitIndex_d(V,j,H,a,c)⟫

set_predicate Follows_d / morassTwoFollows_m (P D U j) in M :=
  ⟪¬ Formula.satisfies_isLimitOrdinal_iff(j) → Respects_d(P,D,U,j)⟫

set_predicate SeenThrough_d / morassTwoSeenThrough_m (U V j) in M :=
  ⟪∃ H, Formula.satisfies_isSuccessor_iff(H,j) ∧ Projects_d(U,V,H)⟫

theoremₛ SplitPlan_d.split (plan : SplitPlan_d κ V P)
    (hk : M.mem H κ) (hj : M.SuccessorOf H j) (v : Cell_d V j a A)
    (p : Preferred_d P D j a c t) : SplitIndex_d V j H a c := by
  obtain ⟨cut,all⟩ := plan _ hk _ hj _ _ v
  obtain ⟨_,q⟩ := p.cut cut
  exact all _ _ q

theoremₛ Follows_d.copy (q : Follows_d P D U j)
    (s : TowerAt_d (pairs Z) κ D U j) (ok : M.IsOrdinal κ) (p : Keeps_d D U j E T) :
    Follows_d P E T j := fun h => (q h).copy s ok p

theoremₛ SeenThrough_d.at_succ (q : SeenThrough_d U V j) (Z : M.Models ZF)
    (hj : M.SuccessorOf H j) : Projects_d U V H := by
  obtain ⟨_,s,p⟩ := q
  exact same_successor Z s hj ▸ p

theoremₛ seen_zero (base : Base Z ω κ) (st : Stage Z V κ)
    (hk : M.mem H κ) (zero : ∀ x, ¬ M.mem x H) (P : M.Domain) :
    ∃ D U, TowerAt_d (pairs Z) κ D U H ∧ SeenThrough_d U V H ∧ Follows_d P D U H := by
  obtain ⟨e,D,N,U,L,empty,t⟩ := start_tower base
  obtain rfl : e = H := Z.1.eq_of_same_members _ _
    fun x => ⟨fun m => (empty x m).elim,fun m => (zero x m).elim⟩
  have s := t.2.2.2.2.2.1
  have eq {j} (jl : M.mem j L) : j = e := by
    rcases pred_cases Z s jl with r|je
    · exact r
    exact (empty _ je).elim
  obtain ⟨_,_,v⟩ := st.cell hk
  obtain ⟨d,z,l⟩ := (st.row hk v).2.2.1 empty
  obtain rfl : d = e := Z.1.eq_of_same_members _ _
    fun x => ⟨fun m => (z x m).elim,fun m => (empty x m).elim⟩
  obtain rfl := same_successor Z l s
  refine ⟨D,U,⟨N,_,_,t,?_⟩,⟨_,s,⟨⟨?_,?_⟩,?_,?_⟩⟩,?_⟩
  · intro k kl i ik
    exact (empty _ (eq kl ▸ ik)).elim
  · intro k kl
    obtain rfl := eq kl
    exact ⟨_,_,v⟩
  · intro k kl
    obtain rfl := eq kl
    exact st.diag.1.2 _ hk
  · intro k kl _ _ c
    obtain rfl := eq kl
    obtain ⟨_,b⟩ := t.2.2.2.2.2.2.2.1
    obtain ⟨rfl,_⟩ := t.2.2.2.2.2.2.1.1.eq kl c b
    exact ⟨_,v⟩
  · intro k kl i ik
    exact (empty _ (eq kl ▸ ik)).elim
  intro notLim _ _ _
  exact ⟨fun _ m => (empty _ m).elim,fun lim => (notLim lim).elim⟩

theoremₛ seen_next (base : Base Z ω κ) (st : Stage Z V κ) (plan : SplitPlan_d κ V P)
    (s : TowerAt_d (pairs Z) κ D U j) (q : SeenThrough_d U V j)
    (hk : M.mem H κ) (hj : M.SuccessorOf H j) :
    ∃ E T, TowerAt_d (pairs Z) κ E T H ∧ Keeps_d D U j E T ∧
      SeenThrough_d T V H ∧ Follows_d P E T H := by
  obtain ⟨N,_,a,t,sp⟩ := s
  obtain rfl := same_successor Z t.2.2.2.2.2.1 hj
  have p := q.at_succ Z hj
  obtain ⟨_,cj⟩ := t.2.2.2.2.2.2.2.1
  obtain ⟨_,vj⟩ := p.2.1 _ hj.predecessor_mem _ _ cj
  obtain ⟨_,_,vh⟩ := st.cell hk
  obtain ⟨_,_,req⟩ := t.preferred base.ord P
  obtain ⟨_,_,next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (base.ord.mem hk)
  obtain ⟨_,_,_,_,step,v⟩ := MatchedTower_d.advance ⟨t,p⟩ base st hk vh
    (plan.split hk hj vj req) req.1 next
  exact ⟨_,_,step.towerAt base t sp,step.keeps t,⟨_,next,v⟩,fun _ => step.respects base t req⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
