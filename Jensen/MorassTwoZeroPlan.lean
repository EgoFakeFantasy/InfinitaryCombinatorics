import MorassTwoMinimum
import MorassTwoRequestPlan

/-! # Free requests at zero splits

Keep the requested arrows at precisely the zero splits. At every other
split keep the empty fallback, which enforces the inclusion. Therefore
every projection following this plan has minimum columns, including at
jumps of countable cofinality.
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


set_predicate ZeroPlan_d / morassTwoZeroPlan_m (κ V R P) in M :=
  ⟪SplitPlan_d(κ,V,P) ∧ ∀ H ∈ κ, ∀ j, Formula.satisfies_isSuccessor_iff(H,j) →
    ∀ a A, Cell_d(V,j,a,A) → ∀ c t, Cell_d(P,j,c,t) ↔
      (SplitIndex_d(V,j,H,a,c) ∧ (Formula.satisfies_isEmpty_iff(t) ∨
        (Formula.satisfies_isEmpty_iff(c) ∧ rd_entry0_sat_l(j,t,R))))⟫

theoremₛ zero_plan (st : Stage Z V κ) (ne : ∃ x, M.mem x κ)
    (n : NarrowLevels_d V κ κ) (R : M.Domain) : ∃ P, ZeroPlan_d κ V R P := by
  obtain ⟨Q,plan⟩ := request_plan st ne n R
  obtainₛ P, read := ⟪p ∈ Q | ∃ j c t v, kpair_sat_l(p,j,v) ∧ kpair_sat_l(v,c,t) ∧
    (Formula.satisfies_isEmpty_iff(c) ∨ Formula.satisfies_isEmpty_iff(t))⟫
  have exactAt {H j a A} (hk : M.mem H κ) (hj : M.SuccessorOf H j) (v : Cell_d V j a A)
      (c t : M.Domain) :
      Cell_d P j c t ↔ SplitIndex_d V j H a c ∧
        ((∀ x, ¬ M.mem x t) ∨ (∀ x, ¬ M.mem x c) ∧ Rd_entry_d j t R) := by
    have eq := plan.2 _ hk _ hj _ _ v c t
    constructor
    · rintro ⟨z,⟨p,k,m⟩,b⟩
      obtain ⟨pq,_,_,_,_,k',b',s⟩ := (read _).mp m
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M b b'
      obtain ⟨idx,h⟩ := eq.mp ⟨z,⟨p,k,pq⟩,b⟩
      exact ⟨idx,h.elim Or.inl fun q => s.elim (fun u => .inr ⟨u,q⟩) Or.inl⟩
    rintro ⟨idx,h⟩
    obtain ⟨z,⟨p,k,m⟩,b⟩ := eq.mpr ⟨idx,h.elim Or.inl (fun u => .inr u.2)⟩
    exact ⟨z,⟨p,k,(read _).mpr ⟨m,j,c,t,z,k,b,h.elim Or.inr (fun u => .inl u.1)⟩⟩,b⟩
  obtain ⟨e,ek,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
  have empty : ∀ x, ¬ M.mem x e := fun _ l => least _ (st.ord.transitive _ ek _ l) l
  refine ⟨P,?_,fun _ hk _ hj _ _ v => exactAt hk hj v⟩
  intro H hk j hj a A v
  obtain ⟨c,h⟩ := split_index st hk hj v
  exact ⟨⟨c,h.1,e,(exactAt hk hj v _ _).mpr ⟨h,.inl empty⟩⟩,
    fun _ _ b => ((exactAt hk hj v _ _).mp b).1⟩

namespace ZeroPlan_d
variable (plan : ZeroPlan_d κ V R P)
include plan

theoremₛ eligible (hk : M.mem H κ) (hj : M.SuccessorOf H j) (v : Cell_d V j a A)
    (low : Stage Z D N) (an' : M.mem a N) (h : Map_d D c a t) :
    Cell_d P j c t ↔ SplitIndex_d V j H a c ∧ (∀ x, ¬ M.mem x c) ∧ Rd_entry_d j t R := by
  rw [plan.2 _ hk _ hj _ _ v]
  refine ⟨?_,fun ⟨p,m⟩ => ⟨p,.inr m⟩⟩
  rintro ⟨p,empty|m⟩
  · have cn := low.down an' h.1
    obtain ⟨_,_,u⟩ := low.cell cn
    obtain ⟨_,_,w⟩ := low.cell an'
    obtain ⟨_,x⟩ := (low.row cn u).2.1
    obtain ⟨_,_,_,m⟩ := (low.arrow an' u w h).get x
    exact (empty _ m).elim
  exact ⟨p,m⟩

theoremₛ good (ctx : Projection Z D N U V H) (sub : M.MemberSubset H κ)
    (f : ∀ j, M.mem j H → Follows_d P D U j) : GoodEntrances_d D U H := by
  intro k kh j jk s a A b B cj ck
  have jh := ctx.ord.transitive _ kh _ jk
  obtain ⟨_,v⟩ := ctx.view.2.1 _ jh _ _ cj
  obtain ⟨c,t,m,p,l,r,h⟩ := (f k kh (succ_nonlimit Z s) _ _ ck).1 _ jk s _ _ cj
  refine ⟨m,c,l,r,?_⟩
  intro i ic x lab
  rcases p with ⟨leg,req|fallback⟩
  · have zero := ((plan.eligible (sub _ kh) s v ctx.low (ctx.bound _ jh _ _ cj) leg).mp req).2.1
    exact (zero i ic).elim
  exact h _ _ lab (fallback.2.2 x lab)

theoremₛ unblocked (st : Stage Z V κ)
    (failed : BlockedRoute_d (pairs Z) ω κ V P D N U H θ) : False := by
  obtain ⟨⟨hk,_,_,ln,_⟩,start,f,_,_,_,yt,_,⟨p,ap,bad⟩,_⟩ := failed
  have ctx := (projectionAt_iff Z).mp start.1
  have e := plan.good ctx.toProjection (fun _ l => st.down hk l) f
  exact bad (ctx.good_min ln e _ yt p ap)

end ZeroPlan_d

end InfinitaryCombinatorics.Jensen.MorassTwo
