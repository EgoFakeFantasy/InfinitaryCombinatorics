import MorassTwoRouteLimit

/-! # Compiling arbitrary requests at the prescribed cuts

The input may be any relation from stages to proposed arrows.
The empty graph is stored as a fallback at each split. Because the
source of every genuine arrow is nonempty, this never competes with
a legal request. There is no external sequence of choices.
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


set_predicate RequestPlan_d / morassTwoRequestPlan_m (κ V R P) in M :=
  ⟪SplitPlan_d(κ,V,P) ∧ ∀ H ∈ κ, ∀ j, Formula.satisfies_isSuccessor_iff(H,j) →
    ∀ a A, Cell_d(V,j,a,A) → ∀ c t, Cell_d(P,j,c,t) ↔
      (SplitIndex_d(V,j,H,a,c) ∧ (Formula.satisfies_isEmpty_iff(t) ∨ rd_entry0_sat_l(j,t,R)))⟫

set_predicate RequestCode_d / morassTwoRequestCode_m (κ V R p) in M :=
  ⟪∃ H ∈ κ, ∃ j a A c t v, Formula.satisfies_isSuccessor_iff(H,j) ∧ Cell_d(V,j,a,A) ∧
    SplitIndex_d(V,j,H,a,c) ∧ (Formula.satisfies_isEmpty_iff(t) ∨ rd_entry0_sat_l(j,t,R)) ∧
    kpair_sat_l(v,c,t) ∧ kpair_sat_l(p,j,v)⟫

theoremₛ request_plan (st : Stage Z V κ) (ne : ∃ x, M.mem x κ)
    (n : NarrowLevels_d V κ κ) (R : M.Domain) : ∃ P, RequestPlan_d κ V R P := by
  let I := pairs Z
  obtain ⟨e,ek,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ne
  have empty : ∀ x, ¬ M.mem x e := fun _ l => least _ (st.ord.transitive _ ek _ l) l
  obtainₛ X, one := ⟪⋃R⟫
  obtainₛ Y, two := ⟪⋃X⟫
  obtainₛ W, pool := ⟪Y ∪ κ⟫
  obtainₛ B, inside := ⟪κ × W⟫ using I
  obtainₛ C, outside := ⟪κ × B⟫ using I
  obtainₛ P, read := ⟪p ∈ C | RequestCode_d(κ,V,R,p)⟫
  have exactAt {H j a A} (hk : M.mem H κ) (hj : M.SuccessorOf H j) (v : Cell_d V j a A)
      (c t : M.Domain) :
      Cell_d P j c t ↔ SplitIndex_d V j H a c ∧ ((∀ x, ¬ M.mem x t) ∨ Rd_entry_d j t R) := by
    have jk := st.down hk hj.predecessor_mem
    constructor
    · rintro ⟨z,⟨p,k,m⟩,b⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,s,d,h,r,b',k'⟩ := (read _).mp m
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M b b'
      obtain rfl := same_successor Z s hj
      obtain ⟨rfl,_⟩ := st.diag.1.eq jk d v
      exact ⟨h,r⟩
    rintro ⟨h,r⟩
    have tw : M.mem t W := by
      apply (pool _).mpr
      rcases r with z|a₀
      · have eq : e = t := Z.1.eq_of_same_members _ _
          fun x => ⟨fun m => (empty x m).elim,fun m => (z x m).elim⟩
        exact .inr (eq ▸ ek)
      exact .inl (rd_entry_bound_l one two a₀).2
    obtain ⟨z,b⟩ := I.total c t
    obtain ⟨p,k⟩ := I.total j z
    have ck := st.down (n _ jk _ _ v) h.1
    have zb := (inside _).mpr ⟨c,ck,t,tw,b⟩
    exact ⟨z,⟨p,k,(read _).mpr ⟨(outside _).mpr ⟨j,jk,z,zb,k⟩,
      H,hk,j,a,A,c,t,z,hj,v,h,r,b,k⟩⟩,b⟩
  refine ⟨P,?_,fun _ hk _ hj _ _ v => exactAt hk hj v⟩
  intro H hk j hj a A v
  obtain ⟨c,h⟩ := split_index st hk hj v
  exact ⟨⟨c,h.1,e,(exactAt hk hj v _ _).mpr ⟨h,.inl empty⟩⟩,
    fun _ _ b => ((exactAt hk hj v _ _).mp b).1⟩

theoremₛ RequestPlan_d.eligible (plan : RequestPlan_d κ V R P) (hk : M.mem H κ)
    (hj : M.SuccessorOf H j) (v : Cell_d V j a A) (low : Stage Z D N) (an' : M.mem a N)
    (h : Map_d D c a t) :
    Cell_d P j c t ↔ SplitIndex_d V j H a c ∧ Rd_entry_d j t R := by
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

set_predicate RequestLaw_d / morassTwoRequestLaw_m () in M :=
  ⟪∀ κ V R, Formula.satisfies_isOrdinal_iff(κ) → (∃ x, x ∈ κ) →
    Diagram_d(V,κ) → NarrowLevels_d(V,κ,κ) → ∃ P, RequestPlan_d(κ,V,R,P)⟫

def requestLaw : Sentence := ⟨morassTwoRequestLaw_m,morassTwoRequestLaw_m_freeClosed⟩

theoremₛ requestLaw_models (Z : M.Models ZF) : M.SatisfiesSentence requestLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRequestLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro κ V R o ne d n
  exact request_plan (show Stage Z V κ from ⟨o,d⟩) ne n R

theoremₛ requestLaw_derives : Derives ZF requestLaw :=
  of_models .extensionality fun _ => requestLaw_models

theoremₛ requestLaw_in_L_derives : Derives ZF (inL requestLaw) :=
  in_L _ fun _ h => requestLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
