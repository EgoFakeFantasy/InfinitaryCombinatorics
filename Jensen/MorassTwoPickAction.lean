import MorassTwoRealizes

/-! # Removing duplicate terminal codes

Separate a subregistry of the original one, using one internal
choice function on subsets of its range. Only the final registry
changes. The equivalence classes include the endpoint actions.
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


set_predicate PickAction_d / morassTwoPickAction_m (D P C i a m) in M :=
  ⟪∃ X, (∀ n, n ∈ X ↔ rd_entry0_sat_l(i,n,P) ∧ Equal_d(D,a,m,n)) ∧
    m ∈ X ∧ rd_entry0_sat_l(X,m,C)⟫

set_predicate PickLeg_d / morassTwoPickLeg_m (D U P C H i m) in M :=
  ⟪i ∈ H ∧ ∃ a B, Cell_d(U,i,a,B) ∧ PickAction_d(D,P,C,i,a,m)⟫

set_predicate TrimEnd_d / morassTwoTrimEnd_m (D U H θ T S) in M :=
  ⟪(∃ Q, Append_d(U,H,S,θ,Q)) ∧ ∀ i ∈ H, ∀ a B, Cell_d(U,i,a,B) →
    (∀ m, Leg_d(S,i,H,m) → Leg_d(T,i,H,m)) ∧
    (∀ m, Leg_d(T,i,H,m) → ∃ n, Leg_d(S,i,H,n) ∧ Equal_d(D,a,m,n)) ∧
    ∀ m n, Leg_d(S,i,H,m) → Leg_d(S,i,H,n) → Equal_d(D,a,m,n) → Same_d(m,n)⟫

theoremₛ PickAction_d.entry (h : PickAction_d D P C i a m) : Rd_entry_d i m P := by
  obtain ⟨_,s,t,_⟩ := h
  exact ((s _).mp t).1

theoremₛ PickAction_d.unique (h : PickAction_d D P C i a m) (r : PickAction_d D P C i a n)
    (Z : M.Models ZF) (sel : CodeSelector K C) (sub : ∀ i m, Rd_entry_d i m P → M.mem m K)
    (oa : M.IsOrdinal a) (em : Embedding_d D a θ m) (en : Embedding_d D a θ n)
    (e : Equal_d D a m n) : m = n := by
  obtain ⟨X,x,mx,t⟩ := h
  obtain ⟨Y,y,ny,s⟩ := r
  have same : X = Y := by
    refine Z.1.eq_of_same_members X Y fun d => (x d).trans (Iff.trans ?_ (y d).symm)
    exact ⟨fun z => ⟨z.1,(e.symm em en oa).trans z.2⟩,fun z => ⟨z.1,e.trans z.2⟩⟩
  subst Y
  obtain ⟨_,_,_,eq⟩ := sel X (fun d l => sub _ _ ((x d).mp l).1) ⟨m,mx⟩
  exact (eq _ mx t).trans (eq _ ny s).symm

theoremₛ pick_action (Z : M.Models ZF) (sel : CodeSelector K C)
    (sub : ∀ i m, Rd_entry_d i m P → M.mem m K) (oa : M.IsOrdinal a)
    (legal : ∀ m, Rd_entry_d i m P → Embedding_d D a θ m) (m₀ : Rd_entry_d i m P) :
    ∃ n, PickAction_d D P C i a n ∧ Equal_d D a m n := by
  obtainₛ X, cut := ⟪n ∈ K | rd_entry0_sat_l(i,n,P) ∧ Equal_d(D,a,m,n)⟫
  have read n : M.mem n X ↔ Rd_entry_d i n P ∧ Equal_d D a m n :=
    (cut n).trans ⟨And.right,fun h => ⟨sub _ _ h.1,h⟩⟩
  have eq : Equal_d D a m m :=
    ⟨fun _ _ _ t => t,fun _ _ _ _ _ t => t,fun _ _ _ _ _ _ t => t⟩
  obtain ⟨n,nx,s,_⟩ := sel X (fun _ l => ((cut _).mp l).1) ⟨m,(read _).mpr ⟨m₀,eq⟩⟩
  obtain ⟨t,e⟩ := (read _).mp nx
  refine ⟨n,⟨X,?_,nx,s⟩,e⟩
  exact fun d => (read d).trans
    ⟨fun z => ⟨z.1,(e.symm (legal _ m₀) (legal _ t) oa).trans z.2⟩,
     fun z => ⟨z.1,e.trans z.2⟩⟩

theoremₛ trim_registry (Z : M.Models ZF) (D U P C H : M.Domain) :
    ∃ Q, ∀ i m, Rd_entry_d i m Q ↔ PickLeg_d D U P C H i m := by
  obtainₛ Q, read := ⟪z ∈ P | ∃ i m, kpair_sat_l(z,i,m) ∧ PickLeg_d(D,U,P,C,H,i,m)⟫
  refine ⟨Q,?_⟩
  intro i m
  constructor
  · rintro ⟨_,h,x⟩
    obtain ⟨_,_,_,t,p⟩ := (read _).mp x
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h t
    exact p
  intro a
  obtain ⟨_,_,_,t⟩ := a.2
  obtain ⟨_,q,r⟩ := t.entry
  exact ⟨_,q,(read _).mpr ⟨r,i,m,q,a⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
