import StrongGuessSteps

/-! # Trimming an internal club

At a cofinal set of marks we take its closure inside the row.
At a bounded set we take the tail strictly above every mark.
The two cases have the same trace law, including at ordinals
of countable cofinality.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ acc_mono (sub : M.MemberSubset A B) (a : Oc_acc_d A x) : Oc_acc_d B x :=
  ⟨a.1.imp fun y h => ⟨h.1,sub y h.2⟩,
    fun _ m => (a.2 _ m).imp fun y h => ⟨h.1,h.2.1,sub y h.2.2⟩⟩

theoremₛ club_acc (lim : M.IsLimitOrdinal z) (c : Oc_club_d z C) : Oc_acc_d C z := by
  obtain ⟨x,xz⟩ := lim.2.1
  obtain ⟨y,m,_⟩ := c.2 _ xz
  exact ⟨⟨y,c.1.1 _ m,m⟩,fun w k => (c.2 _ k).imp fun t h => ⟨c.1.1 t h.1,h.2,h.1⟩⟩

theoremₛ acc_cut (t : Trace A y B) (le : M.MemberSubset x y) :
    Oc_acc_d B x ↔ Oc_acc_d A x := by
  refine ⟨acc_mono (fun v m => ((t v).mp m).1),?_⟩
  intro h
  exact ⟨h.1.imp fun v k => ⟨k.1,(t v).mpr ⟨k.2,le v k.1⟩⟩,fun w m =>
    (h.2 _ m).imp fun v k => ⟨k.1,k.2.1,(t v).mpr ⟨k.2.2,le v k.1⟩⟩⟩

theoremₛ bounded_marks (l : M.IsLimitOrdinal z) (sub : M.MemberSubset A z)
    (n : ¬ Oc_acc_d A z) : ∃ b, M.mem b z ∧ ∀ x, M.mem x A → ¬ M.mem b x := by
  apply Classical.byContradiction
  intro no
  have un (x) (m : M.mem x z) : ∃ y, M.mem y z ∧ M.mem x y ∧ M.mem y A :=
    Classical.byContradiction fun f => no ⟨x,m,fun y k d => f ⟨y,sub _ k,d,k⟩⟩
  obtain ⟨x,m⟩ := l.2.1
  obtain ⟨y,k,_,p⟩ := un _ m
  exact n ⟨⟨y,k,p⟩,un⟩

theoremₛ club_above_two (Z : M.Models ZF) (o : M.IsOrdinal z) (c : Oc_club_d z C)
    (m : M.mem x z) (n : M.mem y z) : ∃ w, M.mem w C ∧ M.mem x w ∧ M.mem y w := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (o.mem m) (o.mem n) with e|l|l
  · exact (c.2 _ n).imp fun _ h => ⟨h.1,e.symm ▸ h.2,h.2⟩
  · exact (c.2 _ n).imp fun _ h => ⟨h.1,(o.mem (c.1.1 _ h.1)).transitive _ h.2 _ l,h.2⟩
  exact (c.2 _ m).imp fun _ h => ⟨h.1,h.2,(o.mem (c.1.1 _ h.1)).transitive _ h.2 _ l⟩

set_predicate Retain_d / retainGuess_m (z A x) in M :=
  ⟪(Oc_acc_d(A,z) ∧ (x ∈ A ∨ Oc_acc_d(A,x))) ∨
    (¬ Oc_acc_d(A,z) ∧ ∀ v ∈ A, v ∈ x)⟫

set_predicate Trim_d / trimGuess_m (z C A D) in M :=
  ⟪∀ x, x ∈ D ↔ x ∈ C ∧ Retain_d(z,A,x)⟫

theoremₛ trim_exists (Z : M.Models ZF) (z C A : M.Domain) : ∃ D, Trim_d z C A D := by
  obtainₛ D, t := ⟪x ∈ C | Retain_d(z,A,x)⟫
  exact ⟨D,t⟩

namespace Trim_d

theoremₛ sub (h : Trim_d z C A D) : M.MemberSubset D C := fun x m => ((h x).mp m).1

theoremₛ include_marks (h : Trim_d z C A D) (s : M.MemberSubset A C) (a : Oc_acc_d A z) :
    M.MemberSubset A D := fun x m => (h x).mpr ⟨s _ m,.inl ⟨a,.inl m⟩⟩

theoremₛ closed_case (h : Trim_d z C A D) (a : Oc_acc_d A z) (m : M.mem x D) :
    M.mem x A ∨ Oc_acc_d A x :=
  (((h x).mp m).2.resolve_right (fun q => q.1 a)).2

theoremₛ tail_case (h : Trim_d z C A D) (n : ¬ Oc_acc_d A z) (m : M.mem x D) :
    M.MemberSubset A x :=
  (((h x).mp m).2.resolve_left (fun q => n q.1)).2

theoremₛ acc (h : Trim_d z C A D) (a : Oc_acc_d A z) (o : M.IsOrdinal y)
    (p : Oc_acc_d D y) : Oc_acc_d A y := by
  have un (x) (m : M.mem x y) : ∃ u, M.mem u y ∧ M.mem x u ∧ M.mem u A := by
    obtain ⟨u,k,l,b⟩ := p.2 _ m
    rcases h.closed_case a b with t|t
    · exact ⟨u,k,l,t⟩
    obtain ⟨v,n,q,g⟩ := t.2 _ l
    exact ⟨v,o.transitive _ k _ n,q,g⟩
  obtain ⟨b,m,_⟩ := p.1
  obtain ⟨u,k,_,t⟩ := un _ m
  exact ⟨⟨u,k,t⟩,un⟩

theoremₛ club (Z : M.Models ZF) (h : Trim_d z C A D) (l : M.IsLimitOrdinal z)
    (c : Oc_club_d z C) (s : M.MemberSubset A C) : Oc_club_d z D := by
  refine ⟨⟨fun x m => c.1.1 _ (h.sub x m),?_⟩,?_⟩
  · intro y k p
    have o := l.1.mem k
    refine (h _).mpr ⟨c.1.2 _ k (acc_mono h.sub p),?_⟩
    by_cases a : Oc_acc_d A z
    · exact .inl ⟨a,.inr (h.acc a o p)⟩
    obtain ⟨w,m,b⟩ := p.1
    exact .inr ⟨a,fun x t => o.transitive _ m _ (h.tail_case a b x t)⟩
  intro x m
  by_cases a : Oc_acc_d A z
  · obtain ⟨u,_,k,t⟩ := a.2 _ m
    exact ⟨u,h.include_marks s a _ t,k⟩
  obtain ⟨b,k,bound⟩ := bounded_marks l (fun _ t => c.1.1 _ (s _ t)) a
  obtain ⟨w,p,q,d⟩ := club_above_two Z l.1 c m k
  refine ⟨w,(h _).mpr ⟨p,.inr ⟨a,?_⟩⟩,q⟩
  intro v t
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (l.1.mem (c.1.1 _ (s _ t))) (l.1.mem k)
    with e|u|u
  · exact e.symm ▸ d
  · exact (l.1.mem (c.1.1 _ p)).transitive _ d _ u
  exact (bound _ t u).elim

theoremₛ invariant (Z : M.Models ZF) (h : Trim_d z C A D) (o : M.IsOrdinal y)
    (p : Oc_acc_d D y) (t : Trace A y B) :
    (Oc_acc_d B y ↔ Oc_acc_d A z) ∧ (¬ Oc_acc_d A z → B = A) := by
  have eq (n : ¬ Oc_acc_d A z) : B = A := by
    obtain ⟨u,m,k⟩ := p.1
    exact Z.1.eq_of_same_members _ _ fun x =>
      (t x).trans ⟨And.left,fun b => ⟨b,o.transitive _ m _ (h.tail_case n k x b)⟩⟩
  refine ⟨⟨?_,fun a => (acc_cut t (fun _ k => k)).mpr (h.acc a o p)⟩,eq⟩
  intro a
  apply Classical.byContradiction
  intro n
  obtain ⟨u,m,k⟩ := p.1
  obtain ⟨v,l,g,b⟩ := a.2 _ m
  have vu := h.tail_case n k _ ((t v).mp b).1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) v ((o.mem l).transitive _ g _ vu)

theoremₛ trace (Z : M.Models ZF) (h : Trim_d z C A D) (o : M.IsOrdinal y)
    (p : Oc_acc_d D y) (s : Trace C y E) (t : Trace A y B) (k : Trim_d y E B G) :
    Trace D y G := by
  obtain ⟨same,eq⟩ := h.invariant Z o p t
  have test (x) (xy : M.mem x y) : Retain_d y B x ↔ Retain_d z A x := by
    have mem : M.mem x B ↔ M.mem x A :=
      (t _).trans ⟨And.left,fun m => ⟨m,xy⟩⟩
    have acc := acc_cut t (o.transitive _ xy)
    refine ⟨?_,?_⟩
    · rintro (⟨a,b⟩|⟨n,u⟩)
      · exact .inl ⟨same.mp a,b.imp mem.mp acc.mp⟩
      have f : ¬ Oc_acc_d A z := fun m => n (same.mpr m)
      exact .inr ⟨f,eq f ▸ u⟩
    rintro (⟨a,b⟩|⟨n,u⟩)
    · exact .inl ⟨same.mpr a,b.imp mem.mpr acc.mpr⟩
    exact .inr ⟨fun m => n (same.mp m),fun v b => u v ((t v).mp b).1⟩
  intro x
  constructor
  · intro m
    obtain ⟨xc,xy⟩ := (s _).mp (k.sub _ m)
    exact ⟨(h _).mpr ⟨xc,(test _ xy).mp ((k _).mp m).2⟩,xy⟩
  rintro ⟨m,xy⟩
  exact (k _).mpr ⟨(s _).mpr ⟨h.sub _ m,xy⟩,(test _ xy).mpr ((h _).mp m).2⟩

end Trim_d

end InfinitaryCombinatorics.Jensen.StrongGuessing
