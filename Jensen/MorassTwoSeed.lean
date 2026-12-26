import MorassTwoDelay

/-! # A protected initial segment

A seed is a diagram below κ with the straightening and pause properties of
the Jensen construction. Its cells can be fitted into the delayed network
without assigning a single comparison position to an old level.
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

set_predicate Seed_d / morassTwoSeed_m (κ P) in M :=
  ⟪Diagram_d(P,κ) ∧ Low_d(κ,P) ∧ Straighten_d(P,κ) ∧
    ∀ i ∈ κ, Formula.satisfies_isLimitOrdinal_iff(i) →
    ∃ r u A, Formula.satisfies_isSuccessor_iff(r,i) ∧
      Cell_d(P,i,u,A) ∧ RigidPause_d(P,i,r,u)⟫

set_predicate Copies_d / morassTwoCopies_m (κ P D) in M :=
  ⟪∀ i ∈ κ, ∀ w A, Cell_d(D,i,w,A) ↔ Cell_d(P,i,w,A)⟫

theoremₛ seed_of_built (b : Built_d κ G B P S κ) : Seed_d κ P := by
  refine ⟨b.2.1,b.2.2.1,b.2.2.2.1,?_⟩
  intro i ik lim
  obtain ⟨r,_,_,_,_,_,row⟩ := (b.book i ik).1 lim
  obtain ⟨u,A,c,p⟩ := row.2.2.2.2.2.2.2.2.2.2
  exact ⟨r,u,A,row.1,c,p⟩

theoremₛ finish (b : Built_d κ G B D S κ)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (sys : ComparisonSystem_d κ θ B G) :
    ∃ E, Simplified_d (pairs Z) κ θ E ∧ Copies_d κ D E := by
  obtain ⟨Q,read⟩ := threads_ex Z G D κ S θ
  have line : ThreadLine Z G D κ S θ Q :=
    ⟨b.stage Z,b.book.prepared Z b.1 (fun _ m => m) sys.1 sys.2.2.1,sys.2.2.2,read⟩
  obtain ⟨E,_,app,s⟩ := line.complete base ht b.2.2.1 b.2.2.2.1
  exact ⟨E,s,app.1⟩

theoremₛ seed_exists (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ P E, Seed_d κ P ∧ Simplified_d (pairs Z) κ θ E ∧ Copies_d κ P E := by
  obtain ⟨_,_,_,_,_,net⟩ := network base ht all
  obtain ⟨_,sys⟩ := net.system
  obtain ⟨P,_,b⟩ := sys.build base
  obtain ⟨E,s,c⟩ := finish b base ht sys
  exact ⟨P,E,seed_of_built b,s,c⟩

private theoremₛ two_below (Z : M.Models ZF) (d : Depth_d h n) (on : M.IsOrdinal n)
    (l : M.IsLimitOrdinal i) (m : M.mem i n) (a : M.SuccessorOf r i) (b : M.SuccessorOf k r) :
    M.mem k n := by
  obtain ⟨r',k',p,q,t⟩ := d
  rcases pred_cases Z t m with rfl|ik
  · exact (succ_nonlimit Z q l).elim
  rcases pred_cases Z q ik with rfl|ir
  · exact (succ_nonlimit Z p l).elim
  rcases pred_cases Z p ir with rfl|ih
  · obtain rfl := same_successor Z a p
    obtain rfl := same_successor Z b q
    exact t.predecessor_mem
  obtain ⟨o,_,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z)
    (KP.successor_isOrdinal (ZF.modelsKP Z) (KP.successor_isOrdinal (ZF.modelsKP Z) l.1 a) b)
  have di : Depth_d i o := ⟨r,k,a,b,s⟩
  exact on.transitive _ (di.strict ⟨r',k',p,q,t⟩ Z on ih) _ s.predecessor_mem

theoremₛ Seed_d.initial (seed : Seed_d κ P) (base : Base Z ω κ)
    (tol : M.MemberSubset κ θ) (zero : ∀ x, ¬ M.mem x e) (eo : M.IsOrdinal e)
    (free : ∀ i, M.mem i κ → Rd_entry_d i e B) (G : M.Domain)
    (hk : M.mem h κ) (d : Depth_d h n) : Built_d θ G B P e n := by
  have nk := d.below Z base.lim hk
  have on := base.ord.mem nk
  have sub := base.ord.transitive _ nk
  have loc {i x k a} : ¬ Located_d e i x k a := by
    rintro ⟨_,⟨_,m,_⟩,_⟩
    exact zero _ m
  have none {x a} : ¬ Rd_entry_d x a e := by
    rintro ⟨_,_,m⟩
    exact zero _ m
  refine ⟨on,⟨⟨fun _ m => seed.1.1.1 _ (sub _ m),
    fun _ m => seed.1.1.2 _ (sub _ m)⟩,fun _ m => seed.1.2 _ (sub _ m)⟩,
    fun _ m _ _ c => tol _ (seed.2.1 _ (sub _ m) _ _ c),
    fun _ m => seed.2.2.1 _ (sub _ m),?_⟩
  intro i m
  refine ⟨?_,fun _ _ _ z => (loc z).elim⟩
  intro lim
  obtain ⟨r,u,A,a,c,p⟩ := seed.2.2.2 i (sub _ m) lim
  obtain ⟨k,_,b⟩ := KP.ordinal_successor_l (ZF.modelsKP Z)
    (KP.successor_isOrdinal (ZF.modelsKP Z) lim.1 a)
  have kn := two_below Z d on lim m a b
  obtain ⟨w,C,v⟩ := seed.1.1.cell (sub _ kn)
  refine ⟨r,k,e,e,w,kn,a,b,free i (sub _ m),eo,?_,⟨C,v⟩,Arrow_d.empty zero w,?_,?_,
    fun _ _ y => (none y).elim,u,A,c,p⟩
  · exact fun _ _ _ => iff_of_false loc (fun z => none z.2)
  · intro _ _ _ _ _ _ _ _ _ _ z
    exact (loc z).elim
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z
  exact (loc z).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
