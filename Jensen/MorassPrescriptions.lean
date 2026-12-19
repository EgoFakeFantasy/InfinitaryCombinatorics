import MorassCoherentGuides

/-! # Building the terminal level from partial branches

A large family of pairwise separated prescriptions gives a large
chain of paths. Injectivity is proved in the model and transfers the
cardinal lower bound before the ranking construction.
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

set_predicate Separated_d / separated_m (D h U) in M :=
  ⟪(∀ A ∈ U, Prescription_d(D,h,A)) ∧
    ∀ A ∈ U, ∀ B ∈ U, Same_d(A,B) ∨ Apart_d(D,h,A,B) ∨ Apart_d(D,h,B,A)⟫

theoremₛ Separated_d.cmp (r : Separated_d D h U) (ctx : Stage Z D h)
    (ma : M.mem A U) (mb : M.mem B U) (hp : Path_d D h p) (hq : Path_d D h q)
    (m : Follows_d A p) (n : Follows_d B q) :
    (A = B ∧ p = q) ∨ Below_d D p q ∨ Below_d D q p := by
  rcases r.2 _ ma _ mb with rfl|a|b
  · exact .inl ⟨rfl,(r.1 _ ma).unique ctx hp hq m n⟩
  · exact .inr (.inl (a.compare ctx hp hq m n))
  exact .inr (.inr (b.compare ctx hq hp n m))

theoremₛ Separated_d.paths (r : Separated_d D h U) (ctx : Stage Z D h)
    (ne : ∃ A, M.mem A U) :
    ∃ Q, Chain_d D h Q ∧ M.CardinalLessOrEqual (pairs Z) U Q := by
  let I := pairs Z
  obtain ⟨W,all⟩ := path_set Z D h
  obtainₛ Q, read := ⟪p ∈ W | ∃ A ∈ U, Follows_d(A,p)⟫
  have get {p} (pq : M.mem p Q) : Path_d D h p ∧ ∃ A, M.mem A U ∧ Follows_d A p :=
    ((read _).mp pq).imp (all _).mp id
  have ex {A} (ma : M.mem A U) : ∃ p, M.mem p Q ∧ Follows_d A p := by
    obtain ⟨p,hp,e⟩ := ((r.1 _ ma).guide ctx).path
    exact ⟨p,(read _).mpr ⟨(all _).mpr hp,A,ma,e⟩,e⟩
  obtain ⟨_,ma⟩ := ne
  obtain ⟨_,mq,_⟩ := ex ma
  refine ⟨Q,⟨⟨_,mq⟩,fun _ a => (get a).1,?_⟩,?_⟩
  · intro p mp q m
    obtain ⟨hp,_,a,b⟩ := get mp
    obtain ⟨hq,_,c,d⟩ := get m
    exact (r.cmp ctx a c hp hq b d).imp And.right id
  obtainₛ F, fn, val := ⟪A ∈ U ↦ p ∈ Q | Path_d(D,h,p) ∧ Follows_d(A,p)⟫ using I
  case total =>
    intro A a
    obtain ⟨_,b,c⟩ := ex a
    exact ⟨_,(get b).1,c⟩
  case unique =>
    intro A a p q b c
    exact (r.1 A a).unique ctx b.1 c.1 b.2 c.2
  case bound =>
    intro A p a b
    exact (read _).mpr ⟨(all _).mpr b.1,A,a,b.2⟩
  refine ⟨F,fn,?_⟩
  intro A B p u v
  obtain ⟨a,hp,m⟩ := (val _ _).mp u
  obtain ⟨b,_,n⟩ := (val _ _).mp v
  rcases r.cmp ctx a b hp hp m n with e|e|e
  · exact e.1
  · exact (hp.ne e Z rfl).elim
  exact (hp.ne e Z rfl).elim

theoremₛ Separated_d.complete (r : Separated_d D κ U)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Diagram_d D κ) (width : NarrowLevels_d D κ κ)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) U κ) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  have ne : ∃ A, M.mem A U := Classical.byContradiction fun no =>
    big (ZF.exists_inclusionInjection Z (pairs Z) fun _ m => (no ⟨_,m⟩).elim)
  obtain ⟨Q,c,a⟩ := r.paths ⟨base.ord,d⟩ ne
  exact c.append_top base ht d width (fun b => big (smaller Z a b))

end InfinitaryCombinatorics.Jensen.Morass
