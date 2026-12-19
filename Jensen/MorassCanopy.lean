import MorassDescent

/-! # Closing a chain under prefixes

At regular uncountable height a nonempty chain of paths generates a
line. No well-foundedness assumption on either family is required.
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

set_predicate Chain_d / chainPaths_m (D h Q) in M :=
  ⟪(∃ q, q ∈ Q) ∧ (∀ q ∈ Q, Path_d(D,h,q)) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, Same_d(p,q) ∨ Below_d(D,p,q) ∨ Below_d(D,q,p)⟫

set_predicate Closure_d / closurePaths_m (D h Q P) in M :=
  ⟪∀ p, p ∈ P ↔ (Path_d(D,h,p) ∧ ∃ q ∈ Q, UnderPath_d(D,p,q))⟫

theoremₛ closure_ex (Z : M.Models ZF) (D h Q : M.Domain) :
    ∃ P, Closure_d D h Q P := by
  obtain ⟨W,all⟩ := path_set Z D h
  obtainₛ P, read := ⟪p ∈ W | ∃ q ∈ Q, UnderPath_d(D,p,q)⟫
  exact ⟨P,fun p => (read p).trans (and_congr_left' (all p))⟩

theoremₛ Limit.common_cmp (ctx : Limit Z D h) (hp : Path_d D h p)
    (hq : Path_d D h q) (ht : Path_d D h t)
    (a : UnderPath_d D p t) (b : UnderPath_d D q t) :
    p = q ∨ Below_d D p q ∨ Below_d D q p := by
  rcases a with rfl|a
  · exact b.elim (fun e => .inl e.symm) fun r => .inr (.inr r)
  rcases b with rfl|b
  · exact .inr (.inl a)
  exact ctx.compare hp hq ht a b

theoremₛ Closure_d.sub (c : Closure_d D h Q P) (chain : Chain_d D h Q) :
    M.MemberSubset Q P :=
  fun q mq => (c _).mpr ⟨chain.2.1 _ mq,q,mq,.inl rfl⟩

theoremₛ Closure_d.linear (c : Closure_d D h Q P) (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (mp : M.mem p P) (mr : M.mem r P) :
    p = r ∨ Below_d D p r ∨ Below_d D r p := by
  obtain ⟨hp,q,mq,a⟩ := (c _).mp mp
  obtain ⟨hr,t,mt,b⟩ := (c _).mp mr
  have hq := chain.2.1 _ mq
  have ht := chain.2.1 _ mt
  rcases chain.2.2 _ mq _ mt with rfl|s|s
  · exact ctx.common_cmp hp hr hq a b
  · exact ctx.common_cmp hp hr ht (a.trans (.inr s) ctx hp hq ht) b
  exact ctx.common_cmp hp hr hq a (b.trans (.inr s) ctx hr ht hq)

theoremₛ Closure_d.line (c : Closure_d D κ Q P) (chain : Chain_d D κ Q)
    (d : Diagram_d D κ) (base : Base Z ω κ) : Line Z D κ P := by
  have ctx : Limit Z D κ := ⟨⟨base.ord,d⟩,base.lim⟩
  have paths {p} (mp : M.mem p P) := ((c _).mp mp).1
  obtain ⟨q,mq⟩ := chain.1
  refine ⟨ctx,⟨_,c.sub chain q mq⟩,paths,?_,fun {_ _} => c.linear chain ctx,?_⟩
  · intro p t mt hp pt
    obtain ⟨ht,r,mr,tr⟩ := (c _).mp mt
    exact (c _).mpr ⟨hp,r,mr,UnderPath_d.trans (.inr pt) tr ctx hp ht (chain.2.1 _ mr)⟩
  intro A sub ne
  obtain ⟨p,pa,min⟩ := ctx.minimal base (fun x m => paths (sub x m)) ne
  refine ⟨p,pa,?_⟩
  intro r ra
  rcases c.linear chain ctx (sub _ pa) (sub _ ra) with e|s|s
  · exact .inl e
  · exact .inr s
  exact (min _ ra s).elim

end InfinitaryCombinatorics.Jensen.Morass
