import MorassTwoTowerRequests

/-! # Transporting a chosen step to later diagrams

Each row records a property of its own initial segment. The
preference test, the given right branch and every old prolongation
can be read back in the final diagrams.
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


set_predicate DirectRow_d / morassTwoDirectRow_m (D U j b) in M :=
  ⟪CofinalRows_d(U,j,b) ∧ Ends_d(D,U,j,U) ∧ ∀ i f, Map_d(D,i,b,f) → OldMap_d(D,b,i,f)⟫

set_predicate Respects_d / morassTwoRespects_m (P D U j) in M :=
  ⟪∀ b B, Cell_d(U,j,b,B) →
    (∀ i ∈ j, Formula.satisfies_isSuccessor_iff(j,i) →
      ∀ a A, Cell_d(U,i,a,A) → EntranceAt_d(P,D,U,i,j,a,b)) ∧
    (Formula.satisfies_isLimitOrdinal_iff(j) → DirectRow_d(D,U,j,b))⟫

theoremₛ CofinalRows_d.copy (p : CofinalRows_d U j b)
    (cp : Copies_d j U T) : CofinalRows_d T j b := by
  refine ⟨fun _ m _ _ c => p.1 _ m _ _ ((cp _ m _ _).mp c),?_⟩
  intro y yb
  obtain ⟨_,m,_,_,c,u⟩ := p.2 _ yb
  exact ⟨_,m,_,_,(cp _ m _ _).mpr c,u⟩

theoremₛ Ends_d.reindex (p : Ends_d D U j V)
    (oj : M.IsOrdinal j) (cp : Copies_d j U T) : Ends_d D T j V := by
  constructor
  · intro i g l
    obtain ⟨k,kj,_,_,_,c,r,z⟩ := p.1 _ _ l
    exact ⟨k,kj,_,_,_,(cp _ l.1 _ _).mpr c,cp.leg kj r,z⟩
  intro k kj i a A f ci l
  exact p.2 _ kj _ _ _ _ ((cp _ (oj.transitive _ kj _ l.1) _ _).mp ci) (cp.back.leg kj l)

theoremₛ Prolong_d.copy (p : Prolong_d D a f g) (cp : LowerCopy Z D E N) (m : M.mem a N) :
    Prolong_d E a f g :=
  ⟨p.1,fun _ _ _ l u => p.2.1 _ _ _ l (cp.back.label (l.inside cp.ord m) u),
    fun _ _ _ _ l u => p.2.2 _ _ _ _ l (cp.back.leg (l.inside cp.ord m) u)⟩

theoremₛ Ends_d.copy (p : Ends_d D U j U) (cp : LowerCopy Z D E N)
    (same : Copies_d L U T) (jl : M.mem j L) (ol : M.IsOrdinal L)
    (n : NarrowLevels_d U L N) : Ends_d E T j T := by
  have sr : Copies_d j U T := fun _ m => same _ (ol.transitive _ jl _ m)
  refine Ends_d.reindex ?_ (ol.mem jl) sr
  constructor
  · intro i g h
    obtain ⟨k,kj,_,_,_,c,r,z⟩ := p.1 _ _ (same.back.leg jl h)
    exact ⟨k,kj,_,_,_,c,r,z.copy cp (n _ (ol.transitive _ jl _ h.1) _ _ c)⟩
  intro k kj i a A f c h
  obtain ⟨_,q,z⟩ := p.2 _ kj _ _ _ _ c h
  exact ⟨_,same.leg jl q,z.copy cp (n _ (ol.transitive _ jl _ q.1) _ _ c)⟩

theoremₛ DirectRow_d.copy (p : DirectRow_d D U j b) (cp : LowerCopy Z D E N)
    (same : Copies_d L U T) (jl : M.mem j L) (ol : M.IsOrdinal L)
    (n : NarrowLevels_d U L N) (bn : M.mem b N) : DirectRow_d E T j b := by
  refine ⟨p.1.copy (fun _ m => same _ (ol.transitive _ jl _ m)),
    p.2.1.copy cp same jl ol n,?_⟩
  intro i f l
  obtain ⟨x,xb,e⟩ := p.2.2 _ _ (cp.back.leg bn l)
  exact ⟨x,xb,cp.leg (cp.ord.transitive _ bn _ xb) e⟩

theoremₛ EntranceAt_d.copy (p : EntranceAt_d P D U i j a b) (cp : LowerCopy Z D E N)
    (same : Copies_d L U T) (jl : M.mem j L) (an' : M.mem a N) (bn : M.mem b N)
    (row : Transition_d D U j b) (ci : Cell_d U i a A) : EntranceAt_d P E T i j a b := by
  obtain ⟨_,_,_,req,m,z,t⟩ := p
  exact ⟨_,_,_,req.copy cp an',same.leg jl m,cp.right an' bn (row.map ci m) z,
    cp.first (cp.ord.transitive _ an' _ req.1.1) t⟩

theoremₛ Respects_d.copy (h : Respects_d P D U j) (s : TowerAt_d (pairs Z) κ D U j)
    (ok : M.IsOrdinal κ) (p : Keeps_d D U j E T) : Respects_d P E T j := by
  obtain ⟨N,L,a,t,_⟩ := s
  obtain ⟨c,u⟩ := p.copies t
  obtain ⟨ak,na,_,_,ol,lj,old,_,n,_⟩ := t
  have low : LowerCopy Z D E N :=
    ⟨KP.successor_isOrdinal (ZF.modelsKP Z) (ok.mem ak) na,c⟩
  intro b B v
  have jl := lj.predecessor_mem
  have cj := (u _ jl _ _).mp v
  have bn := n _ jl _ _ cj
  refine ⟨?_,fun lim => ((h _ _ cj).2 lim).copy low u jl ol n bn⟩
  intro i ij succ x X w
  have il := ol.transitive _ jl _ ij
  have ci := (u _ il _ _).mp w
  exact ((h _ _ cj).1 _ ij succ _ _ ci).copy low u jl (n _ il _ _ ci) bn (old.row jl cj) ci

end InfinitaryCombinatorics.Jensen.MorassTwo
