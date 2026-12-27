import MorassTwoConcentration
import MorassLimitStep

/-! # Ordinal positions in the full path order

A position counts *all* predecessors. Enumerating a chosen family instead
would depend on that choice. At regular uncountable height the entire
path order is linear. Its order type and its numbering graph are unique.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate PathBook_d / morassTwoPathBook_m (E θ P T w) in M :=
  ⟪(∀ p, p ∈ P ↔ Path_d(E,θ,p)) ∧ Formula.satisfies_isOrdinal_iff(w) ∧
    Enumeration_d(E,P,T,w)⟫

set_predicate Position_d / morassTwoPosition_m (E θ p β) in M :=
  ⟪∃ P T w, PathBook_d(E,θ,P,T,w) ∧ rd_entry0_sat_l(p,β,T)⟫

theoremₛ full_line (base : Base Z ω θ) (d : Diagram_d E θ)
    (paths : ∀ p, M.mem p P ↔ Path_d E θ p) (ne : ∃ p, M.mem p P) :
    Line Z E θ P := by
  have ctx : Limit Z E θ := ⟨⟨base.ord,d⟩,base.lim⟩
  have cmp {p q} (m : M.mem p P) (n : M.mem q P) :=
    compare_paths base d ((paths _).mp m) ((paths _).mp n)
  refine ⟨ctx,ne,fun {_} => (paths _).mp,fun {_ _} _ hp _ => (paths _).mpr hp,
    fun {_ _} => cmp,?_⟩
  intro A sub some
  obtain ⟨p,mp,least⟩ := ctx.minimal base (fun x m => (paths x).mp (sub x m)) some
  refine ⟨p,mp,?_⟩
  intro q mq
  rcases cmp (sub _ mp) (sub _ mq) with e|s|s
  · exact .inl e
  · exact .inr s
  exact (least _ mq s).elim

theoremₛ path_book (base : Base Z ω θ) (d : Diagram_d E θ) (hp : Path_d E θ p) :
    ∃ P T w, PathBook_d E θ P T w := by
  obtain ⟨P,paths⟩ := path_set Z E θ
  obtain ⟨T,w,b⟩ := (full_line base d paths ⟨p,(paths _).mpr hp⟩).enumerate
  exact ⟨P,T,w,paths,b.wo,b.fn,fun _ m => b.preimage m,fun _ _ _ m n => b.inj m n,
    fun _ _ _ _ m n => b.order m n⟩

namespace PathBook_d
variable (book : PathBook_d E θ P T w)
include book

theoremₛ listing (Z : M.Models ZF) : OrdinalListing M (Path_d E θ) (Below_d E) T w := by
  have f := book.2.2.1
  refine ⟨book.2.1,(fn0_function_l (ZF.modelsKP Z) f).1.1,
    fun {_ _} h => (book.1 _).mp (f.bound_l h).1,fun {_ _} h => (f.bound_l h).2,?_,?_,
    fun {_ _ _ _} => book.2.2.2.2.2 _ _ _ _⟩
  · intro p hp
    obtain ⟨_,_,e⟩ := f.2.1 _ ((book.1 _).mpr hp)
    exact ⟨_,e⟩
  intro x m
  obtain ⟨p,_,e⟩ := book.2.2.2.1 _ m
  exact ⟨p,e⟩

theoremₛ numbered (base : Base Z ω θ) (d : Diagram_d E θ) (hp : Path_d E θ p) :
    Numbered Z E θ P T w :=
  ⟨full_line base d book.1 ⟨p,(book.1 _).mpr hp⟩,book.2.1,
    ⟨⟨fn0_function_l (ZF.modelsKP Z) book.2.2.1,book.2.2.2.2.1⟩,book.2.2.2.1⟩,
    fun {_ _ _ _} => book.2.2.2.2.2 _ _ _ _⟩

theoremₛ position (m : M.mem β w) : ∃ p, Position_d E θ p β := by
  obtain ⟨p,_,hit⟩ := book.2.2.2.1 _ m
  exact ⟨p,P,T,w,book,hit⟩

end PathBook_d

theoremₛ Position_d.path (h : Position_d E θ p β) : Path_d E θ p := by
  obtain ⟨_,_,_,b,r⟩ := h
  exact (b.1 _).mp (b.2.2.1.bound_l r).1

theoremₛ Position_d.unique (h : Position_d E θ p β) (Z : M.Models ZF)
    (k : Position_d E θ p γ) : β = γ := by
  obtain ⟨_,_,_,b,r⟩ := h
  obtain ⟨_,_,_,a,s⟩ := k
  exact (b.listing Z).same_rank Z (a.listing Z) r s

theoremₛ Position_d.down (h : Position_d E θ p β) (Z : M.Models ZF) (m : Le_d α β) :
    ∃ q, Position_d E θ q α := by
  obtain ⟨_,_,_,b,r⟩ := h
  have n := (b.listing Z).mem r
  rcases m with rfl|s
  · exact b.position n
  exact b.position (b.2.1.transitive _ n _ s)

end InfinitaryCombinatorics.Jensen.MorassTwo
