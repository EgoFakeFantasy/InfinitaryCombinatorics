import MorassTwoProjectMap
import MorassCompletion

/-! # Project the upper families to a table of ordinary maps

A row is computed by separation on H × P(N × N). Replacement
collects the row codes. This uses the model's sets throughout,
including for nonstandard ordinal heights.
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


set_predicate Projects_d / morassTwoProjects_m (U V H) in M :=
  ⟪Table_d(V,H) ∧
    (∀ j ∈ H, ∀ b B, Cell_d(U,j,b,B) → ∃ C, Cell_d(V,j,b,C)) ∧
    ∀ j ∈ H, ∀ i ∈ j, ∀ a A b B, Cell_d(U,i,a,A) → Cell_d(U,j,b,B) →
      ∀ f, Map_d(V,i,j,f) ↔ ∃ m, Leg_d(U,i,j,m) ∧ LevelMap_d(a,b,m,f)⟫

set_predicate ProjectedPair_d / morassTwoProjectedPair_m (U j b p) in M :=
  ⟪∃ i ∈ j, ∃ a A m f, Cell_d(U,i,a,A) ∧ kpair_sat_l(p,i,f) ∧
    Leg_d(U,i,j,m) ∧ LevelMap_d(a,b,m,f)⟫

set_predicate ProjectedCell_d / morassTwoProjectedCell_m (U j z) in M :=
  ⟪∃ b B C, Cell_d(U,j,b,B) ∧ kpair_sat_l(z,b,C) ∧
    ∀ p, p ∈ C ↔ ProjectedPair_d(U,j,b,p)⟫

theoremₛ project_table (Z : M.Models ZF) (oh : M.IsOrdinal H) (on' : M.IsOrdinal N)
    (table : Morass.Table_d U H) (bound : NarrowLevels_d U H N) :
    ∃ V, Projects_d U V H := by
  let I := pairs Z
  obtainₛ X, cart := ⟪N × N⟫ using I
  obtainₛ P, maps := ⟪𝒫(X)⟫
  obtainₛ W, pool := ⟪H × P⟫ using I
  obtainₛ R, regs := ⟪𝒫(W)⟫
  obtainₛ Y, codes := ⟪N × R⟫ using I
  obtainₛ (point) V, fn, read := ⟪j ∈ H ↦ z ∈ Y | ProjectedCell_d(U,j,z)⟫ using I
  case value =>
    intro j jh
    obtain ⟨b,B,cb⟩ := table.cell jh
    have bn := bound _ jh _ _ cb
    obtainₛ C, cut := ⟪p ∈ W | ProjectedPair_d(U,j,b,p)⟫
    have reg (p) : M.mem p C ↔ ProjectedPair_d U j b p := by
      apply (cut p).trans
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      obtain ⟨i,ij,a,A,m,f,ca,k,_,l⟩ := h
      have ih := oh.transitive _ jh _ ij
      have an := bound _ ih _ _ ca
      refine (pool _).mpr ⟨i,ih,f,(maps _).mpr ?_,k⟩
      intro t tf
      obtain ⟨x,xa,y,yb,q⟩ := l.arrow.fn.1 _ tf
      exact (cart _).mpr ⟨x,on'.transitive _ an _ xa,y,on'.transitive _ bn _ yb,q⟩
    obtain ⟨z,h⟩ := I.total b C
    refine ⟨z,(codes _).mpr ⟨b,bn,C,(regs _).mpr fun p l => ((cut p).mp l).1,h⟩,
      ⟨b,B,C,cb,h,reg⟩,?_⟩
    rintro t ⟨b',B',C',c',h',reg'⟩
    obtain ⟨rfl,rfl⟩ := table.eq jh cb c'
    obtain rfl := Z.1.eq_of_same_members C C' fun p => (reg p).trans (reg' p).symm
    exact kpair_unique_l M Z.1 h h'
  have graph := fn0_of_function_l (ZF.modelsKP Z) fn
  have cell {j b C} (c : Cell_d V j b C) :
      (∃ B, Cell_d U j b B) ∧ ∀ p, M.mem p C ↔ ProjectedPair_d U j b p := by
    obtain ⟨z,m,k⟩ := c
    obtain ⟨_,_,B,_,r,k',reg⟩ := (read _ _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
    exact ⟨⟨B,r⟩,reg⟩
  have copy {j b B} (jh : M.mem j H) (cb : Cell_d U j b B) : ∃ C, Cell_d V j b C := by
    obtain ⟨z,_,m⟩ := graph.2.1 _ jh
    obtain ⟨_,_,_,C,r,k,_⟩ := (read _ _).mp m
    obtain ⟨rfl,rfl⟩ := table.eq jh cb r
    exact ⟨C,z,m,k⟩
  have tv : Morass.Table_d V H := by
    constructor
    · intro j jh
      obtain ⟨b,B,cb⟩ := table.cell jh
      exact ⟨b,copy jh cb⟩
    rintro j jh b B c C ⟨z,h,k⟩ ⟨t,h',k'⟩
    obtain rfl := Transitions.value_unique graph h h'
    exact kpair_injective_l M k k'
  refine ⟨V,tv,fun _ jh _ _ => copy jh,?_⟩
  intro j jh i ij a A b B ca cb f
  constructor
  · rintro ⟨_,_,C,c,⟨p,k,r⟩⟩
    obtain ⟨⟨_,cb'⟩,reg⟩ := cell c
    obtain ⟨rfl,rfl⟩ := table.eq jh cb cb'
    obtain ⟨_,_,_,_,m,_,ca',k',leg,l⟩ := (reg p).mp r
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
    obtain ⟨rfl,rfl⟩ := table.eq (oh.transitive _ jh _ ij) ca ca'
    exact ⟨m,leg,l⟩
  rintro ⟨m,leg,l⟩
  obtain ⟨C,c⟩ := copy jh cb
  obtain ⟨p,k⟩ := I.total i f
  exact ⟨ij,b,C,c,p,k,((cell c).2 p).mpr ⟨i,ij,a,A,m,f,ca,k,leg,l⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
