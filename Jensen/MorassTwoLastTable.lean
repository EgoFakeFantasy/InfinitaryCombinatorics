import MorassTwoRepetition
import MorassAppend

/-! # Defining the last table by separation

Only codes from a single set K are used for the new last row. Witnesses
for intermediate products and moves are quantified over the model.
The old table is unchanged at every proper stage.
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


/-- The displayed factorization is b followed by p followed by t. -/
set_predicate Terminal_d / morassTwoTerminal_m (D U V κ θ i a m) in M :=
  ⟪Embedding_d(D,a,θ,m) ∧ ∃ j ∈ κ, i ∈ j ∧ ∃ c A x y p b t r,
    Cell_d(U,j,c,A) ∧ Piece_d(D,U,V,θ,j,x,y,p) ∧ Bounded_d(D,U,i,j,a,c,x,b) ∧
    Across_d(D,y,θ,t) ∧ Embedding_d(D,x,θ,r) ∧ Vertical_d(D,x,p,t,r) ∧ Vertical_d(D,a,b,r,m)⟫

set_predicate FinalCodes_d / morassTwoFinalCodes_m (D U V κ θ K F) in M :=
  ⟪∀ i m, rd_entry0_sat_l(i,m,F) ↔ i ∈ κ ∧ m ∈ K ∧
    ∃ a A, Cell_d(U,i,a,A) ∧ Terminal_d(D,U,V,κ,θ,i,a,m)⟫

structure LastTable (D U V κ θ K F T : M.Domain) : Prop where
  read : FinalCodes_d D U V κ θ K F
  add : Append_d U κ T θ F

theoremₛ last_table (Z : M.Models ZF) (D U V κ θ K : M.Domain) :
    ∃ F T, LastTable D U V κ θ K F T := by
  let I := pairs Z
  obtainₛ P, prod := ⟪κ × K⟫ using I
  obtainₛ F, read := ⟪w ∈ P | ∃ i m, kpair_sat_l(w,i,m) ∧
    ∃ a A, Cell_d(U,i,a,A) ∧ Terminal_d(D,U,V,κ,θ,i,a,m)⟫
  obtain ⟨T,h⟩ := append_row Z U κ θ F
  refine ⟨F,T,?_,h⟩
  intro i m
  constructor
  · rintro ⟨w,p,r⟩
    obtain ⟨wp,_,_,p',t⟩ := (read _).mp r
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    obtain ⟨_,ik,_,mk,p'⟩ := (prod _).mp wp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    exact ⟨ik,mk,t⟩
  rintro ⟨ik,mk,t⟩
  obtain ⟨w,p⟩ := I.total i m
  exact ⟨w,p,(read _).mpr ⟨(prod _).mpr ⟨i,ik,m,mk,p⟩,i,m,p,t⟩⟩

namespace LastTable
variable (L₀ : LastTable D U V κ θ K F T)
include L₀

theoremₛ before (jk : M.mem j κ) : Leg_d T i j m ↔ Leg_d U i j m := by
  constructor
  · rintro ⟨l,_,_,c,h⟩
    exact ⟨l,_,_,(L₀.add.1 j jk _ _).mp c,h⟩
  rintro ⟨l,_,_,c,h⟩
  exact ⟨l,_,_,(L₀.add.1 j jk _ _).mpr c,h⟩

theoremₛ top (table : Morass.Table_d U κ) (ik : M.mem i κ) (c : Cell_d U i a A) :
    Leg_d T i κ m ↔ M.mem m K ∧ Terminal_d D U V κ θ i a m := by
  constructor
  · rintro ⟨_,_,_,c',r⟩
    obtain ⟨rfl,rfl⟩ := (L₀.add.2 _ _).mp c'
    obtain ⟨_,mk,_,_,v,p⟩ := (L₀.read i m).mp r
    obtain ⟨rfl,rfl⟩ := table.eq ik c v
    exact ⟨mk,p⟩
  rintro ⟨mk,p⟩
  exact ⟨ik,_,_,L₀.add.last,(L₀.read i m).mpr ⟨ik,mk,a,A,c,p⟩⟩

theoremₛ table (Z : M.Models ZF) (u : Morass.Table_d U κ) (s : M.SuccessorOf H κ) :
    Morass.Table_d T H := by
  constructor
  · intro j jh
    rcases pred_cases Z s jh with rfl|jk
    · exact ⟨_,_,L₀.add.last⟩
    obtain ⟨_,_,c⟩ := u.cell jk
    exact ⟨_,_,(L₀.add.1 _ jk _ _).mpr c⟩
  intro j jh a A b B c d
  rcases pred_cases Z s jh with rfl|jk
  · obtain ⟨rfl,rfl⟩ := (L₀.add.2 _ _).mp d
    exact (L₀.add.2 _ _).mp c
  exact u.eq jk ((L₀.add.1 _ jk _ _).mp c) ((L₀.add.1 _ jk _ _).mp d)

theoremₛ upper (p : Proper_d (pairs Z) D U V κ θ)
    (s : M.SuccessorOf H κ) (v : Stages_d D T H) : Upper_d (pairs Z) κ θ D T :=
  ⟨⟨H,s,v⟩,fun _ l _ _ c => p.2.1 _ l _ _ ((L₀.add.1 _ l _ _).mp c),
    fun _ l _ _ c => p.2.2 _ l _ _ ((L₀.add.1 _ l _ _).mp c),F,L₀.add.last⟩

end LastTable

/-- The labels of a diagram lie in one ordinal of the same model. -/
theoremₛ label_space (ctx : Stage Z D H) :
    ∃ Y, M.IsOrdinal Y ∧ ∀ i, M.mem i H → ∀ x, Label_d D i x → M.mem x Y := by
  obtain ⟨U,sub⟩ := gather_bound Z D
  obtainₛ Y, read := ⟪x ∈ U | ∃ i ∈ H, Label_d(D,i,x)⟫
  have get : ∀ i, M.mem i H → ∀ x, Label_d D i x → M.mem x Y := by
    rintro i ih x ⟨_,_,c,l⟩
    exact (read _).mpr ⟨(sub _ _ _ c).1 _ l,i,ih,_,_,c,l⟩
  have ord {x} (m : M.mem x Y) : M.IsOrdinal x := by
    obtain ⟨_,_,ih,_,_,c,l⟩ := (read _).mp m
    exact (ctx.row ih c).1.mem l
  refine ⟨Y,(KP.ord0_iff_l (ZF.modelsKP Z)).mp ⟨?_,fun _ m => (ord m).transitive,?_⟩,get⟩
  · intro x xy y yx
    obtain ⟨_,i,ih,_,_,c,l⟩ := (read _).mp xy
    exact get i ih y ⟨_,_,c,(ctx.row ih c).1.transitive _ l _ yx⟩
  exact fun _ m _ n => KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ord m) (ord n)

end InfinitaryCombinatorics.Jensen.MorassTwo
