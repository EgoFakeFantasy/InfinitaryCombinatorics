import MorassTwoMarkSupports
import MorassTwoTowerHeights
import MorassTwoLargeAtlasLaw

/-! # Reading the large-path condition entirely on proper levels

For a given projected system, more than θ full paths are equivalent
to more than θ incompatible unbounded supports for a single mark.
One may furthermore insist that every support be stationary in
any prescribed stationary set.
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


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ManyMarks_d / morassTwoManyMarks_m (D U V κ θ) in M using I :=
  ⟪∃ i a u P, MarkFamily_d(D,U,V,κ,θ,i,a,u,P) ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(P,θ)⟫

set_predicate StationaryMarks_d / morassTwoStationaryMarks_m (D U V κ θ S) in M using I :=
  ⟪∃ i a u P, MarkFamily_d(D,U,V,κ,θ,i,a,u,P) ∧ OnStationary_d(θ,S,P) ∧
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(P,θ)⟫

set_predicate ManyPaths_d / morassTwoManyPaths_m (E θ) in M using I :=
  ⟪∃ Q, (∀ p ∈ Q, Path_d(E,θ,p)) ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(Q,θ)⟫

end

theoremₛ StationaryMarks_d.many (h : StationaryMarks_d (pairs Z) D U V κ θ S) :
    ManyMarks_d (pairs Z) D U V κ θ := by
  obtain ⟨_,_,_,_,a₀,_,b₀⟩ := h
  exact ⟨_,_,_,_,a₀,b₀⟩

namespace PanelLimit
variable (ctx : PanelLimit Z D κ U V κ L θ R E)
include ctx

theoremₛ shared (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (low : Low_d κ D) (stat : Oc_stationary_d θ S)
    (large : ManyPaths_d (pairs Z) E θ) : StationaryMarks_d (pairs Z) D U V κ θ S := by
  obtain ⟨Q,all,big⟩ := large
  obtain ⟨J,ix⟩ := mark_index base
  obtain ⟨k,_,B,b,read⟩ := large_key_fibre base ht hu big
    (fun _ m => ctx.stationary_key base ht low ix stat (all _ m))
  obtain ⟨_,v⟩ := large_nonempty Z b
  have lim := (base.next ht).2.lim
  obtain ⟨_,c,_⟩ := oc_tail_club_l (ZF.modelsKP Z) lim (base.next ht).1
  obtain ⟨_,_,_,i,a,u,key,_⟩ := (read _ v).2 _ c
  obtain ⟨P,d,s,l⟩ := ctx.supports lim ix key (B := B) (S := S) fun _ m =>
    ⟨all _ (read _ m).1,(read _ m).2⟩
  exact ⟨i,a,u,P,d,s,fun h => b (smaller Z l h)⟩

theoremₛ paths (m : ManyMarks_d (pairs Z) D U V κ θ) : ManyPaths_d (pairs Z) E θ := by
  obtain ⟨_,_,_,_,f,b⟩ := m
  exact ctx.many f b

theoremₛ stationary_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (low : Low_d κ D)
    (stat : Oc_stationary_d θ S) :
    StationaryMarks_d (pairs Z) D U V κ θ S ↔ ManyPaths_d (pairs Z) E θ :=
  ⟨fun m => ctx.paths m.many,ctx.shared base ht hu low stat⟩

theoremₛ many_iff (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (hu : M.IsHartogsNumber (pairs Z) μ θ) (low : Low_d κ D) :
    ManyMarks_d (pairs Z) D U V κ θ ↔ ManyPaths_d (pairs Z) E θ :=
  ⟨ctx.paths,fun h => (ctx.shared base ht hu low
    (oc_stationary_self_l (base.next ht).2.lim) h).many⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
