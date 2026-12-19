import MorassFullCollapse
import MorassBounds

/-! # A club of first locations generated over the predecessor cardinal

Use one archive for every ordinal below the successor cardinal.
Closed points of a single function suffice for the existence, in
an earlier carrier, of a table of injections for the proper initial
segments.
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

variable (I : kpair_convention_l.Interpretation M) in

set_predicate TableClub_d / tableClub_m (ω A κ θ C) in M using I :=
  ⟪Oc_club_d(θ,C) ∧
    (∀ β ∈ θ, κ ∈ β → ∃ U L B W E s, Location_d(ω,A,β,U,L,B,W,E,s)) ∧
    ∀ β ∈ C, β ∈ θ ∧ κ ∈ β ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
      ∀ U L B W E s, Location_d(ω,A,β,U,L,B,W,E,s) →
        ∃ V J, EarlierTable_d(A,κ,β,U,V,J)⟫

theoremₛ table_club (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (all : ∀ x : M.Domain, L_d x) :
    ∃ T A C, Archive Z ω T A ∧ TableClub_d (pairs Z) ω A κ θ C := by
  obtain ⟨kt,top⟩ := base.next ht
  obtain ⟨J,tab⟩ := injection_table Z ht
  obtain ⟨Y,y⟩ := (pairs Z).total θ J
  obtain ⟨_,U,L,layer,yu⟩ := layers_cofinal Z base.hw all Y
  obtain ⟨tu,ju⟩ := y.mem_l M (layer.tr base.hw) yu
  obtain ⟨A,arc⟩ := archive_ex layer base.hw
  obtain ⟨B,W,E,l⟩ := arc.row layer (.inl rfl)
  have g := arc.good l
  have sub := g.tr _ tu
  obtainₛ p,one := ⟪{J}⟫
  have fp := (tiny_single Z base.hw J).finite (fun x m => (one x).mp m)
  have ctx : FullStages Z ω U B W E θ κ p :=
    ⟨top,⟨g.toBasis,g.sparseBase,g.sparseTop⟩,sub,kt,
      fun t m => ((one _).mp m).symm ▸ ju,fp⟩
  obtain ⟨C,club,closed⟩ := ctx.club
  refine ⟨U,A,C,arc,club,?_,?_⟩
  · intro β bt kb
    have bad := tab.loss_below arc l ju sub bt (ht.1.mem bt) kb
    exact arc.hierarchy.minimal ⟨g.tr _ (sub _ bt),L,B,W,E,l,bad⟩
  intro β m
  obtain ⟨bt,lim,kb,X,h⟩ := closed _ m
  refine ⟨bt,kb,lim,?_⟩
  intro P Q S H K s loc
  exact h.earlier arc l lim (ht.1.transitive _ bt) base.wk kb
    (h.1.2.1.2.1 _ ((one _).mpr rfl)) tab loc

end InfinitaryCombinatorics.Jensen.Morass
