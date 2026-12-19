import MorassPauseGate

/-! # Inclusion maps follow from straightening

Every earlier row reaches the least point of a later row. Straightening
through that point makes the image an initial segment. By extensionality
the resulting map fixes every input.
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

theoremₛ Arrow_d.fixed_of_initial (a : Arrow_d u w f) (Z : M.Models ZF)
    (o : M.IsOrdinal u) (init : ∀ x y, Rd_entry_d x y f →
      ∀ z, M.mem z y → ∃ t, Rd_entry_d t z f) :
    Fixed_d u f := by
  intro b bu
  obtainₛ S,read := ⟪x ∈ u | ¬ rd_entry0_sat_l(x,x,f)⟫
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,xs,m⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨b,(read b).mpr ⟨bu,bad⟩⟩
  obtain ⟨xu,n⟩ := (read x).mp xs
  have fix {t} (tx : M.mem t x) : Rd_entry_d t t f :=
    Classical.byContradiction fun l => m t ((read _).mpr ⟨o.transitive _ xu _ tx,l⟩) tx
  obtain ⟨y,xy⟩ := a.get xu
  have eq : x = y := by
    apply Z.1.eq_of_same_members
    intro t
    refine ⟨fun tx => (a.strict (fix tx) xy).mp tx,?_⟩
    intro ty
    obtain ⟨v,vt⟩ := init _ _ xy _ ty
    have vx := (a.strict vt xy).mpr ty
    exact a.eq (fix vx) vt ▸ vx
  exact n (eq.symm ▸ xy)

theoremₛ Stage.straight_includes (ctx : Stage Z D h)
    (st : Straighten_d D h) : Inclusions_d D h := by
  intro j jh w A d i ij u B c
  have row := ctx.row jh d
  obtain ⟨y,yw,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) row.2.1
  obtain ⟨x,e⟩ := ctx.reaches jh _ ij y ⟨w,A,d,yw⟩
  obtain ⟨f,m,xy,s⟩ := st _ jh _ _ _ e
  have a := ctx.arrow jh c d m
  refine ⟨f,ctx.entry jh d m,a.fixed_of_initial Z (ctx.row (ctx.down jh ij) c).1 ?_⟩
  intro t b tb z zb
  have zw := row.1.transitive _ (a.fn.bound_l tb).2 _ zb
  rcases row.1.compare_eq_l Z.1 yw zw with rfl|yz|zy
  · exact ⟨_,xy⟩
  · exact s _ _ _ tb yz zb
  exact (min _ zw zy).elim

end InfinitaryCombinatorics.Jensen.Morass
