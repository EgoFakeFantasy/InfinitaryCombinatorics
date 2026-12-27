import InfinitaryCombinatorics.Constructible.MorassTwoTwinChange
import InfinitaryCombinatorics.Constructible.MorassTwoPairStart
import MorassTwoAnchorStep

/-! # Starting the distinguished map and opening all cuts

The first horizontal map is chosen inside a rooted tower. For a
successor, an auxiliary ordinal embedding with a gap at every input
is obtained by reusing the construction of a roomy entrance.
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

theoremₛ Tower_d.open_every_input (src : Tower_d (pairs Z) κ D N U H i a)
    (base : Base Z ω κ) (root : Rooted_d U H) (xa : M.mem x a)
    (mk : RowMark_d D x σ f) :
    ∃ γ t, M.mem γ κ ∧ Arrow_d σ γ t ∧ ∀ b, M.mem b σ → ArrowGap_d t b := by
  obtain ⟨u,A,c,af⟩ := mk
  obtain ⟨_,_,_,_,_,_,_,_,_,top,keep,leg,⟨_,cb⟩,gaps,_⟩ :=
    src.roomy_entrance base root (.inr xa) c base.wk (show M.MemberSubset u u from fun _ h => h)
  have low := (top.upper base.ord).low
  have xn := (src.upper base.ord).low.down src.2.1.predecessor_mem xa
  have cx := ((keep.copies src).1 _ xn _ _).mpr c
  have bn := top.2.1.predecessor_mem
  have ae := low.arrow bn cx cb leg
  obtain ⟨_,at',mul⟩ := arrow_product Z af ae
  refine ⟨_,_,top.2.2.2.1 _ bn _ _ cb,at',?_⟩
  intro _ bs
  obtain ⟨_,bx⟩ := af.get bs
  exact ((gaps _).mpr (af.fn.bound_l bx).2).lift_last af ae at' mul bx

theoremₛ OrdinalPlan_d.anchor_start (plan : OrdinalPlan_d κ κ B) (base : Base Z ω κ) :
    ∃ a r, ∀ h, M.mem h κ → (∀ t, ¬ M.mem t h) → ∃ D U i x f z p,
      PairCode_d a D U i x f z p ∧ PairState_d (pairs Z) κ B B h D U i x f z p ∧
        AnchorState_d B a r h D U i x f z p := by
  obtain ⟨l,lk,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) (show ∃ x, M.mem x κ from ⟨_,base.wk⟩)
  have zero (t) (tl : M.mem t l) := least _ (base.ord.transitive _ lk _ tl) tl
  obtain ⟨_,_,c⟩ := plan.rows.cell lk
  have small := plan.small lk c
  obtain ⟨D,U,i,x,f,z,_,top,root,pt,m,xz,zt,_⟩ := rooted_pair base small small
  obtain ⟨_,_,ci,za⟩ := id zt
  obtain ⟨_,_,tower,_⟩ := top.top ci
  have low := (tower.upper base.ord).low
  have zn := low.down tower.2.1.predecessor_mem za
  obtain ⟨r,leg⟩ := Initial.some_map low zn xz
  obtain ⟨p,q,mul⟩ := m.along low zn leg
  obtain ⟨a,code⟩ := pair_code Z D U i x f z p
  refine ⟨a,r,?_⟩
  intro h _ empty
  have eq := Z.1.eq_of_same_members h l fun t =>
    ⟨fun v => (empty t v).elim,fun v => (zero t v).elim⟩
  subst h
  refine ⟨_,_,_,_,_,_,_,code,⟨⟨top,root,pt,?_⟩,xz,zt,?_⟩,r,
    ⟨leg,_,_,_,_,_,_,_,code,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,mul,?_⟩
  · exact fun _ _ d => (plan.rows.eq lk c d).1 ▸ m
  · exact fun _ _ d => (plan.rows.eq lk c d).1 ▸ q
  exact fun _ _ s => (zero _ s.predecessor_mem).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
