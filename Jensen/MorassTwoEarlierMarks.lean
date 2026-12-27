import MorassTwoRoomInstallation

/-! # The same table factors every incoming arrow

When every label has a gap, no test on the new chart
remains. The real composite is the image of the old leg
under the single upper embedding supplied by the pivot.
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

set_predicate FactorsInto_d / morassTwoFactorsInto_m (D i b u w α m n R) in M :=
  ⟪∀ j σ A f β t z, Leg_d(D,j,i,f) → Cell_d(D,j,σ,A) →
    Formula.satisfies_isOrdinal_iff(β) → (∀ x ∈ β, x ∈ α) → Arrow_d(σ,β,t) →
    TrackCode_d(z,σ,β,f,t) → ∃ g r, rd_entry0_sat_l(z,g,R) ∧ Leg_d(D,j,b,r) ∧
    Image_d(n,j,i,f,r) ∧ Product_d(f,m,r) ∧ PlacedMarks_d(u,β,w,α,m,f,t,g) ∧ Product_d(t,g,r)⟫

theoremₛ CarriesAt_d.factors (p : CarriesAt_d D a n i b m)
    (st : Stage Z D N) (bn : M.mem b N) (ci : Cell_d D i u A)
    (room : RowRoom_d D i b u w α u m) (tab : MarkTable_d u w α m R) :
    FactorsInto_d D i b u w α m n R := by
  intro j σ B f β t z leg cj ob ba at' c
  have isrc := st.down bn room.1.1
  have af := st.arrow isrc cj ci leg
  have valid : ReadyChart_d u α m σ β f t :=
    ⟨(st.row (st.down isrc leg.1) cj).1,ob,ba,af,at',
      fun _ _ e _ => (room.2.2.1 _).mpr (af.fn.bound_l e).2⟩
  obtain ⟨g,e,h⟩ := tab.get c valid
  obtain ⟨r,mr,img,mul⟩ := p.2 _ _ leg
  refine ⟨g,r,e,mr,img,mul,h,?_⟩
  intro x y v xy yv
  obtain ⟨_,u'⟩ := af.get (at'.fn.bound_l xy).1
  obtain ⟨_,v'⟩ := room.2.2.2.1.get (af.fn.bound_l u').2
  obtain rfl := h.1.1.eq yv (h.1.2.1 _ _ _ _ u' xy v')
  exact mul _ _ _ u' v'

theoremₛ CommonBranch_d.arrows
    (p : CommonBranch_d (pairs Z) κ D U h a i u α u F K W R k l b c w m n)
    (base : Base Z ω κ) (src : Tower_d (pairs Z) κ D N U H h a)
    (ia : Le_d i a) (ci : Cell_d D i u A) :
    ∃ j g P, Leg_d W h j g ∧ CarriesAt_d F a g i b m ∧
      MarkTable_d u w α m P ∧ FactorsInto_d F i b u w α m g P := by
  obtain ⟨_,lk,last,keep,⟨_,ck⟩,room,_,_,_,⟨j,g,_,leg,carry⟩,⟨P,table⟩,_⟩ := p
  have cp := (keep.copies src).1
  have ci' := (cp _ ((Le_d.pred Z src.2.1).mpr ia) _ _).mpr ci
  have st := last.upper base.ord
  have kr := st.ord.transitive _ last.2.2.2.2.2.1.predecessor_mem _ lk.predecessor_mem
  exact ⟨j,g,P,leg,carry,table,carry.factors st.low (st.bound _ kr _ _ ck) ci' room table⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
