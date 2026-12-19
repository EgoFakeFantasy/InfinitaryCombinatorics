import MorassOrdinalFamily
import MorassLocalTop

/-! # Realizing selected charts by two-point comparisons

Both the row index and point coordinates may change. Retain
cofinally many charts per label. Rectangles for individual points
and the endpoint suffice to carry a whole chart on one map.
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

set_predicate Retains_d / retains_m (κ θ R Q) in M :=
  ⟪∀ β ∈ θ, ∀ l ∈ κ, ∃ i j F H, l ∈ i ∧ l ∈ j ∧
    rd_entry0_sat_l(i,F,R) ∧ EndsAt_d(F,β) ∧ rd_entry0_sat_l(j,H,Q) ∧
    ∀ x t, rd_entry0_sat_l(x,t,F) → ∃ y, rd_entry0_sat_l(y,t,H)⟫

set_predicate PairMaps_d / pairMaps_m (κ θ D Q) in M :=
  ⟪∀ i F, rd_entry0_sat_l(i,F,Q) → i ∈ κ ∧
    (∀ x y t u, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(y,u,F) →
      (Same_d(x,y) ↔ Same_d(t,u))) ∧
    ∃ t ∈ θ, ∃ a, rd_entry0_sat_l(a,t,F) ∧
      ∀ x u, rd_entry0_sat_l(x,u,F) → (Same_d(x,a) ∨ x ∈ a) ∧
        ∀ j H b, i ∈ j → rd_entry0_sat_l(j,H,Q) → rd_entry0_sat_l(b,t,H) →
          ∃ y, rd_entry0_sat_l(y,u,H) ∧ Rect_d(D,i,x,a,j,y,b)⟫

theoremₛ PairMaps_d.anchor (p : PairMaps_d κ θ D Q) (ctx : Stage Z D κ)
    (m : Rd_entry_d i F Q) : ∃ t, M.mem t θ ∧ Anchor_d D Q i F t := by
  obtain ⟨_,_,t,mt,a,e,l⟩ := p _ _ m
  refine ⟨t,mt,⟨a,e⟩,?_⟩
  intro j H b ij n d
  obtain ⟨_,_,f,g,_,ab⟩ := (l _ _ e).2 j H b ij n d
  refine ⟨f,g,?_⟩
  intro x u c
  rcases (l _ _ c).1 with eq|xa
  · have et := ((p _ _ m).2.1 _ _ _ _ c e).mp eq
    subst x
    subst u
    exact ⟨b,ab,d⟩
  obtain ⟨y,h,r⟩ := (l _ _ c).2 j H b ij n d
  exact ⟨y,ctx.match_at (p _ _ n).1 r xa g ab,h⟩

theoremₛ OrdinalFamily_d.pair (r : OrdinalFamily_d κ θ R)
    (keep : Retains_d κ θ R Q) (bt : M.mem β θ) (ab : M.mem α β) :
    ∃ j H x y, Rd_entry_d j H Q ∧ Rd_entry_d x α H ∧ Rd_entry_d y β H := by
  obtain ⟨l,lk,c⟩ := r.2.1 β bt α ab
  obtain ⟨_,_,_,_,li,_,m,e,n,h⟩ := keep β bt l lk
  obtain ⟨_,a⟩ := c _ _ li m e
  obtain ⟨_,b⟩ := e.1
  obtain ⟨_,u⟩ := h _ _ a
  obtain ⟨_,v⟩ := h _ _ b
  exact ⟨_,_,_,_,n,u,v⟩

theoremₛ OrdinalFamily_d.localCharts (r : OrdinalFamily_d κ θ R)
    (keep : Retains_d κ θ R Q) (p : PairMaps_d κ θ D Q)
    (base : Base Z ω κ) (o : M.IsOrdinal θ) (d : Diagram_d D κ) :
    LocalCharts_d D κ Q θ := by
  have cofinal β (bt : M.mem β θ) l (lk : M.mem l κ) :
      ∃ j y, M.mem l j ∧ Places_d Q β j y := by
    obtain ⟨_,_,_,_,_,lj,_,⟨⟨_,b⟩,_⟩,n,h⟩ := keep β bt l lk
    obtain ⟨_,v⟩ := h _ _ b
    exact ⟨_,_,lj,_,n,v⟩
  refine ⟨fun _ _ m => ⟨(p _ _ m).1,(p _ _ m).2.1,
    p.anchor (Z := Z) ⟨base.ord,d⟩ m⟩,cofinal,?_⟩
  intro α at' β bt
  rcases o.compare_eq_l Z.1 at' bt with rfl|l|l
  · obtain ⟨_,_,_,_,n,v⟩ := cofinal _ at' _ base.wk
    exact ⟨_,_,_,_,n,v,v⟩
  · exact r.pair keep bt l
  obtain ⟨_,_,_,_,n,v,w⟩ := r.pair keep at' l
  exact ⟨_,_,_,_,n,w,v⟩

end InfinitaryCombinatorics.Jensen.Morass
