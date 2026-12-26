import StrongGuessShift

/-! # Transporting the exact rank graph through a shift -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


namespace Shift

theoremₛ carry_rank (h : Shift Z z C D f V) (rnk : Or_subset_rank_d (pairs Z) D τ r) :
    ∃ s, Or_subset_rank_d (pairs Z) V τ s ∧
      ∀ x u i, Rd_entry_d x u f → (Rd_entry_d u i s ↔ Rd_entry_d x i r) := by
  let I := pairs Z
  let rf := rnk.2.1.1.1
  obtainₛ (point) s, fn, graph := ⟪u ∈ V ↦ i ∈ τ |
    ∃ x, rd_entry0_sat_l(x,u,f) ∧ rd_entry0_sat_l(x,i,r)⟫ using I
  case value =>
    intro u m
    obtain ⟨x,e⟩ := (h.ran _).mp m
    obtain ⟨i,t,a⟩ := rf.2.2 x (h.arg e)
    refine ⟨i,t,⟨x,e,a⟩,?_⟩
    rintro j ⟨y,g,b⟩
    obtain rfl := h.injective e g
    exact rf.1.2 _ _ _ a b
  have eq (x u i) (e : Rd_entry_d x u f) : Rd_entry_d u i s ↔ Rd_entry_d x i r := by
    refine (graph _ _).trans ⟨?_,fun a => ⟨h.val e,x,e,a⟩⟩
    rintro ⟨_,y,g,b⟩
    exact (h.injective g e) ▸ b
  refine ⟨s,⟨rnk.1,⟨⟨fn,?_⟩,?_⟩,?_⟩,eq⟩
  · intro u v i a b
    obtain ⟨_,x,e,p⟩ := (graph _ _).mp a
    obtain ⟨_,y,g,q⟩ := (graph _ _).mp b
    obtain rfl := rnk.2.1.1.2 _ _ _ p q
    exact h.fn.1.2 _ _ _ e g
  · intro i m
    obtain ⟨x,d,a⟩ := rnk.2.1.2 _ m
    obtain ⟨u,_,e⟩ := h.fn.2.2 _ d
    exact ⟨u,h.val e,(eq _ _ _ e).mpr a⟩
  intro u i a j
  obtain ⟨_,x,e,p⟩ := (graph _ _).mp a
  refine (rnk.2.2 _ _ p _).trans ⟨?_,?_⟩
  · rintro ⟨y,d,l,q⟩
    obtain ⟨v,_,g⟩ := h.fn.2.2 _ d
    exact ⟨v,h.val g,h.strict g e l,(eq _ _ _ g).mpr q⟩
  rintro ⟨v,m,l,q⟩
  obtain ⟨y,g⟩ := (h.ran _).mp m
  exact ⟨y,h.arg g,h.source_lt g e l,(eq _ _ _ g).mp q⟩

theoremₛ short (h : Shift Z z C D f V) (ko : M.IsOrdinal κ) (s : Short κ D) : Short κ V := by
  obtain ⟨_,_,le,r⟩ := (short_iff_rank Z ko h.ord h.club.1.1).mp s
  obtain ⟨_,p,_⟩ := h.carry_rank r
  exact short_of_rank Z le p

theoremₛ trace (h : Shift Z z C D f V) (p : Shift Z y B E g W)
    (cut : Trace D y E) (same : ∀ x u v, Rd_entry_d x u f → Rd_entry_d x v g → u = v) :
    Trace V y W := by
  intro v
  constructor
  · intro m
    obtain ⟨x,e⟩ := (p.ran _).mp m
    obtain ⟨u,_,a⟩ := h.fn.2.2 _ ((cut _).mp (p.arg e)).1
    exact ⟨same _ _ _ a e ▸ h.val a,p.limit e⟩
  rintro ⟨m,l⟩
  obtain ⟨x,e⟩ := (h.ran _).mp m
  obtain ⟨u,_,a⟩ := p.fn.2.2 _ ((cut _).mpr ⟨h.arg e,h.right e p.ord l⟩)
  exact (same _ _ _ e a).symm ▸ p.val a

end Shift

end InfinitaryCombinatorics.Jensen.StrongGuessing
