import MorassTwoMarkPullback

/-! # The jump set after transport

The jump set of the composite is exactly the union of the transport jumps
and the marked jumps of the prescribed comparison. The sets can overlap.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate TransportedChange_d / morassTwoTransportedChange_m (t f g d m) in M :=
  ⟪MarkPullback_d(t,f,g,m) ∧ ∀ x, ArrowGap_d(m,x) ↔
    ArrowGap_d(d,x) ∨ ∃ i, rd_entry0_sat_l(i,x,f) ∧ ArrowGap_d(t,i)⟫

theoremₛ MarkChange_d.transport (c : MarkChange_d t p g n) (Z : M.Models ZF)
    (ou : M.IsOrdinal u) (ov : M.IsOrdinal v) (ow : M.IsOrdinal w)
    (af : Arrow_d σ u f) (ap : Arrow_d σ v p)
    (ad : Arrow_d u v d) (an' : Arrow_d v w n) (am : Arrow_d u w m)
    (fd : Product_d f d p) (dn : Product_d d n m) : TransportedChange_d t f g d m := by
  refine ⟨c.pull Z ou af ap ad an' am fd dn,?_⟩
  intro x
  constructor
  · intro gap
    obtain ⟨_,xz,_⟩ := id gap
    obtain ⟨_,xy,_⟩ := dn.middle ad.fn an'.fn am.fn xz
    rcases gap.factors Z ad an' am ow dn xy with u|e
    · exact .inl u
    obtain ⟨i,b,h⟩ := c.2.2.2 _ e
    obtain ⟨_,p,q⟩ := fd.middle af.fn ad.fn ap.fn b
    exact .inr ⟨i,ad.inj Z ou q xy ▸ p,h⟩
  rintro (gap|⟨i,ix,gap⟩)
  · exact gap.lift_first ad an' am ov dn
  obtain ⟨_,xy⟩ := ad.get (af.fn.bound_l ix).2
  exact (c.2.2.1 _ _ (fd _ _ _ ix xy) gap).lift_last ad an' am dn xy

theoremₛ TransportedChange_d.exact_iff (p : TransportedChange_d t f g d m) :
    MarkChange_d t f g m ↔
      ∀ x, ArrowGap_d d x → ∃ i, Rd_entry_d i x f ∧ ArrowGap_d t i := by
  refine ⟨fun c _ gap => c.2.2.2 _ ((p.2 _).mpr (.inl gap)),
    fun h => ⟨p.1.1,p.1.2,fun i x e a => (p.2 x).mpr (.inr ⟨i,e,a⟩),?_⟩⟩
  intro x gap
  exact ((p.2 x).mp gap).elim (h x) id

end InfinitaryCombinatorics.Jensen.MorassTwo
