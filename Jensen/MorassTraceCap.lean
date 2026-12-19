import MorassVisibleReduction

/-! # Testing a bound on the smaller seed

A visible bound is exact when it bounds the large hull as soon
as it bounds the small one. This formulation composes by implication
and restricts by monotonicity.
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

set_predicate CapsAt_d / capsAtMorass_m (β H b) in M :=
  ⟪∀ z ∈ β, z ∈ H → z ∈ b⟫

set_predicate ExactCaps_d / exactCapsMorass_m (β X H I) in M :=
  ⟪∀ b ∈ β, b ∈ X → CapsAt_d(β,I,b) → CapsAt_d(β,H,b)⟫

set_predicate CutResponse_d / cutResponseMorass_m (β X H I) in M :=
  ⟪Caps_d(β,X,H) ∧ ExactCaps_d(β,X,H,I) ∧ VisibleReduction_d(X,H,I)⟫

theoremₛ caps_at_image (iso : Mc_iso_d Y P j) (tr : OrdinalTrace_d j P β δ)
    (cp : Copies_d j J D) (ba : Rd_entry_d b a j) :
    CapsAt_d β J b ↔ CapsAt_d δ D a := by
  constructor
  · intro h t td m
    obtain ⟨x,xj,e⟩ := cp.2 _ m
    exact (iso.member _ _ _ _ e ba).mp (h x ((tr.2 _ _ e).mpr td) xj)
  intro h x xb m
  obtain ⟨t,td,e⟩ := cp.1 _ m
  exact (iso.member _ _ _ _ e ba).mpr (h t ((tr.2 _ _ e).mp xb) td)

theoremₛ ExactCaps_d.factor (big : ExactCaps_d β Y H J)
    (iso : Mc_iso_d Y P j) (tr : OrdinalTrace_d j P β δ)
    (cp : Copies_d j J D) (sub : Copies_d j I E) (base : Copies_d j X Q)
    (jh : M.MemberSubset J H) :
    ExactCaps_d β X H I ↔ ExactCaps_d δ Q D E := by
  constructor
  · intro h a ad aq cap
    obtain ⟨b,bx,ba⟩ := base.2 _ aq
    have bound := h _ ((tr.2 _ _ ba).mpr ad) bx ((caps_at_image iso tr sub ba).mpr cap)
    exact (caps_at_image iso tr cp ba).mp (fun _ m n => bound _ m (jh _ n))
  intro h b bb bx cap
  obtain ⟨a,aq,ba⟩ := base.1 _ bx
  have bound := h _ ((tr.2 _ _ ba).mp bb) aq ((caps_at_image iso tr sub ba).mp cap)
  exact big _ bb (base.left iso _ bx) ((caps_at_image iso tr cp ba).mpr bound)

theoremₛ ExactCaps_d.bounds (big : ExactCaps_d β Y H J)
    (iso : Mc_iso_d Y P j) (tr : OrdinalTrace_d j P β δ)
    (cp : Copies_d j J D) (base : Copies_d j X Q) (jh : M.MemberSubset J H) :
    Caps_d β X H ↔ Caps_d δ Q D := by
  constructor
  · rintro ⟨b,bb,bx,cap⟩
    obtain ⟨a,aq,ba⟩ := base.1 _ bx
    exact ⟨a,(tr.2 _ _ ba).mp bb,aq,
      (caps_at_image iso tr cp ba).mp (fun _ m n => cap _ m (jh _ n))⟩
  rintro ⟨a,ad,aq,cap⟩
  obtain ⟨b,bx,ba⟩ := base.2 _ aq
  have bb := (tr.2 _ _ ba).mpr ad
  exact ⟨b,bb,bx,big _ bb (base.left iso _ bx) ((caps_at_image iso tr cp ba).mpr cap)⟩

theoremₛ CutResponse_d.factor (big : CutResponse_d β Y H J)
    (Z : M.Models ZF) (iso : Mc_iso_d Y P j) (tp : M.TransitiveSet P)
    (tr : OrdinalTrace_d j P β δ)
    (cp : Copies_d j J D) (sub : Copies_d j I E) (base : Copies_d j X Q)
    (ij : M.MemberSubset I J) (jh : M.MemberSubset J H) :
    CutResponse_d β X H I ↔ CutResponse_d δ Q D E :=
  and_congr (big.2.1.bounds iso tr cp base jh) (and_congr
    (big.2.1.factor iso tr cp sub base jh)
    (big.2.2.factor Z iso tp cp sub base ij jh))

end InfinitaryCombinatorics.Jensen.Morass
