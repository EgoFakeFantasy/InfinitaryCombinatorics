import MorassSeedRecovery

/-! # Lower tests respect the same change of seed

Inside a lower carrier the upper bound of the interval may itself
vary over all visible elements. No chosen enumeration is involved.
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

set_predicate InsideResponse_d / insideResponseMorass_m (U X H I) in M :=
  ⟪VisibleReduction_d(X,H,I) ∧ ∀ b ∈ U, b ∈ X → ExactCaps_d(b,X,H,I)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LowerTests_d / lowerTests_m (ω κ U B W s X i) in M using I :=
  ⟪Recovery_d(ω,κ,U,B,W,s,X,i) ∧
    ∀ r q, Sample_d(ω,κ,U,W,s,X,r,q) →
      ∀ H I, Hull_d(U,B,r,κ,q,q,H) → Hull_d(U,B,r,i,q,q,I) →
        InsideResponse_d(U,X,H,I)⟫

theoremₛ member_trace (iso : Mc_iso_d X P j) (tp : M.TransitiveSet P)
    (e : Rd_entry_d b d j) : OrdinalTrace_d j P b d :=
  ⟨tp _ (iso.function.bound_l e).2,fun _ _ f => iso.member _ _ _ _ f e⟩

theoremₛ InsideResponse_d.factor (big : InsideResponse_d U Y H J)
    (ctx : SeedMap Z ω κ i U B W s Y P j X V D R t k) (cp : Copies_d j A C)
    (f : Copies_d j J F) (g : Copies_d j I G)
    (ij : M.MemberSubset I J) (jh : M.MemberSubset J H) :
    InsideResponse_d U A H I ↔ InsideResponse_d V C F G := by
  refine and_congr (big.1.factor Z ctx.iso ctx.tp f g cp ij jh) ?_
  have eq {b d} (e : Rd_entry_d b d k) :
      ExactCaps_d b A H I ↔ ExactCaps_d d C F G :=
    (big.2 _ (ctx.cut.right _ (ctx.sy.iso.function.bound_l e).1)
      (ctx.cut.left _ (ctx.sy.iso.function.bound_l e).1)).factor ctx.iso
      (member_trace ctx.iso ctx.tp (ctx.graph _ _ e)) f g cp jh
  constructor
  · intro h d dv dc
    obtain ⟨b,e⟩ := ctx.sy.iso.onto _ dv
    exact (eq e).mp (h b (ctx.cut.right _ (ctx.sy.iso.function.bound_l e).1)
      ((ctx.along e cp).mpr dc))
  intro h b bu ba
  obtain ⟨d,dc,e⟩ := cp.1 _ ba
  have a := ctx.lift_edge e bu
  exact (eq a).mpr (h d (ctx.sy.iso.function.bound_l a).2 dc)

theoremₛ LowerTests_d.factor (big : LowerTests_d (pairs Z) ω κ U B W s Y i)
    (ctx : SeedMap Z ω κ i U B W s Y P j X V D R t k)
    (cp : Copies_d j A C) (ai : M.MemberSubset a i) :
    LowerTests_d (pairs Z) ω κ U B W s A a ↔
      LowerTests_d (pairs Z) ω i V D R t C a :=
  and_congr (big.1.factor ctx cp ai)
    (ctx.checks (L₁ := InsideResponse_d U Y) (L₂ := InsideResponse_d U A)
      (L₃ := InsideResponse_d V C) cp ai big.2
      (fun h f g ij jh => h.factor ctx cp f g ij jh))

end InfinitaryCombinatorics.Jensen.Morass
