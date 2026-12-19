import MorassLowerTests

/-! # Factorization of comparisons of first covering locations

A comparison carries the exact tests on its active cuts. The tests
transfer in both directions through an intermediate comparison.
In particular two comparisons to the same point give the comparison
between the projected points without a second choice of parameters.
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
set_predicate SpanComparison_d / spanComparison_m (ω κ β U B W s p i X) in M using I :=
  ⟪Hull_d(U,B,s,i,p,p,X) ∧ κ ∈ X ∧ Fix_d(B,s,κ,p,i) ∧ Started_d(s,X) ∧
    CutReflection_d(ω,κ,β,U,B,W,s,X,i)⟫

theoremₛ SpanComparison_d.condense
    (h : SpanComparison_d (pairs Z) ω κ β U B W s p i X)
    (H : Hierarchy Z ω A) (l : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p)
    (o : M.IsOrdinal β) (kb : M.mem κ β) (ik : M.mem i κ) (il : M.IsLimitOrdinal i) :
    ∃ V N D R F t m j δ, FirstSpan_d (pairs Z) ω A i δ V N D R F t ∧
      Standard_d (pairs Z) ω V N D t i m ∧ OrdinalTrace_d j V β δ ∧ M.mem i δ ∧
      M.IsOrdinal δ ∧ Condensed Z ω U B W s κ p X i V D R t m j ∧
      Reduct X V j L B W s N D R t := by
  have src := (H.good l.1).toBasis.cut l.2.2.2.1.1
  have g := h.2.2.2.2.guard src h.1.1 (sub_comp h.1.2.1.1 h.1.1)
  exact project_span H l std o kb ik il h.1 h.2.1 h.2.2.1 h.2.2.2.1 g

theoremₛ started_iff (sy : Sync X V j W s R t) (cp : Copies_d j Y Q) :
    Started_d s Y ↔ Started_d t Q := by
  constructor
  · rintro ⟨e,es,a⟩
    obtain ⟨f,ft,g⟩ := sy.push _ es (a.mono (cp.left sy.iso))
    exact ⟨f,ft,(g.on_iff sy.iso cp).mp a⟩
  rintro ⟨f,ft,b⟩
  obtain ⟨e,es,g⟩ := sy.pull _ ft
  exact ⟨e,es,(g.on_iff sy.iso cp).mpr b⟩

theoremₛ SpanComparison_d.factor
    (big : SpanComparison_d (pairs Z) ω κ β U B W s p i X)
    (cc : Condensed Z ω U B W s κ p X i V D R t m j)
    (ku : M.MemberSubset κ U) (tr : OrdinalTrace_d j V β δ)
    (ai : M.MemberSubset a i) (cp : Copies_d j Y Q) :
    SpanComparison_d (pairs Z) ω κ β U B W s p a Y ↔
      SpanComparison_d (pairs Z) ω i δ V D R t m a Q := by
  have ctx := seed_map cc ku big.2.1
  have hull : Hull_d U B s a p p Y ↔ Hull_d V D t a m m Q := by
    obtain ⟨H,g⟩ := cc.src.hull (sub_comp ai (sub_comp cc.db ku))
      (sub_comp cc.hull.2.1.2.1 cc.hull.1) (sub_comp cc.hull.2.1.2.1 cc.hull.1)
    obtain ⟨T,d,l⟩ := ctx.image (projects_all ..) ai cc.par g
    constructor
    · intro h
      obtain rfl := h.unique Z g
      exact d.unique Z cc.sy.iso cp ▸ l
    intro h
    obtain rfl := h.unique Z l
    exact d.unique_left Z cc.sy.iso cp ▸ g
  exact and_congr hull (and_congr (cp.at_edge cc.sy.iso ctx.ki)
    (and_congr (cc.fixed (projects_all ..) ai cc.par)
      (and_congr (started_iff cc.sy cp) (big.2.2.2.2.factor ctx tr cp ai))))

theoremₛ SpanComparison_d.intermediate
    (h : SpanComparison_d (pairs Z) ω κ β U B W s p i X)
    (arc : Archive Z ω T A) (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p)
    (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ) (kl : M.IsLimitOrdinal κ)
    (ik : M.mem i κ) (co : CofinalTrace_d β X) (jk : M.mem j κ)
    (test : LowerFixed_d (pairs Z) ω A κ β X j) : Fix_d B s κ p j :=
  loc.continuous_seed arc sm wk kl std.1.1 ik h.1 h.2.1 co
    (h.2.2.2.2.controls arc loc sm wk ik h.2.1 h.1.1 std.1.1 h.1.2.1.2.1) jk test

end InfinitaryCombinatorics.Jensen.Morass
