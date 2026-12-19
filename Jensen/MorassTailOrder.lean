import MorassCanopy

/-! # Finding a long interval above a specified path

Removing a bounded initial segment from a large family still leaves
more than κ paths. Rank that tail in the model and take the path of
any requested rank below κ.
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

set_predicate TailRank_d / tailRank_m (D P p F) in M :=
  ⟪(∀ q, (∃ x, rd_entry0_sat_l(q,x,F)) ↔ (q ∈ P ∧ Below_d(D,p,q))) ∧
    (∀ q x y, rd_entry0_sat_l(q,x,F) → rd_entry0_sat_l(q,y,F) → Same_d(x,y)) ∧
    (∀ q r x y, rd_entry0_sat_l(q,x,F) → rd_entry0_sat_l(r,y,F) →
      (Below_d(D,q,r) ↔ x ∈ y)) ∧
    ∀ q r x, rd_entry0_sat_l(q,x,F) → rd_entry0_sat_l(r,x,F) → Same_d(q,r)⟫

theoremₛ TailRank_d.mem (t : TailRank_d D P p F) (qx : Rd_entry_d q x F) :
    M.mem q P ∧ Below_d D p q := (t.1 q).mp ⟨x,qx⟩

theoremₛ TailRank_d.order (t : TailRank_d D P p F) (qx : Rd_entry_d q x F)
    (ry : Rd_entry_d r y F) : Below_d D q r ↔ M.mem x y := t.2.2.1 q r x y qx ry

theoremₛ TailRank_d.inj (t : TailRank_d D P p F) (qx : Rd_entry_d q x F)
    (rx : Rd_entry_d r x F) : q = r := t.2.2.2 _ _ _ qx rx

theoremₛ Line.tail (ctx : Line Z D κ P)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : NarrowLevels_d D κ κ) (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ)
    (mp : M.mem p P) : ∃ F, TailRank_d D P p F ∧ ∀ x, M.mem x κ → ∃ q, Rd_entry_d q x F := by
  let I := pairs Z
  obtain ⟨kθ,b⟩ := base.next ht
  obtainₛ A, read := ⟪q ∈ P | Below_d(D,p,q)⟫
  obtainₛ B, cut := ⟪q ∈ P | UnderPath_d(D,q,p)⟫
  obtain ⟨w,F,wo,bij,o⟩ := ctx.rank_subset (A := A) (fun _ m => ((read _).mp m).1)
  have fn := fn0_of_function_l (ZF.modelsKP Z) bij.1.1
  have sub : M.MemberSubset κ w := by
    have no : ¬ M.MemberSubset w κ := by
      intro wk
      have sa := (few_mem Z kθ).subsize
        (smaller Z ⟨F,bij.1⟩ (ZF.exists_inclusionInjection Z I wk))
      have sb := ctx.segment b kθ (fun i ik u C c =>
        b.ord.transitive _ kθ _ (width i ik u C c)) mp (A := B) (fun q m => (cut _).mp m)
      have un : M.IsUnionOfTwo P A B := by
        intro q
        constructor
        · intro mq
          rcases ctx.cmp mp mq with e|l|l
          · exact .inr ((cut q).mpr ⟨mq,.inl e.symm⟩)
          · exact .inl ((read q).mpr ⟨mq,l⟩)
          exact .inr ((cut q).mpr ⟨mq,.inr l⟩)
        exact fun h => h.elim (fun m => ((read q).mp m).1) (fun m => ((cut q).mp m).1)
      obtain ⟨δ,dθ,r⟩ := b.union sa sb un
      exact big (smaller Z r ((ht.2 _ (b.ord.mem dθ)).mp dθ))
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) base.ord wo with rfl|kw|wk
    · exact sub_id _
    · exact wo.transitive _ kw
    exact (no (base.ord.transitive _ wk)).elim
  refine ⟨F,⟨?_,fun _ _ _ a b => Transitions.value_unique fn a b,o,bij.1.2⟩,?_⟩
  · intro q
    refine Iff.trans ?_ (read q)
    constructor
    · rintro ⟨_,e⟩
      exact (fn.bound_l e).1
    intro m
    obtain ⟨_,_,e⟩ := fn.2.1 q m
    exact ⟨_,e⟩
  intro x xk
  obtain ⟨_,_,a⟩ := bij.2 x (sub _ xk)
  exact ⟨_,a⟩

end InfinitaryCombinatorics.Jensen.Morass
