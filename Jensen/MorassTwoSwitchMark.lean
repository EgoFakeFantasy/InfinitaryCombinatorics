import MorassTwoGapSlot

/-! # Choosing either endpoint of each disjoint interval

Every selection is strictly increasing. In particular the choice can
be made according to the range of a map supplied after the intervals
have been constructed. All graphs live in the ambient model.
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

set_predicate BetweenMarks_d / morassTwoBetweenMarks_m (q v t) in M :=
  ⟪∀ i y, rd_entry0_sat_l(i,y,t) →
    rd_entry0_sat_l(i,y,q) ∨ rd_entry0_sat_l(i,y,v)⟫

set_predicate SwitchEntry_d / morassTwoSwitchEntry_m (m q v i y) in M :=
  ⟪((∃ j, rd_entry0_sat_l(j,i,m)) ∧ rd_entry0_sat_l(i,y,q)) ∨
    (¬ (∃ j, rd_entry0_sat_l(j,i,m)) ∧ rd_entry0_sat_l(i,y,v))⟫

set_predicate SwitchMark_d / morassTwoSwitchMark_m (m q v t) in M :=
  ⟪∀ i y, rd_entry0_sat_l(i,y,t) ↔ SwitchEntry_d(m,q,v,i,y)⟫

theoremₛ switch_mark (Z : M.Models ZF) (m : M.Domain) (aq : Arrow_d γ w q)
    (av : Fn0_d γ w v) : ∃ t, Fn0_d γ w t ∧ SwitchMark_d m q v t := by
  let I := pairs Z
  obtainₛ t, fn, read := ⟪i ∈ γ ↦ y ∈ w | SwitchEntry_d(m,q,v,i,y)⟫ using I
  case total =>
    intro i ig
    by_cases h : ∃ j, Rd_entry_d j i m
    · obtain ⟨_,e⟩ := aq.get ig
      exact ⟨_,.inl ⟨h,e⟩⟩
    obtain ⟨_,_,e⟩ := av.2.1 _ ig
    exact ⟨_,.inr ⟨h,e⟩⟩
  case unique =>
    rintro _ _ _ _ (⟨p,a⟩|⟨p,a⟩) (⟨r,e⟩|⟨r,e⟩)
    · exact aq.eq a e
    · exact (r p).elim
    · exact (p r).elim
    exact Transitions.value_unique av a e
  case bound =>
    rintro _ _ _ (⟨_,e⟩|⟨_,e⟩)
    · exact (aq.fn.bound_l e).2
    exact (av.bound_l e).2
  refine ⟨t,fn0_of_function_l (ZF.modelsKP Z) fn,fun i y => (read _ _).trans ⟨And.right,?_⟩⟩
  rintro (h|h)
  · exact ⟨(aq.fn.bound_l h.2).1,.inl h⟩
  exact ⟨(av.bound_l h.2).1,.inr h⟩

theoremₛ SwitchMark_d.between (sw : SwitchMark_d m q v t) : BetweenMarks_d q v t := by
  intro i y e
  rcases (sw _ _).mp e with a|b
  · exact .inl a.2
  exact .inr b.2

theoremₛ BetweenMarks_d.read (h : BetweenMarks_d q v t) (s₀ : GapSlots_d g d v)
    (ag : Arrow_d γ u g) (ad : Arrow_d u w d) (aq : Arrow_d γ w q)
    (mul : Product_d g d q) (iy : Rd_entry_d i y t) :
    ∃ x b, Rd_entry_d i x g ∧ Rd_entry_d x b d ∧ (y = b ∨ FirstSlot_d d x b y) := by
  rcases h _ _ iy with e|e
  · obtain ⟨_,a,b⟩ := mul.middle ag.fn ad.fn aq.fn e
    exact ⟨_,_,a,b,.inl rfl⟩
  obtain ⟨_,_,a,b,c⟩ := (s₀ _ _).mp e
  exact ⟨_,_,a,b,.inr c⟩

theoremₛ BetweenMarks_d.arrow (h : BetweenMarks_d q v t) (Z : M.Models ZF)
    (og : M.IsOrdinal γ) (ow : M.IsOrdinal w) (s₀ : GapSlots_d g d v)
    (ag : Arrow_d γ u g) (ad : Arrow_d u w d) (aq : Arrow_d γ w q)
    (mul : Product_d g d q) (fn : Fn0_d γ w t) : Arrow_d γ w t := by
  have step : ∀ i j y z, Rd_entry_d i y t → Rd_entry_d j z t → M.mem i j → M.mem y z := by
    intro i j y z iy jz ij
    obtain ⟨_,_,a,b,c⟩ := h.read s₀ ag ad aq mul iy
    obtain ⟨_,_,e,f',k⟩ := h.read s₀ ag ad aq mul jz
    have l := (ag.strict a e).mp ij
    have r := k.elim (fun eq => eq.symm ▸ (ad.strict b f').mp l)
      (fun cut => cut.2.1 _ l _ b)
    rcases c with rfl|c
    · exact r
    exact (ow.mem (fn.bound_l jz).2).transitive _ r _ c.1
  refine ⟨fn,?_⟩
  intro i j y z iy jz
  refine ⟨step _ _ _ _ iy jz,?_⟩
  intro yz
  apply Classical.byContradiction
  intro no
  apply KP.mem_irrefl_d (ZF.modelsKP Z) z
  rcases og.compare_eq_l Z.1 (fn.bound_l iy).1 (fn.bound_l jz).1 with eq|l|l
  · subst j
    exact Transitions.value_unique fn iy jz ▸ yz
  · exact (no l).elim
  exact (ow.mem (fn.bound_l jz).2).transitive _ yz _ (step _ _ _ _ jz iy l)

end InfinitaryCombinatorics.Jensen.MorassTwo
