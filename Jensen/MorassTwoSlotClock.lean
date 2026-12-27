import MorassTwoClockChoice

/-! # One continuous cofinal clock for a second plan

The tower may have been built over a different terminal plan.
This clock sees a cut made at stage i when its label appears at
stage i + 1.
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

set_predicate SlotClock_d / morassTwoSlotClock_m (C κ F ξ q p) in M :=
  ⟪Arrow_d(κ,ξ,p) ∧ (∀ i a, rd_entry0_sat_l(i,a,p) → κ ∈ a) ∧
    (∀ r ∈ ξ, ∃ i a, rd_entry0_sat_l(i,a,p) ∧ r ∈ a) ∧
    (∀ i a, rd_entry0_sat_l(i,a,p) → Formula.satisfies_isLimitOrdinal_iff(i) →
      ∀ r ∈ a, ∃ k ∈ i, ∃ b, rd_entry0_sat_l(k,b,p) ∧ r ∈ b) ∧
    ∀ k i b a, Formula.satisfies_isSuccessor_iff(i,k) →
      rd_entry0_sat_l(k,b,p) → rd_entry0_sat_l(i,a,p) → ClockJoin_d(C,κ,F,ξ,q,i,b,a)⟫

theoremₛ arrow_of_rise (Z : M.Models ZF) (oh : M.IsOrdinal h) (ox : M.IsOrdinal ξ)
    (fn : Fn0_d h ξ p) (rise : ∀ k l b a, Rd_entry_d k b p → Rd_entry_d l a p →
      M.mem k l → M.mem b a) : Arrow_d h ξ p := by
  refine ⟨fn,?_⟩
  intro k l b a e f'
  refine ⟨rise _ _ _ _ e f',?_⟩
  intro ba
  apply Le_d.lt_of_not_rev Z (oh.mem (fn.bound_l e).1) (oh.mem (fn.bound_l f').1)
  rintro (rfl|lk)
  · obtain rfl := Transitions.value_unique fn e f'
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ ba
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((ox.mem (fn.bound_l f').2).transitive _ ba _ (rise _ _ _ _ f' e lk))

theoremₛ ClockRun.arrow (run : ClockRun Z C κ F ξ q s p h) (ox : M.IsOrdinal ξ) :
    Arrow_d h ξ p :=
  arrow_of_rise Z run.seq.1 ox (fn0_of_function_l (ZF.modelsKP Z) run.fn)
    (fun _ _ _ _ => run.inc)

theoremₛ ClockRun.clock (run : ClockRun Z C κ F ξ q s p κ) (lim : M.IsLimitOrdinal κ)
    (guide : M.IsCofinalOrdinalSequence (pairs Z) s κ ξ) : SlotClock_d C κ F ξ q p := by
  refine ⟨run.arrow guide.1.1,fun _ _ => run.high,?_,?_,?_⟩
  · intro r rξ
    obtain ⟨_,ran,un⟩ := guide.isLimit.2.2
    obtain ⟨_,m,l⟩ := (un _).mp rξ
    obtain ⟨k,e⟩ := (ran _).mp m
    have hk := (guide.isIncreasing.1.1.2.2 _).mpr ⟨_,e⟩
    obtain ⟨_,_,pred⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem hk)
    obtain ⟨_,aξ,h⟩ := run.fn.2.2 _ (below_limit Z lim hk pred)
    obtain ⟨_,_,v⟩ := run.fn.2.2 _ hk
    obtain ⟨_,sub,w⟩ := run.step _ _ h
    have rise := (w.2.2.2.2 _ _ pred ((sub.2 _ _).mpr ⟨pred.predecessor_mem,v⟩)).1 _ e
    exact ⟨_,_,h,(guide.1.1.mem aξ).transitive _ rise _ l⟩
  · intro i a e li r ra
    obtain ⟨_,sub,w⟩ := run.step _ _ e
    obtain ⟨_,_,v,lt⟩ := w.2.2.2.1 li _ ra
    exact ⟨_,((sub.2 _ _).mp v).1,_,((sub.2 _ _).mp v).2,lt⟩
  intro k i b a pred e f'
  obtain ⟨_,sub,w⟩ := run.step _ _ f'
  exact (w.2.2.2.2 _ _ pred ((sub.2 _ _).mpr ⟨pred.predecessor_mem,e⟩)).2

theoremₛ Timing.clock (ctx : Timing Z κ γ F N ξ q) (base : Base Z ω κ)
    (plan : TerminalPlan_d κ θ γ Γ C) : ∃ p, SlotClock_d C κ F ξ q p := by
  obtain ⟨_,guide⟩ := ctx.long.2.1.2.1
  obtain ⟨_,run⟩ := ctx.clock_run base plan guide
  exact ⟨_,run.clock base.lim guide⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
