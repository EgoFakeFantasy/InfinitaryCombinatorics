import MorassTwoClockStep

/-! # Choosing the clock by internal dependent recursion

Use a cofinal guide only at successor stages. Every limit is
forced by the clock so far. The recursion never leaves the last
level of the diagram.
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

structure ClockRun (Z : M.Models ZF) (C κ F ξ q s p h : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) p h
  step : ∀ i a, Rd_entry_d i a p → ∃ R, M.IsRestrictionOf (pairs Z) R p i ∧
    ClockStep_d C κ F ξ q s R i a

namespace ClockRun
variable (run : ClockRun Z C κ F ξ q s p h)
include run

theoremₛ fn : M.IsSetFunctionFromTo (pairs Z) p h ξ := by
  refine ⟨run.seq.2.1,run.seq.2.2,?_⟩
  intro i ih
  obtain ⟨_,e⟩ := (run.seq.2.2 _).mp ih
  obtain ⟨_,_,u⟩ := run.step _ _ e
  exact ⟨_,u.1,e⟩

theoremₛ high (e : Rd_entry_d l b p) : M.mem κ b := by
  obtain ⟨_,_,u⟩ := run.step _ _ e
  exact u.2.1

theoremₛ inc (e : Rd_entry_d l b p) (v : Rd_entry_d i a p) (li : M.mem l i) :
    M.mem b a := by
  obtain ⟨_,r,u⟩ := run.step _ _ v
  exact u.2.2.1 _ _ ((r.2 _ _).mpr ⟨li,e⟩)

theoremₛ advance (ctx : Timing Z κ γ F N ξ q) (base : Base Z ω κ)
    (plan : TerminalPlan_d κ θ γ Γ C) (guide : M.IsCofinalOrdinalSequence (pairs Z) s κ ξ)
    (hk : M.mem h κ) : ∃ a, ClockStep_d C κ F ξ q s p h a := by
  by_cases ne : ∃ k, M.mem k h
  · rcases Fine.ordinal_step Z run.seq.1 ne with ⟨k,kh,pred⟩|lim
    · obtain ⟨b,bξ,e⟩ := run.fn.2.2 _ kh
      obtain ⟨_,rξ,up⟩ := ctx.join_after base.choice plan hk bξ
      have kk := base.ord.transitive _ hk _ kh
      obtain ⟨_,g⟩ := (guide.isIncreasing.1.1.2.2 _).mp kk
      obtain ⟨_,m,bm,rm⟩ := higher Z ctx.long.1 bξ rξ
      obtain ⟨_,aξ,ma,ga⟩ := higher Z ctx.long.1 m (guide.value_mem kk g)
      have oa := ctx.long.1.1.mem aξ
      have ba := oa.transitive _ ma _ bm
      refine ⟨_,aξ,oa.transitive _ ba _ (run.high e),?_,fun w =>
        (Fine.no_succ Z w pred).elim,?_⟩
      · intro i y v
        rcases pred_cases Z pred (run.fn.input_mem_of_pairMember v) with rfl|ik
        · exact run.fn.1.2 _ _ _ e v ▸ ba
        exact oa.transitive _ ba _ (run.inc v e ik)
      intro _ _ pred' e'
      obtain rfl := pred.predecessor_eq Z.1 (run.seq.1.mem kh) pred'
      obtain rfl := run.fn.1.2 _ _ _ e e'
      exact ⟨fun _ t => guide.isIncreasing.1.1.2.1.2 _ _ _ g t ▸ ga,
        up _ (oa.transitive _ ma _ rm) aξ⟩
    exact clock_limit_point Z ctx.long.2.1 lim hk run.fn
      (fun _ _ => run.high) (fun _ _ _ _ => run.inc) C F q s
  obtain ⟨_,a,m⟩ := ctx.long.1.2.2 _ ctx.kξ
  exact ⟨_,a,m,fun _ _ e => (ne ⟨_,run.fn.input_mem_of_pairMember e⟩).elim,
    fun l => (ne l.2.1).elim,fun _ _ pred => (ne ⟨_,pred.predecessor_mem⟩).elim⟩

end ClockRun

theoremₛ ClockRun.read (Z : M.Models ZF) {n : Nat} {φ : BinarySchema n} {ρ : Env M n}
    (sat : ∀ R a, φ.denote ρ R a ↔ ClockMove_d (pairs Z) C κ F ξ q s R a)
    (p₀ : M.IsRecursiveSequence (pairs Z) (φ.denote ρ) p h) :
    ClockRun Z C κ F ξ q s p h := by
  refine ⟨p₀.1,?_⟩
  intro i a e
  have ih := (p₀.1.2.2 _).mpr ⟨_,e⟩
  obtain ⟨_,r,v⟩ := p₀.2 _ ih _ e
  obtain ⟨_,dom,w⟩ := (sat _ _).mp v
  obtain rfl := dom.eq Z.1 (r.isDomainOf p₀.1.2.2 (p₀.1.1.transitive _ ih))
  exact ⟨_,r,w⟩

theoremₛ Timing.clock_run (ctx : Timing Z κ γ F N ξ q) (base : Base Z ω κ)
    (plan : TerminalPlan_d κ θ γ Γ C) (guide : M.IsCofinalOrdinalSequence (pairs Z) s κ ξ) :
    ∃ p, ClockRun Z C κ F ξ q s p κ := by
  let I := pairs Z
  let ρ : Env M 6 := (⟨fun _ => C,fun _ => C⟩ : Env M 1)
    |>.push κ |>.push F |>.push ξ |>.push q |>.push s
  let φ : BinarySchema 6 := {code :=
    closedₛ morassTwoClockMove_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat R a : φ.denote ρ R a ↔ ClockMove_d I C κ F ξ q s R a :=
    readₛ morassTwoClockMove_sat_l I Z.1 ..
  obtain ⟨_,run⟩ := ZFC.transfinite_dependent_choice_l I base.choice base.hw base.ord φ ρ (by
    intro h R hk seq
    obtain ⟨_,v⟩ := (ClockRun.read Z sat seq).advance ctx base plan guide hk
    exact ⟨_,(sat _ _).mpr ⟨h,seq.1.2.2,v⟩⟩)
  exact ⟨_,ClockRun.read Z sat run⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
