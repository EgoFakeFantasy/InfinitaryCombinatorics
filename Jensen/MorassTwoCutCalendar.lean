import MorassTwoCutBlock

/-! # Schedule an arbitrary internally finite set of cuts

The schedule starts immediately above any prescribed ordinal j.
Induction is the finite-set induction of the original model. Off
the interval the graph may contain unused pairs.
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


set_predicate CutCalendar_d / morassTwoCutCalendar_m (j X) in M :=
  ⟪∃ k P, Formula.satisfies_isOrdinal_iff(k) ∧ Le_d(j,k) ∧
    (∀ l, InRun_d(j,k,l) → ∃ h q, Formula.satisfies_isSuccessor_iff(l,h) ∧ Pick_d(P,l,q)) ∧
    ∀ q, ChosenCut_d(P,j,k,q) ↔ q ∈ X⟫

theoremₛ write_pick (Z : M.Models ZF) (P l q : M.Domain) :
    ∃ Q, Pick_d Q l q ∧ ∀ h, M.mem h l → ∀ r, Rd_entry_d h r Q ↔ Rd_entry_d h r P := by
  let I := pairs Z
  obtain ⟨t,code⟩ := I.total l q
  obtainₛ B, trim := ⟪p ∈ P | ∃ h ∈ l, ∃ y, kpair_sat_l(p,h,y)⟫
  obtainₛ Q, add := ⟪B ∪ {t}⟫
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) l
  refine ⟨Q,⟨⟨t,code,(add _).mpr (.inr rfl)⟩,?_⟩,?_⟩
  · rintro r ⟨u,c,m⟩
    rcases (add _).mp m with b|rfl
    · obtain ⟨_,_,hl,_,a⟩ := (trim _).mp b
      exact (ir ((kpair_injective_l M a c).1 ▸ hl)).elim
    exact (kpair_injective_l M c code).2
  intro h hl r
  constructor
  · rintro ⟨u,c,m⟩
    rcases (add _).mp m with b|rfl
    · exact ⟨_,c,((trim _).mp b).1⟩
    exact (ir ((kpair_injective_l M c code).1 ▸ hl)).elim
  rintro ⟨u,c,m⟩
  exact ⟨_,c,(add _).mpr (.inl ((trim _).mpr ⟨m,h,hl,r,c⟩))⟩

theoremₛ CutCalendar_d.insert (old : CutCalendar_d j X) (Z : M.Models ZF)
    (add : ∀ y, M.mem y Y ↔ M.mem y X ∨ y = q) : CutCalendar_d j Y := by
  obtain ⟨k,P,ok,jk,slots,used⟩ := old
  obtain ⟨l,ol,lk⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ok
  obtain ⟨Q,cut,past⟩ := write_pick Z P l q
  have jl := (Le_d.pred Z lk).mpr jk
  refine ⟨l,Q,ol,.inr jl,?_,?_⟩
  · rintro i ⟨ji,rfl|il⟩
    · exact ⟨_,_,lk,cut⟩
    obtain ⟨h,r,ih,m,n⟩ := slots _ ⟨ji,(Le_d.pred Z lk).mp il⟩
    exact ⟨h,r,ih,(past i il _).mpr m,fun _ t => n _ ((past _ il _).mp t)⟩
  intro x
  rw [ChosenCut_d.step Z lk ol jl cut,add,← used]
  apply or_congr_left
  exact ⟨fun ⟨h,u,v⟩ => ⟨h,u,(past _ ((Le_d.pred Z lk).mpr u.2) _).mp v⟩,
    fun ⟨h,u,v⟩ => ⟨h,u,(past _ ((Le_d.pred Z lk).mpr u.2) _).mpr v⟩⟩

theoremₛ cut_calendar (Z : M.Models ZF) (oj : M.IsOrdinal j) (hw : M.IsOmega ω)
    (fin : Finite_d (pairs Z) ω X) : CutCalendar_d j X := by
  let ρ : Env M 1 := ⟨fun _ => j,fun _ => j⟩
  let φ : UnarySchema 1 := {code := closedₛ morassTwoCutCalendar_m (.bound 1) .newest}
  have read p : φ.denote ρ p ↔ CutCalendar_d j p := readₛ morassTwoCutCalendar_sat_l Z.1 ..
  apply (read X).mp (ZF.finite_ind_l (pairs Z) Z hw φ ρ ?_ ?_ X fin)
  · intro A empty
    refine (read A).mpr ⟨j,A,oj,.inl rfl,fun _ r => (r.elim_self Z oj).elim,?_⟩
    exact fun _ => ⟨fun ⟨_,r,_⟩ => (r.elim_self Z oj).elim,fun m => (empty _ m).elim⟩
  intro A q B _ ih add
  exact (read B).mpr (((read A).mp ih).insert Z add)

end InfinitaryCombinatorics.Jensen.MorassTwo
