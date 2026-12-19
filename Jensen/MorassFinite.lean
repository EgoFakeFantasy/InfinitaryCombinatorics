import MorassStart

/-! # Arbitrary finite runs of prescribed cuts inside the model

A relation R lists allowable cuts by row. If none lies below the
current width, any cut can be used. Induction uses the model's least
inductive set and therefore applies also to nonstandard indices.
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

set_predicate Chosen_d / chosenCut_m (R i u d) in M :=
  ⟪d ∈ u ∧ ((∃ x ∈ u, rd_entry0_sat_l(i,x,R)) → rd_entry0_sat_l(i,d,R))⟫

set_predicate Policy_d / cutPolicy_m (R D h) in M :=
  ⟪∀ j ∈ h, ∀ i, Formula.satisfies_isSuccessor_iff(j,i) →
    ∀ u B, Cell_d(D,i,u,B) → ∃ d g, Chosen_d(R,i,u,d) ∧
      Map_d(D,i,j,g) ∧ Fixed_d(d,g) ∧ rd_entry0_sat_l(d,u,g)⟫

set_predicate Run_d / cutRun_m (κ R n) in M :=
  ⟪∃ h D, Formula.satisfies_isSuccessor_iff(h,n) ∧ Formula.satisfies_isOrdinal_iff(h) ∧
    Diagram_d(D,h) ∧ NarrowLevels_d(D,h,κ) ∧ Straighten_d(D,h) ∧ Policy_d(R,D,h)⟫

theoremₛ Run_d.next (run : Run_d κ R n) (base : Base Z ω κ)
    (sn : M.SuccessorOf m n) : Run_d κ R m := by
  obtain ⟨h,D,s,o,diag,width,past,policy⟩ := run
  have eq : h = m := Z.1.eq_of_same_members _ _ fun x => (s x).trans (sn x).symm
  subst h
  have ctx : Stage Z D m := ⟨o,diag⟩
  obtain ⟨u,B,c⟩ := ctx.cell sn.predecessor_mem
  have choose : ∃ d, Chosen_d R n u d := by
    by_cases ex : ∃ x, M.mem x u ∧ Rd_entry_d n x R
    · obtain ⟨x,xu,a⟩ := ex
      exact ⟨x,xu,fun _ => a⟩
    obtain ⟨d,du⟩ := (ctx.row sn.predecessor_mem c).2.1
    exact ⟨d,du,fun a => (ex a).elim⟩
  obtain ⟨d,cut⟩ := choose
  obtain ⟨l,_,t⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) o
  obtain ⟨E,w,A,g,a,r,narrow,lift,mapped,fixed,jump,_⟩ :=
    ctx.successor base sn t width c cut.1
  refine ⟨l,E,t,r.ord,r.diag,narrow,lift past,?_⟩
  intro j jl i ji v C e
  rcases pred_cases Z t jl with same|jm
  · subst j
    have ni : n = i := by
      rcases pred_cases Z ji sn.predecessor_mem with eq|lt
      · exact eq
      rcases pred_cases Z sn ji.predecessor_mem with eq|gt
      · exact eq.symm
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((o.mem sn.predecessor_mem).transitive _ gt _ lt)).elim
    subst i
    obtain ⟨rfl,_⟩ := diag.1.eq sn.predecessor_mem ((a.1 _ sn.predecessor_mem _ _).mp e) c
    exact ⟨d,g,cut,mapped,fixed,jump⟩
  have im := ctx.down jm ji.predecessor_mem
  obtain ⟨x,f,y,⟨ij,_,_,b,k⟩,z⟩ := policy _ jm i ji _ _ ((a.1 i im _ _).mp e)
  exact ⟨x,f,y,⟨ij,_,_,(a.1 _ jm _ _).mpr b,k⟩,z⟩

theoremₛ Base.run (base : Base Z ω κ) (R : M.Domain) (nw : M.mem n ω) :
    Run_d κ R n := by
  obtainₛ X, read := ⟪i ∈ ω | Run_d(κ,R,i)⟫
  suffices ind : M.IsInductive X from ((read n).mp (base.hw.2 X ind n nw)).2
  constructor
  · obtain ⟨e,l,D,zero,s,stage,c,width,past⟩ := base.start
    obtain ⟨x,empty,xw⟩ := base.hw.1.1
    have eq : x = e := Z.1.eq_of_same_members _ _
      fun y => ⟨fun m => (empty y m).elim,fun m => (zero y m).elim⟩
    subst x
    refine ⟨e,zero,(read _).mpr ⟨xw,l,D,s,stage.ord,stage.diag,width,past,?_⟩⟩
    intro j jl i ji
    rcases pred_cases Z s jl with same|je
    · subst j
      exact (zero i ji.predecessor_mem).elim
    exact (zero j je).elim
  intro i m
  obtain ⟨iw,run⟩ := (read i).mp m
  obtain ⟨j,s,jw⟩ := base.hw.1.2 i iw
  exact ⟨j,s,(read j).mpr ⟨jw,run.next base s⟩⟩

end InfinitaryCombinatorics.Jensen.Morass
