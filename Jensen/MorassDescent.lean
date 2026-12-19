import MorassCompletion

/-! # Well-foundedness at uncountable regular height

A descending sequence of paths would eventually descend at a single
coordinate. Both the sequence and the common bound on separation
levels are obtained inside the model.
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

set_predicate Falling_d / falling_m (F n i) in M :=
  ⟪∃ m p q x y, Formula.satisfies_isSuccessor_iff(m,n) ∧
    rd_entry0_sat_l(n,p,F) ∧ rd_entry0_sat_l(m,q,F) ∧
    rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(i,y,q) ∧ y ∈ x⟫

set_predicate Delay_d / delay_m (F n i) in M :=
  ⟪¬ Falling_d(F,n,i)⟫

/-- A family of fewer than κ bounded sets cannot cover κ. -/
theoremₛ Base.outside (base : Base Z ω κ) {n : Nat} (φ : BinarySchema n) (ρ : Env M n)
    (size : Few_d (pairs Z) κ A)
    (bounded : ∀ a, M.mem a A → ∃ k, M.mem k κ ∧
      ∀ i, M.mem i κ → M.mem k i → ¬ φ.denote ρ a i) :
    ∃ i, M.mem i κ ∧ ∀ a, M.mem a A → ¬ φ.denote ρ a i := by
  apply Classical.byContradiction
  intro fail
  have small : Few_d (pairs Z) κ κ := by
    apply base.cover φ ρ size
    · intro a ma X' cut
      obtain ⟨k,kk,s⟩ := bounded a ma
      obtain ⟨l,lk,kl⟩ := base.lim.2.2 _ kk
      apply (few_mem Z lk).sub
      intro i m
      obtain ⟨ik,r⟩ := (cut _).mp m
      rcases base.ord.compare_eq_l Z.1 ik kk with rfl|u|u
      · exact kl
      · exact (base.ord.mem lk).transitive _ kl _ u
      exact (s i ik u r).elim
    intro i ik
    apply Classical.byContradiction
    intro miss
    exact fail ⟨i,ik,fun a ma r => miss ⟨a,ma,r⟩⟩
  exact small.strict base.reg.isCardinal (ZF.exists_inclusionInjection Z (pairs Z) (sub_id _))

structure Descent (Z : M.Models ZF) (ω κ D F X : M.Domain) : Prop extends Stage Z D κ where
  base : Base Z ω κ
  path : ∀ {p}, M.mem p X → Path_d D κ p
  fn : Fn0_d ω X F
  step : ∀ {n m p q}, M.SuccessorOf m n → Rd_entry_d n p F → Rd_entry_d m q F →
    Below_d D q p

namespace Descent
variable (ctx : Descent Z ω κ D F X)
include ctx

theoremₛ bound (nw : M.mem n ω) :
    ∃ k, M.mem k κ ∧ ∀ i, M.mem i κ → M.mem k i → Falling_d F n i := by
  obtain ⟨m,s,mw⟩ := ctx.base.hw.1.2 n nw
  obtain ⟨p,mp,np⟩ := ctx.fn.2.1 _ nw
  obtain ⟨q,mq,r⟩ := ctx.fn.2.1 _ mw
  obtain ⟨k,_,_,a⟩ := ctx.step s np r
  have hp := ctx.path mp
  have hq := ctx.path mq
  refine ⟨k,hq.idx a.1,?_⟩
  intro i ik ki
  obtain ⟨x,ix⟩ := hp.get ik
  obtain ⟨y,iy⟩ := hq.get ik
  exact ⟨m,p,q,x,y,s,np,r,ix,iy,(a.later ctx.toStage hq hp ki iy ix).lt⟩

theoremₛ common : ∃ i, M.mem i κ ∧ ∀ n, M.mem n ω → Falling_d F n i := by
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : BinarySchema 1 := {code := closedₛ delay_m (.bound 2) (.bound 1) .newest}
  have read n i : φ.denote ρ n i ↔ Delay_d F n i :=
    readₛ delay_sat_l Z.1 ..
  obtain ⟨i,ik,m⟩ := ctx.base.outside φ ρ (few_mem Z ctx.base.wk) (by
    intro n nw
    obtain ⟨k,kk,s⟩ := ctx.bound nw
    exact ⟨k,kk,fun i ih ki r => (read n i).mp r (s i ih ki)⟩)
  exact ⟨i,ik,fun n nw => Classical.byContradiction fun h => m n nw ((read _ _).mpr h)⟩

theoremₛ impossible : False := by
  obtain ⟨i,ik,s⟩ := ctx.common
  obtain ⟨u,B,c⟩ := ctx.cell ik
  obtainₛ A, read := ⟪x ∈ u | ∃ n p, rd_entry0_sat_l(n,p,F) ∧ rd_entry0_sat_l(i,x,p)⟫
  have add {n p x} (np : Rd_entry_d n p F) (ix : Rd_entry_d i x p) : M.mem x A :=
    (read _).mpr ⟨ctx.point ik c ((ctx.path (ctx.fn.bound_l np).2).point ix),n,p,np,ix⟩
  obtain ⟨_,_,nw⟩ := ctx.base.hw.1.1
  obtain ⟨_,_,_,_,_,_,np,_,ix,_,_⟩ := s _ nw
  obtain ⟨x,xa,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,add np ix⟩
  obtain ⟨_,n,p,e,t⟩ := (read _).mp xa
  obtain ⟨_,_,_,_,_,_,b,d,r,f,lt⟩ := s n (ctx.fn.bound_l e).1
  obtain rfl := Transitions.value_unique ctx.fn e b
  obtain rfl := (ctx.path (ctx.fn.bound_l e).2).eq t r
  exact min _ (add d f) lt

end Descent

theoremₛ Stage.minimal (ctx : Stage Z D κ) (base : Base Z ω κ)
    (path : ∀ p, M.mem p X → Path_d D κ p) (ne : ∃ p, M.mem p X) :
    ∃ p, M.mem p X ∧ ∀ q, M.mem q X → ¬ Below_d D q p := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪p, q ∈ X | Below_d(D,q,p)⟫ using I
  apply Classical.byContradiction
  intro bad
  have serial p (mp : M.mem p X) : ∃ q, M.mem q X ∧ Rd_entry_d p q R := by
    apply Classical.byContradiction
    intro h
    exact bad ⟨p,mp,fun q mq l => h ⟨q,mq,(read _ _).mpr ⟨mp,mq,l⟩⟩⟩
  obtain ⟨_,mp⟩ := ne
  obtain ⟨F,fn,_,step⟩ := ZFC.dependent_choice_l I base.choice base.hw mp (R := R) serial
  have d : Descent Z ω κ D F X :=
    ⟨ctx,base,fun {_} m => path _ m,fn0_of_function_l (ZF.modelsKP Z) fn,
      fun {_ _ _ _} s a b => ((read _ _).mp (step _ _ _ _ s a b)).2.2⟩
  exact d.impossible

end InfinitaryCombinatorics.Jensen.Morass
