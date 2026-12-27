import MorassTwoShift

/-! # Recovering the prescribed split from an ordinary diagram

The incoming maps from the immediate predecessor already cover the
whole row. This uses factorization of arrivals from earlier sources.
The split index therefore determines a full shifted branch.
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


set_predicate SplitIndex_d / morassTwoSplitIndex_m (V j H a c) in M :=
  ⟪c ∈ a ∧ ∃ g y, Map_d(V,j,H,g) ∧ Fixed_d(c,g) ∧
    rd_entry0_sat_l(c,y,g) ∧ ¬ y ∈ a⟫

structure TwoBranches (M : Structure.{u}) (V j H c a b f g : M.Domain) : Prop where
  left : Map_d V j H f
  right : Map_d V j H g
  fix : Fixed_d a f
  shift : Shift M c a b g
  only : ∀ h, Map_d V j H h → h = f ∨ h = g

theoremₛ from_predecessor (st : Stage Z V L) (hl : M.mem H L)
    (hj : M.SuccessorOf H j) (ch : Cell_d V H b B) (yb : M.mem y b) :
    ∃ f x, Map_d V j H f ∧ Rd_entry_d x y f := by
  obtain ⟨i,ih,f,x,p,xy⟩ := (st.row hl ch).cover hj.predecessor_mem yb
  have h : Map_d V i H f := ⟨ih,_,_,ch,p⟩
  rcases pred_cases Z hj ih with rfl|ij
  · exact ⟨_,_,h,xy⟩
  obtain ⟨_,_,u,v,t⟩ := st.factor hl ij hj.predecessor_mem h
  obtain ⟨_,_,e⟩ := st.mid hl u v h t xy
  exact ⟨_,_,v,e⟩

theoremₛ split_index (st : Stage Z V L) (hl : M.mem H L) (hj : M.SuccessorOf H j)
    (cj : Cell_d V j a A) : ∃ c, SplitIndex_d V j H a c := by
  obtain ⟨_,_,ch⟩ := st.cell hl
  obtain ⟨_,g,_,_,e,⟨c,ca,fix,y,cy,out⟩,_⟩ := (st.row hl ch).fork hj cj
  exact ⟨c,ca,g,y,⟨hj.predecessor_mem,_,_,ch,e⟩,fix,cy,out⟩

theoremₛ SplitIndex_d.branches (idx : SplitIndex_d V j H a c)
    (st : Stage Z V L) (hl : M.mem H L) (hj : M.SuccessorOf H j)
    (cj : Cell_d V j a A) (ch : Cell_d V H b B) :
    ∃ f g, TwoBranches M V j H c a b f g := by
  have jh := hj.predecessor_mem
  have oa := (st.row (st.down hl jh) cj).1
  have ob := (st.row hl ch).1
  obtain ⟨ca,g,y,mg,fixed,cy,out⟩ := idx
  obtain ⟨f,q,ef,fix,_,_,only⟩ := (st.row hl ch).fork hj cj
  have mf : Map_d V j H f := ⟨jh,_,_,ch,ef⟩
  have af := st.arrow hl cj ch mf
  have ag := st.arrow hl cj ch mg
  have gq : g = q := by
    rcases only _ (st.entry hl ch mg) with e|e
    · change g = f at e
      subst g
      exact (out ((af.eq (fix _ ca) cy) ▸ ca)).elim
    exact e
  have either : ∀ h, Map_d V j H h → h = f ∨ h = g := by
    intro h mh
    exact (only _ (st.entry hl ch mh)).imp id (fun e => Eq.trans e gq.symm)
  have yb := (ag.fn.bound_l cy).2
  have ab : M.mem a b := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa (ob.mem yb) with e|ay|ya
    · exact e.symm ▸ yb
    · exact ob.transitive _ yb _ ay
    exact (out ya).elim
  refine ⟨f,g,mf,mg,fix,⟨oa,ob,ca,ab,ag,fixed,⟨y,cy,out⟩,?_⟩,either⟩
  intro z zb za
  obtain ⟨h,x,mh,xz⟩ := from_predecessor st hl hj ch zb
  rcases either h mh with rfl|rfl
  · have xa := (af.fn.bound_l xz).1
    exact (za ((af.eq (fix _ xa) xz) ▸ xa)).elim
  exact ⟨x,xz⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
