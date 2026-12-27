import MorassTwoRigidRun

/-! # Recover each requested fork from one final arrow

At each target index of the run, the final arrow factors through
the corresponding moving branch followed by inclusions. The record
also identifies the actual zero cut upstairs. All these witnesses
are in the same two tables.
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


set_predicate Postfactor_d / morassTwoPostfactor_m (D a b r t) in M :=
  ⟪(Same_d(a,b) ∧ Same_d(r,t)) ∨ ∃ g, Map_d(D,a,b,g) ∧ Product_d(r,g,t)⟫

set_predicate Fired_d / morassTwoFired_m (D U l i b t q) in M :=
  ⟪∃ h a A c B e m f r, Formula.satisfies_isSuccessor_iff(l,h) ∧
    Cell_d(U,h,a,A) ∧ Cell_d(U,l,c,B) ∧ Formula.satisfies_isEmpty_iff(e) ∧
    Leg_d(U,h,l,m) ∧ Right_d(D,a,c,e,m) ∧ Map_d(D,i,a,f) ∧
    ForkChoice_d(D,i,a,c,f,q,r) ∧ Postfactor_d(D,c,b,r,t)⟫

set_predicate Replays_d / morassTwoReplays_m (D U P j k i b t) in M :=
  ⟪∀ l, InRun_d(j,k,l) → ∀ q, rd_entry0_sat_l(l,q,P) → Fired_d(D,U,l,i,b,t,q)⟫

theoremₛ Postfactor_d.more (old : Postfactor_d D a b r t)
    (st : Stage Z D N) (cn : M.mem c N) (fwd : Map_d D b c f)
    (p : Product_d t f s) : Postfactor_d D a c r s := by
  right
  rcases old with ⟨rfl,rfl⟩|⟨g,m,pr⟩
  · exact ⟨_,fwd,p⟩
  have bn := st.down cn fwd.1
  obtain ⟨_,_,ca⟩ := st.cell (st.down bn m.1)
  obtain ⟨_,_,cb⟩ := st.cell bn
  obtain ⟨_,_,cc⟩ := st.cell cn
  obtain ⟨_,l,fg⟩ := st.compose cn m fwd
  exact ⟨_,l,pr.right_assoc p fg (st.arrow bn ca cb m).fn
    (st.arrow cn cb cc fwd).fn (st.arrow cn ca cc l).fn⟩

theoremₛ Postfactor_d.copy (p : Postfactor_d D a b r t) (cp : Copies_d N D E)
    (bn : M.mem b N) : Postfactor_d E a b r t := by
  rcases p with h|⟨_,m,pr⟩
  · exact .inl h
  exact .inr ⟨_,cp.leg bn m,pr⟩

theoremₛ Fired_d.more (hit : Fired_d D U l i b t q)
    (st : Stage Z D N) (cn : M.mem c N) (fwd : Map_d D b c f)
    (p : Product_d t f s) : Fired_d D U l i c s q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,lh,x,y,z,u,v,w,d,r⟩ := hit
  exact ⟨_,_,_,_,_,_,_,_,_,lh,x,y,z,u,v,w,d,r.more st cn fwd p⟩

theoremₛ Fired_d.copy (hit : Fired_d D U l i b t q)
    (ctx : UpperDiagram Z D N U H) (lh : M.mem l H) (bn : M.mem b N)
    (low : Copies_d N D E) (up : Copies_d H U T) : Fired_d E T l i b t q := by
  obtain ⟨h,a,A,c,B,e,m,f,r,s,x,y,z,u,v,w,d,p⟩ := hit
  have hh := ctx.ord.transitive _ lh _ s.predecessor_mem
  have an' := ctx.bound _ hh _ _ x
  have cn := ctx.bound _ lh _ _ y
  have cp : LowerCopy Z D E N := ⟨ctx.low.ord,low⟩
  have em := (ctx.stages.row lh y).map x u
  exact ⟨_,_,_,_,_,_,_,_,_,s,(up _ hh _ _).mpr x,(up _ lh _ _).mpr y,z,
    up.leg lh u,cp.right an' cn em v,cp.leg an' w,
    cp.fork_choice cn (ctx.grow lh u.1 x y) d,p.copy low bn⟩

theoremₛ PaddedMove_d.fired (pad : PaddedMove_d (pairs Z) κ D N U H j a i s q E K T L b t)
    (src : Tower_d (pairs Z) κ D N U H j a) (leg : Map_d D i a s) :
    Fired_d E T H i b t q := by
  obtain ⟨⟨e,f,p,m,zero,_,_,_,step⟩,ch⟩ := pad
  obtain ⟨⟨_,_,_,_,_,cp,_,_,_,rt,_⟩,_,⟨_,up⟩,_⟩ := step
  obtain ⟨_,na,_,_,_,hj,_,⟨_,cj⟩,_⟩ := src
  exact ⟨_,_,_,_,_,_,_,_,_,hj,(up.1.1 _ hj.predecessor_mem _ _).mpr cj,
    up.1.last,zero,up.2.2.1,rt,cp.leg na.predecessor_mem leg,ch,.inl ⟨rfl,rfl⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
