import MorassTwoCutRun

/-! # Realize all the requested moves in one run

The start index is arbitrary. Finiteness here is internal: every
index in (j,k] has a predecessor. A least counterexample in the
object model avoids induction on external natural numbers.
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


variable (I : kpair_convention_l.Interpretation M) in
set_predicate HasRun_d / morassTwoHasRun_m (κ D U H j a i s P k) in M using I :=
  ⟪∃ E K T L b t, CutRun_d(κ,D,U,H,j,a,i,s,P,k,E,K,T,L,b,t)⟫

theoremₛ HasRun_d.step (old : HasRun_d (pairs Z) κ D U H j a i s P k)
    (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (lk : M.SuccessorOf l k)
    (cut : Pick_d P l q) (lab : Label_d D i q) :
    HasRun_d (pairs Z) κ D U H j a i s P l := by
  obtain ⟨E,K,T,L,b,t,run⟩ := old
  have mid := run.2.1
  obtain rfl := same_successor Z lk mid.2.2.2.2.2.1
  have ctx := src.upper base.ord
  have cp : LowerCopy Z D E N := ⟨ctx.low.ord,(run.2.2.1.copies src).1⟩
  have lab' := cp.label (ctx.low.down src.2.1.predecessor_mem leg.1) lab
  obtain ⟨_,_,sl⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) mid.2.2.2.2.1
  obtain ⟨_,_,_,_,_,r⟩ := mid.pad_move base run.2.2.2.1 lab' sl
  exact ⟨_,_,_,_,_,_,run.append src base cut r⟩

theoremₛ Tower_d.run (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (ok : M.IsOrdinal k) (jk : Le_d j k)
    (req : CutList_d D i j k P) : HasRun_d (pairs Z) κ D U H j a i s P k := by
  let I := pairs Z
  obtain ⟨w,ow,wk⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ok
  obtainₛ X, read := ⟪l ∈ w | Le_d(j,l) ∧ ¬ HasRun_d(κ,D,U,H,j,a,i,s,P,l)⟫ using I
  apply Classical.byContradiction
  intro bad
  obtain ⟨l,lx,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨wk.predecessor_mem,jk,bad⟩⟩
  obtain ⟨lw,jl,fail⟩ := (read _).mp lx
  apply fail
  rcases jl with rfl|jl
  · exact ⟨_,_,_,_,_,_,CutRun_d.start src base leg P⟩
  obtain ⟨h,q,lh,c,p⟩ := req _ ⟨jl,(Le_d.pred Z wk).mp lw⟩
  have hl := lh.predecessor_mem
  have old : HasRun_d (pairs Z) κ D U H j a i s P h :=
    Classical.byContradiction fun n =>
      min _ ((read _).mpr ⟨ow.transitive _ lw _ hl,(Le_d.pred Z lh).mp jl,n⟩) hl
  exact old.step src base leg lh c p

end InfinitaryCombinatorics.Jensen.MorassTwo
