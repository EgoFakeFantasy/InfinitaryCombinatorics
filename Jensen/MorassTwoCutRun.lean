import MorassTwoReplays

/-! # Extend a verified run by one reset

The old factorization witnesses persist because the new entrance
extends the previous one by right composition. The two copies of
each intermediate level are compared inside the updated tables.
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


theoremₛ Replays_d.next (replay : Replays_d D U P j k i a s)
    (src : Tower_d (pairs Z) κ D N U H k a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (cut : Pick_d P H q)
    (pad : PaddedMove_d (pairs Z) κ D N U H k a i s q E K T L b t) :
    Replays_d E T P j H i b t := by
  have ctx := src.upper base.ord
  have hk := src.2.2.2.2.2.1
  have st := (pad.tower.upper base.ord).low
  have bn := pad.tower.2.1.predecessor_mem
  obtain ⟨low,up⟩ := (pad.keeps src).copies src
  intro l m x lx
  rcases m.2 with rfl|lh
  · obtain rfl := cut.2 _ lx
    exact pad.fired src leg
  have hit := replay l ⟨m.1,(Le_d.pred Z hk).mp lh⟩ x lx
  have old := hit.copy ctx lh src.2.1.predecessor_mem low up
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,prod,_⟩ := pad.2
  exact old.more st bn g prod

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate CutRun_d / morassTwoCutRun_m (κ D U H j a i s P k E K T L b t) in M using I :=
  ⟪Le_d(j,k) ∧ Tower_d(κ,E,K,T,L,k,b) ∧ Keeps_d(D,U,j,E,T) ∧
    Map_d(E,i,b,t) ∧ AgreesOnRun_d(U,H,j,T,L,k) ∧ Replays_d(E,T,P,j,k,i,b,t) ∧
    ∀ u A, Cell_d(D,a,u,A) → CutEffect_d(P,j,k,u,s,t)⟫

set_predicate CutList_d / morassTwoCutList_m (D i j k P) in M :=
  ⟪∀ l, InRun_d(j,k,l) → ∃ h q, Formula.satisfies_isSuccessor_iff(l,h) ∧
    Pick_d(P,l,q) ∧ Label_d(D,i,q)⟫

end

theoremₛ CutRun_d.start (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (P : M.Domain) :
    CutRun_d (pairs Z) κ D U H j a i s P j D N U H a s := by
  have ctx := src.upper base.ord
  have oj := ctx.ord.mem src.2.2.2.2.2.1.predecessor_mem
  refine ⟨.inl rfl,src,Keeps_d.ident _ _ _,leg,fun _ _ _ _ _ p _ => p,
    fun _ h => (h.elim_self Z oj).elim,?_⟩
  intro u A c
  have an' := src.2.1.predecessor_mem
  obtain ⟨_,_,ci⟩ := ctx.low.cell (ctx.low.down an' leg.1)
  exact CutEffect_d.initial Z oj (ctx.low.arrow an' ci c leg) P

theoremₛ CutRun_d.append (run : CutRun_d (pairs Z) κ D U H j a i s P k E K T L b t)
    (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (cut : Pick_d P L q)
    (pad : PaddedMove_d (pairs Z) κ E K T L k b i t q F W V J c r) :
    CutRun_d (pairs Z) κ D U H j a i s P L F W V J c r := by
  obtain ⟨jk,mid,kept,leg,agree,replay,eff⟩ := run
  have ctx := mid.upper base.ord
  have lk := mid.2.2.2.2.2.1
  have jl := (Le_d.pred Z lk).mpr jk
  have cp := pad.keeps mid
  refine ⟨.inr jl,pad.tower,kept.compose cp (mid.at_index base.ord) jk,pad.2.2.1,
    pad.extend_run mid jl agree,replay.next mid base leg cut pad,?_⟩
  intro u A ca
  obtain ⟨_,cj⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨_,ck⟩ := mid.2.2.2.2.2.2.2.1
  have ab := (mid.at_index base.ord).mono jk ((kept.1 _ (.inl rfl) _ _).mpr cj) ck
  have ca' := (kept.2 _ _ cj _ (.inl rfl) _ _).mpr ca
  have bk := mid.2.1.predecessor_mem
  obtain ⟨v,B,cb⟩ := ctx.low.cell bk
  have uv : M.MemberSubset u v := by
    rcases ab with rfl|lt
    · obtain ⟨rfl,_⟩ := ctx.low.diag.1.eq bk ca' cb
      exact fun _ x => x
    exact Initial.subset ctx.low bk lt ca' cb
  have st := (pad.tower.upper base.ord).low
  have cw := pad.tower.2.1.predecessor_mem
  have bw := st.down cw pad.later
  obtain ⟨_,_,cc⟩ := st.cell cw
  obtain ⟨_,_,ci⟩ := st.cell (st.down cw pad.2.2.1.1)
  have cb' := ((cp.copies mid).1 _ bk _ _).mpr cb
  exact (eff _ _ ca).next Z lk ctx.ord jl cut uv
    (st.arrow bw ci cb' ((cp.copies mid).1.leg bk leg)) (st.arrow cw ci cc pad.2.2.1)
    (pad.2.push_at st bw cb')

end InfinitaryCombinatorics.Jensen.MorassTwo
