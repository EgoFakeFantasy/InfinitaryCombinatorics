import MorassTwoRun

/-! # Use all the requested gaps at one later positive or zero cut

The last step installs a single arrow with the whole prescribed
history. Both tables at the end of the block witness the result.
Agreement with an ordinary projection is simultaneous for every
input having the indicated resets and final split.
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


set_predicate AcceptsBlock_d / morassTwoAcceptsBlock_m (V j k l i) in M :=
  ⟪RigidRun_d(V,j,k) ∧ ∀ b B, Cell_d(V,k,b,B) → SplitIndex_d(V,k,l,b,i)⟫

set_predicate AgreesOnBlock_d / morassTwoAgreesOnBlock_m (U H j W R k l i) in M :=
  ⟪∀ V J, Formula.satisfies_isOrdinal_iff(J) → Diagram_d(V,J) → l ∈ J →
    Projects_d(U,V,H) → AcceptsBlock_d(V,j,k,l,i) → Projects_d(W,V,R)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate CutBlock_d / morassTwoCutBlock_m
    (κ D U H j a i s P k l F N W R c b t n) in M using I :=
  ⟪Formula.satisfies_isSuccessor_iff(l,k) ∧ Tower_d(κ,F,N,W,R,l,c) ∧
    Keeps_d(D,U,j,F,W) ∧ (∃ B, Cell_d(W,k,b,B)) ∧
    Installed_d(F,W,j,k,l,a,b,c,i,t,n) ∧
    Replays_d(F,W,P,j,k,i,b,t) ∧
    (∀ u A, Cell_d(D,a,u,A) → CutEffect_d(P,j,k,u,s,t)) ∧
    AgreesOnBlock_d(U,H,j,W,R,k,l,i)⟫

set_predicate HasBlock_d / morassTwoHasBlock_m (κ D U H j a i s P k l) in M using I :=
  ⟪∃ F N W R c b t n, CutBlock_d(κ,D,U,H,j,a,i,s,P,k,l,F,N,W,R,c,b,t,n)⟫

end

theoremₛ TowerStep_d.match_block
    (step : TowerStep_d (pairs Z) κ E K T L k b i t F N W R c n)
    (mid : Tower_d (pairs Z) κ E K T L k b) (view : AgreesOnRun_d U H j T L k) :
    AgreesOnBlock_d U H j W R k L i := by
  intro V J oj d lj pv accept
  have st : Stage Z V J := ⟨oj,d⟩
  have kl := mid.2.2.2.2.2.1.predecessor_mem
  have proj := view _ _ oj d (st.down lj kl) pv accept.1
  obtain ⟨_,ck⟩ := mid.2.2.2.2.2.2.2.1
  obtain ⟨_,vk⟩ := proj.2.1 _ kl _ _ ck
  obtain ⟨_,_,vl⟩ := st.cell lj
  exact (step.matches ⟨mid,proj⟩ st lj vl (accept.2 _ _ vk)).2

theoremₛ CutRun_d.close (run : CutRun_d (pairs Z) κ D U H j a i s P k E K T L b t)
    (src : Tower_d (pairs Z) κ D A U H j a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (jk : M.mem j k)
    (step : TowerStep_d (pairs Z) κ E K T L k b i t F N W R c n) :
    CutBlock_d (pairs Z) κ D U H j a i s P k L F N W R c b t n := by
  obtain ⟨le,mid,keep,mt,view,repl,eff⟩ := run
  have lk := mid.2.2.2.2.2.1
  obtain ⟨_,cj⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨_,ck⟩ := mid.2.2.2.2.2.2.2.1
  have more := step.keeps mid
  have ctx := mid.upper base.ord
  obtain ⟨low,up⟩ := more.copies mid
  refine ⟨lk,step.2.2.2,keep.compose more (mid.at_index base.ord) le,
    ⟨_,(up _ lk.predecessor_mem _ _).mpr ck⟩,
    step.install mid base jk ((keep.1 _ (.inl rfl) _ _).mpr cj) leg.1 mt,?_,eff,
    step.match_block mid view⟩
  intro y jy q yq
  exact (repl _ jy _ yq).copy ctx ((Le_d.pred Z lk).mpr jy.2)
    mid.2.1.predecessor_mem low up

theoremₛ Tower_d.block (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (leg : Map_d D i a s) (ok : M.IsOrdinal k) (jk : M.mem j k)
    (req : CutList_d D i j k P) (lk : M.SuccessorOf L k) :
    HasBlock_d (pairs Z) κ D U H j a i s P k L := by
  obtain ⟨E,K,T,B,b,t,run⟩ := src.run base leg ok (.inr jk) req
  have mid := run.2.1
  obtain rfl := same_successor Z lk mid.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,step⟩ := mid.step base run.2.2.2.1
  exact ⟨_,_,_,_,_,_,_,_,run.close src base leg jk step⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
