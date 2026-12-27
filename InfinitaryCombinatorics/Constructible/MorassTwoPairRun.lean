import InfinitaryCombinatorics.Constructible.MorassTwoPairStart

/-! # Simultaneous tower realization of two continuous diagrams

Internal dependent choice builds the two tracks together. At a
limit use the same union, read the comparisons from both diagrams,
and close the resulting marked pair. This needs no external choice
of a family of limits.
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

variable {Γ : M.Domain}

theoremₛ PairRun.limit_rule (ctx : PairRun Z κ B C P h)
    (base : Base Z ω κ) (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C)
    (hg : M.mem h Γ) (lim : M.IsLimitOrdinal h) (ch : Cell_d B h β G) (dh : Cell_d C h γ Y) :
    ∃ E V j y g w q, PairRule_d (pairs Z) κ B C a P h E V j y g w q := by
  obtain ⟨R,S,X,Y,r⟩ := ctx.schedule one two (one.1.transitive _ hg)
  obtain ⟨H,clock,_⟩ := r.firstRun.clock base.ord lim
  obtain ⟨E,N,T,op,v⟩ := clock.short base (one.2.1 _ hg)
  have union : PairUnion Z κ B C P h R S X Y H E N T := ⟨r,v⟩
  obtain ⟨_,_,_,idx⟩ := union.index
  obtain ⟨_,s⟩ := idx.first.plan_graph one hg
  obtain ⟨_,t⟩ := idx.second.plan_graph two hg
  obtain ⟨marked,first,second⟩ := idx.marked one two hg ch dh s t
  obtain ⟨_,_,_,_,_,done⟩ := op.twin_limit base v.root v.moves marked first second
  exact ⟨_,_,_,_,_,_,_,idx.close_limit one two hg ch dh s t done⟩

theoremₛ OrdinalPlan_d.realize_pair (one : OrdinalPlan_d κ Γ B)
    (two : OrdinalPlan_d κ Γ C) (base : Base Z ω κ)
    (init : InitialPair_d (pairs Z) κ B C Γ a) :
    ∃ P, PairSequence_d (pairs Z) κ B C a Γ P := by
  apply pair_choice base one.1
  intro h P hg ctx
  by_cases ne : ∃ l, M.mem l h
  · obtain ⟨_,_,ch⟩ := one.rows.cell hg
    obtain ⟨_,_,dh⟩ := two.rows.cell hg
    rcases Fine.ordinal_step Z ctx.seq.1 ne with ⟨l,lh,hl⟩|lim
    · obtain ⟨D,U,i,_,_,_,_,p,v,_⟩ := ctx.atPair _ lh
      obtain ⟨_,_,ci,za⟩ := v.2.2.1
      obtain ⟨_,_,src,_⟩ := v.1.1.top ci
      have root := (Keeps_d.ident D U i).1.rooted v.1.2.1 Z base.ord
        (v.1.1.small base.ord) src.2.2.2.2.1
      have lg := one.1.transitive _ hg _ lh
      obtain ⟨_,_,cl⟩ := one.rows.cell lg
      obtain ⟨_,_,dl⟩ := two.rows.cell lg
      obtain ⟨_,s⟩ := one.leg hg lh
      obtain ⟨_,t⟩ := two.leg hg lh
      obtain ⟨_,_,_,_,_,_,_,step,w⟩ := src.twin_window base root v.2.1 za
        (base.ord.mem (one.small lg cl)) (base.ord.mem (two.small lg dl))
        (one.small hg ch) (two.small hg dh) (v.1.2.2.2 _ _ cl) (v.2.2.2 _ _ dl)
        (one.arrow hg cl ch s) (two.arrow hg dl dh t)
      exact ⟨_,_,_,_,_,_,_,step.next_pair base.ord one two hg ctx hl p ci ch dh s t w⟩
    exact ctx.limit_rule base one two hg lim ch dh
  have z : ∀ t, ¬ M.mem t h := fun _ m => ne ⟨_,m⟩
  obtain ⟨_,_,_,_,_,_,_,k,t⟩ := init _ hg z
  exact ⟨_,_,_,_,_,_,_,t,⟨fun _ m => (z _ m).elim,
    fun lim => (ne lim.2.1).elim⟩,fun _ => k⟩

theoremₛ OrdinalPlan_d.build_pair (one : OrdinalPlan_d κ Γ B)
    (two : OrdinalPlan_d κ Γ C) (base : Base Z ω κ) :
    ∃ a P E T, PairSequence_d (pairs Z) κ B C a Γ P ∧
      PairTable_d (pairs Z) κ Γ B C P E T := by
  obtain ⟨a,init⟩ := one.initial_pair two base
  obtain ⟨P,r⟩ := one.realize_pair two base init
  obtain ⟨_,_,out⟩ := r.run.tables base one two
  exact ⟨a,P,_,_,r,out⟩

theoremₛ pairLaw_models (h : M.Models ZFC) : M.SatisfiesSentence pairLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoPairLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ Γ B C hw wk reg one two
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  refine ⟨one.initial_pair two base,?_⟩
  intro a init
  obtain ⟨P,r⟩ := one.realize_pair two base init
  obtain ⟨_,_,out⟩ := r.run.tables base one two
  exact ⟨P,_,_,r,out⟩

theoremₛ pairLaw_derives : Derives ZFC pairLaw :=
  of_models (.zf .extensionality) fun _ => pairLaw_models

theoremₛ pairLaw_in_L_derives : Derives ZF (inL pairLaw) :=
  in_L _ fun _ h => pairLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
