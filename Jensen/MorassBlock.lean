import MorassNewRecord
import MorassStart

/-! # Three levels of space after each index

The state at i ends just after i + 2. At a successor index only
one successor step is needed. At a limit the earlier states end
cofinally below it, leaving three levels for the comparison step.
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

set_predicate Depth_d / depthMorass_m (i n) in M :=
  ⟪∃ r k, Formula.satisfies_isSuccessor_iff(r,i) ∧
    Formula.satisfies_isSuccessor_iff(k,r) ∧ Formula.satisfies_isSuccessor_iff(n,k)⟫

theoremₛ depth_ex (Z : M.Models ZF) (o : M.IsOrdinal i) : ∃ n, Depth_d i n := by
  obtain ⟨r,ro,p⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) o
  obtain ⟨k,ko,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ro
  obtain ⟨n,_,t⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ko
  exact ⟨n,r,k,p,s,t⟩

theoremₛ Depth_d.eq (a : Depth_d i n) (b : Depth_d i m) (Z : M.Models ZF) : n = m := by
  obtain ⟨_,_,p,s,t⟩ := a
  obtain ⟨_,_,p',s',t'⟩ := b
  obtain rfl := same_successor Z p p'
  obtain rfl := same_successor Z s s'
  exact same_successor Z t t'

theoremₛ Depth_d.above (a : Depth_d i n) (o : M.IsOrdinal n) : M.mem i n := by
  obtain ⟨_,_,p,s,t⟩ := a
  exact o.transitive _ (o.transitive _ t.predecessor_mem _ s.predecessor_mem) _ p.predecessor_mem

theoremₛ Depth_d.below (a : Depth_d i n) (Z : M.Models ZF)
    (lim : M.IsLimitOrdinal h) (ih : M.mem i h) : M.mem n h := by
  obtain ⟨_,_,p,s,t⟩ := a
  exact below_limit Z lim (below_limit Z lim (below_limit Z lim ih p) s) t

theoremₛ succ_nonlimit (Z : M.Models ZF) (s : M.SuccessorOf h k) : ¬ M.IsLimitOrdinal h :=
  fun lim => KP.mem_irrefl_d (ZF.modelsKP Z) _ (below_limit Z lim s.predecessor_mem s)

theoremₛ Built_d.extend (b : Built_d κ G B D S h)
    (base : Base Z ω κ) (s : M.SuccessorOf h k) (t : M.SuccessorOf l h) :
    ∃ E T, Built_d κ G B E T l ∧ Unchanged_d D S E T h := by
  have ctx := b.stage Z
  obtain ⟨u,A,c⟩ := ctx.cell s.predecessor_mem
  obtain ⟨d,du⟩ := (ctx.row s.predecessor_mem c).2.1
  obtain ⟨E,_,_,_,app,stage,width,st,_⟩ := ctx.successor base s t b.2.2.1 c du
  obtain ⟨T,read⟩ := clip_positions Z S h
  have same : Unchanged_d D S E T h :=
    ⟨app.1,fun _ m _ _ _ => (read _ _ _ _).trans (and_iff_right m)⟩
  refine ⟨E,T,⟨stage.ord,stage.diag,width,st b.2.2.2.1,?_⟩,same⟩
  intro i il
  rcases pred_cases Z t il with rfl|ih
  · exact ⟨fun m => (succ_nonlimit Z s m).elim,fun _ _ _ e =>
      (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((read _ _ _ _).mp e).1).elim⟩
  exact same.keep b.1 b.book ih (stage.ord.transitive _ t.predecessor_mem)

theoremₛ Base.initial (base : Base Z ω κ) (zero : ∀ t, ¬ M.mem t i) (G B : M.Domain)
    (depth : Depth_d i n) : ∃ D S, Built_d κ G B D S n := by
  obtain ⟨r,k,p,s,t⟩ := depth
  obtain ⟨e,l,D,z,le,stage,_,width,st⟩ := base.start
  have ei := Z.1.eq_of_same_members e i fun a =>
    ⟨fun m => (z _ m).elim,fun m => (zero _ m).elim⟩
  subst e
  have lr := same_successor Z le p
  subst l
  have first : Built_d κ G B D i r := by
    refine ⟨stage.ord,stage.diag,width,st,?_⟩
    intro a ar
    rcases pred_cases Z p ar with rfl|ai
    · exact ⟨fun lim => (lim.2.1.elim fun _ q => (zero _ q).elim),fun _ _ _ e => by
        obtain ⟨_,⟨_,m,_⟩,_⟩ := e
        exact (zero _ m).elim⟩
    exact (zero _ ai).elim
  obtain ⟨E,T,b,_⟩ := first.extend base p s
  obtain ⟨F,U,c,_⟩ := b.extend base s t
  exact ⟨F,U,c⟩

end InfinitaryCombinatorics.Jensen.Morass
