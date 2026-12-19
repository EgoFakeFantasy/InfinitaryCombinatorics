import MorassRetainedEnds

/-! # Coverage by incoming segments

Given one incoming segment its endpoint supplies the canonical coding
of the target. Every sufficiently high source then sees any prescribed
earlier point, regardless of which incoming segment was chosen.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SeesBefore_d / seesBefore_m (ω j y b) in M using I :=
  ⟪∃ l ∈ j, ∀ i x f, l ∈ i → Segment_d(ω,i,x,j,y,f) →
    ∃ a ∈ x, rd_entry0_sat_l(a,b,f)⟫

theoremₛ Segment_d.sees (p : Segment_d (pairs Z) ω k z j y g)
    (hw : M.IsOmega ω) (by' : M.mem b y) : SeesBefore_d (pairs Z) ω j y b := by
  obtain ⟨_,_,_,_,_,_,_,e,r⟩ := p
  obtain ⟨t,_,c,_⟩ := r _ _ e
  obtain ⟨l,lj,d⟩ := c.inj.1.2.2 _ by'
  refine ⟨l,lj,?_⟩
  rintro i x f li ⟨_,_,_,_,_,_,q,v,w⟩
  obtain ⟨t',_,c',_,read⟩ := w _ _ v
  obtain rfl := c.unique c' hw
  obtain ⟨a,ab⟩ := (read _ by' _ d).1.mp li
  exact ⟨a,(q.strict ab v).mpr by',ab⟩

theoremₛ Frequent_d.cover (p : Frequent_d (pairs Z) ω D j y)
    (hw : M.IsOmega ω) (o : M.IsOrdinal j) (lj : M.mem l j) (by' : M.mem b y) :
    ∃ i, M.mem i j ∧ M.mem l i ∧ ∃ x f, Rd_entry_d i x D ∧
      Segment_d (pairs Z) ω i x j y f ∧ ∃ a, M.mem a x ∧ Rd_entry_d a b f := by
  obtain ⟨_,_,_,_,_,_,s⟩ := p l lj
  obtain ⟨t,tj,d⟩ := s.sees hw by'
  have bound : ∃ v, M.mem v j ∧ ∀ i, M.mem i j → M.mem v i → M.mem l i ∧ M.mem t i := by
    rcases o.compare_eq_l Z.1 lj tj with rfl|lt|tl
    · exact ⟨l,lj,fun _ _ m => ⟨m,m⟩⟩
    · exact ⟨t,tj,fun _ m n => ⟨(o.mem m).transitive _ n _ lt,n⟩⟩
    exact ⟨l,lj,fun _ m n => ⟨n,(o.mem m).transitive _ n _ tl⟩⟩
  obtain ⟨v,vj,r⟩ := bound
  obtain ⟨i,ij,vi,x,f,m,q⟩ := p v vj
  obtain ⟨li,ti⟩ := r _ ij vi
  exact ⟨i,ij,li,x,f,m,q,d _ _ _ ti q⟩

theoremₛ Marking.top_frequent (ctx : Marking Z ω κ θ Q D) (bt : M.mem β θ) :
    Frequent_d (pairs Z) ω D κ β := by
  intro l lk
  obtain ⟨i,ik,li,F,x,m,_,e,a⟩ := (ctx.retain bt).above lk
  obtain ⟨f,h⟩ := ctx.terminal ⟨F,m,e⟩
  exact ⟨i,ik,li,x,f,a,h⟩

theoremₛ Marking.lower_cover (ctx : Marking Z ω κ θ Q D)
    (e : Rd_entry_d j y D) (zy : M.mem z y) (lj : M.mem l j) (bz : M.mem b z) :
    ∃ i, M.mem i j ∧ M.mem l i ∧ ∃ x f, Rd_entry_d i x D ∧
      Segment_d (pairs Z) ω i x j z f ∧ ∃ a, M.mem a x ∧ Rd_entry_d a b f := by
  obtain ⟨⟨_,p⟩,a⟩ := ctx.marks.viable _ _ e
  have jk := (p.bounds ctx.family ctx.base.ord).1
  exact (a _ zy).cover ctx.base.hw (ctx.base.ord.mem jk) lj bz

end InfinitaryCombinatorics.Jensen.Morass
