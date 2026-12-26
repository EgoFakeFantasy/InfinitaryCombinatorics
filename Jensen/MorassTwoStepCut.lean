import MorassTwoCarrySuffix

/-! # The omitted interval of a successor map

Every missing level lies between a pivot and its image.
For the right map this uses the surjectivity of the level tail.
For a left map the interval starts at the old endpoint.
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


set_predicate StepCut_d / morassTwoStepCut_m (D a b f) in M :=
  ⟪∀ r ∈ b, HitLevel_d(a,f,r) ∨
    ∃ l w d, Pivot_d(D,a,f,l,w,d) ∧ Le_d(l,r) ∧ r ∈ w⟫

theoremₛ Amalgamation_d.step_cut (s : Amalgamation_d D U i j a b)
    (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (row : Transition_d D U j b) (ci : Cell_d U i a A) (l : Leg_d U i j f) :
    StepCut_d D a b f := by
  have em := row.map ci l
  obtain ⟨m,x,t,right,all⟩ := s.2
  intro r rb
  have or' := ob.mem rb
  rcases all _ l with eq|⟨e,left⟩
  · have w := row.map ci t
    have back := eq.symm em w oa
    by_cases ar : Le_d a r
    · obtain ⟨z,_,za,v⟩ := right.2.2.1.2 _ ar (.inr rb)
      exact .inl ⟨z,w.reflect_lt Z oa ob za (.inl rfl) v w.2.1.1 rb,back.1 _ _ za v⟩
    have ra := Le_d.lt_of_not_rev Z or' oa ar
    by_cases xr : Le_d x r
    · obtain ⟨d,p,q⟩ := right.2.2.2.1
      have xa : Le_d x a := .inr right.1
      refine .inr ⟨x,a,d,⟨xa,back.1 _ _ xa right.2.2.1.1,p,?_,?_⟩,xr,ra⟩
      · have below {u} (ux : M.mem u x) : Le_d u a := .inr (xa.below oa ux)
        exact ⟨fun _ ux => back.1 _ _ (below ux) (right.2.1.1 _ ux),
          fun _ ux _ lab => back.2.1 _ _ _ (below ux) lab (right.2.1.2.1 _ ux _ lab),
          fun _ ux _ _ leg => back.2.2 _ _ _ _ (below ux) leg (right.2.1.2.2 _ ux _ _ leg)⟩
      exact fun _ _ lab u => back.2.1 _ _ _ xa lab (q _ _ lab u)
    exact .inl ⟨r,ra,back.1 _ _ (.inr ra) (right.2.1.1 _
      (Le_d.lt_of_not_rev Z or' (oa.mem right.1) xr))⟩
  by_cases ar : Le_d a r
  · exact .inr ⟨a,b,e,⟨.inl rfl,em.2.1.1,left⟩,ar,rb⟩
  have ra := Le_d.lt_of_not_rev Z or' oa ar
  exact .inl ⟨r,ra,left.2.1.1 _ ra⟩

theoremₛ Skips_d.missed (p : Skips_d f x r y) (em : Embedding_d D a b f)
    (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (xa : Le_d x a) : ¬ HitLevel_d a f r := by
  rintro ⟨z,za,zr⟩
  have zx := em.reflect_lt Z oa ob (.inr za) xa zr p.1 p.2.1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) r (p.2.2 _ zx _ zr)

theoremₛ Pivot_d.above (pivot : Pivot_d D a f l w d)
    (em : Embedding_d D a b f) (Z : M.Models ZF) (oa : M.IsOrdinal a)
    (ob : M.IsOrdinal b) (lr : Le_d l r) (ry : M.mem r y)
    (xa : Le_d x a) (xy : Level_d f x y) : Le_d l x := by
  apply Classical.byContradiction
  intro h
  have xl := Le_d.lt_of_not_rev Z (xa.ord oa) (pivot.1.ord oa) h
  have xr := lr.below (((em.le xa xy).ord ob).mem ry) xl
  obtain rfl := em.level_eq xa (pivot.2.2.2.1.1 _ xl) xy
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (((em.le xa xy).ord ob).transitive _ ry _ xr)

theoremₛ StepCut_d.common (s : StepCut_d D a b f) (em : Embedding_d D a b f)
    (st : Stage Z D N) (oa : M.IsOrdinal a) (bn : M.mem b N) : CommonAt_d D a f := by
  intro x r y xa p
  have ob := st.ord.mem bn
  have yb := em.le xa p.1
  have yn := yb.inside st.ord bn
  obtain hit|⟨l,w,d,q,lr,rw⟩ := s r (yb.below ob p.2.1)
  · exact (p.missed em Z oa ob xa hit).elim
  rcases q.above em Z oa ob lr p.2.1 xa p.1 with rfl|lx
  · obtain rfl := em.level_eq xa q.2.1 p.1
    exact (q.2.2.suffix em st oa xa yn).refine_to st yn lr p.2.1
  have wr := p.2.2 _ lx _ q.2.1
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (((yb.ord ob).mem p.2.1).transitive _ wr _ rw)).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
