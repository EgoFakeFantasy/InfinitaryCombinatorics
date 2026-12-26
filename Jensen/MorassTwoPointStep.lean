import MorassTwoAutomaticSpans

/-! # Transport of the point action at the first moved level

Allow the identity as well as an actual lower arrow. In a composite
the first lower arrow is transported by the second embedding, then
precomposed with the second embedding's action at the original level.
All the witnesses are arrows in one and the same lower diagram.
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


set_predicate FixLevels_d / morassTwoFixLevels_m (x f) in M :=
  ⟪∀ u ∈ x, Level_d(f,u,u)⟫

set_predicate PointStep_d / morassTwoPointStep_m (D f x y) in M :=
  ⟪(Same_d(x,y) ∧ ∀ u, Label_d(D,x,u) → Point_d(f,x,u,u)) ∨
    ∃ t, Leg_d(D,x,y,t) ∧ First_d(D,x,t,f)⟫

theoremₛ PointStep_d.arrow (h : PointStep_d D f x y) (Z : M.Models ZF) (xy : M.mem x y) :
    ∃ t, Leg_d D x y t ∧ First_d D x t f :=
  h.elim (fun p => (KP.mem_irrefl_d (ZF.modelsKP Z) _ (p.1 ▸ xy)).elim) id

theoremₛ PointStep_d.compose (m : PointStep_d D f x z) (n : PointStep_d D g x w)
    (prod : Vertical_d D a f g h) (eg : Embedding_d D b c g)
    (st : Stage Z D N) (zn : M.mem z N) (yn : M.mem y N)
    (xa : Le_d x a) (zb : Le_d z b) (xz : Level_d f x z) (zy : Level_d g z y)
    (xw : Level_d g x w) : PointStep_d D h x y := by
  rcases m with ⟨rfl,fix⟩|⟨e,p,l⟩
  · obtain rfl := eg.level_eq zb zy xw
    rcases n with ⟨rfl,v⟩|⟨e,p,v⟩
    · exact .inl ⟨rfl,fun _ lab => prod.2.1 _ _ _ _ _ xa lab xz (fix _ lab) (v _ lab)⟩
    exact .inr ⟨e,p,fun _ _ lab d =>
      prod.2.1 _ _ _ _ _ xa lab xz (fix _ lab) (v _ _ lab d)⟩
  obtain ⟨e',q,r,_⟩ := eg.fn.image zb xw zy p
  have calcPoint {u v t} (lu : Label_d D x u) (uv : Rd_entry_d u v e)
      (ut : Point_d g x u t) : ∃ d, Rd_entry_d t d e' ∧ Point_d h x u d := by
    obtain ⟨d,_,vd,_⟩ := eg.fn.point zb zy (st.bounds zn p uv).2
    exact ⟨d,eg.2.2.2 _ _ _ _ _ _ _ _ zb p uv r ut vd,
      prod.2.1 _ _ _ _ _ xa lu xz (l _ _ lu uv) vd⟩
  right
  rcases n with ⟨rfl,fix⟩|⟨t,s,k⟩
  · refine ⟨e',q,?_⟩
    intro u d lu ud
    obtain ⟨_,uv⟩ := st.get zn p lu
    obtain ⟨_,ed,a⟩ := calcPoint lu uv (fix _ lu)
    exact st.value yn q ed ud ▸ a
  obtain ⟨t',w',v'⟩ := st.compose yn s q
  refine ⟨t',w',?_⟩
  intro u d lu ud
  obtain ⟨_,ut,td⟩ := st.mid yn s q w' v' ud
  obtain ⟨_,uv⟩ := st.get zn p lu
  obtain ⟨_,ed,a⟩ := calcPoint lu uv (k _ _ lu ut)
  exact st.value yn q ed td ▸ a

theoremₛ Amalgamation_d.point_step (s : Amalgamation_d D U i j a b)
    (Z : M.Models ZF) (oa : M.IsOrdinal a) (row : Transition_d D U j b)
    (ci : Cell_d U i a A) (l : Leg_d U i j f) (xa : Le_d x a)
    (fix : FixLevels_d x f) (xy : Level_d f x y) : PointStep_d D f x y := by
  have em := row.map ci l
  obtain ⟨m,d,t,r,all⟩ := s.2
  rcases all _ l with eq|⟨e,h⟩
  · have w := row.map ci t
    have back := eq.symm em w oa
    have last := eq.1 _ _ xa xy
    by_cases dx : M.mem d x
    · have u := eq.1 _ _ (.inr r.1) (fix _ dx)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (w.level_eq (.inr r.1) u r.2.2.1.1 ▸ r.1)).elim
    have od := oa.mem r.1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (xa.ord oa) od with e|xd|bad
    · subst x
      obtain rfl := w.level_eq xa last r.2.2.1.1
      obtain ⟨e,q,p⟩ := r.2.2.2.1
      exact .inr ⟨e,q,fun _ _ lab v => back.2.1 _ _ _ xa lab (p _ _ lab v)⟩
    · exact .inl ⟨w.level_eq xa (r.2.1.1 _ xd) last,
        fun _ lab => back.2.1 _ _ _ xa lab (r.2.1.2.1 _ xd _ lab)⟩
    exact (dx bad).elim
  rcases xa with rfl|xa
  · obtain rfl := em.level_eq (.inl rfl) xy em.2.1.1
    exact .inr ⟨e,h.1,h.2.2⟩
  exact .inl ⟨em.level_eq (.inr xa) (h.2.1.1 _ xa) xy,h.2.1.2.1 _ xa⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
