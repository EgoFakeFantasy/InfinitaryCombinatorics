import MorassTwoPivotLaw

/-! # One lower suffix for an entire slice

A gap at x contains r if every earlier image level is below r
and the image of x is above r. A common suffix must carry all
point images at x and factor all images of incoming arrows, on
their entire new domains. An arrow witnessing the first movement
has this property at the start of the gap.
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


set_predicate Skips_d / morassTwoSkips_m (f x r y) in M :=
  ⟪Level_d(f,x,y) ∧ r ∈ y ∧ ∀ u ∈ x, ∀ v, Level_d(f,u,v) → v ∈ r⟫

set_predicate Suffix_d / morassTwoSuffix_m (D f x r y d) in M :=
  ⟪Leg_d(D,r,y,d) ∧
    (∀ p q, Label_d(D,x,p) → Point_d(f,x,p,q) → ∃ t, rd_entry0_sat_l(t,q,d)) ∧
    ∀ u v e t, Leg_d(D,u,x,e) → Level_d(f,u,v) → Image_d(f,u,x,e,t) →
      ∃ s, Leg_d(D,v,r,s) ∧ Product_d(s,d,t)⟫

set_predicate CommonAt_d / morassTwoCommonAt_m (D a f) in M :=
  ⟪∀ x r y, Le_d(x,a) → Skips_d(f,x,r,y) → ∃ d, Suffix_d(D,f,x,r,y,d)⟫

theoremₛ Left_d.suffix (p : Left_d D x y d f) (em : Embedding_d D a b f)
    (st : Stage Z D N) (oa : M.IsOrdinal a) (xa : Le_d x a) (yn : M.mem y N) :
    Suffix_d D f x x y d := by
  have xn := st.down yn p.1.1
  refine ⟨p.1,?_,?_⟩
  · intro u v lab h
    obtain ⟨w,t⟩ := st.get yn p.1 lab
    exact ⟨u,em.point_eq xa lab (p.2.2 _ _ lab t) h ▸ t⟩
  intro u v e t l uv h
  obtain rfl := em.level_eq (.inr (xa.below oa l.1)) (p.2.1.1 _ l.1) uv
  refine ⟨e,l,?_⟩
  intro i j k ij jk
  obtain ⟨a',b'⟩ := st.bounds xn l ij
  exact em.2.2.2 _ _ _ _ _ _ _ _ xa l ij h
    (p.2.1.2.1 _ l.1 _ a') (p.2.2 _ _ b' jk)

namespace Suffix_d

theoremₛ refine_to (p : Suffix_d D f x r y d) (st : Stage Z D N) (yn : M.mem y N)
    (rl : Le_d r l) (ly : M.mem l y) : ∃ t, Suffix_d D f x l y t := by
  rcases rl with rfl|rl
  · exact ⟨d,p⟩
  have ln := st.down yn ly
  obtain ⟨b,t,q,m,v⟩ := st.factor yn rl ly p.1
  refine ⟨t,m,?_,?_⟩
  · intro u w lab h
    obtain ⟨_,z⟩ := p.2.1 _ _ lab h
    obtain ⟨_,_,hit⟩ := st.mid yn q m p.1 v z
    exact ⟨_,hit⟩
  intro i j e u a' w h
  obtain ⟨s,g,k⟩ := p.2.2 _ _ _ _ a' w h
  obtain ⟨z,r',prod⟩ := st.compose ln g q
  refine ⟨z,r',?_⟩
  intro v' w' t' h' u'
  obtain ⟨_,l',m'⟩ := st.mid ln g q r' prod h'
  exact k _ _ _ l' (v _ _ _ m' u')

end Suffix_d

theoremₛ Embedding_d.reflect_lt (em : Embedding_d D a b f) (Z : M.Models ZF)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (ua : Le_d u a) (xa : Le_d x a)
    (uv : Level_d f u v) (xy : Level_d f x y) (vy : M.mem v y) : M.mem u x := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ua.ord oa) (xa.ord oa) with eq|l|r
  · subst x
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (em.level_eq ua uv xy ▸ vy)).elim
  · exact l
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _
    (((em.le xa xy).ord ob).transitive _ vy _ (em.2.1.2.1 _ _ _ _ r ua xy uv))).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
