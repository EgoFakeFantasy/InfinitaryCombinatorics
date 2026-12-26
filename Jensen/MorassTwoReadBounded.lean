import MorassTwoUpperLimit
import MorassTwoInduction
import MorassTwoAtlasAgreement

/-! # Reading a bounded part from an old upper map

The left branch is determined by its lower arrow, including the
action on arrows arriving at the endpoint. Extending a bounded
part by the inclusion recovers its whole point and arrow action.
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


theoremₛ Vertical_d.replace_last (v : Vertical_d D a f g h) (s : Embedding_d D a b f)
    (e : Equal_d D b t g) : Vertical_d D a f t h := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l p q
    exact v.1 _ _ _ l p (e.1 _ _ (s.le l p) q)
  · intro i j x y z l m p r q
    exact v.2.1 _ _ _ _ _ l m p r (e.2.1 _ _ _ (s.le l p) (s.label l p m r) q)
  intro i j u w x y z l m p r q k
  exact v.2.2 _ _ _ _ _ _ _ l m p r q (e.2.2 _ _ _ _ (s.le l r) (s.leg l p r m q) k)

theoremₛ Through.congruent (v : Through D a b c h f g) (w : Through D a b c t p q)
    (eq : Equal_d D a f p) (eq' : Equal_d D b g q) : Equal_d D a h t :=
  v.same_last (w.eq.replace_last w.first eq') eq

theoremₛ Left_d.equal (p : Left_d D a b e f) (q : Left_d D a b e g)
    (st : Stage Z D N) (bn : M.mem b N) (s : Embedding_d D a b f)
    (t : Embedding_d D a b g) : Equal_d D a f g := by
  have an' := st.down bn p.1.1
  refine ⟨?_,?_,?_⟩
  · rintro i v (rfl|ia) l
    · exact s.level_eq (.inl rfl) s.2.1.1 l ▸ t.2.1.1
    exact s.level_eq (.inr ia) (p.2.1.1 i ia) l ▸ q.2.1.1 i ia
  · rintro i x y (rfl|ia) lab h
    · obtain ⟨_,r⟩ := st.get bn p.1 lab
      exact s.point_eq (.inl rfl) lab (p.2.2 _ _ lab r) h ▸ q.2.2 _ _ lab r
    exact s.point_eq (.inr ia) lab (p.2.1.2.1 _ ia _ lab) h ▸ q.2.1.2.1 _ ia _ lab
  rintro i j d z (rfl|ja) leg h
  · obtain ⟨_,r,m⟩ := st.compose bn leg p.1
    have eq := s.image_eq (.inl rfl) leg (p.2.1.1 _ leg.1) s.2.1.1
      (p.image_product s st bn leg r m) h
    exact eq ▸ q.image_product t st bn leg r m
  have ia := (st.ord.mem an').transitive _ ja _ leg.1
  have eq := s.image_eq (.inr ja) leg (p.2.1.1 _ ia) (p.2.1.1 _ ja)
    (p.2.1.2.2 _ ja _ _ leg) h
  exact eq ▸ q.2.1.2.2 _ ja _ _ leg

theoremₛ Stages_d.bounded_before (up : Stages_d D U H)
    (st : Stage Z D N) (rh : M.mem r H) (cn : M.mem c N)
    (s : M.SuccessorOf r k) (ci : Cell_d U i a A) (ck : Cell_d U k b B)
    (cr : Cell_d U r c C) (bc : M.mem b c) (kh : M.mem k H)
    (l : Leg_d U i k f) : Bounded_d D U i r a c b f := by
  have src := (up.row kh ck).map ci l
  have row := up.row rh cr
  refine ⟨bc,src,?_⟩
  rintro t ⟨et,⟨eq,_⟩|⟨e,lt⟩⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (eq ▸ bc)).elim
  obtain ⟨g,h,r'⟩ := (row.step s ck).1 _ lt.1
  obtain ⟨_,m,v⟩ := (row.triple l.1 s.predecessor_mem ci).1 _ _ l h
  exact ⟨_,m,v.replace_last src (lt.equal r' st cn et (row.map ck h))⟩

theoremₛ Bounded_d.prolong (p : Bounded_d D U i j a c x b)
    (st : Stage Z D N) (cn : M.mem c N) (oa : M.IsOrdinal a) :
    ∃ g, Leg_d U i j g ∧ Prolong_d D a b g := by
  obtain ⟨_,K,w⟩ := space Z D N
  have xn := st.down cn p.1
  obtain ⟨_,_,cx⟩ := st.cell xn
  obtain ⟨_,v,fix⟩ := st.fixed_map (Initial.inclusions st) cn p.1 cx
  obtain ⟨_,_,e,l⟩ := w.left st cn v
  obtain ⟨_,h,t⟩ := p.2.2 _ ⟨e,.inr ⟨_,l⟩⟩
  have r := l.inclusion e st cn fun _ lab => fix _ (st.point xn cx lab)
  exact ⟨_,h,r.prolong p.2.1 t oa⟩

theoremₛ Prolong_d.equal_to (p : Prolong_d D a f h) (q : Prolong_d D a g h)
    (r : Embedding_d D a b g) (t : Embedding_d D a c h)
    (s : Embedding_d D a b f) (oa : M.IsOrdinal a) : Equal_d D a f g := by
  have e := p.chain (q.back r t oa)
  refine ⟨?_,e.2⟩
  rintro i y (rfl|ia) u
  · exact s.level_eq (.inl rfl) s.2.1.1 u ▸ r.2.1.1
  exact e.1 _ ia _ u

end InfinitaryCombinatorics.Jensen.MorassTwo
