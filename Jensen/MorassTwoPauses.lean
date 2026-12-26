import MorassTwoLimits
import MorassPad

/-! # Rigid successor steps bound all maps to limits

Take the least target value attained by any unbounded incoming map.
Factor at a later rigid step. Both the middle input and its image
must be minimal in their rows. They therefore coincide, forcing
the identity branch and bounding the original map. The minimum
is taken internally, so this works without external well-foundedness.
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


set_predicate Reset_d / morassTwoReset_m (D k r) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(r,k) ∧
    ∃ u A, Cell_d(D,k,u,A) ∧ RigidPause_d(D,k,r,u)⟫

set_predicate Resets_d / morassTwoResets_m (D θ) in M :=
  ⟪∀ j ∈ θ, Formula.satisfies_isLimitOrdinal_iff(j) →
    ∀ i ∈ j, ∃ k ∈ j, i ∈ k ∧ ∃ r ∈ j, Reset_d(D,k,r)⟫

set_predicate Tall_d / morassTwoTall_m (D i j f) in M :=
  ⟪Leg_d(D,i,j,f) ∧ ¬ ∃ v, Label_d(D,j,v) ∧
    ∀ x y, rd_entry0_sat_l(x,y,f) → y ∈ v⟫

set_predicate TallValue_d / morassTwoTallValue_m (D j y) in M :=
  ⟪∃ i f x, Tall_d(D,i,j,f) ∧ rd_entry0_sat_l(x,y,f)⟫

theoremₛ Tall_d.tail (t : Tall_d D i j f) (st : Stage Z D θ) (jt : M.mem j θ)
    (u : Map_d D i k p) (v : Map_d D k j q) (p' : Product_d p q f) :
    Tall_d D k j q := by
  refine ⟨v,?_⟩
  rintro ⟨b,l,short⟩
  refine t.2 ⟨b,l,?_⟩
  intro x y e
  obtain ⟨_,_,a⟩ := st.mid jt u v t.1 p' e
  exact short _ _ a

theoremₛ grows (st : Stage Z D θ) (rt : M.mem r θ)
    (s : M.SuccessorOf r k) (u' : Cell_d D k u A) (w' : Cell_d D r w B) : M.mem u w := by
  obtain ⟨_,_,_,_,m,⟨_,_,_,y,v,n⟩,_⟩ := (st.row rt w').fork s u'
  have r' := (st.row rt w')
  have k' := st.row (st.down rt s.predecessor_mem) u'
  have yw := ((r'.map s.predecessor_mem u' m).fn.bound_l v).2
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) k'.1 r'.1 with e|h|h
  · exact (n (e.symm ▸ yw)).elim
  · exact h
  exact (n (k'.1.transitive _ h _ yw)).elim

theoremₛ Tall_d.moves (t : Tall_d D k j f) (st : Stage Z D θ) (jt : M.mem j θ)
    (stop : Reset_d D k r) (m : Map_d D k r p) (n : Map_d D r j q)
    (a : Product_d p q f) (xx : Rd_entry_d x x p) : False := by
  obtain ⟨s,_,_,c,b⟩ := stop
  have rt := st.down jt n.1
  obtain ⟨_,_,d⟩ := st.cell rt
  have l := grows st rt s c d
  obtain ⟨v,e⟩ := st.get jt n ⟨_,_,d,l⟩
  have fix := b _ _ m xx
  refine t.2 ⟨v,(st.bounds jt n e).2,?_⟩
  intro z y h
  obtain ⟨w,r,u⟩ := st.mid jt m n t.1 a h
  have z' := st.point (st.down rt s.predecessor_mem) c (st.bounds rt m r).1
  obtain rfl := st.value rt m r (fix _ z')
  exact (st.strict jt n u e).mp z'

theoremₛ Resets_d.short (pauses : Resets_d D θ) (st : Stage Z D θ) :
    Short_d D θ := by
  intro j jt lim i f m
  apply Classical.byContradiction
  intro fail
  have tall : Tall_d D i j f := ⟨m,fail⟩
  obtain ⟨w,A,c⟩ := st.cell jt
  obtain ⟨_,_,b⟩ := st.cell (st.down jt m.1)
  obtain ⟨x,l⟩ := (st.row (st.down jt m.1) b).2.1
  obtain ⟨z,v⟩ := st.get jt m ⟨_,_,b,l⟩
  obtainₛ X, read := ⟪y ∈ w | TallValue_d(D,j,y)⟫
  obtain ⟨y,yX,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨z,(read _).mpr ⟨st.point jt c (st.bounds jt m v).2,i,f,x,tall,v⟩⟩
  have least {a g u t} (q : Tall_d D a j g) (e : Rd_entry_d u t g) : ¬ M.mem t y :=
    min _ ((read _).mpr ⟨st.point jt c (st.bounds jt q.1 e).2,a,g,u,q,e⟩)
  obtain ⟨_,a,g,_,h,xy⟩ := (read _).mp yX
  obtain ⟨k,kj,ak,r,rj,stop⟩ := pauses _ jt lim _ h.1.1
  obtain ⟨_,_,u,n,d⟩ := st.factor jt ak kj h.1
  obtain ⟨t,_,ty⟩ := st.mid jt u n h.1 d xy
  have n' := h.tail st jt u n d
  obtain ⟨_,_,p,q,o⟩ := st.factor jt stop.1.predecessor_mem rj n
  obtain ⟨s,ts,sy⟩ := st.mid jt p q n o ty
  have q' := n'.tail st jt p q o
  have rt := st.down jt rj
  obtain ⟨_,_,l,tv⟩ := (st.bounds rt p ts).1
  obtain ⟨_,_,e,sw⟩ := (st.bounds rt p ts).2
  have lv := (st.row (st.down jt kj) l).1
  have ew := (st.row rt e).1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lv.mem tv) (ew.mem sw) with eq|lt|lt
  · exact n'.moves st jt stop p q o (eq.symm ▸ ts)
  · obtain ⟨_,z⟩ := st.get jt q ⟨_,_,e,ew.transitive _ sw _ lt⟩
    exact least q' z ((st.strict jt q z sy).mp lt)
  obtain ⟨_,z⟩ := st.get jt n ⟨_,_,l,lv.transitive _ tv _ lt⟩
  exact least n' z ((st.strict jt n z ty).mp lt)

end InfinitaryCombinatorics.Jensen.MorassTwo
