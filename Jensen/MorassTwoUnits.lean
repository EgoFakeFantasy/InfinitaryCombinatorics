import MorassTwoCompose

/-! # The identity and normalization into the common code set -/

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


set_predicate Unit_d / morassTwoUnit_m (D a m) in M :=
  ⟪(∀ i, Le_d(i,a) → Level_d(m,i,i)) ∧
    (∀ i x, Le_d(i,a) → Label_d(D,i,x) → Point_d(m,i,x,x)) ∧
    ∀ i j e, Le_d(j,a) → Leg_d(D,i,j,e) → Image_d(m,i,j,e,e)⟫

set_predicate Across_d / morassTwoAcross_m (D a b m) in M :=
  ⟪Embedding_d(D,a,b,m) ∧ ((Same_d(a,b) ∧ Unit_d(D,a,m)) ∨ ∃ e, Left_d(D,a,b,e,m))⟫

theoremₛ Space.unit_picture (bound : Space D H W K) (Z : M.Models ZF)
    (ord : M.IsOrdinal H) :
    ∃ m, M.mem m K ∧ Picture D H W m Eq (fun _ => Eq) (fun _ _ => Eq) := by
  let I := pairs Z
  obtainₛ L, gl, l := ⟪i, j ∈ W | Same_d(i,j)⟫ using I
  obtainₛ P, gp, p := ⟪z, y ∈ W | ∃ i x, kpair_sat_l(z,i,x) ∧ Same_d(x,y)⟫ using I
  obtainₛ T, gt, t := ⟪z, r ∈ W | ∃ i j e, Rd_triple_d(z,i,j,e) ∧ Same_d(e,r)⟫ using I
  exact bound.plot Z ord _ _ _ ⟨L,gl.1,l⟩ ⟨P,gp.1,p⟩ ⟨T,gt.1,t⟩

theoremₛ Space.unit (bound : Space D H W K) (ctx : Stage Z D H) (ah : M.mem a H) :
    ∃ m, M.mem m K ∧ Embedding_d D a a m ∧ Unit_d D a m := by
  obtain ⟨m,mk,read⟩ := bound.unit_picture Z ctx.ord
  have o := ctx.ord.mem ah
  have leq {i j} (l : Le_d i a) (e : Level_d m i j) : i = j :=
    ((read.level i j (l.inside ctx.ord ah)).mp e).2
  have peq {i x y} (l : Le_d i a) (p : Label_d D i x) (e : Point_d m i x y) : x = y :=
    ((read.point i x y (l.inside ctx.ord ah) p).mp e).2
  have ieq {i j x y} (l : Le_d j a) (p : Leg_d D i j x) (e : Image_d m i j x y) : x = y :=
    ((read.image i j x y (l.inside ctx.ord ah) p).mp e).2
  have unit : Unit_d D a m :=
    ⟨fun i l => (read.level i i (l.inside ctx.ord ah)).mpr
        ⟨bound.level _ (l.inside ctx.ord ah),rfl⟩,
      fun i x l p => (read.point i x x (l.inside ctx.ord ah) p).mpr ⟨bound.label _ _ p,rfl⟩,
      fun i j e l p => (read.image i j e e (l.inside ctx.ord ah) p).mpr ⟨bound.arrow _ _ _ p,rfl⟩⟩
  refine ⟨m,mk,⟨⟨fun i l => ⟨i,l,unit.1 _ l,fun _ e => (leq l e).symm⟩,?_,?_⟩,
    ⟨unit.1 _ (.inl rfl),?_,?_,?_⟩,?_,?_⟩,unit⟩
  · intro i j x l ij lab
    obtain rfl := leq l ij
    exact ⟨x,lab,unit.2.1 _ _ l lab,fun _ e => (peq l lab e).symm⟩
  · intro i j u v e l iu jv leg
    obtain rfl := leq (.inr (l.below o leg.1)) iu
    obtain rfl := leq l jv
    exact ⟨e,leg,unit.2.2 _ _ _ l leg,fun _ w => (ieq l leg w).symm⟩
  · intro i j u v ij l iu jv
    exact leq (.inr (l.below o ij)) iu ▸ leq l jv ▸ ij
  · intro i x y u v l p q xy xu yv
    exact peq l p xu ▸ peq l q yv ▸ xy
  · intro i j x y ia cr ij xy
    exact leq (.inr ia) ij ▸ peq (.inr ia) cr.label xy ▸ cr
  · intro i j k p q r u v w l ip jq kr h pu qv rw
    exact ieq (.inr (l.below o jq.1)) ip pu ▸ ieq l jq qv ▸ ieq l kr rw ▸ h
  intro i j e x y w u v l r xy ew xu yv
  obtain ⟨p,q⟩ := ctx.bounds (l.inside ctx.ord ah) (show Map_d D i j e from r) xy
  exact ieq l r ew ▸ peq (.inr (l.below o r.1)) p xu ▸ peq l q yv ▸ xy

/-- The code set does not need to contain arbitrary junk outside the
source. Composition with a genuine identity produces a representative. -/
theoremₛ Space.normalize (bound : Space D H W K) (ctx : Stage Z D H)
    (ah : M.mem a H) (bh : M.mem b H) (s : Embedding_d D a b f) :
    ∃ m, M.mem m K ∧ Embedding_d D a b m ∧ Equal_d D a f m := by
  obtain ⟨u,_,t,id⟩ := bound.unit ctx ah
  obtain ⟨m,mk,p,q⟩ := bound.multiply ctx ah bh t s
  refine ⟨m,mk,p,fun _ _ l e => q.1 _ _ _ l (id.1 _ l) e,
    fun _ _ _ l lab e => q.2.1 _ _ _ _ _ l lab (id.1 _ l) (id.2.1 _ _ l lab) e,?_⟩
  intro i j r v l leg rv
  exact q.2.2 _ _ _ _ _ _ _ l leg (id.1 _ (.inr (l.below (ctx.ord.mem ah) leg.1)))
    (id.1 _ l) (id.2.2 _ _ _ l leg) rv

end InfinitaryCombinatorics.Jensen.MorassTwo
