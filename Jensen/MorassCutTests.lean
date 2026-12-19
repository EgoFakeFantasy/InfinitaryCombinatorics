import MorassFirstHit

/-! # Uniform recovery and exact bounds

A singleton tests membership, while a set difference detects
a failed strict bound. One seed works for both tests on all cuts.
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

set_predicate CutTest_d / cutTestMorass_m (U B W s κ q b c i) in M :=
  ⟪∀ r, Seg_d(W,s,r) → ∀ H J, Hull_d(U,B,r,κ,q,q,H) →
    Hull_d(U,B,r,i,q,q,J) →
    (b ∈ H → b ∈ J) ∧ (CapsAt_d(c,J,b) → CapsAt_d(c,H,b))⟫

theoremₛ CutTest_d.mono (h : CutTest_d U B W s κ q b c i)
    (src : Basis Z ω U B W s) (ij : M.MemberSubset i j) :
    CutTest_d U B W s κ q b c j := by
  intro r seg H J a d
  have qu := sub_comp d.2.1.2.1 d.1
  obtain ⟨I,g⟩ := (src.cut seg.1).hull (sub_comp ij (sub_comp d.2.1.1 d.1)) qu qu
  have sub := g.seed_mono d ij
  have ans := h r seg H I a g
  exact ⟨fun t => sub _ (ans.1 t),fun cap => ans.2 (fun z m n => cap z m (sub z n))⟩

theoremₛ cut_test (base : Base Z ω κ) (src : Basis Z ω U B W s)
    (ku : M.MemberSubset κ U) (q b c : M.Domain) :
    ∃ i, M.mem i κ ∧ CutTest_d U B W s κ q b c i := by
  obtainₛ A, one := ⟪{b}⟫
  obtainₛ D, diff := ⟪z ∈ c | z ∉ b⟫
  obtain ⟨a,ak,u⟩ := keep_hits base src ku q A
  obtain ⟨d,dk,v⟩ := keep_hits base src ku q D
  obtain ⟨i,ik,ai,di⟩ := higher Z base.lim ak dk
  have io := base.ord.mem ik
  have iu := sub_comp (base.ord.transitive _ ik) ku
  refine ⟨i,ik,?_⟩
  intro r seg H J h g
  constructor
  · intro m
    obtain ⟨_,y,z,za,zy⟩ := u.mono src (io.transitive _ ai) iu r seg
      ⟨H,h,b,(one _).mpr rfl,m⟩
    obtain rfl := y.unique Z g
    exact (one _).mp za ▸ zy
  intro cap z zc zh
  apply Classical.byContradiction
  intro no
  obtain ⟨_,y,t,td,ty⟩ := v.mono src (io.transitive _ di) iu r seg
    ⟨H,h,z,(diff _).mpr ⟨zc,no⟩,zh⟩
  obtain rfl := y.unique Z g
  exact ((diff _).mp td).2 (cap t ((diff _).mp td).1 ty)

end InfinitaryCombinatorics.Jensen.Morass
