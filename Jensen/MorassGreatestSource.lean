import MorassClosedLocation

/-! # Last reflecting height below a bound

Separate the downward closure of a nonempty bounded set of
heights. If the set has no greatest member, this gives a nonzero
limit and the cofinality lemma puts the limit itself in the set.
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

theoremₛ closed_max (Z : M.Models ZF) (o : M.IsOrdinal κ)
    (sub : M.MemberSubset A κ) (hit : ∃ i, M.mem i A)
    (bk : M.mem b κ) (bound : ∀ x, M.mem x A → x = b ∨ M.mem x b)
    (closed : ∀ d, M.mem d κ → M.IsLimitOrdinal d →
      (∀ x, M.mem x d → ∃ i, M.mem i d ∧ M.mem x i ∧ M.mem i A) → M.mem d A) :
    ∃ d, M.mem d A ∧ ∀ i, M.mem i A → i = d ∨ M.mem i d := by
  obtainₛ d, read := ⟪⋃A⟫
  have tr : M.TransitiveSet d := by
    intro x xd y yx
    obtain ⟨i,m,l⟩ := (read _).mp xd
    exact (read _).mpr ⟨i,m,(o.mem (sub _ m)).transitive _ l _ yx⟩
  have db : M.MemberSubset d b := by
    intro x xd
    obtain ⟨i,m,l⟩ := (read _).mp xd
    exact or_sub (o.mem bk) (bound _ m) _ l
  have ord := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr
    (fun x xd => (o.mem bk).mem (db _ xd))
  have dk := sub_lt Z ord db bk o
  have upper (i) (m : M.mem i A) : i = d ∨ M.mem i d := by
    rcases o.compare_eq_l Z.1 (sub _ m) dk with f|l|l
    · exact .inl f
    · exact .inr l
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) d ((read _).mpr ⟨i,m,l⟩)).elim
  refine ⟨d,?_,upper⟩
  apply Classical.byContradiction
  intro no
  have lt i (m : M.mem i A) := (upper i m).resolve_left (fun e => no (e ▸ m))
  have co x (xd : M.mem x d) : ∃ i, M.mem i d ∧ M.mem x i ∧ M.mem i A := by
    obtain ⟨i,m,l⟩ := (read _).mp xd
    exact ⟨i,lt _ m,l,m⟩
  obtain ⟨i,m⟩ := hit
  exact no (closed d dk ⟨ord,⟨i,lt i m⟩,fun x xd =>
    (co _ xd).imp fun _ t => ⟨t.1,t.2.1⟩⟩ co)

theoremₛ greatest_reflecting_height (src : Basis Z ω U B W s) (o : M.IsOrdinal κ)
    (bk : M.mem b κ) (ik : M.mem i κ) (le : i = b ∨ M.mem i b)
    (lim : M.IsLimitOrdinal i)
    (hit : ReflectingHeight_d (pairs Z) ω U B W s κ β p i) :
    ∃ d, M.mem d κ ∧ (d = b ∨ M.mem d b) ∧ M.IsLimitOrdinal d ∧
      ReflectingHeight_d (pairs Z) ω U B W s κ β p d ∧
      ∀ l, M.mem l κ → (l = b ∨ M.mem l b) → M.IsLimitOrdinal l →
        ReflectingHeight_d (pairs Z) ω U B W s κ β p l → l = d ∨ M.mem l d := by
  let I := pairs Z
  obtainₛ A, read := ⟪x ∈ κ | (Same_d(x,b) ∨ x ∈ b) ∧ Formula.satisfies_isLimitOrdinal_iff(x) ∧
    ReflectingHeight_d(ω,U,B,W,s,κ,β,p,x)⟫ using I
  have sub : M.MemberSubset A κ := fun x m => ((read _).mp m).1
  have bound x (m : M.mem x A) := ((read _).mp m).2.1
  have closed d (dk : M.mem d κ) (dl : M.IsLimitOrdinal d)
      (co : ∀ x, M.mem x d → ∃ j, M.mem j d ∧ M.mem x j ∧ M.mem j A) : M.mem d A := by
    refine (read _).mpr ⟨dk,?_,dl,reflecting_limit src dl ?_⟩
    · rcases o.compare_eq_l Z.1 dk bk with e|db|bd
      · exact .inl e
      · exact .inr db
      obtain ⟨j,_,bj,m⟩ := co _ bd
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) b (or_sub (o.mem bk) (bound _ m) _ bj)).elim
    intro x xd
    obtain ⟨j,jd,xj,m⟩ := co _ xd
    exact ⟨j,jd,xj,((read _).mp m).2.2.2⟩
  obtain ⟨d,m,last⟩ := closed_max Z o sub ⟨i,(read _).mpr ⟨ik,le,lim,hit⟩⟩ bk bound closed
  obtain ⟨dk,l,h,k⟩ := (read _).mp m
  exact ⟨d,dk,l,h,k,fun x xk r c e => last x ((read _).mpr ⟨xk,r,c,e⟩)⟩

end InfinitaryCombinatorics.Jensen.Morass
