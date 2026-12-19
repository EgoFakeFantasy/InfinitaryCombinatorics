import MorassTraceLocation

/-! # Closedness of the reflecting heights

A height i contributes the i-hull if it fixes its intersection
with κ, contains κ as a point, and reflects the earlier bounds.
At a limit of such heights every single hull point comes from one
of them. Directedness handles internal finite parameter sets.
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
set_predicate ReflectingHull_d / reflectingHull_m (ω U B W s κ β p i X) in M using I :=
  ⟪Hull_d(U,B,s,i,p,p,X) ∧ κ ∈ X ∧
    (∀ z ∈ κ, z ∈ X → z ∈ i) ∧ ReflectedBounds_d(ω,B,W,s,β,X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReflectingHeight_d / reflectingHeight_m (ω U B W s κ β p i) in M using I :=
  ⟪∃ X, ReflectingHull_d(ω,U,B,W,s,κ,β,p,i,X)⟫

theoremₛ reflecting_limit (src : Basis Z ω U B W s)
    (lim : M.IsLimitOrdinal i)
    (co : ∀ l, M.mem l i → ∃ k, M.mem k i ∧ M.mem l k ∧
      ReflectingHeight_d (pairs Z) ω U B W s κ β p k) :
    ReflectingHeight_d (pairs Z) ω U B W s κ β p i := by
  let I := pairs Z
  obtainₛ P, pow := ⟪𝒫(U)⟫
  obtainₛ A, read := ⟪Y ∈ P |
    ∃ k ∈ i, ReflectingHull_d(ω,U,B,W,s,κ,β,p,k,Y)⟫ using I
  have place l (li : M.mem l i) : ∃ k, M.mem k i ∧ M.mem l k ∧
      ∃ Y, M.mem Y A ∧ ReflectingHull_d I ω U B W s κ β p k Y := by
    obtain ⟨k,ki,lk,Y,q⟩ := co _ li
    exact ⟨k,ki,lk,Y,(read Y).mpr ⟨(pow Y).mpr q.1.1,k,ki,q⟩,q⟩
  obtain ⟨l,li⟩ := lim.2.1
  obtain ⟨_,_,_,Y,ya,r⟩ := place _ li
  have pu := sub_comp r.1.2.1.2.1 r.1.1
  have iu : M.MemberSubset i U := by
    intro a ai
    obtain ⟨_,_,ab,_,_,j⟩ := place _ ai
    exact j.1.1 _ (j.1.2.1.1 _ ab)
  obtain ⟨X,h⟩ := src.hull iu pu pu
  have sub (T) (m : M.mem T A) : M.MemberSubset T X := by
    obtain ⟨_,j,ji,g⟩ := (read _).mp m
    exact g.1.seed_mono h (lim.1.transitive _ ji)
  have cov : Fine.Covered_d A X := by
    intro x xm
    obtain ⟨a,ai,_,f,xe⟩ := src.initial_point lim h xm
    obtain ⟨b,bi,ab,T,ta,t₀⟩ := place _ ai
    exact ⟨T,ta,f.seed_mono t₀.1 ((lim.1.mem bi).transitive _ ab) _ xe⟩
  have dir : Directed_d A := by
    refine ⟨⟨Y,ya⟩,?_⟩
    intro T ta L la
    obtain ⟨_,a,ai,g⟩ := (read _).mp ta
    obtain ⟨_,b,bi,f⟩ := (read _).mp la
    rcases lim.1.compare_eq_l Z.1 ai bi with rfl|ab|ba
    · exact ⟨L,la,g.1.seed_mono f.1 (sub_id _),sub_id _⟩
    · exact ⟨L,la,g.1.seed_mono f.1 ((lim.1.mem bi).transitive _ ab),sub_id _⟩
    exact ⟨T,ta,sub_id _,f.1.seed_mono g.1 ((lim.1.mem ai).transitive _ ba)⟩
  refine ⟨X,h,sub _ ya _ r.2.1,?_,ReflectedBounds_d.directed Z src.hw dir cov sub ?_⟩
  · intro z zk zx
    obtain ⟨T,m,zt⟩ := cov _ zx
    obtain ⟨_,j,ji,g⟩ := (read _).mp m
    exact lim.1.transitive _ ji _ (g.2.2.1 _ zk zt)
  intro T m
  obtain ⟨_,_,_,g⟩ := (read _).mp m
  exact g.2.2.2

end InfinitaryCombinatorics.Jensen.Morass
