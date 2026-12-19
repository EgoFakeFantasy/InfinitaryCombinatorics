import MorassReverseTable

/-! # Comparing hulls at a common label

Read a single injection in the intersection of the two hulls.
There is no global choice of injections. Reversing the graph inside
the first hull brings the image of a smaller label below the index.
The second hull then recovers the label.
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

theoremₛ same_trace_below (Z : M.Models ZF) (tr : M.TransitiveSet U)
    (read : Reads U E) (table : InjectionTable_d (pairs Z) κ θ J)
    (rev : ReverseTable_d (pairs Z) κ θ D)
    (xu : M.MemberSubset X U) (yu : M.MemberSubset Y U)
    (c : Shut_d E X) (d : Shut_d E Y)
    (jx : M.mem J X) (jy : M.mem J Y) (dx : M.mem D X)
    (tt : M.mem t θ) (tx : M.mem t X) (ty : M.mem t Y)
    (low : ∀ w, M.mem w κ → M.mem w X → M.mem w i)
    (high : M.MemberSubset i Y) : ∀ z, M.mem z t → M.mem z X → M.mem z Y := by
  obtainₛ S, cut := ⟪w ∈ X | w ∈ Y⟫
  have su : M.MemberSubset S U := fun w m => xu _ ((cut w).mp m).1
  have cl := c.inter d cut
  obtain ⟨_,a⟩ := (table t tt).1
  obtain ⟨f,fs,e⟩ := read S su cl J t ((cut _).mpr ⟨jx,jy⟩)
    ((cut _).mpr ⟨tx,ty⟩) ⟨_,(rd_entry_transitive_l tr (xu _ jx) a).1,a⟩
  have inj := (table t tt).2 _ e
  obtain ⟨fx,fy⟩ := (cut _).mp fs
  obtain ⟨_,b⟩ := (rev t tt f inj).1
  obtain ⟨g,gx,r⟩ := read X xu c D f dx fx
    ⟨_,(rd_entry_transitive_l tr (xu _ dx) b).1,b⟩
  have flip := (rev t tt f inj).2 _ r
  intro z zt zx
  obtain ⟨w,wk,p⟩ := inj.1.2.2 _ zt
  obtain ⟨w',wx,p'⟩ := read X xu c g z gx zx
    ⟨w,(rd_entry_transitive_l tr (xu _ fx) (show Rd_entry_d z w f from p)).2,(flip _ _).mp p⟩
  obtain rfl := Transitions.value_unique (fn0_of_function_l (ZF.modelsKP Z) inj.1)
    (show Rd_entry_d z w f from p) ((flip _ _).mpr p')
  obtain ⟨z',zy,q⟩ := read Y yu d f w fy (high _ (low _ wk wx))
    ⟨z,xu _ zx,p⟩
  exact inj.2 _ _ _ q p ▸ zy

end InfinitaryCombinatorics.Jensen.Morass
