import MorassCommonSlice

/-! # Agreement of two inverse charts at a shared value

Equality of the two traces below the shared label makes their
restricted collapses identical by Mostowski uniqueness.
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

theoremₛ shared_prefix (Z : M.Models ZF) (o : M.IsOrdinal t)
    (left : Mc_iso_d X V j) (right : Mc_iso_d Y W k)
    (vt : M.TransitiveSet V) (wt : M.TransitiveSet W)
    (sub : ∀ z, M.mem z t → M.mem z X → M.mem z Y)
    (back : ∀ z, M.mem z t → M.mem z Y → M.mem z X)
    (p : Arrow_d u θ F) (q : Arrow_d v θ H) (vo : M.IsOrdinal v)
    (src : ∀ a b, Rd_entry_d a b F → Rd_entry_d b a j)
    (dst : ∀ a b, Rd_entry_d a b H → Rd_entry_d b a k)
    (e : Rd_entry_d x t F) (d : Rd_entry_d y t H) : Together_d F H x y := by
  obtain ⟨S,c⟩ := slice_ex Z X t
  have r : Slice_d Y t S := by
    intro z
    rw [c z]
    exact ⟨fun h => ⟨sub z h.2 h.1,h.2⟩,fun h => ⟨back z h.2 h.1,h.2⟩⟩
  have a := src _ _ e
  have b := dst _ _ d
  obtain ⟨A,f,g⟩ := restrict_iso Z left vt a c
  obtain ⟨B,h,l⟩ := restrict_iso Z right wt b r
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l Z) f h
    (Transitions.transitive_image left vt a o.transitive)
    (Transitions.transitive_image right wt b o.transitive)
  refine ⟨rfl,?_⟩
  intro i ix z m
  have t' := src _ _ m
  have zs := (c z).mpr ⟨(left.function.bound_l t').1,(p.strict m e).mp ix⟩
  have zk := ((l z i).mp ((g z i).mpr ⟨zs,t'⟩)).2
  obtain ⟨w,n⟩ := q.get (vo.transitive _ (q.fn.bound_l d).1 _ ix)
  exact right.injective _ _ _ (dst _ _ n) zk ▸ n

theoremₛ trace_index (iso : Mc_iso_d X V j) (ki : Rd_entry_d κ i j)
    (fix : FixedBy_d j i) :
    ∀ w, M.mem w κ → M.mem w X → M.mem w i := by
  intro w wk wx
  obtain ⟨v,_,e⟩ := iso.function.2.1 w wx
  have vi := (iso.member _ _ _ _ e ki).mp wk
  exact (iso.injective _ _ _ (fix v vi) e) ▸ vi

end InfinitaryCombinatorics.Jensen.Morass
