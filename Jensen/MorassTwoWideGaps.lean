import MorassTwoGapRoom

/-! # Restricting a wide arrow creates large intervals

Compose a fixed inclusion with the wider arrow. The unused
tail fits in every gap of the restriction by following an
alternative on the entire wider source.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

theoremₛ widen_gaps (st : Stage Z D N) (bn : M.mem b N) (ij : M.mem i j)
    (ci : Cell_d D i u A) (cj : Cell_d D j v B) (cb : Cell_d D b w C)
    (leg : Map_d D j b f) (tail : TailSpace_d u α v r) (gaps : ExactCuts_d X f)
    (sub : M.MemberSubset X u) :
    ∃ m, Map_d D i b m ∧ ExactCuts_d X m ∧ Roomy_d u w α m := by
  have jn := st.down bn leg.1
  have in' := st.down jn ij
  have ou := (st.row in' ci).1
  have ov := (st.row jn cj).1
  have uv := st.point jn cj (width_point st jn ij ci)
  obtain ⟨_,inc,fix⟩ := st.fixed_map (Initial.inclusions st) jn ij ci
  obtain ⟨m,mm,k⟩ := st.compose bn inc leg
  have ma := st.arrow bn ci cb mm
  have fa := st.arrow bn cj cb leg
  have eq : ∀ a y, M.mem a u → Rd_entry_d a y f → Rd_entry_d a y m :=
    fun _ _ e d => k _ _ _ (fix _ e) d
  have back {a y} (e : Rd_entry_d a y m) : Rd_entry_d a y f := by
    have au := (ma.fn.bound_l e).1
    obtain ⟨_,d⟩ := fa.get (ov.transitive _ uv _ au)
    obtain rfl := ma.eq e (eq _ _ au d)
    exact d
  have exact' : ExactCuts_d X m := by
    intro x
    by_cases xu : M.mem x u
    · exact (prefix_gap ou (ov.transitive _ uv) xu ma fa eq).trans (gaps x)
    exact ⟨fun ⟨_,e,_⟩ => (xu (ma.fn.bound_l e).1).elim,fun e => (xu (sub _ e)).elim⟩
  have lt {z d a} (e : Rd_entry_d z d r) (au : M.mem a u) : M.mem a d :=
    (tail.2 _ _ e).below (ov.mem (tail.1.fn.bound_l e).2) au
  refine ⟨m,mm,exact',ma,?_⟩
  rintro x (rfl|gap)
  · apply copy_in_room Z tail.1 fa
    intro z d y zd dy
    refine ⟨fun _ l _ e => (fa.strict (back e) dy).mp (lt zd l),?_⟩
    exact fun _ e => (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ma.fn.bound_l e).1).elim
  have xu := sub _ ((exact' x).mp gap)
  obtain ⟨g,h,t,e,keep,small⟩ := (alternate_iff st bn leg).mp ((gaps x).mpr ((exact' x).mp gap))
  have ga := st.arrow bn cj cb h
  apply copy_in_room Z tail.1 ga
  intro z d y zd dy
  exact ⟨fun a l _ p => (ga.strict (keep _ l _ (back p)) dy).mp
    (lt zd (ou.transitive _ xu _ l)),fun _ p => fa.eq e (back p) ▸ small _ _ dy⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
