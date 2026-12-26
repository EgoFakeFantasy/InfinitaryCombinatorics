import StrongGuessRows
import StrongGuessTrim

/-! # Trimming simultaneously on the whole internal graph -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


structure TrimGraph (S F H G : M.Domain) : Prop extends Table S G where
  read : ∀ {z C A D}, Rd_entry_d z C F → Rd_entry_d z A H →
    Rd_entry_d z D G → Trim_d z C A D

theoremₛ trim_graph (rows : Rows Z κ θ S F) (marks : Marks S F H) :
    ∃ G, TrimGraph S F H G ∧ Rows Z κ θ S G := by
  let I := pairs Z
  obtainₛ P, power := ⟪𝒫(θ)⟫
  obtainₛ (point) G, fn, read := ⟪z ∈ S ↦ D ∈ P |
    ∃ C A, rd_entry0_sat_l(z,C,F) ∧ rd_entry0_sat_l(z,A,H) ∧ Trim_d(z,C,A,D)⟫ using I
  case value =>
    intro z zs
    obtain ⟨C,f⟩ := rows.get z zs
    obtain ⟨A,g⟩ := marks.get z zs
    obtain ⟨D,h⟩ := trim_exists Z z C A
    have b : M.MemberSubset D θ :=
      fun _ m => rows.height.transitive _ (rows.bound f) _ ((rows.club f).1.1 _ (h.sub _ m))
    refine ⟨D,(power D).mpr b,⟨C,A,f,g,h⟩,?_⟩
    rintro E ⟨C',A',u,v,k⟩
    obtain rfl := rows.unique f u
    obtain rfl := marks.unique g v
    exact Z.1.eq_of_same_members _ _ fun x => (h x).trans (k x).symm
  have r : TrimGraph S F H G := by
    refine ⟨table_of_function Z fn,?_⟩
    intro z C A D f g e
    obtain ⟨B,U,u,v,k⟩ := ((read z D).mp e).2
    obtain rfl := rows.unique f u
    obtain rfl := marks.unique g v
    exact k
  refine ⟨G,r,⟨r.toTable,rows.height,rows.index,rows.limits,fn.1,?_,?_,?_⟩⟩
  · intro z D e
    obtain ⟨_,_,f,g,h⟩ := ((read z D).mp e).2
    exact h.club Z (rows.lim f) (rows.club f) (marks.sub f g)
  · intro z D e
    obtain ⟨_,_,f,_,h⟩ := ((read z D).mp e).2
    exact short_subset Z (rows.short f) h.sub
  intro z D y E u m a v
  obtain ⟨_,_,f,g,h⟩ := ((read z D).mp u).2
  obtain ⟨_,_,k,b,t⟩ := ((read y E).mp v).2
  have old := acc_mono h.sub a
  exact h.trace Z (rows.ord k) a (rows.trace f m old k) (marks.trace f m old g b) t

theoremₛ TrimGraph.stable (r : TrimGraph S F H G) (rows : Rows Z κ θ S F)
    (marks : Marks S F H) (p : Stable S F R) : Stable S G R := by
  refine ⟨p.toTable,?_⟩
  intro z D y u v e m a h k
  obtain ⟨_,f⟩ := rows.get _ (r.key e)
  obtain ⟨_,g⟩ := marks.get _ (r.key e)
  exact p.same f m (acc_mono (r.read f g e).sub a) h k

end InfinitaryCombinatorics.Jensen.StrongGuessing
