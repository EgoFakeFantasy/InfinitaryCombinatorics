import MorassTwoJointTime

/-! # Reflecting a cut through a horizontal map

For an earlier level a, bounds on the joint predecessors of x can
be tested after applying any one map taking x to y. If the least
bound at y occurs on that map, its preimage is the least bound at x.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ joint_bound_image (st : Stage Z F N) (cn : M.mem c N)
    (ab : M.mem a b) (leg : Leg_d F b c n)
    (xy : Rd_entry_d x y n) (uv : Rd_entry_d u v n) :
    JointBound_d F a b x u ↔ JointBound_d F a c y v := by
  have bn := st.down cn leg.1
  obtain ⟨_,_,m,e⟩ := st.reaches bn _ ab _ (st.bounds cn leg xy).1
  obtain ⟨_,last,prod⟩ := st.compose cn m leg
  rw [joint_bound_iff st bn m e, joint_bound_iff st cn last (prod _ _ _ e xy)]
  constructor
  · intro prior t lt z p₀
    obtain ⟨_,h,k⟩ := st.mid cn m leg last prod p₀
    exact (st.strict cn leg k uv).mp (prior _ lt _ h)
  intro prior t lt z h
  obtain ⟨_,k⟩ := st.get cn leg (st.bounds bn m h).2
  exact (st.strict cn leg k uv).mpr (prior _ lt _ (prod _ _ _ h k))

theoremₛ JointCut_d.pull (cut : JointCut_d F a c y v) (st : Stage Z F N)
    (cn : M.mem c N) (ab : M.mem a b) (leg : Leg_d F b c n)
    (xy : Rd_entry_d x y n) (uv : Rd_entry_d u v n) : JointCut_d F a b x u := by
  refine ⟨(st.strict cn leg uv xy).mpr cut.1,
    (joint_bound_image st cn ab leg xy uv).mpr cut.2.1,?_⟩
  intro t tu h
  obtain ⟨_,_,cell,m⟩ := (st.bounds cn leg uv).1
  obtain ⟨_,tw⟩ := st.get cn leg
    ⟨_,_,cell,(st.row (st.down cn leg.1) cell).1.transitive _ m _ tu⟩
  exact cut.2.2 _ ((st.strict cn leg tw uv).mp tu)
    ((joint_bound_image st cn ab leg xy tw).mp h)

theoremₛ JointCut_d.visible_iff (cut : JointCut_d F a c y v) (st : Stage Z F N)
    (cn : M.mem c N) (ab : M.mem a b) (leg : Leg_d F b c n) (xy : Rd_entry_d x y n) :
    JointAt_d F b c v y ↔ ∃ u, JointCut_d F a b x u ∧ Rd_entry_d u v n := by
  refine ⟨fun both => ?_,fun ⟨_,_,uv⟩ => ⟨_,_,_,leg,uv,xy⟩⟩
  obtain ⟨_,uv⟩ := both.read_below st cn cut.1 leg xy
  exact ⟨_,cut.pull st cn ab leg xy uv,uv⟩

theoremₛ JointCut_d.opens (cut : JointCut_d F a b x u) (st : Stage Z F N)
    (bn : M.mem b N) (leg : Leg_d F a b m) (hx : Rd_entry_d t x m) : ArrowGap_d m t :=
  ⟨_,hx,_,cut.1,(joint_bound_iff st bn leg hx).mp cut.2.1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
