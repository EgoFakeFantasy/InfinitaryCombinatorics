import MorassTwoTagPair

/-! # From separately witnessed pairs to a labelled system

No graph of chosen arrows is part of the motion. The two labels belong
to the old height and work simultaneously at every pair of indices.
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

set_predicate TwinMotion_d / morassTwoTwinMotion_m (V H N J P Q) in M :=
  ⟪Climb_d(H,N,J,P) ∧ Arrow_d(J,N,Q) ∧ ∀ i j x y z w,
    rd_entry0_sat_l(i,x,P) → rd_entry0_sat_l(j,y,P) →
    rd_entry0_sat_l(i,z,Q) → rd_entry0_sat_l(j,w,Q) → i ∈ j →
      ∃ f, Map_d(V,i,j,f) ∧ TwinGap_d(f,x,y,z,w)⟫

namespace TwinMotion_d
variable (motion : TwinMotion_d V H N J P Q)
include motion

theoremₛ points (st : Stage Z V H) (ix : Rd_entry_d i x P) (iz : Rd_entry_d i z Q) :
    Pt_d V i x ∧ Pt_d V i z ∧ M.mem x z := by
  obtain ⟨_,c,ij⟩ := motion.1.2.2.1 _ (motion.1.2.1 _ (motion.1.1.fn.bound_l ix).1)
  obtain ⟨_,jy⟩ := motion.1.1.get c
  obtain ⟨_,jw⟩ := motion.2.1.get c
  obtain ⟨_,m,t⟩ := motion.2.2 _ _ _ _ _ _ ix jy iz jw ij
  have jh := motion.1.2.1 _ c
  exact ⟨(st.bounds jh m t.2.2.2.1).1,(st.bounds jh m t.2.2.2.2.1).1,t.1⟩

theoremₛ basis (st : Stage Z V H) (labels : TagPair_d G P Q a b)
    (ab : M.mem a b) (bh : M.mem b H) : TagBasis_d V H J H G := by
  refine ⟨st.ord,motion.1.2.1,motion.1.2.2.1,?_,?_,?_⟩
  · intro i c l u e
    rcases (labels _ _ _).mp e with ⟨rfl,ix⟩|⟨rfl,iz⟩
    · obtain ⟨_,iz⟩ := motion.2.1.get c
      exact ⟨st.down bh ab,(motion.points st ix iz).1⟩
    obtain ⟨_,ix⟩ := motion.1.1.get c
    exact ⟨bh,(motion.points st ix iz).2.1⟩
  · intro i _ l u t v d e
    have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
    rcases (labels _ _ _).mp d with ⟨rfl,p⟩|⟨rfl,p⟩ <;>
      rcases (labels _ _ _).mp e with ⟨rfl,q⟩|⟨rfl,q⟩
    · obtain rfl := motion.1.1.eq p q
      exact iff_of_false (ir _) (ir _)
    · exact iff_of_true ab (motion.points st p q).2.2
    · have uv := (motion.points st q p).2.2
      obtain ⟨_,_,c,m⟩ := (motion.points st q p).2.1
      have ou := ((st.row (motion.1.2.1 _ (motion.2.1.fn.bound_l p).1) c).1.mem m)
      exact iff_of_false (fun h => ir _ ((st.ord.mem bh).transitive _ ab _ h))
        (fun h => ir _ (ou.transitive _ uv _ h))
    obtain rfl := motion.2.1.eq p q
    exact iff_of_false (ir _) (ir _)
  intro i c j d ij
  obtain ⟨_,ix⟩ := motion.1.1.get c
  obtain ⟨_,iz⟩ := motion.2.1.get c
  obtain ⟨_,jy⟩ := motion.1.1.get d
  obtain ⟨_,jw⟩ := motion.2.1.get d
  obtain ⟨_,m,g⟩ := motion.2.2 _ _ _ _ _ _ ix jy iz jw ij
  exact ⟨_,g.tagged st (motion.1.2.1 _ d) m labels motion.1.1 motion.2.1 ix jy iz jw⟩

end TwinMotion_d

end InfinitaryCombinatorics.Jensen.MorassTwo
