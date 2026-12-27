import MorassTwoTwinMotion

/-! # Coherent arrows tracking two labelled points

Pass from one step at a time to an internal table, and recover both
jumps on every selected map. Only the lower of the two tracks is
needed for the row bounds.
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

set_predicate TwinSteps_d / morassTwoTwinSteps_m (P Q R) in M :=
  ⟪∀ i j f x y z w, Map_d(R,i,j,f) →
    rd_entry0_sat_l(i,x,P) → rd_entry0_sat_l(j,y,P) →
    rd_entry0_sat_l(i,z,Q) → rd_entry0_sat_l(j,w,Q) → TwinGap_d(f,x,y,z,w)⟫

structure TwinTrack (Z : M.Models ZF) (V H N J P Q R G a b : M.Domain) : Prop
    extends Transport Z V H J R where
  motion : TwinMotion_d V H N J P Q
  labels : TagPair_d G P Q a b
  guide : OrderGuide_d V J R H G
  steps : TwinSteps_d P Q R

theoremₛ TwinMotion_d.select (h : TwinMotion_d V H N J P Q) (st : Limit Z V H) :
    ∃ R G a b, TwinTrack Z V H N J P Q R G a b := by
  obtain ⟨a,ah⟩ := st.lim.2.1
  obtain ⟨b,bh,ab⟩ := h.1.2.2.1 _ ah
  obtain ⟨G,l⟩ := tag_pair Z h.1.1 h.2.1 a b
  have basis := h.basis st.toStage l ab (h.1.2.1 _ bh)
  obtain ⟨R,tab⟩ := tag_table st.toStage G
  refine ⟨R,G,a,b,basis.transport st tab,h,l,basis.guide tab,?_⟩
  intro i j f x y z w m ix jy iz jw
  have b₀ := (h.1.1.fn.bound_l jy).1
  have jh := h.1.2.1 _ b₀
  obtain ⟨_,t,e⟩ := h.2.2 _ _ _ _ _ _ ix jy iz jw m.1
  obtain rfl := basis.unique st.toStage b₀ ((tab _ jh _ _).mp m)
    (e.tagged st.toStage jh t l h.1.1 h.2.1 ix jy iz jw)
  exact e

theoremₛ TwinTrack.lower (h : TwinTrack Z V H N J P Q R G a b) :
    RisingTrack V H N J P R := by
  have p₀ := h.motion.1.1
  have p₁ := h.motion.2.1
  refine ⟨h.motion.1,?_,?_⟩
  · intro i x ix
    obtain ⟨_,iz⟩ := p₁.get (p₀.fn.bound_l ix).1
    exact (h.motion.points h.toStage ix iz).1
  intro i j f x y m ix jy
  obtain ⟨_,iz⟩ := p₁.get (p₀.fn.bound_l ix).1
  obtain ⟨_,jw⟩ := p₁.get (p₀.fn.bound_l jy).1
  have k := h.steps _ _ _ _ _ _ _ m ix jy iz jw
  exact ⟨k.2.2.1,k.2.2.2.1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
