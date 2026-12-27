import MorassTwoTwinTrack

/-! # The two terminal images

The first image is forced to be the old height N. The later image is
read using the common label, so it cannot depend on which of the
cofinally many marked legs is used. Both jumps persist at the limit.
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

namespace TwinTrack
variable (track : TwinTrack Z V H N J P Q R G a b) (out : CompletedTransport Z V H J R F L K)
include track out

theoremₛ higher (n : M.IsOrdinal N) :
    ∃ ξ, M.mem N ξ ∧ Pt_d F H ξ ∧
      ∀ i f z, Rd_entry_d i f K → Rd_entry_d i z Q → Rd_entry_d z ξ f := by
  have st := out.front
  have hl := out.tj
  have image {i f z} (d : Rd_entry_d i f K) (iz : Rd_entry_d i z Q) :
      ∃ t, Rd_entry_d z t f ∧ MarkImage_d G K b t := by
    obtain ⟨_,ix⟩ := track.motion.1.1.get (out.marked d)
    obtain ⟨_,_,c,m⟩ := (track.motion.points track.toStage ix iz).2.1
    obtain ⟨_,e⟩ := st.get hl (out.last d)
      ⟨_,_,(out.keep _ (track.sub _ (out.marked d)) _ _).mpr c,m⟩
    exact ⟨_,e,i,f,z,d,(track.labels _ _ _).mpr (.inr ⟨rfl,iz⟩),e⟩
  obtain ⟨_,v⟩ := track.lim.2.1
  obtain ⟨_,c,_⟩ := track.cofinal _ v
  obtain ⟨_,r⟩ := out.arrows.1 _ c
  obtain ⟨_,ix⟩ := track.motion.1.1.get c
  obtain ⟨_,iz⟩ := track.motion.2.1.get c
  obtain ⟨ξ,e,p⟩ := image r iz
  have nx := track.lower.terminal out n r ix
  have xz := (track.motion.points track.toStage ix iz).2.2
  refine ⟨ξ,(st.strict hl (out.last r) nx e).mp xz,(st.bounds hl (out.last r) e).2,?_⟩
  intro j f w d jw
  obtain ⟨_,q,t⟩ := image d jw
  exact out.image_unique track.guide t p ▸ q

theoremₛ terminal (n : M.IsOrdinal N) (d : Rd_entry_d i f K)
    (ix : Rd_entry_d i x P) (iz : Rd_entry_d i z Q) (zξ : Rd_entry_d z ξ f) :
    TwinGap_d f x N z ξ := by
  have xz := (track.motion.points track.toStage ix iz).2.2
  have xN := track.lower.terminal out n d ix
  refine ⟨xz,(out.front.strict out.tj (out.last d) xN zξ).mp xz,
    track.lower.below out d ix,xN,zξ,?_⟩
  intro t
  have at_step {j g} (c : M.mem j J) (m : Map_d R i j g) :
      ArrowGap_d g t ↔ Same_d t x ∨ Same_d t z := by
    obtain ⟨_,jy⟩ := track.motion.1.1.get c
    obtain ⟨_,jw⟩ := track.motion.2.1.get c
    exact (track.steps _ _ _ _ _ _ _ m ix jy iz jw).2.2.2.2.2 _
  refine (out.gap_iff d).trans ⟨?_,?_⟩
  · rintro ⟨_,c,_,m,r⟩
    exact (at_step c m).mp r
  intro eq
  obtain ⟨_,c,ij⟩ := track.cofinal _ (out.last d).1
  obtain ⟨_,m⟩ := track.pick (out.marked d) c ij
  exact ⟨_,c,_,m,(at_step c m).mpr eq⟩

end TwinTrack

end InfinitaryCombinatorics.Jensen.MorassTwo
