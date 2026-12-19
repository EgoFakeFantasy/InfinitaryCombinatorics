import MorassLowerFamily

/-! # Reflection of limits of small layers

For each earlier ordinal, require that requests for a higher small
layer have visible answers and that a bounded family has a visible
upper bound. This makes the set of limit labels exact in both
directions, including at a limit of increasing hulls.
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
set_predicate AboveLayer_d / aboveLayer_m (ω κ α b) in M using I :=
  ⟪∃ η ∈ α, b ∈ η ∧ SmallLayer_d(ω,κ,η)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LayerBounds_d / layerBounds_m (ω κ α X) in M using I :=
  ⟪(∀ b ∈ α, b ∈ X → AboveLayer_d(ω,κ,α,b) →
    ∃ η ∈ α, η ∈ X ∧ b ∈ η ∧ SmallLayer_d(ω,κ,η)) ∧
    (¬ SmallLimit_d(ω,κ,α) → ∃ b ∈ α, b ∈ X ∧ ¬ AboveLayer_d(ω,κ,α,b))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Horizon_d / horizonMorass_m (ω κ β X) in M using I :=
  ⟪SmallTrace_d(ω,κ,β,X) ∧ ∀ α ∈ β, α ∈ X → κ ∈ α → LayerBounds_d(ω,κ,α,X)⟫

theoremₛ LayerBounds_d.trace (b : LayerBounds_d (pairs Z) ω κ α X) :
    SmallLimit_d (pairs Z) ω κ α ↔ SmallTrace_d (pairs Z) ω κ α X := by
  constructor
  · exact fun h z za zx => b.1 _ za zx (h.2.2 z za)
  intro h
  apply Classical.byContradiction
  intro no
  obtain ⟨t,ta,tx,bound⟩ := b.2 no
  obtain ⟨η,ea,_,te,a⟩ := h _ ta tx
  exact bound ⟨η,ea,te,a⟩

namespace SpanChart
variable (win : SpanChart Z ω T A κ β U L X P S j i δ)
include win

theoremₛ small (trace : SmallTrace_d (pairs Z) ω κ β X)
    (hb : M.mem η β) (e : Rd_entry_d η ξ j) :
    SmallLayer_d (pairs Z) ω κ η ↔ SmallLayer_d (pairs Z) ω i ξ := by
  have c := win.chart
  obtain ⟨_,l⟩ := win.layer
  obtain ⟨γ,_,gx,hg,b⟩ := trace _ hb (c.src e)
  obtain ⟨_,_,_,ctx⟩ := visible_layer c.hw l win.floor c.sub gx
    (b.2.1.1.transitive _ b.1 _ win.wk) b.2.1
  have aux := fun (kh : M.mem κ η) => ctx.small_iff l c win.wk kh hg win.ki e
  exact ⟨fun h => (aux h.1).mp h,fun h => (aux ((c.mem win.ki e).mpr h.1)).mpr h⟩

theoremₛ label (hz : Horizon_d (pairs Z) ω κ β X)
    (ab : M.mem α β) (e : Rd_entry_d α γ j) :
    SmallLimit_d (pairs Z) ω κ α ↔ SmallLimit_d (pairs Z) ω i γ := by
  have c := win.chart
  obtain ⟨_,l⟩ := win.layer
  have tr := member_trace c.iso c.vt e
  have o := win.bo.mem ab
  constructor
  · intro h
    exact ((hz.2 α ab (c.src e) h.1).trace.mp h).project c.hw l win.floor c
      win.wk h.1 win.ki ((c.ord e).mp o) tr
  intro h
  exact (hz.2 α ab (c.src e) ((c.mem win.ki e).mpr h.1)).trace.mpr
    (h.pull c.hw l win.floor c win.wk win.ki o tr)

theoremₛ higher (hz : Horizon_d (pairs Z) ω κ β X)
    (ab : M.mem α β) (ka : M.mem κ α) (e : Rd_entry_d α γ j)
    (ba : M.mem b α) (f : Rd_entry_d b d j) :
    AboveLayer_d (pairs Z) ω κ α b ↔ AboveLayer_d (pairs Z) ω i γ d := by
  have c := win.chart
  constructor
  · intro h
    obtain ⟨η,ha,hx,bh,sm⟩ := (hz.2 _ ab (c.src e) ka).1 _ ba (c.src f) h
    obtain ⟨ξ,g⟩ := c.map hx
    exact ⟨ξ,(c.mem g e).mp ha,(c.mem f g).mp bh,
      (win.small hz.1 (win.bo.transitive _ ab _ ha) g).mp sm⟩
  rintro ⟨ξ,xg,dx,sm⟩
  obtain ⟨η,ha,g⟩ := c.pre e xg
  exact ⟨η,ha,(c.mem f g).mpr dx,
    (win.small hz.1 (win.bo.transitive _ ab _ ha) g).mpr sm⟩

end SpanChart

end InfinitaryCombinatorics.Jensen.Morass
