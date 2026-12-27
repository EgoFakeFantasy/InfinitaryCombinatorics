import MorassTwoSingleTransport

/-! # One permanent label on a moving coordinate

Read the unique allowed gap directly from its prescribed graph.
The guide uses one label from the height and needs no choice of witnesses.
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

theoremₛ SingleMotion_d.step (h : SingleMotion_d V H N J P)
    (tab : MotionTable_d V H P R) (m : Map_d R i j f)
    (ix : Rd_entry_d i x P) (jy : Rd_entry_d j y P) : SingleGap_d f x y :=
  ((tab _ (h.1.2.1 _ (h.1.1.fn.bound_l jy).1) _ _).mp m).read h.1.1 ix jy

theoremₛ tagged_graph (h : Arrow_d J N P) (Z : M.Models ZF) (e : M.Domain) :
    ∃ G, ∀ i z x, Cell_d G i z x ↔ z = e ∧ Rd_entry_d i x P := by
  let I := pairs Z
  obtainₛ X, _range, G, fn, graph := ⟪i ∈ J ↦ t |
    ∃ x, rd_entry0_sat_l(i,x,P) ∧ kpair_sat_l(t,e,x)⟫ using I
  case total =>
    intro i ij
    obtain ⟨x,ix⟩ := h.get ij
    obtain ⟨t,k⟩ := I.total e x
    exact ⟨t,x,ix,k⟩
  case unique =>
    rintro _ _ _ _ ⟨_,p,a⟩ ⟨_,q,b⟩
    obtain rfl := h.eq p q
    exact kpair_unique_l M Z.1 a b
  refine ⟨G,?_⟩
  intro i z x
  constructor
  · rintro ⟨t,u,v⟩
    obtain ⟨_,_,ix,k⟩ := (graph _ _).mp u
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M v k
    exact ⟨rfl,ix⟩
  rintro ⟨rfl,ix⟩
  obtain ⟨t,k⟩ := I.total z x
  exact ⟨t,(graph _ _).mpr ⟨(h.fn.bound_l ix).1,x,ix,k⟩,k⟩

theoremₛ SingleMotion_d.guide (h : SingleMotion_d V H N J P)
    (st : Limit Z V H) (tab : MotionTable_d V H P R) :
    ∃ G, OrderGuide_d V J R H G := by
  obtain ⟨e,eh⟩ := st.lim.2.1
  obtain ⟨G,cell⟩ := tagged_graph h.1.1 Z e
  refine ⟨G,st.ord,?_,?_,?_,?_⟩
  · intro i _ z x c
    obtain ⟨rfl,ix⟩ := (cell _ _ _).mp c
    exact ⟨eh,h.2.1 _ _ ix⟩
  · intro i _ z x l y c d
    obtain ⟨rfl,ix⟩ := (cell _ _ _).mp c
    obtain ⟨rfl,iy⟩ := (cell _ _ _).mp d
    obtain rfl := h.1.1.eq ix iy
    exact iff_of_false (KP.mem_irrefl_d (ZF.modelsKP Z) _) (KP.mem_irrefl_d (ZF.modelsKP Z) _)
  · intro i a j b f m z x y c xy
    obtain ⟨rfl,ix⟩ := (cell _ _ _).mp c
    obtain ⟨_,jy⟩ := h.1.1.get b
    obtain rfl := st.value (h.1.2.1 _ b) ((h.transport st tab).leg a b m) xy (h.step tab m ix jy).2.1
    exact (cell _ _ _).mpr ⟨rfl,jy⟩
  intro i a j b f m x gap
  obtain ⟨_,ix⟩ := h.1.1.get a
  obtain ⟨_,jy⟩ := h.1.1.get b
  obtain rfl := (h.step tab m ix jy).2.2 _ gap
  exact ⟨e,(cell _ _ _).mpr ⟨rfl,ix⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
