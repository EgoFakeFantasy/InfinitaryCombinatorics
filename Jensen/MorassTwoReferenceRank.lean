import MorassTwoRankOrder
import MorassExistence

/-! # Ordinary top points as reference ranks

All paths strictly below an ancestor path come from earlier points
of the same top row. Back and forth on that initial interval identifies
the actual rank in the full path order, including paths that did not
occur among the chosen top points.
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

set_predicate AncestorRank_d / morassTwoAncestorRank_m (D θ μ T x y) in M :=
  ⟪x ∈ μ ∧ ∃ p, Ancestors_d(D,θ,x,p) ∧ rd_entry0_sat_l(p,y,T)⟫

theoremₛ Ancestors_d.position (ap : Ancestors_d D θ β p) (base : Base Z ω θ)
    (st : Stage Z D H) (th : M.mem θ H) (c : Cell_d D θ μ A) (m : M.mem β μ) :
    Position_d D θ p β := by
  obtain ⟨P,T,w,b⟩ := path_book base (proper_stage st th).diag ap.1
  have l := b.listing Z
  obtain ⟨γ,t⟩ := l.get ap.1
  have o := (st.row th c).1
  obtainₛ X, read := ⟪x ∈ μ | ∃ y, AncestorRank_d(D,θ,μ,T,x,y) ∧ ¬ Same_d(x,y)⟫
  have eq : β = γ := by
    refine same_position Z o (AncestorRank_d D θ μ T) read ?_ ?_ m ⟨m,p,ap,t⟩
    · rintro x y r ⟨xm,q,aq,u⟩ rx
      have rm := o.transitive _ xm _ rx
      obtain ⟨a,ha⟩ := Ancestors_d.make st th (show Pt_d D θ r from ⟨_,_,c,rm⟩)
      obtain ⟨s,v⟩ := l.get ha.1
      exact ⟨s,(l.lt v u).mp (ha.below aq st th base.lim rx),rm,a,ha,v⟩
    rintro x y s ⟨xm,q,aq,u⟩ sy
    obtain ⟨a,v⟩ := l.from_rank (b.2.1.transitive _ (l.mem u) _ sy)
    obtain ⟨_,_,_,ray⟩ := (l.lt v u).mpr sy
    obtain ⟨r,rx,ha,_⟩ := aq.prefix_image st th base.lim (l.col v) ray
    exact ⟨r,rx,o.transitive _ xm _ rx,a,ha,v⟩
  exact ⟨P,T,w,b,eq.symm ▸ t⟩

theoremₛ reference_levels (s : Simplified_d (pairs Z) θ μ D) (ot : M.IsOrdinal θ) :
    Diagram_d D θ ∧ NarrowLevels_d D θ θ := by
  obtain ⟨⟨H,h,d⟩,w,_⟩ := s
  have st : Stage Z D H := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) ot h,d⟩
  exact ⟨(proper_stage st h.predecessor_mem).diag,fun _ it _ _ c => (w _ it _ _ c).1⟩

theoremₛ reference_rank (s : Simplified_d (pairs Z) θ μ D)
    (base : Base Z ω θ) (m : M.mem β μ) :
    ∃ p, Ancestors_d D θ β p ∧ Position_d D θ p β := by
  obtain ⟨⟨H,h,d⟩,_,A,c⟩ := s
  have st : Stage Z D H := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) base.ord h,d⟩
  obtain ⟨p,a⟩ := Ancestors_d.make st h.predecessor_mem (show Pt_d D θ β from ⟨_,_,c,m⟩)
  exact ⟨p,a,a.position base st h.predecessor_mem c m⟩

theoremₛ reference_in_L (h : M.Models ZFL) (base : Base (lZF h) ω θ)
    (hu : M.IsHartogsNumber (pairs (lZF h)) μ θ) :
    ∃ G, Simplified_d (pairs (lZF h)) θ μ G :=
  (InfinitaryCombinatorics.Jensen.Morass.statement_iff (lZF h)).mp (InfinitaryCombinatorics.Jensen.Morass.statement_models h) _ _ _ base.hw
    ⟨base.reg.isCardinal,base.wk⟩ base.reg hu

end InfinitaryCombinatorics.Jensen.MorassTwo
