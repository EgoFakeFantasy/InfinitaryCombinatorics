import MorassCollapseBound
import MorassOrdinalFamily

/-! # Selecting charts with a collapse witness

Keep the complete graph and its original row. The carried parameter
is a triple giving the layer, the obstruction table and the label
injections in that order.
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

set_predicate ChartSelection_d / chartSelection_m (κ U B E P μ R Q) in M :=
  ⟪∀ i F, rd_entry0_sat_l(i,F,Q) ↔ rd_entry0_sat_l(i,F,R) ∧
    μ ∈ i ∧ ∃ p, P ∈ p ∧ OnHull_d(κ,U,B,E,i,F,p)⟫

theoremₛ select_charts (Z : M.Models ZF) (κ U B E P μ R : M.Domain) :
    ∃ Q, ChartSelection_d κ U B E P μ R Q := by
  obtainₛ Q, cut := ⟪z ∈ R | ∃ i F, kpair_sat_l(z,i,F) ∧
    μ ∈ i ∧ ∃ p, P ∈ p ∧ OnHull_d(κ,U,B,E,i,F,p)⟫
  refine ⟨Q,?_⟩
  intro i F
  constructor
  · rintro ⟨z,k,m⟩
    obtain ⟨n,_,_,l,e⟩ := (cut _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
    exact ⟨⟨z,k,n⟩,e⟩
  rintro ⟨⟨z,k,n⟩,e⟩
  exact ⟨z,k,(cut _).mpr ⟨n,i,F,k,e⟩⟩

theoremₛ hull_triple (hw : M.IsOmega ω) (node : Node_d (pairs Z) ω U U L B W E)
    (pack : Rd_triple_d P T G J) (h : Hull_d U B E i p p X)
    (m : M.mem P p) : M.mem T X ∧ M.mem G X ∧ M.mem J X := by
  obtain ⟨_,⟨_,l⟩,_,_,a⟩ := node
  have o := l.well hw
  have pre := (a.closed hw o h.1).mp h.2.1.2.2.2.2
  exact (pre.all Z hw (l.tr hw) o h.1).triple (by decide) (h.2.1.2.1 _ m) pack

theoremₛ capture_via (node : Node_d (pairs Z) ω U U L B W E)
    (good : RegularLevel Z ω U L B W E)
    (getJ : ∀ {i p X}, Hull_d U B E i p p X → M.mem P p → M.mem J X)
    (table : InjectionTable_d (pairs Z) κ θ J) (ku : M.mem κ U)
    (ju : M.mem J U) (bu : M.mem β U) (bt : M.mem β θ) (ab : M.mem α β) :
    ∃ y, M.mem y κ ∧ ∀ i X, M.mem y i → TerminalHull_d U B E κ P β i X → M.mem α X := by
  have read := node.2.2.2.2.reads good.hw good.tr good.well
  obtain ⟨y,yk,get⟩ := table.capture good read ku ju bu bt ab
  obtain ⟨q,_,d⟩ := label_parameters Z good.hw κ J β
  refine ⟨y,yk,?_⟩
  rintro i X yi ⟨p,e,h⟩
  have jx := getJ h ((e _).mpr (.inr (.inl rfl)))
  have qx := d.sub (h.2.1.2.1 _ ((e _).mpr (.inl rfl))) jx
    (h.2.1.2.1 _ ((e _).mpr (.inr (.inr rfl))))
  have qu := d.sub ku ju bu
  obtain ⟨Y,g⟩ := good.hull (sub_comp h.2.1.1 h.1) qu qu
  exact g.below h (sub_id _) h.2.1.1 qx qx _ (get i Y yi ⟨q,d,g⟩)

theoremₛ packed_capture (node : Node_d (pairs Z) ω U U L B W E)
    (good : RegularLevel Z ω U L B W E) (pack : Rd_triple_d P T G J)
    (table : InjectionTable_d (pairs Z) κ θ J) (ku : M.mem κ U)
    (ju : M.mem J U) (bu : M.mem β U) (bt : M.mem β θ) (ab : M.mem α β) :
    ∃ y, M.mem y κ ∧ ∀ i X, M.mem y i → TerminalHull_d U B E κ P β i X → M.mem α X := by
  exact capture_via node good (fun h m => (hull_triple good.hw node pack h m).2.2)
    table ku ju bu bt ab

end InfinitaryCombinatorics.Jensen.Morass
