import MorassSmallReference

/-! # A common small bound for the images of a layer

The table and source are chosen before the finite parameters.
At every eligible index the bound works simultaneously for all
hulls there. The image of the distinguished layer T is bounded,
not necessarily the image of the ambient level U. A single ordinal
below κ bounds every inverse chart with range inside T at this row.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ImageBound_d / imageBound_m (κ U B E T G μ) in M using I :=
  ⟪∀ i ∈ κ, Incl_d(μ,i) → Formula.satisfies_cardinalLessOrEqual_iff(i,μ) →
    ∃ H, Few_d(κ,H) ∧ ∃ d ∈ κ, ∀ p X V j, G ∈ X → T ∈ X → Hull_d(U,B,E,i,p,p,X) →
      Transitions.iso_sat(X,V,j) → Formula.satisfies_isTransitive_iff(V) →
      FixedBy_d(j,i) → rd_entry0_sat_l(κ,i,j) →
      (∃ S ∈ H, rd_entry0_sat_l(T,S,j)) ∧
      ∀ θ u F, Incl_d(θ,T) → u ∈ κ → Arrow_d(u,θ,F) →
        (∀ x y, rd_entry0_sat_l(x,y,F) → rd_entry0_sat_l(y,x,j)) → Incl_d(u,d)⟫

set_predicate CollapseBound_d / collapseBound_m () in M using I :=
  ⟪∀ ω κ μ T δ R, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → μ ∈ κ → Layer_d(ω,δ,T,R) →
    ∃ G A U L B W E, Failures_d(κ,μ,T,G) ∧ T ∈ U ∧ G ∈ U ∧ κ ∈ U ∧
      Level_d(A,U,L,B,W,E) ∧ Node_d(ω,U,U,L,B,W,E) ∧
      (∀ p, Finite_d(ω,p) → Incl_d(p,U) → κ ∈ p →
        ∃ C, Oc_club_d(κ,C) ∧ ∀ i ∈ C, HullChart_d(ω,κ,A,U,L,B,E,p,i)) ∧
      ImageBound_d(κ,U,B,E,T,G,μ)⟫

end

def collapseBound : Sentence := ⟨collapseBound_m,collapseBound_m_freeClosed⟩

theoremₛ image_bound (H : M.Models ZFL) (base : Base (lZF H) ω κ)
    (r : Layer_d (pairs (lZF H)) ω δ T R) (g : Failures_d κ μ T G)
    (node : Node_d (pairs (lZF H)) ω U U L B W E) :
    ImageBound_d (pairs (lZF H)) κ U B E T G μ := by
  intro i ik mi size
  obtain ⟨D,d,trD,bound⟩ := bound_images H base ik mi size
  obtain ⟨b,bk,cap⟩ := base.bounded d
  refine ⟨D,d,b,bk,?_⟩
  intro p X V j gx tx h iso tr fix ki
  obtain ⟨⟨_,c⟩,a,floor⟩ := full_chart base.hw node h iso tr
  obtain ⟨S,t⟩ := c.map tx
  obtain ⟨η,N,img⟩ := layer_image c floor r t
  have exclude := g.protect c a gx t ki
    (show FixedBy_d j μ from fun x m => fix _ (mi x m))
  have sd := bound η S N img exclude
  refine ⟨⟨S,sd,t⟩,?_⟩
  intro θ u F sub uk arrow inv x xu
  obtain ⟨y,m⟩ := arrow.get xu
  have xs := (c.mem (inv x y m) t).mp (sub _ (arrow.fn.bound_l m).2)
  exact cap x (base.ord.transitive _ uk _ xu) (trD _ sd _ xs)

theoremₛ collapseBound_models (H : M.Models ZFL) : M.SatisfiesSentence collapseBound := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have charts := (clubCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (clubCharts_models H) f)
  apply (collapseBound_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ μ T δ R hw wk reg mk r
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨G,g⟩ := failures Z ((few_mem Z mk).strict reg.isCardinal) T
  obtainₛ K, pair := ⟪{T,G}⟫
  obtain ⟨A,U,L,B,W,E,ku,k,src,rows,step⟩ := charts ω κ K hw wk reg
  have node := (rows _ _ _ _ _).mp src
  obtain ⟨_,l⟩ := node.2.1
  have mem := l.tr hw _ ku
  refine ⟨G,A,U,L,B,W,E,g,mem _ ((pair _).mpr (.inl rfl)),
    mem _ ((pair _).mpr (.inr rfl)),k,src,node,?_,?_⟩
  · intro p fp pu kp
    obtain ⟨C,c,_,a⟩ := step p fp pu kp
    exact ⟨C,c,a⟩
  exact image_bound H base r g node

theoremₛ collapseBound_derives : Derives ZFL collapseBound :=
  of_models (.zf .extensionality) fun _ => collapseBound_models

theoremₛ collapseBound_in_L_derives : Derives ZF (inL collapseBound) :=
  in_L _ fun _ => collapseBound_models

end InfinitaryCombinatorics.Jensen.Morass
