import MorassGraphCollapse

/-! # A small layer containing a specified bounded function

Use the graph itself as a finite hull parameter. At a club point
above the two bounds, the graph belongs to the collapsed level
unchanged. No cardinal arithmetic assumption is needed.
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

theoremₛ reference_layer (H : M.Models ZFL) (base : Base (lZF H) ω κ)
    (ik : M.mem i κ) (mi : M.MemberSubset μ i) (fn : Fn0_d i μ f) :
    ∃ γ S N, Layer_d (pairs (lZF H)) ω γ S N ∧ Few_d (pairs (lZF H)) κ S ∧ M.mem f S := by
  let Z := lZF H
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => f⟩
  have charts := (clubCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (clubCharts_models H) ρ.free)
  obtain ⟨A,U,L,B,W,E,fu,ku,src,rows,step⟩ := charts ω κ f base.hw base.wk base.reg
  obtain ⟨t,ft,s⟩ := singleton_ex Z base.hw κ
  obtainₛ p, add := ⟪t ∪ {f}⟫
  have fp := ZF.finite_insert_l (pairs Z) Z base.hw ft add
  have pu : M.MemberSubset p U := by
    intro x m
    rcases (add _).mp m with m|rfl
    · exact ((s _).mp m).symm ▸ ku
    exact fu
  obtain ⟨C,c,read,atC⟩ := step p fp pu ((add _).mpr (.inl ((s _).mpr rfl)))
  obtain ⟨l,_,lc,il⟩ := (Square.club_iff.mpr c).2.1 _ ik
  obtain ⟨X,h,_,_,V,_,N,D,R,F,_,_,j,v,sv,_,iso,_,fix,_⟩ := atC l lc
  obtain ⟨γ,r⟩ := ((rows _ _ _ _ _).mp v).2.1
  obtain ⟨⟨_,a⟩,u,_⟩ := full_chart base.hw ((rows _ _ _ _ _).mp src) h iso (r.tr base.hw)
  obtain ⟨g,e⟩ := a.map (h.2.1.2.1 f ((add _).mpr (.inr rfl)))
  have sub := ((read l).mp lc).2.1.1.transitive _ il
  obtain rfl := fixed_graph a u fix e fn sub (sub_comp mi sub)
  exact ⟨γ,V,N,r,sv,a.tar e⟩

theoremₛ bound_images (H : M.Models ZFL) (base : Base (lZF H) ω κ)
    (ik : M.mem i κ) (mi : M.MemberSubset μ i)
    (size : M.CardinalLessOrEqual (pairs (lZF H)) i μ) :
    ∃ B, Few_d (pairs (lZF H)) κ B ∧ M.TransitiveSet B ∧
      ∀ η S D, Layer_d (pairs (lZF H)) ω η S D →
        (¬ ∃ g, M.mem g S ∧ M.IsSetInjectionFromTo (pairs (lZF H)) g i μ) → M.mem S B := by
  obtain ⟨f,inj⟩ := size
  obtain ⟨γ,B,N,r,s,m⟩ := reference_layer H base ik mi
    (fn0_of_function_l (ZF.modelsKP (lZF H)) inj.1)
  refine ⟨B,s,r.tr base.hw,?_⟩
  intro η S D d no
  rcases d.compare r base.hw with eq|lt|gt
  · exact (no ⟨f,eq.2.1.symm ▸ m,inj⟩).elim
  · exact lt.2
  exact (no ⟨f,d.tr base.hw _ gt.2 _ m,inj⟩).elim

end InfinitaryCombinatorics.Jensen.Morass
