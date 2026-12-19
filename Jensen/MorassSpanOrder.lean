import MorassSpanGeneration

/-! # Comparison of first covering locations

A single injection of α into κ that belongs to a layer suffices
to span α there. At a limit of small layers each smaller point
therefore has its complete location below the current ordinal.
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

theoremₛ span_of_injection (arc : Archive Z ω T A)
    (l : Level_d A U L B W E) (au : M.MemberSubset α U)
    (ka : M.mem κ α) (fu : M.mem f U) (inj : M.IsSetInjectionFromTo (pairs Z) f α κ) :
    SpanCarrier_d (pairs Z) ω A κ α U := by
  have good := arc.good l
  have read := (arc.read.mp l).2.2.2.2.reads arc.hw good.tr good.well
  obtainₛ p, one := ⟪{f}⟫
  have pu : M.MemberSubset p U := fun x m => ((one _).mp m).symm ▸ fu
  have fp := (tiny_single Z arc.hw f).finite (fun x m => (one _).mp m)
  obtain ⟨X,h⟩ := good.toBasis.hull (good.tr _ (au _ ka)) pu pu
  refine ⟨au,L,B,W,E,l,p,fp,pu,?_⟩
  intro Y c z za
  obtain ⟨y,yk,e⟩ := inj.1.2.2 _ za
  have fx := h.2.1.2.1 _ ((one f).mpr rfl)
  obtain ⟨x,xm,m⟩ := read X h.1 h.2.1.2.2.2.2 f y fx (h.2.1.1 _ yk) ⟨z,au _ za,e⟩
  exact inj.2 _ _ _ m e ▸ h.2.2 _ c _ xm

theoremₛ SmallLimit_d.smaller (sm : SmallLimit_d (pairs Z) ω κ β)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E) (bu : M.MemberSubset β U)
    (ka : M.mem κ α) (ab : M.mem α β) :
    ∃ V, SpanCarrier_d (pairs Z) ω A κ α V ∧
      ∃ η, M.mem η β ∧ ∃ N, Layer_d (pairs Z) ω η V N := by
  obtain ⟨η,eb,ae,_,_,V,N,v,all⟩ := sm.2.2 _ ab
  obtain ⟨f,fv,inj⟩ := all _ ae
  obtain ⟨_,⟨γ,g⟩,_⟩ := arc.read.mp l
  have eg := ((g.stage arc.hw).2.2.2 _).mpr ⟨bu _ eb,sm.2.1.mem eb⟩
  obtain ⟨D,R,F,r⟩ := arc.earlier l v (.inr (v.mem g arc.hw eg))
  have av := v.tr arc.hw _ ((v.stage arc.hw).2.2.2.sub _ ae)
  exact ⟨V,span_of_injection arc r av ka fv inj,η,eb,N,v⟩

theoremₛ FirstSpan_d.below (h : FirstSpan_d (pairs Z) ω A κ α V N D R F t)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β)
    (l : Level_d A U L B W E) (bu : M.MemberSubset β U) (ka : M.mem κ α) (ab : M.mem α β) :
    ∃ η, M.mem η β ∧ Layer_d (pairs Z) ω η V N := by
  obtain ⟨Q,c,γ,gb,S,q⟩ := sm.smaller arc l bu ka ab
  obtain ⟨_,⟨η,v⟩,_⟩ := arc.read.mp h.1
  obtain ⟨av,P,G,H,K,r,bad⟩ := c
  refine ⟨η,?_,v⟩
  rcases arc.cmp h.1 r with eq|vq|qv
  · subst Q
    have eq := (v.same q arc.hw).1
    exact eq.symm ▸ gb
  · exact sm.2.1.transitive _ gb _ (v.strict q arc.hw vq)
  exact (h.2.2.1 _ qv ⟨av,P,G,H,K,r,bad⟩).elim

end InfinitaryCombinatorics.Jensen.Morass
