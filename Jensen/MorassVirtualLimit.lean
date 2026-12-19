import MorassVirtualPause

/-! # A simultaneous path at a delayed continuous comparison

The interval condition on earlier rows and the delays are explicit
premises. The projection, its path, the pullback at the source and
the synchronized pauses are constructed within an arbitrary model.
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

set_predicate VirtualLimit_d / virtualLimit_m () in M :=
  ⟪∀ G D h S y i k g x a,
    Formula.satisfies_isLimitOrdinal_iff(h) → Diagram_d(D,h) → Straighten_d(D,h) →
    NodeLaws_d(G,h) → Prepared_d(G,D,h,S) → NodeLine_d(G,h,y) →
    StallBelow_d(G,D,h,S) → SplitSites_d(G,D,h,S) → RigidSites_d(G,D,h,S) →
    i ∈ h → Recorded_d(G,i,h,g) → rd_entry0_sat_l(x,y,g) → Located_d(S,i,x,k,a) →
    SingleValued_d(g) → Formula.satisfies_isOrdinal_iff(x) →
    ContinuousEnd_d(g,x,y) → Delayed_d(G,h,i,g,x) →
    ∃ Q p, Threads_d(G,D,h,S,y,Q) ∧ VirtualPath_d(G,D,h,S,i,k,g,x,a,p) ∧
      Pauses_d(D,h,p) ∧ (∀ q ∈ Q, Below_d(D,q,p)) ∧
      (∀ t ∈ x, ∀ z d q, rd_entry0_sat_l(t,z,g) → Located_d(S,i,t,k,d) →
        Thread_d(G,D,h,S,z,q) → Ray_d(D,q,p,k,d,a)) ∧
      (∀ j b, k ∈ j → rd_entry0_sat_l(j,b,p) → Recurrent_d(D,h,Q,p,j,b)) ∧
      (∀ r, Path_d(D,h,r) → Below_d(D,r,p) → (∀ q ∈ Q, ¬ UnderPath_d(D,r,q)) →
        ∃ b, Ray_d(D,r,p,k,b,a))⟫

def virtualLimit : Sentence := ⟨virtualLimit_m,virtualLimit_m_freeClosed⟩

theoremₛ virtualLimit_models (Z : M.Models ZF) : M.SatisfiesSentence virtualLimit := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (virtualLimit_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro G D h S y i k g x a lim diag st law prep nodes old sites rigid ih m xy ka fn xo cof delay
  obtain ⟨Q,read⟩ := threads_ex Z G D h S y
  have fan : Fan Z G D h S y Q i k g x a :=
    ⟨⟨⟨lim.1,diag⟩,prep,nodes,read⟩,law,old,st,ih,m,xy,ka,fn,xo,cof,delay⟩
  obtain ⟨p,vp⟩ := fan.virtual_path lim
  obtain ⟨q,mq⟩ := fan.chain.1
  have pause := fan.higher_pauses lim law sites rigid (fan.straight_includes st)
    vp.1 mq (fan.virtual_above vp lim mq)
  exact ⟨Q,p,read,vp,pause,fun _ b => fan.virtual_above vp lim b,
    fun _ l _ _ _ => fan.virtual_ray vp l,fun _ _ => fan.virtual_recurrent vp lim,
    fun _ => fan.virtual_pull vp lim⟩

theoremₛ virtualLimit_derives : Derives ZF virtualLimit :=
  of_models .extensionality fun _ => virtualLimit_models

theoremₛ virtualLimit_in_L_derives : Derives ZF (inL virtualLimit) :=
  in_L _ fun _ h => virtualLimit_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass
