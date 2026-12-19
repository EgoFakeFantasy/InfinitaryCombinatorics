import MorassIntervals

/-! # Projected intervals before the next predecessor

A comparison is tested at rows strictly below its target. Until
the lower label has another predecessor, a projection at any one
of these rows must fill the interval between its two anchors. At
a cofinal node choose a higher predecessor and use the earlier test.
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

set_predicate NoHit_d / noHitMorass_m (G i h z s) in M :=
  ⟪∀ j ∈ h, i ∈ j → (Same_d(j,s) ∨ j ∈ s) → ¬ ∃ x, Incoming_d(G,j,x,h,z)⟫

set_predicate StallBelow_d / stallBelow_m (G D h S) in M :=
  ⟪∀ j ∈ h, ∀ i ∈ j, ∀ g x y t z k a d l b,
    Recorded_d(G,i,j,g) → rd_entry0_sat_l(x,y,g) → t ∈ x → rd_entry0_sat_l(t,z,g) →
    Located_d(S,i,x,k,a) → Located_d(S,i,t,k,d) → Located_d(S,j,y,l,b) →
    ∀ s ∈ j, k ∈ s → NoHit_d(G,i,j,z,s) →
    ∀ f v, Map_d(D,k,s,f) → rd_entry0_sat_l(a,v,f) →
      Edge_d(D,s,v,l,b) → Filled_d(f,d,a)⟫

set_predicate StallInto_d / stallInto_m (G D h S j F) in M :=
  ⟪∀ i ∈ h, ∀ g x y t z k a d b,
    Recorded_d(G,i,h,g) → rd_entry0_sat_l(x,y,g) → t ∈ x → rd_entry0_sat_l(t,z,g) →
    Located_d(S,i,x,k,a) → Located_d(S,i,t,k,d) → rd_entry0_sat_l(y,b,F) →
    ∀ s ∈ h, k ∈ s → NoHit_d(G,i,h,z,s) →
    ∀ f v, Map_d(D,k,s,f) → rd_entry0_sat_l(a,v,f) →
      Edge_d(D,s,v,j,b) → Filled_d(f,d,a)⟫

theoremₛ NoHit_d.descend (n : NoHit_d G i h z s) (law : NodeLaws_d G h)
    (o : M.IsOrdinal h) (jh : M.mem j h) (e : Incoming_d G j w h z) :
    NoHit_d G i j w s := by
  rintro r rj ir rs ⟨x,m⟩
  exact n r (o.transitive _ jh _ rj) ir rs ⟨x,law.2 _ jh _ rj _ _ _ m e⟩

theoremₛ NoHit_d.earlier (n : NoHit_d G i h z l) (o : M.IsOrdinal l) (sl : M.mem s l) :
    NoHit_d G i h z s := by
  intro j jh ij js
  rcases js with rfl|m
  · exact n _ jh ij (.inr sl)
  exact n _ jh ij (.inr (o.transitive _ sl _ m))

theoremₛ Prepared_d.stall (prep : Prepared_d G D h S) (ctx : Stage Z D h)
    (law : NodeLaws_d G h) (old : StallBelow_d G D h S)
    (c : CofinalNode_d G h y) (q₀ : Thread_d G D h S y q)
    (ih : M.mem i h) (m : Recorded_d G i h g) (xy : Rd_entry_d x y g)
    (tx : M.mem t x) (tz : Rd_entry_d t z g)
    (ka : Located_d S i x k a) (kd : Located_d S i t k d)
    (sh : M.mem s h) (ks : M.mem k s) (none : NoHit_d G i h z s)
    (mf : Map_d D k s f) (av : Rd_entry_d a v f) (sv : Rd_entry_d s v q) :
    Filled_d f d a := by
  obtain ⟨j,jh,sj,b,r,e,by'⟩ := c _ sh
  obtain ⟨l,u,lb⟩ := prep.2.2.2 _ jh _ _ ⟨r,e,by'⟩
  have sl : M.mem s l := by
    obtain ⟨lh,le,_⟩ := prep.1.place jh lb
    rcases le with rfl|jl
    · exact sj
    exact ctx.earlier lh jl sj
  have ij := (prep.1.rows ih jh ka lb).1.mpr
    (ctx.earlier (prep.1.place jh lb).1 sl ks)
  obtain ⟨d',n,xb,carry⟩ := prep.2.1 _ ih _ jh ij _ _ _ _ _ m e xy by'
  obtain ⟨w,tw,wz⟩ := carry _ tx _ tz
  have lu := q₀.2 _ _ ⟨j,jh,b,⟨r,e,by'⟩,lb⟩
  exact old j jh i ij _ _ _ _ _ _ _ _ _ _ n xb tx tw ka kd lb s sj ks
    (none.descend law ctx.ord jh ⟨r,e,wz⟩) f v mf av (q₀.1.edge sl sv lu)

end InfinitaryCombinatorics.Jensen.Morass
