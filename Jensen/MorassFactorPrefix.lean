import MorassInitialComparison

/-! # A necessary coherence condition on comparison maps

The target charts can differ. A shared label forces comparisons
to agree through the corresponding source position.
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

/-- The target charts can differ as soon as their two marked values agree.
The target positions are then forced to be the same as well. -/
theoremₛ factor_prefix_across (Z : M.Models ZF)
    (r : Agree_d i R) (s : Agree_d j R)
    (m : Rd_entry_d i F R) (n : Rd_entry_d i G R)
    (mh : Rd_entry_d j H R) (ml : Rd_entry_d j L R)
    (vo : M.IsOrdinal v) (wo : M.IsOrdinal w)
    (a : Arrow_d u b f) (c : Arrow_d b θ H)
    (a' : Arrow_d v w g) (c' : Arrow_d w θ L)
    (vert : Arrow_d α θ G) (p : Product_d f H F) (q : Product_d g L G)
    (e : Rd_entry_d x z f) (d : Rd_entry_d y l g)
    (zt : Rd_entry_d z t H) (lt : Rd_entry_d l t L) :
    z = l ∧ Together_d f g x y := by
  obtain ⟨rfl,top⟩ := s H L z l t mh ml zt lt
  obtain ⟨rfl,prior⟩ := r F G x y _ m n (p _ _ _ e zt) (q _ _ _ d lt)
  refine ⟨rfl,rfl,?_⟩
  intro h hx j hj
  obtain ⟨k,hk⟩ := a'.get (vo.transitive _ (a'.fn.bound_l d).1 _ hx)
  obtain ⟨w,jw⟩ := c.get (a.fn.bound_l hj).2
  obtain ⟨u,ku⟩ := c'.get (a'.fn.bound_l hk).2
  have common := prior _ hx _ (p _ _ _ hj jw)
  have val := q _ _ _ hk ku
  obtain rfl := vert.eq val common
  exact c'.inj Z wo ku (top j ((a.strict hj e).mp hx) _ jw) ▸ hk

set_predicate FactorAgreement_d / factorAgreement_m (κ θ R) in M :=
  ⟪∀ i j F G H L u v b w f g x y z l t,
    rd_entry0_sat_l(i,F,R) → rd_entry0_sat_l(i,G,R) →
    rd_entry0_sat_l(j,H,R) → rd_entry0_sat_l(j,L,R) →
    u ∈ κ → v ∈ κ → b ∈ κ → w ∈ κ →
    Arrow_d(b,θ,H) → Arrow_d(w,θ,L) →
    Arrow_d(u,b,f) → Arrow_d(v,w,g) →
    Product_d(f,H,F) → Product_d(g,L,G) →
    rd_entry0_sat_l(x,z,f) → rd_entry0_sat_l(y,l,g) →
    rd_entry0_sat_l(z,t,H) → rd_entry0_sat_l(l,t,L) →
    Same_d(z,l) ∧ Together_d(f,g,x,y)⟫

theoremₛ factor_agreement (base : Base Z ω κ) (r : OrdinalFamily_d κ θ R)
    (a : ∀ i, Agree_d i R) : FactorAgreement_d κ θ R := by
  intro i j F G H L u v b w f g x y z l t m n mh ml _ vk _ wk c c' p q
  obtain ⟨_,_,_,_,_,vert,_⟩ := r.2.2 _ _ n
  exact factor_prefix_across Z (a i) (a j) m n mh ml (base.ord.mem vk) (base.ord.mem wk)
    p c q c' vert

end InfinitaryCombinatorics.Jensen.Morass
