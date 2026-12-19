import MorassFactorRead
import MorassFactorPrefix

/-! # Initial segments agree at a common target coordinate

Use the range of the two incoming arrows below their meeting point.
A first discrepancy of preimages would give an even earlier one.
There is no requirement here that the final charts agree on a label.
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

theoremₛ TraceRead_d.preimage (src : TraceRead_d (pairs Z) ω j i f)
    (dst : TraceRead_d (pairs Z) ω j i g) (hw : M.IsOmega ω)
    (a : Arrow_d u b f) (c : Arrow_d v w g)
    (uo : M.IsOrdinal u) (vo : M.IsOrdinal v)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) : x = y := by
  obtainₛ S, read := ⟪p ∈ u | ∃ q t, rd_entry0_sat_l(p,t,f) ∧ rd_entry0_sat_l(q,t,g) ∧
    ¬ Same_d(p,q)⟫
  apply Classical.byContradiction
  intro n
  obtain ⟨p,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨x,(read x).mpr ⟨(a.fn.bound_l xz).1,y,z,xz,yz,n⟩⟩
  obtain ⟨pu,q,t,pt,qt,ne⟩ := (read p).mp m
  have qo := vo.mem (c.fn.bound_l qt).1
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (uo.mem pu) qo with eq|pq|qp
  · exact ne eq
  · obtain ⟨l,pl⟩ := c.get (vo.transitive _ (c.fn.bound_l qt).1 _ pq)
    obtain ⟨r,rl⟩ := (src.range_iff dst hw pt qt ((c.strict pl qt).mp pq)).mpr ⟨p,pl⟩
    have rp := (a.strict rl pt).mpr ((c.strict pl qt).mp pq)
    have diff : ¬ Same_d r p := by
      change r ≠ p
      rintro rfl
      exact KP.mem_irrefl_d (ZF.modelsKP Z) _ rp
    exact min r ((read _).mpr ⟨(a.fn.bound_l rl).1,p,l,rl,pl,diff⟩) rp
  obtain ⟨l,ql⟩ := a.get (uo.transitive _ pu _ qp)
  obtain ⟨r,rl⟩ := (src.range_iff dst hw pt qt ((a.strict ql pt).mp qp)).mp ⟨q,ql⟩
  have rq := (c.strict rl qt).mpr ((a.strict ql pt).mp qp)
  have diff : ¬ Same_d q r := by
    change q ≠ r
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ rq
  exact min q ((read _).mpr ⟨(a.fn.bound_l ql).1,r,l,ql,rl,diff⟩) qp

theoremₛ TraceRead_d.agree (src : TraceRead_d (pairs Z) ω j i f)
    (dst : TraceRead_d (pairs Z) ω j i g) (hw : M.IsOmega ω)
    (a : Arrow_d u b f) (c : Arrow_d v w g) (uo : M.IsOrdinal u) (vo : M.IsOrdinal v)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) : Together_d f g x y := by
  refine ⟨src.preimage dst hw a c uo vo xz yz,?_⟩
  intro t tx l tl
  obtain ⟨r,rl⟩ := (src.range_iff dst hw xz yz ((a.strict tl xz).mp tx)).mp ⟨t,tl⟩
  exact (src.preimage dst hw a c uo vo tl rl).symm ▸ rl

set_predicate CoordinateAgreement_d / coordinateAgreement_m (κ θ Q) in M :=
  ⟪∀ i j F G H L u v b w f g x y z,
    rd_entry0_sat_l(i,F,Q) → rd_entry0_sat_l(i,G,Q) →
    rd_entry0_sat_l(j,H,Q) → rd_entry0_sat_l(j,L,Q) →
    u ∈ κ → v ∈ κ → b ∈ κ → w ∈ κ →
    Arrow_d(b,θ,H) → Arrow_d(w,θ,L) →
    Arrow_d(u,b,f) → Arrow_d(v,w,g) →
    Product_d(f,H,F) → Product_d(g,L,G) →
    rd_entry0_sat_l(x,z,f) → rd_entry0_sat_l(y,z,g) → Together_d(f,g,x,y)⟫

theoremₛ coordinate_agreement (base : Base Z ω κ) (r : OrdinalFamily_d κ θ Q)
    (read : ∀ i F, Rd_entry_d i F Q → TraceRead_d (pairs Z) ω κ i F) :
    CoordinateAgreement_d κ θ Q := by
  intro i j F G H L u v b w f g x y z m n mh ml uk vk bk wk a c p q e d
  obtain ⟨_,_,_,_,_,s,_⟩ := r.2.2 _ _ m
  obtain ⟨_,_,_,_,_,t,_⟩ := r.2.2 _ _ n
  have uo := base.ord.mem uk
  have vo := base.ord.mem vk
  have left := (read _ _ m).factor (read _ _ mh) base.hw s a p uo (base.ord.mem bk) e
  have right := (read _ _ n).factor (read _ _ ml) base.hw t c q vo (base.ord.mem wk) d
  exact left.agree right base.hw p q uo vo

end InfinitaryCombinatorics.Jensen.Morass
