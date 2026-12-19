import MorassCoordinateAgreement
import MorassProducts

/-! # Composition, restriction and cancellation for canonical readings

The same formula describes a chart and each map between two charts.
Composition uses inclusion of the seeds. Cancellation recovers an
intermediate map by factoring through the larger visible range.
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

namespace TraceRead_d

theoremₛ product (left : TraceRead_d (pairs Z) ω j i f)
    (right : TraceRead_d (pairs Z) ω k j g)
    (hw : M.IsOmega ω) (ij : M.MemberSubset i j)
    (a : Arrow_d u v f) (c : Arrow_d v w g) (d : Arrow_d u w h)
    (p : Product_d f g h) : TraceRead_d (pairs Z) ω k i h := by
  intro x t xt
  obtain ⟨z,xz,zt⟩ := p.middle a.fn c.fn d.fn xt
  obtain ⟨r,s,rt,sz,top⟩ := right _ _ zt
  obtain ⟨s',l,sz',lx,low⟩ := left _ _ xz
  obtain rfl := sz.unique sz' hw
  refine ⟨r,l,rt,lx,?_⟩
  intro b bt y by'
  obtain ⟨range,values⟩ := top b bt y by'
  have step {m} (mb : Rd_entry_d m b g) :=
    low m ((c.strict mb zt).mpr bt) y (values _ mb)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro yi
    obtain ⟨m,mb⟩ := range.mp (ij _ yi)
    obtain ⟨q,qm⟩ := (step mb).1.mp yi
    exact ⟨q,p _ _ _ qm mb⟩
  · rintro ⟨q,qb⟩
    obtain ⟨m,qm,mb⟩ := p.middle a.fn c.fn d.fn qb
    exact (step mb).1.mpr ⟨_,qm⟩
  intro q qb
  obtain ⟨m,qm,mb⟩ := p.middle a.fn c.fn d.fn qb
  exact (step mb).2 q qm

theoremₛ restrict (r : TraceRead_d (pairs Z) ω j i f)
    (a : Arrow_d u v f) (b : Arrow_d s w g) (so : M.IsOrdinal s)
    (sub : ∀ p q, Rd_entry_d p q g → Rd_entry_d p q f) :
    TraceRead_d (pairs Z) ω j i g := by
  intro x z xz
  obtain ⟨l,h,big,small,read⟩ := r _ _ (sub _ _ xz)
  refine ⟨l,h,big,small,?_⟩
  intro p pz y py
  obtain ⟨range,values⟩ := read p pz y py
  refine ⟨⟨?_,fun ⟨q,qp⟩ => range.mpr ⟨q,sub _ _ qp⟩⟩,fun _ e => values _ (sub _ _ e)⟩
  intro yi
  obtain ⟨q,qp⟩ := range.mp yi
  have qx := (a.strict qp (sub _ _ xz)).mpr pz
  obtain ⟨t,qt⟩ := b.get (so.transitive _ (b.fn.bound_l xz).1 _ qx)
  exact ⟨q,a.eq (sub _ _ qt) qp ▸ qt⟩

theoremₛ subrange (src : TraceRead_d (pairs Z) ω k i f)
    (dst : TraceRead_d (pairs Z) ω k j g)
    (hw : M.IsOmega ω) (ij : M.MemberSubset i j)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g)
    (bz : M.mem b z) (ab : Rd_entry_d a b f) : ∃ d, Rd_entry_d d b g := by
  obtain ⟨l,_,big,_,read⟩ := src _ _ xz
  obtain ⟨l',_,other,_,view⟩ := dst _ _ yz
  obtain rfl := big.unique other hw
  obtain ⟨t,_,e⟩ := big.inj.1.2.2 _ bz
  exact (view _ bz _ e).1.mp (ij _ ((read _ bz _ e).1.mpr ⟨_,ab⟩))

theoremₛ cancel (src : TraceRead_d (pairs Z) ω k i f)
    (dst : TraceRead_d (pairs Z) ω k j g)
    (hw : M.IsOmega ω) (ij : M.MemberSubset i j)
    (p : Arrow_d u w f) (q : Arrow_d v w g) (uo : M.IsOrdinal u) (vo : M.IsOrdinal v)
    (xz : Rd_entry_d x z f) (yz : Rd_entry_d y z g) (sx : M.SuccessorOf s x)
    (so : M.IsOrdinal s) :
    ∃ h, Arrow_d s v h ∧ Product_d h g f ∧ Rd_entry_d x y h ∧
      TraceRead_d (pairs Z) ω j i h ∧ ∀ t, Arrow_d s v t → Product_d t g f → h = t := by
  have prior (a b) (ax : M.mem a x) (ab : Rd_entry_d a b f) :
      ∃ d, M.mem d y ∧ Rd_entry_d d b g := by
    have bz := (p.strict ab xz).mp ax
    obtain ⟨d,db⟩ := src.subrange dst hw ij xz yz bz ab
    exact ⟨d,(q.strict db yz).mpr bz,db⟩
  obtain ⟨h,r,c,e,uniq⟩ := initial_factor Z p q uo vo xz yz sx prior
  exact ⟨h,r,c,e,src.factor dst hw p q r so vo c,uniq⟩

end TraceRead_d

end InfinitaryCombinatorics.Jensen.Morass
