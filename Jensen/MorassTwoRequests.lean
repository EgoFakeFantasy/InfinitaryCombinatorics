import MorassSmallClub
import MorassRecordOrder
import YesMetaZFC.SetTheory.Card.Cofinality.Schedule
import YesMetaZFC.SetTheory.Ideal.ClubFilterIntersection

/-! # Repeated requests at limit indices

Request the pair (row, label) arbitrarily far above either coordinate.
The schedule uses only internal ordinals. Restricting it to successors
of limits leaves consecutive free steps before every proper limit.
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

structure Requests (θ T : M.Domain) : Prop where
  unique : ∀ ⦃i x u y v⦄, Cell_d T i x u → Cell_d T i y v → x = y ∧ u = v
  often : ∀ ⦃x u b⦄, M.mem x θ → M.mem u θ → M.mem b θ →
    ∃ i, M.mem i θ ∧ M.IsLimitOrdinal i ∧ M.mem b i ∧ Cell_d T i x u

private theoremₛ rises (Z : M.Models ZF)
    (sub : M.MemberSubset C θ) (f : M.IsSetFunctionFromTo (pairs Z) E θ C)
    (up : M.IsIncreasingOrdinalSequence (pairs Z) E θ)
    (it : M.mem i θ) (iy : Rd_entry_d i y E) : ¬ M.mem y i := by
  intro yi
  obtainₛ A, cut := ⟪r ∈ θ | ∃ v ∈ r, rd_entry0_sat_l(r,v,E)⟫
  obtain ⟨r,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    (show ∃ r, M.mem r A from ⟨i,(cut _).mpr ⟨it,y,yi,iy⟩⟩)
  obtain ⟨rt,v,vr,rv⟩ := (cut _).mp m
  have vt := sub _ (f.output_mem_of_pairMember rv)
  obtain ⟨w,_,vw⟩ := f.2.2 v vt
  exact min v ((cut _).mpr ⟨vt,w,up.2 _ vt _ rt vr _ _ vw rv,vw⟩) vr

theoremₛ requests (base : Base Z ω θ) : ∃ T, Requests θ T := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪x, y ∈ θ | x ∈ y⟫ using I
  obtain ⟨C,club,pts⟩ := base.closure_points read base.lim.2.2
  obtain ⟨E,e,inc⟩ := oc_club_increasing_l Z base.reg club
  have inf : M.IsInfiniteCardinal I ω θ :=
    ⟨base.reg.isCardinal,ZF.exists_inclusionInjection Z I (base.ord.transitive _ base.wk)⟩
  obtain ⟨F,f,again⟩ := ZF.ord_repeat_l I Z base.hw inf
  obtainₛ P, prod := ⟪θ × θ⟫ using I
  obtain ⟨G,g⟩ := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z I
    ⟨inf.1,Structure.Equinumerous.refl Z I θ⟩ prod
    (ZF.infiniteCardinal_selfMultiplication Z I base.hw (ZF.omega_cardinal_l I Z base.hw) inf)
  obtainₛ Q, cart := ⟪θ × P⟫ using I
  obtainₛ T, cut := ⟪z ∈ Q | ∃ h p, kpair_sat_l(z,h,p) ∧
    ∃ j a, rd_entry0_sat_l(j,h,E) ∧ rd_entry0_sat_l(j,a,F) ∧ rd_entry0_sat_l(p,a,G)⟫
  have get {h p} (hp : Rd_entry_d h p T) :
      ∃ j a, Rd_entry_d j h E ∧ Rd_entry_d j a F ∧ Rd_entry_d p a G := by
    obtain ⟨z,l,m⟩ := hp
    obtain ⟨_,_,_,q,v⟩ := (cut z).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l q
    exact v
  refine ⟨T,?_,?_⟩
  · rintro h x u y v ⟨p,hp,a⟩ ⟨q,hq,b⟩
    obtain ⟨i,l,ih,il,pl⟩ := get hp
    obtain ⟨j,r,jh,jr,qr⟩ := get hq
    have it := e.input_mem_of_pairMember ih
    have jt := e.input_mem_of_pairMember jh
    have ij : i = j := by
      rcases base.ord.compare_eq_l Z.1 it jt with u|u|u
      · exact u
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (inc.2 _ it _ jt u _ _ ih jh)).elim
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (inc.2 _ jt _ it u _ _ jh ih)).elim
    subst j
    obtain rfl := f.1.2 _ _ _ il jr
    obtain rfl := g.2 _ _ _ pl qr
    exact kpair_injective_l M a b
  intro x u b xt ut bt
  obtain ⟨p,a⟩ := I.total x u
  have m := (prod _).mpr ⟨x,xt,u,ut,a⟩
  obtain ⟨l,lt,pl⟩ := g.1.2.2 p m
  obtain ⟨j,jt,bj,jl⟩ := again l b lt bt
  obtain ⟨i,ic,ji⟩ := e.2.2 j jt
  obtain ⟨it,lim,_⟩ := pts i ic
  have bi : M.mem b i := by
    rcases base.ord.compare_eq_l Z.1 jt it with rfl|m|m
    · exact bj
    · exact (base.ord.mem it).transitive _ m _ bj
    exact (rises Z club.1.1 e inc jt ji m).elim
  obtain ⟨z,q⟩ := I.total i p
  exact ⟨i,it,lim,bi,p,⟨z,q,(cut _).mpr ⟨(cart _).mpr ⟨i,it,p,m,q⟩,
    i,p,q,j,l,ji,jl,pl⟩⟩,a⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
