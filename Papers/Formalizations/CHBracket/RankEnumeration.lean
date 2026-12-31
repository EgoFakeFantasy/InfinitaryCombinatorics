import Formalizations.CHBracket.OrdinalListings
import Formalizations.CHBracket.IndexProduct
import Formalizations.CHBracket.MixedGradeSource

/-!
# Listing the ground rank in the first ultrapower

The source receives a ground enumeration as one extra parameter.
Every member of the rank is fixed, by internal foundation and the
small enumerations of its members. Restrict the image enumeration
to the critical point.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Mixed
variable (A : Mixed M)
open Cuts YesMetaZFC.SetTheory.InnerModel

namespace Setup
variable {A : Mixed M} {d : M.Domain} {c : A.N.Domain} (t : A.Setup d c)
open Independent

open Axiomatization Axiomatization.Inside

variable {V F : M.Domain}

theorem fixed_rank (v : V_d (pairing A.P.z) A.length V) (m : M.mem V t.T.W.U) :
    ∀ x (l : M.mem x V), (t.T.A.j ⟨_,t.T.W.down m l⟩).val = x := by
  have tr := v_transitive_l (pairing A.P.z) v
  have z := ZFC.models_zf_l A.P.z
  obtain ⟨G,g⟩ := t.T.A.coded
  apply g.fixed z tr (t.T.W.tr V m)
  intro x h y
  constructor
  · intro l
    obtain ⟨μ,u,r⟩ := ZFC.inaccessible_member_small_l A.P.z A.P.hw t.T.wk
      A.ready.2.1.2.1 A.ready.2.1.2.2 v h
    obtain ⟨α,f,a,_,e⟩ := ZF.small_enumeration_l (pairing A.P.z) z t.T.W.card u r
    have b := fn0_of_function_l A.ground_kp e.1.1
    have c := Ranked.relation v (ZF.v_ordinal_mem_l _ z v a) h b.1
    obtain ⟨w,d,p⟩ := t.T.limited (t.T.W.down m h) a (t.T.W.down m c)
      ⟨b,e.2⟩ y l
    exact ⟨_,tr _ h _ d,d,p⟩
  rintro ⟨w,k,l,rfl⟩
  exact (t.T.A.j_mem ⟨_,t.T.W.down m k⟩ ⟨_,t.T.W.down m h⟩).mpr l

structure Catalogue (V : M.Domain) : Prop where
  rank : V_d (pairing A.P.z) A.length V
  mem : M.mem V t.T.M₀.U
  source : t.T.M₀.Listed A.length (fun x => M.mem x V)
  power : t.T.M₁.Listed A.length (fun x => M.mem x V)
  contains : M.mem V t.T.M₁.U

theorem catalogue (v : V_d (pairing A.P.z) A.length V) (m : M.mem V t.T.W.U)
    (l : M.mem F t.T.W.U) (q : Lists_d (S := M) A.length V F) :
    t.Catalogue V := by
  let X : t.T.M₀.X.Domain := ⟨_,m⟩
  let g : t.T.M₀.X.Domain := ⟨_,l⟩
  have map := (t.T.j₁.lists t.T.W.K X g).mp q
  let d' := t.T.A.firstPoint
  let H := t.T.A.j X
  let R := t.T.A.j g
  have ex := t.T.A.ext
  have sep : Sep_schema_d t.T.M₁.X := t.T.M₁.separation
  obtainₛ Y,h := ⟪x ∈ H | ∃ i ∈ d', rd_entry0_sat_l(i,x,R)⟫ via sep
  have f := fn0_function_l A.ground_kp map.1
  have read i x (a : M.mem i A.length) (b : M.mem x V) (u : Rd_entry_d i x F) :
      Rd_entry_d i x R.val := by
    have r := (t.T.j₁.entry ⟨i,t.T.W.small a⟩ ⟨x,t.T.W.down m b⟩ g).mp u
    rwa [show (t.T.j₁.map ⟨_,t.T.W.small a⟩).val = i from t.T.A.fixes a,
      show (t.T.j₁.map ⟨_,t.T.W.down m b⟩).val = x from t.fixed_rank v m x b] at r
  have eq : V = Y.val := by
    apply A.P.z.1.eq_of_same_members
    intro x
    constructor
    · intro b
      obtain ⟨i,a,u⟩ := q.2 x b
      have e := read i x a b u
      have c := (map.1.bound_l e).2
      exact (h ⟨_,t.T.M₁.down H.property c⟩).mpr
        ⟨c,⟨_,t.T.M₁.down t.T.A.contains a⟩,a,(t.T.M₁.entry _ _ _).mpr e⟩
    intro b
    obtain ⟨_,j,a,y⟩ := (h ⟨_,t.T.M₁.down Y.property b⟩).mp b
    obtain ⟨z,l,r⟩ := q.1.2.1 j.val a
    have e : z = x := f.1.2 _ _ _ (read _ z a l r) ((t.T.M₁.entry _ _ _).mp y)
    exact e ▸ l
  have mv : M.mem V t.T.M₁.U := eq.symm ▸ Y.property
  refine ⟨v,m,⟨_,_,⟨m,l,fun _ _ => (fn0_function_l A.ground_kp q.1).1.2 _,
    q.2⟩,fun _ => id⟩,⟨_,_,⟨mv,R.property,fun _ _ => f.1.2 _,?_⟩,fun _ => id⟩,mv⟩
  intro x b
  obtain ⟨i,a,u⟩ := q.2 _ b
  exact ⟨_,a,read _ _ a b u⟩


end Setup

theorem catalogue_setup {d c} (i : A.N.mem d (A.e A.P.ω))
    (a : ∃ n, A.N.mem n d) (u : Paint_d (pairing A.map.zfc) d (A.e A.length) c)
    {X} (l : Light_d (pairing A.P.z) A.length X) :
    ∃ e, A.e e = d ∧ ∃ t : A.Setup e c, M.mem X t.T.W.U ∧
      (∃ V, t.Catalogue V) ∧ ∃ g : t.GradingData, t.Coded g := by
  obtain ⟨_,V,_,v,_⟩ := A.ready.2.2
  obtain ⟨F,f⟩ := ZFC.inaccessible_enumeration_l (pairing A.P.z) A.P.z A.P.hw
    (A.P.omega_lt A.ready.2.1) A.ready.2.1.2.1 A.ready.2.1.2.2 v
  have p := fn0_of_function_l A.ground_kp f.1.1
  have z := ZFC.models_zf_l A.P.z
  have q : M.MemberSubset F V := by
    intro y h
    obtain ⟨j,b,x,m,o⟩ := p.1 _ h
    exact ZF.v_kpair_mem_l z (limit z A.ready.1) v (ZF.v_ordinal_mem_l _ z v b) m o
  have w := Palette.subset_rank_light A.P.z A.ready v q
  have w' := Palette.subset_rank_light A.P.z A.ready v (fun _ => id)
  obtain ⟨U,t,k,y,s⟩ := together A.P.z A.ready.1 w w'
  obtain ⟨H,b,r,m,n⟩ := together A.P.z A.ready.1 (transitive_light A.P.z A.ready.1 t s) l
  obtain ⟨e,j,T,h,_,g,c'⟩ := A.ranked_setup i a u (transitive_light A.P.z A.ready.1 b n)
  have l' := T.T.W.down h r
  exact ⟨e,j,T,T.T.W.down h m,⟨_,T.catalogue v (T.T.W.down l' y) (T.T.W.down l' k)
    ⟨p,f.2⟩⟩,g,c'⟩

end Mixed
end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
