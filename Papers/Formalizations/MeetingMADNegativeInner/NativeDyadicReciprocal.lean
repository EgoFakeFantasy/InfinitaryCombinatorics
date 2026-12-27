import Formalizations.MeetingMADNegativeInner.NativeReciprocalSmall
import Formalizations.MeetingMADNegativeInner.NativeGridPrefixes
import Formalizations.MeetingMADNegativeInner.NativeDyadicInflate

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf
include Z

variable (M : Structure.{u}) in
set_predicate DyadicDenominatorValue_d / dyadicDenominatorValue_m (K p d) in M :=
  ⟪∃ i a s, kpair_sat_l(p,i,a) ∧ Formula.satisfies_isSuccessor_iff(s,i) ∧
    entry_sat_l(s,d,K)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DyadicDenominatorBook_d / dyadicDenominatorBook_m (w K W f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,W,w) ∧
    ∀ p d, entry_sat_l(p,d,f) → dyadicDenominatorValue_sat_l(K,p,d)⟫

theoremₛ dyadic_denominator_book_exists {w K W : M.Domain} (hw : M.IsOmega w)
    (grid : DyadicGrid_d pairs w K W) :
    ∃ f, DyadicDenominatorBook_d pairs w K W f := by
  obtainₛ f,fn,law := ⟪p ∈ W ↦ d ∈ w | dyadicDenominatorValue_sat_l(K,p,d)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨i,iw,k,a,ik,ak,pa⟩ := (grid.2.2 p).mp hp
    obtain_dep ⟨s,su,sw⟩ := hw.1.2 i iw
    obtain_dep ⟨d,dw,sd⟩ := grid.1.2.2 s sw
    exact ⟨d,i,a,s,pa,su,sd⟩
  case unique =>
    rintro p _ d d' ⟨i,a,s,pa,su,sd⟩ ⟨i',a',s',pa',su',sd'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    have e := su.eq Z.1 su'
    subst s'
    exact grid.1.1.2 s d d' sd sd'
  case bound =>
    rintro p d _ ⟨i,a,s,pa,su,sd⟩
    exact grid.1.output_mem_of_pairMember sd
  exact ⟨f,fn,fun p d pd => ((law p d).mp pd).2⟩

/-- The denominator at a grid point is exactly the cardinal of all
bits in the successor of its row index. -/
theorem dyadic_denominator_size {w K W f p i a s d C : M.Domain}
    (grid : DyadicGrid_d pairs w K W) (book : DyadicDenominatorBook_d pairs w K W f)
    (pa : KPair_d M p i a) (su : M.SuccessorOf s i)
    (pd : Entry_d M p d f) (pow : M.IsPowerSetOf C s) :
    M.Equinumerous pairs d C := by
  obtain ⟨j,b,t,pb,tu,td⟩ := book.2 p d pd
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pb
  have e := su.eq Z.1 tu
  subst t
  obtain ⟨P,hP,card⟩ := grid.2.1 s d td
  have eP := Z.1.eq_of_same_members P C (fun x => (hP x).trans (pow x).symm)
  exact eP ▸ card.2

/-- Union of two disjoint bit-coordinate subsets is the inverse to the
split injection. -/
theoremₛ power_merge_injection {a b T Pa Pb Pt W : M.Domain}
    (sub : M.MemberSubset a b) (tail : ∀ x, M.mem x T ↔ M.mem x b ∧ ¬ M.mem x a)
    (pa : M.IsPowerSetOf Pa a) (pb : M.IsPowerSetOf Pb b) (pt : M.IsPowerSetOf Pt T)
    (prod : M.IsCartesianProduct pairs W Pa Pt) : M.CardinalLessOrEqual pairs W Pb := by
  obtainₛ g,fg,edge := ⟪y ∈ W ↦ C ∈ Pb | ∃ A B, kpair_sat_l(y,A,B) ∧
    ∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B⟫ using pairs
  case total =>
    intro y hy
    obtain_dep ⟨A,_,B,_,pair⟩ := (prod y).mp hy
    obtain_dep ⟨C,cLaw⟩ := KP.exists_unionOfTwo kp A B
    exact ⟨C,A,B,pair,cLaw⟩
  case unique =>
    rintro y _ C D ⟨A,B,pair,law⟩ ⟨A',B',pair',law'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact Z.1.eq_of_same_members C D (fun x => (law x).trans (law' x).symm)
  case bound =>
    rintro y C hy ⟨A,B,pair,cLaw⟩
    obtain_dep ⟨A',aP,B',bP,pair'⟩ := (prod y).mp hy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact (pb C).mpr (fun x hx => ((cLaw x).mp hx).elim
      (fun h => sub x ((pa A).mp aP x h)) (fun h => ((tail x).mp ((pt B).mp bP x h)).1))
  refine ⟨g,fg,?_⟩
  intro y z C yc zc
  obtain_dep ⟨A,B,pair,cLaw⟩ := ((edge y C).mp yc).2
  obtain_dep ⟨A',B',pair',cLaw'⟩ := ((edge z C).mp zc).2
  obtain_dep ⟨U,uP,V,vP,key⟩ := (prod y).mp (fg.input_mem_of_pairMember yc)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
  obtain_dep ⟨U',uP',V',vP',key'⟩ := (prod z).mp (fg.input_mem_of_pairMember zc)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair' key'
  have eqA := Z.1.eq_of_same_members A A' (fun x => ⟨fun h =>
    ((cLaw' x).mp ((cLaw x).mpr (.inl h))).resolve_right
      (fun h' => ((tail x).mp ((pt B').mp vP' x h')).2 ((pa A).mp uP x h)),
    fun h => ((cLaw x).mp ((cLaw' x).mpr (.inl h))).resolve_right
      (fun h' => ((tail x).mp ((pt B).mp vP x h')).2 ((pa A').mp uP' x h))⟩)
  have eqB := Z.1.eq_of_same_members B B' (fun x => ⟨fun h =>
    ((cLaw' x).mp ((cLaw x).mpr (.inr h))).resolve_left
      (fun h' => ((tail x).mp ((pt B).mp vP x h)).2 ((pa A').mp uP' x h')),
    fun h => ((cLaw x).mp ((cLaw' x).mpr (.inr h))).resolve_left
      (fun h' => ((tail x).mp ((pt B').mp vP' x h)).2 ((pa A).mp uP x h'))⟩)
  subst A'
  subst B'
  exact kpair_unique_l M Z.1 pair pair'

variable (M : Structure.{u}) in
set_predicate DirectDyadicMass_d / directDyadicMass_m (X n Q) in M :=
  ⟪∀ v, v ∈ Q ↔ ∃ p ∈ X, ∃ i ∈ n, ∃ a B, kpair_sat_l(p,i,a) ∧
    B ⊆ n ∧ (∀ j ∈ B, i ∈ j) ∧ kpair_sat_l(v,p,B)⟫

/-- Pair the literal grid point with its denominator tail subset. -/
theoremₛ direct_dyadic_mass_exists {X n : M.Domain} :
    ∃ Q, DirectDyadicMass_d M X n Q := by
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet zf n
  obtain_dep ⟨R,prod⟩ := ZF.exists_cartesianProduct zf pairs X P
  obtainₛ Q,law := ⟪v ∈ R | ∃ p ∈ X, ∃ i ∈ n, ∃ a B, kpair_sat_l(p,i,a) ∧
    B ⊆ n ∧ (∀ j ∈ B, i ∈ j) ∧ kpair_sat_l(v,p,B)⟫ using pairs
  exact ⟨Q,fun v => (law v).trans ⟨And.right,fun h => by
    obtain ⟨p,px,i,hi,a,B,pa,bn,bl,vp⟩ := h
    exact ⟨(prod v).mpr ⟨p,px,B,(pow B).mpr bn,vp⟩,⟨p,px,i,hi,a,B,pa,bn,bl,vp⟩⟩⟩⟩

/-- The direct pair coding is equinumerous to the original immutable
dyadic source-token encoding. -/
theoremₛ direct_dyadic_mass_eq {X n Q T : M.Domain}
    (direct : DirectDyadicMass_d M X n Q) (source : SourceMass_d M X n T) :
    M.Equinumerous pairs Q T := by
  obtainₛ f,fn,edge := ⟪v ∈ Q ↦ t ∈ T | ∃ p i a B q,
    kpair_sat_l(v,p,B) ∧ kpair_sat_l(p,i,a) ∧
      kpair_sat_l(q,a,B) ∧ kpair_sat_l(t,i,q)⟫ using pairs
  case total =>
    intro v hv
    obtain_dep ⟨p,hp,i,hi,a,B,pa,bn,bl,vp⟩ := (direct v).mp hv
    obtain_dep ⟨q,aq⟩ := pairs.total a B
    obtain_dep ⟨t,iq⟩ := pairs.total i q
    exact ⟨t,p,i,a,B,q,vp,pa,aq,iq⟩
  case unique =>
    rintro v hv t t' ⟨p,i,a,B,q,vp,pa,aq,iq⟩ ⟨p',i',a',B',q',vp',pa',aq',iq'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    have e := kpair_unique_l M Z.1 aq aq'
    subst q'
    exact kpair_unique_l M Z.1 iq iq'
  case bound =>
    rintro v t hv ⟨p,i,a,B,q,vp,pa,aq,iq⟩
    obtain_dep ⟨p',hx,i',hi,a',B',pa',bn,bl,vp'⟩ := (direct v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    exact (source t).mpr ⟨i,hi,a,B,q,⟨p,hx,pa⟩,bn,bl,aq,iq⟩
  refine ⟨f,⟨fn,?_⟩,?_⟩
  · intro v v' t vt vt'
    obtain_dep ⟨_,p,i,a,B,q,vp,pa,aq,iq⟩ := (edge v t).mp vt
    obtain_dep ⟨_,p',i',a',B',q',vp',pa',aq',iq'⟩ := (edge v' t).mp vt'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M iq iq'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M aq aq'
    have e := kpair_unique_l M Z.1 pa pa'
    subst p'
    exact kpair_unique_l M Z.1 vp vp'
  · intro t ht
    obtain_dep ⟨i,hi,a,B,q,⟨p,px,pa⟩,bn,bl,aq,iq⟩ := (source t).mp ht
    obtain_dep ⟨v,vp⟩ := pairs.total p B
    have vq := (direct v).mpr ⟨p,px,i,hi,a,B,pa,bn,bl,vp⟩
    exact ⟨v,vq,(edge v t).mpr ⟨vq,p,i,a,B,q,vp,pa,aq,iq⟩⟩

/-- The actual section over one grid point is the power set of the
literal tail after that row. -/
theoremₛ direct_dyadic_section {X n Q p i a s T Pt : M.Domain}
    (direct : DirectDyadicMass_d M X n Q)
    (px : M.mem p X) (hi : M.mem i n) (pa : KPair_d M p i a)
    (su : M.SuccessorOf s i)
    (tail : ∀ x, M.mem x T ↔ M.mem x n ∧ ¬ M.mem x s)
    (on : M.IsOrdinal n) (pow : M.IsPowerSetOf Pt T) :
    ReciprocalSection_d M Q p Pt := by
  intro B
  constructor
  · intro bp
    obtain_dep ⟨v,vp⟩ := pairs.total p B
    have bl : ∀ j, M.mem j B → M.mem i j := by
      intro j jb
      have jt := (tail j).mp ((pow B).mp bp j jb)
      rcases on.compare_eq_l Z.1 hi jt.1 with e | h | h
      · exact (jt.2 (e ▸ su.predecessor_mem)).elim
      · exact h
      · exact (jt.2 ((su j).mpr (.inl h))).elim
    exact ⟨v,vp,(direct v).mpr ⟨p,px,i,hi,a,B,pa,
      fun j hj => ((tail j).mp ((pow B).mp bp j hj)).1,bl,vp⟩⟩
  · intro h
    obtain_dep ⟨v,vp,vq⟩ := h
    obtain_dep ⟨p',px',i',hi',a',B',pa',bn,bl,vp'⟩ := (direct v).mp vq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    exact (pow B).mpr (fun j hj => (tail j).mpr ⟨bn j hj,fun js => by
      rcases (su j).mp js with ji | eq
      · exact KP.mem_irrefl_d kp i ((on.mem hi).transitive j ji i (bl j hj))
      · exact KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members j i eq) ▸ bl j hj)⟩)

#print axioms dyadic_denominator_book_exists
#print axioms power_merge_injection
#print axioms direct_dyadic_mass_eq
#print axioms direct_dyadic_section
end Formalizations.MeetingMADNegativeInner
