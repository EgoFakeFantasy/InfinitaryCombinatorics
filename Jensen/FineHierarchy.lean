import FineLocation

/-! # The hierarchy requirements used by the square construction

Work with a set of levels large enough for a fixed interval. The
requirements concern level comparison, closure, the empty cut and
condensation of individual hulls. They contain no predicates for clubs
or for the square sequence. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G J : M.Domain}

/-- The level and schedule induced on a closed set X. -/
structure Reduct (X V j L B W s N D R t : M.Domain) : Prop where
  sy : Sync X V j W s R t
  base : ∀ {Y T}, Copies_d j Y T → (Shut_d B Y ↔ Shut_d D T)
  order : Respects_d j L N
  pull : ∀ x y, Rd_entry_d x y j → M.IsOrdinal y → M.IsOrdinal x

structure RegularLevel (Z : M.Models ZF) (ω U L B W E : M.Domain) : Prop
    extends Basis Z ω U B W E where
  tr : M.TransitiveSet U
  well : Order L U
  sparseBase : Sparse_d (pairs Z) ω B
  sparseTop : Sparse_d (pairs Z) ω E

structure Hierarchy (Z : M.Models ZF) (ω A : M.Domain) : Prop where
  good : ∀ {U L B W E}, Level_d A U L B W E → RegularLevel Z ω U L B W E
  unique : ∀ {U L B W E N D R F}, Level_d A U L B W E → Level_d A U N D R F →
    L = N ∧ B = D ∧ W = R ∧ E = F
  cmp : ∀ {U L B W E V N D R F}, Level_d A U L B W E → Level_d A V N D R F →
    U = V ∨ M.mem U V ∨ M.mem V U
  /-- Including a lower carrier activates its whole stock and schedule. -/
  down : ∀ {U L B W E V N D R F Y}, Level_d A U L B W E → Level_d A V N D R F →
    M.mem U V → M.MemberSubset Y V → Shut_d D Y → M.mem U Y →
    Shut_d B Y ∧ Shut_d E Y
  /-- At uncountable cofinality the empty cut gives either a lower witness or no loss of
  unbounded fixed points. -/
  bottom : ∀ {U L B W E β s}, Level_d A U L B W E → M.IsLimitOrdinal β →
    ¬ M.IsCofinality (pairs Z) ω β → M.MemberSubset β U → Lower_d (pairs Z) ω A β U → (∀ e, ¬ M.mem e s) →
    ¬ Break_d (pairs Z) ω U B s β
  collapse : ∀ {U L B W E s X}, Level_d A U L B W E → Seg_d W E s →
    M.MemberSubset X U → Shut_d B X → Shut_d s X →
    ∃ V N D R F t j, Level_d A V N D R F ∧ (V = U ∨ M.mem V U) ∧ Seg_d R F t ∧
      Reduct X V j L B W s N D R t

variable {Z : M.Models ZF}

theoremₛ Hierarchy.minimal (H : Hierarchy Z ω A) (c : Candidate_d (pairs Z) ω A β U) :
    ∃ V N D R F t, Location_d (pairs Z) ω A β V N D R F t := by
  obtain ⟨V,⟨bv,N,D,R,F,l,g⟩,low⟩ := level_min Z c
  obtain ⟨t,seg,loss,prev⟩ := cut_min Z (H.good l).ord g
  exact ⟨V,N,D,R,F,t,l,bv,low,seg,loss,prev⟩

theoremₛ Location_d.nonempty (H : Hierarchy Z ω A) (bl : M.IsLimitOrdinal β)
    (loc : Location_d (pairs Z) ω A β U L B W E s)
    (unc : ¬ M.IsCofinality (pairs Z) ω β) : ∃ e, M.mem e s :=
  Classical.byContradiction fun n => H.bottom loc.1 bl unc loc.2.1 loc.2.2.1
    (fun e he => n ⟨e,he⟩) loc.2.2.2.2.1

theoremₛ Location_d.unique (H : Hierarchy Z ω A)
    (h : Location_d (pairs Z) ω A β U L B W E s)
    (k : Location_d (pairs Z) ω A β V N D R F t) :
    U = V ∧ L = N ∧ B = D ∧ W = R ∧ E = F ∧ s = t := by
  rcases H.cmp h.1 k.1 with eq|uv|vu
  · subst V
    obtain ⟨rfl,rfl,rfl,rfl⟩ := H.unique h.1 k.1
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    have a := h.2.2.2.1
    have c := k.2.2.2.1
    rcases a.compare (H.good h.1).ord c with st|ts
    · exact (earlier_or_eq Z (a.between c.1 st)).resolve_left
        (fun old => k.2.2.2.2.2.exclude old h.2.2.2.2.1)
    · exact ((earlier_or_eq Z (c.between a.1 ts)).resolve_left
        (fun old => h.2.2.2.2.2.exclude old k.2.2.2.2.1)).symm
  · exact (k.2.2.1 U uv h.candidate).elim
  · exact (h.2.2.1 V vu k.candidate).elim

/-- The order type of a suborder cannot increase past its ambient
initial segment. Apply internal leastness to points moved upwards. -/
theoremₛ Sync.not_longer (Z : M.Models ZF) (h : Sync X V j W s W t)
    (o : Order W E) (a : Seg_d W E s) (b : Seg_d W E t) : M.MemberSubset t s := by
  classical
  obtainₛ D, d := ⟪e ∈ s | ∃ f ∈ t, Twin_d(j,e,f) ∧ rd_entry0_sat_l(e,f,W)⟫
  have no : ¬ ∃ e, M.mem e D := by
    intro ex
    obtain ⟨e,ed,min⟩ := h.src.least D (fun x hx => ((d x).mp hx).1) ex
    obtain ⟨es,f,ft,g,ef⟩ := (d e).mp ed
    have et := b.2 f ft e (a.1 _ es) ef
    obtain ⟨x,xs,k⟩ := h.pull e et
    have xe := (h.cmp xs es et ft k g).mpr ef
    rcases min x ((d x).mpr ⟨xs,e,et,k,xe⟩) with eq|ex'
    · subst x; exact h.src.irr _ es xe
    exact h.src.asymm es xs ex' xe
  intro f ft
  obtain ⟨e,es,k⟩ := h.pull f ft
  apply Classical.byContradiction
  intro fs
  exact no ⟨e,(d e).mpr ⟨es,f,ft,k,a.before o es (b.1 _ ft) fs⟩⟩

end InfinitaryCombinatorics.Jensen.Fine
