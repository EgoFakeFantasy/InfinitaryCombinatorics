import FineMinimality

/-! # From scheduled condensation to square

The formula selecting the rows quantifies over actual internal sets.
Separation on a single bounding set therefore assembles the rows
inside the model. Countable cofinality is a fallback only in the
absence of prescribed traces. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o κ θ G : M.Domain}

variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Chosen_d / chosen_m (ω A β C) in M using I :=
  ⟪∃ U L B W E s p q b a, Location_d(ω,A,β,U,L,B,W,E,s) ∧ Standard_d(ω,U,L,B,s,β,p) ∧
    Threshold_d(B,s,β,p,b) ∧ Guide_d(ω,U,B,W,s,β,p,q,a) ∧
    (∃ i, i ∈ a) ∧ Row_d(U,B,W,s,β,p,q,b,a,C)⟫

theoremₛ Hierarchy.read (H : Hierarchy Z ω A) (bl : M.IsLimitOrdinal β)
    (c : Chosen_d (pairs Z) ω A β C) :
    ∃ U L B W E s p q b a, Location_d (pairs Z) ω A β U L B W E s ∧
      Standard_d (pairs Z) ω U L B s β p ∧ Driver Z ω U B W s β p q b a ∧
      Row_d U B W s β p q b a C := by
  obtain ⟨U,L,B,W,E,s,p,q,b,a,loc,std,th,g,ne,r⟩ := c
  have pu := std.1.2.2.1.2.1
  have k : Critical Z ω U B W s β p b := ⟨(H.good loc.1).toBasis.cut loc.2.2.2.1.1,
    bl,loc.2.1,pu,std.1.1,th,fun t old => loc.2.2.2.2.2 t old p std.1.1 pu⟩
  exact ⟨U,L,B,W,E,s,p,q,b,a,loc,std,⟨g.approach k ne,g,std.1.2⟩,r⟩

theoremₛ Chosen_d.unique (H : Hierarchy Z ω A) (bl : M.IsLimitOrdinal β)
    (c : Chosen_d (pairs Z) ω A β C) (g : Chosen_d (pairs Z) ω A β G) : C = G := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,loc,std,k,r⟩ := H.read bl c
  obtain ⟨_,_,_,_,_,_,_,_,_,_,loc',std',k',r'⟩ := H.read bl g
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := loc.unique H loc'
  obtain rfl := std.unique (H.good loc.1).well std'
  obtain rfl := k.th.unique Z bl.1 k'.th
  obtain ⟨rfl,rfl⟩ := k.guide.unique k.toCritical k'.guide
  exact Z.1.eq_of_same_members _ _ fun x => (r x).trans (r' x).symm

theoremₛ Hierarchy.row_exists (H : Hierarchy Z ω A) (zfc : M.Models ZFC)
    (bl : M.IsLimitOrdinal β) (unc : ¬ M.IsCofinality (pairs Z) ω β)
    (ex : Candidate_d (pairs Z) ω A β U) :
    ∃ C, Chosen_d (pairs Z) ω A β C ∧ ClubIn C β := by
  obtain ⟨V,N,D,R,F,t,loc⟩ := H.minimal ex
  obtain ⟨m,q,b,a,std,drv⟩ := loc.driver H zfc bl unc
  obtain ⟨C,r,cl,_⟩ := drv.regressive
  exact ⟨C,⟨V,N,D,R,F,t,m,q,b,a,loc,std,drv.th,drv.guide,drv.al.2.1,r⟩,cl⟩

theoremₛ Chosen_d.correct (H : Hierarchy Z ω A) (bl : M.IsLimitOrdinal β)
    (c : Chosen_d (pairs Z) ω A β C) : ClubIn C β ∧ (∃ a, M.mem a β ∧ Short a C) ∧
      ∀ d, Acc C β d → ∃ T, Chosen_d (pairs Z) ω A d T ∧ Trace C d T := by
  obtain ⟨U,L,B,W,E,u,p,q,b,a,loc,std,drv,row⟩ := H.read bl c
  refine ⟨row.club drv,⟨a,drv.ab,row.short drv.toApproach⟩,?_⟩
  intro d acc
  obtain ⟨e,idx⟩ := row.index drv acc
  obtain ⟨V,N,D,R,F,t,m,l,g,k,_,_,_,w⟩ := H.reflect loc std drv idx (acc_limit bl.1 acc)
  obtain ⟨T,cut,r,_⟩ := w.trace_exists row
  exact ⟨T,⟨V,N,D,R,F,t,m,q,b,e,l,g,k.th,k.guide,k.al.2.1,r⟩,cut⟩

theoremₛ Hierarchy.preliminary (H : Hierarchy Z ω A) (zfc : M.Models ZFC)
    (ho : M.IsOrdinal θ)
    (many : ∀ β, M.mem β θ → M.IsLimitOrdinal β → M.mem κ β →
      ∃ U, Candidate_d (pairs Z) ω A β U) :
    ∃ G, Preliminary_d (pairs Z) ω κ θ G := by
  let I := pairs Z
  obtainₛ P, pow := ⟪𝒫(θ)⟫
  obtainₛ S, add := ⟪θ ∪ P⟫
  obtainₛ G, _rel, edge := ⟪β, C ∈ S | Chosen_d(ω,A,β,C)⟫ using I
  have put {β C} (bt : M.mem β θ) (sub : M.MemberSubset C β) (g : Chosen_d I ω A β C) :
      Rd_entry_d β C G :=
    (edge _ _).mpr ⟨(add _).mpr (Or.inl bt),
      (add _).mpr (Or.inr ((pow _).mpr (sub_comp sub (ho.transitive _ bt)))),g⟩
  refine ⟨G,?_⟩
  intro β bt bl kb
  constructor
  · intro n
    apply Classical.byContradiction
    intro unc
    obtain ⟨_,ex⟩ := many β bt bl kb
    obtain ⟨C,h,g⟩ := H.row_exists zfc bl unc ex
    exact n ⟨C,put bt g.1 h⟩
  intro C bc
  obtain ⟨cl,sh,f⟩ := Chosen_d.correct H bl ((edge β C).mp bc).2.2
  refine ⟨cl,sh,?_⟩
  intro d acc _
  obtain ⟨T,g,cut⟩ := f d acc
  have sub : M.MemberSubset T d := fun x xt => ((cut _).mp xt).2
  refine ⟨⟨T,put (ho.transitive _ bt _ acc.1) sub g⟩,?_⟩
  intro Y dy
  obtain rfl := g.unique H (acc_limit bl.1 acc) ((edge d Y).mp dy).2.2
  exact cut

theoremₛ Hierarchy.square (H : Hierarchy Z ω A) (zfc : M.Models ZFC)
    (hw : M.IsOmega ω) (ko : M.IsOrdinal κ) (wk : M.MemberSubset ω κ)
    (ho : M.IsOrdinal θ)
    (many : ∀ β, M.mem β θ → M.IsLimitOrdinal β → M.mem κ β →
      ∃ U, Candidate_d (pairs Z) ω A β U) : Holds κ θ := by
  obtain ⟨G,g⟩ := H.preliminary zfc ho many
  exact of_preliminary zfc hw ko wk ho g

end InfinitaryCombinatorics.Jensen.Fine
