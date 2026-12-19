import ScheduleOrder

/-! # The concrete schedule

The same stock is both a relation defined in the object language
and a grid with the stated sparsity and order properties. Closure
up to a cut activates every earlier phase, even on a support which
occurs later in the colex order. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Job_d / job_m (ω U L e) in M using I :=
  ⟪∃ p q n, Ticket_d(ω,U,e,p,q,n) ∧ ∀ z, z ∈ q ↔ Ask_d(U,L,n,p,z)⟫

set_predicate Agenda_d / agenda_m (ω U L E) in M using I :=
  ⟪∀ e, e ∈ E ↔ Job_d(ω,U,L,e)⟫

end

set_predicate Runs_d / runs_m (U L X n) in M :=
  ⟪∀ i ∈ X, ∀ x ∈ X, ∀ y ∈ X, ∀ k ∈ X, ∀ a ∈ X, ∀ b ∈ X, ∀ z,
    Act_d(U,L,n,i,x,y,k,a,b,z) → z ∈ X⟫

set_predicate Prepared_d / prepared_m (U L X m) in M :=
  ⟪∀ n ∈ m, Runs_d(U,L,X,n)⟫

theoremₛ agenda_ex (Z : M.Models ZF) (ω U L : M.Domain) :
    ∃ E, Agenda_d (pairs Z) ω U L E := by
  let I := pairs Z
  obtain ⟨A,c⟩ := tickets_bound Z ω U
  obtainₛ E, r := ⟪e ∈ A | Job_d(ω,U,L,e)⟫ using I
  refine ⟨E,fun e => (r e).trans ⟨And.right,fun j => ⟨?_,j⟩⟩⟩
  obtain ⟨_,_,_,t,a⟩ := j
  exact c _ _ _ _ t (fun z h => ((a z).mp h).bound)

theoremₛ Runs_d.apply (h : Runs_d U L X n) (f : Inputs_d X m i x y k a b)
    (u : Act_d U L n i x y k a b z) : M.mem z X := by
  obtain ⟨_,w,d,e,r,t,g⟩ := f
  exact h _ w _ d _ e _ r _ t _ g _ u

theoremₛ Prepared_d.sub (h : Prepared_d U L X m) (s : M.MemberSubset n m) :
    Prepared_d U L X n := fun i e => h i (s i e)

variable {Z : M.Models ZF}

theoremₛ Agenda_d.unique (h : Agenda_d (pairs Z) ω U L E)
    (g : Agenda_d (pairs Z) ω U L F) : E = F :=
  Z.1.eq_of_same_members E F fun e => (h e).trans (g e).symm

theoremₛ Agenda_d.grid (h : Agenda_d (pairs Z) ω U L E) (hw : M.IsOmega ω)
    (o : Order L U) : Grid Z ω U E := by
  refine grid_of_answers Z ω U E (Ask_d U L) h (fun n _ _ fp _ => ask_tiny Z hw o n fp) ?_
  intro n p _ _ _
  obtainₛ q, r := ⟪z ∈ U | Ask_d(U,L,n,p,z)⟫
  exact ⟨q,fun _ v => ((r _).mp v).1,fun _ =>
    (r _).trans ⟨And.right,fun a => ⟨a.bound,a⟩⟩⟩

theoremₛ Agenda_d.read (h : Agenda_d (pairs Z) ω U L E)
    (ee : M.mem e E) (k : Rd_triple_d e p q n) : ∀ z, M.mem z q ↔ Ask_d U L n p z := by
  obtain ⟨_,_,_,t,a⟩ := (h e).mp ee
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l k t.1
  exact a

theoremₛ Agenda_d.fire (h : Agenda_d (pairs Z) ω U L E) (hw : M.IsOmega ω)
    (o : Order L U) (xu : M.MemberSubset X U) (nw : M.mem n ω)
    (go : ∀ e p, M.mem e E → Key_d e p n → M.mem e s) (cl : Shut_d s X) :
    Runs_d U L X n := by
  intro i it x xt y yt k kt a at' b bt z g
  have t : Inputs_d X i i x y k a b := ⟨it,it,xt,yt,kt,at',bt⟩
  obtain ⟨p,f,sub,u⟩ := t.support Z hw
  obtain ⟨e,ee,q,v⟩ := (h.grid hw o).ex nw f (sub_comp sub xu)
  exact cl e (go _ _ ee ⟨q,v⟩) p q ⟨n,v⟩ sub z
    ((h.read ee v z).mpr ⟨_,_,_,_,_,_,_,u,g⟩)

theoremₛ Agenda_d.prepared (h : Agenda_d (pairs Z) ω U L E) (hw : M.IsOmega ω)
    (o : Order L U) (xu : M.MemberSubset X U) (w : Priority_d L E W)
    (seg : Seg_d W E s) (cl : Shut_d s X) (es : M.mem e s) (k : Key_d e p n) :
    Prepared_d U L X n := by
  intro m mn
  have ee := seg.1 _ es
  have nw := ((h.grid hw o).read ee k).2.2
  refine h.fire hw o xu (hw.transitive (ZF.modelsKP Z) n nw m mn) ?_ cl
  intro f q fe u
  exact seg.2 e es f fe ((w.test fe ee u k).mpr (.inl mn))

theoremₛ Agenda_d.closed (h : Agenda_d (pairs Z) ω U L E) (hw : M.IsOmega ω)
    (o : Order L U) (xu : M.MemberSubset X U) : Shut_d E X ↔ Prepared_d U L X ω := by
  refine ⟨fun cl _ nw => h.fire hw o xu nw (fun _ _ a _ => a) cl,?_⟩
  rintro pre e ee p q ⟨n,k⟩ px z zq
  obtain ⟨_,_,_,_,_,_,_,u,g⟩ := (h.read ee k z).mp zq
  exact (pre n ((h.grid hw o).read ee (show Key_d e p n from ⟨q,k⟩)).2.2).apply (u.mono px) g


end InfinitaryCombinatorics.Jensen.Fine
