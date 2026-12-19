import BaseTasks

/-! # Realizing the base closure by a sparse stock

Every phase contributes its own natural number, already at the
empty support. Thus closed sets contain the entire internal ω.
The closure characterization will be used independently of the
particular set coding the stock. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Store_d / store_m (ω U e) in M using I :=
  ⟪∃ p q n, Ticket_d(ω,U,e,p,q,n) ∧ ∀ z, z ∈ q ↔ Supply_d(ω,U,n,p,z)⟫

set_predicate Base_d / base_m (ω U B) in M using I :=
  ⟪∀ e, e ∈ B ↔ Store_d(ω,U,e)⟫

set_predicate Floor_d / floor_m (ω U X) in M using I :=
  ⟪Incl_d(ω,X) ∧ ∀ n ∈ ω, ∀ m i x y k a b z, Inputs_d(X,m,i,x,y,k,a,b) →
    Feed_d(ω,U,n,m,i,x,y,k,a,b,z) → z ∈ X⟫

end

theoremₛ Layer_d.base (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    ∃ B, Base_d (pairs Z) ω U B := by
  let I := pairs Z
  obtain ⟨A,c⟩ := tickets_bound Z ω U
  obtainₛ B, r := ⟪e ∈ A | Store_d(ω,U,e)⟫ using I
  refine ⟨B,fun e => (r e).trans ⟨And.right,fun j => ⟨?_,j⟩⟩⟩
  obtain ⟨_,_,_,t,a⟩ := j
  exact c _ _ _ _ t (fun z h => ((a z).mp h).bound hw l t.2.2.2)

theoremₛ Base_d.unique (h : Base_d (pairs Z) ω U B)
    (g : Base_d (pairs Z) ω U D) : B = D :=
  Z.1.eq_of_same_members B D fun e => (h e).trans (g e).symm

theoremₛ Base_d.grid (h : Base_d (pairs Z) ω U B) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) : Grid Z ω U B := by
  let I := pairs Z
  refine grid_of_answers Z ω U B (Supply_d I ω U) h
    (fun n _ _ fp _ => supply_tiny l hw n fp) ?_
  intro n p nw _ _
  obtainₛ q, r := ⟪z ∈ U | Supply_d(ω,U,n,p,z)⟫ using I
  exact ⟨q,fun _ v => ((r _).mp v).1,fun _ =>
    (r _).trans ⟨And.right,fun a => ⟨a.bound hw l nw,a⟩⟩⟩

theoremₛ Base_d.read (h : Base_d (pairs Z) ω U B)
    (eb : M.mem e B) (k : Rd_triple_d e p q n) : ∀ z, M.mem z q ↔
      Supply_d (pairs Z) ω U n p z := by
  obtain ⟨_,_,_,t,a⟩ := (h e).mp eb
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l k t.1
  exact a

theoremₛ Base_d.closed (h : Base_d (pairs Z) ω U B) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (xu : M.MemberSubset X U)
    (cl : Shut_d B X) : Floor_d (pairs Z) ω U X := by
  have run {n p z} (nw : M.mem n ω) (fp : Finite_d (pairs Z) ω p)
      (px : M.MemberSubset p X) (k : Supply_d (pairs Z) ω U n p z) : M.mem z X := by
    obtain ⟨e,eb,q,v⟩ := (h.grid hw l).ex nw fp (sub_comp px xu)
    exact cl e eb p q ⟨n,v⟩ px _ ((h.read eb v _).mpr k)
  constructor
  · obtainₛ D, d := ⟪∅[M]⟫
    have sub : M.MemberSubset D X := fun x a => (d x a).elim
    exact fun _ nw => run nw (ZF.finite_empty_l (pairs Z) Z hw d) sub (.inl rfl)
  intro n nw m i x y k a b z t u
  obtain ⟨p,fp,px,g⟩ := t.support Z hw
  exact run nw fp px (.inr ⟨_,_,_,_,_,_,_,g,u⟩)

theoremₛ Floor_d.shut (h : Floor_d (pairs Z) ω U X) (g : Base_d (pairs Z) ω U B) :
    Shut_d B X := by
  rintro e eb p q ⟨n,d⟩ px z zq
  obtain ⟨_,_,_,k,r⟩ := (g e).mp eb
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l d k.1
  have nw := k.2.2.2
  rcases (r _).mp zq with e|⟨_,_,_,_,_,_,_,u,a⟩
  · exact e.symm ▸ h.1 _ nw
  exact h.2 _ nw _ _ _ _ _ _ _ _ (u.mono px) a

theoremₛ Layer_d.floor (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    Floor_d (pairs Z) ω U U :=
  ⟨(l.stage hw).2.2.1,fun _ _ _ _ _ _ _ _ _ _ _ t => t.bound hw l⟩

theoremₛ Floor_d.lower (h : Floor_d (pairs Z) ω U X) (s : M.MemberSubset V U) :
    Floor_d (pairs Z) ω V X :=
  ⟨h.1,fun _ n _ _ _ _ _ _ _ _ k t => h.2 _ n _ _ _ _ _ _ _ _ k (t.mono s)⟩

theoremₛ Floor_d.lift (h : Floor_d (pairs Z) ω U X)
    (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ U L) (xu : M.MemberSubset X U)
    (V : M.Domain) : Floor_d (pairs Z) ω V X :=
  ⟨h.1,fun _ n _ _ _ _ _ _ _ _ k t => h.2 _ n _ _ _ _ _ _ _ _ k
    (t.localize hw l (xu _ k.1))⟩


end InfinitaryCombinatorics.Jensen.Fine
