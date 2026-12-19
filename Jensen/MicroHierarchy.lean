import MicroContinuity

/-! # The ordered hierarchy

The least bad ordinal argument is internal. Neither the order of the
ambient model nor its natural numbers need be externally standard.
The height and the order on a carrier are both unique. -/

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

variable {Z : M.Models ZF}

theoremₛ Layer_d.sound (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    Sound_d (pairs Z) ω γ U L := by
  let I := pairs Z
  have K := ZF.modelsKP Z
  have wo := hw.isOrdinal K
  obtain ⟨δ,o,s⟩ := KP.ordinal_successor_l K l.ord
  obtainₛ D, read := ⟪a ∈ δ | ∃ V N, Layer_d(ω,a,V,N) ∧ ¬ Sound_d(ω,a,V,N)⟫ using I
  apply Classical.byContradiction
  intro n
  obtain ⟨α,ad,min⟩ := KP.mem_minimal_exists_d K
    ⟨γ,(read _).mpr ⟨s.predecessor_mem,U,L,l,n⟩⟩
  obtain ⟨a,V,N,v,bad⟩ := (read α).mp ad
  have p : PriorSound Z ω α := by
    intro ξ X R t x
    exact Classical.byContradiction fun u => min ξ
      ((read _).mpr ⟨o.transitive _ a _ t,X,R,x,u⟩) t
  apply bad
  rcases v.cases wo with rfl|⟨ξ,X,R,t,b,f,g,k⟩|⟨w,m⟩
  · obtain ⟨rfl,u⟩ := v.start
    exact u.sound Z wo
  · exact (p t b).succ hw b v.ord f g k
  exact (v.limit wo w m).sound p hw

theoremₛ Layer_d.stage (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    Stage_d ω γ U := (l.sound hw).1

theoremₛ Layer_d.well (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    Order L U := (l.sound hw).well

theoremₛ Layer_d.tr (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    M.TransitiveSet U := (l.stage hw).2.1

theoremₛ Layer_d.mem (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω) (d : M.mem γ δ) : M.mem U V :=
  ((r.sound hw).2.2.2 _ d _ _ l).1

theoremₛ Layer_d.grows (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω) (d : M.mem γ δ) :
    Grows_d U L V N := ((r.sound hw).2.2.2 _ d _ _ l).2

theoremₛ Layer_d.le (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω) (d : M.MemberSubset γ δ) :
    Grows_d U L V N := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) l.ord r.ord with rfl|lt|gt
  · obtain ⟨rfl,rfl⟩ := l.unique r
    exact Grows_d.refl _ _
  · exact l.grows r hw lt
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (d δ gt)).elim

theoremₛ Layer_d.compare (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω) :
    (γ = δ ∧ U = V ∧ L = N) ∨ (M.mem γ δ ∧ M.mem U V) ∨ (M.mem δ γ ∧ M.mem V U) := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) l.ord r.ord with rfl|lt|gt
  · exact .inl ⟨rfl,l.unique r⟩
  · exact .inr (.inl ⟨lt,l.mem r hw lt⟩)
  exact .inr (.inr ⟨gt,r.mem l hw gt⟩)

theoremₛ Layer_d.strict (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω) (uv : M.mem U V) : M.mem γ δ := by
  rcases l.compare r hw with ⟨_,rfl,_⟩|⟨h,_⟩|⟨_,m⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) U uv).elim
  · exact h
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) U (l.tr hw V m _ uv)).elim

theoremₛ Layer_d.same (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ U N) (hw : M.IsOmega ω) : γ = δ ∧ L = N := by
  rcases l.compare r hw with ⟨e,_,k⟩|⟨_,g⟩|⟨_,g⟩
  · exact ⟨e,k⟩
  all_goals exact (KP.mem_irrefl_d (ZF.modelsKP Z) U g).elim

theoremₛ Layer_d.after (l : Layer_d (pairs Z) ω γ U L) (wo : M.IsOrdinal ω) :
    ∃ δ V N, M.SuccessorOf δ γ ∧ Layer_d (pairs Z) ω δ V N ∧
      Next_d U V ∧ Sorted_d U L V N := by
  obtain ⟨δ,d,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) l.ord
  obtain ⟨V,N,r⟩ := layer_ex Z d (sub_comp l.1 (d.transitive _ s.predecessor_mem))
  exact ⟨δ,V,N,s,r,l.next r wo s⟩

theoremₛ Layer_d.after_le (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω)
    (d : M.mem γ δ) (n : Next_d U X) : M.MemberSubset X V := by
  obtain ⟨η,Y,R,s,a,b,_⟩ := l.after (hw.isOrdinal (ZF.modelsKP Z))
  obtain rfl := n.unique Z b
  have sub : M.MemberSubset η δ := fun x h =>
    ((succ_iff Z s x).mp h).elim (r.ord.transitive γ d x) fun e => e.symm ▸ d
  exact (a.le r hw sub).1

/-- An exact description of the levels at which a name may be evaluated. -/
theoremₛ Layer_d.draw (l : Layer_d (pairs Z) ω γ U L)
    (r : Layer_d (pairs Z) ω δ V N) (hw : M.IsOmega ω) (d : M.mem γ δ)
    (name : Name_d U w i x y) : M.mem w V := by
  obtain ⟨X,n⟩ := next_ex Z U
  exact l.after_le r hw d n _ ((n w).mpr ⟨i,x,y,name⟩)


end InfinitaryCombinatorics.Jensen.Fine
