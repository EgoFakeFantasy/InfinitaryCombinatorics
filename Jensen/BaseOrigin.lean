import ScheduleProjection

/-! # The level at which a set first appears

A new element has a unique preceding carrier and a unique least
name there. The following facts also compare lower levels without
choosing an enumeration of the ambient universe. -/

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

set_predicate Under_d / under_m (ω U V N) in M using I :=
  ⟪V ∈ U ∧ ∃ δ, Layer_d(ω,δ,V,N)⟫

set_predicate Born_d / born_m (ω U w V N i x y) in M using I :=
  ⟪Under_d(ω,U,V,N) ∧ w ∉ V ∧ Low_d(V,N,w,i,x,y)⟫
end

theoremₛ Layer_d.under (l : Layer_d (pairs Z) ω γ U L) (m : M.mem U V) :
    Under_d (pairs Z) ω V U L := ⟨m,_,l⟩

theoremₛ Under_d.mono (h : Under_d (pairs Z) ω U V N) (s : M.MemberSubset U T) :
    Under_d (pairs Z) ω T V N := ⟨s _ h.1,h.2⟩

theoremₛ Under_d.well (h : Under_d (pairs Z) ω U V N) (hw : M.IsOmega ω) : Order N V := by
  obtain ⟨_,l⟩ := h.2
  exact l.well hw

theoremₛ Under_d.draw (h : Under_d (pairs Z) ω U V N) (hw : M.IsOmega ω)
    (l : Layer_d (pairs Z) ω γ U L) (n : Name_d V w i x y) : M.mem w U := by
  obtain ⟨_,r⟩ := h.2
  exact r.draw l hw (r.strict l hw h.1) n

theoremₛ Under_d.unique (h : Under_d (pairs Z) ω U V N)
    (g : Under_d (pairs Z) ω U V R) (hw : M.IsOmega ω) : N = R := by
  obtain ⟨_,r⟩ := h.2
  obtain ⟨_,v⟩ := g.2
  exact (r.same v hw).2

theoremₛ Under_d.before (h : Under_d (pairs Z) ω U V N)
    (l : Layer_d (pairs Z) ω δ T R) (hw : M.IsOmega ω)
    (wT : M.mem w T) (out : ¬ M.mem w V) : Under_d (pairs Z) ω T V N := by
  obtain ⟨_,v⟩ := h.2
  rcases v.compare l hw with ⟨_,rfl,_⟩|⟨_,e⟩|⟨_,e⟩
  · exact (out wT).elim
  · exact v.under e
  exact (out (v.tr hw _ e _ wT)).elim

theoremₛ Under_d.split (h : Under_d (pairs Z) ω V T R)
    (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) (s : Next_d U V) :
    Under_d (pairs Z) ω U T R ∨ T = U ∧ R = L := by
  obtain ⟨_,v⟩ := h.2
  rcases v.compare l hw with ⟨_,e,f⟩|⟨_,e⟩|⟨_,e⟩
  · exact .inr ⟨e,f⟩
  · exact .inl (v.under e)
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) U (s.children h.1 _ e)).elim

theoremₛ Born_d.unique (h : Born_d (pairs Z) ω U w V N i x y)
    (g : Born_d (pairs Z) ω U w T R k a b) (hw : M.IsOmega ω) :
    V = T ∧ N = R ∧ i = k ∧ x = a ∧ y = b := by
  obtain ⟨_,v⟩ := h.1.2
  obtain ⟨_,t⟩ := g.1.2
  rcases v.compare t hw with ⟨_,rfl,rfl⟩|⟨d,_⟩|⟨d,_⟩
  · exact ⟨rfl,rfl,h.2.2.unique g.2.2 (v.well hw)⟩
  · exact (g.2.1 (v.draw t hw d h.2.2.1)).elim
  exact (h.2.1 (t.draw v hw d g.2.2.1)).elim

/-- A set outside the first level must appear at a successor. -/
theoremₛ Layer_d.birth (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω)
    (wu : M.mem w U) (out : ¬ M.mem w ω) :
    ∃ V N i x y, Born_d (pairs Z) ω U w V N i x y := by
  let I := pairs Z
  obtain ⟨δ,o,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) l.ord
  obtainₛ A, r := ⟪d ∈ δ | Found_d(ω,w,d)⟫ using I
  obtain ⟨η,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨γ,(r γ).mpr ⟨s.predecessor_mem,U,L,l,wu⟩⟩
  obtain ⟨hd,T,R,t,wt⟩ := (r η).mp m
  have earlier {ξ X P} (b : M.mem ξ η) (k : Layer_d I ω ξ X P) : ¬ M.mem w X :=
    fun wx => min ξ ((r _).mpr ⟨o.transitive _ hd _ b,X,P,k,wx⟩) b
  have wo := hw.isOrdinal (ZF.modelsKP Z)
  rcases t.cases wo with rfl|⟨ξ,V,N,b,v,_,n,_⟩|⟨a,d⟩
  · exact (out (t.start.1 ▸ wt)).elim
  · obtain ⟨i,x,y,h⟩ := low_ex Z (v.well hw) n wt
    have xg : M.mem ξ γ := or_sub l.ord ((succ_iff Z s _).mp hd).symm ξ b
    exact ⟨V,N,i,x,y,v.under (v.mem l hw xg),earlier b v,h⟩
  obtain ⟨_,_,_,b,v,c⟩ := ((t.limit wo a d).points w).mp wt
  exact (earlier b v c).elim


end InfinitaryCombinatorics.Jensen.Fine
