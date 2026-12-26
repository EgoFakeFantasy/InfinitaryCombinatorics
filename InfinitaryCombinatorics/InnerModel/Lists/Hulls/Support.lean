import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Displace

/-! # Finite supports in the moving column

Index seeds by their original positions. The directed union over
finite sets of positions is already closed under both types of
operations needed in the lower hull.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

set_predicate ColumnHull / columnHull_m (X G F s p l N R H) in M using I,k.1 :=
  ⟪∃ D, Ev_image_d(N,R,D) ∧ WindowHull(X,G,F,s,D,p,l,H)⟫

set_predicate Carries / carries_m (X G F s p l N R x) in M using k :=
  ⟪∃ H, ColumnHull(X,G,F,s,p,l,N,R,H) ∧ x ∈ H⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z


variable (data : WindowData k X G F s μ p l) (col : Fn0_d μ μ N)
include data col in
theoremₛ column_exists (rm : M.MemberSubset R μ) : ∃ H, ColumnHull k X G F s p l N R H := by
  haveₛ⟨D,read⟩ := ev_image_l I Z (fn0_function_l k col) rm
  have sub : M.MemberSubset D μ := by
    intro x xd
    haveₛ⟨_,_,ix⟩ := (read _).mp xd
    exact (col.bound_l ix).2
  haveₛ⟨H,u⟩ := (data.restrictSeeds Z sub).window Z (fun _ h => h : M.MemberSubset l l)
  exact ⟨H,D,read,u⟩

section
variable {c₀ : M.Models KP}

theoremₛ ColumnHull.closed (u : ColumnHull c₀ X G F s p l N R H) : Ra_tclosed_d X G H := by
  haveₛ⟨_,_,h⟩ := u
  exact h.closed

theoremₛ ColumnHull.mono (u : ColumnHull c₀ X G F s p l N R H)
    (v : ColumnHull c₀ X G F s p l N A V) (ra : M.MemberSubset R A) : M.MemberSubset H V := by
  haveₛ⟨D,read,h⟩ := u
  haveₛ⟨E,find,t⟩ := v
  apply h.shrink t
  intro x xd
  haveₛ⟨i,ir,ix⟩ := (read _).mp xd
  exact (find x).mpr ⟨i,ra i ir,ix⟩

end

variable (hw : M.IsOmega w) (am : M.MemberSubset A μ)
include data col hw am

theoremₛ finite_column (u : ColumnHull k X G F s p l N A H)
    (xh : M.mem x H) : ∃ R, M.MemberSubset R A ∧ Finite_d I w R ∧ Carries k X G F s p l N R x := by
  obtainₛ E,read := ⟪x ∈ X | ∃ R, R ⊆ A ∧ Finite_d(w,R) ∧ Carries(X,G,F,s,p,l,N,R,x)⟫ using I
  have get R (ra : M.MemberSubset R A) := column_exists Z data col
    (show M.MemberSubset R μ from fun _ h => am _ (ra _ h))
  have put {R U} (ra : M.MemberSubset R A) (fin : Finite_d I w R)
      (q : ColumnHull k X G F s p l N R U) : M.MemberSubset U E :=
    fun z zu => (read _).mpr ⟨q.closed.1 _ zu,R,ra,fin,U,q,zu⟩
  have up {R S U V} (ra : M.MemberSubset R A) (fr : Finite_d I w R)
      (q : ColumnHull k X G F s p l N R U) (sa : M.MemberSubset S A) (fs : Finite_d I w S)
      (v : ColumnHull k X G F s p l N S V) :
      ∃ T W, M.MemberSubset T A ∧ Finite_d I w T ∧ ColumnHull k X G F s p l N T W ∧
        M.MemberSubset U W ∧ M.MemberSubset V W := by
    obtainₛ T,un := ⟪R ∪ S⟫
    have ta : M.MemberSubset T A := fun z zt => ((un z).mp zt).elim (ra z) (sa z)
    haveₛ⟨W,t⟩ := get T ta
    exact ⟨T,W,ta,ZF.finite_union_l I Z hw fr fs un,t,
      q.mono t (fun z h => (un z).mpr (.inl h)),v.mono t (fun z h => (un z).mpr (.inr h))⟩
  have closed : Ra_tclosed_d X G E := by
    refine ⟨fun z h => ((read z).mp h).1,?_,?_⟩
    · intro o a b c ae be ce y ev
      haveₛ⟨_,_,ra,fr,_,r,au⟩ := (read _).mp ae
      haveₛ⟨_,_,sa,fs,_,t,bv⟩ := (read _).mp be
      haveₛ⟨_,_,da,fd,_,d,cw⟩ := (read _).mp ce
      haveₛ⟨_,_,ta,ft,h,f,g⟩ := up ra fr r sa fs t
      haveₛ⟨_,_,ka,fk,l,m,n⟩ := up ta ft h da fd d
      exact put ka fk l _ (l.closed.2.1 o a b c (m _ (f _ au)) (m _ (g _ bv)) (n _ cw) y ev)
    intro a ae y ay
    haveₛ⟨_,_,ra,fr,_,r,au⟩ := (read _).mp ae
    exact put ra fr r _ (r.closed.2.2 a au y ay)
  haveₛ⟨D,im,U,hi,lo⟩ := u
  haveₛ⟨e,empty,_⟩ := hw.1.1
  have ea : M.MemberSubset e A := fun _ h => (empty _ h).elim
  have fe := ZF.finite_empty_l I Z hw empty
  haveₛ⟨K,r⟩ := get e ea
  have ke := put ea fe r
  haveₛ⟨_,_,V,h,t⟩ := r
  have se : M.MemberSubset s E := fun _ u => ke _ (t.1 _ u)
  have ue : M.MemberSubset U E := fun _ u => ke _ (t.2.2.1 _ (high_mono hi h (fun _ a => a) h.2.1 _ u))
  have de : M.MemberSubset D E := by
    intro y yd
    haveₛ⟨i,ia,iy⟩ := (im _).mp yd
    obtainₛ R,ins := ⟪e ∪ {i}⟫
    have ra : M.MemberSubset R A := fun z zr => ((ins z).mp zr).elim (ea z) fun eq => eq.symm ▸ ia
    haveₛ⟨W,v⟩ := get R ra
    have we := put ra (ZF.finite_insert_l I Z hw fe ins) v
    haveₛ⟨_,find,_,_,h⟩ := v
    exact we _ (h.2.1 _ ((find _).mpr ⟨i,(ins i).mpr (.inr rfl),iy⟩))
  exact ((read x).mp (lo.2.2.2.2 _ se de ue closed x xh)).2

end InfinitaryCombinatorics.DoddJensen.Guessing
