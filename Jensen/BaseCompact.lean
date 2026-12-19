import BaseExtension

/-! # Finite parameters at successors and limits

At a successor cover a finite family by a finite set of name
coordinates. At a limit cover the parameters by a single earlier
level, using the internal directed union lemma. -/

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

set_predicate Names_d / names_m (U p q) in M :=
  ⟪∀ w ∈ p, ∃ i ∈ q, ∃ x ∈ q, ∃ y ∈ q, Draw_d(U,i,x,y,w)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NameCover_d / nameCover_m (ω U V p) in M using I :=
  ⟪Incl_d(p,V) → ∃ q, Finite_d(ω,q) ∧ Incl_d(q,U) ∧ Names_d(U,p,q)⟫

theoremₛ Names_d.sub (h : Names_d U p q) (s : M.MemberSubset q Y) (g : Span_d U Y X) :
    M.MemberSubset p X := by
  intro w m
  obtain ⟨i,a,x,b,y,c,d⟩ := h w m
  exact (g w).mpr ⟨i,s _ a,x,s _ b,y,s _ c,d⟩

theoremₛ Next_d.compact (g : Next_d U V) (Z : M.Models ZF) (hw : M.IsOmega ω)
    (fp : Finite_d (pairs Z) ω p) (pv : M.MemberSubset p V) :
    ∃ q, Finite_d (pairs Z) ω q ∧ M.MemberSubset q U ∧ Names_d U p q := by
  let ρ : Env M 3 := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push U |>.push V
  let φ : UnarySchema 3 := {
    code := closedₛ nameCover_m
      (.bound 3) (.bound 2) (.bound 1) .newest}
  have read p : φ.denote ρ p ↔ NameCover_d (pairs Z) ω U V p :=
    readₛ nameCover_sat_l (pairs Z) Z.1 ..
  apply (read p).mp (ZF.finite_ind_l (pairs Z) Z hw φ ρ ?_ ?_ p fp) pv
  · intro D empty
    exact (read D).mpr fun _ => ⟨D,ZF.finite_empty_l (pairs Z) Z hw empty,
      fun x m => (empty x m).elim,fun x m => (empty x m).elim⟩
  intro A w B _ ih add
  apply (read B).mpr
  intro bv
  obtain ⟨q,fq,qu,k⟩ := (read A).mp ih (fun z m => bv _ ((add _).mpr (.inl m)))
  obtain ⟨i,x,y,iu,xu,yu,d⟩ := (g w).mp (bv _ ((add _).mpr (.inr rfl)))
  have a : Inputs_d U i i x y i x y := ⟨iu,iu,xu,yu,iu,xu,yu⟩
  obtain ⟨s,fs,su,_,is',xs,ys,_⟩ := a.support Z hw
  obtainₛ r, join := ⟪q ∪ s⟫
  refine ⟨r,ZF.finite_union_l (pairs Z) Z hw fq fs join,
    fun z m => ((join _).mp m).elim (qu z) (su z),?_⟩
  intro v vb
  rcases (add _).mp vb with va|rfl
  · obtain ⟨j,t,b,c,e,h,u⟩ := k _ va
    exact ⟨j,(join _).mpr (.inl t),b,(join _).mpr (.inl c),e,(join _).mpr (.inl h),u⟩
  exact ⟨i,(join _).mpr (.inr is'),x,(join _).mpr (.inr xs),y,(join _).mpr (.inr ys),d⟩

theoremₛ LimitRows.compact (h : LimitRows Z ω γ U L) (hw : M.IsOmega ω)
    (fp : Finite_d (pairs Z) ω p) (pu : M.MemberSubset p U) :
    ∃ δ V N, M.mem δ γ ∧ Layer_d (pairs Z) ω δ V N ∧ M.MemberSubset p V := by
  let I := pairs Z
  obtainₛ D, read := ⟪V ∈ U | ∃ δ ∈ γ, ∃ N, Layer_d(ω,δ,V,N)⟫ using I
  have p₀ : PriorSound Z ω γ := fun {_ _ _} _ l => l.sound hw
  have mem {δ V N} (d : M.mem δ γ) (v : Layer_d I ω δ V N) : M.mem V D :=
    (read _).mpr ⟨h.later p₀ d v,δ,d,N,v⟩
  obtain ⟨W,Q,w⟩ := layer_ex Z (hw.isOrdinal (ZF.modelsKP Z)) (sub_id _)
  have dir : Directed_d D := by
    refine ⟨⟨W,mem h.wg w⟩,?_⟩
    intro V vd X xd
    obtain ⟨_,_,d,_,v⟩ := (read V).mp vd
    obtain ⟨_,_,e,_,x⟩ := (read X).mp xd
    rcases p₀.compare d v e x with g|g
    · exact ⟨X,xd,g.1,sub_id _⟩
    exact ⟨V,vd,sub_id _,g.1⟩
  have cov : Covered_d D p := by
    intro x xp
    obtain ⟨_,_,_,d,v,a⟩ := (h.points x).mp (pu _ xp)
    exact ⟨_,mem d v,a⟩
  obtain ⟨V,vd,pv⟩ := dir.compact Z hw fp cov
  obtain ⟨_,δ,d,N,v⟩ := (read _).mp vd
  exact ⟨δ,V,N,d,v,pv⟩


end InfinitaryCombinatorics.Jensen.Fine
